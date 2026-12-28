// SPDX-License-Identifier: AGPL-3.0-or-later
//! A view belongs to one voting boundary, across both gears. A wish is
//! cumulative. A report is for exactly one view. Only the former echoes.
//! Sparse tips are checked against the block store, never trusted as hashes.
use super::{BlindCert, Block, BroadcastTarget, Common, Effects, PeerId, ReplayState, Wal, WalRecord, WireMsg, decode_hex_exact, send, signed_by, to_all};
use crate::wire::{ViewProof, ViewReport, ViewWord, encode_blind_cert};
use ed25519_dalek::{Signer, SigningKey};
use panzk_zkvm::solana_squared::{blind_seq::{Phase, Weights}, step::Root};
use std::collections::{BTreeMap, BTreeSet};

type Hash = [u8; 32];

fn scope(c: &Common, number: u64) -> Option<Hash> {
    let k = c.chain.as_ref()?;
    let parent = k.header_before(number).ok()?.root();
    let weights = c.weighed_then(number)?;
    let mut h = blake3::Hasher::new_derive_key("solana-squared.two-gear.view/v1");
    h.update(&c.env.instance).update(&c.com.roster.epoch.to_le_bytes()).update(&number.to_le_bytes());
    for w in parent { h.update(&w.to_le_bytes()); }
    h.update(&weights.total.to_le_bytes());
    for (key, stake) in c.roster.iter().zip(&weights.of) {
        h.update(key).update(&stake.to_le_bytes());
    }
    Some(h.finalize().into())
}

fn word_digest(domain: &Hash, word: &ViewWord) -> Hash {
    let mut h = blake3::Hasher::new_derive_key("solana-squared.two-gear.wish/v1");
    h.update(domain).update(&word.view.to_le_bytes()).update(&word.member.to_le_bytes());
    // A tuple of integers, roots and optional hex strings. No map order.
    h.update(&serde_json::to_vec(&word.report).expect("view report"));
    h.finalize().into()
}

fn signed(domain: &Hash, word: &ViewWord, roster: &[Hash]) -> bool {
    word.view > 0 && roster.get(word.member as usize).is_some_and(|pk| {
        decode_hex_exact("wish", &word.signature_hex).is_ok_and(|sig| signed_by(pk, &word_digest(domain, word), &sig))
    })
}

fn wake_digest(domain: &Hash) -> Hash {
    blake3::derive_key("solana-squared.two-gear.wake/v1", domain)
}

fn proposal_digest(domain: &Hash, view: u64, root: Root, reports: &[ViewWord]) -> Hash {
    let mut h = blake3::Hasher::new_derive_key("solana-squared.two-gear.offer/v1");
    h.update(domain).update(&view.to_le_bytes());
    for w in root { h.update(&w.to_le_bytes()); }
    for w in reports { h.update(&word_digest(domain, w)); }
    h.finalize().into()
}

/// Maximum number of distinct future-view reports retained per member while
/// still in an earlier view, bounding memory against a Byzantine spammer.
const MAX_BUFFERED_REPORT_VIEWS: usize = 8;

/// View duration grows deterministically with the view number at this height so
/// slow links or large body checks eventually fit inside one view without every
/// view expiring identically. Views 1..=4 keep `base` (preserving fast failover
/// across up to a third of absent leaders); every 4 views thereafter doubles
/// the budget up to 16x `base` (capped at `base.max(30_000)` ms).
pub(super) fn view_timeout_ms(base: u64, view: u64) -> u64 {
    let steps = view.saturating_sub(1) / 4;
    let shift = steps.min(4) as u32;
    base.saturating_mul(1u64 << shift).min(base.max(30_000))
}

#[derive(Default)]
pub(super) struct Clock {
    scope: Option<Hash>,
    /// Highest wish or report seen from each member (for cumulative echo/entry).
    words: BTreeMap<u32, ViewWord>,
    /// Per-view signed status reports `(view, member) -> ViewWord`, kept separate
    /// from `words` so a member's `r + 1` (`report: None`) wish never overwrites
    /// its signed view-`r` report during the `3Δ` leader collection window.
    reports: BTreeMap<(u64, u32), ViewWord>,
    entered: (u64, u64),
    sent: Option<u64>,
    awake: bool,
}

// Each signer contributes once to every lower candidate. Strict on both
// thresholds, even with unrepresented stake or totals near u64::MAX.
fn levels(w: &Weights, words: &BTreeMap<u32, ViewWord>) -> (u64, u64) {
    let mut by_view = BTreeMap::<u64, u128>::new();
    for (&i, s) in words {
        *by_view.entry(s.view).or_default() += u128::from(w.of.get(i as usize).copied().unwrap_or(0));
    }
    let (mut sum, mut echo, mut enter) = (0, 0, 0);
    for (view, weight) in by_view.into_iter().rev() {
        sum += 3 * weight;
        if sum > u128::from(w.total) { echo = echo.max(view); }
        if sum > 2 * u128::from(w.total) { enter = view; break; }
    }
    (echo, enter)
}

impl Clock {
    fn reset(&mut self, c: &Common, number: u64) -> Option<Hash> {
        let k = c.chain.as_ref()?;
        if c.manifest.two_gear.is_none() || k.voting()? != number || k.done() < number || !c.numbered(number) { return None; }
        let tag = scope(c, number)?;
        if self.scope != Some(tag) { *self = Self { scope: Some(tag), ..Self::default() }; }
        Some(tag)
    }

    pub(super) fn wake(&mut self, c: &Common, number: u64, producer: u32, sig: &str) {
        let Some(domain) = self.reset(c, number) else { return };
        if self.awake { return; }
        if let Some(pk) = c.chain.as_ref().and_then(|k| k.producer_keys().get(producer as usize))
            && decode_hex_exact("wake", sig).is_ok_and(|s| signed_by(pk, &wake_digest(&domain), &s)) {
            self.awake = true;
        }
    }

    pub(super) fn demand(&mut self, c: &Common, number: u64, producer: u32, key: &SigningKey) -> Effects {
        let Some(domain) = self.reset(c, number) else { return vec![] };
        if self.sent.is_some_and(|at| c.now_ms.saturating_sub(at) < c.retry_ms()) { return vec![]; }
        self.sent = Some(c.now_ms);
        let signature_hex = hex::encode(key.sign(&wake_digest(&domain)).to_bytes());
        vec![to_all(BroadcastTarget::AllCommittee, WireMsg::WakeView { number, producer, signature_hex })]
    }

    fn put(&mut self, w: ViewWord) {
        if w.report.is_some() && w.view >= self.entered.0 {
            let key = (w.view, w.member);
            if !self.reports.contains_key(&key) {
                let mut views: Vec<u64> = self.reports.keys().filter(|&&(_, m)| m == w.member).map(|&(v, _)| v).collect();
                if views.len() < MAX_BUFFERED_REPORT_VIEWS {
                    self.reports.insert(key, w.clone());
                } else if let Some(&highest) = views.iter().max() && w.view < highest {
                    views.clear();
                    self.reports.remove(&(highest, w.member));
                    self.reports.insert(key, w.clone());
                }
            }
        }
        let newer = self.words.get(&w.member).is_none_or(|old| old.view < w.view ||
            old.view == w.view && old.report.is_none() && w.report.is_some());
        if newer { self.words.insert(w.member, w); }
    }

    fn enter(&mut self, view: u64, now: u64) {
        if view > self.entered.0 {
            self.entered = (view, now);
            self.reports.retain(|&(v, _), _| v >= view);
        }
    }

    pub(super) fn hear(&mut self, c: &Common, from: PeerId, word: ViewWord) -> Effects {
        let number = word.number;
        let Some(tag) = self.reset(c, number) else { return vec![] };
        if from != PeerId::Committee(word.member) || !signed(&tag, &word, &c.roster) { return vec![]; }
        let mut out = vec![];
        if let Some(r) = &word.report {
            let k = c.chain.as_ref().unwrap();
            if k.view_path(number, r.tip).is_none() {
                out.push(send(from, WireMsg::FetchViewPath { number, tip: r.tip }));
            }
            if let Some((tip, raw)) = &r.prior {
                let certified = Common::lock_of(raw).is_ok_and(|p|
                    p.ballot.phase == Phase::Prevote
                        && p.ballot.lane.seq == number
                        && p.ballot.lane.round < word.view
                        && c.com.certified(&p).is_ok()
                        && k.any(tip).is_some_and(|x| x.batch == p.ballot.batch));
                let have = if certified { k.view_path_certified(number, *tip) } else { k.view_path(number, *tip) };
                if have.is_none() {
                    out.push(send(from, WireMsg::FetchViewPath { number, tip: *tip }));
                }
            }
        }
        self.put(word);
        let (echo, enter) = levels(&c.weighed_then(number).unwrap(), &self.words);
        self.awake |= echo > 0;
        self.enter(enter, c.now_ms);
        out
    }

    /// A crash cannot lower the wish or change a report already sent.
    /// Never extend a deadline on an equal wish, duplicate wake or report.
    pub(super) fn tick(&mut self, c: &Common, wal: &mut Wal, said: &mut ReplayState, member: u32, key: &SigningKey) -> Result<Effects, String> {
        let Some(k) = &c.chain else { return Ok(vec![]) };
        let Some(number) = k.voting() else { return Ok(vec![]) };
        let Some(tag) = self.reset(c, number) else { return Ok(vec![]) };
        if number < said.committee_floor.0 || c.roster.get(member as usize) != Some(&key.verifying_key().to_bytes()) { return Ok(vec![]); }
        let prior = said.views.get(&number);
        if !self.awake && prior.is_none() && k.polka().is_none() && k.next_seq() == number { return Ok(vec![]); }
        // Older binaries used slots as ballot rounds. Preserve their
        // high water mark when a rolling upgrade finds an open instance.
        let mut floor = said.committee_stands.get(&number).filter(|_| prior.is_none())
            .and_then(|s| s.prevoted.max(s.locked.map(|x| x.0))).unwrap_or(0).saturating_add(1);
        if let Some(word) = prior {
            floor = word.view;
            if signed(&tag, word, &c.roster) {
                self.put(word.clone());
            } else {
                // A conviction changed the table. No second report of a
                // view, and no stale signatures counted on the new table.
                floor = floor.saturating_add(1);
            }
        }
        let base_timeout = c.manifest.two_gear.unwrap().fast_timeout_ms;
        let weights = c.weighed_then(number).unwrap();
        let (echo, enter) = levels(&weights, &self.words);
        self.enter(enter, c.now_ms);
        let (r, began) = self.entered;
        let timeout = view_timeout_ms(base_timeout, r);
        let expired = r > 0 && c.now_ms.saturating_sub(began) >= timeout;
        let view = floor.max(echo).max(r.saturating_add(u64::from(expired)));
        let complete = k.polka().filter(|(p, b)| p.ballot.lane.round < view
            && k.view_path(number, b.header.root()).is_some());
        // A precommitter (or a seat holding a persisted prevote certificate)
        // must never report itself unlocked if it lost the corresponding
        // certificate or the value. Still emit a `report: None` wish so WISH
        // entry sync progresses, and throttle chain fetches.
        let locked_round = said.committee_stands.get(&number).and_then(|s| s.locked).map(|(round, _)| round);
        let prevote_cert = said.certificates.get(&(number, Phase::Prevote)).map(|(round, _)| *round);
        let precommit_cert = said.certificates.get(&(number, Phase::Precommit)).map(|(round, _)| *round);
        let must_have = locked_round.into_iter().chain(prevote_cert).chain(precommit_cert).max();
        let needs_lock_path = must_have.is_some_and(|need| complete.is_none_or(|(p, _)| p.ballot.lane.round < need));
        let want_report = view == r && !needs_lock_path;
        let old = self.words.get(&member);
        let fresh = old.is_none_or(|w| w.view < view || want_report && w.report.is_none());
        let word = if fresh {
            let report = if want_report {
                let prior = match complete {
                    Some((p, b)) => Some((b.header.root(), hex::encode(encode_blind_cert(p)?))),
                    None => None,
                };
                Some(ViewReport { tip: k.tip().root(), prior })
            } else { None };
            let mut w = ViewWord { number, member, view, report, signature_hex: String::new() };
            w.signature_hex = hex::encode(key.sign(&word_digest(&tag, &w)).to_bytes());
            let record = WalRecord::ViewStatement(w.clone());
            wal.append(&record).map_err(|e| e.to_string())?;
            said.apply(&record);
            self.put(w.clone());
            w
        } else {
            if self.sent.is_some_and(|at| c.now_ms.saturating_sub(at) < c.retry_ms()) { return Ok(vec![]); }
            old.unwrap().clone()
        };
        self.sent = Some(c.now_ms);
        let mut out = c.announce(WireMsg::Wish { word });
        if needs_lock_path {
            out.extend(c.ask_chain(None).map(|m| send(c.maker(c.now_ms / c.retry_ms()), m)));
        }
        Ok(out)
    }

    /// Whether a quorum has wished for a later view of `number` than `round`: nobody votes in that one any more.
    pub(super) fn has_left(&self, c: &Common, number: u64, round: u64) -> bool {
        self.entered.0 > round && self.scope.is_some() && self.scope == scope(c, number)
    }

    pub(super) fn voting(&self, c: &Common, said: &ReplayState, number: u64, round: u64) -> bool {
        self.entered.0 == round && self.scope.is_some() && self.scope == scope(c, number)
            && said.views.get(&number).is_some_and(|w| w.view == round && w.report.is_some())
    }

    pub(super) fn offer(&self, c: &Common, number: u64, key: &SigningKey) -> Option<Offer> {
        let (view, at) = self.entered;
        let k = c.chain.as_ref()?;
        let first = u32::try_from(view.checked_sub(1)?).ok()?;
        if self.scope != scope(c, number) || k.scheduled(number, first)? != key.verifying_key().to_bytes() { return None; }
        let weights = c.weighed_then(number)?;
        let reports: Vec<_> = self.reports.range((view, 0)..=(view, u32::MAX))
            .map(|(_, w)| w)
            .filter(|w| w.number == number && w.view == view && w.report.is_some() && checked_report(c, w).is_ok())
            .cloned()
            .collect();
        let total: u128 = reports.iter().map(|w| u128::from(weights.of[w.member as usize])).sum();
        // The view timeout budgets twelve one-way deliveries and grows with
        // the view number so slow links still lock; scale the leader's quarter
        // collection window with the same view timeout.
        let window = view_timeout_ms(c.manifest.two_gear?.fast_timeout_ms, view).div_ceil(4);
        if !collected(total, weights.total, c.now_ms.saturating_sub(at), window) { return None; }
        let (tip, polka) = choose(c, number, view, &reports).ok()?;
        Some(Offer { view, tip, polka, reports })
    }
}

fn collected(weight: u128, total: u64, elapsed: u64, window: u64) -> bool {
    let total = u128::from(total);
    3 * weight > 2 * total && (weight == total || elapsed >= window)
}

pub(super) struct Offer {
    pub view: u64,
    pub tip: Option<Root>,
    pub polka: Option<BlindCert>,
    pub reports: Vec<ViewWord>,
}

pub(super) fn prove(c: &Common, number: u64, round: u64, block: Root, reports: Vec<ViewWord>, key: &SigningKey) -> Result<ViewProof, String> {
    let tag = scope(c, number).ok_or("missing voting boundary")?;
    let signature_hex = hex::encode(key.sign(&proposal_digest(&tag, round, block, &reports)).to_bytes());
    Ok(ViewProof { reports, signature_hex })
}

/// Prefer a certified prevote polka carried in a `Wish` report before
/// `Clock::hear` so a producer or member that never received `PolkaReached`
/// before an L1 conviction clears `doubt` on the polka'd block and can offer
/// or adopt it in the next view.
pub(super) fn prefer_report(c: &mut Common, word: &ViewWord) -> Result<(), String> {
    let Some((root, raw)) = word.report.as_ref().and_then(|r| r.prior.as_ref()) else { return Ok(()) };
    let Ok(p) = Common::lock_of(raw) else { return Ok(()) };
    let b = &p.ballot;
    if b.phase != Phase::Prevote || b.lane.seq != word.number || b.lane.round >= word.view || c.com.certified(&p).is_err() {
        return Ok(());
    }
    if let Some(k) = &mut c.chain
        && k.voting() == Some(word.number)
        && k.any(root).is_some_and(|x| x.batch == b.batch)
    {
        let _ = k.prefer(&p)?;
    }
    Ok(())
}

fn checked_report(c: &Common, w: &ViewWord) -> Result<(Vec<Root>, Option<(Root, BlindCert)>), Vec<Root>> {
    let k = c.chain.as_ref().ok_or_else(Vec::new)?;
    let r = w.report.as_ref().ok_or_else(Vec::new)?;
    let path = k.view_path(w.number, r.tip).ok_or_else(|| vec![r.tip])?;
    if path.iter().any(|root| k.any(root).is_none_or(|b| b.fast_view.is_some())) { return Err(vec![]); }
    let prior = if let Some((root, raw)) = &r.prior {
        let p = Common::lock_of(raw).map_err(|_| vec![])?;
        let b = &p.ballot;
        if b.phase != Phase::Prevote || b.lane.seq != w.number || b.lane.round >= w.view || c.com.certified(&p).is_err() {
            return Err(vec![]);
        }
        k.view_path_certified(w.number, *root).ok_or_else(|| vec![*root])?;
        if k.any(root).is_none_or(|x| x.batch != b.batch) { return Err(vec![]); }
        Some((*root, p))
    } else { None };
    Ok((path, prior))
}

/// Give priority to the highest complete polka. Otherwise extend the
/// longest prefix with >1/3 support to a full reported lottery tip. The
/// hash tie break is independent of report arrival order and local tip.
fn choose(c: &Common, number: u64, view: u64, reports: &[ViewWord]) -> Result<(Option<Root>, Option<BlindCert>), Vec<Root>> {
    let w = c.weighed_then(number).ok_or_else(Vec::new)?;
    let tag = scope(c, number).ok_or_else(Vec::new)?;
    if reports.len() > c.roster.len() { return Err(vec![]); }
    let mut voters = BTreeSet::new();
    let mut support = BTreeMap::<Root, u128>::new();
    let mut paths = vec![];
    let mut highest: Option<(Root, BlindCert)> = None;
    for word in reports {
        if (number, view) != (word.number, word.view) || !voters.insert(word.member) || !signed(&tag, word, &c.roster) {
            return Err(vec![]);
        }
        let (path, prior) = checked_report(c, word)?;
        if let Some((root, p)) = prior && highest.as_ref().is_none_or(|(_, h)| p.ballot.lane.round > h.ballot.lane.round) {
            highest = Some((root, p));
        }
        for root in &path { *support.entry(*root).or_default() += u128::from(w.of[word.member as usize]); }
        paths.push(path);
    }
    if !w.reached(&voters) { return Err(vec![]); }
    if let Some((root, p)) = highest { return Ok((Some(root), Some(p))); }
    let anchor = paths.iter().flat_map(|p| p.iter().copied().enumerate())
        .filter(|(_, r)| 3 * support[r] > u128::from(w.total)).max();
    let tip = paths.iter().filter(|p| anchor.is_none_or(|(i, r)| p.get(i) == Some(&r)))
        .filter_map(|p| Some((p.len(), *p.last()?))).max().map(|x| x.1);
    Ok((tip, None))
}

pub(super) fn verify_offer(c: &Common, number: u64, round: u64, b: &Block, polka: Option<&BlindCert>, proof: &ViewProof) -> Result<(), Vec<Root>> {
    let k = c.chain.as_ref().ok_or_else(Vec::new)?;
    let view = u32::try_from(round.checked_sub(1).ok_or_else(Vec::new)?).map_err(|_| vec![])?;
    let leader = k.scheduled(number, view).ok_or_else(Vec::new)?;
    let root = b.header.root();
    let tag = scope(c, number).ok_or_else(Vec::new)?;
    if proof.reports.len() > c.roster.len() || !decode_hex_exact("view leader", &proof.signature_hex)
        .is_ok_and(|sig| signed_by(&leader, &proposal_digest(&tag, round, root, &proof.reports), &sig)) {
        return Err(vec![]);
    }
    let (tip, highest) = choose(c, number, round, &proof.reports)?;
    let matches = match tip {
        Some(tip) => tip == root,
        None => b.seq == number && b.fast_view == Some(view) && b.producer == leader,
    };
    if !matches || highest.as_ref().map(|p| p.ballot) != polka.map(|p| p.ballot) { return Err(vec![]); }
    Ok(())
}

/// Return checked data even when this is a scheduled candidate held off
/// the lottery chain. Old wishes also elicit the actual lock, not a vote.
pub(super) fn serve(c: &Common, to: PeerId, number: u64, tip: Root) -> Result<Effects, String> {
    let Some(k) = &c.chain else { return Ok(vec![]) };
    let Some(path) = k.view_path(number, tip) else { return Ok(vec![]) };
    let mut out = vec![];
    for chunk in path.chunks(super::KEPT) {
        let blocks_hex = chunk.iter().filter_map(|r| k.whole(r)).map(|b| hex::encode(b.to_bytes())).collect();
        out.push(send(to, WireMsg::ChainBlocks { blocks_hex, locks_hex: vec![], begins: false }));
    }
    if let Some(first) = path.first().and_then(|r| k.any(r))
        && let Some(body) = c.bodies.as_ref().and_then(|all| all.get(&first.batch)) {
        out.push(send(to, WireMsg::BatchBody { body: body.to_wire() }));
    }
    Ok(out)
}

pub(super) fn decision(c: &Common, to: PeerId, number: u64) -> Result<Effects, String> {
    let Some(k) = &c.chain else { return Ok(vec![]) };
    let Some((lock, _)) = k.lock_of(number) else { return Ok(vec![]) };
    let Some(root) = k.of_batch(&lock.ballot.batch) else { return Ok(vec![]) };
    let Some(block) = k.whole(&root) else { return Ok(vec![]) };
    let mut out = if block.seq == number { vec![] } else { serve(c, to, number, root)? };
    let body = c.bodies.as_ref().and_then(|all| all.get(&block.batch)).map(|b| b.to_wire());
    out.push(send(to, WireMsg::LockedBlock { lock_cert_hex: hex::encode(encode_blind_cert(&lock)?), block_hex: hex::encode(block.to_bytes()), body }));
    Ok(out)
}

#[cfg(test)]
pub(super) fn sign_word(c: &Common, number: u64, member: u32, view: u64, report: Option<ViewReport>, key: &SigningKey) -> ViewWord {
    let tag = scope(c, number).expect("voting boundary");
    let mut w = ViewWord { number, member, view, report, signature_hex: String::new() };
    w.signature_hex = hex::encode(key.sign(&word_digest(&tag, &w)).to_bytes());
    w
}

#[cfg(test)]
pub(super) fn synth_l1(c: &Common, genesis: u64, slot: u64) -> crate::l1::L1VaultSnapshot {
    use crate::l1::{BridgeHandoffWire, EpochTable, L1VaultSnapshot, Stake, Voter};
    let prods = c.manifest.producers.as_ref().expect("producers");
    let table = prods.stakes().expect("stakes");
    let root_words = table.root();
    let total = table.total();
    let mut stakers = Vec::new();
    let mut voters = Vec::new();
    for (i, p) in prods.list.iter().enumerate() {
        let key: [u8; 32] = decode_hex_exact("producer", &p.ed25519_pubkey_hex).expect("pk");
        let vrf_bytes: [u8; 32] = decode_hex_exact("vrf", &p.vrf_pubkey_hex).expect("vrf");
        let vrf = std::array::from_fn(|j| u64::from_le_bytes(vrf_bytes[8 * j..8 * j + 8].try_into().unwrap()));
        stakers.push(Stake { key, vrf, bonded: p.stake, place: i as u32 });
        voters.push(Voter { key, weights: vec![(0, p.stake)] });
        if let Some(&member_pk) = c.roster.get(i) && member_pk != key {
            voters.push(Voter { key: member_pk, weights: vec![(0, p.stake)] });
        }
    }
    let table_root: [u8; 32] = root_words.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>().try_into().unwrap();
    L1VaultSnapshot {
        slot,
        vault_lamports: 1_000_000_000,
        rent_exempt_minimum: 0,
        roster: BridgeHandoffWire::from_handoff(&c.manifest.handoff().expect("handoff")),
        state: c.genesis.ledger.commitment().to_vec(),
        trail: [0; 32],
        seq: 0,
        settled: vec![],
        deposits_total_count: 0,
        inbox: 0,
        inbox_chain: [0; 32],
        lease_slots: 3_000,
        allow_forced_public_tx: false,
        log_seq: 0,
        genesis,
        slot_len: 1,
        tip_hex: String::new(),
        density: 0,
        min_bond: 0,
        staked: total,
        stakers,
        tables: vec![EpochTable { epoch: 0, root: root_words, total, left: total }],
        stood: vec![],
        voters,
        certified: None,
        staker: [0; 32],
        table_root,
        bonded: 0,
        unbonding: 0,
        release_slot: 0,
        convicted: false,
        wind_slots: 0,
        window: 100,
        last_settled_slot: genesis,
        last_inbox_progress_slot: genesis,
        last_ref: 0,
        force_slots: 0,
        final_slot: 0,
        final_total: 0,
        vault_epoch: 0,
        frozen: false,
        reclaimed: 0,
        escaped: 0,
        execution: c.execution,
        dregg_supply: 0,
        finder_dregg: 0,
        pending_deposits: vec![],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn weighted_echo_entry_and_collection_have_distinct_thresholds() {
        let of = Weights { total: 100, of: vec![30, 25, 20, 15, 10], before: vec![] };
        let mut words = BTreeMap::new();
        for (member, view, expected) in [(0, 90, (0, 0)), (1, 3, (3, 0)), (2, 2, (3, 2))] {
            words.insert(member, ViewWord { number: 0, member, view, report: None, signature_hex: String::new() });
            assert_eq!(levels(&of, &words), expected);
        }
        let mut clock = Clock::default();
        clock.enter(2, 10);
        clock.enter(2, 999);
        clock.enter(1, 1000);
        assert_eq!(clock.entered, (2, 10));
        assert!(!collected(70, 100, 299, 300));
        assert!(collected(75, 100, 300, 300));
        assert!(collected(100, 100, 0, 300));
        assert!(!collected(2, 3, 500, 300));
    }

    #[test]
    fn higher_wish_never_overwrites_view_report_and_reordered_reports_survive() {
        let mut clock = Clock::default();
        clock.enter(2, 100);
        let r2_m0 = ViewWord {
            number: 0, member: 0, view: 2,
            report: Some(ViewReport { tip: [1; 4], prior: None }),
            signature_hex: "aa".into(),
        };
        let w3_m0 = ViewWord {
            number: 0, member: 0, view: 3, report: None, signature_hex: "bb".into(),
        };
        // Normal order: report for view 2 arrives, then wish for view 3 (report: None).
        clock.put(r2_m0.clone());
        clock.put(w3_m0.clone());
        assert_eq!(clock.words.get(&0), Some(&w3_m0));
        assert_eq!(clock.reports.get(&(2, 0)), Some(&r2_m0));

        // Reordered: wish for view 3 arrives first, then report for view 2 arrives later.
        let r2_m1 = ViewWord {
            number: 0, member: 1, view: 2,
            report: Some(ViewReport { tip: [2; 4], prior: None }),
            signature_hex: "cc".into(),
        };
        let w3_m1 = ViewWord {
            number: 0, member: 1, view: 3, report: None, signature_hex: "dd".into(),
        };
        clock.put(w3_m1.clone());
        clock.put(r2_m1.clone());
        assert_eq!(clock.words.get(&1), Some(&w3_m1));
        assert_eq!(clock.reports.get(&(2, 1)), Some(&r2_m1));

        // Entering view 3 prunes view-2 reports while retaining view-3 reports.
        let r3_m1 = ViewWord {
            number: 0, member: 1, view: 3,
            report: Some(ViewReport { tip: [3; 4], prior: None }),
            signature_hex: "ee".into(),
        };
        clock.put(r3_m1.clone());
        clock.enter(3, 500);
        assert!(clock.reports.get(&(2, 0)).is_none());
        assert!(clock.reports.get(&(2, 1)).is_none());
        assert_eq!(clock.reports.get(&(3, 1)), Some(&r3_m1));

        // Byzantine member spamming huge view numbers cannot evict the current view's report.
        for v in 100..120u64 {
            clock.put(ViewWord {
                number: 0, member: 2, view: v,
                report: Some(ViewReport { tip: [9; 4], prior: None }),
                signature_hex: "ff".into(),
            });
        }
        let r3_m2 = ViewWord {
            number: 0, member: 2, view: 3,
            report: Some(ViewReport { tip: [4; 4], prior: None }),
            signature_hex: "11".into(),
        };
        clock.put(r3_m2.clone());
        assert_eq!(clock.reports.get(&(3, 2)), Some(&r3_m2));
        assert!(clock.reports.keys().filter(|&&(_, m)| m == 2).count() <= MAX_BUFFERED_REPORT_VIEWS);

        // View timeout stays at base for views 1..=4, then doubles every 4 views up to cap.
        assert_eq!(view_timeout_ms(1_200, 1), 1_200);
        assert_eq!(view_timeout_ms(1_200, 4), 1_200);
        assert_eq!(view_timeout_ms(1_200, 5), 2_400);
        assert_eq!(view_timeout_ms(1_200, 9), 4_800);
        assert_eq!(view_timeout_ms(1_200, 13), 9_600);
        assert_eq!(view_timeout_ms(1_200, 17), 19_200);
        assert_eq!(view_timeout_ms(1_200, 100), 19_200);
        assert_eq!(view_timeout_ms(5_000, 17), 30_000);
        assert_eq!(view_timeout_ms(40_000, 1), 40_000);
    }
}
