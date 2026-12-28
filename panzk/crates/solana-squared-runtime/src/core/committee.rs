// SPDX-License-Identifier: AGPL-3.0-or-later
//! A member of the committee. It has its own two secrets: the Ed25519 key that signs headers, and the seed of its votes and ticket keys.
//!
//! It answers a message it answered before with the same bytes, from its log: the network may lose any answer. And it signs nothing new
//! before the log has it. A vote that did not reach the disk is taken back; a release that did not is kept and written again,
//! because the keys it is of are erased.
//!
//! Its keys are of one epoch at a time. It makes those of the next while this one runs, signs nothing of a number that is another epoch's, and signs the entry that ends its own only when it has the last
//! batch's header and sees that L1 settled that one (Lean `CommitteeHandover.Keeps`). What it missed while it was away [`crate::terms`] says.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::bridge_vault::Handoff;
use dsig_solana_wire::finality::AnchorSeal;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::checked;
use panzk_zkvm::solana_squared::blind_seq::{Ballot, BlindBatch, Member, Phase, StandSnapshot};
use panzk_zkvm::solana_squared::flow_zero_leak::{ZeroLeakSeatSession, ZeroLeakSeatStock};
use panzk_zkvm::solana_squared::focil::FocilInclusionList;
use panzk_zkvm::solana_squared::slot_encrypt::SingleUseTicketColumn;
use crate::slots::windows::{self, REPLENISH_AT, WIDTH, window};
use panzk_zkvm::solana_squared::step::Root;

use super::flow::{Deal, Holding, read_flow};
use super::observer::Follower;
use super::{
    BlindCert, Block, Chain, Common, Digest, Effects, HEADER_BYTES, Header, NodeEffect, PeerId, ReplayState, Strip, Value, Wal, WalRecord, WireMsg, cert_message, digest_of, json,
    keep, lane_of_hex, send, unhex, why,
};
use crate::again::After;
use crate::anchor::{SealWire, SeatQAxSigner, batch_seal, sign_anchor_ed25519_once};
use crate::book::{Admission, DeskState, Env, PublicPart, assemble};
use crate::config::{RoleConfig, load_secret_32};
use crate::durable::forget;
use crate::handover::{self, Above, Closed};
use crate::inclusion::{Given, Heard, Lists};
use crate::inputs::{Inputs, check_opened_part, sealed_part};
use crate::l1_shown::Shown;
use crate::quorum_seat::{self, Part, SeatKeys};
use crate::forced_windows;
use crate::terms::{KeyJob, MadeKeys, secret_file};
use crate::slots;
use crate::tibe::{self, SignedEcho, SignedOmega, SignedZeta, TibeKeys, TibeMemberSecret};
use crate::tickets::{self, Keys, SlabJob, SlabKeys, ticket_of};
use crate::wire::{
    BinReader, MempoolAction, PayloadBytes, Sequencing, decode_availability, decode_blind_batch, decode_blind_cert, decode_settled_step_batch, decode_ticket_key, decode_ticket_release, encode_blind_cert, encode_registration, encode_ticket_key,
    encode_ticket_release, encode_vote,
};

/// Votes in the log before the older ones are dropped from it: while no quorum is there, nothing settles, and no floor rises.
const BALLOTS: u32 = 512;
/// Settled batches that are in the log before it is cut.
const SETTLED: u64 = 32;
/// How often a member sends one list.
const LISTED: u32 = 5;

/// Another seat's key of a ticket that this member was asked for, or asks for by itself.
#[derive(Default)]
struct Asked {
    /// When it first asked that seat, and when last. Zero: it has not yet.
    since_ms: u64,
    last_ms: u64,
    /// The key, once it came.
    key: Option<SingleUseTicketColumn>,
    /// Who asked this member for it.
    by: BTreeSet<PeerId>,
}

/// Active post-lock lattice TIBE extraction held by a committee member until `ζ` consumes and erases `pool_shares`.
struct ActiveTibeExtraction {
    pool: u64,
    batch: BlindBatch,
    pool_shares: Option<Vec<(usize, panzk_zkvm::solana_squared::lattice_tibe::PoolShare)>>,
    omega_wire: Vec<u8>,
    w_digest: Option<[u8; 32]>,
    w: Option<panzk_zkvm::solana_squared::lattice_tibe::Poly>,
    echo_wire: Option<Vec<u8>>,
}

pub(super) struct Seat {
    /// The keys of other seats that this member asks for, by ticket and seat ([`Self::asks_for`]), since a maker of batches asked it for them.
    asked: BTreeMap<(tickets::Ticket, u32), Asked>,
    /// Its place in the roster, and its keys by epoch: of this one and the next, as far as they are made.
    index: u32,
    members: BTreeMap<u64, Member>,
    /// The batch it prevoted last, whose keys go into the layer of its precommit, and what it seals that layer with. A member that
    /// starts again between the two votes has no batch here and sends a bare precommit: the lock then asks it as before.
    proposal: Option<BlindBatch>,
    rounds: Option<panzk_zkvm::solana_squared::round_layer::RoundBook>,
    /// Why it has no round keys in an epoch that has them. Its precommits are bare then, and its operator is told once.
    lacks_rounds: Option<String>,
    /// The file of the first epoch's secret, the epochs that are over for it, the one whose keys are being made, and when it last sent what others may lack.
    first_secret: PathBuf,
    closed: Option<Closed>,
    making: Option<u64>,
    told_ms: u64,
    /// The same of its keys of the slabs of tickets, and whether some of those are being made beside this.
    slabs_ms: u64,
    making_slab: bool,
    /// The first epoch whose secret may still be on its disk.
    forgot: u64,
    key: SigningKey,
    /// What the log says this member did.
    said: ReplayState,
    /// Releases made and not yet in the log.
    unwritten: BTreeMap<u64, WalRecord>,
    /// The same of tickets' keys, by the batch: the context of the locked batch they were made for, and the keys. Making them took them out of `tickets`.
    tickets_unwritten: BTreeMap<u64, ([u8; 32], Vec<u8>)>,
    /// What it gave for the locked batches of the last numbers ([`Seat::open_locked`]), so that who asks again is answered without the batch being read again. The log has all of it.
    unlocked: BTreeMap<u64, Unlocked>,
    /// The proposal, release request and deferred checks often carry identical
    /// bytes. Keep just the last decode, never the result of a stateful check.
    parsed: Option<(PayloadBytes, std::sync::Arc<PublicPart>)>,
    /// What the members want in the next batches, what this one was given for that, and when it last sent it.
    lists: Lists,
    given: Given,
    listed_ms: u64,
    /// The batch of that list, and how often it was sent.
    listed: (u64, u32),
    /// The number after the last that it precommitted: its own state may be some batches behind that.
    next: u64,
    locked: BTreeMap<u64, Locked>,
    /// What shows L1 the claims of the batches it signed and has not seen published. It checked them, so it takes nobody else's.
    shows: BTreeMap<u64, Shown>,
    follows: Follower,
    /// Another committee has the vault, and its secrets are gone.
    over: bool,
    /// The secrets of its seats of slot encryption, by pair. They are taken when their keys are made, and those are written before they are sent.
    slots: windows::Secrets,
    /// Per-member private lattice TIBE key material (`tibe-seat-<member>.key`, zero `.reg` files), cached prep packages, and active post-lock extractions.
    tibe_secret: Option<TibeMemberSecret>,
    tibe_preps: BTreeMap<u64, Vec<u8>>,
    tibe_active: BTreeMap<u64, ActiveTibeExtraction>,
    /// Its keys of the tickets that are used once, and its share of the key that orders of the flow curve are encrypted to.
    tickets: Option<Keys>,
    flow: Option<Holding>,
    flow_file: Option<PathBuf>,
    /// Single-use offline dealer-split preprocessing stock for `(t, N)` zero-leak clearing.
    flow_zl_stock: Option<ZeroLeakSeatStock>,
    flow_zl_file: Option<PathBuf>,
    /// Active `(seq, batch_root, roster, slot_idx, session)` for `(t, N)` zero-depth-leak clamped clearing MPC.
    zero_leak: Option<(u64, Digest, Vec<u16>, u32, ZeroLeakSeatSession)>,
    /// Cached signed replies for idempotent retransmission of zero-leak MPC rounds.
    zero_leak_replies: BTreeMap<(u64, Digest, Vec<u16>, u32, u16), WireMsg>,
    /// Its one-time hash keys by epoch, with which it signs a batch's inputs when the roster has more than 27 seats. They are made and erased with the other keys of the epoch.
    qax: BTreeMap<u64, SeatQAxSigner>,
    /// Its one-time keys for the settlements of a custody vault, or why it has none.
    step: Option<Result<SeatKeys, String>>,
    /// The certified batches still ahead of the vault, including those older than one span. After a restart there are none of those before.
    parts: BTreeMap<u64, Part>,
    /// When it last said its next one.
    step_ms: u64,
    /// Its keys of the windows of L1's clock that sealed entries are of, by the epoch and the first slab of the range; the range whose are being made beside this; when it last looked at them; and
    /// the first epoch whose secret of them may still be on its disk.
    windows: BTreeMap<(u64, u32), forced_windows::Own>,
    making_windows: Option<(u64, u32)>,
    windows_ms: u64,
    windows_forgot: u64,
    /// Votes it was asked for where there are many producers: another block may still come that everybody takes.
    clock: super::wish::Clock,
    calls: Vec<Call>,
    /// The number and the time of its last prevote there.
    voted: Option<(u64, u64)>,
    /// The last block of the chain it holds, and since when that is the last.
    tip: Option<(Root, u64)>,
    /// When it last asked for what the others have, before a vote in an old round.
    asked_ms: u64,
    /// Votes since the log was cut.
    ballots: u32,
}

/// The slots after which a round is an old one. Whoever votes in one may just be back, from a stop or from the other side of a cut.
const OLD: u64 = 32;

/// Only a ready batch can take a prevote. A member that missed a certificate asks for it before the next proposal of this batch.
#[derive(Debug)]
#[must_use]
enum VoteCheck {
    Ready,
    Missing(Vec<Admission>),
}

pub(super) fn fetch_admissions(from: PeerId, lacks: &[Admission]) -> Effects {
    let ask = |(f, k): &Admission| WireMsg::FetchAdmission { floor_hex: hex::encode(f), circuit_hex: hex::encode(k) };
    lacks.iter().map(ask).flat_map(|m| [send(from, m.clone()), super::to_all(super::BroadcastTarget::AllCommittee, m)]).collect()
}

/// Run the batch with the public part `p` on `pre` with nothing opened: whether it can be made at all, and whether each order that it sums waits then. What it answers with is the certificates that this
/// node lacks to say so: a payment may need one that it missed, and it asks for those.
pub(super) fn check_unopened(env: &mut Env, pre: &DeskState, p: &PublicPart) -> Result<Vec<Admission>, String> {
    let run = assemble(env, pre, p, &[], false);
    if run.is_err() && p.items.iter().any(|i| matches!(i.action, MempoolAction::TreasuryPay { .. })) {
        let lacks = env.lacks(&pre.admitted)?;
        if !lacks.is_empty() {
            checked::none_waits()?;
            return Ok(lacks);
        }
    }
    let unopened = run?;
    let waits = |i: &u32| unopened.results.get(*i as usize).is_some_and(|r| r.as_ref().is_ok_and(|v| v["waits"] == true));
    if let Some(i) = p.flow_items.iter().find(|i| !waits(i)) {
        return Err(format!("item {i} is summed, and the state before batch {} does not take it as an order that waits", pre.seq));
    }
    checked::none_waits()?;
    Ok(vec![])
}

/// A block that somebody asks for votes for.
struct Call {
    from: Vec<PeerId>,
    number: u64,
    round: u64,
    /// The roots of its header and its batch.
    block: Root,
    batch: Digest,
    /// The slot it was made in, the first round for it.
    slot: u64,
    polka: Option<BlindCert>,
    at_ms: u64,
}

/// What a member gives of what a locked batch has sealed: its share of the sum of the batch's orders with the proof of it, where its seat has a key for that, its keys of the tickets of the batch's
/// envelopes, and its signature of the batch's inputs (`AnchorVote::to_bytes`), by which it answers for having given.
#[derive(Clone, Default)]
struct Gave {
    flow: Option<(Vec<u8>, Option<Vec<u8>>)>,
    tickets: Option<Vec<u8>>,
    seal: Option<Vec<u8>>,
}

/// What a member gave for the batch with this root, once it was locked.
#[derive(Clone)]
struct Unlocked {
    root: Digest,
    gave: Gave,
}

/// A locked batch, as the next one is checked by it.
#[derive(Clone)]
struct Locked {
    root: Digest,
    pair: u32,
    /// Who holds the next number's tickets.
    holders: Vec<[u8; 32]>,
}

/// Whether a block of number `to` may be locked with the number `number`: all after that one are empty.
fn is_bare(k: &Chain, number: u64, to: u64) -> bool {
    // A block with orders on one that is certified and whose lock this member has not seen is of a later number: the lock of this one is not of it.
    k.floor() <= number || (number + 1..=to).all(|n| k.empty_at(n).is_some())
}

/// Whether the chain `k` goes on after the block of number `seq`, so that a lock could have more of it.
fn goes_on(k: &Chain, number: u64, seq: u64) -> bool {
    seq + 1 < k.next_seq() && is_bare(k, number, seq + 1)
}

/// Whether `round` is an old one by L1's clock.
fn is_old(k: &Chain, l1_slot: u64, round: u64) -> bool {
    k.slot(l1_slot).is_none_or(|now| now > round + OLD)
}

/// The member's keys of `epoch`: without them it says nothing there.
fn own(members: &mut BTreeMap<u64, Member>, epoch: u64) -> Result<&mut Member, String> {
    members.get_mut(&epoch).ok_or_else(|| format!("this member has no keys of epoch {epoch}"))
}

impl Seat {
    pub(super) fn open(c: &mut Common, cfg: &RoleConfig, index: u32, key: SigningKey, said: ReplayState) -> Result<Self, String> {
        // Who was given its seat later may not have the state yet that says so. It is the state's to say in which epochs it is a member, and it says nothing in the others.
        let first = c.env.members.get(index as usize) == Some(&key.verifying_key().to_bytes());
        let dynamic_outside = cfg.outside && c.terms.is_some() && (index as usize) < dsig_solana_wire::bridge_vault::MAX_MEMBERS;
        if !(first || dynamic_outside) {
            return Err("the key is not the member's in the roster".into());
        }
        let first_secret = match &cfg.member_master_seed_file {
            Some(f) => f.clone(),
            None if first => return Err("committee role requires member_master_seed_file".into()),
            None => secret_file(&c.dir, 0),
        };
        let state = c.newest_snapshot().clone();
        c.advance(&state)?;
        let closed = c.terms.is_some().then(|| Closed::open(&c.dir)).transpose()?;
        let mut seat = Seat {
            index, members: BTreeMap::new(), proposal: None, rounds: None, lacks_rounds: None, first_secret, closed, over: false, making: None, told_ms: 0, slabs_ms: 0, making_slab: false, asked: BTreeMap::new(), forgot: 0, key, said, unwritten: BTreeMap::new(), tickets_unwritten: BTreeMap::new(), unlocked: BTreeMap::new(), parsed: None, lists: Lists::default(), given: Given::default(), listed_ms: 0, listed: (0, 0), next: 0, locked: BTreeMap::new(),
            shows: BTreeMap::new(), follows: Follower::default(), slots: windows::Secrets::default(), tibe_secret: None, tibe_preps: BTreeMap::new(), tibe_active: BTreeMap::new(), tickets: None, flow: None, flow_file: None, flow_zl_stock: None, flow_zl_file: None, zero_leak: None, zero_leak_replies: BTreeMap::new(), qax: BTreeMap::new(), step: None, parts: BTreeMap::new(), step_ms: 0, windows: BTreeMap::new(), making_windows: None, windows_ms: 0, windows_forgot: 0, clock: Default::default(), calls: vec![], voted: None, tip: None, asked_ms: 0, ballots: 0,
        };
        // The keys of the epoch it was in are made before it says anything. An epoch that it closed has no secret any more.
        let now = c.com.roster.epoch;
        if !seat.has_closed(&c.dir, &c.com.roster)? {
            let job = seat.job(c, now);
            if job.secret.exists() {
                let m = job.run()?.take().ok_or("keys that somebody took")?;
                seat.enter(c, m)?;
            } else if first && now == 0 && handover::needs_seed(&c.dir, &c.env.roster) {
                return Err(format!("{}: the secret of this member's keys is not there", job.secret.display()));
            }
        }
        // They are of the first epoch and made of its secret, which is gone once the member has closed that epoch, whatever batch its last checkpoint is of.
        if c.manifest.slot_keys.is_some() && first {
            let mut next = seat.said.committee_floor.1;
            for r in seat.said.committee_releases.values().filter_map(|r| r.slot_key.as_ref()) {
                let gave = slots::decode_slot_keys(r).ok_or("unreadable slot keys in the log")?;
                if let Some(k) = gave.first() { next = next.max(k.0.saturating_add(1)); }
            }
            seat.slots = windows::Secrets::open(&c.dir, next)?;
            let path = seat.first_secret.with_added_extension("slots");
            let separate = c.manifest.slot_keys.as_ref().is_some_and(|s| s.separate_seed);
            if c.slots.is_none() || !seat.first_secret.exists() {
                seat.slots.close()?;
            } else if let Some(keys) = c.slot_keys(next).filter(|k| k.id == 0) {
                let material = zeroize::Zeroizing::new(load_secret_32(if separate { &path } else { &seat.first_secret })?);
                seat.slots.install(keys, index, Some(&material))?;
            }
            if separate && (next >= WIDTH || c.slots.is_none() || !seat.first_secret.exists()) {
                forget(&path).map_err(|e| e.to_string())?;
            }
        }
        if let Some(tibe) = c.tibe.as_ref().filter(|_| first && !seat.has_closed(&c.dir, &c.com.roster).unwrap_or(false)) {
            let keys_dir = seat.first_secret.parent().unwrap_or_else(|| Path::new("."));
            let tibe_path = TibeMemberSecret::file(keys_dir, index);
            if tibe_path.exists() {
                seat.tibe_secret = Some(TibeMemberSecret::load_for(tibe, index, &tibe_path)?);
            }
        }
        // Its keys of the tickets are of the epochs whose secrets it has: whoever starts again in a later one has that one's.
        if c.tickets.is_some() {
            seat.tickets = Some(Keys::new(index, &seat.said.ggm_used).with_owners(&seat.said.ggm_owners));
            // The manifest's are its own, or it does not start. Those of later slabs are made when it runs.
            if let Some(t) = c.tickets.as_ref().filter(|_| seat.first_secret.exists() && first) {
                seat.tickets = Some(Keys::open(&t.first(), &c.env.roster, index, &load_secret_32(&seat.first_secret)?, &seat.said.ggm_used)?.with_owners(&seat.said.ggm_owners));
            }
        }
        // Without them it is a member as before, and says that it signs no settlement.
        if c.env.seated.is_some() && first {
            seat.step = Some(cfg.step_key_file.as_ref().ok_or("no step_key_file".to_string()).and_then(|f| SeatKeys::open(f, &c.env.inst)).and_then(|mut k| {
                let named = c.manifest.members[index as usize].step_key_hex == hex::encode(dsig_solana_wire::claim_run::bytes(&k.vk(0)));
                named.then_some(k).ok_or_else(|| "step_key_file has another key than the manifest names".into())
            }));
        }
        // Orders are encrypted to the manifest's key in every epoch, so whoever has a share of it keeps that when the first epoch's secret is gone, and has it again when it starts.
        if let (true, Some(f), Some(pool)) = (first, &cfg.flow_secret_file, c.env.pool.as_ref().filter(|p| p.flow_key.is_some()))
            && (seat.first_secret.exists() || f.exists())
        {
            seat.flow = Some(read_flow(f, index, &Deal::of(pool)?)?);
            seat.flow_file = Some(f.clone());
        }
        if let (true, Some(f), Some(pool)) = (first, &cfg.flow_zl_prep_file, c.env.pool.as_ref().filter(|p| p.zero_leak_clearing))
            && f.exists()
        {
            let raw = std::fs::read(f).map_err(|e| format!("{}: {e}", f.display()))?;
            let mut stock = ZeroLeakSeatStock::from_bytes(&raw).ok_or_else(|| format!("{}: malformed zero-leak preprocessing stock", f.display()))?;
            if u32::from(stock.seat) != index {
                return Err(format!("{}: zero-leak preprocessing stock belongs to seat {}, not {index}", f.display(), stock.seat));
            }
            let expected_reserve = !pool.shielded.on_l1();
            if stock.reserve != expected_reserve {
                return Err(format!("{}: zero-leak preprocessing stock reserve={} differs from venue reserve={expected_reserve}", f.display(), stock.reserve));
            }
            let used_path = zl_used_path(f);
            if used_path.exists() {
                let used_raw = std::fs::read(&used_path).map_err(|e| format!("{}: {e}", used_path.display()))?;
                if used_raw.len() % 32 != 0 {
                    return Err(format!("{}: corrupt zero-leak consumed-slot journal", used_path.display()));
                }
                let tags: BTreeSet<[u8; 32]> = used_raw.chunks_exact(32).map(|c| c.try_into().expect("32 bytes")).collect();
                stock.apply_used_tags(&tags);
            }
            seat.flow_zl_stock = Some(stock);
            seat.flow_zl_file = Some(f.clone());
        }
        if let Some(keys) = c.round_keys.as_ref().filter(|k| first && k.setup.epoch == now) {
            // An entry after this epoch, or this member's own word that it is over: what a stop left of the epoch's secrets goes now.
            let over = c.terms.as_ref().is_some_and(|t| t.last().epoch > now) || seat.has_closed(&c.dir, &c.com.roster)?;
            match super::rounds::book(keys, &seat.first_secret, index, over) {
                Ok(book) => seat.rounds = book,
                // It votes and answers every lock without them, and the others may need it for a quorum.
                Err(e) if !over => seat.lacks_rounds = Some(e),
                Err(e) => return Err(e),
            }
            if let Some(book) = &mut seat.rounds {
                super::rounds::spend(book, &seat.said);
            }
        }
        Ok(seat)
    }

    // --- One epoch after another ---

    fn secret_of(&self, c: &Common, epoch: u64) -> PathBuf {
        if epoch == 0 { self.first_secret.clone() } else { secret_file(&c.dir, epoch) }
    }

    fn job(&self, c: &Common, epoch: u64) -> KeyJob {
        let numbers = if c.terms.is_none() { 0..c.manifest.max_seqs_per_epoch } else { c.env.shares.numbers(epoch) };
        let roster = c.seats.1.roster(&c.env, epoch);
        KeyJob { roster, index: self.index, secret: self.secret_of(c, epoch), numbers, rounds: c.manifest.max_rounds, bits: c.manifest.ticket_bits, seals: c.terms.is_some(), slab: None, window: None, forced: None }
    }

    /// Whether it has its seat in `epoch`, as far as it knows who has them.
    fn sits(&self, c: &Common, epoch: u64) -> bool {
        c.terms.is_none() || c.roster_of(epoch).is_some_and(|r| r.1.get(self.index as usize) == Some(&self.key.verifying_key().to_bytes()))
    }

    /// Whether it has given its word that the epoch of `now` is over. What a stop left of the secret is gone after this.
    fn has_closed(&self, dir: &Path, now: &Handoff) -> Result<bool, String> {
        let secret = if now.epoch == 0 { self.first_secret.clone() } else { secret_file(dir, now.epoch) };
        self.closed.as_ref().map_or(Ok(false), |x| x.next(now, Some(&secret)).map(|n| n.is_some()))
    }

    /// Have the keys `m` and take up where the log says it stands with them.
    fn enter(&mut self, c: &Common, (mut m, seal): (Member, Option<SeatQAxSigner>)) -> Result<(), String> {
        let epoch = m.epoch();
        for (seq, stand) in self.said.committee_stands.iter().filter(|s| c.env.shares.epoch_of(*s.0) == epoch) {
            m.restore_stand(*seq, stand.clone()).map_err(why)?;
        }
        self.members.insert(epoch, m);
        self.qax.extend(seal.map(|s| (epoch, s)));
        Ok(())
    }

    pub(super) fn on_keys(&mut self, c: &Common, keys: &MadeKeys) -> Result<(), String> {
        if keys.is_slab() {
            // They are said at once.
            (self.making_slab, self.slabs_ms) = (false, 0);
            self.tickets.iter_mut().zip(&keys.slab).for_each(|(k, t)| k.put((**t).clone()));
            return Ok(());
        }
        if let Some((first_slab, tree)) = &keys.forced {
            (self.making_windows, self.windows_ms) = (None, 0);
            let secret = self.windows_secret(c, keys.epoch);
            // An epoch that was over before they were made has none any more.
            if secret.exists() {
                let own = forced_windows::Own::new(c.seats.1.roster(&c.env, keys.epoch), self.index, zeroize::Zeroizing::new(load_secret_32(&secret)?), tree.clone())?;
                self.windows.insert((keys.epoch, *first_slab), own);
            }
            return Ok(());
        }
        self.making = self.making.filter(|e| *e != keys.epoch);
        keys.take().map_or(Ok(()), |m| self.enter(c, m))
    }

    /// See to this member's part in the hand-overs: its keys, that the others have them, and its word when an epoch is over.
    fn keep_terms(&mut self, c: &mut Common) -> Result<Effects, String> {
        let state = c.newest_snapshot().clone();
        c.advance(&state)?;
        let Some(t) = &c.terms else { return Ok(vec![]) };
        let mut out = vec![];
        let now = *t.last();
        let on = self.members.split_off(&c.com.roster.epoch);
        std::mem::replace(&mut self.members, on).values_mut().for_each(Member::close);
        self.qax.retain(|e, _| *e >= c.com.roster.epoch);
        // Also of an epoch that ended without it: the others have closed that one, and nobody needs its secret.
        if now.epoch > 0 && self.forgot == 0 { self.slots.close()?; }
        while self.forgot < now.epoch {
            handover::forget_generation(&self.secret_of(c, self.forgot)).map_err(|e| format!("the secret of epoch {}: {e}", self.forgot))?;
            self.forgot += 1;
        }
        // Nor does anything stay that makes a key of a ticket of those epochs (Lean `EpochKeyReplenishment.Retires.erased`).
        if let Some(k) = &mut self.tickets {
            k.forget(now.epoch);
        }
        if self.making.is_none() {
            // Of an epoch that began without it, it makes the keys late; but not of the first, whose keys the manifest has.
            let late = now.epoch > 0 && self.sits(c, now.epoch) && !self.members.contains_key(&now.epoch) && !self.has_closed(&c.dir, &now)?;
            let next = late.then_some(now.epoch).or_else(|| (!self.members.contains_key(&(now.epoch + 1)) && self.sits(c, now.epoch + 1)).then_some(now.epoch + 1));
            if let Some(epoch) = next {
                self.making = Some(epoch);
                out.push(NodeEffect::MakeKeys(Box::new(self.job(c, epoch))));
            }
        }
        if c.now_ms < self.told_ms + 2 * c.retry_ms() {
            return Ok(out);
        }
        self.told_ms = c.now_ms;
        let all = |m: &WireMsg| {
            let to = [super::BroadcastTarget::AllCommittee, super::BroadcastTarget::AllLightClients, super::BroadcastTarget::AllWatchtowers].map(|t| super::to_all(t, m.clone()));
            std::iter::once(send(PeerId::Sequencer, m.clone())).chain(to)
        };
        for (epoch, m) in self.members.iter().filter(|m| *m.0 > 0 && !state.seats.has(*m.0, self.index)) {
            let r = m.register(&c.seats.1.roster(&c.env, *epoch), |b| self.key.sign(b).to_bytes());
            let registration_hex = hex::encode(encode_registration(&r));
            c.hear_keys(&registration_hex)?;
            out.extend(all(&WireMsg::MemberKeys { registration_hex }));
        }
        // Whoever shows L1 the entry may have missed a signature of it that the others had, and nobody signs it for him again once they go by it.
        if let (Some(t), Some(l1)) = (&c.terms, &c.l1) {
            let has = l1.roster.to_handoff()?.epoch;
            if t.last().epoch > has {
                out.extend(all(&WireMsg::Handoffs { steps_hex: hex::encode(t.from(has + 1)) }));
            }
        }
        match self.close(c) {
            Ok(m) => out.extend(m.iter().flat_map(all)),
            Err(e) => out.push(super::alert("hand_over", e)),
        }
        Ok(out)
    }

    /// Say its one-time key for the vault's next epoch, until a batch has brought it.
    fn say_step(&mut self, c: &mut Common) -> Effects {
        let (Some(s), Some(Ok(keys))) = (&c.env.seated, &mut self.step) else { return vec![] };
        if c.now_ms < self.step_ms + 2 * c.retry_ms() {
            return vec![];
        }
        self.step_ms = c.now_ms;
        let now = s.shares.epoch_of(c.newest().seq);
        keys.forget(now.saturating_sub(1));
        if c.newest().seats.has_step(now + 1, self.index) || c.newest().seats.members(&c.env, now + 1).get(self.index as usize) != Some(&self.key.verifying_key().to_bytes()) {
            return vec![];
        }
        let word = quorum_seat::NextKey::sign(&self.key, &c.env.instance, now + 1, self.index, &keys.vk(now + 1));
        let m = WireMsg::StepKey { word_hex: hex::encode(word.to_bytes()) };
        vec![if c.chain.is_some() { super::to_all(super::BroadcastTarget::AllProducers, m) } else { send(PeerId::Sequencer, m) }]
    }

    /// Where its secret of the windows of `epoch` is: the first epoch's beside its other keys, where the network was made.
    fn windows_secret(&self, c: &Common, epoch: u64) -> PathBuf {
        if epoch == 0 { forced_windows::first_secret(&self.first_secret) } else { forced_windows::secret_file(&c.dir, epoch) }
    }

    /// Have its keys of the windows that sealed entries are of: of every epoch of which entries may still be opened, and of the next one once the state says which windows those are. Say its
    /// root of these until a batch has brought it, and make its columns of the windows that come. An epoch's secret goes when no entry of it can come any more or waits.
    fn say_windows(&mut self, c: &mut Common) -> Result<Effects, String> {
        if c.env.seated.is_none() || c.now_ms < self.windows_ms + 2 * c.retry_ms() {
            return Ok(vec![]);
        }
        self.windows_ms = c.now_ms;
        c.knows_newest();
        let now = c.env.seated.as_ref().map_or(0, |s| s.shares.epoch_of(c.newest().seq));
        let next = now + 1;
        let state = c.newest_snapshot().clone();
        // The vault may name an epoch's keys for longer than the ledger is in it.
        let vault = c.l1.as_ref().map_or(0, |l| l.vault_epoch);
        let keeps = |epoch: u64| epoch >= vault || state.seats.keeps_windows(epoch, now);
        self.windows.retain(|at, _| keeps(at.0));
        for epoch in (self.windows_forgot..now).filter(|e| !keeps(*e)) {
            forget(&self.windows_secret(c, epoch)).map_err(|e| format!("the secret of the windows of epoch {epoch}: {e}"))?;
        }
        // What the log has of those opens nothing any more.
        self.said.window_releases.retain(|at, _| keeps(at.0));
        while self.windows_forgot < now && !keeps(self.windows_forgot) {
            self.windows_forgot += 1;
        }
        let (me, key) = (self.index, self.key.verifying_key().to_bytes());
        let seats = &c.newest().seats;
        // The ranges of which others go by its keys, and the last one of the next epoch, of which it says them.
        let mut wants: Vec<(u64, u32)> = c.env.windows.iter().filter(|w| *w.0 <= now)
            .filter_map(|(e, k)| k.as_ref().map(|k| k.keys()).filter(|k| k.seats().any(|i| i == me as usize)).map(|k| (*e, k.first_slab))).collect();
        let sits = seats.members(&c.env, next).get(me as usize) == Some(&key);
        let last = seats.windows_of(next).next_back().map(|w| w.0).filter(|_| sits);
        wants.extend(seats.windows_of(next).filter(|(first, of)| Some(*first) == last || of.contains_key(&me)).map(|(first, _)| (next, first)));
        let mut out = vec![];
        // Of an epoch that has begun it has the secret or no part.
        let lacks = wants.iter().find(|at| !self.windows.contains_key(at) && (at.0 == next || self.windows_secret(c, at.0).exists()));
        if let Some(&(epoch, first_slab)) = lacks.filter(|_| self.making_windows.is_none()) {
            self.making_windows = Some((epoch, first_slab));
            let job = KeyJob { roster: c.newest().seats.roster(&c.env, epoch), secret: self.windows_secret(c, epoch), forced: Some(first_slab), ..self.job(c, epoch) };
            out.push(NodeEffect::MakeKeys(Box::new(job)));
        }
        if let Some((first, own)) = last.and_then(|first| Some((first, self.windows.get(&(next, first))?)))
            && c.newest().seats.windows_of(next).next_back().is_some_and(|w| !w.1.contains_key(&me))
        {
            let word = forced_windows::WindowRoot::sign(&self.key, &c.newest().seats.roster(&c.env, next), me, first, own.root());
            let m = WireMsg::WindowRoot { word_hex: hex::encode(word.to_bytes()) };
            out.push(if c.chain.is_some() { super::to_all(super::BroadcastTarget::AllProducers, m) } else { send(PeerId::Sequencer, m) });
        }
        // Some at a time: the others ask for them.
        const A_TIME: usize = 32;
        let from = forced_windows::window_at(c.l1_slot);
        let mut made = 0;
        let shut: BTreeSet<(u64, u64)> = state.sealed.values().filter(|p| p.piece.is_none()).map(|p| p.at).collect();
        for (epoch, keys) in c.env.windows.iter().filter(|w| *w.0 >= vault || shut.iter().any(|at| at.0 == *w.0)).filter_map(|(e, k)| Some((*e, k.as_ref()?))) {
            let Some(own) = self.windows.get(&(epoch, keys.keys().first_slab)).filter(|_| c.l1_slot != 0 && keys.keys().seats().any(|i| i == me as usize)) else { continue };
            // Those of entries that wait first: after everybody started again nobody else has them.
            let waits = shut.iter().filter(|at| at.0 == epoch).map(|at| at.1);
            for window in waits.chain(from..=from + forced_windows::AHEAD).filter(|w| keys.keys().covers(*w)) {
                if made == A_TIME {
                    break;
                }
                if !c.columns.has((epoch, window), me) {
                    c.columns.put(keys, (epoch, window), &own.column(window)?);
                    made += 1;
                }
            }
        }
        Ok(out)
    }

    /// Have the secrets that its keys of tickets are made of: this epoch's, and the next one's once that is made.
    fn has_secrets(&mut self, c: &mut Common) -> Result<(), String> {
        c.knows_newest();
        let now = c.com.roster.epoch;
        let first = c.env.members.get(self.index as usize) == Some(&self.key.verifying_key().to_bytes());
        for epoch in now..=now + 1 {
            let secret = self.secret_of(c, epoch);
            if self.tickets.as_ref().is_some_and(|k| !k.has(epoch)) && self.sits(c, epoch) && (epoch > 0 || first) && secret.exists() {
                let (roster, secret) = (c.seats.1.roster(&c.env, epoch), load_secret_32(&secret)?);
                self.tickets.iter_mut().for_each(|k| k.enter(&roster, &secret));
            }
        }
        Ok(())
    }

    /// Have this member's keys of every slab of tickets that it knows and has a part in, and say which it has of those that are to be next, until a batch has brought that. Where the newest slab of
    /// the epoch was made without it, it begins another.
    fn keep_slabs(&mut self, c: &mut Common) -> Result<Effects, String> {
        if c.tickets.is_none() || c.now_ms < self.slabs_ms + 2 * c.retry_ms() {
            return Ok(vec![]);
        }
        self.slabs_ms = c.now_ms;
        self.has_secrets(c)?;
        let (Some(t), Some(keys)) = (&c.tickets, &self.tickets) else { return Ok(vec![]) };
        let (mut out, mut lacks) = (vec![], keys.lacks(t));
        for (epoch, slab) in c.newest().seats.wanted_of(&c.env, c.newest().seq, self.index) {
            if !keys.has(epoch) || c.newest().seats.has_slab(slab, self.index) {
                continue;
            }
            let Some(root) = keys.root(epoch, slab) else {
                lacks = lacks.or(Some((epoch, slab)));
                continue;
            };
            let k = SlabKeys::sign(&self.key, &c.seats.1.roster(&c.env, epoch), slab, self.index, t.slab.tickets, root);
            let m = WireMsg::SlabKeys { registration_hex: hex::encode(k.to_bytes()) };
            out.push(if c.chain.is_some() { super::to_all(super::BroadcastTarget::AllProducers, m) } else { send(PeerId::Sequencer, m) });
        }
        out.extend(keys.differs(t).map(|e| super::alert("tickets", e)));
        if let Some((epoch, slab)) = lacks.filter(|_| !self.making_slab) {
            let job = SlabJob::new_for(t, slab, c.seats.1.members(&c.env, epoch).len())?;
            out.push(NodeEffect::MakeKeys(Box::new(KeyJob { slab: Some(job), ..self.job(c, epoch) })));
            self.making_slab = true;
        }
        Ok(out)
    }

    /// Its signature of the next entry, when L1 has settled the epoch's last batch, and that is the one that this member signed or knows by its certificate. Until it does, [`Follower`] asks for it.
    fn close(&mut self, c: &mut Common) -> Result<Option<WireMsg>, String> {
        let Some(next) = c.next_entry().filter(|n| self.sits(c, n.epoch - 1)) else { return Ok(None) };
        let (Some(t), Some(l1), Some(closed)) = (&c.terms, &c.l1, &mut self.closed) else { return Ok(None) };
        let now = *t.last();
        let seq = l1.seq.checked_sub(1).ok_or("an epoch without a batch")?;
        let own = self.said.committee_header_sigs.get(&seq).map(|h| Header::from_bytes(&h.0));
        match own.or_else(|| c.header_at(seq)) {
            Some(h) if h.leaves(&HostKeccak256) == l1.trail => {}
            Some(_) => return Err(format!("L1 says that another batch settled at {seq} than the one this committee certified")),
            None => return Ok(None),
        }
        let secret = if now.epoch == 0 { self.first_secret.clone() } else { secret_file(&c.dir, now.epoch) };
        let above = Above { roster: now, seq: l1.seq, trail: l1.trail };
        handover::prepare(closed, &now, &next, &above, &self.said, &secret)?;
        // What it holds of the epoch in memory goes before it signs, as the files have: each of these is written over when it is dropped.
        self.rounds = None;
        self.proposal = None;
        self.slots.close()?;
        self.tibe_secret = None;
        self.tibe_preps.clear();
        self.tibe_active.clear();
        self.qax.remove(&now.epoch);
        // Nothing of the epoch is to be said any more.
        if let Some(mut m) = self.members.remove(&now.epoch) {
            m.close();
        }
        if let Some(k) = &mut self.tickets {
            k.forget(now.epoch + 1);
        }
        let signature = self.key.sign(&next.to_bytes()).to_bytes();
        if let Some(t) = &mut c.terms {
            t.hear(next.epoch, self.index, signature);
        }
        Ok(Some(WireMsg::HandoffSignature { epoch: next.epoch, member: self.index, signature_hex: hex::encode(signature) }))
    }

    /// L1 has gone to a committee that is not this network's, whether or not this member signed that: no epoch of its own comes any more, and its secrets go, on the disk and here.
    pub(super) fn on_l1(&mut self, c: &Common) -> Result<Effects, String> {
        let (Some(t), Some(l1), Some(closed)) = (&c.terms, &c.l1, &mut self.closed) else { return Ok(vec![]) };
        let (now, next) = (*t.last(), l1.roster.to_handoff()?);
        if self.over || next.instance != now.instance || next.epoch <= now.epoch || c.is_ours(&next) {
            return Ok(vec![]);
        }
        self.members.values_mut().for_each(Member::close);
        self.members.clear();
        self.rounds = None;
        self.proposal = None;
        self.qax.clear();
        self.slots.close()?;
        self.tibe_secret = None;
        self.tibe_preps.clear();
        self.tibe_active.clear();
        self.unwritten.clear();
        (self.tickets, self.flow, self.flow_zl_stock, self.zero_leak) = (None, None, None, None);
        self.zero_leak_replies.clear();
        self.tickets_unwritten.clear();
        self.unlocked.clear();
        self.parsed = None;
        // Until the disk has it, it is tried again. The member may have signed for another committee, which L1 did not take.
        if closed.next(&now, None)?.is_none() {
            closed.close(&now, &next, None)?;
        }
        for epoch in self.forgot..=now.epoch + 1 {
            handover::forget_generation(&self.secret_of(c, epoch)).map_err(|e| format!("the secret of epoch {epoch}: {e}"))?;
        }
        self.windows.clear();
        for epoch in self.windows_forgot..=now.epoch + 1 {
            forget(&self.windows_secret(c, epoch)).map_err(|e| format!("the secret of the windows of epoch {epoch}: {e}"))?;
        }
        if let Some(f) = &self.flow_file {
            forget(f).map_err(|e| format!("the share of the flow key: {e}"))?;
        }
        if let Some(f) = &self.flow_zl_file {
            forget(f).map_err(|e| format!("zero-leak preprocessing stock: {e}"))?;
            let used = zl_used_path(f);
            if used.exists() {
                forget(&used).map_err(|e| format!("zero-leak consumed-slot journal: {e}"))?;
            }
        }
        self.over = true;
        Ok(vec![super::alert("epoch_over", format!("another committee has the vault from epoch {}: this member's secrets are gone", next.epoch))])
    }

    pub(super) fn window_signer(&self) -> &SigningKey { &self.key }

    /// Its keys of windows that its log has.
    #[cfg(test)]
    pub(super) fn window_releases(&self) -> BTreeMap<(u64, u64), Vec<u8>> { self.said.window_releases.clone() }

    fn keep_windows(&mut self, c: &mut Common) -> Result<Effects, String> {
        let Some(first) = c.slots.clone().filter(|_| self.members.contains_key(&c.com.roster.epoch)) else { return Ok(vec![]) };
        if c.now_ms.saturating_sub(c.windows.told) < 4 * c.retry_ms() { return Ok(vec![]); }
        c.windows.told = c.now_ms;
        let mut out = vec![];
        // A signature authenticates the complete ordered set to senders,
        // including its missing seats. Only sign what a batch selected.
        for (&id, active) in &c.windows.active {
            if id >= window(self.slots.next) && c.seats.1.slot_windows.iter().any(|p| p.id == id) {
                let signature_hex = hex::encode(self.key.sign(&active.word).to_bytes());
                out.push(Self::to_makers(c, WireMsg::SlotWindowSignature { id, member: self.index, signature_hex }));
            }
        }
        let id = c.next_window();
        if id > window(u32::MAX) || self.slots.next < (id - 1) * WIDTH + REPLENISH_AT { return Ok(out); }
        for seat in first.seating.of(self.index) {
            let at = (id, seat);
            if let Some(offer) = c.windows.offers.get(&at) {
                out.extend(c.announce(WireMsg::SlotRegistration { offer: offer.clone() }));
            } else if !c.windows.working.contains(&at) {
                if let Some((offer, file)) = windows::Windows::load(&c.dir, id, seat)
                    && let Ok(effects) = c.check_registration(offer, file)
                    && !effects.is_empty() {
                    out.extend(effects);
                    continue;
                }
                let seed = self.slots.seed(id, true)?;
                out.push(c.window_job(windows::Job { first: first.clone(), at, seed: Some(seed), received: None }));
            }
        }
        Ok(out)
    }

    /// A lock can arrive after an outage, skipping pairs. Record the
    /// retired window even for a member that had no seats in it.
    fn slot_floor(&mut self, wal: &mut Wal, next: u32) -> Result<(), String> {
        let (seq, pairs) = self.said.committee_floor;
        if window(next) > window(pairs) {
            let floor = WalRecord::CommitteeFloor { seq, pairs: next };
            wal.append(&floor).map_err(|e| e.to_string())?;
            self.said.apply(&floor);
        }
        if self.slots.next <= WIDTH && next >= WIDTH {
            forget(&self.first_secret.with_added_extension("slots")).map_err(|e| e.to_string())?;
        }
        self.slots.retire(next)
    }

    /// Get the published batches that did not reach this member.
    pub(super) fn tick(&mut self, c: &mut Common, wal: &mut Wal) -> Result<Effects, String> {
        let mut out = self.follows.tick(c, Some(self.index))?;
        if self.over {
            return Ok(out);
        }
        out.extend(self.lacks_rounds.take().map(|e| super::alert("round_keys", format!("this member's precommits open nothing by themselves: {e}"))));
        out.extend(self.keep_terms(c)?);
        out.extend(self.say_step(c));
        out.extend(self.say_windows(c).unwrap_or_else(|e| vec![super::alert("window_keys", e)]));
        out.extend(self.give_windows(c, wal).unwrap_or_else(|e| vec![super::alert("window_keys", e)]));
        out.extend(self.keep_windows(c).unwrap_or_else(|e| vec![super::alert("slot_keys", e)]));
        // What is wrong with its tickets keeps it from no vote.
        out.extend(self.keep_slabs(c).unwrap_or_else(|e| vec![super::alert("tickets", e)]));
        out.extend(self.keep_asked(c));
        self.cut(c, wal)?;
        if c.manifest.two_gear.is_some() {
            self.recover_view(c, wal)?;
            out.extend(self.clock.tick(c, wal, &mut self.said, self.index, &self.key)?);
        }
        out.extend(self.decide(c, wal)?);
        out.extend(self.send_list(c)?);
        Ok(out)
    }

    // --- Another seat's keys of tickets, which a maker of batches says it is not sent ---

    /// Ask the seat `seat` for its key of the ticket `at`, for `by` where somebody asked this member for it. What is here already is given at once.
    fn asks_for(&mut self, c: &Common, by: Option<PeerId>, at: tickets::Ticket, seat: u32) -> Effects {
        const MOST: usize = 256;
        if self.asked.len() >= MOST && !self.asked.contains_key(&(at, seat)) {
            self.asked.pop_first();
        }
        let a = self.asked.entry((at, seat)).or_default();
        a.by.extend(by);
        if let Some(k) = &a.key {
            return by.into_iter().map(|p| send(p, tickets::column_msg(k))).collect();
        }
        if a.last_ms != 0 && c.now_ms < a.last_ms + c.retry_ms() {
            return vec![];
        }
        a.last_ms = c.now_ms.max(1);
        if a.since_ms == 0 {
            a.since_ms = a.last_ms;
        }
        let mut out = vec![send(PeerId::Committee(seat), WireMsg::FetchTicketColumn { slab: at.0, ticket: at.1, of: None })];
        // It asked for long enough. Its word of that stays true, whatever the seat does later ([`tickets::silent_word`]).
        if c.now_ms >= a.since_ms + tickets::SILENT_MS
            && let Some(epoch) = c.tickets.as_ref().and_then(|t| t.name(at)).map(|n| n.epoch)
        {
            let signature_hex = hex::encode(self.key.sign(&tickets::silent_word(&c.env.instance, epoch, at, seat)).to_bytes());
            let m = WireMsg::SeatSilent { slab: at.0, ticket: at.1, seat, member: self.index, signature_hex };
            // To all that make batches: whoever makes the next one brings it.
            out.push(Self::to_makers(c, m));
        }
        out
    }

    /// A seat's key of a ticket came, which this member asked for: whoever asked this member is given it.
    fn hears_key(&mut self, c: &Common, at: tickets::Ticket, column: &[u8]) -> Result<Effects, String> {
        let mut r = BinReader::new(column);
        let k = tickets::read_column(&mut r).filter(|_| r.is_empty()).ok_or("not a ticket's key")?;
        let Some(a) = self.asked.get_mut(&(at, k.member as u32)) else { return Ok(vec![]) };
        if !c.tickets.as_ref().is_some_and(|t| t.is_key(at, &k)) {
            return Err("not a member's key of the ticket".into());
        }
        let out = a.by.iter().map(|p| send(*p, tickets::column_msg(&k))).collect();
        a.key = Some(k);
        Ok(out)
    }

    /// Ask again for the keys that it was asked for and has not, and forget what is old.
    fn keep_asked(&mut self, c: &Common) -> Effects {
        const KEPT_MS: u64 = 120_000;
        self.asked.retain(|_, a| a.since_ms == 0 || c.now_ms < a.since_ms + KEPT_MS);
        let lacking: Vec<_> = self.asked.iter().filter(|a| a.1.key.is_none()).map(|a| *a.0).collect();
        lacking.into_iter().flat_map(|(at, seat)| self.asks_for(c, None, at, seat)).collect()
    }

    // --- What the sequencer is to take in ([`crate::inclusion`]) ---

    /// Keep an action for this member's next list.
    pub(super) fn list_action(&mut self, c: &Common, action: MempoolAction) -> Result<Value, String> {
        if self.over || !self.sits(c, c.com.roster.epoch) {
            return Err("this member seals no inputs now: where there are many producers, send it to another".into());
        }
        let (s, now) = (c.newest(), self.now(c));
        let id = self.given.take(action, now)?;
        self.listed_ms = 0;
        // What is signed for one slot of the ledger has to be signed for this one: each batch is of the next.
        Ok(json!({ "listed": hex::encode(id), "from_batch": (now + 1).to_string(), "from_slot": (s.ledger.slot + 2 + (now - s.seq)).to_string() }))
    }

    /// The number of the batch that is made now, as far as this member knows.
    fn now(&self, c: &Common) -> u64 {
        c.newest().seq.max(self.next)
    }

    /// Send this member's list for the batch after the next, and again while that is so.
    fn send_list(&mut self, c: &Common) -> Result<Effects, String> {
        if !self.sits(c, c.com.roster.epoch) || self.listed_ms != 0 && c.now_ms < self.listed_ms + c.retry_ms() {
            return Ok(vec![]);
        }
        let now = self.now(c);
        let Some((list, actions)) = self.given.list(&self.key, c.env.instance, self.index as u16, now).cloned() else { return Ok(vec![]) };
        self.listed_ms = c.now_ms;
        self.listed = (now + 1, if self.listed.0 == now + 1 { self.listed.1 + 1 } else { 1 });
        // Where nobody makes a batch, nobody has to hear it for ever.
        if self.listed.1 > LISTED {
            return Ok(vec![]);
        }
        let m = super::list_msg(&list, actions.clone());
        self.lists.hear(c.env.instance, &c.roster, (now, now + 1), list, actions)?;
        Ok(vec![Self::to_makers(c, m.clone()), super::to_all(super::BroadcastTarget::AllCommittee, m)])
    }

    fn to_makers(c: &Common, m: WireMsg) -> super::NodeEffect {
        if c.chain.is_some() { super::to_all(super::BroadcastTarget::AllProducers, m) }
        else { send(PeerId::Sequencer, m) }
    }

    /// A list of another member. The sequencer has it from here too: a member that sends different ones to the two is found out there.
    fn hear_list(&mut self, c: &Common, from: PeerId, list: &str, actions: Vec<MempoolAction>) -> Result<Effects, String> {
        let list = FocilInclusionList::from_bytes(&unhex("a list", list)?).ok_or("not a list")?;
        let now = self.now(c);
        Ok(match self.lists.hear(c.env.instance, &c.roster, (now, now + 1), list.clone(), actions)? {
            Heard::New(actions) if from != PeerId::Sequencer => vec![Self::to_makers(c, super::list_msg(&list, actions))],
            Heard::Twice(two) if from != PeerId::Sequencer => two.iter().map(|l| Self::to_makers(c, super::list_msg(l, vec![]))).collect(),
            _ => vec![],
        })
    }

    /// Vote for the last block it was asked for that is on the chain it holds, a moment after it came. A round has its time before the next: a member that prevotes the next precommits nothing in it any
    /// more.
    ///
    /// In an old round it votes for the last block of its chain alone, and when no other came for a round's time after it asked for what the others have. A member that was away holds the chain of the
    /// time when it left. Some of those that stayed may have prevoted the last block of that, before they went on, also on another chain, and with its vote those old ones would be a quorum's: everybody
    /// has to go back to that block then (Lean `CertifiedGrowth.lock_keeps_what_grew`, whose `holds` are chains of these days). A block that a quorum prevoted is voted for at once.
    fn keep_certificate(&mut self, wal: &mut Wal, p: &BlindCert) -> Result<(), String> {
        let (number, round, phase) = (p.ballot.lane.seq, p.ballot.lane.round, p.ballot.phase);
        if self.is_over(number) || self.said.certificates.get(&(number, phase)).is_some_and(|old| old.0 >= round) {
            return Ok(());
        }
        let r = WalRecord::ViewCertificate { number, round, phase, cert: encode_blind_cert(p)? };
        wal.append(&r).map_err(|e| e.to_string())?;
        self.said.apply(&r);
        Ok(())
    }

    /// Chain files are written before the WAL. Fill either side of the
    /// crash interval before reporting or voting. Never treat a missing
    /// proof of a precommit as permission to make a fresh proposal.
    #[cfg(test)]
    pub(super) fn sign_ballot(&self, epoch: u64, ballot: panzk_zkvm::solana_squared::blind_seq::Ballot) -> Vec<panzk_zkvm::solana_squared::blind_seq::Vote> {
        self.members[&epoch].sign(&[ballot])
    }

    pub(super) fn recover_view(&mut self, c: &mut Common, wal: &mut Wal) -> Result<(), String> {
        if c.manifest.two_gear.is_none() { return Ok(()); }
        let Some(k) = &mut c.chain else { return Ok(()) };
        if let Some(n) = k.locked().checked_sub(1)
            && let Some((lock, _)) = k.lock_of(n) {
            self.keep_certificate(wal, &lock)?;
        }
        let Some(number) = k.voting() else { return Ok(()) };
        for phase in [Phase::Precommit, Phase::Prevote] {
            if let Some((round, cert)) = self.said.certificates.get(&(number, phase))
                && (phase == Phase::Precommit || k.polka().is_none_or(|(p, _)| p.ballot.lane.round < *round)) {
                let p = decode_blind_cert(cert).ok_or("invalid view certificate in log")?;
                if (p.ballot.lane.seq, p.ballot.phase, p.ballot.lane.round) != (number, phase, *round) {
                    return Err("inconsistent view certificate in log".into());
                }
                if phase == Phase::Precommit {
                    k.lock_by(&p, &c.com, &c.roster)?;
                    if k.voting() == Some(number) { return Ok(()); }
                    c.weigh()?;
                    return Ok(());
                }
                c.com.certified(&p).map_err(why)?;
                if !k.prefer(&p)? { return Ok(()); }
            }
        }
        if let Some((p, _)) = k.polka() { self.keep_certificate(wal, p)?; }
        Ok(())
    }

    fn decide_view(&mut self, c: &mut Common, wal: &mut Wal, number: u64) -> Result<Effects, String> {
        let Some(round) = self.said.views.get(&number).map(|w| w.view) else { return Ok(vec![]) };
        if !self.clock.voting(c, &self.said, number, round) { return Ok(vec![]); }
        self.calls.retain(|x| x.number == number && x.round >= round);
        let Some(i) = self.calls.iter().position(|x| x.round == round) else { return Ok(vec![]) };
        let (block, batch) = (self.calls[i].block, self.calls[i].batch);
        let k = c.chain.as_ref().unwrap();
        // The leader proof selected a complete path, which need not be
        // this voter's locally preferred tail. Check its actual first body.
        let Some(path) = k.view_path(number, block) else { return Ok(vec![]) };
        let Some(first) = path.first().and_then(|r| k.any(r)) else { return Ok(vec![]) };
        if k.any(&block).is_none_or(|b| b.batch != batch) { return Ok(vec![]); }
        let public = if let Some(bytes) = k.empty_on(&path[0]) {
            PayloadBytes::from(bytes)
        } else {
            let Some(body) = c.bodies.as_ref().and_then(|all| all.get(&first.batch)) else { return Ok(vec![]) };
            body.public.clone()
        };
        let x = self.calls.swap_remove(i);
        match self.may_take(c, number, &public, x.polka.is_some()) {
            Ok(VoteCheck::Ready) => {}
            Ok(VoteCheck::Missing(lacks)) => return Ok(fetch_admissions(x.from[0], &lacks)),
            Err(e) => return Ok(vec![super::alert("batch_not_voted", format!("this member does not vote for the block of number {number}: {e}"))]),
        }
        let member = own(&mut self.members, c.com.roster.epoch)?;
        let old = member.stand(number);
        // The first *voting* round of an adopted sparse tip is this
        // view. A replay always presents the original value's polka.
        let first = x.polka.as_ref().map_or(round, |p| p.ballot.lane.round);
        let Some(b) = member.prevote_from(&c.com, c.com.round(number, round), x.batch, first, x.polka.as_ref()) else {
            return self.show_polka(c);
        };
        let to: Vec<_> = (0..c.chain.as_ref().unwrap().producer_keys().len() as u32).map(PeerId::Producer).collect();
        self.cast(wal, &to, old, b)
    }

    fn decide(&mut self, c: &mut Common, wal: &mut Wal) -> Result<Effects, String> {
        let Some(k) = &c.chain else { return Ok(vec![]) };
        let Some(number) = k.voting().filter(|n| !self.is_over(*n)) else { return Ok(vec![]) };
        if c.manifest.two_gear.is_some() { return self.decide_view(c, wal, number); }
        self.calls.retain(|x| x.number == number);
        let tip = k.tip().root();
        let since = self.tip.filter(|t| t.0 == tip).map_or(c.now_ms, |t| t.1);
        self.tip = Some((tip, since));
        if self.voted.is_some_and(|(n, at)| n == number && c.now_ms < at + c.round_ms / 2) {
            return Ok(vec![]);
        }
        // Once a quorum prevoted a block it votes in later rounds, for that block or for one that the call shows such prevotes for. The chain it holds has that block then for the sake of who may be
        // locked on it, and what goes on from there is on no chain that the lottery chose (Lean `StakerProgram`, `Staker.call`). Whoever asks for that has not heard of those prevotes.
        let mut unheard = false;
        if let Some((p, _)) = k.polka() {
            let (r, v) = (p.ballot.lane.round, p.ballot.batch);
            self.calls.retain(|x| {
                let good = x.batch == v || x.polka.is_some();
                unheard |= x.round > r && !good;
                x.round > r && good
            });
        }
        if unheard {
            return self.show_polka(c);
        }
        // This is what makes a lock a lock of the chain that grew: more than a third of the stake, on the rules, held it (Lean `CertifiedGrowth.PrevotesHeld`, `PrevotesAbove`).
        let old = |x: &Call| x.polka.is_none() && is_old(k, c.l1_slot, x.round);
        // A scheduled proposal is a checked sibling, never an unlocked
        // chain. Once there is lottery growth only a polka can displace it.
        let fast = |x: &Call| k.any(&x.block).is_some_and(|b| b.batch == x.batch && k.fast_ready(b));
        let above = |x: &Call| {
            let b = k.any(&x.block).filter(|b| b.seq >= number && k.holds(b.seq, &x.batch) && is_bare(k, number, b.seq));
            fast(x) || b.is_some_and(|b| !old(x) || !goes_on(k, number, b.seq))
        };
        let ready = |x: &Call| {
            if let Some(view) = k.any(&x.block).and_then(|b| b.fast_view) {
                if old(x) {
                    // A returning member must ask what grew in its absence.
                    return c.now_ms.saturating_sub(since.max(x.at_ms)) >= c.round_ms;
                }
                if view == 0 || x.polka.is_some() {
                    return true;
                }
                // Demand may have reached only a producer. A voter knows
                // when the height opened, and gives a racing primary a
                // chance even after long idle. Never delay a known polka.
                let Some(clock) = c.manifest.two_gear else { return false };
                return c.now_ms.saturating_sub(since) >= clock.fast_timeout_ms.saturating_mul(view.into())
                    && c.now_ms.saturating_sub(x.at_ms) >= (clock.fast_timeout_ms / 4).min(200);
            }
            c.now_ms >= if old(x) { since.max(x.at_ms) + c.round_ms } else { x.at_ms + c.round_ms / 4 }
        };
        let held = |x: &&Call| ready(x) && above(x);
        let Some(round) = self.calls.iter().filter(held).map(|x| x.round).max() else {
            // The network may lose a question or its answer. All are asked, for one alone may have been away as long: this member's own host has a producer. It has a round to hear of what grew.
            if c.now_ms < self.asked_ms + c.retry_ms() || !self.calls.iter().any(|x| old(x) && above(x)) {
                return Ok(vec![]);
            }
            self.asked_ms = c.now_ms;
            return Ok(c.ask_chain(None).map(|m| super::to_all(super::BroadcastTarget::AllProducers, m)).into_iter().collect());
        };
        // A lock is of all the blocks from this number on, and the first of them alone has anything sealed. The chain that a member holds has no block whose batch it has not read
        // ([`Chain::vouch`], [`Chain::of_batch`]), and it has asked for that batch ([`Common::check_bodies`]). Were there one, this member would not vote for it.
        let chosen = self.calls.iter().find(|x| x.round == round && ready(x) && above(x)).ok_or("a call")?;
        let body = if fast(chosen) { c.bodies.as_ref().and_then(|all| all.get(&chosen.batch)) } else { c.body_at(number) };
        let Some(public) = body.map(|b| b.public.clone()) else { return Ok(vec![]) };
        let (all, rest) = std::mem::take(&mut self.calls).into_iter().partition::<Vec<_>, _>(|x| x.round <= round);
        self.calls = rest;
        let held = all.into_iter().find(|x| x.round == round && ready(x) && above(x));
        let x = held.ok_or("a call")?;
        // It votes for none that it would not open.
        // What the members have listed ([`crate::inclusion`]) decides no vote here. The block is in everybody's chain by now and nobody makes it anew, so one whose maker had not heard of a list would never be
        // locked, nor any after it. The makers take what is listed into the next batch.
        match self.may_take(c, number, &public, x.polka.is_some()) {
            Ok(VoteCheck::Ready) => {}
            Ok(VoteCheck::Missing(lacks)) => return Ok(fetch_admissions(c.maker(c.now_ms / c.retry_ms()), &lacks)),
            Err(e) => return Ok(vec![super::alert("batch_not_voted", format!("this member does not vote for the block of number {number}: {e}"))]),
        }
        let member = own(&mut self.members, c.com.roster.epoch)?;
        let old = member.stand(number);
        match member.prevote_from(&c.com, c.com.round(number, round), x.batch, x.slot, x.polka.as_ref()) {
            Some(b) => {
                self.voted = Some((number, c.now_ms));
                self.cast(wal, &x.from, old, b)
            }
            // It is locked on another. Whoever sees that quorum's prevotes proposes that one again.
            None => self.show_polka(c),
        }
    }

    fn show_polka(&self, c: &Common) -> Result<Effects, String> {
        let Some((p, _)) = c.chain.as_ref().and_then(|k| k.polka()) else { return Ok(vec![]) };
        Ok(vec![super::to_all(super::BroadcastTarget::AllProducers, WireMsg::PolkaReached { polka_cert_hex: hex::encode(encode_blind_cert(p)?) })])
    }

    /// What a member answers that is asked about the votes of another number than it votes on.
    fn elsewhere(&self, c: &mut Common, from: PeerId, number: u64, batch: &Digest) -> Effects {
        match c.chain.as_ref().and_then(|k| k.voting()) {
            Some(h) if number < h => self.votes_again(from, number, batch),
            // It lacks a lock.
            _ => c.ask_chain_of(from, None).into_iter().collect(),
        }
    }

    /// A producer asks for votes in round `round` of number `number`, for `block` or with a quorum's prevotes for it. The node has taken the block in, if it could.
    pub(super) fn called(&mut self, c: &mut Common, from: PeerId, number: u64, round: u64, block: &Block, polka: Option<BlindCert>) -> Result<Effects, String> {
        let k = c.chain.as_mut().ok_or("this network has one sequencer")?;
        if k.voting() != Some(number) {
            return Ok(self.elsewhere(c, from, number, &block.batch));
        }
        let wish = c.manifest.two_gear.is_some();
        if wish && self.said.views.get(&number).is_some_and(|w| w.view > round) { return Ok(vec![]); }
        if let Some((was, vote)) = self.said.committee_votes.get(&(number, round, Phase::Prevote)) {
            return Ok(if *was == block.batch { vec![send(from, Self::vote_msg(vote))] } else { vec![] });
        }
        if !wish && k.slot(c.l1_slot).is_none_or(|now| round > now + 1) {
            return Err("a round to come".into());
        }
        if !wish && polka.is_none() && round != block.slot() {
            return Err("a later round for a block that no quorum prevoted".into());
        }
        if let Some(p) = &polka {
            if (p.ballot.phase, p.ballot.batch, p.ballot.lane.seq) != (Phase::Prevote, block.batch, number) {
                return Err("not the prevotes for the block".into());
            }
            c.com.certified(p).map_err(why)?;
            k.prefer(p)?;
        }
        let (root, mut out) = (block.header.root(), vec![]);
        let old = !wish && polka.is_none() && is_old(k, c.l1_slot, round);
        if k.has(&root) && k.next_seq() > number && (!k.holds(block.seq, &block.batch) || old && goes_on(k, number, block.seq)) {
            // This one holds a better chain. Whoever asks may not have seen it.
            if let Some(tip) = k.whole(&k.tip().root()) {
                out.push(send(from, WireMsg::ChainBlocks { blocks_hex: vec![hex::encode(tip.to_bytes())], locks_hex: vec![], begins: false }));
            }
        }
        if self.calls.len() >= 64 {
            // First those whose block is not here or not on the chain it holds: nobody has shown that their slots were won.
            let k = c.chain.as_ref().ok_or("no chain")?;
            let use_of = |x: &Call| (k.any(&x.block).map(|b| k.holds(b.seq, &x.batch)), x.round);
            let least = (0..self.calls.len()).min_by_key(|i| use_of(&self.calls[*i]));
            least.map(|i| self.calls.swap_remove(i));
        }
        match self.calls.iter_mut().find(|x| (x.number, x.round, x.block) == (number, round, root)) {
            Some(x) => {
                if !x.from.contains(&from) {
                    x.from.push(from);
                }
                x.polka = x.polka.take().or(polka);
            }
            // The blocks before it may still be on their way.
            None => self.calls.push(Call { from: vec![from], number, round, block: root, batch: block.batch, slot: block.slot(), polka, at_ms: c.now_ms }),
        }
        Ok(out)
    }

    pub(super) fn status(&self, c: &Common) -> Value {
        json!({
            "member": self.index, "has_its_seat": self.sits(c, c.com.roster.epoch), "keys_of_epochs": self.members.keys().collect::<Vec<_>>(), "votes": self.said.committee_votes.len(), "releases": self.said.committee_releases.len(),
            "lists": self.lists.counts(), "headers_signed": self.said.committee_header_sigs.len(), "state_seq": c.newest().seq,
        })
    }

    fn precommit_msg(&self, seq: u64, round: u64, vote: &[u8]) -> WireMsg {
        match self.said.round_releases.get(&(seq, round)) {
            Some((_, layer)) => Self::vote_msg(&crate::wire::with_layer(vote, layer)),
            None => Self::vote_msg(vote),
        }
    }

    fn vote_msg(vote: &[u8]) -> WireMsg {
        WireMsg::CastVote { vote_wire_hex: hex::encode(vote) }
    }

    /// Nobody can use what this member might say now of a batch that L1 has settled, and nobody needs what it said, but for a sequencer that was away while others settled its batches: it opens them again.
    /// Those are at most as many as it may have unsettled. Of the numbers before them this member says nothing from here on, so its log is as long as what is not settled and those (Lean
    /// `CommitteeFloor`).
    fn cut(&mut self, c: &Common, wal: &mut Wal) -> Result<(), String> {
        let Some(to) = c.last_settled().and_then(|s| s.checked_sub(super::KEPT as u64)).filter(|s| *s >= self.said.committee_floor.0 + SETTLED) else { return Ok(()) };
        let pair = |r: &crate::wal::Released| Some(slots::decode_slot_keys(r.slot_key.as_ref()?)?.first()?.0 as u32 + 1);
        let pairs = self.said.committee_releases.range(..to).filter_map(|r| pair(r.1)).max().unwrap_or(0).max(self.said.committee_floor.1);
        // The log has it before anything is forgotten.
        let floor = WalRecord::CommitteeFloor { seq: to, pairs };
        wal.append(&floor).map_err(|e| e.to_string())?;
        self.said.apply(&floor);
        self.unwritten = self.unwritten.split_off(&to);
        self.tickets_unwritten = self.tickets_unwritten.split_off(&to);
        self.unlocked = self.unlocked.split_off(&to);
        self.tibe_active = self.tibe_active.split_off(&to);
        wal.compact(&self.all_said()).map_err(|e| e.to_string())?;
        self.ballots = 0;
        Ok(())
    }

    /// Whether what is asked of number `seq` is over.
    fn is_over(&self, seq: u64) -> bool {
        seq < self.said.committee_floor.0
    }

    /// Votes that were cast for the batch `root` at `seq`. A member whose part in a number is over helps with these alone.
    fn votes_again(&self, to: PeerId, seq: u64, root: &Digest) -> Effects {
        let all = self.said.committee_votes.range((seq, 0, Phase::Prevote)..=(seq, u64::MAX, Phase::Precommit));
        all.filter(|v| v.1.0 == *root).map(|(&(seq, round, phase), (_, vote))| {
            send(to, match phase {
                Phase::Precommit => self.precommit_msg(seq, round, vote),
                Phase::Prevote => Self::vote_msg(vote),
            })
        }).collect()
    }

    /// Log a ballot with the stand it leaves, then send it.
    fn cast(&mut self, wal: &mut Wal, to: &[PeerId], old: Option<StandSnapshot>, b: Ballot) -> Result<Effects, String> {
        let seq = b.lane.seq;
        if b.phase == Phase::Precommit {
            self.next = self.next.max(seq + 1);
        }
        let phase_tag = match b.phase {
            Phase::Prevote => 0u64,
            Phase::Precommit => 1u64,
        };
        let cand_dg = crate::honest_cores::digest_words4("solana-squared.committee-ballot/v1", &b.batch);
        let existing: Vec<(u64, u64, u64, [u64; 4])> = self
            .said
            .committee_votes
            .get(&(seq, b.lane.round, b.phase))
            .map(|(was_root, _)| (phase_tag, seq, b.lane.round, crate::honest_cores::digest_words4("solana-squared.committee-ballot/v1", was_root)))
            .into_iter()
            .collect();
        match crate::honest_cores::signs_once_decide(self.said.committee_floor.0, phase_tag, seq, b.lane.round, &cand_dg, &existing) {
            crate::honest_cores::HonestDecision::Refuse => {
                return Err(format!("SignsOnce refused ballot at (seq={seq}, round={}, phase={:?})", b.lane.round, b.phase));
            }
            crate::honest_cores::HonestDecision::Replay => {
                if let Some((was_root, vote_wire)) = self.said.committee_votes.get(&(seq, b.lane.round, b.phase))
                    && *was_root == b.batch
                {
                    return Ok(to.iter().map(|to| send(*to, Self::vote_msg(vote_wire))).collect());
                }
                return Err(format!("SignsOnce conflict on ballot replay at (seq={seq}, round={})", b.lane.round));
            }
            crate::honest_cores::HonestDecision::WriteThenSign => {}
        }
        let member = own(&mut self.members, b.lane.epoch)?;
        let vote = member.sign(&[b]).pop().ok_or("a vote")?;
        // What a member that lies says before it says that. Its own log has nothing of it.
        #[cfg(feature = "liars")]
        let rival = crate::liar::rival(crate::liar::of_this_process(), &b).and_then(|o| member.sign(&[o]).pop()).map(|v| encode_vote(&v));
        #[cfg(not(feature = "liars"))]
        let rival: Option<Vec<u8>> = None;
        let vote_wire = encode_vote(&vote);
        let stand = member.stand(seq).ok_or("a stand")?;
        let r = WalRecord::CommitteeBallot { seq, round: b.lane.round, phase: b.phase, batch_root: b.batch, stand, vote_wire: vote_wire.clone() };
        if let Err(e) = wal.append(&r) {
            member.restore_stand(seq, old.unwrap_or_default()).map_err(why)?;
            return Err(e.to_string());
        }
        self.said.apply(&r);
        self.ballots += 1;
        if self.ballots >= BALLOTS {
            wal.compact(&self.all_said()).map_err(|e| e.to_string())?;
            self.ballots = 0;
        }
        Ok(rival.iter().chain([&vote_wire]).flat_map(|v| to.iter().map(|to| send(*to, Self::vote_msg(v)))).collect())
    }

    #[allow(clippy::too_many_arguments)]
    fn propose(&mut self, c: &mut Common, wal: &mut Wal, from: PeerId, lane: &str, batch: &str, a: &str, polka: Option<&str>, public: Option<&PayloadBytes>) -> Result<Effects, String> {
        if c.chain.is_some() {
            return Err("a batch without its block".into());
        }
        // A batch has no signature of its maker's, and a member prevotes once a round: with another's batch in the last round it would vote for none of the sequencer's.
        if from != PeerId::Sequencer {
            return Err("a batch from somebody who makes none".into());
        }
        let lane = lane_of_hex(lane)?;
        if !c.numbered(lane.seq) {
            return Err(format!("number {} is not of epoch {}", lane.seq, c.com.roster.epoch));
        }
        if self.is_over(lane.seq) {
            return Err(format!("L1 has settled number {}", lane.seq));
        }
        let batch = decode_blind_batch(&unhex("a batch", batch)?).ok_or("not a batch")?;
        let root = batch.root();
        if let Some((was, vote)) = self.said.committee_votes.get(&(lane.seq, lane.round.into(), Phase::Prevote)) {
            return if *was == root { Ok(vec![send(from, Self::vote_msg(vote))]) } else { Err("another batch has this round's prevote".into()) };
        }
        if self.said.committee_stands.get(&lane.seq).is_some_and(|s| s.released) {
            return Ok(self.votes_again(from, lane.seq, &root));
        }
        let was = match lane.seq.checked_sub(1) {
            None => Locked { root: [0; 50], pair: 0, holders: vec![] },
            // The sequencer shows the lock before with its next message.
            Some(s) => self.locked.get(&s).cloned().ok_or("the batch before is not one this member saw locked")?,
        };
        let a = decode_availability(&unhex("an opening", a)?).ok_or("not an opening")?;
        batch.check(&c.com, &was.root, was.pair, &was.holders, &a).map_err(why)?;
        // Nobody votes for what it has not read: once a batch is locked, all that it holds is opened.
        let public = public.ok_or("a batch without its public part")?;
        if PublicPart::digest(public.as_slice()) != batch.public {
            return Err("not the public part that the batch names".into());
        }
        let polka = polka.map(|p| decode_blind_cert(&unhex("a certificate", p)?).ok_or("not a certificate".to_string())).transpose()?;
        let allow_before = polka.as_ref().is_some_and(|p| {
            p.ballot.phase == Phase::Prevote
                && p.ballot.lane.seq == lane.seq
                && p.ballot.batch == root
                && c.com.certified(p).is_ok()
        });
        if let VoteCheck::Missing(lacks) = self.may_take(c, lane.seq, public, allow_before)? {
            return Ok(fetch_admissions(from, &lacks));
        }
        // The presence of arbitrary certificate bytes is not an exemption.
        // prevote verifies a prior quorum for this exact root on a reproposal.
        if batch.lane.round == lane.round {
            let refused = self.check_lists(c, lane.seq, u64::from(lane.round), public)?;
            if !refused.is_empty() { return Ok(refused); }
        }
        let member = own(&mut self.members, c.com.roster.epoch)?;
        let old = member.stand(lane.seq);
        let b = member.prevote(&c.com, lane, &batch, polka.as_ref()).ok_or("no prevote: another batch is locked, or the round is over")?;
        if self.rounds.is_some() {
            if batch.slotted().next().is_some() && let Some(keys) = c.slot_keys(batch.pair).filter(|k| k.id != 0) {
                self.slots.install(keys, self.index, None)?;
            }
            self.proposal = Some(batch);
        }
        self.cast(wal, &[from], old, b)
    }

    /// A fresh ballot binds the list for its number. A prior quorum's
    /// value must remain available even if another list has arrived.
    fn check_lists(&mut self, c: &mut Common, seq: u64, round: u64, public: &PayloadBytes) -> Result<Effects, String> {
        if !self.lists.counts().contains_key(&seq) { return Ok(vec![]); }
        c.knows_newest();
        let p = self.public_part(public)?;
        let pre = c.before.get(&seq).or(Some(&c.genesis).filter(|s| s.seq == seq)).cloned();
        // One of L1's entries alone, after others got no votes: what is listed comes with the next ([`super::forced::BARE_FROM`]).
        if round >= super::forced::BARE_FROM && p.items.is_empty() && !p.sealed() && pre.as_ref().is_some_and(|s| !s.sealed.is_empty()) {
            return Ok(vec![]);
        }
        if let Err(e) = self.lists.check(&mut c.env, pre.as_deref(), seq, &p) {
            let mut out = vec![super::alert("batch_not_voted", format!("inclusion list for {seq}: {e}"))];
            out.extend(self.lists.resend(seq).into_iter().map(|m| Self::to_makers(c, m)));
            return Ok(out);
        }
        Ok(vec![])
    }

    fn public_part(&mut self, bytes: &PayloadBytes) -> Result<std::sync::Arc<PublicPart>, String> {
        if let Some((_, p)) = self.parsed.as_ref().filter(|(last, _)| last == bytes) {
            return Ok(p.clone());
        }
        self.parsed = None;
        let p = std::sync::Arc::new(PublicPart::from_bytes(bytes.as_slice())?);
        self.parsed = Some((bytes.clone(), p.clone()));
        Ok(p)
    }

    /// What a member checks of batch `seq` before it votes for it, by the public part that the batch names (Lean `LockOpens.VoteChecks`). A locked batch opens all that it holds, so what is wrong with a
    /// set has to be found here and not after.
    ///
    /// Nothing of it is open. Each order that is summed has the proof that it is the order it encrypts, there are two or more for the venue and none twice, and no more than a member can read in a round
    /// ([`crate::inputs::sealed_of`]). None was in a sum that this member gave a share of, nor was the note that it spends, and no envelope is under a ticket whose keys it gave. It has its own keys of every envelope's ticket, and its share of the key
    /// of the orders: what too few could open would hold up every batch after it. And on the state before the batch, where this member has that state, the whole batch runs unopened and leaves every
    /// summed order waiting: its note is not spent, its anchor is one that the account keeps, and nothing before it in the batch takes it away. A member that is behind checks that against no state:
    /// the others do, and this one's own log keeps it from any order of a sum that it opened.
    fn may_take(&mut self, c: &mut Common, seq: u64, public: &PayloadBytes, allow_before: bool) -> Result<VoteCheck, String> {
        c.knows_newest();
        let p = self.public_part(public)?;
        if let Some(plan) = &p.slot_window {
            let pair = match &c.chain {
                Some(k) => k.before(seq).map(|(_, p)| p),
                None => seq.checked_sub(1).and_then(|n| self.locked.get(&n).map(|b| b.pair)),
            }.ok_or("no previous pair for a new slot window")?;
            c.check_window(plan, pair)?;
        }
        let of = sealed_part(&c.env, c.tickets.as_deref(), seq, &p, public.as_slice())?;
        if let Some(o) = of.once().find(|o| self.said.flow_opened.contains(*o)) {
            return Err(format!("the order or note {} was in a sum that this member opened", hex::encode(o)));
        }
        for e in &of.envelopes {
            let at = ticket_of(e);
            if self.said.ggm_used.contains(&at) {
                return Err(format!("the keys of ticket {} of slab {} were given out before", at.1, at.0));
            }
            // Its own key of the ticket, where the envelope is sealed to this member. It owes none of a slab that was made without it, nor of an envelope that was sealed after a batch
            // dropped it, nor of one that holds nothing ([`tickets::Tickets::sealed_to`]).
            if let Some((plan, _)) = c.tickets.as_ref().and_then(|t| t.opening(e)) {
                // Also check legacy headers and changing predecessor
                // weights. Unsafe old partial envelopes cannot enter a
                // new lock; a block already prevoted by a certified polka
                // keeps the pre-conviction weights it was checked under.
                c.check_ticket_plan(seq, &plan, allow_before)?;
                if plan.columns.contains(&(self.index as usize)) {
                    self.tickets.as_ref().ok_or("this member has no tickets")?.column(at)?;
                }
            }
        }
        if of.sum.is_some() {
            self.flow.as_ref().ok_or("this member has no Flow shares")?.check(&c.flow_at(seq, allow_before)?)?;
        }
        // A block that is on this member's chain was run before it came there ([`Common::runs`]), or a quorum has prevoted it.
        let pre = c.before.get(&seq).or(Some(&c.genesis).filter(|g| g.seq == seq)).filter(|_| c.chain.is_none()).cloned();
        if let Some(pre) = pre.as_deref() {
            if !allow_before {
                c.leaves_none_out(pre, &p)?;
            }
            let lacks = check_unopened(&mut c.env, pre, &p)?;
            return Ok(if lacks.is_empty() { VoteCheck::Ready } else { VoteCheck::Missing(lacks) });
        }
        checked::none_waits()?;
        Ok(VoteCheck::Ready)
    }

    fn polka(&mut self, c: &mut Common, wal: &mut Wal, from: PeerId, cert: &str) -> Result<Effects, String> {
        let polka = decode_blind_cert(&unhex("a certificate", cert)?).ok_or("not a certificate")?;
        let b = polka.ballot;
        if self.is_over(b.lane.seq) {
            return Ok(vec![]);
        }
        if c.manifest.two_gear.is_some() && self.said.views.get(&b.lane.seq).is_some_and(|w| w.view > b.lane.round) {
            return Ok(vec![]);
        }
        if let Some((was, vote)) = self.said.committee_votes.get(&(b.lane.seq, b.lane.round, Phase::Precommit)) {
            return if *was == b.batch { Ok(vec![send(from, self.precommit_msg(b.lane.seq, b.lane.round, vote))]) } else { Err("another batch has this round's precommit".into()) };
        }
        if c.manifest.two_gear.is_some() && !self.clock.voting(c, &self.said, b.lane.seq, b.lane.round) {
            return Ok(vec![]);
        }
        if self.said.committee_stands.get(&b.lane.seq).is_some_and(|s| s.released) {
            return Ok(self.votes_again(from, b.lane.seq, &b.batch));
        }
        if let Some(k) = &mut c.chain {
            if k.voting() != Some(b.lane.seq) {
                return Ok(self.elsewhere(c, from, b.lane.seq, &b.batch));
            }
            if b.phase != Phase::Prevote { return Err("not a prevote quorum".into()); }
            c.com.certified(&polka).map_err(why)?;
            if c.manifest.two_gear.is_some() {
                if k.of_batch(&b.batch).and_then(|r| k.any(&r)).is_some_and(|x| x.seq == b.lane.seq) {
                    let _ = k.prefer(&polka)?;
                }
                let complete = k.of_batch(&b.batch).and_then(|r| k.view_path(b.lane.seq, r));
                if complete.is_none() { return Ok(c.ask_chain_of(from, None).into_iter().collect()); }
            }
            // It is on the disk that this member holds the block. A lock on one that it could not show would leave the others nothing to propose.
            // Late prevotes for a block that is not here, when a later quorum's are known, lock nothing.
            let here = k.prefer(&polka)? && k.of_batch(&b.batch).and_then(|r| k.any(&r)).is_some_and(|x| k.holds(x.seq, &b.batch) || k.fast_ready(x));
            if !here {
                return Ok(c.ask_chain_of(from, None).into_iter().collect());
            }
        }
        if c.manifest.two_gear.is_some() { self.keep_certificate(wal, &polka)?; }
        let member = own(&mut self.members, c.com.roster.epoch)?;
        let old = member.stand(b.lane.seq);
        match member.precommit(&c.com, &polka) {
            Some(b) => {
                // The ballot is in the log first. A stop between the two records leaves a bare vote, and no seed has left this seat.
                let to: Vec<_> = match c.chain.as_ref().filter(|_| c.manifest.two_gear.is_some()) {
                    Some(k) => (0..k.producer_keys().len() as u32).map(PeerId::Producer).collect(),
                    None => vec![from],
                };
                let mut sent = self.cast(wal, &to, old, b)?;
                if let (Some(book), Some(batch), Some(member)) = (&mut self.rounds, &self.proposal, self.members.get(&b.lane.epoch))
                    && batch.root() == b.batch && b.lane.seq == batch.lane.seq
                {
                    let layer = wal.record_round_release(&mut self.said, b.lane.seq, b.lane.round, b.batch, || {
                        let cover = if batch.ticketed().next().is_some() {
                            encode_ticket_release(&member.precommit_cover(&c.com, batch, &b)?).ok()?
                        } else { Vec::new() };
                        super::rounds::seal_cover(book, &b, &zeroize::Zeroizing::new(cover), Some((batch, self.slots.cover(batch))))
                    })?;
                    if layer.is_some() {
                        let vote = &self.said.committee_votes[&(b.lane.seq, b.lane.round, Phase::Precommit)].1;
                        if let Some(last) = sent.last_mut() {
                            *last = send(from, self.precommit_msg(b.lane.seq, b.lane.round, vote));
                        }
                    }
                }
                Ok(sent)
            }
            // It is locked in a later round, so this one is over for it.
            None => Ok(self.votes_again(from, b.lane.seq, &b.batch)),
        }
    }

    fn release(&mut self, c: &mut Common, wal: &mut Wal, from: PeerId, batch: &str, lock: &str, public: Option<&PayloadBytes>) -> Result<Effects, String> {
        let batch = decode_blind_batch(&unhex("a batch", batch)?).ok_or("not a batch")?;
        let lock = decode_blind_cert(&unhex("a certificate", lock)?).ok_or("not a certificate")?;
        let seq = batch.lane.seq;
        if !self.release_locked(c, wal, &batch, &lock)? {
            // The blocks before it are missing here.
            return Ok(c.ask_chain_of(from, None).into_iter().collect());
        }
        // Of a batch that was final before this member was back it has given nothing, and nobody needs it.
        if self.said.committee_releases.get(&seq).is_none_or(|r| r.root != batch.root()) {
            return Ok(vec![]);
        }
        // The log has that this batch is locked. Its orders' sum and its envelopes open by that, and what keeps this member from giving its part keeps nobody from the keys of the blind orders.
        let (mut out, mut gave) = (vec![], Gave::default());
        if let Some(public) = public {
            let lacks = match self.open_locked(c, wal, &batch, &lock, public) {
                Ok((g, lacks)) => {
                    gave = g;
                    lacks
                }
                Err(e) => Some(e),
            };
            out.extend(lacks.map(|e| super::alert("locked_not_opened", format!("this member does not give all that opens what batch {seq} has sealed: {e}"))));
        }
        let r = &self.said.committee_releases[&seq];
        let Gave { flow, tickets, seal } = gave;
        // Signed, so that what it gives is its own to answer for. The log has it for this batch and no other, and the signature is of this batch's root: its share of this batch's sum is one of no other.
        let opens = slots::encode_opens(flow.as_ref().map(|f| &f.0[..]), tickets.as_deref());
        let given = slots::Given::sign(&self.key, &batch, self.index, r.release.clone(), r.slot_key.clone(), opens);
        let (release_wire_hex, slot_key_hex) = (given.release.as_ref().map(hex::encode), given.slot_keys.as_ref().map(hex::encode));
        let signature_hex = Some(hex::encode(given.signature));
        let (flow_share_hex, flow_proof_hex) = flow.map_or((None, None), |(share, proof)| (Some(hex::encode(share)), proof.map(hex::encode)));
        let (tickets_hex, seal_vote_hex) = (tickets.map(hex::encode), seal.map(hex::encode));
        out.push(send(from, WireMsg::TicketReleaseReply { member: given.member, seq, round: r.round, release_wire_hex, slot_key_hex, signature_hex, flow_share_hex, flow_proof_hex, tickets_hex, seal_vote_hex }));
        Ok(out)
    }

    /// Give what is this member's to open of `batch`, which its log says is locked ([`Self::release_locked`]): its share of the sum of the orders that `public` has summed, and its keys of the tickets of
    /// the envelopes that `public` has opened. `public` is the public part that the batch names, with nothing of it opened.
    ///
    /// The lock is all that this asks for (Lean `LockOpens`: every honest member that holds a batch's lock gives, and not those alone that signed it). So it does not matter whether this member voted for
    /// the batch, who shows it the lock, or how often it started again in between: the log has what it gave under the context of the locked batch
    /// (`flow_curve::flow_decryption_context`, of the batch's root), and gives that again. Under another batch's context it has nothing at this number, and a batch that is not locked has none.
    ///
    /// With them it signs the batch's inputs ([`batch_seal`]), by which it answers for having given: for one batch a number, by its log, and what it gave counts with that signature alone. The stake
    /// program takes the bond of a member that signs two.
    ///
    /// The share and the keys do not wait for each other: with what it could give, why it could not give the rest.
    fn open_locked(&mut self, c: &mut Common, wal: &mut Wal, batch: &BlindBatch, lock: &BlindCert, public: &PayloadBytes) -> Result<(Gave, Option<String>), String> {
        let (seq, root) = (batch.lane.seq, batch.root());
        if let Some(was) = self.unlocked.get(&seq).filter(|u| u.root == root) {
            if was.gave.flow.is_some() {
                self.flow.as_ref().ok_or("missing Flow shares")?.check(&c.flow_at(seq, true)?)?;
            }
            return Ok((was.gave.clone(), None));
        }
        let digest = PublicPart::digest(public.as_slice());
        let named = match &c.chain {
            Some(k) => k.block(seq).is_some_and(|b| b.public == digest && b.names(batch)),
            None => digest == batch.public,
        };
        if !named {
            return Err("not the public part of the batch that is locked".into());
        }
        let p = self.public_part(public)?;
        let public = public.as_slice();
        // Nothing sealed; or something open, which no batch has that the members voted for ([`Self::may_take`]).
        if p.opens() || p.flow_paid_hex.is_some() || p.flow_items.is_empty() && p.open_tickets.is_empty() {
            return Ok((Gave::default(), None));
        }
        // The certificate again, of the committee of the batch's epoch: what is logged below is under the context that it makes.
        let (lock, above) = c.chain.as_ref().and_then(|k| k.lock_of(seq)).unwrap_or_else(|| (lock.clone(), vec![]));
        let com = c.committee_of(batch.lane.epoch).ok_or("a batch of a committee that this member does not go by")?;
        let context = *com.locked_context(&lock, batch, &above).map_err(why)?.dc();
        c.knows_newest();
        // A sum of one order, an order twice, an order without the proof that it is the one it encrypts, an envelope under another ticket: a quorum that locked such a batch is no reason to open it.
        let of = Inputs::from_parsed(&c.env, c.tickets.as_deref(), seq, &p, public)?;
        checked::none_waits()?;
        let zero_leak = c.env.pool.as_ref().is_some_and(|p| p.zero_leak_clearing);
        let (share, keys) = (
            if zero_leak { Ok(None) } else { self.give_share(c, wal, seq, context, &of) },
            self.give_keys(c, wal, seq, context, &of),
        );
        let mut lacks = share.as_ref().err().or(keys.as_ref().err()).cloned();
        let mut gave = Gave { flow: share.ok().flatten(), tickets: keys.ok().flatten(), seal: None };
        // Whoever gave signs for it, and whoever gave nothing signs nothing. What it gave counts with the signature alone, and the log has that for one batch a number.
        if gave.flow.is_some() || gave.tickets.is_some() || (zero_leak && of.sum.is_some() && self.flow.is_some() && self.flow_zl_stock.is_some()) {
            let signed = batch_seal(&c.env.instance, seq, public)?;
            let vote = if c.sealers(c.header_before(seq))?.uses_qax() {
                // A key that the others have not from its registration, for it came late, signs nothing that counts.
                let known = |q: &&SeatQAxSigner| c.qax.as_ref().is_some_and(|k| k.pubkeys.get(self.index as usize) == Some(&q.pubkey));
                self.qax.get(&batch.lane.epoch).filter(known).ok_or("this member has no one-time hash keys of the epoch that the others know, and the roster has too many seats for others".to_string()).and_then(|q| q.sign_once(wal, &mut self.said, self.index as u16, &signed))
            } else {
                sign_anchor_ed25519_once(wal, &mut self.said, &self.key, self.index as u16, &signed)
            };
            match vote {
                Ok(v) => gave.seal = Some(v.to_bytes()),
                Err(e) => lacks = lacks.or(Some(e)),
            }
        }
        if lacks.is_none() {
            keep(&mut self.unlocked, seq, Unlocked { root, gave: gave.clone() });
        }
        Ok((gave, lacks))
    }

    /// Sign that the ticket `at` is the key `owner`'s, for who makes batches and was asked for a ticket under that key. The log has the owner before the signature leaves, and one a
    /// ticket: so two keys never both have the word of as many members as open an envelope (Lean `TicketLease.one_owner`), and what this member's keys of the ticket open is the one
    /// envelope that the key signed ([`Inputs::read`]).
    fn lease(&mut self, c: &Common, wal: &mut Wal, from: PeerId, at: tickets::Ticket, owner: &str) -> Result<Effects, String> {
        if !matches!((from, &c.chain), (PeerId::Sequencer, None) | (PeerId::Producer(_), Some(_))) {
            return Err("a ticket's owner from somebody who gives no tickets".into());
        }
        let owner = <[u8; 32]>::try_from(unhex("a ticket's owner", owner)?).map_err(|_| "a ticket's owner is a key of 32 bytes")?;
        let (keys, t) = self.tickets.as_mut().zip(c.tickets.as_deref()).ok_or("this member has no tickets")?;
        // Where there are many, each asks for the tickets that are its own to give. Another's it could only have signed over to keys that nobody seals with, until the slab had none left.
        if let (PeerId::Producer(i), Some(k)) = (from, &c.chain)
            && tickets::maker_of(t.slab.tickets, k.producer_keys().len() as u32, at.1) != i
        {
            return Err(format!("ticket {} of slab {} is another producer's to give", at.1, at.0));
        }
        let said = &mut self.said;
        let signature = keys.give_to(t, &self.key, at, owner, || {
            let r = WalRecord::GgmTicketOwners { owners: vec![(at.0, at.1, owner)] };
            wal.append(&r).map_err(|e| e.to_string())?;
            said.apply(&r);
            Ok(())
        })?;
        let active_hex = t.active_word(at, &owner).map(|word| hex::encode(self.key.sign(&word).to_bytes()));
        Ok(vec![send(from, WireMsg::TicketLeased { slab: at.0, ticket: at.1, member: self.index, owner_hex: hex::encode(owner), signature_hex: hex::encode(signature), active_hex })])
    }

    /// See to it that this member's release of `batch`, which `lock` locks, is in the log. `false`: where there are many producers it does not see on its chain that the batch is locked.
    fn release_locked(&mut self, c: &mut Common, wal: &mut Wal, batch: &BlindBatch, lock: &BlindCert) -> Result<bool, String> {
        let (seq, root) = (batch.lane.seq, batch.root());
        let next = Locked { root, pair: batch.next_pair(), holders: batch.next.iter().map(|r| r.payer).collect() };
        if batch.lane.epoch != c.com.roster.epoch {
            // The last batch of the epoch before. This member has nothing to give for it any more, and checks the next one by it.
            c.committee_of(batch.lane.epoch).ok_or("a batch of a committee that this member does not go by")?.locks(lock, batch, &[]).map_err(why)?;
            keep(&mut self.locked, seq, next);
            return Ok(true);
        }
        if self.is_over(seq) {
            // It gives nothing more, and checks the next batch by this one.
            if c.chain.is_none() {
                c.com.locks(lock, batch, &[]).map_err(why)?;
                keep(&mut self.locked, seq, next);
            }
            return Ok(true);
        }
        let mut above = vec![];
        let mut lock = lock.clone();
        if let Some(k) = &mut c.chain {
            if !(seq < k.locked() && k.holds(seq, &root) && k.lock_of(seq).is_some()) {
                k.lock_by(&lock, &c.com, &c.roster)?;
                if !(seq < k.locked() && k.holds(seq, &root)) {
                    return Ok(false);
                }
                c.weigh()?;
            }
            // One that is long final has nobody's lock here any more.
            let Some(l) = c.chain.as_ref().and_then(|k| k.lock_of(seq)) else { return Ok(true) };
            (lock, above) = l;
        }
        if c.manifest.two_gear.is_some() { self.keep_certificate(wal, &lock)?; }
        if let Some(was) = self.said.committee_releases.get(&seq) {
            if was.root != root {
                return Err("the keys of this number were given for another batch".into());
            }
        } else {
            if !self.unwritten.contains_key(&seq) {
                if batch.slotted().next().is_some() && c.tibe.is_none() {
                    let keys = c.slot_keys(batch.pair).ok_or("missing slot window")?;
                    if keys.id > window(self.slots.next) {
                        // A catch-up lock permits retiring *earlier* windows.
                        // Do this fallible work before consuming the stand.
                        c.com.locks(&lock, batch, &above).map_err(why)?;
                        self.slot_floor(wal, batch.pair)?;
                    }
                    if keys.id != 0 { self.slots.install(keys, self.index, None)?; }
                }
                let member = own(&mut self.members, batch.lane.epoch)?;
                let r = member.release(&c.com, &lock, batch, &above).map_err(why)?;
                let release_wire = r.as_ref().map(encode_ticket_release).transpose()?;
                let stand = member.stand(seq).ok_or("a stand")?;
                let slot_key = if c.tibe.is_some() { None } else { self.slots.release(batch).as_ref().map(slots::encode_slot_keys) };
                self.unwritten.insert(seq, WalRecord::CommitteeRelease { seq, round: batch.lane.round, batch_root: root, stand, release_wire, slot_key });
            }
            let r = &self.unwritten[&seq];
            wal.append(r).map_err(|e| e.to_string())?;
            self.said.apply(r);
            self.unwritten.remove(&seq);
            if let Some(book) = &mut self.rounds {
                book.erase_seq(seq);
            }
            if self.proposal.as_ref().is_some_and(|p| p.lane.seq == seq) {
                self.proposal = None;
            }
        }
        // The final release is durable before the floor or erasure.
        // On a retry the log still holds that exact answer.
        if c.slots.is_some() && batch.next_pair() > self.slots.next {
            self.slot_floor(wal, batch.next_pair())?;
        }
        if !self.locked.contains_key(&seq) {
            // The root has all that the next batch is checked by.
            keep(&mut self.locked, seq, Locked { root, pair: batch.next_pair(), holders: batch.next.iter().map(|r| r.payer).collect() });
        }
        Ok(true)
    }

    /// Sign what the batch `made` settles as on a custody vault, once its header is this member's to sign. The signature goes out with the header's ([`Self::header_msg`]).
    fn sign_settlement(&mut self, c: &Common, made: &crate::book::Assembled, public: &PublicPart) -> Result<(), String> {
        let Some(keys) = &mut self.step else { return Ok(()) };
        let keys = keys.as_mut().map_err(|e| e.clone())?;
        let l1 = c.l1.as_ref().ok_or("this member has not seen L1 yet")?;
        let quorum = c.quorum_at(made.header.seq)?.ok_or("no committee")?;
        match quorum_seat::settlement_for(&quorum, &c.manifest.vault_shares(), &c.env.inst, made, l1, public)? {
            Some(s) => {
                let seq = made.header.seq;
                let part = Part::of(s, made)?;
                keys.sign(s.nonce, &s.word)?;
                self.parts = self.parts.split_off(&l1.seq);
                self.parts.insert(seq, part);
                Ok(())
            }
            None => Ok(()),
        }
    }

    /// Sign only a prefix of the vault this member sees. A retry after
    /// progress must never repurpose an endpoint's one-time signature.
    fn sign_span(&mut self, c: &Common, from: PeerId, first: u64, last: u64) -> Result<Effects, String> {
        if !matches!((from, &c.chain), (PeerId::Sequencer, None) | (PeerId::Producer(_), Some(_))) {
            return Err("only a producer requests settlement".into());
        }
        let l1 = c.l1.as_ref().filter(|l| !l.frozen && l.seq == first).ok_or("not the current custody prefix")?;
        let shares = c.manifest.vault_shares();
        quorum_seat::span_nonce(&shares, first, last).ok_or("no batches that settle at once")?;
        let parts = (first..=last).map(|n| self.parts.get(&n).cloned().ok_or_else(|| format!("this member does not have what batch {n} settles as"))).collect::<Result<Vec<_>, _>>()?;
        let s = quorum_seat::joined(&shares, &c.env.inst, &parts)?;
        if l1.state.get(..32) != Some(s.statement.pre_root.as_slice()) {
            return Err("the span starts at another vault state".into());
        }
        let keys = self.step.as_mut().ok_or("no custody vault")?.as_mut().map_err(|e| e.clone())?;
        let signature_hex = hex::encode(keys.sign(s.nonce, &s.word)?.to_bytes());
        Ok(vec![send(from, WireMsg::SpanSigned { member: self.index, first, last, signature_hex })])
    }

    // The places of the committee whose word the vault consumes. Where
    // only the header is signed, use the weights that certify that header.
    fn custody_stakes(c: &Common, seq: u64) -> Result<Vec<u64>, String> {
        if let Some(q) = c.quorum_at(seq)? {
            return Ok(q.members.iter().map(|m| m.1).collect());
        }
        if let Some(w) = c.weighed_then(seq) {
            return Ok(w.of);
        }
        let stakes = c.manifest.stakes();
        Ok(if stakes.is_empty() { vec![1; c.com.roster.committee_size as usize] } else { stakes })
    }

    fn header_msg(&mut self, c: &Common, seq: u64) -> Option<WireMsg> {
        let nonce = quorum_seat::nonce_of(&c.manifest.vault_shares(), seq, 0);
        let settlement = self.step.as_mut().and_then(|k| k.as_mut().ok()?.again(nonce?));
        let settlement_signature_hex = settlement.map(|s| hex::encode(s.to_bytes()));
        let (h, s, after) = self.said.committee_header_sigs.get(&seq)?;
        Some(WireMsg::HeaderSignatureReply { member: self.index, seq, header_bytes_hex: hex::encode(h), signature_hex: hex::encode(s), after_signature_hex: hex::encode(after), settlement_signature_hex })
    }

    #[allow(clippy::too_many_arguments)]
    fn certify(&mut self, c: &mut Common, wal: &mut Wal, from: PeerId, seq: u64, inbox: u64, pre_state: &str, settled: &[u8], how: &Sequencing) -> Result<Effects, String> {
        if !c.numbered(seq) {
            return Err(format!("number {seq} is not of epoch {}", c.com.roster.epoch));
        }
        if self.is_over(seq) {
            return Err(format!("L1 has settled number {seq}"));
        }
        let settled = decode_settled_step_batch(settled).ok_or("not a proved batch")?;
        let header: [u8; HEADER_BYTES] = settled.header.to_bytes();
        if let Some((was, ..)) = self.said.committee_header_sigs.get(&seq) {
            if *was != header {
                return Err("another header has this member's signature".into());
            }
            let stakes = Self::custody_stakes(c, seq)?;
            let dir = c.dir.join("batches");
            if !crate::da::kept(&dir, &settled.header, &stakes, self.index as usize) {
                // A crash, a damaged file or a signature made before row custody.
                // Repair only from data that reproduces the exact signed commitment.
                let (_, coded) = panzk_zkvm::solana_squared::batch::publish(&settled.data).map_err(why)?;
                crate::da::keep(&dir, &settled.header, c.walk(settled.header.epoch), &coded, &stakes, self.index as usize)?;
                if let Some(shelf) = &c.shelf {
                    shelf.ensure_zcert(seq)?;
                }
            }
            return Ok(self.header_msg(c, seq).map(|m| send(from, m)).into_iter().collect());
        }
        if !self.sits(c, c.com.roster.epoch) {
            return Err(format!("this member has no seat in epoch {}", c.com.roster.epoch));
        }
        // The lock, and what it opens to. It comes first: a quorum's word that there is such a batch is what this member goes on to its number for.
        let batch = decode_blind_batch(&unhex("a batch", &how.batch_wire_hex)?).ok_or("not a batch")?;
        let lock = decode_blind_cert(&unhex("a certificate", &how.lock_cert_hex)?).ok_or("not a certificate")?;
        if batch.lane.seq != seq {
            return Err("a lock of another number".into());
        }
        if !self.release_locked(c, wal, &batch, &lock)? {
            return Ok(c.ask_chain_of(from, None).into_iter().collect());
        }
        let Some(pre) = c.before.get(&seq).cloned() else {
            // It was away. It makes the states up to this one by the batches that it missed.
            c.until = c.until.max(seq);
            return self.follows.lacks(c, from);
        };
        if hex::encode(pre.ledger.commitment()) != pre_state.to_ascii_lowercase() || pre.ledger.inbox != inbox {
            return Err("not the state this member has before the batch".into());
        }
        // It judges no payment of a treasury whose certificate it lacks. The others have it.
        let lacks = c.env.lacks(&pre.admitted)?;
        if !lacks.is_empty() {
            return Ok(fetch_admissions(from, &lacks));
        }
        let public = self.public_part(&how.public_hex)?;
        let inputs = public.locked_bytes(how.public_hex.as_slice());
        let digest = PublicPart::digest(&inputs);
        let named = match &c.chain {
            Some(k) => k.block(seq).is_some_and(|b| b.public == digest && b.names(&batch)),
            None => digest == batch.public,
        };
        if !named {
            return Err("not the public part the committee locked".into());
        }
        c.knows_newest();
        // Borrow the opening witnesses directly from the certification message.
        let sealed = if public.sealed() || public.opens() || public.flow_paid_hex.is_some() || how.seal.is_some() || !how.tickets_hex.is_empty() {
            let by = c.sealers(c.header_before(seq))?;
            check_opened_part(&c.env, c.tickets.as_deref(), &by, seq, &public, &inputs, (how.seal.as_ref(), &how.tickets_hex))?
        } else {
            None
        };
        drop(inputs);
        let tells = sealed.zip(how.seal.as_ref()).and_then(|(of, seal)| Self::tells(&of, seal));
        if public.inbox == inbox {
            c.queued(seq, inbox, &public)?;
        }
        // A slot that is still to come would hold up every batch behind this one, on L1 too.
        let l1 = c.l1.as_ref().ok_or("this member has not seen L1 yet")?;
        if l1.slot_at(c.l1_slot.max(l1.slot)).is_none_or(|now| public.slot > now) {
            return Err(format!("slot {} has not begun", public.slot));
        }
        let mut keys = BTreeMap::new();
        for (t, l) in &how.ticket_keys {
            let l = l.iter().map(|k| decode_ticket_key(&unhex("a key", k)?).ok_or("not a key".to_string())).collect::<Result<Vec<_>, _>>()?;
            keys.insert(*t, l);
        }
        let releases = how.releases.iter().map(|r| decode_ticket_release(&unhex("a release", r)?).ok_or("not a release".to_string()));
        let releases = releases.collect::<Result<Vec<_>, _>>()?;
        let opened = c.com.open(&batch, &|t| Ok(keys.get(&t).cloned().unwrap_or_default()), &releases).map_err(why)?;
        let slotted = match (&how.slot_part_hex, c.slot_keys(batch.pair), &c.tibe) {
            (Some(p), Some(s), _) => s.read(&batch, &slots::decode_part(&unhex("a key part", p)?).ok_or("not a key part")?)?,
            (Some(p), None, Some(t)) => {
                let kp = panzk_zkvm::solana_squared::lattice_tibe::TibeKeyPart::decode(&unhex("a tibe key part", p)?)
                    .ok_or("not a tibe key part")?;
                t.read(&batch, &kp)?
            }
            _ if batch.slotted().next().is_some() => return Err("nothing opens the orders under slot encryption".into()),
            _ => vec![],
        };
        let blind = slots::unsealed(&batch, opened, slotted);
        c.keep_course(seq, super::standing::Course::of(&batch.root(), &blind));
        let (made, coded) = crate::book::assemble_coded(&mut c.env, &pre, &public, &blind, false)?;
        if made.flow_owed {
            return Err("a batch whose orders were opened and are not paid as their sum clears".into());
        }
        if made.header != settled.header {
            return Err("the header is not of the batch that was locked".into());
        }
        c.env.prepare(settled.batch.claims.iter().zip(&settled.claims.proofs))?;
        c.env.with_tables(&public, |env| settled.verify_with_trailer(&env.world, &env.of, &made.place, made.inbox, &pre.ledger.commitment(), made.tape.published().len()))?;
        // No word is given while a proof waits, and nothing is kept.
        checked::none_waits()?;
        let (after, whole) = After::of(&made.after, c.manifest.whole_every);
        if after.to_bytes() != unhex("what is signed of the state", &how.after_hex)? {
            return Err("another state after the batch than this member's".into());
        }
        // Whoever asks for the state under the root that this member signs has it from here.
        if let (Some(b), Some(states)) = (whole, &mut c.states) {
            states.put(made.after.seq, &b)?;
        }
        c.env.keep_admissions(&settled.claims.proofs)?;
        if let Some(s) = c.shown(&settled.batch.claims, &settled.claims.proofs)? {
            super::keep(&mut self.shows, seq, s);
        }
        // Both signatures depend on this durable write. Failure is fatal here,
        // unlike an unavailable settlement key, which need not block header votes.
        let stakes = Self::custody_stakes(c, seq)?;
        crate::da::keep(&c.dir.join("batches"), &made.header, c.walk(made.header.epoch), &coded, &stakes, self.index as usize)?;
        drop(coded);
        // What keeps it from this keeps nobody from the batch: L1 waits for as many as have to sign.
        let lacks = self.sign_settlement(c, &made, &public).err().map(|e| super::alert("settlement_not_signed", format!("batch {seq}: {e}")));
        let signature = self.key.sign(&cert_message(&digest_of(&settled.header))).to_bytes();
        let after_signature = self.key.sign(&after.message(&settled.header)).to_bytes();
        let r = WalRecord::CommitteeHeaderSig { seq, header_bytes: header, signature, after_signature };
        wal.append(&r).map_err(|e| e.to_string())?;
        self.said.apply(&r);
        // A vote alone does not commit a batch: this member lists what it was given until it signs the header of a batch that has it.
        self.parsed = None;
        self.given.has(&public.items);
        // The state after the one header it signs at this number: no other can follow. After a restart it makes it again, when it sees the batch certified.
        c.before.insert(seq + 1, std::sync::Arc::new(made.after));
        Ok(self.header_msg(c, seq).map(|m| send(from, m)).into_iter().chain(tells).chain(lacks).collect())
    }

    /// Everything this member said of the numbers from its floor on, as the log has it.
    fn all_said(&self) -> Vec<WalRecord> {
        let s = &self.said;
        let mut all = vec![WalRecord::CommitteeFloor { seq: s.committee_floor.0, pairs: s.committee_floor.1 }];
        all.extend(s.views.values().cloned().map(WalRecord::ViewStatement));
        for (&(number, phase), (round, cert)) in &s.certificates {
            all.push(WalRecord::ViewCertificate { number, phase, round: *round, cert: cert.clone() });
        }
        for ((seq, round, phase), (root, vote)) in &s.committee_votes {
            // The last stand of a number is the one that counts.
            all.push(WalRecord::CommitteeBallot {
                seq: *seq,
                round: *round,
                phase: *phase,
                batch_root: *root,
                stand: s.committee_stands[seq].clone(),
                vote_wire: vote.clone(),
            });
        }
        for (&(seq, round), (root, layer)) in &s.round_releases {
            all.push(WalRecord::RoundRelease { seq, round, batch_root: *root, layer: layer.clone() });
        }
        for (seq, r) in &s.committee_releases {
            let (stand, r) = (s.committee_stands[seq].clone(), r.clone());
            all.push(WalRecord::CommitteeRelease { seq: *seq, round: r.round, batch_root: r.root, stand, release_wire: r.release, slot_key: r.slot_key });
        }
        all.extend(s.committee_header_sigs.iter().map(|(seq, (h, sig, after))| WalRecord::CommitteeHeaderSig { seq: *seq, header_bytes: *h, signature: *sig, after_signature: *after }));
        for (&log_seq, &(inputs_root, zoda_da_root, ref vote_wire)) in &s.witness_seals {
            all.push(WalRecord::WitnessAnchorSeal {
                log_seq,
                inputs_root,
                zoda_da_root,
                vote_wire: vote_wire.clone(),
            });
        }
        if !s.flow_opened.is_empty() {
            all.push(WalRecord::FlowOrdersOpened { orders: s.flow_opened.iter().copied().collect() });
        }
        for (&(log_seq, venue_id), &(batch_digest, ref share_wire)) in &s.flow_share_releases {
            all.push(WalRecord::FlowShareRelease {
                log_seq,
                venue_id,
                batch_digest,
                // They are among all those above.
                orders: vec![],
                share_wire: share_wire.clone(),
            });
        }
        for (&(epoch, window), key_wire) in &s.window_releases {
            all.push(WalRecord::WindowRelease { epoch, window, key_wire: key_wire.clone() });
        }
        if !s.ggm_used.is_empty() {
            all.push(WalRecord::GgmTicketsUsed { runs: crate::wal::runs_of(&s.ggm_used) });
        }
        // Whose a ticket is, while this member has its keys: it signs for no other key, however often the log is written anew.
        let owners = self.tickets.as_ref().map(Keys::owners).unwrap_or_default();
        if !owners.is_empty() {
            all.push(WalRecord::GgmTicketOwners { owners });
        }
        for (&log_seq, &(batch_digest, ref tickets, ref tickets_wire)) in &s.ggm_ticket_releases {
            all.push(WalRecord::GgmTicketRelease {
                log_seq,
                batch_digest,
                tickets: tickets.clone(),
                tickets_wire: tickets_wire.clone(),
            });
        }
        for (&(epoch, seq), &(pool, batch_id)) in &s.tibe_locks {
            all.push(WalRecord::TibeLock { epoch, seq, pool, batch_id });
        }
        for (&pool, &w_digest) in &s.tibe_echoes {
            all.push(WalRecord::TibeEcho { pool, w_digest });
        }
        for (&pool, &(seq, w_digest)) in &s.tibe_consumed {
            let zeta_wire = s.tibe_zetas.get(&seq).filter(|z| z.0 == pool).map(|z| z.2.clone()).unwrap_or_default();
            all.push(WalRecord::TibeZeta { seq, pool, w_digest, zeta_wire });
        }
        all
    }

    /// One release of every seat this member owns, under the lock's digest.
    fn give_share(&mut self, c: &Common, wal: &mut Wal, seq: u64, digest: [u8; 32], of: &Inputs) -> Result<Option<(Vec<u8>, Option<Vec<u8>>)>, String> {
        let Some(sum) = &of.sum else { return Ok(None) };
        let holding = self.flow.as_ref().ok_or("this member has no Flow shares")?;
        let once: Vec<_> = of.once().copied().collect();
        holding.give_share(&c.flow_at(seq, true)?, wal, &mut self.said, seq, digest, sum, &once).map(Some)
    }

    /// The same of its keys of the tickets of the envelopes of `of`, which it has no more after this.
    fn give_keys(&mut self, c: &Common, wal: &mut Wal, seq: u64, digest: [u8; 32], of: &Inputs) -> Result<Option<Vec<u8>>, String> {
        Ok(match (&mut self.tickets, c.tickets.as_deref()) {
            (Some(keys), Some(t)) if !of.envelopes.is_empty() => {
                let (all, unwritten) = (of.envelopes.iter().map(ticket_of).collect::<Vec<_>>(), &mut self.tickets_unwritten);
                let wire = wal.record_ggm_release_once(&mut self.said, seq, digest, &all, || {
                    // Keys that the log did not take are still the keys of that seal: they cannot be made again.
                    if !unwritten.contains_key(&seq) {
                        let keys = keys.give(t, &all)?;
                        unwritten.insert(seq, (digest, tickets::encode_releases(&keys)));
                    }
                    let (was, wire) = &unwritten[&seq];
                    if *was == digest { Ok(wire.clone()) } else { Err("the keys of this number were made for other inputs".into()) }
                })?;
                self.tickets_unwritten.remove(&seq);
                Some(wire)
            }
            _ => None,
        })
    }

    /// Give its key of every window that is due and of which an entry waits to be opened. The log has each before it leaves, and has it again after a restart, so the others get the same whenever they get
    /// it. A member that has no keys of the epoch gives none.
    fn give_windows(&mut self, c: &mut Common, wal: &mut Wal) -> Result<Effects, String> {
        let shut: BTreeSet<_> = c.newest().sealed.values().filter(|p| p.piece.is_none()).map(|p| p.at).collect();
        let mut out = vec![];
        for at in shut {
            let was = self.said.window_releases.get(&at).cloned();
            let new = was.is_none();
            let wire = if let Some(was) = was {
                was
            } else {
                let own = c.env.windows.get(&at.0).and_then(|k| k.as_ref()).and_then(|k| self.windows.get(&(at.0, k.keys().first_slab)));
                let Some(own) = own.filter(|_| c.is_due(at)) else { continue };
                wal.record_window_release(&mut self.said, at, || own.release(at.1).map(|k| tickets::encode_releases(&[k])))?
            };
            for k in tickets::decode_releases(&wire).ok_or("a window's key in the log that does not read")? {
                c.has_window_key(at, k);
            }
            if new {
                out.extend(c.tell_keys_of(at));
            }
        }
        out.extend(c.tell_owed());
        out.extend(c.tell_window_keys());
        Ok(out)
    }

    /// Forward the checked signatures even on a vault that cannot slash
    /// for batch seals. Only the watchtower decides which faults L1 takes.
    fn tells(of: &AnchorSeal, seal: &SealWire) -> Option<NodeEffect> {
        let SealWire::Ed25519 { signers } = seal else { return None };
        let key = |(_, k, s): &(u16, String, String)| Some((<[u8; 32]>::try_from(hex::decode(k).ok()?).ok()?, <[u8; 64]>::try_from(hex::decode(s).ok()?).ok()?));
        let by: Vec<_> = signers.iter().filter_map(key).collect();
        Some(super::to_all(super::BroadcastTarget::AllWatchtowers, WireMsg::anchor_signed(of, &by)))
    }

    fn strip(&mut self, c: &mut Common, from: PeerId, msg: &WireMsg) -> Result<Effects, String> {
        let mut s = Strip::read(msg)?;
        if c.knows(&s) {
            return Ok(vec![]);
        }
        c.check_strip(&s)?;
        if let Some(own) = self.shows.remove(&s.header.seq) {
            s.shown = Some(own);
        }
        self.follows.take(c, from, &s, Some(self.index)).map(|t| t.1)
    }

    pub(super) fn on_msg(&mut self, c: &mut Common, wal: &mut Wal, from: PeerId, msg: WireMsg) -> Result<Effects, String> {
        if self.over && !matches!(msg, WireMsg::PublishDaStrip { .. } | WireMsg::SampleDa { .. } | WireMsg::FetchAdmission { .. } | WireMsg::DaSampleReply { .. }) {
            return Err("this member's epoch is over".into());
        }
        match msg {
            WireMsg::WakeView { number, producer, signature_hex } if c.manifest.two_gear.is_some() => {
                if c.chain.as_ref().is_some_and(|k| number < k.locked()) {
                    return super::wish::decision(c, from, number);
                }
                self.recover_view(c, wal)?;
                self.clock.wake(c, number, producer, &signature_hex);
                self.clock.tick(c, wal, &mut self.said, self.index, &self.key)
            }
            WireMsg::Wish { word } if c.manifest.two_gear.is_some() => {
                if c.chain.as_ref().is_some_and(|k| word.number < k.locked()) {
                    return super::wish::decision(c, from, word.number);
                }
                super::wish::prefer_report(c, &word)?;
                self.recover_view(c, wal)?;
                let mut out = self.clock.hear(c, from, word);
                out.extend(self.clock.tick(c, wal, &mut self.said, self.index, &self.key)?);
                Ok(out)
            }
            WireMsg::FetchTicketKey { lane_hex, ticket } => {
                let lane = lane_of_hex(&lane_hex)?;
                let key = own(&mut self.members, lane.epoch)?.publish(&lane, ticket).map_err(why)?;
                Ok(vec![send(from, WireMsg::TicketKeyReply { member: self.index, key_wire_hex: hex::encode(encode_ticket_key(&key)?) })])
            }
            WireMsg::ProposeBlind { lane_hex, batch_wire_hex, availability_wire_hex, valid_polka_hex, public_hex } => {
                self.propose(c, wal, from, &lane_hex, &batch_wire_hex, &availability_wire_hex, valid_polka_hex.as_deref(), public_hex.as_ref())
            }
            WireMsg::PolkaReached { polka_cert_hex } => self.polka(c, wal, from, &polka_cert_hex),
            WireMsg::RequestTicketRelease { batch_wire_hex, lock_cert_hex, public_hex } => self.release(c, wal, from, &batch_wire_hex, &lock_cert_hex, public_hex.as_ref()),
            WireMsg::CertifySettledBatch { at_seq, inbox, pre_state_hex, settled_wire_hex, sequencing, .. } => {
                self.certify(c, wal, from, at_seq, inbox, &pre_state_hex, settled_wire_hex.as_slice(), &sequencing)
            }
            WireMsg::AskSpan { first, last } => self.sign_span(c, from, first, last),
            WireMsg::PublishDaStrip { .. } => self.strip(c, from, &msg),
            WireMsg::SampleDa { seq, include_full_data } => Ok(super::sample(c, from, seq, include_full_data)),
            WireMsg::FetchAdmission { floor_hex, circuit_hex } => c.admission(from, &floor_hex, &circuit_hex),
            WireMsg::AdmissionReply { statement_words, zolean_cert_hex } => {
                let last = c.newest().admitted.clone();
                let lacks = c.env.lacks(&last)?;
                if !lacks.is_empty() {
                    c.env.admit(&lacks, statement_words, unhex("a certificate", &zolean_cert_hex)?)?;
                }
                Ok(vec![])
            }
            WireMsg::DaSampleReply { .. } => Ok(vec![]),
            WireMsg::InclusionList { list_hex, actions } => self.hear_list(c, from, &list_hex, actions),
            WireMsg::FetchTicketColumn { slab, ticket, of } => match of.filter(|seat| *seat != self.index) {
                None => Ok(vec![send(from, tickets::column_msg(&self.tickets.as_ref().ok_or("this member has no tickets")?.column((slab, ticket))?))]),
                Some(seat) => Ok(self.asks_for(c, Some(from), (slab, ticket), seat)),
            },
            WireMsg::TicketColumn { slab, ticket, column_hex } => self.hears_key(c, (slab, ticket), &unhex("a ticket's key", &column_hex)?),
            WireMsg::LeaseTicket { slab, ticket, owner_hex } => self.lease(c, wal, from, (slab, ticket), &owner_hex),
            WireMsg::TibePrepRequest { pool } => self.on_tibe_prep_request(c, from, pool),
            WireMsg::TibeLockOmega { batch_wire_hex, lock_cert_hex, pool, prep_bundle_hex } => {
                self.on_tibe_lock_omega(c, wal, from, &batch_wire_hex, &lock_cert_hex, pool, &prep_bundle_hex)
            }
            WireMsg::TibeCertW { seq, pool, w_cert_hex } => self.on_tibe_cert_w(c, wal, from, seq, pool, &w_cert_hex),
            WireMsg::TibeEchoCert { seq, pool, echo_cert_hex } => self.on_tibe_echo_cert(c, wal, from, seq, pool, &echo_cert_hex),
            WireMsg::ZeroLeakClearingRound { seq, batch_root_hex, roster, slot_idx, round, incoming_hex, public_hex, batch_wire_hex, lock_cert_hex } => {
                self.on_zero_leak_round(
                    c,
                    wal,
                    from,
                    seq,
                    &batch_root_hex,
                    &roster,
                    slot_idx,
                    round,
                    &incoming_hex,
                    public_hex.as_ref(),
                    batch_wire_hex.as_deref(),
                    lock_cert_hex.as_deref(),
                )
            }
            _ => Err("not a message for a member of the committee".into()),
        }
    }

    // --- Erasure-free adaptive lattice TIBE (`pqtr-c1`, `LatticeTibeMempool.lean`) ---

    fn on_tibe_prep_request(&mut self, c: &Common, from: PeerId, pool: u64) -> Result<Effects, String> {
        let (Some(tibe), Some(sec)) = (&c.tibe, &self.tibe_secret) else {
            return Err("this member has no lattice TIBE keys".into());
        };
        let bytes = if let Some(cached) = self.tibe_preps.get(&pool) {
            cached.clone()
        } else {
            let pkg = sec.deal_pool(tibe, pool);
            let encoded = tibe::encode_prep_package(&pkg);
            keep(&mut self.tibe_preps, pool, encoded.clone());
            encoded
        };
        Ok(vec![send(from, WireMsg::TibePrep { member: self.index, pool, package_hex: hex::encode(bytes) })])
    }

    #[allow(clippy::too_many_arguments)]
    fn on_tibe_lock_omega(
        &mut self,
        c: &mut Common,
        wal: &mut Wal,
        from: PeerId,
        batch_hex: &str,
        lock_hex: &str,
        pool: u64,
        prep_bundle_hex: &str,
    ) -> Result<Effects, String> {
        let tibe = c.tibe.clone().ok_or("this network has no lattice TIBE master key")?;
        if self.tibe_secret.is_none() {
            return Err("this member has no lattice TIBE secret".into());
        }
        let batch = decode_blind_batch(&unhex("a batch", batch_hex)?).ok_or("not a batch")?;
        let lock = decode_blind_cert(&unhex("a certificate", lock_hex)?).ok_or("not a certificate")?;
        let seq = batch.lane.seq;
        if batch.slotted().next().is_none() {
            return Err("tibe lock omega requested for a batch without sealed orders".into());
        }
        if !self.release_locked(c, wal, &batch, &lock)? {
            return Ok(c.ask_chain_of(from, None).into_iter().collect());
        }
        if self.said.committee_releases.get(&seq).is_none_or(|r| r.root != batch.root()) {
            return Ok(vec![]);
        }
        let tibe_id = TibeKeys::batch_tibe_id(&batch);
        // Check durable post-lock single-syndrome binding BEFORE touching any shares or replaying.
        let mut guard = self.said.tibe_guard.clone();
        guard
            .record_lock(tibe.params().release_budget(), pool, &tibe_id)
            .map_err(|e| format!("SignsOnce TIBE lock conflict at seq {seq}: {e:?}"))?;
        if let Some((was_pool, _, zeta_wire)) = self.said.tibe_zetas.get(&seq) {
            if *was_pool == pool && !zeta_wire.is_empty() {
                return Ok(vec![send(from, WireMsg::TibeZetaReply { seq, pool, zeta_wire_hex: hex::encode(zeta_wire) })]);
            }
        }
        if let Some(active) = self.tibe_active.get(&seq) {
            if active.pool == pool && active.batch.root() == batch.root() {
                return Ok(vec![send(from, WireMsg::TibeOmegaReply { seq, pool, omega_wire_hex: hex::encode(&active.omega_wire) })]);
            }
        }
        let pkgs = tibe::decode_prep_bundle(&unhex("tibe prep bundle", prep_bundle_hex)?).ok_or("malformed tibe prep bundle")?;
        let mut seen_dealers = BTreeSet::new();
        let mut dealer_seats = 0usize;
        for p in &pkgs {
            if p.pool != pool || p.dealer >= c.roster.len() || !seen_dealers.insert(p.dealer) {
                return Err("tibe prep bundle has duplicate, wrong-pool, or unknown dealer".into());
            }
            dealer_seats += tibe.seating.seats.get(p.dealer).copied().unwrap_or(0) as usize;
        }
        if dealer_seats < tibe.setup.prep_min_qualified() {
            return Err("tibe prep bundle has too few qualified dealer seats".into());
        }
        // Durable `Lock`-before-`ω` WAL write strictly BEFORE computing/emitting any `PreShare`.
        if !self.said.tibe_locks.contains_key(&(tibe_id.epoch, tibe_id.seq)) {
            let rec = WalRecord::TibeLock { epoch: tibe_id.epoch, seq: tibe_id.seq, pool, batch_id: tibe_id.batch_id };
            wal.append(&rec).map_err(|e| e.to_string())?;
            self.said.apply(&rec);
        }
        let sec = self.tibe_secret.as_ref().ok_or("this member has no lattice TIBE secret")?;
        let pool_shares = sec.receive_pool(&tibe, pool, &pkgs)?;
        let id_bytes = tibe_id.to_identity_bytes();
        let pre_shares: Vec<_> = pool_shares
            .iter()
            .map(|(seat_idx, ps)| {
                panzk_zkvm::solana_squared::lattice_tibe::PreShare::compute(
                    &tibe.ring,
                    &tibe.mpk,
                    &id_bytes,
                    *seat_idx,
                    pool,
                    ps,
                )
            })
            .collect();
        let omega = SignedOmega::sign(&self.key, self.index, seq, pool, batch.root(), tibe.params(), pre_shares);
        let omega_wire = omega.to_bytes(tibe.params());
        keep(
            &mut self.tibe_active,
            seq,
            ActiveTibeExtraction {
                pool,
                batch,
                pool_shares: Some(pool_shares),
                omega_wire: omega_wire.clone(),
                w_digest: None,
                w: None,
                echo_wire: None,
            },
        );
        Ok(vec![send(from, WireMsg::TibeOmegaReply { seq, pool, omega_wire_hex: hex::encode(omega_wire) })])
    }

    fn on_tibe_cert_w(&mut self, c: &Common, wal: &mut Wal, from: PeerId, seq: u64, pool: u64, w_cert_hex: &str) -> Result<Effects, String> {
        let tibe = c.tibe.as_ref().ok_or("this network has no lattice TIBE master key")?;
        if let Some((was_pool, _, zeta_wire)) = self.said.tibe_zetas.get(&seq) {
            if *was_pool == pool && !zeta_wire.is_empty() {
                return Ok(vec![send(from, WireMsg::TibeZetaReply { seq, pool, zeta_wire_hex: hex::encode(zeta_wire) })]);
            }
        }
        let Some(active) = self.tibe_active.get_mut(&seq).filter(|a| a.pool == pool) else {
            return Ok(vec![]);
        };
        if let Some(echo_wire) = &active.echo_wire {
            return Ok(vec![send(from, WireMsg::TibeEchoReply { seq, pool, echo_wire_hex: hex::encode(echo_wire) })]);
        }
        let omegas = tibe::decode_w_cert(tibe.params(), &unhex("tibe w cert", w_cert_hex)?).ok_or("malformed tibe w cert")?;
        let batch_root = active.batch.root();
        let mut seen_members = BTreeSet::new();
        let mut all_shares = Vec::new();
        for o in &omegas {
            if o.seq != seq || o.pool != pool || o.batch_root != batch_root || !seen_members.insert(o.member) {
                return Err("tibe w cert contains mismatched or duplicate member".into());
            }
            if !o.verify(&c.roster, &tibe.seating, tibe.params()) {
                return Err("tibe w cert contains invalid member signature".into());
            }
            all_shares.extend(o.shares.iter().cloned());
        }
        let salt = TibeKeys::batch_tibe_id(&active.batch).batch_id;
        let cert_w = tibe.certify_omega(&active.batch, pool, &all_shares, &salt)?;
        let mut guard = self.said.tibe_guard.clone();
        guard
            .record_echo(pool, cert_w.w_digest)
            .map_err(|e| format!("SignsOnce TIBE echo conflict at pool {pool}: {e:?}"))?;
        if !self.said.tibe_echoes.contains_key(&pool) {
            let rec = WalRecord::TibeEcho { pool, w_digest: cert_w.w_digest };
            wal.append(&rec).map_err(|e| e.to_string())?;
            self.said.apply(&rec);
        }
        let echo = SignedEcho::sign(&self.key, self.index, seq, pool, batch_root, cert_w.w_digest);
        let echo_wire = echo.to_bytes();
        active.w_digest = Some(cert_w.w_digest);
        active.w = Some(cert_w.w);
        active.echo_wire = Some(echo_wire.clone());
        Ok(vec![send(from, WireMsg::TibeEchoReply { seq, pool, echo_wire_hex: hex::encode(echo_wire) })])
    }

    fn on_tibe_echo_cert(&mut self, c: &Common, wal: &mut Wal, from: PeerId, seq: u64, pool: u64, echo_cert_hex: &str) -> Result<Effects, String> {
        let tibe = c.tibe.as_ref().ok_or("this network has no lattice TIBE master key")?;
        let sec = self.tibe_secret.as_ref().ok_or("this member has no lattice TIBE secret")?;
        if let Some((was_pool, _, zeta_wire)) = self.said.tibe_zetas.get(&seq) {
            if *was_pool == pool && !zeta_wire.is_empty() {
                return Ok(vec![send(from, WireMsg::TibeZetaReply { seq, pool, zeta_wire_hex: hex::encode(zeta_wire) })]);
            }
        }
        let Some(active) = self.tibe_active.get_mut(&seq).filter(|a| a.pool == pool) else {
            return Ok(vec![]);
        };
        let (Some(w_digest), Some(w)) = (active.w_digest, active.w.as_ref()) else {
            return Ok(vec![]);
        };
        let echoes = tibe::decode_echo_cert(&unhex("tibe echo cert", echo_cert_hex)?).ok_or("malformed tibe echo cert")?;
        let batch_root = active.batch.root();
        let mut seen_members = BTreeSet::new();
        let mut echoed_seats = 0usize;
        for e in &echoes {
            if e.seq != seq || e.pool != pool || e.batch_root != batch_root || e.w_digest != w_digest || !seen_members.insert(e.member) {
                return Err("tibe echo cert contains mismatched or duplicate echo".into());
            }
            if !e.verify(&c.roster) {
                return Err("tibe echo cert contains invalid signature".into());
            }
            echoed_seats += tibe.seating.seats.get(e.member as usize).copied().unwrap_or(0) as usize;
        }
        if echoed_seats < tibe.setup.threshold {
            return Err("tibe echo cert has fewer seats than threshold".into());
        }
        let mut guard = self.said.tibe_guard.clone();
        guard
            .consume_for_zeta(pool, w_digest)
            .map_err(|e| format!("SignsOnce TIBE zeta conflict at pool {pool}: {e:?}"))?;
        // Consume and erase `pool_shares` strictly on ζ release (`PoolShare` is `ZeroizeOnDrop`).
        let pool_shares = active.pool_shares.take().ok_or("tibe pool share already erased")?;
        if pool_shares.len() != sec.seat_shares.len() {
            return Err("tibe pool share count mismatch".into());
        }
        let mut rel_shares = Vec::with_capacity(pool_shares.len());
        for (ms, (seat_idx, ps)) in sec.seat_shares.iter().zip(pool_shares.into_iter()) {
            if ms.seat != seat_idx {
                return Err("tibe seat index mismatch".into());
            }
            rel_shares.push(panzk_zkvm::solana_squared::lattice_tibe::RelShare::compute(
                &tibe.ring,
                &tibe.mpk,
                pool,
                w_digest,
                w,
                ms,
                &ps,
            ));
        }
        let zeta = SignedZeta::sign(&self.key, self.index, seq, pool, batch_root, w_digest, tibe.params(), rel_shares);
        let zeta_wire = zeta.to_bytes(tibe.params());
        let rec = WalRecord::TibeZeta { seq, pool, w_digest, zeta_wire: zeta_wire.clone() };
        wal.append(&rec).map_err(|e| e.to_string())?;
        self.said.apply(&rec);
        Ok(vec![send(from, WireMsg::TibeZetaReply { seq, pool, zeta_wire_hex: hex::encode(zeta_wire) })])
    }

    /// Execute one round of the `(t, N)` zero-depth-leak clamped clearing MPC for a locked batch.
    /// Keeps this seat's Hint-MLWE decryption strictly local in `Zeroizing<CrtPoly>`, consumes
    /// single-use dealer-split preprocessing from `self.flow_zl_stock` (persisting the consumed
    /// slot tag before replying), and never transmits raw `FlowBatchShare`s or off-tick depth.
    #[allow(clippy::too_many_arguments)]
    fn on_zero_leak_round(
        &mut self,
        c: &mut Common,
        wal: &mut Wal,
        from: PeerId,
        seq: u64,
        batch_root_hex: &str,
        roster: &[u16],
        slot_idx: u32,
        round: u16,
        incoming_hex: &str,
        public_hex: Option<&PayloadBytes>,
        batch_wire_hex: Option<&str>,
        lock_cert_hex: Option<&str>,
    ) -> Result<Effects, String> {
        if !matches!(from, PeerId::Sequencer | PeerId::Producer(_)) {
            return Err("zero-leak clearing round from unauthorized peer".into());
        }
        if !c.env.pool.as_ref().is_some_and(|p| p.zero_leak_clearing) {
            return Err("zero-leak clearing is not enabled on this network".into());
        }
        let batch_root: Digest = unhex("batch_root", batch_root_hex)?.try_into().map_err(|_| "batch_root must be 50 bytes")?;
        let cache_key = (seq, batch_root, roster.to_vec(), slot_idx, round);
        if let Some(cached) = self.zero_leak_replies.get(&cache_key) {
            return Ok(vec![send(from, cached.clone())]);
        }
        let incoming = if incoming_hex.is_empty() { Vec::new() } else { unhex("zero_leak incoming", incoming_hex)? };
        if round == 0 {
            if self.zero_leak.as_ref().is_some_and(|(s, r, _, _, _)| *s == seq && *r != batch_root) {
                return Err("conflicting active zero-leak clearing session at this sequence".into());
            }
            let batch_raw = batch_wire_hex.ok_or("missing batch_wire_hex on round 0")?;
            let lock_raw = lock_cert_hex.ok_or("missing lock_cert_hex on round 0")?;
            let public = public_hex.ok_or("missing public_hex on round 0")?;
            let batch = decode_blind_batch(&unhex("a batch", batch_raw)?).ok_or("not a batch")?;
            let lock = decode_blind_cert(&unhex("a certificate", lock_raw)?).ok_or("not a certificate")?;
            if batch.lane.seq != seq || batch.root() != batch_root {
                return Err("zero-leak round 0 batch header mismatch".into());
            }
            if !self.release_locked(c, wal, &batch, &lock)? {
                return Ok(c.ask_chain(None).map(|m| send(from, m)).into_iter().collect());
            }
            let digest = PublicPart::digest(public.as_slice());
            let named = match &c.chain {
                Some(k) => k.block(seq).is_some_and(|b| b.public == digest && b.names(&batch)),
                None => digest == batch.public,
            };
            if !named {
                return Err("not the public part of the locked batch".into());
            }
            let p = self.public_part(public)?;
            if p.opens() || p.flow_paid_hex.is_some() {
                return Err("zero-leak clearing requires unopened locked inputs".into());
            }
            let (lock, above) = c.chain.as_ref().and_then(|k| k.lock_of(seq)).unwrap_or_else(|| (lock.clone(), vec![]));
            let com = c.committee_of(batch.lane.epoch).ok_or("unknown batch epoch committee")?;
            let lock_ctx = *com.locked_context(&lock, &batch, &above).map_err(why)?.dc();
            let of = Inputs::from_parsed(&c.env, c.tickets.as_deref(), seq, &p, public.as_slice())?;
            checked::none_waits()?;
            let sum = of.sum.as_ref().ok_or("zero-leak round 0 without flow sum")?;
            let pool = c.env.pool.as_ref().filter(|p| p.zero_leak_clearing).ok_or("zero-leak clearing is not enabled on this network")?;
            let key = pool.flow_key.as_ref().ok_or("missing flow epoch key")?;
            let secret = self.flow.as_ref().ok_or("this committee member holds no flow secret")?.price_secret(&c.flow_at(seq, true)?)?;
            if !roster.iter().any(|&s| u32::from(s) == self.index) {
                return Err("seat not in zero-leak roster".into());
            }
            let reserve = !pool.shielded.on_l1();
            // Persist mode reservation in WAL and verify no conflicting legacy full share was already recorded.
            let once: Vec<_> = of.once().copied().collect();
            let mode_tag = wal.record_flow_share_once(&mut self.said, seq, sum.venue_id, lock_ctx, &once, || Ok(b"ZLMODE01".to_vec()))?;
            if mode_tag != b"ZLMODE01" {
                return Err("conflicting legacy flow share already recorded in WAL for this batch".into());
            }
            // Permanently consume single-use dealer-split preprocessing slot (journaled with fsync before replying).
            let stock = self.flow_zl_stock.as_mut().ok_or("this committee member holds no zero-leak preprocessing stock")?;
            if !stock.has_slot(roster, slot_idx) {
                return Err(format!("zero-leak preprocessing slot ({roster:?}, {slot_idx}) unavailable or already consumed"));
            }
            if let Some(f) = &self.flow_zl_file {
                append_zl_used(&zl_used_path(f), &ZeroLeakSeatStock::slot_tag(roster, slot_idx))?;
            }
            let my_prep = stock.take_slot(roster, slot_idx).map_err(|e| format!("zero-leak stock consume: {e:?}"))?;
            let session = ZeroLeakSeatSession::new(secret, key, sum, seq, batch_root, pool.ladder, reserve, roster, slot_idx, my_prep)
                .map_err(|e| format!("zero-leak session init: {e:?}"))?;
            self.zero_leak_replies.retain(|(s, _, _, _, _), _| s + 4 >= seq);
            self.zero_leak = Some((seq, batch_root, roster.to_vec(), slot_idx, session));
        }
        let Some((_, _, _, _, session)) = self.zero_leak.as_mut().filter(|(s, r, ros, sl, _)| {
            *s == seq && *r == batch_root && ros.as_slice() == roster && *sl == slot_idx
        }) else {
            return Err("no active zero-leak clearing session for this batch/attempt".into());
        };
        let reply = match session.step(&incoming) {
            Ok(r) => r,
            Err(e) => {
                self.zero_leak = None;
                return Err(format!("zero-leak round {round} failed: {e:?}"));
            }
        };
        let msg = WireMsg::ZeroLeakClearingReply {
            seq,
            batch_root_hex: batch_root_hex.to_string(),
            roster: roster.to_vec(),
            slot_idx,
            member: self.index,
            round: reply.round,
            payload_hex: hex::encode(&reply.payload),
            signature_hex: hex::encode(reply.signature),
        };
        self.zero_leak_replies.insert((seq, batch_root, roster.to_vec(), slot_idx, reply.round), msg.clone());
        Ok(vec![send(from, msg)])
    }
}

fn zl_used_path(stock_path: &Path) -> PathBuf {
    let mut os = stock_path.as_os_str().to_os_string();
    os.push(".used");
    PathBuf::from(os)
}

fn append_zl_used(path: &Path, tag: &[u8; 32]) -> Result<(), String> {
    use std::io::Write as _;
    let mut of = std::fs::OpenOptions::new();
    of.create(true).append(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut of, 0o600);
    let mut f = of.open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    f.write_all(tag).and_then(|()| f.sync_all()).map_err(|e| format!("{}: {e}", path.display()))
}

#[cfg(all(test, feature = "litesvm-backend"))]
mod tests {
    use super::*;
    use crate::inputs::Shows;
    use crate::book::Entry;
    use crate::cli::{KeygenOptions, bootstrap_l1, generate_cluster_configs};
    use crate::config::RoleConfig;
    use crate::core::{NodeCore, NodeIn};
    use crate::l1::L1Adapter as _;
    use panzk_zkvm::solana_squared::{Deposit, solana_key};

    #[test]
    fn a_treasury_payment_requests_the_missing_certificate_before_a_vote() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions {
            max_seqs: 4, max_rounds: 1, tickets: 0, ticket_bits: 0, pool: false,
            ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        let cfg = RoleConfig::load(&made.committee[0]).unwrap();
        let mut node = NodeCore::open(&cfg, &made.manifest).unwrap();
        let c = &mut node.common;
        let pre = std::sync::Arc::make_mut(&mut c.genesis);
        let missing = ([3; 50], [4; 50]);
        pre.admitted.insert(missing);

        // At the assembly step, only a payment needs the missing admission.
        let mut p = PublicPart { slot: 1, ..PublicPart::default() };
        assert!(check_unopened(&mut c.env, pre, &p).unwrap().is_empty());
        p.items.push(MempoolAction::TreasuryPay {
            address_hex: hex::encode([5; 32]), payouts: vec![(hex::encode([6; 32]), 1)],
            vault_proof_wire_hex: "00".into(), wires: vec![],
        }.into());
        let lacks = check_unopened(&mut c.env, pre, &p).unwrap();
        let out = fetch_admissions(PeerId::Sequencer, &lacks);
        let asks = |m: &WireMsg| matches!(m, WireMsg::FetchAdmission { floor_hex, circuit_hex }
            if *floor_hex == hex::encode(missing.0) && *circuit_hex == hex::encode(missing.1));
        assert!(matches!(&out[..], [
            NodeEffect::Send { to: PeerId::Sequencer, msg: direct },
            NodeEffect::Broadcast { target: crate::core::BroadcastTarget::AllCommittee, msg: peers },
        ] if asks(direct) && asks(peers)), "{out:?}");
    }

    #[test]
    fn idle_committee_reuses_state_sealers_and_checked_inputs() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions {
            max_seqs: 4, max_rounds: 1, tickets: 0, ticket_bits: 0, pool: false,
            ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        let cfg = RoleConfig::load(&made.committee[0]).unwrap();
        let mut node = NodeCore::open(&cfg, &made.manifest).unwrap();
        let crate::core::Role::Committee(seat) = &mut node.of else { panic!("a committee member") };
        let c = &mut node.common;
        let before = c.newest_snapshot().clone();
        let roster = c.sealers(None).unwrap();
        for _ in 0..100 {
            seat.keep_terms(c).unwrap();
            assert!(std::sync::Arc::ptr_eq(&before, c.newest_snapshot()));
            assert!(std::sync::Arc::ptr_eq(&roster, &c.sealers(None).unwrap()));
        }
        let p = PublicPart { slot: 11, items: vec![MempoolAction::Name { tx_hex: "ab".repeat(40) }.into()], ..PublicPart::default() };
        let bytes = p.inputs();
        let (inputs, checked) = Inputs::read_public(&c.env, None, 1, &bytes).unwrap();
        assert_eq!(checked.to_bytes(), bytes);
        assert!(!inputs.opens());
        let count = crate::book::PUBLIC_READS.get();
        let request: PayloadBytes = bytes.clone().into();
        let first = seat.public_part(&request).unwrap();
        assert!(matches!(seat.may_take(c, 1, &request, false).unwrap(), VoteCheck::Ready));
        let again = seat.public_part(&bytes.clone().into()).unwrap();
        assert!(std::sync::Arc::ptr_eq(&first, &again));
        assert_eq!(crate::book::PUBLIC_READS.get() - count, 1);
        let mut noncanonical = bytes;
        noncanonical.push(b' ');
        assert!(Inputs::read_public(&c.env, None, 1, &noncanonical).is_err());
        assert!(seat.may_take(c, 1, &noncanonical.into(), false).is_err());
    }

    #[test]
    fn a_vote_without_a_header_does_not_retire_a_listed_action() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions {
            max_seqs: 4, max_rounds: 1, tickets: 0, ticket_bits: 0, pool: false,
            ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        let cfg = RoleConfig { wal_dir: dir.path().join("wal"), ..RoleConfig::load(&made.committee[0]).unwrap() };
        let mut node = NodeCore::open(&cfg, &made.manifest).unwrap();
        let crate::core::Role::Committee(seat) = &mut node.of else { panic!("a committee member") };
        let action = MempoolAction::Name { tx_hex: hex::encode([7; 40]) };
        let instance = node.common.env.instance;
        seat.list_action(&node.common, action.clone()).unwrap();
        assert_eq!(seat.given.list(&seat.key, instance, 0, 0).unwrap().0.log_seq, 1);
        let public = PublicPart { items: vec![action.into()], ..PublicPart::default() };
        assert!(matches!(seat.may_take(&mut node.common, 1, &public.inputs().into(), false).unwrap(), VoteCheck::Ready));
        // The batch that this member would vote for was never certified. The next list must still ask for its action.
        assert_eq!(seat.given.list(&seat.key, instance, 0, 1).unwrap().1.len(), 1);
        seat.given.has(&public.items);
        assert!(seat.given.list(&seat.key, instance, 0, 2).is_none());
    }

    /// Bytes that are no public part tell what is looked at first: who sent them, and not what they are. The proofs of a batch's orders are the most work that a message can ask of a member.
    #[test]
    fn a_batch_is_read_for_who_makes_batches_alone() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions {
            max_seqs: 4, max_rounds: 1, tickets: 0, ticket_bits: 0, pool: false,
            ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        let cfg = RoleConfig { wal_dir: dir.path().join("wal"), ..RoleConfig::load(&made.committee[0]).unwrap() };
        let mut node = NodeCore::open(&cfg, &made.manifest).unwrap();
        let (lane, public) = (node.common.com.lane(0, 0), b"no public part".to_vec());
        let (b, a) = BlindBatch::new(lane, [0; 50], 0, vec![], vec![], PublicPart::digest(&public)).unwrap();
        let mut told = |from| {
            let msg = WireMsg::ProposeBlind {
                lane_hex: hex::encode(lane.bytes()),
                batch_wire_hex: hex::encode(crate::wire::encode_blind_batch(&b)),
                availability_wire_hex: hex::encode(crate::wire::encode_availability(&a)),
                valid_polka_hex: None,
                public_hex: Some(public.to_vec().into()),
            };
            node.handle(NodeIn::Net { from, msg }).unwrap_err()
        };
        assert!(told(PeerId::Sequencer).contains("a public part"));
        for from in [PeerId::Committee(1), PeerId::Producer(0), PeerId::LightClient(0)] {
            assert!(told(from).contains("who makes none"), "{from:?}");
        }
    }

    #[test]
    fn a_members_word_for_the_next_entry_is_its_own() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions {
            max_seqs: 4, max_rounds: 1, tickets: 0, ticket_bits: 0, pool: false,
            ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        let cfg = RoleConfig { wal_dir: dir.path().join("wal"), ..RoleConfig::load(&made.committee[0]).unwrap() };
        let mut node = NodeCore::open(&cfg, &made.manifest).unwrap();
        let epoch = made.manifest.handoff().unwrap().epoch + 1;
        let word = |n: u8| WireMsg::HandoffSignature { epoch, member: 2, signature_hex: hex::encode([n; 64]) };
        node.handle(NodeIn::Net { from: PeerId::Committee(2), msg: word(1) }).unwrap();
        assert!(node.handle(NodeIn::Net { from: PeerId::Committee(1), msg: word(2) }).is_err());
        assert_eq!(node.common.terms.as_ref().unwrap().signers(), [2]);
    }

    /// A member takes the data that a quorum's header commits to and makes the state of that header from it. Whoever serves the batch may sign other data under the header, with the header's own opening or
    /// with one made for the other data, or a header that names the other data: no member takes any of them.
    #[test]
    fn a_member_takes_no_other_data_than_a_quorum_signed() {
        use crate::again::After;
        use crate::book::assemble;
        use crate::config::load_ed25519_signing_key;
        use crate::core::{Strip, strip_message};
        use panzk_zkvm::solana_squared::batch::{Availability, publish};
        use panzk_zkvm::solana_squared::operator::Certificate;
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions {
            max_seqs: 4, max_rounds: 1, tickets: 0, ticket_bits: 0, pool: false,
            ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        let key = |cfg: &std::path::Path| load_ed25519_signing_key(RoleConfig::load(cfg).unwrap().secret_key_file.unwrap()).unwrap();
        let (operator, members) = (key(&made.sequencer), made.committee.iter().map(|c| key(c)).collect::<Vec<_>>());
        let cfg = RoleConfig { wal_dir: dir.path().join("wal"), ..RoleConfig::load(&made.committee[0]).unwrap() };
        let mut node = NodeCore::open(&cfg, &made.manifest).unwrap();
        let every = node.common.manifest.whole_every;
        let pre = node.common.genesis.clone();
        let public = PublicPart { slot: 1, prices: [1, 1, 1000], ..PublicPart::default() };
        let a = assemble(&mut node.common.env, &pre, &public, &[], false).unwrap();
        let after = After::of(&a.after, every).0;
        let quorum = |m: &[u8]| Certificate {
            members: made.manifest.member_pubkeys().unwrap(),
            stakes: vec![],
            signatures: members.iter().enumerate().take(node.common.com.roster.quorum as usize).map(|(i, k)| (i as u32, k.sign(m).to_bytes())).collect(),
        };
        let good = Strip {
            header: a.header, cert: quorum(&cert_message(&digest_of(&a.header))), data: a.data.clone(), availability: a.availability.clone(), operator_sig: [0; 64],
            after_cert: quorum(&after.message(&a.header)), after, records: a.after.records.clone(), script: Some(a.script.to_bytes()), shown: None,
        };
        // The one who makes batches serves each, and signs it.
        let served = |s: Strip| Strip { operator_sig: operator.sign(&strip_message(&s.header, &s.data, &s.availability)).to_bytes(), ..s };
        let mut data = good.data.clone();
        data[0] ^= 1;
        let (zoda, coded) = publish(&data).unwrap();
        assert_ne!(zoda, a.header.zoda);
        let opened = |h: &Header| Availability::open(h, &data, &coded).unwrap();
        let named = Header { zoda, ..a.header };
        let short = Strip { data: good.data[..good.data.len() - 8].to_vec(), ..good.clone() };
        for (what, bad, why) in [
            ("a changed byte", Strip { data: data.clone(), ..good.clone() }, "does not open under the header"),
            ("a missing word", short, "does not open under the header"),
            ("another opening", Strip { data: data.clone(), availability: opened(&a.header), ..good.clone() }, "does not open under the header"),
            ("another header", Strip { header: named, data: data.clone(), availability: opened(&named), ..good.clone() }, "signed the header"),
        ] {
            let e = node.handle(NodeIn::Net { from: PeerId::Sequencer, msg: served(bad).to_msg() }).unwrap_err();
            assert!(e.contains(why), "{what}: {e}");
            assert_eq!(node.common.newest().seq, 0, "{what}");
        }
        node.handle(NodeIn::Net { from: PeerId::Sequencer, msg: served(good).to_msg() }).unwrap();
        let made = node.common.newest();
        assert_eq!((made.seq, made.ledger.commitment()), (1, a.header.post_state));
    }

    /// A seat that sends the members a batch of its own, in the last round there is, takes nobody's vote from the sequencer's.
    #[test]
    fn nobody_but_the_sequencer_has_a_batch_voted_on() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions {
            max_seqs: 4, max_rounds: 4, tickets: 0, ticket_bits: 0, pool: false,
            ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        let cfg = RoleConfig { wal_dir: dir.path().join("wal"), ..RoleConfig::load(&made.committee[0]).unwrap() };
        let mut node = NodeCore::open(&cfg, &made.manifest).unwrap();
        let propose = |node: &NodeCore, round: u8, slot: u8| {
            let lane = node.common.com.lane(0, round);
            // A member reads the public part that a batch names before it votes.
            let public = PublicPart { slot: slot.into(), ..PublicPart::default() }.to_bytes();
            let (b, a) = BlindBatch::new(lane, [0; 50], 0, vec![], vec![], PublicPart::digest(&public)).unwrap();
            WireMsg::ProposeBlind {
                lane_hex: hex::encode(lane.bytes()),
                batch_wire_hex: hex::encode(crate::wire::encode_blind_batch(&b)),
                availability_wire_hex: hex::encode(crate::wire::encode_availability(&a)),
                valid_polka_hex: None,
                public_hex: Some(public.to_vec().into()),
            }
        };
        let (theirs, ours) = (propose(&node, 3, 9), propose(&node, 0, 7));
        for from in [PeerId::Committee(1), PeerId::LightClient(0), PeerId::Prover(0)] {
            assert!(node.handle(NodeIn::Net { from, msg: theirs.clone() }).is_err(), "{from:?}");
        }
        let out = node.handle(NodeIn::Net { from: PeerId::Sequencer, msg: ours }).unwrap();
        assert!(matches!(&out[..], [NodeEffect::Send { to: PeerId::Sequencer, msg: WireMsg::CastVote { .. } }]), "{out:?}");
    }

    /// A producer that won its slot puts a successor of the committee into a batch that ends no epoch. No node can make that batch, so nobody votes for it: locked, it would be the last.
    #[test]
    fn nobody_votes_for_a_batch_that_hands_over_too_early() {
        use crate::book::assemble;
        use crate::core::producers::made_by;
        let built = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so");
        let so = std::fs::read(std::env::var_os("SOLANA_SQUARED_SBF_SO").unwrap_or_else(|| built.into())).expect("solana_squared_sbf.so");
        let dir = tempfile::tempdir().unwrap();
        let options = KeygenOptions { max_seqs: 8, producers: vec![400, 250, 200, 100, 50], seats: 5, slot_len: 1, ..KeygenOptions::new(dir.path().join("net")) };
        let made = generate_cluster_configs(&options).unwrap();
        let l1 = bootstrap_l1(&made.manifest, &so, &made.keys_dir).unwrap();
        let cfg = RoleConfig { wal_dir: dir.path().join("wal"), ..RoleConfig::load(&made.committee[0]).unwrap() };
        let mut node = NodeCore::open(&cfg, &made.manifest).unwrap();
        node.handle(NodeIn::L1Observed(l1.observe_vault().unwrap())).unwrap();
        let key = crate::config::load_ed25519_signing_key(made.keys_dir.join("producer-1.key")).unwrap();
        let slot = 3;
        let ask = |node: &NodeCore, public: &PublicPart| {
            let (c, public) = (&node.common, public.to_bytes());
            let (k, digest) = (c.chain.as_ref().unwrap(), PublicPart::digest(&public));
            let (prev, pair) = k.before(0).unwrap();
            let (blind, availability) = BlindBatch::new(c.com.lane(0, 0), prev, pair, vec![], vec![], made_by(&digest, &key.verifying_key().to_bytes(), slot)).unwrap();
            let block = k.unproved(&key, slot, [slot, 1, 2, 3], Some((blind.root(), blind.next_pair()))).unwrap();
            c.may_vote(&crate::core::Block { public: digest, ..block }, &crate::core::Body { blind, availability, public: public.into(), shows: Shows::default() })
        };
        let good = PublicPart { slot, ..PublicPart::default() };
        let early = PublicPart { rotation: Some(crate::l1::clean::Rotation { committee: [1; 32], epoch_key_hash: [2; 32] }), ..good.clone() };
        let state = node.common.genesis.clone();
        assert!(assemble(&mut node.common.env, &state, &good, &[], false).is_ok());
        assert!(assemble(&mut node.common.env, &state, &early, &[], false).err().unwrap().contains("epoch-closing"));
        ask(&node, &good).unwrap();
        assert!(ask(&node, &early).is_err_and(|e| e.contains("epoch-closing")), "a vote for a batch that nobody can make");
    }

    /// A member signs for no entry that it does not see in L1's queue itself: not one made up, not one changed, and none before it has seen L1.
    #[test]
    fn a_member_looks_the_queue_up_on_l1() {
        let built = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so");
        let so = std::fs::read(std::env::var_os("SOLANA_SQUARED_SBF_SO").unwrap_or_else(|| built.into())).expect("solana_squared_sbf.so");
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, pool: false, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let m = made.manifest;
        let l1 = bootstrap_l1(&m, &so, &made.keys_dir).unwrap();
        let cfg = RoleConfig { wal_dir: dir.path().join("wal"), ..RoleConfig::load(&made.committee[0]).unwrap() };
        let mut node = NodeCore::open(&cfg, &m).unwrap();
        let takes = |node: &NodeCore, seq: u64, inbox: u64, amounts: &[u64]| {
            let entry = |n: &u64| Entry { of: Deposit::value(*n, solana_key(&[7; 32])), brings: vec![] }.to_bytes().into();
            node.common.queued(seq, inbox, &PublicPart { deposits: amounts.iter().map(entry).collect(), ..PublicPart::default() })
        };
        l1.deposit(5_000_000, &solana_key(&[7; 32]), Some([7; 32])).unwrap();
        l1.deposit(6_000_000, &solana_key(&[7; 32]), Some([7; 32])).unwrap();
        assert!(takes(&node, 0, 0, &[5_000_000]).is_err(), "it has not looked");
        node.handle(NodeIn::L1Observed(l1.observe_vault().unwrap())).unwrap();
        for (inbox, amounts, ok) in [(0, &[5_000_000, 6_000_000][..], true), (1, &[6_000_000], true), (1, &[5_000_000], false), (0, &[5_000_001], false), (2, &[1], false)] {
            assert_eq!(takes(&node, 0, inbox, amounts).is_ok(), ok, "{amounts:?} from {inbox} on");
        }
    }

    /// A locked committee seat that lost `view_path` across restart must still emit
    /// a `report: None` wish so WISH entry sync progresses, throttle `FetchChain`
    /// retries via `self.sent`, never emit a report or vote before recovery, and
    /// immediately upgrade to `report: Some(...)` once its locked polka + path arrive.
    #[test]
    fn locked_seat_missing_view_path_emits_wish_and_throttles_ask_chain() {
        use crate::config::{TwoGear, load_ed25519_signing_key};
        use crate::core::Role;
        use panzk_zkvm::solana_squared::blind_seq::{Ballot, StandSnapshot};

        let dir = tempfile::tempdir().unwrap();
        let mut made = generate_cluster_configs(&KeygenOptions {
            max_seqs: 4, max_rounds: 2, tickets: 0, ticket_bits: 0, pool: false,
            producers: vec![30, 25, 20, 15, 10], seats: 16, slot_len: 1, two_gear: true,
            ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        made.manifest.two_gear = Some(TwoGear { fast_timeout_ms: 600, stall_slots: 12 });

        let mut members: Vec<NodeCore> = (0..5).map(|i| {
            let cfg = RoleConfig { wal_dir: dir.path().join(format!("wal-c{i}")), ..RoleConfig::load(&made.committee[i]).unwrap() };
            let mut n = NodeCore::open(&cfg, &made.manifest).unwrap();
            let l1 = crate::core::wish::synth_l1(&n.common, 10, 15);
            n.handle(NodeIn::L1Observed(l1)).unwrap();
            n.common.weigh().unwrap();
            n
        }).collect();
        let member_keys: Vec<SigningKey> = (0..5)
            .map(|i| load_ed25519_signing_key(RoleConfig::load(&made.committee[i]).unwrap().secret_key_file.unwrap()).unwrap())
            .collect();
        let prod0_key = load_ed25519_signing_key(RoleConfig::load(&made.producers[0]).unwrap().secret_key_file.unwrap()).unwrap();

        // Build a valid view-0 fast block X + 70-stake prevote polka for (seq=0, round=1).
        let (x, body_x, polka_x) = {
            let mut p0 = NodeCore::open(&RoleConfig { wal_dir: dir.path().join("wal-p0"), ..RoleConfig::load(&made.producers[0]).unwrap() }, &made.manifest).unwrap();
            let l1 = crate::core::wish::synth_l1(&p0.common, 10, 15);
            p0.handle(NodeIn::L1Observed(l1)).unwrap();
            p0.common.weigh().unwrap();
            let public = PublicPart { slot: 1, prices: [1, 1, 1000], ..PublicPart::default() }.to_bytes();
            let digest = PublicPart::digest(&public);
            let lane = p0.common.com.lane(0, 0);
            let (prev, pair) = p0.common.chain.as_ref().unwrap().before(0).unwrap();
            let (blind, availability) = BlindBatch::new(
                lane, prev, pair, vec![], vec![],
                crate::core::producers::proposed_by(&digest, &prod0_key.verifying_key().to_bytes(), 1, Some(0)),
            ).unwrap();
            let x = p0.common.chain.as_mut().unwrap().fast_block(&prod0_key, 1, 0, &blind, digest).unwrap();
            let body_x = crate::core::Body { blind, availability, public: public.into(), shows: Shows::default() };
            let ballot = Ballot { lane: p0.common.com.round(0, 1), phase: Phase::Prevote, batch: x.batch };
            let votes: Vec<_> = [0usize, 1, 3].into_iter().flat_map(|i| {
                let Role::Committee(s) = &members[i].of else { panic!() };
                s.members[&0].sign(&[ballot])
            }).collect();
            let polka_x = BlindCert::gather(&p0.common.com, ballot, &votes).unwrap();
            (x, body_x, polka_x)
        };

        // Simulate restarted locked seat 0 with BOTH stand locked at round 1 AND the persisted
        // ViewCertificate for polka_x in the WAL, while missing X on disk (the exact state a
        // precommitter has after losing its chain dir). Drive through `NodeIn::Tick` and
        // `NodeIn::Net(Wish)` so `recover_view` -> `clock.tick` runs end-to-end.
        let node0 = &mut members[0];
        node0.common.now_ms = 1_000;
        let cert_rec = WalRecord::ViewCertificate {
            number: 0,
            round: 1,
            phase: Phase::Prevote,
            cert: crate::wire::encode_blind_cert(&polka_x).unwrap(),
        };
        node0.wal.append(&cert_rec).unwrap();
        let Role::Committee(seat0) = &mut node0.of else { panic!() };
        seat0.said.apply(&cert_rec);
        seat0.said.committee_stands.insert(0, StandSnapshot { prevoted: Some(1), locked: Some((1, x.batch)), released: false });

        // Other peers [1, 2, 3, 4] (70 stake) wish for view 2 via real NodeIn::Net(Wish).
        let mut saw_wish = false;
        let mut fetch_chains = 0usize;
        for m in [1u32, 2, 3, 4] {
            let w = crate::core::wish::sign_word(&node0.common, 0, m, 2, None, &member_keys[m as usize]);
            let out = node0.handle(NodeIn::Net { from: PeerId::Committee(m), msg: WireMsg::Wish { word: w } }).unwrap();
            saw_wish |= out.iter().any(|e| matches!(e, NodeEffect::Broadcast { msg: WireMsg::Wish { word }, .. } if word.view == 2 && word.report.is_none()));
            fetch_chains += out.iter().filter(|e| matches!(e, NodeEffect::Send { msg: WireMsg::FetchChain { .. }, .. })).count();
        }
        // First tick at t=1000: if not already emitted when view 2 entered, `NodeIn::Tick` emits
        // `report: None` wish AND one `FetchChain` (never failing inside `recover_view`).
        let out1 = node0.handle(NodeIn::Tick { now_ms: 1_000, l1_slot: 15 }).unwrap();
        saw_wish |= out1.iter().any(|e| matches!(e, NodeEffect::Broadcast { msg: WireMsg::Wish { word }, .. } if word.view == 2 && word.report.is_none()));
        fetch_chains += out1.iter().filter(|e| matches!(e, NodeEffect::Send { msg: WireMsg::FetchChain { .. }, .. })).count();
        assert!(saw_wish, "locked seat with ViewCertificate in WAL must emit report: None wish via NodeIn::Tick");
        assert!(fetch_chains >= 1, "locked seat missing block must emit FetchChain");
        let Role::Committee(seat0) = &node0.of else { panic!() };
        assert!(seat0.said.views.get(&0).is_some_and(|w| w.view == 2 && w.report.is_none()));
        assert!(!seat0.clock.voting(&node0.common, &seat0.said, 0, 2));

        // Immediate next tick (< retry_ms): throttled, zero wish/FetchChain spam!
        let out2 = node0.handle(NodeIn::Tick { now_ms: 1_001, l1_slot: 15 }).unwrap();
        assert!(!out2.iter().any(|e| matches!(e, NodeEffect::Broadcast { msg: WireMsg::Wish { .. }, .. } | NodeEffect::Send { msg: WireMsg::FetchChain { .. }, .. })),
            "must throttle ask_chain and wish retries, got {out2:?}");

        // After retry_ms: re-emits `report: None` wish + one `FetchChain` through `NodeIn::Tick`.
        let retry = node0.common.retry_ms();
        let out3 = node0.handle(NodeIn::Tick { now_ms: 1_001 + retry, l1_slot: 15 }).unwrap();
        assert!(out3.iter().any(|e| matches!(e, NodeEffect::Broadcast { msg: WireMsg::Wish { word }, .. } if word.view == 2 && word.report.is_none())));
        assert_eq!(out3.iter().filter(|e| matches!(e, NodeEffect::Send { msg: WireMsg::FetchChain { .. }, .. })).count(), 1);

        // Deliver X + body (recover_view restores polka_x from the persisted WAL ViewCertificate!):
        // immediate upgrade to `report: Some(...)` with prior = polka_x!
        node0.common.take_one(PeerId::Producer(0), &x, Some(body_x.to_wire()), None).unwrap();
        let out4 = node0.handle(NodeIn::Tick { now_ms: 1_002 + retry, l1_slot: 15 }).unwrap();
        assert!(out4.iter().any(|e| matches!(e, NodeEffect::Broadcast { msg: WireMsg::Wish { word }, .. }
            if word.view == 2 && word.report.as_ref().is_some_and(|r| r.prior.as_ref().is_some_and(|p| p.0 == x.header.root())))));
        assert!(!out4.iter().any(|e| matches!(e, NodeEffect::Send { msg: WireMsg::FetchChain { .. }, .. })));
        let Role::Committee(seat0) = &node0.of else { panic!() };
        assert!(seat0.clock.voting(&node0.common, &seat0.said, 0, 2));
    }

    /// G1 / B1+B2+B3 regression for Counterexample B (convicting seat 1 / stake 25
    /// on [30, 25, 20, 15, 10], dropping total stake from 100 -> 75 so full-slab
    /// t=3 violates `shut`):
    /// - B1: an envelope already in a producer's draft is evicted on conviction with
    ///   an error to its sender, ticket issuance stops for the invalidated slab, and
    ///   later work builds cleanly.
    /// - B2: an unlocked non-polka block containing the envelope is re-doubted on
    ///   conviction and refused by `may_take(..., false)`.
    /// - B3 (G1): a block `X` that already earned a certified polka before conviction
    ///   is re-offered by a view-2 leader producer that NEVER held the polka before
    ///   conviction (having re-doubted `X` on conviction, then learning `polka_pre`
    ///   solely from member 0's `Wish` report while members 2 & 3 report `prior: None`),
    ///   and its real `in_turn`-emitted `ProposeBlock(X)` passes `prefer` +
    ///   `allow_before` + `may_take(..., true)` and locks under all 4 live members
    ///   including member 4 who held neither `X` nor `polka_pre` before conviction.
    #[test]
    fn conviction_handles_draft_unlocked_lottery_and_certified_polka_cleanly() {
        use crate::config::{TwoGear, load_ed25519_signing_key};
        use crate::core::{Role, decode_hex_exact};
        use crate::wire::{RpcRequest, RpcResponse, decode_vote};
        use panzk_zkvm::solana_squared::blind_seq::Ballot;
        use panzk_zkvm::solana_squared::slot_encrypt::ticket_lease::{TicketLease, TicketName};
        use panzk_zkvm::solana_squared::slot_encrypt::{Setup, seal_single_use_ticket, verify_all_ticket_columns};

        let dir = tempfile::tempdir().unwrap();
        let mut made = generate_cluster_configs(&KeygenOptions {
            max_seqs: 4, max_rounds: 4, tickets: 16, ticket_bits: 0, pool: false,
            producers: vec![30, 25, 20, 15, 10], seats: 16, slot_len: 1, two_gear: true,
            ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        made.manifest.two_gear = Some(TwoGear { fast_timeout_ms: 600, stall_slots: 12 });

        let mut members: Vec<NodeCore> = (0..5).map(|i| {
            let cfg = RoleConfig { wal_dir: dir.path().join(format!("wal-c{i}")), ..RoleConfig::load(&made.committee[i]).unwrap() };
            let mut n = NodeCore::open(&cfg, &made.manifest).unwrap();
            let l1 = crate::core::wish::synth_l1(&n.common, 10, 15);
            n.handle(NodeIn::L1Observed(l1)).unwrap();
            n.common.weigh().unwrap();
            n
        }).collect();
        let member_keys: Vec<SigningKey> = (0..5)
            .map(|i| load_ed25519_signing_key(RoleConfig::load(&made.committee[i]).unwrap().secret_key_file.unwrap()).unwrap())
            .collect();
        let prod0_key = load_ed25519_signing_key(RoleConfig::load(&made.producers[0]).unwrap().secret_key_file.unwrap()).unwrap();

        let l1_init = crate::core::wish::synth_l1(&members[0].common, 10, 15);
        let mut l1_convicted = l1_init.clone();
        l1_convicted.slot = 16;
        let prod1_pk: [u8; 32] = decode_hex_exact("prod1", &made.manifest.producers.as_ref().unwrap().list[1].ed25519_pubkey_hex).unwrap();
        let mem1_pk = members[0].common.roster[1];
        let drop_stake = made.manifest.producers.as_ref().unwrap().list[1].stake;
        l1_convicted.voters.retain(|v| v.key != prod1_pk && v.key != mem1_pk);
        for t in &mut l1_convicted.tables {
            t.left -= drop_stake;
        }

        // Build a valid full-slab (t=3, all 5 seats) leased SealedGgEnvelope on ticket (0, 0).
        let slab = made.manifest.ticket_slab.as_ref().unwrap().slab().unwrap();
        let setup = Setup::new_single_use(slab.seed, slab.roots.len()).unwrap();
        let cols: Vec<_> = (0..5).map(|i| {
            let Role::Committee(s) = &members[i].of else { panic!() };
            s.tickets.as_ref().unwrap().column((slab.slab_id, 0)).unwrap()
        }).collect();
        let keys = verify_all_ticket_columns(&setup, slab.epoch, slab.slab_id, 0, slab.tickets, &slab.roots, &cols).unwrap();
        let owner = SigningKey::from_bytes(&[0x42; 32]);
        let owner_pk = owner.verifying_key().to_bytes();
        let name = TicketName { vault: members[0].common.env.instance, epoch: slab.epoch, slab_id: slab.slab_id, ticket_j: 0 };
        let lease_word = name.lease_word(&owner_pk);
        let lease = TicketLease {
            owner: owner_pk,
            signatures: (0..5u32).map(|i| (i, member_keys[i as usize].sign(&lease_word).to_bytes())).collect(),
        };
        let env = seal_single_use_ticket(&setup, slab.epoch, slab.slab_id, 0, slab.threshold as usize, &keys, None, b"b123", &[0x33; 32])
            .unwrap().0
            .owned_by(members[0].common.env.instance, lease, |w| owner.sign(w).to_bytes());
        let env_action = MempoolAction::SealedGgEnvelope {
            envelope_wire_hex: hex::encode(env.to_bytes()),
            payer_pubkey_hex: None, fee: 0, fee_signature_hex: None,
        };
        let shows = crate::inputs::Shows {
            seal: None,
            tickets_hex: vec![hex::encode(crate::tickets::Opening::encode(cols.iter(), std::iter::empty()))],
        };

        // --- B1: envelope sits in Producer 0's draft, then seat 1 is convicted ---
        let mut p0 = NodeCore::open(&RoleConfig { wal_dir: dir.path().join("wal-p0"), ..RoleConfig::load(&made.producers[0]).unwrap() }, &made.manifest).unwrap();
        p0.handle(NodeIn::L1Observed(l1_init.clone())).unwrap();
        p0.common.weigh().unwrap();
        // Submit first so Producer 0 records `lacks[(0, 0)]`, then deliver all 5 columns so it enters `draft`.
        let sub_out = p0.handle(NodeIn::ClientRpc { req_id: 101, req: RpcRequest::SubmitAction { action: env_action.clone() } }).unwrap();
        assert!(!sub_out.iter().any(|e| matches!(e, NodeEffect::RpcReply { req_id: 101, resp: RpcResponse::Err(_) })),
            "valid pre-conviction envelope must queue/enter draft, got {sub_out:?}");
        for (i, col) in cols.iter().enumerate() {
            let col_out = p0.handle(NodeIn::Net { from: PeerId::Committee(i as u32), msg: crate::tickets::column_msg(col) }).unwrap();
            assert!(!col_out.iter().any(|e| matches!(e, NodeEffect::RpcReply { req_id: 101, resp: RpcResponse::Err(_) })),
                "column delivery must not reject valid envelope, got {col_out:?}");
        }
        // Tick once so Producer 0 runs `follow -> take` and moves the envelope into its live draft.
        let tick_out = p0.handle(NodeIn::Tick { now_ms: 100, l1_slot: 15 }).unwrap();
        assert!(!tick_out.iter().any(|e| matches!(e, NodeEffect::RpcReply { req_id: 101, resp: RpcResponse::Err(_) })),
            "valid pre-conviction envelope must enter draft on tick, got {tick_out:?}");
        // Conviction arrives while envelope is sitting in draft: immediately evicted with error to sender!
        let conv_out = p0.handle(NodeIn::L1Observed(l1_convicted.clone())).unwrap();
        assert!(conv_out.iter().any(|e| matches!(e, NodeEffect::RpcReply { req_id: 101, resp: RpcResponse::Err(msg) } if msg.contains("ticket not openable"))),
            "B1: conviction must evict unopenable envelope from draft with error reply, got {conv_out:?}");
        // Ticket issuance must refuse the invalidated slab.
        let ask_out = p0.handle(NodeIn::ClientRpc { req_id: 102, req: RpcRequest::GetTicket { owner_hex: hex::encode(owner_pk) } }).unwrap();
        assert!(ask_out.iter().any(|e| matches!(e, NodeEffect::RpcReply { req_id: 102, resp: RpcResponse::Err(_) })),
            "B1: must stop issuing tickets from invalidated slab, got {ask_out:?}");

        // Build scheduled block X + body carrying env_action and its ticket columns.
        let public_bytes = PublicPart {
            slot: 1, prices: [1, 1, 1000],
            items: vec![crate::book::PublicItem::from(env_action.clone())],
            open_tickets: vec![crate::tickets::number((slab.slab_id, 0))],
            ..PublicPart::default()
        }.to_bytes();
        let digest = PublicPart::digest(&public_bytes);
        let (prev, pair) = members[0].common.chain.as_ref().unwrap().before(0).unwrap();
        let (blind, availability) = BlindBatch::new(
            members[0].common.com.lane(0, 0), prev, pair, vec![], vec![],
            crate::core::producers::proposed_by(&digest, &prod0_key.verifying_key().to_bytes(), 1, Some(0)),
        ).unwrap();
        // One node at a time may hold the record of what a producer's key has signed.
        drop(p0);
        let mut p_builder = NodeCore::open(&RoleConfig { wal_dir: dir.path().join("wal-pb"), ..RoleConfig::load(&made.producers[0]).unwrap() }, &made.manifest).unwrap();
        p_builder.handle(NodeIn::L1Observed(l1_init.clone())).unwrap();
        let x = p_builder.common.chain.as_mut().unwrap().fast_block(&prod0_key, 1, 0, &blind, digest).unwrap();
        let body_x = crate::core::Body { blind, availability, public: public_bytes.into(), shows };

        // --- B2: unlocked block vouched before conviction is re-doubted & refused after conviction ---
        let mut c_b2 = NodeCore::open(&RoleConfig { wal_dir: dir.path().join("wal-b2"), ..RoleConfig::load(&made.committee[0]).unwrap() }, &made.manifest).unwrap();
        c_b2.handle(NodeIn::L1Observed(l1_init.clone())).unwrap();
        c_b2.common.take_one(PeerId::Producer(0), &x, Some(body_x.to_wire()), None).unwrap();
        assert!(c_b2.common.chain.as_ref().unwrap().doubts().is_empty(), "B2: block must be vouched before conviction");
        c_b2.handle(NodeIn::L1Observed(l1_convicted.clone())).unwrap();
        assert!(c_b2.common.chain.as_ref().unwrap().doubts().iter().any(|b| b.header.root() == x.header.root()),
            "B2: unlocked block with unopenable envelope must be re-doubted after conviction");
        let Role::Committee(seat_b2) = &mut c_b2.of else { panic!() };
        assert!(seat_b2.may_take(&mut c_b2.common, 0, &body_x.public, false).is_err(),
            "B2: may_take without certified polka must refuse unopenable envelope after conviction");

        // --- B3 (G1): polka forms BEFORE conviction, then seat 1 is convicted BEFORE lock -> X still locks ---
        // Dishonest leader only showed PolkaReached to seat 0 (30/75 > 1/3) and to NO producer;
        // seats 2, 3, 4 and the view-2 leader producer never received the polka before conviction.
        let ballot_pre = Ballot { lane: members[0].common.com.round(0, 1), phase: Phase::Prevote, batch: x.batch };
        let pre_votes: Vec<_> = [0usize, 1, 3].into_iter().flat_map(|i| {
            let Role::Committee(s) = &members[i].of else { panic!() };
            s.members[&0].sign(&[ballot_pre])
        }).collect();
        let polka_pre = BlindCert::gather(&members[0].common.com, ballot_pre, &pre_votes).unwrap();
        members[0].common.take_one(PeerId::Producer(0), &x, Some(body_x.to_wire()), None).unwrap();
        assert!(members[0].common.chain.as_mut().unwrap().prefer(&polka_pre).unwrap());

        // Identify the post-conviction view-2 scheduled leader producer, give it X + body_x
        // WITHOUT polka_pre, then convict seat 1 (stake 25) everywhere.
        for i in [0usize, 2, 3, 4] {
            members[i].handle(NodeIn::L1Observed(l1_convicted.clone())).unwrap();
            members[i].common.now_ms = 2_000;
        }
        let leader_pk = members[0].common.chain.as_ref().unwrap().scheduled(0, 1).unwrap();
        let leader_idx = (0..5usize)
            .find(|&i| load_ed25519_signing_key(RoleConfig::load(&made.producers[i]).unwrap().secret_key_file.unwrap()).unwrap().verifying_key().to_bytes() == leader_pk)
            .expect("scheduled view-2 leader");
        let mut leader_node = NodeCore::open(&RoleConfig { wal_dir: dir.path().join("wal-leader"), ..RoleConfig::load(&made.producers[leader_idx]).unwrap() }, &made.manifest).unwrap();
        leader_node.handle(NodeIn::L1Observed(l1_init.clone())).unwrap();
        leader_node.common.take_one(PeerId::Producer(0), &x, Some(body_x.to_wire()), None).unwrap();
        assert!(leader_node.common.chain.as_ref().unwrap().doubts().is_empty(), "B3: leader vouches X before conviction");
        leader_node.handle(NodeIn::L1Observed(l1_convicted.clone())).unwrap();
        assert!(leader_node.common.chain.as_ref().unwrap().doubts().iter().any(|b| b.header.root() == x.header.root()),
            "B3: leader without polka must re-doubt X on conviction");
        leader_node.common.now_ms = 2_000;

        // On the post-conviction scope, ONLY seat 0 (30/75 > 1/3) reports prior=polka_pre;
        // seats 2 (20) and 3 (15) report prior=None (total 65/75 > 2/3).
        let polka_hex = hex::encode(crate::wire::encode_blind_cert(&polka_pre).unwrap());
        let reports: Vec<_> = [0usize, 2, 3].into_iter().map(|i| {
            let tip = members[i].common.chain.as_ref().unwrap().tip().root();
            let prior = (i == 0).then(|| (x.header.root(), polka_hex.clone()));
            crate::core::wish::sign_word(
                &members[i].common, 0, i as u32, 2,
                Some(crate::wire::ViewReport { tip, prior }),
                &member_keys[i],
            )
        }).collect();
        // Deliver the 3 Wish reports to the leader producer, then tick past the 3Δ collection window:
        // prefer_report + view_path_certified must clear doubt and emit a real ProposeBlock(X) with polka_pre!
        for w in &reports {
            leader_node.handle(NodeIn::Net { from: PeerId::Committee(w.member), msg: WireMsg::Wish { word: w.clone() } }).unwrap();
        }
        let leader_out = leader_node.handle(NodeIn::Tick { now_ms: 2_200, l1_slot: 16 }).unwrap();
        let propose = leader_out.into_iter().find_map(|e| match e {
            NodeEffect::Broadcast { target: crate::core::BroadcastTarget::AllCommittee, msg: msg @ WireMsg::ProposeBlock { number: 0, round: 2, polka_hex: Some(_), proof: Some(_), .. } } => Some(msg),
            _ => None,
        }).expect("B3 (G1): view-2 leader without prior polka must emit ProposeBlock(X) from Wish reports");
        if let WireMsg::ProposeBlock { ref block_hex, .. } = propose {
            assert_eq!(crate::core::Common::block_of(block_hex).unwrap().header.root(), x.header.root());
        }
        // Deliver other members' view-2 wishes and tick so each live member enters view 2
        // with its own persisted ViewStatement report, then deliver the REAL leader-emitted ProposeBlock(X).
        let mut post_prevotes = vec![];
        for i in [0usize, 2, 3, 4] {
            for w in reports.iter().filter(|w| w.member != i as u32) {
                members[i].handle(NodeIn::Net { from: PeerId::Committee(w.member), msg: WireMsg::Wish { word: w.clone() } }).unwrap();
            }
            members[i].handle(NodeIn::Tick { now_ms: 2_000, l1_slot: 16 }).unwrap();
            let out_p = members[i].handle(NodeIn::Net { from: PeerId::Producer(leader_idx as u32), msg: propose.clone() }).unwrap();
            let out_t = members[i].handle(NodeIn::Tick { now_ms: 2_201, l1_slot: 16 }).unwrap();
            for e in out_p.into_iter().chain(out_t) {
                if let NodeEffect::Send { msg: WireMsg::CastVote { vote_wire_hex, .. }, .. } = e {
                    let v = decode_vote(&hex::decode(vote_wire_hex).unwrap()).unwrap();
                    if v.ballot.phase == Phase::Prevote && v.ballot.lane.round == 2 && v.ballot.batch == x.batch && !post_prevotes.contains(&v) {
                        post_prevotes.push(v);
                    }
                }
            }
        }
        assert_eq!(post_prevotes.len(), 4, "B3 (G1): all 4 live members (incl. member 4 who lacked X before conviction) must prevote leader-emitted polka'd X");
        // Gather post-conviction polka, deliver to all 4 -> precommits -> lock X!
        let ballot_post = Ballot { lane: members[0].common.com.round(0, 2), phase: Phase::Prevote, batch: x.batch };
        let polka_post = BlindCert::gather(&members[0].common.com, ballot_post, &post_prevotes).unwrap();
        let polka_post_hex = hex::encode(crate::wire::encode_blind_cert(&polka_post).unwrap());
        let mut post_precommits = vec![];
        for i in [0usize, 2, 3, 4] {
            let out = members[i].handle(NodeIn::Net { from: PeerId::Producer(leader_idx as u32), msg: WireMsg::PolkaReached { polka_cert_hex: polka_post_hex.clone() } }).unwrap();
            for e in out {
                if let NodeEffect::Send { msg: WireMsg::CastVote { vote_wire_hex, .. }, .. } = e {
                    let v = decode_vote(&hex::decode(vote_wire_hex).unwrap()).unwrap();
                    if v.ballot.phase == Phase::Precommit && v.ballot.lane.round == 2 && v.ballot.batch == x.batch && !post_precommits.contains(&v) {
                        post_precommits.push(v);
                    }
                }
            }
        }
        assert_eq!(post_precommits.len(), 4, "B3 (G1): all 4 live members must precommit X");
        let lock_ballot = Ballot { lane: members[0].common.com.round(0, 2), phase: Phase::Precommit, batch: x.batch };
        let lock_cert = BlindCert::gather(&members[0].common.com, lock_ballot, &post_precommits).unwrap();
        let c4 = &mut members[4].common;
        c4.chain.as_mut().unwrap().lock_by(&lock_cert, &c4.com, &c4.roster).unwrap();
        assert_eq!(c4.chain.as_ref().unwrap().locked(), 1, "B3 (G1): X must lock cleanly after conviction between polka and lock");
    }
}

#[cfg(all(test, feature = "litesvm-backend"))]
#[path = "slot_windows_test.rs"]
mod slot_windows_test;
