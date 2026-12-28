// SPDX-License-Identifier: AGPL-3.0-or-later
//! One process per operator. The relay only frames and fans out signed messages.
//! For a single-machine rehearsal, keygen uses the same messages in memory.

use std::fs;
use std::io::{Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use ed25519_dalek::SigningKey;
use panzk_zkvm::solana_squared::{
    flow_curve::FlowSeatSecret,
    flow_handover::ceremony::{
        BoardEvent, DisputeVerdict, Fault, MAX_FRAME, MAX_RECEIPT, MAX_SEATS, Member, Operator,
        Plan, Public, PublicBoard, QuorumPolicy, QuorumQual,
    },
    operator::roster_root,
};
use zeroize::Zeroizing;

use crate::config::{NetworkManifest, decode_hex_exact, load_ed25519_signing_key, write_private};
use crate::flow_member;
pub(super) use crate::l1::clean::stake_epoch::{seating_for, threshold};
use crate::slots::Seating;
use crate::wire::{HexBytes, WireMsg};

#[path = "flow_prepare.rs"]
mod prepare;
#[cfg(test)]
pub(crate) use prepare::CheckedReshare;

type Hash = [u8; 32];
const TIMEOUT: Duration = Duration::from_secs(600);

fn fault(e: Fault) -> String { format!("flow ceremony {e:?}") }
fn io(e: std::io::Error) -> String { format!("flow ceremony I/O {e}") }

fn allocation(n: usize, stakes: &[u64], pool: bool) -> Result<Seating, String> {
    if !pool || !(1..=MAX_SEATS).contains(&n) {
        return Err(format!("flow requires a public pool and 1 to {MAX_SEATS} members"));
    }
    seating_for(n, stakes).filter(|s| !s.seats.contains(&0))
        .ok_or_else(|| format!("private orders require exact Flow seating within {MAX_SEATS} seats for these stakes"))
}

pub(super) fn validate(n: usize, stakes: &[u64], pool: bool) -> Result<(), String> {
    allocation(n, stakes, pool).map(|_| ())
}

/// Local and deferred keygen must both be able to complete the first
/// deal before either writes the network. A later committee can differ,
/// so its limits are checked again with its own roster at reshare.
pub(super) fn preflight(n: usize, stakes: &[u64], pool: bool, first: Option<u64>, each: u64) -> Result<(), String> {
    let seating = allocation(n, stakes, pool)?;
    let slots = deal_window(&seating, first.unwrap_or(each), false)?;
    if seating.seats.iter().any(|&n| n != 1) {
        eprintln!("Weighted Flow requires a genesis deal for logical headers 0..{slots} (end exclusive). Every header counts. There is no automatic renewal.");
        if let Err(e) = deal_window(&seating, each, true) {
            eprintln!("A reshare with the same seating and --max-seqs {each} would fail. {e}");
        }
    }
    Ok(())
}

pub(super) fn window(batches: u64) -> Result<u32, String> {
    u32::try_from(batches).ok().filter(|s| (1..=panzk_zkvm::solana_squared::flow_share_proof::MOST_SLOTS).contains(s))
        .ok_or_else(|| "invalid Flow proof window".to_string())
}

/// Size of the largest FLOWDL01 before allocating the per-slot pads.
/// Plan::frame_limit is a receive limit clamped at MAX_FRAME. It cannot
/// distinguish a deal that fits from one that would be truncated. The
/// small PRSS format has no per-slot wire growth.
fn deal_window(seating: &Seating, batches: u64, reshare: bool) -> Result<u32, String> {
    use panzk_zkvm::solana_squared::{flow_curve::{FLOW_DEGREE, FLOW_RANK}, flow_handover::FLOW_VSS_ROWS};

    let slots = window(batches)?;
    let n = seating.seats.iter().map(|&s| u64::from(s)).sum::<u64>();
    let t = u64::from(seating.threshold);
    if n > MAX_SEATS as u64 || !(1..=n).contains(&t) {
        return Err("invalid Flow deal size".into());
    }
    if n > 10 {
        let (d, rank, rows) = (FLOW_DEGREE as u64, FLOW_RANK as u64, FLOW_VSS_ROWS as u64);
        let poly = 16 * d;
        // Degree zero is implicit on reshare. Each higher coefficient
        // includes its commitment, challenge and two response arrays.
        let zero = if reshare { 0 } else { 32 + rank*poly + 64*8 + poly + 32 + (rank+rows)*d*8 };
        let higher = (t-1) * ((rows+rank)*poly + 32 + rows*d*8);
        let sealed = n * (1088 + (rows+rank)*poly + 16);
        let pads = (t-1)*32 + (n-t+1)*(u64::from(slots)+2)*poly;
        let bytes = 42 + zero + higher + sealed + pads + 64;
        if bytes > MAX_FRAME as u64 {
            return Err(format!("Flow deal of {n} seats and {slots} slots needs {bytes} bytes, exceeding the {MAX_FRAME}-byte frame limit"));
        }
    }
    Ok(slots)
}

fn store(keys: &Path, owner: usize, seating: &Seating, shares: &[FlowSeatSecret]) -> Result<PathBuf, String> {
    if shares.is_empty() || !shares.iter().map(|s| u32::from(s.seat)).eq(seating.of(owner as u32)) {
        return Err(format!("incomplete Flow bundle for member {owner}"));
    }
    let path = keys.join(format!("committee-{owner}.flow.key"));
    let bytes = Zeroizing::new(flow_member::encode(shares)?);
    write_private(&path, &bytes)?;
    Ok(path)
}

fn write_public(dir: &Path, public: &Public) -> Result<(), String> {
    fs::write(dir.join("flow.public"), public.to_bytes()).map_err(io)?;
    fs::write(dir.join("flow.digest"), hex::encode(public.digest())).map_err(io)
}

// A receiver publishes its bundle and the agreed public files together, only
// after every receipt checked and every seat in the bundle activated.
fn publish(out: &Path, write: impl FnOnce(&Path) -> Result<(), String>) -> Result<(), String> {
    let parent = out.parent().ok_or("invalid Flow output directory")?;
    let tmp = tempfile::Builder::new().prefix(".flow-").tempdir_in(parent).map_err(io)?;
    write(tmp.path())?;
    if out.try_exists().map_err(io)? {
        return Err(format!("choose a new output directory, {} exists", out.display()));
    }
    fs::rename(tmp.path(), out).map_err(io)
}

fn public_keys(p: &Public) -> (String, String) {
    (hex::encode(p.key().to_bytes()), hex::encode(p.checks().to_bytes()))
}

fn report_seats(seating: &Seating) {
    if seating.seats.iter().any(|&k| k != 1) {
        eprintln!("Flow seat counts in member order {:?}, threshold {}", seating.seats, seating.threshold);
    }
}

fn write_result(dir: &Path, public: &Public, manifest: &mut NetworkManifest) -> Result<(), String> {
    write_public(dir, public)?;
    if public.epoch() == 0 {
        let pool = manifest.genesis_pool.as_mut().ok_or("missing pool")?;
        let (key, checks) = public_keys(public);
        pool.flow_epoch_key_hex = Some(key);
        pool.flow_share_keys_hex = Some(checks);
        manifest.save(dir.join("network.toml"))
    } else {
        fs::write(dir.join("flow.epoch"), public.key().to_bytes()).map_err(io)?;
        fs::write(dir.join("flow.checks"), public.checks().to_bytes()).map_err(io)
    }
}

fn checked_roster(manifest: &NetworkManifest) -> Result<(Vec<Hash>, Vec<u64>), String> {
    let ids = manifest.member_pubkeys()?;
    let stakes = manifest.stakes();
    let handoff = manifest.handoff()?;
    if handoff.instance != manifest.vault_address()? || handoff.committee_size as usize != ids.len()
        || handoff.members_root != roster_root(&ids, &stakes)
        || manifest.members.iter().enumerate().any(|(i, m)| m.index as usize != i)
        || ids.iter().collect::<std::collections::BTreeSet<_>>().len() != ids.len()
        || manifest.producers.as_ref().map(|p| p.keys()).transpose()?.is_some_and(|keys| keys != ids) {
        return Err("flow roster differs from the manifest handoff".into());
    }
    manifest.step_chain()?;
    Ok((ids, stakes))
}

/// Convenience for localnet, whose founder already makes and keeps every committee identity.
pub(super) fn local(instance: Hash, stakes: &[u64], members: &[(SigningKey, Hash)], keys: &Path, batches: u64,
    fresh: impl FnMut(&str) -> Result<Hash, String>) -> Result<Option<(String, String)>, String> {
    let seating = allocation(members.len(), stakes, true)?;
    local_with_seating(instance, members, &seating, keys, batches, fresh)
}

/// Localnet Flow ceremony over an explicit stake-weighted [`Seating`] (up to [`MAX_SEATS`] virtual seats).
pub(super) fn local_with_seating(
    instance: Hash, members: &[(SigningKey, Hash)], seating: &Seating, keys: &Path, batches: u64,
    mut fresh: impl FnMut(&str) -> Result<Hash, String>,
) -> Result<Option<(String, String)>, String> {
    if seating.seats.len() != members.len() || seating.seats.contains(&0) {
        return Err("each Flow member must own at least one seat".into());
    }
    let slots = deal_window(seating, batches, false)?;
    let ops = members.iter().enumerate().map(|(i, (key, _))| {
        Ok(Operator::new(key.clone(), fresh(&format!("flow operator {i}"))?))
    }).collect::<Result<Vec<_>, String>>()?;
    let roster = members.iter().zip(&ops).map(|((key, _), op)| {
        Member::verify(key.verifying_key().to_bytes(), &op.registration()).map_err(fault)
    }).collect::<Result<Vec<_>, _>>()?;
    let plan = Plan::new_seated(
        instance,
        fresh("flow attempt")?,
        0,
        slots,
        seating.threshold as usize,
        &seating.seats,
        roster,
        None,
    ).map_err(fault)?;
    let owners: Vec<usize> = seating
        .seats
        .iter()
        .enumerate()
        .flat_map(|(op_idx, &count)| std::iter::repeat_n(op_idx, count as usize))
        .collect();
    let (public, pending) = std::thread::scope(|scope| {
        let plan = &plan;
        let ops = &ops;
        let work = owners.iter().enumerate().map(|(seat_idx, &op_idx)| {
            scope.spawn(move || plan.deal(seat_idx as u16, &ops[op_idx]))
        }).collect::<Vec<_>>();
        let messages = work.into_iter().map(|w| w.join().unwrap_or(Err(Fault::LocalKey))).collect::<Result<Vec<_>, _>>()?;
        let transcript = &plan.collect(&messages)?;
        let pending = std::thread::scope(|s| {
            let work = owners.iter().enumerate().map(|(seat_idx, &op_idx)| {
                s.spawn(move || transcript.receive(seat_idx as u16, &ops[op_idx]))
            }).collect::<Vec<_>>();
            work.into_iter().map(|w| w.join().unwrap_or(Err(Fault::LocalKey))).collect::<Result<Vec<_>, _>>()
        })?;
        let receipts = pending.iter().map(|s| s.receipt().to_vec()).collect::<Vec<_>>();
        Ok((transcript.finish(&receipts)?, pending))
    }).map_err(fault)?;
    let shares = pending.into_iter().map(|p| p.activate(&public)).collect::<Result<Vec<_>, _>>().map_err(fault)?;
    // The founder's keys directory already holds other credentials. Stage the
    // entire deal first, then link without replacing any file, digest last.
    let root = keys.parent().ok_or("missing Flow key directory parent")?;
    let tmp = tempfile::Builder::new().prefix(".flow-").tempdir_in(root).map_err(io)?;
    let mut files = Vec::new();
    for owner in 0..members.len() {
        let range = seating.of(owner as u32);
        let src = store(tmp.path(), owner, seating, &shares[range.start as usize..range.end as usize])?;
        files.push((src, keys.join(format!("committee-{owner}.flow.key"))));
    }
    write_public(tmp.path(), &public)?;
    for name in ["flow.public", "flow.digest"] {
        files.push((tmp.path().join(name), root.join(name)));
    }
    fs::create_dir_all(keys).map_err(io)?;
    for (i, (src, dest)) in files.iter().enumerate() {
        if let Err(e) = fs::hard_link(src, dest) {
            for (_, installed) in &files[..i] {
                let _ = fs::remove_file(installed);
            }
            return Err(format!("{}: {e}", dest.display()));
        }
    }
    report_seats(seating);
    Ok(Some(public_keys(&public)))
}

fn board_threshold(n: usize, stakes: &[u64]) -> Result<usize, String> {
    let seating = allocation(n, stakes, true)?;
    if seating.seats.iter().any(|&k| k != 1) {
        return Err("Flow public board requires an exact one-seat-per-member allocation. Use the exact TCP ceremony".into());
    }
    Ok(seating.threshold as usize)
}

/// Non-interactive subset-activating public-board exchange carrying authenticated Flow ceremony posts
/// over node gossip (`WireMsg::FlowBoardPost`) or ZODA-published batch metadata (`PublicPart.flow_board`).
/// Activates deterministically once `>= N - f` (`> 2/3` stake) valid unrefuted deals and receipts accumulate.
pub struct BoardExchange {
    pub instance: Hash,
    pub attempt: Hash,
    pub first: u64,
    pub slots: u32,
    pub threshold: usize,
    pub ids: Vec<Hash>,
    pub stakes: Vec<u64>,
    pub fault_bound: usize,
    registrations: std::collections::BTreeMap<u16, Vec<u8>>,
    equivocated_registrations: std::collections::BTreeSet<u16>,
    posts: Vec<Vec<u8>>,
}

impl BoardExchange {
    pub fn new(
        instance: Hash,
        attempt: Hash,
        first: u64,
        slots: u32,
        threshold: usize,
        ids: Vec<Hash>,
        stakes: Vec<u64>,
        fault_bound: usize,
    ) -> Result<Self, String> {
        let n = ids.len();
        if !(1..=MAX_SEATS).contains(&n) || !(1..=n).contains(&threshold) || fault_bound.saturating_mul(3) >= n {
            return Err("invalid Flow public-board parameters".into());
        }
        if threshold != board_threshold(n, &stakes)? {
            return Err("Flow public-board threshold differs from the stake quorum".into());
        }
        Ok(Self {
            instance,
            attempt,
            first,
            slots,
            threshold,
            ids,
            stakes,
            fault_bound,
            registrations: std::collections::BTreeMap::new(),
            equivocated_registrations: std::collections::BTreeSet::new(),
            posts: Vec::new(),
        })
    }

    pub fn from_manifest(manifest: &NetworkManifest, attempt: &str, previous: Option<&Public>) -> Result<Self, String> {
        let (ids, stakes) = checked_roster(manifest)?;
        validate(ids.len(), &stakes, manifest.genesis_pool.is_some())?;
        let handoff = manifest.handoff()?;
        let (first, batches) = match previous {
            Some(old) => (old.checks().first + u64::from(old.checks().slots), manifest.max_seqs_per_epoch),
            None => (0, manifest.first_epoch_seqs.unwrap_or(manifest.max_seqs_per_epoch)),
        };
        let t = board_threshold(ids.len(), &stakes)?;
        Self::new(
            manifest.vault_address()?,
            *blake3::hash(attempt.as_bytes()).as_bytes(),
            first,
            window(batches)?,
            t,
            ids,
            stakes,
            handoff.fault_bound as usize,
        )
    }

    /// Encode one signed board post (`FLOWREG1`, `FLOWDL01`, `FLOWRS02`, `FLOWCMP1`, `FLOWANS1`, `FLOWESC1`, `FLOWWIT1`, `FLOWOK01`)
    /// as a node gossip message (`WireMsg::FlowBoardPost`).
    pub fn gossip_msg(&self, post: &[u8]) -> WireMsg {
        WireMsg::FlowBoardPost {
            attempt_hex: hex::encode(self.attempt),
            post_wire_hex: hex::encode(post),
        }
    }

    /// Encode all accumulated posts as shared hex-encoded bytes suitable for ZODA-published batch metadata (`PublicPart.flow_board`).
    pub fn to_zoda_board_hex(&self) -> Vec<HexBytes> {
        self.registrations
            .values()
            .chain(self.posts.iter())
            .map(|b| HexBytes::from(b.as_slice()))
            .collect()
    }

    /// Admit a signed `WireMsg::FlowBoardPost` from node gossip.
    pub fn admit_gossip(&mut self, msg: &WireMsg) -> Result<bool, String> {
        let WireMsg::FlowBoardPost { attempt_hex, post_wire_hex } = msg else {
            return Ok(false);
        };
        if decode_hex_exact::<32>("attempt_hex", attempt_hex)? != self.attempt {
            return Ok(false);
        }
        let wire = hex::decode(post_wire_hex).map_err(|e| format!("flow board post hex: {e}"))?;
        self.admit_bytes(&wire)?;
        Ok(true)
    }

    /// Admit posts carried in ZODA-published batch metadata (`PublicPart.flow_board`).
    pub fn admit_zoda_board(&mut self, hex_posts: &[HexBytes]) -> Result<(), String> {
        for h in hex_posts {
            let wire = h.strict().ok_or_else(|| "flow zoda board post hex: invalid hex".to_string())?;
            self.admit_bytes(wire)?;
        }
        Ok(())
    }

    /// Admit a raw signed Flow ceremony post onto the public board.
    pub fn admit_bytes(&mut self, wire: &[u8]) -> Result<(), String> {
        if wire.len() > MAX_FRAME || wire.len() < 8 {
            return Err("invalid flow board post length".into());
        }
        if &wire[..8] == b"FLOWREG1" {
            if wire.len() < 40 {
                return Err("short FLOWREG1 registration".into());
            }
            let pk: Hash = wire[8..40].try_into().expect("32");
            let idx = self.ids.iter().position(|id| *id == pk).ok_or("FLOWREG1 outside roster")?;
            Member::verify(pk, wire).map_err(fault)?;
            let seat = idx as u16;
            if self.equivocated_registrations.contains(&seat) {
                return Ok(());
            }
            if let Some(prev) = self.registrations.get(&seat) {
                if prev.as_slice() != wire {
                    // Permutation-invariant registration equivocation handling: never first-write-wins.
                    self.registrations.remove(&seat);
                    self.equivocated_registrations.insert(seat);
                }
                return Ok(());
            }
            self.registrations.insert(seat, wire.to_vec());
            return Ok(());
        }
        if !self.posts.iter().any(|p| p.as_slice() == wire) {
            self.posts.push(wire.to_vec());
        }
        Ok(())
    }

    pub fn roster(&self) -> Result<Vec<Member>, String> {
        if !self.equivocated_registrations.is_empty() {
            return Err(format!("equivocating FLOWREG1 registrations for seats {:?}", self.equivocated_registrations));
        }
        self.ids
            .iter()
            .enumerate()
            .map(|(i, &id)| {
                let reg = self
                    .registrations
                    .get(&(i as u16))
                    .ok_or_else(|| format!("missing FLOWREG1 registration for seat {i}"))?;
                Member::verify(id, reg).map_err(fault)
            })
            .collect()
    }

    pub fn plan<'a>(&self, previous: Option<(&'a Public, Vec<u16>)>) -> Result<Plan<'a>, String> {
        if self.threshold != board_threshold(self.ids.len(), &self.stakes)? {
            return Err("Flow public-board threshold differs from the stake quorum".into());
        }
        Plan::new_subset(
            self.instance,
            self.attempt,
            self.first,
            self.slots,
            self.threshold,
            self.roster()?,
            previous,
        )
        .map_err(fault)
    }

    fn policy(&self, n: usize, f: usize, stakes: &[u64]) -> Result<QuorumPolicy, String> {
        let min_seats = n.saturating_sub(f).max(1);
        if stakes.is_empty() {
            QuorumPolicy::supermajority(n, f).map_err(fault)
        } else {
            QuorumPolicy::by_stake(min_seats, stakes.to_vec()).map_err(fault)
        }
    }

    /// Build a [`PublicBoard`] populated with every post admitted so far, ready for `collect_qual` or `finish`.
    pub fn build_board<'a>(
        &self,
        plan: &'a Plan<'a>,
        old_policy: Option<QuorumPolicy>,
    ) -> Result<(PublicBoard<'a>, Vec<BoardEvent>), String> {
        if plan.recipients() != self.ids.len() || plan.threshold() != board_threshold(self.ids.len(), &self.stakes)? {
            return Err("Flow public board requires a matching unit-seat plan".into());
        }
        let receipt_policy = self.policy(self.ids.len(), self.fault_bound, &self.stakes)?;
        let dealer_policy = match old_policy {
            Some(p) => p,
            None => receipt_policy.clone(),
        };
        let mut board = PublicBoard::new(plan, dealer_policy, receipt_policy).map_err(fault)?;
        let mut events = Vec::with_capacity(self.posts.len());
        for post in &self.posts {
            match board.admit(post) {
                Ok(ev) => events.push(ev),
                Err(_) => {
                    // Ignore unauthenticated/malformed gossip spam; honest posts remain unaffected.
                }
            }
        }
        Ok((board, events))
    }

    /// Run full deterministic subset activation over all posts on the board (`>= N - f` / `> 2/3` stake).
    pub fn finalize(
        &self,
        previous: Option<(&Public, Vec<u16>, QuorumPolicy)>,
    ) -> Result<(Public, QuorumQual, Vec<u16>), String> {
        let (prev_arg, old_pol) = match previous {
            Some((p, cands, pol)) => (Some((p, cands)), Some(pol)),
            None => (None, None),
        };
        let plan = self.plan(prev_arg)?;
        let (board, _) = self.build_board(&plan, old_pol)?;
        board.finish().map_err(fault)
    }
}

/// Inspect the deterministic verdicts from a `BoardExchange` dispute round.
#[allow(dead_code)]
pub(super) fn board_verdicts(qual: &QuorumQual) -> &[DisputeVerdict] {
    &qual.verdicts
}

/// Fault-tolerant local subset ceremony (`>= N - f` / `> 2/3` stake): tolerates up to `f` offline operators
/// (identified by `offline_seats`) without stalling epoch key generation!
#[allow(dead_code)]
pub(super) fn local_subset(
    instance: Hash,
    stakes: &[u64],
    fault_bound: usize,
    members: &[(SigningKey, Hash)],
    offline_seats: &[usize],
    batches: u64,
    fresh: impl Fn(&str) -> Result<Hash, String>,
) -> Result<(Public, Vec<Option<FlowSeatSecret>>, QuorumQual, Vec<u16>), String> {
    let n = members.len();
    let t = board_threshold(n, stakes)?;
    let slots = window(batches)?;
    let ops = members
        .iter()
        .enumerate()
        .map(|(i, (key, _))| Ok(Operator::new(key.clone(), fresh(&format!("flow subset op {i}"))?)))
        .collect::<Result<Vec<_>, String>>()?;
    let ids: Vec<Hash> = members.iter().map(|(k, _)| k.verifying_key().to_bytes()).collect();
    let mut exchange = BoardExchange::new(
        instance,
        fresh("flow subset attempt")?,
        0,
        slots,
        t,
        ids,
        stakes.to_vec(),
        fault_bound,
    )?;
    for op in &ops {
        exchange.admit_bytes(&op.registration())?;
    }
    let plan = exchange.plan(None)?;
    let online: Vec<usize> = (0..n).filter(|i| !offline_seats.contains(i)).collect();
    let deals: Vec<Vec<u8>> = std::thread::scope(|s| {
        let plan = &plan;
        let ops = &ops;
        let hs: Vec<_> = online
            .iter()
            .map(|&i| s.spawn(move || plan.deal(i as u16, &ops[i]).map_err(fault)))
            .collect();
        hs.into_iter()
            .map(|h| h.join().unwrap_or_else(|_| Err("deal thread panicked".into())))
            .collect::<Result<Vec<_>, String>>()
    })?;
    for d in &deals {
        let msg = exchange.gossip_msg(d);
        exchange.admit_gossip(&msg)?;
    }
    let (board, _) = exchange.build_board(&plan, None)?;
    let (_, tr) = board.collect_qual().map_err(fault)?;
    let pending: Vec<(usize, _)> = std::thread::scope(|s| {
        let tr = &tr;
        let ops = &ops;
        let hs: Vec<_> = online
            .iter()
            .map(|&i| s.spawn(move || tr.receive(i as u16, &ops[i]).map(|p| (i, p)).map_err(fault)))
            .collect();
        hs.into_iter()
            .map(|h| h.join().unwrap_or_else(|_| Err("receive thread panicked".into())))
            .collect::<Result<Vec<_>, String>>()
    })?;
    for (_, p) in &pending {
        let msg = exchange.gossip_msg(p.receipt());
        exchange.admit_gossip(&msg)?;
    }
    let (public, qual, active) = exchange.finalize(None)?;
    let mut secrets: Vec<Option<FlowSeatSecret>> = (0..n).map(|_| None).collect();
    for (i, p) in pending {
        secrets[i] = Some(p.activate(&public).map_err(fault)?);
    }
    Ok((public, secrets, qual, active))
}

#[derive(Debug, clap::Subcommand)]
pub enum Action {
    /// Pre-deal one contiguous standalone producer window. Does not install it.
    Prepare(prepare::Prepare),
    /// Serve one TCP exchange. Each operator brings its own checked allocation.
    Relay {
        #[arg(long)]
        listen: SocketAddr,
        /// Number of receiving physical members, including those with multiple seats.
        #[arg(long)]
        seats: usize,
        /// Number of distinct old owners contributing selected seats on rotation.
        #[arg(long, default_value_t = 0)]
        old_dealers: usize,
        /// Minimum dealers for the unit-seat subset relay. Leave at zero for exact dealing.
        #[arg(long, default_value_t = 0)]
        min_dealers: usize,
        /// Pre-boundary cutoff in seconds before subset activation proceeds with `>= min_dealers`.
        #[arg(long, default_value_t = 60)]
        cutoff_secs: u64,
    },
    /// Non-interactive subset-activating public-board ceremony over a shared gossip / ZODA board directory (`>= N - f`).
    Board {
        /// The receiving roster's manifest, with its vault address and committee identities.
        #[arg(long)]
        network: PathBuf,
        /// Directory of authenticated public-board post files (`*.post`) synchronized via gossip or ZODA batch metadata.
        #[arg(long)]
        board_dir: PathBuf,
        /// Unique attempt name agreed by all participants.
        #[arg(long)]
        attempt: String,
        /// Write the common subset-activated public files to a new directory.
        #[arg(long)]
        out_dir: PathBuf,
        /// Optionally check that this member is active in the public result.
        #[arg(long)]
        identity: Option<PathBuf>,
        /// Optional pinned `flow.public` of the preceding epoch for subset-activating resharing.
        #[arg(long, requires = "pin")]
        previous: Option<PathBuf>,
        /// Digest agreed when the preceding epoch was installed, in hex.
        #[arg(long, requires = "previous")]
        pin: Option<String>,
    },
    /// Join as one receiving operator (--identity) or one old owner (--old-share).
    Join {
        /// The receiving roster's manifest, with its vault address and committee identities.
        #[arg(long)]
        network: PathBuf,
        #[arg(long)]
        relay: SocketAddr,
        /// Unique attempt name agreed by all participants. Change it on every retry.
        #[arg(long)]
        attempt: String,
        /// Committee Ed25519 key for all seats of this receiving operator.
        #[arg(long, required_unless_present = "old_share", conflicts_with = "old_share", requires = "out_dir")]
        identity: Option<PathBuf>,
        /// Write only this member's key and the common public result to a new directory.
        #[arg(long)]
        out_dir: Option<PathBuf>,
        /// Pinned flow.public of the preceding epoch.
        #[arg(long, requires_all = ["pin", "quorum"])]
        previous: Option<PathBuf>,
        /// Digest agreed when the preceding epoch was installed, in hex.
        #[arg(long, requires = "previous")]
        pin: Option<String>,
        /// Exactly the old threshold of virtual seat numbers in increasing order, comma separated.
        #[arg(long, value_delimiter = ',', requires = "previous")]
        quorum: Vec<u16>,
        /// Old dealer only. Supply this owner's complete committee-I.flow.key once.
        #[arg(long, requires = "previous", conflicts_with = "out_dir")]
        old_share: Option<PathBuf>,
    },
}

impl Action {
    pub fn run(self) -> Result<(), String> {
        match self {
            Self::Prepare(args) => args.run(),
            Self::Relay { listen, seats, old_dealers, min_dealers, cutoff_secs } => {
                let listener = TcpListener::bind(listen).map_err(io)?;
                // With port zero, announce the bound endpoint. A readiness probe would
                // itself take a place in this one-shot exchange.
                if listen.port() == 0 {
                    writeln!(std::io::stdout().lock(), "{}", listener.local_addr().map_err(io)?).map_err(io)?;
                }
                if min_dealers > 0 {
                    relay_once_subset(listener, seats, old_dealers, min_dealers, Duration::from_secs(cutoff_secs))
                } else {
                    relay_once(listener, seats, old_dealers)
                }
            }
            Self::Board { network, board_dir, attempt, out_dir, identity, previous, pin } => {
                let mut manifest = NetworkManifest::load(network)?;
                if attempt.is_empty() { return Err("give this attempt a name".into()); }
                let parent = previous.map(|path| {
                    let pin = decode_hex_exact("pin", pin.as_deref().ok_or("missing previous digest")?)?;
                    Public::from_bytes(pin, &read_bounded(&path)?).map_err(fault)
                }).transpose()?;
                let mut exchange = BoardExchange::from_manifest(&manifest, &attempt, parent.as_ref())?;
                for entry in fs::read_dir(&board_dir).map_err(io)? {
                    let path = entry.map_err(io)?.path();
                    if path.is_file() {
                        let bytes = read_bounded(&path)?;
                        let _ = exchange.admit_bytes(&bytes);
                    }
                }
                let prev_arg = parent.as_ref().map(|p| {
                    let old_n = p.key().num_seats();
                    let old_t = p.key().threshold_weight as usize;
                    let cands: Vec<u16> = (0..old_n as u16).collect();
                    let pol = QuorumPolicy { min_seats: old_t, stakes: vec![] };
                    (p, cands, pol)
                });
                let (public, qual, active) = exchange.finalize(prev_arg)?;
                if let Some(id_path) = identity {
                    let id = load_ed25519_signing_key(id_path)?.verifying_key().to_bytes();
                    if !active.iter().any(|&i| exchange.ids.get(usize::from(i)) == Some(&id)) {
                        return Err("identity has no active Flow receipt".into());
                    }
                }
                if let Some(parent) = out_dir.parent() { fs::create_dir_all(parent).map_err(io)?; }
                publish(&out_dir, |stage| write_result(stage, &public, &mut manifest))?;
                println!(
                    "Subset-activated Flow epoch {}  qual={} active={}  digest={}",
                    public.epoch(),
                    qual.dealers.len(),
                    active.len(),
                    hex::encode(public.digest())
                );
                Ok(())
            }
            Self::Join { network, relay, attempt, identity, out_dir, previous, pin, quorum, old_share } => {
                if identity.is_some() == old_share.is_some() || identity.is_some() != out_dir.is_some() {
                    return Err("use --identity with --out-dir or --old-share alone".into());
                }
                if previous.is_some() != pin.is_some() || previous.is_none() != quorum.is_empty()
                    || (old_share.is_some() && previous.is_none()) {
                    return Err("resharing requires --previous, --pin and --quorum together".into());
                }
                let mut manifest = NetworkManifest::load(network)?;
                let (ids, stakes) = checked_roster(&manifest)?;
                let seating = allocation(ids.len(), &stakes, manifest.genesis_pool.is_some())?;
                if manifest.genesis_pool.as_ref().is_some_and(|p| p.zero_leak_clearing)
                    && seating.seats.iter().any(|&k| k != 1) {
                    return Err("price-only clearing requires exactly one Flow seat per member".into());
                }
                let instance = manifest.vault_address()?;
                if attempt.is_empty() { return Err("give this attempt a name".into()); }
                let parent = previous.map(|path| {
                    let pin = decode_hex_exact("pin", pin.as_deref().ok_or("missing previous digest")?)?;
                    Public::from_bytes(pin, &read_bounded(&path)?).map_err(fault)
                }).transpose()?;
                let (first, batches) = match &parent {
                    Some(old) => {
                        check_quorum(instance, old, &quorum)?;
                        (old.checks().first + u64::from(old.checks().slots), manifest.max_seqs_per_epoch)
                    }
                    None => (0, manifest.first_epoch_seqs.unwrap_or(manifest.max_seqs_per_epoch)),
                };
                let slots = deal_window(&seating, batches, parent.is_some())?;
                let role = if let Some(path) = old_share {
                    Role::Old(old_deals(&path, parent.as_ref().ok_or("missing previous epoch")?, &quorum)?)
                } else {
                    let identity = load_ed25519_signing_key(identity.ok_or("missing identity")?)?;
                    let owner = ids.iter().position(|k| *k == identity.verifying_key().to_bytes()).ok_or("identity outside roster")?;
                    let out = out_dir.as_ref().ok_or("missing output directory")?;
                    if out.exists() { return Err(format!("choose a new output directory, {} exists", out.display())); }
                    Role::New(owner, Operator::new(identity, super::fresh_secret()?))
                };
                let session = Session {
                    instance, ids, attempt: *blake3::hash(attempt.as_bytes()).as_bytes(),
                    first, slots, seating,
                    previous: parent.as_ref().map(|p| (p, quorum)),
                };
                if let Some(Received { public, owner, shares, .. }) = session.join(relay, role)? {
                    let dir = out_dir.ok_or("missing output directory")?;
                    publish(&dir, |stage| {
                        store(&stage.join("keys"), owner, &session.seating, &shares)?;
                        write_result(stage, &public, &mut manifest)
                    })?;
                    report_seats(&session.seating);
                    if public.epoch() != 0 {
                        let end = first + u64::from(slots);
                        eprintln!("Staged Flow deal for logical headers {first}..{end} (end exclusive). These files do not activate it on a running network.");
                    }
                    if session.seating.seats.iter().any(|&k| k != 1) {
                        eprintln!("Flow member {owner} holds seats {:?} (end exclusive)", session.seating.of(owner as u32));
                    }
                    println!("Compare and pin this Flow digest before installing the epoch  {}", hex::encode(public.digest()));
                }
                Ok(())
            }
        }
    }
}

fn read_bounded(path: &Path) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::new();
    fs::File::open(path).map_err(io)?.take(MAX_FRAME as u64 + 1).read_to_end(&mut bytes).map_err(io)?;
    if bytes.len() > MAX_FRAME { return Err("oversize flow file".into()); }
    Ok(bytes)
}

fn check_quorum(instance: Hash, old: &Public, quorum: &[u16]) -> Result<(), String> {
    if old.instance() != instance { return Err("previous Flow key is for another vault".into()); }
    if quorum.len() != old.key().threshold_weight as usize
        || !quorum.windows(2).all(|w| w[0] < w[1])
        || quorum.iter().any(|&i| old.checks().keys.get(usize::from(i)).is_none_or(|k| *k == [0; 32])) {
        return Err(format!("--quorum needs exactly {} active old virtual seats in increasing order", old.key().threshold_weight));
    }
    Ok(())
}

/// The pinned parent authenticates each old dealer by its Flow signing key
/// and prover root. The receiving roster need not have the same owners.
fn old_deals(path: &Path, old: &Public, quorum: &[u16]) -> Result<Vec<FlowSeatSecret>, String> {
    selected_deals(path, old, quorum, None)
}

fn selected_deals(path: &Path, old: &Public, quorum: &[u16], owned: Option<std::ops::Range<u32>>) -> Result<Vec<FlowSeatSecret>, String> {
    let mut file = fs::File::open(path).map_err(io)?;
    let len = file.metadata().map_err(io)?.len();
    // A private bundle can exceed one network frame. Above ten seats a
    // deal holds full pads for at least a third of all seats at the strict
    // threshold. Three frames therefore bound even an entire roster's pads.
    if len == 0 || len > (3 * MAX_FRAME) as u64 {
        return Err("invalid old Flow bundle length".into());
    }
    // Allocate once so even a partial read or a decoding error wipes the bytes.
    let mut bytes = Zeroizing::new(vec![0u8; len as usize]);
    file.read_exact(&mut bytes).map_err(io)?;
    if file.read(&mut *Zeroizing::new([0u8; 1])).map_err(io)? != 0 {
        return Err("old Flow bundle changed while reading".into());
    }
    let mut shares = flow_member::decode(&bytes)?;
    drop(bytes);
    if owned.is_some_and(|range| !shares.iter().map(|s| u32::from(s.seat)).eq(range)) {
        return Err("expected the entire old Flow bundle of this identity".into());
    }
    let checks = old.checks();
    for share in &shares {
        if !share.is_of(old.key()) || !share.share_prover(checks.first, checks.slots)
            .is_ok_and(|p| p.is_of(checks)) {
            return Err(format!("old seat {} does not match the pinned Flow key and checks", share.seat));
        }
    }
    shares.retain(|s| quorum.binary_search(&s.seat).is_ok());
    if shares.is_empty() { return Err("old owner has no seat in --quorum".into()); }
    Ok(shares)
}

enum Role {
    New(usize, Operator),
    Old(Vec<FlowSeatSecret>),
}

struct Session<'a> {
    instance: Hash,
    ids: Vec<Hash>,
    attempt: Hash,
    first: u64,
    slots: u32,
    seating: Seating,
    previous: Option<(&'a Public, Vec<u16>)>,
}

struct Received {
    public: Public,
    owner: usize,
    shares: Vec<FlowSeatSecret>,
    evidence: Evidence,
}

/// Only commitments leave the TCP verification path. FLOWPUB1 includes
/// collect's transcript over the plan and all old packets in dealer order.
#[cfg_attr(not(test), allow(dead_code, reason = "Only the grant fixture reads the ceremony commitments"))]
struct Evidence {
    plan: Hash,
    registrations: Vec<Hash>,
    receipts: Vec<Hash>,
}

impl Session<'_> {
    fn join(&self, addr: SocketAddr, role: Role) -> Result<Option<Received>, String> {
        let stream = TcpStream::connect_timeout(&addr, Duration::from_secs(30)).map_err(io)?;
        let mut stream = Peer::new(stream, Instant::now() + TIMEOUT)?;
        match &role {
            Role::New(i, op) => {
                if self.seating.seats.iter().all(|&k| k == 1) {
                    stream.write_all(&[0, *i as u8]).map_err(io)?;
                } else {
                    stream.write_all(&[2, *i as u8, self.seating.seats[*i] as u8]).map_err(io)?;
                }
                send(&mut stream, &op.registration())?;
            }
            Role::Old(old) => {
                // Route by the first selected seat. One socket can send several
                // separate deals, including a non-contiguous subset of a bundle.
                let first = old.first().ok_or("no old dealer seats")?.seat as u8;
                if old.len() == 1 {
                    stream.write_all(&[1, first]).map_err(io)?;
                } else {
                    stream.write_all(&[3, first, old.len() as u8]).map_err(io)?;
                }
            }
        }
        let mut registrations = Vec::with_capacity(self.ids.len());
        let roster = self.ids.iter().map(|&id| {
            let wire = read(&mut stream, 2048)?;
            let member = Member::verify(id, &wire).map_err(fault)?;
            registrations.push(*blake3::hash(&wire).as_bytes());
            Ok(member)
        }).collect::<Result<Vec<_>, String>>()?;
        // Only our checked manifest determines the expansion. The signed plan
        // binds each repeated identity and transport key in virtual seat order.
        let plan = Plan::new_seated(self.instance, self.attempt, self.first, self.slots,
            self.seating.threshold as usize, &self.seating.seats, roster, self.previous.clone()).map_err(fault)?;
        match role {
            Role::Old(shares) => {
                for secret in shares {
                    let entropy = Zeroizing::new(super::fresh_secret()?);
                    send(&mut stream, &plan.reshare(&secret, *entropy).map_err(fault)?)?;
                }
                Ok(None)
            }
            Role::New(owner, op) => {
                let seats = self.seating.of(owner as u32);
                if self.previous.is_none() {
                    for seat in seats.clone() {
                        send(&mut stream, &plan.deal(seat as u16, &op).map_err(fault)?)?;
                    }
                }
                let deals = receive(&mut stream, plan.dealers().len(), plan.frame_limit())?;
                let transcript = plan.collect(&deals).map_err(fault)?;
                let pending = seats.map(|seat| transcript.receive(seat as u16, &op))
                    .collect::<Result<Vec<_>, _>>().map_err(fault)?;
                for p in &pending { send(&mut stream, p.receipt())?; }
                let mut receipts = receive(&mut stream, plan.recipients(), MAX_RECEIPT)?;
                let public = transcript.finish(&receipts).map_err(fault)?;
                let shares = pending.into_iter().map(|p| p.activate(&public))
                    .collect::<Result<Vec<_>, _>>().map_err(fault)?;
                // finish authenticated every supplied FLOWOK01 with the
                // physical identity at its virtual seat. TCP received exactly
                // N distinct receipts. Reorder by signed seat, never by socket.
                receipts.sort_unstable_by_key(|r| u16::from_le_bytes([r[8], r[9]]));
                let evidence = Evidence {
                    plan: plan.id(),
                    registrations,
                    receipts: receipts.iter().map(|r| *blake3::hash(r).as_bytes()).collect(),
                };
                Ok(Some(Received { public, owner, shares, evidence }))
            }
        }
    }
}

// Bound waiting across all routes and frames, including short reads/writes.
// A new seat in a bundle must not restart the timeout.
struct Peer {
    stream: TcpStream,
    deadline: Instant,
}

impl Peer {
    fn new(stream: TcpStream, deadline: Instant) -> Result<Self, String> {
        stream.set_nonblocking(false).map_err(io)?;
        Ok(Self { stream, deadline })
    }

    fn remaining(&self) -> std::io::Result<Duration> {
        self.deadline.checked_duration_since(Instant::now()).filter(|d| !d.is_zero())
            .ok_or_else(|| std::io::Error::new(std::io::ErrorKind::TimedOut, "Flow exchange deadline elapsed"))
    }
}

impl Read for Peer {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        self.stream.set_read_timeout(Some(self.remaining()?))?;
        self.stream.read(buf)
    }
}

impl Write for Peer {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        self.stream.set_write_timeout(Some(self.remaining()?))?;
        self.stream.write(buf)
    }
    fn flush(&mut self) -> std::io::Result<()> { self.stream.flush() }
}

fn send(stream: &mut Peer, frame: &[u8]) -> Result<(), String> {
    if frame.len() > MAX_FRAME { return Err("flow frame too large".into()); }
    stream.write_all(&(frame.len() as u32).to_le_bytes()).and_then(|_| stream.write_all(frame)).map_err(io)
}

fn read(stream: &mut Peer, max: usize) -> Result<Vec<u8>, String> {
    let mut len = [0; 4];
    stream.read_exact(&mut len).map_err(io)?;
    let n = u32::from_le_bytes(len) as usize;
    if n == 0 || n > max { return Err("invalid flow frame length".into()); }
    let mut frame = vec![0; n];
    stream.read_exact(&mut frame).map_err(io)?;
    Ok(frame)
}

fn receive(stream: &mut Peer, count: usize, max: usize) -> Result<Vec<Vec<u8>>, String> {
    (0..count).map(|_| read(stream, max)).collect()
}

fn broadcast(peers: &mut [Peer], messages: &[Vec<u8>]) -> Result<(), String> {
    for peer in peers {
        for message in messages { send(peer, message)?; }
    }
    Ok(())
}

/// Each route carries one registration per receiver and one deal or receipt
/// per contributing seat. The optional count only controls framing here.
/// Clients independently check the signed seat numbers against their own plan.
pub(super) fn relay_once(listener: TcpListener, n: usize, old_dealers: usize) -> Result<(), String> {
    // It has no manifest, and carries public and encrypted messages alone. Each operator that joins looks at the stakes itself.
    validate(n, &[], true)?;
    if old_dealers > MAX_SEATS { return Err("invalid old quorum size".into()); }
    listener.set_nonblocking(true).map_err(io)?;
    let deadline = Instant::now() + TIMEOUT;
    let mut new = std::collections::BTreeMap::new();
    let mut old = std::collections::BTreeMap::new();
    while new.len() + old.len() < n + old_dealers {
        if Instant::now() >= deadline { return Err("flow registration deadline elapsed".into()); }
        let mut stream = match listener.accept() {
            Ok((s, _)) => Peer::new(s, deadline)?,
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                std::thread::sleep(Duration::from_millis(20));
                continue;
            }
            Err(e) => return Err(io(e)),
        };
        let mut route = [0; 2];
        stream.read_exact(&mut route).map_err(io)?;
        let [tag, i] = route;
        let (role, count) = match tag {
            0 | 1 => (tag, 1),
            2 | 3 => {
                let mut count = [0];
                stream.read_exact(&mut count).map_err(io)?;
                (tag - 2, usize::from(count[0]))
            }
            _ => return Err("unexpected flow route".into()),
        };
        let group = match role {
            0 if usize::from(i) < n => &mut new,
            1 if usize::from(i) < MAX_SEATS && old.len() < old_dealers => &mut old,
            _ => return Err("unexpected flow route".into()),
        };
        if group.insert(i, (stream, count)).is_some() { return Err(format!("duplicate flow route {role}/{i}")); }
    }
    let old_routes = old.keys().copied().collect::<Vec<_>>();
    let (mut seats, counts): (Vec<_>, Vec<_>) = new.into_values().unzip();
    let (mut old, old_counts): (Vec<_>, Vec<_>) = old.into_values().unzip();
    for group in [&counts, &old_counts] {
        if group.contains(&0) || group.iter().sum::<usize>() > MAX_SEATS {
            return Err("invalid Flow route counts".into());
        }
    }
    // A routing failure names the socket only. Only verified frames establish a signer.
    let inputs = |sockets: &mut [Peer], phase: &str, routes: &[u8], counts: &[usize], max| {
        let mut messages = Vec::new();
        for (i, s) in sockets.iter_mut().enumerate() {
            for _ in 0..counts[i] {
                messages.push(read(s, max).map_err(|e| {
                    format!("{phase} on route {}: {e}", routes.get(i).copied().unwrap_or(i as u8))
                })?);
            }
        }
        Ok::<_, String>(messages)
    };
    let registrations = inputs(&mut seats, "registration", &[], &vec![1; n], 2048)?;
    broadcast(&mut seats, &registrations)?;
    broadcast(&mut old, &registrations)?;
    let (dealers, deals) = if old.is_empty() { (&mut seats, &counts) } else { (&mut old, &old_counts) };
    let packets = inputs(dealers, "deal", &old_routes, deals, MAX_FRAME)?;
    broadcast(&mut seats, &packets)?;
    drop(packets);
    let receipts = inputs(&mut seats, "receipt", &[], &counts, MAX_RECEIPT)?;
    broadcast(&mut seats, &receipts)
}

/// Fault-tolerant TCP relay variant: collects registrations from all seats, then proceeds once at least
/// `min_dealers` (`>= N - f`) deals and receipts arrive by `cutoff`, rather than aborting on 1 offline peer.
pub(super) fn relay_once_subset(
    listener: TcpListener,
    n: usize,
    old_dealers: usize,
    min_dealers: usize,
    cutoff: Duration,
) -> Result<(), String> {
    validate(n, &[], true)?;
    if old_dealers > MAX_SEATS || min_dealers == 0 || min_dealers > n {
        return Err("invalid subset relay parameters".into());
    }
    listener.set_nonblocking(true).map_err(io)?;
    let cutoff = cutoff.min(TIMEOUT);
    let deadline = Instant::now() + cutoff;
    let mut new = std::collections::BTreeMap::new();
    let mut old = std::collections::BTreeMap::new();
    let target = n + old_dealers;
    while new.len() + old.len() < target {
        if Instant::now() >= deadline {
            if new.len() >= min_dealers && (old_dealers == 0 || old.len() >= min_dealers) {
                break;
            }
            return Err(format!("flow subset relay cutoff elapsed with only {}/{min_dealers} seats", new.len()));
        }
        let mut stream = match listener.accept() {
            Ok((s, _)) => Peer::new(s, deadline)?,
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                std::thread::sleep(Duration::from_millis(20));
                continue;
            }
            Err(e) => return Err(io(e)),
        };
        let mut route = [0; 2];
        if stream.read_exact(&mut route).is_err() {
            continue;
        }
        let [role, i] = route;
        let group = match role {
            2 | 3 => return Err("non-unit Flow allocation requires the exact relay (omit --min-dealers)".into()),
            0 if usize::from(i) < n => &mut new,
            1 if usize::from(i) < MAX_SEATS && old.len() < old_dealers => &mut old,
            // Drop unexpected/unauthenticated routes instead of aborting the relay.
            _ => continue,
        };
        if group.contains_key(&i) {
            // Ignore duplicate route connections so one peer cannot DoS the subset relay.
            continue;
        }
        group.insert(i, stream);
    }
    let mut seats = new.into_values().collect::<Vec<_>>();
    let mut old = old.into_values().collect::<Vec<_>>();
    let collect_best_effort = |sockets: &mut [Peer], max: usize| -> Vec<Vec<u8>> {
        let mut out = Vec::new();
        let deadline = Instant::now() + cutoff;
        for s in sockets.iter_mut() {
            s.deadline = deadline;
            if let Ok(frame) = read(s, max) {
                out.push(frame);
            }
        }
        out
    };
    let broadcast_quorum = |peers: &mut [Peer], messages: &[Vec<u8>], min_delivered: usize, phase: &str| -> Result<(), String> {
        let mut delivered = 0usize;
        let deadline = Instant::now() + cutoff;
        for peer in peers.iter_mut() {
            peer.deadline = deadline;
            let mut ok = true;
            for message in messages {
                if send(peer, message).is_err() {
                    ok = false;
                    break;
                }
            }
            if ok {
                delivered += 1;
            }
        }
        if delivered < min_delivered {
            return Err(format!("subset relay {phase} delivered to only {delivered}/{min_delivered} peers"));
        }
        Ok(())
    };
    let regs = collect_best_effort(&mut seats, 2048);
    if regs.len() < min_dealers { return Err("insufficient registrations before cutoff".into()); }
    broadcast_quorum(&mut seats, &regs, min_dealers, "registrations")?;
    if !old.is_empty() {
        let min_old = min_dealers.min(old.len());
        broadcast_quorum(&mut old, &regs, min_old, "old-registrations")?;
    }
    let dealers = if old.is_empty() { &mut seats } else { &mut old };
    let packets = collect_best_effort(dealers, MAX_FRAME);
    if packets.len() < min_dealers { return Err("insufficient deals before cutoff".into()); }
    broadcast_quorum(&mut seats, &packets, min_dealers, "deals")?;
    let receipts = collect_best_effort(&mut seats, MAX_RECEIPT);
    if receipts.len() < min_dealers { return Err("insufficient receipts before cutoff".into()); }
    broadcast_quorum(&mut seats, &receipts, min_dealers, "receipts")
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::{GeneratedCluster, KeygenOptions, generate_with_flow};
    use dreggference_wire::pool5::DrgPool5Note;
    use panzk_zkvm::solana_squared::{
        flow_curve::{FlowBatchAggregate, FlowOrderSpec, FlowSide, encrypt_flow_limit_order,
            flow_escrow_app_tag, reconstruct_excess_demand, sum_flow_batch},
        flow_keeper::{FlowPayee, flow_terms},
        flow_share_proof::verify_flow_share,
    };

    #[test]
    fn flow_recovery_window_fits_operator_frames() {
        let weighted = seating_for(5, &[30, 25, 20, 15, 10]).unwrap();
        assert_eq!(weighted.seats.iter().sum::<u32>(), 11);
        assert_eq!(weighted.threshold, 8);
        // A standalone network can have a shorter first deal. A future
        // same-roster reshare with the larger size cannot fit its frame.
        let stakes = [30, 25, 20, 15, 10];
        preflight(5, &stakes, true, Some(512), 16_384).unwrap();
        assert!(deal_window(&weighted, 16_384, true).is_err());
        assert_eq!(deal_window(&weighted, 7_924, false), Ok(7_924));
        assert!(deal_window(&weighted, 7_925, false).is_err());
        let tmp = tempfile::tempdir().unwrap();
        let out = tmp.path().join("oversize");
        for defer in [false, true] {
            let o = KeygenOptions {
                producers: stakes.to_vec(), seats: 16, first_epoch: Some(7_925), max_seqs: 512,
                ..KeygenOptions::new(&out)
            };
            let err = generate_with_flow(&o, false, defer).err().expect("reject oversized genesis");
            assert!(err.contains("frame limit"), "{err}");
            assert!(!out.exists());
            let custody = KeygenOptions {
                first_epoch: Some(512), max_seqs: crate::quorum_seat::MOST_BATCHES + 1, custody: true, ..o
            };
            let err = generate_with_flow(&custody, false, defer).err().expect("reject oversized signing schedule");
            assert!(err.contains("epoch of a custody network"), "{err}");
            assert!(!out.exists());
        }
        for reshare in [false, true] {
            assert_eq!(deal_window(&weighted, 256, reshare), Ok(256));
            assert!(deal_window(&weighted, 8192, reshare).unwrap_err().contains("frame limit"));
            assert_eq!(deal_window(&seating_for(4, &[]).unwrap(), 8192, reshare), Ok(8192));
        }
    }

    fn deferred(dir: PathBuf, producers: Vec<u64>) -> GeneratedCluster {
        let options = KeygenOptions {
            producers, seats: 20, tickets: 0, max_seqs: 2, first_epoch: Some(2),
            max_rounds: 1, ticket_bits: 1,
            // Keep the same vault while changing the entire receiving roster.
            drawn: Some([42; 32]),
            ..KeygenOptions::new(dir)
        };
        let made = generate_with_flow(&options, false, true).unwrap();
        assert!(made.manifest.genesis_pool.as_ref().unwrap().flow_key().unwrap().is_none());
        assert!(!fs::read_dir(&made.keys_dir).unwrap()
            .any(|e| e.unwrap().file_name().to_string_lossy().ends_with(".flow.key")));
        made
    }

    fn bundle(round: &Path, i: usize) -> PathBuf {
        round.join(format!("{i}/keys/committee-{i}.flow.key"))
    }

    fn exchange(made: &GeneratedCluster, round: &Path, previous: Option<(&Path, &Seating, &[u16])>) -> Public {
        fs::create_dir(round).unwrap();
        let n = made.manifest.members.len();
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let relay = listener.local_addr().unwrap();
        let join = |i: usize, old_share: Option<PathBuf>| Action::Join {
            network: made.network.clone(), relay,
            attempt: if previous.is_none() { "genesis" } else { "rotate" }.into(),
            identity: old_share.is_none().then(|| made.keys_dir.join(format!("committee-{i}.ed25519.key"))),
            out_dir: old_share.is_none().then(|| round.join(i.to_string())),
            previous: previous.map(|(dir, _, _)| dir.join("0/flow.public")),
            pin: previous.map(|(dir, _, _)| fs::read_to_string(dir.join("0/flow.digest")).unwrap()),
            quorum: previous.map_or_else(Vec::new, |(_, _, q)| q.to_vec()),
            old_share,
        };
        let mut actions = (0..n).map(|i| join(i, None)).collect::<Vec<_>>();
        if let Some((dir, seating, quorum)) = previous {
            for i in 0..seating.seats.len() {
                if seating.of(i as u32).any(|s| quorum.contains(&(s as u16))) {
                    actions.push(join(i, Some(bundle(dir, i))));
                }
            }
            assert!(actions.len() - n < quorum.len(), "several distinct deals on one old connection");
            assert!(actions.len() - n < seating.seats.len(), "at least one old owner away");
        }
        let old = actions.len() - n;
        std::thread::scope(|s| {
            let server = s.spawn(move || relay_once(listener, n, old));
            let clients = actions.into_iter().rev().map(|action| {
                std::thread::Builder::new().stack_size(16 << 20).spawn_scoped(s, move || action.run()).unwrap()
            }).collect::<Vec<_>>();
            for client in clients { client.join().unwrap().unwrap(); }
            server.join().unwrap().unwrap();
        });
        let pin = fs::read_to_string(round.join("0/flow.digest")).unwrap();
        let state = fs::read(round.join("0/flow.public")).unwrap();
        let public = Public::from_bytes(decode_hex_exact("pin", &pin).unwrap(), &state).unwrap();
        for i in 0..n {
            let dir = round.join(i.to_string());
            assert_eq!(fs::read_to_string(dir.join("flow.digest")).unwrap(), pin);
            assert_eq!(fs::read(dir.join("flow.public")).unwrap(), state);
            assert_eq!(fs::read_dir(dir.join("keys")).unwrap().count(), 1);
            assert!(bundle(round, i).is_file());
            if previous.is_none() {
                let net = NetworkManifest::load(dir.join("network.toml")).unwrap();
                let pool = net.genesis_pool.unwrap();
                assert_eq!(pool.flow_key().unwrap().as_ref(), Some(public.key()));
                assert_eq!(pool.flow_share_keys_hex.unwrap(), hex::encode(public.checks().to_bytes()));
            } else {
                assert_eq!(fs::read(dir.join("flow.epoch")).unwrap(), public.key().to_bytes());
                assert_eq!(fs::read(dir.join("flow.checks")).unwrap(), public.checks().to_bytes());
            }
        }
        public
    }

    // Open with proved contributions only. Each owner reads one private file.
    fn open(round: &Path, public: &Public, seating: &Seating, sum: &FlowBatchAggregate) {
        let checks = public.checks();
        let seq = checks.first;
        let mut replies = Vec::new();
        for i in 0..seating.seats.len() {
            let path = bundle(round, i);
            #[cfg(unix)] {
                use std::os::unix::fs::PermissionsExt as _;
                assert_eq!(fs::metadata(&path).unwrap().permissions().mode() & 0o777, 0o600);
            }
            let bytes = Zeroizing::new(fs::read(&path).unwrap());
            let shares = flow_member::decode(&bytes).unwrap();
            assert_eq!(bytes.starts_with(b"FLOWSEC3"), seating.seats[i] == 1);
            assert!(shares.iter().map(|s| u32::from(s.seat)).eq(seating.of(i as u32)));
            for secret in shares {
                assert!(secret.is_of(public.key()));
                let prover = secret.share_prover(seq, checks.slots).unwrap();
                assert!(prover.is_of(checks));
                let reply = secret.partial_decrypt_in_slot(&prover, sum, seq).unwrap();
                let proof = secret.prove_share(&prover, sum, &reply).unwrap();
                assert!(verify_flow_share(checks, sum, &reply, &proof));
                replies.push(reply);
            }
        }
        let need = seating.threshold as usize;
        assert_eq!((public.key().num_seats(), public.key().threshold_weight), (replies.len(), need as u64));
        assert!(reconstruct_excess_demand(public.key(), sum, seq, &replies[..need - 1]).is_err());
        let curve = reconstruct_excess_demand(public.key(), sum, seq, &replies[..need]).unwrap();
        assert_eq!(curve.buy_demand_by_tick[60], 55);
    }

    #[test]
    fn flow_ceremony_tcp_rejects_a_changed_allocation_or_repeated_receipt() {
        // Keep both identities, threshold, seat count and attempt unchanged.
        // A different assignment must still change the signed plan.
        for change_allocation in [true, false] {
            let keys = [1, 2].map(|i| SigningKey::from_bytes(&[i; 32]));
            let session = Session {
                instance: [1; 32], ids: keys.iter().map(|k| k.verifying_key().to_bytes()).collect(),
                attempt: [2; 32], first: 0, slots: 1,
                seating: Seating { seats: vec![3, 1], threshold: 3 }, previous: None,
            };
            let receiver = Operator::new(keys[0].clone(), [3; 32]);
            let other = Operator::new(keys[1].clone(), [4; 32]);
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let addr = listener.local_addr().unwrap();
            std::thread::scope(|s| {
                let client = std::thread::Builder::new().stack_size(16 << 20)
                    .spawn_scoped(s, || session.join(addr, Role::New(0, receiver))).unwrap();
                let mut peer = Peer::new(listener.accept().unwrap().0, Instant::now() + TIMEOUT).unwrap();
                let mut route = [0; 3];
                peer.read_exact(&mut route).unwrap();
                assert_eq!(route, [2, 0, 3]);
                let regs = [read(&mut peer, 2048).unwrap(), other.registration()];
                let roster = session.ids.iter().zip(&regs).map(|(&id, r)| {
                    send(&mut peer, r).unwrap();
                    Member::verify(id, r).unwrap()
                }).collect();
                let seats = if change_allocation { [1, 3] } else { [3, 1] };
                let plan = Plan::new_seated(session.instance, session.attempt, 0, 1, 3, &seats, roster, None).unwrap();
                let mut deals = receive(&mut peer, 3, plan.frame_limit()).unwrap();
                deals.push(plan.deal(3, &other).unwrap());
                for d in &deals { send(&mut peer, d).unwrap(); }
                if !change_allocation {
                    let receipts = receive(&mut peer, 3, MAX_RECEIPT).unwrap();
                    for i in [0, 1, 2, 0] { send(&mut peer, &receipts[i]).unwrap(); }
                }
                drop(peer);
                let error = client.join().unwrap().err().unwrap();
                assert!(error.contains(if change_allocation { "WrongRound" } else { "Duplicate(0)" }), "{error}");
            });
        }
    }

    #[test]
    fn flow_ceremony_no_partial_output_or_board_fallback() {
        let tmp = tempfile::tempdir().unwrap();
        let out = tmp.path().join("first");
        assert!(publish(&out, |dir| {
            write_private(&dir.join("keys/committee-0.flow.key"), &[0; 8])?;
            Err("late write failed".into())
        }).is_err());
        assert_eq!(fs::read_dir(tmp.path()).unwrap().count(), 0);
        fs::create_dir(&out).unwrap();
        assert!(publish(&out, |_| Ok(())).is_err());
        assert!(out.is_dir());
        let stakes = vec![30, 25, 20, 15, 10];
        let ids = (0..5u8).map(|i| [i; 32]).collect();
        assert!(BoardExchange::new([1; 32], [2; 32], 0, 1, 4, ids, stakes, 1)
            .err().unwrap().contains("one-seat-per-member"));
    }

    fn original_sum(old: &Public) -> FlowBatchAggregate {
        let venue = [0x47; 32];
        let spec = FlowOrderSpec { side: FlowSide::Buy, lot_qty: 55, limit_tick: 60 };
        let payee = FlowPayee { money_owner: [1; 32], goods_owner: [2; 32], salt: [3; 24] };
        let note = DrgPool5Note {
            amount: 55, owner_root: [4; 32], asset_id: [5; 32], salt: [6; 24],
            app_tag: flow_escrow_app_tag(&venue, &flow_terms(&spec, &payee), 1),
        };
        let (ct, _) = encrypt_flow_limit_order(old.key(), venue, spec, 1, note, payee, &[12; 32]).unwrap();
        sum_flow_batch(&[ct])
    }

    // The first successor has the same owners. The second replaces a
    // selected old dealer and changes to a one-seat-per-producer table.
    fn prepare_round(
        made: &GeneratedCluster, network: &Path, previous: &Path, old: &Public, seating: &Seating,
        attempt: &str, replacement: Option<(PathBuf, PathBuf)>,
    ) -> (PathBuf, Public, CheckedReshare) {
        let next = previous.parent().unwrap().join(attempt);
        fs::create_dir(&next).unwrap();
        let n = made.manifest.members.len();
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let relay = listener.local_addr().unwrap();
        let quorum: Vec<u16> = (0..seating.threshold as u16).collect();
        let selected = |i: usize| seating.of(i as u32).start < seating.threshold;
        let dealers = (0..n).filter(|&i| selected(i)).count();
        assert!(dealers < n && dealers < quorum.len());
        let args = |i: usize| prepare::Prepare {
            network: network.to_owned(), relay, attempt: attempt.to_owned(),
            previous: previous.join("0/flow.public"), pin: hex::encode(old.digest()), quorum: quorum.clone(),
            identity: made.keys_dir.join(format!("committee-{i}.ed25519.key")),
            old_share: selected(i).then(|| bundle(previous, i)),
            out_dir: Some(next.join(i.to_string())),
            current_roster: (old.epoch() > 0).then(|| previous.join("0/flow.roster.json")),
            next_roster: replacement.as_ref().map(|(table, _)| table.clone()),
        };
        let mut wrong = args(0);
        if replacement.is_some() {
            // This dealer is leaving. Test the role and bundle separately.
            assert!(args(0).run().unwrap_err().contains("out-dir exactly when receiving"));
            wrong.out_dir = None;
        }
        wrong.old_share = Some(bundle(previous, 1));
        assert!(wrong.run().unwrap_err().contains("entire old Flow bundle"));
        let mut wrong = args(0);
        wrong.pin = "00".repeat(32);
        assert!(wrong.run().unwrap_err().contains("WrongRound"));
        if old.epoch() > 0 {
            let mut wrong = args(0);
            wrong.current_roster = None;
            assert!(wrong.run().unwrap_err().contains("current-roster"));
        }
        assert_eq!(fs::read_dir(&next).unwrap().count(), 0);
        let mut actions = (0..n).map(&args).collect::<Vec<_>>();
        if let Some((_, identity)) = &replacement {
            let mut arriving = args(0);
            arriving.identity = identity.clone();
            arriving.old_share = None;
            actions[0].out_dir = None;
            actions.push(arriving);
        }
        let events = std::thread::scope(|scope| {
            let server = scope.spawn(move || relay_once(listener, n, dealers));
            let clients = actions.into_iter().map(|args| {
                std::thread::Builder::new().stack_size(16 << 20)
                    .spawn_scoped(scope, move || args.run_checked()).unwrap()
            }).collect::<Vec<_>>();
            let events = clients.into_iter().filter_map(|client| client.join().unwrap().unwrap()).collect::<Vec<_>>();
            server.join().unwrap().unwrap();
            events
        });
        let read_file = |i: usize, name: &str| fs::read(next.join(i.to_string()).join(name)).unwrap();
        let descriptor: serde_json::Value = serde_json::from_slice(&read_file(0, "flow.next.json")).unwrap();
        let pin = fs::read_to_string(next.join("0/flow.digest")).unwrap();
        let public = Public::from_bytes(decode_hex_exact("pin", &pin).unwrap(), &read_file(0, "flow.public")).unwrap();
        assert_eq!(descriptor["parent"]["digest"], hex::encode(old.digest()));
        assert_eq!(descriptor["successor"]["digest"], pin);
        assert_eq!(descriptor["successor"]["epochRef"], hex::encode(public.checks().epoch_ref(public.epoch(), public.key())));
        assert_eq!(descriptor["successor"]["first"], descriptor["parent"]["endExclusive"]);
        assert_eq!(descriptor["successor"]["endExclusive"], (2 * (public.epoch() + 1)).to_string());
        assert_eq!(public.epoch(), old.epoch() + 1);
        assert_eq!((public.checks().first, public.checks().slots), (public.epoch() * 2, 2));
        assert_eq!(public.key().b_agg, old.key().b_agg);
        assert_eq!(public.key().matrix_seed, old.key().matrix_seed);
        assert_ne!(public.key().seat_pubkeys[0], old.key().seat_pubkeys[0]);
        assert_ne!(public.checks().keys[0], old.checks().keys[0]);
        for i in 0..n {
            assert_eq!(read_file(i, "flow.public"), public.to_bytes());
            assert_eq!(read_file(i, "flow.epoch"), public.key().to_bytes());
            assert_eq!(read_file(i, "flow.checks"), public.checks().to_bytes());
            assert_eq!(read_file(i, "flow.next.json"), read_file(0, "flow.next.json"));
            assert_eq!(read_file(i, "flow.roster.json"), read_file(0, "flow.roster.json"));
            assert_eq!(fs::read_dir(next.join(format!("{i}/keys"))).unwrap().count(), 1);
            assert!(!next.join(format!("{i}/network.toml")).exists());
        }
        assert_eq!(events.len(), n);
        let manifest = NetworkManifest::load(network).unwrap();
        if replacement.is_none() {
            let binding = events[0].check(&manifest, old, &public).unwrap();
            assert_ne!(binding, [0; 32]);
            for event in &events {
                assert_eq!(event.check(&manifest, old, &public).unwrap(), binding);
            }
        } else {
            assert!(events.iter().all(|event| event.check(&manifest, old, &public).is_err()));
        }
        (next, public, events.into_iter().next().unwrap())
    }

    impl GeneratedCluster {
        pub(crate) fn weighted_flow_genesis(dir: &Path) -> (Self, NetworkManifest, Public) {
            let options = KeygenOptions {
                producers: vec![30, 25, 20, 15, 10], seats: 20, tickets: 0,
                max_seqs: 16_384, first_epoch: Some(2), max_rounds: 1, ticket_bits: 1,
                two_gear: true, slot_len: 1,
                ..KeygenOptions::new(dir.join("weighted"))
            };
            let made = generate_with_flow(&options, false, true).unwrap();
            let first = dir.join("first");
            let old = exchange(&made, &first, None);
            let network = first.join("0/network.toml");
            let manifest = NetworkManifest::load(&network).unwrap();
            (made, manifest, old)
        }

        pub(crate) fn weighted_flow_successor(&self, dir: &Path, manifest: &NetworkManifest, old: &Public)
            -> (PathBuf, Public, CheckedReshare)
        {
            let first = dir.join("first");
            let seating = seating_for(5, &manifest.stakes()).unwrap();
            assert!(deal_window(&seating, manifest.max_seqs_per_epoch, true).is_err());
            prepare_round(self, &first.join("0/network.toml"), &first, old, &seating, "prepare-1", None)
        }

        pub(crate) fn weighted_flow_fixture(dir: &Path) -> (Self, NetworkManifest, Public, Public, PathBuf, CheckedReshare) {
            let (made, manifest, old) = Self::weighted_flow_genesis(dir);
            let (new_dir, new, checked) = made.weighted_flow_successor(dir, &manifest, &old);
            (made, manifest, old, new, new_dir, checked)
        }
    }

    #[test]
    fn flow_prepare_weighted_successors() {
        assert!(prepare::successor(u64::MAX, 0, 1).is_err());
        assert!(prepare::successor(1, u64::MAX, 1).is_err());
        assert!(prepare::successor(1, u64::MAX - 1, 1).is_err());
        std::thread::Builder::new().stack_size(64 << 20).spawn(|| {
            let tmp = tempfile::tempdir().unwrap();
            let dir = tmp.path();
            let (made, manifest, old, new, new_dir, checked) = GeneratedCluster::weighted_flow_fixture(dir);
            let first = dir.join("first");
            let network = first.join("0/network.toml");
            let seating = seating_for(5, &manifest.stakes()).unwrap();
            crate::core::NodeCore::check_flow_successor_fixture(
                &manifest, &old, &new, 0, &new_dir.join("0"), &made, &first.join("0"), &checked,
            ).unwrap();

            // Another complete exchange can have the same interval, owners,
            // stake, old quorum and encryption key. Only its own witness fits.
            let (_, retry, again) = prepare_round(&made, &network, &first, &old, &seating, "retry-1", None);
            assert_eq!(retry.checks().first, new.checks().first);
            assert_eq!(retry.key().b_agg, new.key().b_agg);
            let binding = checked.check(&manifest, &old, &new).unwrap();
            assert_ne!(binding, again.check(&manifest, &old, &retry).unwrap());
            assert!(checked.check(&manifest, &old, &retry).is_err());
            assert!(again.check(&manifest, &old, &new).is_err());
            assert!(checked.check(&manifest, &new, &new).is_err());

            // Keep the declared member root consistent with each changed
            // table and show that the same allocation still doesn't suffice.
            for change_stakes in [true, false] {
                let mut other = manifest.clone();
                let producers = &mut other.producers.as_mut().unwrap().list;
                if change_stakes {
                    for p in producers { p.stake *= 2; }
                } else {
                    other.members.swap(0, 1);
                    producers.swap(0, 1);
                    for i in 0..2 {
                        other.members[i].index = i as u32;
                        producers[i].stake = manifest.stakes()[i];
                    }
                }
                let mut h = other.handoff().unwrap();
                h.members_root = roster_root(&other.member_pubkeys().unwrap(), &other.stakes());
                other.handoff_hex = hex::encode(h.to_bytes());
                let (ids, stakes) = checked_roster(&other).unwrap();
                assert_eq!(seating_for(ids.len(), &stakes).unwrap(), seating);
                assert!(checked.check(&other, &old, &new).unwrap_err().contains("unchanged"));
            }

            let entrant = SigningKey::from_bytes(&[38; 32]);
            let identity = dir.join("entrant.key");
            write_private(&identity, &Zeroizing::new(entrant.to_bytes())[..]).unwrap();
            let table = dir.join("replace.json");
            let mut ids = manifest.member_pubkeys().unwrap();
            ids[0] = entrant.verifying_key().to_bytes();
            let stake = manifest.stakes()[2];
            let owners: Vec<_> = ids.iter().map(|id| serde_json::json!({"identity": hex::encode(id), "stake": stake})).collect();
            fs::write(&table, serde_json::to_vec(&owners).unwrap()).unwrap();
            let (changed_dir, changed, _) = prepare_round(&made, &network, &new_dir, &new, &seating, "prepare-2", Some((table, identity)));
            assert_eq!(NetworkManifest::load(&network).unwrap(), manifest);
            let actual: serde_json::Value = serde_json::from_slice(&fs::read(changed_dir.join("0/flow.roster.json")).unwrap()).unwrap();
            assert_eq!(actual, serde_json::Value::Array(owners));

            // An aggregate encrypted with the original key still opens with
            // the newly proved shares. This does not authorize an order.
            let sum = original_sum(&old);
            open(&first, &old, &seating, &sum);
            open(&new_dir, &new, &seating, &sum);
            open(&changed_dir, &changed, &seating_for(5, &[stake; 5]).unwrap(), &sum);
        }).unwrap().join().unwrap();
    }

    #[test]
    fn flow_ceremony_weighted_tcp_reshare_to_equal_owners() {
        std::thread::Builder::new().stack_size(64 << 20).spawn(|| {
            let tmp = tempfile::tempdir().unwrap();
            let dir = tmp.path();
            let made = deferred(dir.join("weighted"), vec![30, 25, 20, 15, 10]);
            let seating = seating_for(5, &made.manifest.stakes()).unwrap();
            assert!(seating.seats[0] > 1);
            assert!(BoardExchange::from_manifest(&made.manifest, "denied", None)
                .err().unwrap().contains("one-seat-per-member"));
            let first = dir.join("first");
            let old = exchange(&made, &first, None);
            let sum = original_sum(&old);
            open(&first, &old, &seating, &sum);

            // Skip seat 1 inside the first owner's bundle. Only selected
            // seats deal, even when some of their siblings remain offline.
            let quorum = (0..old.key().num_seats() as u16).filter(|&i| i != 1)
                .take(seating.threshold as usize).collect::<Vec<_>>();
            let mut duplicate = quorum.clone();
            duplicate[1] = duplicate[0];
            assert!(check_quorum(old.instance(), &old, &duplicate).is_err());
            assert!(check_quorum(old.instance(), &old, &quorum[1..]).is_err());
            assert!(old_deals(&bundle(&first, 4), &old, &quorum).err().unwrap().contains("no seat"));
            // A wrong credential in an unselected position invalidates the
            // owner's entire input, even when selected seat zero is valid.
            let bytes = Zeroizing::new(fs::read(bundle(&first, 0)).unwrap());
            let mut mixed = flow_member::decode(&bytes).unwrap();
            mixed[1] = mixed[0].clone();
            mixed[1].seat = 1;
            let invalid = dir.join("wrong-owner.key");
            write_private(&invalid, &Zeroizing::new(flow_member::encode(&mixed).unwrap())).unwrap();
            assert!(old_deals(&invalid, &old, &quorum).err().unwrap().contains("old seat 1"));
            drop(mixed);
            drop(bytes);
            let equal = deferred(dir.join("equal"), vec![]);
            assert_eq!(equal.manifest.vault_address().unwrap(), old.instance());
            let next = dir.join("next");
            let new = exchange(&equal, &next, Some((&first, &seating, &quorum)));
            assert_eq!(new.epoch(), old.epoch() + 1);
            assert_eq!((new.checks().first, new.checks().slots), (2, 2));
            assert_eq!(new.key().b_agg, old.key().b_agg);
            assert_eq!(new.key().matrix_seed, old.key().matrix_seed);
            assert_ne!(new.key().seat_pubkeys[0], old.key().seat_pubkeys[0]);
            open(&next, &new, &Seating { seats: vec![1; 4], threshold: 3 }, &sum);
        }).unwrap().join().unwrap();
    }
}
