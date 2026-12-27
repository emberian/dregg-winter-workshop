// SPDX-License-Identifier: AGPL-3.0-or-later
//! Alpenglow `< 150 ms` micro-batch `ANCHOR (41)` leader schedule, `> 2/3` raw-stake Witness `Seal`
//! (`SSQRTFY1` Ed25519 up to 27 seats and `QAx` one-time hash votes for `100..1,000+` seats),
//! `SignsOnce` WAL-before-sign enforcement, self-proving `DoubleSeal` slash extraction, and the
//! running unified-log `inputs_chain` bound into [`RootPublicFrame`].

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use dsig_agg::qax::{self, CertStatement, CertificateProof, Kinds, Params, Roster as QAxRoster};
use dsig_binfield::{BinTarget, Destination};
use dsig_solana_wire::bridge_vault::{
    ANCHOR_SEAL_BYTES, KIND_VALUE, MAX_L1_ANCHOR_SEATS, RootPublicFrame, anchor_log_link,
    anchor_payload_digest, conflicts_double_seal, deposit_link, seal_log_link,
};
use dsig_solana_wire::finality::{AnchorSeal, quorum};
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};
use panzk_zkvm::solana_squared::blind_seq::Weights;
use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
use serde::{Deserialize, Serialize};
use thiserror::Error;

use crate::wal::{ReplayState, Wal};

/// Target micro-batch gathering budget (`100 ms`), leaving headroom under the `< 150 ms` Alpenglow window.
pub const MICRO_BATCH_TARGET_MS: u64 = 100;
/// View-failover timeout (`150 ms`) after which the next smooth-weighted rotating leader takes over.
pub const MICRO_BATCH_VIEW_TIMEOUT_MS: u64 = 150;
/// Smooth weighted round-robin epoch reset window (`4,096` micro-batches) so cold restarts jump in `< 50 us`
/// while preserving smooth stake-proportional interleaving across `1,000+` seats.
pub const SWRR_WINDOW_STEPS: u64 = 4096;
/// `QAx` vote kind index reserved for `ANCHOR` micro-batch seals.
pub const QAX_ANCHOR_KIND: u8 = 0;
/// Default `QAx` grind bound for target-sum Winternitz chains.
pub const QAX_DEFAULT_GRIND_BOUND: u64 = 1 << 20;

#[derive(Debug, Error, PartialEq, Eq)]
pub enum AnchorError {
    #[error("empty or zero-stake active roster")]
    EmptyRoster,
    #[error("Ed25519 anchor seal carries {count} signers (must be in 1..={MAX_L1_ANCHOR_SEATS}; use QAx for larger rosters)")]
    Ed25519SeatBound { count: usize },
    #[error("anchor seal seats are not strictly ascending at seat {seat}")]
    DuplicateOrUnsortedSeat { seat: u16 },
    #[error("unknown or inactive seat {seat}")]
    UnknownSeat { seat: u16 },
    #[error("voter key mismatch at seat {seat}")]
    VoterKeyMismatch { seat: u16 },
    #[error("invalid Ed25519 signature on SSQRTFY1 anchor seal at seat {seat}")]
    InvalidEd25519Sig { seat: u16 },
    #[error("invalid QAx one-time hash signature at seat {seat}")]
    InvalidQAxSig { seat: u16 },
    #[error("roster lacks QAx public keys for seat {seat}")]
    MissingQAxKey { seat: u16 },
    #[error("QAx statement mismatch against anchor seal or pinned roster_or_qax_root")]
    QAxStatementMismatch,
    #[error("QAx certificate verification failed: {0:?}")]
    QAxCert(qax::CertError),
    #[error("insufficient raw unmasked stake: signed {signed_stake} of {active_stake} active (requires 2 * active < 3 * signed)")]
    InsufficientStake { signed_stake: u64, active_stake: u64 },
}

/// The name under which the seats sign what a batch takes in. The stake program takes a bond for two seals of one number under it, as it does for two under the vault's own name, and never for one of each.
pub fn batch_domain(instance: &[u8; 32]) -> [u8; 32] {
    HostKeccak256.keccak256_slices(&[b"SSQBATCH", instance])
}

/// What the seats seal of batch `seq` before any of its orders is opened: the bytes of its inputs, and what they are published under. Whoever has the bytes makes it, so nobody signs for inputs that it does
/// not have.
///
/// Seats sign it in a domain of its own. An `ANCHOR (41)` on L1 has the number of an entry of L1's queue in this place, and a batch's number is none: under the vault's own name, whoever saw a seal could
/// put it in that queue, or hold it against an honest seat beside one of an entry with the same number.
pub fn batch_seal(instance: &[u8; 32], seq: u64, inputs: &[u8]) -> Result<AnchorSeal, String> {
    let (zoda, _) = panzk_zkvm::solana_squared::batch::publish(inputs).map_err(|e| format!("the inputs of batch {seq}: {e:?}"))?;
    Ok(AnchorSeal {
        vault: batch_domain(instance),
        log_seq: seq,
        inputs_root: HostKeccak256.keccak256(inputs),
        zoda_da_root: panzk_zkvm::solana_squared::batch::data_root(&zoda),
    })
}

/// Compact wire encoding of `(CertStatement, CertificateProof)` for `SealWire::QAx`.
fn encode_qax_cert(stmt: &CertStatement, proof: &CertificateProof) -> Vec<u8> {
    let sb = stmt.to_bytes();
    let pb = proof.to_bytes();
    let mut out = Vec::with_capacity(8 + 8 + sb.len() + pb.len());
    out.extend_from_slice(b"SSQQAXC1");
    out.extend_from_slice(&(sb.len() as u32).to_le_bytes());
    out.extend_from_slice(&sb);
    out.extend_from_slice(&(pb.len() as u32).to_le_bytes());
    out.extend_from_slice(&pb);
    out
}

fn decode_qax_cert(bytes: &[u8]) -> Option<(CertStatement, CertificateProof)> {
    let mut rest = bytes.strip_prefix(b"SSQQAXC1")?;
    fn take<'a>(rest: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
        let (h, t) = rest.split_at_checked(n)?;
        *rest = t;
        Some(h)
    }
    let s_len = u32::from_le_bytes(take(&mut rest, 4)?.try_into().ok()?) as usize;
    let stmt = CertStatement::from_bytes(take(&mut rest, s_len)?)?;
    let p_len = u32::from_le_bytes(take(&mut rest, 4)?.try_into().ok()?) as usize;
    let proof = CertificateProof::from_bytes(take(&mut rest, p_len)?, BinTarget::Common128)?;
    rest.is_empty().then_some((stmt, proof))
}

/// A quorum's seal of a batch's inputs on the wire:
/// - `Ed25519` (`N <= 27` seats): direct `SSQRTFY1` signatures verified against the roster and eligible for L1 `ANCHOR (41)`.
/// - `QAx` (`N > 27` seats, `28..1,024+`): succinct post-quantum `QAx` [`CertificateProof`] bound to
///   [`RootPublicFrame::roster_or_qax_root`], carried in batch metadata with zero L1 `ANCHOR (41)` signature bytes.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum SealWire {
    QAx {
        qax_cert_hex: crate::wire::HexBytes,
        roster_or_qax_root_hex: String,
        signed_stake: u64,
        active_stake: u64,
    },
    Ed25519 {
        /// `(seat, key, signature)`, the seats ascending.
        signers: Vec<(u16, String, String)>,
    },
}

impl SealWire {
    pub fn of(seal: &WitnessSeal) -> Option<Self> {
        match seal {
            WitnessSeal::Ed25519 { signers, .. } => Some(SealWire::Ed25519 {
                signers: signers.iter().map(|(s, k, sig)| (*s, hex::encode(k), hex::encode(sig))).collect(),
            }),
            WitnessSeal::QAx { stmt, proof, signed_stake, active_stake } => Some(SealWire::QAx {
                qax_cert_hex: encode_qax_cert(stmt, proof).into(),
                roster_or_qax_root_hex: hex::encode(stmt.roster),
                signed_stake: *signed_stake,
                active_stake: *active_stake,
            }),
        }
    }

    pub fn is_qax(&self) -> bool {
        matches!(self, SealWire::QAx { .. })
    }

    /// Return the L1 `ANCHOR (41)` Ed25519 signers iff this seal is eligible for L1 `ANCHOR (41)` (`<= 27` seats).
    /// Returns `Ok(None)` for `SealWire::QAx` so `N > 27` rosters never submit unsigned L1 `ANCHOR (41)` transactions.
    pub fn l1_anchor_signers(&self) -> Result<Option<Vec<(u16, [u8; 32], [u8; 64])>>, String> {
        match self {
            SealWire::QAx { .. } => Ok(None),
            SealWire::Ed25519 { signers } => {
                let decoded = signers
                    .iter()
                    .map(|(s, k, sig)| {
                        Ok((
                            *s,
                            crate::config::decode_hex_exact("a seat's key", k)?,
                            crate::config::decode_hex_exact("a seat's signature", sig)?,
                        ))
                    })
                    .collect::<Result<Vec<_>, String>>()?;
                Ok(Some(decoded))
            }
        }
    }

    /// Decode this wire seal into a typed [`WitnessSeal`].
    pub fn to_witness_seal(&self, roster: &AnchorRoster) -> Result<WitnessSeal, String> {
        match self {
            SealWire::Ed25519 { signers } => {
                let signers = signers
                    .iter()
                    .map(|(s, k, sig)| {
                        Ok((
                            *s,
                            crate::config::decode_hex_exact("a seat's key", k)?,
                            crate::config::decode_hex_exact("a seat's signature", sig)?,
                        ))
                    })
                    .collect::<Result<Vec<_>, String>>()?;
                let signed_stake = signers
                    .iter()
                    .filter_map(|s| roster.seats.get(usize::from(s.0)))
                    .fold(0u64, |n, s| n.saturating_add(s.stake));
                Ok(WitnessSeal::Ed25519 { signers, signed_stake, active_stake: roster.active_stake() })
            }
            SealWire::QAx { qax_cert_hex, roster_or_qax_root_hex, signed_stake, active_stake } => {
                let pinned: [u8; 32] = crate::config::decode_hex_exact("roster_or_qax_root_hex", roster_or_qax_root_hex)?;
                if pinned != roster.roster_or_qax_root() {
                    return Err("QAx seal roster_or_qax_root does not match active roster".into());
                }
                let (stmt, proof) = decode_qax_cert(qax_cert_hex).ok_or("malformed QAx certificate wire bytes")?;
                if stmt.roster != pinned {
                    return Err("QAx statement roster root disagrees with roster_or_qax_root_hex".into());
                }
                Ok(WitnessSeal::QAx {
                    stmt,
                    proof,
                    signed_stake: *signed_stake,
                    active_stake: *active_stake,
                })
            }
        }
    }

    /// Verify that more than two thirds of `roster` signed `seal`, enforcing Option 1:
    /// rosters with `> 27` seats (`roster.uses_qax()`) strictly require [`SealWire::QAx`].
    pub fn check(&self, seal: &AnchorSeal, roster: &AnchorRoster) -> Result<(), String> {
        if roster.uses_qax() && !self.is_qax() {
            return Err(format!(
                "roster with {} seats (> {MAX_L1_ANCHOR_SEATS}) requires a QAx witness seal, not Ed25519",
                roster.seats.len()
            ));
        }
        self.to_witness_seal(roster)?.verify(seal, roster).map_err(|e| e.to_string())
    }
}

/// Whose seals of a batch's inputs count, and for how much: a committee's members for one each, and stakers for what they have in the table by which the votes for that batch are weighed. So whoever locks a
/// batch and whoever seals it are measured alike.
pub struct Sealers {
    /// What each member has of the stake now, and as it stood before each conviction since the table was made, both with what others have who run no seat. Seals are gathered by the first. One that was a
    /// quorum's stays one for whoever checks it later.
    views: Vec<AnchorRoster>,
    total: u64,
    qax: Option<(Params, Kinds)>,
}

impl Sealers {
    pub fn new(members: &[[u8; 32]], w: &Weights, qax: Option<&QAxEpochConfig>) -> Self {
        let view = |total: u64, of: &[u64]| {
            let mut r = AnchorRoster::from_ed25519_stakes(members.iter().zip(of).map(|(k, s)| (*k, *s)));
            r.others = total.saturating_sub(r.active_stake());
            qax.iter().fold(r, |r, q| r.with_qax_keys(&q.pubkeys))
        };
        let views: Vec<_> = std::iter::once(view(w.total, &w.of)).chain(w.before.iter().map(|(t, of)| view(*t, of))).collect();
        Sealers { total: views[0].active_stake(), views, qax: qax.map(|q| (q.params, q.kinds)) }
    }

    fn now(&self) -> &AnchorRoster {
        &self.views[0]
    }

    /// Whether the seats sign with one-time hash keys, for there are too many for signatures that L1 could check.
    pub fn uses_qax(&self) -> bool {
        self.now().uses_qax()
    }

    /// Whether `seats` are a quorum by what is staked now.
    pub fn reached(&self, seats: impl Iterator<Item = u32>) -> bool {
        let roster = self.now();
        quorum(seats.filter_map(|s| roster.seats.get(s as usize)).fold(0u64, |n, s| n.saturating_add(s.stake)), self.total)
    }

    /// Whether `vote` is its seat's of `seal`.
    pub fn is_vote(&self, seal: &AnchorSeal, vote: &AnchorVote) -> Result<(), String> {
        if self.uses_qax() != matches!(vote, AnchorVote::QAx { .. }) {
            return Err(format!("a roster of {} seats seals with other keys", self.now().seats.len()));
        }
        vote.verify(seal, self.now(), self.qax.filter(|_| self.uses_qax())).map(drop).map_err(|e| e.to_string())
    }

    /// The seal of a quorum, if `votes` have one.
    pub fn assemble(&self, seal: &AnchorSeal, votes: &[AnchorVote]) -> Option<SealWire> {
        SealWire::of(&self.witness(seal, votes)?)
    }

    fn witness(&self, seal: &AnchorSeal, votes: &[AnchorVote]) -> Option<WitnessSeal> {
        // Before anything is proved.
        if !self.reached(votes.iter().map(|v| u32::from(v.seat()))) {
            return None;
        }
        WitnessSeal::assemble_auto(seal, self.now(), self.qax, votes).ok()
    }

    /// That a quorum sealed `seal`, now or before somebody was convicted.
    pub fn check(&self, wire: &SealWire, seal: &AnchorSeal) -> Result<(), String> {
        let mut all = self.views.iter().map(|roster| wire.check(seal, roster));
        let first = all.next().expect("the stake of now");
        first.or_else(|e| if all.any(|r| r.is_ok()) { Ok(()) } else { Err(e) })
    }
}

/// Votes retain arrival order for certificate assembly. Reweigh them if a new
/// observation or committee changes the view during this batch.
#[derive(Default)]
pub(crate) struct SealVotes {
    votes: Vec<AnchorVote>,
    seats: BTreeSet<u16>,
    by: Option<Arc<Sealers>>,
    signed: u64,
}

impl SealVotes {
    pub(crate) fn contains(&self, member: u32) -> bool {
        u16::try_from(member).is_ok_and(|i| self.seats.contains(&i))
    }

    pub(crate) fn seats(&self) -> &BTreeSet<u16> {
        &self.seats
    }

    pub(crate) fn take(&mut self, by: &Arc<Sealers>, seal: &AnchorSeal, vote: AnchorVote) -> Result<Option<(SealWire, Vec<u64>)>, String> {
        by.is_vote(seal, &vote)?;
        let stake = |i: u16| by.now().seats.get(usize::from(i)).map_or(0, |s| s.stake);
        if self.by.as_ref().is_none_or(|old| !Arc::ptr_eq(old, by)) {
            self.signed = self.seats.iter().fold(0u64, |n, &i| n.saturating_add(stake(i)));
            self.by = Some(Arc::clone(by));
        }
        if self.seats.insert(vote.seat()) {
            self.signed = self.signed.saturating_add(stake(vote.seat()));
            self.votes.push(vote);
        }
        if !quorum(self.signed, by.total) {
            return Ok(None);
        }
        let Some(witness) = by.witness(seal, &self.votes) else { return Ok(None) };
        let Some(wire) = SealWire::of(&witness) else { return Ok(None) };
        Ok(Some((wire, witness.signing_stakes(by.now()))))
    }
}

/// Active epoch `QAx` parameters and per-seat public keys for `> 27`-seat proof-metadata anchor seals.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QAxEpochConfig {
    pub params: Params,
    pub kinds: Kinds,
    pub pubkeys: Vec<Vec<u8>>,
}

impl QAxEpochConfig {
    /// The parameters of the epoch with the batches `numbers`: a one-time key for each of them and for nothing else, at the level of the proof that carries the votes. `None` for an epoch that is longer
    /// than a member makes keys for.
    pub fn of_epoch(numbers: &std::ops::Range<u64>) -> Option<(Params, Kinds)> {
        let slots = numbers.end.checked_sub(numbers.start).filter(|n| (1..=1 << 20).contains(n))?;
        let height = slots.next_power_of_two().trailing_zeros().max(1) as usize;
        Some((Params { height, epoch_slots: slots, keys_per_slot: 1, ..qax::q128(qax::Hash::Keccak256) }, Kinds { zero_bit: 0 }))
    }

    /// The keys of the committee `com`, whose epoch has the batches `numbers`, where it has too many seats for signatures that L1 checks. A seat that registered none in time keeps its place and its
    /// weight, with a key that nothing opens.
    pub fn of(com: &panzk_zkvm::solana_squared::blind_seq::Committee, numbers: &std::ops::Range<u64>) -> Option<Self> {
        let n = com.roster.committee_size;
        let (params, kinds) = Self::of_epoch(numbers).filter(|_| n as usize > MAX_L1_ANCHOR_SEATS)?;
        let none = vec![0; 2 * params.n];
        let pubkeys = (0..n).map(|i| com.seal_key(i).filter(|k| k.len() == none.len()).map_or_else(|| none.clone(), <[u8]>::to_vec)).collect();
        Some(QAxEpochConfig { params, kinds, pubkeys })
    }
}

/// One committee seat's epoch `QAx` one-time hash signer (keypair + cached authentication tree).
#[derive(Clone, Debug)]
pub struct SeatQAxSigner {
    pub keypair: qax::KeyPair,
    pub pubkey: Vec<u8>,
    pub tree: Vec<Vec<Vec<u8>>>,
}

impl Drop for SeatQAxSigner {
    fn drop(&mut self) {
        zeroize::Zeroize::zeroize(&mut self.keypair.sk);
        zeroize::Zeroize::zeroize(&mut self.keypair.seed);
    }
}

impl SeatQAxSigner {
    pub fn new(keypair: qax::KeyPair) -> Self {
        let (pubkey, tree) = keypair.key_and_tree();
        SeatQAxSigner { keypair, pubkey, tree }
    }

    /// Deterministically derive a seat's `QAx` epoch keypair from its 32-byte epoch master seed.
    pub fn from_seed(params: Params, kinds: Kinds, seat: u32, master_seed: &[u8; 32]) -> Self {
        let mut sk_in = zeroize::Zeroizing::new([0u8; 36]);
        sk_in[..32].copy_from_slice(master_seed);
        sk_in[32..36].copy_from_slice(&seat.to_le_bytes());
        let sk_full = zeroize::Zeroizing::new(blake3::derive_key("solana-squared/qax-anchor-sk/v1", &sk_in[..]));
        let seed_full = blake3::derive_key("solana-squared/qax-anchor-seed/v1", &sk_in[..]);
        let kp = qax::KeyPair {
            params,
            kinds,
            sk: sk_full[..params.n].to_vec(),
            seed: seed_full[..params.n].to_vec(),
        };
        Self::new(kp)
    }

    /// Sign an `< 150 ms` `ANCHOR` micro-batch under `SignsOnce` (WAL-before-sign).
    pub fn sign_once(
        &self,
        wal: &mut Wal,
        replay: &mut ReplayState,
        seat: u16,
        seal: &AnchorSeal,
    ) -> Result<AnchorVote, String> {
        let leaf = self.keypair.params.leaf_of(seal.log_seq, u64::from(QAX_ANCHOR_KIND));
        let root = &self.pubkey[self.keypair.params.n..];
        let path = qax::KeyPair::path_of(&self.tree, leaf);
        sign_anchor_qax_once(wal, replay, &self.keypair, root, &path, seat, seal, QAX_DEFAULT_GRIND_BOUND)?
            .ok_or_else(|| format!("QAx grind exhausted for seat {seat} at log_seq {}", seal.log_seq))
    }
}

/// Convert a 32-byte digest into four little-endian `u64` words for [`RootPublicFrame`].
pub fn bytes32_to_words4(b: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * (i + 1)].try_into().expect("8 bytes")))
}

/// Convert four little-endian `u64` words from [`RootPublicFrame`] back into 32 bytes.
pub fn words4_to_bytes32(w: &[u64; 4]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (i, word) in w.iter().enumerate() {
        out[8 * i..8 * (i + 1)].copy_from_slice(&word.to_le_bytes());
    }
    out
}

/// Incremental Nginx smooth weighted round-robin (SWRR) leader schedule over raw unmasked stakes.
///
/// Unlike Samasika lottery blocks, rollup micro-batch leaders carry `0` `146 kB` `SlotProof` bytes:
/// stake proportionality is deterministic, burst-free (`[5, 1, 1]` interleaves `[0, 0, 1, 0, 2, 0, 0]`),
/// and view-timeout failover (`view > 0`) strictly skips a stalled primary whenever at least two active
/// seats exist.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SmoothWeightedSchedule {
    stakes: Vec<u64>,
    total_stake: i128,
    active_count: usize,
    window_base: u64,
    step_in_window: u64,
    current: Vec<i128>,
    last_pick: Option<usize>,
}

impl SmoothWeightedSchedule {
    pub fn new(stakes: Vec<u64>) -> Self {
        let total_stake: i128 = stakes.iter().map(|&s| i128::from(s)).sum();
        let active_count = stakes.iter().filter(|&&s| s > 0).count();
        let n = stakes.len();
        SmoothWeightedSchedule {
            stakes,
            total_stake,
            active_count,
            window_base: 0,
            step_in_window: 0,
            current: vec![0; n],
            last_pick: None,
        }
    }

    pub fn total_stake(&self) -> u64 {
        u64::try_from(self.total_stake).unwrap_or(u64::MAX)
    }

    pub fn active_count(&self) -> usize {
        self.active_count
    }

    fn reset_window(&mut self, window_base: u64) {
        self.window_base = window_base;
        self.step_in_window = 0;
        self.current.fill(0);
        self.last_pick = None;
    }

    fn step_once_from(stakes: &[u64], total_stake: i128, current: &mut [i128], tie_offset: usize) -> Option<usize> {
        if total_stake <= 0 || stakes.is_empty() {
            return None;
        }
        let n = stakes.len();
        let mut best: Option<(usize, i128)> = None;
        for k in 0..n {
            let idx = (k + tie_offset) % n;
            let w = stakes[idx];
            if w == 0 {
                continue;
            }
            current[idx] += i128::from(w);
            if best.is_none_or(|(_, bw)| current[idx] > bw) {
                best = Some((idx, current[idx]));
            }
        }
        let (winner, _) = best?;
        current[winner] -= total_stake;
        Some(winner)
    }

    /// Primary leader (`view == 0`) or failover leader (`view > 0`) for `log_seq`.
    /// Advances in `O(N)` when `log_seq` increments sequentially, and bounds cold jumps by [`SWRR_WINDOW_STEPS`].
    pub fn leader_at(&mut self, log_seq: u64, view: u32) -> Option<usize> {
        if self.total_stake <= 0 || self.active_count == 0 {
            return None;
        }
        let window_idx = log_seq / SWRR_WINDOW_STEPS;
        let window_base = window_idx * SWRR_WINDOW_STEPS;
        let target_in_window = log_seq % SWRR_WINDOW_STEPS;
        let tie_offset = (window_idx as usize) % self.stakes.len().max(1);

        if self.window_base != window_base
            || self.step_in_window > target_in_window + 1
            || (self.step_in_window == target_in_window + 1 && self.last_pick.is_none())
        {
            self.reset_window(window_base);
        }
        while self.step_in_window <= target_in_window {
            self.last_pick = Self::step_once_from(&self.stakes, self.total_stake, &mut self.current, tie_offset);
            self.step_in_window += 1;
        }
        let primary = self.last_pick?;
        if view == 0 || self.active_count <= 1 {
            return Some(primary);
        }
        // Failover (`view >= 1`): step a scratch copy of `current` forward until `view` turns excluding
        // the stalled `primary` have been selected, guaranteeing `view = 1` lands on a distinct live seat.
        let mut scratch = self.current.clone();
        let mut remaining = view;
        let mut fallback = primary;
        // Upper bound ensures termination even under extreme stake skew.
        let mut guard = 0usize;
        let max_iters = (view as usize).saturating_mul(self.stakes.len().max(2)).saturating_add(64);
        while remaining > 0 && guard < max_iters {
            guard += 1;
            if let Some(pick) = Self::step_once_from(&self.stakes, self.total_stake, &mut scratch, tie_offset) {
                if pick != primary {
                    fallback = pick;
                    remaining -= 1;
                }
            }
        }
        if fallback == primary {
            // Extreme skew (> 99.99% on primary): deterministically rotate across the remaining active seats.
            fallback = self.stakes.iter().enumerate()
                .filter_map(|(i, &s)| (s > 0 && i != primary).then_some(i))
                .nth((view as usize - 1) % (self.active_count - 1))?;
        }
        Some(fallback)
    }
}

/// Stateless smooth-weighted leader lookup for `(log_seq, view)`.
pub fn smooth_weighted_leader(stakes: &[u64], log_seq: u64, view: u32) -> Option<usize> {
    cached_leader(stakes.iter().copied(), log_seq, view)
}

// One cursor per calling thread. Compare the weights themselves because the
// public roster can be edited in place. Rewinds and window resets are handled
// by leader_at, and failover never advances the primary cursor.
fn cached_leader(stakes: impl Iterator<Item = u64> + Clone, seq: u64, view: u32) -> Option<usize> {
    thread_local! {
        static LAST: std::cell::RefCell<Option<SmoothWeightedSchedule>> = const { std::cell::RefCell::new(None) };
    }
    LAST.with_borrow_mut(|last| {
        if last.as_ref().is_none_or(|s| !s.stakes.iter().copied().eq(stakes.clone())) {
            *last = Some(SmoothWeightedSchedule::new(stakes.collect()));
        }
        last.as_mut()?.leader_at(seq, view)
    })
}

/// Active validator seat in the Alpenglow raw-stake Witness `Seal` table.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AnchorSeat {
    pub seat: u16,
    /// Unmasked active stake (`0` if unbonded or convicted/slashed).
    pub stake: u64,
    pub voter_ed25519: [u8; 32],
    /// Optional `QAx` epoch public key (`seed || root`) for `100..1,000+` PQ hash-vote rosters.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub qax_key: Option<Vec<u8>>,
}

/// Active epoch roster for `< 150 ms` micro-batch `ANCHOR` Witness `Seal`s.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AnchorRoster {
    pub seats: Vec<AnchorSeat>,
    /// Stake that L1 measures a quorum against and that no seat here signs for: of voters who are in no seat, and of stakers behind a convicted one until they have paid for it (`SHARE (69)`).
    #[serde(default)]
    pub others: u64,
}

impl AnchorRoster {
    pub fn from_ed25519_stakes(entries: impl IntoIterator<Item = ([u8; 32], u64)>) -> Self {
        let seats = entries
            .into_iter()
            .enumerate()
            .map(|(i, (voter_ed25519, stake))| AnchorSeat {
                seat: i as u16,
                stake,
                voter_ed25519,
                qax_key: None,
            })
            .collect();
        AnchorRoster { seats, others: 0 }
    }

    /// The seats `keys` with the weights `of` that L1 counts for them now, which are nothing for one that was convicted; `left` is what L1 measures a quorum against (`leftThen` of the vault's program).
    pub fn by_l1(keys: &[[u8; 32]], of: &BTreeMap<[u8; 32], u64>, left: u64) -> Self {
        let mut roster = Self::from_ed25519_stakes(keys.iter().map(|k| (*k, of.get(k).copied().unwrap_or(0))));
        roster.others = left.saturating_sub(roster.active_stake());
        roster
    }

    /// Construct a `QAx`-capable epoch roster from `(voter_ed25519, stake, qax_pubkey)` triples.
    pub fn from_qax_stakes(entries: impl IntoIterator<Item = ([u8; 32], u64, Vec<u8>)>) -> Self {
        let seats = entries
            .into_iter()
            .enumerate()
            .map(|(i, (voter_ed25519, stake, qax_key))| AnchorSeat {
                seat: i as u16,
                stake,
                voter_ed25519,
                qax_key: Some(qax_key),
            })
            .collect();
        AnchorRoster { seats, others: 0 }
    }

    /// Attach per-seat `QAx` epoch public keys to an existing roster when counts match.
    pub fn with_qax_keys(mut self, pubkeys: &[Vec<u8>]) -> Self {
        if self.seats.len() == pubkeys.len() {
            for (seat, key) in self.seats.iter_mut().zip(pubkeys) {
                seat.qax_key = Some(key.clone());
            }
        }
        self
    }

    /// Option 1 regime switch: rosters with `<= 27` seats use L1 Ed25519 `ANCHOR (41)`;
    /// rosters with `> 27` seats (`28..1,024+`) automatically switch to `WitnessSeal::QAx`
    /// carried in batch metadata bound to `RootPublicFrame.roster_or_qax_root`.
    pub fn uses_qax(&self) -> bool {
        self.seats.len() > MAX_L1_ANCHOR_SEATS
    }

    /// What a quorum is measured against.
    pub fn active_stake(&self) -> u64 {
        self.seats.iter().fold(self.others, |acc, s| acc.saturating_add(s.stake))
    }

    pub fn stakes(&self) -> Vec<u64> {
        self.seats.iter().map(|s| s.stake).collect()
    }

    pub fn leader_for(&self, log_seq: u64, view: u32) -> Option<usize> {
        cached_leader(self.seats.iter().map(|s| s.stake), log_seq, view)
    }

    pub fn qax_roster(&self) -> Option<QAxRoster> {
        let mut keys = Vec::with_capacity(self.seats.len());
        let mut stakes = Vec::with_capacity(self.seats.len());
        for s in &self.seats {
            keys.push(s.qax_key.clone()?);
            stakes.push(s.stake);
        }
        Some(QAxRoster { keys, stakes })
    }

    /// Canonical 32-byte `roster_or_qax_root` pinned in `V_ROSTER_OR_QAX_ROOT` and [`RootPublicFrame`]:
    /// uses `dsig_agg::qax::Roster::commitment()` whenever `QAx` keys are present, and a domain-separated
    /// Keccak-256 table commitment over `(seat, stake, voter_ed25519)` otherwise.
    /// Streams directly into Keccak-256 without allocating or cloning seat keys.
    pub fn roster_or_qax_root(&self) -> [u8; 32] {
        let mut h = dsig_field::keccak::Keccak256::new();
        if self.seats.iter().all(|s| s.qax_key.is_some()) {
            h.update(b"dsig-agg/qax-roster/v1");
            h.update(&(self.seats.len() as u64).to_le_bytes());
            for s in &self.seats {
                let k = s.qax_key.as_deref().expect("all seats carry qax_key");
                h.update(&(k.len() as u64).to_le_bytes());
                h.update(k);
                h.update(&s.stake.to_le_bytes());
            }
            return h.finalize();
        }
        h.update(b"SSQROST1");
        h.update(&(self.seats.len() as u64).to_le_bytes());
        for s in &self.seats {
            h.update(&s.seat.to_le_bytes());
            h.update(&s.stake.to_le_bytes());
            h.update(&s.voter_ed25519);
        }
        h.finalize()
    }
}

/// Individual validator Witness `Seal` vote on an `< 150 ms` `ANCHOR` micro-batch.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum AnchorVote {
    Ed25519 {
        seat: u16,
        voter_pk: [u8; 32],
        #[serde(with = "sig64_hex")]
        sig: [u8; 64],
    },
    QAx {
        seat: u16,
        sig: Vec<u8>,
    },
}

mod sig64_hex {
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S: Serializer>(sig: &[u8; 64], s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(&hex::encode(sig))
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<[u8; 64], D::Error> {
        let hex_str = String::deserialize(d)?;
        let raw = hex::decode(&hex_str).map_err(serde::de::Error::custom)?;
        raw.try_into()
            .map_err(|_| serde::de::Error::custom("expected 64-byte Ed25519 signature"))
    }
}

impl AnchorVote {
    pub fn seat(&self) -> u16 {
        match self {
            AnchorVote::Ed25519 { seat, .. } | AnchorVote::QAx { seat, .. } => *seat,
        }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        match self {
            AnchorVote::Ed25519 { seat, voter_pk, sig } => {
                let mut out = Vec::with_capacity(1 + 2 + 32 + 64);
                out.push(0);
                out.extend_from_slice(&seat.to_le_bytes());
                out.extend_from_slice(voter_pk);
                out.extend_from_slice(sig);
                out
            }
            AnchorVote::QAx { seat, sig } => {
                let mut out = Vec::with_capacity(1 + 2 + 4 + sig.len());
                out.push(1);
                out.extend_from_slice(&seat.to_le_bytes());
                out.extend_from_slice(&(sig.len() as u32).to_le_bytes());
                out.extend_from_slice(sig);
                out
            }
        }
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let (&tag, rest) = b.split_first()?;
        match tag {
            0 => {
                if rest.len() != 2 + 32 + 64 {
                    return None;
                }
                let seat = u16::from_le_bytes(rest[0..2].try_into().ok()?);
                let voter_pk: [u8; 32] = rest[2..34].try_into().ok()?;
                let sig: [u8; 64] = rest[34..98].try_into().ok()?;
                Some(AnchorVote::Ed25519 { seat, voter_pk, sig })
            }
            1 => {
                if rest.len() < 6 {
                    return None;
                }
                let seat = u16::from_le_bytes(rest[0..2].try_into().ok()?);
                let len = u32::from_le_bytes(rest[2..6].try_into().ok()?) as usize;
                if rest.len() != 6 + len {
                    return None;
                }
                Some(AnchorVote::QAx { seat, sig: rest[6..].to_vec() })
            }
            _ => None,
        }
    }

    /// Verify a single vote against `seal` and `roster`.
    pub fn verify(&self, seal: &AnchorSeal, roster: &AnchorRoster, qax_params: Option<(Params, Kinds)>) -> Result<u64, AnchorError> {
        let seat_idx = self.seat() as usize;
        let entry = roster
            .seats
            .get(seat_idx)
            .filter(|s| s.seat == self.seat() && s.stake > 0)
            .ok_or(AnchorError::UnknownSeat { seat: self.seat() })?;
        match self {
            AnchorVote::Ed25519 { seat, voter_pk, sig } => {
                if *voter_pk != entry.voter_ed25519 {
                    return Err(AnchorError::VoterKeyMismatch { seat: *seat });
                }
                let vk = VerifyingKey::from_bytes(voter_pk).map_err(|_| AnchorError::InvalidEd25519Sig { seat: *seat })?;
                let signature = Signature::from_bytes(sig);
                vk.verify_strict(&seal.to_bytes(), &signature)
                    .map_err(|_| AnchorError::InvalidEd25519Sig { seat: *seat })?;
                Ok(entry.stake)
            }
            AnchorVote::QAx { seat, sig } => {
                let (params, kinds) = qax_params.ok_or(AnchorError::MissingQAxKey { seat: *seat })?;
                let key = entry.qax_key.as_deref().ok_or(AnchorError::MissingQAxKey { seat: *seat })?;
                let payload = qax_anchor_payload(seal);
                let msg = qax::message(QAX_ANCHOR_KIND, seal.log_seq, &payload);
                if !qax::verify(&params, &kinds, &msg, key, sig) {
                    return Err(AnchorError::InvalidQAxSig { seat: *seat });
                }
                Ok(entry.stake)
            }
        }
    }
}

/// Canonical 32-byte `QAx` payload binding `(vault, inputs_root, zoda_da_root)` at `slot = seal.log_seq`.
pub fn qax_anchor_payload(seal: &AnchorSeal) -> [u8; 32] {
    let pair = anchor_payload_digest(&HostKeccak256, &seal.inputs_root, &seal.zoda_da_root);
    HostKeccak256.keccak256_slices(&[b"SSQQAXA1", &seal.vault, &pair])
}

/// Sign an Ed25519 `SSQRTFY1` Witness `Seal` vote strictly under `SignsOnce` (WAL-before-sign):
/// the vote record is durably `fsync`ed to `wal` BEFORE any signature bytes return to the caller,
/// and conflicting `(inputs_root, zoda_da_root)` pairs at `seal.log_seq` are refused.
pub fn sign_anchor_ed25519_once(
    wal: &mut Wal,
    replay: &mut ReplayState,
    signing_key: &SigningKey,
    seat: u16,
    seal: &AnchorSeal,
) -> Result<AnchorVote, String> {
    let voter_pk = signing_key.verifying_key().to_bytes();
    let msg = seal.to_bytes();
    let wire = wal.record_witness_seal_once(replay, seal.log_seq, seal.inputs_root, seal.zoda_da_root, || {
        let sig = signing_key.sign(&msg).to_bytes();
        Ok(AnchorVote::Ed25519 { seat, voter_pk, sig }.to_bytes())
    })?;
    AnchorVote::from_bytes(&wire).ok_or_else(|| "invalid persisted Ed25519 AnchorVote".to_string())
}

/// Sign a `QAx` one-time hash Witness `Seal` vote strictly under `SignsOnce` (WAL-before-sign).
pub fn sign_anchor_qax_once(
    wal: &mut Wal,
    replay: &mut ReplayState,
    kp: &qax::KeyPair,
    root: &[u8],
    path: &[Vec<u8>],
    seat: u16,
    seal: &AnchorSeal,
    grind_bound: u64,
) -> Result<Option<AnchorVote>, String> {
    let payload = qax_anchor_payload(seal);
    let Some(sig) = kp.sign_with_path(root, path, QAX_ANCHOR_KIND, seal.log_seq, &payload, grind_bound) else {
        return Ok(None);
    };
    let candidate = AnchorVote::QAx { seat, sig }.to_bytes();
    let wire = wal.record_witness_seal_once(replay, seal.log_seq, seal.inputs_root, seal.zoda_da_root, || Ok(candidate))?;
    Ok(AnchorVote::from_bytes(&wire))
}

/// Certified `> 2/3` raw unmasked stake Witness `Seal` over an `< 150 ms` `ANCHOR` micro-batch:
/// - `Ed25519`: `1..=27` Ed25519 `SSQRTFY1` signatures checked directly in 1 L1 `ANCHOR (41)` transaction.
/// - `QAx`: `100..1,000+` post-quantum one-time hash votes aggregated into one [`CertificateProof`]
///   verified against `roster_or_qax_root` with `0` L1 signature bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WitnessSeal {
    Ed25519 {
        /// `(seat, voter_pk, sig)` in strictly ascending `seat` order.
        signers: Vec<(u16, [u8; 32], [u8; 64])>,
        signed_stake: u64,
        active_stake: u64,
    },
    QAx {
        stmt: CertStatement,
        proof: CertificateProof,
        signed_stake: u64,
        active_stake: u64,
    },
}

impl WitnessSeal {
    /// Only for the witness assembled locally from verified votes. Read the
    /// actual signers, since assembly can leave some votes out.
    fn signing_stakes(&self, roster: &AnchorRoster) -> Vec<u64> {
        let mut paid = vec![0; roster.seats.len()];
        match self {
            Self::Ed25519 { signers, .. } => {
                for &(seat, _, _) in signers {
                    let i = usize::from(seat);
                    paid[i] = roster.seats[i].stake;
                }
            }
            Self::QAx { stmt, .. } => {
                for ((weight, seat), signed) in paid.iter_mut().zip(&roster.seats).zip(&stmt.bits) {
                    if *signed {
                        *weight = seat.stake;
                    }
                }
            }
        }
        paid
    }

    /// Assemble an Ed25519 Witness `Seal` (`<= 27` seats) once `> 2/3` raw unmasked stake (`2 * active < 3 * signed`) has voted.
    pub fn assemble_ed25519(seal: &AnchorSeal, roster: &AnchorRoster, votes: &[AnchorVote]) -> Result<Self, AnchorError> {
        let active_stake = roster.active_stake();
        if active_stake == 0 {
            return Err(AnchorError::EmptyRoster);
        }
        let mut by_seat: BTreeMap<u16, ([u8; 32], [u8; 64], u64)> = BTreeMap::new();
        for v in votes {
            if let AnchorVote::Ed25519 { seat, voter_pk, sig } = v {
                // One that was convicted since it signed counts for nothing, and does not stop the others.
                let gone = roster.seats.get(usize::from(*seat)).is_some_and(|s| s.stake == 0 && s.voter_ed25519 == *voter_pk);
                if gone || by_seat.contains_key(seat) {
                    continue;
                }
                let stake = v.verify(seal, roster, None)?;
                by_seat.insert(*seat, (*voter_pk, *sig, stake));
            }
        }
        // If more than 27 seats voted on a <= 27-quorum network, select top-stake seats first, then sort by seat.
        let mut ranked: Vec<(u16, [u8; 32], [u8; 64], u64)> = by_seat
            .into_iter()
            .map(|(seat, (pk, sig, stake))| (seat, pk, sig, stake))
            .collect();
        if ranked.len() > MAX_L1_ANCHOR_SEATS {
            ranked.sort_by(|a, b| b.3.cmp(&a.3).then_with(|| a.0.cmp(&b.0)));
            ranked.truncate(MAX_L1_ANCHOR_SEATS);
            ranked.sort_by_key(|x| x.0);
        }
        let signed_stake: u64 = ranked.iter().fold(0u64, |acc, x| acc.saturating_add(x.3));
        if !quorum(signed_stake, active_stake) {
            return Err(AnchorError::InsufficientStake { signed_stake, active_stake });
        }
        if ranked.is_empty() || ranked.len() > MAX_L1_ANCHOR_SEATS {
            return Err(AnchorError::Ed25519SeatBound { count: ranked.len() });
        }
        let signers = ranked.into_iter().map(|(s, pk, sig, _)| (s, pk, sig)).collect();
        Ok(WitnessSeal::Ed25519 {
            signers,
            signed_stake,
            active_stake,
        })
    }

    /// Assemble and prove a succinct `QAx` Witness `Seal` (`100..1,000+` PQ seats, `0` L1 signature bytes)
    /// once `> 2/3` raw unmasked stake (`2 * active < 3 * signed`) has voted.
    pub fn assemble_qax(
        seal: &AnchorSeal,
        roster: &AnchorRoster,
        params: Params,
        kinds: Kinds,
        votes: &[AnchorVote],
    ) -> Result<Self, AnchorError> {
        let active_stake = roster.active_stake();
        if active_stake == 0 {
            return Err(AnchorError::EmptyRoster);
        }
        let qr = roster.qax_roster().ok_or(AnchorError::MissingQAxKey { seat: 0 })?;
        let raw_votes: Vec<(usize, Vec<u8>)> = votes
            .iter()
            .filter_map(|v| match v {
                AnchorVote::QAx { seat, sig }
                    if roster.seats.get(usize::from(*seat)).is_some_and(|s| s.stake > 0) =>
                {
                    Some((*seat as usize, sig.clone()))
                }
                _ => None,
            })
            .collect();
        let payload = qax_anchor_payload(seal);
        // `num = 2, den = 3` in `qax::collect` checks `2 * total <= 3 * signed`; we additionally enforce
        // strict `quorum(signed_stake, active_stake)` (`2 * total < 3 * signed`).
        let (stmt, sigs) = qax::collect(params, kinds, &qr, seal.log_seq, QAX_ANCHOR_KIND, &payload, &raw_votes, 2, 3)
            .map_err(AnchorError::QAxCert)?;
        let (signed_u128, _) = qr.tally(&stmt.bits);
        let signed_stake = u64::try_from(signed_u128).unwrap_or(u64::MAX);
        if !quorum(signed_stake, active_stake) {
            return Err(AnchorError::InsufficientStake { signed_stake, active_stake });
        }
        let proof = qax::prove_certificate(&stmt, &qr, &sigs, BinTarget::Common128, Destination::Chain)
            .map_err(AnchorError::QAxCert)?;
        Ok(WitnessSeal::QAx {
            stmt,
            proof,
            signed_stake,
            active_stake,
        })
    }

    /// Automatic Option 1 assembly: selects `WitnessSeal::QAx` whenever `roster.uses_qax()` (`N > 27`)
    /// and `WitnessSeal::Ed25519` whenever `N <= 27`.
    pub fn assemble_auto(
        seal: &AnchorSeal,
        roster: &AnchorRoster,
        qax_params: Option<(Params, Kinds)>,
        votes: &[AnchorVote],
    ) -> Result<Self, AnchorError> {
        if roster.uses_qax() {
            let (params, kinds) = qax_params.ok_or(AnchorError::MissingQAxKey { seat: 0 })?;
            Self::assemble_qax(seal, roster, params, kinds, votes)
        } else {
            Self::assemble_ed25519(seal, roster, votes)
        }
    }

    pub fn is_qax(&self) -> bool {
        matches!(self, WitnessSeal::QAx { .. })
    }

    /// L1 `ANCHOR (41)` Ed25519 signers iff eligible (`N <= 27`). Returns `None` for `WitnessSeal::QAx`
    /// so `> 27`-seat rosters never emit unsigned L1 `ANCHOR (41)` transactions.
    pub fn l1_anchor_signers(&self) -> Option<&[(u16, [u8; 32], [u8; 64])]> {
        match self {
            WitnessSeal::Ed25519 { signers, .. } => Some(signers.as_slice()),
            WitnessSeal::QAx { .. } => None,
        }
    }

    pub fn signed_stake(&self) -> u64 {
        match self {
            WitnessSeal::Ed25519 { signed_stake, .. } | WitnessSeal::QAx { signed_stake, .. } => *signed_stake,
        }
    }

    pub fn active_stake(&self) -> u64 {
        match self {
            WitnessSeal::Ed25519 { active_stake, .. } | WitnessSeal::QAx { active_stake, .. } => *active_stake,
        }
    }

    /// Verify a Witness `Seal` against `seal` and `roster`, enforcing `> 2/3` raw unmasked stake
    /// (`2 * active_stake < 3 * signed_stake`).
    pub fn verify(&self, seal: &AnchorSeal, roster: &AnchorRoster) -> Result<(), AnchorError> {
        let active = roster.active_stake();
        if active == 0 {
            return Err(AnchorError::EmptyRoster);
        }
        match self {
            WitnessSeal::Ed25519 { signers, signed_stake, active_stake } => {
                if *active_stake != active {
                    return Err(AnchorError::InsufficientStake { signed_stake: *signed_stake, active_stake: active });
                }
                if signers.is_empty() || signers.len() > MAX_L1_ANCHOR_SEATS {
                    return Err(AnchorError::Ed25519SeatBound { count: signers.len() });
                }
                let msg = seal.to_bytes();
                let mut prev_seat: Option<u16> = None;
                let mut tallied = 0u64;
                for &(seat, voter_pk, sig) in signers {
                    if prev_seat.is_some_and(|p| seat <= p) {
                        return Err(AnchorError::DuplicateOrUnsortedSeat { seat });
                    }
                    prev_seat = Some(seat);
                    let entry = roster
                        .seats
                        .get(seat as usize)
                        .filter(|s| s.seat == seat && s.stake > 0)
                        .ok_or(AnchorError::UnknownSeat { seat })?;
                    if entry.voter_ed25519 != voter_pk {
                        return Err(AnchorError::VoterKeyMismatch { seat });
                    }
                    let vk = VerifyingKey::from_bytes(&voter_pk).map_err(|_| AnchorError::InvalidEd25519Sig { seat })?;
                    vk.verify_strict(&msg, &Signature::from_bytes(&sig))
                        .map_err(|_| AnchorError::InvalidEd25519Sig { seat })?;
                    tallied = tallied.saturating_add(entry.stake);
                }
                if tallied != *signed_stake || !quorum(tallied, active) {
                    return Err(AnchorError::InsufficientStake { signed_stake: tallied, active_stake: active });
                }
                Ok(())
            }
            WitnessSeal::QAx { stmt, proof, signed_stake, active_stake } => {
                if *active_stake != active {
                    return Err(AnchorError::InsufficientStake { signed_stake: *signed_stake, active_stake: active });
                }
                let qr = roster.qax_roster().ok_or(AnchorError::MissingQAxKey { seat: 0 })?;
                if stmt.slot != seal.log_seq
                    || stmt.kind != QAX_ANCHOR_KIND
                    || stmt.payload.as_slice() != qax_anchor_payload(seal)
                    || stmt.roster != qr.commitment()
                {
                    return Err(AnchorError::QAxStatementMismatch);
                }
                let (tallied_u128, _) = qr.tally(&stmt.bits);
                let tallied = u64::try_from(tallied_u128).unwrap_or(u64::MAX);
                if tallied != *signed_stake || !quorum(tallied, active) {
                    return Err(AnchorError::InsufficientStake { signed_stake: tallied, active_stake: active });
                }
                qax::verify_certificate(stmt, &qr, proof, BinTarget::Common128, Destination::Chain)
                    .map_err(AnchorError::QAxCert)?;
                Ok(())
            }
        }
    }
}

/// Self-proving `DoubleSeal` equivocation evidence for `SLASH (40)` / `SHARE (69)`, and for `OP_SLASH_EQUIVOCATION (4)` of the stake program.
/// Can never convict an honest validator running `SignsOnce` ([`sign_anchor_ed25519_once`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DoubleSealEvidence {
    pub voter_pk: [u8; 32],
    pub first_msg: [u8; ANCHOR_SEAL_BYTES],
    pub first_sig: [u8; 64],
    pub second_msg: [u8; ANCHOR_SEAL_BYTES],
    pub second_sig: [u8; 64],
}

impl DoubleSealEvidence {
    pub fn extract(
        voter_pk: [u8; 32],
        first: (&AnchorSeal, &[u8; 64]),
        second: (&AnchorSeal, &[u8; 64]),
    ) -> Option<Self> {
        let first_msg = first.0.to_bytes();
        let second_msg = second.0.to_bytes();
        if !conflicts_double_seal(&first_msg, &second_msg) {
            return None;
        }
        let vk = VerifyingKey::from_bytes(&voter_pk).ok()?;
        vk.verify_strict(&first_msg, &Signature::from_bytes(first.1)).ok()?;
        vk.verify_strict(&second_msg, &Signature::from_bytes(second.1)).ok()?;
        Some(DoubleSealEvidence {
            voter_pk,
            first_msg,
            first_sig: *first.1,
            second_msg,
            second_sig: *second.1,
        })
    }
}

/// How far behind the log's next number, and ahead of it, a seal is remembered.
pub const SEALS_BEHIND: u64 = 1024;
pub const SEALS_AHEAD: u64 = 64;
/// How many batches past the last one that L1 settled a batch's seal is remembered at least. A batch is sealed when it is made and settled when it is proved, so the next number to seal is ahead of L1's by
/// what is made in the time a proof takes.
pub const BATCHES_UNSETTLED: u64 = 1024;
/// The most seals that are remembered.
const MOST_SEALS: usize = 1 << 16;

/// The first seal that each voter was seen to sign at each number of the vault's log. A second one with other roots convicts it.
///
/// It is by the voter's key and not by its seat: L1 convicts a key, and a seat's number may be another's in the next epoch.
#[derive(Clone, Debug, Default)]
pub struct SeenAnchorSeals {
    of: BTreeMap<(u64, [u8; 32]), (AnchorSeal, [u8; 64])>,
}

impl SeenAnchorSeals {
    /// Take a seal that `voter` signed, where the log's next number is `next`: the two that convict it, if it signed another at this number. The caller says that the voter has a stake and the vault is
    /// its own. A signature that does not verify, or a number that is far from the log's, leaves nothing here.
    pub fn see(&mut self, next: u64, voter: [u8; 32], seal: AnchorSeal, sig: [u8; 64]) -> Option<DoubleSealEvidence> {
        self.see_until(next, next, voter, seal, sig)
    }

    /// [`Self::see`] where the numbers go on past what L1 has: `settled` is the next that L1 waits for, and `next` (no less) the next that is sealed, as far as the caller knows. What is remembered is from
    /// [`SEALS_BEHIND`] before the first to [`SEALS_AHEAD`] after the second. A voter fills no more than that, and when all of them fill it the lowest numbers go first.
    pub fn see_until(&mut self, settled: u64, next: u64, voter: [u8; 32], seal: AnchorSeal, sig: [u8; 64]) -> Option<DoubleSealEvidence> {
        let from = settled.saturating_sub(SEALS_BEHIND);
        if self.of.first_key_value().is_some_and(|e| e.0.0 < from) {
            self.of = self.of.split_off(&(from, [0; 32]));
        }
        if !(from..=next.max(settled).saturating_add(SEALS_AHEAD)).contains(&seal.log_seq) {
            return None;
        }
        if let Some((was, by)) = self.of.get(&(seal.log_seq, voter)) {
            return DoubleSealEvidence::extract(voter, (was, by), (&seal, &sig));
        }
        VerifyingKey::from_bytes(&voter).ok()?.verify_strict(&seal.to_bytes(), &Signature::from_bytes(&sig)).ok()?;
        if self.of.len() >= MOST_SEALS {
            self.of.pop_first();
        }
        self.of.insert((seal.log_seq, voter), (seal, sig));
        None
    }

    pub fn len(&self) -> usize {
        self.of.len()
    }

    pub fn is_empty(&self) -> bool {
        self.of.is_empty()
    }
}

mod seal_msg_hex {
    use dsig_solana_wire::bridge_vault::ANCHOR_SEAL_BYTES;
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S: Serializer>(msg: &[u8; ANCHOR_SEAL_BYTES], s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(&hex::encode(msg))
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<[u8; ANCHOR_SEAL_BYTES], D::Error> {
        let hex_str = String::deserialize(d)?;
        let raw = hex::decode(&hex_str).map_err(serde::de::Error::custom)?;
        raw.try_into()
            .map_err(|_| serde::de::Error::custom("expected 112-byte SSQRTFY1 anchor seal message"))
    }
}

/// Self-proving `DoubleQAxSeal` equivocation evidence for `QAx` one-time hash votes:
/// two distinct `SSQRTFY1` [`AnchorSeal`]s at the same `(vault, log_seq)` with distinct
/// `(inputs_root, zoda_da_root)` payloads, both validly verified under the same seat's
/// pinned `QAx` epoch public key at leaf `params.leaf_of(log_seq, QAX_ANCHOR_KIND)`.
/// Can never convict an honest validator running `SignsOnce` ([`sign_anchor_qax_once`]).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DoubleQAxSeal {
    pub seat: u16,
    pub voter_ed25519: [u8; 32],
    pub qax_key: Vec<u8>,
    pub roster_or_qax_root: [u8; 32],
    #[serde(with = "seal_msg_hex")]
    pub first_msg: [u8; ANCHOR_SEAL_BYTES],
    pub first_sig: Vec<u8>,
    #[serde(with = "seal_msg_hex")]
    pub second_msg: [u8; ANCHOR_SEAL_BYTES],
    pub second_sig: Vec<u8>,
}

impl DoubleQAxSeal {
    /// Extract self-proving `DoubleQAxSeal` evidence from two conflicting `QAx` anchor votes by `seat`.
    pub fn extract(
        seat: u16,
        roster: &AnchorRoster,
        params: Params,
        kinds: Kinds,
        first: (&AnchorSeal, &[u8]),
        second: (&AnchorSeal, &[u8]),
    ) -> Option<Self> {
        let first_msg = first.0.to_bytes();
        let second_msg = second.0.to_bytes();
        if !conflicts_double_seal(&first_msg, &second_msg) {
            return None;
        }
        let p1 = qax_anchor_payload(first.0);
        let p2 = qax_anchor_payload(second.0);
        if p1 == p2 {
            return None;
        }
        let entry = roster.seats.get(usize::from(seat)).filter(|s| s.seat == seat)?;
        let qax_key = entry.qax_key.as_ref()?;
        let m1 = qax::message(QAX_ANCHOR_KIND, first.0.log_seq, &p1);
        let m2 = qax::message(QAX_ANCHOR_KIND, second.0.log_seq, &p2);
        if !qax::verify(&params, &kinds, &m1, qax_key, first.1)
            || !qax::verify(&params, &kinds, &m2, qax_key, second.1)
        {
            return None;
        }
        Some(DoubleQAxSeal {
            seat,
            voter_ed25519: entry.voter_ed25519,
            qax_key: qax_key.clone(),
            roster_or_qax_root: roster.roster_or_qax_root(),
            first_msg,
            first_sig: first.1.to_vec(),
            second_msg,
            second_sig: second.1.to_vec(),
        })
    }

    /// Independently re-verify this self-proving `DoubleQAxSeal` against `roster` and `(params, kinds)`.
    pub fn verify(&self, roster: &AnchorRoster, params: Params, kinds: Kinds) -> bool {
        if self.roster_or_qax_root != roster.roster_or_qax_root() {
            return false;
        }
        let Some(first_seal) = AnchorSeal::from_bytes(&self.first_msg) else {
            return false;
        };
        let Some(second_seal) = AnchorSeal::from_bytes(&self.second_msg) else {
            return false;
        };
        Self::extract(
            self.seat,
            roster,
            params,
            kinds,
            (&first_seal, &self.first_sig),
            (&second_seal, &self.second_sig),
        )
        .is_some_and(|ev| ev.voter_ed25519 == self.voter_ed25519 && ev.qax_key == self.qax_key)
    }
}

/// Window bounds for [`SeenQAxAnchorSeals`] (self-contained across `QAx` watchtower instances).
const QAX_SEALS_BEHIND: u64 = 1024;
const QAX_SEALS_AHEAD: u64 = 64;
const QAX_MOST_SEALS: usize = 1 << 16;

/// Bounded watchtower tracker for `QAx` anchor votes, analogous to [`SeenAnchorSeals`]:
/// remembers the first valid `QAx` vote per `(log_seq, seat)` and extracts [`DoubleQAxSeal`] on conflict.
#[derive(Clone, Debug, Default)]
pub struct SeenQAxAnchorSeals {
    of: BTreeMap<(u64, u16), (AnchorSeal, Vec<u8>)>,
}

impl SeenQAxAnchorSeals {
    #[allow(clippy::too_many_arguments)]
    pub fn see(
        &mut self,
        next: u64,
        roster: &AnchorRoster,
        params: Params,
        kinds: Kinds,
        seat: u16,
        seal: AnchorSeal,
        sig: Vec<u8>,
    ) -> Option<DoubleQAxSeal> {
        let from = next.saturating_sub(QAX_SEALS_BEHIND);
        if self.of.first_key_value().is_some_and(|e| e.0.0 < from) {
            self.of = self.of.split_off(&(from, 0));
        }
        if !(from..=next.saturating_add(QAX_SEALS_AHEAD)).contains(&seal.log_seq) {
            return None;
        }
        if let Some((was, by)) = self.of.get(&(seal.log_seq, seat)) {
            return DoubleQAxSeal::extract(seat, roster, params, kinds, (was, by), (&seal, &sig));
        }
        let key = roster.seats.get(usize::from(seat)).filter(|s| s.seat == seat)?.qax_key.as_ref()?;
        let msg = qax::message(QAX_ANCHOR_KIND, seal.log_seq, &qax_anchor_payload(&seal));
        if !qax::verify(&params, &kinds, &msg, key, &sig) {
            return None;
        }
        if self.of.len() >= QAX_MOST_SEALS {
            self.of.pop_first();
        }
        self.of.insert((seal.log_seq, seat), (seal, sig));
        None
    }

    pub fn len(&self) -> usize {
        self.of.len()
    }

    pub fn is_empty(&self) -> bool {
        self.of.is_empty()
    }
}

/// Running unified `fall`-free log `inputs_chain` tracker binding every consumed L1 entry
/// (`DEPOSIT = 33`, `POST = 80`, `SEAL = 84`) and `< 150 ms` `ANCHOR = 41` `(inputs_root, zoda_da_root)`
/// micro-batch straight into [`RootPublicFrame`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnifiedInputsChain {
    pub chain: [u8; 32],
    pub next_log_seq: u64,
}

impl UnifiedInputsChain {
    pub const fn genesis() -> Self {
        UnifiedInputsChain {
            chain: [0u8; 32],
            next_log_seq: 0,
        }
    }

    pub const fn from_cursor(chain: [u8; 32], next_log_seq: u64) -> Self {
        UnifiedInputsChain { chain, next_log_seq }
    }

    /// Append a `DEPOSIT (33)` value entry at `next_log_seq`.
    pub fn append_deposit(&mut self, amount: u64, to: &[u8; 50]) -> [u8; 32] {
        self.chain = deposit_link(&HostKeccak256, &self.chain, self.next_log_seq, amount, to, KIND_VALUE, &[0u8; 32]);
        self.next_log_seq = self.next_log_seq.saturating_add(1);
        self.chain
    }

    /// Append a `POST (80)` cleartext L1 message/call entry at `next_log_seq`.
    pub fn append_post(&mut self, amount: u64, to: &[u8; 50], kind: u64, msg_digest: &[u8; 32]) -> [u8; 32] {
        self.chain = deposit_link(&HostKeccak256, &self.chain, self.next_log_seq, amount, to, kind, msg_digest);
        self.next_log_seq = self.next_log_seq.saturating_add(1);
        self.chain
    }

    /// Append a single-tx `SEAL (84)` (`2.1–2.4 kB` silent GGM envelope or Hint-MLWE flow commitment) at `next_log_seq`.
    pub fn append_seal(&mut self, amount: u64, sender: &[u8; 32], back: &[u8; 32], commitment: &[u8; 32]) -> [u8; 32] {
        self.chain = seal_log_link(&HostKeccak256, &self.chain, self.next_log_seq, amount, sender, back, commitment);
        self.next_log_seq = self.next_log_seq.saturating_add(1);
        self.chain
    }

    /// Append an `< 150 ms` `ANCHOR (41)` micro-batch `(inputs_root, zoda_da_root)` at `next_log_seq`.
    pub fn append_anchor(&mut self, inputs_root: &[u8; 32], zoda_da_root: &[u8; 32]) -> [u8; 32] {
        self.chain = anchor_log_link(&HostKeccak256, &self.chain, self.next_log_seq, inputs_root, zoda_da_root);
        self.next_log_seq = self.next_log_seq.saturating_add(1);
        self.chain
    }

    pub fn words(&self) -> [u64; 4] {
        bytes32_to_words4(&self.chain)
    }

    /// Bind this `inputs_chain` into the locked 5-digest [`RootPublicFrame`].
    pub fn into_root_public_frame(
        &self,
        pre_root: &[u8; 32],
        post_root: &[u8; 32],
        exits_root: &[u8; 32],
        exits_total: u64,
        exits_count: u64,
        roster_or_qax_root: &[u8; 32],
    ) -> RootPublicFrame {
        RootPublicFrame {
            pre_root: bytes32_to_words4(pre_root),
            post_root: bytes32_to_words4(post_root),
            inputs_chain: self.words(),
            exits_root: bytes32_to_words4(exits_root),
            exits_total,
            exits_count,
            roster_or_qax_root: bytes32_to_words4(roster_or_qax_root),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cached_leaders_match_cold_lookups_across_rewinds_and_stake_changes() {
        let mut roster = AnchorRoster::from_ed25519_stakes([5, 1, 1, 0].map(|w| ([0; 32], w)));
        for view in 0..4 {
            assert_eq!(smooth_weighted_leader(&[0, 7, 0], 9, view), Some(1));
        }
        for stakes in [[5, 1, 1, 0], [0, 7, 7, 2], [0; 4], [1_000_000, 0, 1, 1]] {
            for (s, w) in roster.seats.iter_mut().zip(stakes) {
                s.stake = w;
            }
            for seq in (0..64).chain([4095, 4096, 4097, 4096, 11, 11, 0, u64::MAX]) {
                for view in [0, 1, 3, 0] {
                    let expected = SmoothWeightedSchedule::new(stakes.to_vec()).leader_at(seq, view);
                    assert_eq!(roster.leader_for(seq, view), expected);
                    assert_eq!(smooth_weighted_leader(&stakes, seq, view), expected);
                }
            }
        }
    }

    #[test]
    fn swrr_interleaves_smoothly_and_failover_skips_stalled_primary() {
        let stakes = vec![500, 100, 100];
        let mut sched = SmoothWeightedSchedule::new(stakes.clone());
        let picks: Vec<usize> = (0..7).map(|seq| sched.leader_at(seq, 0).unwrap()).collect();
        // Classic smooth weighted round-robin: 5:1:1 without 5-slot bursts.
        assert_eq!(picks, vec![0, 0, 1, 0, 2, 0, 0]);
        for seq in 0..14 {
            let p0 = smooth_weighted_leader(&stakes, seq, 0).unwrap();
            let p1 = smooth_weighted_leader(&stakes, seq, 1).unwrap();
            assert_ne!(p0, p1, "view=1 failover must never stay stuck on a crashed primary");
        }
        // Extreme stake skew (99% on seat 0) still fails over to seat 1 / seat 2 on view >= 1.
        let skewed = vec![99_000_000, 500_000, 500_000];
        assert_eq!(smooth_weighted_leader(&skewed, 0, 0), Some(0));
        assert_ne!(smooth_weighted_leader(&skewed, 0, 1), Some(0));
    }

    #[test]
    fn ed25519_witness_seal_signs_once_quorum_and_double_seal_detection() {
        let dir = tempfile::tempdir().unwrap();
        let keys: Vec<SigningKey> = (1..=4u8).map(|i| SigningKey::from_bytes(&[i; 32])).collect();
        let roster = AnchorRoster::from_ed25519_stakes(
            keys.iter().map(|k| (k.verifying_key().to_bytes(), 25)),
        );
        let seal_a = AnchorSeal {
            vault: [7; 32],
            log_seq: 11,
            inputs_root: [1; 32],
            zoda_da_root: [2; 32],
        };
        let seal_b = AnchorSeal {
            zoda_da_root: [3; 32],
            ..seal_a
        };

        let mut wals: Vec<(Wal, ReplayState)> = (0..4)
            .map(|i| Wal::open(dir.path().join(format!("v{i}.wal"))).unwrap()).map(|(w, r)| (w, ReplayState::from_records(&r)))
            .collect();

        let mut sign = |i: usize, seal: &AnchorSeal| {
            let (wal, said) = &mut wals[i];
            sign_anchor_ed25519_once(wal, said, &keys[i], i as u16, seal)
        };

        // 2 of 4 equal seats = 50/100 <= 2/3 -> rejected!
        let v0 = sign(0, &seal_a).unwrap();
        let v1 = sign(1, &seal_a).unwrap();
        assert!(matches!(
            WitnessSeal::assemble_ed25519(&seal_a, &roster, &[v0.clone(), v1.clone()]),
            Err(AnchorError::InsufficientStake { signed_stake: 50, active_stake: 100 })
        ));

        // Idempotent replay on identical seal succeeds, conflicting seal at same log_seq is refused!
        let v0_replay = sign(0, &seal_a).unwrap();
        assert_eq!(v0, v0_replay);
        let conflict_err = sign(0, &seal_b).unwrap_err();
        assert!(conflict_err.contains("SignsOnce"), "unexpected error: {conflict_err}");

        // 3 of 4 equal seats = 75/100 > 2/3 (200 < 225) -> accepted!
        let v2 = sign(2, &seal_a).unwrap();
        let cert = WitnessSeal::assemble_ed25519(&seal_a, &roster, &[v2, v0, v1]).unwrap();
        assert_eq!(cert.signed_stake(), 75);
        cert.verify(&seal_a, &roster).unwrap();

        // If a dishonest node bypasses WAL and signs both seal_a and seal_b, DoubleSealEvidence extracts proof.
        let sig_a = keys[3].sign(&seal_a.to_bytes()).to_bytes();
        let sig_b = keys[3].sign(&seal_b.to_bytes()).to_bytes();
        assert!(DoubleSealEvidence::extract(keys[3].verifying_key().to_bytes(), (&seal_a, &sig_a), (&seal_a, &sig_a)).is_none());
        assert!(DoubleSealEvidence::extract(keys[3].verifying_key().to_bytes(), (&seal_a, &sig_a), (&seal_b, &sig_b)).is_some());
    }

    /// The table keeps one seal a voter and number, near the log's end; it finds the second one whichever comes first, and nothing that a stranger makes up is in it.
    #[test]
    fn a_second_seal_of_a_number_convicts_and_the_table_is_bounded() {
        let key = SigningKey::from_bytes(&[5; 32]);
        let (who, other) = (key.verifying_key().to_bytes(), SigningKey::from_bytes(&[6; 32]).verifying_key().to_bytes());
        let at = |n: u64, d: u8| AnchorSeal { vault: [7; 32], log_seq: n, inputs_root: [d; 32], zoda_da_root: [2; 32] };
        let sign = |s: &AnchorSeal| key.sign(&s.to_bytes()).to_bytes();
        let (a, b) = (at(9, 1), at(9, 3));
        let mut seen = SeenAnchorSeals::default();
        // Under a key that did not sign it, and with a signature of the other.
        assert!(seen.see(9, other, a, sign(&a)).is_none() && seen.see(9, who, a, sign(&b)).is_none() && seen.is_empty());
        assert!(seen.see(9, who, a, sign(&a)).is_none() && seen.see(9, who, a, sign(&a)).is_none() && seen.see(9, who, at(10, 3), sign(&at(10, 3))).is_none());
        // A conflict that the voter did not sign is none.
        assert!(seen.see(9, who, b, sign(&a)).is_none());
        let found = seen.see(9, who, b, sign(&b)).unwrap();
        assert_eq!((found.voter_pk, found.first_msg, found.second_msg), (who, a.to_bytes(), b.to_bytes()));
        assert_eq!(seen.len(), 2);
        let far = at(9 + SEALS_AHEAD + 1, 1);
        assert!(seen.see(9, who, far, sign(&far)).is_none() && seen.len() == 2, "ahead of what anybody seals");
        // Batches are sealed ahead of what L1 has settled: the same seal is in reach when the caller knows how far.
        let (mut batches, twin) = (SeenAnchorSeals::default(), AnchorSeal { inputs_root: [0xEE; 32], ..far });
        assert!(batches.see_until(9, far.log_seq, who, far, sign(&far)).is_none() && batches.len() == 1);
        assert!(batches.see(9, who, twin, sign(&twin)).is_none(), "out of reach, nothing is compared");
        assert_eq!(batches.see_until(9, far.log_seq, who, twin, sign(&twin)).map(|e| e.first_msg), Some(far.to_bytes()));
        // The log goes on, and what is far behind is let go.
        let late = at(9 + SEALS_BEHIND + 1, 1);
        seen.see(late.log_seq, who, late, sign(&late));
        assert_eq!(seen.len(), 2, "10 is still near, 9 is not");
        assert!(seen.see(late.log_seq, who, b, sign(&b)).is_none());
    }

    /// Quorums are of what L1 says is left: a convicted seat's vote is nothing and does not stop the others', and stake that nobody here signs for is asked for all the same.
    #[test]
    fn a_roster_goes_by_what_l1_has_left() {
        let keys: Vec<SigningKey> = (1..=4u8).map(|i| SigningKey::from_bytes(&[i; 32])).collect();
        let who: Vec<[u8; 32]> = keys.iter().map(|k| k.verifying_key().to_bytes()).collect();
        let seal = AnchorSeal { vault: [7; 32], log_seq: 1, inputs_root: [1; 32], zoda_da_root: [2; 32] };
        let votes: Vec<AnchorVote> = (0..3).map(|i| AnchorVote::Ed25519 { seat: i as u16, voter_pk: who[i], sig: keys[i].sign(&seal.to_bytes()).to_bytes() }).collect();
        let mut of: BTreeMap<[u8; 32], u64> = who.iter().copied().zip([40, 30, 25, 5]).collect();
        // The first is convicted: 55 of 60 signed, and with it 55 of 100 would be no quorum.
        of.insert(who[0], 0);
        let after = AnchorRoster::by_l1(&who, &of, 60);
        let cert = WitnessSeal::assemble_ed25519(&seal, &after, &votes).unwrap();
        assert_eq!((cert.signed_stake(), cert.active_stake()), (55, 60));
        cert.verify(&seal, &after).unwrap();
        let WitnessSeal::Ed25519 { signers, .. } = &cert else { unreachable!() };
        assert_eq!(signers.iter().map(|s| s.0).collect::<Vec<_>>(), [1, 2]);
        // 40 more stand behind nobody who can sign.
        let owed = AnchorRoster::by_l1(&who, &of, 100);
        assert_eq!((owed.others, owed.active_stake()), (40, 100));
        assert!(matches!(WitnessSeal::assemble_ed25519(&seal, &owed, &votes), Err(AnchorError::InsufficientStake { signed_stake: 55, active_stake: 100 })));
        assert!(cert.verify(&seal, &owed).is_err());
    }

    /// What the seats sign of a batch is nothing that L1's program or a slash goes by, whatever the numbers; and whoever has other inputs signs something else.
    #[test]
    fn a_batch_s_seal_is_no_anchor_of_l1() {
        let keys: Vec<SigningKey> = (1..=4u8).map(|i| SigningKey::from_bytes(&[i; 32])).collect();
        let members: Vec<_> = keys.iter().map(|k| k.verifying_key().to_bytes()).collect();
        let by = |of: [u64; 4], total: u64| Sealers::new(&members, &Weights { total, of: of.to_vec(), before: vec![] }, None);
        let roster = by([1; 4], 4);
        let (vault, inputs) = ([7; 32], b"what batch 5 takes in");
        let seal = batch_seal(&vault, 5, inputs).unwrap();
        let sign = |s: &AnchorSeal, i: usize| AnchorVote::Ed25519 { seat: i as u16, voter_pk: keys[i].verifying_key().to_bytes(), sig: keys[i].sign(&s.to_bytes()).to_bytes() };
        let votes = |n: usize| (0..n).map(|i| sign(&seal, i)).collect::<Vec<_>>();
        assert!(votes(4).iter().all(|v| roster.is_vote(&seal, v).is_ok()));
        assert!(roster.assemble(&seal, &votes(2)).is_none());
        let wire = roster.assemble(&seal, &votes(3)).unwrap();
        let mut seen = SealVotes::default();
        let equal = Arc::new(by([1; 4], 4));
        for i in [1, 1, 0] {
            assert!(seen.take(&equal, &seal, sign(&seal, i)).unwrap().is_none());
        }
        assert_eq!(seen.signed, 2);
        assert!(seen.contains(1) && !seen.contains(2));
        let heavy = Arc::new(by([3, 2, 1, 1], 7));
        let changed = seen.take(&heavy, &seal, sign(&seal, 0)).unwrap();
        assert_eq!(changed, Some((heavy.assemble(&seal, &votes(2)).unwrap(), vec![3, 2, 0, 0])));
        assert_eq!(seen.signed, 5);
        assert_eq!(seen.take(&equal, &seal, sign(&seal, 2)).unwrap(), Some((wire.clone(), vec![1, 1, 1, 0])));
        roster.check(&wire, &seal).unwrap();
        // Three of four are no quorum where they have two thirds of the stake, or where somebody without a seat has the rest; and two are one where they have more.
        assert!(by([2, 1, 1, 2], 6).check(&wire, &seal).is_err() && by([1; 4], 5).check(&wire, &seal).is_err());
        assert!(by([1; 4], 5).assemble(&seal, &votes(3)).is_none() && by([3, 2, 1, 1], 7).assemble(&seal, &votes(2)).is_some());
        // It stays a quorum's when one of the three is convicted after it.
        let later = Weights { total: 3, of: vec![0, 1, 1, 1], before: vec![(4, vec![1; 4])] };
        Sealers::new(&members, &later, None).check(&wire, &seal).unwrap();
        assert!(Sealers::new(&members, &Weights { before: vec![], ..later }, None).check(&wire, &seal).is_err());
        // Nobody signs for another seat, and none counts twice.
        let theirs = AnchorVote::Ed25519 { seat: 1, voter_pk: members[0], sig: keys[0].sign(&seal.to_bytes()).to_bytes() };
        assert!(roster.is_vote(&seal, &theirs).is_err() && roster.assemble(&seal, &[sign(&seal, 0), sign(&seal, 0), sign(&seal, 1)]).is_none());
        for other in [batch_seal(&vault, 6, inputs), batch_seal(&vault, 5, b"other inputs"), batch_seal(&[8; 32], 5, inputs)] {
            assert!(roster.check(&wire, &other.unwrap()).is_err());
        }
        // An entry of L1's queue with the same number and the same roots.
        let entry = AnchorSeal { vault, ..seal };
        assert!(roster.check(&wire, &entry).is_err());
        let signed = |s: &AnchorSeal| (*s, keys[0].sign(&s.to_bytes()).to_bytes());
        let (a, b) = (signed(&seal), signed(&AnchorSeal { inputs_root: [9; 32], ..entry }));
        assert!(DoubleSealEvidence::extract(keys[0].verifying_key().to_bytes(), (&a.0, &a.1), (&b.0, &b.1)).is_none());
    }

    #[test]
    fn qax_witness_seal_verifies_hundred_plus_pq_seats_with_zero_l1_sigs() {
        let params = Params {
            epoch_slots: 1024,
            height: 4,
            ..qax::tiny()
        };
        let kinds = Kinds { zero_bit: 0 };
        let seat_count = 100usize;
        let dir = tempfile::tempdir().unwrap();

        let mut kps = Vec::with_capacity(seat_count);
        let mut trees = Vec::with_capacity(seat_count);
        let mut seats = Vec::with_capacity(seat_count);
        for i in 0..seat_count {
            let mut sk = vec![0u8; params.n];
            let mut seed = vec![0u8; params.n];
            sk[0..2].copy_from_slice(&(i as u16 + 1).to_le_bytes());
            seed[0..2].copy_from_slice(&(i as u16 + 501).to_le_bytes());
            let kp = qax::KeyPair { params, kinds, sk, seed };
            let (pub_key, tree) = kp.key_and_tree();
            seats.push(AnchorSeat {
                seat: i as u16,
                stake: 10,
                voter_ed25519: [i as u8; 32],
                qax_key: Some(pub_key),
            });
            kps.push(kp);
            trees.push(tree);
        }
        let roster = AnchorRoster { seats, others: 0 };
        let seal = AnchorSeal {
            vault: [9; 32],
            log_seq: 3,
            inputs_root: [4; 32],
            zoda_da_root: [5; 32],
        };
        let leaf = params.leaf_of(seal.log_seq, u64::from(QAX_ANCHOR_KIND));
        // 67 of 100 seats = 670 / 1000 > 2/3 (2000 < 2010).
        let mut votes = Vec::with_capacity(67);
        for i in 0..67 {
            let (mut wal, records) = Wal::open(dir.path().join(format!("qax_{i}.wal"))).unwrap();
            let mut replay = ReplayState::from_records(&records);
            let qk = roster.seats[i].qax_key.as_ref().unwrap();
            let root = &qk[params.n..];
            let path = qax::KeyPair::path_of(&trees[i], leaf);
            let vote = sign_anchor_qax_once(&mut wal, &mut replay, &kps[i], root, &path, i as u16, &seal, QAX_DEFAULT_GRIND_BOUND)
                .unwrap()
                .expect("grind finds target-sum digest");
            votes.push(vote);
        }
        let cert = WitnessSeal::assemble_qax(&seal, &roster, params, kinds, &votes).unwrap();
        cert.verify(&seal, &roster).unwrap();
        let paid = cert.signing_stakes(&roster);
        assert_eq!(paid[..67], [10; 67]);
        assert_eq!(paid[67..], [0; 33]);

        // Unified inputs_chain binds straight into RootPublicFrame alongside roster_or_qax_root.
        let mut chain = UnifiedInputsChain::genesis();
        chain.append_anchor(&seal.inputs_root, &seal.zoda_da_root);
        let frame = chain.into_root_public_frame(&[1; 32], &[2; 32], &[3; 32], 500, 1, &roster.roster_or_qax_root());
        assert_eq!(words4_to_bytes32(&frame.inputs_chain), chain.chain);
        assert_eq!(words4_to_bytes32(&frame.roster_or_qax_root), roster.roster_or_qax_root());
    }

    /// Build a deterministic `N`-seat unequal-stake `QAx` roster and per-seat signers.
    fn unequal_qax_fixture(stakes: &[u64]) -> (Params, Kinds, AnchorRoster, Vec<SeatQAxSigner>) {
        let params = Params { epoch_slots: 1024, height: 4, ..qax::tiny() };
        let kinds = Kinds { zero_bit: 0 };
        let mut signers = Vec::with_capacity(stakes.len());
        let mut entries = Vec::with_capacity(stakes.len());
        for (i, &stake) in stakes.iter().enumerate() {
            let mut master = [0u8; 32];
            master[..4].copy_from_slice(&(i as u32 + 1).to_le_bytes());
            master[4..8].copy_from_slice(&(stakes.len() as u32).to_le_bytes());
            let signer = SeatQAxSigner::from_seed(params, kinds, i as u32, &master);
            let mut ed_pk = [0u8; 32];
            ed_pk[..2].copy_from_slice(&(i as u16 + 1).to_le_bytes());
            entries.push((ed_pk, stake, signer.pubkey.clone()));
            signers.push(signer);
        }
        let roster = AnchorRoster::from_qax_stakes(entries);
        (params, kinds, roster, signers)
    }

    /// Verify Option 1 automatic `N > 27` switch to `WitnessSeal::QAx` + `SealWire::QAx`,
    /// strict `> 2/3` raw-stake threshold (rejecting `< 2/3` and exact `2/3`), zero L1 `ANCHOR (41)`
    /// signers, `RootPublicFrame.roster_or_qax_root` binding, and `DoubleQAxSeal` extraction across
    /// 64 unequal-stake seats (matching `PanZk.Zkvm.QAxAnchorQuorum.table64`).
    #[test]
    fn qax_auto_switch_and_double_qax_seal_64_unequal_stake_seats() {
        // Boundary: 27 seats stays Ed25519; 28+ seats switches automatically to QAx.
        let roster27 = AnchorRoster::from_ed25519_stakes((0..27u8).map(|i| ([i + 1; 32], 10)));
        assert!(!roster27.uses_qax());
        let roster28 = AnchorRoster::from_ed25519_stakes((0..28u8).map(|i| ([i + 1; 32], 10)));
        assert!(roster28.uses_qax());

        // 64 unequal-stake seats totaling exactly 3,000 (mirrors Lean `QAxAnchorQuorum.stake64`):
        // 0..16 -> 100 (1600), 16..32 -> 50 (800), 32..48 -> 25 (400), 48..63 -> 12 (180), 63 -> 20.
        let stakes: Vec<u64> = (0..64usize)
            .map(|i| if i < 16 { 100 } else if i < 32 { 50 } else if i < 48 { 25 } else if i < 63 { 12 } else { 20 })
            .collect();
        assert_eq!(stakes.iter().sum::<u64>(), 3000);
        let (params, kinds, roster, signers) = unequal_qax_fixture(&stakes);
        assert!(roster.uses_qax());

        let seal_a = AnchorSeal {
            vault: [0x64; 32],
            log_seq: 7,
            inputs_root: [0x11; 32],
            zoda_da_root: [0x22; 32],
        };
        let seal_b = AnchorSeal {
            zoda_da_root: [0x33; 32],
            ..seal_a
        };

        let dir = tempfile::tempdir().unwrap();
        let mut wals: Vec<(Wal, ReplayState)> = (0..26)
            .map(|i| {
                let (w, recs) = Wal::open(dir.path().join(format!("s64_{i}.wal"))).unwrap();
                (w, ReplayState::from_records(&recs))
            })
            .collect();
        let mut votes = Vec::with_capacity(25);
        for i in 0..25usize {
            let (wal, replay) = &mut wals[i];
            let vote = signers[i].sign_once(wal, replay, i as u16, &seal_a).unwrap();
            votes.push(vote);
        }

        // Honest SignsOnce WAL: idempotent replay succeeds, conflicting seal at same log_seq is refused.
        let (wal, replay) = &mut wals[0];
        let replay_v0 = signers[0].sign_once(wal, replay, 0, &seal_a).unwrap();
        assert_eq!(replay_v0, votes[0]);
        assert!(signers[0].sign_once(wal, replay, 0, &seal_b).unwrap_err().contains("SignsOnce"));

        // Sub-2/3 (seats 0..23 -> 1,950 / 3,000) and exact 2/3 (seats 0..24 -> 2,000 / 3,000) MUST FAIL.
        assert!(WitnessSeal::assemble_auto(&seal_a, &roster, Some((params, kinds)), &votes[..23]).is_err());
        assert!(matches!(
            WitnessSeal::assemble_auto(&seal_a, &roster, Some((params, kinds)), &votes[..24]),
            Err(AnchorError::InsufficientStake { signed_stake: 2000, active_stake: 3000 })
        ));

        // Strictly > 2/3 (seats 0..25 -> 2,050 / 3,000): automatically switches to WitnessSeal::QAx.
        let cert = WitnessSeal::assemble_auto(&seal_a, &roster, Some((params, kinds)), &votes[..25]).unwrap();
        assert!(cert.is_qax());
        assert!(cert.l1_anchor_signers().is_none(), "N > 27 QAx seals must never send L1 ANCHOR (41)");
        assert_eq!((cert.signed_stake(), cert.active_stake()), (2050, 3000));
        cert.verify(&seal_a, &roster).unwrap();

        // SealWire::QAx JSON roundtrip + Option 1 check + tamper rejections.
        let wire = SealWire::of(&cert).expect("SealWire::QAx");
        assert!(wire.is_qax());
        assert!(wire.l1_anchor_signers().unwrap().is_none());
        let json = serde_json::to_string(&wire).unwrap();
        let decoded: SealWire = serde_json::from_str(&json).unwrap();
        assert_eq!(decoded, wire);
        decoded.check(&seal_a, &roster).unwrap();
        assert!(decoded.check(&seal_b, &roster).is_err());

        // Ed25519 wire seal is rejected on N = 64 > 27 roster.
        let bogus_ed = SealWire::Ed25519 { signers: vec![] };
        assert!(bogus_ed.check(&seal_a, &roster).unwrap_err().contains("QAx"));

        // Tampered roster_or_qax_root_hex is rejected.
        let mut bad_root = wire.clone();
        if let SealWire::QAx { roster_or_qax_root_hex, .. } = &mut bad_root {
            *roster_or_qax_root_hex = hex::encode([0xffu8; 32]);
        }
        assert!(bad_root.check(&seal_a, &roster).is_err());

        // Dishonest seat 25 bypasses WAL and signs both seal_a and seal_b -> DoubleQAxSeal extracted.
        let leaf = params.leaf_of(seal_a.log_seq, u64::from(QAX_ANCHOR_KIND));
        let root25 = &signers[25].pubkey[params.n..];
        let path25 = qax::KeyPair::path_of(&signers[25].tree, leaf);
        let sig_a = signers[25]
            .keypair
            .sign_with_path(root25, &path25, QAX_ANCHOR_KIND, seal_a.log_seq, &qax_anchor_payload(&seal_a), QAX_DEFAULT_GRIND_BOUND)
            .unwrap();
        let sig_b = signers[25]
            .keypair
            .sign_with_path(root25, &path25, QAX_ANCHOR_KIND, seal_b.log_seq, &qax_anchor_payload(&seal_b), QAX_DEFAULT_GRIND_BOUND)
            .unwrap();
        assert!(DoubleQAxSeal::extract(25, &roster, params, kinds, (&seal_a, &sig_a), (&seal_a, &sig_a)).is_none());
        let ev = DoubleQAxSeal::extract(25, &roster, params, kinds, (&seal_a, &sig_a), (&seal_b, &sig_b)).unwrap();
        assert_eq!(ev.seat, 25);
        assert!(ev.verify(&roster, params, kinds));

        let mut tracker = SeenQAxAnchorSeals::default();
        assert!(tracker.see(seal_a.log_seq, &roster, params, kinds, 25, seal_a, sig_a.clone()).is_none());
        assert!(tracker.see(seal_a.log_seq, &roster, params, kinds, 25, seal_a, sig_a).is_none());
        let caught = tracker.see(seal_b.log_seq, &roster, params, kinds, 25, seal_b, sig_b).unwrap();
        assert_eq!(caught, ev);
    }

    /// Verify Option 1 automatic `N > 27` switch, `> 2/3` vs `< 2/3` raw-stake threshold,
    /// `SealWire::QAx` roundtrip + `RootPublicFrame.roster_or_qax_root` binding, and `DoubleQAxSeal`
    /// extraction on a 256-seat unequal-stake roster.
    #[test]
    fn qax_auto_switch_and_double_qax_seal_256_unequal_stake_seats() {
        // 256 unequal-stake seats:
        // 0..32 -> 250 (8000), 32..96 -> 100 (6400), 96..176 -> 40 (3200), 176..256 -> 5 (400) => total = 18,000 (2/3 = 12,000).
        let stakes: Vec<u64> = (0..256usize)
            .map(|i| if i < 32 { 250 } else if i < 96 { 100 } else if i < 176 { 40 } else { 5 })
            .collect();
        assert_eq!(stakes.iter().sum::<u64>(), 18_000);
        let (params, kinds, roster, signers) = unequal_qax_fixture(&stakes);
        assert!(roster.uses_qax());

        let seal_a = AnchorSeal {
            vault: [0xaa; 32],
            // The fixture's keys have a tree of 16 leaves, two for each number.
            log_seq: 5,
            inputs_root: [0x51; 32],
            zoda_da_root: [0x52; 32],
        };
        let seal_b = AnchorSeal {
            inputs_root: [0x53; 32],
            ..seal_a
        };

        // Seats 0..72 hold 32*250 + 40*100 = 8,000 + 4,000 = 12,000 (exact 2/3 -> rejected);
        // seats 0..73 hold 12,100 > 12,000 (strictly > 2/3 -> accepted across 73 seats > 27!).
        let dir = tempfile::tempdir().unwrap();
        let mut votes = Vec::with_capacity(73);
        for i in 0..73usize {
            let (mut wal, recs) = Wal::open(dir.path().join(format!("s256_{i}.wal"))).unwrap();
            let mut replay = ReplayState::from_records(&recs);
            votes.push(signers[i].sign_once(&mut wal, &mut replay, i as u16, &seal_a).unwrap());
        }

        // Sub-2/3 (71 seats = 11,900) and exact 2/3 (72 seats = 12,000) rejected.
        assert!(WitnessSeal::assemble_auto(&seal_a, &roster, Some((params, kinds)), &votes[..71]).is_err());
        assert!(matches!(
            WitnessSeal::assemble_auto(&seal_a, &roster, Some((params, kinds)), &votes[..72]),
            Err(AnchorError::InsufficientStake { signed_stake: 12_000, active_stake: 18_000 })
        ));

        // 73 unequal-stake seats (12,100 / 18,000 > 2/3) accepted via automatic WitnessSeal::QAx.
        let cert = WitnessSeal::assemble_auto(&seal_a, &roster, Some((params, kinds)), &votes[..73]).unwrap();
        assert!(cert.is_qax());
        assert!(cert.l1_anchor_signers().is_none());
        assert_eq!((cert.signed_stake(), cert.active_stake()), (12_100, 18_000));
        cert.verify(&seal_a, &roster).unwrap();

        let wire = SealWire::of(&cert).unwrap();
        let decoded: SealWire = serde_json::from_str(&serde_json::to_string(&wire).unwrap()).unwrap();
        decoded.check(&seal_a, &roster).unwrap();

        // Bind into RootPublicFrame.roster_or_qax_root.
        let mut chain = UnifiedInputsChain::genesis();
        chain.append_anchor(&seal_a.inputs_root, &seal_a.zoda_da_root);
        let frame = chain.into_root_public_frame(&[1; 32], &[2; 32], &[3; 32], 0, 0, &roster.roster_or_qax_root());
        assert_eq!(words4_to_bytes32(&frame.roster_or_qax_root), roster.roster_or_qax_root());

        // Dishonest seat 200 double-seals at that number -> DoubleQAxSeal extracted & verified.
        let leaf = params.leaf_of(seal_a.log_seq, u64::from(QAX_ANCHOR_KIND));
        let root200 = &signers[200].pubkey[params.n..];
        let path200 = qax::KeyPair::path_of(&signers[200].tree, leaf);
        let sig_a = signers[200]
            .keypair
            .sign_with_path(root200, &path200, QAX_ANCHOR_KIND, seal_a.log_seq, &qax_anchor_payload(&seal_a), QAX_DEFAULT_GRIND_BOUND)
            .unwrap();
        let sig_b = signers[200]
            .keypair
            .sign_with_path(root200, &path200, QAX_ANCHOR_KIND, seal_b.log_seq, &qax_anchor_payload(&seal_b), QAX_DEFAULT_GRIND_BOUND)
            .unwrap();
        let ev = DoubleQAxSeal::extract(200, &roster, params, kinds, (&seal_a, &sig_a), (&seal_b, &sig_b)).unwrap();
        assert_eq!(ev.seat, 200);
        assert!(ev.verify(&roster, params, kinds));
    }

    #[test]
    fn streaming_roster_root_matches_buffered_qax_and_ed25519() {
        let ed = AnchorRoster::from_ed25519_stakes((0..128u16).map(|i| ([i as u8; 32], 1_000 + u64::from(i))));
        let mut buf = Vec::with_capacity(24 + ed.seats.len() * 42);
        buf.extend_from_slice(b"SSQROST1");
        buf.extend_from_slice(&(ed.seats.len() as u64).to_le_bytes());
        for s in &ed.seats {
            buf.extend_from_slice(&s.seat.to_le_bytes());
            buf.extend_from_slice(&s.stake.to_le_bytes());
            buf.extend_from_slice(&s.voter_ed25519);
        }
        assert_eq!(ed.roster_or_qax_root(), HostKeccak256.keccak256(&buf));

        let qax = AnchorRoster::from_qax_stakes((0..32u16).map(|i| ([i as u8; 32], 500 + u64::from(i), vec![i as u8; 64])));
        assert_eq!(qax.roster_or_qax_root(), qax.qax_roster().unwrap().commitment());
    }
}
