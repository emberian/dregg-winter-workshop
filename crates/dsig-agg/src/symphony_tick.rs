//! Tick aggregation of post-quantum signature envelopes, hiding Libra-masked wired ticks, and
//! discharge of the PIOP's Keccak obligations through binary-tower `Keccak-GKR` and the
//! ring-switch seam.
//!
//! # Wired ticks ([`prove_wired_tick`] / [`verify_wired_tick`])
//!
//! A tick is a list of members across `XMSS` ([`crate::xmss`]), `leanSPHINCS` ([`crate::sphincs`]),
//! and `QUASI` committee attestations ([`crate::quasi`]). Every verification in the tick is laid
//! out as a [`crate::wiring::Call`] graph from the statement and per-member public hints
//! ([`TickHint`]), proving:
//!
//! * **XMSS:** WOTS+C chain continuity, `T_v` leaf compression, Merkle path folding, and root
//!   equality against each stated `XmssPublicKey`.
//! * **`leanSPHINCS`:** `H_msg` randomizer/message binding, all 24 FORS trees and root
//!   compression, all 3 hypertree WOTS+C layers and Merkle paths, ending at each stated `PublicKey`.
//! * **`QUASI` committee mode:** `2f + 1` distinct ascending registered parties' QUASI-OTS chain
//!   completions on their assigned Reed-Solomon codeword symbols `a_i(M)`, each ending at the
//!   party's registered verification key.
//!
//! Unwired Keccak-only ticks (which accept arbitrary unrelated `(s, Keccak-f(s))` pairs including
//! dummy `Keccak-f(0)`) are quarantined to internal regression tests only and are not exposed on
//! the public API.
//!
//! # Hiding Libra-masked wired ticks ([`prove_zk_wired_tick`] / [`verify_zk_wired_tick`])
//!
//! Replaces plain `Keccak-GKR`, plain wiring sumcheck, and deterministic `BinPcs` with:
//!
//! 1. Hiding Libra-masked `Keccak-GKR` ([`dsig_keccak_gkr::zk`]) over a hiding `ZkBitPcs`
//!    commitment to `Input || Output || random_blinding_half` and one shared hiding `MaskBank`
//!    `ZkPcs` commitment;
//! 2. A Libra-masked characteristic-2 wiring sumcheck ([`ZkWiringProof`]) with vanishing final-round
//!    LDE mask `R_wire(u_0)` sharing the exact same `ZkBitPcs` and `MaskBank` openings.
//!
//! # PIOP Keccak discharge ([`SeamOracle`], [`prove_keccak_discharge`], [`verify_keccak_discharge`])
//!
//! Discharges `dsig_piop::verify`'s [`KeccakObligation`]s through `Keccak-GKR` and ring-switch
//! HVZK openings against single-column `Fp61` WHIR commitments.

use dsig_binfield::poly::{eq_table, fold, mle_eval_bits};
use dsig_binfield::zk_masks::{MaskBank, MaskLayout, sumcheck_queries};
use dsig_binfield::zk_sumcheck::{self, Char2Mask, MaskQueries, RoundOracle, ZkSumcheckProof};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTarget, BinTranscript, GF2_64};
use dsig_field::Field;
use dsig_field::ext5::EXT_BYTES;
use dsig_field::keccak::{Digest, RATE, State, hash_leaf};
use dsig_field::rng::XofRng;
use dsig_field::{Fp, par};
use dsig_keccak_gkr::zk::{
    ZkBatchCommitProof, ZkExtraClaim, prove_zk_committed_with, verify_zk_committed_with,
};
use dsig_keccak_gkr::{
    BatchCommitProof, Boundary, BoundaryClaim, GkrError, GkrProof, ROW_VARS, Variant, prove_committed_with,
    verify_committed_with,
};
use dsig_piop::ir::{ColumnKind, KeccakVariant};
use dsig_piop::{Claims, IdealOracle, KeccakObligation, Oracle, PiopDescriptor};
use dsig_ring_switch::{
    RingSwitchClaim, RingSwitchParams, RingSwitchProof, WitnessCommitment, WitnessState, commit_bits, prove_ring_switch,
    verify_keccak_hvzk_via_ring_switch,
};
use dsig_whir::Commitment as WhirCommitment;

use crate::quasi::{self, QuasiAttestation, QuasiCommittee, QuasiError};
use crate::sphincs::{self, Message, PublicKey, Signature, VERIFY_PERMUTATIONS};
use crate::wiring::xmss_calls::{self, XmssHint};
use crate::wiring::{self, Call, DIGEST_BYTES, Seg, WiringError, WiringProof, total_permutations};
use crate::xmss::{self, XMSS_VERIFY_PERMUTATIONS, XmssPublicKey, XmssSignature};

// ------------------------------------------------------------------------------------------------
// Statement, members, hints, and leanSPHINCS call layout
// ------------------------------------------------------------------------------------------------

const TICK_PROTOCOL: &[u8] = b"dsig-agg/symphony-tick/v1";
const WIRED_PROTOCOL: &[u8] = b"dsig-agg/symphony-wired-tick/v2";
const ZK_WIRED_PROTOCOL: &[u8] = b"dsig-agg/symphony-zk-wired-tick/v1";

/// One envelope folded into a tick: the public half of a batch of verifications or a QUASI
/// committee attestation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TickMember {
    Sphincs(Vec<(PublicKey, Message)>),
    Xmss(Vec<(XmssPublicKey, Message)>),
    Quasi {
        committee: QuasiCommittee,
        statement: quasi::Statement,
    },
}

/// The witness of a [`TickMember`], in the same order as its entries.
#[derive(Clone, Copy, Debug)]
pub enum TickWitness<'a> {
    Sphincs(&'a [Signature]),
    Xmss(&'a [XmssSignature]),
    Quasi(&'a QuasiAttestation),
}

impl TickMember {
    pub fn len(&self) -> usize {
        match self {
            TickMember::Sphincs(e) => e.len(),
            TickMember::Xmss(e) => e.len(),
            TickMember::Quasi { committee, .. } => committee.params.quorum(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Upper-bound `Keccak-f[1600]` permutations of this member (exact for `Sphincs` and `Xmss`;
    /// worst-case across signers for `Quasi`, whose exact count is determined by the signer set).
    pub fn permutations(&self) -> usize {
        match self {
            TickMember::Sphincs(e) => e.len() * VERIFY_PERMUTATIONS,
            TickMember::Xmss(e) => e.len() * XMSS_VERIFY_PERMUTATIONS,
            TickMember::Quasi { committee, .. } => {
                committee.params.quorum() * quasi::max_share_permutations(committee.params.d)
            }
        }
    }

    fn encode(&self, out: &mut Vec<u8>) {
        match self {
            TickMember::Sphincs(e) => {
                out.push(1u8);
                out.extend_from_slice(&(e.len() as u64).to_le_bytes());
                e.iter().for_each(|(pk, m)| {
                    out.extend_from_slice(&pk.to_bytes());
                    out.extend_from_slice(m);
                });
            }
            TickMember::Xmss(e) => {
                out.push(2u8);
                out.extend_from_slice(&(e.len() as u64).to_le_bytes());
                e.iter().for_each(|(pk, m)| {
                    out.extend_from_slice(&pk.to_bytes());
                    out.extend_from_slice(m);
                });
            }
            TickMember::Quasi { committee, statement } => {
                out.push(3u8);
                out.extend_from_slice(&committee.digest());
                out.extend_from_slice(statement);
            }
        }
    }
}

/// The public statement of a tick.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TickStatement {
    pub anchor: Digest,
    pub members: Vec<TickMember>,
}

impl TickStatement {
    /// Total permutations (exact for `Sphincs`/`Xmss` ticks; upper bound when `Quasi` is present).
    pub fn permutations(&self) -> usize {
        self.members.iter().map(TickMember::permutations).sum()
    }

    /// Power-of-two GKR instance count (`>= 4`) for fixed-permutation (`Sphincs`/`Xmss`) ticks.
    pub fn padded_permutations(&self) -> usize {
        self.permutations().next_power_of_two().max(4)
    }

    /// `TurboSHAKE256` digest of the anchor and every member's public keys, committees, and messages.
    pub fn digest(&self) -> Digest {
        let mut bytes = Vec::with_capacity(64 + self.members.iter().map(|m| 9 + 72 * m.len()).sum::<usize>());
        bytes.extend_from_slice(TICK_PROTOCOL);
        bytes.extend_from_slice(&self.anchor);
        bytes.extend_from_slice(&(self.members.len() as u64).to_le_bytes());
        self.members.iter().for_each(|m| m.encode(&mut bytes));
        hash_leaf(&bytes)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TickError {
    Empty,
    /// A member and its witness disagree in kind or length.
    WitnessShape(usize),
    /// Verification `entry` of member `member` fails.
    InvalidSignature { member: usize, entry: usize },
    Pcs,
    Rejected,
    /// A member kind without a wiring layout.
    Unwired { member: usize },
    /// The hints do not match the statement's entries in number, kind, or validity.
    Hint { entry: usize },
    Wiring(WiringError),
    Quasi(QuasiError),
}

impl From<GkrError> for TickError {
    fn from(_: GkrError) -> Self {
        TickError::Rejected
    }
}

impl From<dsig_binfield::BinPcsError> for TickError {
    fn from(_: dsig_binfield::BinPcsError) -> Self {
        TickError::Pcs
    }
}

impl From<WiringError> for TickError {
    fn from(e: WiringError) -> Self {
        TickError::Wiring(e)
    }
}

impl From<QuasiError> for TickError {
    fn from(e: QuasiError) -> Self {
        TickError::Quasi(e)
    }
}

/// Committed-cell accounting of a tick.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TickCells {
    pub active_permutations: usize,
    pub padded_permutations: usize,
    /// Bits committed by the tick: `Input || Output`, 2048 bit-slots per state (1600 used).
    pub committed_bits: u64,
    /// Bits a per-round trace (all 25 states of each of the 24 rounds, 1600 bits each) of the
    /// active permutations would commit.
    pub per_round_trace_bits: u64,
}

impl TickCells {
    pub fn of(stmt: &TickStatement) -> Self {
        Self::for_active(stmt.permutations())
    }

    pub fn for_active(active: usize) -> Self {
        let padded = active.next_power_of_two().max(4);
        Self {
            active_permutations: active,
            padded_permutations: padded,
            committed_bits: 2 * 2048 * padded as u64,
            per_round_trace_bits: 25 * 1600 * active as u64,
        }
    }
}

/// `leanSPHINCS` verification as wired [`Call`]s, in the exact order [`sphincs::verify_traced`]
/// performs its 515 `Keccak-f[1600]` permutations.
pub mod sphincs_calls {
    use super::*;
    use crate::sphincs::fors::{fors_adrs, node_adrs};
    use crate::sphincs::hash::{
        Adrs, FORS_ROOTS, TREE, WOTS_ENC, WOTS_HASH, WOTS_PK, h_msg, hasher, path_fold, truncate,
    };
    use crate::sphincs::scheme::digest_fields;
    use crate::sphincs::wots::{OtsKey, codeword, recover_leaf};
    use crate::sphincs::{CHAIN_LEN, DIGEST_CALLS, FORS_HEIGHT, FORS_TREES, LAYER_HEIGHTS, LAYERS, N, V};

    /// Public hint laying out one `leanSPHINCS` verification: the message randomizer `R` and the
    /// three hypertree layers' WOTS+C encoding digests.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct SphincsHint {
        pub randomizer: sphincs::Digest,
        pub encodings: [sphincs::Digest; LAYERS],
    }

    impl SphincsHint {
        pub const BYTES: usize = N + LAYERS * N;

        /// Derive the hint of a `leanSPHINCS` signature accepted by [`sphincs::verify`] (`None` otherwise).
        pub fn of(pk: &PublicKey, m: &Message, sig: &Signature) -> Option<Self> {
            let pk_seed = &pk.pk_seed;
            let (idx, leaves) = digest_fields(&h_msg(&sig.randomizer, pk_seed, &pk.root, m, &mut ()));
            let mut signed = crate::sphincs::fors::recover(pk_seed, idx, &leaves, &sig.fors, &mut ());
            let mut encodings = [[0u8; N]; LAYERS];
            for layer in 0..LAYERS {
                let key = OtsKey::of_index(layer, idx);
                let mut h = hasher(pk_seed, &key.adrs(WOTS_ENC), &mut ());
                h.update(&signed, &mut ()).update(&sig.counters[layer].to_be_bytes(), &mut ());
                let enc = truncate(h.finalize(&mut ()));
                codeword(&enc)?;
                encodings[layer] = enc;
                let leaf = recover_leaf(pk_seed, &key, &signed, sig.counters[layer], &sig.wots[layer], &mut ())?;
                signed = path_fold(leaf, key.leaf as usize, sig.path(layer), |z, j, pair| {
                    let adrs = key.tree_adrs().with_type(TREE).with_tree_height(z as u32).with_tree_index(j as u32);
                    crate::sphincs::hash::th_digests(pk_seed, &adrs, pair, &mut ())
                });
            }
            (signed == pk.root).then_some(Self { randomizer: sig.randomizer, encodings })
        }

        pub fn to_bytes(&self) -> [u8; Self::BYTES] {
            let mut out = [0u8; Self::BYTES];
            out[..N].copy_from_slice(&self.randomizer);
            for (layer, enc) in self.encodings.iter().enumerate() {
                out[N + layer * N..N + (layer + 1) * N].copy_from_slice(enc);
            }
            out
        }

        pub fn from_bytes(b: &[u8; Self::BYTES]) -> Self {
            Self {
                randomizer: b[..N].try_into().unwrap(),
                encodings: core::array::from_fn(|layer| b[N + layer * N..N + (layer + 1) * N].try_into().unwrap()),
            }
        }
    }

    fn prefix(pk_seed: &sphincs::Digest, adrs: &Adrs) -> Seg {
        let mut b = pk_seed.to_vec();
        b.extend_from_slice(adrs.as_bytes());
        Seg::Const(b)
    }

    /// Append the calls of one `leanSPHINCS` verification of `(pk, m)` laid out by `hint`
    /// (515 permutations). Returns `None` if any hinted layer encoding is not a valid WOTS+C
    /// codeword, leaving `calls` unchanged.
    pub fn append(calls: &mut Vec<Call>, pk: &PublicKey, m: &Message, hint: &SphincsHint) -> Option<()> {
        let start = calls.len();
        let pk_seed = &pk.pk_seed;
        let full = h_msg(&hint.randomizer, pk_seed, &pk.root, m, &mut ());
        let (idx, leaves) = digest_fields(&full);
        let codewords: Option<[[u8; V]; LAYERS]> = (0..LAYERS)
            .map(|l| codeword(&hint.encodings[l]))
            .collect::<Option<Vec<_>>>()
            .map(|v| v.try_into().unwrap());
        let Some(codewords) = codewords else {
            calls.truncate(start);
            return None;
        };

        // 1. `H_msg` counter-mode calls (2 permutations).
        for i in 0..DIGEST_CALLS {
            let mut msg = Vec::with_capacity(3 * N + m.len() + 4);
            msg.extend_from_slice(&hint.randomizer);
            msg.extend_from_slice(pk_seed);
            msg.extend_from_slice(&pk.root);
            msg.extend_from_slice(m);
            msg.extend_from_slice(&(i as u32).to_be_bytes());
            let exp: sphincs::Digest = full[32 * i..32 * i + N].try_into().unwrap();
            calls.push(Call { data: vec![Seg::Const(msg)], expect: Some(exp) });
        }

        // 2. FORS openings (`FORS_TREES` trees of height `FORS_HEIGHT`, then `T_k`).
        let mut fors_roots = Vec::with_capacity(FORS_TREES);
        for (c, &s) in leaves.iter().enumerate() {
            calls.push(Call { data: vec![prefix(pk_seed, &node_adrs(idx, c, 0, s)), Seg::Free(N)], expect: None });
            let mut cur = calls.len() - 1;
            for z in 0..FORS_HEIGHT {
                let children = if (s >> z) & 1 == 0 { [Seg::Digest(cur), Seg::Free(N)] } else { [Seg::Free(N), Seg::Digest(cur)] };
                let mut data = vec![prefix(pk_seed, &node_adrs(idx, c, z + 1, s >> (z + 1)))];
                data.extend(children);
                calls.push(Call { data, expect: None });
                cur = calls.len() - 1;
            }
            fors_roots.push(cur);
        }
        let mut fk = vec![prefix(pk_seed, &fors_adrs(idx, FORS_ROOTS))];
        fk.extend(fors_roots.into_iter().map(Seg::Digest));
        calls.push(Call { data: fk, expect: None });
        let mut signed_call = calls.len() - 1;

        // 3. Hypertree (`LAYERS` layers of WOTS+C + Merkle path, top root == `pk.root`).
        for (layer, x) in codewords.iter().enumerate() {
            let key = OtsKey::of_index(layer, idx);
            calls.push(Call {
                data: vec![prefix(pk_seed, &key.adrs(WOTS_ENC)), Seg::Digest(signed_call), Seg::Free(4)],
                expect: Some(hint.encodings[layer]),
            });
            let mut ends = Vec::with_capacity(V);
            for (i, &xi) in x.iter().enumerate() {
                let adrs = key.adrs(WOTS_HASH).with_chain(i as u32);
                let mut prev: Option<usize> = None;
                for from in xi as usize..CHAIN_LEN - 1 {
                    let cur = prev.map_or(Seg::Free(N), Seg::Digest);
                    calls.push(Call { data: vec![prefix(pk_seed, &adrs.with_hash(from as u32)), cur], expect: None });
                    prev = Some(calls.len() - 1);
                }
                ends.push(prev);
            }
            let mut leaf_data = vec![prefix(pk_seed, &key.adrs(WOTS_PK))];
            leaf_data.extend(ends.iter().map(|e| e.map_or(Seg::Free(N), Seg::Digest)));
            calls.push(Call { data: leaf_data, expect: None });
            let mut cur = calls.len() - 1;
            let e = key.leaf as usize;
            let height = LAYER_HEIGHTS[layer];
            for z in 0..height {
                let adrs = key
                    .tree_adrs()
                    .with_type(TREE)
                    .with_tree_height(z as u32 + 1)
                    .with_tree_index((e >> (z + 1)) as u32);
                let children = if (e >> z) & 1 == 0 { [Seg::Digest(cur), Seg::Free(N)] } else { [Seg::Free(N), Seg::Digest(cur)] };
                let mut data = vec![prefix(pk_seed, &adrs)];
                data.extend(children);
                let expect = (layer + 1 == LAYERS && z + 1 == height).then_some(pk.root);
                calls.push(Call { data, expect });
                cur = calls.len() - 1;
            }
            signed_call = cur;
        }
        debug_assert_eq!(total_permutations(&calls[start..]), VERIFY_PERMUTATIONS);
        Some(())
    }
}

pub use sphincs_calls::SphincsHint;

/// Public hint of one wired tick entry or committee member, in statement order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TickHint {
    Xmss(XmssHint),
    Sphincs(SphincsHint),
    Quasi(Vec<u32>),
}

impl TickHint {
    pub fn byte_len(&self) -> usize {
        match self {
            TickHint::Xmss(_) => 1 + XmssHint::BYTES,
            TickHint::Sphincs(_) => 1 + SphincsHint::BYTES,
            TickHint::Quasi(signers) => 5 + 4 * signers.len(),
        }
    }

    fn encode(&self, out: &mut Vec<u8>) {
        match self {
            TickHint::Xmss(h) => {
                out.push(1);
                out.extend_from_slice(&h.to_bytes());
            }
            TickHint::Sphincs(h) => {
                out.push(2);
                out.extend_from_slice(&h.to_bytes());
            }
            TickHint::Quasi(signers) => {
                out.push(3);
                out.extend_from_slice(&(signers.len() as u32).to_le_bytes());
                for &p in signers {
                    out.extend_from_slice(&p.to_le_bytes());
                }
            }
        }
    }
}

fn trace_member(index: usize, member: &TickMember, witness: TickWitness) -> Result<Vec<State>, TickError> {
    match (member, witness) {
        (TickMember::Sphincs(e), TickWitness::Sphincs(s)) if e.len() == s.len() => {
            let per_entry: Vec<Result<Vec<State>, usize>> = par::map_range(e.len(), 4, |i| {
                let mut tr = Vec::with_capacity(VERIFY_PERMUTATIONS);
                if sphincs::verify_traced(&e[i].0, &e[i].1, &s[i], &mut tr) { Ok(tr) } else { Err(i) }
            });
            let mut out = Vec::with_capacity(e.len() * VERIFY_PERMUTATIONS);
            for r in per_entry {
                out.extend(r.map_err(|entry| TickError::InvalidSignature { member: index, entry })?);
            }
            Ok(out)
        }
        (TickMember::Xmss(e), TickWitness::Xmss(s)) if e.len() == s.len() => {
            let per_entry: Vec<Result<Vec<State>, usize>> = par::map_range(e.len(), 16, |i| {
                let mut tr = Vec::with_capacity(XMSS_VERIFY_PERMUTATIONS);
                if xmss::verify_traced(&e[i].0, &e[i].1, &s[i], &mut tr) { Ok(tr) } else { Err(i) }
            });
            let mut out = Vec::with_capacity(e.len() * XMSS_VERIFY_PERMUTATIONS);
            for r in per_entry {
                out.extend(r.map_err(|entry| TickError::InvalidSignature { member: index, entry })?);
            }
            Ok(out)
        }
        (TickMember::Quasi { committee, statement }, TickWitness::Quasi(att)) => {
            quasi::check_signers(committee, &att.signers())?;
            let mut out = Vec::new();
            for (entry, share) in att.shares.iter().enumerate() {
                quasi::verify_share_traced(committee, statement, share, &mut out)
                    .map_err(|_| TickError::InvalidSignature { member: index, entry })?;
            }
            Ok(out)
        }
        _ => Err(TickError::WitnessShape(index)),
    }
}

/// Trace every member's verifications (checking them) into one padded power-of-two instance list
/// (`>= 4`), matching the exact active permutation count of all `XMSS`, `leanSPHINCS`, and `QUASI`
/// members.
pub fn trace_tick(stmt: &TickStatement, witnesses: &[TickWitness]) -> Result<Vec<State>, TickError> {
    if stmt.members.is_empty() || stmt.members.iter().all(TickMember::is_empty) {
        return Err(TickError::Empty);
    }
    if stmt.members.len() != witnesses.len() {
        return Err(TickError::WitnessShape(stmt.members.len().min(witnesses.len())));
    }
    let mut states = Vec::new();
    for (i, (m, w)) in stmt.members.iter().zip(witnesses).enumerate() {
        states.extend(trace_member(i, m, *w)?);
    }
    let padded = states.len().next_power_of_two().max(4);
    states.resize(padded, [0u64; 25]);
    Ok(states)
}

fn derive_hints(stmt: &TickStatement, witnesses: &[TickWitness]) -> Result<Vec<TickHint>, TickError> {
    if stmt.members.len() != witnesses.len() {
        return Err(TickError::WitnessShape(stmt.members.len().min(witnesses.len())));
    }
    let mut hints = Vec::new();
    for (i, (m, w)) in stmt.members.iter().zip(witnesses).enumerate() {
        match (m, w) {
            (TickMember::Xmss(e), TickWitness::Xmss(sigs)) if e.len() == sigs.len() => {
                for ((pk, msg), sig) in e.iter().zip(sigs.iter()) {
                    hints.push(TickHint::Xmss(XmssHint::of(pk, msg, sig).ok_or(TickError::Hint { entry: hints.len() })?));
                }
            }
            (TickMember::Sphincs(e), TickWitness::Sphincs(sigs)) if e.len() == sigs.len() => {
                for ((pk, msg), sig) in e.iter().zip(sigs.iter()) {
                    hints.push(TickHint::Sphincs(SphincsHint::of(pk, msg, sig).ok_or(TickError::Hint { entry: hints.len() })?));
                }
            }
            (TickMember::Quasi { committee, .. }, TickWitness::Quasi(att)) => {
                let signers = att.signers();
                quasi::check_signers(committee, &signers)?;
                hints.push(TickHint::Quasi(signers));
            }
            _ => return Err(TickError::WitnessShape(i)),
        }
    }
    Ok(hints)
}

// ------------------------------------------------------------------------------------------------
// Wired ticks (XMSS, leanSPHINCS, and QUASI committee mode)
// ------------------------------------------------------------------------------------------------

/// A tick proof whose permutations are proven wired into the stated XMSS, `leanSPHINCS`, and
/// `QUASI` verifications.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WiredTickProof {
    /// One committed `Keccak-GKR` whose `BinPcs` opening also carries the wiring claim.
    pub batch: BatchCommitProof,
    /// Public hints in statement order (`Xmss` per entry, `Sphincs` per entry, `Quasi` per member).
    pub hints: Vec<TickHint>,
    pub wiring: WiringProof,
}

impl WiredTickProof {
    pub fn byte_len(&self) -> usize {
        self.batch.to_bytes().len()
            + self.hints.iter().map(TickHint::byte_len).sum::<usize>()
            + self.wiring.byte_len()
    }
}

/// The call graph of every verification in `stmt`, laid out by `hints` (XMSS, `leanSPHINCS`, and
/// `QUASI` members).
pub fn wired_calls(stmt: &TickStatement, hints: &[TickHint]) -> Result<Vec<Call>, TickError> {
    if stmt.members.is_empty() || stmt.members.iter().all(TickMember::is_empty) {
        return Err(TickError::Empty);
    }
    let mut calls = Vec::new();
    let mut next = 0usize;
    for m in &stmt.members {
        match m {
            TickMember::Xmss(entries) => {
                for (pk, msg) in entries {
                    let Some(TickHint::Xmss(h)) = hints.get(next) else {
                        return Err(TickError::Hint { entry: next });
                    };
                    xmss_calls::append(&mut calls, pk, msg, h).ok_or(TickError::Hint { entry: next })?;
                    next += 1;
                }
            }
            TickMember::Sphincs(entries) => {
                for (pk, msg) in entries {
                    let Some(TickHint::Sphincs(h)) = hints.get(next) else {
                        return Err(TickError::Hint { entry: next });
                    };
                    sphincs_calls::append(&mut calls, pk, msg, h).ok_or(TickError::Hint { entry: next })?;
                    next += 1;
                }
            }
            TickMember::Quasi { committee, statement } => {
                let Some(TickHint::Quasi(signers)) = hints.get(next) else {
                    return Err(TickError::Hint { entry: next });
                };
                quasi::check_signers(committee, signers)?;
                for &p in signers {
                    quasi::append_share_calls(&mut calls, committee, p, statement)?;
                }
                next += 1;
            }
        }
    }
    if next != hints.len() {
        return Err(TickError::Hint { entry: next });
    }
    Ok(calls)
}

fn encode_hints(hints: &[TickHint]) -> Vec<u8> {
    let mut out = Vec::with_capacity(hints.iter().map(TickHint::byte_len).sum());
    for h in hints {
        h.encode(&mut out);
    }
    out
}

fn wired_transcript(protocol: &[u8], statement: &Digest, hint_bytes: &[u8]) -> BinTranscript {
    let mut t = BinTranscript::new(protocol);
    t.absorb_digest(b"tick-statement", statement);
    t.absorb(b"tick-hints", &hint_bytes.len().to_le_bytes());
    t.absorb(b"tick-hints", hint_bytes);
    t
}

/// Prove `calls` over the traced permutation inputs `inputs` (a power-of-two count, padding
/// included): one committed `Keccak-GKR`, the wiring sumcheck, and one `BinPcs` opening for the
/// GKR boundary and wiring claims. The transcript `t` must already bind the public statement.
pub fn prove_wired_calls(calls: &[Call], inputs: &[State], t: &mut BinTranscript) -> Result<(BatchCommitProof, WiringProof), TickError> {
    prove_wired_calls_at(calls, inputs, BinTarget::Qrom128, t)
}

/// [`prove_wired_calls`] with the `BinPcs` opening at soundness target `target`.
pub fn prove_wired_calls_at(
    calls: &[Call],
    inputs: &[State],
    target: BinTarget,
    t: &mut BinTranscript,
) -> Result<(BatchCommitProof, WiringProof), TickError> {
    let instances = inputs.len();
    if !instances.is_power_of_two() || instances < 4 {
        return Err(TickError::WitnessShape(0));
    }
    let (_, batch, wiring) = prove_committed_with(Variant::Keccak24, inputs, target, t, |t, words, _| {
        let (proof, claim) = wiring::prove(calls, words, instances, t)?;
        Ok::<_, TickError>((vec![claim], proof))
    })?;
    Ok((batch, wiring))
}

/// Verify [`prove_wired_calls`] against `calls` and a table of `instances` permutations.
pub fn verify_wired_calls(
    calls: &[Call],
    instances: usize,
    batch: &BatchCommitProof,
    wiring_proof: &WiringProof,
    t: &mut BinTranscript,
) -> Result<(), TickError> {
    verify_wired_calls_at(calls, instances, BinTarget::Qrom128, batch, wiring_proof, t)
}

/// Verify [`prove_wired_calls_at`]: the opening must meet `target`.
pub fn verify_wired_calls_at(
    calls: &[Call],
    instances: usize,
    target: BinTarget,
    batch: &BatchCommitProof,
    wiring_proof: &WiringProof,
    t: &mut BinTranscript,
) -> Result<(), TickError> {
    verify_committed_with(Variant::Keccak24, instances, target, &batch.commitment, batch, t, |t| {
        Ok::<_, TickError>(vec![wiring::verify(calls, instances, wiring_proof, t)?])
    })
}

/// Prove a wired tick across any mix of `XMSS`, `leanSPHINCS`, and `QUASI` committee members.
pub fn prove_wired_tick(stmt: &TickStatement, witnesses: &[TickWitness]) -> Result<WiredTickProof, TickError> {
    let inputs = trace_tick(stmt, witnesses)?;
    let hints = derive_hints(stmt, witnesses)?;
    prove_wired_tick_traced(stmt, &hints, &inputs)
}

/// [`prove_wired_tick`] from explicit hints and traced inputs, without checking them: the
/// proof verifies only if the inputs really are the hinted verifications.
pub fn prove_wired_tick_traced(stmt: &TickStatement, hints: &[TickHint], inputs: &[State]) -> Result<WiredTickProof, TickError> {
    let calls = wired_calls(stmt, hints)?;
    let instances = total_permutations(&calls).next_power_of_two().max(4);
    if inputs.len() != instances {
        return Err(TickError::WitnessShape(0));
    }
    let hint_bytes = encode_hints(hints);
    let mut t = wired_transcript(WIRED_PROTOCOL, &stmt.digest(), &hint_bytes);
    let (batch, wiring) = prove_wired_calls(&calls, inputs, &mut t)?;
    Ok(WiredTickProof { batch, hints: hints.to_vec(), wiring })
}

/// Verify a wired tick: the committed permutations are exactly the stated XMSS, `leanSPHINCS`,
/// and `QUASI` verifications, chained, compressed and ending at every stated root/key.
pub fn verify_wired_tick(stmt: &TickStatement, proof: &WiredTickProof) -> Result<(), TickError> {
    let calls = wired_calls(stmt, &proof.hints)?;
    let instances = total_permutations(&calls).next_power_of_two().max(4);
    let hint_bytes = encode_hints(&proof.hints);
    let mut t = wired_transcript(WIRED_PROTOCOL, &stmt.digest(), &hint_bytes);
    verify_wired_calls(&calls, instances, &proof.batch, &proof.wiring, &mut t)
}

// ------------------------------------------------------------------------------------------------
// Hiding Libra-masked wired ticks (`dsig_keccak_gkr::zk` + Libra-masked wiring sumcheck)
// ------------------------------------------------------------------------------------------------

const STATE_BYTES: usize = 200;

/// Libra-masked wiring sumcheck proof over the `Input || Output` data half.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkWiringProof {
    pub sumcheck: ZkSumcheckProof,
    /// Masked evaluation `Data~(r_wire) + kappa_wire * R_wire(r_wire[0])`.
    pub table_eval_masked: BinExt,
}

impl ZkWiringProof {
    pub fn byte_len(&self) -> usize {
        self.sumcheck.byte_len() + BIN_EXT_BYTES
    }
}

/// Hiding Libra-masked wired tick proof (hiding `Keccak-GKR` + Libra-masked wiring sumcheck +
/// single hiding `ZkBitPcs` and `MaskBank` `ZkPcs` opening).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkWiredTickProof {
    pub batch: ZkBatchCommitProof,
    pub hints: Vec<TickHint>,
    pub wiring: ZkWiringProof,
}

impl ZkWiredTickProof {
    pub fn byte_len(&self) -> usize {
        self.batch.byte_len()
            + self.hints.iter().map(TickHint::byte_len).sum::<usize>()
            + self.wiring.byte_len()
    }
}

#[derive(Clone, Copy)]
enum ByteSpec {
    Const(u8),
    Copy { src_perm: usize, src_byte: u8 },
    Free,
}

/// Compiled byte-level anchor plan for `calls` over `instances` permutations.
struct WiringPlan {
    /// Input byte anchors per permutation `0..perms`: `(perm, byte, const_val, chain_prev, copy_src)`.
    in_anchors: Vec<(usize, u8, u8, bool, Option<(usize, u8)>)>,
    /// Output expected digest bytes: `(perm, byte, expected_val)`.
    out_anchors: Vec<(usize, u8, u8)>,
}

impl WiringPlan {
    fn build(calls: &[Call], instances: usize) -> Result<Self, TickError> {
        let mut call_end_perm = Vec::with_capacity(calls.len());
        let mut in_anchors = Vec::new();
        let mut out_anchors = Vec::new();
        let mut next_perm = 0usize;

        for (ci, call) in calls.iter().enumerate() {
            let mut msg = Vec::with_capacity(call.len() + RATE);
            for seg in &call.data {
                match seg {
                    Seg::Const(b) => msg.extend(b.iter().copied().map(ByteSpec::Const)),
                    Seg::Digest(src_call) => {
                        if *src_call >= ci {
                            return Err(WiringError::ForwardDigest { call: ci }.into());
                        }
                        let src_perm = call_end_perm[*src_call];
                        for sb in 0..DIGEST_BYTES as u8 {
                            msg.push(ByteSpec::Copy { src_perm, src_byte: sb });
                        }
                    }
                    Seg::Free(n) => msg.extend(core::iter::repeat_n(ByteSpec::Free, *n)),
                }
            }
            let msg_len = msg.len();
            let num_blocks = msg_len / RATE + 1;
            let padded_len = num_blocks * RATE;
            if next_perm + num_blocks > instances {
                return Err(WiringError::TooManyPermutations { needed: next_perm + num_blocks, instances }.into());
            }
            msg.resize(padded_len, ByteSpec::Const(0));
            msg[msg_len] = ByteSpec::Const(if msg_len == padded_len - 1 { 0x81 } else { 0x01 });
            if msg_len < padded_len - 1 {
                msg[padded_len - 1] = ByteSpec::Const(0x80);
            }

            for blk in 0..num_blocks {
                let perm = next_perm + blk;
                let chain = blk > 0;
                for c in 0..RATE {
                    match msg[blk * RATE + c] {
                        ByteSpec::Const(val) => in_anchors.push((perm, c as u8, val, chain, None)),
                        ByteSpec::Copy { src_perm, src_byte } => {
                            in_anchors.push((perm, c as u8, 0, chain, Some((src_perm, src_byte))));
                        }
                        ByteSpec::Free => {}
                    }
                }
                for c in RATE..STATE_BYTES {
                    in_anchors.push((perm, c as u8, 0, chain, None));
                }
            }
            let last_perm = next_perm + num_blocks - 1;
            call_end_perm.push(last_perm);
            if let Some(exp) = &call.expect {
                for (c, &val) in exp.iter().enumerate() {
                    out_anchors.push((last_perm, c as u8, val));
                }
            }
            next_perm += num_blocks;
        }
        Ok(Self { in_anchors, out_anchors })
    }

    /// Evaluate the constant target `sum_x eq(s, x) c_x` and optionally materialize the dense weight
    /// vector `W` (`2^raw_data_vars` entries) for the prover.
    fn build_weights(&self, instances: usize, s: &[BinExt], dense: bool) -> (BinExt, Vec<BinExt>) {
        let (s_row, s_hi) = s.split_at(ROW_VARS);
        let eq_row = eq_table(s_row);
        let eq_hi = eq_table(s_hi);
        let mut nib_lut = [[BinExt::ZERO; 16]; 2 * STATE_BYTES];
        for c in 0..STATE_BYTES {
            for nib in 0..16usize {
                let (mut lo, mut hi) = (BinExt::ZERO, BinExt::ZERO);
                for b in 0..4 {
                    if (nib >> b) & 1 == 1 {
                        lo ^= eq_row[8 * c + b];
                        hi ^= eq_row[8 * c + 4 + b];
                    }
                }
                nib_lut[2 * c][nib] = lo;
                nib_lut[2 * c + 1][nib] = hi;
            }
        }
        let mut const_sum = BinExt::ZERO;
        let mut w = if dense { vec![BinExt::ZERO; 2 * instances * (1 << ROW_VARS)] } else { Vec::new() };

        for &(perm, byte, val, chain, copy) in &self.in_anchors {
            let eh = eq_hi[perm];
            let c = byte as usize;
            if val != 0 {
                let cv = nib_lut[2 * c][(val & 15) as usize] ^ nib_lut[2 * c + 1][(val >> 4) as usize];
                const_sum ^= eh * cv;
            }
            if dense {
                let base_in = perm * (1 << ROW_VARS) + 8 * c;
                let base_prev = if chain { (instances + perm - 1) * (1 << ROW_VARS) + 8 * c } else { 0 };
                let base_copy = copy.map(|(sp, sb)| (instances + sp) * (1 << ROW_VARS) + 8 * sb as usize);
                for b in 0..8 {
                    let wt = eh * eq_row[8 * c + b];
                    w[base_in + b] ^= wt;
                    if chain {
                        w[base_prev + b] ^= wt;
                    }
                    if let Some(bc) = base_copy {
                        w[bc + b] ^= wt;
                    }
                }
            }
        }
        for &(perm, byte, val) in &self.out_anchors {
            let eh = eq_hi[instances + perm];
            let c = byte as usize;
            if val != 0 {
                let cv = nib_lut[2 * c][(val & 15) as usize] ^ nib_lut[2 * c + 1][(val >> 4) as usize];
                const_sum ^= eh * cv;
            }
            if dense {
                let base_out = (instances + perm) * (1 << ROW_VARS) + 8 * c;
                for b in 0..8 {
                    w[base_out + b] ^= eh * eq_row[8 * c + b];
                }
            }
        }
        (const_sum, w)
    }

    /// Evaluate `W~(r_wire)` in `O(active_perms)` verifier work without allocating `2^raw_data_vars`.
    fn eval_weight(&self, instances: usize, s: &[BinExt], r_wire: &[BinExt]) -> BinExt {
        let (s_row, s_hi) = s.split_at(ROW_VARS);
        let (r_row, r_hi) = r_wire.split_at(ROW_VARS);
        let eq_row = eq_table(s_row);
        let eq_hi = eq_table(s_hi);
        let er_row = eq_table(r_row);
        let er_hi = eq_table(r_hi);

        let dot_self: [BinExt; STATE_BYTES] = core::array::from_fn(|c| {
            (0..8).fold(BinExt::ZERO, |acc, b| acc ^ (eq_row[8 * c + b] * er_row[8 * c + b]))
        });
        let dot_copy: [[BinExt; DIGEST_BYTES]; STATE_BYTES] = core::array::from_fn(|c| {
            core::array::from_fn(|sb| {
                (0..8).fold(BinExt::ZERO, |acc, b| acc ^ (eq_row[8 * c + b] * er_row[8 * sb + b]))
            })
        });

        let mut acc = BinExt::ZERO;
        for &(perm, byte, _, chain, copy) in &self.in_anchors {
            let eh = eq_hi[perm];
            let c = byte as usize;
            let hi_r = if chain { er_hi[perm] ^ er_hi[instances + perm - 1] } else { er_hi[perm] };
            acc ^= eh * hi_r * dot_self[c];
            if let Some((sp, sb)) = copy {
                acc ^= eh * er_hi[instances + sp] * dot_copy[c][sb as usize];
            }
        }
        for &(perm, byte, _) in &self.out_anchors {
            let c = byte as usize;
            acc ^= eq_hi[instances + perm] * er_hi[instances + perm] * dot_self[c];
        }
        acc
    }
}

fn zk_wiring_degrees(raw_data_vars: usize) -> Vec<usize> {
    (0..raw_data_vars).map(|k| if k + 1 == raw_data_vars { 3 } else { 2 }).collect()
}

fn bind_zk_wiring_calls(t: &mut BinTranscript, calls: &[Call], instances: usize) -> Vec<BinExt> {
    let raw_data_vars = ROW_VARS + instances.trailing_zeros() as usize + 1;
    let mut enc = Vec::new();
    enc.extend_from_slice(&(instances as u64).to_le_bytes());
    enc.extend_from_slice(&(calls.len() as u64).to_le_bytes());
    for call in calls {
        enc.extend_from_slice(&(call.data.len() as u64).to_le_bytes());
        for s in &call.data {
            match s {
                Seg::Const(b) => {
                    enc.push(0);
                    enc.extend_from_slice(&(b.len() as u64).to_le_bytes());
                    enc.extend_from_slice(b);
                }
                Seg::Digest(c) => {
                    enc.push(1);
                    enc.extend_from_slice(&(*c as u64).to_le_bytes());
                }
                Seg::Free(n) => {
                    enc.push(2);
                    enc.extend_from_slice(&(*n as u64).to_le_bytes());
                }
            }
        }
        match &call.expect {
            Some(d) => {
                enc.push(1);
                enc.extend_from_slice(d);
            }
            None => enc.push(0),
        }
    }
    t.absorb(b"symphony-zk/wiring-calls", &enc);
    t.challenge_exts(raw_data_vars)
}

enum WireM<'a> {
    Bits(&'a [u64]),
    Folded(Vec<BinExt>),
}

struct ZkWiringOracle<'a> {
    raw_data_vars: usize,
    round: usize,
    m: WireM<'a>,
    w: Vec<BinExt>,
    lde_mask: [BinExt; 2],
    bound_u0: BinExt,
    table_eval_masked: BinExt,
}

impl RoundOracle for ZkWiringOracle<'_> {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        if self.round + 1 < self.raw_data_vars {
            debug_assert_eq!(degree, 2);
            let x2 = BinExt::domain_node(2);
            let one_plus_x2 = BinExt::ONE ^ x2;
            let half = self.w.len() / 2;
            let (e0, e1, e2) = match &self.m {
                WireM::Bits(words) => par::fold_range(
                    half,
                    1 << 12,
                    || (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO),
                    |(mut a0, mut a1, mut a2), j| {
                        let b0 = (words[j / 32] >> (2 * (j % 32))) & 1 == 1;
                        let b1 = (words[j / 32] >> (2 * (j % 32) + 1)) & 1 == 1;
                        let (w0, w1) = (self.w[2 * j], self.w[2 * j + 1]);
                        if b0 {
                            a0 ^= w0;
                        }
                        if b1 {
                            a1 ^= w1;
                        }
                        let m2 = match (b0, b1) {
                            (false, false) => BinExt::ZERO,
                            (true, false) => one_plus_x2,
                            (false, true) => x2,
                            (true, true) => BinExt::ONE,
                        };
                        if m2 != BinExt::ZERO {
                            a2 ^= m2 * (w0 ^ (x2 * (w1 ^ w0)));
                        }
                        (a0, a1, a2)
                    },
                    |p, q| (p.0 ^ q.0, p.1 ^ q.1, p.2 ^ q.2),
                ),
                WireM::Folded(m) => par::fold_range(
                    half,
                    1 << 12,
                    || (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO),
                    |(mut a0, mut a1, mut a2), j| {
                        let (m0, m1, w0, w1) = (m[2 * j], m[2 * j + 1], self.w[2 * j], self.w[2 * j + 1]);
                        a0 ^= m0 * w0;
                        a1 ^= m1 * w1;
                        a2 ^= (m0 ^ (x2 * (m1 ^ m0))) * (w0 ^ (x2 * (w1 ^ w0)));
                        (a0, a1, a2)
                    },
                    |p, q| (p.0 ^ q.0, p.1 ^ q.1, p.2 ^ q.2),
                ),
            };
            vec![e0, e1, e2]
        } else {
            debug_assert_eq!(degree, 3);
            let WireM::Folded(m) = &self.m else { unreachable!() };
            let r_val = self.lde_mask[0] ^ (self.bound_u0 * self.lde_mask[1]);
            let (dm, dw) = (m[0] ^ m[1], self.w[0] ^ self.w[1]);
            (0..=3)
                .map(|idx| {
                    let x = BinExt::domain_node(idx as u64);
                    let van = x * (x ^ BinExt::ONE);
                    let mx = (m[0] ^ (x * dm)) ^ (van * r_val);
                    let wx = self.w[0] ^ (x * dw);
                    mx * wx
                })
                .collect()
        }
    }

    fn bind(&mut self, r: BinExt) {
        if self.round == 0 {
            self.bound_u0 = r;
        }
        if self.round + 1 < self.raw_data_vars {
            let half = self.w.len() / 2;
            match &mut self.m {
                WireM::Bits(words) => {
                    let one_plus_r = BinExt::ONE ^ r;
                    let next = par::map_range(half, 1 << 12, |j| {
                        let b0 = (words[j / 32] >> (2 * (j % 32))) & 1 == 1;
                        let b1 = (words[j / 32] >> (2 * (j % 32) + 1)) & 1 == 1;
                        match (b0, b1) {
                            (false, false) => BinExt::ZERO,
                            (true, false) => one_plus_r,
                            (false, true) => r,
                            (true, true) => BinExt::ONE,
                        }
                    });
                    self.m = WireM::Folded(next);
                }
                WireM::Folded(m) => {
                    *m = fold(m, r);
                }
            }
            self.w = fold(&self.w, r);
        } else {
            let WireM::Folded(m) = &self.m else { unreachable!() };
            let van = r * (r ^ BinExt::ONE);
            let r_val = self.lde_mask[0] ^ (self.bound_u0 * self.lde_mask[1]);
            self.table_eval_masked = (m[0] ^ (r * (m[0] ^ m[1]))) ^ (van * r_val);
        }
        self.round += 1;
    }
}

fn rand_bin_ext(rng: &mut XofRng) -> BinExt {
    BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
}

/// Prove `calls` over `inputs` in zero knowledge using hiding Libra-masked `Keccak-GKR` and
/// Libra-masked sponge wiring sharing one hiding `ZkBitPcs` and one `MaskBank` `ZkPcs` opening.
pub fn prove_zk_wired_calls(
    calls: &[Call],
    inputs: &[State],
    rng: &mut XofRng,
    t: &mut BinTranscript,
) -> Result<(ZkBatchCommitProof, ZkWiringProof), TickError> {
    let instances = inputs.len();
    if !instances.is_power_of_two() || instances < 4 {
        return Err(TickError::WitnessShape(0));
    }
    let raw_data_vars = ROW_VARS + instances.trailing_zeros() as usize + 1;
    let plan = WiringPlan::build(calls, instances)?;
    let wdeg = zk_wiring_degrees(raw_data_vars);

    let (_, batch, wiring_proof) = prove_zk_committed_with::<ZkWiringProof, (Char2Mask, MaskLayout, [BinExt; 2], usize), TickError>(
        Variant::Keccak24,
        inputs,
        rng,
        t,
        |bank: &mut MaskBank, r: &mut XofRng| {
            let sc_mask = Char2Mask::random(&wdeg, || rand_bin_ext(r));
            let sc_layout = bank.push_mask(&sc_mask);
            let lde = [rand_bin_ext(r), rand_bin_ext(r)];
            let lde_slot = bank.push(&lde);
            (sc_mask, sc_layout, lde, lde_slot)
        },
        |(sc_mask, sc_layout, lde, lde_slot), stacked, _, t| {
            let s = bind_zk_wiring_calls(t, calls, instances);
            let (const_sum, w) = plan.build_weights(instances, &s, true);
            let mut oracle = ZkWiringOracle {
                raw_data_vars,
                round: 0,
                m: WireM::Bits(stacked),
                w,
                lde_mask: *lde,
                bound_u0: BinExt::ZERO,
                table_eval_masked: BinExt::ZERO,
            };
            let (sumcheck, r_wire) = zk_sumcheck::prove(const_sum, &mut oracle, &wdeg, sc_mask, b"symphony-zk/wire", t);
            let table_eval_masked = oracle.table_eval_masked;
            t.absorb_ext(b"symphony-zk/wire-eval", &[table_eval_masked]);
            let kappa = r_wire[raw_data_vars - 1] * (r_wire[raw_data_vars - 1] ^ BinExt::ONE);
            if kappa == BinExt::ZERO {
                return Err(TickError::Rejected);
            }
            let mq = sumcheck_queries(sc_layout, &MaskQueries { point: r_wire.clone(), evals: sumcheck.mask_evals.clone() });
            let claim = ZkExtraClaim {
                point: r_wire,
                masked_value: table_eval_masked,
                kappa,
                mask_slot: Some(*lde_slot),
            };
            Ok((vec![claim], mq, ZkWiringProof { sumcheck, table_eval_masked }))
        },
    )?;
    Ok((batch, wiring_proof))
}

/// Verify [`prove_zk_wired_calls`] against `calls` and `instances` permutations.
pub fn verify_zk_wired_calls(
    calls: &[Call],
    instances: usize,
    batch: &ZkBatchCommitProof,
    wiring_proof: &ZkWiringProof,
    t: &mut BinTranscript,
) -> Result<(), TickError> {
    if !instances.is_power_of_two() || instances < 4 {
        return Err(TickError::WitnessShape(0));
    }
    let raw_data_vars = ROW_VARS + instances.trailing_zeros() as usize + 1;
    let plan = WiringPlan::build(calls, instances)?;
    let wdeg = zk_wiring_degrees(raw_data_vars);

    verify_zk_committed_with::<(MaskLayout, usize), TickError>(
        Variant::Keccak24,
        instances,
        &batch.table_commitment,
        &batch.mask_commitment,
        batch,
        t,
        |start| {
            let (sc_layout, lde_slot) = MaskLayout::at(start, &wdeg);
            ((sc_layout, lde_slot), lde_slot + 2)
        },
        |(sc_layout, lde_slot), t| {
            let s = bind_zk_wiring_calls(t, calls, instances);
            let (const_sum, _) = plan.build_weights(instances, &s, false);
            let (r_wire, f_wire, mq_wire) =
                zk_sumcheck::verify(const_sum, &wiring_proof.sumcheck, &wdeg, b"symphony-zk/wire", t)
                    .ok_or(TickError::Rejected)?;
            t.absorb_ext(b"symphony-zk/wire-eval", &[wiring_proof.table_eval_masked]);
            let kappa = r_wire[raw_data_vars - 1] * (r_wire[raw_data_vars - 1] ^ BinExt::ONE);
            if kappa == BinExt::ZERO {
                return Err(TickError::Rejected);
            }
            let w_eval = plan.eval_weight(instances, &s, &r_wire);
            if w_eval * wiring_proof.table_eval_masked != f_wire {
                return Err(TickError::Rejected);
            }
            let mq = sumcheck_queries(sc_layout, &mq_wire);
            let claim = ZkExtraClaim {
                point: r_wire,
                masked_value: wiring_proof.table_eval_masked,
                kappa,
                mask_slot: Some(*lde_slot),
            };
            Ok((vec![claim], mq))
        },
    )
}

/// Prove a hiding Libra-masked wired tick across any mix of `XMSS`, `leanSPHINCS`, and `QUASI`
/// committee members.
pub fn prove_zk_wired_tick(
    stmt: &TickStatement,
    witnesses: &[TickWitness],
    rng: &mut XofRng,
) -> Result<ZkWiredTickProof, TickError> {
    let inputs = trace_tick(stmt, witnesses)?;
    let hints = derive_hints(stmt, witnesses)?;
    prove_zk_wired_tick_traced(stmt, &hints, &inputs, rng)
}

/// [`prove_zk_wired_tick`] from explicit hints and traced inputs, without re-checking them.
pub fn prove_zk_wired_tick_traced(
    stmt: &TickStatement,
    hints: &[TickHint],
    inputs: &[State],
    rng: &mut XofRng,
) -> Result<ZkWiredTickProof, TickError> {
    let calls = wired_calls(stmt, hints)?;
    let instances = total_permutations(&calls).next_power_of_two().max(4);
    if inputs.len() != instances {
        return Err(TickError::WitnessShape(0));
    }
    let hint_bytes = encode_hints(hints);
    let mut t = wired_transcript(ZK_WIRED_PROTOCOL, &stmt.digest(), &hint_bytes);
    let (batch, wiring) = prove_zk_wired_calls(&calls, inputs, rng, &mut t)?;
    Ok(ZkWiredTickProof { batch, hints: hints.to_vec(), wiring })
}

/// Verify a hiding Libra-masked wired tick proof.
pub fn verify_zk_wired_tick(stmt: &TickStatement, proof: &ZkWiredTickProof) -> Result<(), TickError> {
    let calls = wired_calls(stmt, &proof.hints)?;
    let instances = total_permutations(&calls).next_power_of_two().max(4);
    let hint_bytes = encode_hints(&proof.hints);
    let mut t = wired_transcript(ZK_WIRED_PROTOCOL, &stmt.digest(), &hint_bytes);
    verify_zk_wired_calls(&calls, instances, &proof.batch, &proof.wiring, &mut t)
}

// ------------------------------------------------------------------------------------------------
// PIOP Keccak-obligation discharge
// ------------------------------------------------------------------------------------------------

const DISCHARGE_PROTOCOL: &[u8] = b"dsig-agg/piop-keccak-discharge/v1";
const STATE_ROWS: usize = 2048;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DischargeError {
    /// A Keccak table must have exactly one committed column (the bit column).
    TableShape(usize),
    /// Two obligations name the same table, or one names it twice.
    SharedTable(usize),
    /// A Keccak column carries a value outside `{0, 1}`.
    NonBoolean(usize),
    /// The table was never committed through the [`SeamOracle`].
    NotCommitted(usize),
    /// The commitment bytes of a Keccak table do not parse as a ring-switch commitment.
    CommitmentBytes(usize),
    /// A Keccak column must carry exactly one PIOP evaluation claim.
    EvalCount(usize),
    UnsupportedVariant(String),
    RingSwitchParams(usize),
    ProofShape,
    Gkr { call: String, cause: String },
    /// The two midpoint claims and the restriction polynomial disagree.
    LineReduction(String),
    RingSwitch { call: String, table: usize },
}

/// Ring-switch parameters of a `log_n`-variable Keccak column: the AM-GM split
/// `l1 = min((log_n + 8) / 2, log_n - 2)` that [`RingSwitchParams::new`] uses from `log_n = 12`,
/// applied to every size (for `2^11`-row columns it shrinks the auxiliary WHIR from 19 to 15
/// variables). Shared by prover and verifier.
pub fn seam_params(log_n: usize) -> Result<RingSwitchParams, DischargeError> {
    let l1 = ((log_n + 8) / 2).min(log_n.saturating_sub(2));
    RingSwitchParams::with_split(log_n, l1, dsig_whir::Regime::JohnsonLinear).map_err(|_| DischargeError::RingSwitchParams(log_n))
}

fn gkr_variant(k: &KeccakObligation) -> Result<Variant, DischargeError> {
    match (k.variant, k.midpoint.is_some()) {
        (KeccakVariant::Keccak24, true) => Ok(Variant::Keccak24Checkpointed),
        (KeccakVariant::Keccak24, false) => Ok(Variant::Keccak24),
        (KeccakVariant::TurboShake12, false) => Ok(Variant::TurboShake12),
        (KeccakVariant::TurboShake12, true) => Err(DischargeError::UnsupportedVariant(k.name.clone())),
    }
}

/// The `(boundary, table)` sides of an obligation, in opening order.
fn sides(k: &KeccakObligation) -> Vec<(Boundary, (usize, usize))> {
    let mut v = vec![(Boundary::Input, k.input)];
    if let Some(m) = k.midpoint {
        v.push((Boundary::Midpoint, m));
    }
    v.push((Boundary::Output, k.output));
    v
}

/// Every Keccak table of `desc`, checked to be single-column and used by one obligation side.
fn keccak_tables(desc: &PiopDescriptor) -> Result<Vec<usize>, DischargeError> {
    let mut tables = Vec::new();
    for call in desc.keccak_gkr_calls() {
        for (t, c) in [Some(call.input()), call.midpoint(), Some(call.output())].into_iter().flatten() {
            if tables.contains(&t) {
                return Err(DischargeError::SharedTable(t));
            }
            let committed: Vec<usize> = desc.tables()[t]
                .columns()
                .iter()
                .enumerate()
                .filter(|(_, col)| col.kind() == ColumnKind::Committed)
                .map(|(i, _)| i)
                .collect();
            if committed != [c] {
                return Err(DischargeError::TableShape(t));
            }
            tables.push(t);
        }
    }
    Ok(tables)
}

struct Held {
    table: usize,
    params: RingSwitchParams,
    comm: WitnessCommitment,
    state: Option<WitnessState>,
    bits: Vec<u8>,
}

/// PIOP column oracle committing each Keccak bit column as a ring-switch HVZK commitment `C_p`
/// (its bytes are the PIOP's binding for that table) and every other table in the
/// [`IdealOracle`].
pub struct SeamOracle {
    keccak_tables: Vec<usize>,
    ideal: IdealOracle,
    held: Vec<Held>,
    rng: XofRng,
    error: Option<DischargeError>,
}

impl SeamOracle {
    pub fn new(desc: &PiopDescriptor, rng: XofRng) -> Result<Self, DischargeError> {
        Ok(Self { keccak_tables: keccak_tables(desc)?, ideal: IdealOracle::new(), held: Vec::new(), rng, error: None })
    }

    /// The oracle holding every non-Keccak table.
    pub fn ideal(&self) -> &IdealOracle {
        &self.ideal
    }
}

impl Oracle for SeamOracle {
    fn commit(&mut self, table: usize, columns: &[(usize, &[Fp])]) -> Vec<u8> {
        if !self.keccak_tables.contains(&table) {
            return self.ideal.commit(table, columns);
        }
        let values = columns[0].1;
        let bits: Option<Vec<u8>> = values.iter().map(|v| (v.value() <= 1).then_some(v.value() as u8)).collect();
        let log_n = values.len().trailing_zeros() as usize;
        let params = match seam_params(log_n) {
            Ok(p) => p,
            Err(_) => {
                self.error.get_or_insert(DischargeError::RingSwitchParams(table));
                return vec![0; 32];
            }
        };
        let Some(bits) = bits else {
            self.error.get_or_insert(DischargeError::NonBoolean(table));
            return vec![0; 32];
        };
        let (comm, state) = commit_bits(&params, &bits, &mut self.rng).expect("checked boolean, power-of-two length");
        self.held.retain(|h| h.table != table);
        let bytes = comm.0.to_bytes();
        self.held.push(Held { table, params, comm, state: Some(state), bits });
        bytes
    }
}

/// One discharged Keccak call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallDischarge {
    pub gkr: GkrProof,
    /// Coefficients of `q(X) = b~_mid(l(X))` (midpoint calls only).
    pub line: Option<Vec<BinExt>>,
    /// One ring-switch opening per side, in [`sides`] order.
    pub openings: Vec<RingSwitchProof>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeccakDischargeProof {
    pub calls: Vec<CallDischarge>,
}

fn ring_switch_proof_bytes(p: &RingSwitchProof) -> usize {
    let sc = |s: &dsig_ring_switch::CoupledSumcheckProof| {
        EXT_BYTES * (s.rounds.iter().map(Vec::len).sum::<usize>() + s.libra_limb_evals.len())
    };
    p.aux_commit.to_bytes().len()
        + 3 * EXT_BYTES
        + sc(&p.stage1_sc)
        + sc(&p.stage2_sc)
        + EXT_BYTES * p.aux_blinded_evals.len()
        + p.b_whir_proof.to_bytes().len()
        + p.aux_whir_proof.to_bytes().len()
}

impl KeccakDischargeProof {
    /// Serialized size: GKR bytes, line coefficients, and ring-switch openings.
    pub fn byte_len(&self) -> usize {
        self.calls
            .iter()
            .map(|c| {
                c.gkr.to_bytes().len()
                    + c.line.as_ref().map_or(0, |l| BIN_EXT_BYTES * l.len())
                    + c.openings.iter().map(ring_switch_proof_bytes).sum::<usize>()
            })
            .sum()
    }
}

fn discharge_transcript(claims: &Claims, keccak_tables: &[usize]) -> BinTranscript {
    let mut t = BinTranscript::new(DISCHARGE_PROTOCOL);
    for c in &claims.commitments {
        t.absorb(b"commitment", &(c.table as u64).to_le_bytes());
        t.absorb(b"commitment", &c.bytes);
    }
    for e in claims.evals.iter().filter(|e| keccak_tables.contains(&e.table)) {
        t.absorb(b"eval", &[(e.table as u64).to_le_bytes(), (e.column as u64).to_le_bytes()].concat());
        let pt: Vec<u8> = e.point.iter().flat_map(|x| x.to_bytes()).collect();
        t.absorb(b"eval", &pt);
        t.absorb(b"eval", &e.value.to_bytes());
    }
    t
}

fn statement_bytes(claims: &Claims, k: &KeccakObligation) -> Vec<u8> {
    let mut out = Vec::new();
    for (_, (t, _)) in sides(k) {
        if let Some(c) = claims.commitments.iter().find(|c| c.table == t) {
            out.extend_from_slice(&(t as u64).to_le_bytes());
            out.extend_from_slice(&c.bytes);
        }
    }
    out
}

fn prime_claim(claims: &Claims, (table, column): (usize, usize)) -> Result<(Vec<dsig_field::Ext5>, dsig_field::Ext5), DischargeError> {
    let mut it = claims.evals.iter().filter(|e| e.table == table && e.column == column);
    match (it.next(), it.next()) {
        (Some(e), None) => Ok((e.point.clone(), e.value)),
        _ => Err(DischargeError::EvalCount(table)),
    }
}

/// `q(X) = b~(l(X))` with `l(X) = a + X (a + b)` (so `l(0) = a`, `l(1) = b`), as `log_n + 1`
/// coefficients over `BinExt`, for the bit-vector `bits` (index bit `j` bound by coordinate `j`).
pub fn line_restriction(bits: &[u8], a: &[BinExt], b: &[BinExt]) -> Vec<BinExt> {
    let n = a.len();
    assert_eq!(bits.len(), 1 << n);
    assert_eq!(b.len(), n);
    let mut table: Vec<BinExt> = bits.iter().map(|&x| if x == 1 { BinExt::ONE } else { BinExt::ZERO }).collect();
    for j in 0..n {
        let (aj, dj) = (a[j], a[j] ^ b[j]);
        let stride = j + 1;
        let half = table.len() / stride / 2;
        let mut next = vec![BinExt::ZERO; half * (stride + 1)];
        for k in 0..half {
            let f0 = &table[(2 * k) * stride..(2 * k + 1) * stride];
            let f1 = &table[(2 * k + 1) * stride..(2 * k + 2) * stride];
            let out = &mut next[k * (stride + 1)..(k + 1) * (stride + 1)];
            for i in 0..stride {
                let s = f0[i] ^ f1[i];
                out[i] ^= f0[i] ^ (aj * s);
                out[i + 1] ^= dj * s;
            }
        }
        table = next;
    }
    table
}

fn horner(coeffs: &[BinExt], x: BinExt) -> BinExt {
    coeffs.iter().rev().fold(BinExt::ZERO, |acc, &c| (acc * x) ^ c)
}

/// Check `q(0) = v_a`, `q(1) = v_b`, absorb `q`, squeeze `tau`, and return the reduced claim
/// `(l(tau), q(tau))`.
fn reduce_line(
    a: &BoundaryClaim,
    b: &BoundaryClaim,
    q: &[BinExt],
    name: &str,
    t: &mut BinTranscript,
) -> Result<BoundaryClaim, DischargeError> {
    let n = a.point.len();
    if b.point.len() != n || q.len() != n + 1 {
        return Err(DischargeError::ProofShape);
    }
    let q1 = q.iter().fold(BinExt::ZERO, |acc, &c| acc ^ c);
    if q[0] != a.value || q1 != b.value {
        return Err(DischargeError::LineReduction(name.to_string()));
    }
    t.absorb_ext(b"line", q);
    let tau = t.challenge_ext();
    let point = a.point.iter().zip(&b.point).map(|(&x, &y)| x ^ (tau * (x ^ y))).collect();
    Ok(BoundaryClaim { table: a.table, point, value: horner(q, tau) })
}

type SideClaims = (BoundaryClaim, Option<(BoundaryClaim, BoundaryClaim)>, BoundaryClaim);

fn boundary_by_side(variant: Variant, claims: Vec<BoundaryClaim>) -> Result<SideClaims, DischargeError> {
    let mut it = claims.into_iter();
    let mut next = || it.next().ok_or(DischargeError::ProofShape);
    if variant == Variant::Keccak24Checkpointed {
        let (out, mid_a, mid_b, inp) = (next()?, next()?, next()?, next()?);
        Ok((inp, Some((mid_a, mid_b)), out))
    } else {
        let (out, inp) = (next()?, next()?);
        Ok((inp, None, out))
    }
}

fn states_of(bits: &[u8]) -> Vec<State> {
    bits.chunks_exact(STATE_ROWS)
        .map(|inst| {
            let mut s = [0u64; 25];
            for (j, &b) in inst[..1600].iter().enumerate() {
                s[j / 64] |= u64::from(b) << (j % 64);
            }
            s
        })
        .collect()
}

/// Prove every Keccak obligation of `claims` (the output of `dsig_piop::prove` run with `oracle`).
pub fn prove_keccak_discharge(oracle: &mut SeamOracle, claims: &Claims) -> Result<KeccakDischargeProof, DischargeError> {
    prove_discharge_inner(oracle, claims, false)
}

fn prove_discharge_inner(oracle: &mut SeamOracle, claims: &Claims, forge_line: bool) -> Result<KeccakDischargeProof, DischargeError> {
    if let Some(e) = oracle.error.clone() {
        return Err(e);
    }
    let mut t = discharge_transcript(claims, &oracle.keccak_tables);
    let mut calls = Vec::with_capacity(claims.keccak.len());
    for k in &claims.keccak {
        let variant = gkr_variant(k)?;
        let statement = statement_bytes(claims, k);
        let held_idx = |held: &[Held], table: usize| held.iter().position(|h| h.table == table).ok_or(DischargeError::NotCommitted(table));
        let input = &oracle.held[held_idx(&oracle.held, k.input.0)?];
        let inputs = states_of(&input.bits);
        let (boundary, gkr) = dsig_keccak_gkr::prove(variant, &statement, &inputs, &mut t);
        let (inp, mid, out) = boundary_by_side(variant, boundary.claims)?;
        let (mid, line) = match (mid, k.midpoint) {
            (Some((a, b)), Some((mt, _))) => {
                let mut q = line_restriction(&oracle.held[held_idx(&oracle.held, mt)?].bits, &a.point, &b.point);
                if forge_line {
                    let d0 = q[0] ^ a.value;
                    let d1 = q.iter().fold(BinExt::ZERO, |acc, &c| acc ^ c) ^ b.value;
                    q[0] ^= d0;
                    q[1] ^= d0 ^ d1;
                }
                (Some(reduce_line(&a, &b, &q, &k.name, &mut t)?), Some(q))
            }
            _ => (None, None),
        };
        let mut openings = Vec::with_capacity(3);
        for (side, (table, column)) in sides(k) {
            let boundary = match side {
                Boundary::Input => &inp,
                Boundary::Midpoint => mid.as_ref().ok_or(DischargeError::ProofShape)?,
                Boundary::Output => &out,
            };
            let (r_p, v_p) = prime_claim(claims, (table, column))?;
            let claim = RingSwitchClaim { r_p, v_p, r_bin: boundary.point.clone(), v_bin: boundary.value };
            let hi = held_idx(&oracle.held, table)?;
            let h = &mut oracle.held[hi];
            let state = h.state.take().ok_or(DischargeError::NotCommitted(table))?;
            let proof = prove_ring_switch(&h.params, &h.comm, state, &claim, &mut oracle.rng, t.inner_mut())
                .map_err(|_| DischargeError::RingSwitch { call: k.name.clone(), table })?;
            openings.push(proof);
        }
        calls.push(CallDischarge { gkr, line, openings });
    }
    Ok(KeccakDischargeProof { calls })
}

/// Verify the discharge of every Keccak obligation in `claims` (as returned by
/// `dsig_piop::verify`). Returns the residual claims on non-Keccak tables, which the caller must
/// still discharge against their commitments.
#[must_use = "the residual non-Keccak claims must still be discharged"]
pub fn verify_keccak_discharge(desc: &PiopDescriptor, claims: &Claims, proof: &KeccakDischargeProof) -> Result<Claims, DischargeError> {
    let keccak_tables = keccak_tables(desc)?;
    if proof.calls.len() != claims.keccak.len() {
        return Err(DischargeError::ProofShape);
    }
    let mut t = discharge_transcript(claims, &keccak_tables);
    for (k, cd) in claims.keccak.iter().zip(&proof.calls) {
        let variant = gkr_variant(k)?;
        let log_rows = k.log_rows;
        if log_rows < 11 {
            return Err(DischargeError::ProofShape);
        }
        let statement = statement_bytes(claims, k);
        let bclaims = dsig_keccak_gkr::verify(variant, 1 << (log_rows - 11), &statement, &cd.gkr, &mut t)
            .map_err(|e| DischargeError::Gkr { call: k.name.clone(), cause: e.to_string() })?;
        let (inp, mid, out) = boundary_by_side(variant, bclaims)?;
        let mid = match (mid, &cd.line) {
            (Some((a, b)), Some(q)) => Some(reduce_line(&a, &b, q, &k.name, &mut t)?),
            (None, None) => None,
            _ => return Err(DischargeError::ProofShape),
        };
        let s = sides(k);
        if cd.openings.len() != s.len() {
            return Err(DischargeError::ProofShape);
        }
        for ((side, (table, column)), opening) in s.into_iter().zip(&cd.openings) {
            let boundary = match side {
                Boundary::Input => &inp,
                Boundary::Midpoint => mid.as_ref().ok_or(DischargeError::ProofShape)?,
                Boundary::Output => &out,
            };
            let bytes = &claims.commitments.iter().find(|c| c.table == table).ok_or(DischargeError::NotCommitted(table))?.bytes;
            let comm = WitnessCommitment(WhirCommitment::from_bytes(bytes).map_err(|_| DischargeError::CommitmentBytes(table))?);
            if comm.0.to_bytes() != *bytes {
                return Err(DischargeError::CommitmentBytes(table));
            }
            let params = seam_params(log_rows).map_err(|_| DischargeError::RingSwitchParams(table))?;
            let (r_p, v_p) = prime_claim(claims, (table, column))?;
            if r_p.len() != log_rows {
                return Err(DischargeError::ProofShape);
            }
            let claim = RingSwitchClaim { r_p, v_p, r_bin: boundary.point.clone(), v_bin: boundary.value };
            verify_keccak_hvzk_via_ring_switch(&params, &comm, side, boundary, &claim, opening, &mut t)
                .map_err(|_| DischargeError::RingSwitch { call: k.name.clone(), table })?;
        }
    }
    Ok(Claims {
        commitments: claims.commitments.iter().filter(|c| !keccak_tables.contains(&c.table)).cloned().collect(),
        evals: claims.evals.iter().filter(|e| !keccak_tables.contains(&e.table)).cloned().collect(),
        keccak: Vec::new(),
    })
}

/// `b~(point)` over `GF(2^320)` of a `{0, 1}` vector (test and benchmark cross-check).
pub fn bits_mle(bits: &[u8], point: &[BinExt]) -> BinExt {
    let words: Vec<u64> = bits
        .chunks(64)
        .map(|c| c.iter().enumerate().fold(0u64, |acc, (b, &x)| acc | (u64::from(x & 1) << b)))
        .collect();
    mle_eval_bits(&words, point)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;
    use dsig_field::Transcript;
    use dsig_keccak_gkr::{prove_committed, verify_committed};
    use dsig_piop::Witness;

    const KECCAK_CBOR: &[u8] = include_bytes!("../../dsig-piop/descriptors/keccak_calls.dsig.cbor");
    const KECCAK_PIN: &str = "1f7ad576ba8747391fef24080640ad498a43ac14cf8908739336df237016e7c3";

    use crate::xmss::XmssKey;

    fn xmss_stmt(entries: Vec<(XmssPublicKey, Message)>) -> TickStatement {
        TickStatement { anchor: [7; 50], members: vec![TickMember::Xmss(entries)] }
    }

    /// Quarantined unwired Keccak-only prover/verifier used strictly inside `#tooth` tests to
    /// prove why unwired ticks fail to reject dummy `Keccak-f(0)` / key-swapped traces.
    fn unwired_prove_quarantined(stmt: &TickStatement, inputs: &[State]) -> BatchCommitProof {
        let mut t = BinTranscript::new(TICK_PROTOCOL);
        t.absorb_digest(b"tick-statement", &stmt.digest());
        prove_committed(Variant::Keccak24, inputs, BinTarget::Qrom128, &mut t).unwrap().1
    }

    fn unwired_verify_quarantined(stmt: &TickStatement, instances: usize, proof: &BatchCommitProof) -> Result<(), TickError> {
        let mut t = BinTranscript::new(TICK_PROTOCOL);
        t.absorb_digest(b"tick-statement", &stmt.digest());
        verify_committed(Variant::Keccak24, instances, &proof.commitment, proof, &mut t).map_err(|_| TickError::Rejected)
    }

    #[test]
    fn wired_tick_accepts_honest_xmss_verifications() {
        let (a, b) = (XmssKey::generate(&[1; 32], 1), XmssKey::generate(&[2; 32], 2));
        let (m1, m2) = ([0x11u8; 32], [0x22u8; 32]);
        let sigs = vec![a.sign(5, &m1), b.sign(200, &m2)];
        let stmt = xmss_stmt(vec![(a.public_key(), m1), (b.public_key(), m2)]);
        let proof = prove_wired_tick(&stmt, &[TickWitness::Xmss(&sigs)]).unwrap();
        verify_wired_tick(&stmt, &proof).unwrap();

        let other = xmss_stmt(vec![(a.public_key(), m2), (b.public_key(), m2)]);
        assert!(verify_wired_tick(&other, &proof).is_err());
        let mut moved = proof.clone();
        if let TickHint::Xmss(ref mut h) = moved.hints[0] {
            h.leaf ^= 1;
        }
        assert!(verify_wired_tick(&stmt, &moved).is_err());
        let mut bad = proof;
        bad.wiring.table_eval ^= BinExt::ONE;
        assert!(verify_wired_tick(&stmt, &bad).is_err());
    }

    #[test]
    fn wired_tick_folds_leansphincs_xmss_and_quasi_committee() {
        // 1. leanSPHINCS member
        let s_seed = [42u8; 32];
        let s_pk = sphincs::key_gen(&s_seed);
        let s_msg = [0x17u8; 32];
        let s_sig = sphincs::sign(&s_seed, &s_msg);

        // 2. XMSS member
        let x_key = XmssKey::generate(&[5u8; 32], 9);
        let x_msg = [0x42u8; 32];
        let x_sig = x_key.sign(3, &x_msg);

        // 3. QUASI committee member (f = 1, n = 4, quorum = 3, d = 16)
        let q_params = quasi::QuasiParams::randomized(1, 16, &[0x99; 32], 1).unwrap();
        let q_keys: Vec<_> = (0..q_params.n() as u32)
            .map(|i| {
                let mut sk = [0x33u8; 32];
                sk[..4].copy_from_slice(&i.to_le_bytes());
                quasi::QuasiSigningKey::generate(&q_params, i, &sk).unwrap()
            })
            .collect();
        let committee =
            QuasiCommittee::new(q_params.clone(), q_keys.iter().map(quasi::QuasiSigningKey::verification_key).collect()).unwrap();
        let q_stmt = [0x55u8; 32];
        let shares: Vec<_> = q_keys.into_iter().take(q_params.quorum()).map(|k| k.sign(&q_stmt)).collect();
        let att = quasi::combine(&committee, &q_stmt, shares).unwrap();

        let stmt = TickStatement {
            anchor: hash_leaf(b"mixed-wired-tick"),
            members: vec![
                TickMember::Sphincs(vec![(s_pk, s_msg)]),
                TickMember::Xmss(vec![(x_key.public_key(), x_msg)]),
                TickMember::Quasi { committee: committee.clone(), statement: q_stmt },
            ],
        };
        let wit = [
            TickWitness::Sphincs(core::slice::from_ref(&s_sig)),
            TickWitness::Xmss(core::slice::from_ref(&x_sig)),
            TickWitness::Quasi(&att),
        ];

        // Plain wired tick verifies and rejects tampered leanSPHINCS / QUASI statements.
        let proof = prove_wired_tick(&stmt, &wit).unwrap();
        verify_wired_tick(&stmt, &proof).unwrap();
        let mut wrong_s = stmt.clone();
        if let TickMember::Sphincs(ref mut v) = wrong_s.members[0] {
            v[0].1[0] ^= 1;
        }
        assert!(verify_wired_tick(&wrong_s, &proof).is_err());
        let mut wrong_q = stmt.clone();
        if let TickMember::Quasi { ref mut statement, .. } = wrong_q.members[2] {
            statement[0] ^= 1;
        }
        assert!(verify_wired_tick(&wrong_q, &proof).is_err());
    }

    #[test]
    fn zk_wired_tick_verifies_hides_and_rejects_broken_wiring() {
        let x_key = XmssKey::generate(&[9u8; 32], 3);
        let x_msg = [0x24u8; 32];
        let x_sig = x_key.sign(7, &x_msg);

        let q_params = quasi::QuasiParams::randomized(1, 8, &[0x66; 32], 2).unwrap();
        let q_keys: Vec<_> = (0..q_params.n() as u32)
            .map(|i| {
                let mut sk = [0x44u8; 32];
                sk[..4].copy_from_slice(&i.to_le_bytes());
                quasi::QuasiSigningKey::generate(&q_params, i, &sk).unwrap()
            })
            .collect();
        let committee =
            QuasiCommittee::new(q_params.clone(), q_keys.iter().map(quasi::QuasiSigningKey::verification_key).collect()).unwrap();
        let q_stmt = [0x77u8; 32];
        let shares: Vec<_> = q_keys.into_iter().take(q_params.quorum()).map(|k| k.sign(&q_stmt)).collect();
        let att = quasi::combine(&committee, &q_stmt, shares).unwrap();

        let stmt = TickStatement {
            anchor: hash_leaf(b"zk-wired-tick"),
            members: vec![
                TickMember::Xmss(vec![(x_key.public_key(), x_msg)]),
                TickMember::Quasi { committee, statement: q_stmt },
            ],
        };
        let wit = [TickWitness::Xmss(core::slice::from_ref(&x_sig)), TickWitness::Quasi(&att)];

        let p1 = prove_zk_wired_tick(&stmt, &wit, &mut XofRng::from_seed([1; 32])).unwrap();
        let p2 = prove_zk_wired_tick(&stmt, &wit, &mut XofRng::from_seed([2; 32])).unwrap();
        verify_zk_wired_tick(&stmt, &p1).unwrap();
        verify_zk_wired_tick(&stmt, &p2).unwrap();

        // Independent hiding runs randomize table commitment, mask commitment, top_masked, and wiring eval.
        assert_ne!(p1.batch.table_commitment, p2.batch.table_commitment);
        assert_ne!(p1.batch.mask_commitment, p2.batch.mask_commitment);
        assert_ne!(p1.batch.gkr.top_masked, p2.batch.gkr.top_masked);
        assert_ne!(p1.wiring.table_eval_masked, p2.wiring.table_eval_masked);

        // Tampering with masked wiring eval or breaking a WOTS chain step fails verification.
        let mut bad_w = p1.clone();
        bad_w.wiring.table_eval_masked ^= BinExt::ONE;
        assert!(verify_zk_wired_tick(&stmt, &bad_w).is_err());

        let mut broken = trace_tick(&stmt, &wit).unwrap();
        broken[2][0] ^= 1;
        let bad_proof = prove_zk_wired_tick_traced(&stmt, &p1.hints, &broken, &mut XofRng::from_seed([3; 32])).unwrap();
        assert!(verify_zk_wired_tick(&stmt, &bad_proof).is_err());
    }

    /// #tooth: the quarantined unwired tick accepts dummy `Keccak-f(0)` pairs, a different key's
    /// signature, or a broken WOTS chain step; the wired tick rejects all three.
    #[test]
    fn tooth_wired_tick_rejects_dummy_zero_and_wrong_wiring() {
        let (a, b) = (XmssKey::generate(&[1; 32], 1), XmssKey::generate(&[2; 32], 2));
        let m = [0x33u8; 32];
        let stmt = xmss_stmt(vec![(a.public_key(), m)]);
        let sig_a = a.sign(9, &m);
        let honest_hint = TickHint::Xmss(XmssHint::of(&a.public_key(), &m, &sig_a).unwrap());
        let instances = stmt.padded_permutations();

        // 1. Dummy all-zero `Keccak-f(0)` trace: unwired accepts, wired rejects.
        let dummy_zeros = vec![[0u64; 25]; instances];
        let unwired_zero = unwired_prove_quarantined(&stmt, &dummy_zeros);
        assert_eq!(unwired_verify_quarantined(&stmt, instances, &unwired_zero), Ok(()));
        let wired_zero = prove_wired_tick_traced(&stmt, core::slice::from_ref(&honest_hint), &dummy_zeros).unwrap();
        assert!(verify_wired_tick(&stmt, &wired_zero).is_err());

        // 2. Another key's valid verification of the same message.
        let sig_b = b.sign(9, &m);
        let stmt_b = xmss_stmt(vec![(b.public_key(), m)]);
        let foreign = trace_tick(&stmt_b, &[TickWitness::Xmss(core::slice::from_ref(&sig_b))]).unwrap();
        let unwired = unwired_prove_quarantined(&stmt, &foreign);
        assert_eq!(unwired_verify_quarantined(&stmt, instances, &unwired), Ok(()), "the unwired tick cannot see the key swap");
        let hint_b = TickHint::Xmss(XmssHint::of(&b.public_key(), &m, &sig_b).unwrap());
        for hint in [honest_hint.clone(), hint_b] {
            let wired = prove_wired_tick_traced(&stmt, &[hint], &foreign).unwrap();
            assert!(verify_wired_tick(&stmt, &wired).is_err());
        }

        // 3. Break exactly one WOTS chain step.
        let mut broken = trace_tick(&stmt, &[TickWitness::Xmss(core::slice::from_ref(&sig_a))]).unwrap();
        broken[2][0] ^= 1;
        let unwired = unwired_prove_quarantined(&stmt, &broken);
        assert_eq!(unwired_verify_quarantined(&stmt, instances, &unwired), Ok(()));
        let wired = prove_wired_tick_traced(&stmt, core::slice::from_ref(&honest_hint), &broken).unwrap();
        assert!(verify_wired_tick(&stmt, &wired).is_err());

        // 4. Honest trace verifies cleanly.
        let honest = trace_tick(&stmt, &[TickWitness::Xmss(core::slice::from_ref(&sig_a))]).unwrap();
        let wired = prove_wired_tick_traced(&stmt, &[honest_hint], &honest).unwrap();
        verify_wired_tick(&stmt, &wired).unwrap();
    }

    #[test]
    fn forged_line_is_caught_by_the_midpoint_opening() {
        use dsig_field::keccak::{RC, keccak_p, round};
        let pin: [u8; 32] = core::array::from_fn(|i| u8::from_str_radix(&KECCAK_PIN[2 * i..2 * i + 2], 16).unwrap());
        let desc = PiopDescriptor::from_canonical_dcbor(KECCAK_CBOR, &pin).unwrap();
        let col = |s: &State, flip: Option<usize>| -> Vec<Fp> {
            (0..2048)
                .map(|j| {
                    let b = if j < 1600 { s[j / 64] >> (j % 64) & 1 } else { 0 };
                    Fp::new(b ^ u64::from(flip == Some(j)))
                })
                .collect()
        };
        let a: State = core::array::from_fn(|i| i as u64 * 0x1234_5678_9abc);
        let mut mid = a;
        RC[..12].iter().for_each(|rc| round(&mut mid, *rc));
        let mut out = mid;
        RC[12..].iter().for_each(|rc| round(&mut out, *rc));
        let mut b12 = a;
        keccak_p(&mut b12, 12);
        let mut w = Witness::new(&desc);
        for (t, s, f) in [("kin", a, None), ("kmid", mid, Some(300)), ("kout", out, None), ("tin", a, None), ("tout", b12, None)] {
            w.set(t, "bit", col(&s, f)).unwrap();
        }
        let mut oracle = SeamOracle::new(&desc, XofRng::from_seed([3; 32])).unwrap();
        let (proof, _) = dsig_piop::prove(&w, &mut oracle, &mut Transcript::new(b"forge")).unwrap();
        let claims = dsig_piop::verify(&w.public_inputs(), &proof, &mut Transcript::new(b"forge")).unwrap();
        assert!(matches!(prove_discharge_inner(&mut oracle, &claims, false), Err(DischargeError::LineReduction(_))));

        let mut oracle = SeamOracle::new(&desc, XofRng::from_seed([3; 32])).unwrap();
        let (proof, _) = dsig_piop::prove(&w, &mut oracle, &mut Transcript::new(b"forge")).unwrap();
        let claims = dsig_piop::verify(&w.public_inputs(), &proof, &mut Transcript::new(b"forge")).unwrap();
        let forged = prove_discharge_inner(&mut oracle, &claims, true).expect("cheating prover completes");
        assert_eq!(
            verify_keccak_discharge(&desc, &claims, &forged),
            Err(DischargeError::RingSwitch { call: "permute24".into(), table: 1 })
        );
    }

    #[test]
    fn line_restriction_matches_mle_on_the_line() {
        let mut rng = SplitMix64::new(9);
        for n in [1usize, 3, 7, 11] {
            let bits: Vec<u8> = (0..1usize << n).map(|_| (rng.next_u64() & 1) as u8).collect();
            let mut tr = BinTranscript::new(b"line-test");
            let a = tr.challenge_exts(n);
            let b = tr.challenge_exts(n);
            let q = line_restriction(&bits, &a, &b);
            assert_eq!(q.len(), n + 1);
            assert_eq!(q[0], bits_mle(&bits, &a));
            assert_eq!(q.iter().fold(BinExt::ZERO, |s, &c| s ^ c), bits_mle(&bits, &b));
            let tau = tr.challenge_ext();
            let pt: Vec<BinExt> = a.iter().zip(&b).map(|(&x, &y)| x ^ (tau * (x ^ y))).collect();
            assert_eq!(horner(&q, tau), bits_mle(&bits, &pt));
        }
    }
}
