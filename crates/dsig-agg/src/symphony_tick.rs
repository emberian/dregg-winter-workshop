//! Tick aggregation of post-quantum signature envelopes, and discharge of the PIOP's Keccak
//! obligations through binary-tower `Keccak-GKR` and the ring-switch seam.
//!
//! # Tick folding ([`prove_tick`] / [`verify_tick`])
//!
//! A tick is a list of members, each a batch of `leanSPHINCS` or [`crate::xmss`] verifications.
//! The prover runs every verification, records the input state of each of its `Keccak-f[1600]`
//! permutations, concatenates all members' traces in statement order, and proves the whole
//! batch with ONE direct 24-layer `Keccak-GKR` over ONE packed 1-bit-per-bit `TurboSHAKE256`
//! `BinPcs` commitment of `Input || Output` (128-bit QROM target, 400-bit roots). Folding `k`
//! members therefore costs one commitment, one GKR and one opening instead of `k`, and the
//! verifier work is one GKR verification over `log2(total)` instance variables.
//!
//! What the tick proof establishes: the committed boundary table is `2^m` pairs `(s, Keccak-f(s))`,
//! bound to the tick statement (anchor and every member's public keys and messages). What it does
//! NOT establish: that those permutations are wired into valid verifications of the stated
//! signatures (the chain/Merkle data flow between permutations). The prover checks that before
//! proving, but a [`verify_tick`] accept is equally consistent with `2^m` unrelated valid pairs.
//!
//! # Wired ticks ([`prove_wired_tick`] / [`verify_wired_tick`])
//!
//! The wired tick closes that gap for XMSS members. Each verification is laid out as a
//! [`crate::wiring::Call`] graph from the statement and a 20-byte public hint per signature
//! (leaf index and WOTS+C encoding digest, [`XmssHint`]), and a [`crate::wiring`] sumcheck over the
//! same committed table proves (a) WOTS+C chain continuity (each step's input carries the
//! previous step's digest under the right chain and hash addresses), (b) leaf compression (the
//! eight-block `T_v` absorb of the chain ends, sponge-chained), (c) Merkle path compression
//! (each node hashes the running digest at the side the leaf index selects), and (d) root
//! equality against the stated `XmssPublicKey`, with the message, `PK.seed` and every address
//! fixed by the statement. The wiring claim joins the GKR's two boundary claims in the single
//! `BinPcs` opening. `leanSPHINCS` members are not wired ([`TickError::Unwired`]).
//!
//! # PIOP Keccak discharge ([`SeamOracle`], [`prove_keccak_discharge`], [`verify_keccak_discharge`])
//!
//! `dsig_piop::verify` returns [`KeccakObligation`]s it does not check. [`SeamOracle`] is the
//! PIOP's column oracle: every Keccak bit column is committed ONCE as a ring-switch HVZK WHIR
//! commitment `C_p` over `Fp61`, and those commitment bytes are what the PIOP proof carries and
//! absorbs. Each obligation is then proved by a `Keccak-GKR` over the column's states (the
//! 12-round-checkpointed variant when the call has a midpoint), whose boundary claims are
//! `GF(2^320)` evaluations of the same committed bit columns. One ring-switch opening per
//! column proves, against `C_p`, both the PIOP's `Ext5` evaluation claim and the GKR's `BinExt`
//! boundary claim. The midpoint column receives two GKR claims; they are reduced to one by the
//! standard line restriction (the prover sends `q(X) = b~(l(X))`, `deg q <= log_n`).
//!
//! Zero knowledge: the ring-switch openings and `C_p` are HVZK. The PIOP proof (plain
//! `dsig_piop::prove`) and the GKR layer messages are not masked, so the composed proof is not
//! zero knowledge.

use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTarget, BinTranscript};
use dsig_field::ext5::EXT_BYTES;
use dsig_field::keccak::{Digest, State, hash_leaf};
use dsig_field::rng::XofRng;
use dsig_field::{Fp, par};
use dsig_keccak_gkr::{BatchCommitProof, Boundary, BoundaryClaim, GkrProof, Variant, prove_committed, verify_committed};
use dsig_piop::ir::{ColumnKind, KeccakVariant};
use dsig_piop::{Claims, IdealOracle, KeccakObligation, Oracle, PiopDescriptor};
use dsig_ring_switch::{
    RingSwitchClaim, RingSwitchParams, RingSwitchProof, WitnessCommitment, WitnessState, commit_bits, prove_ring_switch,
    verify_keccak_hvzk_via_ring_switch,
};
use dsig_whir::Commitment as WhirCommitment;

use crate::sphincs::{self, Message, PublicKey, Signature, VERIFY_PERMUTATIONS};
use crate::xmss::{self, XMSS_VERIFY_PERMUTATIONS, XmssPublicKey, XmssSignature};
use crate::wiring::xmss_calls::{self, XmssHint};
use crate::wiring::{self, Call, WiringError, WiringProof};
use dsig_keccak_gkr::{prove_committed_with, verify_committed_with, GkrError};

// ------------------------------------------------------------------------------------------------
// Tick folding
// ------------------------------------------------------------------------------------------------

const TICK_PROTOCOL: &[u8] = b"dsig-agg/symphony-tick/v1";

/// One envelope folded into a tick: the public half of a batch of verifications.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TickMember {
    Sphincs(Vec<(PublicKey, Message)>),
    Xmss(Vec<(XmssPublicKey, Message)>),
}

/// The witness of a [`TickMember`], in the same order as its entries.
#[derive(Clone, Copy, Debug)]
pub enum TickWitness<'a> {
    Sphincs(&'a [Signature]),
    Xmss(&'a [XmssSignature]),
}

impl TickMember {
    pub fn len(&self) -> usize {
        match self {
            TickMember::Sphincs(e) => e.len(),
            TickMember::Xmss(e) => e.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// `Keccak-f[1600]` permutations of this member's verifications.
    pub fn permutations(&self) -> usize {
        match self {
            TickMember::Sphincs(e) => e.len() * VERIFY_PERMUTATIONS,
            TickMember::Xmss(e) => e.len() * XMSS_VERIFY_PERMUTATIONS,
        }
    }

    fn encode(&self, out: &mut Vec<u8>) {
        let (tag, n) = match self {
            TickMember::Sphincs(e) => (1u8, e.len()),
            TickMember::Xmss(e) => (2u8, e.len()),
        };
        out.push(tag);
        out.extend_from_slice(&(n as u64).to_le_bytes());
        match self {
            TickMember::Sphincs(e) => e.iter().for_each(|(pk, m)| {
                out.extend_from_slice(&pk.to_bytes());
                out.extend_from_slice(m);
            }),
            TickMember::Xmss(e) => e.iter().for_each(|(pk, m)| {
                out.extend_from_slice(&pk.to_bytes());
                out.extend_from_slice(m);
            }),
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
    /// Total permutations (unpadded).
    pub fn permutations(&self) -> usize {
        self.members.iter().map(TickMember::permutations).sum()
    }

    /// Power-of-two GKR instance count (`>= 4`).
    pub fn padded_permutations(&self) -> usize {
        self.permutations().next_power_of_two().max(4)
    }

    /// `TurboSHAKE256` digest of the anchor and every member's public keys and messages.
    pub fn digest(&self) -> Digest {
        let mut bytes = Vec::with_capacity(64 + self.members.iter().map(|m| 9 + 72 * m.len()).sum::<usize>());
        bytes.extend_from_slice(TICK_PROTOCOL);
        bytes.extend_from_slice(&self.anchor);
        bytes.extend_from_slice(&(self.members.len() as u64).to_le_bytes());
        self.members.iter().for_each(|m| m.encode(&mut bytes));
        hash_leaf(&bytes)
    }

    fn transcript(&self) -> BinTranscript {
        let mut t = BinTranscript::new(TICK_PROTOCOL);
        t.absorb_digest(b"tick-statement", &self.digest());
        t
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
    /// A member kind without a wiring layout (`leanSPHINCS`).
    Unwired { member: usize },
    /// The hints do not match the statement's XMSS entries in number, or one cannot describe a
    /// valid verification.
    Hint { entry: usize },
    Wiring(WiringError),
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
        let active = stmt.permutations();
        let padded = stmt.padded_permutations();
        Self {
            active_permutations: active,
            padded_permutations: padded,
            committed_bits: 2 * 2048 * padded as u64,
            per_round_trace_bits: 25 * 1600 * active as u64,
        }
    }
}

fn trace_member(index: usize, member: &TickMember, witness: TickWitness) -> Result<Vec<State>, TickError> {
    let per_entry: Vec<Result<Vec<State>, usize>> = match (member, witness) {
        (TickMember::Sphincs(e), TickWitness::Sphincs(s)) if e.len() == s.len() => par::map_range(e.len(), 4, |i| {
            let mut tr = Vec::with_capacity(VERIFY_PERMUTATIONS);
            if sphincs::verify_traced(&e[i].0, &e[i].1, &s[i], &mut tr) { Ok(tr) } else { Err(i) }
        }),
        (TickMember::Xmss(e), TickWitness::Xmss(s)) if e.len() == s.len() => par::map_range(e.len(), 16, |i| {
            let mut tr = Vec::with_capacity(XMSS_VERIFY_PERMUTATIONS);
            if xmss::verify_traced(&e[i].0, &e[i].1, &s[i], &mut tr) { Ok(tr) } else { Err(i) }
        }),
        _ => return Err(TickError::WitnessShape(index)),
    };
    let mut out = Vec::with_capacity(member.permutations());
    for r in per_entry {
        out.extend(r.map_err(|entry| TickError::InvalidSignature { member: index, entry })?);
    }
    debug_assert_eq!(out.len(), member.permutations());
    Ok(out)
}

/// Trace every member's verifications (checking them) into one padded instance list.
pub fn trace_tick(stmt: &TickStatement, witnesses: &[TickWitness]) -> Result<Vec<State>, TickError> {
    if stmt.members.is_empty() || stmt.members.iter().all(TickMember::is_empty) {
        return Err(TickError::Empty);
    }
    if stmt.members.len() != witnesses.len() {
        return Err(TickError::WitnessShape(stmt.members.len().min(witnesses.len())));
    }
    let mut states = Vec::with_capacity(stmt.padded_permutations());
    for (i, (m, w)) in stmt.members.iter().zip(witnesses).enumerate() {
        states.extend(trace_member(i, m, *w)?);
    }
    states.resize(stmt.padded_permutations(), [0u64; 25]);
    Ok(states)
}

/// Prove a tick: one committed `Keccak-GKR` + `BinPcs` opening over all members' permutations.
pub fn prove_tick(stmt: &TickStatement, witnesses: &[TickWitness]) -> Result<BatchCommitProof, TickError> {
    let inputs = trace_tick(stmt, witnesses)?;
    prove_tick_traced(stmt, &inputs)
}

/// [`prove_tick`] from an already traced instance list (as returned by [`trace_tick`]).
pub fn prove_tick_traced(stmt: &TickStatement, inputs: &[State]) -> Result<BatchCommitProof, TickError> {
    if inputs.len() != stmt.padded_permutations() {
        return Err(TickError::WitnessShape(0));
    }
    let mut t = stmt.transcript();
    prove_committed(Variant::Keccak24, inputs, BinTarget::Qrom128, &mut t).map(|(_, p)| p).map_err(|_| TickError::Pcs)
}

/// Succinct tick verification: no signatures, no re-execution.
pub fn verify_tick(stmt: &TickStatement, proof: &BatchCommitProof) -> Result<(), TickError> {
    if stmt.members.is_empty() || stmt.members.iter().all(TickMember::is_empty) {
        return Err(TickError::Empty);
    }
    let mut t = stmt.transcript();
    verify_committed(Variant::Keccak24, stmt.padded_permutations(), &proof.commitment, proof, &mut t)
        .map_err(|_| TickError::Rejected)
}

// ------------------------------------------------------------------------------------------------
// Wired ticks
// ------------------------------------------------------------------------------------------------

const WIRED_PROTOCOL: &[u8] = b"dsig-agg/symphony-wired-tick/v1";

/// A tick proof whose permutations are proven wired into the stated verifications.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WiredTickProof {
    /// One committed `Keccak-GKR` whose `BinPcs` opening also carries the wiring claim.
    pub batch: BatchCommitProof,
    /// One hint per XMSS entry, in statement order.
    pub hints: Vec<XmssHint>,
    pub wiring: WiringProof,
}

impl WiredTickProof {
    pub fn byte_len(&self) -> usize {
        self.batch.to_bytes().len() + XmssHint::BYTES * self.hints.len() + self.wiring.byte_len()
    }
}

/// The call graph of every verification in `stmt`, laid out by `hints` (one per XMSS entry).
pub fn wired_calls(stmt: &TickStatement, hints: &[XmssHint]) -> Result<Vec<Call>, TickError> {
    if stmt.members.is_empty() || stmt.members.iter().all(TickMember::is_empty) {
        return Err(TickError::Empty);
    }
    let mut calls = Vec::with_capacity(stmt.permutations());
    let mut next = 0usize;
    for (i, m) in stmt.members.iter().enumerate() {
        let TickMember::Xmss(entries) = m else {
            return Err(TickError::Unwired { member: i });
        };
        for (pk, msg) in entries {
            let h = hints.get(next).ok_or(TickError::Hint { entry: next })?;
            xmss_calls::append(&mut calls, pk, msg, h).ok_or(TickError::Hint { entry: next })?;
            next += 1;
        }
    }
    if next != hints.len() {
        return Err(TickError::Hint { entry: next });
    }
    Ok(calls)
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

/// Prove a wired tick: trace and check every verification, derive the hints, and prove the
/// committed permutations and their wiring.
pub fn prove_wired_tick(stmt: &TickStatement, witnesses: &[TickWitness]) -> Result<WiredTickProof, TickError> {
    let inputs = trace_tick(stmt, witnesses)?;
    let mut hints = Vec::new();
    for (i, (m, w)) in stmt.members.iter().zip(witnesses).enumerate() {
        match (m, w) {
            (TickMember::Xmss(e), TickWitness::Xmss(sigs)) => {
                for ((pk, msg), sig) in e.iter().zip(sigs.iter()) {
                    hints.push(XmssHint::of(pk, msg, sig).ok_or(TickError::Hint { entry: hints.len() })?);
                }
            }
            _ => return Err(TickError::Unwired { member: i }),
        }
    }
    prove_wired_tick_traced(stmt, &hints, &inputs)
}

/// [`prove_wired_tick`] from explicit hints and traced inputs, without checking them: the
/// proof verifies only if the inputs really are the hinted verifications.
pub fn prove_wired_tick_traced(stmt: &TickStatement, hints: &[XmssHint], inputs: &[State]) -> Result<WiredTickProof, TickError> {
    if inputs.len() != stmt.padded_permutations() {
        return Err(TickError::WitnessShape(0));
    }
    let calls = wired_calls(stmt, hints)?;
    let hint_bytes: Vec<u8> = hints.iter().flat_map(XmssHint::to_bytes).collect();
    let mut t = wired_transcript(WIRED_PROTOCOL, &stmt.digest(), &hint_bytes);
    let (batch, wiring) = prove_wired_calls(&calls, inputs, &mut t)?;
    Ok(WiredTickProof { batch, hints: hints.to_vec(), wiring })
}

/// Verify a wired tick: the committed permutations are exactly the stated XMSS verifications,
/// chained, compressed and ending at each stated root.
pub fn verify_wired_tick(stmt: &TickStatement, proof: &WiredTickProof) -> Result<(), TickError> {
    let calls = wired_calls(stmt, &proof.hints)?;
    let hint_bytes: Vec<u8> = proof.hints.iter().flat_map(XmssHint::to_bytes).collect();
    let mut t = wired_transcript(WIRED_PROTOCOL, &stmt.digest(), &hint_bytes);
    verify_wired_calls(&calls, stmt.padded_permutations(), &proof.batch, &proof.wiring, &mut t)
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
    // `table[k]` is a polynomial of degree `<= j` (`j + 1` coefficients) after binding `j` coordinates.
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
            // out = f0 + (aj + X dj) (f0 + f1)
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

/// Split the GKR boundary claims into one claim per side (midpoint claims still paired).
/// `(input, midpoint pair, output)` boundary claims of one call.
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

/// `forge_line`: instead of refusing, patch `q` so that `q(0)`, `q(1)` match the GKR midpoint
/// claims (a cheating prover; used only to test that the verifier catches it).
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
        let mut tv = t.clone();
        let gkr = dsig_keccak_gkr::prove(variant, &statement, &inputs, &mut t).1;
        let bclaims = dsig_keccak_gkr::verify(variant, inputs.len(), &statement, &gkr, &mut tv)
            .map_err(|e| DischargeError::Gkr { call: k.name.clone(), cause: e.to_string() })?;
        t = tv;
        let (inp, mid, out) = boundary_by_side(variant, bclaims)?;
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
    use dsig_piop::Witness;

    const KECCAK_CBOR: &[u8] = include_bytes!("../../dsig-piop/descriptors/keccak_calls.dsig.cbor");
    const KECCAK_PIN: &str = "1f7ad576ba8747391fef24080640ad498a43ac14cf8908739336df237016e7c3";

    use crate::xmss::XmssKey;

    fn xmss_stmt(entries: Vec<(XmssPublicKey, Message)>) -> TickStatement {
        TickStatement { anchor: [7; 50], members: vec![TickMember::Xmss(entries)] }
    }

    #[test]
    fn wired_tick_accepts_honest_xmss_verifications() {
        let (a, b) = (XmssKey::generate(&[1; 32], 1), XmssKey::generate(&[2; 32], 2));
        let (m1, m2) = ([0x11u8; 32], [0x22u8; 32]);
        let sigs = vec![a.sign(5, &m1), b.sign(200, &m2)];
        let stmt = xmss_stmt(vec![(a.public_key(), m1), (b.public_key(), m2)]);
        let proof = prove_wired_tick(&stmt, &[TickWitness::Xmss(&sigs)]).unwrap();
        verify_wired_tick(&stmt, &proof).unwrap();

        // The proof is bound to the statement and to the hints.
        let other = xmss_stmt(vec![(a.public_key(), m2), (b.public_key(), m2)]);
        assert!(verify_wired_tick(&other, &proof).is_err());
        let mut moved = proof.clone();
        moved.hints[0].leaf ^= 1;
        assert!(verify_wired_tick(&stmt, &moved).is_err());
        let mut bad = proof;
        bad.wiring.table_eval ^= BinExt::ONE;
        assert!(verify_wired_tick(&stmt, &bad).is_err());
    }

    /// #tooth: the unwired tick accepts `2^m` valid Keccak pairs that verify a different key's
    /// signature or break one WOTS chain step; the wired tick rejects both.
    #[test]
    fn tooth_wired_tick_rejects_valid_pairs_with_wrong_wiring() {
        let (a, b) = (XmssKey::generate(&[1; 32], 1), XmssKey::generate(&[2; 32], 2));
        let m = [0x33u8; 32];
        let stmt = xmss_stmt(vec![(a.public_key(), m)]);
        let sig_a = a.sign(9, &m);
        let honest_hint = XmssHint::of(&a.public_key(), &m, &sig_a).unwrap();

        // Another key's valid verification of the same message.
        let sig_b = b.sign(9, &m);
        let stmt_b = xmss_stmt(vec![(b.public_key(), m)]);
        let foreign = trace_tick(&stmt_b, &[TickWitness::Xmss(core::slice::from_ref(&sig_b))]).unwrap();
        let unwired = prove_tick_traced(&stmt, &foreign).unwrap();
        assert_eq!(verify_tick(&stmt, &unwired), Ok(()), "the unwired tick cannot see the key swap");
        let hint_b = XmssHint::of(&b.public_key(), &m, &sig_b).unwrap();
        for hint in [honest_hint, hint_b] {
            let wired = prove_wired_tick_traced(&stmt, &[hint], &foreign).unwrap();
            assert!(verify_wired_tick(&stmt, &wired).is_err());
        }

        // Break exactly one WOTS chain step. Its input is still committed with its correct
        // Keccak output, so the unwired check accepts; the descriptor-backed wiring rejects.
        let mut broken = trace_tick(&stmt, &[TickWitness::Xmss(core::slice::from_ref(&sig_a))]).unwrap();
        broken[2][0] ^= 1;
        let unwired = prove_tick_traced(&stmt, &broken).unwrap();
        assert_eq!(verify_tick(&stmt, &unwired), Ok(()));
        let wired = prove_wired_tick_traced(&stmt, &[honest_hint], &broken).unwrap();
        assert!(verify_wired_tick(&stmt, &wired).is_err());

        // And the untouched trace verifies.
        let honest = trace_tick(&stmt, &[TickWitness::Xmss(core::slice::from_ref(&sig_a))]).unwrap();
        let wired = prove_wired_tick_traced(&stmt, &[honest_hint], &honest).unwrap();
        verify_wired_tick(&stmt, &wired).unwrap();
    }

    #[test]
    fn wired_tick_refuses_unwired_members() {
        let pk = crate::sphincs::key_gen(&[4; 32]);
        let stmt = TickStatement { anchor: [0; 50], members: vec![TickMember::Sphincs(vec![(pk, [0; 32])])] };
        assert_eq!(wired_calls(&stmt, &[]), Err(TickError::Unwired { member: 0 }));
    }

    /// A cheating prover with a wrong committed midpoint forges `q` to pass the line checks; the
    /// reduced claim is then false on `C_p` and the midpoint ring-switch opening rejects.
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
