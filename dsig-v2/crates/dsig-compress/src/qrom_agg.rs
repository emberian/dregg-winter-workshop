//! Envelope B of `QromBatchSigAggregator`: compact `SecurityTier::Standard128` (`beta = 499`,
//! `delta_0 <= 1.003409`, `128.2`-bit quantum Core-SVP) `Ring71` + `FastBool` and `LaBinius71`
//! (`R_243 -> Ring71 OuterLab`) outer lattice wraps for pure-`TurboSHAKE256` `JortsTurboShake`
//! batches (`128..=1,024` signatures), `leanXMSS` batches, and general-`(t, N)` committee quorums.
//!
//! * **128-bit post-quantum lattice security**: strictly enforces [`SecurityTier::Standard128`]
//!   (`delta_0 <= 1.003409`, `beta = 499`, `145.7`-bit classical / `128.2`-bit quantum Core-SVP),
//!   cutting outer opening size by `> 3.4x` vs `BinPcs` `Qrom128` (`~98.9–112.9 KiB` outer at full
//!   `Standard128`, vs `< 64 KiB` under `Everyday80`).
//! * **Zero Poseidon/Poseidon2**: wraps 12-round `Variant::TurboShake12` (`0x1F`) GKR + Lean-pinned
//!   `wots_merkle_wiring` sumcheck for `JortsTurboShake` (and 24-round `Variant::Keccak24` for
//!   `leanXMSS`).
//! * **Single-proof up to `512` signatures, sharded up to `1,024`**: `128..=512` `JortsTurboShake`
//!   signatures (`87` perms/sig -> `2^{14}..=2^{16}` padded perms -> `bit_vars = 26..=28`) fit in
//!   ONE single `Standard128` `Ring71` proof; `513..=1,024` signatures shard deterministically into
//!   two `<= 512`-sig `Standard128` proofs bound to the same `anchor`.

use dsig_agg::leanxmss as agg_leanxmss;
use dsig_agg::qrom_agg::{
    AnonymousQuorumStatement, AnonymousQuorumWitnessEntry, JortsBatchStatement, JortsHint,
    JortsSignature, QromAggError, anonymous_quorum_circuit, anonymous_quorum_pub_io,
    fill_anonymous_quorum_witness, trace_jorts_batch, turboshake_hash32,
};
use dsig_agg::wiring::{self, WiringError, WiringProof};
use dsig_binfield::{BIN_EXT_BYTES, BinExt};
use dsig_field::keccak::{RC, State, round};
use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_keccak_gkr::{Boundary, GkrError, GkrProof, Variant, stacked_boundary_words};
use dsig_lattice_pcs::ring71::SecurityTier;
use dsig_slab::layout::Layout;
use dsig_slab::word_ops::WordOpsError;

use crate::labinius71::{
    LaBinius71Error, SlabLaBinius71Params, SlabLaBinius71Proof,
    SlabLaBinius71Prover, SlabLaBinius71Verifier, SlabLaBinius71ZkParams,
};
use crate::slab_circuit_slbz::{
    SlabCircuitSlbzError, SlabCircuitSlbzProof, prove_slab_circuit_slbz_v2, slab_circuit_slbz_params,
    verify_slab_circuit_slbz_v2,
};
use crate::wrap::{
    WrapError, WrapParams, WrappedProof, prove_wrapped, verify_wrapped,
};

/// Maximum `JortsTurboShake` signatures fitting in ONE `Ring71` `bit_vars <= 28` commitment
/// (`512 * 87 = 44,544 <= 2^16 = 65,536` perms -> `bit_vars = 12 + 16 = 28`).
pub const JORTS_SINGLE_WRAP_MAX_SIGS: usize = 512;

/// Minimum bridge slice split (`l2 = 0`, `320` blinded counts = `1.40 KiB`) minimizing outer wrap
/// bytes at `Standard128` (`112.9 KiB` outer for `128` `JortsTurboShake` sigs, `3.4x` smaller than `BinPcs`).
pub const STANDARD128_BRIDGE_L2: usize = 0;


#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QromWrapError {
    Agg(QromAggError),
    Params,
    TierDowngrade,
    Wiring(WiringError),
    Wrap(WrapError),
    Gkr(GkrError),
    LaBinius71(LaBinius71Error),
    WordOps(WordOpsError),
    ShardMismatch,
    Slbz(SlabCircuitSlbzError),
}

impl From<SlabCircuitSlbzError> for QromWrapError {
    fn from(e: SlabCircuitSlbzError) -> Self {
        Self::Slbz(e)
    }
}

impl From<GkrError> for QromWrapError {
    fn from(e: GkrError) -> Self {
        Self::Gkr(e)
    }
}

impl From<LaBinius71Error> for QromWrapError {
    fn from(e: LaBinius71Error) -> Self {
        Self::LaBinius71(e)
    }
}

impl From<QromAggError> for QromWrapError {
    fn from(e: QromAggError) -> Self {
        Self::Agg(e)
    }
}

impl From<WiringError> for QromWrapError {
    fn from(e: WiringError) -> Self {
        Self::Wiring(e)
    }
}

impl From<WrapError> for QromWrapError {
    fn from(e: WrapError) -> Self {
        Self::Wrap(e)
    }
}

impl From<WordOpsError> for QromWrapError {
    fn from(e: WordOpsError) -> Self {
        Self::WordOps(e)
    }
}

/// Byte breakdown of a single [`QromStandard128WrapProof`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QromWrapBytes {
    pub hints: usize,
    pub wiring: usize,
    pub root: usize,
    pub gkr: usize,
    pub batch: usize,
    pub bridge: usize,
    pub opening: usize,
}

impl QromWrapBytes {
    /// Outer `Ring71` `Standard128` + `FastBool` commitment/batch/bridge/opening bytes (replacing `BinPcs`).
    pub fn outer(&self) -> usize {
        self.root + self.batch + self.bridge + self.opening
    }

    /// Total proof bytes including 12-round GKR, sponge wiring, and hints.
    pub fn total(&self) -> usize {
        self.hints + self.wiring + self.root + self.gkr + self.batch + self.bridge + self.opening
    }

    /// Total succinct proof bytes excluding per-signature public hints (`gkr + wiring + outer`).
    pub fn succinct_core(&self) -> usize {
        self.wiring + self.gkr + self.outer()
    }
}

/// Envelope B: single `Standard128` `Ring71` + `FastBool` lattice-wrapped `JortsTurboShake`
/// (`Variant::TurboShake12`) validator batch proof (`1..=512` signatures).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QromStandard128WrapProof {
    pub hints: Vec<JortsHint>,
    pub wiring: WiringProof,
    pub proof: WrappedProof,
}

/// Build `SecurityTier::Standard128` (`128.2`-bit quantum Core-SVP, `FastBool`, `l2 = 0`) wrap
/// parameters for a `JortsBatchStatement` (`<= 512` signatures).
pub fn jorts_standard128_params_for(stmt: &JortsBatchStatement) -> Option<WrapParams> {
    if stmt.claims.is_empty() || stmt.claims.len() > JORTS_SINGLE_WRAP_MAX_SIGS {
        return None;
    }
    WrapParams::for_variant_with_tier(
        Variant::TurboShake12,
        stmt.padded_permutations(),
        STANDARD128_BRIDGE_L2,
        SecurityTier::Standard128,
    )
}

/// Build `SecurityTier::Standard128` (`128.2`-bit quantum Core-SVP, `FastBool`, `l2 = 0`) wrap
/// parameters for a `leanXMSS` (`Variant::Keccak24`) [`agg_leanxmss::AggregateStatement`].
pub fn leanxmss_standard128_params_for(stmt: &agg_leanxmss::AggregateStatement) -> Option<WrapParams> {
    WrapParams::for_variant_with_tier(
        Variant::Keccak24,
        stmt.padded_permutations(),
        STANDARD128_BRIDGE_L2,
        SecurityTier::Standard128,
    )
}

fn check_jorts_std128_params(params: &WrapParams, stmt: &JortsBatchStatement) -> Result<(), QromWrapError> {
    if params.tier() != SecurityTier::Standard128 {
        return Err(QromWrapError::TierDowngrade);
    }
    if params.variant != Variant::TurboShake12 || params.instances != stmt.padded_permutations() {
        return Err(QromWrapError::Params);
    }
    Ok(())
}

impl QromStandard128WrapProof {
    pub fn bytes(&self, params: &WrapParams) -> QromWrapBytes {
        let p = self.proof.bytes(params);
        QromWrapBytes {
            hints: JortsHint::BYTES * self.hints.len(),
            wiring: self.wiring.byte_len(),
            root: p.root,
            gkr: p.gkr,
            batch: p.batch,
            bridge: p.bridge,
            opening: p.opening,
        }
    }

    pub fn to_bytes(&self, params: &WrapParams) -> Vec<u8> {
        let mut out = Vec::with_capacity(20 + self.bytes(params).total());
        out.extend_from_slice(b"QSW1");
        let put = |buf: &mut Vec<u8>, v: usize| buf.extend_from_slice(&(v as u32).to_le_bytes());
        put(&mut out, self.hints.len());
        for h in &self.hints {
            out.extend_from_slice(&h.to_bytes());
        }
        put(&mut out, self.wiring.hi_rounds.len());
        put(&mut out, self.wiring.family_evals.len());
        put(&mut out, self.wiring.lo_rounds.len());
        for p in &self.wiring.hi_rounds {
            out.extend_from_slice(&p[0].to_bytes());
            out.extend_from_slice(&p[1].to_bytes());
        }
        for e in &self.wiring.family_evals {
            out.extend_from_slice(&e.to_bytes());
        }
        for p in &self.wiring.lo_rounds {
            out.extend_from_slice(&p[0].to_bytes());
            out.extend_from_slice(&p[1].to_bytes());
        }
        out.extend_from_slice(&self.wiring.table_eval.to_bytes());
        out.extend_from_slice(&self.proof.to_bytes(params));
        out
    }

    pub fn from_bytes(params: &WrapParams, bytes: &[u8]) -> Option<Self> {
        let mut rest = bytes;
        fn take<'a>(rest: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
            let (h, t) = rest.split_at_checked(n)?;
            *rest = t;
            Some(h)
        }
        fn count(rest: &mut &[u8]) -> Option<usize> {
            Some(u32::from_le_bytes(take(rest, 4)?.try_into().unwrap()) as usize)
        }
        fn ext(rest: &mut &[u8]) -> Option<BinExt> {
            Some(BinExt::from_bytes(take(rest, BIN_EXT_BYTES)?.try_into().unwrap()))
        }
        if take(&mut rest, 4)? != b"QSW1" {
            return None;
        }
        let n_hints = count(&mut rest)?;
        let raw_hints = take(&mut rest, n_hints.checked_mul(JortsHint::BYTES)?)?;
        let hints = raw_hints
            .chunks_exact(JortsHint::BYTES)
            .map(|c| JortsHint::from_bytes(c.try_into().unwrap()))
            .collect();
        let (hi, fams, lo) = (count(&mut rest)?, count(&mut rest)?, count(&mut rest)?);
        let mut hi_rounds = Vec::with_capacity(hi.min(64));
        for _ in 0..hi {
            hi_rounds.push([ext(&mut rest)?, ext(&mut rest)?]);
        }
        let mut family_evals = Vec::with_capacity(fams.min(4096));
        for _ in 0..fams {
            family_evals.push(ext(&mut rest)?);
        }
        let mut lo_rounds = Vec::with_capacity(lo.min(32));
        for _ in 0..lo {
            lo_rounds.push([ext(&mut rest)?, ext(&mut rest)?]);
        }
        let table_eval = ext(&mut rest)?;
        let proof = WrappedProof::from_bytes(params, GkrProof::encoded_len(params.variant, params.instances), rest)?;
        Some(Self { hints, wiring: WiringProof { hi_rounds, family_evals, lo_rounds, table_eval }, proof })
    }
}

/// Prove a `1..=512`-signature `JortsTurboShake` batch under Envelope B (`Standard128` `Ring71` + `FastBool`).
pub fn prove_jorts_standard128_wrapped(
    params: &WrapParams,
    stmt: &JortsBatchStatement,
    signatures: &[JortsSignature],
) -> Result<QromStandard128WrapProof, QromWrapError> {
    check_jorts_std128_params(params, stmt)?;
    let (hints, inputs) = trace_jorts_batch(stmt, signatures)?;
    prove_jorts_standard128_wrapped_traced(params, stmt, hints, &inputs)
}

/// [`prove_jorts_standard128_wrapped`] from pre-traced `(hints, inputs)`.
pub fn prove_jorts_standard128_wrapped_traced(
    params: &WrapParams,
    stmt: &JortsBatchStatement,
    hints: Vec<JortsHint>,
    inputs: &[State],
) -> Result<QromStandard128WrapProof, QromWrapError> {
    check_jorts_std128_params(params, stmt)?;
    if inputs.len() != params.instances {
        return Err(QromWrapError::Params);
    }
    let calls = stmt.calls(&hints)?;
    let mut t = stmt.transcript(&hints);
    let (_, proof, wiring) = prove_wrapped(params, Variant::TurboShake12, inputs, &mut t, |t, words, _| {
        let (w, claim) = wiring::prove_turboshake(&calls, words, params.instances, 0x1F, t)?;
        Ok::<_, QromWrapError>((vec![claim], w))
    })?;
    Ok(QromStandard128WrapProof { hints, wiring, proof })
}

/// Verify an Envelope B `Standard128` `Ring71` + `FastBool` `JortsTurboShake` batch proof.
pub fn verify_jorts_standard128_wrapped(
    params: &WrapParams,
    stmt: &JortsBatchStatement,
    proof: &QromStandard128WrapProof,
) -> Result<(), QromWrapError> {
    check_jorts_std128_params(params, stmt)?;
    let calls = stmt.calls(&proof.hints)?;
    let mut t = stmt.transcript(&proof.hints);
    verify_wrapped(params, Variant::TurboShake12, &proof.proof, &mut t, |t| {
        Ok::<_, QromWrapError>(vec![wiring::verify_turboshake(&calls, params.instances, &proof.wiring, 0x1F, t)?])
    })
}

// -------------------------------------------------------------------------------------------------
// Sharded Envelope B for up to `1,024` Signatures (`<= 2` Standard128 `Ring71` Shards)
// -------------------------------------------------------------------------------------------------

/// Sharded Envelope B proof covering `1..=1,024` `JortsTurboShake` signatures (`1` shard for
/// `<= 512` sigs, `2` shards for `513..=1,024` sigs), each at `SecurityTier::Standard128`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QromStandard128ShardedProof {
    pub shards: Vec<QromStandard128WrapProof>,
}

fn shard_statements(stmt: &JortsBatchStatement) -> Result<Vec<JortsBatchStatement>, QromWrapError> {
    stmt.check()?;
    let n_shards = stmt.claims.len().div_ceil(JORTS_SINGLE_WRAP_MAX_SIGS);
    let mut out = Vec::with_capacity(n_shards);
    for (s_idx, chunk) in stmt.claims.chunks(JORTS_SINGLE_WRAP_MAX_SIGS).enumerate() {
        let anchor = if n_shards == 1 {
            stmt.anchor
        } else {
            turboshake_hash32(&[
                b"dsig-compress/qrom-std128-shard/v1",
                &stmt.anchor,
                &(s_idx as u32).to_le_bytes(),
                &(n_shards as u32).to_le_bytes(),
            ])
        };
        out.push(JortsBatchStatement { anchor, claims: chunk.to_vec() });
    }
    Ok(out)
}

impl QromStandard128ShardedProof {
    pub fn total_bytes(&self, stmt: &JortsBatchStatement) -> Result<usize, QromWrapError> {
        let subs = shard_statements(stmt)?;
        if subs.len() != self.shards.len() {
            return Err(QromWrapError::ShardMismatch);
        }
        let mut total = 0usize;
        for (sub, pf) in subs.iter().zip(&self.shards) {
            let params = jorts_standard128_params_for(sub).ok_or(QromWrapError::Params)?;
            total += pf.bytes(&params).total();
        }
        Ok(total)
    }
}

/// Prove `1..=1,024` `JortsTurboShake` signatures under `Standard128` `Ring71` + `FastBool`.
pub fn prove_jorts_standard128_batch(
    stmt: &JortsBatchStatement,
    signatures: &[JortsSignature],
) -> Result<QromStandard128ShardedProof, QromWrapError> {
    let subs = shard_statements(stmt)?;
    if signatures.len() != stmt.claims.len() {
        return Err(QromWrapError::Agg(QromAggError::WitnessMismatch));
    }
    let mut shards = Vec::with_capacity(subs.len());
    for (sub, sig_chunk) in subs.iter().zip(signatures.chunks(JORTS_SINGLE_WRAP_MAX_SIGS)) {
        let params = jorts_standard128_params_for(sub).ok_or(QromWrapError::Params)?;
        shards.push(prove_jorts_standard128_wrapped(&params, sub, sig_chunk)?);
    }
    Ok(QromStandard128ShardedProof { shards })
}

/// Verify a `1..=1,024`-signature `Standard128` `Ring71` + `FastBool` batch proof.
pub fn verify_jorts_standard128_batch(
    stmt: &JortsBatchStatement,
    proof: &QromStandard128ShardedProof,
) -> Result<(), QromWrapError> {
    let subs = shard_statements(stmt)?;
    if subs.len() != proof.shards.len() {
        return Err(QromWrapError::ShardMismatch);
    }
    for (sub, pf) in subs.iter().zip(&proof.shards) {
        let params = jorts_standard128_params_for(sub).ok_or(QromWrapError::Params)?;
        verify_jorts_standard128_wrapped(&params, sub, pf)?;
    }
    Ok(())
}

// -------------------------------------------------------------------------------------------------
// Compact hiding `Standard128` `SLBZ` v2 wrap of the general-`(t, N)` committee quorum circuit
// -------------------------------------------------------------------------------------------------

/// Lattice-wrapped general-`(t, N)` committee quorum proof over [`AnonymousQuorumStatement`]:
/// the pinned Lean quorum circuit (`dsig_agg::qrom_agg::anonymous_quorum_circuit`) proved in zero
/// knowledge under `SLBZ` v2 (`Ring243` Tier-0 + `Ring71` `LNP-Lite` + `OuterLab`). The signer
/// subset is a private witness, so this wrap goes through the hiding prover only.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompactQuorumSlbzProof {
    pub proof: SlabCircuitSlbzProof,
}

impl CompactQuorumSlbzProof {
    pub fn total_bytes(&self, params: &SlabLaBinius71ZkParams) -> usize {
        self.proof.byte_len(params)
    }
}

/// The `Standard128` `SLBZ` v2 parameters of the quorum circuit for `stmt`.
pub fn compact_quorum_slbz_standard128_params(
    stmt: &AnonymousQuorumStatement,
) -> Result<SlabLaBinius71ZkParams, QromWrapError> {
    let pub_io = anonymous_quorum_pub_io(stmt)?;
    let circuit = anonymous_quorum_circuit(stmt.threshold_t)?;
    Ok(slab_circuit_slbz_params(&circuit, &pub_io, SecurityTier::Standard128)?)
}

/// Prove an [`AnonymousQuorumStatement`] (`>= t` distinct valid `JortsTurboShake` committee signers
/// under `committee_root`) in one hiding `Standard128` `SLBZ` v2 proof.
pub fn prove_compact_quorum_slbz_standard128(
    stmt: &AnonymousQuorumStatement,
    witness: &[AnonymousQuorumWitnessEntry],
    rng: &mut XofRng,
) -> Result<CompactQuorumSlbzProof, QromWrapError> {
    let pub_io = anonymous_quorum_pub_io(stmt)?;
    let circuit = anonymous_quorum_circuit(stmt.threshold_t)?;
    let words = fill_anonymous_quorum_witness(stmt, witness)?;
    let proof =
        prove_slab_circuit_slbz_v2(&circuit, &pub_io, &words, &stmt.to_bytes(), SecurityTier::Standard128, rng)?;
    Ok(CompactQuorumSlbzProof { proof })
}

/// Verify a [`CompactQuorumSlbzProof`] strictly enforcing [`SecurityTier::Standard128`].
pub fn verify_compact_quorum_slbz_standard128(
    stmt: &AnonymousQuorumStatement,
    proof: &CompactQuorumSlbzProof,
) -> Result<(), QromWrapError> {
    let pub_io = anonymous_quorum_pub_io(stmt)?;
    let circuit = anonymous_quorum_circuit(stmt.threshold_t)?;
    verify_slab_circuit_slbz_v2(&circuit, &pub_io, &stmt.to_bytes(), SecurityTier::Standard128, &proof.proof)?;
    Ok(())
}

// -------------------------------------------------------------------------------------------------
// Ultra-Compact `Standard128` `LaBinius71` (`R_243 -> Ring71 OuterLab`) Envelopes (`~98.9–109.9 KiB` outer)
// -------------------------------------------------------------------------------------------------

const LABINIUS_BATCH_PROTOCOL: &[u8] = b"dsig-compress/qrom-jorts-labinius71-std128/v1";

/// Ultra-compact `Standard128` (`128.2`-bit quantum Core-SVP, `delta_0 <= 1.003409`, `R_243 -> Ring71
/// OuterLab`, zero `ZeroCheck::Bool`, zero `2^N` parity bridge) batch proof for up to `128`
/// pure-`TurboSHAKE256` `JortsTurboShake` signatures (`bit_vars <= 26`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QromLaBinius71BatchProof {
    pub hints: Vec<JortsHint>,
    pub gkr: GkrProof,
    pub wiring: WiringProof,
    pub labinius: SlabLaBinius71Proof,
}

impl QromLaBinius71BatchProof {
    pub fn outer_bytes(&self, params: &SlabLaBinius71Params) -> usize {
        self.labinius.bytes(params).total()
    }

    pub fn total_bytes(&self, params: &SlabLaBinius71Params) -> usize {
        JortsHint::BYTES * self.hints.len()
            + self.gkr.proof_size_bytes()
            + self.wiring.byte_len()
            + self.labinius.bytes(params).total()
    }
}

/// Prove up to `128` `JortsTurboShake` signatures (`bit_vars <= 26`) under `Standard128`
/// `LaBinius71` (`R_243 -> Ring71 OuterLab`, `109.9 KiB` outer wrap, `206 ms` verify).
pub fn prove_jorts_labinius71_standard128(
    stmt: &JortsBatchStatement,
    signatures: &[JortsSignature],
    rng: &mut XofRng,
) -> Result<(SlabLaBinius71Params, QromLaBinius71BatchProof), QromWrapError> {
    let (hints, inputs) = trace_jorts_batch(stmt, signatures)?;
    let instances = stmt.padded_permutations();
    let bit_vars = dsig_keccak_gkr::ROW_VARS + instances.trailing_zeros() as usize + 1;
    let params = SlabLaBinius71Params::with_tier(bit_vars, SecurityTier::Standard128).ok_or(QromWrapError::Params)?;
    let layout = Layout::new(&[("io", bit_vars)]).map_err(|_| QromWrapError::Params)?;

    let outputs: Vec<State> = par::map_range(inputs.len(), 64, |i| {
        let mut s = inputs[i];
        for &rc in &RC[12..24] {
            round(&mut s, rc);
        }
        s
    });
    let table = stacked_boundary_words(&inputs, &outputs);
    let calls = stmt.calls(&hints)?;
    let mut t = stmt.transcript(&hints);

    let mut prover = SlabLaBinius71Prover::commit(
        params.clone(),
        layout,
        table.clone(),
        LABINIUS_BATCH_PROTOCOL,
        rng,
        &mut t,
    )?;
    let root_wire = prover.root().to_wire_bytes();
    let (states, gkr) = dsig_keccak_gkr::prove(Variant::TurboShake12, &root_wire, &inputs, &mut t);
    let mut claims: Vec<(Vec<BinExt>, BinExt)> = states
        .claims
        .into_iter()
        .map(|c| {
            let mut pt = c.point;
            pt.push(match c.table {
                Boundary::Output => BinExt::ONE,
                Boundary::Input => BinExt::ZERO,
                Boundary::Midpoint => unreachable!(),
            });
            (pt, c.value)
        })
        .collect();
    let (wiring, wclaim) = wiring::prove_turboshake(&calls, &table, instances, 0x1F, &mut t)?;
    claims.push(wclaim);
    prover.push_claims(claims, &mut t);
    let labinius = prover.open(&mut t)?;
    Ok((params, QromLaBinius71BatchProof { hints, gkr, wiring, labinius }))
}

/// Verify a [`QromLaBinius71BatchProof`] strictly enforcing `SecurityTier::Standard128`.
pub fn verify_jorts_labinius71_standard128(
    params: &SlabLaBinius71Params,
    stmt: &JortsBatchStatement,
    proof: &QromLaBinius71BatchProof,
) -> Result<(), QromWrapError> {
    if params.shape.tier != SecurityTier::Standard128 {
        return Err(QromWrapError::TierDowngrade);
    }
    let instances = stmt.padded_permutations();
    let bit_vars = dsig_keccak_gkr::ROW_VARS + instances.trailing_zeros() as usize + 1;
    if params.bit_vars != bit_vars {
        return Err(QromWrapError::Params);
    }
    let layout = Layout::new(&[("io", bit_vars)]).map_err(|_| QromWrapError::Params)?;
    let calls = stmt.calls(&proof.hints)?;
    let mut t = stmt.transcript(&proof.hints);

    let mut verifier = SlabLaBinius71Verifier::new(
        params.clone(),
        layout,
        &proof.labinius.root,
        LABINIUS_BATCH_PROTOCOL,
        &mut t,
    )?;
    let root_wire = verifier.root().to_wire_bytes();
    let gkr_claims = dsig_keccak_gkr::verify(Variant::TurboShake12, instances, &root_wire, &proof.gkr, &mut t)?;
    let mut claims: Vec<(Vec<BinExt>, BinExt)> = gkr_claims
        .into_iter()
        .map(|c| {
            let mut pt = c.point;
            pt.push(match c.table {
                Boundary::Output => BinExt::ONE,
                Boundary::Input => BinExt::ZERO,
                Boundary::Midpoint => return Err(QromWrapError::Params),
            });
            Ok((pt, c.value))
        })
        .collect::<Result<_, QromWrapError>>()?;
    let wclaim = wiring::verify_turboshake(&calls, instances, &proof.wiring, 0x1F, &mut t)?;
    claims.push(wclaim);
    verifier.push_claims(claims, &mut t);
    verifier.finish(&proof.labinius, &mut t)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::time::Instant;

    use dsig_agg::qrom_agg::{
        CommitteeRegistry, JORTS_MAX_LEAVES, JortsKeypair, JortsMessage, JortsPublicKey,
    };

    use super::*;

    fn mk_jorts_batch(count: usize, salt: u64) -> (JortsBatchStatement, Vec<JortsSignature>) {
        let msg = turboshake_hash32(&[b"compress-qrom/msg", &salt.to_le_bytes()]);
        let mut entries: Vec<(JortsPublicKey, JortsMessage, JortsSignature)> = par::map_range(count, 1, |i| {
            let s = turboshake_hash32(&[b"compress-qrom/kp", &salt.to_le_bytes(), &(i as u64).to_le_bytes()]);
            let kp = JortsKeypair::from_seed_at_leaf(s, (i % JORTS_MAX_LEAVES) as u32);
            (kp.public_key(), msg, kp.sign(&msg).expect("fresh single-leaf sign"))
        });
        entries.sort_by(|a, b| (a.0, a.1).cmp(&(b.0, b.1)));
        let stmt = JortsBatchStatement {
            anchor: [0x5A; 32],
            claims: entries.iter().map(|e| (e.0, e.1)).collect(),
        };
        let sigs = entries.into_iter().map(|e| e.2).collect();
        (stmt, sigs)
    }

    #[test]
    fn envelope_b_standard128_ring71_fastbool_and_labinius71_128_sigs_and_tamper() {
        // 128 pure-TurboSHAKE256 JortsTurboShake signatures (`11,136 -> 16,384 = 2^14` perms, `bit_vars = 26`).
        let (stmt, sigs) = mk_jorts_batch(128, 0x128);

        // B1: `SecurityTier::Standard128` `Ring71 + FastBool` outer wrap (`beta = 499`, `128.2`-bit quantum Core-SVP).
        let params = jorts_standard128_params_for(&stmt).expect("Standard128 params for 128 sigs");
        assert_eq!(params.tier(), SecurityTier::Standard128);
        assert_eq!(params.variant, Variant::TurboShake12);
        assert_eq!(params.bit_vars, 26);

        let t0 = Instant::now();
        let proof = prove_jorts_standard128_wrapped(&params, &stmt, &sigs)
            .expect("Envelope B1 128-sig Standard128 Ring71+FastBool prove must succeed");
        let prove_ms = t0.elapsed().as_secs_f64() * 1e3;

        let t1 = Instant::now();
        verify_jorts_standard128_wrapped(&params, &stmt, &proof)
            .expect("Envelope B1 128-sig Standard128 Ring71+FastBool verify must succeed");
        let verify_ms = t1.elapsed().as_secs_f64() * 1e3;

        let b = proof.bytes(&params);
        println!(
            "Envelope B1 Standard128 Ring71+FastBool (128 JortsTurboShake sigs, 2^14 perms, bit_vars=26):\n  outer={} B ({:.2} KiB: root={}, batch={}, bridge={}, opening={})\n  gkr={} B, wiring={} B, hints={} B\n  succinct_core={} B ({:.2} KiB), total={} B ({:.2} KiB), prove={:.1} ms, verify={:.1} ms",
            b.outer(),
            b.outer() as f64 / 1024.0,
            b.root,
            b.batch,
            b.bridge,
            b.opening,
            b.gkr,
            b.wiring,
            b.hints,
            b.succinct_core(),
            b.succinct_core() as f64 / 1024.0,
            b.total(),
            b.total() as f64 / 1024.0,
            prove_ms,
            verify_ms,
        );
        // > 3.4x smaller outer wrap than BinPcs Qrom128 (`387.11 KiB`).
        assert!(b.outer() < 128 * 1024, "Standard128 Ring71+FastBool outer must be < 128 KiB (got {} B)", b.outer());

        // Canonical wire roundtrip check.
        let wire = proof.to_bytes(&params);
        let dec = QromStandard128WrapProof::from_bytes(&params, &wire).expect("wire roundtrip");
        assert_eq!(dec, proof);

        // Reject downgrade to Everyday80 params!
        let ev80 = WrapParams::for_variant_with_tier(
            Variant::TurboShake12,
            stmt.padded_permutations(),
            STANDARD128_BRIDGE_L2,
            SecurityTier::Everyday80,
        )
        .unwrap();
        assert!(matches!(
            verify_jorts_standard128_wrapped(&ev80, &stmt, &proof),
            Err(QromWrapError::TierDowngrade)
        ));

        // Reject forged statement message & forged hint!
        let mut bad_stmt = stmt.clone();
        bad_stmt.claims[0].1[0] ^= 1;
        assert!(verify_jorts_standard128_wrapped(&params, &bad_stmt, &proof).is_err());
        let mut bad_pf = proof;
        bad_pf.hints[0].digest[0] ^= 1;
        assert!(verify_jorts_standard128_wrapped(&params, &stmt, &bad_pf).is_err());

        // B2: `SecurityTier::Standard128` `LaBinius71` (`R_243 -> Ring71 OuterLab`, zero FastBool / zero 2^N bridge!).
        let mut rng = XofRng::from_seed([0xE2; 32]);
        let t2 = Instant::now();
        let (lb_params, lb_proof) = prove_jorts_labinius71_standard128(&stmt, &sigs, &mut rng)
            .expect("Envelope B2 128-sig Standard128 LaBinius71 prove must succeed");
        let lb_prove_ms = t2.elapsed().as_secs_f64() * 1e3;

        let t3 = Instant::now();
        verify_jorts_labinius71_standard128(&lb_params, &stmt, &lb_proof)
            .expect("Envelope B2 128-sig Standard128 LaBinius71 verify must succeed");
        let lb_verify_ms = t3.elapsed().as_secs_f64() * 1e3;

        let lb_outer = lb_proof.outer_bytes(&lb_params);
        let lb_total = lb_proof.total_bytes(&lb_params);
        println!(
            "Envelope B2 Standard128 LaBinius71 (128 JortsTurboShake sigs, bit_vars=26):\n  outer={} B ({:.2} KiB), total={} B ({:.2} KiB), prove={:.1} ms, verify={:.1} ms",
            lb_outer,
            lb_outer as f64 / 1024.0,
            lb_total,
            lb_total as f64 / 1024.0,
            lb_prove_ms,
            lb_verify_ms,
        );
        assert!(
            lb_outer < 120 * 1024 && lb_outer < b.outer(),
            "Standard128 LaBinius71 outer wrap must be < 120 KiB and smaller than Ring71+FastBool (got {lb_outer} B vs {} B)",
            b.outer()
        );
        assert!(verify_jorts_labinius71_standard128(&lb_params, &bad_stmt, &lb_proof).is_err());
    }

    #[test]
    fn compact_quorum_standard128_slbz_4_of_128_and_tamper() {
        let msg = turboshake_hash32(&[b"compact-quorum-ring71-std128"]);
        let pairs: Vec<(JortsPublicKey, JortsSignature)> = par::map_range(128, 1, |i| {
            let s = turboshake_hash32(&[b"compact-quorum/kp", &(i as u64).to_le_bytes()]);
            let kp = JortsKeypair::from_seed_at_leaf(s, i as u32);
            (kp.public_key(), kp.sign(&msg).expect("fresh single-leaf sign"))
        });
        let (pks, sigs): (Vec<_>, Vec<_>) = pairs.into_iter().unzip();
        let dom: [u8; 16] = turboshake_hash32(&[b"compact-quorum/dom"])[..16].try_into().unwrap();
        let reg = CommitteeRegistry::new(dom, pks).unwrap();
        let stmt = AnonymousQuorumStatement {
            anchor: [0x99; 32],
            committee_domain: dom,
            committee_root: reg.committee_root,
            message: msg,
            threshold_t: 4,
            committee_n: 128,
        };
        let witness: Vec<AnonymousQuorumWitnessEntry> = [3usize, 19, 64, 121]
            .into_iter()
            .map(|idx| {
                let mp = reg.member_proof(idx).unwrap();
                AnonymousQuorumWitnessEntry {
                    signer_idx: mp.signer_idx,
                    public_key: mp.public_key,
                    committee_path: mp.path,
                    signature: sigs[idx].clone(),
                }
            })
            .collect();

        let mut rng = XofRng::from_seed([0xD4; 32]);
        let t0 = Instant::now();
        let proof = prove_compact_quorum_slbz_standard128(&stmt, &witness, &mut rng)
            .expect("compact Standard128 SLBZ (4, 128) quorum prove must succeed");
        let prove_ms = t0.elapsed().as_secs_f64() * 1e3;

        let t1 = Instant::now();
        verify_compact_quorum_slbz_standard128(&stmt, &proof)
            .expect("compact Standard128 SLBZ (4, 128) quorum verify must succeed");
        let verify_ms = t1.elapsed().as_secs_f64() * 1e3;

        let params = compact_quorum_slbz_standard128_params(&stmt).unwrap();
        let bytes = proof.proof.bytes(&params);
        println!(
            "Compact (4, 128) Quorum Standard128 SLBZ v2: and={} B, wiring={} B, opening={} B, total={} B ({:.2} KiB), prove={:.1} ms, verify={:.1} ms",
            bytes.and_proof,
            bytes.wiring_proof,
            bytes.slbz_opening,
            bytes.total(),
            bytes.total() as f64 / 1024.0,
            prove_ms,
            verify_ms,
        );
        let wire = proof.proof.to_bytes(&params);
        assert_eq!(SlabCircuitSlbzProof::from_bytes(&params, &wire).as_ref(), Some(&proof.proof));

        // A different root, message or committee size in the statement rejects.
        let mut bad_root = stmt.clone();
        bad_root.committee_root[0] ^= 1;
        assert!(verify_compact_quorum_slbz_standard128(&bad_root, &proof).is_err());
        let mut bad_msg = stmt.clone();
        bad_msg.message[31] ^= 0x80;
        assert!(verify_compact_quorum_slbz_standard128(&bad_msg, &proof).is_err());
        let mut bad_n = stmt.clone();
        bad_n.committee_n = 127;
        assert!(verify_compact_quorum_slbz_standard128(&bad_n, &proof).is_err());
        // An under-quorum witness is refused before proving.
        assert!(matches!(
            prove_compact_quorum_slbz_standard128(&stmt, &witness[..3], &mut rng),
            Err(QromWrapError::Agg(QromAggError::UnderQuorum { have: 3, threshold_t: 4 }))
        ));
    }
}
