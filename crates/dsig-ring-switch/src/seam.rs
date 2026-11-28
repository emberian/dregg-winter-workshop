//! Seam verifiers tying a ring-switch opening of the prime-field commitment `C_p`
//! ([`WitnessCommitment`]) to binary-field claims on the same bit-vector.
//!
//! A ring-switch opening proves `sum_i b_i * eq_bin(r_bin, i) = v_bin` over `BinExt`, which is
//! exactly the `GF(2^320)` multilinear extension of the committed bit table at `r_bin` (little-endian
//! index, the convention of [`dsig_binfield::poly::mle_eval_bits`]). Two consumers use this:
//!
//! * [`verify_keccak_hvzk_via_ring_switch`] discharges a Keccak-GKR [`BoundaryClaim`]
//!   `(point, value)` on a boundary bit table by a ring-switch opening of `C_p` at `r_bin = point`.
//! * [`verify_dual_committed_seam`] binds `C_p` to an optional packed binary-field commitment
//!   `C_bin` ([`BinCommitment`]): both commitments are absorbed, `r_seam` is squeezed, and both
//!   openings must agree on `v_bin` at `r_seam`. If `C_p` and `C_bin` commit different bit-vectors,
//!   their multilinear extensions differ and agree at the uniformly drawn `r_seam` with probability
//!   at most `log_n / 2^320` (Schwartz-Zippel on a multilinear polynomial in `log_n` variables).
//!   Absorbing `C_bin` before `r_seam` is what makes that bound apply: for `2^log_n > 320` the
//!   vectors `eq_bin(r, i)` are linearly dependent over `GF(2)`, so a prover who sees `r_seam` first
//!   can commit a different bit-vector with the same extension value at `r_seam`.

use dsig_binfield::pcs::{self, BinCommitment, BinPcsError, BinPcsParams, BinPcsProof, BinProverState};
use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::Ext5;
use dsig_field::rng::XofRng;
use dsig_keccak_gkr::{Boundary, BoundaryClaim};

use crate::params::{
    RingSwitchClaim, RingSwitchError, RingSwitchParams, RingSwitchProof, WitnessCommitment,
    WitnessState,
};
use crate::prover::prove_ring_switch;
use crate::verifier::verify_ring_switch;

const C_P_LABEL: &[u8] = b"dsig-rs-seam/c-p";
const C_BIN_LABEL: &[u8] = b"dsig-rs-seam/c-bin";
const V_BIN_LABEL: &[u8] = b"dsig-rs-seam/v-bin";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SeamError {
    /// The boundary claim is on a different Keccak table than the one `C_p` commits.
    BoundaryTable { expected: Boundary, got: Boundary },
    /// The ring-switch claim's `r_bin` is not the boundary claim's point.
    PointMismatch,
    /// The ring-switch claim's `v_bin` is not the boundary claim's value.
    ValueMismatch,
    /// `C_bin`'s parameters do not describe a `log_n`-variable bit table, or the binary opening is
    /// present/absent inconsistently with `C_bin`.
    Shape,
    RingSwitch(RingSwitchError),
    BinPcs(BinPcsError),
}

impl From<RingSwitchError> for SeamError {
    fn from(e: RingSwitchError) -> Self {
        SeamError::RingSwitch(e)
    }
}

/// Unpack `u64` bit words (bit `b` of word `w` is bit-vector index `64 * w + b`) into `{0, 1}`
/// bytes, e.g. a Keccak [`dsig_keccak_gkr::boundary_words`] table into [`crate::commit_bits`] input.
pub fn bits_from_words(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|&w| (0..64).map(move |b| ((w >> b) & 1) as u8)).collect()
}

fn words_from_bits(bits: &[u8]) -> Vec<u64> {
    bits.chunks(64)
        .map(|c| c.iter().enumerate().fold(0u64, |acc, (b, &x)| acc | (u64::from(x & 1) << b)))
        .collect()
}

/// Discharge a Keccak-GKR [`BoundaryClaim`] on `table` by a ring-switch opening of `comm`.
///
/// Accepts iff `boundary.table == table`, `claim.r_bin == boundary.point`,
/// `claim.v_bin == boundary.value`, and `proof` is a valid ring-switch opening of `comm` for
/// `claim` (`claim.r_p, claim.v_p` is the caller's prime-field claim on the same bits). The
/// ring-switch transcript continues `t`, so `t` should be the transcript the GKR verifier used.
pub fn verify_keccak_hvzk_via_ring_switch(
    params: &RingSwitchParams,
    comm: &WitnessCommitment,
    table: Boundary,
    boundary: &BoundaryClaim,
    claim: &RingSwitchClaim,
    proof: &RingSwitchProof,
    t: &mut BinTranscript,
) -> Result<(), SeamError> {
    if boundary.table != table {
        return Err(SeamError::BoundaryTable { expected: table, got: boundary.table });
    }
    if claim.r_bin != boundary.point {
        return Err(SeamError::PointMismatch);
    }
    if claim.v_bin != boundary.value {
        return Err(SeamError::ValueMismatch);
    }
    verify_ring_switch(params, comm, claim, proof, t.inner_mut())?;
    Ok(())
}

/// Opening of `C_p` (ring-switch) and optionally `C_bin` (binary PCS) at the seam point `r_seam`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DualSeamProof {
    /// Claimed `GF(2^320)` extension value of the bit-vector at `r_seam`.
    pub v_bin: BinExt,
    pub ring_switch: RingSwitchProof,
    /// Present iff the seam carries a `C_bin`.
    pub bin_opening: Option<BinPcsProof>,
}

fn absorb_seam_commitments(
    rs_params: &RingSwitchParams,
    c_p: &WitnessCommitment,
    c_bin: Option<(&BinPcsParams, &BinCommitment)>,
    t: &mut BinTranscript,
) -> Result<Vec<BinExt>, SeamError> {
    t.absorb(C_P_LABEL, &c_p.0.to_bytes());
    match c_bin {
        Some((bp, cb)) => {
            if bp.bit_vars != rs_params.log_n {
                return Err(SeamError::Shape);
            }
            t.absorb(C_BIN_LABEL, &[1]);
            t.absorb(C_BIN_LABEL, &bp.descriptor());
            t.absorb_digest(C_BIN_LABEL, &cb.root);
        }
        None => t.absorb(C_BIN_LABEL, &[0]),
    }
    Ok(t.challenge_exts(rs_params.log_n))
}

/// Prove the dual-committed seam for the bits held in `state` (committed as `c_p`) and, if given,
/// the binary commitment in `c_bin` (which must commit the same bits for the proof to verify).
/// Returns `r_seam` and the proof.
pub fn prove_dual_committed_seam(
    rs_params: &RingSwitchParams,
    c_p: &WitnessCommitment,
    state: WitnessState,
    c_bin: Option<(&BinPcsParams, &BinProverState)>,
    r_p: &[Ext5],
    v_p: Ext5,
    rng: &mut XofRng,
    t: &mut BinTranscript,
) -> Result<(Vec<BinExt>, DualSeamProof), SeamError> {
    let r_seam =
        absorb_seam_commitments(rs_params, c_p, c_bin.map(|(bp, st)| (bp, st.commitment())), t)?;
    let words = words_from_bits(&state.bits);
    let v_bin = mle_eval_bits(&words, &r_seam);
    t.absorb_ext(V_BIN_LABEL, &[v_bin]);
    let claim = RingSwitchClaim { r_p: r_p.to_vec(), v_p, r_bin: r_seam.clone(), v_bin };
    let ring_switch = prove_ring_switch(rs_params, c_p, state, &claim, rng, t.inner_mut())?;
    let bin_opening = match c_bin {
        Some((bp, st)) => {
            Some(pcs::open(bp, st, &[(r_seam.clone(), v_bin)], t).map_err(SeamError::BinPcs)?)
        }
        None => None,
    };
    Ok((r_seam, DualSeamProof { v_bin, ring_switch, bin_opening }))
}

/// Verify the dual-committed seam: absorb `C_p`, then `C_bin` (or its absence), squeeze
/// `r_seam in BinExt^log_n`, and check that the ring-switch opening of `c_p` at
/// `(r_p, v_p; r_seam, v_bin)` and (if present) the binary opening of `C_bin` at `(r_seam, v_bin)`
/// both verify. Returns `r_seam`; on success the caller holds the verified claim
/// `b~(r_seam) = proof.v_bin` on both commitments.
pub fn verify_dual_committed_seam(
    rs_params: &RingSwitchParams,
    c_p: &WitnessCommitment,
    c_bin: Option<(&BinPcsParams, &BinCommitment)>,
    r_p: &[Ext5],
    v_p: Ext5,
    proof: &DualSeamProof,
    t: &mut BinTranscript,
) -> Result<Vec<BinExt>, SeamError> {
    if c_bin.is_some() != proof.bin_opening.is_some() {
        return Err(SeamError::Shape);
    }
    let r_seam = absorb_seam_commitments(rs_params, c_p, c_bin, t)?;
    t.absorb_ext(V_BIN_LABEL, &[proof.v_bin]);
    let claim = RingSwitchClaim { r_p: r_p.to_vec(), v_p, r_bin: r_seam.clone(), v_bin: proof.v_bin };
    verify_ring_switch(rs_params, c_p, &claim, &proof.ring_switch, t.inner_mut())?;
    if let (Some((bp, cb)), Some(op)) = (c_bin, &proof.bin_opening) {
        pcs::verify(bp, cb, &[(r_seam.clone(), proof.v_bin)], op, t).map_err(SeamError::BinPcs)?;
    }
    Ok(r_seam)
}
