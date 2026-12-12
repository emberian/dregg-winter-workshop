//! Binary-tower Keccak GKR verifier and committed PCS discharge verifier.

use dsig_binfield::ext::dot;
use dsig_binfield::pcs::{self, BinCommitment, BinPcsError, BinPcsParams};
use dsig_binfield::poly::{eq_table, mle_eval};
use dsig_binfield::{BinExt, BinTarget, BinTranscript};

use crate::layer::{Claim, Shape, iota_shift, layer_shape, verify_layer};
use crate::layout::{ROW_VARS, STATE_BITS, Variant};
use crate::proof::{GkrProof, bottom_rounds, boundary_len};
use crate::prover::{
    BatchCommitProof, LABEL_INPUT_ROUND, LABEL_INPUT_VALUES, bind_params, combine_halves, first_claim, layer_rcs,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Boundary {
    Input,
    Midpoint,
    Output,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryClaim {
    pub table: Boundary,
    pub point: Vec<BinExt>,
    pub value: BinExt,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GkrError {
    InstanceCount,
    ProofShape,
    CommitmentMismatch,
    /// Layer `layer`'s product polynomial does not project to its claim.
    Product { layer: usize },
    /// Layer `layer`'s sum-checks do not end at its sent values.
    Layer { layer: usize },
    /// The input reduction does not end at its sent values.
    Input,
    /// The hiding variant's main sum-check ([`crate::zk`]).
    MainSumcheck { layer: usize },
    /// The hiding variant's wiring sum-check ([`crate::zk`]).
    Wiring { layer: usize },
    Batch,
    Blinding,
    Pcs(BinPcsError),
}

impl core::fmt::Display for GkrError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for GkrError {}

fn check_shape(variant: Variant, log_instances: usize, proof: &GkrProof) -> Result<(), GkrError> {
    let shape = Shape::new(log_instances, variant.mixed());
    let (a, b, c, _) = layer_shape(shape);
    let ok = proof.variant == variant
        && proof.log_instances as usize == log_instances
        && proof.top.len() == boundary_len(variant)
        && proof.layers.len() == variant.gkr_rounds()
        && proof.layers.iter().all(|lp| (lp.product.len(), lp.packs.len(), lp.positions.len()) == (a, b, c))
        && proof.bottom.len() == 2 * bottom_rounds(shape)
        && proof.below.len() == boundary_len(variant);
    if ok { Ok(()) } else { Err(GkrError::ProofShape) }
}

/// Verify a batch of `num_instances` permutations against an explicit `boundary_statement`
/// (absorbed before squeezing the initial GKR point) and return the boundary bit-table claims:
/// `[Output, Input]`, or `[Output, Midpoint, Midpoint, Input]` when checkpointed (the first two
/// at the top point, the last two at the bottom point).
#[must_use = "returned BoundaryClaims must be discharged against the boundary commitments"]
pub fn verify(
    variant: Variant,
    num_instances: usize,
    boundary_statement: &[u8],
    proof: &GkrProof,
    transcript: &mut BinTranscript,
) -> Result<Vec<BoundaryClaim>, GkrError> {
    if !num_instances.is_power_of_two() {
        return Err(GkrError::InstanceCount);
    }
    let log_instances = num_instances.trailing_zeros() as usize;
    check_shape(variant, log_instances, proof)?;
    let mixed = variant.mixed();
    let shape = Shape::new(log_instances, mixed);
    let n = ROW_VARS + log_instances + mixed as usize;

    bind_params(transcript, variant, log_instances, boundary_statement);
    let r0 = transcript.challenge_exts(n);
    transcript.absorb_ext(b"keccak-gkr/top", &proof.top);

    let mut claims = Vec::with_capacity(4);
    if mixed {
        let p = r0[..n - 1].to_vec();
        claims.push(BoundaryClaim { table: Boundary::Output, point: p.clone(), value: proof.top[1] });
        claims.push(BoundaryClaim { table: Boundary::Midpoint, point: p, value: proof.top[0] });
    } else {
        claims.push(BoundaryClaim { table: Boundary::Output, point: r0.clone(), value: proof.top[0] });
    }

    let mut claim = first_claim(&r0, shape, combine_halves(&proof.top, r0[n - 1]));
    for (lp, l) in proof.layers.iter().zip((1..=variant.gkr_rounds()).rev()) {
        claim.value ^= iota_shift(&claim, &layer_rcs(variant, l));
        claim = verify_layer(shape, &claim, lp, transcript).map_err(|bad_product| {
            if bad_product { GkrError::Product { layer: l } } else { GkrError::Layer { layer: l } }
        })?;
    }

    let point = verify_inputs(shape, mixed, &claim, &proof.bottom, &proof.below, transcript)?;
    if mixed {
        claims.push(BoundaryClaim { table: Boundary::Midpoint, point: point.clone(), value: proof.below[1] });
    }
    claims.push(BoundaryClaim { table: Boundary::Input, point, value: proof.below[0] });
    Ok(claims)
}

/// The verifier's side of the input reduction: the point of the `Input` (and `Midpoint`) claim.
fn verify_inputs(
    shape: Shape,
    mixed: bool,
    claim: &Claim,
    rounds: &[BinExt],
    below: &[BinExt],
    t: &mut BinTranscript,
) -> Result<Vec<BinExt>, GkrError> {
    let rest = if mixed { &claim.point[..shape.y_vars - 1] } else { &claim.point[..] };
    let mut value = claim.value;
    let mut rho = Vec::with_capacity(rounds.len() / 2);
    for c in rounds.chunks_exact(2) {
        let (c0, c2) = (c[0], c[1]);
        let c1 = value ^ c2;
        t.absorb_ext(LABEL_INPUT_ROUND, c);
        let x = t.challenge_ext();
        value = c0 ^ x * (c1 ^ x * c2);
        rho.push(x);
    }
    t.absorb_ext(LABEL_INPUT_VALUES, below);
    let h = if mixed { *claim.point.last().expect("segment") } else { BinExt::ONE };
    let w_at = dot(&claim.weights, &eq_table(&rho[..ROW_VARS])[..STATE_BITS]);
    let mu_at = mle_eval(&claim.mu, &rho[ROW_VARS..]);
    if value != w_at * mu_at * combine_halves(below, h) {
        return Err(GkrError::Input);
    }
    Ok(rho.into_iter().chain(rest.iter().copied()).collect())
}

/// Verify a committed `BatchCommitProof` at the mandatory 128-bit QROM (`t = 2^64`) target against
/// the caller-supplied `expected_commitment`.
pub fn verify_committed(
    variant: Variant,
    num_instances: usize,
    expected_commitment: &BinCommitment,
    proof: &BatchCommitProof,
    transcript: &mut BinTranscript,
) -> Result<(), GkrError> {
    verify_committed_with_target(
        variant,
        num_instances,
        BinTarget::Qrom128,
        expected_commitment,
        proof,
        transcript,
    )
}

/// Verify a committed `BatchCommitProof` at an explicit `BinTarget` (`Qrom128` vs `Classical128`),
/// checking `proof.commitment == *expected_commitment` and absorbing both `target` and
/// `expected_commitment.root` before squeezing the first GKR challenge.
pub fn verify_committed_with_target(
    variant: Variant,
    num_instances: usize,
    target: BinTarget,
    expected_commitment: &BinCommitment,
    proof: &BatchCommitProof,
    transcript: &mut BinTranscript,
) -> Result<(), GkrError> {
    verify_committed_with(variant, num_instances, target, expected_commitment, proof, transcript, |_| Ok(Vec::new()))
}

/// Verifier of [`crate::prove_committed_with`]: after the GKR, `extra(transcript)` replays the
/// extra protocol on the GKR transcript and returns its claims `(z, table~(z))` on the committed
/// `Input || Output` table; the single `BinPcs` opening must then prove
/// `[Output, Input, extra...]` together.
pub fn verify_committed_with<E: From<GkrError>>(
    variant: Variant,
    num_instances: usize,
    target: BinTarget,
    expected_commitment: &BinCommitment,
    proof: &BatchCommitProof,
    transcript: &mut BinTranscript,
    extra: impl FnOnce(&mut BinTranscript) -> Result<Vec<(Vec<BinExt>, BinExt)>, E>,
) -> Result<(), E> {
    if variant.mixed() {
        return Err(GkrError::ProofShape.into());
    }
    if !num_instances.is_power_of_two() {
        return Err(GkrError::InstanceCount.into());
    }
    if proof.commitment != *expected_commitment {
        return Err(GkrError::CommitmentMismatch.into());
    }
    let log_b = num_instances.trailing_zeros() as usize;
    let bit_vars = ROW_VARS + log_b + 1;
    let pcs_params = BinPcsParams::for_target(bit_vars, target).map_err(GkrError::Pcs)?;

    transcript.absorb_small(b"keccak-bin-gkr/target", &[target.transcript_tag()]);
    let claims = verify(variant, num_instances, &expected_commitment.root, &proof.gkr, transcript)?;
    debug_assert_eq!(claims.len(), 2);
    // In `stacked_boundary_words(inputs, outputs)`, top bit `0` = `Input`, `1` = `Output`.
    let mut out_pt = claims[0].point.clone();
    out_pt.push(BinExt::ONE);
    let mut in_pt = claims[1].point.clone();
    in_pt.push(BinExt::ZERO);
    let mut pcs_claims = vec![(out_pt, claims[0].value), (in_pt, claims[1].value)];
    let more = extra(transcript)?;
    if more.iter().any(|(z, _)| z.len() != bit_vars) {
        return Err(GkrError::Pcs(BinPcsError::Claims).into());
    }
    pcs_claims.extend(more);
    pcs::verify(&pcs_params, expected_commitment, &pcs_claims, &proof.pcs, transcript)
        .map_err(|e| GkrError::Pcs(e).into())
}
