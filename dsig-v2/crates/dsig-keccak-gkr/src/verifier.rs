//! Binary-tower Keccak GKR verifier and committed PCS discharge verifier.

use dsig_binfield::pcs::{self, BinCommitment, BinPcsError, BinPcsParams};
use dsig_binfield::poly::eq_table;
use dsig_binfield::{BinExt, BinTarget, BinTranscript};

use crate::layers::ChiGate;
use crate::layout::{ROW_VARS, Variant};
use crate::proof::{GkrProof, layer_shape, top_len};
use crate::prover::{BatchCommitProof, bind_params, combine_claims, combine_halves};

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
    MainSumcheck { layer: usize },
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
    let rounds = variant.gkr_rounds();
    let ok = proof.variant == variant
        && proof.log_instances as usize == log_instances
        && proof.top.len() == top_len(variant)
        && proof.layers.len() == rounds
        && proof.layers.iter().zip((1..=rounds).rev()).all(|(lp, l)| {
            (lp.main.len(), lp.finals.len(), lp.wiring.len(), lp.below.len()) == layer_shape(variant, log_instances, l)
        });
    if ok { Ok(()) } else { Err(GkrError::ProofShape) }
}

/// Verify a batch of `num_instances` permutations against an explicit `boundary_statement`
/// (absorbed before squeezing the initial GKR point) and return the boundary bit-table claims.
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
    let m = variant.log_halves(log_instances);
    let n = ROW_VARS + m;
    let rounds = variant.gkr_rounds();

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

    let mut claim = if mixed { combine_halves(&proof.top, r0[n - 1]) } else { proof.top[0] };
    let mut point = r0;

    for (lp, l) in proof.layers.iter().zip((1..=rounds).rev()) {
        let (rx, rb) = point.split_at(ROW_VARS);
        let ej_r = eq_table(rx);
        let iota = if variant == Variant::Keccak24 {
            let mut v = dsig_field::keccak::RC[l - 1];
            let mut s = BinExt::ZERO;
            while v != 0 {
                s ^= ej_r[v.trailing_zeros() as usize];
                v &= v - 1;
            }
            s
        } else {
            ChiGate::iota_eval(l - 1, mixed, variant == Variant::TurboShake12, &ej_r, rb)
        };
        let mut cur = claim ^ iota;

        // Replay Gruen's degree-2 main sumcheck: `m` instance rounds (`rb`), then `11` row rounds (`rx`).
        let mut rho_b = Vec::with_capacity(m);
        let mut rho_x = Vec::with_capacity(ROW_VARS);
        let mut chunks = lp.main.chunks_exact(2);
        for &r_t in rb {
            let c = chunks.next().unwrap();
            let (c1, c2) = (c[0], c[1]);
            let c0 = cur ^ (r_t * (c1 ^ c2));
            transcript.absorb_ext(b"keccak-gkr/main", c);
            let x = transcript.challenge_ext();
            cur = c0 ^ (x * (c1 ^ (x * c2)));
            rho_b.push(x);
        }
        for &r_t in rx {
            let c = chunks.next().unwrap();
            let (c1, c2) = (c[0], c[1]);
            let c0 = cur ^ (r_t * (c1 ^ c2));
            transcript.absorb_ext(b"keccak-gkr/main", c);
            let x = transcript.challenge_ext();
            cur = c0 ^ (x * (c1 ^ (x * c2)));
            rho_x.push(x);
        }

        transcript.absorb_ext(b"keccak-gkr/finals", &lp.finals);
        if cur != ChiGate::eval(lp.finals[0], lp.finals[1], lp.finals[2]) {
            return Err(GkrError::MainSumcheck { layer: l });
        }

        let gamma = transcript.challenge_ext();
        let mut wclaim = combine_claims(&lp.finals, gamma);
        let mut ru = Vec::with_capacity(ROW_VARS);
        for c in lp.wiring.chunks_exact(2) {
            let (c0, c2) = (c[0], c[1]);
            let c1 = wclaim ^ c2;
            transcript.absorb_ext(b"keccak-gkr/wire", c);
            let x = transcript.challenge_ext();
            wclaim = c0 ^ (x * (c1 ^ (x * c2)));
            ru.push(x);
        }
        transcript.absorb_ext(b"keccak-gkr/below", &lp.below);
        let h = if mixed { rho_b[rho_b.len() - 1] } else { BinExt::ONE };
        let val_below = if l == 1 && mixed { combine_halves(&lp.below, h) } else { lp.below[0] };
        let ej_rho = eq_table(&rho_x);
        let eu = eq_table(&ru);
        if wclaim != ChiGate::wiring_eval(&ej_rho, &eu, gamma) * val_below {
            return Err(GkrError::Wiring { layer: l });
        }
        point = ru.into_iter().chain(rho_b).collect();
        claim = val_below;
    }

    let bottom = &proof.layers[rounds - 1].below;
    if mixed {
        let p = point[..n - 1].to_vec();
        claims.push(BoundaryClaim { table: Boundary::Midpoint, point: p.clone(), value: bottom[1] });
        claims.push(BoundaryClaim { table: Boundary::Input, point: p, value: bottom[0] });
    } else {
        claims.push(BoundaryClaim { table: Boundary::Input, point, value: bottom[0] });
    }
    Ok(claims)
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
    let pcs_params = BinPcsParams::new(bit_vars, 2, 3, target).map_err(GkrError::Pcs)?;

    transcript.absorb(b"keccak-bin-gkr/target", &[(target == BinTarget::Qrom128) as u8]);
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
