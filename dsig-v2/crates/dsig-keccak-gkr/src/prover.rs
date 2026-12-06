//! Binary-tower Keccak GKR prover, plus full committed proving (`prove_committed`) discharging
//! the stacked `Input || Output` bit table via [`dsig_binfield::pcs`].

use dsig_binfield::pcs::{self, BinCommitment, BinPcsError, BinPcsParams, BinPcsProof};
use dsig_binfield::poly::{eq_table, mle_eval};
use dsig_binfield::{BinExt, BinTarget, BinTranscript};
use dsig_field::keccak::State;

use crate::layers::ChiGate;
use crate::layout::{ROW_VARS, Trace, Variant, stacked_boundary_words};
use crate::proof::{GkrProof, LayerProof};
use crate::sumcheck::{fold_instances_bitsliced, prove_main, prove_wiring};
use crate::verifier::{Boundary, BoundaryClaim};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryStates {
    pub outputs: Vec<State>,
    pub midpoints: Vec<State>,
    /// Evaluation point at the top boundary table (`ROW_VARS + log2(instances)` variables).
    pub top_point: Vec<BinExt>,
    /// Evaluation point at the bottom boundary table (`ROW_VARS + log2(instances)` variables).
    pub bottom_point: Vec<BinExt>,
    /// Boundary multilinear claims in the exact order returned by [`crate::verify`], so callers
    /// do not need to replay the GKR verifier inside the prover.
    pub claims: Vec<BoundaryClaim>,
}

/// Complete self-contained Keccak batch proof with committed `Input || Output` boundary PCS.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchCommitProof {
    pub commitment: BinCommitment,
    pub gkr: GkrProof,
    pub pcs: BinPcsProof,
}

impl BatchCommitProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        let gkr_bytes = self.gkr.to_bytes();
        let pcs_bytes = self.pcs.to_bytes();
        let mut out = Vec::with_capacity(50 + 8 + gkr_bytes.len() + pcs_bytes.len());
        out.extend_from_slice(&self.commitment.root);
        out.extend_from_slice(&(gkr_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(&gkr_bytes);
        out.extend_from_slice(&(pcs_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(&pcs_bytes);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < 58 {
            return None;
        }
        let root: [u8; 50] = bytes[..50].try_into().ok()?;
        let gkr_len = u32::from_le_bytes(bytes[50..54].try_into().ok()?) as usize;
        let gkr_end = 54usize.checked_add(gkr_len)?;
        let pcs_start = gkr_end.checked_add(4)?;
        if pcs_start > bytes.len() {
            return None;
        }
        let gkr = GkrProof::from_bytes(&bytes[54..gkr_end])?;
        let pcs_len = u32::from_le_bytes(bytes[gkr_end..pcs_start].try_into().ok()?) as usize;
        if pcs_start.checked_add(pcs_len)? != bytes.len() {
            return None;
        }
        let pcs = BinPcsProof::from_bytes(&bytes[pcs_start..])?;
        Some(Self { commitment: BinCommitment { root }, gkr, pcs })
    }
}

pub(crate) fn bind_params(
    t: &mut BinTranscript,
    variant: Variant,
    log_instances: usize,
    boundary_statement: &[u8],
) {
    t.absorb(b"keccak-bin-gkr/params", &[variant.tag(), log_instances as u8]);
    t.absorb(b"keccak-bin-gkr/statement-boundary", boundary_statement);
}

pub(crate) fn combine_halves(values: &[BinExt], h: BinExt) -> BinExt {
    match values {
        [v] => *v,
        [lo, hi] => *lo ^ (h * (*lo ^ *hi)),
        _ => unreachable!(),
    }
}

pub(crate) fn combine_claims(finals: &[BinExt; 3], gamma: BinExt) -> BinExt {
    finals[0] ^ (gamma * (finals[1] ^ (gamma * finals[2])))
}

/// Prove `Keccak-p` on `inputs` (`inputs.len()` a power of two), absorbing `boundary_statement`
/// (commitments to the boundary tables) before squeezing the initial GKR point, and reducing to
/// boundary multilinear claims.
pub fn prove(
    variant: Variant,
    boundary_statement: &[u8],
    inputs: &[State],
    transcript: &mut BinTranscript,
) -> (BoundaryStates, GkrProof) {
    let (trace, outputs, midpoints) = Trace::build(variant, inputs);
    let (proof, raw_top, raw_bottom) = prove_trace_inner(variant, boundary_statement, &trace, transcript);
    let bottom = &proof.layers.last().expect("layers").below;
    let (top_point, bottom_point, claims) = if variant.mixed() {
        let n = raw_top.len();
        let tp = raw_top[..n - 1].to_vec();
        let bp = raw_bottom[..n - 1].to_vec();
        let claims = vec![
            BoundaryClaim { table: Boundary::Output, point: tp.clone(), value: proof.top[1] },
            BoundaryClaim { table: Boundary::Midpoint, point: tp.clone(), value: proof.top[0] },
            BoundaryClaim { table: Boundary::Midpoint, point: bp.clone(), value: bottom[1] },
            BoundaryClaim { table: Boundary::Input, point: bp.clone(), value: bottom[0] },
        ];
        (tp, bp, claims)
    } else {
        let claims = vec![
            BoundaryClaim { table: Boundary::Output, point: raw_top.clone(), value: proof.top[0] },
            BoundaryClaim { table: Boundary::Input, point: raw_bottom.clone(), value: bottom[0] },
        ];
        (raw_top, raw_bottom, claims)
    };
    (BoundaryStates { outputs, midpoints, top_point, bottom_point, claims }, proof)
}

/// Commit `inputs` and `outputs` into one 1-bit-per-bit `TurboSHAKE400` Merkle tree (`BinPcs`),
/// prove the batched Keccak GKR (binding `(target, commitment.root)` before squeezing challenges),
/// and discharge both `Input` and `Output` boundary claims in a single `BinPcs` opening.
pub fn prove_committed(
    variant: Variant,
    inputs: &[State],
    target: BinTarget,
    transcript: &mut BinTranscript,
) -> Result<(Vec<State>, BatchCommitProof), BinPcsError> {
    prove_committed_with(variant, inputs, target, transcript, |_, _, _| Ok((Vec::new(), ())))
        .map(|(outputs, proof, ())| (outputs, proof))
}

/// [`prove_committed`] with further multilinear claims on the same committed table batched into
/// its single `BinPcs` opening.
///
/// After the GKR, `extra(transcript, stacked, outputs)` runs on the GKR transcript with the
/// committed `Input || Output` bit table (`stacked`, the [`stacked_boundary_words`] layout:
/// `ROW_VARS + log2(B)` row-and-instance variables, then the top variable `0 = Input`,
/// `1 = Output`) and returns claims `(z, table~(z))` plus its own proof data. The opening then
/// covers `[Output, Input, extra...]` in that order, so the verifier side
/// ([`crate::verify_committed_with`]) must derive the same claims from the same transcript state.
pub fn prove_committed_with<X, E: From<BinPcsError>>(
    variant: Variant,
    inputs: &[State],
    target: BinTarget,
    transcript: &mut BinTranscript,
    extra: impl FnOnce(&mut BinTranscript, &[u64], &[State]) -> Result<(Vec<(Vec<BinExt>, BinExt)>, X), E>,
) -> Result<(Vec<State>, BatchCommitProof, X), E> {
    assert!(!variant.mixed(), "prove_committed uses direct midpoint-free variants");
    let count = inputs.len();
    let log_b = count.trailing_zeros() as usize;
    let bit_vars = ROW_VARS + log_b + 1;
    let pcs_params = BinPcsParams::new(bit_vars, 2, 3, target)?;

    let (trace, outputs, _) = Trace::build(variant, inputs);
    let stacked = stacked_boundary_words(inputs, &outputs);
    let (commitment, pcs_state) = pcs::commit(&pcs_params, &stacked);
    transcript.absorb(b"keccak-bin-gkr/target", &[(target == BinTarget::Qrom128) as u8]);

    let (gkr, top_point, bottom_point) = prove_trace_inner(variant, &commitment.root, &trace, transcript);
    let out_val = gkr.top[0];
    let in_val = gkr.layers.last().expect("layers").below[0];
    let mut out_pt = top_point;
    out_pt.push(BinExt::ONE);
    let mut in_pt = bottom_point;
    in_pt.push(BinExt::ZERO);
    let mut pcs_claims = vec![(out_pt, out_val), (in_pt, in_val)];
    let (more, x) = extra(transcript, &stacked, &outputs)?;
    if more.iter().any(|(z, _)| z.len() != bit_vars) {
        return Err(BinPcsError::Claims.into());
    }
    pcs_claims.extend(more);
    let pcs = pcs::open(&pcs_params, &pcs_state, &pcs_claims, transcript)?;
    Ok((outputs, BatchCommitProof { commitment, gkr, pcs }, x))
}

#[cfg(test)]
pub(crate) fn prove_trace(
    variant: Variant,
    boundary_statement: &[u8],
    trace: &Trace,
    transcript: &mut BinTranscript,
) -> GkrProof {
    prove_trace_inner(variant, boundary_statement, trace, transcript).0
}

pub(crate) fn prove_trace_inner(
    variant: Variant,
    boundary_statement: &[u8],
    trace: &Trace,
    transcript: &mut BinTranscript,
) -> (GkrProof, Vec<BinExt>, Vec<BinExt>) {
    let total_halves = trace.total_halves;
    let log_halves = total_halves.trailing_zeros() as usize;
    let log_instances = log_halves - variant.mixed() as usize;
    let count = 1usize << log_instances;
    let n = ROW_VARS + log_halves;
    let mixed = variant.mixed();
    let rounds = trace.rounds;

    bind_params(transcript, variant, log_instances, boundary_statement);
    let r0 = transcript.challenge_exts(n);
    let eval_at = |layer: usize, start: usize, len: usize, pt: &[BinExt]| -> BinExt {
        let v = fold_instances_bitsliced(trace, layer, start, len, &pt[ROW_VARS..]);
        mle_eval(&v, &pt[..ROW_VARS])
    };
    let top = if mixed {
        let p = &r0[..n - 1];
        vec![eval_at(rounds, 0, count, p), eval_at(rounds, count, count, p)]
    } else {
        vec![eval_at(rounds, 0, count, &r0)]
    };
    transcript.absorb_ext(b"keccak-gkr/top", &top);
    let mut claim = if mixed { combine_halves(&top, r0[n - 1]) } else { top[0] };
    let top_point = r0.clone();
    let mut point = r0;

    let mut layers = Vec::with_capacity(rounds);
    for l in (1..=rounds).rev() {
        let (rx, rb) = point.split_at(ROW_VARS);
        let ej_r = eq_table(rx);
        let hi_fixed = variant == Variant::TurboShake12;
        let round_in_half = l - 1;
        let iota = if variant == Variant::Keccak24 {
            // Direct 24-round pass uses `RC[l - 1]`.
            let mut v = dsig_field::keccak::RC[l - 1];
            let mut s = BinExt::ZERO;
            while v != 0 {
                s ^= ej_r[v.trailing_zeros() as usize];
                v &= v - 1;
            }
            s
        } else {
            ChiGate::iota_eval(round_in_half, mixed, hi_fixed, &ej_r, rb)
        };
        let chi_claim = claim ^ iota;

        let mut main = Vec::with_capacity(2 * n);
        let (rho_x, rho_b, finals) = prove_main(trace, l, rx, rb, chi_claim, transcript, &mut main);
        transcript.absorb_ext(b"keccak-gkr/finals", &finals);
        let gamma = transcript.challenge_ext();
        let wclaim = combine_claims(&finals, gamma);

        let ej_rho = eq_table(&rho_x);
        let k_vec = ChiGate::wiring_vector(&ej_rho, gamma);
        let (v_vec, parts) = if l == 1 && mixed {
            let (rb_lo, h) = (&rho_b[..rho_b.len() - 1], rho_b[rho_b.len() - 1]);
            let first = fold_instances_bitsliced(trace, 0, 0, count, rb_lo);
            let second = fold_instances_bitsliced(trace, 0, count, count, rb_lo);
            let comb = first.iter().zip(&second).map(|(&x, &y)| x ^ (h * (x ^ y))).collect();
            (comb, Some((first, second)))
        } else {
            (fold_instances_bitsliced(trace, l - 1, 0, total_halves, &rho_b), None)
        };
        let mut wiring = Vec::with_capacity(2 * ROW_VARS);
        let (ru, val_below) = prove_wiring(k_vec, v_vec, wclaim, transcript, &mut wiring);
        let below = match parts {
            Some((first, second)) => vec![mle_eval(&first, &ru), mle_eval(&second, &ru)],
            None => vec![val_below],
        };
        transcript.absorb_ext(b"keccak-gkr/below", &below);
        point = ru.into_iter().chain(rho_b).collect();
        claim = val_below;
        layers.push(LayerProof { main, finals, wiring, below });
    }
    (GkrProof { variant, log_instances: log_instances as u8, top, layers }, top_point, point)
}
