//! Binary-tower Keccak GKR prover, plus full committed proving (`prove_committed`) discharging
//! the stacked `Input || Output` bit table via [`dsig_binfield::pcs`].

use dsig_binfield::pcs::{self, BinCommitment, BinPcsError, BinPcsParams, BinPcsProof};
use dsig_binfield::poly::{eq_table, fold, mle_eval};
use dsig_binfield::wire::{COUNT_BYTES, Reader, Writer};
use dsig_binfield::{BIN_DIGEST_BYTES, BinExt, BinTarget, BinTranscript};
use dsig_field::keccak::State;

use dsig_field::keccak::RC;
use dsig_field::par;

use crate::layer::{Claim, GkrChannel, Shape, iota_shift, prove_layer_with};
use crate::layout::{ROW_VARS, ROWS, STATE_BITS, Trace, Variant, stacked_boundary_words};
use crate::proof::GkrProof;
use crate::sumcheck::fold_instances_bitsliced;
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
        let mut w = Writer::with_capacity(BIN_DIGEST_BYTES + 2 * COUNT_BYTES + gkr_bytes.len() + pcs_bytes.len());
        w.digest(&self.commitment.root);
        w.count(gkr_bytes.len());
        w.part(&gkr_bytes);
        w.count(pcs_bytes.len());
        w.part(&pcs_bytes);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let root = r.digest()?;
        let gkr_len = r.count()?;
        let gkr = GkrProof::from_bytes(r.part(gkr_len)?)?;
        let pcs_len = r.count()?;
        if r.remaining() != pcs_len {
            return None;
        }
        let pcs = BinPcsProof::from_bytes(r.rest())?;
        Some(Self { commitment: BinCommitment { root }, gkr, pcs })
    }
}

pub(crate) fn bind_params(
    t: &mut BinTranscript,
    variant: Variant,
    log_instances: usize,
    boundary_statement: &[u8],
) {
    t.absorb_small(b"keccak-bin-gkr/params", &[variant.tag(), log_instances as u8]);
    t.absorb_header(b"keccak-bin-gkr/statement-boundary", boundary_statement);
}

pub(crate) fn combine_halves(values: &[BinExt], h: BinExt) -> BinExt {
    match values {
        [v] => *v,
        [lo, hi] => *lo ^ (h * (*lo ^ *hi)),
        _ => unreachable!(),
    }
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
    let (proof, top_point, bottom_point) = prove_trace_inner(variant, boundary_statement, &trace, transcript);
    let claims = if variant.mixed() {
        vec![
            BoundaryClaim { table: Boundary::Output, point: top_point.clone(), value: proof.top[1] },
            BoundaryClaim { table: Boundary::Midpoint, point: top_point.clone(), value: proof.top[0] },
            BoundaryClaim { table: Boundary::Midpoint, point: bottom_point.clone(), value: proof.below[1] },
            BoundaryClaim { table: Boundary::Input, point: bottom_point.clone(), value: proof.below[0] },
        ]
    } else {
        vec![
            BoundaryClaim { table: Boundary::Output, point: top_point.clone(), value: proof.top[0] },
            BoundaryClaim { table: Boundary::Input, point: bottom_point.clone(), value: proof.below[0] },
        ]
    };
    (BoundaryStates { outputs, midpoints, top_point, bottom_point, claims }, proof)
}

/// Prove `Keccak-p` on `inputs` (`inputs.len()` a power of two) from a caller-bound initial GKR
/// point `r0` over [`GkrChannel`] `ch`. `GkrProof` carries the sent (possibly padded) messages,
/// while `BoundaryStates` carries the true unpadded boundary evaluations.
pub fn prove_with_r0<C: GkrChannel>(
    variant: Variant,
    inputs: &[State],
    r0: &[BinExt],
    ch: &mut C,
) -> (BoundaryStates, GkrProof) {
    let (trace, outputs, midpoints) = Trace::build(variant, inputs);
    let (top_point, bottom_point, claims, proof) = prove_boundaries(variant, &trace, r0, ch, false);
    (BoundaryStates { outputs, midpoints, top_point, bottom_point, claims }, proof)
}

/// Prove a stack of equal-size low (RC 0..12) and high (RC 12..24) halves.
/// `stacked` holds the low inputs followed by the high inputs. Each half has
/// power-of-two length B. Use `Keccak24Checkpointed` with B instances to draw
/// r0 and verify. The four boundary claims, in order, are high output, low
/// output, high input and low input. The two `Midpoint` claims may refer to
/// different tables. Bind their layout before r0 and discharge both, using
/// identical committed words wherever both halves form a full permutation.
#[must_use = "all four boundary claims must be discharged"]
pub fn prove_paired_with_r0<C: GkrChannel>(
    stacked: &[State],
    r0: &[BinExt],
    ch: &mut C,
) -> (Vec<BoundaryClaim>, GkrProof) {
    let trace = Trace::paired(stacked);
    let (_, _, claims, proof) = prove_boundaries(Variant::Keccak24Checkpointed, &trace, r0, ch, false);
    (claims, proof)
}

/// As [`prove_paired_with_r0`], using one bit per pack. Bind the compact tag
/// with [`crate::bind_and_draw_compact_r0`] and verify via [`crate::verify_compact_with_r0`].
#[must_use = "all four boundary claims must be discharged"]
pub fn prove_paired_compact_with_r0<C: GkrChannel>(
    stacked: &[State],
    r0: &[BinExt],
    ch: &mut C,
) -> (Vec<BoundaryClaim>, GkrProof) {
    let trace = Trace::paired(stacked);
    let (_, _, claims, proof) = prove_boundaries(Variant::Keccak24Checkpointed, &trace, r0, ch, true);
    (claims, proof)
}

fn prove_boundaries<C: GkrChannel>(
    variant: Variant,
    trace: &Trace,
    r0: &[BinExt],
    ch: &mut C,
    compact: bool,
) -> (Vec<BinExt>, Vec<BinExt>, Vec<BoundaryClaim>, GkrProof) {
    let (proof, top_point, bottom_point, true_top, true_below) =
        prove_trace_with_r0(variant, trace, r0, ch, compact);
    let claims = if variant.mixed() {
        vec![
            BoundaryClaim { table: Boundary::Output, point: top_point.clone(), value: true_top[1] },
            BoundaryClaim { table: Boundary::Midpoint, point: top_point.clone(), value: true_top[0] },
            BoundaryClaim { table: Boundary::Midpoint, point: bottom_point.clone(), value: true_below[1] },
            BoundaryClaim { table: Boundary::Input, point: bottom_point.clone(), value: true_below[0] },
        ]
    } else {
        vec![
            BoundaryClaim { table: Boundary::Output, point: top_point.clone(), value: true_top[0] },
            BoundaryClaim { table: Boundary::Input, point: bottom_point.clone(), value: true_below[0] },
        ]
    };
    (top_point, bottom_point, claims, proof)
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
    let pcs_params = BinPcsParams::for_target(bit_vars, target)?;

    let (trace, outputs, _) = Trace::build(variant, inputs);
    let stacked = stacked_boundary_words(inputs, &outputs);
    let (commitment, pcs_state) = pcs::commit(&pcs_params, &stacked);
    transcript.absorb_small(b"keccak-bin-gkr/target", &[target.transcript_tag()]);

    let (gkr, top_point, bottom_point) = prove_trace_inner(variant, &commitment.root, &trace, transcript);
    let (out_val, in_val) = (gkr.top[0], gkr.below[0]);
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

/// The round constants of GKR layer `l` (`1..=rounds`): one, or the low and high halves' when
/// checkpointed.
pub fn layer_rcs(variant: Variant, l: usize) -> Vec<u64> {
    if variant.mixed() { vec![RC[l - 1], RC[12 + l - 1]] } else { vec![RC[variant.rc_index(l)]] }
}

/// Prove the GKR on `trace`, returning the proof, the top point (the `Output` and, when
/// checkpointed, `Midpoint` tables' point) and the bottom point (the `Input` and `Midpoint`
/// tables' point).
pub(crate) fn prove_trace_inner(
    variant: Variant,
    boundary_statement: &[u8],
    trace: &Trace,
    transcript: &mut BinTranscript,
) -> (GkrProof, Vec<BinExt>, Vec<BinExt>) {
    let total_halves = trace.total_halves;
    let log_halves = total_halves.trailing_zeros() as usize;
    let mixed = variant.mixed();
    let log_instances = log_halves - mixed as usize;
    let n = ROW_VARS + log_halves;
    bind_params(transcript, variant, log_instances, boundary_statement);
    let r0 = transcript.challenge_exts(n);
    let (proof, top_pt, bot_pt, _, _) = prove_trace_with_r0(variant, trace, &r0, transcript, false);
    (proof, top_pt, bot_pt)
}

#[allow(clippy::type_complexity)]
fn prove_trace_with_r0<C: GkrChannel>(
    variant: Variant,
    trace: &Trace,
    r0: &[BinExt],
    ch: &mut C,
    compact: bool,
) -> (GkrProof, Vec<BinExt>, Vec<BinExt>, Vec<BinExt>, Vec<BinExt>) {
    let total_halves = trace.total_halves;
    let log_halves = total_halves.trailing_zeros() as usize;
    let mixed = variant.mixed();
    let log_instances = log_halves - mixed as usize;
    let count = 1usize << log_instances;
    let n = ROW_VARS + log_halves;
    assert_eq!(r0.len(), n);
    let shape = Shape::for_mode(log_instances, mixed, compact);
    let rounds = trace.rounds;

    let eval_at = |layer: usize, start: usize, len: usize, pt: &[BinExt]| -> BinExt {
        let v = fold_instances_bitsliced(trace, layer, start, len, &pt[ROW_VARS..]);
        mle_eval(&v, &pt[..ROW_VARS])
    };
    let true_top = if mixed {
        let p = &r0[..n - 1];
        vec![eval_at(rounds, 0, count, p), eval_at(rounds, count, count, p)]
    } else {
        vec![eval_at(rounds, 0, count, r0)]
    };
    let sent_top = ch.send(b"keccak-gkr/top", &true_top);
    let top_point = if mixed { r0[..n - 1].to_vec() } else { r0.to_vec() };
    let mut claim = first_claim(r0, shape, combine_halves(&true_top, r0[n - 1]));

    let mut layers = Vec::with_capacity(rounds);
    for l in (1..=rounds).rev() {
        claim.value ^= iota_shift(&claim, &layer_rcs(variant, l));
        let (lp, next) = prove_layer_with(trace, l, shape, &claim, ch);
        layers.push(lp);
        claim = next;
    }
    let (bottom, sent_below, true_below, bottom_point) = prove_inputs_with(trace, shape, mixed, &claim, ch);
    (
        GkrProof { variant, compact, log_instances: log_instances as u8, top: sent_top, layers, bottom, below: sent_below },
        top_point,
        bottom_point,
        true_top,
        true_below,
    )
}

/// The claim the layers start from: the multilinear extension of the top layer at `r0`
/// (positions, places, packs), its value `value`.
pub fn first_claim(r0: &[BinExt], shape: Shape, value: BinExt) -> Claim {
    let p = shape.pack_vars;
    let mut weights = eq_table(&r0[..ROW_VARS]);
    weights.truncate(STATE_BITS);
    Claim { value, mu: eq_table(&r0[ROW_VARS..ROW_VARS + p]), point: r0[ROW_VARS + p..].to_vec(), weights }
}

/// Reduce the claim on the bottom layer (the stacked `Input || Midpoint` halves) to one point:
/// fold the packs at the claim's pack point (the segment apart), then a sum-check over the
/// positions and places of `mu(i) w(j) F(i, j)`. Returns the rounds, the boundary values
/// (`Input`, then `Midpoint` when checkpointed) and the point.
fn prove_inputs_with<C: GkrChannel>(
    trace: &Trace,
    shape: Shape,
    mixed: bool,
    claim: &Claim,
    ch: &mut C,
) -> (Vec<BinExt>, Vec<BinExt>, Vec<BinExt>, Vec<BinExt>) {
    let rest = if mixed { &claim.point[..shape.y_vars - 1] } else { &claim.point[..] };
    let segments = 1 + mixed as usize;
    let tables: Vec<Vec<BinExt>> = (0..segments).map(|seg| pack_fold(trace, shape, seg, rest)).collect();
    let h = if mixed { *claim.point.last().expect("segment") } else { BinExt::ONE };
    let mut f: Vec<BinExt> = match tables.as_slice() {
        [a] => a.clone(),
        [a, b] => a.iter().zip(b).map(|(&x, &y)| x ^ h * (x ^ y)).collect(),
        _ => unreachable!(),
    };
    let mut parts = tables;
    let mut wt = weight_table(&claim.mu, &claim.weights);
    let mut value = claim.value;
    let mut rounds = Vec::with_capacity(2 * (ROW_VARS + shape.pack_vars));
    let mut rho = Vec::with_capacity(ROW_VARS + shape.pack_vars);
    for _ in 0..ROW_VARS + shape.pack_vars {
        let [c0, c2] = dsig_binfield::ext::pair_products_c02(&wt, &f);
        let c1 = value ^ c2;
        let sent = ch.send(LABEL_INPUT_ROUND, &[c0, c2]);
        rounds.extend_from_slice(&sent);
        let x = ch.draw();
        value = c0 ^ x * (c1 ^ x * c2);
        rho.push(x);
        wt = fold(&wt, x);
        f = fold(&f, x);
        for p in parts.iter_mut() {
            *p = fold(p, x);
        }
    }
    let true_below: Vec<BinExt> = parts.iter().map(|p| p[0]).collect();
    debug_assert_eq!(value, wt[0] * f[0], "the input rounds keep the claim");
    let sent_below = ch.send(LABEL_INPUT_VALUES, &true_below);
    let point = rho.into_iter().chain(rest.iter().copied()).collect();
    (rounds, sent_below, true_below, point)
}

pub(crate) const LABEL_INPUT_ROUND: &[u8] = b"keccak-gkr/input";
pub(crate) const LABEL_INPUT_VALUES: &[u8] = b"keccak-gkr/below";

/// `mu(i) w(j)` laid out as the folded table, positions low: entry `i 2048 + j`.
pub(crate) fn weight_table(mu: &[BinExt], weights: &[BinExt]) -> Vec<BinExt> {
    let mut out = vec![BinExt::ZERO; mu.len() * ROWS];
    for (i, &m) in mu.iter().enumerate() {
        dsig_binfield::ext::scale_slice(m, weights, &mut out[i * ROWS..i * ROWS + STATE_BITS]);
    }
    out
}

/// `F[i 2048 + j] = sum_y eq(rest, y) A_0[(seg, y) P + i][j]`: the bottom layer's packs of
/// segment `seg` folded at `rest`.
fn pack_fold(trace: &Trace, shape: Shape, seg: usize, rest: &[BinExt]) -> Vec<BinExt> {
    let pack = shape.pack();
    let eq = eq_table(rest);
    let per_seg = eq.len();
    let mask = if pack == 64 { u64::MAX } else { (1u64 << pack) - 1 };
    let mut out = vec![BinExt::ZERO; pack * ROWS];
    // Positions in chunks, every pack per chunk: the chunks are disjoint columns of `out`.
    let len = 64;
    let cols: Vec<Vec<BinExt>> = par::map_range(STATE_BITS / len, 1, |c| {
        let mut col = vec![BinExt::ZERO; pack * len];
        for (yr, &e) in eq.iter().enumerate() {
            let y = seg * per_seg + yr;
            let bit = y * pack;
            let blk = &trace.blocks[bit / 64][0];
            for p in 0..len {
                let mut v = (blk[c * len + p] >> (bit % 64)) & mask;
                while v != 0 {
                    let i = v.trailing_zeros() as usize;
                    col[i * len + p] ^= e;
                    v &= v - 1;
                }
            }
        }
        col
    });
    for (c, col) in cols.iter().enumerate() {
        for i in 0..pack {
            out[i * ROWS + c * len..i * ROWS + (c + 1) * len].copy_from_slice(&col[i * len..(i + 1) * len]);
        }
    }
    out
}
