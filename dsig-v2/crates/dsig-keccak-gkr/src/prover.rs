//! Binary-tower Keccak GKR prover, plus full committed proving (`prove_committed`) discharging
//! the stacked `Input || Output` bit table via [`dsig_binfield::pcs`].

use dsig_binfield::pcs::{self, BinCommitment, BinPcsError, BinPcsParams, BinPcsProof};
use dsig_binfield::poly::{eq_table, fold, mle_eval};
use dsig_binfield::wire::{COUNT_BYTES, Reader, Writer};
use dsig_binfield::{BIN_DIGEST_BYTES, BinExt, BinTarget, BinTranscript, ChallengeField, Destination};
use dsig_field::keccak::State;

use dsig_field::keccak::RC;
use dsig_field::par;

use crate::field::GkrField;
use crate::layer::{Claim, GkrChannel, Shape, iota_shift, prove_layer_with};
use crate::accel::DeviceTrace;
use crate::layout::{ROW_VARS, ROWS, STATE_BITS, Trace, Variant, stacked_boundary_words, table_instances};
use crate::profile::{Phase, report, time};
use crate::proof::{GkrProof, Mode};
use crate::sumcheck::fold_instances_bitsliced;
use crate::verifier::{BoundaryClaim, boundary_claims};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryStates<E: ChallengeField = BinExt> {
    pub outputs: Vec<State>,
    pub midpoints: Vec<State>,
    /// Evaluation point at the top boundary table (`ROW_VARS + log2(instances)` variables).
    pub top_point: Vec<E>,
    /// Evaluation point at the bottom boundary table (`ROW_VARS + log2(instances)` variables).
    pub bottom_point: Vec<E>,
    /// Boundary multilinear claims in the exact order returned by [`crate::verify`], so callers
    /// do not need to replay the GKR verifier inside the prover.
    pub claims: Vec<BoundaryClaim<E, E>>,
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
        w.digest_at(self.pcs.digest_width, &self.commitment.root);
        w.count(gkr_bytes.len());
        w.part(&gkr_bytes);
        w.count(pcs_bytes.len());
        w.part(&pcs_bytes);
        w.finish()
    }

    /// Digests are `digest_width` bytes, the width of the opening's target
    /// ([`BinTarget::digest_width`]).
    pub fn from_bytes(bytes: &[u8], digest_width: dsig_binfield::merkle::DigestWidth) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let root = r.digest_at(digest_width)?;
        let gkr_len = r.count()?;
        let gkr = GkrProof::from_bytes(r.part(gkr_len)?)?;
        let pcs_len = r.count()?;
        if r.remaining() != pcs_len {
            return None;
        }
        let pcs = BinPcsProof::from_bytes(r.rest(), digest_width)?;
        Some(Self { commitment: BinCommitment { root }, gkr, pcs })
    }

    /// Bytes of the GKR proof.
    pub fn gkr_size_bytes(&self) -> usize {
        self.gkr.proof_size_bytes()
    }
}

/// The [`stacked_boundary_words`] table of `total` instances: `inputs` then zero states, over
/// `outputs` (of `inputs`) then `pad` (the permutation of the zero state).
fn stacked_padded_words(inputs: &[State], outputs: &[State], pad: State, total: usize) -> Vec<u64> {
    use crate::layout::WORDS_PER_STATE;
    let half = WORDS_PER_STATE * total;
    let mut out = vec![0u64; 2 * half];
    // Whole states to a task: a chunk cut inside a state would leave that state zero.
    par::for_each_aligned_chunk_mut(&mut out, WORDS_PER_STATE, 256, |off, chunk| {
        for (k, state) in chunk.chunks_exact_mut(WORDS_PER_STATE).enumerate() {
            let i = off / WORDS_PER_STATE + k;
            let src = if i < total { inputs.get(i) } else { Some(outputs.get(i - total).unwrap_or(&pad)) };
            if let Some(st) = src {
                state[..25].copy_from_slice(st);
            }
        }
    });
    out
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

pub(crate) fn combine_halves<E: ChallengeField>(values: &[E], h: E) -> E {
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
    prove_in(variant, boundary_statement, inputs, transcript)
}

/// [`prove`] over the challenge field `E`; [`crate::verify_in`] checks it.
pub fn prove_in<E: GkrField>(
    variant: Variant,
    boundary_statement: &[u8],
    inputs: &[State],
    transcript: &mut BinTranscript,
) -> (BoundaryStates<E>, GkrProof<E>) {
    let (trace, outputs, midpoints, device) = time(Phase::Trace, || Trace::build_proving::<E>(variant, inputs));
    let (proof, top_point, bottom_point) = prove_trace_inner(variant, boundary_statement, &trace, device.as_deref(), transcript);
    let claims = boundary_claims(&top_point, &proof.top, &bottom_point, &proof.below);
    report("prove", inputs.len());
    (BoundaryStates { outputs, midpoints, top_point, bottom_point, claims }, proof)
}

/// [`prove`] of `inputs` followed by permutations of the zero state up to `total` instances (a
/// power of two at least `inputs.len()`), for a variant without segments; verified by [`crate::verify`]
/// with `total` instances. The prover visits the instances up to the last input and one block of
/// pads ([`Trace::build_padded`]). Returns the proof and its top and bottom points; the claimed
/// values are [`GkrProof::top`] and [`GkrProof::below`].
pub fn prove_padded(
    variant: Variant,
    boundary_statement: &[u8],
    inputs: &[State],
    total: usize,
    transcript: &mut BinTranscript,
) -> (GkrProof, Vec<BinExt>, Vec<BinExt>) {
    assert!(!variant.mixed() && total.is_power_of_two() && inputs.len() <= total);
    let (trace, _, _, device) = time(Phase::Trace, || Trace::build_proving_padded(variant, inputs, total));
    let out = prove_trace_inner(variant, boundary_statement, &trace, device.as_deref(), transcript);
    report("prove_padded", inputs.len());
    out
}

/// Prove `Keccak-p` on `inputs` (`inputs.len()` a power of two) from a caller-bound initial GKR
/// point `r0` over [`GkrChannel`] `ch`. `GkrProof` carries the sent (possibly padded) messages,
/// while `BoundaryStates` carries the true unpadded boundary evaluations.
pub fn prove_with_r0<E: GkrField, C: GkrChannel<E>>(
    variant: Variant,
    inputs: &[State],
    r0: &[E],
    ch: &mut C,
) -> (BoundaryStates<E>, GkrProof<E>) {
    let (trace, outputs, midpoints, device) = time(Phase::Trace, || Trace::build_proving::<E>(variant, inputs));
    let (top_point, bottom_point, claims, proof) = prove_boundaries(variant, &trace, device.as_deref(), r0, ch, Mode::Packed);
    report("prove_with_r0", inputs.len());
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
pub fn prove_paired_with_r0<E: GkrField, C: GkrChannel<E>>(
    stacked: &[State],
    r0: &[E],
    ch: &mut C,
) -> (Vec<BoundaryClaim<E, E>>, GkrProof<E>) {
    let trace = time(Phase::Trace, || Trace::paired(stacked));
    let (_, _, claims, proof) = prove_boundaries(Variant::Keccak24Checkpointed, &trace, None, r0, ch, Mode::Packed);
    report("prove_paired", stacked.len());
    (claims, proof)
}

/// As [`prove_paired_with_r0`], using one bit per pack. Bind the compact tag
/// with [`crate::bind_and_draw_compact_r0`] and verify via [`crate::verify_compact_with_r0`].
#[must_use = "all four boundary claims must be discharged"]
pub fn prove_paired_compact_with_r0<E: GkrField, C: GkrChannel<E>>(
    stacked: &[State],
    r0: &[E],
    ch: &mut C,
) -> (Vec<BoundaryClaim<E, E>>, GkrProof<E>) {
    let trace = time(Phase::Trace, || Trace::paired(stacked));
    let (_, _, claims, proof) = prove_boundaries(Variant::Keccak24Checkpointed, &trace, None, r0, ch, Mode::Compact);
    report("prove_paired", stacked.len());
    (claims, proof)
}

/// Stack four equal-length input tables in RC order (0, 6, 12, 18). Each
/// segment runs six rounds. The caller supplies zero inputs for unused segments
/// and binds their known outputs, and links consecutive live segments through
/// identical committed checkpoint words. Claims are outputs 3..0 then inputs 3..0.
/// Draw the initial point with [`crate::bind_and_draw_quarter_r0`] and verify
/// with [`crate::verify_quarter_with_r0`], passing the size of one segment.
#[must_use = "all eight boundary claims must be discharged"]
pub fn prove_quarter_with_r0<E: GkrField, C: GkrChannel<E>>(
    stacked: &[State],
    r0: &[E],
    ch: &mut C,
) -> (Vec<BoundaryClaim<E, E>>, GkrProof<E>) {
    let trace = time(Phase::Trace, || Trace::segmented(stacked, 4));
    let (_, _, claims, proof) = prove_boundaries(Variant::Keccak24Checkpointed, &trace, None, r0, ch, Mode::Quarter);
    report("prove_quarter", stacked.len());
    (claims, proof)
}

fn prove_boundaries<E: GkrField, C: GkrChannel<E>>(
    variant: Variant,
    trace: &Trace,
    device: Option<&dyn DeviceTrace<E>>,
    r0: &[E],
    ch: &mut C,
    mode: Mode,
) -> (Vec<E>, Vec<E>, Vec<BoundaryClaim<E, E>>, GkrProof<E>) {
    let (proof, top_point, bottom_point, true_top, true_below) =
        prove_trace_with_r0(variant, trace, device, r0, ch, mode);
    let claims = boundary_claims(&top_point, &true_top, &bottom_point, &true_below);
    (top_point, bottom_point, claims, proof)
}

/// Commit `inputs` and `outputs` into one 1-bit-per-bit `TurboSHAKE400` Merkle tree (`BinPcs`),
/// prove the batched Keccak GKR (binding `(target, commitment.root)` before squeezing challenges),
/// and discharge both `Input` and `Output` boundary claims in a single `BinPcs` opening.
pub fn prove_committed(
    variant: Variant,
    inputs: &[State],
    target: BinTarget,
    dest: Destination,
    transcript: &mut BinTranscript,
) -> Result<(Vec<State>, BatchCommitProof), BinPcsError> {
    prove_committed_with(variant, inputs, target, dest, transcript, |_, _, _| Ok((Vec::new(), ())))
        .map(|(outputs, proof, ())| (outputs, proof))
}

/// [`prove_committed`] with further multilinear claims on the same committed table batched into
/// its single `BinPcs` opening.
///
/// `inputs` may have any length: the batch is padded to [`crate::table_instances`] instances by
/// permutations of the zero state, and the GKR runs over all of them, but its prover visits only
/// the instances up to the last input and one block of pads, which stands for every other
/// ([`Trace::build_padded`]): the proof is the one of the padded batch, at the cost of the live
/// instances.
///
/// After the GKR, `extra(transcript, stacked, outputs)` runs on the GKR transcript with the
/// committed `Input || Output` bit table (`stacked`, the [`stacked_boundary_words`] layout of the
/// padded batch: `ROW_VARS + log2(table_instances)` row-and-instance variables, then the top
/// variable `0 = Input`, `1 = Output`) and the outputs of `inputs`, and returns claims
/// `(z, table~(z))` plus its own proof data. The opening then covers `[Output, Input, extra...]` in
/// that order, so the verifier side ([`crate::verify_committed_with`]) must derive the same claims
/// from the same transcript state.
pub fn prove_committed_with<X, E: From<BinPcsError>>(
    variant: Variant,
    inputs: &[State],
    target: BinTarget,
    dest: Destination,
    transcript: &mut BinTranscript,
    extra: impl FnOnce(&mut BinTranscript, &[u64], &[State]) -> Result<(Vec<(Vec<BinExt>, BinExt)>, X), E>,
) -> Result<(Vec<State>, BatchCommitProof, X), E> {
    assert!(!variant.mixed(), "prove_committed uses direct midpoint-free variants");
    let count = inputs.len();
    if count == 0 {
        return Err(BinPcsError::Size.into());
    }
    let total = table_instances(count);
    let bit_vars = ROW_VARS + total.trailing_zeros() as usize + 1;
    let pcs_params = BinPcsParams::for_destination(bit_vars, target, dest)?;

    let (trace, outputs, _, device) = time(Phase::Trace, || Trace::build_proving_padded(variant, inputs, total));
    let stacked = time(Phase::Commit, || {
        if count == total {
            return stacked_boundary_words(inputs, &outputs);
        }
        // A device trace keeps no pad block on the host: a block of pads alone gives its output.
        let pad = trace.pad_output(count).or_else(|| Trace::build_padded(variant, &[], 64).0.pad_output(0)).expect("a pad");
        stacked_padded_words(inputs, &outputs, pad, total)
    });
    let (commitment, pcs_state) = time(Phase::Commit, || pcs::commit(&pcs_params, &stacked));
    transcript.absorb_small(b"keccak-bin-gkr/target", &[target.transcript_tag()]);

    let (gkr, top_point, bottom_point) = prove_trace_inner(variant, &commitment.root, &trace, device.as_deref(), transcript);
    drop(trace);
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
    let pcs = time(Phase::Open, || pcs::open(&pcs_params, &pcs_state, &pcs_claims, transcript))?;
    report("prove_committed", count);
    Ok((outputs, BatchCommitProof { commitment, gkr, pcs }, x))
}

#[cfg(test)]
pub(crate) fn prove_trace(
    variant: Variant,
    boundary_statement: &[u8],
    trace: &Trace,
    transcript: &mut BinTranscript,
) -> GkrProof {
    prove_trace_inner(variant, boundary_statement, trace, None, transcript).0
}

/// The round constants of GKR layer `l` (`1..=rounds`): one, or the low and high halves' when
/// checkpointed.
pub fn layer_rcs(variant: Variant, l: usize) -> Vec<u64> {
    if variant.mixed() { vec![RC[l - 1], RC[12 + l - 1]] } else { vec![RC[variant.rc_index(l)]] }
}

impl Mode {
    pub(crate) fn rcs(self, variant: Variant, layer: usize) -> Vec<u64> {
        if self == Self::Quarter {
            (0..4).map(|seg| RC[6 * seg + layer - 1]).collect()
        } else {
            layer_rcs(variant, layer)
        }
    }
}

/// Prove the GKR on `trace`, returning the proof, the top point (the `Output` and, when
/// checkpointed, `Midpoint` tables' point) and the bottom point (the `Input` and `Midpoint`
/// tables' point).
pub(crate) fn prove_trace_inner<E: GkrField>(
    variant: Variant,
    boundary_statement: &[u8],
    trace: &Trace,
    device: Option<&dyn DeviceTrace<E>>,
    transcript: &mut BinTranscript,
) -> (GkrProof<E>, Vec<E>, Vec<E>) {
    let total_halves = trace.total_halves;
    let log_halves = total_halves.trailing_zeros() as usize;
    let mixed = variant.mixed();
    let log_instances = log_halves - mixed as usize;
    let n = ROW_VARS + log_halves;
    bind_params(transcript, variant, log_instances, boundary_statement);
    let r0: Vec<E> = transcript.challenge_fields(n);
    let (proof, top_pt, bot_pt, _, _) = prove_trace_with_r0(variant, trace, device, &r0, transcript, Mode::Packed);
    (proof, top_pt, bot_pt)
}

#[allow(clippy::type_complexity)]
fn prove_trace_with_r0<E: GkrField, C: GkrChannel<E>>(
    variant: Variant,
    trace: &Trace,
    device: Option<&dyn DeviceTrace<E>>,
    r0: &[E],
    ch: &mut C,
    mode: Mode,
) -> (GkrProof<E>, Vec<E>, Vec<E>, Vec<E>, Vec<E>) {
    let total_halves = trace.total_halves;
    let log_halves = total_halves.trailing_zeros() as usize;
    let segment_vars = mode.segment_vars(variant);
    let log_instances = log_halves - segment_vars;
    let count = 1usize << log_instances;
    let n = ROW_VARS + log_halves;
    assert_eq!(r0.len(), n);
    let shape = mode.shape(log_instances, variant);
    let rounds = trace.rounds;
    debug_assert_eq!(rounds, mode.rounds(variant));

    let (top, selector) = r0.split_at(n - segment_vars);
    let true_top: Vec<_> = time(Phase::Top, || {
        (0..1 << segment_vars)
            .map(|seg| {
                let v = match device {
                    Some(d) => {
                        debug_assert_eq!(segment_vars, 0, "a device trace is one segment");
                        let mut v = d.fold_instances(rounds, 1, &top[ROW_VARS..]);
                        v.resize(ROWS, E::ZERO);
                        v
                    }
                    None => fold_instances_bitsliced(trace, rounds, seg * count, count, &top[ROW_VARS..]),
                };
                mle_eval(&v, &top[..ROW_VARS])
            })
            .collect()
    });
    let sent_top = ch.send(b"keccak-gkr/top", &true_top);
    let top_point = top.to_vec();
    let mut claim = first_claim(r0, shape, mle_eval(&true_top, selector));

    let mut layers = Vec::with_capacity(rounds);
    for l in (1..=rounds).rev() {
        claim.value ^= iota_shift(&claim, &mode.rcs(variant, l));
        let (lp, next) = prove_layer_with(trace, device, l, shape, &claim, ch);
        layers.push(lp);
        claim = next;
    }
    let (bottom, sent_below, true_below, bottom_point) =
        time(Phase::Bottom, || prove_inputs_with(trace, device, shape, segment_vars, &claim, ch));
    (
        GkrProof { variant, mode, log_instances: log_instances as u8, top: sent_top, layers, bottom, below: sent_below },
        top_point,
        bottom_point,
        true_top,
        true_below,
    )
}

/// The claim the layers start from: the multilinear extension of the top layer at `r0`
/// (positions, places, packs), its value `value`.
pub fn first_claim<E: ChallengeField>(r0: &[E], shape: Shape, value: E) -> Claim<E> {
    let p = shape.pack_vars;
    let mut weights = eq_table(&r0[..ROW_VARS]);
    weights.truncate(STATE_BITS);
    Claim { value, mu: eq_table(&r0[ROW_VARS..ROW_VARS + p]), point: r0[ROW_VARS + p..].to_vec(), weights }
}

/// Reduce the claim on the stacked input segments to one point:
/// fold the packs at the claim's pack point (the segment apart; on the device trace when there
/// is one), then a sum-check over the positions and places of `mu(i) w(j) F(i, j)`. Returns the rounds, the boundary values
/// (`Input`, then `Midpoint` when checkpointed) and the point.
fn prove_inputs_with<E: GkrField, C: GkrChannel<E>>(
    trace: &Trace,
    device: Option<&dyn DeviceTrace<E>>,
    shape: Shape,
    segment_vars: usize,
    claim: &Claim<E>,
    ch: &mut C,
) -> (Vec<E>, Vec<E>, Vec<E>, Vec<E>) {
    let (rest, selector) = claim.point.split_at(shape.y_vars - segment_vars);
    let mut parts: Vec<_> = (0..1 << segment_vars)
        .map(|seg| match device {
            Some(d) => {
                debug_assert_eq!(segment_vars, 0, "a device trace is one segment");
                let pack = shape.pack();
                let f = d.fold_instances(0, pack, rest);
                let mut out = vec![E::ZERO; pack * ROWS];
                for (i, row) in f.chunks_exact(STATE_BITS).enumerate() {
                    out[i * ROWS..i * ROWS + STATE_BITS].copy_from_slice(row);
                }
                out
            }
            None => pack_fold(trace, shape, seg, rest),
        })
        .collect();
    let mut f = vec![E::ZERO; parts[0].len()];
    for (table, weight) in parts.iter().zip(eq_table(selector)) {
        dsig_binfield::ext::mul_add_slice(weight, table, &mut f);
    }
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
    let true_below: Vec<E> = parts.iter().map(|p| p[0]).collect();
    debug_assert_eq!(value, wt[0] * f[0], "the input rounds keep the claim");
    let sent_below = ch.send(LABEL_INPUT_VALUES, &true_below);
    let point = rho.into_iter().chain(rest.iter().copied()).collect();
    (rounds, sent_below, true_below, point)
}

pub(crate) const LABEL_INPUT_ROUND: &[u8] = b"keccak-gkr/input";
pub(crate) const LABEL_INPUT_VALUES: &[u8] = b"keccak-gkr/below";

/// `mu(i) w(j)` laid out as the folded table, positions low: entry `i 2048 + j`.
pub(crate) fn weight_table<E: ChallengeField>(mu: &[E], weights: &[E]) -> Vec<E> {
    let mut out = vec![E::ZERO; mu.len() * ROWS];
    for (i, &m) in mu.iter().enumerate() {
        dsig_binfield::ext::scale_slice(m, weights, &mut out[i * ROWS..i * ROWS + STATE_BITS]);
    }
    out
}

/// `F[i 2048 + j] = sum_y eq(rest, y) A_0[(seg, y) P + i][j]`: the bottom layer's packs of
/// segment `seg` folded at `rest`.
fn pack_fold<E: ChallengeField>(trace: &Trace, shape: Shape, seg: usize, rest: &[E]) -> Vec<E> {
    let pack = shape.pack();
    let eq = eq_table(rest);
    let per_seg = eq.len();
    if pack == 16 && per_seg % 8 == 0 {
        return pack_fold_octets(trace, seg, &eq);
    }
    let mask = if pack == 64 { u64::MAX } else { (1u64 << pack) - 1 };
    let mut out = vec![E::ZERO; pack * ROWS];
    // Positions in chunks, every pack per chunk: the chunks are disjoint columns of `out`.
    let len = 64;
    let cols: Vec<Vec<E>> = par::map_range(STATE_BITS / len, 1, |c| {
        let mut col = vec![E::ZERO; pack * len];
        for (yr, &e) in eq.iter().enumerate() {
            let y = seg * per_seg + yr;
            let bit = y * pack;
            let blk = trace.block(bit / 64, 0);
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

/// [`pack_fold`] for packs of sixteen, eight packs (two blocks) at a time: for each position and
/// place `i`, the eight packs' bits at `i` form a byte (the even or odd bytes of the two words,
/// compacted and bit-transposed), which a table of the eight packs' `eq` sums looks up.
fn pack_fold_octets<E: ChallengeField>(trace: &Trace, seg: usize, eq: &[E]) -> Vec<E> {
    let per_seg = eq.len();
    let octets = per_seg / 8;
    // Octets of pad blocks only ([`Trace::live_blocks`]) are all the same and the fold is linear in
    // their `eq`: they are one octet of pad blocks with the sum of their `eq` at each pack.
    let first = 2 * seg * octets;
    let live = trace.live_blocks().saturating_sub(first).div_ceil(2).min(octets);
    let pad: Option<[E; 8]> = (live < octets).then(|| {
        let mut e = [E::ZERO; 8];
        for o in live..octets {
            for (s, &x) in e.iter_mut().zip(&eq[8 * o..8 * o + 8]) {
                *s ^= x;
            }
        }
        e
    });
    let octet_eq = |o: usize| -> &[E] { if o < live { &eq[8 * o..8 * o + 8] } else { pad.as_ref().expect("a pad octet") } };
    let octets = live + pad.is_some() as usize;
    let tasks = octets.min(4 * par::threads()).max(1);
    let f = par::fold_range(
        tasks,
        1,
        || (vec![E::ZERO; 16 * ROWS], [E::ZERO; 256]),
        |(mut f, mut lut), t| {
            for o in (t * octets / tasks)..((t + 1) * octets / tasks) {
                let e = octet_eq(o);
                for v in 1usize..256 {
                    lut[v] = lut[v & (v - 1)] ^ e[v.trailing_zeros() as usize];
                }
                // Packs `seg per_seg + 8 o ..`: instances `16` times that, blocks `2 (..)`.
                let b0 = (16 * (seg * per_seg + 8 * o)) / 64;
                let (w0s, w1s) = (trace.block(b0, 0), trace.block(b0 + 1, 0));
                for j in 0..STATE_BITS {
                    let (w0, w1) = (w0s[j], w1s[j]);
                    for h in 0..2 {
                        // Byte `k` of `x`: pack `k`'s places `8 h .. 8 h + 8`.
                        let x = compact_even(w0 >> (8 * h)) | compact_even(w1 >> (8 * h)) << 32;
                        let t = transpose8(x);
                        for i in 0..8 {
                            f[(8 * h + i) * ROWS + j] ^= lut[(t >> (8 * i)) as usize & 0xff];
                        }
                    }
                }
            }
            (f, lut)
        },
        |(mut a, l), (b, _)| {
            for (x, y) in a.iter_mut().zip(&b) {
                *x ^= *y;
            }
            (a, l)
        },
    );
    f.0
}

/// The even bytes of `w` in the low four bytes.
#[inline(always)]
fn compact_even(w: u64) -> u64 {
    let t = w & 0x00ff_00ff_00ff_00ff;
    let t = (t | t >> 8) & 0x0000_ffff_0000_ffff;
    (t | t >> 16) & 0xffff_ffff
}

/// The 8x8 bit transpose of the bytes of `x`: bit `c` of byte `r` becomes bit `r` of byte `c`.
#[inline(always)]
fn transpose8(mut x: u64) -> u64 {
    let t = (x ^ (x >> 7)) & 0x00aa_00aa_00aa_00aa;
    x ^= t ^ (t << 7);
    let t = (x ^ (x >> 14)) & 0x0000_cccc_0000_cccc;
    x ^= t ^ (t << 14);
    let t = (x ^ (x >> 28)) & 0x0000_0000_f0f0_f0f0;
    x ^ t ^ (t << 28)
}

#[cfg(test)]
mod pack_fold_tests {
    use super::*;
    use crate::layout::Variant;
    use dsig_field::rng::SplitMix64;

    /// The octet fold is the bit-by-bit fold, on whole and segmented traces.
    #[test]
    fn octet_pack_fold_is_the_bitwise_fold() {
        let mut rng = SplitMix64::new(91);
        let mut ext = || BinExt(core::array::from_fn(|_| dsig_binfield::GF2_64(rng.next_u64())));
        for (count, mixed) in [(128usize, false), (512, false), (256, true)] {
            let mut srng = SplitMix64::new(count as u64);
            let inputs: Vec<State> = (0..count).map(|_| [(); 25].map(|_| srng.next_u64())).collect();
            let variant = if mixed { Variant::Keccak24Checkpointed } else { Variant::Keccak24 };
            let (trace, _, _) = Trace::build(variant, &inputs);
            let halves = trace.total_halves;
            let segments = if mixed { 2 } else { 1 };
            let per_seg = halves / 16 / segments;
            for seg in 0..segments {
                let rest: Vec<BinExt> = (0..per_seg.trailing_zeros()).map(|_| ext()).collect();
                let eq = eq_table(&rest);
                let mut want = vec![BinExt::ZERO; 16 * ROWS];
                for (yr, &e) in eq.iter().enumerate() {
                    let n0 = 16 * (seg * per_seg + yr);
                    for i in 0..16 {
                        let n = n0 + i;
                        let blk = trace.block(n / 64, 0);
                        for j in 0..STATE_BITS {
                            if blk[j] >> (n % 64) & 1 == 1 {
                                want[i * ROWS + j] ^= e;
                            }
                        }
                    }
                }
                assert_eq!(pack_fold_octets(&trace, seg, &eq), want, "count {count} mixed {mixed} seg {seg}");
            }
        }
    }
}
