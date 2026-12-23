//! Binary-tower Keccak GKR verifier and committed PCS discharge verifier.

use dsig_binfield::pcs::{self, BinCommitment, BinPcsError, BinPcsParams};
use dsig_binfield::poly::{eq_eval, eq_table, mle_eval};
use dsig_binfield::{BinExt, BinTarget, BinTranscript, ChallengeField, Destination};
use dsig_field::keccak::RC;

use crate::layer::{GkrAlgebra, Shape, mix_iota, verify_layer_deferred, verify_layer_with};
use crate::wiring::{linear_sides, round_sides};
use crate::layout::{ROW_VARS, Variant, table_instances};
use crate::proof::{GkrProof, Mode};
use crate::prover::{
    BatchCommitProof, LABEL_INPUT_ROUND, LABEL_INPUT_VALUES, bind_params, combine_halves, layer_rcs,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Boundary {
    Input,
    Midpoint,
    Output,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryClaim<V = BinExt, E: ChallengeField = BinExt> {
    pub table: Boundary,
    pub point: Vec<E>,
    pub value: V,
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

fn check_shape<E: ChallengeField>(variant: Variant, log_instances: usize, proof: &GkrProof<E>, mode: Mode) -> Result<(), GkrError> {
    let ok = proof.variant == variant
        && proof.mode == mode
        && proof.log_instances as usize == log_instances
        && proof.has_valid_shape();
    if ok { Ok(()) } else { Err(GkrError::ProofShape) }
}

pub(crate) fn boundary_claims<V: Clone, E: ChallengeField>(top: &[E], outputs: &[V], bottom: &[E], inputs: &[V]) -> Vec<BoundaryClaim<V, E>> {
    let mut claims = Vec::with_capacity(outputs.len() + inputs.len());
    for (seg, value) in outputs.iter().enumerate().rev() {
        let table = if seg + 1 == outputs.len() { Boundary::Output } else { Boundary::Midpoint };
        claims.push(BoundaryClaim { table, point: top.to_vec(), value: value.clone() });
    }
    for (seg, value) in inputs.iter().enumerate().rev() {
        let table = if seg == 0 { Boundary::Input } else { Boundary::Midpoint };
        claims.push(BoundaryClaim { table, point: bottom.to_vec(), value: value.clone() });
    }
    claims
}

fn combine_segments<V, E: ChallengeField>(values: &[V], selector: &[E]) -> V
where
    V: Clone + From<E> + core::ops::Add<Output = V> + core::ops::Mul<E, Output = V>,
{
    debug_assert_eq!(values.len(), 1 << selector.len());
    values.iter().zip(eq_table(selector)).fold(V::from(E::ZERO), |acc, (v, w)| acc + v.clone() * w)
}

/// Bind public Keccak-GKR parameters into `transcript` and draw the initial `r0` evaluation point.
pub fn bind_and_draw_r0<E: ChallengeField>(
    variant: Variant,
    num_instances: usize,
    boundary_statement: &[u8],
    transcript: &mut BinTranscript,
) -> Result<Vec<E>, GkrError> {
    if !num_instances.is_power_of_two() {
        return Err(GkrError::InstanceCount);
    }
    let log_instances = num_instances.trailing_zeros() as usize;
    let n = ROW_VARS + log_instances + variant.mixed() as usize;
    bind_params(transcript, variant, log_instances, boundary_statement);
    Ok(transcript.challenge_fields(n))
}

/// Bind the direct-bit checkpointed protocol's tag and statement before drawing the initial point.
pub fn bind_and_draw_compact_r0<E: ChallengeField>(
    variant: Variant,
    num_instances: usize,
    boundary_statement: &[u8],
    transcript: &mut BinTranscript,
) -> Result<Vec<E>, GkrError> {
    bind_direct(variant, num_instances, boundary_statement, transcript, Mode::Compact)
}

/// Bind the six-round checkpointed protocol and draw both high selector variables.
pub fn bind_and_draw_quarter_r0<E: ChallengeField>(
    variant: Variant,
    num_instances: usize,
    boundary_statement: &[u8],
    transcript: &mut BinTranscript,
) -> Result<Vec<E>, GkrError> {
    bind_direct(variant, num_instances, boundary_statement, transcript, Mode::Quarter)
}

fn bind_direct<E: ChallengeField>(
    variant: Variant,
    num_instances: usize,
    boundary_statement: &[u8],
    transcript: &mut BinTranscript,
    mode: Mode,
) -> Result<Vec<E>, GkrError> {
    if !variant.mixed() {
        return Err(GkrError::ProofShape);
    }
    if !num_instances.is_power_of_two() {
        return Err(GkrError::InstanceCount);
    }
    let log = num_instances.trailing_zeros() as usize;
    transcript.absorb_small(b"keccak-bin-gkr/params", &[mode.tag(variant), log as u8]);
    transcript.absorb_header(b"keccak-bin-gkr/statement-boundary", boundary_statement);
    Ok(transcript.challenge_fields(ROW_VARS + log + mode.segment_vars(variant)))
}

/// Public row weights before and after a chi reduction. Neither case needs
/// witness data or additional advice, including under the hiding algebra.
enum Row<E: ChallengeField> {
    Top([E; ROW_VARS]),
    Folded([E; ROW_VARS], E),
}

impl<E: ChallengeField> Row<E> {
    fn at(&self, u: &[E; ROW_VARS]) -> E {
        match self {
            Self::Top(j) => eq_prefix_1600(j, u),
            Self::Folded(j, beta) => {
                let [a, b, c] = linear_sides(j, u);
                a ^ *beta * (b ^ *beta * c)
            }
        }
    }

    fn shift(&self, rc: u64) -> E {
        match self {
            Self::Top(j) => top_iota_eval(j, rc),
            Self::Folded(j, beta) => {
                let [a, b, c] = round_sides(j, rc);
                a ^ *beta * (b ^ *beta * c)
            }
        }
    }
}

/// Verify a batch of `num_instances` permutations from a caller-bound initial `r0` point in an
/// arbitrary [`GkrAlgebra`] `alg` (used by both transparent verification and
/// `dsig_slab::hidden::Coprocessor` hiding mode).
#[must_use = "returned BoundaryClaims must be discharged against the boundary commitments"]
pub fn verify_with_r0<E: ChallengeField, A: GkrAlgebra<E>>(
    variant: Variant,
    num_instances: usize,
    r0: &[E],
    proof: &GkrProof<E>,
    alg: &mut A,
    transcript: &mut BinTranscript,
) -> Result<Vec<BoundaryClaim<A::V, E>>, GkrError> {
    verify_mode(variant, num_instances, r0, proof, alg, transcript, Mode::Packed)
}

/// Verify a direct-bit proof after [`bind_and_draw_compact_r0`].
#[must_use = "returned BoundaryClaims must be discharged against the boundary commitments"]
pub fn verify_compact_with_r0<E: ChallengeField, A: GkrAlgebra<E>>(
    variant: Variant,
    num_instances: usize,
    r0: &[E],
    proof: &GkrProof<E>,
    alg: &mut A,
    transcript: &mut BinTranscript,
) -> Result<Vec<BoundaryClaim<A::V, E>>, GkrError> {
    verify_mode(variant, num_instances, r0, proof, alg, transcript, Mode::Compact)
}

/// Verify a four-segment proof after [`bind_and_draw_quarter_r0`].
#[must_use = "returned BoundaryClaims must be discharged against the boundary commitments"]
pub fn verify_quarter_with_r0<E: ChallengeField, A: GkrAlgebra<E>>(
    variant: Variant,
    num_instances: usize,
    r0: &[E],
    proof: &GkrProof<E>,
    alg: &mut A,
    transcript: &mut BinTranscript,
) -> Result<Vec<BoundaryClaim<A::V, E>>, GkrError> {
    verify_mode(variant, num_instances, r0, proof, alg, transcript, Mode::Quarter)
}

fn verify_mode<E: ChallengeField, A: GkrAlgebra<E>>(
    variant: Variant,
    num_instances: usize,
    r0: &[E],
    proof: &GkrProof<E>,
    alg: &mut A,
    transcript: &mut BinTranscript,
    mode: Mode,
) -> Result<Vec<BoundaryClaim<A::V, E>>, GkrError> {
    if !num_instances.is_power_of_two() {
        return Err(GkrError::InstanceCount);
    }
    let log_instances = num_instances.trailing_zeros() as usize;
    check_shape(variant, log_instances, proof, mode)?;
    let segment_vars = mode.segment_vars(variant);
    let shape = mode.shape(log_instances, variant);
    if r0.len() != ROW_VARS + log_instances + segment_vars {
        return Err(GkrError::ProofShape);
    }
    let (top, selector) = r0.split_at(ROW_VARS + log_instances);
    let top_v = alg.recv(transcript, b"keccak-gkr/top", &proof.top);
    let mut row = Row::Top(r0[..ROW_VARS].try_into().expect("row"));
    let mut mu = eq_table(&r0[ROW_VARS..ROW_VARS + shape.pack_vars]);
    let mut point = r0[ROW_VARS + shape.pack_vars..].to_vec();
    let mut claim_val = combine_segments(&top_v, selector);
    for (lp, l) in proof.layers.iter().zip((1..=proof.rounds()).rev()) {
        let shift = mix_iota(&mu, &point, &mode.rcs(variant, l), |rc| row.shift(rc));
        let (next_val, next_mu, next_point, rx, beta) = verify_layer_with(
            shape, claim_val + A::V::from(shift), &mu, &point, lp, alg, transcript, |u| row.at(u),
        ).map_err(
            |bad_product| {
                if bad_product { GkrError::Product { layer: l } } else { GkrError::Layer { layer: l } }
            },
        )?;
        row = Row::Folded(rx, beta);
        mu = next_mu;
        point = next_point;
        claim_val = next_val;
    }

    let (point, bel_v) = verify_inputs_with(
        shape,
        segment_vars,
        &row,
        &mu,
        &point,
        claim_val,
        &proof.bottom,
        &proof.below,
        alg,
        transcript,
    )?;
    Ok(boundary_claims(top, &top_v, &point, &bel_v))
}

struct PlainVerifierAlgebra;

impl<E: ChallengeField> GkrAlgebra<E> for PlainVerifierAlgebra {
    type V = E;

    #[inline]
    fn recv(&mut self, t: &mut BinTranscript, label: &[u8], sent: &[E]) -> Vec<E> {
        t.absorb_ext(label, sent);
        sent.to_vec()
    }

    #[inline]
    fn mul(&mut self, a: E, b: E) -> E {
        a * b
    }

    #[inline]
    fn zero(&mut self, x: E) -> bool {
        x == E::ZERO
    }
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
    verify_in(variant, num_instances, boundary_statement, proof, transcript)
}

/// [`verify`] over the challenge field `E` ([`crate::prove_in`]).
#[must_use = "returned BoundaryClaims must be discharged against the boundary commitments"]
pub fn verify_in<E: ChallengeField>(
    variant: Variant,
    num_instances: usize,
    boundary_statement: &[u8],
    proof: &GkrProof<E>,
    transcript: &mut BinTranscript,
) -> Result<Vec<BoundaryClaim<E, E>>, GkrError> {
    if !num_instances.is_power_of_two() {
        return Err(GkrError::InstanceCount);
    }
    let log_instances = num_instances.trailing_zeros() as usize;
    check_shape(variant, log_instances, proof, Mode::Packed)?;
    let r0 = bind_and_draw_r0(variant, num_instances, boundary_statement, transcript)?;
    verify_with_r0(variant, num_instances, &r0, proof, &mut PlainVerifierAlgebra, transcript)
}

/// Prover-supplied advice for deferred/holographic verification of a [`GkrProof`]: replaces the
/// per-layer `theta + rho + pi` linear contraction and round-constant inner product with carried
/// public-matrix evaluation obligations on the fixed universal FIPS 202 matrices.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeccakDeferredAdvice {
    /// For each interior layer `idx = 0 .. gkr_rounds - 1` (`l = gkr_rounds - 1` down to `1`),
    /// the three `chi`-shift projections `[M_0~(prev_rx, rho_x), M_1~(prev_rx, rho_x), M_2~(prev_rx, rho_x)]`.
    pub layer_linear: Vec<[BinExt; 3]>,
    /// For each interior layer `idx = 0 .. gkr_rounds - 1`, `[sum_{z in RC_l} M_m~(prev_rx, z)]_{m=0..3}`.
    pub layer_iota: Vec<[BinExt; 3]>,
    /// For `Keccak24Checkpointed` (`mixed`), the high-half round-constant evaluations per interior layer.
    pub layer_iota_hi: Vec<[BinExt; 3]>,
    /// For the bottom input reduction, `[M_0~(prev_rx, rho_in), M_1~(prev_rx, rho_in), M_2~(prev_rx, rho_in)]`.
    pub input_linear: [BinExt; 3],
}

/// Public-matrix evaluation obligations emitted by [`verify_deferred`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeccakDeferredObligations {
    /// `(r_u, r_j, m, claimed_val)` asserting `M_keccak~(r_u, r_j, bits(m)) = claimed_val`
    /// where `m in {0, 1, 2}` selects the `chi` input shift `(W_0, W_1, W_2)` of `pi(rho(theta(.)))`.
    pub linear_claims: Vec<([BinExt; ROW_VARS], [BinExt; ROW_VARS], usize, BinExt)>,
    /// `(r_j, rc_idx, m, claimed_val)` asserting `M_iota~(r_j, bits(rc_idx), bits(m)) = claimed_val`
    /// where `rc_idx in 0..24` indexes `RC[rc_idx]`.
    pub iota_claims: Vec<([BinExt; ROW_VARS], usize, usize, BinExt)>,
}

/// Exact `sum_{j < 1600} eq(a, j) * eq(b, j)` in `O(1)` (`~25` multiplications instead of `3,648`),
/// decomposing `[0..1600) = [0..1024) U [1024..1536) U [1536..1600)`.
fn eq_prefix_1600<E: ChallengeField>(a: &[E], b: &[E]) -> E {
    debug_assert_eq!(a.len(), ROW_VARS);
    debug_assert_eq!(b.len(), ROW_VARS);
    let p6 = eq_eval(&a[..6], &b[..6]);
    let p9 = p6 * eq_eval(&a[6..9], &b[6..9]);
    let eq9 = E::ONE ^ a[9] ^ b[9];
    let p10 = p9 * eq9;
    let a10_0 = E::ONE ^ a[10];
    let b10_0 = E::ONE ^ b[10];
    let ab10 = a[10] * b[10];
    let a9_0 = E::ONE ^ a[9];
    let b9_0 = E::ONE ^ b[9];
    let t0 = (a10_0 * b10_0) * p10;
    let t1 = (ab10 * (a9_0 * b9_0)) * p9;
    let tail_zero = (6..9).fold(E::ONE, |acc, i| acc * (E::ONE ^ a[i]) * (E::ONE ^ b[i]));
    let t2 = (ab10 * (a[9] * b[9])) * tail_zero * p6;
    t0 ^ t1 ^ t2
}

/// Exact `sum_{z in rc} eq(r0[..11], z)` (`z in 0..64`) in `69` multiplications instead of `2,048`.
fn top_iota_eval<E: ChallengeField>(r0_row: &[E], rc: u64) -> E {
    let high0 = (6..ROW_VARS).fold(E::ONE, |acc, i| acc * (E::ONE ^ r0_row[i]));
    let eq6 = eq_table(&r0_row[..6]);
    let mut sum = E::ZERO;
    let mut v = rc;
    while v != 0 {
        let z = v.trailing_zeros() as usize;
        sum ^= eq6[z];
        v &= v - 1;
    }
    high0 * sum
}

/// Compute the honest [`KeccakDeferredAdvice`] for `proof` by running the GKR transcript once on
/// the prover side.
pub fn collect_deferred_advice(
    variant: Variant,
    num_instances: usize,
    boundary_statement: &[u8],
    proof: &GkrProof,
    transcript: &mut BinTranscript,
) -> Result<(Vec<BoundaryClaim>, KeccakDeferredAdvice), GkrError> {
    if !num_instances.is_power_of_two() {
        return Err(GkrError::InstanceCount);
    }
    let log_instances = num_instances.trailing_zeros() as usize;
    check_shape(variant, log_instances, proof, Mode::Packed)?;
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

    let rounds = variant.gkr_rounds();
    let mut layer_linear = Vec::with_capacity(rounds - 1);
    let mut layer_iota = Vec::with_capacity(rounds - 1);
    let mut layer_iota_hi = Vec::with_capacity(if mixed { rounds - 1 } else { 0 });

    let mut value = combine_halves(&proof.top, r0[n - 1]);
    let mut mu = eq_table(&r0[ROW_VARS..ROW_VARS + shape.pack_vars]);
    let mut point = r0[ROW_VARS + shape.pack_vars..].to_vec();
    let mut prev: Option<([BinExt; ROW_VARS], BinExt)> = None;

    for (idx, (lp, l)) in proof.layers.iter().zip((1..=rounds).rev()).enumerate() {
        let kappa_mu = mu.iter().fold(BinExt::ZERO, |a, &m| a ^ m);
        if idx == 0 {
            let rcs = layer_rcs(variant, l);
            let per_seg = match rcs.as_slice() {
                [rc] => top_iota_eval(&r0[..ROW_VARS], *rc),
                [lo, hi] => {
                    let h = *point.last().expect("segment");
                    let (a, b) = (top_iota_eval(&r0[..ROW_VARS], *lo), top_iota_eval(&r0[..ROW_VARS], *hi));
                    a ^ h * (a ^ b)
                }
                _ => unreachable!(),
            };
            value ^= kappa_mu * per_seg;
            let (nv, nmu, npt, rx, beta) = verify_layer_deferred(shape, value, &mu, &point, lp, transcript, |rho_x| {
                eq_prefix_1600(&r0[..ROW_VARS], rho_x)
            })
            .map_err(|bad_p| if bad_p { GkrError::Product { layer: l } } else { GkrError::Layer { layer: l } })?;
            value = nv;
            mu = nmu;
            point = npt;
            prev = Some((rx, beta));
        } else {
            let (prev_rx, prev_beta) = prev.expect("previous layer");
            let rc_lo_idx = variant.rc_index(l);
            let ilo = round_sides(&prev_rx, RC[rc_lo_idx]);
            layer_iota.push(ilo);
            let per_seg = if mixed {
                let ihi = round_sides(&prev_rx, RC[12 + rc_lo_idx]);
                layer_iota_hi.push(ihi);
                let h = *point.last().expect("segment");
                let a = ilo[0] ^ prev_beta * (ilo[1] ^ prev_beta * ilo[2]);
                let b = ihi[0] ^ prev_beta * (ihi[1] ^ prev_beta * ihi[2]);
                a ^ h * (a ^ b)
            } else {
                ilo[0] ^ prev_beta * (ilo[1] ^ prev_beta * ilo[2])
            };
            value ^= kappa_mu * per_seg;
            let mut lin_out = [BinExt::ZERO; 3];
            let (nv, nmu, npt, rx, beta) = verify_layer_deferred(shape, value, &mu, &point, lp, transcript, |rho_x| {
                lin_out = linear_sides(&prev_rx, rho_x);
                lin_out[0] ^ prev_beta * (lin_out[1] ^ prev_beta * lin_out[2])
            })
            .map_err(|bad_p| if bad_p { GkrError::Product { layer: l } } else { GkrError::Layer { layer: l } })?;
            layer_linear.push(lin_out);
            value = nv;
            mu = nmu;
            point = npt;
            prev = Some((rx, beta));
        }
    }

    let (prev_rx, prev_beta) = prev.expect("at least one layer");
    let rest = if mixed { &point[..shape.y_vars - 1] } else { &point[..] };
    let mut rho = Vec::with_capacity(proof.bottom.len() / 2);
    for c in proof.bottom.chunks_exact(2) {
        let (c0, c2) = (c[0], c[1]);
        let c1 = value ^ c2;
        transcript.absorb_ext(LABEL_INPUT_ROUND, c);
        let x = transcript.challenge_ext();
        value = c0 ^ x * (c1 ^ x * c2);
        rho.push(x);
    }
    transcript.absorb_ext(LABEL_INPUT_VALUES, &proof.below);
    let h = if mixed { *point.last().expect("segment") } else { BinExt::ONE };
    let rho_row: [BinExt; ROW_VARS] = rho[..ROW_VARS].try_into().expect("ROW_VARS");
    let input_linear = linear_sides(&prev_rx, &rho_row);
    let w_at = input_linear[0] ^ prev_beta * (input_linear[1] ^ prev_beta * input_linear[2]);
    let mu_at = mle_eval(&mu, &rho[ROW_VARS..]);
    if value != w_at * mu_at * combine_halves(&proof.below, h) {
        return Err(GkrError::Input);
    }
    let in_pt: Vec<BinExt> = rho.into_iter().chain(rest.iter().copied()).collect();
    if mixed {
        claims.push(BoundaryClaim { table: Boundary::Midpoint, point: in_pt.clone(), value: proof.below[1] });
    }
    claims.push(BoundaryClaim { table: Boundary::Input, point: in_pt, value: proof.below[0] });
    Ok((claims, KeccakDeferredAdvice { layer_linear, layer_iota, layer_iota_hi, input_linear }))
}

/// Deferred/holographic GKR verifier (`recursion.md` Route C / ZoltraaK / `ePrint 2026/538`):
/// verifies `proof` on the exact same Fiat-Shamir transcript as [`verify`] while deferring all
/// per-layer `theta + rho + pi` linear contractions and round-constant inner products into
/// [`KeccakDeferredObligations`] (`~4.7k` `GF(2^320)` multiplications for full 24-round Keccak
/// instead of `~170k-233k` eager).
#[must_use = "returned BoundaryClaims and KeccakDeferredObligations must both be discharged"]
pub fn verify_deferred(
    variant: Variant,
    num_instances: usize,
    boundary_statement: &[u8],
    proof: &GkrProof,
    advice: &KeccakDeferredAdvice,
    transcript: &mut BinTranscript,
) -> Result<(Vec<BoundaryClaim>, KeccakDeferredObligations), GkrError> {
    if !num_instances.is_power_of_two() {
        return Err(GkrError::InstanceCount);
    }
    let log_instances = num_instances.trailing_zeros() as usize;
    check_shape(variant, log_instances, proof, Mode::Packed)?;
    let mixed = variant.mixed();
    let rounds = variant.gkr_rounds();
    if advice.layer_linear.len() != rounds - 1
        || advice.layer_iota.len() != rounds - 1
        || advice.layer_iota_hi.len() != if mixed { rounds - 1 } else { 0 }
    {
        return Err(GkrError::ProofShape);
    }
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

    let mut linear_claims = Vec::with_capacity(3 * rounds);
    let mut iota_claims = Vec::with_capacity(3 * (rounds - 1) * (1 + usize::from(mixed)));

    let mut value = combine_halves(&proof.top, r0[n - 1]);
    let mut mu = eq_table(&r0[ROW_VARS..ROW_VARS + shape.pack_vars]);
    let mut point = r0[ROW_VARS + shape.pack_vars..].to_vec();
    let mut prev: Option<([BinExt; ROW_VARS], BinExt)> = None;

    for (idx, (lp, l)) in proof.layers.iter().zip((1..=rounds).rev()).enumerate() {
        let kappa_mu = mu.iter().fold(BinExt::ZERO, |a, &m| a ^ m);
        if idx == 0 {
            let rcs = layer_rcs(variant, l);
            let per_seg = match rcs.as_slice() {
                [rc] => top_iota_eval(&r0[..ROW_VARS], *rc),
                [lo, hi] => {
                    let h = *point.last().expect("segment");
                    let (a, b) = (top_iota_eval(&r0[..ROW_VARS], *lo), top_iota_eval(&r0[..ROW_VARS], *hi));
                    a ^ h * (a ^ b)
                }
                _ => unreachable!(),
            };
            value ^= kappa_mu * per_seg;
            let (nv, nmu, npt, rx, beta) = verify_layer_deferred(shape, value, &mu, &point, lp, transcript, |rho_x| {
                eq_prefix_1600(&r0[..ROW_VARS], rho_x)
            })
            .map_err(|bad_p| if bad_p { GkrError::Product { layer: l } } else { GkrError::Layer { layer: l } })?;
            value = nv;
            mu = nmu;
            point = npt;
            prev = Some((rx, beta));
        } else {
            let (prev_rx, prev_beta) = prev.expect("previous layer");
            let rc_lo_idx = variant.rc_index(l);
            let ilo = advice.layer_iota[idx - 1];
            for (m, &val) in ilo.iter().enumerate() {
                iota_claims.push((prev_rx, rc_lo_idx, m, val));
            }
            let per_seg = if mixed {
                let ihi = advice.layer_iota_hi[idx - 1];
                for (m, &val) in ihi.iter().enumerate() {
                    iota_claims.push((prev_rx, 12 + rc_lo_idx, m, val));
                }
                let h = *point.last().expect("segment");
                let a = ilo[0] ^ prev_beta * (ilo[1] ^ prev_beta * ilo[2]);
                let b = ihi[0] ^ prev_beta * (ihi[1] ^ prev_beta * ihi[2]);
                a ^ h * (a ^ b)
            } else {
                ilo[0] ^ prev_beta * (ilo[1] ^ prev_beta * ilo[2])
            };
            value ^= kappa_mu * per_seg;
            let lin = advice.layer_linear[idx - 1];
            let (nv, nmu, npt, rx, beta) = verify_layer_deferred(shape, value, &mu, &point, lp, transcript, |rho_x| {
                for (m, &val) in lin.iter().enumerate() {
                    linear_claims.push((*rho_x, prev_rx, m, val));
                }
                lin[0] ^ prev_beta * (lin[1] ^ prev_beta * lin[2])
            })
            .map_err(|bad_p| if bad_p { GkrError::Product { layer: l } } else { GkrError::Layer { layer: l } })?;
            value = nv;
            mu = nmu;
            point = npt;
            prev = Some((rx, beta));
        }
    }

    let (prev_rx, prev_beta) = prev.expect("at least one layer");
    let rest = if mixed { &point[..shape.y_vars - 1] } else { &point[..] };
    let mut rho = Vec::with_capacity(proof.bottom.len() / 2);
    for c in proof.bottom.chunks_exact(2) {
        let (c0, c2) = (c[0], c[1]);
        let c1 = value ^ c2;
        transcript.absorb_ext(LABEL_INPUT_ROUND, c);
        let x = transcript.challenge_ext();
        value = c0 ^ x * (c1 ^ x * c2);
        rho.push(x);
    }
    transcript.absorb_ext(LABEL_INPUT_VALUES, &proof.below);
    let h = if mixed { *point.last().expect("segment") } else { BinExt::ONE };
    let rho_row: [BinExt; ROW_VARS] = rho[..ROW_VARS].try_into().expect("ROW_VARS");
    for (m, &val) in advice.input_linear.iter().enumerate() {
        linear_claims.push((rho_row, prev_rx, m, val));
    }
    let w_at = advice.input_linear[0] ^ prev_beta * (advice.input_linear[1] ^ prev_beta * advice.input_linear[2]);
    let mu_at = mle_eval(&mu, &rho[ROW_VARS..]);
    if value != w_at * mu_at * combine_halves(&proof.below, h) {
        return Err(GkrError::Input);
    }
    let in_pt: Vec<BinExt> = rho.into_iter().chain(rest.iter().copied()).collect();
    if mixed {
        claims.push(BoundaryClaim { table: Boundary::Midpoint, point: in_pt.clone(), value: proof.below[1] });
    }
    claims.push(BoundaryClaim { table: Boundary::Input, point: in_pt, value: proof.below[0] });
    Ok((claims, KeccakDeferredObligations { linear_claims, iota_claims }))
}

/// The verifier's side of the input reduction: the point of the `Input` (and `Midpoint`) claim.
#[allow(clippy::too_many_arguments)]
fn verify_inputs_with<E: ChallengeField, A: GkrAlgebra<E>>(
    shape: Shape,
    segment_vars: usize,
    row: &Row<E>,
    mu: &[E],
    point: &[E],
    mut value: A::V,
    rounds: &[E],
    below: &[E],
    alg: &mut A,
    t: &mut BinTranscript,
) -> Result<(Vec<E>, Vec<A::V>), GkrError> {
    let (rest, selector) = point.split_at(shape.y_vars - segment_vars);
    let mut rho = Vec::with_capacity(rounds.len() / 2);
    // As in verify_layer_with, collect the messages before applying
    // suffix products, here for v' = x v + c0 + (x+x²)c2.
    let mut messages = Vec::with_capacity(rounds.len() / 2);
    for c in rounds.chunks_exact(2) {
        messages.push(alg.recv(t, LABEL_INPUT_ROUND, c));
        rho.push(t.challenge_field::<E>());
    }
    let mut scale = E::ONE;
    let mut acc = A::V::from(E::ZERO);
    for (&x, cv) in rho.iter().zip(messages).rev() {
        let sx = scale * x;
        acc = acc + cv[0].clone() * scale + cv[1].clone() * (sx ^ sx * x);
        scale = sx;
    }
    value = value * scale + acc;
    let bel_v = alg.recv(t, LABEL_INPUT_VALUES, below);
    let w_at = row.at(rho[..ROW_VARS].try_into().expect("row"));
    let mu_at = mle_eval(mu, &rho[ROW_VARS..]);
    if !alg.zero(value + combine_segments(&bel_v, selector) * (w_at * mu_at)) {
        return Err(GkrError::Input);
    }
    Ok((rho.into_iter().chain(rest.iter().copied()).collect(), bel_v))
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
        dsig_binfield::Destination::Offchain,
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
    dest: Destination,
    expected_commitment: &BinCommitment,
    proof: &BatchCommitProof,
    transcript: &mut BinTranscript,
) -> Result<(), GkrError> {
    verify_committed_with(variant, num_instances, target, dest, expected_commitment, proof, transcript, |_| Ok(Vec::new()))
}

/// Verifier of [`crate::prove_committed_with`] for a batch of `num_instances` permutations (any
/// count, padded to [`crate::table_instances`] by permutations of the zero state): the GKR of the
/// padded batch, then `extra(transcript)` replays the extra protocol on the GKR transcript and
/// returns its claims `(z, table~(z))` on the committed `Input || Output` table; the single
/// `BinPcs` opening must then prove `[Output, Input, extra...]` together.
pub fn verify_committed_with<E: From<GkrError>>(
    variant: Variant,
    num_instances: usize,
    target: BinTarget,
    dest: Destination,
    expected_commitment: &BinCommitment,
    proof: &BatchCommitProof,
    transcript: &mut BinTranscript,
    extra: impl FnOnce(&mut BinTranscript) -> Result<Vec<(Vec<BinExt>, BinExt)>, E>,
) -> Result<(), E> {
    if variant.mixed() {
        return Err(GkrError::ProofShape.into());
    }
    if num_instances == 0 {
        return Err(GkrError::InstanceCount.into());
    }
    if proof.commitment != *expected_commitment {
        return Err(GkrError::CommitmentMismatch.into());
    }
    let total = table_instances(num_instances);
    let bit_vars = ROW_VARS + total.trailing_zeros() as usize + 1;
    let pcs_params = BinPcsParams::for_destination(bit_vars, target, dest).map_err(GkrError::Pcs)?;

    transcript.absorb_small(b"keccak-bin-gkr/target", &[target.transcript_tag()]);
    let claims = verify(variant, total, &expected_commitment.root, &proof.gkr, transcript)?;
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

#[cfg(test)]
mod deferred_tests {
    use super::*;
    use crate::prover::prove;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn deferred_gkr_matches_eager_across_all_variants_and_refuses_tampering() {
        let mut rng = SplitMix64::new(314159);
        let inputs: Vec<crate::State> = (0..16)
            .map(|_| core::array::from_fn(|_| rng.next_u64()))
            .collect();
        for variant in [Variant::TurboShake12, Variant::Keccak24, Variant::Keccak24Checkpointed] {
            let (_, proof) = prove(variant, b"def-test", &inputs, &mut BinTranscript::new(b"dt"));
            let eager = verify(variant, inputs.len(), b"def-test", &proof, &mut BinTranscript::new(b"dt")).unwrap();
            let (adv_bounds, advice) =
                collect_deferred_advice(variant, inputs.len(), b"def-test", &proof, &mut BinTranscript::new(b"dt")).unwrap();
            assert_eq!(adv_bounds, eager, "{variant:?}");
            let (def_bounds, obls) =
                verify_deferred(variant, inputs.len(), b"def-test", &proof, &advice, &mut BinTranscript::new(b"dt")).unwrap();
            assert_eq!(def_bounds, eager, "{variant:?}");
            assert_eq!(obls.linear_claims.len(), 3 * variant.gkr_rounds());
            let mut bad = advice.clone();
            bad.input_linear[0] ^= BinExt::ONE;
            assert_eq!(
                verify_deferred(variant, inputs.len(), b"def-test", &proof, &bad, &mut BinTranscript::new(b"dt")).unwrap_err(),
                GkrError::Input,
                "{variant:?}: tampered input linear advice"
            );
            let mut bad_iota = advice.clone();
            bad_iota.layer_iota[0][2] ^= BinExt::ONE;
            assert!(
                verify_deferred(variant, inputs.len(), b"def-test", &proof, &bad_iota, &mut BinTranscript::new(b"dt")).is_err(),
                "{variant:?}: tampered iota advice"
            );
        }
    }
}

#[cfg(test)]
mod compact_tests {
    use super::*;
    use crate::{boundary_words, compact_gkr_element_count, gkr_element_count, prove_paired_compact_with_r0};
    use dsig_binfield::poly::mle_eval_bits;
    use dsig_field::keccak::round;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn quarter_mixed_checkpoint_boundaries() {
        use crate::{QUARTER_TAG, prove_quarter_with_r0, quarter_gkr_element_count};
        let variant = Variant::Keccak24Checkpointed;
        let mut rng = SplitMix64::new(105);
        // The small cases also exercise multiple RC selectors inside one 64-way bitslice.
        for (log, full, turbo) in [(0usize, 1, 0), (3, 3, 2), (6, 42, 6)] {
            let n = 1usize << log;
            let mut inputs = vec![[0; 25]; 4 * n];
            let mut outputs = inputs.clone();
            for i in 0..n {
                let original: crate::State = [(); 25].map(|_| rng.next_u64());
                let start = if i < full { 0 } else if i < full + turbo { 2 } else { 4 };
                for seg in 0..4 {
                    let j = seg * n + i;
                    inputs[j] = match seg.cmp(&start) {
                        core::cmp::Ordering::Less => [0; 25],
                        core::cmp::Ordering::Equal => original,
                        core::cmp::Ordering::Greater => outputs[j - n],
                    };
                    outputs[j] = inputs[j];
                    for &rc in &RC[6 * seg..6 * (seg + 1)] {
                        round(&mut outputs[j], rc);
                    }
                }
                if start < 4 {
                    let mut expected = original;
                    dsig_field::keccak::keccak_p(&mut expected, 24 - 6 * start);
                    assert_eq!(outputs[3 * n + i], expected);
                }
            }

            let mut pt = BinTranscript::new(b"quarter");
            let r0 = bind_and_draw_quarter_r0::<dsig_binfield::BinExt>(variant, n, b"mixed", &mut pt).unwrap();
            let (claims, proof) = prove_quarter_with_r0(&inputs, &r0, &mut pt);
            assert!(proof.has_valid_shape());
            assert_eq!(proof.rounds(), 6);
            assert_eq!(proof.boundary_count(), 8);
            assert_eq!(proof.element_count(), quarter_gkr_element_count(variant, log));
            assert_eq!(proof.element_count(), 8 + 22 + 6 * (36 + 2 * (log + 2)));
            let bytes = proof.to_bytes();
            assert_eq!(bytes[0], QUARTER_TAG);
            assert_eq!(bytes.len(), proof.proof_size_bytes());
            let decoded = GkrProof::from_bytes(&bytes).unwrap();
            assert_eq!(decoded, proof);
            let mut vt = BinTranscript::new(b"quarter");
            let r0 = bind_and_draw_quarter_r0::<dsig_binfield::BinExt>(variant, n, b"mixed", &mut vt).unwrap();
            let verified = verify_quarter_with_r0(variant, n, &r0, &decoded, &mut PlainVerifierAlgebra, &mut vt).unwrap();
            assert_eq!(claims, verified);
            assert_eq!(pt.challenge_ext(), vt.challenge_ext());
            assert_eq!(claims.len(), 8);
            let tables = outputs.chunks_exact(n).rev().chain(inputs.chunks_exact(n).rev());
            for (j, (c, states)) in claims.iter().zip(tables).enumerate() {
                assert_eq!(c.table, match j { 0 => Boundary::Output, 7 => Boundary::Input, _ => Boundary::Midpoint });
                assert_eq!(c.point.len(), ROW_VARS + log);
                assert_eq!(c.value, mle_eval_bits(&boundary_words(states), &c.point));
            }
        }
    }

    #[test]
    fn compact_direct_bit_paired_boundaries() {
        let variant = Variant::Keccak24Checkpointed;
        let mut rng = SplitMix64::new(97);
        for log in [0usize, 3, 6] {
            let n = 1usize << log;
            // Independent high inputs also cover mixed TurboSHAKE and full batches.
            let inputs: Vec<crate::State> = (0..2 * n).map(|_| [(); 25].map(|_| rng.next_u64())).collect();
            let mut outputs = inputs.clone();
            for (half, states) in outputs.chunks_exact_mut(n).enumerate() {
                for state in states {
                    for &rc in &RC[12 * half..12 * (half + 1)] {
                        round(state, rc);
                    }
                }
            }
            let mut pt = BinTranscript::new(b"compact");
            let r0 = bind_and_draw_compact_r0::<dsig_binfield::BinExt>(variant, n, b"paired", &mut pt).unwrap();
            let (claims, proof) = prove_paired_compact_with_r0(&inputs, &r0, &mut pt);
            assert!(proof.has_valid_shape());
            assert_eq!(proof.element_count(), compact_gkr_element_count(variant, log));
            assert_eq!(proof.element_count(), 4 + 22 + 12 * (36 + 2 * (log + 1)));
            if n == 64 {
                assert_eq!(gkr_element_count(variant, log) - proof.element_count(), 476);
            }
            let bytes = proof.to_bytes();
            assert_eq!(bytes.len(), proof.proof_size_bytes());
            let decoded = GkrProof::from_bytes(&bytes).unwrap();
            assert_eq!(decoded, proof);
            let mut vt = BinTranscript::new(b"compact");
            let r0 = bind_and_draw_compact_r0::<dsig_binfield::BinExt>(variant, n, b"paired", &mut vt).unwrap();
            let verified = verify_compact_with_r0(variant, n, &r0, &decoded, &mut PlainVerifierAlgebra, &mut vt).unwrap();
            assert_eq!(claims, verified);
            assert_eq!(pt.challenge_ext(), vt.challenge_ext());
            assert_eq!(claims.len(), 4);
            for (c, states) in claims.iter().zip([&outputs[n..], &outputs[..n], &inputs[n..], &inputs[..n]]) {
                assert_eq!(c.value, mle_eval_bits(&boundary_words(states), &c.point));
            }
        }
    }
}
