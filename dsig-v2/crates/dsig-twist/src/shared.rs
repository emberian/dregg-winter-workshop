//! Twist with one address per cycle ([`TwistParams::shared`]), after Binary Jolt's RAM (§4.3,
//! §4.6, §4.8) and its vectorized memory ports (§5.3). Cycle `j` is a port of `n = 2^nu` words
//! ([`TwistParams::port_vars`]): it reads the words `A_j, A_j + 1, ..., A_j + n - 1`, all from the
//! memory before the cycle, and writes `rv_(j, l) + inc_(j, l)` back to word `A_j + l`. The
//! committed columns are the base's address digits, one-hot with the indicator of digit value 0
//! left implicit (`e_0 = 1 + sum of the others`), and the `n` increments; nothing commits the
//! words' addresses. The read values and the base's binary address bits are claims for the
//! consumer's columns. With `n = 1` a cycle is one access.
//!
//! Word `l` of the port is reached through a carry chain over the base's digits (Binary Jolt
//! eq. 26, Fig. 14): with `B_i` the radix of digit `i`, `x_i` its coordinates of an address point
//! and `e_i` its full vector, digit 0 at offset `l` contributes the row `(T_l, C_l)`, `T_l = sum_v
//! e_0(v) eq(x_0, v + l) [v + l < B_0]` and `C_l` the same with the carry, `v + l - B_0`; each
//! later digit the matrix `[[A_i, 0], [P_i, Q_i]]`, `A_i = sum_v e_i(v) eq(x_i, v)`, `P_i = sum_(v <
//! B_i - 1) e_i(v) eq(x_i, v + 1)`, `Q_i = e_i(B_i - 1) eq(x_i, 0)`. The first entry of the row times
//! the matrices is `eq(x, A + l)` on one-hot digits, and the second, at `l = n - 1`, is the
//! overflow `[A + n - 1 >= K]`. The chain is linear in its starting row, so every weighted sum
//! over the offsets is one chain.
//!
//! Three sum-checks and a row:
//!
//! 1. **Read checking**, over the address then the cycle, degree 2 then 3:
//!    `rv^(rho, r') = sum_(k, j) eq(r', j) RA(k, j) Val(k, j)`, `RA(k, j) = sum_l eq(rho, l) [A_j + l
//!    = k]`, `Val(k, j)` the initial memory plus the increments of the earlier cycles at `k`. It
//!    ends at `(r_addr, r_cyc)` with `RA~(r_addr, r_cyc)` and `Val~(r_addr, r_cyc)`.
//! 2. **Value evaluation**, over the offset and the cycle, degree 3:
//!    `Val~(r_addr, r_cyc) + Init~(r_addr) = sum_(l, j) lt(j, r_cyc) H(l, j) inc^(l, j)`, `H(l, j) =
//!    eq(r_addr, A_j + l)`, ending at `(rho_5, r_5)` with `H~` and `inc^` there.
//! 3. **Reduction**, over the cycle, degree `d + 1`: the two address values (one carry chain),
//!    the increment value, the base's binary bits at `r'` (the link), the overflow (zero), and
//!    Hotwire's mirror test of every one-hot digit at its read-checking point (`sum_j eq(r_cyc, j)
//!    A_c(m, j) A_c(1 + m, j) = prod_h m_h (1 + m_h)` for every `j` exactly when each `A_c(., j)`
//!    is a unit vector), ending at `r_6`.
//!
//! The columns are laid row by row ([`ColumnId::Row`]), so every committed claim sits at `r_6`:
//! the prover sends the row at `r_6` (the increments' lanes and each digit's stored indicators),
//! from which the verifier evaluates every factor, and the opening checks the row at one random
//! row point: one claim. A lane reduction turns the word claim `rv^(rho, r')` into a bit-column
//! claim for the consumer.
//!
//! Without links ([`TwistParams::without_links`]) the consumer has no binary address bits: no bit
//! values are sent, and the claims include the digits' stored columns at `r_6`, whose values are in
//! the row already, from which the consumer ties an address of its own through a table a digit
//! (Lean `Dsig.Piop.TwistSharedKeys`).
//!
//! # Modes
//!
//! One prover ([`prove_shared_with_channel`]) and one verifier ([`verify_shared_with_algebra`])
//! serve every mode. The prover sends each field element through a [`TwistTx`] and the verifier
//! computes on a [`TwistAlgebra`]'s values, so a caller that pads the sends with committed
//! randomness and carries the verifier's values as linear forms (`dsig_slab::hidden`) runs the
//! argument hiding, with no second protocol; [`prove_shared`] and [`verify_shared`] are the
//! transparent mode. The verifier multiplies two sent values [`shared_hidden_products`] times.
//!
//! # Segments
//!
//! With a [`Segment`], the proof is one segment of a longer execution: the memory after its last
//! cycle is committed (`final_root`), and the memory before its first cycle may be committed too
//! (`Init::Committed`), so a segment's final memory is the next one's initial memory. After read
//! checking the prover sends `M_final~(r_addr)` (and, when committed, `M_init~(r_addr)`), each with
//! its blinding half's value, and value evaluation also proves
//! `M_final~(r_addr) + M_init~(r_addr) = sum_(l, j) H(l, j) inc^(l, j)` (in characteristic 2 the
//! final memory is the initial memory plus every increment): with `h` drawn after those values
//! its kernel is `lt(j, r_cyc) + h` and its claim gains `h (M_final~ + M_init~)`. No round and
//! no degree are added. The lane reduction then also reduces the blinded memory words
//! `(1 + b*) M~ + b* B~` at `r_addr` to claims at `(lane, r_addr, b*)` on the committed snapshots
//! (`BoundaryClaim`), which the caller opens against `final_root` and the initial root.

use dsig_binfield::poly::{eq_table, mle_eval_gf64};
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BinExt, BinTranscript, ChallengeField, GF2_64};
use dsig_field::par;
use dsig_field::sumcheck::{bind, encode_round_evals};

use crate::params::{BoundaryClaim, ColumnClaim, ColumnId, Init, LANE_VARS, TwistError, TwistParams, UmemBoundaryClaims, UmemRoot};
use crate::protocol::{
    Laps, PlainAlgebra, PlainHeader, PlainTx, TwistAlgebra, TwistHeader, TwistTx, address_bit_sums, bucket_sums, digit_range,
    lane_sums, word_of_lanes,
};
use crate::sumcheck::{dense_round, eq_points, lane_weight, lt_points, lt_table_first_boolean, product3_round};
use crate::witness::TwistWitness;
use crate::zk::{ZkBoundaryWitness, boundary_blinding_rank};

/// A proof of the one-address argument. Its shape is fixed by the parameters and, for a
/// segment, by whether the initial memory is committed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SharedProof<F = BinExt> {
    /// `rv^(rho, r')`.
    pub rv_eval: F,
    /// `a_b~(r')` for each bit `b` of a one-hot digit of the base, low first.
    pub link_evals: Vec<F>,
    /// Read checking: `log_k` address rounds of degree 2, then `log_t` cycle rounds of degree 3.
    pub read_rounds: Vec<Vec<F>>,
    /// `[RA~(r_addr, r_cyc), Val~(r_addr, r_cyc)]`.
    pub read_evals: [F; 2],
    /// A segment with a committed initial memory: `[M_init~(r_addr), B_init~(r_addr)]`.
    pub init_eval: Option<[F; 2]>,
    /// A segment: `[M_final~(r_addr), B_final~(r_addr)]`.
    pub final_eval: Option<[F; 2]>,
    /// Value evaluation: `port_vars + log_t` rounds of degree 3.
    pub value_rounds: Vec<Vec<F>>,
    /// `[H~(rho_5, r_5), inc^(rho_5, r_5)]`.
    pub value_evals: [F; 2],
    /// Reduction: `log_t` rounds of degree [`reduction_degree`].
    pub reduce_rounds: Vec<Vec<F>>,
    /// The used entries of the row at `r_6` ([`TwistParams::row_used`]).
    pub row: Vec<F>,
    /// Lane reduction of `rv^(rho, r')` (and of a segment's blinded memory words).
    pub lane_rounds: Vec<Vec<F>>,
    pub lane_eval: F,
    /// A segment: the blinded final memory at `(lane, r_addr, b*)`, then the initial one when
    /// committed.
    pub mem_lane_evals: Vec<F>,
}

/// Degree of a reduction round: the carry chain over the digits times the cycle weight, at least
/// the mirror test's 3.
pub fn reduction_degree(params: &TwistParams) -> usize {
    (params.d() + 1).max(3)
}

/// The memory ends of a segment ([`crate::shared`], "Segments"): the commitment to the memory
/// after the last cycle; the memory before the first is the statement's [`Init`], committed or
/// public.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Segment {
    pub final_root: UmemRoot,
}

/// Number of memory snapshots a proof's lane reduction reaches: none for a whole execution, the
/// final one for a segment, and the initial one too when it is committed.
fn snapshots(segment: Option<bool>) -> usize {
    match segment {
        None => 0,
        Some(init_committed) => 1 + usize::from(init_committed),
    }
}

/// Field elements a prover sends: the proof's elements. `segment` is `Some(init_committed)` for a
/// segment.
pub fn shared_hidden_sends(params: &TwistParams, segment: Option<bool>) -> usize {
    let (kappa, tau, nu) = (params.log_k, params.log_t, params.port_vars);
    let m = snapshots(segment);
    1 + params.wide_bits().len()
        + 2 * kappa
        + 3 * tau
        + 2
        + 2 * m
        + 3 * (nu + tau)
        + 2
        + tau * reduction_degree(params)
        + params.row_used()
        + 2 * LANE_VARS
        + 1
        + m
}

/// Products of two sent values the verifier takes: one at the end of read checking, one at the
/// end of value evaluation, and in the reduction's summand the carry chain (four a digit past
/// the first with ports, one without) and one mirror product per one-hot digit.
pub fn shared_hidden_products(params: &TwistParams) -> usize {
    let chain = if params.port_vars > 0 { 4 * (params.d() - 1) } else { params.d() - 1 };
    let mirrors = (0..params.d()).filter(|&i| params.is_wide(i)).count();
    2 + chain + mirrors
}

impl<F: ChallengeField> SharedProof<F> {
    fn shape_ok(&self, params: &TwistParams, segment: Option<bool>) -> bool {
        let rounds_ok = |rounds: &[Vec<F>], count: usize, deg: usize| rounds.len() == count && rounds.iter().all(|m| m.len() == deg);
        let (kappa, tau) = (params.log_k, params.log_t);
        self.link_evals.len() == params.wide_bits().len()
            && self.read_rounds.len() == kappa + tau
            && rounds_ok(&self.read_rounds[..kappa], kappa, 2)
            && rounds_ok(&self.read_rounds[kappa..], tau, 3)
            && self.init_eval.is_some() == (segment == Some(true))
            && self.final_eval.is_some() == segment.is_some()
            && rounds_ok(&self.value_rounds, params.port_vars + tau, 3)
            && rounds_ok(&self.reduce_rounds, tau, reduction_degree(params))
            && self.row.len() == params.row_used()
            && rounds_ok(&self.lane_rounds, LANE_VARS, 2)
            && self.mem_lane_evals.len() == snapshots(segment)
    }

    /// The proof's field elements in the order the prover sent them.
    pub fn elements(&self) -> Vec<F> {
        let mut out = vec![self.rv_eval];
        out.extend(&self.link_evals);
        out.extend(self.read_rounds.iter().flatten());
        out.extend(self.read_evals);
        out.extend(self.init_eval.iter().flatten());
        out.extend(self.final_eval.iter().flatten());
        out.extend(self.value_rounds.iter().flatten());
        out.extend(self.value_evals);
        out.extend(self.reduce_rounds.iter().flatten());
        out.extend(&self.row);
        out.extend(self.lane_rounds.iter().flatten());
        out.push(self.lane_eval);
        out.extend(&self.mem_lane_evals);
        out
    }

    /// Field elements the proof carries: every one was sent through the prover's channel.
    pub fn field_count(&self) -> usize {
        self.elements().len()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.exts(&self.elements());
        w.finish()
    }

    /// A proof of a whole execution.
    pub fn from_bytes(params: &TwistParams, bytes: &[u8]) -> Option<Self> {
        Self::read(params, None, bytes)
    }

    /// A proof of a segment whose initial memory is committed or not.
    pub fn from_bytes_segment(params: &TwistParams, init_committed: bool, bytes: &[u8]) -> Option<Self> {
        Self::read(params, Some(init_committed), bytes)
    }

    fn read(params: &TwistParams, segment: Option<bool>, bytes: &[u8]) -> Option<Self> {
        if !params.shared || !bytes.len().is_multiple_of(F::BYTES) {
            return None;
        }
        let mut r = Reader::new(bytes);
        let mut it = r.fields::<F>(bytes.len() / F::BYTES)?.into_iter();
        r.finish()?;
        let mut take = |n: usize| -> Option<Vec<F>> { (0..n).map(|_| it.next()).collect() };
        let rounds = |take: &mut dyn FnMut(usize) -> Option<Vec<F>>, count: usize, deg: usize| -> Option<Vec<Vec<F>>> {
            (0..count).map(|_| take(deg)).collect()
        };
        let pair = |take: &mut dyn FnMut(usize) -> Option<Vec<F>>, present: bool| -> Option<Option<[F; 2]>> {
            if present { Some(Some(take(2)?.try_into().ok()?)) } else { Some(None) }
        };
        let (kappa, tau) = (params.log_k, params.log_t);
        let rv_eval = take(1)?[0];
        let link_evals = take(params.wide_bits().len())?;
        let mut read_rounds = rounds(&mut take, kappa, 2)?;
        read_rounds.extend(rounds(&mut take, tau, 3)?);
        let read_evals = take(2)?.try_into().ok()?;
        let init_eval = pair(&mut take, segment == Some(true))?;
        let final_eval = pair(&mut take, segment.is_some())?;
        let value_rounds = rounds(&mut take, params.port_vars + tau, 3)?;
        let value_evals = take(2)?.try_into().ok()?;
        let reduce_rounds = rounds(&mut take, tau, reduction_degree(params))?;
        let row = take(params.row_used())?;
        let lane_rounds = rounds(&mut take, LANE_VARS, 2)?;
        let lane_eval = take(1)?[0];
        let mem_lane_evals = take(snapshots(segment))?;
        if it.next().is_some() {
            return None;
        }
        Some(Self {
            rv_eval,
            link_evals,
            read_rounds,
            read_evals,
            init_eval,
            final_eval,
            value_rounds,
            value_evals,
            reduce_rounds,
            row,
            lane_rounds,
            lane_eval,
            mem_lane_evals,
        })
    }
}

/// A value the verifier computes with: a field element, or a mode's stand-in for one (a sent
/// value under its pad); sums and multiples by public field elements, and products through the
/// mode ([`TwistAlgebra::mul`]).
pub(crate) trait Val<F>: Clone + From<F> + core::ops::Add<Output = Self> + core::ops::Mul<F, Output = Self> {}
impl<F, V: Clone + From<F> + core::ops::Add<Output = V> + core::ops::Mul<F, Output = V>> Val<F> for V {}

fn sum_of<F: ChallengeField, V: Val<F>>(terms: impl IntoIterator<Item = V>) -> V {
    terms.into_iter().fold(V::from(F::ZERO), |acc, x| acc + x)
}

/// `prod_h x_h (1 + x_h)`: the mirror test's right side, the product of a unit vector's
/// extension at `x` and at `1 + x`.
pub(crate) fn mirror_rhs<F: ChallengeField>(x: &[F]) -> F {
    x.iter().fold(F::ONE, |acc, &h| acc * h * (F::ONE + h))
}

/// The full vector of a digit from its stored entries: `e_0 = 1 + sum` of the stored indicators
/// of a one-hot digit, `(1 + a, a)` for a one-bit digit `a`.
pub(crate) fn full_vector<F: ChallengeField, V: Val<F>>(stored: &[V]) -> Vec<V> {
    let e0 = stored.iter().cloned().fold(V::from(F::ONE), |acc, e| acc + e);
    [e0].into_iter().chain(stored.iter().cloned()).collect()
}

/// Which checks of the reduction are in force: [`SharedMode::SOUND`] is the protocol; the others
/// exist so the tests can show what the mirror test, the link and the overflow check are for.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct SharedMode {
    pub drop_mirror: bool,
    pub drop_link: bool,
    pub drop_overflow: bool,
}

impl SharedMode {
    pub(crate) const SOUND: Self = Self { drop_mirror: false, drop_link: false, drop_overflow: false };
}

/// The batching coefficients of the reduction.
pub(crate) struct Weights<F> {
    /// The address values at `(rho_5, r_5)`.
    pub h5: F,
    /// The link.
    pub link: F,
    /// The increment at `(rho_5, r_5)`.
    pub inc: F,
    /// The overflow.
    pub overflow: F,
    /// One per bit of a one-hot digit.
    pub lambda: Vec<F>,
    /// One per one-hot digit, for its mirror test.
    pub mu: Vec<F>,
}

/// The reduction's weights, drawn by `draw(count)` (the prover's channel or the verifier's transcript).
pub(crate) fn draw_weights<F: ChallengeField>(params: &TwistParams, mode: SharedMode, draw: &mut impl FnMut(usize) -> Vec<F>) -> Weights<F> {
    let c = draw(4);
    let mu = draw((0..params.d()).filter(|&i| params.is_wide(i)).count());
    Weights {
        h5: c[0],
        link: if mode.drop_link { F::ZERO } else { c[1] },
        inc: c[2],
        overflow: if mode.drop_overflow { F::ZERO } else { c[3] },
        lambda: draw(params.wide_bits().len()),
        mu: if mode.drop_mirror { vec![F::ZERO; mu.len()] } else { mu },
    }
}

/// The weights over digit values `v` whose sums against a digit's full vector give the factors of
/// the reduction. With ports (carries), digit 0: `[T, C]` at the offsets weighted by `rho` and
/// by `rho_5`, then the overflow's `C_(n-1)`, then `A_0`; digit `i > 0`: `[A_i, P_i, Q_i]`.
/// Without, a cycle is one word at offset 0: every `C`, `P`, `Q` term and the overflow vanish and
/// `T = A_0`, so each digit has `[A_i]` alone. Then `A_c(1 + x_c)` for each one-hot digit `c`
/// (the mirror). A prover's table is the weight at its digit, a verifier's value the sum against
/// the row's full vector.
pub(crate) struct Factors<F> {
    /// Per digit, its weight vectors in the order above.
    pub weights: Vec<Vec<Vec<F>>>,
}

/// Positions of the digit-0 factors with ports: `[T, C]` at `rho`, at `rho_5`, the overflow,
/// `A_0`.
pub(crate) const G_RHO: usize = 0;
pub(crate) const G_RHO5: usize = 2;
pub(crate) const OVF: usize = 4;
pub(crate) const A0: usize = 5;

impl<F: ChallengeField> Factors<F> {
    pub(crate) fn new(params: &TwistParams, r_addr: &[F], rho: &[F], rho5: &[F]) -> Self {
        let n = params.port_words();
        let carries = params.port_vars > 0;
        let weights = (0..params.d())
            .map(|i| {
                let x = &r_addr[digit_range(params, i)];
                let radix = 1usize << params.digits[i];
                let eq = eq_table(x);
                let mut out = Vec::new();
                if !carries {
                    out.push(eq.clone());
                } else if i == 0 {
                    // `T` and `C` summed over the offsets with `eq(rho, l)` and `eq(rho_5, l)`.
                    for point in [rho, rho5] {
                        let eq_l = eq_table(point);
                        let (mut t, mut c) = (vec![F::ZERO; radix], vec![F::ZERO; radix]);
                        for v in 0..radix {
                            for (l, &wl) in eq_l.iter().enumerate() {
                                let s = v + l;
                                if s < radix { t[v] += wl * eq[s] } else { c[v] += wl * eq[s - radix] }
                            }
                        }
                        out.extend([t, c]);
                    }
                    out.push((0..radix).map(|v| if v + n - 1 >= radix { eq[v + n - 1 - radix] } else { F::ZERO }).collect());
                    out.push(eq.clone());
                } else {
                    out.push(eq.clone());
                    out.push((0..radix).map(|v| if v + 1 < radix { eq[v + 1] } else { F::ZERO }).collect());
                    out.push((0..radix).map(|v| if v + 1 == radix { eq[0] } else { F::ZERO }).collect());
                }
                if params.is_wide(i) {
                    let flipped: Vec<F> = x.iter().map(|&h| F::ONE + h).collect();
                    out.push(eq_table(&flipped));
                }
                out
            })
            .collect();
        Self { weights }
    }

    /// The factors of one cycle from each digit's full vector (or, for a prover, its one-hot value).
    pub(crate) fn values<V: Val<F>>(&self, full: &[Vec<V>]) -> Vec<Vec<V>> {
        self.weights
            .iter()
            .zip(full)
            .map(|(ws, e)| ws.iter().map(|w| sum_of::<F, V>(w.iter().zip(e).map(|(&a, b)| b.clone() * a))).collect())
            .collect()
    }
}

/// The word indicator of one cycle and one offset from factors built with `rho = rho_5` the
/// offset's Boolean point: `eq(x, A + l)` on one-hot digits.
#[cfg(test)]
pub(crate) fn word_value<F: ChallengeField>(params: &TwistParams, f: &[Vec<F>]) -> F {
    if params.port_vars == 0 {
        return f.iter().fold(F::ONE, |acc, fi| acc * fi[0]);
    }
    let (mut s0, mut s1) = (f[0][G_RHO], f[0][G_RHO + 1]);
    for fi in &f[1..] {
        s0 = s0 * fi[0] + s1 * fi[1];
        s1 *= fi[2];
    }
    s0
}

/// The reduction's summand on one cycle's values, `f[i]` digit `i`'s factors. `cyc = [eq(r_cyc),
/// eq(r_5), eq(r')]`, then the increment at `rho_5` and the link. The values are field elements
/// for the prover and the verifier's mode values for the verifier, whose products of two of them
/// go through `mul` (as many as [`shared_hidden_products`] counts, less the two final checks).
pub(crate) fn reduction_summand<F: ChallengeField, V: Val<F>>(
    params: &TwistParams,
    wts: &Weights<F>,
    cyc: [F; 3],
    inc: V,
    link: V,
    f: &[&[V]],
    mul: &mut impl FnMut(V, V) -> V,
) -> V {
    let [eq_c, eq_5, eq_p] = cyc;
    let carries = params.port_vars > 0;
    let (s0, ovf) = if carries {
        // One carry chain from the weighted starting row.
        let h5 = wts.h5 * eq_5;
        let mut s0 = f[0][G_RHO].clone() * eq_c + f[0][G_RHO5].clone() * h5;
        let mut s1 = f[0][G_RHO + 1].clone() * eq_c + f[0][G_RHO5 + 1].clone() * h5;
        let mut ovf = f[0][OVF].clone();
        for fi in &f[1..] {
            s0 = mul(s0, fi[0].clone()) + mul(s1.clone(), fi[1].clone());
            s1 = mul(s1, fi[2].clone());
            ovf = mul(ovf, fi[2].clone());
        }
        (s0, ovf)
    } else {
        // `(eq(r_cyc) + h5 eq(r_5)) prod_i A_i`.
        let mut acc = f[0][0].clone() * (eq_c + wts.h5 * eq_5);
        for fi in &f[1..] {
            acc = mul(acc, fi[0].clone());
        }
        (acc, V::from(F::ZERO))
    };
    let mut mirror = V::from(F::ZERO);
    let mut mu = wts.mu.iter();
    for (i, fi) in f.iter().enumerate() {
        if params.is_wide(i) {
            let own = if i == 0 && carries { fi[A0].clone() } else { fi[0].clone() };
            let w = *mu.next().expect("one weight per one-hot digit");
            mirror = mirror + mul(own, fi[fi.len() - 1].clone()) * w;
        }
    }
    s0 + mirror * eq_c + inc * (wts.inc * eq_5) + (link * wts.link + ovf * wts.overflow) * eq_p
}

/// The link form `sum_b lambda_b bit_b` from the base's digits' full vectors.
pub(crate) fn link_of<F: ChallengeField, V: Val<F>>(params: &TwistParams, full: &[Vec<V>], lambda: &[F]) -> V {
    let mut out = V::from(F::ZERO);
    if !params.links {
        return out;
    }
    let mut lambdas = lambda.iter();
    for i in (0..params.d()).filter(|&i| params.is_wide(i)) {
        for t in 0..params.digits[i] {
            let l = *lambdas.next().expect("one weight per bit");
            // Bit `t` of the digit is the sum of the indicators of the values with bit `t` set.
            let bit: V = sum_of::<F, V>((0..full[i].len()).filter(|v| (v >> t) & 1 == 1).map(|v| full[i][v].clone()));
            out = out + bit * l;
        }
    }
    out
}

/// Each digit's stored entries of a row.
pub(crate) fn split_rows<'a, V>(params: &TwistParams, row: &'a [V]) -> Vec<&'a [V]> {
    (0..params.d()).map(|i| &row[params.row_offset(i)..params.row_offset(i) + params.row_stride(i)]).collect()
}

/// `sum_u X^u lanes[u]`.
fn word_of<F: ChallengeField, V: Val<F>>(lanes: &[V]) -> V {
    sum_of::<F, V>(lanes.iter().enumerate().map(|(u, l)| l.clone() * F::from_gf64(GF2_64(1 << u))))
}

/// `inc^(rho_5, r_6)` from the row's increment lanes.
fn inc_of_row<F: ChallengeField, V: Val<F>>(params: &TwistParams, row: &[V], rho5: &[F]) -> V {
    let eq_l = eq_table(rho5);
    sum_of::<F, V>((0..params.port_words()).map(|l| word_of::<F, V>(&row[64 * l..64 * (l + 1)]) * eq_l[l]))
}

/// The points the column claims sit at.
pub(crate) struct Points<F> {
    pub r_prime: Vec<F>,
    pub rho: Vec<F>,
    pub r6: Vec<F>,
    pub row_point: Vec<F>,
    pub lane: Vec<F>,
}

/// The claims both sides derive: the row table at `(row_point, r_6)`, from the sent row (the
/// unused entries are zero); and the external ones, `Rv` at `(lane, rho, r')` and each bit of a
/// one-hot digit of the base at `r'`, or, without [`TwistParams::links`], the digits' stored columns
/// at `r_6`, read off the row.
pub(crate) fn claims_in<F: ChallengeField, V: Val<F>>(
    params: &TwistParams,
    pts: &Points<F>,
    row: &[V],
    link_evals: &[V],
    lane_eval: V,
) -> Vec<(ColumnId, Vec<F>, V)> {
    let eq = eq_table(&pts.row_point);
    let value = sum_of::<F, V>(row.iter().zip(&eq).map(|(e, &q)| e.clone() * q));
    let mut out = vec![(ColumnId::Row, [&pts.row_point[..], &pts.r6[..]].concat(), value)];
    out.push((ColumnId::Rv, [&pts.lane[..], &pts.rho[..], &pts.r_prime[..]].concat(), lane_eval));
    for (&b, value) in params.wide_bits().iter().zip(link_evals) {
        out.push((ColumnId::RaBit(b), pts.r_prime.clone(), value.clone()));
    }
    if !params.links {
        out.extend((params.row_offset(0)..params.row_used()).map(|e| (ColumnId::Entry(e), pts.r6.clone(), row[e].clone())));
    }
    out
}

/// [`claims_in`] as column claims, for field values.
pub(crate) fn claims<F: ChallengeField>(params: &TwistParams, pts: &Points<F>, row: &[F], link_evals: &[F], lane_eval: F) -> Vec<ColumnClaim<F>> {
    as_column_claims(claims_in(params, pts, row, link_evals, lane_eval))
}

fn as_column_claims<F: ChallengeField>(claims: Vec<(ColumnId, Vec<F>, F)>) -> Vec<ColumnClaim<F>> {
    claims.into_iter().map(|(column, point, value)| ColumnClaim { column, point, value }).collect()
}

fn check_params(params: &TwistParams, init: &Init, segment: bool) -> Result<(), TwistError> {
    params.check()?;
    if segment {
        init.check(params)?;
    } else {
        init.require_public(params)?;
    }
    if !params.shared {
        return Err(TwistError::Params("the one-address argument takes shared parameters"));
    }
    Ok(())
}

/// Bind the statement of a one-address proof into `h`: the parameters, the initial memory (its
/// image, or its root when committed) and, for a [`Segment`], the final memory's root. A caller
/// binds this, then its commitment to the row table, before [`prove_shared_with_channel`] or
/// [`verify_shared_with_algebra`] draws the first challenge.
pub fn bind_shared_header(params: &TwistParams, init: &Init, segment: Option<Segment>, h: &mut impl TwistHeader) -> Result<(), TwistError> {
    check_params(params, init, segment.is_some())?;
    h.absorb_header(b"twist/params", &params.descriptor());
    match init {
        Init::Zero => h.absorb_header(b"twist/init", b"zero"),
        Init::Image(words) => h.absorb_words(b"twist/init-image", words),
        Init::Committed(root) => h.absorb_header(b"twist/init-committed", &root.to_bytes()),
    }
    if let Some(s) = segment {
        h.absorb_header(b"twist/final-root", &s.final_root.to_bytes());
    }
    Ok(())
}
/// Prove that the witness is a consistent one-address trace on `init`. The caller must already
/// have absorbed its commitment to the columns into `t`. Returns the proof and the claims: on the
/// committed row table, to open, and on [`TwistParams::external_columns`], for the consumer.
pub fn prove_shared<F: ChallengeField>(
    params: &TwistParams,
    init: &Init,
    w: &TwistWitness,
    t: &mut BinTranscript,
) -> Result<(SharedProof<F>, Vec<ColumnClaim<F>>), TwistError> {
    bind_shared_header(params, init, None, &mut PlainHeader(t))?;
    let (proof, claims, _) = prove_shared_with_channel(params, init, w, None, &mut PlainTx(t))?;
    Ok((proof, claims))
}

/// The prover in every mode: each field element goes through `tx`, which absorbs it as it is or
/// under a pad. The caller has bound [`bind_shared_header`] and its commitment first. With
/// `boundary` the proof is a [`Segment`]'s: `boundary` holds the memory before the first cycle
/// and after the last with their blinding halves (the initial memory must be `init`'s when that
/// is public). Returns the proof (the values as sent), the clear claims on the row table and the
/// external columns, and for a segment the clear claims on the memory snapshots.
#[allow(clippy::type_complexity)]
pub fn prove_shared_with_channel<F: ChallengeField, T: TwistTx<F>>(
    params: &TwistParams,
    init: &Init,
    w: &TwistWitness,
    boundary: Option<&ZkBoundaryWitness>,
    tx: &mut T,
) -> Result<(SharedProof<F>, Vec<ColumnClaim<F>>, Option<UmemBoundaryClaims<F>>), TwistError> {
    check_params(params, init, boundary.is_some())?;
    w.check(params)?;
    if let Some(b) = boundary {
        b.check(params, init)?;
    }
    let (kappa, tau, nu, d) = (params.log_k, params.log_t, params.port_vars, params.d());
    let (big_t, n) = (1usize << tau, params.port_words());
    let cell = |k: usize| match boundary {
        Some(b) => b.init_data[k],
        None => init.cell(k),
    };
    let mut laps = Laps::start();
    let r_prime: Vec<F> = tx.draw_challenges(tau);
    let rho: Vec<F> = tx.draw_challenges(nu);
    let eqr = eq_table(&r_prime);
    let eq_rho = eq_table(&rho);
    // Access `e = j n + l` is word `l` of cycle `j`, at `A_j + l`.
    let addr: Vec<u32> = (0..big_t * n).map(|e| w.ra[e >> nu] + (e & (n - 1)) as u32).collect();
    let eq_access: Vec<F> = (0..big_t * n).map(|e| eqr[e >> nu] * eq_rho[e & (n - 1)]).collect();

    let lanes_rv = lane_sums(&w.rv, &eq_access);
    let rv_eval = word_of_lanes(&lanes_rv);
    let bit_sums = address_bit_sums(&w.ra, &eqr, kappa);
    let link_evals: Vec<F> = params.wide_bits().iter().map(|&b| bit_sums[b]).collect();
    let rv_sent = tx.send(b"twist1/rv-eval", &[rv_eval])[0];
    let link_sent = tx.send(b"twist1/link-evals", &link_evals);
    laps.lap("read values and address bits at r'");

    // ---- Read checking, address rounds. ----
    // Per access: `read_w = eq(r', j) eq(rho, l) eq(bound bits, a_e)`, `plain = eq(bound bits, a_e)`.
    let mut read_w = eq_access;
    let mut plain = vec![F::ONE; big_t * n];
    let mut init_bound: Vec<F> = (0..1usize << kappa).map(|k| F::from_gf64(GF2_64(cell(k)))).collect();
    let mut read_rounds = Vec::with_capacity(kappa + tau);
    let mut r_addr = Vec::with_capacity(kappa);
    let mut claim = rv_eval;
    let send = |tx: &mut T, rounds: &mut Vec<Vec<F>>, s0: F, s1: F, lead: F| -> F {
        let quad = |x: F| s0 + (s0 + s1 + lead) * x + lead * x * x;
        let msg = encode_round_evals(&(0..=2).map(|x| quad(F::domain_node(x))).collect::<Vec<_>>());
        rounds.push(tx.send(b"twist1/read-round", &msg));
        tx.draw_challenge()
    };
    // Two address rounds per pass over the accesses ([`pair_visit`]), then one if `log_k` is odd.
    let mut m = 0;
    while m + 2 <= kappa {
        let [d00, d10, d01, ex0, ex1, ey0, ey1, cross] = scan::<F, 4>(&Scan { m, n, addr: &addr, inc: &w.inc, read_w: &read_w, plain: &plain, mem: &init_bound }, pair_visit);
        // Round `m` (X): `s(0) = sum_(X = 0) A M[own]`, lead `sum A (M[own] + M[own ^ 1])`.
        let s0 = d00 + d01;
        let rx = send(tx, &mut read_rounds, s0, claim + s0, claim + ex0 + ex1);
        let claim_x = claim;
        claim = round_value(s0, claim_x + s0, claim_x + ex0 + ex1, rx);
        // Round `m + 1` (Y) with `X = rx`: a read at corner `(X, Y)` weighs its cells by
        // `e = eq(rx, X)`: `e^2` own, `e (1 + e)` the X-neighbour, likewise across `Y`.
        let r2 = rx * rx;
        let s0 = d00 + rx * ex0 + r2 * (d00 + d10 + ex0);
        let lead = (d00 + d01 + ey0) + r2 * (claim_x + ey0 + ey1) + (rx + r2) * (ex0 + ex1 + cross);
        let ry = send(tx, &mut read_rounds, s0, claim + s0, lead);
        claim = round_value(s0, claim + s0, lead, ry);
        r_addr.extend([rx, ry]);
        let corner = {
            let (x, y) = ([F::ONE + rx, rx], [F::ONE + ry, ry]);
            [x[0] * y[0], x[1] * y[0], x[0] * y[1], x[1] * y[1]]
        };
        scale_by(&mut read_w, &corner, |e| (addr[e] as usize >> m) & 3);
        scale_by(&mut plain, &corner, |e| (addr[e] as usize >> m) & 3);
        init_bound = dsig_binfield::poly::fold(&dsig_binfield::poly::fold(&init_bound, rx), ry);
        m += 2;
    }
    if m < kappa {
        let s = scan::<F, 2>(&Scan { m, n, addr: &addr, inc: &w.inc, read_w: &read_w, plain: &plain, mem: &init_bound }, single_visit);
        let r = send(tx, &mut read_rounds, s[0], s[1], s[2]);
        r_addr.push(r);
        let half = [F::ONE + r, r];
        scale_by(&mut read_w, &half, |e| (addr[e] as usize >> m) & 1);
        scale_by(&mut plain, &half, |e| (addr[e] as usize >> m) & 1);
        init_bound = dsig_binfield::poly::fold(&init_bound, r);
    }
    drop(read_w);
    let init_eval = init_bound[0];
    drop(init_bound);
    laps.lap("read checking, address rounds");

    // ---- Read checking, cycle rounds over `[eq(r', .), RA~(r_addr, .), Val~(r_addr, .)]`. ----
    // `plain[e]` is now `H(l, j) = eq(r_addr, A_j + l)`.
    let mut val = vec![F::ZERO; big_t];
    let mut ra = vec![F::ZERO; big_t];
    let mut acc = init_eval;
    for j in 0..big_t {
        val[j] = acc;
        for l in 0..n {
            let e = j * n + l;
            ra[j] += eq_rho[l] * plain[e];
            if w.inc[e] != 0 {
                acc += plain[e].mul_gf64(GF2_64(w.inc[e]));
            }
        }
    }
    let mut tables = vec![eqr.clone(), ra, val];
    let mut r_cyc = Vec::with_capacity(tau);
    for _ in 0..tau {
        let msg = product3_round(&tables[0], &tables[1], &tables[2]);
        read_rounds.push(tx.send(b"twist1/read-round", &msg));
        let r = tx.draw_challenge();
        r_cyc.push(r);
        bind(&mut tables, r);
    }
    let read_evals = [tables[1][0], tables[2][0]];
    drop(tables);
    let read_sent: [F; 2] = tx.send(b"twist1/read-evals", &read_evals).try_into().expect("two values");
    laps.lap("read checking, cycle rounds");

    // ---- A segment's memory at `r_addr`, then `h`. ----
    let eval_words = |words: &[u64]| mle_eval_gf64(&words.iter().map(|&x| GF2_64(x)).collect::<Vec<_>>(), &r_addr);
    let (mut init_sent, mut final_sent, mut h) = (None, None, F::ZERO);
    if let Some(b) = boundary {
        if init.is_committed() {
            let sent = tx.send(b"twist1/init-eval", &[init_eval, eval_words(&b.init_blind)]);
            init_sent = Some([sent[0], sent[1]]);
        }
        let sent = tx.send(b"twist1/final-eval", &[eval_words(&b.final_data), eval_words(&b.final_blind)]);
        final_sent = Some([sent[0], sent[1]]);
        h = tx.draw_challenge();
    }

    // ---- Value evaluation over the accesses: `[lt(j, r_cyc) + h, H(l, j), inc(l, j)]`. ----
    let lt = lt_table_first_boolean(&r_cyc);
    let inc_table: Vec<F> = w.inc.iter().map(|&x| F::from_gf64(GF2_64(x))).collect();
    let mut tables = vec![(0..big_t * n).map(|e| lt[e >> nu] + h).collect(), plain, inc_table.clone()];
    drop(lt);
    let mut value_rounds = Vec::with_capacity(nu + tau);
    let mut point5 = Vec::with_capacity(nu + tau);
    for _ in 0..nu + tau {
        let msg = product3_round(&tables[0], &tables[1], &tables[2]);
        value_rounds.push(tx.send(b"twist1/value-round", &msg));
        let r = tx.draw_challenge();
        point5.push(r);
        bind(&mut tables, r);
    }
    let value_evals = [tables[1][0], tables[2][0]];
    drop(tables);
    let r5 = point5.split_off(nu);
    let rho5 = point5;
    let value_sent: [F; 2] = tx.send(b"twist1/value-evals", &value_evals).try_into().expect("two values");
    laps.lap("value evaluation");

    // ---- Reduction over `[eq(r_cyc), eq(r_5), eq(r'), inc(rho_5, .), link, factors...]`. ----
    let wts = draw_weights(params, SharedMode::SOUND, &mut |count| tx.draw_challenges(count));
    let factors = Factors::new(params, &r_addr, &rho, &rho5);
    let link_table: Vec<F> = {
        // `sum_b lambda_b bit_b(A_j)`: a lookup on the address bits of one-hot digits.
        let mut by_bit = vec![F::ZERO; kappa];
        for (&b, &l) in params.wide_bits().iter().zip(&wts.lambda) {
            by_bit[b] = l;
        }
        par::map_range(big_t, 1 << 12, |j| {
            let mut a = w.ra[j];
            let mut s = F::ZERO;
            while a != 0 {
                s += by_bit[a.trailing_zeros() as usize];
                a &= a - 1;
            }
            s
        })
    };
    let eq_l5 = eq_table(&rho5);
    let inc5: Vec<F> = (0..big_t).map(|j| (0..n).fold(F::ZERO, |a, l| a + eq_l5[l] * inc_table[j * n + l])).collect();
    drop(inc_table);
    let mut tables = vec![eq_table(&r_cyc), eq_table(&r5), eqr, inc5, link_table];
    // Per digit, its factors (`factors.weights[i][f]` at the digit of `A_j`), in order.
    let mut layout = Vec::with_capacity(d);
    for (i, ws) in factors.weights.iter().enumerate() {
        layout.push(tables.len());
        for wv in ws {
            tables.push(par::map_range(big_t, 1 << 12, |j| wv[params.digit_of(i, w.ra[j])]));
        }
    }
    let counts: Vec<usize> = factors.weights.iter().map(Vec::len).collect();
    let summand = |v: &[F]| {
        let f: Vec<&[F]> = layout.iter().zip(&counts).map(|(&at, &c)| &v[at..at + c]).collect();
        reduction_summand(params, &wts, [v[0], v[1], v[2]], v[3], v[4], &f, &mut |x, y| x * y)
    };
    let deg = reduction_degree(params);
    let mut reduce_rounds = Vec::with_capacity(tau);
    let mut r6 = Vec::with_capacity(tau);
    for _ in 0..tau {
        let msg = dense_round(&tables, deg, summand);
        reduce_rounds.push(tx.send(b"twist1/reduce-round", &msg));
        let r = tx.draw_challenge();
        r6.push(r);
        bind(&mut tables, r);
    }
    drop(tables);
    laps.lap("reduction");

    // ---- The row at `r_6`, then the lane reduction. ----
    let eq6 = eq_table(&r6);
    let mut row = Vec::with_capacity(params.row_used());
    for l in 0..n {
        // The lanes of word `l`'s increments at `r_6`.
        let words: Vec<u64> = (0..big_t).map(|j| w.inc[j * n + l]).collect();
        row.extend(lane_sums(&words, &eq6));
    }
    for i in 0..d {
        let sums = bucket_sums(1 << params.digits[i], &eq6, |j| params.digit_of(i, w.ra[j]));
        row.extend(&sums[1..]);
    }
    let row_sent = tx.send(b"twist1/row", &row);
    let row_point: Vec<F> = tx.draw_challenges(params.row_vars());
    let mut lanes = vec![lanes_rv];
    let mut b_star = F::ZERO;
    if let Some(b) = boundary {
        b_star = tx.draw_challenge();
        if b_star == F::ZERO {
            return Err(TwistError::BlindingSpan);
        }
        let eq_addr = eq_table(&r_addr);
        let blinded = |data: &[u64], blind: &[u64]| -> Vec<F> {
            let (d, b) = (lane_sums(data, &eq_addr), lane_sums(blind, &eq_addr));
            d.into_iter().zip(b).map(|(x, y)| (F::ONE + b_star) * x + b_star * y).collect()
        };
        lanes.push(blinded(&b.final_data, &b.final_blind));
        if init.is_committed() {
            lanes.push(blinded(&b.init_data, &b.init_blind));
        }
    }
    let (lane_rounds, lane, lane_sent, lane_clear) = prove_lanes(lanes, tx);
    laps.lap("row and lane reduction");

    let mut mem = None;
    if boundary.is_some() {
        // The revealed memory claims hide the snapshots only if their blinding halves span them.
        if boundary_blinding_rank(&[(&lane[..], &r_addr[..])]) != 2 * F::BITS {
            return Err(TwistError::BlindingSpan);
        }
        let point = [&lane[..], &r_addr[..], &[b_star]].concat();
        let init = init.is_committed().then(|| BoundaryClaim { point: point.clone(), value: lane_clear[2] });
        mem = Some(UmemBoundaryClaims { init, final_mem: BoundaryClaim { point, value: lane_clear[1] } });
    }
    let pts = Points { r_prime, rho, r6, row_point, lane };
    let claims = claims(params, &pts, &row, &link_evals, lane_clear[0]);
    let proof = SharedProof {
        rv_eval: rv_sent,
        link_evals: link_sent,
        read_rounds,
        read_evals: read_sent,
        init_eval: init_sent,
        final_eval: final_sent,
        value_rounds,
        value_evals: value_sent,
        reduce_rounds,
        row: row_sent,
        lane_rounds,
        lane_eval: lane_sent[0],
        mem_lane_evals: lane_sent[1..].to_vec(),
    };
    Ok((proof, claims, mem))
}

/// `s(r)` for the quadratic with `s(0) = s0`, `s(1) = s1` and leading coefficient `lead`.
fn round_value<F: ChallengeField>(s0: F, s1: F, lead: F, r: F) -> F {
    s0 + (s0 + s1 + lead) * r + lead * r * r
}

/// `weights[e] *= by[key(e)]`.
fn scale_by<F: ChallengeField, const W: usize>(weights: &mut [F], by: &[F; W], key: impl Fn(usize) -> usize + Sync) {
    par::for_each_chunk_mut(weights, 1 << 12, |off, part| {
        for (k, w) in part.iter_mut().enumerate() {
            *w *= by[key(off + k)];
        }
    });
}

/// One scan over the accesses in time order: per cycle its `n` reads, from the memory before the
/// cycle, then its `n` writes. `mem` is the initial memory folded over the bound bits.
struct Scan<'a, F> {
    m: usize,
    n: usize,
    addr: &'a [u32],
    inc: &'a [u64],
    read_w: &'a [F],
    plain: &'a [F],
    mem: &'a [F],
}

/// A read of weight `a` at corner `c` of its window of cells `v`, into the scan's sums.
type Visit<F, const W: usize> = fn(&mut [F; 8], F, usize, &[F; W]);

/// The sums of one address round `m`: `[s(0), s(1), lead]` with `s(0) = sum_(bit 0) A M[own]`,
/// `s(1)` likewise, `lead = sum A (M[2p] + M[2p + 1])`.
fn single_visit<F: ChallengeField>(s: &mut [F; 8], a: F, c: usize, v: &[F; 2]) {
    if v[c] != F::ZERO {
        s[c] += a * v[c];
    }
    let both = v[0] + v[1];
    if both != F::ZERO {
        s[2] += a * both;
    }
}

/// The eight sums of a scan over two address rounds `m` (X) and `m + 1` (Y), Binary Jolt's
/// `PackedMessage` (`binary-jolt-kernels/src/memory/pair.rs`): a read of weight `A` at cell `h`,
/// corner `c = (h >> m) & 3 = X + 2 Y`, adds `A M[h]` to `D_c` (`c < 3`; `D_11` follows from the
/// claim), `A M[h ^ 1]` to `EX_Y`, `A M[h ^ 2]` to `EY_X` and `A M[h ^ 3]` to `CROSS`. Order
/// `[D_00, D_10, D_01, EX_0, EX_1, EY_0, EY_1, CROSS]`.
fn pair_visit<F: ChallengeField>(s: &mut [F; 8], a: F, c: usize, v: &[F; 4]) {
    let mul = |x: F| if x == F::ZERO { F::ZERO } else { a * x };
    if c != 3 {
        s[c] += mul(v[c]);
    }
    s[3 + (c >> 1)] += mul(v[c ^ 1]);
    s[5 + (c & 1)] += mul(v[c ^ 2]);
    s[7] += mul(v[c ^ 3]);
}

/// The sums of [`Visit`] over every read, with the memory a write changes in between. Windows of
/// `W` cells are independent: with four threads or more and enough windows the accesses are
/// bucketed by window (time order kept within a bucket) and the buckets replayed in parallel,
/// each with its window's running cells; otherwise one pass in time order.
fn scan<F: ChallengeField, const W: usize>(s: &Scan<'_, F>, visit: Visit<F, W>) -> [F; 8] {
    let windows = s.mem.len() / W;
    let cycles = s.addr.len() / s.n;
    let cell = |e: usize| s.addr[e] as usize >> s.m;
    let window = |e: usize| cell(e) / W;
    let corner = |e: usize| cell(e) % W;
    let write = |e: usize| s.plain[e].mul_gf64(GF2_64(s.inc[e]));
    let add = |a: [F; 8], b: [F; 8]| core::array::from_fn(|i| a[i] + b[i]);
    if par::threads() < 4 || windows < 16 * par::threads() {
        let mut mem = s.mem.to_vec();
        let mut sums = [F::ZERO; 8];
        for j in 0..cycles {
            for e in j * s.n..(j + 1) * s.n {
                let base = window(e) * W;
                visit(&mut sums, s.read_w[e], corner(e), mem[base..base + W].try_into().expect("a window"));
            }
            for e in j * s.n..(j + 1) * s.n {
                if s.inc[e] != 0 {
                    mem[cell(e)] += write(e);
                }
            }
        }
        return sums;
    }
    // Events `2 e` (read of access `e`) and `2 e + 1` (its write), per window in time order.
    let mut start = vec![0usize; windows + 1];
    for e in 0..s.addr.len() {
        start[window(e) + 1] += 2;
    }
    for q in 0..windows {
        start[q + 1] += start[q];
    }
    let mut events = vec![0u32; 2 * s.addr.len()];
    let mut next = start.clone();
    for j in 0..cycles {
        for flag in [0, 1] {
            for e in j * s.n..(j + 1) * s.n {
                let q = window(e);
                events[next[q]] = (2 * e + flag) as u32;
                next[q] += 1;
            }
        }
    }
    drop(next);
    let chunks = (4 * par::threads()).min(windows).max(1);
    let per = events.len().div_ceil(chunks).max(1);
    let mut bounds = vec![0usize];
    for q in 1..windows {
        if start[q] >= per * bounds.len() {
            bounds.push(q);
        }
    }
    bounds.push(windows);
    par::fold_range(
        bounds.len() - 1,
        1,
        || [F::ZERO; 8],
        |mut sums, b| {
            for q in bounds[b]..bounds[b + 1] {
                let mut v: [F; W] = s.mem[q * W..(q + 1) * W].try_into().expect("a window");
                for &ev in &events[start[q]..start[q + 1]] {
                    let e = (ev >> 1) as usize;
                    if ev & 1 == 0 {
                        visit(&mut sums, s.read_w[e], corner(e), &v);
                    } else if s.inc[e] != 0 {
                        v[corner(e)] += write(e);
                    }
                }
            }
            sums
        },
        add,
    )
}

/// The lane reduction of word claims `w_c = sum_u X^u lanes[c][u]` (`rv^(rho, r')` first, then a
/// segment's blinded memory words) to their lanes' values at one lane point: with `e` drawn per
/// claim, the sum-check of `sum_u X^u sum_c e_c lanes[c][u]`. Returns the rounds and the values as
/// sent, the lane point and the clear values.
pub(crate) fn prove_lanes<F: ChallengeField>(lanes: Vec<Vec<F>>, tx: &mut impl TwistTx<F>) -> (Vec<Vec<F>>, Vec<F>, Vec<F>, Vec<F>) {
    let claims = lanes.len();
    let e: Vec<F> = tx.draw_challenges(claims);
    let mut tables = vec![(0..64).map(|u| F::from_gf64(GF2_64(1 << u))).collect::<Vec<F>>()];
    tables.extend(lanes);
    let (mut rounds, mut lane) = (Vec::with_capacity(LANE_VARS), Vec::with_capacity(LANE_VARS));
    for _ in 0..LANE_VARS {
        let msg = dense_round(&tables, 2, |v| v[0] * e.iter().zip(&v[1..]).fold(F::ZERO, |acc, (&ec, &x)| acc + ec * x));
        rounds.push(tx.send(b"twist/lane-round", &msg));
        let r = tx.draw_challenge();
        lane.push(r);
        bind(&mut tables, r);
    }
    let values: Vec<F> = tables[1..].iter().map(|t| t[0]).collect();
    let sent = tx.send(b"twist/lane-evals", &values);
    (rounds, lane, sent, values)
}

/// Check a one-address proof. The caller must already have absorbed the commitment into `t`,
/// open the returned claims on committed columns against it, and check those on
/// [`TwistParams::external_columns`] against its own columns.
pub fn verify_shared<F: ChallengeField>(params: &TwistParams, init: &Init, proof: &SharedProof<F>, t: &mut BinTranscript) -> Result<Vec<ColumnClaim<F>>, TwistError> {
    verify_shared_mode(params, init, proof, t, SharedMode::SOUND)
}

pub(crate) fn verify_shared_mode<F: ChallengeField>(
    params: &TwistParams,
    init: &Init,
    proof: &SharedProof<F>,
    t: &mut BinTranscript,
    mode: SharedMode,
) -> Result<Vec<ColumnClaim<F>>, TwistError> {
    bind_shared_header(params, init, None, &mut PlainHeader(t))?;
    verify_core(params, init, None, proof, &mut PlainAlgebra, t, mode).map(as_column_claims)
}

/// The verifier in every mode: it computes on `a`'s values and states each check with
/// [`TwistAlgebra::zero`]. The caller has bound [`bind_shared_header`] and its commitment first.
/// For a [`Segment`], `segment` holds the claims on the memory snapshots as the prover revealed
/// them (their points and values are public: the caller opens them against the snapshots' roots),
/// and the verifier checks the proof's lane values against them. Returns the claims on the row
/// table and the external columns, with values in `a`'s mode.
#[allow(clippy::type_complexity)]
pub fn verify_shared_with_algebra<F: ChallengeField, A: TwistAlgebra<F>>(
    params: &TwistParams,
    init: &Init,
    segment: Option<&UmemBoundaryClaims<F>>,
    proof: &SharedProof<F>,
    a: &mut A,
    t: &mut BinTranscript,
) -> Result<Vec<(ColumnId, Vec<F>, A::V)>, TwistError> {
    verify_core(params, init, segment, proof, a, t, SharedMode::SOUND)
}

#[allow(clippy::type_complexity)]
fn verify_core<F: ChallengeField, A: TwistAlgebra<F>>(
    params: &TwistParams,
    init: &Init,
    segment: Option<&UmemBoundaryClaims<F>>,
    proof: &SharedProof<F>,
    a: &mut A,
    t: &mut BinTranscript,
    mode: SharedMode,
) -> Result<Vec<(ColumnId, Vec<F>, A::V)>, TwistError> {
    check_params(params, init, segment.is_some())?;
    let committed = init.is_committed();
    if !proof.shape_ok(params, segment.map(|_| committed)) || segment.is_some_and(|s| s.init.is_some() != committed) {
        return Err(TwistError::Shape);
    }
    let (kappa, tau, nu, d) = (params.log_k, params.log_t, params.port_vars, params.d());
    let r_prime: Vec<F> = t.challenge_fields(tau);
    let rho: Vec<F> = t.challenge_fields(nu);
    let rv = a.recv(t, b"twist1/rv-eval", &[proof.rv_eval]).remove(0);
    let links = a.recv(t, b"twist1/link-evals", &proof.link_evals);

    let rounds = |a: &mut A, t: &mut BinTranscript, label: &[u8], msgs: &[Vec<F>], mut claim: A::V| -> Option<(Vec<F>, A::V)> {
        let mut point = Vec::with_capacity(msgs.len());
        for msg in msgs {
            let m = a.recv(t, label, msg);
            let r: F = t.challenge_field();
            claim = a.reduce_round(claim, &m, msg.len(), r)?;
            point.push(r);
        }
        Some((point, claim))
    };

    // Read checking.
    let (mut point, claim) = rounds(a, t, b"twist1/read-round", &proof.read_rounds, rv.clone()).ok_or(TwistError::Shape)?;
    let r_cyc = point.split_off(kappa);
    let r_addr = point;
    let read = a.recv(t, b"twist1/read-evals", &proof.read_evals);
    let (ra_eval, val_eval) = (read[0].clone(), read[1].clone());
    let ra_val = a.mul(ra_eval.clone(), val_eval.clone());
    if !a.zero(claim + ra_val * eq_points(&r_prime, &r_cyc)) {
        return Err(TwistError::MainSumcheck);
    }

    // A segment's memory at `r_addr`, then `h`.
    let init_pair = proof.init_eval.map(|p| a.recv(t, b"twist1/init-eval", &p));
    let final_pair = proof.final_eval.map(|p| a.recv(t, b"twist1/final-eval", &p));
    let h: F = if segment.is_some() { t.challenge_field() } else { F::ZERO };
    let init_word = match &init_pair {
        Some(pair) => pair[0].clone(),
        None => A::V::from(init.eval_in(&r_addr)),
    };

    // Value evaluation: `Val~ + Init~ (+ h (M_final~ + Init~))`.
    let mut claim = val_eval + init_word.clone();
    if let Some(pair) = &final_pair {
        claim = claim + (pair[0].clone() + init_word) * h;
    }
    let (mut point5, claim) = rounds(a, t, b"twist1/value-round", &proof.value_rounds, claim).ok_or(TwistError::Shape)?;
    let r5 = point5.split_off(nu);
    let rho5 = point5;
    let value = a.recv(t, b"twist1/value-evals", &proof.value_evals);
    let (h5, inc5) = (value[0].clone(), value[1].clone());
    let h5_inc5 = a.mul(h5.clone(), inc5.clone());
    if !a.zero(claim + h5_inc5 * (lt_points(&r5, &r_cyc) + h)) {
        return Err(TwistError::CycleSumcheck);
    }

    // Reduction.
    let wts = draw_weights(params, mode, &mut |count| t.challenge_fields(count));
    let mut claim = ra_eval + h5 * wts.h5 + inc5 * wts.inc;
    for (&l, v) in wts.lambda.iter().zip(&links) {
        claim = claim + v.clone() * (wts.link * l);
    }
    let mut mu = wts.mu.iter();
    for i in (0..d).filter(|&i| params.is_wide(i)) {
        claim = claim + A::V::from(*mu.next().expect("one weight per one-hot digit") * mirror_rhs(&r_addr[digit_range(params, i)]));
    }
    let (r6, claim) = rounds(a, t, b"twist1/reduce-round", &proof.reduce_rounds, claim).ok_or(TwistError::Shape)?;
    let row = a.recv(t, b"twist1/row", &proof.row);
    let full: Vec<Vec<A::V>> = split_rows(params, &row).into_iter().map(full_vector::<F, A::V>).collect();
    let values = Factors::new(params, &r_addr, &rho, &rho5).values(&full);
    let f: Vec<&[A::V]> = values.iter().map(Vec::as_slice).collect();
    let cyc = [eq_points(&r_cyc, &r6), eq_points(&r5, &r6), eq_points(&r_prime, &r6)];
    let inc_row = inc_of_row(params, &row, &rho5);
    let link_row = link_of(params, &full, &wts.lambda);
    let expected = reduction_summand(params, &wts, cyc, inc_row, link_row, &f, &mut |x, y| a.mul(x, y));
    if !a.zero(claim + expected) {
        return Err(TwistError::CycleSumcheck);
    }
    let row_point: Vec<F> = t.challenge_fields(params.row_vars());

    // Lane reduction of `rv^(rho, r')` and a segment's blinded memory words.
    let mut words = vec![rv];
    let mut b_star = F::ZERO;
    if let Some(pair) = &final_pair {
        b_star = t.challenge_field();
        if b_star == F::ZERO {
            return Err(TwistError::BlindingSpan);
        }
        let blinded = |p: &[A::V]| p[0].clone() * (F::ONE + b_star) + p[1].clone() * b_star;
        words.push(blinded(pair));
        if let Some(pair) = &init_pair {
            words.push(blinded(pair));
        }
    }
    let e: Vec<F> = t.challenge_fields(words.len());
    let claim = words.into_iter().zip(&e).fold(A::V::from(F::ZERO), |acc, (w, &ec)| acc + w * ec);
    let (lane, claim) = rounds(a, t, b"twist/lane-round", &proof.lane_rounds, claim).ok_or(TwistError::Shape)?;
    let sent: Vec<F> = [&[proof.lane_eval][..], &proof.mem_lane_evals].concat();
    let lane_evals = a.recv(t, b"twist/lane-evals", &sent);
    let batched = lane_evals.iter().zip(&e).fold(A::V::from(F::ZERO), |acc, (v, &ec)| acc + v.clone() * ec);
    if !a.zero(claim + batched * lane_weight(&lane)) {
        return Err(TwistError::LaneSumcheck);
    }
    if let Some(s) = segment {
        let point = [&lane[..], &r_addr[..], &[b_star]].concat();
        let expected = core::iter::once(&s.final_mem).chain(&s.init);
        for (claim, value) in expected.zip(&lane_evals[1..]) {
            if claim.point != point {
                return Err(TwistError::Shape);
            }
            if !a.zero(value.clone() + A::V::from(claim.value)) {
                return Err(TwistError::LaneSumcheck);
            }
        }
    }
    let pts = Points { r_prime, rho, r6, row_point, lane };
    Ok(claims_in(params, &pts, &row, &links, lane_evals[0].clone()))
}
