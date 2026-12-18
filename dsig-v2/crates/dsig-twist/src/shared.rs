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

use dsig_binfield::poly::eq_table;
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BinExt, BinTranscript, ChallengeField, GF2_64};
use dsig_field::par;
use dsig_field::sumcheck::{bind, encode_round_evals, reduce_round};

use crate::params::{ColumnClaim, ColumnId, Init, LANE_VARS, TwistError, TwistParams};
use crate::protocol::{Laps, address_bit_sums, bind_statement, bucket_sums, digit_range, lane_sums, word_of_lanes};
use crate::sumcheck::{dense_round, eq_points, lane_weight, lt_points, lt_table_first_boolean, product3_round};
use crate::witness::TwistWitness;

/// A proof of the one-address argument. Its shape is fixed by the parameters.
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
    /// Value evaluation: `port_vars + log_t` rounds of degree 3.
    pub value_rounds: Vec<Vec<F>>,
    /// `[H~(rho_5, r_5), inc^(rho_5, r_5)]`.
    pub value_evals: [F; 2],
    /// Reduction: `log_t` rounds of degree [`reduction_degree`].
    pub reduce_rounds: Vec<Vec<F>>,
    /// The used entries of the row at `r_6` ([`TwistParams::row_used`]).
    pub row: Vec<F>,
    /// Lane reduction of `rv^(rho, r')`.
    pub lane_rounds: Vec<Vec<F>>,
    pub lane_eval: F,
}

/// Degree of a reduction round: the carry chain over the digits times the cycle weight, at least
/// the mirror test's 3.
pub fn reduction_degree(params: &TwistParams) -> usize {
    (params.d() + 1).max(3)
}

impl<F: ChallengeField> SharedProof<F> {
    fn shape_ok(&self, params: &TwistParams) -> bool {
        let rounds_ok = |rounds: &[Vec<F>], count: usize, deg: usize| rounds.len() == count && rounds.iter().all(|m| m.len() == deg);
        let (kappa, tau) = (params.log_k, params.log_t);
        self.link_evals.len() == params.wide_bits().len()
            && self.read_rounds.len() == kappa + tau
            && rounds_ok(&self.read_rounds[..kappa], kappa, 2)
            && rounds_ok(&self.read_rounds[kappa..], tau, 3)
            && rounds_ok(&self.value_rounds, params.port_vars + tau, 3)
            && rounds_ok(&self.reduce_rounds, tau, reduction_degree(params))
            && self.row.len() == params.row_used()
            && rounds_ok(&self.lane_rounds, LANE_VARS, 2)
    }

    fn elements(&self) -> Vec<F> {
        let mut out = vec![self.rv_eval];
        out.extend(&self.link_evals);
        out.extend(self.read_rounds.iter().flatten());
        out.extend(self.read_evals);
        out.extend(self.value_rounds.iter().flatten());
        out.extend(self.value_evals);
        out.extend(self.reduce_rounds.iter().flatten());
        out.extend(&self.row);
        out.extend(self.lane_rounds.iter().flatten());
        out.push(self.lane_eval);
        out
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.exts(&self.elements());
        w.finish()
    }

    pub fn from_bytes(params: &TwistParams, bytes: &[u8]) -> Option<Self> {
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
        let (kappa, tau) = (params.log_k, params.log_t);
        let rv_eval = take(1)?[0];
        let link_evals = take(params.wide_bits().len())?;
        let mut read_rounds = rounds(&mut take, kappa, 2)?;
        read_rounds.extend(rounds(&mut take, tau, 3)?);
        let read_evals = take(2)?.try_into().ok()?;
        let value_rounds = rounds(&mut take, params.port_vars + tau, 3)?;
        let value_evals = take(2)?.try_into().ok()?;
        let reduce_rounds = rounds(&mut take, tau, reduction_degree(params))?;
        let row = take(params.row_used())?;
        let lane_rounds = rounds(&mut take, LANE_VARS, 2)?;
        let lane_eval = take(1)?[0];
        if it.next().is_some() {
            return None;
        }
        Some(Self { rv_eval, link_evals, read_rounds, read_evals, value_rounds, value_evals, reduce_rounds, row, lane_rounds, lane_eval })
    }
}

/// `prod_h x_h (1 + x_h)`: the mirror test's right side, the product of a unit vector's
/// extension at `x` and at `1 + x`.
pub(crate) fn mirror_rhs<F: ChallengeField>(x: &[F]) -> F {
    x.iter().fold(F::ONE, |acc, &h| acc * h * (F::ONE + h))
}

/// The full vector of a digit from its stored entries: `e_0 = 1 + sum` of the stored indicators
/// of a one-hot digit, `(1 + a, a)` for a one-bit digit `a`.
pub(crate) fn full_vector<F: ChallengeField>(stored: &[F]) -> Vec<F> {
    let e0 = stored.iter().fold(F::ONE, |acc, &e| acc + e);
    [e0].into_iter().chain(stored.iter().copied()).collect()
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

pub(crate) fn draw_weights<F: ChallengeField>(params: &TwistParams, mode: SharedMode, t: &mut BinTranscript) -> Weights<F> {
    let c = t.challenge_fields(4);
    let mu = t.challenge_fields((0..params.d()).filter(|&i| params.is_wide(i)).count());
    Weights {
        h5: c[0],
        link: if mode.drop_link { F::ZERO } else { c[1] },
        inc: c[2],
        overflow: if mode.drop_overflow { F::ZERO } else { c[3] },
        lambda: t.challenge_fields(params.wide_bits().len()),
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
    pub(crate) fn values(&self, full: &[Vec<F>]) -> Vec<Vec<F>> {
        self.weights
            .iter()
            .zip(full)
            .map(|(ws, e)| ws.iter().map(|w| w.iter().zip(e).fold(F::ZERO, |acc, (&a, &b)| acc + a * b)).collect())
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
/// eq(r_5), eq(r')]`, then the increment at `rho_5` and the link.
pub(crate) fn reduction_summand<F: ChallengeField>(params: &TwistParams, wts: &Weights<F>, cyc: [F; 3], inc: F, link: F, f: &[&[F]]) -> F {
    let [eq_c, eq_5, eq_p] = cyc;
    let carries = params.port_vars > 0;
    let (s0, ovf) = if carries {
        // One carry chain from the weighted starting row.
        let mut s0 = eq_c * f[0][G_RHO] + wts.h5 * eq_5 * f[0][G_RHO5];
        let mut s1 = eq_c * f[0][G_RHO + 1] + wts.h5 * eq_5 * f[0][G_RHO5 + 1];
        let mut ovf = f[0][OVF];
        for fi in &f[1..] {
            s0 = s0 * fi[0] + s1 * fi[1];
            s1 *= fi[2];
            ovf *= fi[2];
        }
        (s0, ovf)
    } else {
        // `(eq(r_cyc) + h5 eq(r_5)) prod_i A_i`.
        (f.iter().fold(eq_c + wts.h5 * eq_5, |acc, fi| acc * fi[0]), F::ZERO)
    };
    let mut mirror = F::ZERO;
    let mut mu = wts.mu.iter();
    for (i, fi) in f.iter().enumerate() {
        if params.is_wide(i) {
            let own = if i == 0 && carries { fi[A0] } else { fi[0] };
            mirror += *mu.next().expect("one weight per one-hot digit") * own * fi[fi.len() - 1];
        }
    }
    s0 + eq_c * mirror + wts.inc * eq_5 * inc + eq_p * (wts.link * link + wts.overflow * ovf)
}

/// The link form `sum_b lambda_b bit_b` from the base's digits' full vectors.
pub(crate) fn link_of<F: ChallengeField>(params: &TwistParams, full: &[Vec<F>], lambda: &[F]) -> F {
    let mut lambdas = lambda.iter();
    let mut out = F::ZERO;
    for i in (0..params.d()).filter(|&i| params.is_wide(i)) {
        for t in 0..params.digits[i] {
            let l = *lambdas.next().expect("one weight per bit");
            // Bit `t` of the digit is the sum of the indicators of the values with bit `t` set.
            let bit = (0..full[i].len()).filter(|v| (v >> t) & 1 == 1).fold(F::ZERO, |acc, v| acc + full[i][v]);
            out += l * bit;
        }
    }
    out
}

/// Each digit's stored entries of a row.
pub(crate) fn split_rows<'a, F: ChallengeField>(params: &TwistParams, row: &'a [F]) -> Vec<&'a [F]> {
    (0..params.d()).map(|i| &row[params.row_offset(i)..params.row_offset(i) + params.row_stride(i)]).collect()
}

/// `inc^(rho_5, r_6)` from the row's increment lanes.
fn inc_of_row<F: ChallengeField>(params: &TwistParams, row: &[F], rho5: &[F]) -> F {
    let eq_l = eq_table(rho5);
    (0..params.port_words()).fold(F::ZERO, |acc, l| acc + eq_l[l] * word_of_lanes(&row[64 * l..64 * (l + 1)]))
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
/// one-hot digit of the base at `r'`.
pub(crate) fn claims<F: ChallengeField>(params: &TwistParams, pts: &Points<F>, row: &[F], link_evals: &[F], lane_eval: F) -> Vec<ColumnClaim<F>> {
    let eq = eq_table(&pts.row_point);
    let value = row.iter().zip(&eq).fold(F::ZERO, |acc, (&e, &q)| acc + e * q);
    let mut out = vec![ColumnClaim { column: ColumnId::Row, point: [&pts.row_point[..], &pts.r6[..]].concat(), value }];
    out.push(ColumnClaim { column: ColumnId::Rv, point: [&pts.lane[..], &pts.rho[..], &pts.r_prime[..]].concat(), value: lane_eval });
    for (&b, &value) in params.wide_bits().iter().zip(link_evals) {
        out.push(ColumnClaim { column: ColumnId::RaBit(b), point: pts.r_prime.clone(), value });
    }
    out
}

fn check_params(params: &TwistParams, init: &Init) -> Result<(), TwistError> {
    params.check()?;
    init.require_public(params)?;
    if !params.shared {
        return Err(TwistError::Params("the one-address argument takes shared parameters"));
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
    check_params(params, init)?;
    w.check(params)?;
    let (kappa, tau, nu, d) = (params.log_k, params.log_t, params.port_vars, params.d());
    let (big_t, n) = (1usize << tau, params.port_words());
    let mut laps = Laps::start();
    bind_statement(params, init, t);
    let r_prime = t.challenge_fields(tau);
    let rho = t.challenge_fields(nu);
    let eqr = eq_table(&r_prime);
    let eq_rho = eq_table(&rho);
    // Access `e = j n + l` is word `l` of cycle `j`, at `A_j + l`.
    let addr: Vec<u32> = (0..big_t * n).map(|e| w.ra[e >> nu] + (e & (n - 1)) as u32).collect();
    let eq_access: Vec<F> = (0..big_t * n).map(|e| eqr[e >> nu] * eq_rho[e & (n - 1)]).collect();

    let lanes_rv = lane_sums(&w.rv, &eq_access);
    let rv_eval = word_of_lanes(&lanes_rv);
    let bit_sums = address_bit_sums(&w.ra, &eqr, kappa);
    let link_evals: Vec<F> = params.wide_bits().iter().map(|&b| bit_sums[b]).collect();
    t.absorb_ext(b"twist1/rv-eval", &[rv_eval]);
    t.absorb_ext(b"twist1/link-evals", &link_evals);
    laps.lap("read values and address bits at r'");

    // ---- Read checking, address rounds. ----
    // Per access: `read_w = eq(r', j) eq(rho, l) eq(bound bits, a_e)`, `plain = eq(bound bits, a_e)`.
    let mut read_w = eq_access;
    let mut plain = vec![F::ONE; big_t * n];
    let mut init_bound: Vec<F> = (0..1usize << kappa).map(|k| F::from_gf64(GF2_64(init.cell(k)))).collect();
    let mut read_rounds = Vec::with_capacity(kappa + tau);
    let mut r_addr = Vec::with_capacity(kappa);
    let mut claim = rv_eval;
    let send = |t: &mut BinTranscript, rounds: &mut Vec<Vec<F>>, s0: F, s1: F, lead: F| -> F {
        let quad = |x: F| s0 + (s0 + s1 + lead) * x + lead * x * x;
        let msg = encode_round_evals(&(0..=2).map(|x| quad(F::domain_node(x))).collect::<Vec<_>>());
        t.absorb_ext(b"twist1/read-round", &msg);
        rounds.push(msg);
        t.challenge_field()
    };
    // Two address rounds per pass over the accesses ([`pair_visit`]), then one if `log_k` is odd.
    let mut m = 0;
    while m + 2 <= kappa {
        let [d00, d10, d01, ex0, ex1, ey0, ey1, cross] = scan::<F, 4>(&Scan { m, n, addr: &addr, inc: &w.inc, read_w: &read_w, plain: &plain, mem: &init_bound }, pair_visit);
        // Round `m` (X): `s(0) = sum_(X = 0) A M[own]`, lead `sum A (M[own] + M[own ^ 1])`.
        let s0 = d00 + d01;
        let rx = send(t, &mut read_rounds, s0, claim + s0, claim + ex0 + ex1);
        let claim_x = claim;
        claim = round_value(s0, claim_x + s0, claim_x + ex0 + ex1, rx);
        // Round `m + 1` (Y) with `X = rx`: a read at corner `(X, Y)` weighs its cells by
        // `e = eq(rx, X)`: `e^2` own, `e (1 + e)` the X-neighbour, likewise across `Y`.
        let r2 = rx * rx;
        let s0 = d00 + rx * ex0 + r2 * (d00 + d10 + ex0);
        let lead = (d00 + d01 + ey0) + r2 * (claim_x + ey0 + ey1) + (rx + r2) * (ex0 + ex1 + cross);
        let ry = send(t, &mut read_rounds, s0, claim + s0, lead);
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
        let r = send(t, &mut read_rounds, s[0], s[1], s[2]);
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
        t.absorb_ext(b"twist1/read-round", &msg);
        let r = t.challenge_field();
        read_rounds.push(msg);
        r_cyc.push(r);
        bind(&mut tables, r);
    }
    let read_evals = [tables[1][0], tables[2][0]];
    drop(tables);
    t.absorb_ext(b"twist1/read-evals", &read_evals);
    laps.lap("read checking, cycle rounds");

    // ---- Value evaluation over the accesses: `[lt(j, r_cyc), H(l, j), inc(l, j)]`. ----
    let lt = lt_table_first_boolean(&r_cyc);
    let inc_table: Vec<F> = w.inc.iter().map(|&x| F::from_gf64(GF2_64(x))).collect();
    let mut tables = vec![(0..big_t * n).map(|e| lt[e >> nu]).collect(), plain, inc_table.clone()];
    drop(lt);
    let mut value_rounds = Vec::with_capacity(nu + tau);
    let mut point5 = Vec::with_capacity(nu + tau);
    for _ in 0..nu + tau {
        let msg = product3_round(&tables[0], &tables[1], &tables[2]);
        t.absorb_ext(b"twist1/value-round", &msg);
        let r = t.challenge_field();
        value_rounds.push(msg);
        point5.push(r);
        bind(&mut tables, r);
    }
    let value_evals = [tables[1][0], tables[2][0]];
    drop(tables);
    let r5 = point5.split_off(nu);
    let rho5 = point5;
    t.absorb_ext(b"twist1/value-evals", &value_evals);
    laps.lap("value evaluation");

    // ---- Reduction over `[eq(r_cyc), eq(r_5), eq(r'), inc(rho_5, .), link, factors...]`. ----
    let wts = draw_weights(params, SharedMode::SOUND, t);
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
        reduction_summand(params, &wts, [v[0], v[1], v[2]], v[3], v[4], &f)
    };
    let deg = reduction_degree(params);
    let mut reduce_rounds = Vec::with_capacity(tau);
    let mut r6 = Vec::with_capacity(tau);
    for _ in 0..tau {
        let msg = dense_round(&tables, deg, summand);
        t.absorb_ext(b"twist1/reduce-round", &msg);
        let r = t.challenge_field();
        reduce_rounds.push(msg);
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
    t.absorb_ext(b"twist1/row", &row);
    let row_point = t.challenge_fields(params.row_vars());
    let (lane_rounds, lane, lane_eval) = prove_rv_lanes(lanes_rv, t);
    laps.lap("row and lane reduction");

    let pts = Points { r_prime, rho, r6, row_point, lane };
    let claims = claims(params, &pts, &row, &link_evals, lane_eval);
    let proof = SharedProof { rv_eval, link_evals, read_rounds, read_evals, value_rounds, value_evals, reduce_rounds, row, lane_rounds, lane_eval };
    Ok((proof, claims))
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

/// The lane reduction of `rv^(rho, r') = sum_u X^u lanes[u]` to `Rv~(lane, rho, r')`: the rounds,
/// the lane point and the value.
pub(crate) fn prove_rv_lanes<F: ChallengeField>(lanes: Vec<F>, t: &mut BinTranscript) -> (Vec<Vec<F>>, Vec<F>, F) {
    let e: F = t.challenge_field();
    let mut tables = vec![(0..64).map(|u| F::from_gf64(GF2_64(1 << u))).collect::<Vec<F>>(), lanes];
    let (mut rounds, mut lane) = (Vec::with_capacity(LANE_VARS), Vec::with_capacity(LANE_VARS));
    for _ in 0..LANE_VARS {
        let msg = dense_round(&tables, 2, |v| e * v[0] * v[1]);
        t.absorb_ext(b"twist/lane-round", &msg);
        let r = t.challenge_field();
        rounds.push(msg);
        lane.push(r);
        bind(&mut tables, r);
    }
    let value = tables[1][0];
    t.absorb_ext(b"twist/lane-evals", &[value]);
    (rounds, lane, value)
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
    check_params(params, init)?;
    if !proof.shape_ok(params) {
        return Err(TwistError::Shape);
    }
    let (kappa, tau, nu, d) = (params.log_k, params.log_t, params.port_vars, params.d());
    bind_statement(params, init, t);
    let r_prime = t.challenge_fields(tau);
    let rho = t.challenge_fields(nu);
    t.absorb_ext(b"twist1/rv-eval", &[proof.rv_eval]);
    t.absorb_ext(b"twist1/link-evals", &proof.link_evals);

    let rounds = |t: &mut BinTranscript, label: &[u8], msgs: &[Vec<F>], mut claim: F| -> Option<(Vec<F>, F)> {
        let mut point = Vec::with_capacity(msgs.len());
        for msg in msgs {
            t.absorb_ext(label, msg);
            let r = t.challenge_field();
            claim = reduce_round(claim, msg, msg.len(), r)?;
            point.push(r);
        }
        Some((point, claim))
    };

    // Read checking.
    let (mut point, claim) = rounds(t, b"twist1/read-round", &proof.read_rounds, proof.rv_eval).ok_or(TwistError::Shape)?;
    let r_cyc = point.split_off(kappa);
    let r_addr = point;
    t.absorb_ext(b"twist1/read-evals", &proof.read_evals);
    let [ra_eval, val_eval] = proof.read_evals;
    if claim != eq_points(&r_prime, &r_cyc) * ra_eval * val_eval {
        return Err(TwistError::MainSumcheck);
    }

    // Value evaluation.
    let (mut point5, claim) = rounds(t, b"twist1/value-round", &proof.value_rounds, val_eval + init.eval_in(&r_addr)).ok_or(TwistError::Shape)?;
    let r5 = point5.split_off(nu);
    let rho5 = point5;
    t.absorb_ext(b"twist1/value-evals", &proof.value_evals);
    let [h5, inc5] = proof.value_evals;
    if claim != lt_points(&r5, &r_cyc) * h5 * inc5 {
        return Err(TwistError::CycleSumcheck);
    }

    // Reduction.
    let wts = draw_weights(params, mode, t);
    let mut claim = ra_eval + wts.h5 * h5 + wts.inc * inc5;
    for (&l, &v) in wts.lambda.iter().zip(&proof.link_evals) {
        claim += wts.link * l * v;
    }
    let mut mu = wts.mu.iter();
    for i in (0..d).filter(|&i| params.is_wide(i)) {
        claim += *mu.next().expect("one weight per one-hot digit") * mirror_rhs(&r_addr[digit_range(params, i)]);
    }
    let (r6, claim) = rounds(t, b"twist1/reduce-round", &proof.reduce_rounds, claim).ok_or(TwistError::Shape)?;
    t.absorb_ext(b"twist1/row", &proof.row);
    let full: Vec<Vec<F>> = split_rows(params, &proof.row).into_iter().map(full_vector).collect();
    let values = Factors::new(params, &r_addr, &rho, &rho5).values(&full);
    let f: Vec<&[F]> = values.iter().map(Vec::as_slice).collect();
    let cyc = [eq_points(&r_cyc, &r6), eq_points(&r5, &r6), eq_points(&r_prime, &r6)];
    let expected = reduction_summand(params, &wts, cyc, inc_of_row(params, &proof.row, &rho5), link_of(params, &full, &wts.lambda), &f);
    if claim != expected {
        return Err(TwistError::CycleSumcheck);
    }
    let row_point = t.challenge_fields(params.row_vars());

    // Lane reduction of `rv^(rho, r')`.
    let e: F = t.challenge_field();
    let (lane, claim) = rounds(t, b"twist/lane-round", &proof.lane_rounds, e * proof.rv_eval).ok_or(TwistError::Shape)?;
    t.absorb_ext(b"twist/lane-evals", &[proof.lane_eval]);
    if claim != e * proof.lane_eval * lane_weight(&lane) {
        return Err(TwistError::LaneSumcheck);
    }
    let pts = Points { r_prime, rho, r6, row_point, lane };
    Ok(claims(params, &pts, &proof.row, &proof.link_evals, proof.lane_eval))
}
