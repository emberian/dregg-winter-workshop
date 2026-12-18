//! Twist with one address per cycle ([`TwistParams::shared`]), after Binary Jolt's RAM (§4.3,
//! §4.6, §4.8): a cycle reads cell `a_j` and writes `rv_j + inc_j` back to it. The committed
//! columns are the address digits, one-hot with the indicator of digit value 0 left implicit
//! (`e_0 = 1 + sum of the others`), and the increments. The read value and the binary address
//! bits are claims for the consumer's columns.
//!
//! Three sum-checks and a row:
//!
//! 1. **Read checking**, over the address then the cycle, degree 2 then 3:
//!    `rv^(r') = sum_(k, j) eq(r', j) Ra(k, j) Val(k, j)`, where `Ra(k, j) = prod_c A_c(k_c, j)`
//!    is the product of the digits' full one-hot vectors and `Val(k, j)` is the initial memory
//!    plus the increments of the earlier cycles at `k`. It ends at `(r_addr, r_cyc)` with the
//!    values `Ra~(r_addr, r_cyc)` and `Val~(r_addr, r_cyc)`.
//! 2. **Value evaluation**, over the cycle, degree 3:
//!    `Val~(r_addr, r_cyc) + Init~(r_addr) = sum_j lt(j, r_cyc) Ra~(r_addr, j) inc^(j)`, ending at
//!    `r_5` with `Ra~(r_addr, r_5)` and `inc^(r_5)`.
//! 3. **Reduction**, over the cycle, degree `d + 1`: the two address-product values, the
//!    increment value, the binary address bits at `r'` (the link) and Hotwire's mirror test of
//!    every one-hot digit at its read-checking point (`sum_j eq(r_cyc, j) A_c(m, j) A_c(1 + m, j)
//!    = prod_h m_h (1 + m_h)` for every `j` exactly when each `A_c(., j)` is a unit vector), in
//!    one sum over the cycles ending at `r_6`.
//!
//! The columns are laid row by row ([`ColumnId::Row`]: cycle `j`'s increment and digits in one
//! row), so every committed claim sits at `r_6`: the prover sends the row at `r_6` (the
//! increment's 64 lanes and each digit's stored indicators), from which the verifier evaluates
//! every factor, and the opening checks the row at one random row point: one claim. A lane
//! reduction turns the word claim `rv^(r')` into a bit-column claim for the consumer.

use dsig_binfield::poly::eq_table;
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BinExt, BinTranscript, ChallengeField, GF2_64};
use dsig_field::sumcheck::{bind, encode_round_evals, reduce_round};
use dsig_field::par;

use crate::params::{ColumnClaim, ColumnId, Init, LANE_VARS, TwistError, TwistParams};
use crate::protocol::{
    AddressRound, Laps, address_bit_sums, address_round_sums, bind_statement, bucket_sums, digit_range, lane_sums, scale_by_bit,
    word_of_lanes,
};
use crate::sumcheck::{dense_round, eq_points, lane_weight, lt_points, lt_table_first_boolean};
use crate::witness::TwistWitness;

/// A proof of the one-address argument. Its shape is fixed by the parameters.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SharedProof<F = BinExt> {
    /// `rv^(r')`.
    pub rv_eval: F,
    /// `a_b~(r')` for each bit `b` of a one-hot digit, low first.
    pub link_evals: Vec<F>,
    /// Read checking: `log_k` address rounds of degree 2, then `log_t` cycle rounds of degree 3.
    pub read_rounds: Vec<Vec<F>>,
    /// `[Ra~(r_addr, r_cyc), Val~(r_addr, r_cyc)]`.
    pub read_evals: [F; 2],
    /// Value evaluation: `log_t` rounds of degree 3.
    pub value_rounds: Vec<Vec<F>>,
    /// `[Ra~(r_addr, r_5), inc^(r_5)]`.
    pub value_evals: [F; 2],
    /// Reduction: `log_t` rounds of degree [`reduction_degree`].
    pub reduce_rounds: Vec<Vec<F>>,
    /// The used entries of the row at `r_6` ([`TwistParams::row_used`]).
    pub row: Vec<F>,
    /// Lane reduction of `rv^(r')`.
    pub lane_rounds: Vec<Vec<F>>,
    pub lane_eval: F,
}

/// Degree of a reduction round: the address product times the cycle weight, at least the
/// mirror test's 3.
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
            && rounds_ok(&self.value_rounds, tau, 3)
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
        let value_rounds = rounds(&mut take, tau, 3)?;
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

/// The full one-hot vector of a digit at `x` from its row (stored indicators, `e_0` restored).
pub(crate) fn digit_at<F: ChallengeField>(row: &[F], x: &[F]) -> F {
    if row.len() == 1 {
        // A one-bit digit `a`: `A(x) = (1 + x)(1 + a) + x a`.
        return F::ONE + x[0] + row[0];
    }
    let eq = eq_table(x);
    let e0 = row.iter().fold(F::ONE, |acc, &e| acc + e);
    row.iter().zip(&eq[1..]).fold(eq[0] * e0, |acc, (&e, &w)| acc + e * w)
}

/// Which checks of the reduction are in force: [`SharedMode::SOUND`] is the protocol; the others
/// exist so the tests can show what the mirror test and the link are for.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct SharedMode {
    pub drop_mirror: bool,
    pub drop_link: bool,
}

impl SharedMode {
    pub(crate) const SOUND: Self = Self { drop_mirror: false, drop_link: false };
}

/// The batching coefficients of the reduction.
pub(crate) struct Weights<F> {
    /// The address product at `r_5`.
    pub ra5: F,
    /// The link.
    pub link: F,
    /// The increment at `r_5`.
    pub inc: F,
    /// One per bit of a one-hot digit.
    pub lambda: Vec<F>,
    /// One per one-hot digit, for its mirror test.
    pub mu: Vec<F>,
}

pub(crate) fn draw_weights<F: ChallengeField>(params: &TwistParams, mode: SharedMode, t: &mut BinTranscript) -> Weights<F> {
    let c = t.challenge_fields(3);
    let mu = t.challenge_fields((0..params.d()).filter(|&i| params.is_wide(i)).count());
    Weights {
        ra5: c[0],
        link: if mode.drop_link { F::ZERO } else { c[1] },
        inc: c[2],
        lambda: t.challenge_fields(params.wide_bits().len()),
        mu: if mode.drop_mirror { vec![F::ZERO; mu.len()] } else { mu },
    }
}

/// The link form `sum_b lambda_b bit_b` from the digits' rows (or, per cycle, from its address).
pub(crate) fn link_of_rows<F: ChallengeField>(params: &TwistParams, rows: &[&[F]], lambda: &[F]) -> F {
    let mut lambdas = lambda.iter();
    let mut out = F::ZERO;
    for i in (0..params.d()).filter(|&i| params.is_wide(i)) {
        for t in 0..params.digits[i] {
            let l = *lambdas.next().expect("one weight per bit");
            // Bit `t` of the digit is the sum of the indicators of the values with bit `t` set.
            let bit = (1..=rows[i].len()).filter(|v| (v >> t) & 1 == 1).fold(F::ZERO, |acc, v| acc + rows[i][v - 1]);
            out += l * bit;
        }
    }
    out
}

/// Each digit's stored entries of a row.
pub(crate) fn split_rows<'a, F: ChallengeField>(params: &TwistParams, row: &'a [F]) -> Vec<&'a [F]> {
    (0..params.d()).map(|i| &row[params.row_offset(i)..params.row_offset(i) + params.row_stride(i)]).collect()
}

/// The points the column claims sit at.
pub(crate) struct Points<F> {
    pub r_prime: Vec<F>,
    pub r6: Vec<F>,
    pub rho: Vec<F>,
    pub lane: Vec<F>,
}

/// The claims both sides derive: the row table at `(rho, r_6)`, from the sent row (the unused
/// entries are zero); and the external ones, `Rv` at `(lane, r')` and each bit of a one-hot digit
/// at `r'`.
pub(crate) fn claims<F: ChallengeField>(params: &TwistParams, pts: &Points<F>, row: &[F], link_evals: &[F], lane_eval: F) -> Vec<ColumnClaim<F>> {
    let eq = eq_table(&pts.rho);
    let value = row.iter().zip(&eq).fold(F::ZERO, |acc, (&e, &q)| acc + e * q);
    let mut out = vec![ColumnClaim { column: ColumnId::Row, point: [&pts.rho[..], &pts.r6[..]].concat(), value }];
    out.push(ColumnClaim { column: ColumnId::Rv, point: [&pts.lane[..], &pts.r_prime[..]].concat(), value: lane_eval });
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
/// committed columns, to open, and on [`TwistParams::external_columns`], for the consumer.
pub fn prove_shared<F: ChallengeField>(
    params: &TwistParams,
    init: &Init,
    w: &TwistWitness,
    t: &mut BinTranscript,
) -> Result<(SharedProof<F>, Vec<ColumnClaim<F>>), TwistError> {
    check_params(params, init)?;
    w.check(params)?;
    let (kappa, tau, d) = (params.log_k, params.log_t, params.d());
    let big_t = 1usize << tau;
    let mut laps = Laps::start();
    bind_statement(params, init, t);
    let r_prime = t.challenge_fields(tau);
    let eqr = eq_table(&r_prime);

    let lanes_rv = lane_sums(&w.rv, &eqr);
    let rv_eval = word_of_lanes(&lanes_rv);
    let bit_sums = address_bit_sums(&w.ra, &eqr, kappa);
    let link_evals: Vec<F> = params.wide_bits().iter().map(|&b| bit_sums[b]).collect();
    t.absorb_ext(b"twist1/rv-eval", &[rv_eval]);
    t.absorb_ext(b"twist1/link-evals", &link_evals);
    laps.lap("read value and address bits at r'");

    // ---- Read checking, address rounds. ----
    // `read_w[j] = eq(r', j) eq(bound bits, a_j)`, `plain[j] = eq(bound bits, a_j)`.
    let mut read_w = eqr.clone();
    let mut plain = vec![F::ONE; big_t];
    let mut init_bound: Vec<F> = (0..1usize << kappa).map(|k| F::from_gf64(GF2_64(init.cell(k)))).collect();
    let order: Vec<u32> = (0..big_t as u32).collect();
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
    // Two address rounds per pass over the cycles ([`pair_scan`]), then one if `log_k` is odd.
    let mut m = 0;
    while m + 2 <= kappa {
        let [d00, d10, d01, ex0, ex1, ey0, ey1, cross] = pair_scan(m, &w.ra, &w.inc, &read_w, &plain, &init_bound);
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
        scale_by_corner(&mut read_w, &corner, |j| (w.ra[j] as usize >> m) & 3);
        scale_by_corner(&mut plain, &corner, |j| (w.ra[j] as usize >> m) & 3);
        init_bound = dsig_binfield::poly::fold(&dsig_binfield::poly::fold(&init_bound, rx), ry);
        m += 2;
    }
    // The last round when `log_k` is odd.
    if m < kappa {
        let (rd, _) = address_round_sums(
            &AddressRound {
                m,
                order: &order,
                ra: &w.ra,
                wa: &w.ra,
                inc: &w.inc,
                read_w: &read_w,
                write_w: &[],
                write_plain: &plain,
                init_bound: &init_bound,
            },
            true,
            false,
        );
        let r = send(t, &mut read_rounds, rd[0], rd[1], rd[2]);
        r_addr.push(r);
        scale_by_bit(&mut read_w, r, |j| (w.ra[j] >> m) & 1 == 1);
        scale_by_bit(&mut plain, r, |j| (w.ra[j] >> m) & 1 == 1);
        init_bound = dsig_binfield::poly::fold(&init_bound, r);
    }
    drop(read_w);
    let init_eval = init_bound[0];
    drop(init_bound);
    laps.lap("read checking, address rounds");

    // ---- Read checking, cycle rounds over `[eq(r', .), Ra~(r_addr, .), Val~(r_addr, .)]`. ----
    // `plain` is now `Ra~(r_addr, j)`.
    let mut val = vec![F::ZERO; big_t];
    let mut acc = init_eval;
    for j in 0..big_t {
        val[j] = acc;
        if w.inc[j] != 0 {
            acc += plain[j].mul_gf64(GF2_64(w.inc[j]));
        }
    }
    let ra_table = plain;
    let mut tables = vec![eqr.clone(), ra_table.clone(), val];
    let mut r_cyc = Vec::with_capacity(tau);
    for _ in 0..tau {
        let msg = dense_round(&tables, 3, |v| v[0] * v[1] * v[2]);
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

    // ---- Value evaluation over `[lt(., r_cyc), Ra~(r_addr, .), inc]`. ----
    let inc_table: Vec<F> = w.inc.iter().map(|&x| F::from_gf64(GF2_64(x))).collect();
    let mut tables = vec![lt_table_first_boolean(&r_cyc), ra_table, inc_table.clone()];
    let mut value_rounds = Vec::with_capacity(tau);
    let mut r5 = Vec::with_capacity(tau);
    for _ in 0..tau {
        let msg = dense_round(&tables, 3, |v| v[0] * v[1] * v[2]);
        t.absorb_ext(b"twist1/value-round", &msg);
        let r = t.challenge_field();
        value_rounds.push(msg);
        r5.push(r);
        bind(&mut tables, r);
    }
    let value_evals = [tables[1][0], tables[2][0]];
    drop(tables);
    t.absorb_ext(b"twist1/value-evals", &value_evals);
    laps.lap("value evaluation");

    // ---- Reduction over `[eq(r_cyc), eq(r_5), eq(r'), inc, link, A_c(r_addr_c), A_c(1 + r_addr_c) (one-hot)]`. ----
    let wts = draw_weights(params, SharedMode::SOUND, t);
    let wide: Vec<usize> = (0..d).filter(|&i| params.is_wide(i)).collect();
    let link_table: Vec<F> = {
        // `sum_b lambda_b bit_b(a_j)`: a lookup on the address bits of one-hot digits.
        let bits = params.wide_bits();
        let mut by_bit = vec![F::ZERO; kappa];
        for (&b, &l) in bits.iter().zip(&wts.lambda) {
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
    let digit_table = |i: usize, x: &[F]| -> Vec<F> {
        let eq = eq_table(x);
        par::map_range(big_t, 1 << 12, |j| eq[params.digit_of(i, w.ra[j])])
    };
    let mut tables = vec![eq_table(&r_cyc), eq_table(&r5), eqr, inc_table, link_table];
    let a_base = tables.len();
    tables.extend((0..d).map(|i| digit_table(i, &r_addr[digit_range(params, i)])));
    let m_base = tables.len();
    for &i in &wide {
        let mirror: Vec<F> = r_addr[digit_range(params, i)].iter().map(|&x| F::ONE + x).collect();
        tables.push(digit_table(i, &mirror));
    }
    let (g_ra5, g_link, g_inc, mu) = (wts.ra5, wts.link, wts.inc, &wts.mu);
    let summand = |v: &[F]| {
        let prod = v[a_base..a_base + d].iter().fold(F::ONE, |a, &x| a * x);
        let mut mirror = F::ZERO;
        for (n, &i) in wide.iter().enumerate() {
            mirror += mu[n] * v[a_base + i] * v[m_base + n];
        }
        v[0] * (prod + mirror) + v[1] * (g_ra5 * prod + g_inc * v[3]) + g_link * v[2] * v[4]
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

    // ---- The rows at `r_6`, then the lane reduction. ----
    let eq6 = eq_table(&r6);
    let mut row = lane_sums(&w.inc, &eq6);
    for i in 0..d {
        let sums = bucket_sums(1 << params.digits[i], &eq6, |j| params.digit_of(i, w.ra[j]));
        row.extend(&sums[1..]);
    }
    t.absorb_ext(b"twist1/row", &row);
    let rho = t.challenge_fields(params.row_vars());
    let (lane_rounds, lane, lane_eval) = prove_rv_lanes(lanes_rv, t);

    laps.lap("rows and lane reduction");
    let pts = Points { r_prime, r6, rho, lane };
    let claims = claims(params, &pts, &row, &link_evals, lane_eval);
    let proof = SharedProof { rv_eval, link_evals, read_rounds, read_evals, value_rounds, value_evals, reduce_rounds, row, lane_rounds, lane_eval };
    Ok((proof, claims))
}

/// `s(r)` for the quadratic with `s(0) = s0`, `s(1) = s1` and leading coefficient `lead`.
fn round_value<F: ChallengeField>(s0: F, s1: F, lead: F, r: F) -> F {
    s0 + (s0 + s1 + lead) * r + lead * r * r
}

/// `weights[j] *= corner[key(j)]`.
fn scale_by_corner<F: ChallengeField>(weights: &mut [F], corner: &[F; 4], key: impl Fn(usize) -> usize + Sync) {
    par::for_each_chunk_mut(weights, 1 << 12, |off, part| {
        for (n, w) in part.iter_mut().enumerate() {
            *w *= corner[key(off + n)];
        }
    });
}

/// The eight sums of a scan over two address rounds `m` (X) and `m + 1` (Y), Binary Jolt's
/// `PackedMessage` (`binary-jolt-kernels/src/memory/pair.rs`): a read of weight `A` at cell `h`,
/// corner `c = (h >> m) & 3 = X + 2 Y`, adds `A M[h]` to `D_c` (`c < 3`; `D_11` follows from the
/// claim), `A M[h ^ 1]` to `EX_Y`, `A M[h ^ 2]` to `EY_X` and `A M[h ^ 3]` to `CROSS`, `M` the
/// memory (folded over the bound bits) before the read; a store then adds its weighted
/// increment to `M[h]`. Order `[D_00, D_10, D_01, EX_0, EX_1, EY_0, EY_1, CROSS]`.
fn pair_scan<F: ChallengeField>(m: usize, ra: &[u32], inc: &[u64], read_w: &[F], plain: &[F], mem0: &[F]) -> [F; 8] {
    let quads = mem0.len() / 4;
    let visit = |s: &mut [F; 8], a: F, c: usize, v: &[F]| {
        let mul = |x: F| if x == F::ZERO { F::ZERO } else { a * x };
        if c != 3 {
            s[c] += mul(v[c]);
        }
        s[3 + (c >> 1)] += mul(v[c ^ 1]);
        s[5 + (c & 1)] += mul(v[c ^ 2]);
        s[7] += mul(v[c ^ 3]);
    };
    let add = |s: [F; 8], o: [F; 8]| core::array::from_fn(|i| s[i] + o[i]);
    if par::threads() < 4 || quads < 16 * par::threads() {
        // One pass in time order over the whole folded memory.
        let mut mem = mem0.to_vec();
        let mut s = [F::ZERO; 8];
        for j in 0..ra.len() {
            let h = ra[j] as usize >> m;
            let base = h & !3;
            visit(&mut s, read_w[j], h & 3, &mem[base..base + 4]);
            if inc[j] != 0 {
                mem[h] += plain[j].mul_gf64(GF2_64(inc[j]));
            }
        }
        return s;
    }
    // Quads are independent: bucket the cycles by quad (time order kept within a bucket) and
    // replay the buckets in parallel, each with its quad's four running cells.
    let quad_of = |j: usize| (ra[j] as usize >> m) >> 2;
    let mut start = vec![0usize; quads + 1];
    for j in 0..ra.len() {
        start[quad_of(j) + 1] += 1;
    }
    for q in 0..quads {
        start[q + 1] += start[q];
    }
    let mut events = vec![0u32; ra.len()];
    let mut next = start.clone();
    for j in 0..ra.len() {
        let q = quad_of(j);
        events[next[q]] = j as u32;
        next[q] += 1;
    }
    drop(next);
    let chunks = (4 * par::threads()).min(quads).max(1);
    let per = events.len().div_ceil(chunks).max(1);
    let mut bounds = vec![0usize];
    for q in 1..quads {
        if start[q] >= per * bounds.len() {
            bounds.push(q);
        }
    }
    bounds.push(quads);
    par::fold_range(
        bounds.len() - 1,
        1,
        || [F::ZERO; 8],
        |mut s, b| {
            for q in bounds[b]..bounds[b + 1] {
                let mut v = [mem0[4 * q], mem0[4 * q + 1], mem0[4 * q + 2], mem0[4 * q + 3]];
                for &j in &events[start[q]..start[q + 1]] {
                    let j = j as usize;
                    let c = (ra[j] as usize >> m) & 3;
                    visit(&mut s, read_w[j], c, &v);
                    if inc[j] != 0 {
                        v[c] += plain[j].mul_gf64(GF2_64(inc[j]));
                    }
                }
            }
            s
        },
        add,
    )
}

/// The lane reduction of `rv^(r') = sum_u X^u lanes[u]` to `Rv~(lane, r')`: the rounds, the
/// lane point and the value.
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
    let (kappa, tau, d) = (params.log_k, params.log_t, params.d());
    bind_statement(params, init, t);
    let r_prime = t.challenge_fields(tau);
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
    let (r5, claim) = rounds(t, b"twist1/value-round", &proof.value_rounds, val_eval + init.eval_in(&r_addr)).ok_or(TwistError::Shape)?;
    t.absorb_ext(b"twist1/value-evals", &proof.value_evals);
    let [ra_eval5, inc_eval5] = proof.value_evals;
    if claim != lt_points(&r5, &r_cyc) * ra_eval5 * inc_eval5 {
        return Err(TwistError::CycleSumcheck);
    }

    // Reduction.
    let wts = draw_weights(params, mode, t);
    let wide: Vec<usize> = (0..d).filter(|&i| params.is_wide(i)).collect();
    let mut claim = ra_eval + wts.ra5 * ra_eval5 + wts.inc * inc_eval5;
    for (&l, &v) in wts.lambda.iter().zip(&proof.link_evals) {
        claim += wts.link * l * v;
    }
    for (&i, &m) in wide.iter().zip(&wts.mu) {
        claim += m * mirror_rhs(&r_addr[digit_range(params, i)]);
    }
    let (r6, claim) = rounds(t, b"twist1/reduce-round", &proof.reduce_rounds, claim).ok_or(TwistError::Shape)?;
    t.absorb_ext(b"twist1/row", &proof.row);
    let inc_eval = word_of_lanes(&proof.row[..64]);
    let rows = split_rows(params, &proof.row);
    let at_addr: Vec<F> = (0..d).map(|i| digit_at(rows[i], &r_addr[digit_range(params, i)])).collect();
    let prod = at_addr.iter().fold(F::ONE, |a, &x| a * x);
    let mut mirror = F::ZERO;
    for (&i, &m) in wide.iter().zip(&wts.mu) {
        let flipped: Vec<F> = r_addr[digit_range(params, i)].iter().map(|&x| F::ONE + x).collect();
        mirror += m * at_addr[i] * digit_at(rows[i], &flipped);
    }
    let link = link_of_rows(params, &rows, &wts.lambda);
    let expected = eq_points(&r_cyc, &r6) * (prod + mirror)
        + eq_points(&r5, &r6) * (wts.ra5 * prod + wts.inc * inc_eval)
        + wts.link * eq_points(&r_prime, &r6) * link;
    if claim != expected {
        return Err(TwistError::CycleSumcheck);
    }
    let rho = t.challenge_fields(params.row_vars());

    // Lane reduction of `rv^(r')`.
    let e: F = t.challenge_field();
    let (lane, claim) = rounds(t, b"twist/lane-round", &proof.lane_rounds, e * proof.rv_eval).ok_or(TwistError::Shape)?;
    t.absorb_ext(b"twist/lane-evals", &[proof.lane_eval]);
    if claim != e * proof.lane_eval * lane_weight(&lane) {
        return Err(TwistError::LaneSumcheck);
    }
    let pts = Points { r_prime, r6, rho, lane };
    Ok(claims(params, &pts, &proof.row, &proof.link_evals, proof.lane_eval))
}
