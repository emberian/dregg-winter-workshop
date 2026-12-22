//! The Twist PIOP: prover, verifier, and the claims they leave on committed columns.
//!
//! Notation follows `notes/twist.md`. Both sides drive the same transcript:
//!
//! 1. challenges `r'`, `rho`, `sigma`; prover values `rv^(r')`, `wv^(r')`, `inc^(r')`, `L_A`, and
//!    the address bits' values `a_b~(r')` for the bits of one-hot digits;
//! 2. the address-and-cycle sum-check, ending at `(r_addr, r_cycle)`;
//! 3. the cycle sum-check, ending at `r_2`;
//! 4. the lane reduction, ending at the lane point.

use dsig_binfield::poly::{eq_table, mle_eval, mle_eval_gf64};
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, ChallengeField, GF2_64};
use dsig_field::sumcheck::{bind, encode_round_evals};
use dsig_field::{Field, par};

use crate::params::{
    BoundaryClaim, ColumnClaim, ColumnId, Init, LANE_VARS, TwistError, TwistParams, UmemBoundaryClaims, UmemRoot,
};
use crate::sumcheck::{
    E, dense_round, eq_points, lane_weight, lt_points, lt_table_first_boolean, lt_table_second_boolean,
};
use crate::witness::TwistWitness;
use crate::zk::{ZkBoundaryWitness, boundary_blinding_rank};

/// Wall time of the prover's phases on stderr when `DSIG_TWIST_TRACE=1`, for the benchmark.
pub(crate) struct Laps(Option<std::time::Instant>);

impl Laps {
    pub(crate) fn start() -> Self {
        static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        let on = *ON.get_or_init(|| std::env::var("DSIG_TWIST_TRACE").is_ok_and(|v| v == "1"));
        Self(on.then(std::time::Instant::now))
    }

    pub(crate) fn lap(&mut self, what: &str) {
        if let Some(t) = &mut self.0 {
            eprintln!("[twist] {:>9.3} ms  {what}", t.elapsed().as_secs_f64() * 1e3);
            *t = std::time::Instant::now();
        }
    }
}

/// Which checks are in force. [`Mode::SOUND`] is the protocol; every other value is a deliberately
/// broken variant that exists so the tests can show what each check is for.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Mode {
    /// Leave identity (R), `rv(j) = sum_k ra(k, j) Val(k, j)`, out of the first sum-check.
    pub drop_read: bool,
    /// Leave identity (W), `wv(j) + inc(j) = sum_k wa(k, j) Val(k, j)`, out of the first sum-check.
    pub drop_write: bool,
    /// Take `Init~(r_addr)` from the proof instead of from the verifier's memory image.
    pub free_init: bool,
    /// Use `j' > j` in place of `j' < j` when summing increments.
    pub swap_lt: bool,
    /// Leave the orthogonality identity (O) out of both sum-checks.
    pub drop_orth: bool,
    /// Leave the identity tying one-hot columns to the binary address bits out of the first
    /// sum-check.
    pub drop_link: bool,
}

impl Mode {
    pub(crate) const SOUND: Self =
        Self { drop_read: false, drop_write: false, free_init: false, swap_lt: false, drop_orth: false, drop_link: false };
}

/// The number of word claims the lane reduction batches.
pub(crate) const WORD_CLAIMS: usize = 4;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TwistProof {
    /// `rv^(r')`, `wv^(r')`, `inc^(r')`.
    pub word_evals: [BinExt; 3],
    /// `L_A` per one-hot column.
    pub orth_lhs: Vec<BinExt>,
    /// `a_b~(r')` for each address bit `b` of each one-hot column, in the order of
    /// [`TwistParams::wide_columns`], low bit first.
    pub link_evals: Vec<BinExt>,
    /// Round messages of the address-and-cycle sum-check (`log_k` address rounds, `log_t` cycle rounds).
    pub main_rounds: Vec<Vec<BinExt>>,
    /// `ra_i~(r_addr_i, r_cycle)` per digit.
    pub ra_evals: Vec<BinExt>,
    /// `wa_i~(r_addr_i, r_cycle)` per digit.
    pub wa_evals: Vec<BinExt>,
    /// `Val~(r_addr, r_cycle)`.
    pub val_eval: BinExt,
    /// Round messages of the cycle sum-check.
    pub cycle_rounds: Vec<Vec<BinExt>>,
    /// `wa_i~(r_addr_i, r_2)` per digit.
    pub wa_evals2: Vec<BinExt>,
    /// `inc^(r_2)`.
    pub inc_eval2: BinExt,
    /// `A~(rho_i, r_2)`, `A~(sigma_i, r_2)` per one-hot column.
    pub orth_evals: Vec<[BinExt; 2]>,
    /// Round messages of the lane reduction.
    pub lane_rounds: Vec<Vec<BinExt>>,
    /// The four word columns' multilinear values at the lane point.
    pub lane_evals: Vec<BinExt>,
    /// Only ever set by the `free_init` test variant.
    pub(crate) weak_init_eval: Option<BinExt>,
}

impl TwistProof {
    fn shape_ok(&self, params: &TwistParams) -> bool {
        let (d, wide) = (params.d(), params.wide_columns().len());
        let rounds_ok = |rounds: &[Vec<E>], degs: &[usize]| {
            rounds.len() == degs.len() && rounds.iter().zip(degs).all(|(m, &deg)| m.len() == deg)
        };
        let mut main_degs = vec![params.address_round_degree(); params.log_k];
        main_degs.extend(vec![params.cycle_round_degree(); params.log_t]);
        self.orth_lhs.len() == wide
            && self.link_evals.len() == 2 * params.wide_bits().len()
            && rounds_ok(&self.main_rounds, &main_degs)
            && self.ra_evals.len() == d
            && self.wa_evals.len() == d
            && rounds_ok(&self.cycle_rounds, &vec![params.second_round_degree(); params.log_t])
            && self.wa_evals2.len() == d
            && self.orth_evals.len() == wide
            && rounds_ok(&self.lane_rounds, &[2; LANE_VARS])
            && self.lane_evals.len() == WORD_CLAIMS
    }

    fn elements(&self) -> Vec<E> {
        let mut out = self.word_evals.to_vec();
        out.extend(&self.orth_lhs);
        out.extend(&self.link_evals);
        out.extend(self.main_rounds.iter().flatten());
        out.extend(&self.ra_evals);
        out.extend(&self.wa_evals);
        out.push(self.val_eval);
        out.extend(self.cycle_rounds.iter().flatten());
        out.extend(&self.wa_evals2);
        out.push(self.inc_eval2);
        out.extend(self.orth_evals.iter().flatten());
        out.extend(self.lane_rounds.iter().flatten());
        out.extend(&self.lane_evals);
        out
    }

    /// Total number of padded [`BinExt`] elements carried by a sound [`TwistProof`], or `None` if
    /// `weak_init_eval` is set or any round vector has an invalid shape.
    pub fn payload_field_count(&self) -> Option<usize> {
        if self.weak_init_eval.is_some() {
            return None;
        }
        let d = self.ra_evals.len();
        let wide = self.orth_lhs.len();
        let log_t = self.cycle_rounds.len();
        if d == 0
            || self.wa_evals.len() != d
            || self.wa_evals2.len() != d
            || self.orth_evals.len() != wide
            || self.lane_rounds.len() != LANE_VARS
            || !self.lane_rounds.iter().all(|r| r.len() == 2)
            || self.lane_evals.len() != WORD_CLAIMS
            || log_t == 0
            || self.main_rounds.len() <= log_t
        {
            return None;
        }
        let log_k = self.main_rounds.len() - log_t;
        let addr_deg = if wide == 0 { 2 } else { 3 };
        let cycle_deg = d.checked_add(2)?;
        let second_deg = if wide == 0 { cycle_deg } else { cycle_deg.max(3) };
        if !self.main_rounds[..log_k].iter().all(|r| r.len() == addr_deg)
            || !self.main_rounds[log_k..].iter().all(|r| r.len() == cycle_deg)
            || !self.cycle_rounds.iter().all(|r| r.len() == second_deg)
        {
            return None;
        }
        let main = log_k.checked_mul(addr_deg)?.checked_add(log_t.checked_mul(cycle_deg)?)?;
        let cycle = log_t.checked_mul(second_deg)?;
        3usize
            .checked_add(wide)?
            .checked_add(self.link_evals.len())?
            .checked_add(main)?
            .checked_add(d.checked_mul(3)?)?
            .checked_add(2)?
            .checked_add(cycle)?
            .checked_add(wide.checked_mul(2)?)?
            .checked_add(LANE_VARS.checked_mul(2)?)?
            .checked_add(WORD_CLAIMS)
    }

    /// Number of hidden-value products taken by the verifier for this proof's digit/one-hot shape.
    pub fn expected_hidden_products(&self) -> Option<usize> {
        let d = self.ra_evals.len();
        if d == 0 || self.weak_init_eval.is_some() {
            return None;
        }
        d.checked_mul(3)?.checked_sub(1)?.checked_add(self.orth_lhs.len())
    }

    /// The proof as a string of field elements; its shape is fixed by the parameters. (The
    /// test-only `weak_init_eval` of a weakened variant is not part of the encoding.)
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.exts(&self.elements());
        w.finish()
    }

    pub fn from_bytes(params: &TwistParams, bytes: &[u8]) -> Option<Self> {
        if !bytes.len().is_multiple_of(BIN_EXT_BYTES) {
            return None;
        }
        let mut r = Reader::new(bytes);
        let mut it = r.exts(bytes.len() / BIN_EXT_BYTES)?.into_iter();
        r.finish()?;
        let (d, wide) = (params.d(), params.wide_columns().len());
        let mut take = |n: usize| -> Option<Vec<E>> { (0..n).map(|_| it.next()).collect() };
        let word_evals: [E; 3] = take(3)?.try_into().ok()?;
        let orth_lhs = take(wide)?;
        let link_evals = take(2 * params.wide_bits().len())?;
        let mut main_rounds = Vec::new();
        for m in 0..params.log_k + params.log_t {
            main_rounds.push(take(if m < params.log_k {
                params.address_round_degree()
            } else {
                params.cycle_round_degree()
            })?);
        }
        let ra_evals = take(d)?;
        let wa_evals = take(d)?;
        let val_eval = take(1)?[0];
        let cycle_rounds = (0..params.log_t).map(|_| take(params.second_round_degree())).collect::<Option<_>>()?;
        let wa_evals2 = take(d)?;
        let inc_eval2 = take(1)?[0];
        let orth_evals = (0..wide).map(|_| take(2).map(|v| [v[0], v[1]])).collect::<Option<_>>()?;
        let lane_rounds = (0..LANE_VARS).map(|_| take(2)).collect::<Option<_>>()?;
        let lane_evals = take(WORD_CLAIMS)?;
        if it.next().is_some() {
            return None;
        }
        Some(Self {
            word_evals,
            orth_lhs,
            link_evals,
            main_rounds,
            ra_evals,
            wa_evals,
            val_eval,
            cycle_rounds,
            wa_evals2,
            inc_eval2,
            orth_evals,
            lane_rounds,
            lane_evals,
            weak_init_eval: None,
        })
    }
}

/// Public-header binding interface shared between plain [`BinTranscript`] and hiding-mode
/// transcript wrappers (never exposes unpadded field-element absorption).
pub trait TwistHeader {
    fn absorb_header(&mut self, label: &[u8], bytes: &[u8]);
    fn absorb_words(&mut self, label: &[u8], words: &[u64]);
    fn draw_challenges(&mut self, count: usize) -> Vec<BinExt>;
}

/// Prover channel abstracting plain absorption vs. one-time-padded hiding sends, over the
/// challenge field `F`.
pub trait TwistTx<F: ChallengeField = BinExt> {
    fn send(&mut self, label: &[u8], vals: &[F]) -> Vec<F>;
    fn draw_challenge(&mut self) -> F;
    fn draw_challenges(&mut self, count: usize) -> Vec<F>;
}

/// Verifier algebra abstracting transparent arithmetic in `F` vs. hidden linear forms.
pub trait TwistAlgebra<F: ChallengeField = BinExt> {
    type V: Clone + From<F> + core::ops::Add<Output = Self::V> + core::ops::Mul<F, Output = Self::V>;
    fn recv(&mut self, t: &mut BinTranscript, label: &[u8], sent: &[F]) -> Vec<Self::V>;
    fn mul(&mut self, a: Self::V, b: Self::V) -> Self::V;
    fn reduce_round(&mut self, claim: Self::V, msg: &[Self::V], degree: usize, r: F) -> Option<Self::V>;
    #[must_use]
    fn zero(&mut self, x: Self::V) -> bool;
}

pub(crate) struct PlainHeader<'a>(pub(crate) &'a mut BinTranscript);
impl TwistHeader for PlainHeader<'_> {
    fn absorb_header(&mut self, label: &[u8], bytes: &[u8]) {
        self.0.absorb_header(label, bytes);
    }
    fn absorb_words(&mut self, label: &[u8], words: &[u64]) {
        self.0.absorb_words(label, words);
    }
    fn draw_challenges(&mut self, count: usize) -> Vec<BinExt> {
        self.0.challenge_exts(count)
    }
}

pub(crate) struct PlainTx<'a>(pub(crate) &'a mut BinTranscript);
impl<F: ChallengeField> TwistTx<F> for PlainTx<'_> {
    fn send(&mut self, label: &[u8], vals: &[F]) -> Vec<F> {
        self.0.absorb_ext(label, vals);
        vals.to_vec()
    }
    fn draw_challenge(&mut self) -> F {
        self.0.challenge_field()
    }
    fn draw_challenges(&mut self, count: usize) -> Vec<F> {
        self.0.challenge_fields(count)
    }
}

pub(crate) struct PlainAlgebra;
impl<F: ChallengeField> TwistAlgebra<F> for PlainAlgebra {
    type V = F;
    fn recv(&mut self, t: &mut BinTranscript, label: &[u8], sent: &[F]) -> Vec<F> {
        t.absorb_ext(label, sent);
        sent.to_vec()
    }
    fn mul(&mut self, a: F, b: F) -> F {
        a * b
    }
    fn reduce_round(&mut self, claim: F, msg: &[F], degree: usize, r: F) -> Option<F> {
        dsig_field::sumcheck::reduce_round(claim, msg, degree, r)
    }
    fn zero(&mut self, x: F) -> bool {
        x == F::ZERO
    }
}

/// Number of field elements sent by [`prove_with_channel`] for `params`.
pub fn hidden_sends(params: &TwistParams) -> usize {
    let d = params.d();
    let wide = params.wide_columns().len();
    let wide_bits = params.wide_bits().len();
    3 + wide
        + 2 * wide_bits
        + params.log_k * params.address_round_degree()
        + params.log_t * params.cycle_round_degree()
        + 2 * d
        + 1
        + params.log_t * params.second_round_degree()
        + d
        + 1
        + 2 * wide
        + 2 * LANE_VARS
        + WORD_CLAIMS
}

/// Number of hidden-value products taken by [`verify_with_algebra`] for `params`.
pub fn hidden_products(params: &TwistParams) -> usize {
    3 * params.d() - 1 + params.wide_columns().len()
}

/// Bind `params` and public `init` into `h` and draw the initial challenges `(r_prime, rho, sigma)`.
pub fn bind_header(
    params: &TwistParams,
    init: &Init,
    h: &mut impl TwistHeader,
) -> Result<(Vec<BinExt>, Vec<BinExt>, Vec<BinExt>), TwistError> {
    params.check()?;
    params.require_separate()?;
    init.require_public(params)?;
    h.absorb_header(b"twist/params", &params.descriptor());
    match init {
        Init::Zero => h.absorb_header(b"twist/init", b"zero"),
        Init::Image(words) => h.absorb_words(b"twist/init-image", words),
        Init::Committed(_) => unreachable!("rejected by require_public"),
    }
    let r_prime = h.draw_challenges(params.log_t);
    let rho = h.draw_challenges(params.log_k);
    let sigma = h.draw_challenges(params.log_k);
    Ok((r_prime, rho, sigma))
}

pub(crate) fn bind_statement(params: &TwistParams, init: &Init, t: &mut BinTranscript) {
    t.absorb_header(b"twist/params", &params.descriptor());
    init.absorb(t);
}

pub(crate) fn digit_range(params: &TwistParams, i: usize) -> std::ops::Range<usize> {
    let off = params.digit_offset(i);
    off..off + params.digits[i]
}

/// The digit a one-hot column encodes and whether it is a write column.
pub(crate) fn wide_digit(column: ColumnId) -> (bool, usize) {
    match column {
        ColumnId::Ra(i) => (false, i),
        ColumnId::Wa(i) => (true, i),
        _ => unreachable!("only address digits are one-hot"),
    }
}

/// The scalars that weight the summands of the first sum-check.
pub(crate) struct Batching {
    pub read: E,
    pub write: E,
    /// Per one-hot column: the weights of the sum-is-one term and of the orthogonality term.
    pub wide: Vec<[E; 2]>,
    /// Per one-hot column, one weight per bit of its digit (low first): the link term is
    /// `A_i(k_i, j) Z_i(k) sum_t link[t] k_(off + t)`.
    pub link: Vec<Vec<E>>,
}

pub(crate) fn draw_batching(params: &TwistParams, mode: Mode, t: &mut BinTranscript) -> Batching {
    draw_batching_tx(params, mode, &mut PlainTx(t))
}

fn draw_batching_tx(params: &TwistParams, mode: Mode, tx: &mut impl TwistTx) -> Batching {
    let g = tx.draw_challenge();
    let wide = params
        .wide_columns()
        .iter()
        .map(|_| {
            let (g1, g2) = (tx.draw_challenge(), tx.draw_challenge());
            [g1, if mode.drop_orth { E::ZERO } else { g2 }]
        })
        .collect();
    let link = params
        .wide_columns()
        .iter()
        .map(|&column| {
            let lambdas = tx.draw_challenges(params.digits[wide_digit(column).1]);
            if mode.drop_link { vec![E::ZERO; lambdas.len()] } else { lambdas }
        })
        .collect();
    Batching {
        read: if mode.drop_read { E::ZERO } else { E::ONE },
        write: if mode.drop_write { E::ZERO } else { g },
        wide,
        link,
    }
}

/// The one-hot terms' share of the first sum-check's claim: `g_1 + g_2 L_A` and the batched
/// address-bit values per column.
#[cfg(test)]
pub(crate) fn wide_claim(batching: &Batching, orth_lhs: &[E], link_evals: &[E]) -> E {
    let mut claim = E::ZERO;
    let mut bits = link_evals.iter();
    for ((g, &lhs), lambdas) in batching.wide.iter().zip(orth_lhs).zip(&batching.link) {
        claim += g[0] + g[1] * lhs;
        for &l in lambdas {
            claim += l * *bits.next().expect("one value per digit bit");
        }
    }
    claim
}

fn wide_claim_in<A: TwistAlgebra>(batching: &Batching, orth_lhs: &[A::V], link_evals: &[A::V]) -> A::V {
    let mut claim = A::V::from(E::ZERO);
    let mut bits = link_evals.iter();
    for ((g, lhs), lambdas) in batching.wide.iter().zip(orth_lhs).zip(&batching.link) {
        claim = claim + A::V::from(g[0]) + lhs.clone() * g[1];
        for &l in lambdas {
            claim = claim + bits.next().expect("one value per digit bit").clone() * l;
        }
    }
    claim
}

pub(crate) fn draw_orth_weights(params: &TwistParams, mode: Mode, t: &mut BinTranscript) -> Vec<E> {
    draw_orth_weights_tx(params, mode, &mut PlainTx(t))
}

fn draw_orth_weights_tx(params: &TwistParams, mode: Mode, tx: &mut impl TwistTx) -> Vec<E> {
    params
        .wide_columns()
        .iter()
        .map(|_| {
            let z = tx.draw_challenge();
            if mode.drop_orth { E::ZERO } else { z }
        })
        .collect()
}

/// For each digit, the coefficient of `ra_i~(r_addr_i, j)` and of `wa_i~(r_addr_i, j)` left in
/// the cycle rounds by the one-hot terms: `Z_i(r_addr) (g_1 + g_2 q_i(r_addr_i))`, zero for
/// one-bit digits.
fn wide_coefficients(params: &TwistParams, r_addr: &[E], rho: &[E], sigma: &[E], batching: &Batching) -> (Vec<E>, Vec<E>) {
    let d = params.d();
    let (mut lin_r, mut lin_w) = (vec![E::ZERO; d], vec![E::ZERO; d]);
    for ((&column, g), lambdas) in params.wide_columns().iter().zip(&batching.wide).zip(&batching.link) {
        let (write, i) = wide_digit(column);
        let range = digit_range(params, i);
        let z = (0..params.log_k).filter(|b| !range.contains(b)).fold(E::ONE, |acc, b| acc * (E::ONE + r_addr[b]));
        let x = &r_addr[range.clone()];
        let q = eq_points(&rho[range.clone()], x) * eq_points(&sigma[range], x);
        let link = lambdas.iter().zip(x).fold(E::ZERO, |acc, (&l, &xb)| acc + l * xb);
        let coef = z * (g[0] + g[1] * q + link);
        if write { lin_w[i] = coef } else { lin_r[i] = coef }
    }
    (lin_r, lin_w)
}

/// `sum_j [bit u of words[j]] weights[j]` for each lane `u`.
pub(crate) fn lane_sums<F: ChallengeField>(words: &[u64], weights: &[F]) -> Vec<F> {
    par::fold_range(
        words.len(),
        1 << 12,
        || vec![F::ZERO; 64],
        |mut acc, j| {
            let mut w = words[j];
            while w != 0 {
                acc[w.trailing_zeros() as usize] += weights[j];
                w &= w - 1;
            }
            acc
        },
        |mut a, b| {
            for (x, y) in a.iter_mut().zip(b) {
                *x += y;
            }
            a
        },
    )
}

/// `sum_u X^u lanes[u]`.
pub(crate) fn word_of_lanes<F: ChallengeField>(lanes: &[F]) -> F {
    lanes.iter().enumerate().fold(F::ZERO, |acc, (u, l)| acc + l.mul_gf64(GF2_64(1 << u)))
}

/// One address round's inputs: round `m`, the cycles in the order increments accumulate, the
/// addresses and increments, the weights bound so far, and the initial memory folded to
/// `K / 2^m` cells.
pub(crate) struct AddressRound<'a, F> {
    pub m: usize,
    pub order: &'a [u32],
    pub ra: &'a [u32],
    pub wa: &'a [u32],
    pub inc: &'a [u64],
    pub read_w: &'a [F],
    pub write_w: &'a [F],
    pub write_plain: &'a [F],
    pub init_bound: &'a [F],
}

/// The read and write terms of one address round, each as `(s(0), s(1), leading coefficient)`.
///
/// A cycle reads cell `h = ra >> m` of the folded memory and contributes `weight * mem[pair]` for
/// the two cells `2p, 2p + 1` of its pair `p = h >> 1`, and its write adds an increment to one
/// cell of a pair. So the pairs are independent: the cycles' events are bucketed by pair with a
/// stable counting sort (time order kept within a bucket, read before write within a cycle),
/// and the buckets are processed in parallel, each with its pair's two running cell values.
///
/// With fewer than four threads the bucketing costs more than it saves, and the round is one
/// pass in time order ([`address_round_sums_serial`]); with few pairs the cycles are split by
/// time instead ([`address_round_sums_by_time`]). All three give the same sums.
pub(crate) fn address_round_sums<F: ChallengeField>(r: &AddressRound<F>, read: bool, write: bool) -> ([F; 3], [F; 3]) {
    let pairs = r.init_bound.len() / 2;
    if par::threads() < 4 {
        return address_round_sums_serial(r, read, write);
    }
    if pairs < 16 * par::threads() {
        return address_round_sums_by_time(r, read, write);
    }
    address_round_sums_by_pair(r, read, write)
}

/// [`address_round_sums`] with the cycles' events bucketed by pair.
fn address_round_sums_by_pair<F: ChallengeField>(r: &AddressRound<F>, read: bool, write: bool) -> ([F; 3], [F; 3]) {
    let pairs = r.init_bound.len() / 2;
    let m = r.m;
    // Event `2 j` reads in cycle `j`; event `2 j + 1` is cycle `j`'s write (visit and increment).
    let pair_of = |e: u32| {
        let j = (e >> 1) as usize;
        let addr = if e & 1 == 0 { r.ra[j] } else { r.wa[j] };
        (addr as usize >> m) >> 1
    };
    let mut start = vec![0usize; pairs + 1];
    for &j in r.order {
        if read {
            start[pair_of(2 * j) + 1] += 1;
        }
        start[pair_of(2 * j + 1) + 1] += 1;
    }
    for p in 0..pairs {
        start[p + 1] += start[p];
    }
    let mut events = vec![0u32; start[pairs]];
    let mut next = start.clone();
    for &j in r.order {
        for e in [2 * j, 2 * j + 1] {
            if e & 1 == 0 && !read {
                continue;
            }
            let p = pair_of(e);
            events[next[p]] = e;
            next[p] += 1;
        }
    }
    drop(next);

    // Contiguous ranges of pairs with about equal numbers of events.
    let chunks = (4 * par::threads()).min(pairs).max(1);
    let per = events.len().div_ceil(chunks).max(1);
    let mut bounds = vec![0usize];
    for p in 1..pairs {
        if start[p] >= per * bounds.len() {
            bounds.push(p);
        }
    }
    bounds.push(pairs);

    let zero = || ([F::ZERO; 3], [F::ZERO; 3]);
    par::fold_range(
        bounds.len() - 1,
        1,
        zero,
        |(mut rd, mut wr), c| {
            for p in bounds[c]..bounds[c + 1] {
                let mut v = [r.init_bound[2 * p], r.init_bound[2 * p + 1]];
                for &e in &events[start[p]..start[p + 1]] {
                    let j = (e >> 1) as usize;
                    if e & 1 == 0 {
                        visit_pair(&mut rd, r.read_w[j], (r.ra[j] as usize >> m) & 1, v[0], v[1]);
                    } else {
                        let parity = (r.wa[j] as usize >> m) & 1;
                        if write {
                            visit_pair(&mut wr, r.write_w[j], parity, v[0], v[1]);
                        }
                        if r.inc[j] != 0 {
                            v[parity] += r.write_plain[j].mul_gf64(GF2_64(r.inc[j]));
                        }
                    }
                }
            }
            (rd, wr)
        },
        |(mut a, mut b), (c, d)| {
            for i in 0..3 {
                a[i] += c[i];
                b[i] += d[i];
            }
            (a, b)
        },
    )
}

/// `weight * mem[h & !1]` and `weight * mem[h | 1]` into a round's `(s(0), s(1), lead)`.
#[inline(always)]
fn visit_pair<F: ChallengeField>(acc: &mut [F; 3], weight: F, parity: usize, v0: F, v1: F) {
    let p0 = if v0 == F::ZERO { F::ZERO } else { weight * v0 };
    let p1 = if v1 == F::ZERO { F::ZERO } else { weight * v1 };
    acc[parity] += if parity == 0 { p0 } else { p1 };
    acc[2] += p0 + p1;
}

/// [`address_round_sums`] as one pass over the cycles in time order.
fn address_round_sums_serial<F: ChallengeField>(r: &AddressRound<F>, read: bool, write: bool) -> ([F; 3], [F; 3]) {
    let m = r.m;
    let mut mem = r.init_bound.to_vec();
    let (mut rd, mut wr) = ([F::ZERO; 3], [F::ZERO; 3]);
    for &j in r.order {
        let j = j as usize;
        if read {
            let h = r.ra[j] as usize >> m;
            visit_pair(&mut rd, r.read_w[j], h & 1, mem[h & !1], mem[h | 1]);
        }
        let h = r.wa[j] as usize >> m;
        if write {
            visit_pair(&mut wr, r.write_w[j], h & 1, mem[h & !1], mem[h | 1]);
        }
        if r.inc[j] != 0 {
            mem[h] += r.write_plain[j].mul_gf64(GF2_64(r.inc[j]));
        }
    }
    (rd, wr)
}

/// [`address_round_sums`] when the folded memory has too few pairs to share out: the cycles are
/// cut into blocks, each block's increments are summed into a dense memory delta in parallel,
/// the deltas are prefix-summed into each block's starting memory, and the blocks are replayed
/// in parallel from there.
fn address_round_sums_by_time<F: ChallengeField>(r: &AddressRound<F>, read: bool, write: bool) -> ([F; 3], [F; 3]) {
    let (m, cells, n) = (r.m, r.init_bound.len(), r.order.len());
    let blocks = (4 * par::threads()).min(n.div_ceil(1 << 10)).max(1);
    let per = n.div_ceil(blocks);
    let range = |b: usize| (b * per).min(n)..((b + 1) * per).min(n);
    let delta = |j: usize| r.write_plain[j].mul_gf64(GF2_64(r.inc[j]));
    let deltas: Vec<Vec<F>> = par::map_range(blocks, 1, |b| {
        let mut d = vec![F::ZERO; cells];
        for &j in &r.order[range(b)] {
            let j = j as usize;
            if r.inc[j] != 0 {
                d[r.wa[j] as usize >> m] += delta(j);
            }
        }
        d
    });
    let mut starts = Vec::with_capacity(blocks);
    let mut mem = r.init_bound.to_vec();
    for d in &deltas {
        starts.push(mem.clone());
        for (x, &y) in mem.iter_mut().zip(d) {
            *x += y;
        }
    }
    drop(deltas);
    par::fold_range(
        blocks,
        1,
        || ([F::ZERO; 3], [F::ZERO; 3]),
        |(mut rd, mut wr), b| {
            let mut mem = starts[b].clone();
            for &j in &r.order[range(b)] {
                let j = j as usize;
                if read {
                    let h = r.ra[j] as usize >> m;
                    visit_pair(&mut rd, r.read_w[j], h & 1, mem[h & !1], mem[h | 1]);
                }
                let h = r.wa[j] as usize >> m;
                if write {
                    visit_pair(&mut wr, r.write_w[j], h & 1, mem[h & !1], mem[h | 1]);
                }
                if r.inc[j] != 0 {
                    mem[h] += delta(j);
                }
            }
            (rd, wr)
        },
        |(mut a, mut b), (c, d)| {
            for i in 0..3 {
                a[i] += c[i];
                b[i] += d[i];
            }
            (a, b)
        },
    )
}

/// `sum_{j : bit b of addrs[j] is set} weights[j]` for each `b < bits`, in one pass.
pub(crate) fn address_bit_sums<F: ChallengeField>(addrs: &[u32], weights: &[F], bits: usize) -> Vec<F> {
    par::fold_range(
        addrs.len(),
        1 << 12,
        || vec![F::ZERO; bits],
        |mut acc, j| {
            let mut a = addrs[j];
            while a != 0 {
                acc[a.trailing_zeros() as usize] += weights[j];
                a &= a - 1;
            }
            acc
        },
        |mut a, b| {
            for (x, y) in a.iter_mut().zip(b) {
                *x += y;
            }
            a
        },
    )
}

/// `sum_{j : key(j) = h} weights[j]` for `h < buckets`.
pub(crate) fn bucket_sums<F: ChallengeField>(buckets: usize, weights: &[F], key: impl Fn(usize) -> usize + Sync) -> Vec<F> {
    par::fold_range(
        weights.len(),
        (1 << 12).max(buckets),
        || vec![F::ZERO; buckets],
        |mut acc, j| {
            acc[key(j)] += weights[j];
            acc
        },
        |mut a, b| {
            for (x, y) in a.iter_mut().zip(b) {
                *x += y;
            }
            a
        },
    )
}

/// `weights[j] *= eq(r, bit(j))`.
pub(crate) fn scale_by_bit<F: ChallengeField>(weights: &mut [F], r: F, bit: impl Fn(usize) -> bool + Sync) {
    let r1 = r + F::ONE;
    par::for_each_chunk_mut(weights, 1 << 12, |off, part| {
        for (n, w) in part.iter_mut().enumerate() {
            *w *= if bit(off + n) { r } else { r1 };
        }
    });
}

/// `scale * (b0 (1 + X) + b1 X) * [(1 + X + rho)(1 + X + sigma)]`: the round polynomial of a
/// one-hot term.
#[derive(Clone, Copy)]
struct WideRound {
    scale: E,
    b0: E,
    b1: E,
    quad: Option<(E, E)>,
}

impl WideRound {
    fn outside(current: E) -> Self {
        Self { scale: current, b0: E::ONE, b1: E::ZERO, quad: None }
    }

    fn eval(&self, x: E) -> E {
        let lin = self.scale * (self.b0 * (E::ONE + x) + self.b1 * x);
        match self.quad {
            Some((rho, sigma)) => lin * (E::ONE + x + rho) * (E::ONE + x + sigma),
            None => lin,
        }
    }
}

/// `scale * [(lb + lam X) (b0 (1 + X) + b1 X) + c0 (1 + X) + c1 X]`: the round polynomial of a
/// link term (`lb` the bound digit bits' share of the linear form, `lam X` the current bit's,
/// `c` the unbound bits' share summed over the cube).
#[derive(Clone, Copy)]
struct LinkRound {
    scale: E,
    b0: E,
    b1: E,
    lb: E,
    lam: E,
    c0: E,
    c1: E,
}

impl LinkRound {
    fn outside(current: E) -> Self {
        Self { scale: current, b0: E::ONE, b1: E::ZERO, lb: E::ONE, lam: E::ZERO, c0: E::ZERO, c1: E::ZERO }
    }

    fn eval(&self, x: E) -> E {
        let x1 = E::ONE + x;
        self.scale * ((self.lb + self.lam * x) * (self.b0 * x1 + self.b1 * x) + self.c0 * x1 + self.c1 * x)
    }
}

/// Prover state of one one-hot column across the address rounds.
struct WideState<'a> {
    addrs: &'a [u32],
    digit: usize,
    /// `eq(r', j)` times `eq` of the digit bits bound so far; alive only inside the digit's rounds.
    weights: Vec<E>,
    /// Product of `q` over the digit bits bound so far.
    q_bound: E,
    /// `prod (1 + r_b)` over the address bits before the digit.
    z_before: E,
    /// `sum_t link[t] r_(off + t)` over the digit bits bound so far.
    l_bound: E,
    /// The sum-is-one, orthogonality and link terms with every variable so far bound.
    current: [E; 3],
}

/// The points both sides end up with, from which the output claims are assembled.
pub(crate) struct Points {
    pub r_prime: Vec<E>,
    pub rho: Vec<E>,
    pub sigma: Vec<E>,
    pub r_addr: Vec<E>,
    pub r_cycle: Vec<E>,
    pub r2: Vec<E>,
    pub lane: Vec<E>,
}

pub(crate) fn assemble_claims(params: &TwistParams, pts: &Points, proof: &TwistProof) -> Vec<ColumnClaim> {
    let mut claims = Vec::new();
    let mut digit_claim = |column: ColumnId, i: usize, y: &[E], value: E| {
        let x = &pts.r_addr[digit_range(params, i)];
        if params.is_wide(i) {
            claims.push(ColumnClaim { column, point: [x, y].concat(), value });
        } else {
            // `A~(x, y) = 1 + x + a~(y)` for the address bit column `a`.
            claims.push(ColumnClaim { column, point: y.to_vec(), value: value + E::ONE + x[0] });
        }
    };
    for i in 0..params.d() {
        digit_claim(ColumnId::Ra(i), i, &pts.r_cycle, proof.ra_evals[i]);
        digit_claim(ColumnId::Wa(i), i, &pts.r_cycle, proof.wa_evals[i]);
        digit_claim(ColumnId::Wa(i), i, &pts.r2, proof.wa_evals2[i]);
    }
    for (&column, evals) in params.wide_columns().iter().zip(&proof.orth_evals) {
        let range = digit_range(params, wide_digit(column).1);
        claims.push(ColumnClaim { column, point: [&pts.rho[range.clone()], &pts.r2[..]].concat(), value: evals[0] });
        claims.push(ColumnClaim { column, point: [&pts.sigma[range], &pts.r2[..]].concat(), value: evals[1] });
    }
    let mut link_values = proof.link_evals.iter();
    for &column in &params.wide_columns() {
        let (write, i) = wide_digit(column);
        for b in digit_range(params, i) {
            let column = if write { ColumnId::WaBit(b) } else { ColumnId::RaBit(b) };
            let value = *link_values.next().expect("one value per digit bit");
            claims.push(ColumnClaim { column, point: pts.r_prime.clone(), value });
        }
    }
    let words = [
        (ColumnId::Rv, &pts.r_prime),
        (ColumnId::Wv, &pts.r_prime),
        (ColumnId::Inc, &pts.r_prime),
        (ColumnId::Inc, &pts.r2),
    ];
    for ((column, y), &value) in words.into_iter().zip(&proof.lane_evals) {
        claims.push(ColumnClaim { column, point: [&pts.lane[..], &y[..]].concat(), value });
    }
    claims
}

/// Batch the word claims `sum_u X^u lanes[c][u] = values[c]` and reduce them to one multilinear
/// value per claim at a common lane point. Returns `(sent_rounds, lane_point, sent_evals, clear_evals)`.
/// The lane reduction of `lanes.len()` word claims (four here, two in [`crate::shared`]).
pub(crate) fn prove_lanes_in(lanes: Vec<Vec<E>>, tx: &mut impl TwistTx) -> (Vec<Vec<E>>, Vec<E>, Vec<E>, Vec<E>) {
    let claims = lanes.len();
    let e = tx.draw_challenges(claims);
    let mut tables = vec![(0..64).map(|u| E::from_gf64(GF2_64(1 << u))).collect()];
    tables.extend(lanes);
    let (mut rounds, mut point) = (Vec::with_capacity(LANE_VARS), Vec::with_capacity(LANE_VARS));
    for _ in 0..LANE_VARS {
        let msg = dense_round(&tables, 2, |v| v[0] * e.iter().zip(&v[1..]).fold(E::ZERO, |a, (&ec, &x)| a + ec * x));
        let sent = tx.send(b"twist/lane-round", &msg);
        let r = tx.draw_challenge();
        rounds.push(sent);
        point.push(r);
        bind(&mut tables, r);
    }
    let evals: Vec<E> = (1..=claims).map(|c| tables[c][0]).collect();
    let sent_evals = tx.send(b"twist/lane-evals", &evals);
    (rounds, point, sent_evals, evals)
}

#[cfg(test)]
pub(crate) fn prove_lanes(lanes: Vec<Vec<E>>, _values: [E; WORD_CLAIMS], t: &mut BinTranscript) -> (Vec<Vec<E>>, Vec<E>, Vec<E>) {
    let (rounds, point, sent, _clear) = prove_lanes_in(lanes, &mut PlainTx(t));
    (rounds, point, sent)
}

/// Prove that the witness columns are a consistent trace on `init`. The caller must already
/// have absorbed its commitment to the columns into `t`. Returns the proof and the claims on
/// committed columns that remain to be opened.
pub fn prove(
    params: &TwistParams,
    init: &Init,
    witness: &TwistWitness,
    t: &mut BinTranscript,
) -> Result<(TwistProof, Vec<ColumnClaim>), TwistError> {
    prove_mode(params, init, witness, t, Mode::SOUND)
}

/// Prove through an abstract [`TwistTx`] channel (plain or hiding-mode padded) after the caller
/// has bound the public header with [`bind_header`]. Returns the proof (carrying sent/padded
/// elements) and the clear claims on committed columns.
pub fn prove_with_channel(
    params: &TwistParams,
    init: &Init,
    witness: &TwistWitness,
    initial: (Vec<BinExt>, Vec<BinExt>, Vec<BinExt>),
    tx: &mut impl TwistTx,
) -> Result<(TwistProof, Vec<ColumnClaim>), TwistError> {
    prove_with_statement_channel(params, init, witness, initial, tx, Mode::SOUND)
}

/// Check a Twist proof. The caller must already have absorbed the commitment into `t`, and must
/// open every returned claim against it; the trace is consistent only if those openings verify.
pub fn verify(
    params: &TwistParams,
    init: &Init,
    proof: &TwistProof,
    t: &mut BinTranscript,
) -> Result<Vec<ColumnClaim>, TwistError> {
    verify_mode(params, init, proof, t, Mode::SOUND)
}

/// Verify a Twist proof in an abstract [`TwistAlgebra`] (`PlainAlgebra` or hiding `Recorder`)
/// after the caller has bound the public header with [`bind_header`].
#[allow(clippy::type_complexity)]
pub fn verify_with_algebra<A: TwistAlgebra>(
    params: &TwistParams,
    init: &Init,
    proof: &TwistProof,
    initial: (Vec<BinExt>, Vec<BinExt>, Vec<BinExt>),
    a: &mut A,
    t: &mut BinTranscript,
) -> Result<Vec<(ColumnId, Vec<BinExt>, A::V)>, TwistError> {
    verify_mode_algebra(params, init, proof, initial, a, t, Mode::SOUND)
}

pub(crate) fn prove_mode(
    params: &TwistParams,
    init: &Init,
    w: &TwistWitness,
    t: &mut BinTranscript,
    mode: Mode,
) -> Result<(TwistProof, Vec<ColumnClaim>), TwistError> {
    prove_with_statement(params, init, init, w, t, mode)
}

/// The prover computing with the memory image `init` while binding `stated` into the
/// transcript. The two differ only when a test forges the image.
pub(crate) fn prove_with_statement(
    params: &TwistParams,
    init: &Init,
    stated: &Init,
    w: &TwistWitness,
    t: &mut BinTranscript,
    mode: Mode,
) -> Result<(TwistProof, Vec<ColumnClaim>), TwistError> {
    let initial = bind_header(params, stated, &mut PlainHeader(t))?;
    prove_with_statement_channel(params, init, w, initial, &mut PlainTx(t), mode)
}

fn prove_with_statement_channel(
    params: &TwistParams,
    init: &Init,
    w: &TwistWitness,
    (r_prime, rho, sigma): (Vec<BinExt>, Vec<BinExt>, Vec<BinExt>),
    tx: &mut impl TwistTx,
    mode: Mode,
) -> Result<(TwistProof, Vec<ColumnClaim>), TwistError> {
    params.check()?;
    params.require_separate()?;
    init.require_public(params)?;
    w.check(params)?;
    let (kappa, tau, d) = (params.log_k, params.log_t, params.d());
    if r_prime.len() != tau || rho.len() != kappa || sigma.len() != kappa {
        return Err(TwistError::Shape);
    }
    let big_t = 1usize << tau;
    let wide = params.wide_columns();
    // Cycles in the order increments accumulate.
    let at = |n: usize| if mode.swap_lt { big_t - 1 - n } else { n };

    let mut laps = Laps::start();
    let eqr = eq_table(&r_prime);

    let lanes_rv = lane_sums(&w.rv, &eqr);
    let lanes_wv = lane_sums(&w.wv, &eqr);
    let lanes_inc = lane_sums(&w.inc, &eqr);
    let word_evals = [word_of_lanes(&lanes_rv), word_of_lanes(&lanes_wv), word_of_lanes(&lanes_inc)];

    let addrs_of = |write: bool| if write { &w.wa[..] } else { &w.ra[..] };
    let q_table = |i: usize, from: usize| -> Vec<E> {
        let range = digit_range(params, i);
        let (a, b) = (eq_table(&rho[range.start + from..range.end]), eq_table(&sigma[range.start + from..range.end]));
        a.iter().zip(&b).map(|(&x, &y)| x * y).collect()
    };
    let orth_lhs: Vec<E> = wide
        .iter()
        .map(|&column| {
            let (write, i) = wide_digit(column);
            let addrs = addrs_of(write);
            let sums = bucket_sums(1 << params.digits[i], &eqr, |j| params.digit_of(i, addrs[j]));
            sums.iter().zip(&q_table(i, 0)).fold(E::ZERO, |acc, (&s, &q)| acc + s * q)
        })
        .collect();

    let link_evals: Vec<E> = wide
        .iter()
        .flat_map(|&column| {
            let (write, i) = wide_digit(column);
            let sums = address_bit_sums(addrs_of(write), &eqr, kappa);
            digit_range(params, i).map(move |b| sums[b])
        })
        .collect();

    let sent_word_evals: [E; 3] = tx.send(b"twist/word-evals", &word_evals).try_into().expect("three word_evals");
    let sent_orth_lhs = tx.send(b"twist/orth-lhs", &orth_lhs);
    let sent_link_evals = tx.send(b"twist/link-evals", &link_evals);
    let batching = draw_batching_tx(params, mode, tx);
    laps.lap("word values, orthogonality and link sums at r'");

    // ---- First sum-check, address rounds. ----
    // `read_w[j] = eq(r', j) eq(bound bits, ra_j)`, `write_w` likewise for `wa_j`, and
    // `write_plain[j] = eq(bound bits, wa_j)` weights the increments applied to the memory.
    let mut read_w = eqr.clone();
    let mut write_w = eqr.clone();
    let mut write_plain = vec![E::ONE; big_t];
    let mut init_bound: Vec<E> = (0..1usize << kappa).map(|k| E::from_gf64(GF2_64(init.cell(k)))).collect();
    let mut link_values = link_evals.iter();
    let mut wide_states: Vec<WideState> = wide
        .iter()
        .zip(&orth_lhs)
        .zip(&batching.link)
        .map(|((&column, &lhs), lambdas)| {
            let (write, digit) = wide_digit(column);
            let link = lambdas.iter().fold(E::ZERO, |acc, &l| acc + l * *link_values.next().expect("one value per digit bit"));
            WideState {
                addrs: addrs_of(write),
                digit,
                weights: Vec::new(),
                q_bound: E::ONE,
                z_before: E::ONE,
                l_bound: E::ZERO,
                current: [E::ONE, lhs, link],
            }
        })
        .collect();
    let mut main_rounds = Vec::with_capacity(kappa + tau);
    let mut r_addr = Vec::with_capacity(kappa);
    let addr_deg = params.address_round_degree();

    for m in 0..kappa {
        // Read and write terms over the memory folded to `K / 2^m` cells.
        let order: Vec<u32> = (0..big_t).map(|n| at(n) as u32).collect();
        let (rd, wr) = address_round_sums(
            &AddressRound {
                m,
                order: &order,
                ra: &w.ra,
                wa: &w.wa,
                inc: &w.inc,
                read_w: &read_w,
                write_w: &write_w,
                write_plain: &write_plain,
                init_bound: &init_bound,
            },
            !mode.drop_read,
            !mode.drop_write,
        );
        let quad = |s: &[E; 3], x: E| s[0] + (s[0] + s[1] + s[2]) * x + s[2] * x * x;

        // One-hot terms.
        let wide_rounds: Vec<([WideRound; 2], LinkRound)> = wide_states
            .iter_mut()
            .zip(&batching.link)
            .map(|(st, lambdas)| {
                let range = digit_range(params, st.digit);
                if !range.contains(&m) {
                    return (
                        [WideRound::outside(st.current[0]), WideRound::outside(st.current[1])],
                        LinkRound::outside(st.current[2]),
                    );
                }
                let local = m - range.start;
                if local == 0 {
                    st.weights = eqr.clone();
                    st.z_before = st.current[0];
                }
                let (addrs, i) = (st.addrs, st.digit);
                let sums = bucket_sums(1 << (range.len() - local), &st.weights, |j| params.digit_of(i, addrs[j]) >> local);
                let q_suffix = q_table(i, local + 1);
                // The unbound digit bits' share of the link form, for each remaining digit value.
                let unbound = |h: usize| {
                    (1..range.len() - local).filter(|&u| (h >> u) & 1 == 1).fold(E::ZERO, |acc, u| acc + lambdas[local + u])
                };
                let (mut b, mut c, mut f) = ([E::ZERO; 2], [E::ZERO; 2], [E::ZERO; 2]);
                for (h, &s) in sums.iter().enumerate() {
                    b[h & 1] += s;
                    c[h & 1] += s * q_suffix[h >> 1];
                    f[h & 1] += s * unbound(h);
                }
                (
                    [
                        WideRound { scale: st.z_before, b0: b[0], b1: b[1], quad: None },
                        WideRound { scale: st.z_before * st.q_bound, b0: c[0], b1: c[1], quad: Some((rho[m], sigma[m])) },
                    ],
                    LinkRound { scale: st.z_before, b0: b[0], b1: b[1], lb: st.l_bound, lam: lambdas[local], c0: f[0], c1: f[1] },
                )
            })
            .collect();

        let total = |x: E| {
            let mut s = batching.read * quad(&rd, x) + batching.write * quad(&wr, x);
            for (g, (rounds, link)) in batching.wide.iter().zip(&wide_rounds) {
                s += g[0] * rounds[0].eval(x) + g[1] * rounds[1].eval(x) + link.eval(x);
            }
            s
        };
        let evals: Vec<E> = (0..=addr_deg).map(|x| total(E::domain_node(x as u64))).collect();
        let msg = encode_round_evals(&evals);
        let sent = tx.send(b"twist/main-round", &msg);
        let r = tx.draw_challenge();
        main_rounds.push(sent);
        r_addr.push(r);

        scale_by_bit(&mut read_w, r, |j| (w.ra[j] >> m) & 1 == 1);
        scale_by_bit(&mut write_w, r, |j| (w.wa[j] >> m) & 1 == 1);
        scale_by_bit(&mut write_plain, r, |j| (w.wa[j] >> m) & 1 == 1);
        init_bound = dsig_binfield::poly::fold(&init_bound, r);
        for ((st, (rounds, link)), lambdas) in wide_states.iter_mut().zip(&wide_rounds).zip(&batching.link) {
            st.current = [rounds[0].eval(r), rounds[1].eval(r), link.eval(r)];
            let range = digit_range(params, st.digit);
            if range.contains(&m) {
                let (addrs, i, local) = (st.addrs, st.digit, m - range.start);
                st.l_bound += lambdas[local] * r;
                scale_by_bit(&mut st.weights, r, |j| (params.digit_of(i, addrs[j]) >> local) & 1 == 1);
                st.q_bound *= (E::ONE + r + rho[m]) * (E::ONE + r + sigma[m]);
                if m + 1 == range.end {
                    st.weights = Vec::new();
                }
            }
        }
    }
    drop((read_w, write_w, wide_states));
    let init_eval = init_bound[0];
    laps.lap("first sum-check, address rounds");

    // ---- First sum-check, cycle rounds: dense over `[eq, Val, ra digits, wa digits]`. ----
    let digit_table = |addrs: &[u32], i: usize| -> Vec<E> {
        let eq = eq_table(&r_addr[digit_range(params, i)]);
        par::map_range(big_t, 1 << 12, |j| eq[params.digit_of(i, addrs[j])])
    };
    let mut val = vec![E::ZERO; big_t];
    let mut acc = init_eval;
    for n in 0..big_t {
        let j = at(n);
        val[j] = acc;
        if w.inc[j] != 0 {
            acc += write_plain[j].mul_gf64(GF2_64(w.inc[j]));
        }
    }
    drop(write_plain);
    let mut tables = vec![eqr.clone(), val];
    tables.extend((0..d).map(|i| digit_table(&w.ra, i)));
    tables.extend((0..d).map(|i| digit_table(&w.wa, i)));
    let (lin_r, lin_w) = wide_coefficients(params, &r_addr, &rho, &sigma, &batching);
    let linear: Vec<(usize, E)> = (0..d)
        .flat_map(|i| [(2 + i, lin_r[i]), (2 + d + i, lin_w[i])])
        .filter(|&(_, c)| c != E::ZERO)
        .collect();
    let (b_read, b_write) = (batching.read, batching.write);
    let summand = |v: &[E]| {
        let mut rw = E::ZERO;
        if b_read != E::ZERO {
            rw += b_read * v[2..2 + d].iter().fold(E::ONE, |a, &x| a * x);
        }
        if b_write != E::ZERO {
            rw += b_write * v[2 + d..2 + 2 * d].iter().fold(E::ONE, |a, &x| a * x);
        }
        v[0] * (rw * v[1] + linear.iter().fold(E::ZERO, |a, &(i, c)| a + c * v[i]))
    };
    let mut r_cycle = Vec::with_capacity(tau);
    for _ in 0..tau {
        let msg = dense_round(&tables, params.cycle_round_degree(), summand);
        let sent = tx.send(b"twist/main-round", &msg);
        let r = tx.draw_challenge();
        main_rounds.push(sent);
        r_cycle.push(r);
        bind(&mut tables, r);
    }
    let ra_evals: Vec<E> = (0..d).map(|i| tables[2 + i][0]).collect();
    let wa_evals: Vec<E> = (0..d).map(|i| tables[2 + d + i][0]).collect();
    let val_eval = tables[1][0];
    drop(tables);
    let sent_ra_evals = tx.send(b"twist/ra-evals", &ra_evals);
    let sent_wa_evals = tx.send(b"twist/wa-evals", &wa_evals);
    let sent_val_eval = tx.send(b"twist/val-eval", &[val_eval])[0];
    let weak_init_eval = mode.free_init.then(|| tx.send(b"twist/weak-init", &[init_eval])[0]);

    laps.lap("first sum-check, cycle rounds");

    // ---- Second sum-check over the cycles: `[LT, inc, wa digits, (eq, A(rho), A(sigma))...]`. ----
    let z = draw_orth_weights_tx(params, mode, tx);
    let lt = if mode.swap_lt { lt_table_second_boolean(&r_cycle) } else { lt_table_first_boolean(&r_cycle) };
    let inc_table: Vec<E> = w.inc.iter().map(|&x| E::from_gf64(GF2_64(x))).collect();
    let mut tables = vec![lt, inc_table];
    // Rebuilt rather than kept from the first sum-check: a lookup per cycle, against `d` tables
    // of `T` extension elements held through every first-sum-check round.
    tables.extend((0..d).map(|i| digit_table(&w.wa, i)));
    let orth_base = tables.len();
    if !wide.is_empty() {
        tables.push(eqr.clone());
        for &column in &wide {
            let (write, i) = wide_digit(column);
            let (addrs, range) = (addrs_of(write), digit_range(params, i));
            for point in [&rho[range.clone()], &sigma[range]] {
                let eq = eq_table(point);
                tables.push(par::map_range(big_t, 1 << 12, |j| eq[params.digit_of(i, addrs[j])]));
            }
        }
    }
    let summand2 = |v: &[E]| {
        let mut s = v[..orth_base].iter().fold(E::ONE, |a, &x| a * x);
        if !z.is_empty() {
            let mut orth = E::ZERO;
            for (a, &zc) in z.iter().enumerate() {
                if zc != E::ZERO {
                    orth += zc * v[orth_base + 1 + 2 * a] * v[orth_base + 2 + 2 * a];
                }
            }
            s += v[orth_base] * orth;
        }
        s
    };
    let mut cycle_rounds = Vec::with_capacity(tau);
    let mut r2 = Vec::with_capacity(tau);
    for _ in 0..tau {
        let msg = dense_round(&tables, params.second_round_degree(), summand2);
        let sent = tx.send(b"twist/cycle-round", &msg);
        let r = tx.draw_challenge();
        cycle_rounds.push(sent);
        r2.push(r);
        bind(&mut tables, r);
    }
    let inc_eval2 = tables[1][0];
    let wa_evals2: Vec<E> = (0..d).map(|i| tables[2 + i][0]).collect();
    let orth_evals: Vec<[E; 2]> =
        (0..wide.len()).map(|a| [tables[orth_base + 1 + 2 * a][0], tables[orth_base + 2 + 2 * a][0]]).collect();
    drop(tables);
    let sent_wa_evals2 = tx.send(b"twist/wa-evals2", &wa_evals2);
    let sent_inc_eval2 = tx.send(b"twist/inc-eval2", &[inc_eval2])[0];
    let sent_orth_flat = tx.send(b"twist/orth-evals", &orth_evals.concat());
    let sent_orth_evals: Vec<[E; 2]> = sent_orth_flat.chunks_exact(2).map(|c| [c[0], c[1]]).collect();

    laps.lap("second sum-check");

    // ---- Lane reduction of the four word claims. ----
    let lanes_inc2 = lane_sums(&w.inc, &eq_table(&r2));
    let (lane_rounds, lane, sent_lane_evals, clear_lane_evals) =
        prove_lanes_in(vec![lanes_rv, lanes_wv, lanes_inc, lanes_inc2], tx);

    laps.lap("lane reduction");
    let clear_proof = TwistProof {
        word_evals,
        orth_lhs,
        link_evals,
        main_rounds: Vec::new(),
        ra_evals,
        wa_evals,
        val_eval,
        cycle_rounds: Vec::new(),
        wa_evals2,
        inc_eval2,
        orth_evals,
        lane_rounds: Vec::new(),
        lane_evals: clear_lane_evals,
        weak_init_eval: None,
    };
    let pts = Points { r_prime, rho, sigma, r_addr, r_cycle, r2, lane };
    let claims = assemble_claims(params, &pts, &clear_proof);
    let proof = TwistProof {
        word_evals: sent_word_evals,
        orth_lhs: sent_orth_lhs,
        link_evals: sent_link_evals,
        main_rounds,
        ra_evals: sent_ra_evals,
        wa_evals: sent_wa_evals,
        val_eval: sent_val_eval,
        cycle_rounds,
        wa_evals2: sent_wa_evals2,
        inc_eval2: sent_inc_eval2,
        orth_evals: sent_orth_evals,
        lane_rounds,
        lane_evals: sent_lane_evals,
        weak_init_eval,
    };
    Ok((proof, claims))
}

#[allow(clippy::too_many_arguments)]
fn assemble_claims_in<A: TwistAlgebra>(
    params: &TwistParams,
    pts: &Points,
    ra_evals: &[A::V],
    wa_evals: &[A::V],
    wa_evals2: &[A::V],
    orth_evals: &[[A::V; 2]],
    link_evals: &[A::V],
    lane_evals: &[A::V],
) -> Vec<(ColumnId, Vec<BinExt>, A::V)> {
    let mut claims = Vec::new();
    let mut digit_claim = |column: ColumnId, i: usize, y: &[E], value: &A::V| {
        let x = &pts.r_addr[digit_range(params, i)];
        if params.is_wide(i) {
            claims.push((column, [x, y].concat(), value.clone()));
        } else {
            // `A~(x, y) = 1 + x + a~(y)` for the address bit column `a`.
            claims.push((column, y.to_vec(), value.clone() + A::V::from(E::ONE + x[0])));
        }
    };
    for i in 0..params.d() {
        digit_claim(ColumnId::Ra(i), i, &pts.r_cycle, &ra_evals[i]);
        digit_claim(ColumnId::Wa(i), i, &pts.r_cycle, &wa_evals[i]);
        digit_claim(ColumnId::Wa(i), i, &pts.r2, &wa_evals2[i]);
    }
    for (&column, evals) in params.wide_columns().iter().zip(orth_evals) {
        let range = digit_range(params, wide_digit(column).1);
        claims.push((column, [&pts.rho[range.clone()], &pts.r2[..]].concat(), evals[0].clone()));
        claims.push((column, [&pts.sigma[range], &pts.r2[..]].concat(), evals[1].clone()));
    }
    let mut link_values = link_evals.iter();
    for &column in &params.wide_columns() {
        let (write, i) = wide_digit(column);
        for b in digit_range(params, i) {
            let column = if write { ColumnId::WaBit(b) } else { ColumnId::RaBit(b) };
            let value = link_values.next().expect("one value per digit bit").clone();
            claims.push((column, pts.r_prime.clone(), value));
        }
    }
    let words = [
        (ColumnId::Rv, &pts.r_prime),
        (ColumnId::Wv, &pts.r_prime),
        (ColumnId::Inc, &pts.r_prime),
        (ColumnId::Inc, &pts.r2),
    ];
    for ((column, y), value) in words.into_iter().zip(lane_evals) {
        claims.push((column, [&pts.lane[..], &y[..]].concat(), value.clone()));
    }
    claims
}

pub(crate) fn verify_mode(
    params: &TwistParams,
    init: &Init,
    proof: &TwistProof,
    t: &mut BinTranscript,
    mode: Mode,
) -> Result<Vec<ColumnClaim>, TwistError> {
    let initial = bind_header(params, init, &mut PlainHeader(t))?;
    let claims = verify_mode_algebra(params, init, proof, initial, &mut PlainAlgebra, t, mode)?;
    Ok(claims.into_iter().map(|(column, point, value)| ColumnClaim { column, point, value }).collect())
}

#[allow(clippy::type_complexity)]
fn verify_mode_algebra<A: TwistAlgebra>(
    params: &TwistParams,
    init: &Init,
    proof: &TwistProof,
    (r_prime, rho, sigma): (Vec<BinExt>, Vec<BinExt>, Vec<BinExt>),
    a: &mut A,
    t: &mut BinTranscript,
    mode: Mode,
) -> Result<Vec<(ColumnId, Vec<BinExt>, A::V)>, TwistError> {
    params.check()?;
    params.require_separate()?;
    init.require_public(params)?;
    if !proof.shape_ok(params) || proof.weak_init_eval.is_some() != mode.free_init {
        return Err(TwistError::Shape);
    }
    let (kappa, tau) = (params.log_k, params.log_t);
    if r_prime.len() != tau || rho.len() != kappa || sigma.len() != kappa {
        return Err(TwistError::Shape);
    }

    let word_evals = a.recv(t, b"twist/word-evals", &proof.word_evals);
    let orth_lhs = a.recv(t, b"twist/orth-lhs", &proof.orth_lhs);
    let link_evals = a.recv(t, b"twist/link-evals", &proof.link_evals);
    let batching = draw_batching(params, mode, t);
    let mut claim = word_evals[0].clone() * batching.read
        + (word_evals[1].clone() + word_evals[2].clone()) * batching.write
        + wide_claim_in::<A>(&batching, &orth_lhs, &link_evals);

    // First sum-check.
    let mut point = Vec::with_capacity(kappa + tau);
    for msg in &proof.main_rounds {
        let m = a.recv(t, b"twist/main-round", msg);
        let r = t.challenge_ext();
        claim = a.reduce_round(claim, &m, msg.len(), r).ok_or(TwistError::Shape)?;
        point.push(r);
    }
    let r_cycle = point.split_off(kappa);
    let r_addr = point;
    let ra_evals = a.recv(t, b"twist/ra-evals", &proof.ra_evals);
    let wa_evals = a.recv(t, b"twist/wa-evals", &proof.wa_evals);
    let val_eval = a.recv(t, b"twist/val-eval", &[proof.val_eval]).pop().expect("val_eval");
    let product = |alg: &mut A, xs: &[A::V]| -> A::V {
        let mut acc = xs[0].clone();
        for x in &xs[1..] {
            acc = alg.mul(acc, x.clone());
        }
        acc
    };
    let (lin_r, lin_w) = wide_coefficients(params, &r_addr, &rho, &sigma, &batching);
    let mut linear = A::V::from(E::ZERO);
    for i in 0..params.d() {
        linear = linear + ra_evals[i].clone() * lin_r[i] + wa_evals[i].clone() * lin_w[i];
    }
    let prod_ra = product(a, &ra_evals);
    let prod_wa = product(a, &wa_evals);
    let rw = prod_ra * batching.read + prod_wa * batching.write;
    let rw_val = a.mul(rw, val_eval.clone());
    if !a.zero(claim + (rw_val + linear) * eq_points(&r_prime, &r_cycle)) {
        return Err(TwistError::MainSumcheck);
    }

    // Second sum-check.
    let init_eval = match proof.weak_init_eval {
        Some(v) => a.recv(t, b"twist/weak-init", &[v]).pop().expect("weak_init"),
        None => A::V::from(init.eval(&r_addr)),
    };
    let z = draw_orth_weights(params, mode, t);
    let mut claim2 = val_eval + init_eval;
    for (&zc, lhs) in z.iter().zip(&orth_lhs) {
        claim2 = claim2 + lhs.clone() * zc;
    }
    let mut r2 = Vec::with_capacity(tau);
    for msg in &proof.cycle_rounds {
        let m = a.recv(t, b"twist/cycle-round", msg);
        let r = t.challenge_ext();
        claim2 = a.reduce_round(claim2, &m, msg.len(), r).ok_or(TwistError::Shape)?;
        r2.push(r);
    }
    let wa_evals2 = a.recv(t, b"twist/wa-evals2", &proof.wa_evals2);
    let inc_eval2 = a.recv(t, b"twist/inc-eval2", &[proof.inc_eval2]).pop().expect("inc_eval2");
    let orth_flat = a.recv(t, b"twist/orth-evals", &proof.orth_evals.concat());
    let orth_evals: Vec<[A::V; 2]> = orth_flat.chunks_exact(2).map(|c| [c[0].clone(), c[1].clone()]).collect();
    let lt = if mode.swap_lt { lt_points(&r_cycle, &r2) } else { lt_points(&r2, &r_cycle) };
    let mut orth = A::V::from(E::ZERO);
    for (&zc, evals) in z.iter().zip(&orth_evals) {
        let p = a.mul(evals[0].clone(), evals[1].clone());
        orth = orth + p * zc;
    }
    let prod_wa2 = product(a, &wa_evals2);
    let prod_wa2_inc = a.mul(prod_wa2, inc_eval2.clone());
    if !a.zero(claim2 + prod_wa2_inc * lt + orth * eq_points(&r_prime, &r2)) {
        return Err(TwistError::CycleSumcheck);
    }

    // Lane reduction.
    let e = t.challenge_exts(WORD_CLAIMS);
    let word_values = [word_evals[0].clone(), word_evals[1].clone(), word_evals[2].clone(), inc_eval2];
    let mut claim3 = A::V::from(E::ZERO);
    for (&ec, wv) in e.iter().zip(&word_values) {
        claim3 = claim3 + wv.clone() * ec;
    }
    let mut lane = Vec::with_capacity(LANE_VARS);
    for msg in &proof.lane_rounds {
        let m = a.recv(t, b"twist/lane-round", msg);
        let r = t.challenge_ext();
        claim3 = a.reduce_round(claim3, &m, msg.len(), r).ok_or(TwistError::Shape)?;
        lane.push(r);
    }
    let lane_evals = a.recv(t, b"twist/lane-evals", &proof.lane_evals);
    let mut batched = A::V::from(E::ZERO);
    for (&ec, lv) in e.iter().zip(&lane_evals) {
        batched = batched + lv.clone() * ec;
    }
    if !a.zero(claim3 + batched * lane_weight(&lane)) {
        return Err(TwistError::LaneSumcheck);
    }

    let pts = Points { r_prime, rho, sigma, r_addr, r_cycle, r2, lane };
    Ok(assemble_claims_in::<A>(
        params,
        &pts,
        &ra_evals,
        &wa_evals,
        &wa_evals2,
        &orth_evals,
        &link_evals,
        &lane_evals,
    ))
}

/// The value a column's multilinear extension must take for `claim` to hold, computed from the
/// witness. Linear in the column size; for tests and for callers that want to self-check.
pub fn claim_holds<F: ChallengeField>(params: &TwistParams, witness: &TwistWitness, claim: &ColumnClaim<F>) -> bool {
    let tau = params.log_t;
    let split = claim.point.len() - tau;
    let eq_cycle = eq_table(&claim.point[split..]);
    let value = match claim.column {
        ColumnId::Ra(i) | ColumnId::Wa(i) => {
            let addrs = if matches!(claim.column, ColumnId::Ra(_)) { &witness.ra } else { &witness.wa };
            if params.is_wide(i) {
                let eq_digit = eq_table(&claim.point[..split]);
                (0..1usize << tau).fold(F::ZERO, |a, j| a + eq_cycle[j] * eq_digit[params.digit_of(i, addrs[j])])
            } else {
                (0..1usize << tau).filter(|&j| params.digit_of(i, addrs[j]) == 1).fold(F::ZERO, |a, j| a + eq_cycle[j])
            }
        }
        ColumnId::Row => {
            // Entry `y` of row `j`: the increments' bits, then each digit's stored columns.
            let eq_row = eq_table(&claim.point[..split]);
            let n = params.port_words();
            (0..1usize << tau).fold(F::ZERO, |acc, j| {
                let mut row = F::ZERO;
                for l in 0..n {
                    let mut inc = witness.inc[j * n + l];
                    while inc != 0 {
                        row += eq_row[64 * l + inc.trailing_zeros() as usize];
                        inc &= inc - 1;
                    }
                }
                for i in 0..params.d() {
                    let v = params.digit_of(i, witness.ra[j]);
                    if v != 0 {
                        row += eq_row[params.row_offset(i) + if params.is_wide(i) { v - 1 } else { 0 }];
                    }
                }
                acc + eq_cycle[j] * row
            })
        }
        ColumnId::Entry(e) => {
            let words = params.port_words();
            let set = |j: usize| match (0..params.d()).rev().find(|&i| e >= params.row_offset(i)) {
                None => (witness.inc[j * words + e / 64] >> (e % 64)) & 1 == 1,
                Some(i) => params.digit_of(i, witness.ra[j]) == e - params.row_offset(i) + 1,
            };
            (0..1usize << tau).filter(|&j| set(j)).fold(F::ZERO, |a, j| a + eq_cycle[j])
        }
        ColumnId::RaBit(b) | ColumnId::WaBit(b) => {
            let addrs = if matches!(claim.column, ColumnId::RaBit(_)) { &witness.ra } else { &witness.wa };
            (0..1usize << tau).filter(|&j| (addrs[j] >> b) & 1 == 1).fold(F::ZERO, |a, j| a + eq_cycle[j])
        }
        ColumnId::Rv | ColumnId::Wv | ColumnId::Inc => {
            let words = match claim.column {
                ColumnId::Rv => &witness.rv,
                ColumnId::Wv => &witness.wv,
                _ => &witness.inc,
            };
            // The word index (with ports, `j 2^port_vars + l`) above the lane bits.
            mle_eval(&lane_sums(words, &eq_table(&claim.point[LANE_VARS..])), &claim.point[..LANE_VARS])
        }
    };
    value == claim.value
}

// ================================================================================================
// Hiding-as-a-mode `umem` continuation Twist (`Init -> Final_Commit`, zero `b = 1` trace rows)
// ================================================================================================

/// Proof of a one-bit-digit Twist continuation turn (`Init -> Final_Commit`) suitable for both
/// transparent and hiding-mode (`Tx::padded`) execution, with zero `b = 1` blinding half on the
/// trace columns.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TwistContinuationProof {
    pub word_evals: [BinExt; 3],
    pub main_rounds: Vec<Vec<BinExt>>,
    pub ra_evals: Vec<BinExt>,
    pub wa_evals: Vec<BinExt>,
    pub val_eval: BinExt,
    /// `[M_init^(r_addr), B_init^(r_addr)]`, present iff `Init::Committed(_)`.
    pub init_eval: Option<[BinExt; 2]>,
    /// `[M_final^(r_addr), B_final^(r_addr)]`.
    pub final_eval: [BinExt; 2],
    pub cycle_rounds: Vec<Vec<BinExt>>,
    pub wa_evals2: Vec<BinExt>,
    pub inc_eval2: BinExt,
    pub lane_rounds: Vec<Vec<BinExt>>,
    /// `[rv, wv, inc1, inc2, final_blinded]` (5) or `+ [init_blinded]` (6 when `Init::Committed`).
    pub lane_evals: Vec<BinExt>,
}

impl TwistContinuationProof {
    fn shape_ok(&self, params: &TwistParams, init_committed: bool) -> bool {
        let d = params.d();
        if d != params.log_k {
            return false;
        }
        let expected_lanes = if init_committed { WORD_CLAIMS + 2 } else { WORD_CLAIMS + 1 };
        let rounds_ok = |rounds: &[Vec<E>], degs: &[usize]| {
            rounds.len() == degs.len() && rounds.iter().zip(degs).all(|(m, &deg)| m.len() == deg)
        };
        let mut main_degs = vec![2usize; params.log_k];
        main_degs.extend(vec![d + 2; params.log_t]);
        rounds_ok(&self.main_rounds, &main_degs)
            && self.ra_evals.len() == d
            && self.wa_evals.len() == d
            && self.init_eval.is_some() == init_committed
            && rounds_ok(&self.cycle_rounds, &vec![d + 2; params.log_t])
            && self.wa_evals2.len() == d
            && rounds_ok(&self.lane_rounds, &[2; LANE_VARS])
            && self.lane_evals.len() == expected_lanes
    }

    /// Total number of padded [`BinExt`] elements carried by a valid [`TwistContinuationProof`].
    pub fn payload_field_count(&self) -> Option<usize> {
        let d = self.ra_evals.len();
        let log_t = self.cycle_rounds.len();
        let init_committed = self.init_eval.is_some();
        let expected_lanes = if init_committed { WORD_CLAIMS + 2 } else { WORD_CLAIMS + 1 };
        if d == 0
            || self.wa_evals.len() != d
            || self.wa_evals2.len() != d
            || self.lane_rounds.len() != LANE_VARS
            || !self.lane_rounds.iter().all(|r| r.len() == 2)
            || self.lane_evals.len() != expected_lanes
            || log_t == 0
            || self.main_rounds.len() != d.checked_add(log_t)?
        {
            return None;
        }
        let cyc_deg = d.checked_add(2)?;
        if !self.main_rounds[..d].iter().all(|r| r.len() == 2)
            || !self.main_rounds[d..].iter().all(|r| r.len() == cyc_deg)
            || !self.cycle_rounds.iter().all(|r| r.len() == cyc_deg)
        {
            return None;
        }
        let main = d.checked_mul(2)?.checked_add(log_t.checked_mul(cyc_deg)?)?;
        let cycle = log_t.checked_mul(cyc_deg)?;
        3usize
            .checked_add(main)?
            .checked_add(d.checked_mul(3)?)?
            .checked_add(4)?
            .checked_add(if init_committed { 2 } else { 0 })?
            .checked_add(cycle)?
            .checked_add(LANE_VARS.checked_mul(2)?)?
            .checked_add(expected_lanes)
    }

    /// Number of hidden-value products taken by [`verify_continuation_with_algebra`].
    pub fn expected_hidden_products(&self) -> Option<usize> {
        let d = self.ra_evals.len();
        if d == 0 {
            return None;
        }
        d.checked_mul(3)?.checked_sub(1)
    }

    fn elements(&self) -> Vec<E> {
        let mut out = self.word_evals.to_vec();
        out.extend(self.main_rounds.iter().flatten());
        out.extend(&self.ra_evals);
        out.extend(&self.wa_evals);
        out.push(self.val_eval);
        if let Some(init) = self.init_eval {
            out.extend(init);
        }
        out.extend(self.final_eval);
        out.extend(self.cycle_rounds.iter().flatten());
        out.extend(&self.wa_evals2);
        out.push(self.inc_eval2);
        out.extend(self.lane_rounds.iter().flatten());
        out.extend(&self.lane_evals);
        out
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.exts(&self.elements());
        w.finish()
    }

    pub fn from_bytes(params: &TwistParams, init_committed: bool, bytes: &[u8]) -> Option<Self> {
        if params.d() != params.log_k || !bytes.len().is_multiple_of(BIN_EXT_BYTES) {
            return None;
        }
        let mut r = Reader::new(bytes);
        let mut it = r.exts(bytes.len() / BIN_EXT_BYTES)?.into_iter();
        r.finish()?;
        let d = params.d();
        let mut take = |n: usize| -> Option<Vec<E>> { (0..n).map(|_| it.next()).collect() };
        let word_evals: [E; 3] = take(3)?.try_into().ok()?;
        let mut main_rounds = Vec::with_capacity(params.log_k + params.log_t);
        for m in 0..params.log_k + params.log_t {
            main_rounds.push(take(if m < params.log_k { 2 } else { d + 2 })?);
        }
        let ra_evals = take(d)?;
        let wa_evals = take(d)?;
        let val_eval = take(1)?[0];
        let init_eval = if init_committed {
            Some(take(2)?.try_into().ok()?)
        } else {
            None
        };
        let final_eval: [E; 2] = take(2)?.try_into().ok()?;
        let cycle_rounds = (0..params.log_t).map(|_| take(d + 2)).collect::<Option<_>>()?;
        let wa_evals2 = take(d)?;
        let inc_eval2 = take(1)?[0];
        let lane_rounds = (0..LANE_VARS).map(|_| take(2)).collect::<Option<_>>()?;
        let expected_lanes = if init_committed { WORD_CLAIMS + 2 } else { WORD_CLAIMS + 1 };
        let lane_evals = take(expected_lanes)?;
        if it.next().is_some() {
            return None;
        }
        Some(Self {
            word_evals,
            main_rounds,
            ra_evals,
            wa_evals,
            val_eval,
            init_eval,
            final_eval,
            cycle_rounds,
            wa_evals2,
            inc_eval2,
            lane_rounds,
            lane_evals,
        })
    }
}

/// Number of field elements sent by [`prove_continuation_with_channel`].
pub fn continuation_hidden_sends(params: &TwistParams, init_committed: bool) -> usize {
    let d = params.d();
    let cyc_deg = d + 2;
    let expected_lanes = if init_committed { WORD_CLAIMS + 2 } else { WORD_CLAIMS + 1 };
    3 + params.log_k * 2
        + 2 * params.log_t * cyc_deg
        + 3 * d
        + 4
        + if init_committed { 2 } else { 0 }
        + 2 * LANE_VARS
        + expected_lanes
}

/// Number of hidden-value products taken by [`verify_continuation_with_algebra`].
pub fn continuation_hidden_products(params: &TwistParams) -> usize {
    3 * params.d() - 1
}

/// Bind one-bit-digit continuation `(params, init, final_root)` into `h` and draw `r_prime`.
pub fn bind_continuation_header(
    params: &TwistParams,
    init: &Init,
    final_root: UmemRoot,
    h: &mut impl TwistHeader,
) -> Result<Vec<BinExt>, TwistError> {
    params.check()?;
    params.require_separate()?;
    if params.d() != params.log_k {
        return Err(TwistError::Params("continuation requires one-bit address digits"));
    }
    init.check(params)?;
    h.absorb_header(b"twist/cont-params", &params.descriptor());
    match init {
        Init::Zero => h.absorb_header(b"twist/init", b"zero"),
        Init::Image(words) => h.absorb_words(b"twist/init-image", words),
        Init::Committed(root) => h.absorb_header(b"twist/init-committed", &root.to_bytes()),
    }
    h.absorb_header(b"twist/final-root", &final_root.to_bytes());
    Ok(h.draw_challenges(params.log_t))
}

fn prove_lanes_n_in(lanes: Vec<Vec<E>>, tx: &mut impl TwistTx) -> (Vec<Vec<E>>, Vec<E>, Vec<E>, Vec<E>) {
    let n = lanes.len();
    let e = tx.draw_challenges(n);
    let mut tables = vec![(0..64).map(|u| E::from_gf64(GF2_64(1 << u))).collect()];
    tables.extend(lanes);
    let (mut rounds, mut point) = (Vec::with_capacity(LANE_VARS), Vec::with_capacity(LANE_VARS));
    for _ in 0..LANE_VARS {
        let msg = dense_round(&tables, 2, |v| {
            let lin = e.iter().enumerate().fold(E::ZERO, |acc, (i, &ec)| acc + ec * v[1 + i]);
            v[0] * lin
        });
        let sent = tx.send(b"twist/cont-lane-round", &msg);
        let r = tx.draw_challenge();
        rounds.push(sent);
        point.push(r);
        bind(&mut tables, r);
    }
    let evals: Vec<E> = (1..=n).map(|c| tables[c][0]).collect();
    let sent_evals = tx.send(b"twist/cont-lane-evals", &evals);
    (rounds, point, sent_evals, evals)
}

/// Prove a one-bit-digit Twist continuation turn (`Init -> Final_Commit`) through `TwistTx`
/// (transparent or hiding-mode padded) with zero `b = 1` trace blinding half.
#[allow(clippy::too_many_arguments)]
pub fn prove_continuation_with_channel(
    params: &TwistParams,
    init: &Init,
    w: &TwistWitness,
    boundary: &ZkBoundaryWitness,
    r_prime: Vec<BinExt>,
    tx: &mut impl TwistTx,
) -> Result<(TwistContinuationProof, Vec<ColumnClaim>, UmemBoundaryClaims), TwistError> {
    params.check()?;
    params.require_separate()?;
    if params.d() != params.log_k {
        return Err(TwistError::Params("continuation requires one-bit address digits"));
    }
    init.check(params)?;
    w.check(params)?;
    let k_cells = 1usize << params.log_k;
    if boundary.init_data.len() != k_cells
        || boundary.init_blind.len() != k_cells
        || boundary.final_data.len() != k_cells
        || boundary.final_blind.len() != k_cells
    {
        return Err(TwistError::Shape);
    }
    match init {
        Init::Zero if boundary.init_data.iter().any(|&x| x != 0) => return Err(TwistError::Shape),
        Init::Image(words) if boundary.init_data != *words => return Err(TwistError::Shape),
        _ => {}
    }
    let (kappa, tau, d) = (params.log_k, params.log_t, params.d());
    if r_prime.len() != tau {
        return Err(TwistError::Shape);
    }
    let init_committed = init.is_committed();
    let big_t = 1usize << tau;

    let eqr = eq_table(&r_prime);
    let lanes_rv = lane_sums(&w.rv, &eqr);
    let lanes_wv = lane_sums(&w.wv, &eqr);
    let lanes_inc = lane_sums(&w.inc, &eqr);
    let word_evals = [word_of_lanes(&lanes_rv), word_of_lanes(&lanes_wv), word_of_lanes(&lanes_inc)];
    let sent_word_evals: [E; 3] = tx.send(b"twist/cont-word-evals", &word_evals).try_into().expect("three word_evals");
    let g = tx.draw_challenge();
    let (read, write) = (E::ONE, g);

    // ---- First sum-check: address rounds (`log_k`, deg 2) ----
    let mut read_w = eqr.clone();
    let mut write_w = eqr.clone();
    let mut write_plain = vec![E::ONE; big_t];
    let mut init_bound: Vec<E> = boundary.init_data.iter().map(|&x| E::from_gf64(GF2_64(x))).collect();
    let mut main_rounds = Vec::with_capacity(kappa + tau);
    let mut r_addr = Vec::with_capacity(kappa);
    let order: Vec<u32> = (0..big_t as u32).collect();

    for m in 0..kappa {
        let (rd, wr) = address_round_sums(
            &AddressRound {
                m,
                order: &order,
                ra: &w.ra,
                wa: &w.wa,
                inc: &w.inc,
                read_w: &read_w,
                write_w: &write_w,
                write_plain: &write_plain,
                init_bound: &init_bound,
            },
            true,
            true,
        );
        let quad = |s: &[E; 3], x: E| s[0] + (s[0] + s[1] + s[2]) * x + s[2] * x * x;
        let evals: Vec<E> = (0..=2).map(|x| {
            let xn = E::domain_node(x as u64);
            read * quad(&rd, xn) + write * quad(&wr, xn)
        }).collect();
        let msg = encode_round_evals(&evals);
        let sent = tx.send(b"twist/cont-main-round", &msg);
        let r = tx.draw_challenge();
        main_rounds.push(sent);
        r_addr.push(r);
        scale_by_bit(&mut read_w, r, |j| (w.ra[j] >> m) & 1 == 1);
        scale_by_bit(&mut write_w, r, |j| (w.wa[j] >> m) & 1 == 1);
        scale_by_bit(&mut write_plain, r, |j| (w.wa[j] >> m) & 1 == 1);
        init_bound = dsig_binfield::poly::fold(&init_bound, r);
    }
    drop((read_w, write_w));
    let init_eval_0 = init_bound[0];

    // ---- First sum-check: cycle rounds (`log_t`, deg `d + 2`) ----
    let digit_table = |addrs: &[u32], i: usize| -> Vec<E> {
        let eq = eq_table(&r_addr[i..i + 1]);
        par::map_range(big_t, 1 << 12, |j| eq[((addrs[j] >> i) & 1) as usize])
    };
    let mut val = vec![E::ZERO; big_t];
    let mut acc = init_eval_0;
    for j in 0..big_t {
        val[j] = acc;
        if w.inc[j] != 0 {
            acc += write_plain[j].mul_gf64(GF2_64(w.inc[j]));
        }
    }
    drop(write_plain);
    let mut tables = vec![eqr, val];
    tables.extend((0..d).map(|i| digit_table(&w.ra, i)));
    tables.extend((0..d).map(|i| digit_table(&w.wa, i)));
    let summand = |v: &[E]| {
        let pr = v[2..2 + d].iter().fold(E::ONE, |a, &x| a * x);
        let pw = v[2 + d..2 + 2 * d].iter().fold(E::ONE, |a, &x| a * x);
        v[0] * (read * pr + write * pw) * v[1]
    };
    let mut r_cycle = Vec::with_capacity(tau);
    for _ in 0..tau {
        let msg = dense_round(&tables, d + 2, summand);
        let sent = tx.send(b"twist/cont-main-round", &msg);
        let r = tx.draw_challenge();
        main_rounds.push(sent);
        r_cycle.push(r);
        bind(&mut tables, r);
    }
    let ra_evals: Vec<E> = (0..d).map(|i| tables[2 + i][0]).collect();
    let wa_evals: Vec<E> = (0..d).map(|i| tables[2 + d + i][0]).collect();
    let val_eval = tables[1][0];
    drop(tables);
    let sent_ra_evals = tx.send(b"twist/cont-ra-evals", &ra_evals);
    let sent_wa_evals = tx.send(b"twist/cont-wa-evals", &wa_evals);
    let sent_val_eval = tx.send(b"twist/cont-val-eval", &[val_eval])[0];

    // ---- Boundary word evaluations (all padded through `tx`) ----
    let init_blind_cells: Vec<GF2_64> = boundary.init_blind.iter().map(|&x| GF2_64(x)).collect();
    let final_data_cells: Vec<GF2_64> = boundary.final_data.iter().map(|&x| GF2_64(x)).collect();
    let final_blind_cells: Vec<GF2_64> = boundary.final_blind.iter().map(|&x| GF2_64(x)).collect();
    let init_eval_1 = mle_eval_gf64(&init_blind_cells, &r_addr);
    let final_eval_0 = mle_eval_gf64(&final_data_cells, &r_addr);
    let final_eval_1 = mle_eval_gf64(&final_blind_cells, &r_addr);
    let sent_init_eval = if init_committed {
        Some(tx.send(b"twist/cont-init-eval", &[init_eval_0, init_eval_1]).try_into().expect("two init_eval"))
    } else {
        None
    };
    let sent_final_eval: [E; 2] = tx.send(b"twist/cont-final-eval", &[final_eval_0, final_eval_1]).try_into().expect("two final_eval");

    // ---- Challenge `h` batching `M_final + M_init = sum_j wa * inc` + boundary blinding `b*` ----
    let h = tx.draw_challenge();
    let b_star = tx.draw_challenge();
    if b_star == E::ZERO {
        return Err(TwistError::BlindingSpan);
    }

    // ---- Second sum-check over cycles (`log_t`, deg `d + 2`) with kernel `lt(j', r_cycle) + h` ----
    let lt = lt_table_first_boolean(&r_cycle);
    let lt_h: Vec<E> = lt.into_iter().map(|l| l + h).collect();
    let inc_table: Vec<E> = w.inc.iter().map(|&x| E::from_gf64(GF2_64(x))).collect();
    let mut tables = vec![lt_h, inc_table];
    tables.extend((0..d).map(|i| digit_table(&w.wa, i)));
    let mut cycle_rounds = Vec::with_capacity(tau);
    let mut r2 = Vec::with_capacity(tau);
    for _ in 0..tau {
        let msg = dense_round(&tables, d + 2, |v| v.iter().fold(E::ONE, |a, &x| a * x));
        let sent = tx.send(b"twist/cont-cycle-round", &msg);
        let r = tx.draw_challenge();
        cycle_rounds.push(sent);
        r2.push(r);
        bind(&mut tables, r);
    }
    let inc_eval2 = tables[1][0];
    let wa_evals2: Vec<E> = (0..d).map(|i| tables[2 + i][0]).collect();
    drop(tables);
    let sent_wa_evals2 = tx.send(b"twist/cont-wa-evals2", &wa_evals2);
    let sent_inc_eval2 = tx.send(b"twist/cont-inc-eval2", &[inc_eval2])[0];

    // ---- Lane reduction of `[rv, wv, inc1, inc2, final_blinded (, init_blinded)]` ----
    let lanes_inc2 = lane_sums(&w.inc, &eq_table(&r2));
    let eq_addr = eq_table(&r_addr);
    let one_plus_b = E::ONE + b_star;
    let blend_lanes = |data_w: &[u64], blind_w: &[u64]| -> Vec<E> {
        let ld = lane_sums(data_w, &eq_addr);
        let lb = lane_sums(blind_w, &eq_addr);
        ld.into_iter().zip(lb).map(|(d_u, b_u)| one_plus_b * d_u + b_star * b_u).collect()
    };
    let mut lane_vecs = vec![lanes_rv, lanes_wv, lanes_inc, lanes_inc2, blend_lanes(&boundary.final_data, &boundary.final_blind)];
    if init_committed {
        lane_vecs.push(blend_lanes(&boundary.init_data, &boundary.init_blind));
    }
    let (lane_rounds, lane, sent_lane_evals, clear_lane_evals) = prove_lanes_n_in(lane_vecs, tx);
    if boundary_blinding_rank(&[(&lane, &r_addr)]) != 640 {
        return Err(TwistError::BlindingSpan);
    }

    let mut trace_claims = Vec::with_capacity(3 * d + WORD_CLAIMS);
    for i in 0..d {
        let off = E::ONE + r_addr[i];
        trace_claims.push(ColumnClaim { column: ColumnId::Ra(i), point: r_cycle.clone(), value: ra_evals[i] + off });
        trace_claims.push(ColumnClaim { column: ColumnId::Wa(i), point: r_cycle.clone(), value: wa_evals[i] + off });
        trace_claims.push(ColumnClaim { column: ColumnId::Wa(i), point: r2.clone(), value: wa_evals2[i] + off });
    }
    for ((column, y), &value) in [
        (ColumnId::Rv, &r_prime),
        (ColumnId::Wv, &r_prime),
        (ColumnId::Inc, &r_prime),
        (ColumnId::Inc, &r2),
    ]
    .into_iter()
    .zip(&clear_lane_evals[..WORD_CLAIMS])
    {
        trace_claims.push(ColumnClaim { column, point: [&lane[..], &y[..]].concat(), value });
    }
    let mem_point = [&lane[..], &r_addr[..], &[b_star]].concat();
    let final_mem = BoundaryClaim { point: mem_point.clone(), value: clear_lane_evals[WORD_CLAIMS] };
    let init_claim = init_committed.then(|| BoundaryClaim { point: mem_point, value: clear_lane_evals[WORD_CLAIMS + 1] });

    let proof = TwistContinuationProof {
        word_evals: sent_word_evals,
        main_rounds,
        ra_evals: sent_ra_evals,
        wa_evals: sent_wa_evals,
        val_eval: sent_val_eval,
        init_eval: sent_init_eval,
        final_eval: sent_final_eval,
        cycle_rounds,
        wa_evals2: sent_wa_evals2,
        inc_eval2: sent_inc_eval2,
        lane_rounds,
        lane_evals: sent_lane_evals,
    };
    Ok((proof, trace_claims, UmemBoundaryClaims { init: init_claim, final_mem }))
}

/// Verify a one-bit-digit [`TwistContinuationProof`] in `TwistAlgebra` (`PlainAlgebra` or hiding
/// `Recorder`), enforcing equality against the public blinded boundary claims `(expected_init, expected_final)`.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub fn verify_continuation_with_algebra<A: TwistAlgebra>(
    params: &TwistParams,
    init: &Init,
    proof: &TwistContinuationProof,
    r_prime: Vec<BinExt>,
    expected_init: Option<&BoundaryClaim>,
    expected_final: &BoundaryClaim,
    a: &mut A,
    t: &mut BinTranscript,
) -> Result<Vec<(ColumnId, Vec<BinExt>, A::V)>, TwistError> {
    params.check()?;
    params.require_separate()?;
    if params.d() != params.log_k {
        return Err(TwistError::Params("continuation requires one-bit address digits"));
    }
    init.check(params)?;
    let init_committed = init.is_committed();
    if !proof.shape_ok(params, init_committed) || r_prime.len() != params.log_t {
        return Err(TwistError::Shape);
    }
    if expected_init.is_some() != init_committed {
        return Err(TwistError::Shape);
    }
    let (kappa, tau, d) = (params.log_k, params.log_t, params.d());

    let word_evals = a.recv(t, b"twist/cont-word-evals", &proof.word_evals);
    let g = t.challenge_ext();
    let (read, write) = (E::ONE, g);
    let mut claim = word_evals[0].clone() * read + (word_evals[1].clone() + word_evals[2].clone()) * write;

    let mut point = Vec::with_capacity(kappa + tau);
    for msg in &proof.main_rounds {
        let m = a.recv(t, b"twist/cont-main-round", msg);
        let r = t.challenge_ext();
        claim = a.reduce_round(claim, &m, msg.len(), r).ok_or(TwistError::Shape)?;
        point.push(r);
    }
    let r_cycle = point.split_off(kappa);
    let r_addr = point;
    let ra_evals = a.recv(t, b"twist/cont-ra-evals", &proof.ra_evals);
    let wa_evals = a.recv(t, b"twist/cont-wa-evals", &proof.wa_evals);
    let val_eval = a.recv(t, b"twist/cont-val-eval", &[proof.val_eval]).pop().expect("val_eval");

    let product = |alg: &mut A, xs: &[A::V]| -> A::V {
        let mut acc = xs[0].clone();
        for x in &xs[1..] {
            acc = alg.mul(acc, x.clone());
        }
        acc
    };
    let prod_ra = product(a, &ra_evals);
    let prod_wa = product(a, &wa_evals);
    let rw_val = a.mul(prod_ra * read + prod_wa * write, val_eval.clone());
    if !a.zero(claim + rw_val * eq_points(&r_prime, &r_cycle)) {
        return Err(TwistError::MainSumcheck);
    }

    let (init_eval_0, init_eval_1) = match &proof.init_eval {
        Some(pair) => {
            let v = a.recv(t, b"twist/cont-init-eval", pair);
            (v[0].clone(), Some(v[1].clone()))
        }
        None => (A::V::from(init.eval(&r_addr)), None),
    };
    let final_pair = a.recv(t, b"twist/cont-final-eval", &proof.final_eval);
    let (final_eval_0, final_eval_1) = (final_pair[0].clone(), final_pair[1].clone());

    let h = t.challenge_ext();
    let b_star = t.challenge_ext();
    if b_star == E::ZERO {
        return Err(TwistError::BlindingSpan);
    }

    let mut claim2 = (val_eval + init_eval_0.clone()) + (final_eval_0.clone() + init_eval_0.clone()) * h;
    let mut r2 = Vec::with_capacity(tau);
    for msg in &proof.cycle_rounds {
        let m = a.recv(t, b"twist/cont-cycle-round", msg);
        let r = t.challenge_ext();
        claim2 = a.reduce_round(claim2, &m, msg.len(), r).ok_or(TwistError::Shape)?;
        r2.push(r);
    }
    let wa_evals2 = a.recv(t, b"twist/cont-wa-evals2", &proof.wa_evals2);
    let inc_eval2 = a.recv(t, b"twist/cont-inc-eval2", &[proof.inc_eval2]).pop().expect("inc_eval2");
    let prod_wa2 = product(a, &wa_evals2);
    let prod_wa2_inc = a.mul(prod_wa2, inc_eval2.clone());
    if !a.zero(claim2 + prod_wa2_inc * (lt_points(&r2, &r_cycle) + h)) {
        return Err(TwistError::CycleSumcheck);
    }

    let one_plus_b = E::ONE + b_star;
    let final_blinded = final_eval_0 * one_plus_b + final_eval_1 * b_star;
    let mut word_values = vec![
        word_evals[0].clone(),
        word_evals[1].clone(),
        word_evals[2].clone(),
        inc_eval2,
        final_blinded,
    ];
    if let Some(init1) = init_eval_1 {
        word_values.push(init_eval_0 * one_plus_b + init1 * b_star);
    }
    let e = t.challenge_exts(word_values.len());
    let mut claim3 = A::V::from(E::ZERO);
    for (&ec, wv) in e.iter().zip(&word_values) {
        claim3 = claim3 + wv.clone() * ec;
    }
    let mut lane = Vec::with_capacity(LANE_VARS);
    for msg in &proof.lane_rounds {
        let m = a.recv(t, b"twist/cont-lane-round", msg);
        let r = t.challenge_ext();
        claim3 = a.reduce_round(claim3, &m, msg.len(), r).ok_or(TwistError::Shape)?;
        lane.push(r);
    }
    let lane_evals = a.recv(t, b"twist/cont-lane-evals", &proof.lane_evals);
    let mut batched = A::V::from(E::ZERO);
    for (&ec, lv) in e.iter().zip(&lane_evals) {
        batched = batched + lv.clone() * ec;
    }
    if !a.zero(claim3 + batched * lane_weight(&lane)) {
        return Err(TwistError::LaneSumcheck);
    }

    let mem_point = [&lane[..], &r_addr[..], &[b_star]].concat();
    if expected_final.point != mem_point {
        return Err(TwistError::Shape);
    }
    if !a.zero(lane_evals[WORD_CLAIMS].clone() + A::V::from(expected_final.value)) {
        return Err(TwistError::LaneSumcheck);
    }
    if let Some(exp_init) = expected_init {
        if exp_init.point != mem_point {
            return Err(TwistError::Shape);
        }
        if !a.zero(lane_evals[WORD_CLAIMS + 1].clone() + A::V::from(exp_init.value)) {
            return Err(TwistError::LaneSumcheck);
        }
    }

    let mut claims = Vec::with_capacity(3 * d + WORD_CLAIMS);
    for i in 0..d {
        let off = A::V::from(E::ONE + r_addr[i]);
        claims.push((ColumnId::Ra(i), r_cycle.clone(), ra_evals[i].clone() + off.clone()));
        claims.push((ColumnId::Wa(i), r_cycle.clone(), wa_evals[i].clone() + off.clone()));
        claims.push((ColumnId::Wa(i), r2.clone(), wa_evals2[i].clone() + off));
    }
    for ((column, y), value) in [
        (ColumnId::Rv, &r_prime),
        (ColumnId::Wv, &r_prime),
        (ColumnId::Inc, &r_prime),
        (ColumnId::Inc, &r2),
    ]
    .into_iter()
    .zip(&lane_evals[..WORD_CLAIMS])
    {
        claims.push((column, [&lane[..], &y[..]].concat(), value.clone()));
    }
    Ok(claims)
}

#[cfg(test)]
mod address_round_tests {
    use dsig_field::rng::SplitMix64;

    use super::*;

    fn rand_e(rng: &mut SplitMix64) -> E {
        BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))
    }

    /// The serial, time-block and pair-bucket address rounds give the same sums, for every round
    /// of a memory, in both accumulation orders, with and without each term.
    #[test]
    fn three_address_round_paths_agree() {
        let mut rng = SplitMix64::new(77);
        let (kappa, t) = (6usize, 1usize << 11);
        let ra: Vec<u32> = (0..t).map(|_| (rng.next_u64() % (1 << kappa)) as u32).collect();
        let wa: Vec<u32> = (0..t).map(|_| (rng.next_u64() % (1 << kappa)) as u32).collect();
        let inc: Vec<u64> = (0..t).map(|j| if j % 5 == 0 { 0 } else { rng.next_u64() }).collect();
        let read_w: Vec<E> = (0..t).map(|_| rand_e(&mut rng)).collect();
        let write_w: Vec<E> = (0..t).map(|_| rand_e(&mut rng)).collect();
        let write_plain: Vec<E> = (0..t).map(|_| rand_e(&mut rng)).collect();
        for reversed in [false, true] {
            let order: Vec<u32> = (0..t as u32).map(|n| if reversed { t as u32 - 1 - n } else { n }).collect();
            for m in 0..kappa {
                let init_bound: Vec<E> = (0..1usize << (kappa - m)).map(|_| rand_e(&mut rng)).collect();
                let r = AddressRound {
                    m,
                    order: &order,
                    ra: &ra,
                    wa: &wa,
                    inc: &inc,
                    read_w: &read_w,
                    write_w: &write_w,
                    write_plain: &write_plain,
                    init_bound: &init_bound,
                };
                for (read, write) in [(true, true), (false, true), (true, false)] {
                    let serial = address_round_sums_serial(&r, read, write);
                    assert_eq!(address_round_sums_by_time(&r, read, write), serial, "time blocks, m = {m}");
                    assert_eq!(address_round_sums_by_pair(&r, read, write), serial, "pair buckets, m = {m}");
                    assert_ne!(serial, ([E::ZERO; 3], [E::ZERO; 3]));
                }
            }
        }
    }
}
