//! A second prover, for tests: the protocol of `notes/twist.md` transcribed over explicit
//! tables, with every column given bit by bit.
//!
//! It shares nothing with the address rounds of [`crate::protocol::prove_mode`] (it keeps the
//! full `K x T` tables and never looks at an address as an integer), so agreement of the two
//! provers' proofs checks the fast prover against the specification; and since it takes the
//! digit columns as arbitrary bits, it can prove about columns that are not one-hot.

use dsig_binfield::poly::{eq_table, fold, mle_eval};
use dsig_binfield::{BinTranscript, GF2_64};
use dsig_field::sumcheck::bind;

use crate::params::{ColumnClaim, ColumnId, Init, TwistParams};
use crate::protocol::{
    Mode, Points, TwistProof, assemble_claims, wide_claim, bind_statement, digit_range, draw_batching, draw_orth_weights, lane_sums,
    prove_lanes, wide_digit, word_of_lanes,
};
use crate::sumcheck::{E, dense_round, lt_table_first_boolean, lt_table_second_boolean, round_step};
use crate::witness::TwistWitness;

/// Every column as explicit bits. Digit column `i` has `2^digits[i]` bits per cycle (digit value
/// in the low index bits), also when the digit is one bit wide: then entry `(1, j)` is the
/// committed address bit and entry `(0, j)` is its complement.
#[derive(Clone, Debug)]
pub(crate) struct Dense {
    pub ra: Vec<Vec<bool>>,
    pub wa: Vec<Vec<bool>>,
    /// Binary address bits, `ra_bits[b][j]` (all `log_k` bits; only those of one-hot digits are
    /// columns of the argument).
    pub ra_bits: Vec<Vec<bool>>,
    pub wa_bits: Vec<Vec<bool>>,
    pub rv: Vec<u64>,
    pub wv: Vec<u64>,
    pub inc: Vec<u64>,
}

impl Dense {
    pub fn from_witness(params: &TwistParams, w: &TwistWitness) -> Self {
        let digits = |addrs: &[u32]| {
            (0..params.d())
                .map(|i| {
                    let c = params.digits[i];
                    let mut bits = vec![false; addrs.len() << c];
                    for (j, &a) in addrs.iter().enumerate() {
                        bits[params.digit_of(i, a) + (j << c)] = true;
                    }
                    bits
                })
                .collect()
        };
        let bits = |addrs: &[u32]| (0..params.log_k).map(|b| addrs.iter().map(|&a| (a >> b) & 1 == 1).collect()).collect();
        Self {
            ra: digits(&w.ra),
            wa: digits(&w.wa),
            ra_bits: bits(&w.ra),
            wa_bits: bits(&w.wa),
            rv: w.rv.clone(),
            wv: w.wv.clone(),
            inc: w.inc.clone(),
        }
    }

    fn digit(&self, column: ColumnId) -> &[bool] {
        match column {
            ColumnId::Ra(i) => &self.ra[i],
            ColumnId::Wa(i) => &self.wa[i],
            _ => unreachable!("not a digit column"),
        }
    }

    /// Whether `claim` holds on these columns.
    pub fn claim_holds(&self, params: &TwistParams, claim: &ColumnClaim) -> bool {
        let value = match claim.column {
            ColumnId::Ra(i) | ColumnId::Wa(i) => {
                let bits = self.digit(claim.column);
                if params.is_wide(i) {
                    mle_eval(&to_field(bits), &claim.point)
                } else {
                    let address_bit: Vec<bool> = bits.chunks_exact(2).map(|pair| pair[1]).collect();
                    mle_eval(&to_field(&address_bit), &claim.point)
                }
            }
            ColumnId::RaBit(b) => mle_eval(&to_field(&self.ra_bits[b]), &claim.point),
            ColumnId::WaBit(b) => mle_eval(&to_field(&self.wa_bits[b]), &claim.point),
            ColumnId::Rv | ColumnId::Wv | ColumnId::Inc => {
                let words = match claim.column {
                    ColumnId::Rv => &self.rv,
                    ColumnId::Wv => &self.wv,
                    _ => &self.inc,
                };
                let bits: Vec<bool> = words.iter().flat_map(|&w| (0..64).map(move |u| (w >> u) & 1 == 1)).collect();
                mle_eval(&to_field(&bits), &claim.point)
            }
        };
        value == claim.value
    }
}

fn to_field(bits: &[bool]) -> Vec<E> {
    bits.iter().map(|&b| E::from_bit(b)).collect()
}

fn bind_low(mut table: Vec<E>, point: &[E]) -> Vec<E> {
    for &r in point {
        table = fold(&table, r);
    }
    table
}

pub(crate) fn reference_prove(
    params: &TwistParams,
    init: &Init,
    cols: &Dense,
    t: &mut BinTranscript,
    mode: Mode,
) -> (TwistProof, Vec<ColumnClaim>) {
    let (kappa, tau, d) = (params.log_k, params.log_t, params.d());
    let (big_k, big_t) = (1usize << kappa, 1usize << tau);
    let wide = params.wide_columns();
    let digit_bit = |column: ColumnId, k: usize, j: usize| {
        let i = wide_digit(column).1;
        cols.digit(column)[((k >> params.digit_offset(i)) & ((1 << params.digits[i]) - 1)) + (j << params.digits[i])]
    };
    // A table over `(k, j)`, address bits low.
    let over = |f: &dyn Fn(usize, usize) -> E| -> Vec<E> { (0..big_k * big_t).map(|x| f(x & (big_k - 1), x >> kappa)).collect() };

    bind_statement(params, init, t);
    let r_prime = t.challenge_exts(tau);
    let rho = t.challenge_exts(kappa);
    let sigma = t.challenge_exts(kappa);
    let eqr = eq_table(&r_prime);

    let words: &[&Vec<u64>] = if params.shared { &[&cols.rv] } else { &[&cols.rv, &cols.wv, &cols.inc] };
    let lanes: Vec<Vec<E>> = words.iter().map(|words| lane_sums(words, &eqr)).collect();
    let word_evals: Vec<E> = lanes.iter().map(|l| word_of_lanes(l)).collect();
    // `A~(x, j)` for every Boolean `j`.
    let digit_at = |column: ColumnId, x: &[E]| bind_low(to_field(cols.digit(column)), x);
    let wide_points = |column: ColumnId| {
        let range = digit_range(params, wide_digit(column).1);
        (digit_at(column, &rho[range.clone()]), digit_at(column, &sigma[range]))
    };
    let orth_lhs: Vec<E> = wide
        .iter()
        .map(|&column| {
            let (a, b) = wide_points(column);
            (0..big_t).fold(E::ZERO, |acc, j| acc + eqr[j] * a[j] * b[j])
        })
        .collect();
    let link_evals: Vec<E> = wide
        .iter()
        .flat_map(|&column| {
            let (write, i) = wide_digit(column);
            let bits = if write { &cols.wa_bits } else { &cols.ra_bits };
            digit_range(params, i).map(|b| mle_eval(&to_field(&bits[b]), &r_prime)).collect::<Vec<_>>()
        })
        .collect();
    t.absorb_ext(b"twist/word-evals", &word_evals);
    t.absorb_ext(b"twist/orth-lhs", &orth_lhs);
    t.absorb_ext(b"twist/link-evals", &link_evals);
    let batching = draw_batching(params, mode, t);
    let mut claim = batching.read * word_evals[0] + wide_claim(&batching, &orth_lhs, &link_evals);
    if !params.shared {
        claim += batching.write * (word_evals[1] + word_evals[2]);
    }
    // The write-address digit columns: the read digits when the cycle has one address.
    let write_digits: Vec<ColumnId> = (0..d).map(|i| params.write_digit(i)).collect();

    // `Val(k, j) = Init(k) + sum over earlier cycles of wa(k, j') inc(j')`, straight from the definition.
    let write_indicator = |k: usize, j: usize| write_digits.iter().all(|&column| digit_bit(column, k, j));
    let mut val = vec![E::ZERO; big_k * big_t];
    for k in 0..big_k {
        let mut cell = init.cell(k);
        for n in 0..big_t {
            let j = if mode.swap_lt { big_t - 1 - n } else { n };
            val[k | (j << kappa)] = E::from_gf64(GF2_64(cell));
            if write_indicator(k, j) {
                cell ^= cols.inc[j];
            }
        }
    }

    // First sum-check over `[eq, Val, ra digits, wa digits, (Z, eq(rho), eq(sigma)) per one-hot column]`.
    let mut tables = vec![over(&|_, j| eqr[j]), val];
    let separate = if params.shared { 0 } else { d };
    for column in (0..d).map(ColumnId::Ra).chain((0..separate).map(ColumnId::Wa)) {
        tables.push(over(&|k, j| E::from_bit(digit_bit(column, k, j))));
    }
    let wide_base = tables.len();
    for &column in &wide {
        let range = digit_range(params, wide_digit(column).1);
        let digit_of = |k: usize| (k >> range.start) & ((1 << range.len()) - 1);
        let (eq_rho, eq_sigma) = (eq_table(&rho[range.clone()]), eq_table(&sigma[range.clone()]));
        tables.push(over(&|k, _| E::from_bit(k & !(((1 << range.len()) - 1) << range.start) == 0)));
        tables.push(over(&|k, _| eq_rho[digit_of(k)]));
        tables.push(over(&|k, _| eq_sigma[digit_of(k)]));
    }
    // The link form `sum_t link[t] k_(off + t)` per one-hot column.
    let link_base = tables.len();
    for (&column, lambdas) in wide.iter().zip(&batching.link) {
        let range = digit_range(params, wide_digit(column).1);
        tables.push(over(&|k, _| {
            range.clone().zip(lambdas).filter(|&(b, _)| (k >> b) & 1 == 1).fold(E::ZERO, |acc, (_, &l)| acc + l)
        }));
    }
    let digit_slot = |column: ColumnId| match column {
        ColumnId::Ra(i) => 2 + i,
        ColumnId::Wa(i) => 2 + d + i,
        _ => unreachable!(),
    };
    let summand = |v: &[E]| {
        let product = |xs: &[E]| xs.iter().fold(E::ONE, |a, &x| a * x);
        let mut rw = batching.read * product(&v[2..2 + d]);
        if separate > 0 {
            rw += batching.write * product(&v[2 + d..2 + 2 * d]);
        }
        let mut s = rw * v[1];
        for (a, (&column, g)) in wide.iter().zip(&batching.wide).enumerate() {
            let (z, q) = (v[wide_base + 3 * a], v[wide_base + 3 * a + 1] * v[wide_base + 3 * a + 2]);
            s += v[digit_slot(column)] * z * (g[0] + g[1] * q + v[link_base + a]);
        }
        v[0] * s
    };
    let mut main_rounds = Vec::new();
    let mut point = Vec::new();
    for m in 0..kappa + tau {
        let deg = if m < kappa { params.address_round_degree() } else { params.cycle_round_degree() };
        let msg = dense_round(&tables, deg, summand);
        let (r, next) = round_step(t, b"twist/main-round", &msg, claim).expect("non-empty round message");
        claim = next;
        main_rounds.push(msg);
        point.push(r);
        bind(&mut tables, r);
    }
    let r_cycle = point.split_off(kappa);
    let r_addr = point;
    let ra_evals: Vec<E> = (0..d).map(|i| tables[2 + i][0]).collect();
    let wa_evals: Vec<E> = (0..separate).map(|i| tables[2 + d + i][0]).collect();
    let val_eval = tables[1][0];
    t.absorb_ext(b"twist/ra-evals", &ra_evals);
    t.absorb_ext(b"twist/wa-evals", &wa_evals);
    t.absorb_ext(b"twist/val-eval", &[val_eval]);
    let init_eval = init.eval(&r_addr);
    let weak_init_eval = mode.free_init.then_some(init_eval);
    if let Some(v) = weak_init_eval {
        t.absorb_ext(b"twist/weak-init", &[v]);
    }

    // Second sum-check over `[LT, inc, wa digits at r_addr, eq, (A(rho), A(sigma)) per one-hot column]`.
    let z = draw_orth_weights(params, mode, t);
    let mut claim2 = val_eval + init_eval;
    for (&zc, &lhs) in z.iter().zip(&orth_lhs) {
        claim2 += zc * lhs;
    }
    let lt = if mode.swap_lt { lt_table_second_boolean(&r_cycle) } else { lt_table_first_boolean(&r_cycle) };
    let mut tables = vec![lt, cols.inc.iter().map(|&x| E::from_gf64(GF2_64(x))).collect()];
    for (i, &column) in write_digits.iter().enumerate() {
        tables.push(digit_at(column, &r_addr[digit_range(params, i)]));
    }
    let orth_base = tables.len();
    tables.push(eqr.clone());
    for &column in &wide {
        let (a, b) = wide_points(column);
        tables.extend([a, b]);
    }
    let summand2 = |v: &[E]| {
        let mut s = v[..orth_base].iter().fold(E::ONE, |a, &x| a * x);
        for (a, &zc) in z.iter().enumerate() {
            s += zc * v[orth_base] * v[orth_base + 1 + 2 * a] * v[orth_base + 2 + 2 * a];
        }
        s
    };
    let mut cycle_rounds = Vec::new();
    let mut r2 = Vec::new();
    for _ in 0..tau {
        let msg = dense_round(&tables, params.second_round_degree(), summand2);
        let (r, next) = round_step(t, b"twist/cycle-round", &msg, claim2).expect("non-empty round message");
        claim2 = next;
        cycle_rounds.push(msg);
        r2.push(r);
        bind(&mut tables, r);
    }
    let inc_eval2 = tables[1][0];
    let wa_evals2: Vec<E> = (0..d).map(|i| tables[2 + i][0]).collect();
    let orth_evals: Vec<[E; 2]> =
        (0..wide.len()).map(|a| [tables[orth_base + 1 + 2 * a][0], tables[orth_base + 2 + 2 * a][0]]).collect();
    t.absorb_ext(b"twist/wa-evals2", &wa_evals2);
    t.absorb_ext(b"twist/inc-eval2", &[inc_eval2]);
    t.absorb_ext(b"twist/orth-evals", &orth_evals.concat());

    let mut lanes = lanes;
    lanes.push(lane_sums(&cols.inc, &eq_table(&r2)));
    let (lane_rounds, lane, lane_evals) = prove_lanes(lanes, t);

    let proof = TwistProof {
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
        weak_init_eval,
    };
    let pts = Points { r_prime, rho, sigma, r_addr, r_cycle, r2, lane };
    let claims = assemble_claims(params, &pts, &proof);
    (proof, claims)
}
