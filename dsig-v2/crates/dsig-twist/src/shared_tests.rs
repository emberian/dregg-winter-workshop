//! Tests of the one-address argument ([`crate::shared`]).
//!
//! A second prover, [`reference_prove`], transcribes the protocol over explicit tables: the word
//! indicator `H(k, e)` of every cell and access and the states `Val(k, j)` of every cell and
//! cycle, each digit as its stored indicators (with `e_0` restored from them). `H` comes from the
//! carry chain at Boolean points, never from an integer address, so the reference can prove about
//! digit columns that are not one-hot, about a consumer whose address bits disagree with the
//! digits and about a port past the end of memory; on honest traces the fast prover, which adds
//! integers, must match it message for message. "Accepted" means the verifier accepts and every
//! claim it returns holds on the columns, the committed ones (standing for the opening) and the
//! external ones (standing for the consumer).

use dsig_binfield::poly::{eq_table, fold, mle_eval};
use dsig_binfield::{BinExt, BinExt192, BinTranscript, ChallengeField, GF2_64};
use dsig_field::rng::SplitMix64;
use dsig_field::sumcheck::{bind, encode_round_evals};

use crate::params::{ColumnClaim, ColumnId};
use crate::protocol::{bind_statement, lane_sums, word_of_lanes};
use crate::shared::{
    Factors, Points, SharedMode, claims, draw_weights, full_vector, link_of, prove_rv_lanes, reduction_degree, reduction_summand,
    verify_shared_mode, word_value,
};
use crate::sumcheck::{dense_round, lt_table_first_boolean};
use crate::tests::random_init;
use crate::*;

type E = BinExt;

fn bit<F: ChallengeField>(b: bool) -> F {
    if b { F::ONE } else { F::ZERO }
}

fn shapes() -> Vec<TwistParams> {
    let mut out: Vec<TwistParams> = crate::tests::shapes().into_iter().map(TwistParams::with_shared_address).collect();
    // Ports: two words over 4-bit digits, four words over a 2-bit low digit (carries every
    // other word), two words over one-bit digits.
    out.push(TwistParams::new(6, 5, 2).unwrap().with_ports(1));
    out.push(TwistParams::with_digits(6, 5, vec![2, 2, 2]).unwrap().with_ports(2));
    out.push(TwistParams::new(4, 5, 4).unwrap().with_ports(1));
    out
}

/// Random ports, about half loads and half stores, over the whole memory.
fn random_ports(params: &TwistParams, seed: u64) -> Vec<PortOp> {
    let mut rng = SplitMix64::new(seed);
    let n = params.port_words();
    let top = (1u64 << params.log_k) - n as u64 + 1;
    (0..1usize << params.log_t)
        .map(|_| {
            let base = (rng.next_u64() % top) as u32;
            let writes = if rng.next_u64() & 1 == 0 { Vec::new() } else { (0..n).map(|_| rng.next_u64()).collect() };
            PortOp { base, writes }
        })
        .collect()
}

fn trace(params: &TwistParams, init: &Init, seed: u64) -> TwistWitness {
    TwistWitness::execute_ports(params, init, &random_ports(params, seed)).unwrap().0
}

/// Every column bit by bit: per digit of the base its stored indicators (`2^w - 1` per cycle,
/// value `v` at `v - 1`) or its bit, and the consumer's base address bits, read words and the
/// increments (word `l` of cycle `j` at `j n + l`).
#[derive(Clone, Debug)]
struct Cols {
    stored: Vec<Vec<bool>>,
    addr_bits: Vec<Vec<bool>>,
    rv: Vec<u64>,
    inc: Vec<u64>,
}

fn stride(params: &TwistParams, i: usize) -> usize {
    params.row_stride(i)
}

impl Cols {
    fn from_witness(params: &TwistParams, w: &TwistWitness) -> Self {
        let mut cols = Self {
            stored: (0..params.d()).map(|i| vec![false; w.ra.len() * stride(params, i)]).collect(),
            addr_bits: (0..params.log_k).map(|b| w.ra.iter().map(|&a| (a >> b) & 1 == 1).collect()).collect(),
            rv: w.rv.clone(),
            inc: w.inc.clone(),
        };
        for (j, &a) in w.ra.iter().enumerate() {
            cols.set_base(params, j, a);
        }
        cols
    }

    /// Store the one-hot digits of `base` at cycle `j`.
    fn set_base(&mut self, params: &TwistParams, j: usize, base: u32) {
        for i in 0..params.d() {
            let n = stride(params, i);
            let v = params.digit_of(i, base);
            let row = &mut self.stored[i][j * n..(j + 1) * n];
            row.iter_mut().for_each(|e| *e = false);
            if params.is_wide(i) && v != 0 {
                row[v - 1] = true;
            } else if !params.is_wide(i) {
                row[0] = v == 1;
            }
        }
    }

    /// Each digit's full vector at cycle `j` (`e_0` restored), as field elements.
    fn full<F: ChallengeField>(&self, params: &TwistParams, j: usize) -> Vec<Vec<F>> {
        (0..params.d())
            .map(|i| {
                let n = stride(params, i);
                full_vector(&self.stored[i][j * n..(j + 1) * n].iter().map(|&b| bit::<F>(b)).collect::<Vec<_>>())
            })
            .collect()
    }

    /// The row table: row `j` is the increments' bits, then each digit's stored columns, then
    /// zeros to `2^row_vars`.
    fn row_table<F: ChallengeField>(&self, params: &TwistParams) -> Vec<F> {
        let (width, n) = (1usize << params.row_vars(), params.port_words());
        let cycles = self.inc.len() / n;
        let mut table = vec![F::ZERO; cycles * width];
        for j in 0..cycles {
            for y in 0..64 * n {
                table[j * width + y] = bit((self.inc[j * n + y / 64] >> (y % 64)) & 1 == 1);
            }
            for i in 0..params.d() {
                let s = stride(params, i);
                for v in 0..s {
                    table[j * width + params.row_offset(i) + v] = bit(self.stored[i][j * s + v]);
                }
            }
        }
        table
    }

    fn claim_holds<F: ChallengeField>(&self, params: &TwistParams, claim: &ColumnClaim<F>) -> bool {
        let table: Vec<F> = match claim.column {
            ColumnId::Row => self.row_table(params),
            ColumnId::Rv => self.rv.iter().flat_map(|&w| (0..64).map(move |u| bit((w >> u) & 1 == 1))).collect(),
            ColumnId::RaBit(b) => self.addr_bits[b].iter().map(|&x| bit(x)).collect(),
            _ => return false,
        };
        mle_eval(&table, &claim.point) == claim.value
    }
}

/// `H(k, e)` for the Boolean cell `k` and access `e = j n + l`: the carry chain of cycle `j`'s
/// digits at the point `k`, offset `l` (weights at the Boolean point `l`).
fn word_indicator<F: ChallengeField>(params: &TwistParams, cols: &Cols, k: usize, e: usize) -> F {
    let (nu, n) = (params.port_vars, params.port_words());
    let point = |x: usize, bits: usize| -> Vec<F> { (0..bits).map(|b| bit((x >> b) & 1 == 1)).collect() };
    let l = point(e & (n - 1), nu);
    word_value(params, &Factors::new(params, &point(k, params.log_k), &l, &l).values(&cols.full(params, e >> nu)))
}

fn bind_low<F: ChallengeField>(mut table: Vec<F>, point: &[F]) -> Vec<F> {
    for &r in point {
        table = fold(&table, r);
    }
    table
}

fn rounds<F: ChallengeField>(t: &mut BinTranscript, label: &[u8], tables: &mut Vec<Vec<F>>, n: usize, deg: usize, f: impl Fn(&[F]) -> F + Sync) -> (Vec<Vec<F>>, Vec<F>) {
    let (mut msgs, mut point) = (Vec::new(), Vec::new());
    for _ in 0..n {
        let msg = dense_round(tables, deg, &f);
        t.absorb_ext(label, &msg);
        let r = t.challenge_field();
        msgs.push(msg);
        point.push(r);
        bind(tables, r);
    }
    (msgs, point)
}

/// The protocol of [`crate::shared`] over explicit tables.
fn reference_prove<F: ChallengeField>(params: &TwistParams, init: &Init, cols: &Cols, t: &mut BinTranscript, mode: SharedMode) -> (SharedProof<F>, Vec<ColumnClaim<F>>) {
    let (kappa, tau, nu, d) = (params.log_k, params.log_t, params.port_vars, params.d());
    let (big_k, big_t, n) = (1usize << kappa, 1usize << tau, params.port_words());
    let accesses = big_t * n;
    bind_statement(params, init, t);
    let r_prime = t.challenge_fields(tau);
    let rho = t.challenge_fields(nu);
    let eqr = eq_table(&r_prime);
    let eq_rho = eq_table(&rho);
    let lanes_rv = lane_sums(&cols.rv, &eq_table(&[&rho[..], &r_prime[..]].concat()));
    let rv_eval = word_of_lanes(&lanes_rv);
    let bit_eval = |bits: &[bool]| mle_eval(&bits.iter().map(|&b| bit::<F>(b)).collect::<Vec<_>>(), &r_prime);
    let link_evals: Vec<F> = params.wide_bits().iter().map(|&b| bit_eval(&cols.addr_bits[b])).collect();
    t.absorb_ext(b"twist1/rv-eval", &[rv_eval]);
    t.absorb_ext(b"twist1/link-evals", &link_evals);

    // `H(k, e)`, `RA(k, j) = sum_l eq(rho, l) H(k, j n + l)` and `Val(k, j)`, cells low.
    let inc_e: Vec<F> = cols.inc.iter().map(|&x| F::from_gf64(GF2_64(x))).collect();
    let h: Vec<F> = (0..big_k * accesses).map(|x| word_indicator(params, cols, x & (big_k - 1), x >> kappa)).collect();
    let mut ra = vec![F::ZERO; big_k * big_t];
    let mut val = vec![F::ZERO; big_k * big_t];
    for k in 0..big_k {
        let mut cell = F::from_gf64(GF2_64(init.cell(k)));
        for j in 0..big_t {
            val[k | (j << kappa)] = cell;
            for l in 0..n {
                let e = j * n + l;
                ra[k | (j << kappa)] += eq_rho[l] * h[k | (e << kappa)];
                cell += h[k | (e << kappa)] * inc_e[e];
            }
        }
    }
    let eq_over: Vec<F> = (0..big_k * big_t).map(|x| eqr[x >> kappa]).collect();
    let mut tables = vec![eq_over, ra, val];
    let (mut read_rounds, r_addr) = rounds(t, b"twist1/read-round", &mut tables, kappa, 2, |v| v[0] * v[1] * v[2]);
    let (cycle_rounds, r_cyc) = rounds(t, b"twist1/read-round", &mut tables, tau, 3, |v| v[0] * v[1] * v[2]);
    read_rounds.extend(cycle_rounds);
    let read_evals = [tables[1][0], tables[2][0]];
    t.absorb_ext(b"twist1/read-evals", &read_evals);

    let lt = lt_table_first_boolean(&r_cyc);
    let mut tables = vec![(0..accesses).map(|e| lt[e >> nu]).collect(), bind_low(h, &r_addr), inc_e.clone()];
    let (value_rounds, mut point5) = rounds(t, b"twist1/value-round", &mut tables, nu + tau, 3, |v| v[0] * v[1] * v[2]);
    let value_evals = [tables[1][0], tables[2][0]];
    t.absorb_ext(b"twist1/value-evals", &value_evals);
    let r5 = point5.split_off(nu);
    let rho5 = point5;

    // The reduction's tables from each cycle's full vectors.
    let wts = draw_weights(params, mode, t);
    let factors = Factors::new(params, &r_addr, &rho, &rho5);
    let eq_l5 = eq_table(&rho5);
    let per_cycle: Vec<Vec<Vec<F>>> = (0..big_t).map(|j| factors.values(&cols.full(params, j))).collect();
    let mut tables = vec![
        eq_table(&r_cyc),
        eq_table(&r5),
        eqr,
        (0..big_t).map(|j| (0..n).fold(F::ZERO, |a, l| a + eq_l5[l] * inc_e[j * n + l])).collect(),
        (0..big_t).map(|j| link_of(params, &cols.full(params, j), &wts.lambda)).collect(),
    ];
    let mut layout = Vec::new();
    for i in 0..d {
        layout.push(tables.len());
        for f in 0..per_cycle[0][i].len() {
            tables.push((0..big_t).map(|j| per_cycle[j][i][f]).collect());
        }
    }
    let counts: Vec<usize> = per_cycle[0].iter().map(Vec::len).collect();
    let summand = |v: &[F]| {
        let f: Vec<&[F]> = layout.iter().zip(&counts).map(|(&at, &c)| &v[at..at + c]).collect();
        reduction_summand(params, &wts, [v[0], v[1], v[2]], v[3], v[4], &f)
    };
    let (reduce_rounds, r6) = rounds(t, b"twist1/reduce-round", &mut tables, tau, reduction_degree(params), summand);

    // The row at `r_6`, entry by entry from the row table.
    let row_table = cols.row_table::<F>(params);
    let width = 1usize << params.row_vars();
    let eq6 = eq_table(&r6);
    let row: Vec<F> = (0..params.row_used()).map(|y| (0..big_t).fold(F::ZERO, |a, j| a + eq6[j] * row_table[j * width + y])).collect();
    t.absorb_ext(b"twist1/row", &row);
    let row_point = t.challenge_fields(params.row_vars());
    let (lane_rounds, lane, lane_eval) = prove_rv_lanes(lanes_rv, t);
    let pts = Points { r_prime, rho, r6, row_point, lane };
    let claims = claims(params, &pts, &row, &link_evals, lane_eval);
    let proof = SharedProof { rv_eval, link_evals, read_rounds, read_evals, value_rounds, value_evals, reduce_rounds, row, lane_rounds, lane_eval };
    (proof, claims)
}

fn accepted<F: ChallengeField>(params: &TwistParams, init: &Init, cols: &Cols, mode: SharedMode) -> bool {
    let (proof, _) = reference_prove::<F>(params, init, cols, &mut BinTranscript::new(b"test"), mode);
    match verify_shared_mode(params, init, &proof, &mut BinTranscript::new(b"test"), mode) {
        Ok(claims) => claims.iter().all(|c| cols.claim_holds(params, c)),
        Err(_) => false,
    }
}

const MIRROR: SharedMode = SharedMode { drop_mirror: true, ..SharedMode::SOUND };
const LINK: SharedMode = SharedMode { drop_link: true, ..SharedMode::SOUND };
const OVERFLOW: SharedMode = SharedMode { drop_overflow: true, ..SharedMode::SOUND };
const MODES: [SharedMode; 4] = [SharedMode::SOUND, MIRROR, LINK, OVERFLOW];

/// Rejected in every mode except those in `excused`, accepted in those.
fn rejected_except<F: ChallengeField>(params: &TwistParams, init: &Init, cols: &Cols, excused: &[SharedMode]) {
    for mode in MODES {
        assert_eq!(accepted::<F>(params, init, cols, mode), excused.contains(&mode), "{params:?} {mode:?}");
    }
}

#[test]
fn shared_params_store_the_digits_and_the_increments() {
    let one = TwistParams::new(20, 18, 5).unwrap().with_shared_address();
    assert_eq!(one.bits_per_cycle(), 5 * 15 + 64);
    assert_eq!((one.columns(), one.row_vars()), (vec![ColumnId::Row], 8));
    assert_eq!(one.external_columns().len(), 1 + 20);
    let seven = TwistParams::new(20, 18, 7).unwrap().with_shared_address();
    assert_eq!((seven.bits_per_cycle(), seven.row_vars()), (6 * 7 + 3 + 64, 7));
    let ports = TwistParams::new(20, 18, 5).unwrap().with_ports(2);
    assert_eq!((ports.bits_per_cycle(), ports.row_vars(), ports.column_vars(ColumnId::Rv)), (5 * 15 + 4 * 64, 9, 6 + 2 + 18));
    assert!(TwistParams::new(20, 18, 5).unwrap().with_ports(5).check().is_err(), "a port fits the low digit");
    assert_ne!(ports.descriptor(), one.descriptor());
    let small = TwistParams::new(3, 2, 3).unwrap().with_shared_address();
    let cycles = [Cycle { ra: 1, wa: 2, wv: 5 }; 4];
    assert_eq!(TwistWitness::execute(&small, &Init::Zero, &cycles).err(), Some(TwistError::Address));
    let w = trace(&small, &Init::Zero, 1);
    assert!(matches!(prove(&small, &Init::Zero, &w, &mut BinTranscript::new(b"t")), Err(TwistError::Params(_))));
    let two = TwistParams::new(3, 2, 3).unwrap();
    assert!(matches!(prove_shared::<E>(&two, &Init::Zero, &w, &mut BinTranscript::new(b"t")), Err(TwistError::Params(_))));
    // A port past the end of memory has no witness.
    let p = TwistParams::new(4, 2, 2).unwrap().with_ports(1);
    let past = vec![PortOp { base: 15, writes: Vec::new() }; 4];
    assert_eq!(TwistWitness::execute_ports(&p, &Init::Zero, &past).err(), Some(TwistError::Address));
}

/// Both challenge fields: `GF(2^320)` and the `GF(2^192)` of Everyday80.
#[test]
fn shared_traces_verify_and_their_claims_hold() {
    traces_verify::<BinExt>();
    traces_verify::<BinExt192>();
}

fn traces_verify<F: ChallengeField>() {
    for (n, params) in shapes().into_iter().enumerate() {
        for init in [Init::Zero, random_init(&params, 7 + n as u64)] {
            let w = trace(&params, &init, 100 + n as u64);
            let (proof, claims) = prove_shared::<F>(&params, &init, &w, &mut BinTranscript::new(b"test")).unwrap();
            let verified = verify_shared(&params, &init, &proof, &mut BinTranscript::new(b"test")).unwrap();
            assert_eq!(claims, verified);
            assert_eq!(claims.len(), 1 + 1 + params.wide_bits().len());
            assert_eq!(claims.iter().filter(|c| params.is_committed(c.column)).count(), 1, "one claim on the row table");
            let cols = Cols::from_witness(&params, &w);
            for claim in &claims {
                assert_eq!(claim.point.len(), params.column_vars(claim.column));
                assert!(claim_holds(&params, &w, claim), "{:?} on {params:?}", claim.column);
                assert!(cols.claim_holds(&params, claim), "{:?} on {params:?}", claim.column);
            }
        }
    }
}

#[test]
fn shared_fast_prover_matches_the_reference_prover() {
    fast_matches_reference::<BinExt>();
    fast_matches_reference::<BinExt192>();
}

fn fast_matches_reference<F: ChallengeField>() {
    for (n, params) in shapes().into_iter().enumerate() {
        let init = random_init(&params, 40 + n as u64);
        let w = trace(&params, &init, 50 + n as u64);
        let (fast, fast_claims) = prove_shared::<F>(&params, &init, &w, &mut BinTranscript::new(b"test")).unwrap();
        let (slow, slow_claims) = reference_prove::<F>(&params, &init, &Cols::from_witness(&params, &w), &mut BinTranscript::new(b"test"), SharedMode::SOUND);
        assert_eq!(fast, slow, "{params:?}");
        assert_eq!(fast_claims, slow_claims);
    }
}

fn regression_params() -> Vec<TwistParams> {
    [TwistParams::new(4, 4, 2).unwrap(), TwistParams::with_digits(4, 4, vec![1, 3]).unwrap(), TwistParams::new(4, 4, 4).unwrap()]
        .into_iter()
        .map(TwistParams::with_shared_address)
        .chain([TwistParams::new(4, 4, 2).unwrap().with_ports(1)])
        .collect()
}

/// A port stores, two other ports run, then a port loads the stored words, its first word
/// returning what the cell held before the store. The read words are the consumer's column;
/// nothing excuses it.
#[test]
fn shared_regression_stale_read() {
    stale_read::<BinExt>();
    stale_read::<BinExt192>();
}

fn stale_read<F: ChallengeField>() {
    for params in regression_params() {
        let n = params.port_words();
        let init = random_init(&params, 1);
        let mut ports = random_ports(&params, 2);
        ports[3] = PortOp { base: 9, writes: vec![0xfeed; n] };
        ports[4] = PortOp { base: 2, writes: Vec::new() };
        ports[5] = PortOp { base: 0, writes: vec![0xbeef; n] };
        ports[6] = PortOp { base: 9, writes: Vec::new() };
        let w = TwistWitness::execute_ports(&params, &init, &ports).unwrap().0;
        assert_eq!(w.rv[6 * n], 0xfeed);
        let mut cols = Cols::from_witness(&params, &w);
        cols.rv[6 * n] = w.rv[3 * n];
        rejected_except::<F>(&params, &init, &cols, &[]);
        // The fast prover's code on the stale trace: the verifier itself refuses.
        let mut stale = w.clone();
        stale.rv[6 * n] = w.rv[3 * n];
        let (proof, _) = prove_shared::<F>(&params, &init, &stale, &mut BinTranscript::new(b"test")).unwrap();
        assert!(verify_shared(&params, &init, &proof, &mut BinTranscript::new(b"test")).is_err());
    }
}

/// The increments in reverse order: each store lands, at the wrong time.
#[test]
fn shared_regression_reordered_increments() {
    for params in regression_params() {
        let init = random_init(&params, 8);
        let w = trace(&params, &init, 9);
        let mut cols = Cols::from_witness(&params, &w);
        cols.inc.reverse();
        rejected_except::<E>(&params, &init, &cols, &[]);
    }
}

/// A load whose base digit's full vector has three ones, at `own ^ 1`, `own ^ 2`, `own ^ 3`,
/// reading the XOR of those three cells. (With `e_0 = 1 + sum of the stored indicators`, three
/// stored ones give `e_0 = 0`, and two stored ones with value 0 among the three give `e_0 = 1`.)
/// The load moves no value (`inc = 0`), the XOR of the three values' bits is the address, so the
/// link holds; only the mirror test stops it.
#[test]
fn shared_regression_address_digit_of_weight_three() {
    for params in regression_params().into_iter().filter(|p| p.port_vars == 0 && (0..p.d()).any(|i| p.digits[i] >= 2)) {
        let init = random_init(&params, 10);
        let mut ports = random_ports(&params, 11);
        let j = 6usize;
        ports[j] = PortOp { base: 0b1010, writes: Vec::new() };
        let w = TwistWitness::execute_ports(&params, &init, &ports).unwrap().0;
        assert_eq!(w.inc[j], 0);
        let mut cols = Cols::from_witness(&params, &w);
        let i = (0..params.d()).find(|&i| params.digits[i] >= 2).unwrap();
        let (c, off, n) = (params.digits[i], params.digit_offset(i), stride(&params, i));
        let own = params.digit_of(i, w.ra[j]);
        let mut mem: Vec<u64> = (0..16).map(|k| init.cell(k)).collect();
        for m in 0..j {
            mem[w.ra[m] as usize] ^= w.inc[m];
        }
        let cell = |digit: usize| (w.ra[j] as usize & !(((1 << c) - 1) << off)) | (digit << off);
        let row = &mut cols.stored[i][j * n..(j + 1) * n];
        row.iter_mut().for_each(|e| *e = false);
        cols.rv[j] = 0;
        for digit in [own ^ 1, own ^ 2, own ^ 3] {
            if digit != 0 {
                row[digit - 1] = true;
            }
            cols.rv[j] ^= mem[cell(digit)];
        }
        let full = cols.full::<E>(&params, j);
        assert_eq!(full[i].iter().filter(|&&e| e == E::ONE).count(), 3);
        rejected_except::<E>(&params, &init, &cols, &[MIRROR]);
    }
}

/// The consumer's binary base address disagrees with the one-hot digits at one cycle: only the
/// link ties them.
#[test]
fn shared_regression_digits_disagree_with_the_binary_address() {
    for params in regression_params().into_iter().filter(|p| !p.wide_bits().is_empty()) {
        let init = random_init(&params, 14);
        let w = trace(&params, &init, 15);
        let mut cols = Cols::from_witness(&params, &w);
        let b = params.wide_bits()[1];
        cols.addr_bits[b][9] = !cols.addr_bits[b][9];
        rejected_except::<E>(&params, &init, &cols, &[LINK]);
    }
}

/// A two-word port based at the last cell: its second word is past the end of memory, so its
/// carry chain drops it; the port loads zero there and its store there is lost. Only the overflow
/// check stops it.
#[test]
fn shared_regression_port_past_the_end_of_memory() {
    for params in [TwistParams::new(4, 4, 2).unwrap().with_ports(1), TwistParams::new(4, 4, 4).unwrap().with_ports(1)] {
        let init = random_init(&params, 16);
        let mut ports = random_ports(&params, 17);
        let j = 7usize;
        ports[j] = PortOp { base: 14, writes: Vec::new() };
        let w = TwistWitness::execute_ports(&params, &init, &ports).unwrap().0;
        let mut cols = Cols::from_witness(&params, &w);
        // Cycle `j` loads cell 15 (its old second word) as its first word and "cell 16" as zero,
        // and stores a lost increment there.
        cols.set_base(&params, j, 15);
        for b in 0..params.log_k {
            cols.addr_bits[b][j] = (15 >> b) & 1 == 1;
        }
        cols.rv[2 * j] = w.rv[2 * j + 1];
        cols.rv[2 * j + 1] = 0;
        cols.inc[2 * j + 1] = 0x5eed;
        rejected_except::<E>(&params, &init, &cols, &[OVERFLOW]);
    }
}

#[test]
fn shared_proof_elements_are_bound_and_round_trip() {
    elements_bound::<BinExt>(TwistParams::with_digits(5, 4, vec![2, 1, 2]).unwrap().with_shared_address());
    elements_bound::<BinExt192>(TwistParams::with_digits(5, 4, vec![2, 1, 2]).unwrap().with_shared_address());
    elements_bound::<BinExt192>(TwistParams::with_digits(5, 4, vec![2, 1, 2]).unwrap().with_ports(1));
}

fn elements_bound<F: ChallengeField>(params: TwistParams) {
    let init = random_init(&params, 12);
    let w = trace(&params, &init, 13);
    let (proof, _) = prove_shared::<F>(&params, &init, &w, &mut BinTranscript::new(b"test")).unwrap();
    let (bytes, n) = (proof.to_bytes(), F::BYTES);
    assert_eq!(SharedProof::<F>::from_bytes(&params, &bytes).unwrap(), proof);
    assert!(SharedProof::<F>::from_bytes(&params, &bytes[..bytes.len() - n]).is_none());
    assert!(SharedProof::<F>::from_bytes(&params, &[&bytes[..], &vec![0u8; n]].concat()).is_none());
    for element in 0..bytes.len() / n {
        let mut bad = bytes.clone();
        bad[n * element + (element % n)] ^= 1 << (element % 8);
        let tampered = SharedProof::<F>::from_bytes(&params, &bad).unwrap();
        let ok = match verify_shared(&params, &init, &tampered, &mut BinTranscript::new(b"test")) {
            Ok(claims) => claims.iter().all(|c| claim_holds(&params, &w, c)),
            Err(_) => false,
        };
        assert!(!ok, "element {element} of the proof is not bound");
    }
}

/// The message encoding of an address round: three values of a quadratic, as the engine sends.
#[test]
fn shared_round_messages_have_the_stated_degrees() {
    let params = TwistParams::new(6, 5, 2).unwrap().with_shared_address();
    let w = trace(&params, &Init::Zero, 3);
    let (proof, _) = prove_shared::<E>(&params, &Init::Zero, &w, &mut BinTranscript::new(b"test")).unwrap();
    assert!(proof.read_rounds[..6].iter().all(|m| m.len() == encode_round_evals(&[E::ZERO; 3]).len()));
    assert!(proof.reduce_rounds.iter().all(|m| m.len() == reduction_degree(&params)));
}

mod committed {
    use dsig_binfield::pcs::BinTarget;

    use super::*;
    use crate::layout::{CommittedError, Layout, commit, prove_committed, verify_committed};

    /// Only the digits and the increments are committed; the read words and the address bits
    /// come back as external claims, which hold on the trace. A stale load has the same
    /// commitment as the honest trace (no read word is committed), and the verifier refuses the
    /// honest prover code's proof of it.
    #[test]
    fn shared_committed_trace_round_trips_and_hands_back_external_claims() {
        for params in [TwistParams::with_digits(6, 6, vec![1, 3, 2]).unwrap().with_shared_address(), TwistParams::new(6, 6, 2).unwrap().with_ports(1)] {
            let init = random_init(&params, 22);
            let w = trace(&params, &init, 23);
            assert_eq!(Layout::new(&params).slots.iter().map(|s| s.0).collect::<Vec<_>>(), params.columns());
            let (target, dest) = (BinTarget::Everyday80, dsig_binfield::Destination::Offchain);
            let committed = commit(&params, &w, target, dest).unwrap();
            let (proof, external) = prove_committed(&params, &init, &w, &committed).unwrap();
            let mut kinds: Vec<ColumnId> = external.iter().map(|c| c.column).collect();
            kinds.sort();
            let mut expected = params.external_columns();
            expected.sort();
            assert_eq!(kinds, expected);
            assert!(external.iter().all(|c| claim_holds(&params, &w, c)));
            assert_eq!(verify_committed(&params, &init, committed.commitment(), &proof, target, dest).unwrap(), external);

            let n = params.port_words();
            let j = (40..64).find(|&j| w.inc[j * n] == 0).expect("a load");
            let mut stale = w.clone();
            stale.rv[j * n] ^= 0x10;
            assert_eq!(commit(&params, &stale, target, dest).unwrap().commitment(), committed.commitment());
            let (stale_proof, _) = prove_committed(&params, &init, &stale, &committed).unwrap();
            assert!(matches!(verify_committed(&params, &init, committed.commitment(), &stale_proof, target, dest), Err(CommittedError::Twist(_))));
        }
    }
}
