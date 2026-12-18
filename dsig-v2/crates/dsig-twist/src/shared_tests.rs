//! Tests of the one-address argument ([`crate::shared`]).
//!
//! A second prover, [`reference_prove`], transcribes the protocol over explicit tables: the
//! address product `Ra(k, j)` and the states `Val(k, j)` over every cell and cycle, each digit as
//! its stored indicators (with `e_0` restored from them). It never reads an address as an
//! integer, so it can prove about digit columns that are not one-hot and about a consumer whose
//! address bits disagree with the digits; the fast prover must match it message for message on
//! honest traces. "Accepted" means the verifier accepts and every claim it returns holds on the
//! columns, the committed ones (standing for the opening) and the external ones (standing for
//! the consumer).

use dsig_binfield::poly::{eq_table, fold, mle_eval};
use dsig_binfield::{BinExt, BinExt192, BinTranscript, ChallengeField, GF2_64};

type E = BinExt;

fn bit<F: ChallengeField>(b: bool) -> F {
    if b { F::ONE } else { F::ZERO }
}
use dsig_field::rng::SplitMix64;
use dsig_field::sumcheck::{bind, encode_round_evals};

use crate::params::{ColumnClaim, ColumnId};
use crate::protocol::{bind_statement, digit_range, lane_sums, word_of_lanes};
use crate::shared::{Points, SharedMode, claims, draw_weights, prove_rv_lanes, reduction_degree, verify_shared_mode};
use crate::sumcheck::{dense_round, lt_table_first_boolean};
use crate::tests::random_init;
use crate::*;

fn shapes() -> Vec<TwistParams> {
    crate::tests::shapes().into_iter().map(TwistParams::with_shared_address).collect()
}

/// Random loads and stores, about half of each, over the whole memory.
fn random_ops(params: &TwistParams, seed: u64) -> Vec<Op> {
    let mut rng = SplitMix64::new(seed);
    let mask = (1u64 << params.log_k) - 1;
    (0..1usize << params.log_t)
        .map(|_| {
            let (a, v) = ((rng.next_u64() & mask) as u32, rng.next_u64());
            if v & 1 == 0 { Op::Read(a) } else { Op::Write(a, v) }
        })
        .collect()
}

fn trace(params: &TwistParams, init: &Init, seed: u64) -> TwistWitness {
    TwistWitness::execute_ops(params, init, &random_ops(params, seed)).unwrap().0
}

/// Every column bit by bit: per digit its stored indicators (`2^w - 1` per cycle, value `v` at
/// `v - 1`) or its bit, and the consumer's address bits, read values and the increments.
#[derive(Clone, Debug)]
struct Cols {
    stored: Vec<Vec<bool>>,
    addr_bits: Vec<Vec<bool>>,
    rv: Vec<u64>,
    inc: Vec<u64>,
}

impl Cols {
    fn from_witness(params: &TwistParams, w: &TwistWitness) -> Self {
        let stored = (0..params.d())
            .map(|i| {
                let n = stride(params, i);
                let mut bits = vec![false; w.ra.len() * n];
                for (j, &a) in w.ra.iter().enumerate() {
                    let v = params.digit_of(i, a);
                    if params.is_wide(i) && v != 0 {
                        bits[v - 1 + j * n] = true;
                    } else if !params.is_wide(i) {
                        bits[j] = v == 1;
                    }
                }
                bits
            })
            .collect();
        let addr_bits = (0..params.log_k).map(|b| w.ra.iter().map(|&a| (a >> b) & 1 == 1).collect()).collect();
        Self { stored, addr_bits, rv: w.rv.clone(), inc: w.inc.clone() }
    }

    /// Entry `v` of digit `i`'s full vector at cycle `j` (`e_0` restored).
    fn full(&self, params: &TwistParams, i: usize, v: usize, j: usize) -> bool {
        let n = stride(params, i);
        let row = &self.stored[i][j * n..(j + 1) * n];
        if !params.is_wide(i) {
            return (v == 1) == row[0];
        }
        if v == 0 { !row.iter().fold(false, |a, &e| a ^ e) } else { row[v - 1] }
    }

    /// `A_i~(x, j)` for every cycle.
    fn digit_table<F: ChallengeField>(&self, params: &TwistParams, i: usize, x: &[F]) -> Vec<F> {
        let eq = eq_table(x);
        (0..self.rv.len()).map(|j| (0..eq.len()).filter(|&v| self.full(params, i, v, j)).fold(F::ZERO, |a, v| a + eq[v])).collect()
    }

    /// The row table: row `j` is the increment's bits, then each digit's stored columns, then
    /// zeros to `2^row_vars`.
    fn row_table<F: ChallengeField>(&self, params: &TwistParams) -> Vec<F> {
        let width = 1usize << params.row_vars();
        let mut table = vec![F::ZERO; self.rv.len() * width];
        for (j, &inc) in self.inc.iter().enumerate() {
            for u in 0..64 {
                table[j * width + u] = bit::<F>((inc >> u) & 1 == 1);
            }
            for i in 0..params.d() {
                let n = stride(params, i);
                for v in 0..n {
                    table[j * width + params.row_offset(i) + v] = bit::<F>(self.stored[i][j * n + v]);
                }
            }
        }
        table
    }

    fn claim_holds<F: ChallengeField>(&self, params: &TwistParams, claim: &ColumnClaim<F>) -> bool {
        let words = |words: &[u64]| -> Vec<F> { words.iter().flat_map(|&w| (0..64).map(move |u| bit::<F>((w >> u) & 1 == 1))).collect() };
        let table = match claim.column {
            ColumnId::Row => self.row_table(params),
            ColumnId::Rv => words(&self.rv),
            ColumnId::RaBit(b) => self.addr_bits[b].iter().map(|&x| bit::<F>(x)).collect(),
            _ => return false,
        };
        mle_eval(&table, &claim.point) == claim.value
    }
}

fn stride(params: &TwistParams, i: usize) -> usize {
    if params.is_wide(i) { (1 << params.digits[i]) - 1 } else { 1 }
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

/// The protocol of [`crate::shared`] over explicit `K x T` tables.
fn reference_prove<F: ChallengeField>(params: &TwistParams, init: &Init, cols: &Cols, t: &mut BinTranscript, mode: SharedMode) -> (SharedProof<F>, Vec<ColumnClaim<F>>) {
    let (kappa, tau, d) = (params.log_k, params.log_t, params.d());
    let (big_k, big_t) = (1usize << kappa, 1usize << tau);
    bind_statement(params, init, t);
    let r_prime = t.challenge_fields(tau);
    let eqr = eq_table(&r_prime);
    let lanes_rv = lane_sums(&cols.rv, &eqr);
    let rv_eval = word_of_lanes(&lanes_rv);
    let bit_eval = |bits: &[bool]| mle_eval(&bits.iter().map(|&b| bit::<F>(b)).collect::<Vec<_>>(), &r_prime);
    let link_evals: Vec<F> = params.wide_bits().iter().map(|&b| bit_eval(&cols.addr_bits[b])).collect();
    t.absorb_ext(b"twist1/rv-eval", &[rv_eval]);
    t.absorb_ext(b"twist1/link-evals", &link_evals);

    // `Ra(k, j)` and `Val(k, j)` from the definitions, address bits low.
    let inc_e: Vec<F> = cols.inc.iter().map(|&x| F::from_gf64(GF2_64(x))).collect();
    let ra: Vec<F> = (0..big_k * big_t)
        .map(|x| {
            let (k, j) = (x & (big_k - 1), x >> kappa);
            bit::<F>((0..d).all(|i| cols.full(params, i, (k >> params.digit_offset(i)) & ((1 << params.digits[i]) - 1), j)))
        })
        .collect();
    let mut val = vec![F::ZERO; big_k * big_t];
    for k in 0..big_k {
        let mut cell = F::from_gf64(GF2_64(init.cell(k)));
        for j in 0..big_t {
            val[k | (j << kappa)] = cell;
            cell += ra[k | (j << kappa)] * inc_e[j];
        }
    }
    let eq_over: Vec<F> = (0..big_k * big_t).map(|x| eqr[x >> kappa]).collect();
    let mut tables = vec![eq_over, ra.clone(), val];
    let (mut read_rounds, r_addr) = rounds(t, b"twist1/read-round", &mut tables, kappa, 2, |v| v[0] * v[1] * v[2]);
    let (cycle_rounds, r_cyc) = rounds(t, b"twist1/read-round", &mut tables, tau, 3, |v| v[0] * v[1] * v[2]);
    read_rounds.extend(cycle_rounds);
    let read_evals = [tables[1][0], tables[2][0]];
    t.absorb_ext(b"twist1/read-evals", &read_evals);

    let ra_at = bind_low(ra, &r_addr);
    let mut tables = vec![lt_table_first_boolean(&r_cyc), ra_at, inc_e.clone()];
    let (value_rounds, r5) = rounds(t, b"twist1/value-round", &mut tables, tau, 3, |v| v[0] * v[1] * v[2]);
    let value_evals = [tables[1][0], tables[2][0]];
    t.absorb_ext(b"twist1/value-evals", &value_evals);

    let wts = draw_weights(params, mode, t);
    let wide: Vec<usize> = (0..d).filter(|&i| params.is_wide(i)).collect();
    let mut link_table = vec![F::ZERO; big_t];
    let mut lambdas = wts.lambda.iter();
    for &i in &wide {
        for b in 0..params.digits[i] {
            let l = *lambdas.next().unwrap();
            for (j, x) in link_table.iter_mut().enumerate() {
                for v in (0..1usize << params.digits[i]).filter(|v| (v >> b) & 1 == 1) {
                    if cols.full(params, i, v, j) {
                        *x += l;
                    }
                }
            }
        }
    }
    let mut tables = vec![eq_table(&r_cyc), eq_table(&r5), eqr, inc_e, link_table];
    tables.extend((0..d).map(|i| cols.digit_table(params, i, &r_addr[digit_range(params, i)])));
    for &i in &wide {
        let flipped: Vec<F> = r_addr[digit_range(params, i)].iter().map(|&x| F::ONE + x).collect();
        tables.push(cols.digit_table(params, i, &flipped));
    }
    let (a_base, m_base) = (5, 5 + d);
    let summand = |v: &[F]| {
        let prod = v[a_base..a_base + d].iter().fold(F::ONE, |a, &x| a * x);
        let mut mirror = F::ZERO;
        for (n, &i) in wide.iter().enumerate() {
            mirror += wts.mu[n] * v[a_base + i] * v[m_base + n];
        }
        v[0] * (prod + mirror) + v[1] * (wts.ra5 * prod + wts.inc * v[3]) + wts.link * v[2] * v[4]
    };
    let (reduce_rounds, r6) = rounds(t, b"twist1/reduce-round", &mut tables, tau, reduction_degree(params), summand);

    // The row at `r_6`, entry by entry from the row table.
    let row_table = cols.row_table(params);
    let width = 1usize << params.row_vars();
    let eq6 = eq_table(&r6);
    let row: Vec<F> = (0..params.row_used()).map(|y| (0..big_t).fold(F::ZERO, |a, j| a + eq6[j] * row_table[j * width + y])).collect();
    t.absorb_ext(b"twist1/row", &row);
    let rho = t.challenge_fields(params.row_vars());
    let (lane_rounds, lane, lane_eval) = prove_rv_lanes(lanes_rv, t);
    let pts = Points { r_prime, r6, rho, lane };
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

const MODES: [SharedMode; 3] = [
    SharedMode::SOUND,
    SharedMode { drop_mirror: true, drop_link: false },
    SharedMode { drop_mirror: false, drop_link: true },
];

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
    let small = TwistParams::new(3, 2, 3).unwrap().with_shared_address();
    let cycles = [Cycle { ra: 1, wa: 2, wv: 5 }; 4];
    assert_eq!(TwistWitness::execute(&small, &Init::Zero, &cycles).err(), Some(TwistError::Address));
    let w = trace(&small, &Init::Zero, 1);
    assert!(matches!(prove(&small, &Init::Zero, &w, &mut BinTranscript::new(b"t")), Err(TwistError::Params(_))));
    let two = TwistParams::new(3, 2, 3).unwrap();
    assert!(matches!(prove_shared::<E>(&two, &Init::Zero, &w, &mut BinTranscript::new(b"t")), Err(TwistError::Params(_))));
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
            let committed = claims.iter().filter(|c| params.is_committed(c.column)).count();
            assert_eq!(committed, 1, "one claim on the committed row table");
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
        .collect()
}

/// A store, two other accesses, then a load of the stored cell that returns what the cell held
/// before the store. The read value is the consumer's column; nothing excuses it.
#[test]
fn shared_regression_stale_read() {
    stale_read::<BinExt>();
    stale_read::<BinExt192>();
}

fn stale_read<F: ChallengeField>() {
    for params in regression_params() {
        let init = random_init(&params, 1);
        let mut ops = random_ops(&params, 2);
        ops[3] = Op::Write(9, 0xfeed);
        ops[4] = Op::Read(2);
        ops[5] = Op::Write(3, 0xbeef);
        ops[6] = Op::Read(9);
        let w = TwistWitness::execute_ops(&params, &init, &ops).unwrap().0;
        assert_eq!(w.rv[6], 0xfeed);
        let mut cols = Cols::from_witness(&params, &w);
        cols.rv[6] = w.rv[3];
        rejected_except::<F>(&params, &init, &cols, &[]);
        // The fast prover's code on the stale trace: the verifier itself refuses.
        let mut stale = w.clone();
        stale.rv[6] = w.rv[3];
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

/// A load whose address digit's full vector has three ones, at `own ^ 1`, `own ^ 2`,
/// `own ^ 3`, reading the XOR of those three cells. (With `e_0 = 1 + sum of the stored
/// indicators`, three stored ones give `e_0 = 0`, and two stored ones with value 0 among the
/// three give `e_0 = 1`.) The load moves no value (`inc = 0`), the XOR of the three values'
/// bits is the address, so the link holds; only the mirror test stops it.
#[test]
fn shared_regression_address_digit_of_weight_three() {
    for params in regression_params().into_iter().filter(|p| (0..p.d()).any(|i| p.digits[i] >= 2)) {
        let init = random_init(&params, 10);
        let mut ops = random_ops(&params, 11);
        let j = 6usize;
        ops[j] = Op::Read(0b1010);
        let w = TwistWitness::execute_ops(&params, &init, &ops).unwrap().0;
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
        assert_eq!((0..1usize << c).filter(|&v| cols.full(&params, i, v, j)).count(), 3);
        rejected_except::<E>(&params, &init, &cols, &[SharedMode { drop_mirror: true, drop_link: false }]);
    }
}

/// The consumer's binary address disagrees with the one-hot digits at one cycle: only the link
/// ties them.
#[test]
fn shared_regression_digits_disagree_with_the_binary_address() {
    for params in regression_params().into_iter().filter(|p| !p.wide_bits().is_empty()) {
        let init = random_init(&params, 14);
        let w = trace(&params, &init, 15);
        let mut cols = Cols::from_witness(&params, &w);
        let b = params.wide_bits()[1];
        cols.addr_bits[b][9] = !cols.addr_bits[b][9];
        rejected_except::<E>(&params, &init, &cols, &[SharedMode { drop_mirror: false, drop_link: true }]);
    }
}

#[test]
fn shared_proof_elements_are_bound_and_round_trip() {
    elements_bound::<BinExt>();
    elements_bound::<BinExt192>();
}

fn elements_bound<F: ChallengeField>() {
    let params = TwistParams::with_digits(5, 4, vec![2, 1, 2]).unwrap().with_shared_address();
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

    /// Only the digits and the increments are committed; the read values and the address bits
    /// come back as external claims, which hold on the trace. A stale load has the same
    /// commitment as the honest trace (no read value is committed), and the verifier refuses the
    /// honest prover code's proof of it.
    #[test]
    fn shared_committed_trace_round_trips_and_hands_back_external_claims() {
        let params = TwistParams::with_digits(6, 6, vec![1, 3, 2]).unwrap().with_shared_address();
        let init = random_init(&params, 22);
        let w = trace(&params, &init, 23);
        let mut placed: Vec<ColumnId> = Layout::new(&params).slots.iter().map(|s| s.0).collect();
        placed.sort();
        let mut columns = params.columns();
        columns.sort();
        assert_eq!(placed, columns);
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

        let j = (40..64).find(|&j| w.inc[j] == 0).expect("a load");
        let mut stale = w.clone();
        stale.rv[j] ^= 0x10;
        assert_eq!(commit(&params, &stale, target, dest).unwrap().commitment(), committed.commitment());
        let (stale_proof, _) = prove_committed(&params, &init, &stale, &committed).unwrap();
        assert!(matches!(verify_committed(&params, &init, committed.commitment(), &stale_proof, target, dest), Err(CommittedError::Twist(_))));
    }
}
