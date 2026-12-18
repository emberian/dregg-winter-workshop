//! Tests of the zero-knowledge variant ([`crate::zk`]).
//!
//! "Accepted" means: [`verify_zk`] accepts, every claim it returns holds on the blinded columns
//! ([`zk_claim_holds`], standing for the caller's opening), and every mask query it returns
//! matches the committed mask (standing for the caller's mask opening). The falsifiers show each of
//! the three gates, and each identity of the first sum-check, doing work of its own.

use dsig_binfield::poly::eq_table;
use dsig_binfield::zk_sumcheck::{self, Char2Mask, MaskQueries};
use dsig_binfield::{BinExt, BinTranscript, GF2_64};
use dsig_field::Field;
use dsig_field::poly::{interpolate_at, interpolate_coeffs};
use dsig_field::rng::SplitMix64;
use dsig_field::sumcheck::encode_round_evals;

use crate::sumcheck::lt_table_first_boolean;
use crate::tests::{random_cycles, random_init};
use crate::zk::{Cheat, INC_SPAN_RANK, WitnessRounds, ZkMode, inc_blinding_rank, prove_zk_core, verify_zk_mode};
use crate::*;

type E = BinExt;

fn rand_e(rng: &mut SplitMix64) -> E {
    BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))
}

fn random_masks(params: &TwistParams, seed: u64) -> [Char2Mask; 3] {
    let mut rng = SplitMix64::new(seed);
    mask_degrees(params).map(|degs| Char2Mask::random(&degs, || rand_e(&mut rng)))
}

fn blinded(params: &TwistParams, data: TwistWitness, seed: u64) -> ZkWitness {
    let mut rng = SplitMix64::new(seed);
    ZkWitness::random(params, data, || rng.next_u64())
}

fn masks_match(masks: &[Char2Mask; 3], queries: &[MaskQueries; 3]) -> bool {
    masks.iter().zip(queries).all(|(mask, q)| {
        q.point.len() == mask.vars()
            && q.evals.len() == mask.vars()
            && q.evals.iter().enumerate().all(|(k, &e)| e == mask.eval_univariate(k, q.point[k]))
    })
}

/// What each of the three gates says about one proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Outcome {
    verified: bool,
    claims_hold: bool,
    masks_match: bool,
}

impl Outcome {
    fn accepted(self) -> bool {
        self.verified && self.claims_hold && self.masks_match
    }
}

fn judge(params: &TwistParams, init: &Init, w: &ZkWitness, masks: &[Char2Mask; 3], proof: &ZkTwistProof, mode: ZkMode) -> Outcome {
    match verify_zk_mode(params, init, proof, &mut BinTranscript::new(b"test"), mode) {
        Ok((claims, queries)) => Outcome {
            verified: true,
            claims_hold: claims.iter().all(|c| zk_claim_holds(params, w, c)),
            masks_match: masks_match(masks, &queries),
        },
        Err(_) => Outcome { verified: false, claims_hold: false, masks_match: false },
    }
}

/// The prover computing on `init` and binding `stated`, against the verifier holding `held`.
#[allow(clippy::too_many_arguments)]
fn run(
    params: &TwistParams,
    init: &Init,
    stated: &Init,
    held: &Init,
    w: &ZkWitness,
    mode: ZkMode,
    cheat: Cheat,
    seed: u64,
) -> Outcome {
    let masks = random_masks(params, seed);
    let (proof, claims, queries, _) =
        prove_zk_core(params, init, stated, w, &masks, &mut BinTranscript::new(b"test"), mode, cheat).expect("the prover runs");
    let outcome = judge(params, held, w, &masks, &proof, mode);
    if outcome.verified && held == stated {
        let (vc, vq) = verify_zk_mode(params, held, &proof, &mut BinTranscript::new(b"test"), mode).unwrap();
        assert_eq!((vc, vq), (claims, queries), "prover and verifier derive the same claims and queries");
    }
    outcome
}

fn run_honest(params: &TwistParams, init: &Init, w: &ZkWitness, mode: ZkMode) -> Outcome {
    run(params, init, init, init, w, mode, Cheat::HONEST, 77)
}

// ---- Completeness and the shape of the output. ----

#[test]
fn honest_zk_traces_verify_and_their_claims_hold() {
    let shapes = [TwistParams::new(4, 10, 4).unwrap(), TwistParams::new(1, 10, 1).unwrap(), TwistParams::new(6, 11, 6).unwrap()];
    for (n, params) in shapes.iter().enumerate() {
        for init in [Init::Zero, random_init(params, 7 + n as u64)] {
            let (data, _) = TwistWitness::execute(params, &init, &random_cycles(params, 100 + n as u64)).unwrap();
            let w = blinded(params, data, 200 + n as u64);
            let masks = random_masks(params, 300 + n as u64);
            let mut tp = BinTranscript::new(b"test");
            let (proof, claims, queries) = prove_zk(params, &init, &w, &masks, &mut tp).unwrap();
            let (vclaims, vqueries) = verify_zk(params, &init, &proof, &mut BinTranscript::new(b"test")).unwrap();
            assert_eq!((&claims, &queries), (&vclaims, &vqueries));
            assert_eq!(claims.len(), 3 * params.d() + 4);
            for claim in &claims {
                assert_eq!(claim.point.len(), params.column_vars(claim.column) + 1, "the blinding coordinate is last");
                assert!(zk_claim_holds(params, &w, claim), "{:?} on {params:?}", claim.column);
                // The claim is on the blinded column: the data half alone does not satisfy it.
                let unblinded = ZkWitness { data: w.data.clone(), blind: w.data.clone() };
                assert!(!zk_claim_holds(params, &unblinded, claim), "{:?} reads the blinding half", claim.column);
            }
            // The mask queries are `g_k(r_k)` of the masks, at the sum-checks' points.
            assert!(masks_match(&masks, &queries));
            for (q, degs) in queries.iter().zip(mask_degrees(params)) {
                assert_eq!(q.point.len(), degs.len());
            }
            let bytes = proof.to_bytes();
            assert_eq!(ZkTwistProof::from_bytes(params, &bytes).as_ref(), Some(&proof));
            assert!(ZkTwistProof::from_bytes(params, &bytes[..bytes.len() - 40]).is_none());
            assert!(ZkTwistProof::from_bytes(params, &[&bytes[..], &[0u8; 40]].concat()).is_none());
        }
    }
}

fn honest_rounds(params: &TwistParams, init: &Init, w: &ZkWitness, masks: &[Char2Mask; 3]) -> (ZkTwistProof, [MaskQueries; 3], WitnessRounds) {
    let (proof, _, queries, rounds) =
        prove_zk_core(params, init, init, w, masks, &mut BinTranscript::new(b"test"), ZkMode::SOUND, Cheat::HONEST).unwrap();
    (proof, queries, rounds)
}

/// The round degrees of [`mask_degrees`] are exact: every honest round polynomial of a random
/// trace has exactly that degree (a nonzero leading coefficient), so a mask of lower degree would
/// not hide it and one of higher degree would be wasted.
#[test]
fn mask_degrees_are_the_exact_round_degrees() {
    for params in [TwistParams::new(4, 10, 4).unwrap(), TwistParams::new(2, 10, 2).unwrap()] {
        let init = random_init(&params, 1);
        let (data, _) = TwistWitness::execute(&params, &init, &random_cycles(&params, 2)).unwrap();
        let w = blinded(&params, data, 3);
        let (_, _, rounds) = honest_rounds(&params, &init, &w, &random_masks(&params, 4));
        let d = params.d();
        let mut expected = vec![2; params.log_k];
        expected.extend(vec![d + 2; params.log_t + 1]);
        assert_eq!(mask_degrees(&params)[0], expected);
        assert_eq!(mask_degrees(&params)[1].last(), Some(&(d + 3)));
        for (sumcheck, (rs, degs)) in rounds.iter().zip(mask_degrees(&params)).enumerate() {
            assert_eq!(rs.len(), degs.len());
            for (k, (evals, &deg)) in rs.iter().zip(&degs).enumerate() {
                assert_eq!(evals.len(), deg + 1);
                let coeffs = interpolate_coeffs(evals);
                assert_ne!(coeffs[deg], E::ZERO, "sum-check {sumcheck} round {k} has degree below {deg}");
            }
        }
    }
}

/// The first sum-check's witness rounds against the summand of notes 8.2 transcribed over
/// explicit tables on `(k, j, b)` (`2 K T` points, `Val'` built cell by cell from its definition,
/// `Z_0` as a table): the fast prover's address rounds, its `Z_0` term and its `Val'(., ., 1)`
/// are the specification's.
#[test]
fn first_sumcheck_matches_the_summand_over_explicit_tables() {
    let params = TwistParams::new(3, 10, 3).unwrap();
    let (kappa, tau, d) = (params.log_k, params.log_t, params.d());
    let (big_k, big_t) = (1usize << kappa, 1usize << tau);
    let init = random_init(&params, 5);
    let (data, _) = TwistWitness::execute(&params, &init, &random_cycles(&params, 6)).unwrap();
    let w = blinded(&params, data, 7);
    let (_, queries, rounds) = honest_rounds(&params, &init, &w, &random_masks(&params, 8));
    let point = &queries[0].point;

    // The transcript's `r'` and `g`, replayed.
    let mut t = BinTranscript::new(b"test");
    t.absorb_header(b"twist/variant", b"zero-knowledge, one-bit digits");
    crate::protocol::bind_statement(&params, &init, &mut t);
    let r_prime = t.challenge_exts(tau);
    let g = t.challenge_ext();
    let eqr = eq_table(&r_prime);

    // Tables indexed by `k + K (j + T b)`.
    let n = 2 * big_k * big_t;
    let word = |x: u64| E::from_gf64(GF2_64(x));
    let half = |b: usize| if b == 0 { &w.data } else { &w.blind };
    let mut tables: Vec<Vec<E>> = vec![vec![E::ZERO; n]; 6 + 2 * d];
    for b in 0..2 {
        let cols = half(b);
        let mut mem: Vec<E> = (0..big_k).map(|k| word(init.cell(k))).collect();
        for j in 0..big_t {
            for k in 0..big_k {
                let x = k + big_k * (j + big_t * b);
                let bit = |a: u32, i: usize| E::from_bit((a >> i) & 1 == 1);
                let kb = |i: usize| E::from_bit((k >> i) & 1 == 1);
                tables[0][x] = if b == 0 { eqr[j] } else { E::ZERO };
                tables[1][x] = mem[k];
                tables[2][x] = word(cols.rv[j]);
                tables[3][x] = word(cols.wv[j]);
                tables[4][x] = word(cols.inc[j]);
                tables[5][x] = if k == 0 { E::ONE } else { E::ZERO };
                for i in 0..d {
                    tables[6 + i][x] = E::ONE + kb(i) + bit(cols.ra[j], i);
                    tables[6 + d + i][x] = E::ONE + kb(i) + bit(cols.wa[j], i);
                }
            }
            // `Val'(., j + 1, 0)` adds `wa(k, j) inc(j)`; `Val'(., j + 1, 1)` adds `inc'(j, 1)` to every cell.
            for (k, m) in mem.iter_mut().enumerate() {
                if b == 1 || w.data.wa[j] as usize == k {
                    *m += word(cols.inc[j]);
                }
            }
        }
    }
    let f = |v: &[E]| {
        let pr = v[6..6 + d].iter().fold(E::ONE, |a, &x| a * x);
        let pw = v[6 + d..6 + 2 * d].iter().fold(E::ONE, |a, &x| a * x);
        v[0] * ((pr + g * pw) * v[1] + v[5] * (v[2] + g * (v[3] + v[4])))
    };
    let degrees = &mask_degrees(&params)[0];
    for (round, (&r, &deg)) in point.iter().zip(degrees).enumerate() {
        let half_len = tables[0].len() / 2;
        let mut evals = vec![E::ZERO; deg + 1];
        let mut cur = vec![E::ZERO; tables.len()];
        for p in 0..half_len {
            for (x, e) in evals.iter_mut().enumerate() {
                let node = E::domain_node(x as u64);
                for (c, tab) in cur.iter_mut().zip(&tables) {
                    *c = tab[2 * p] + node * (tab[2 * p + 1] + tab[2 * p]);
                }
                *e += f(&cur);
            }
        }
        assert_eq!(evals, rounds[0][round], "round {round}");
        if round == 0 {
            assert_eq!(evals[0] + evals[1], E::ZERO, "the claimed sum is 0");
        }
        dsig_field::sumcheck::bind(&mut tables, r);
    }
}

#[test]
fn zk_refuses_one_hot_digits_and_misshapen_masks() {
    let params = TwistParams::new(4, 10, 4).unwrap();
    let (data, _) = TwistWitness::execute(&params, &Init::Zero, &random_cycles(&params, 1)).unwrap();
    let w = blinded(&params, data, 2);
    let masks = random_masks(&params, 3);
    let (proof, _, _) = prove_zk(&params, &Init::Zero, &w, &masks, &mut BinTranscript::new(b"test")).unwrap();
    for wide in [
        TwistParams::new(4, 10, 2).unwrap(),
        TwistParams::with_digits(4, 10, vec![1, 3]).unwrap(),
        TwistParams::new(4, 10, 4).unwrap().with_shared_address(),
    ] {
        let wm = random_masks(&params, 4);
        assert!(matches!(prove_zk(&wide, &Init::Zero, &w, &wm, &mut BinTranscript::new(b"test")), Err(TwistError::Params(_))));
        assert!(matches!(verify_zk(&wide, &Init::Zero, &proof, &mut BinTranscript::new(b"test")), Err(TwistError::Params(_))));
    }
    let mut short = masks.clone();
    short[1].polys[0].pop();
    assert_eq!(prove_zk(&params, &Init::Zero, &w, &short, &mut BinTranscript::new(b"test")).err(), Some(TwistError::Shape));
}

// ---- The span check of notes 8.3. ----

/// With fewer than 960 cycles the increment column's three functionals cannot span `GF(2)^960`,
/// and the prover refuses; at `T = 1024` they do.
#[test]
fn zk_prover_refuses_when_the_increment_blinding_cannot_span() {
    let small = TwistParams::new(4, 9, 4).unwrap();
    let (data, _) = TwistWitness::execute(&small, &Init::Zero, &random_cycles(&small, 1)).unwrap();
    let w = blinded(&small, data, 2);
    let r = prove_zk(&small, &Init::Zero, &w, &random_masks(&small, 3), &mut BinTranscript::new(b"test"));
    assert_eq!(r.err(), Some(TwistError::BlindingSpan));
}

/// The rank is that of the three functionals jointly: random points at `T = 1024` reach 960, and
/// the same points with `r_2 = r_cycle` (two functionals equal) stop at 640, as do `T = 512`.
#[test]
fn increment_blinding_rank_is_joint() {
    let mut rng = SplitMix64::new(9);
    let tau = 10;
    let (y, z): (Vec<E>, Vec<E>) = ((0..tau).map(|_| rand_e(&mut rng)).collect(), (0..tau).map(|_| rand_e(&mut rng)).collect());
    let (ey, ez, lt) = (eq_table(&y), eq_table(&z), lt_table_first_boolean(&y));
    assert_eq!(inc_blinding_rank(&ey, &ez, &lt), INC_SPAN_RANK);
    assert_eq!(inc_blinding_rank(&ey, &ey, &lt), 640);
    let (ys, zs) = (&y[..9], &z[..9]);
    assert_eq!(inc_blinding_rank(&eq_table(ys), &eq_table(zs), &lt_table_first_boolean(ys)), 512);
}

// ---- Soundness falsifiers. ----

const MODES: [ZkMode; 5] = [
    ZkMode::SOUND,
    ZkMode { drop_read: true, ..ZkMode::SOUND },
    ZkMode { drop_write: true, ..ZkMode::SOUND },
    ZkMode { free_init: true, ..ZkMode::SOUND },
    ZkMode { swap_lt: true, ..ZkMode::SOUND },
];

fn weak_only(drop: ZkMode) -> impl Iterator<Item = ZkMode> {
    MODES.into_iter().filter(move |&m| m != ZkMode::SOUND && m != drop)
}

fn regression_params() -> Vec<TwistParams> {
    vec![TwistParams::new(4, 10, 4).unwrap(), TwistParams::new(5, 10, 5).unwrap()]
}

/// The stale-read columns of `tests::regression_stale_read`, blinded.
fn stale_read(params: &TwistParams) -> (Init, ZkWitness) {
    let init = random_init(params, 1);
    let mut cycles = random_cycles(params, 2);
    cycles[3] = Cycle { ra: 1, wa: 9, wv: 0xfeed };
    cycles[4].wa = 2;
    cycles[5].wa = 3;
    cycles[6].ra = 9;
    let (mut w, _) = TwistWitness::execute(params, &init, &cycles).unwrap();
    assert_eq!(w.rv[6], 0xfeed);
    w.rv[6] = w.wv[3] ^ w.inc[3];
    (init, blinded(params, w, 3))
}

#[test]
fn zk_regression_stale_read() {
    for params in regression_params() {
        let (init, w) = stale_read(&params);
        assert!(!run_honest(&params, &init, &w, ZkMode::SOUND).accepted());
        let drop = ZkMode { drop_read: true, ..ZkMode::SOUND };
        assert!(run_honest(&params, &init, &w, drop).accepted());
        for other in weak_only(drop) {
            assert!(!run_honest(&params, &init, &w, other).accepted(), "{other:?} does not excuse a stale read");
        }
    }
}

#[test]
fn zk_regression_write_to_the_wrong_cell() {
    for params in regression_params() {
        let big_k = 1usize << params.log_k;
        let init = random_init(&params, 3);
        let (mut w, _) = TwistWitness::execute(&params, &init, &random_cycles(&params, 4)).unwrap();
        let mut mem: Vec<u64> = (0..big_k).map(|k| init.cell(k)).collect();
        for j in 0..w.ra.len() {
            w.rv[j] = mem[w.ra[j] as usize];
            let against = if j == 5 { (w.wa[j] as usize + 1) % big_k } else { w.wa[j] as usize };
            w.inc[j] = w.wv[j] ^ mem[against];
            mem[w.wa[j] as usize] ^= w.inc[j];
        }
        assert_ne!(mem[w.wa[5] as usize], w.wv[5]);
        let w = blinded(&params, w, 5);
        assert!(!run_honest(&params, &init, &w, ZkMode::SOUND).accepted());
        let drop = ZkMode { drop_write: true, ..ZkMode::SOUND };
        assert!(run_honest(&params, &init, &w, drop).accepted());
        for other in weak_only(drop) {
            assert!(!run_honest(&params, &init, &w, other).accepted(), "{other:?} does not excuse a misplaced write");
        }
    }
}

#[test]
fn zk_regression_forged_initial_memory() {
    for params in regression_params() {
        let init = random_init(&params, 5);
        let Init::Image(mut forged_image) = init.clone() else { unreachable!() };
        forged_image[7] ^= 1;
        let forged = Init::Image(forged_image);
        let mut cycles = random_cycles(&params, 6);
        cycles[0].ra = 7;
        cycles[1].wa = 7;
        let (data, _) = TwistWitness::execute(&params, &forged, &cycles).unwrap();
        let w = blinded(&params, data, 7);
        // A prover that binds the forged image, or the real one, against a verifier holding the real one.
        let against = |mode: ZkMode| {
            [&forged, &init].iter().any(|&stated| run(&params, &forged, stated, &init, &w, mode, Cheat::HONEST, 8).accepted())
        };
        assert!(!against(ZkMode::SOUND));
        let free = ZkMode { free_init: true, ..ZkMode::SOUND };
        assert!(run(&params, &forged, &init, &init, &w, free, Cheat::HONEST, 8).accepted());
        for other in weak_only(free) {
            assert!(!against(other), "{other:?} does not excuse a forged image");
        }
    }
}

#[test]
fn zk_regression_reordered_trace() {
    for params in regression_params() {
        let init = random_init(&params, 8);
        let (honest, _) = TwistWitness::execute(&params, &init, &random_cycles(&params, 9)).unwrap();
        let rev = |v: &[u64]| v.iter().rev().copied().collect::<Vec<_>>();
        let rev_a = |v: &[u32]| v.iter().rev().copied().collect::<Vec<_>>();
        let data =
            TwistWitness { ra: rev_a(&honest.ra), rv: rev(&honest.rv), wa: rev_a(&honest.wa), wv: rev(&honest.wv), inc: rev(&honest.inc) };
        let w = blinded(&params, data, 10);
        assert!(!run_honest(&params, &init, &w, ZkMode::SOUND).accepted());
        let drop = ZkMode { swap_lt: true, ..ZkMode::SOUND };
        assert!(run_honest(&params, &init, &w, drop).accepted());
        for other in weak_only(drop) {
            assert!(!run_honest(&params, &init, &w, other).accepted(), "{other:?} does not excuse a reordered trace");
        }
    }
}

/// The stale read again, by a prover that claims 0 for the first sum-check, shifts its rounds and
/// moves its last mask value after the fact. [`verify_zk`] accepts and every claim holds; only
/// the mask queries reject. (The honest prover on the same columns is refused by the verifier.)
#[test]
fn regression_adaptive_mask_is_caught_only_by_the_mask_queries() {
    for params in regression_params() {
        let (init, w) = stale_read(&params);
        let honest = run_honest(&params, &init, &w, ZkMode::SOUND);
        assert!(!honest.verified);
        let cheat = Cheat { adaptive_first: true, ..Cheat::HONEST };
        let o = run(&params, &init, &init, &init, &w, ZkMode::SOUND, cheat, 77);
        assert_eq!(o, Outcome { verified: true, claims_hold: true, masks_match: false });
        assert!(!o.accepted());
        // Control: the same cheater on a consistent trace changes nothing, so it is accepted.
        let (data, _) = TwistWitness::execute(&params, &init, &random_cycles(&params, 2)).unwrap();
        let good = blinded(&params, data, 3);
        assert!(run(&params, &init, &init, &init, &good, ZkMode::SOUND, cheat, 77).accepted());
    }
}

/// The stale read, by a prover that runs every sum-check honestly on the stated claims and then
/// sends the read word and the `rv` lane value the verifier's final checks want. [`verify_zk`]
/// accepts and the mask queries match; only the claim openings reject.
#[test]
fn regression_forged_final_values_are_caught_only_by_the_claims() {
    for params in regression_params() {
        let (init, w) = stale_read(&params);
        let cheat = Cheat { forge_finals: true, ..Cheat::HONEST };
        let o = run(&params, &init, &init, &init, &w, ZkMode::SOUND, cheat, 77);
        assert_eq!(o, Outcome { verified: true, claims_hold: false, masks_match: true });
        let (data, _) = TwistWitness::execute(&params, &init, &random_cycles(&params, 2)).unwrap();
        let good = blinded(&params, data, 3);
        assert!(run(&params, &init, &init, &init, &good, ZkMode::SOUND, cheat, 77).accepted());
    }
}

/// Every element of an honest proof is bound: changing any one of them is rejected by one of the
/// three gates.
#[test]
fn zk_regression_every_proof_element_is_bound() {
    let params = TwistParams::new(4, 10, 4).unwrap();
    let init = random_init(&params, 12);
    let (data, _) = TwistWitness::execute(&params, &init, &random_cycles(&params, 13)).unwrap();
    let w = blinded(&params, data, 14);
    let masks = random_masks(&params, 15);
    let (proof, _, _) = prove_zk(&params, &init, &w, &masks, &mut BinTranscript::new(b"test")).unwrap();
    assert!(judge(&params, &init, &w, &masks, &proof, ZkMode::SOUND).accepted());
    let bytes = proof.to_bytes();
    for element in 0..bytes.len() / 40 {
        let mut bad = bytes.clone();
        bad[40 * element + (element % 40)] ^= 1 << (element % 8);
        let tampered = ZkTwistProof::from_bytes(&params, &bad).unwrap();
        assert!(!judge(&params, &init, &w, &masks, &tampered, ZkMode::SOUND).accepted(), "element {element} is not bound");
    }
}

// ---- Zero knowledge: the simulator. ----

/// `delta_k(X) = D_k(X) / P_k + X D_k(r_k) / P_(k+1)`, `D_k = (W_k - W'_k) / rho`: the translation
/// of the mask space of `Dsig.Crypto.ZkSumcheckChar2.char2_masked_sumcheck_simulator_bijection`
/// that carries the transcript of witness rounds `w` to that of `w2` (same claim, same final value).
fn translated(mask: &Char2Mask, w: &[Vec<E>], w2: &[Vec<E>], rho: E, point: &[E]) -> Char2Mask {
    let n = point.len();
    let rho_inv = rho.inverse();
    let mut prefix = E::ONE;
    let mut polys = Vec::with_capacity(n);
    for k in 0..n {
        let diff: Vec<E> = w[k].iter().zip(&w2[k]).map(|(&a, &b)| (a + b) * rho_inv).collect();
        let mut coeffs = interpolate_coeffs(&diff);
        let pinv = prefix.inverse();
        coeffs.iter_mut().for_each(|c| *c *= pinv);
        if k + 1 < n {
            coeffs[1] += interpolate_at(&diff, point[k]) * (prefix * point[k]).inverse();
        }
        polys.push(mask.polys[k].iter().zip(&coeffs).map(|(&a, &b)| a + b).collect());
        prefix *= point[k];
    }
    Char2Mask { polys }
}

/// For each of the three masked sum-checks of an honest run: the transcript `(G, rounds, e)` is
/// what [`zk_sumcheck::simulate`] produces from the public pair `(H, f(r))` alone, for the coins
/// of the run, under the mask that the simulation bijection assigns to the prover's mask. So the
/// sum-check transcripts carry nothing about the trace beyond `(H, f(r))`: `H_1 = 0`,
/// `H_2 = v + Init~(r_addr)`, `H_3` and the `f` are the values the verifier recomputes from the
/// prover's final values. Under the unmapped mask the simulation differs (the control).
#[test]
fn masked_sumchecks_are_simulated_from_claim_and_final_value() {
    let params = TwistParams::new(4, 10, 4).unwrap();
    let init = random_init(&params, 20);
    let (data, _) = TwistWitness::execute(&params, &init, &random_cycles(&params, 21)).unwrap();
    let w = blinded(&params, data, 22);
    let masks = random_masks(&params, 23);
    let (proof, queries, rounds) = honest_rounds(&params, &init, &w, &masks);
    let parts = [&proof.first, &proof.second, &proof.lanes];
    let degrees = mask_degrees(&params);
    for (i, (((part, q), real), mask)) in parts.iter().zip(&queries).zip(&rounds).zip(&masks).enumerate() {
        let point = &q.point;
        // `rho` from round 0: its node-0 value is `W_0(0) + rho g_0(0)`.
        let rho = (part.rounds[0][0] + real[0][0]) * mask.polys[0][0].inverse();
        let (g, full, e) = zk_sumcheck::transcript_with_coins(real, rho, point, mask);
        let encoded: Vec<Vec<E>> = full.iter().map(|r| encode_round_evals(r)).collect();
        assert_eq!((g, &encoded, &e), (part.mask_sum, &part.rounds, &part.mask_evals), "sum-check {i} is the masked transcript of its rounds");

        let claim = real[0][0] + real[0][1];
        let final_value = interpolate_at(real.last().unwrap(), *point.last().unwrap());
        match i {
            0 => assert_eq!(claim, E::ZERO),
            1 => assert_eq!(claim, proof.val_eval + init.eval(&queries[0].point[..params.log_k])),
            _ => {}
        }
        let dummy = zk_sumcheck::dummy_rounds(claim, final_value, &degrees[i], point);
        let mapped = translated(mask, real, &dummy, rho, point);
        let simulated = zk_sumcheck::simulate(claim, final_value, &degrees[i], rho, point, &mapped);
        let sim_encoded: Vec<Vec<E>> = simulated.1.iter().map(|r| encode_round_evals(r)).collect();
        assert_eq!((simulated.0, &sim_encoded, &simulated.2), (part.mask_sum, &part.rounds, &part.mask_evals), "sum-check {i}");
        let unmapped = zk_sumcheck::simulate(claim, final_value, &degrees[i], rho, point, mask);
        assert_ne!(unmapped.1, full, "sum-check {i}: the simulation needs the mapped mask");
        // The bijection's image is a mask of the same degrees.
        assert!(mapped.polys.iter().map(|p| p.len() - 1).eq(degrees[i].iter().copied()));
    }
}

// ---- Joint `wa` blinding span & committed `umem` continuation chaining. ----

#[test]
fn wa_blinding_rank_and_lane_rank_enforce_joint_two_point_span() {
    let mut rng = SplitMix64::new(0x5741);
    let y10: Vec<E> = (0..10).map(|_| rand_e(&mut rng)).collect();
    let z10: Vec<E> = (0..10).map(|_| rand_e(&mut rng)).collect();
    assert_eq!(wa_blinding_rank(&eq_table(&y10), &eq_table(&z10)), WA_SPAN_RANK);
    assert_eq!(wa_blinding_rank(&eq_table(&y10), &eq_table(&y10)), 320);

    // Per-lane `zk_bitpcs` check requires `T / 64 >= 640`, i.e. `log_t >= 16`.
    let y15: Vec<E> = (0..15).map(|_| rand_e(&mut rng)).collect();
    let z15: Vec<E> = (0..15).map(|_| rand_e(&mut rng)).collect();
    assert_eq!(wa_lane_blinding_rank(&y15, &z15), 512);
    assert!(!wa_joint_blinding_spans(&y15, rand_e(&mut rng), &z15, rand_e(&mut rng)));

    let y16: Vec<E> = (0..16).map(|_| rand_e(&mut rng)).collect();
    let z16: Vec<E> = (0..16).map(|_| rand_e(&mut rng)).collect();
    let b1 = rand_e(&mut rng);
    let b2 = rand_e(&mut rng);
    assert_eq!(wa_lane_blinding_rank(&y16, &z16), WA_SPAN_RANK);
    assert!(wa_joint_blinding_spans(&y16, b1, &z16, b2));
    // Coinciding word coordinates drop per-lane joint rank to 320 and fail.
    let mut z16_same_hi = z16.clone();
    z16_same_hi[6..].copy_from_slice(&y16[6..]);
    assert_eq!(wa_lane_blinding_rank(&y16, &z16_same_hi), 320);
    assert!(!wa_joint_blinding_spans(&y16, b1, &z16_same_hi, b2));
    // Zero blinding coordinate fails.
    assert!(!wa_joint_blinding_spans(&y16, E::ZERO, &z16, b2));
    assert!(!wa_joint_blinding_spans(&y16, b1, &z16, E::ZERO));

    // `prove_zk_with_span_mode(..., LaneRevealing)` refuses `log_t = 10` (`T / 64 = 16 < 640`).
    let params = TwistParams::new(4, 10, 4).unwrap();
    let (data, _) = TwistWitness::execute(&params, &Init::Zero, &random_cycles(&params, 31)).unwrap();
    let w = blinded(&params, data, 32);
    let r = prove_zk_with_span_mode(
        &params,
        &Init::Zero,
        &w,
        &random_masks(&params, 33),
        ZkSpanMode::LaneRevealing,
        &mut BinTranscript::new(b"lane-span"),
    );
    assert_eq!(r.err(), Some(TwistError::BlindingSpan));
}

#[test]
fn boundary_blinding_rank_enforces_single_and_two_turn_thresholds() {
    let mut rng = SplitMix64::new(0xB00D);
    let l1: Vec<E> = (0..6).map(|_| rand_e(&mut rng)).collect();
    let l2: Vec<E> = (0..6).map(|_| rand_e(&mut rng)).collect();

    // `log_k = 3` (`K = 8` -> 512 blinding bits < 640) cannot even hide 1 turn.
    let a3: Vec<E> = (0..3).map(|_| rand_e(&mut rng)).collect();
    assert!(boundary_blinding_rank(&[(&l1, &a3)]) < BOUNDARY_SINGLE_SPAN_RANK);

    // `log_k = 4` (`K = 16` -> 1024 bits): hides 1 turn (`640`), refuses 2 chained turns (`1280`).
    let a4_1: Vec<E> = (0..4).map(|_| rand_e(&mut rng)).collect();
    let a4_2: Vec<E> = (0..4).map(|_| rand_e(&mut rng)).collect();
    assert_eq!(boundary_blinding_rank(&[(&l1, &a4_1)]), BOUNDARY_SINGLE_SPAN_RANK);
    assert!(boundary_blinding_rank(&[(&l1, &a4_1), (&l2, &a4_2)]) < BOUNDARY_CHAIN_SPAN_RANK);

    // `log_k = 5` (`K = 32` -> 2048 bits): hides 2 chained turns (`1280`), rejects coinciding claims.
    let a5_1: Vec<E> = (0..5).map(|_| rand_e(&mut rng)).collect();
    let a5_2: Vec<E> = (0..5).map(|_| rand_e(&mut rng)).collect();
    assert_eq!(boundary_blinding_rank(&[(&l1, &a5_1), (&l2, &a5_2)]), BOUNDARY_CHAIN_SPAN_RANK);
    assert_eq!(boundary_blinding_rank(&[(&l1, &a5_1), (&l1, &a5_1)]), BOUNDARY_SINGLE_SPAN_RANK);
}

#[test]
fn committed_init_is_rejected_by_public_init_entry_points() {
    let params = TwistParams::new(4, 10, 4).unwrap();
    let root = UmemRoot::D32([0x42; 32]);
    let committed = Init::Committed(root);
    let cycles = random_cycles(&params, 1);
    assert!(matches!(TwistWitness::execute(&params, &committed, &cycles), Err(TwistError::Params(_))));
    let (data, _) = TwistWitness::execute(&params, &Init::Zero, &cycles).unwrap();
    let w = blinded(&params, data.clone(), 2);
    assert!(matches!(prove(&params, &committed, &data, &mut BinTranscript::new(b"t")), Err(TwistError::Params(_))));
    assert!(matches!(
        prove_zk(&params, &committed, &w, &random_masks(&params, 3), &mut BinTranscript::new(b"t")),
        Err(TwistError::Params(_))
    ));
}

#[test]
fn zk_continuation_roundtrips_simulates_and_catches_tampering() {
    let params = TwistParams::new(5, 10, 5).unwrap();
    let init_img = random_init(&params, 41);
    let Init::Image(init_words) = init_img.clone() else { unreachable!() };
    let cycles = random_cycles(&params, 42);
    let (data, final_words) = TwistWitness::execute(&params, &init_img, &cycles).unwrap();
    let w = blinded(&params, data, 43);
    let mut rng = SplitMix64::new(44);
    let boundary = ZkBoundaryWitness::random(&params, init_words.clone(), final_words.clone(), || rng.next_u64());
    let init_root = UmemRoot::D32([0x11; 32]);
    let final_root = UmemRoot::D32([0x22; 32]);

    // Both `Init::Zero` (genesis -> committed final) and `Init::Committed(init_root)` -> `final_root`.
    for (label, init_spec, bw) in [
        ("committed", Init::Committed(init_root), boundary.clone()),
        ("image", init_img.clone(), boundary.clone()),
    ] {
        let masks = random_masks(&params, 45);
        let (proof, trace_claims, bclaims, queries, rounds) = crate::zk::prove_zk_continuation_core(
            &params,
            &init_spec,
            final_root,
            &w,
            &bw,
            &masks,
            ZkSpanMode::TracePacked,
            &mut BinTranscript::new(b"cont-test"),
        )
        .unwrap();
        let (v_trace, v_bclaims, v_queries) =
            verify_zk_continuation(&params, &init_spec, final_root, &proof, &mut BinTranscript::new(b"cont-test"))
                .unwrap();
        assert_eq!((&trace_claims, &bclaims, &queries), (&v_trace, &v_bclaims, &v_queries), "{label}");
        assert!(masks_match(&masks, &queries), "{label}");
        assert!(trace_claims.iter().all(|c| zk_claim_holds(&params, &w, c)), "{label}");
        assert!(boundary_claim_holds(params.log_k, &bw.final_data, &bw.final_blind, &bclaims.final_mem), "{label}");
        // Unblinded final memory must NOT satisfy the blinded claim.
        assert!(!boundary_claim_holds(params.log_k, &bw.final_data, &bw.final_data, &bclaims.final_mem), "{label}");
        if init_spec.is_committed() {
            let ic = bclaims.init.as_ref().expect("committed init emits init boundary claim");
            assert!(boundary_claim_holds(params.log_k, &bw.init_data, &bw.init_blind, ic), "{label}");
            assert!(!boundary_claim_holds(params.log_k, &bw.init_data, &bw.init_data, ic), "{label}");
        } else {
            assert!(bclaims.init.is_none(), "{label}");
        }
        // Canonical encoding round-trip.
        let bytes = proof.to_bytes();
        assert_eq!(
            ZkContinuationProof::from_bytes(&params, init_spec.is_committed(), &bytes).as_ref(),
            Some(&proof),
            "{label}"
        );

        // Simulator bijection holds for all three masked sum-checks of the continuation proof.
        let parts = [&proof.first, &proof.second, &proof.lanes];
        let degrees = mask_degrees(&params);
        for (i, (((part, q), real), mask)) in parts.iter().zip(&queries).zip(&rounds).zip(&masks).enumerate() {
            let point = &q.point;
            let rho = (part.rounds[0][0] + real[0][0]) * mask.polys[0][0].inverse();
            let claim = real[0][0] + real[0][1];
            let final_value = interpolate_at(real.last().unwrap(), *point.last().unwrap());
            let dummy = zk_sumcheck::dummy_rounds(claim, final_value, &degrees[i], point);
            let mapped = translated(mask, real, &dummy, rho, point);
            let simulated = zk_sumcheck::simulate(claim, final_value, &degrees[i], rho, point, &mapped);
            let sim_encoded: Vec<Vec<E>> = simulated.1.iter().map(|r| encode_round_evals(r)).collect();
            assert_eq!((simulated.0, &sim_encoded, &simulated.2), (part.mask_sum, &part.rounds, &part.mask_evals));
        }

        // Every proof element is bound: flipping any field element rejects under verify + openings + masks.
        for element in (0..bytes.len() / 40).step_by(7) {
            let mut bad = bytes.clone();
            bad[40 * element + (element % 40)] ^= 1 << (element % 8);
            let tampered = ZkContinuationProof::from_bytes(&params, init_spec.is_committed(), &bad).unwrap();
            let accepted = match verify_zk_continuation(
                &params,
                &init_spec,
                final_root,
                &tampered,
                &mut BinTranscript::new(b"cont-test"),
            ) {
                Ok((tc, bc, qs)) => {
                    tc.iter().all(|c| zk_claim_holds(&params, &w, c))
                        && boundary_claim_holds(params.log_k, &bw.final_data, &bw.final_blind, &bc.final_mem)
                        && bc.init.as_ref().is_none_or(|ic| {
                            boundary_claim_holds(params.log_k, &bw.init_data, &bw.init_blind, ic)
                        })
                        && masks_match(&masks, &qs)
                }
                Err(_) => false,
            };
            assert!(!accepted, "{label}: element {element} not bound");
        }
    }

    // Falsifier 1: flipping 1 bit of `final_data` is rejected by `verify_zk_continuation`.
    let mut bad_final = boundary.clone();
    bad_final.final_data[19] ^= 1 << 7;
    let masks = random_masks(&params, 46);
    let (bad_pf, _, _, _) = prove_zk_continuation(
        &params,
        &Init::Committed(init_root),
        final_root,
        &w,
        &bad_final,
        &masks,
        &mut BinTranscript::new(b"bad-final"),
    )
    .unwrap();
    assert_eq!(
        verify_zk_continuation(
            &params,
            &Init::Committed(init_root),
            final_root,
            &bad_pf,
            &mut BinTranscript::new(b"bad-final"),
        )
        .err(),
        Some(TwistError::CycleSumcheck)
    );

    // Falsifier 2: flipping 1 bit of `init_data` (while keeping the trace on the real `init_words`) is rejected.
    let mut bad_init = boundary;
    bad_init.init_data[3] ^= 1;
    let (bad_init_pf, _, _, _) = prove_zk_continuation(
        &params,
        &Init::Committed(init_root),
        final_root,
        &w,
        &bad_init,
        &masks,
        &mut BinTranscript::new(b"bad-init"),
    )
    .unwrap();
    assert!(
        verify_zk_continuation(
            &params,
            &Init::Committed(init_root),
            final_root,
            &bad_init_pf,
            &mut BinTranscript::new(b"bad-init"),
        )
        .is_err()
    );
}

#[test]
fn umem_uniform_two_turn_chain_verifies_and_rejects_one_bit_handoff_tamper() {
    use dsig_binfield::BinZkProfile;
    use dsig_field::rng::XofRng;

    let params = TwistParams::new(5, 10, 5).unwrap();
    let k = 1usize << params.log_k;
    let mut rng = XofRng::from_seed([0xA1; 32]);
    let mem0: Vec<u64> = (0..k).map(|i| 0x1000 + i as u64).collect();
    let (w1_data, mem1) = TwistWitness::execute(&params, &Init::Image(mem0.clone()), &random_cycles(&params, 501)).unwrap();
    let (w2_data, mem2) = TwistWitness::execute(&params, &Init::Image(mem1.clone()), &random_cycles(&params, 502)).unwrap();

    let (r0, st0) = commit_umem_uniform(params.log_k, mem0.clone(), BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
    let (r1, st1) = commit_umem_uniform(params.log_k, mem1.clone(), BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
    let (r2, st2) = commit_umem_uniform(params.log_k, mem2.clone(), BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut rng).unwrap();

    let b1 = UmemBoundary { init_root: r0, final_root: r1 };
    let b2 = UmemBoundary { init_root: r1, final_root: r2 };
    assert_eq!(b1.final_root, b2.init_root);
    assert_eq!(UmemBoundary::from_bytes(&b1.to_bytes()), Some(b1));

    let bw1 = ZkBoundaryWitness {
        init_data: st0.memory().data.clone(),
        init_blind: st0.memory().blind.clone(),
        final_data: st1.memory().data.clone(),
        final_blind: st1.memory().blind.clone(),
    };
    let bw2 = ZkBoundaryWitness {
        init_data: st1.memory().data.clone(),
        init_blind: st1.memory().blind.clone(),
        final_data: st2.memory().data.clone(),
        final_blind: st2.memory().blind.clone(),
    };
    let w1 = blinded(&params, w1_data, 503);
    let w2 = blinded(&params, w2_data, 504);

    let (pf1, tc1, bc1, q1) = prove_zk_continuation(
        &params,
        &Init::Committed(b1.init_root),
        b1.final_root,
        &w1,
        &bw1,
        &random_masks(&params, 505),
        &mut BinTranscript::new(b"umem-turn-1"),
    )
    .unwrap();
    let (pf2, tc2, bc2, q2) = prove_zk_continuation(
        &params,
        &Init::Committed(b2.init_root),
        b2.final_root,
        &w2,
        &bw2,
        &random_masks(&params, 506),
        &mut BinTranscript::new(b"umem-turn-2"),
    )
    .unwrap();
    assert_eq!(
        verify_zk_continuation(&params, &Init::Committed(b1.init_root), b1.final_root, &pf1, &mut BinTranscript::new(b"umem-turn-1"))
            .unwrap(),
        (tc1, bc1.clone(), q1)
    );
    assert_eq!(
        verify_zk_continuation(&params, &Init::Committed(b2.init_root), b2.final_root, &pf2, &mut BinTranscript::new(b"umem-turn-2"))
            .unwrap(),
        (tc2, bc2.clone(), q2)
    );

    // Open each committed memory ONCE (`r1` discharges BOTH Turn 1's final claim and Turn 2's init claim!).
    let c0_claims = vec![bc1.init.unwrap()];
    let c1_claims = vec![bc1.final_mem.clone(), bc2.init.clone().unwrap()];
    let c2_claims = vec![bc2.final_mem];
    let op0 = open_umem_uniform(st0, &c0_claims, &mut BinTranscript::new(b"open-0")).unwrap();
    let op1 = open_umem_uniform(st1, &c1_claims, &mut BinTranscript::new(b"open-1")).unwrap();
    let op2 = open_umem_uniform(st2, &c2_claims, &mut BinTranscript::new(b"open-2")).unwrap();

    verify_umem_uniform(params.log_k, r0, &c0_claims, &op0, BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut BinTranscript::new(b"open-0")).unwrap();
    verify_umem_uniform(params.log_k, r1, &c1_claims, &op1, BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut BinTranscript::new(b"open-1")).unwrap();
    verify_umem_uniform(params.log_k, r2, &c2_claims, &op2, BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut BinTranscript::new(b"open-2")).unwrap();

    // Negative refuter: tamper 1 bit of `mem1` before Turn 2 resume -> Turn 2's init claim fails to open under `r1`!
    let mut mem1_tampered = mem1;
    mem1_tampered[7] ^= 1;
    let (r1_tampered, st1_tampered) =
        commit_umem_uniform(params.log_k, mem1_tampered.clone(), BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
    assert_ne!(r1_tampered, r1);
    let (w2_bad_data, mem2_bad) =
        TwistWitness::execute(&params, &Init::Image(mem1_tampered.clone()), &random_cycles(&params, 502)).unwrap();
    let (r2_bad, st2_bad) = commit_umem_uniform(params.log_k, mem2_bad, BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
    let bw2_bad = ZkBoundaryWitness {
        init_data: st1_tampered.memory().data.clone(),
        init_blind: st1_tampered.memory().blind.clone(),
        final_data: st2_bad.memory().data.clone(),
        final_blind: st2_bad.memory().blind.clone(),
    };
    let w2_bad = blinded(&params, w2_bad_data, 507);
    let (_, _, bc2_bad, _) = prove_zk_continuation(
        &params,
        &Init::Committed(r1),
        r2_bad,
        &w2_bad,
        &bw2_bad,
        &random_masks(&params, 508),
        &mut BinTranscript::new(b"umem-turn-2-bad"),
    )
    .unwrap();
    // Claim derived from tampered `mem1_tampered` cannot open against Turn 1's honest `r1` commitment.
    let bad_c1_claims = vec![bc1.final_mem, bc2_bad.init.unwrap()];
    assert!(
        verify_umem_uniform(params.log_k, r1, &bad_c1_claims, &op1, BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut BinTranscript::new(b"open-1"))
            .is_err()
    );
}
