use super::*;
use crate::optcert::lp::q_frac;

fn w(v: u64) -> BigUint {
    BigUint::from(v)
}

/// Two-agent game from payoff tables `pay[i][own · m + other]`, encoded with zero preferences
/// and `pen = −payoff`.
fn bimatrix(m: usize, pay: [&[i64]; 2]) -> Polymatrix {
    let mut pen = vec![0i64; 4 * m * m];
    for a in 0..m {
        for b in 0..m {
            // pen[i][j][own][other]
            pen[((1) * m + a) * m + b] = -pay[0][a * m + b];
            pen[((2) * m + a) * m + b] = -pay[1][a * m + b];
        }
    }
    Polymatrix::new(2, m, vec![0; 2 * m], pen).unwrap()
}

/// Lean's chicken: dare/dare 0/0, dare/yield 7/2, yield/dare 2/7, yield/yield 6/6.
fn chicken() -> Polymatrix {
    let row: &[i64] = &[0, 7, 2, 6];
    bimatrix(2, [row, row])
}

/// Rock–paper–scissors: win 1, lose −1, tie 0 (action 0 rock, 1 paper, 2 scissors).
fn rps() -> Polymatrix {
    let row: &[i64] = &[0, -1, 1, 1, 0, -1, -1, 1, 0];
    bimatrix(3, [row, row])
}

/// The joint utility from the raw tables in `BigInt`, by its own loop: shares no arithmetic with
/// `util`, `dev_pay` or `wsum`.
fn ref_util(g: &Polymatrix, i: usize, s: &[u16]) -> BigInt {
    let mut u = BigInt::from(g.pref(i, s[i]));
    for j in 0..g.agents() {
        if j != i {
            u -= BigInt::from(g.pen(i, j, s[i], s[j]));
        }
    }
    u
}

fn ref_positive_total(mu: &Weights) -> bool {
    let mut t = BigInt::zero();
    for (_, w) in mu {
        t += BigInt::from(w.clone());
    }
    t.is_positive()
}

/// `Σ_{s ∈ μ, s_i = a if given} w(s)·(u_i(a', s_{−i}) − u_i(s)) ≤ 0` on the reference arithmetic.
fn ref_row_holds(g: &Polymatrix, mu: &Weights, i: usize, from: Option<u16>, a2: u16) -> bool {
    let (mut dev, mut follow) = (BigInt::zero(), BigInt::zero());
    for (s, w) in mu {
        if from.is_some_and(|a| s[i] != a) {
            continue;
        }
        let w = BigInt::from(w.clone());
        dev += &w * ref_util(g, i, &deviate(s, i, a2));
        follow += &w * ref_util(g, i, s);
    }
    dev <= follow
}

/// `IsCce` from the Lean file: positive total, and for every `(i, a')` the weighted joint utility
/// at the deviated profile is at most the weighted utility.
fn ref_is_cce(g: &Polymatrix, mu: &Weights) -> bool {
    ref_positive_total(mu) && (0..g.agents()).all(|i| (0..g.actions() as u16).all(|a2| ref_row_holds(g, mu, i, None, a2)))
}

/// The correlated-equilibrium condition on the same reference arithmetic.
fn ref_is_ce(g: &Polymatrix, mu: &Weights) -> bool {
    let m = g.actions() as u16;
    ref_positive_total(mu) && (0..g.agents()).all(|i| (0..m).all(|a| (0..m).filter(|&b| b != a).all(|a2| ref_row_holds(g, mu, i, Some(a), a2))))
}

/// `Σ_s x_s (u_i(a', s_{−i}) − u_i(s))` for every row, over the rationals, on the reference
/// arithmetic.
fn ref_row_values(g: &Polymatrix, pool: &[Profile], x: &[Q], eq: Equilibrium) -> Vec<Q> {
    constraints(g.agents(), g.actions(), eq)
        .iter()
        .map(|c| {
            pool.iter().zip(x).filter(|(s, _)| c.from.is_none_or(|a| s[c.agent] == a)).fold(Q::zero(), |acc, (s, xv)| {
                acc + xv * Q::from_integer(ref_util(g, c.agent, &deviate(s, c.agent, c.to)) - ref_util(g, c.agent, s))
            })
        })
        .collect()
}

/// A deviation table that reads agent `j + 1`'s action where it should read agent `j`'s.
fn dev_pay_wrong_opponent(g: &Polymatrix, i: usize, a2: u16, s: &[u16]) -> i128 {
    let n = g.agents();
    g.pref(i, a2) as i128 - (0..n).filter(|&j| j != i).map(|j| g.pen(i, j, a2, s[(j + 1) % n]) as i128).sum::<i128>()
}

fn random_profile(g: &Polymatrix, rng: &mut XofRng) -> Profile {
    (0..g.agents()).map(|_| below(rng, g.actions() as u64) as u16).collect()
}

#[test]
fn bimatrix_encoding_reproduces_chicken_payoffs() {
    let g = chicken();
    assert_eq!(g.util(0, &[0, 1]), 7);
    assert_eq!(g.util(1, &[0, 1]), 2);
    assert_eq!(g.util(0, &[1, 1]), 6);
    assert_eq!(g.util(1, &[1, 0]), 7);
}

/// The Lean file's chicken theorems, replayed.
#[test]
fn check_cce_agrees_with_the_lean_chicken_examples() {
    let g = chicken();
    let light = vec![(vec![0, 1], w(1)), (vec![1, 0], w(1)), (vec![1, 1], w(1))];
    assert_eq!(check_cce(&g, &light), Ok(()));
    assert!(matches!(check_cce(&g, &vec![(vec![0, 0], w(1))]), Err(Reject::Deviation { .. })));
    let moved = vec![(vec![0, 1], w(1)), (vec![1, 0], w(1)), (vec![0, 0], w(1))];
    assert!(matches!(check_cce(&g, &moved), Err(Reject::Deviation { constraint: DeviationRow { agent: 0, to: 1, .. }, .. })));
    assert_eq!(check_cce(&g, &vec![(vec![0, 1], w(0))]), Err(Reject::ZeroTotal));
}

#[test]
fn check_cce_rejects_zero_total_weights() {
    let g = make_game(1, GameKind::General, 4, 3);
    // every row of the zero weighting reads 0 ≤ 0; only the total rejects it
    let zero: Weights = g.all_profiles().into_iter().take(7).map(|s| (s, w(0))).collect();
    assert!(slacks(&g, &zero, Equilibrium::Cce).iter().all(Zero::is_zero));
    assert_eq!(check_cce(&g, &zero), Err(Reject::ZeroTotal));
    assert_eq!(check_cce(&g, &Vec::new()), Err(Reject::ZeroTotal));
    assert_eq!(check_ce(&g, &zero), Err(Reject::ZeroTotal));
}

#[test]
fn check_cce_rejects_a_profile_outside_the_game() {
    let g = chicken();
    assert_eq!(check_cce(&g, &vec![(vec![0, 1], w(1)), (vec![0, 2], w(1))]), Err(Reject::BadProfile(1)));
    assert_eq!(check_cce(&g, &vec![(vec![0], w(1))]), Err(Reject::BadProfile(0)));
}

#[test]
fn dev_pay_equals_util_at_the_deviated_profile() {
    let g = make_game(4, GameKind::General, 10, 20);
    let mut rng = seeded(b"test devpay", 0);
    for _ in 0..200 {
        let s = random_profile(&g, &mut rng);
        for i in 0..10 {
            for a2 in 0..20 {
                assert_eq!(g.dev_pay(i, a2, &s), g.util(i, &deviate(&s, i, a2)));
            }
        }
    }
}

/// The equality above can fail: a table read against the wrong opponent breaks it.
#[test]
fn dev_pay_reading_the_wrong_opponent_differs_from_util_at_the_deviated_profile() {
    let g = make_game(4, GameKind::General, 10, 20);
    let mut rng = seeded(b"test devpay", 0);
    let mismatches = (0..200)
        .map(|_| random_profile(&g, &mut rng))
        .filter(|s| (0..10).any(|i| (0..20).any(|a2| dev_pay_wrong_opponent(&g, i, a2, s) != g.util(i, &deviate(s, i, a2)))))
        .count();
    assert!(mismatches > 100, "{mismatches}");
}

/// The check, run with the mis-indexed deviation table, disagrees with the joint-utility
/// definition on some weighting of the small game; the real check agrees on all of them.
#[test]
fn check_with_wrong_opponent_dev_pay_disagrees_with_the_joint_utility_definition() {
    let g = kat().game;
    let pool = g.all_profiles();
    let mut family: Vec<Weights> = pool.iter().map(|s| vec![(s.clone(), w(1))]).collect();
    let mut rng = seeded(b"test family", 0);
    for _ in 0..300 {
        let mut mu = Weights::new();
        for s in &pool {
            if below(&mut rng, 3) == 0 {
                mu.push((s.clone(), w(1 + below(&mut rng, 5))));
            }
        }
        family.push(mu);
    }
    for eq in [Equilibrium::Cce, Equilibrium::Ce] {
        let x = solve_margin_exact(&margin_lp(&g, &pool, eq, &q(0)).unwrap(), 10_000).unwrap().certificate.x;
        family.push(exact_weights(&pool, &x));
    }
    let mut disagree = 0;
    for mu in &family {
        let truth = ref_is_cce(&g, mu);
        assert_eq!(check_cce(&g, mu).is_ok(), truth);
        if check_cce_by(&g, mu, dev_pay_wrong_opponent).is_ok() != truth {
            disagree += 1;
        }
    }
    assert!(disagree > 0);
}

#[test]
fn check_cce_agrees_with_the_joint_utility_definition_on_random_weights() {
    let g = make_game(2, GameKind::General, 4, 4);
    let mut rng = seeded(b"test random weights", 0);
    let (mut yes, mut no) = (0, 0);
    let x = solve_margin_exact(&margin_lp(&g, &g.all_profiles(), Equilibrium::Cce, &q(0)).unwrap(), 10_000).unwrap().certificate.x;
    let base = exact_weights(&g.all_profiles(), &x);
    for t in 0..400 {
        let mu: Weights = if t % 2 == 0 {
            (0..1 + below(&mut rng, 6)).map(|_| (random_profile(&g, &mut rng), w(below(&mut rng, 4)))).collect()
        } else {
            // the exact CCE with one weight nudged by ±1: near the boundary, both verdicts occur
            let mut mu = base.clone();
            let k = below(&mut rng, mu.len() as u64) as usize;
            if below(&mut rng, 2) == 0 { mu[k].1 += 1u32 } else if !mu[k].1.is_zero() { mu[k].1 -= 1u32 }
            mu
        };
        let truth = ref_is_cce(&g, &mu);
        assert_eq!(check_cce(&g, &mu).is_ok(), truth);
        if truth { yes += 1 } else { no += 1 }
    }
    assert!(yes > 0 && no > 0, "{yes} {no}");
}

#[test]
fn check_cce_rejects_mu_with_one_profile_dropped() {
    let k = kat();
    assert_eq!(check_cce(&k.game, &k.mu), Ok(()));
    assert_eq!(k.dropped.len() + 1, k.mu.len());
    assert!(matches!(check_cce(&k.game, &k.dropped), Err(Reject::Deviation { .. })));
}

#[test]
fn check_cce_rejects_one_unit_moved_onto_a_profile_where_a_deviation_pays() {
    let k = kat();
    let (moved, c, target) = moved_fixture(&k.game, &k.game.all_profiles(), &k.mu).expect("a tight row and a profile where its deviation pays");
    assert!(gain(&k.game, &c, &target) > 0);
    assert_eq!(total(&moved), total(&k.mu));
    assert_eq!(moved, k.moved);
    assert!(matches!(check_cce(&k.game, &moved), Err(Reject::Deviation { .. })));
}

/// The first support profile whose removal leaves a nonempty weighting that is not a CCE by the
/// reference definition.
fn dropped_fixture(g: &Polymatrix, mu: &Weights) -> Option<Weights> {
    (0..mu.len()).map(|k| mu.iter().enumerate().filter(|&(j, _)| j != k).map(|(_, e)| e.clone()).collect::<Weights>()).find(|d| !d.is_empty() && !ref_is_cce(g, d))
}

/// One unit moved from a support profile onto a pool profile where a tight row's deviation
/// pays (`gain > 0`), and pays more than at the source: the tight row's slack `0` becomes
/// negative.
fn moved_fixture(g: &Polymatrix, pool: &[Profile], mu: &Weights) -> Option<(Weights, DeviationRow, Profile)> {
    let cs = constraints(g.agents(), g.actions(), Equilibrium::Cce);
    let sl = slacks(g, mu, Equilibrium::Cce);
    for (c, _) in cs.iter().zip(&sl).filter(|(_, s)| s.is_zero()) {
        for target in pool {
            for (k, (src, wt)) in mu.iter().enumerate() {
                if !wt.is_zero() && gain(g, c, target) > 0 && gain(g, c, target) > gain(g, c, src) {
                    let mut moved = mu.clone();
                    moved[k].1 -= 1u32;
                    moved.push((target.clone(), w(1)));
                    return Some((moved, *c, target.clone()));
                }
            }
        }
    }
    None
}

/// Rock–paper–scissors, uniform on the diagonal: every fixed deviation earns 0 against a
/// uniform opponent, as does following (a CCE); told "rock", switching to paper wins 1 (not a CE).
#[test]
fn check_ce_tells_apart_a_cce_that_is_not_a_ce() {
    let g = rps();
    let diag: Weights = (0..3).map(|a| (vec![a, a], w(1))).collect();
    assert_eq!(check_cce(&g, &diag), Ok(()));
    assert_eq!(
        check_ce(&g, &diag),
        Err(Reject::Deviation { constraint: DeviationRow { agent: 0, from: Some(0), to: 1 }, gain: BigInt::from(1) })
    );
    let uniform: Weights = g.all_profiles().into_iter().map(|s| (s, w(1))).collect();
    assert_eq!(check_ce(&g, &uniform), Ok(()));
}

/// Two CE vertices of one game (welfare maximized and minimized) and their mixtures: CEs by
/// convexity of the CE set, confirmed on the reference arithmetic. Each passes `check_ce` and,
/// being a CE, `check_cce`.
#[test]
fn ces_and_their_mixtures_pass_both_checks() {
    let g = make_game(5, GameKind::General, 3, 3);
    let pool = g.all_profiles();
    let mlp = margin_lp(&g, &pool, Equilibrium::Ce, &q(0)).unwrap();
    let hi = exact_weights(&pool, &solve_margin_exact(&mlp, 10_000).unwrap().certificate.x);
    let mut low = mlp.clone();
    low.lp.c = low.lp.c.iter().map(|v| -v).collect();
    let lo = exact_weights(&pool, &solve_margin_exact(&low, 10_000).unwrap().certificate.x);
    assert_ne!(hi, lo);
    let (th, tl) = (total(&hi), total(&lo));
    let mut family = Vec::new();
    for (a, b) in [(1u32, 0u32), (0, 1), (1, 1), (1, 3), (5, 2)] {
        let mut mu: Weights = hi.iter().map(|(s, w)| (s.clone(), w * &tl * a)).collect();
        mu.extend(lo.iter().map(|(s, w)| (s.clone(), w * &th * b)));
        family.push(mu);
    }
    for mu in &family {
        assert!(ref_is_ce(&g, mu));
        assert_eq!(check_ce(&g, mu), Ok(()));
        assert_eq!(check_cce(&g, mu), Ok(()));
    }
}

#[test]
fn constraint_counts_are_n_m_and_n_m_m_minus_one() {
    assert_eq!(constraints(10, 20, Equilibrium::Cce).len(), 200);
    assert_eq!(constraints(10, 20, Equilibrium::Ce).len(), 3800);
}

#[test]
fn generator_kinds_have_their_symmetry() {
    let p = make_game(0, GameKind::Potential, 6, 5);
    for i in 0..6 {
        for j in 0..6 {
            for a in 0..5 {
                for b in 0..5 {
                    if i != j {
                        assert_eq!(p.pen(i, j, a, b), p.pen(j, i, b, a));
                    }
                }
            }
        }
    }
    let g = make_game(0, GameKind::General, 10, 20);
    let asym = (0..10).flat_map(|i| (0..10).map(move |j| (i, j))).any(|(i, j)| i != j && g.pen(i, j, 0, 0) != g.pen(j, i, 0, 0));
    let negative = (0..10).flat_map(|i| (0..10).map(move |j| (i, j))).any(|(i, j)| g.pen(i, j, 0, 0) < 0);
    assert!(asym && negative);
    assert_eq!(make_game(0, GameKind::General, 10, 20), g);
}

/// A potential game: best response reaches a pure NE, and as a one-point weighting it passes.
#[test]
fn best_response_reaches_a_pure_ne_on_a_potential_game() {
    let g = make_game(0, GameKind::Potential, 10, 20);
    let pool = build_pool(&g, 0, 16, 20);
    assert!(!pool.pure_ne.is_empty());
    for s in &pool.pure_ne {
        assert_eq!(check_cce(&g, &vec![(s.clone(), w(1))]), Ok(()));
        assert_eq!(check_ce(&g, &vec![(s.clone(), w(1))]), Ok(()));
    }
}

/// The pipeline at the probe's size: Hedge pool, exact welfare-max vertex, margin LP, dyadic
/// rounding, exact check.
#[test]
fn margin_lp_rounds_to_a_small_dyadic_cce_on_a_general_game() {
    let g = make_game(0, GameKind::General, 10, 20);
    let pool = build_pool(&g, 0, 64, 20);
    let exact = solve_margin_exact(&margin_lp(&g, &pool.profiles, Equilibrium::Cce, &q(0)).unwrap(), 100_000).unwrap();
    let mu_exact = exact_weights(&pool.profiles, &exact.certificate.x);
    assert_eq!(check_cce(&g, &mu_exact), Ok(()));
    let margin = solve_margin_exact(&margin_lp(&g, &pool.profiles, Equilibrium::Cce, &q_frac(1, 2)).unwrap(), 100_000).unwrap();
    let (k, mu) = round_to_passing_dyadic(&g, &pool.profiles, &margin.certificate.x, Equilibrium::Cce, 24).expect("a dyadic rounding passes");
    assert_eq!(total(&mu), BigUint::one() << k);
    assert!(ref_is_cce(&g, &mu_exact) && ref_is_cce(&g, &mu));
    // the margin solution meets every row with slack ≥ δ, on the reference arithmetic
    let half = q_frac(1, 2);
    assert!(ref_row_values(&g, &pool.profiles, &margin.certificate.x, Equilibrium::Cce).iter().all(|v| *v <= -half.clone()));
    assert!(expected_welfare(&g, &mu) <= expected_welfare(&g, &mu_exact));
    // the same margin LP through the PDHG backend: its repaired point meets every row with
    // slack ≥ δ exactly, and rounds to a passing dyadic weighting the same way
    let pd = solve_margin(
        &margin_lp(&g, &pool.profiles, Equilibrium::Cce, &q_frac(1, 2)).unwrap(),
        &Backend::Pdhg { options: crate::optcert::pdhg::Options::default(), margin: q(0), tighten: solver::Tighten::None, row_margin: q_frac(1, 8) },
        &GapBound::Relative(q_frac(1, 20)),
    )
    .unwrap();
    assert!(ref_row_values(&g, &pool.profiles, &pd.certificate.x, Equilibrium::Cce).iter().all(|v| *v <= -half.clone()));
    let (_, mu_pd) = round_to_passing_dyadic(&g, &pool.profiles, &pd.certificate.x, Equilibrium::Cce, 24).expect("the PDHG point rounds");
    assert!(ref_is_cce(&g, &mu_pd));
    // the rounding is what passes: the zero-bit rounding (all weight on the largest entry) of a
    // spread-out μ is not an equilibrium here
    if mu.len() > 1 {
        assert!(k > 0);
    }
}

#[test]
fn dyadic_weights_total_exactly_two_to_the_k() {
    let pool: Vec<Profile> = (0..5).map(|a| vec![a]).collect();
    let x = vec![q_frac(1, 3), q_frac(1, 3), q_frac(1, 6), q_frac(1, 7), q_frac(1, 42)];
    for k in 0..12 {
        let mu = dyadic_weights(&pool, &x, k);
        assert_eq!(total(&mu), BigUint::one() << k);
    }
    assert_eq!(dyadic_weights(&pool, &x, 0), vec![(vec![0], w(1))]);
}

/// Every position below the total maps to the entry that owns it: entry `k` gets exactly `w_k`
/// positions, a zero weight none, and positions past the total nothing.
#[test]
fn pick_gives_each_entry_exactly_its_weight_in_positions() {
    let mu = vec![(vec![0u16], w(1)), (vec![1], w(0)), (vec![2], w(3)), (vec![3], w(2))];
    let got: Vec<u16> = (0..6u32).map(|r| pick(&mu, &w(r as u64)).unwrap()[0]).collect();
    assert_eq!(got, vec![0, 2, 2, 2, 3, 3]);
    assert_eq!(pick(&mu, &w(6)), None);
    assert_eq!(sample(&vec![(vec![0u16], w(0))], &mut seeded(b"test sample", 0)), None);
}

/// The uniform draw below a bound stays below it and reaches every value (bounds 1, 5, 256 and
/// 257 straddle a byte boundary).
#[test]
fn below_big_stays_below_the_bound_and_reaches_every_value() {
    let mut rng = seeded(b"test below", 0);
    for bound in [1u64, 5, 256, 257] {
        let mut seen = vec![false; bound as usize];
        for _ in 0..40 * bound {
            let v = below_big(&mut rng, &w(bound));
            assert!(v < w(bound));
            seen[usize::try_from(&v).unwrap()] = true;
        }
        assert!(seen.iter().all(|&b| b), "bound {bound}");
    }
}

/// Hedge's sampler draws from integer weights: an action of probability 0 is never drawn, and
/// every action of positive probability is.
#[test]
fn hedge_sampler_never_draws_a_zero_probability_action() {
    let mut rng = seeded(b"test hedge sample", 0);
    let p = [0.0, 0.25, 0.0, 0.75];
    let mut seen = [0usize; 4];
    for _ in 0..400 {
        seen[sample_index(&p, &mut rng) as usize] += 1;
    }
    assert_eq!((seen[0], seen[2]), (0, 0));
    assert!(seen[1] > 0 && seen[3] > 0);
}

/// Penalty sums past `i64` (Lean's `Int` does not wrap): agent 0's two penalties at `[0,0,0]` are
/// `i64::MAX` each, so following pays `−2^64 + 2` and deviating to action 1 pays `0`. Summed in
/// `i64` the follow payoff wraps to `2` and the deviation looks unprofitable.
fn overflow_game() -> Polymatrix {
    let (n, m) = (3, 2);
    let mut pen = vec![0i64; n * n * m * m];
    pen[((1) * m) * m] = i64::MAX; // pen(0, 1, 0, 0)
    pen[((2) * m) * m] = i64::MAX; // pen(0, 2, 0, 0)
    Polymatrix::new(n, m, vec![0; n * m], pen).unwrap()
}

#[test]
fn check_cce_rejects_a_deviation_whose_gain_overflows_i64() {
    let g = overflow_game();
    assert_eq!(g.pen(0, 1, 0, 0), i64::MAX);
    assert_eq!(g.pen(0, 2, 0, 0), i64::MAX);
    let mu = vec![(vec![0u16, 0, 0], w(1))];
    assert!(!ref_is_cce(&g, &mu));
    assert_eq!(ref_util(&g, 0, &[0, 0, 0]), -(BigInt::from(i64::MAX) * 2i32));
    assert_eq!(
        check_cce(&g, &mu),
        Err(Reject::Deviation { constraint: DeviationRow { agent: 0, from: None, to: 1 }, gain: BigInt::from(i64::MAX) * 2i32 })
    );
    assert_eq!(round_to_passing_dyadic(&g, &[vec![0, 0, 0]], &[q(1)], Equilibrium::Cce, 8), None);
}

/// With `δ > 0` a row that is zero on the whole pool is `0 ≤ −δ`: refused, not dropped.
#[test]
fn margin_lp_refuses_a_positive_margin_on_a_row_zero_over_the_pool() {
    let g = Polymatrix::new(1, 1, vec![0], vec![0]).unwrap();
    let pool = vec![vec![0u16]];
    assert_eq!(
        margin_lp(&g, &pool, Equilibrium::Cce, &q_frac(1, 2)).unwrap_err(),
        CceError::MarginOnZeroRow(DeviationRow { agent: 0, from: None, to: 0 })
    );
    assert_eq!(margin_lp(&g, &pool, Equilibrium::Cce, &q(0)).unwrap().exempt, 1);
}

#[test]
fn mediator_refuses_a_weighting_that_fails_the_check() {
    let g = rps();
    let diag: Weights = (0..3).map(|a| (vec![a, a], w(1))).collect();
    assert!(Mediator::new(g.clone(), diag.clone(), Equilibrium::Cce).is_ok());
    assert!(matches!(Mediator::new(g.clone(), diag, Equilibrium::Ce), Err(MediatorError::NotAnEquilibrium(_))));
    assert!(matches!(Mediator::new(g, vec![(vec![0, 1], w(1))], Equilibrium::Cce), Err(MediatorError::NotAnEquilibrium(_))));
}

#[test]
fn cce_mediator_waits_for_every_commitment_and_sends_one_message_per_party() {
    let g = chicken();
    let light = vec![(vec![0, 1], w(1)), (vec![1, 0], w(1)), (vec![1, 1], w(1))];
    let mut med = Mediator::new(g, light.clone(), Equilibrium::Cce).unwrap();
    let mut rng = seeded(b"test mediator", 0);
    med.commit(0, Commit::Follow).unwrap();
    assert_eq!(med.recommend(&mut rng), Err(MediatorError::NotAllCommitted));
    assert_eq!(med.commit(0, Commit::Follow), Err(MediatorError::AlreadyCommitted(0)));
    assert_eq!(med.commit(1, Commit::Fixed(2)), Err(MediatorError::BadAction(2)));
    assert_eq!(med.commit(2, Commit::Follow), Err(MediatorError::BadParty(2)));
    med.commit(1, Commit::Fixed(0)).unwrap();
    for _ in 0..50 {
        let msgs = med.recommend(&mut rng).unwrap();
        assert_eq!(msgs.len(), 2);
        assert_eq!(msgs[0].party, 0);
        assert_eq!(msgs[1], Message { party: 1, action: 0 });
        assert!(light.iter().any(|(s, _)| s[0] == msgs[0].action));
    }
}

#[test]
fn ce_mediator_recommends_without_commitments_from_the_support() {
    let g = rps();
    let uniform: Weights = g.all_profiles().into_iter().map(|s| (s, w(1))).collect();
    let med = Mediator::new(g, uniform, Equilibrium::Ce).unwrap();
    let mut rng = seeded(b"test ce mediator", 0);
    let mut seen = HashSet::new();
    for _ in 0..200 {
        let msgs = med.recommend(&mut rng).unwrap();
        seen.insert((msgs[0].action, msgs[1].action));
    }
    assert_eq!(seen.len(), 9);
}

#[test]
fn secret_counts_at_the_probe_size() {
    let c = secret_counts(10, 20, 512, 512, 128, Equilibrium::Cce);
    assert_eq!(c.hedge_products, 18_432_000);
    assert_eq!(c.pdhg_products, 26_214_400);
    assert_eq!(c.check_products, 102_400);
    assert_eq!(c.table_lookups, 921_600);
    assert_eq!(secret_counts(10, 20, 512, 512, 128, Equilibrium::Ce).check_products, 3800 * 512);
}

/// The fixture the Lean file `lean/Dsig/CertCheckers/PolymatrixCceKat.lean` checks with
/// `#guard`: [`lean_kat_block`] renders it and the test below requires the Lean file to contain
/// it verbatim. The Lean side runs when the file elaborates: the module is in the `Dsig` library
/// (`globs = ["Dsig.+"]`, imported from `Dsig.lean`), so `lake build Dsig` fails on a guard that
/// does not hold; `lake build Dsig.CertCheckers.PolymatrixCceKat` checks it alone. The game is the first general `3 × 3 × 3` seed whose welfare-maximizing
/// CCE over all 27 profiles has support at least 2, so that dropping a profile leaves a
/// nonempty weighting that a deviation breaks.
struct Kat {
    seed: u64,
    game: Polymatrix,
    mu: Weights,
    dropped: Weights,
    moved: Weights,
}

fn kat() -> Kat {
    for seed in 0..200 {
        let game = make_game(seed, GameKind::General, 3, 3);
        let pool = game.all_profiles();
        let x = solve_margin_exact(&margin_lp(&game, &pool, Equilibrium::Cce, &q(0)).unwrap(), 10_000).unwrap().certificate.x;
        let mu = exact_weights(&pool, &x);
        if mu.len() < 2 {
            continue;
        }
        let Some(dropped) = dropped_fixture(&game, &mu) else { continue };
        let Some((moved, _, _)) = moved_fixture(&game, &pool, &mu) else { continue };
        return Kat { seed, game, mu, dropped, moved };
    }
    panic!("no general 3x3x3 seed below 200 has a mixed welfare-max CCE");
}

fn lean_list<T>(v: impl IntoIterator<Item = T>, f: impl Fn(T) -> String) -> String {
    format!("[{}]", v.into_iter().map(f).collect::<Vec<_>>().join(", "))
}

/// `{p}Pref`, `{p}Pen`, `{p}Game : Polymatrix n m` and `{p}Prof` for a game's tables.
fn lean_game(p: &str, g: &Polymatrix) -> String {
    let (n, m) = (g.agents(), g.actions());
    let pref = lean_list(0..n, |i| lean_list(0..m as u16, |a| g.pref(i, a).to_string()));
    let pen = lean_list(0..n, |i| lean_list(0..n, |j| lean_list(0..m as u16, |a| lean_list(0..m as u16, |b| g.pen(i, j, a, b).to_string()))));
    let mut out = String::new();
    out += &format!("def {p}Pref : List (List Int) := {pref}\n\n");
    out += &format!("def {p}Pen : List (List (List (List Int))) :=\n  {pen}\n\n");
    out += &format!("def {p}Game : Polymatrix {n} {m} where\n");
    out += &format!("  pref := fun i a => ({p}Pref.getD i.val []).getD a.val 0\n");
    out += &format!("  pen := fun i j a b => ((({p}Pen.getD i.val []).getD j.val []).getD a.val []).getD b.val 0\n\n");
    out += &format!("def {p}Prof (l : List (Fin {m})) : Profile {n} {m} := fun j => l.getD j.val 0\n\n");
    out
}

fn lean_mu(p: &str, g: &Polymatrix, name: &str, mu: &Weights) -> String {
    let (n, m) = (g.agents(), g.actions());
    let body = mu.iter().map(|(s, wt)| format!("({p}Prof {}, {wt})", lean_list(s.iter(), |a| a.to_string()))).collect::<Vec<_>>().join(",\n    ");
    format!("def {name} : List (Profile {n} {m} × Nat) :=\n  [{body}]\n\n")
}

/// The generated block. Each `#guard` verdict is the reference definition's (`ref_is_cce`, which
/// shares no arithmetic with `check_cce`); elaborating the Lean file then runs `checkCce` on it.
fn lean_kat_block() -> String {
    let Kat { seed, game: g, mu, dropped, moved } = kat();
    let ovf = overflow_game();
    let ovf_mu: Weights = vec![(vec![0, 0, 0], w(1))];
    let mut out = format!("-- generated by the Rust test `optcert::cce::tests::lean_kat_matches_the_rust_fixture`: make_game({seed}, General, 3, 3), and the i64-overflow game\n");
    out += &lean_game("kat", &g);
    for (name, w) in [("katMu", &mu), ("katMuDropped", &dropped), ("katMuMoved", &moved)] {
        out += &lean_mu("kat", &g, name, w);
    }
    out += &lean_game("ovf", &ovf);
    out += &lean_mu("ovf", &ovf, "ovfMu", &ovf_mu);
    for (game, gname, name, w) in [(&g, "katGame", "katMu", &mu), (&g, "katGame", "katMuDropped", &dropped), (&g, "katGame", "katMuMoved", &moved), (&ovf, "ovfGame", "ovfMu", &ovf_mu)] {
        let bang = if ref_is_cce(game, w) { "" } else { "!" };
        out += &format!("#guard {bang}checkCce {gname} {name}\n");
    }
    out
}

#[test]
fn lean_kat_matches_the_rust_fixture() {
    let block = lean_kat_block();
    let lean = include_str!("../../../../lean/Dsig/CertCheckers/PolymatrixCceKat.lean");
    assert!(lean.contains(&block), "regenerate the Lean fixture; expected block:\n{block}");
    assert!(block.contains("#guard checkCce katGame katMu\n"));
    assert!(block.contains("#guard !checkCce katGame katMuDropped\n"));
    assert!(block.contains("#guard !checkCce katGame katMuMoved\n"));
    assert!(block.contains("#guard !checkCce ovfGame ovfMu\n"));
    // and the Rust check gives the reference verdicts on the same instances
    let k = kat();
    assert_eq!(check_cce(&k.game, &k.mu), Ok(()));
    assert!(check_cce(&k.game, &k.dropped).is_err() && check_cce(&k.game, &k.moved).is_err());
    assert!(check_cce(&overflow_game(), &vec![(vec![0, 0, 0], w(1))]).is_err());
}
