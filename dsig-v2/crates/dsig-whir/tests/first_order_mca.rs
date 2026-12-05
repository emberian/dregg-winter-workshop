//! The first-order regime beyond Johnson cannot be charged in any shipped schedule.
//!
//! Dao-Kominers-Thaler (ePrint 2026/2056, Theorems 5.7-5.8) prove list decoding and line mutual
//! correlated agreement at agreement `a1(rho) + eta`, below Johnson's `sqrt(rho)`, over every
//! field of characteristic `p > max(k - 1, B)` (ours is about `2^61`), on any evaluation set.
//! ArkLib (rev `a5aa267`) checks it as `firstOrderBranch_finiteLength_mcaError_le`:
//!
//! `mcaError <= 140 C(rho)^6 n^2 / eta^4 / |F|`, with `1 <= C(rho)`
//! (`one_le_firstOrderBranchFiniteLengthMCAConstant`).
//!
//! A round saves queries only if its agreement `a1(rho) + eta` is below the agreement it ships
//! with, `1 - delta`, so `eta < 1 - delta - a1(rho)`. The test takes, for every code a shipped
//! schedule meets (the round's domain and every halving while it folds, at the round's rate),
//! the largest such `eta`, and asks whether even then, at `C = 1`, the bound's numerator fits
//! what the 305-bit challenge field leaves above the schedule's round-by-round requirement.
//!
//! It fits only on codes of at most `2^8` points, in rate-1/2 rounds of non-hiding
//! unique-decoding schedules (where the shipped agreement `(1 + rho)/2` is far above `a1`). No
//! hiding schedule, which every dsig-piop proof uses, has one, and no code above `2^8` points
//! does. The test pins that boundary; a change to the table, the field or the target that moves
//! it fails here and is the point to reconsider a first-order regime. This is a statement about
//! the checked bound, not about the codes' true exceptional counts.

use dsig_whir::{Regime, Schedule};
use dsig_whir::plans::PLANS;
use dsig_whir::schedule::FIELD_BITS;

/// `a1(rho)`, the first-order agreement curve: ArkLib `firstOrderBranchThreshold`.
/// Below `rho_c = 11 - 3 sqrt 13` it is `sqrt(rho/2) (1 + u)` with `u^2 (u + 3) = sqrt(rho/2)`
/// (`firstOrderLowRateThreshold`); from `rho_c` on it is
/// `(3 rho + 2 sqrt(rho (5 - rho)(2 - rho))) / (8 - rho)` (`firstOrderRateThreshold`).
fn a1(rho: f64) -> f64 {
    let rho_c = 11.0 - 3.0 * 13f64.sqrt();
    if rho >= rho_c {
        return (3.0 * rho + 2.0 * (rho * (5.0 - rho) * (2.0 - rho)).sqrt()) / (8.0 - rho);
    }
    let c = (rho / 2.0).sqrt();
    let (mut lo, mut hi) = (0.0f64, 10.0f64);
    for _ in 0..200 {
        let mid = (lo + hi) / 2.0;
        if mid * mid * (mid + 3.0) < c { lo = mid } else { hi = mid }
    }
    // The root from below: a1 is then slightly low, which only enlarges eta and shrinks the bound.
    c * (1.0 + lo)
}

#[test]
fn a1_matches_the_papers_values() {
    let rho_c = 11.0 - 3.0 * 13f64.sqrt();
    // Both branches meet at rho_c, where a1 = 4 - sqrt 13 (DKT26 Sec. 4.3).
    assert!((a1(rho_c - 1e-12) - (4.0 - 13f64.sqrt())).abs() < 1e-9);
    assert!((a1(rho_c) - (4.0 - 13f64.sqrt())).abs() < 1e-12);
    // The improvement over Johnson peaks near 3.45 points (rho ~ 0.132), 3.12 at rate 1/4.
    let gap = |r: f64| r.sqrt() - a1(r);
    assert!((gap(0.25) - 0.031208).abs() < 1e-5);
    let peak = (1..100_000).map(|i| gap(i as f64 / 1e5)).fold(0.0, f64::max);
    assert!((peak - 0.034513).abs() < 1e-5, "{peak}");
}

#[test]
fn first_order_mca_bound_fits_only_rounds_on_at_most_256_points() {
    let (mut rounds, mut fits) = (0, 0);
    let mut tightest = f64::INFINITY;
    for p in PLANS {
        let s = Schedule::shipped(p.num_vars, p.zk).unwrap();
        // `1 - delta` is the shipped agreement for these regimes; Chai-Fan queries at
        // `1 - delta/2` and would need its own comparison.
        assert!(matches!(s.config.regime, Regime::UniqueDecoding | Regime::Johnson | Regime::JohnsonLinear), "{p:?}");
        // The whole room of one round-by-round term; a fold term adds `3 l / |E|` to the MCA
        // error, so the real budget is a little smaller and this errs towards fitting.
        let slack = FIELD_BITS - s.required_rbr_bits;
        for r in &s.rounds {
            rounds += 1;
            // A round can charge the bound only if every code it meets while folding satisfies
            // it: dimension `ceil(dim / 2^i)` on `2^(log_domain - i)` points (as
            // `schedule::codes_mca_bits`), at the round's fixed agreement `1 - delta`. At the
            // largest `eta` that is still below that agreement the round saves nothing; any
            // saving needs a smaller `eta` and a larger bound, so not fitting here is decisive.
            let worst = (0..=r.fold_vars)
                .map(|i| {
                    let rho = r.dim.div_ceil(1 << i) as f64 / (1u64 << (r.log_domain - i)) as f64;
                    let eta = (1.0 - r.delta) - a1(rho);
                    if eta <= 0.0 {
                        return f64::INFINITY; // first order is not below the shipped agreement
                    }
                    140f64.log2() + 2.0 * (r.log_domain - i) as f64 - 4.0 * eta.log2()
                })
                .fold(f64::NEG_INFINITY, f64::max);
            if worst <= slack {
                fits += 1;
                assert!(
                    !p.zk && r.log_domain <= 8,
                    "{p:?}: a round on 2^{} points could charge the first-order bound: \
                     numerator 2^{worst:.1} within the 2^{slack:.1} the field leaves",
                    r.log_domain
                );
            } else {
                tightest = tightest.min(worst - slack);
            }
        }
    }
    println!("{rounds} rounds, {fits} small non-hiding ones fit; every other round is at least {tightest:.2} bits over");
    assert_eq!(fits, FITTING_ROUNDS, "the boundary this test pins has moved");
    assert!(tightest >= 0.75, "{tightest}");
}

/// Rounds of the shipped table (155 in all) on which the checked bound fits: one, the single
/// round of the non-hiding `2^7`-variable plan (`2^8` points, rate 1/2, fold 5). Every other
/// round misses by at least 0.76 bits. Pinned so that a moved boundary is noticed.
const FITTING_ROUNDS: usize = 1;
