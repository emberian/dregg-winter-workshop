//! Module-LWE hiding sizing for Ajtai commitments over `Ring71 = Z_{p61}[X] / Phi_71(X)`.
//!
//! A hiding commitment `t = B_msg m + B_bl e (mod p61)` with `B_bl in R^{kappa x k}` uniform and
//! blinders `e in R^k` whose `70 k` coefficients are i.i.d. uniform on `[-h + 1, h]` hides `m` iff
//! `B_bl e` is pseudorandom. Writing `B_bl = [B_1 | B_2]` with `B_1 in R^{kappa x kappa}` invertible
//! (all but a `~kappa / p61^70` fraction), `B_1^{-1} B_bl e = e_1 + A' e_2` is a normal-form
//! Module-LWE sample with secret `e_2 in R^{k - kappa}` (`n = 70 (k - kappa)` integer coefficients),
//! error `e_1 in R^kappa` (`m = 70 kappa` samples), modulus `q = p61`, and per-coefficient standard
//! deviation `sigma = sqrt(((2h)^2 - 1) / 12)`.
//!
//! [`mlwe_core_svp_beta`] lower-bounds the BKZ blocksize of the two standard Core-SVP attacks on
//! that instance (ring structure ignored, as in the Kyber/Dilithium methodology):
//!
//! * **primal uSVP** (the "2016 estimate", Alkim-Ducas-Poppelmann-Schwabe): with `m' <= m` samples
//!   the embedding lattice has dimension `d = n + m' + 1` and volume `q^{m'}`, and blocksize `b`
//!   succeeds iff `sigma sqrt(b) <= delta_b^{2b - d - 1} q^{m' / d}`;
//! * **dual distinguisher**: BKZ-`b` finds `(x, y)` in the dual lattice of dimension `d = n + m'`
//!   and volume `q^n` of length `l = delta_b^{d - 1} q^{n / d}`, distinguishing with advantage
//!   `eps = 4 exp(-2 pi^2 (l sigma / q)^2)`; one sieve call yields `2^{0.2075 b}` such vectors, so
//!   the attack runs at Core-SVP cost `b` iff `eps^2 >= 2^{-0.2075 b}`,
//!
//! with `delta_b = ((pi b)^{1/b} b / (2 pi e))^{1 / (2 (b - 1))}`. The returned blocksize is the
//! least `b` at which either attack succeeds for some `m' <= m`; security is `0.292 b` classical
//! (BDGL16) and `0.257 b` quantum (Chailloux-Loyer 2021) Core-SVP bits, matching
//! [`crate::ring71::SecurityTier`]. [`mlwe_hiding_min_blinders`] sizes `k` so that both tiers' hiding
//! thresholds hold (`Everyday80`: `>= 90` classical and `>= 80` quantum bits, i.e. `b >= 312`;
//! `Standard128`: `>= 140` classical and `>= 128` quantum bits, i.e. `b >= 499`).
//!
//! The estimate is a lower bound on attack cost under the Core-SVP model only; it does not account
//! for hybrid/algebraic attacks exploiting the small blinder support beyond the variance.

use std::collections::HashMap;
use std::sync::{Mutex, OnceLock};

use crate::ring71::{DEG71, SecurityTier};

/// 61-bit approximation to `log2(p61)`. The field uses `dsig_field::fp::P = 2^61 - 2^54 + 1`.
const LOG2_Q: f64 = 60.999_999_999_999_37;
/// Smallest blocksize considered (below it BKZ is LLL-class and every instance here is easy).
const MIN_BLOCKSIZE: u32 = 50;

/// Least BKZ blocksize meeting `tier`'s Module-LWE hiding threshold
/// (`ceil(max(classical / 0.292, quantum / 0.257))`).
pub const fn mlwe_hiding_min_blocksize(tier: SecurityTier) -> u32 {
    match tier {
        // max(90 / 0.292 = 308.2, 80 / 0.257 = 311.3)
        SecurityTier::Everyday80 => 312,
        // max(140 / 0.292 = 479.5, 128 / 0.257 = 498.1)
        SecurityTier::Standard128 => 499,
    }
}

/// Standard deviation of the uniform distribution on `[-h + 1, h]` (`2h` values).
pub fn blinder_sigma(half_width: u64) -> f64 {
    let span = 2.0 * half_width as f64;
    ((span * span - 1.0) / 12.0).sqrt()
}

fn log2_delta(b: u32) -> f64 {
    let b = b as f64;
    let pi = core::f64::consts::PI;
    let e = core::f64::consts::E;
    (((pi * b).ln() / b + (b / (2.0 * pi * e)).ln()) / (2.0 * (b - 1.0))) / core::f64::consts::LN_2
}

/// `true` iff BKZ-`b` breaks normal-form LWE (`n` secret coefficients, at most `m` samples,
/// `q = p61`, per-coefficient standard deviation `sigma`) by primal uSVP or the dual distinguisher.
fn attack_succeeds(n: usize, m: usize, sigma: f64, b: u32) -> bool {
    let ld = log2_delta(b);
    let log2_sigma = sigma.log2();
    let bf = b as f64;
    for mp in 0..=m {
        // Primal uSVP, lattice dimension n + m' + 1, volume q^{m'}.
        let d = (n + mp + 1) as f64;
        if bf <= d && log2_sigma + 0.5 * bf.log2() <= (2.0 * bf - d - 1.0) * ld + (mp as f64 / d) * LOG2_Q {
            return true;
        }
        // Dual distinguisher, lattice dimension n + m', volume q^n.
        if mp > 0 {
            let d = (n + mp) as f64;
            if bf <= d {
                let log2_l = (d - 1.0) * ld + (n as f64 / d) * LOG2_Q;
                let log2_tau = log2_l + log2_sigma - LOG2_Q;
                let tau_sq = (2.0 * log2_tau).exp2();
                let log2_eps =
                    2.0 - 2.0 * core::f64::consts::PI * core::f64::consts::PI * tau_sq / core::f64::consts::LN_2;
                if 2.0 * log2_eps >= -0.2075 * bf {
                    return true;
                }
            }
        }
    }
    false
}

/// Least BKZ blocksize (Core-SVP) breaking the knapsack-form Module-LWE instance `B_bl e` with
/// `B_bl in R^{kappa x blinders}` over `Ring71` and blinder coefficients uniform on
/// `[-half_width + 1, half_width]`; returns `0` if `blinders <= kappa` (no hiding at all) and
/// saturates at `cap`.
pub fn mlwe_core_svp_beta(kappa: usize, blinders: usize, half_width: u64, cap: u32) -> u32 {
    if blinders <= kappa || half_width == 0 {
        return 0;
    }
    let n = (blinders - kappa) * DEG71;
    let m = kappa * DEG71;
    let sigma = blinder_sigma(half_width);
    (MIN_BLOCKSIZE..cap).find(|&b| attack_succeeds(n, m, sigma, b)).unwrap_or(cap)
}

/// `true` iff no blocksize below `tier`'s threshold breaks the instance.
pub fn mlwe_hiding_meets_tier(kappa: usize, blinders: usize, half_width: u64, tier: SecurityTier) -> bool {
    let thr = mlwe_hiding_min_blocksize(tier);
    mlwe_core_svp_beta(kappa, blinders, half_width, thr) >= thr
}

/// Least number of `Ring71` blinders `k > kappa` with coefficients uniform on
/// `[-half_width + 1, half_width]` making a rank-`kappa` Ajtai commitment Module-LWE hiding at
/// `tier` (memoized per `(kappa, half_width, tier)`).
pub fn mlwe_hiding_min_blinders(kappa: usize, half_width: u64, tier: SecurityTier) -> usize {
    static CACHE: OnceLock<Mutex<HashMap<(usize, u64, SecurityTier), usize>>> = OnceLock::new();
    let cache = CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Some(&k) = cache.lock().unwrap().get(&(kappa, half_width, tier)) {
        return k;
    }
    let mut k = kappa + 1;
    while !mlwe_hiding_meets_tier(kappa, k, half_width, tier) {
        k += 1;
    }
    cache.lock().unwrap().insert((kappa, half_width, tier), k);
    k
}

/// Module-LWE hiding sizing for a rank-`kappa` `Ring71` Ajtai commitment at `tier`: returns
/// `(blinders, half_width)` minimizing the blinders' squared-norm contribution
/// `70 * blinders * half_width^2` over power-of-two half widths `2^0 .. 2^12` (ties: fewer rings).
pub fn mlwe_hiding_rank_and_noise(kappa: usize, tier: SecurityTier) -> (usize, u64) {
    let mut best: Option<(u128, usize, u64)> = None;
    for e in 0..=12u32 {
        let hw = 1u64 << e;
        let k = mlwe_hiding_min_blinders(kappa, hw, tier);
        let cost = (k as u128) * (DEG71 as u128) * (hw as u128) * (hw as u128);
        if best.is_none_or(|(c, bk, _)| (cost, k) < (c, bk)) {
            best = Some((cost, k, hw));
        }
    }
    let (_, k, hw) = best.expect("non-empty range");
    (k, hw)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mlwe_hiding_legacy_two_kappa_blinders_are_lll_breakable() {
        // The retired `2 * kappa` sizing: dimension `70 kappa` secret, `+-16`-class noise mod p61.
        for kappa in 2..=4usize {
            let b = mlwe_core_svp_beta(kappa, 2 * kappa, 16, 1000);
            assert!(b < 100, "kappa={kappa}: legacy 2*kappa blinders unexpectedly reach b={b}");
        }
    }

    #[test]
    fn mlwe_hiding_min_blinders_meets_both_tiers_and_is_tight() {
        for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
            let thr = mlwe_hiding_min_blocksize(tier);
            for kappa in 1..=8usize {
                for hw in [1u64, 16, 128, 1024] {
                    let k = mlwe_hiding_min_blinders(kappa, hw, tier);
                    let b = mlwe_core_svp_beta(kappa, k, hw, 2000);
                    assert!(b >= thr, "tier={tier:?} kappa={kappa} hw={hw} k={k}: b={b} < {thr}");
                    assert!(0.292 * b as f64 >= if tier == SecurityTier::Everyday80 { 90.0 } else { 140.0 });
                    assert!(0.257 * b as f64 >= if tier == SecurityTier::Everyday80 { 80.0 } else { 128.0 });
                    let b_less = mlwe_core_svp_beta(kappa, k - 1, hw, thr);
                    assert!(b_less < thr, "tier={tier:?} kappa={kappa} hw={hw}: k={k} not minimal");
                }
            }
        }
    }

    #[test]
    fn mlwe_hiding_rank_and_noise_is_consistent() {
        for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
            for kappa in 1..=6usize {
                let (k, hw) = mlwe_hiding_rank_and_noise(kappa, tier);
                assert!(mlwe_hiding_meets_tier(kappa, k, hw, tier));
            }
        }
    }
}
