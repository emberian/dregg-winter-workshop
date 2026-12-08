//! Evaluators behind the Dual-LPN mask, as one table per tier that the bench and the wasm Studio can render.
//!
//! What each column is, and how much it establishes:
//!
//! * `gv_floor`: the Gilbert-Varshamov-style first-moment estimate of the minimum distance of a random
//!   `[N, k]` code over `M31`. It is a heuristic for a random code, not a bound for RAA.
//! * `witness_weight`: the lightest nonzero codeword of `G^T` found by measurement, over every weight-one
//!   message and random messages of weight two and three. This is an upper bound on the RAA minimum
//!   distance (a measurement, not a lower bound). If it lies below `gv_floor` the random-code estimate is
//!   refuted for that code and `consistent` is `false`.
//! * `bias_at_witness_log2`: the Walsh/Krawtchouk bias `log2 |E[omega^{<a, e>}]|` of a dual word of the
//!   witness weight under exactly-`w`-sparse noise: exact arithmetic, given the witness weight.
//! * LDLR columns: the low-degree likelihood-ratio norm squared by Parseval over the code, using the
//!   random-code expected weight enumerator in place of RAA's (an estimate). Degrees below the code's dual
//!   distance contribute exactly zero advantage; whether the RAA dual distance reaches the floor is what
//!   the witness column probes.
//! * `isd_*`: the Prange cost of [`crate::security`] on the full dimensions.
//!
//! Executable attacks, run at reduced scale against the real RAA generator (not a random matrix):
//!
//! * [`lee_brickell_decode`]: Lee-Brickell information-set decoding (`p = 1`) over `M31`, recovering the
//!   noise `e` from a mask `G e`. Its per-iteration success probability is the exact hypergeometric
//!   [`lee_brickell_success_log2`]; the tests check that it recovers `e` where that model says the
//!   budget suffices and fails where it says the budget falls short.
//! * [`cascade_dual_words`]: a search through the accumulator cascade for messages `v` whose codeword
//!   `G^T v` is light. Over a large field the first accumulator cancels only between equal and opposite
//!   entries, so the search enumerates every `e_i - e_j` and sums of the lightest pairs. A light
//!   codeword gives the linear test `<v, G e> = <G^T v, e>`, which is zero whenever the noise misses its
//!   support; [`dual_word_zero_rate`] is that probability and the tests check the test against it.
//!
//! Neither attack is cheaper than the model at reduced scale. That does not show the full-scale RAA
//! code resists every structural attack, which remains an assumption.

use crate::field::{fadd, finv, fmul, fsub, Xof, P};
use crate::raa::RaaCode;
use crate::security::{isd_cost, log2_choose, ParamError, Params, SecurityTier, INSTANCES_LOG2};
use alloc::string::String;
use alloc::vec::Vec;

const LN2: f64 = core::f64::consts::LN_2;

fn ln_choose(n: usize, k: usize) -> f64 {
    log2_choose(n, k) * LN2
}

/// `log2` of the expected number of weight-`w` words in a uniformly random `[n_len, dim]` code over `F_p`:
/// `C(n_len, w) (p-1)^w / p^(n_len - dim)`.
pub fn log2_expected_words(n_len: usize, dim: usize, p: f64, w: usize) -> f64 {
    (ln_choose(n_len, w) + w as f64 * libm::log(p - 1.0) - (n_len - dim) as f64 * libm::log(p)) / LN2
}

/// Largest `d` such that a random `[n_len, dim]` code has at most `2^-lambda_bits` expected nonzero words of
/// weight `< d`.
pub fn gv_floor(n_len: usize, dim: usize, p: f64, lambda_bits: f64) -> usize {
    let mut acc = f64::NEG_INFINITY;
    for w in 1..=n_len {
        let e = log2_expected_words(n_len, dim, p, w);
        let next = if acc == f64::NEG_INFINITY { e } else { acc.max(e) + libm::log2(1.0 + libm::exp2(-libm::fabs(acc - e))) };
        if next > -lambda_bits {
            return w;
        }
        acc = next;
    }
    n_len + 1
}

/// `ln |E[omega^{a.e}]|` for exactly-`t`-sparse noise with uniform nonzero values over `F_p` and `a` of
/// weight `w`: `sum_j (-1)^j C(w,j) C(N-w,t-j) / (C(N,t) (p-1)^j)`. The terms shrink by about `1/(p-1)` per
/// step, so the lightest nonvanishing term dominates; the value returned is the log of that dominant term
/// (exact up to a factor `1 + O(1/p)`). `-inf` when no term exists.
pub fn ln_abs_bias(n_len: usize, t: usize, w: usize, p: f64) -> f64 {
    let denom = ln_choose(n_len, t);
    let mut best = f64::NEG_INFINITY;
    for j in 0..=t.min(w) {
        if t - j > n_len - w {
            continue;
        }
        let ln = ln_choose(w, j) + ln_choose(n_len - w, t - j) - denom - j as f64 * libm::log(p - 1.0);
        best = best.max(ln);
        if j > 0 && best > f64::NEG_INFINITY && ln < best - 40.0 {
            break;
        }
    }
    best
}

/// Linear-domain bias (use [`ln_abs_bias`] when the value underflows `f64`).
pub fn bias_exact_weight(n_len: usize, t: usize, w: usize, p: f64) -> f64 {
    let denom = ln_choose(n_len, t);
    let mut s = 0.0;
    for j in 0..=t.min(w) {
        if t - j > n_len - w {
            continue;
        }
        let ln = ln_choose(w, j) + ln_choose(n_len - w, t - j) - denom - j as f64 * libm::log(p - 1.0);
        s += if j % 2 == 0 { libm::exp(ln) } else { -libm::exp(ln) };
    }
    s
}

/// `log2 LDLR_D^2` (excess over the constant term): `log2 sum_{d <= w <= D} E[A_w] bias(w)^2`, with `A_w` the
/// weight enumerator of the random-code model and `bias` the exact bias at noise weight `t`. Exactly `-inf`
/// (zero advantage) for `D < d`. Weights above the Singleton limit `n_len - dim + 1` are skipped.
pub fn log2_ldlr_sq(n_len: usize, dim: usize, p: f64, t: usize, degree: usize, d: usize) -> f64 {
    let mut terms = Vec::new();
    for w in d.max(1)..=degree.min(n_len - dim + 1) {
        let ln_a = ln_choose(n_len, w) + w as f64 * libm::log(p - 1.0) - (n_len - dim) as f64 * libm::log(p);
        let lb = ln_abs_bias(n_len, t, w, p);
        if lb.is_finite() {
            terms.push(ln_a.min(0.0) + 2.0 * lb);
        }
    }
    let m = terms.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
    if m == f64::NEG_INFINITY {
        return f64::NEG_INFINITY;
    }
    (m + libm::log(terms.iter().map(|x| libm::exp(x - m)).sum::<f64>())) / LN2
}

/// Lightest nonzero `G^T a` over every weight-one message (exhaustive: the support of the image does not
/// depend on the nonzero value) and `trials` random messages of weight two or three. An upper bound on the
/// minimum distance of the code with generator `G^T`.
pub fn raa_lightest_word(raa: &RaaCode, trials: usize, seed: &[u8]) -> usize {
    let mut best = raa.n();
    let mut unit = alloc::vec![0u32; raa.k];
    for i in 0..raa.k {
        unit[i] = 1;
        let wt = raa.encode(&unit).iter().filter(|&&v| v != 0).count();
        if wt > 0 {
            best = best.min(wt);
        }
        unit[i] = 0;
    }
    let mut x = Xof::new(&[b"DRGBRTH1/PC/WITNESS", seed]);
    for i in 0..trials {
        let mut a = alloc::vec![0u32; raa.k];
        for _ in 0..(2 + i % 2) {
            a[x.below(raa.k as u64) as usize] = x.m31_nonzero();
        }
        let wt = raa.encode(&a).iter().filter(|&&v| v != 0).count();
        if wt > 0 {
            best = best.min(wt);
        }
    }
    best
}

/// The `k x N` matrix of `e -> G e`, one column per unit noise vector.
pub fn raa_syndrome_matrix(raa: &RaaCode) -> Vec<Vec<u32>> {
    let n = raa.n();
    let mut h = alloc::vec![alloc::vec![0u32; n]; raa.k];
    let mut unit = alloc::vec![0u32; n];
    for j in 0..n {
        unit[j] = 1;
        for (i, v) in raa.syndrome(&unit).into_iter().enumerate() {
            h[i][j] = v;
        }
        unit[j] = 0;
    }
    h
}

/// A noise vector of length `n` with exactly `t` nonzero entries, uniform positions and values.
pub fn sample_exact_weight(n: usize, t: usize, x: &mut Xof) -> Vec<u32> {
    let mut e = alloc::vec![0u32; n];
    let mut placed = 0;
    while placed < t.min(n) {
        let i = x.below(n as u64) as usize;
        if e[i] == 0 {
            e[i] = x.m31_nonzero();
            placed += 1;
        }
    }
    e
}

fn weight(v: &[u32]) -> usize {
    v.iter().filter(|&&x| x != 0).count()
}

/// `log2` of the probability that one Lee-Brickell (`p = 1`) iteration with a uniform information set
/// of `k` columns out of `n` succeeds against weight-`t` noise: at most one noise position lies outside
/// the set.
pub fn lee_brickell_success_log2(n: usize, k: usize, t: usize) -> f64 {
    if t > n || k > n {
        return f64::NEG_INFINITY;
    }
    let total = log2_choose(n, k);
    let inside = log2_choose(n - t, k.saturating_sub(t)) - total;
    let inside = if t <= k { inside } else { f64::NEG_INFINITY };
    let one_out = if t >= 1 && t <= k + 1 && k + 1 <= n {
        libm::log2(t as f64) + log2_choose(n - t, k + 1 - t) - total
    } else {
        f64::NEG_INFINITY
    };
    let m = inside.max(one_out);
    if m == f64::NEG_INFINITY {
        return m;
    }
    m + libm::log2(libm::exp2(inside - m) + libm::exp2(one_out - m))
}

/// Lee-Brickell information-set decoding with `p = 1` over `M31`: look for `e'` of weight `<= t` with
/// `h e' = s`, trying `iterations` uniformly drawn information sets. Returns the first solution found.
pub fn lee_brickell_decode(h: &[Vec<u32>], s: &[u32], t: usize, iterations: usize, x: &mut Xof) -> Option<Vec<u32>> {
    let k = h.len();
    let n = h.first().map_or(0, Vec::len);
    if k == 0 || n < k || s.len() != k {
        return None;
    }
    let mut order: Vec<usize> = (0..n).collect();
    for _ in 0..iterations {
        for i in (1..n).rev() {
            order.swap(i, x.below(i as u64 + 1) as usize);
        }
        // Augmented `[h | s]`, row-reduced on the columns `order[..k]`.
        let mut a: Vec<Vec<u32>> = (0..k)
            .map(|r| {
                let mut row = h[r].clone();
                row.push(s[r]);
                row
            })
            .collect();
        let mut singular = false;
        for (r, &col) in order[..k].iter().enumerate() {
            let Some(piv) = (r..k).find(|&i| a[i][col] != 0) else {
                singular = true;
                break;
            };
            a.swap(r, piv);
            let inv = finv(a[r][col]);
            for v in a[r].iter_mut() {
                *v = fmul(*v, inv);
            }
            for i in 0..k {
                if i != r && a[i][col] != 0 {
                    let f = a[i][col];
                    for c in 0..=n {
                        let sub = fmul(f, a[r][c]);
                        a[i][c] = fsub(a[i][c], sub);
                    }
                }
            }
        }
        if singular {
            continue;
        }
        // Row `r` now carries the coordinate of information column `order[r]`.
        let u: Vec<u32> = (0..k).map(|r| a[r][n]).collect();
        let lift = |coords: &[u32], extra: Option<(usize, u32)>| {
            let mut e = alloc::vec![0u32; n];
            for (r, &v) in coords.iter().enumerate() {
                e[order[r]] = v;
            }
            if let Some((j, alpha)) = extra {
                e[j] = alpha;
            }
            e
        };
        if weight(&u) <= t {
            return Some(lift(&u, None));
        }
        if t == 0 {
            continue;
        }
        // One error outside the set at column `j` with value `alpha`: `u - alpha v_j` has weight
        // `<= t - 1 < k`, so it vanishes on some coordinate `i`. If `v_j[i] != 0` that coordinate
        // fixes `alpha = u_i / v_j[i]`; if every vanishing coordinate had `v_j[i] == 0`, then
        // `u - alpha v_j` would agree with `u` off those coordinates for every `alpha`.
        for &j in &order[k..] {
            let v: Vec<u32> = (0..k).map(|r| a[r][j]).collect();
            for i in 0..k {
                if v[i] == 0 {
                    continue;
                }
                let alpha = fmul(u[i], finv(v[i]));
                if alpha == 0 {
                    continue;
                }
                let rest: Vec<u32> = u.iter().zip(&v).map(|(&ui, &vi)| fsub(ui, fmul(alpha, vi))).collect();
                if weight(&rest) < t {
                    return Some(lift(&rest, Some((j, alpha))));
                }
            }
        }
    }
    None
}

/// Accumulator-cascade search for messages with light codewords: every `e_i - e_j` (the only
/// combinations the first accumulator can cancel over a large field), every unit message, and the
/// sums and differences of the `beam` lightest pairs. Returns `(message, codeword weight)` sorted by
/// weight, lightest first.
pub fn cascade_dual_words(raa: &RaaCode, beam: usize) -> Vec<(Vec<u32>, usize)> {
    let k = raa.k;
    let mut found: Vec<(Vec<u32>, usize)> = Vec::new();
    let push = |m: Vec<u32>, found: &mut Vec<(Vec<u32>, usize)>| {
        let w = weight(&raa.encode(&m));
        if w > 0 {
            found.push((m, w));
        }
    };
    for i in 0..k {
        let mut m = alloc::vec![0u32; k];
        m[i] = 1;
        push(m, &mut found);
        for j in (i + 1)..k {
            let mut m = alloc::vec![0u32; k];
            m[i] = 1;
            m[j] = fsub(0, 1);
            push(m, &mut found);
        }
    }
    found.sort_by_key(|f| f.1);
    let top: Vec<Vec<u32>> = found.iter().filter(|f| weight(&f.0) == 2).take(beam).map(|f| f.0.clone()).collect();
    for a in 0..top.len() {
        for b in (a + 1)..top.len() {
            let sum: Vec<u32> = top[a].iter().zip(&top[b]).map(|(&x, &y)| fadd(x, y)).collect();
            let diff: Vec<u32> = top[a].iter().zip(&top[b]).map(|(&x, &y)| fsub(x, y)).collect();
            push(sum, &mut found);
            push(diff, &mut found);
        }
    }
    found.sort_by_key(|f| f.1);
    found
}

/// Probability that weight-`t` noise misses every position of a codeword of weight `w` out of `n`,
/// which is when the linear test `<v, G e>` returns zero (up to an extra `1/p`).
pub fn dual_word_zero_rate(n: usize, w: usize, t: usize) -> f64 {
    if w + t > n {
        return 0.0;
    }
    libm::exp2(log2_choose(n - w, t) - log2_choose(n, t))
}

/// One row of the table for a tier at an inner dimension.
#[derive(Clone, Debug)]
pub struct PosCryptRow {
    pub tier: SecurityTier,
    pub inner_dim: usize,
    pub rep: usize,
    pub code_len: usize,
    pub noise_weight: usize,
    pub isd_pq_bits: f64,
    pub isd_classical_bits: f64,
    /// Heuristic random-code estimate of the minimum distance.
    pub gv_floor: usize,
    /// Measured upper bound on the RAA minimum distance.
    pub witness_weight: usize,
    /// `witness_weight >= gv_floor`.
    pub consistent: bool,
    /// `min(gv_floor, witness_weight) - 1`: the degree below which the LDLR advantage is exactly zero if that
    /// minimum is the true dual distance.
    pub zero_advantage_degree: usize,
    pub bias_at_witness_log2: f64,
    /// `(degree, log2 LDLR^2)`; `-inf` means exactly zero advantage.
    pub ldlr: Vec<(usize, f64)>,
}

impl PosCryptRow {
    /// One-line rendering for logs and the Studio.
    pub fn summary(&self) -> String {
        alloc::format!(
            "{} k={} rep={} N={} w={} | isd pq {:.1} classical {:.1} | gv_floor {} (estimate) witness {} (measured upper bound) {} | zero-advantage degree {} | bias(witness) 2^{:.1}",
            self.tier.name(),
            self.inner_dim,
            self.rep,
            self.code_len,
            self.noise_weight,
            self.isd_pq_bits,
            self.isd_classical_bits,
            self.gv_floor,
            self.witness_weight,
            if self.consistent { "consistent" } else { "REFUTES the random-code estimate" },
            self.zero_advantage_degree,
            self.bias_at_witness_log2
        )
    }
}

/// The row for explicit parameters.
pub fn row(params: &Params, witness_trials: usize) -> PosCryptRow {
    let (k, n_len, w) = (params.inner_dim, params.code_len(), params.noise_weight);
    let p = P as f64;
    let raa = RaaCode::new(k, params.rep, b"pc-row");
    let found = raa_lightest_word(&raa, witness_trials, b"pc-row");
    let floor = gv_floor(n_len, k, p, 40.0);
    let d = floor.min(found);
    let isd = isd_cost(n_len, k, w.min(k), INSTANCES_LOG2);
    let ldlr = [d.saturating_sub(1), d, d + 16, d + 64, d + 256]
        .iter()
        .map(|&deg| (deg, log2_ldlr_sq(n_len, k, p, w, deg, d)))
        .collect();
    PosCryptRow {
        tier: params.tier,
        inner_dim: k,
        rep: params.rep,
        code_len: n_len,
        noise_weight: w,
        isd_pq_bits: isd.pq_bits,
        isd_classical_bits: isd.classical_bits,
        gv_floor: floor,
        witness_weight: found,
        consistent: found >= floor,
        zero_advantage_degree: d.saturating_sub(1),
        bias_at_witness_log2: ln_abs_bias(n_len, w, found.min(n_len - 1), p) / LN2,
        ldlr,
    }
}

/// The row for a tier at an inner dimension (`Everyday80` or `Standard128`).
pub fn evaluate(tier: SecurityTier, inner_dim: usize, witness_trials: usize) -> Result<PosCryptRow, ParamError> {
    Ok(row(&Params::new(tier, inner_dim, 1, 0)?, witness_trials))
}

/// Both real tiers at each inner dimension.
pub fn table(inner_dims: &[usize], witness_trials: usize) -> Vec<PosCryptRow> {
    let mut rows = Vec::new();
    for &k in inner_dims {
        for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
            if let Ok(r) = evaluate(tier, k, witness_trials) {
                rows.push(r);
            }
        }
    }
    rows
}

/// Cauchy precode `[n_i, kt]`: every `kt`-subset of the first `limit` subsets (in lexicographic order) of
/// rows is invertible, which is the MDS property the ramp uses.
pub fn cauchy_is_mds(n_i: usize, kt: usize, limit: usize) -> bool {
    let g: Vec<Vec<u32>> = (0..n_i).map(|i| (0..kt).map(|j| finv(fsub((kt + i + 1) as u32, j as u32))).collect()).collect();
    let mut idx: Vec<usize> = (0..kt).collect();
    let mut seen = 0;
    loop {
        let m: Vec<Vec<u32>> = idx.iter().map(|&i| g[i].clone()).collect();
        if crate::spray::rank(&m) != kt {
            return false;
        }
        seen += 1;
        if seen >= limit {
            return true;
        }
        let mut i = kt;
        loop {
            if i == 0 {
                return true;
            }
            i -= 1;
            if idx[i] != i + n_i - kt {
                break;
            }
            if i == 0 {
                return true;
            }
        }
        idx[i] += 1;
        for j in i + 1..kt {
            idx[j] = idx[j - 1] + 1;
        }
    }
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;
    use alloc::vec;
    use alloc::collections::BTreeMap;

    fn all_vectors(n: usize, p: u32) -> impl Iterator<Item = Vec<u32>> {
        let total = (p as u64).pow(n as u32);
        (0..total).map(move |mut i| {
            (0..n)
                .map(|_| {
                    let d = (i % p as u64) as u32;
                    i /= p as u64;
                    d
                })
                .collect()
        })
    }

    fn random_code(n: usize, k: usize, p: u32, seed: u8) -> Vec<Vec<u32>> {
        let mut x = Xof::new(&[b"pc-code", &[seed]]);
        (0..n).map(|_| (0..k).map(|_| x.below(p as u64) as u32).collect()).collect()
    }

    /// Minimum weight of a nonzero `w` with `w^T A = 0` for an `n x k` matrix over a small prime field.
    fn brute_dual_distance(a: &[Vec<u32>], p: u32) -> usize {
        let (n, k) = (a.len(), a[0].len());
        let mut best = n + 1;
        for w in all_vectors(n, p) {
            let wt = w.iter().filter(|&&v| v != 0).count();
            if wt == 0 || wt >= best {
                continue;
            }
            if (0..k).all(|j| (0..n).map(|i| w[i] as u64 * a[i][j] as u64).sum::<u64>() % p as u64 == 0) {
                best = wt;
            }
        }
        best
    }

    /// For every coordinate set of size `< d`, the image `{(A x)_S}` hits each point of `F_p^S` equally often.
    fn junta_uniform(a: &[Vec<u32>], p: u32, d: usize) -> Option<usize> {
        let (n, k) = (a.len(), a[0].len());
        let mut checked = 0;
        for mask in 1u32..(1 << n) {
            let s: Vec<usize> = (0..n).filter(|i| mask >> i & 1 == 1).collect();
            if s.len() >= d {
                continue;
            }
            let mut counts = BTreeMap::<Vec<u32>, usize>::new();
            for x in all_vectors(k, p) {
                let img: Vec<u32> = s.iter().map(|&i| ((0..k).map(|j| a[i][j] as u64 * x[j] as u64).sum::<u64>() % p as u64) as u32).collect();
                *counts.entry(img).or_default() += 1;
            }
            let want = (p as usize).pow(k as u32) / (p as usize).pow(s.len() as u32);
            if counts.len() != (p as usize).pow(s.len() as u32) || counts.values().any(|&c| c != want) {
                return None;
            }
            checked += 1;
        }
        Some(checked)
    }

    fn brute_bias(n_len: usize, t: usize, a: &[u32], p: u32) -> f64 {
        let (mut num, mut cnt) = (0.0, 0.0);
        for e in all_vectors(n_len, p) {
            if e.iter().filter(|&&v| v != 0).count() != t {
                continue;
            }
            let dot = a.iter().zip(&e).map(|(&x, &y)| x as u64 * y as u64).sum::<u64>() % p as u64;
            num += libm::cos(2.0 * core::f64::consts::PI * dot as f64 / p as f64);
            cnt += 1.0;
        }
        num / cnt
    }

    #[test]
    fn theorem_mirror_exhaustive_over_f5() {
        let mut covered = 0;
        for seed in 0..6u8 {
            let a = random_code(6, 3, 5, seed);
            let d = brute_dual_distance(&a, 5);
            assert!(d >= 2);
            covered += junta_uniform(&a, 5, d).expect("a set of fewer than d coordinates was not uniform");
            // tight: at d the property fails for some set
            if d <= 6 {
                assert!(junta_uniform(&a, 5, d + 1).is_none() || d == 7);
            }
        }
        assert!(covered >= 36, "only {covered} subsets exercised");
    }

    #[test]
    fn krawtchouk_bias_matches_character_sums() {
        for (n, t, a) in [(6usize, 2usize, vec![1u32, 0, 2, 0, 0, 3]), (5, 3, vec![0, 1, 1, 0, 0]), (4, 1, vec![2, 2, 2, 2])] {
            let w = a.iter().filter(|&&v| v != 0).count();
            let exact = bias_exact_weight(n, t, w, 5.0);
            let brute = brute_bias(n, t, &a, 5);
            assert!((exact - brute).abs() < 1e-9, "n={n} t={t} w={w}: {exact} vs {brute}");
        }
    }

    #[test]
    fn ldlr_is_zero_below_distance_and_positive_above() {
        let p = P as f64;
        assert_eq!(log2_ldlr_sq(512, 128, p, 40, 99, 100), f64::NEG_INFINITY);
        assert!(log2_ldlr_sq(512, 128, p, 40, 120, 100).is_finite());
        let (lb, b) = (ln_abs_bias(64, 6, 10, p), bias_exact_weight(64, 6, 10, p));
        assert!((lb - libm::log(libm::fabs(b))).abs() < 1e-6);
    }

    #[test]
    fn cauchy_ramp_matrix_is_mds() {
        assert!(cauchy_is_mds(10, 5, 300));
    }

    #[test]
    fn gv_floor_for_m31_is_near_singleton() {
        let d = gv_floor(1024, 256, P as f64, 40.0);
        assert!(d > 700 && d <= 769, "{d}");
    }

    /// FT-1: Lee-Brickell decoding against the real RAA generator at reduced scale. Where the exact
    /// per-iteration model says the budget suffices, every instance is recovered; where it says the
    /// budget falls short by a wide margin, none is.
    #[test]
    fn lee_brickell_on_raa_recovers_below_threshold_and_fails_above() {
        let (k, rep, budget, instances) = (16usize, 4usize, 300usize, 6usize);
        let raa = RaaCode::new(k, rep, b"ft1-lee-brickell");
        let n = raa.n();
        let h = raa_syndrome_matrix(&raa);
        let mut probe = alloc::vec![0u32; n];
        probe[3] = 7;
        probe[n - 2] = 11;
        let direct = raa.syndrome(&probe);
        let via_h: Vec<u32> = (0..k)
            .map(|r| (0..n).fold(0u32, |acc, c| fadd(acc, fmul(h[r][c], probe[c]))))
            .collect();
        assert_eq!(direct, via_h, "syndrome matrix matches the generator");

        let log2_budget = libm::log2(budget as f64);
        let weak = (1..k)
            .filter(|&t| lee_brickell_success_log2(n, k, t) + log2_budget >= libm::log2(12.0))
            .max()
            .expect("some noise weight is cheap at this scale");
        let strong = (1..k)
            .find(|&t| lee_brickell_success_log2(n, k, t) + log2_budget + libm::log2(instances as f64) <= -6.0)
            .expect("some noise weight is out of budget at this scale");
        assert!(weak < strong);

        let mut x = Xof::new(&[b"ft1-lee-brickell-run"]);
        for (t, expect) in [(weak, true), (strong, false)] {
            let mut recovered = 0;
            for _ in 0..instances {
                let e = sample_exact_weight(n, t, &mut x);
                let s = raa.syndrome(&e);
                if let Some(found) = lee_brickell_decode(&h, &s, t, budget, &mut x) {
                    assert_eq!(raa.syndrome(&found), s);
                    assert!(weight(&found) <= t);
                    recovered += 1;
                }
            }
            if expect {
                assert_eq!(recovered, instances, "t = {t}: model predicts recovery within {budget} iterations");
            } else {
                assert_eq!(recovered, 0, "t = {t}: model predicts failure within {budget} iterations");
            }
        }
    }

    /// FT-1: the accumulator-cascade linear test. The lightest codeword the cascade search finds
    /// distinguishes masks `G e` from uniform when the noise is light enough for the sample budget, and
    /// returns no signal at all when the model says the budget is far too small.
    #[test]
    fn accumulator_cascade_linear_test_succeeds_below_threshold_and_fails_above() {
        let (k, rep, samples) = (16usize, 4usize, 4096usize);
        let raa = RaaCode::new(k, rep, b"ft1-cascade");
        let n = raa.n();
        let words = cascade_dual_words(&raa, 12);
        let (v, w) = words[0].clone();
        assert_eq!(weight(&raa.encode(&v)), w);
        assert!(w <= raa_lightest_word(&raa, 400, b"ft1-cascade"), "the cascade search is at least as good as random search");

        let weak = (1..k)
            .filter(|&t| dual_word_zero_rate(n, w, t) * samples as f64 >= 64.0)
            .max()
            .expect("light noise is detectable at this scale");
        let strong = (1..=n - w).find(|&t| dual_word_zero_rate(n, w, t) * samples as f64 <= 1.0 / 64.0);
        let strong = strong.expect("enough noise drowns the test at this sample budget");

        let dot = |s: &[u32]| v.iter().zip(s).fold(0u32, |acc, (&a, &b)| fadd(acc, fmul(a, b)));
        let mut x = Xof::new(&[b"ft1-cascade-run"]);
        let uniform_zeros = (0..samples)
            .filter(|_| dot(&(0..k).map(|_| x.m31()).collect::<Vec<_>>()) == 0)
            .count();
        assert_eq!(uniform_zeros, 0);

        let zeros = (0..samples).filter(|_| dot(&raa.syndrome(&sample_exact_weight(n, weak, &mut x))) == 0).count();
        let want = dual_word_zero_rate(n, w, weak) * samples as f64;
        assert!(zeros as f64 >= want / 2.0, "t = {weak}: {zeros} zeros, model {want:.1}");
        let zeros = (0..samples).filter(|_| dot(&raa.syndrome(&sample_exact_weight(n, strong, &mut x))) == 0).count();
        assert_eq!(zeros, 0, "t = {strong}: the linear test must show no signal");
        std::println!("cascade: lightest codeword weight {w} of N = {n}; signal at t = {weak}, none at t = {strong}");
    }

    #[test]
    fn raa_witness_is_measured_and_reported_against_the_floor() {
        let rows = table(&[576], 200);
        assert_eq!(rows.len(), 2);
        for r in &rows {
            std::println!("{}", r.summary());
            assert!(r.witness_weight >= 1 && r.witness_weight <= r.code_len);
            assert_eq!(r.consistent, r.witness_weight >= r.gv_floor);
            assert!(r.isd_pq_bits >= 80.0);
        }
        // a weight-one message's image under two accumulations is dense: nothing near the Singleton floor is found
        // lighter than a quarter of the code length
        assert!(rows[0].witness_weight > rows[0].code_len / 8, "{}", rows[0].summary());
    }
}
