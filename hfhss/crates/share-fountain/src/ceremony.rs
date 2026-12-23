// SPDX-License-Identifier: AGPL-3.0-or-later
//! Preprocessing from many dealers over `M61`.
//! 1. [`ScrapeChecker`]: dual Reed-Solomon codeword check, false accept probability `1 / M61`.
//! 2. [`MuQuotientScrape`]: one check that `deg f_d <= d`, `deg f_2d <= 2d` and the two agree on every slot
//!    (`mu(X) | f_2d(X) - f_d(X)`). Dealers that fail it are dropped and a Cauchy matrix extracts from the rest.
//! 3. Damgard's square-root method for packed random bits (`M61 = 3 mod 4`, so `sqrt(a) = a^(2^59)`).
//! 4. Virtual shares for stake: a knapsack bound on how many of `W` virtual shares a coalition holding a given
//!    fraction of the stake can control, which is the privacy threshold to use.

use crate::packed_pss::{
    barycentric_weights_mod, commit_dealer_double_shares, commit_share_vec, derive_scrape_dual_coeffs,
    m61_batch_inv, m61_dot, m61_sqrt, m61_sub, DecodeError, PssContext, M61,
};
use crate::simd_m61::{
    m61_add_const_inplace, m61_dot_diff, m61_horner_eval_multi, m61_matvec_flat, m61_mul_scalar_inplace,
    m61_mul_slice, m61_sq_acc_assign,
};

// =========================================================================================================
// 1. SCRAPE checks of dealt sharings
// =========================================================================================================

/// Precomputed `SCRAPE` dual Reed-Solomon checker over `F_M61` for code length `N` and max degree `D`.
///
/// A vector `y[0..N]` lies on a polynomial of degree `<= D` iff `<v_perp, y> == 0` where
/// `v_perp[j] = bary[j] * g(alpha_j)` for `deg(g) <= N - D - 2` (false-accept prob `<= 2^-61`).
///
/// The coefficients of `g` come from a Fiat-Shamir transcript that binds `(N, deg, l)` and a commitment to every
/// dealer's share vector, so no dealer can fit its errors to `g`.
#[derive(Clone, Debug)]
pub struct ScrapeChecker {
    pub n: usize,
    pub deg: usize,
    pub v_perp: Vec<u64>,
    pub transcript_digest: [u8; 32],
}

impl ScrapeChecker {
    /// Construct a Fiat-Shamir `SCRAPE` checker from precomputed BLAKE3 share commitments.
    pub fn from_commitments(
        alphas: &[u64],
        bary: &[u64],
        deg: usize,
        l: usize,
        sub_domain: &[u8],
        commitments: &[[u8; 32]],
    ) -> Self {
        let n = alphas.len();
        assert_eq!(n, bary.len());
        assert!(deg + 1 < n, "SCRAPE requires deg + 1 < N (got deg={deg}, N={n})");
        assert!(!commitments.is_empty(), "Fiat-Shamir SCRAPE must bind at least one share commitment");
        let dual_deg = n - deg - 2;
        let (g_coeffs, transcript_digest) =
            derive_scrape_dual_coeffs(sub_domain, n, deg, l, commitments, dual_deg);
        let mut v_perp = vec![0u64; n];
        m61_horner_eval_multi(&g_coeffs, alphas, Some(bary), &mut v_perp);
        Self {
            n,
            deg,
            v_perp,
            transcript_digest,
        }
    }

    /// Construct a Fiat-Shamir `SCRAPE` checker binding all share vectors in `dealer_shares`.
    pub fn for_batch(ctx: &PssContext, deg: usize, dealer_shares: &[Vec<u64>]) -> Self {
        assert_eq!(ctx.q, M61);
        let commitments: Vec<[u8; 32]> = dealer_shares.iter().map(|s| commit_share_vec(s)).collect();
        Self::from_commitments(&ctx.alphas, &ctx.alpha_bary, deg, ctx.l, b"/single-batch", &commitments)
    }

    /// Construct a Fiat-Shamir `SCRAPE` checker binding a single share vector `shares`.
    pub fn for_single(ctx: &PssContext, deg: usize, shares: &[u64]) -> Self {
        assert_eq!(ctx.q, M61);
        let commit = commit_share_vec(shares);
        Self::from_commitments(&ctx.alphas, &ctx.alpha_bary, deg, ctx.l, b"/single", &[commit])
    }

    /// Whether `shares` are `N` canonical words with `<v_perp, shares> == 0`.
    #[inline]
    pub fn check(&self, shares: &[u64]) -> bool {
        shares.len() == self.n && shares.iter().all(|&v| v < M61) && m61_dot(&self.v_perp, shares) == 0
    }
}

/// Checks a double sharing `(f_d, f_2d)`: both degrees, and that the two carry the same secrets.
///
/// Two separate degree checks miss a dealer whose polynomials have the right degrees and different secrets.
/// `SCRAPE(f_d, d)` together with `SCRAPE((f_2d - f_d) / mu, 2d - l)` covers `deg f_d <= d`, `deg f_2d <= 2d` and
/// `f_2d(beta_s) = f_d(beta_s)` for every `s`, each with error `1 / M61`. The transcript binds every dealer's
/// pair of share vectors.
#[derive(Clone, Debug)]
pub struct MuQuotientScrape {
    pub scrape_d: ScrapeChecker,
    pub scrape_quot: ScrapeChecker,
    pub mu_inv: Vec<u64>,
    pub dealer_commitments: Vec<[u8; 32]>,
    quot_weights: Vec<u64>,
}

impl MuQuotientScrape {
    /// Construct a Fiat-Shamir `mu`-Quotient `SCRAPE` verifier bound to all dealers' double-sharings.
    pub fn from_dealer_batch(
        ctx: &PssContext,
        dealer_sh_d: &[Vec<u64>],
        dealer_sh_2d: &[Vec<u64>],
    ) -> Self {
        assert_eq!(ctx.q, M61);
        assert_eq!(dealer_sh_d.len(), dealer_sh_2d.len());
        assert!(!dealer_sh_d.is_empty(), "dealer batch must be non-empty");
        let d2 = 2 * ctx.d;
        assert!(d2 + 1 < ctx.n, "mu-quotient SCRAPE requires 2d + 1 < N (got 2d={d2}, N={})", ctx.n);

        // Commit to all dealers' (sh_d, sh_2d) vectors before drawing any dual check weights.
        let dealer_commitments: Vec<[u8; 32]> = (0..dealer_sh_d.len())
            .map(|i| commit_dealer_double_shares(i, &dealer_sh_d[i], &dealer_sh_2d[i]))
            .collect();

        let scrape_d = ScrapeChecker::from_commitments(
            &ctx.alphas,
            &ctx.alpha_bary,
            ctx.d,
            ctx.l,
            b"/mu-d",
            &dealer_commitments,
        );
        let scrape_quot = ScrapeChecker::from_commitments(
            &ctx.alphas,
            &ctx.alpha_bary,
            d2 - ctx.l,
            ctx.l,
            b"/mu-quot",
            &dealer_commitments,
        );
        let mut quot_weights = vec![0u64; ctx.n];
        m61_mul_slice(&scrape_quot.v_perp, &ctx.mu_alpha_inv, &mut quot_weights);
        Self {
            scrape_d,
            scrape_quot,
            mu_inv: ctx.mu_alpha_inv.clone(),
            dealer_commitments,
            quot_weights,
        }
    }

    /// Verify a dealer's double sharing `(sh_d, sh_2d)` across all `N` holders. Dealers choose these words, so a
    /// share that is no canonical field element (`>= M61`) fails the dealer before it reaches the arithmetic.
    pub fn verify_dealer(&self, sh_d: &[u64], sh_2d: &[u64]) -> bool {
        let n = self.scrape_d.n;
        if sh_d.len() != n || sh_2d.len() != n || sh_d.iter().chain(sh_2d).any(|&v| v >= M61) {
            return false;
        }
        if !self.scrape_d.check(sh_d) {
            return false;
        }
        m61_dot_diff(&self.quot_weights, sh_2d, sh_d) == 0
    }
}

// =========================================================================================================
// 2. Extraction of uniform double sharings
// =========================================================================================================

/// Build an `rows x cols` Cauchy matrix `M[r][c] = 1 / (gamma_r - delta_c) mod M61`.
/// Every square submatrix is invertible (hyper-invertible).
pub fn build_cauchy_m61(rows: usize, cols: usize) -> Vec<u64> {
    let mut denoms = Vec::with_capacity(rows * cols);
    for r in 0..rows {
        let gr = (r + 1) as u64;
        for c in 0..cols {
            let dc = (rows + 1 + c) as u64;
            denoms.push(m61_sub(gr, dc));
        }
    }
    m61_batch_inv(&denoms)
}

/// Apply `rows x cols` Cauchy matrix `mat` to `inp` (len `cols`) over `F_M61`.
pub fn apply_cauchy_vec_m61(mat: &[u64], rows: usize, cols: usize, inp: &[u64], out: &mut [u64]) {
    m61_matvec_flat(mat, rows, cols, inp, out);
}

/// Output of [`extract_verified_double_sharings`].
#[derive(Clone, Debug)]
pub struct CeremonyDoubleOutput {
    /// Dealers that passed [`MuQuotientScrape::verify_dealer`].
    pub valid_dealers: Vec<usize>,
    /// Dealers that did not; the batch goes on without them.
    pub rejected_dealers: Vec<usize>,
    /// Extracted degree-`d` sharings: `shares_d[r][holder]` (`m - t` independent uniform sharings).
    pub shares_d: Vec<Vec<u64>>,
    /// Extracted degree-`2d` sharings: `shares_2d[r][holder]` encoding identical slots to `shares_d[r]`.
    pub shares_2d: Vec<Vec<u64>>,
}

/// Drop the dealers whose double sharings fail [`MuQuotientScrape`] and extract `m - t` double sharings from the
/// `m` that remain. They are uniform as long as at most `t` of those dealers are corrupt. With `m <= t` there is
/// nothing to extract and both share lists are empty.
pub fn extract_verified_double_sharings(
    ctx: &PssContext,
    dealer_sh_d: &[Vec<u64>],
    dealer_sh_2d: &[Vec<u64>],
) -> CeremonyDoubleOutput {
    assert_eq!(dealer_sh_d.len(), dealer_sh_2d.len());
    let checker = MuQuotientScrape::from_dealer_batch(ctx, dealer_sh_d, dealer_sh_2d);

    let mut valid_dealers = Vec::new();
    let mut rejected_dealers = Vec::new();
    for i in 0..dealer_sh_d.len() {
        if checker.verify_dealer(&dealer_sh_d[i], &dealer_sh_2d[i]) {
            valid_dealers.push(i);
        } else {
            rejected_dealers.push(i);
        }
    }

    let m = valid_dealers.len();
    // With at most `t` dealers left an adversary may know every contribution, so nothing uniform can be extracted.
    let out_cnt = m.saturating_sub(ctx.t);
    let cauchy = build_cauchy_m61(out_cnt, m);

    let mut shares_d = vec![vec![0u64; ctx.n]; out_cnt];
    let mut shares_2d = vec![vec![0u64; ctx.n]; out_cnt];
    let mut col_d = vec![0u64; m];
    let mut col_2d = vec![0u64; m];
    let mut res_d = vec![0u64; out_cnt];
    let mut res_2d = vec![0u64; out_cnt];

    for p in 0..ctx.n {
        for (c, &did) in valid_dealers.iter().enumerate() {
            col_d[c] = dealer_sh_d[did][p];
            col_2d[c] = dealer_sh_2d[did][p];
        }
        apply_cauchy_vec_m61(&cauchy, out_cnt, m, &col_d, &mut res_d);
        apply_cauchy_vec_m61(&cauchy, out_cnt, m, &col_2d, &mut res_2d);
        for r in 0..out_cnt {
            shares_d[r][p] = res_d[r];
            shares_2d[r][p] = res_2d[r];
        }
    }

    CeremonyDoubleOutput {
        valid_dealers,
        rejected_dealers,
        shares_d,
        shares_2d,
    }
}

// =========================================================================================================
// 3. Damgard Square-Root Packed Random Bits over M61
// =========================================================================================================

/// Convert a random packed sharing `[[a]]_d` into a random packed bit sharing `[[b]]_{d+l-1}` (`b_s in {0, 1}`)
/// via Damgard's square-root method over `M61` (`a^2` opened at degree `2d`, `b = (a / sqrt(a^2) + 1) / 2`).
///
/// `sh_zero_2d` must be a fresh uniform zero-slot degree-`2d` sharing (for example `[[r]]_{2d} - [[r]]_d` of an
/// unused double sharing). It blinds `[[a^2]]_{2d}` before the opening: the unblinded product polynomial is
/// `a(X)^2`, so whoever sees all its shares recovers `a(X)` up to sign and with it every "random" bit.
///
/// The degree-`2d` opening is verified ([`PssContext::open_2d`]); it aborts with the decoding error when
/// corruption exceeds the Berlekamp-Welch radius. Returns `Ok(None)` only on the negligible (`l / M61 < 2^-54`)
/// event that any slot has `a_s == 0`.
pub fn damgard_packed_bits_from_random(
    ctx: &PssContext,
    sh_a_d: &[u64],
    sh_zero_2d: &[u64],
) -> Result<Option<Vec<u64>>, DecodeError> {
    assert_eq!(ctx.q, M61);
    assert_eq!(sh_a_d.len(), ctx.n);
    assert_eq!(sh_zero_2d.len(), ctx.n);
    // 1. Local squaring -> degree-2d sharing of a^2, blinded by the zero-slot mask
    let mut sq_shares = sh_zero_2d.to_vec();
    m61_sq_acc_assign(&mut sq_shares, sh_a_d);
    // 2. Open a^2 at all l slots
    let a2_slots = ctx.open_2d(&sq_shares)?.slots;
    let mut roots = Vec::with_capacity(ctx.l);
    for &a2 in &a2_slots {
        if a2 == 0 {
            return Ok(None);
        }
        roots.push(m61_sqrt(a2).expect("quadratic residue in F_M61 must have sqrt"));
    }
    let inv_roots = m61_batch_inv(&roots);
    // 3. Encode public degree-(l-1) polynomial S(X) with S(beta_s) = 1 / sqrt(a_s^2)
    let s_evals = ctx.encode_public(&inv_roots);
    let inv2 = (M61 + 1) / 2;
    // 4. Local evaluation: b(alpha_p) = (a(alpha_p) * S(alpha_p) + 1) / 2 (degree d + l - 1)
    let mut bits_high = vec![0u64; ctx.n];
    m61_mul_slice(sh_a_d, &s_evals, &mut bits_high);
    m61_add_const_inplace(&mut bits_high, 1);
    m61_mul_scalar_inplace(&mut bits_high, inv2);
    Ok(Some(bits_high))
}

// =========================================================================================================
// 4. Exact 0/1 Knapsack $DREGG Stake Virtual-Share Allocator (Goel-Wang Ramp Compression)
// =========================================================================================================

/// Default virtual-share budget `W = 512` (providing ample GOD packing capacity even under Pareto 80/20
/// or Zipf stake concentration).
pub const DEFAULT_VIRTUAL_SHARES: usize = 512;

/// Certified virtual-share allocation computed via Hamilton apportionment + exact 0/1 knapsack sizing.
#[derive(Clone, Debug, PartialEq)]
pub struct StakeVirtualAllocation {
    /// Total virtual share count `W` (e.g., `512`).
    pub total_virtual_shares: usize,
    /// Per-custodian assigned integer virtual shares `v_i` (`sum_i v_i == W`).
    pub virtual_shares: Vec<usize>,
    /// Exact worst-case virtual shares capturable by ANY subset with real stake `<= alpha`.
    /// Setting `t_virt = worst_adv_virt` guarantees `<= alpha` adversary stake never exceeds privacy threshold.
    pub t_virt: usize,
    /// Exact minimum virtual shares held by ANY subset with real stake `>= beta`.
    pub min_honest_virt: usize,
    /// Whether threshold security holds (`t_virt < min_honest_virt`).
    pub threshold_safe: bool,
    /// Maximum packing factor `l` achieving malicious detection (`N - 2d - 1 >= t_virt`, i.e., `2(t_virt + l - 1) + 1 + t_virt <= W`).
    pub max_l_detect: usize,
    /// Maximum packing factor `l` achieving full Guaranteed Output Delivery (`N - 2d - 1 >= 2 * t_virt`).
    pub max_l_god: usize,
}

/// Allocate `total_virtual_shares` (`W`, recommended `512`) across bonded custodians with real stakes `raw_stakes`,
/// then size `t_virt` via exact 0/1 knapsack DP (resolution `dp_resolution`, e.g., `10_000` or `100_000`)
/// so NO adversary coalition with real stake `<= alpha` can ever round above `t_virt`.
///
/// Using floor-quantized stake weights (`floor(w_i * R)`) in the adversary's knapsack strictly upper-bounds
/// the continuous worst-case virtual share count (sound conservative bound: any real subset with `sum w_i <= alpha`
/// has `sum floor(w_i * R) <= floor(alpha * R)`).
pub fn allocate_virtual_shares_knapsack(
    raw_stakes: &[f64],
    total_virtual_shares: usize,
    alpha: f64,
    beta: f64,
    min_bond_floor: Option<f64>,
    dp_resolution: usize,
) -> StakeVirtualAllocation {
    let n = raw_stakes.len();
    assert!(n > 0, "custodian set must be non-empty");
    assert!(total_virtual_shares >= n, "W={total_virtual_shares} should be >= n={n}");
    assert!(alpha > 0.0 && beta > alpha && beta < 1.0, "invalid ramp (alpha={alpha}, beta={beta})");
    assert!(dp_resolution >= 1_000, "knapsack resolution must be >= 1,000");

    // 1. Normalize stakes (optionally enforcing a minimum bond floor w_min).
    let raw_sum: f64 = raw_stakes.iter().copied().sum();
    assert!(raw_sum > 0.0, "total stake must be positive");
    let mut norm: Vec<f64> = raw_stakes.iter().map(|&s| (s / raw_sum).max(0.0)).collect();
    if let Some(floor_w) = min_bond_floor {
        for x in &mut norm {
            if *x < floor_w {
                *x = floor_w;
            }
        }
        let s2: f64 = norm.iter().sum();
        for x in &mut norm {
            *x /= s2;
        }
    }

    // 2. Largest-remainder (Hamilton) deterministic apportionment summing to exact `W`.
    let scaled: Vec<f64> = norm.iter().map(|&w| w * total_virtual_shares as f64).collect();
    let mut virt: Vec<usize> = scaled.iter().map(|&x| x.floor() as usize).collect();
    let mut rem_idx: Vec<(usize, f64)> = scaled
        .iter()
        .enumerate()
        .map(|(i, &x)| (i, x - x.floor()))
        .collect();
    rem_idx.sort_by(|a, b| b.1.total_cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    let assigned: usize = virt.iter().sum();
    let leftover = total_virtual_shares - assigned;
    for &(idx, _) in rem_idx.iter().take(leftover) {
        virt[idx] += 1;
    }
    debug_assert_eq!(virt.iter().sum::<usize>(), total_virtual_shares);

    // 3. Exact 0/1 knapsack upper bound on adversarial virtual shares for any coalition with stake <= alpha.
    //    Soundness check: since floor(w_i * R) <= w_i * R, sum_{i in C} w_i <= alpha =>
    //    sum_{i in C} floor(w_i * R) <= floor(alpha * R). Thus DP over floored weights cannot miss ANY feasible C.
    let cap_adv = (alpha * dp_resolution as f64).floor() as usize;
    let mut dp_adv = vec![0usize; cap_adv + 1];
    for i in 0..n {
        let wt_f = (norm[i] * dp_resolution as f64).floor() as usize;
        let val = virt[i];
        if wt_f <= cap_adv {
            for c in (wt_f..=cap_adv).rev() {
                let cand = dp_adv[c - wt_f] + val;
                if cand > dp_adv[c] {
                    dp_adv[c] = cand;
                }
            }
        }
    }
    let t_virt = dp_adv[cap_adv];

    // 4. Exact 0/1 knapsack lower bound on honest virtual shares for any set S with stake >= beta:
    //    complement S^c has stake <= 1 - beta, so min v(S) = W - max_{stake(S^c) <= 1 - beta} v(S^c).
    let cap_comp = ((1.0 - beta) * dp_resolution as f64).floor() as usize;
    let mut dp_comp = vec![0usize; cap_comp + 1];
    for i in 0..n {
        let wt_f = (norm[i] * dp_resolution as f64).floor() as usize;
        let val = virt[i];
        if wt_f <= cap_comp {
            for c in (wt_f..=cap_comp).rev() {
                let cand = dp_comp[c - wt_f] + val;
                if cand > dp_comp[c] {
                    dp_comp[c] = cand;
                }
            }
        }
    }
    let min_honest_virt = total_virtual_shares.saturating_sub(dp_comp[cap_comp]);

    // 5. Packing capacities for degree-2d Packed Shamir over W virtual shares with privacy threshold t_virt:
    //    d = t_virt + l - 1, dual(2d) = W - 2d - 1 = W - 2*t_virt - 2*l + 1.
    //    Detection: dual(2d) >= t_virt   <=> 2*l <= W + 1 - 3*t_virt
    //    Full GOD:  dual(2d) >= 2*t_virt <=> 2*l <= W + 1 - 4*t_virt
    let max_l_detect = (total_virtual_shares + 1).saturating_sub(3 * t_virt) / 2;
    let max_l_god = (total_virtual_shares + 1).saturating_sub(4 * t_virt) / 2;

    StakeVirtualAllocation {
        total_virtual_shares,
        virtual_shares: virt,
        t_virt,
        min_honest_virt,
        threshold_safe: t_virt < min_honest_virt,
        max_l_detect,
        max_l_god,
    }
}

/// Convenience helper: check the naive un-knapsacked virtual threshold `floor(alpha * W)` against the
/// exact knapsack adversary bound `t_virt` (returns how many virtual shares above naive the adversary captures).
pub fn knapsack_rounding_excess(alloc: &StakeVirtualAllocation, alpha: f64) -> isize {
    let naive_t = (alpha * alloc.total_virtual_shares as f64).floor() as isize;
    alloc.t_virt as isize - naive_t
}

/// [`ScrapeChecker`] for one share vector over a caller's own evaluation points.
pub fn check_single_degree_scrape(alphas: &[u64], shares: &[u64], deg: usize, l: usize) -> bool {
    let bary = barycentric_weights_mod(alphas, M61);
    let commit = commit_share_vec(shares);
    ScrapeChecker::from_commitments(alphas, &bary, deg, l, b"/custom-single", &[commit]).check(shares)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::packed_pss::FountainRng;

    #[test]
    fn dealers_with_words_outside_the_field_are_dropped_and_too_few_dealers_yield_nothing() {
        let ctx = PssContext::new_m61(16, 2, 2);
        let mut rng = FountainRng::new(0xCE1);
        let (mut dd, mut d2) = (Vec::new(), Vec::new());
        for _ in 0..4 {
            let slots: Vec<u64> = (0..ctx.l).map(|_| rng.next_m61()).collect();
            let (a, b) = ctx.share_double(&slots, &mut rng);
            dd.push(a);
            d2.push(b);
        }
        // Congruent to the honest share, but not canonical.
        dd[1][3] += M61;
        let out = extract_verified_double_sharings(&ctx, &dd, &d2);
        assert_eq!((out.rejected_dealers, out.shares_d.len()), (vec![1], 1));
        d2[2][0] += M61;
        let out = extract_verified_double_sharings(&ctx, &dd, &d2);
        assert_eq!(out.valid_dealers, vec![0, 3]);
        assert!(out.shares_d.is_empty() && out.shares_2d.is_empty(), "t = 2 dealers could know every input");
    }
}
