//! A Reed-Solomon line over our field whose mutual correlated agreement fails near capacity.
//!
//! The construction is Krachun-Kazanin-Haboeck (ePrint 2026/782, Section 2), after
//! Ben-Sasson et al. (ePrint 2025/2055, Section 7), on the smooth subgroups WHIR evaluates on.
//! Let `H` be the subgroup of order `n` and `pi(x) = x^m` its projection onto the subgroup `G`
//! of order `s = n / m`. For an `r`-subset `S` of `G`,
//!
//! `prod_{g in S} (x^m - g) = u0(x) - e1(S) u1(x) + R_S(x)`, with `u0 = x^(rm)`,
//! `u1 = x^((r-1)m)` and `deg R_S <= (r-2)m`,
//!
//! vanishes on `pi^-1(S)`, which has `rm` points. So at `lambda = -e1(S)` the line point
//! `u0 + lambda u1` agrees with the codeword `-R_S` of `RS[H, k]`, `k = (r-1)m`, on `A = rm`
//! points: relative distance `1 - r/s` for a code of rate `(r-1)/s`, a gap of `1/s` to capacity.
//! `u1` itself is a nonzero polynomial of degree `k` minus a codeword, so it agrees with every
//! codeword on at most `k < A` points: no support of size `A` carries correlated agreement, and
//! every such `lambda` is exceptional. Their number is the number of distinct `r`-subset sums
//! of `G`, `(3^(s/2) + 1) / 2` for `r = s/2` when no two of them collide in `Fp`.
//!
//! The tests check the construction on every subset at `s = 16` and count the distinct sums in
//! `Fp` exhaustively at `s = 16` and (on the build box) `s = 32`. At `s = 64`, if the sums stay
//! distinct in `Fp` as they are over `C`, that is about `2^49.7` exceptional challenges in a
//! 305-bit challenge field, a
//! line MCA error of about `2^-255`, above the `2^-264` our round-by-round target needs; the
//! code then has rate `31/64` on any domain with `64 | n`, our `2^26`-point domain included. So
//! no up-to-capacity proximity gap of the form `poly(n, 1/eta) / |F|` can be charged over this
//! field, whatever the outer code; the proved bounds (DKT26, Jeronimo 2609.05870) are for a
//! fixed gap and do not reach this window.

use std::collections::HashSet;

use dsig_field::Fp;

/// Coefficients, lowest first, of `prod_{g in roots} (y - g)`.
fn poly_from_roots(roots: &[Fp]) -> Vec<Fp> {
    let mut c = vec![Fp::ONE];
    for &g in roots {
        let mut next = vec![Fp::ZERO; c.len() + 1];
        for (i, &ci) in c.iter().enumerate() {
            next[i + 1] += ci;
            next[i] -= g * ci;
        }
        c = next;
    }
    c
}

/// `sum_i c_i y^i` at `y`.
fn horner(c: &[Fp], y: Fp) -> Fp {
    c.iter().rev().fold(Fp::ZERO, |acc, &ci| acc * y + ci)
}

struct Outcome {
    /// Distinct exceptional challenges `lambda`.
    distinct: usize,
    /// The smallest and largest agreement of a subset's line point with its codeword.
    min_agreement: usize,
    max_agreement: usize,
    k: usize,
    a: usize,
}

/// Runs every `r`-subset of the order-`2^log_s` subgroup through the construction on the
/// order-`2^log_n` subgroup, evaluating each line point and its codeword on all of `H`.
fn bad_line(log_n: usize, log_s: usize, r: usize) -> Outcome {
    let (n, s) = (1usize << log_n, 1usize << log_s);
    let m = n / s;
    let w = Fp::two_adic_generator(log_n);
    let h: Vec<Fp> = (0..n).map(|i| w.pow(i as u64)).collect();
    let g: Vec<Fp> = (0..s).map(|i| w.pow((i * m) as u64)).collect();
    assert_eq!(g[1].pow(s as u64), Fp::ONE);
    assert_ne!(g[1].pow((s / 2) as u64), Fp::ONE, "G has order exactly s");
    let (k, a) = ((r - 1) * m, r * m);

    let mut lambdas = HashSet::new();
    let (mut min_agreement, mut max_agreement) = (usize::MAX, 0);
    for mask in 0u64..(1 << s) {
        if mask.count_ones() as usize != r {
            continue;
        }
        let subset: Vec<Fp> = (0..s).filter(|i| mask >> i & 1 == 1).map(|i| g[i]).collect();
        let v = poly_from_roots(&subset); // v[r] = 1, v[r-1] = -e1(S)
        assert_eq!(v[r], Fp::ONE);
        let lambda = v[r - 1];
        // The codeword: minus the part of v of y-degree at most r - 2, i.e. x-degree <= (r-2)m < k.
        let low: Vec<Fp> = v[..r - 1].iter().map(|&c| -c).collect();
        let agreement = h
            .iter()
            .filter(|&&x| {
                let y = x.pow(m as u64);
                let line = y.pow(r as u64) + lambda * y.pow((r - 1) as u64);
                line == horner(&low, y)
            })
            .count();
        min_agreement = min_agreement.min(agreement);
        max_agreement = max_agreement.max(agreement);
        lambdas.insert(lambda.value());
    }
    Outcome { distinct: lambdas.len(), min_agreement, max_agreement, k, a }
}

/// `n = 256`, `G` the 16th roots of unity, `r = 8`: a code of rate `112/256 = 0.4375` and
/// agreement `1/2`, far below its Johnson agreement `sqrt(111/256) ~ 0.658`.
#[test]
fn half_agreement_line_is_exceptional_at_every_subset_sum() {
    let o = bad_line(8, 4, 8);
    // The difference of line point and codeword is prod_{g in S} (x^m - g), which vanishes on
    // H exactly where x^m is in S: rm points, not all of H, so no line point is a codeword.
    assert_eq!((o.min_agreement, o.max_agreement), (o.a, o.a), "agreement exactly rm = A");
    // u1 = x^k minus any codeword is a nonzero polynomial of degree exactly k, so it agrees with
    // every codeword on at most k < A points: no A-support has correlated agreement.
    assert!(o.k < o.a);
    // Over C, the distinct 8-subset sums of the 16th roots of unity are the even-weight
    // vectors of {-1, 0, 1}^8 on the basis 1, z, ..., z^7: (3^8 + 1) / 2. In Fp none collide.
    assert_eq!(o.distinct, (3usize.pow(8) + 1) / 2);
}

/// The number of distinct `s/2`-subset sums of the order-`s` subgroup, counted through their
/// signed-pair vectors: with `z` of order `s`, `z^(s/2) = -1`, so `G` is the pairs
/// `{z^j, -z^j}`, `j < s/2`. A subset of size `s/2` contributes `+z^j`, `-z^j` or nothing per
/// pair (a whole pair sums to zero), and the vectors in `{-1, 0, 1}^(s/2)` that occur are exactly
/// those of even weight: `t` signed singles leave `(s/2 - t)/2` whole pairs to fill the size.
fn distinct_half_subset_sums(log_s: usize) -> usize {
    let half = 1usize << (log_s - 1);
    let z = Fp::two_adic_generator(log_s);
    let basis: Vec<Fp> = (0..half).map(|j| z.pow(j as u64)).collect();
    let mut sums = HashSet::new();
    // Enumerate {-1,0,1}^half as base-3 digits, carrying the running sum and weight.
    let mut digits = vec![0u8; half];
    let (mut sum, mut weight) = (Fp::ZERO, 0usize);
    loop {
        if weight % 2 == 0 {
            sums.insert(sum.value());
        }
        let mut j = 0;
        loop {
            if j == half {
                return sums.len();
            }
            match digits[j] {
                0 => { digits[j] = 1; sum += basis[j]; weight += 1; break; }
                1 => { digits[j] = 2; sum -= basis[j] + basis[j]; break; }
                _ => { digits[j] = 0; sum += basis[j]; weight -= 1; j += 1; }
            }
        }
    }
}

#[test]
fn signed_pair_count_matches_subset_enumeration() {
    assert_eq!(distinct_half_subset_sums(4), bad_line(8, 4, 8).distinct);
}

/// `s = 32`: `(3^16 + 1)/2 ~ 2^24.4` distinct exceptional challenges, so many for any code on a
/// domain with `32 | n` (rate `15/32`, agreement `1/2`). Holds about 21.5M field elements; run
/// on the build box: `cargo test --release --test near_capacity_line -- --ignored`.
#[test]
#[ignore]
fn near_capacity_line_at_order_32() {
    let d = distinct_half_subset_sums(5);
    println!("s = 32: {d} distinct exceptional challenges (2^{:.3})", (d as f64).log2());
    assert_eq!(d, (3usize.pow(16) + 1) / 2);
}
