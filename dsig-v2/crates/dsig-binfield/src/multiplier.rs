//! The polynomial-multiplier test for Reed–Solomon rows (Lean `DsigProximity.PolyMultiplier`,
//! `dsig-v2/lean-proximity/DsigProximity/PolyMultiplier.lean`).
//!
//! Committed rows `w_1, ..., w_m` over `E` ([`crate::BinExt192`] or [`crate::BinExt`]) sit on
//! distinct points `x_j`. The verifier draws multipliers `B_1, ..., B_m` of degree at most `s`, the
//! prover answers with `p = sum_i B_i u_i` of degree below `k + s` ([`answer`]), and the verifier
//! checks `p(x_j) = sum_i B_i(x_j) w_i(j)` at `t` queried columns ([`check_column`]). An honest row
//! is a polynomial `u_i` of degree below `k`. Scalar multipliers are `s = 0`.
//!
//! Lean `card_accept_not_fraction_le` bounds the probability that the queries pass while the
//! answer's agreement set is not a set of at least `c = k + 2s + 1` columns on which the rows are
//! fractions `P / D` with `deg D <= s` by `C(n, c) / q^(s+1) + ((c - 1)/n)^t`. [`MultiplierPlan`]
//! picks the least `s`, then the least `t`, for which `2^(lam+1) C(n, c) <= q^(s+1)` and
//! `2^(lam+1) (c - 1)^t <= n^t` hold in exact arithmetic: the hypotheses of Lean
//! `sound_of_budget`, which then gives an error of at most `2^-lam`.
//!
//! What the test yields is proximity to fractions, not to codewords: Lean `pole_card_K` exhibits a
//! row far from every codeword that passes with probability `1/q`. A protocol that uses it at its
//! last level reads the rows' fractions, which are well defined there (Lean `fraction_unique`), and
//! draws the multipliers before any challenge that combines the rows, so that the answer fixes one
//! explanation before that challenge.
//!
//! The checks allocate nothing and use only field arithmetic.

use crate::accounting::Big;
use crate::ext::ChallengeField;

/// An instance of the test: code length `n`, message length `k`, multiplier degree `s`, threshold
/// `c = k + 2s + 1`, `t` queries, a challenge field of `2^log_field` elements and an error target
/// of `2^-target_bits`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MultiplierPlan {
    pub n: u64,
    pub k: u64,
    pub s: u64,
    pub threshold: u64,
    pub queries: u64,
    pub log_field: u64,
    pub target_bits: u64,
}

/// `C(n, c)` exactly.
pub fn choose(n: u64, c: u64) -> Big {
    if c > n {
        return Big::zero();
    }
    let c = c.min(n - c);
    let mut num = Big::from_u128(1);
    let mut den = Big::from_u128(1);
    for i in 0..c {
        num = num.mul_u128((n - i) as u128);
        den = den.mul_u128((i + 1) as u128);
    }
    num.div_floor(&den)
}

/// `2^(lam+1) C(n, c) <= 2^(log_field (s+1))`: the first hypothesis of Lean `sound_of_budget`.
pub fn gap_budget_holds(n: u64, c: u64, s: u64, log_field: u64, target_bits: u64) -> bool {
    choose(n, c).shl(target_bits + 1) <= Big::pow2(log_field * (s + 1))
}

/// `2^(lam+1) (c - 1)^t <= n^t`: the second hypothesis of Lean `sound_of_budget`.
pub fn query_budget_holds(n: u64, c: u64, t: u64, target_bits: u64) -> bool {
    Big::from_u128((c - 1) as u128).pow(t).shl(target_bits + 1) <= Big::from_u128(n as u128).pow(t)
}

impl MultiplierPlan {
    /// The least multiplier degree `s` meeting the gap budget at `c = k + 2s + 1`, then the least
    /// query count for it; `None` when no `s` with `c <= n` does.
    pub fn least(n: u64, k: u64, log_field: u64, target_bits: u64) -> Option<Self> {
        let mut s = 0;
        loop {
            let c = k + 2 * s + 1;
            if c >= n {
                return None;
            }
            if gap_budget_holds(n, c, s, log_field, target_bits) {
                let mut t = 1;
                while !query_budget_holds(n, c, t, target_bits) {
                    t += 1;
                }
                return Some(Self { n, k, s, threshold: c, queries: t, log_field, target_bits });
            }
            s += 1;
        }
    }

    /// Both budget inequalities at this plan's numbers.
    pub fn meets(&self) -> bool {
        self.threshold == self.k + 2 * self.s + 1
            && gap_budget_holds(self.n, self.threshold, self.s, self.log_field, self.target_bits)
            && query_budget_holds(self.n, self.threshold, self.queries, self.target_bits)
    }

    /// Coefficients of the answer: `k + s` field elements.
    pub fn answer_len(&self) -> u64 {
        self.k + self.s
    }
}

/// The least `t` with `(k/n)^(t/2) <= 2^-lam`, that is `n^t >= 2^(2 lam) k^t`: the query term
/// alone of the scalar test at the Johnson threshold `sqrt(k n)`. Every Johnson-regime analysis
/// adds a correlated-agreement term, so this is a lower bound on its query count.
pub fn johnson_query_term_queries(n: u64, k: u64, target_bits: u64) -> u64 {
    let mut t = 1;
    while Big::from_u128(k as u128).pow(t).shl(2 * target_bits) > Big::from_u128(n as u128).pow(t) {
        t += 1;
    }
    t
}

/// `p(x)` for `p` given by its coefficients, lowest first.
pub fn eval<E: ChallengeField>(coeffs: &[E], x: E) -> E {
    coeffs.iter().rev().fold(E::ZERO, |acc, &c| acc * x + c)
}

/// The prover's answer `sum_i B_i u_i`: `rows[i]` holds the coefficients of `u_i` (degree below
/// `k`), `mults[i]` those of `B_i` (degree at most `s`); the answer has `k + s` coefficients.
pub fn answer<E: ChallengeField>(rows: &[&[E]], mults: &[&[E]], k: usize, s: usize) -> Vec<E> {
    assert_eq!(rows.len(), mults.len(), "one multiplier a row");
    let mut p = vec![E::ZERO; k + s];
    for (u, b) in rows.iter().zip(mults) {
        assert!(u.len() <= k && b.len() <= s + 1, "a row of degree below k, a multiplier of degree at most s");
        for (a, &ba) in b.iter().enumerate() {
            if ba == E::ZERO {
                continue;
            }
            for (l, &ul) in u.iter().enumerate() {
                p[a + l] += ba * ul;
            }
        }
    }
    p
}

/// The verifier's check at the column of the point `x`: `p(x) = sum_i B_i(x) column[i]`.
pub fn check_column<E: ChallengeField>(x: E, column: &[E], mults: &[&[E]], answer: &[E]) -> bool {
    debug_assert_eq!(column.len(), mults.len());
    let combined = column.iter().zip(mults).fold(E::ZERO, |acc, (&wi, b)| acc + eval(b, x) * wi);
    eval(answer, x) == combined
}

/// [`check_column`] at every queried column: `points[l]` and `columns[l]` (the `m` row values
/// there).
pub fn check_columns<E: ChallengeField>(points: &[E], columns: &[&[E]], mults: &[&[E]], answer: &[E]) -> bool {
    points.len() == columns.len() && points.iter().zip(columns).all(|(&x, col)| check_column(x, col, mults, answer))
}

/// Proof bytes the test adds at one level beside the scalar test it replaces, per opening of `m`
/// rows: the answer (`k + s` elements instead of the scalar test's `k`) and `t` columns of `m`
/// elements with one Merkle path of `log2 n` digests each, before deduplication.
pub fn level_bytes(answer_len: u64, queries: u64, m: u64, elem_bytes: u64, digest_bytes: u64, log_n: u64) -> u64 {
    answer_len * elem_bytes + queries * (m * elem_bytes + log_n * digest_bytes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gf64::GF2_64;
    use crate::{BinExt, BinExt192};

    fn mix(x: &mut u64) -> u64 {
        *x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = *x;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn rand<E: ChallengeField>(seed: &mut u64) -> E {
        let words: Vec<GF2_64> = (0..E::WORDS).map(|_| GF2_64(mix(seed))).collect();
        E::from_words(&words)
    }

    fn vecs<E: ChallengeField>(seed: &mut u64, count: usize, len: usize) -> Vec<Vec<E>> {
        (0..count).map(|_| (0..len).map(|_| rand::<E>(seed)).collect()).collect()
    }

    fn points<E: ChallengeField>(n: usize) -> Vec<E> {
        (0..n as u64).map(|i| E::from_gf64(GF2_64(i))).collect()
    }

    /// The plans equal the rows Lean `PolyMultiplierRows` proves.
    #[test]
    fn plans_match_lean_rows() {
        for (n, k, lq, lam, s, c, t) in [
            (512, 64, 192, 128, 2, 69, 45),
            (1024, 64, 192, 128, 2, 69, 33),
            (512, 64, 320, 128, 1, 67, 44),
            (1024, 64, 320, 128, 1, 67, 33),
            (229376, 414, 128, 112, 40, 495, 13),
            (229376, 414, 192, 112, 25, 465, 13),
        ] {
            let plan = MultiplierPlan::least(n, k, lq, lam).expect("a plan");
            assert_eq!((plan.s, plan.threshold, plan.queries), (s, c, t), "n={n} k={k} q=2^{lq}");
            assert!(plan.meets());
            assert!(!query_budget_holds(n, c, t - 1, lam), "t is least");
        }
        assert_eq!(johnson_query_term_queries(1024, 64, 128), 64);
        assert_eq!(johnson_query_term_queries(512, 64, 128), 86);
        assert_eq!(johnson_query_term_queries(229376, 414, 112), 25);
    }

    fn round_trip<E: ChallengeField>() {
        let (m, k, s, n) = (16usize, 64usize, 2usize, 1024usize);
        let mut seed = 7u64;
        let rows = vecs::<E>(&mut seed, m, k);
        let mults = vecs::<E>(&mut seed, m, s + 1);
        let row_refs: Vec<&[E]> = rows.iter().map(|r| r.as_slice()).collect();
        let mult_refs: Vec<&[E]> = mults.iter().map(|b| b.as_slice()).collect();
        let p = answer(&row_refs, &mult_refs, k, s);
        assert_eq!(p.len(), k + s);
        let xs = points::<E>(n);
        let words: Vec<Vec<E>> = xs.iter().map(|&x| rows.iter().map(|u| eval(u, x)).collect()).collect();
        for (x, col) in xs.iter().zip(&words) {
            assert!(check_column(*x, col, &mult_refs, &p), "an honest column passes");
        }
        // One changed entry fails its own column and no other.
        let mut bad = words.clone();
        bad[17][3] += E::ONE;
        for (j, (x, col)) in xs.iter().zip(&bad).enumerate() {
            assert_eq!(check_column(*x, col, &mult_refs, &p), j != 17);
        }
        // An answer built from another row fails all but at most k + s - 1 + s columns.
        let mut rows2 = rows.clone();
        rows2[5][0] += E::ONE;
        let row2_refs: Vec<&[E]> = rows2.iter().map(|r| r.as_slice()).collect();
        let p2 = answer(&row2_refs, &mult_refs, k, s);
        let passing = xs.iter().zip(&words).filter(|(x, col)| check_column(**x, col, &mult_refs, &p2)).count();
        assert!(passing <= s, "p2 - p = B_5, a nonzero polynomial of degree <= s");
        let cols: Vec<&[E]> = words.iter().map(|c| c.as_slice()).collect();
        assert!(check_columns(&xs, &cols, &mult_refs, &p));
    }

    #[test]
    fn round_trip_192() {
        round_trip::<BinExt192>();
    }

    #[test]
    fn round_trip_320() {
        round_trip::<BinExt>();
    }

    /// Lean `mem_K_pole_iff`: the row `1/(x - alpha)` admits an answer on every column exactly when
    /// the multiplier vanishes at `alpha`; the answer is then `B / (X - alpha)`.
    fn pole<E: ChallengeField>() {
        let (k, s, n) = (4usize, 3usize, 64usize);
        let alpha = E::Y; // outside GF(2^64), so off the domain
        let xs = points::<E>(n);
        let w: Vec<E> = xs.iter().map(|&x| (x - alpha).inverse()).collect();
        // B = (X - alpha) Q with Q = q0 + q1 X.
        let q = [E::ONE, E::domain_node(2)];
        let b = [E::ZERO - alpha * q[0], q[0] - alpha * q[1], q[1]];
        assert_eq!(eval(&b, alpha), E::ZERO);
        let mut resp = vec![E::ZERO; k + s];
        resp[..2].copy_from_slice(&q);
        for (j, &x) in xs.iter().enumerate() {
            assert!(check_column(x, &[w[j]], &[&b[..]], &resp));
        }
        // A multiplier with B(alpha) != 0 has no answer passing more than k + s columns (Lean
        // `pole_agree_le`); the interpolant through the first k + s columns passes exactly those.
        let b1 = [E::ONE, E::ZERO, E::ZERO, E::ZERO];
        let fit: Vec<E> = interpolate(&xs[..k + s], &w[..k + s]);
        let passing = xs.iter().zip(&w).filter(|(x, wj)| check_column(**x, &[**wj], &[&b1[..]], &fit)).count();
        assert_eq!(passing, k + s);
    }

    /// The interpolating polynomial through `(xs[i], ys[i])`, coefficients lowest first.
    fn interpolate<E: ChallengeField>(xs: &[E], ys: &[E]) -> Vec<E> {
        let n = xs.len();
        let mut out = vec![E::ZERO; n];
        for i in 0..n {
            let mut basis = vec![E::ONE];
            let mut den = E::ONE;
            for (j, &xj) in xs.iter().enumerate() {
                if j == i {
                    continue;
                }
                let mut next = vec![E::ZERO; basis.len() + 1];
                for (d, &c) in basis.iter().enumerate() {
                    next[d + 1] += c;
                    next[d] -= c * xj;
                }
                basis = next;
                den *= xs[i] - xj;
            }
            let scale = ys[i] * den.inverse();
            for (o, c) in out.iter_mut().zip(&basis) {
                *o += *c * scale;
            }
        }
        out
    }

    #[test]
    fn pole_192() {
        pole::<BinExt192>();
    }

    #[test]
    fn pole_320() {
        pole::<BinExt>();
    }

    /// Prover and verifier time and proof bytes at the last level of a `16`-row opening with
    /// `k = 64` at rate `1/16`, beside the scalar test at the Johnson query term
    /// (`cargo test -p dsig-binfield --lib multiplier::tests::compare -- --nocapture`).
    fn compare<E: ChallengeField>(log_field: u64) {
        let (m, k, n, log_n) = (16usize, 64usize, 1024usize, 10u64);
        let plan = MultiplierPlan::least(n as u64, k as u64, log_field, 128).unwrap();
        let t_scalar = johnson_query_term_queries(n as u64, k as u64, 128);
        let s = plan.s as usize;
        let mut seed = 11u64;
        let rows = vecs::<E>(&mut seed, m, k);
        let mults = vecs::<E>(&mut seed, m, s + 1);
        let scalars = vecs::<E>(&mut seed, m, 1);
        let row_refs: Vec<&[E]> = rows.iter().map(|r| r.as_slice()).collect();
        let mult_refs: Vec<&[E]> = mults.iter().map(|b| b.as_slice()).collect();
        let scalar_refs: Vec<&[E]> = scalars.iter().map(|b| b.as_slice()).collect();
        let xs = points::<E>(n);
        let words: Vec<Vec<E>> = xs.iter().map(|&x| rows.iter().map(|u| eval(u, x)).collect()).collect();
        let reps = 200;
        let time = |f: &mut dyn FnMut()| {
            let start = std::time::Instant::now();
            for _ in 0..reps {
                f();
            }
            start.elapsed().as_secs_f64() * 1e6 / reps as f64
        };
        let mut p = Vec::new();
        let prove_mult = time(&mut || p = answer(&row_refs, &mult_refs, k, s));
        let mut g = Vec::new();
        let prove_scalar = time(&mut || g = answer(&row_refs, &scalar_refs, k, 0));
        let mut ok = true;
        let verify_mult = time(&mut || {
            ok &= (0..plan.queries as usize).all(|l| check_column(xs[l * 31 % n], &words[l * 31 % n], &mult_refs, &p))
        });
        let verify_scalar = time(&mut || {
            ok &= (0..t_scalar as usize).all(|l| check_column(xs[l * 31 % n], &words[l * 31 % n], &scalar_refs, &g))
        });
        assert!(ok);
        let eb = E::BYTES as u64;
        let bytes_mult = level_bytes(plan.answer_len(), plan.queries, m as u64, eb, 32, log_n);
        let bytes_scalar = level_bytes(k as u64, t_scalar, m as u64, eb, 32, log_n);
        eprintln!(
            "[multiplier] GF(2^{log_field}) m={m} k={k} n={n}: s={} c={} queries {} vs {t_scalar}; \
             bytes {bytes_mult} vs {bytes_scalar}; prover {prove_mult:.1} us vs {prove_scalar:.1} us; \
             verifier {verify_mult:.1} us vs {verify_scalar:.1} us",
            plan.s, plan.threshold, plan.queries
        );
        assert!(plan.queries < t_scalar && bytes_mult < bytes_scalar);
    }

    #[test]
    fn compare_192() {
        compare::<BinExt192>(192);
    }

    #[test]
    fn compare_320() {
        compare::<BinExt>(320);
    }
}
