//! Multilinear and univariate helpers shared by every protocol.
//!
//! Convention: a multilinear table `v` of length `2^k` is indexed little-endian: variable `i`
//! is bit `i` of the index. Sumchecks bind variable 0 first, folding adjacent pairs
//! `(v[2j], v[2j+1])`.

use crate::ext5::Ext5;
use crate::fp::Fp;

/// `eq(point, x)` for every `x` in `{0,1}^k`, little-endian.
pub fn eq_table(point: &[Ext5]) -> Vec<Ext5> {
    let mut table = vec![Ext5::ONE];
    for (i, r) in point.iter().enumerate() {
        let mut next = vec![Ext5::ZERO; 2 << i];
        for (j, t) in table.iter().enumerate() {
            let hi = *t * *r;
            next[j] = *t - hi;
            next[j | (1 << i)] = hi;
        }
        table = next;
    }
    table
}

/// `eq(a, b) = prod_i (a_i b_i + (1 - a_i)(1 - b_i))`.
pub fn eq_eval(a: &[Ext5], b: &[Ext5]) -> Ext5 {
    assert_eq!(a.len(), b.len());
    a.iter()
        .zip(b)
        .map(|(x, y)| {
            let xy = *x * *y;
            Ext5::ONE - *x - *y + xy + xy
        })
        .product()
}

/// `eq(point, idx)` for a single hypercube point `idx`.
pub fn eq_at_index(point: &[Ext5], idx: usize) -> Ext5 {
    point
        .iter()
        .enumerate()
        .map(|(i, r)| if idx >> i & 1 == 1 { *r } else { Ext5::ONE - *r })
        .product()
}

/// Fold variable 0 of a table at `r`: `v'[j] = v[2j] + r (v[2j+1] - v[2j])`.
pub fn fold(v: &[Ext5], r: Ext5) -> Vec<Ext5> {
    v.chunks_exact(2).map(|p| p[0] + r * (p[1] - p[0])).collect()
}

/// [`fold`] of a base-field table into the extension.
pub fn fold_base(v: &[Fp], r: Ext5) -> Vec<Ext5> {
    v.chunks_exact(2).map(|p| r * (p[1] - p[0]) + p[0]).collect()
}

/// The multilinear extension of `v` at `point`.
pub fn mle_eval(v: &[Ext5], point: &[Ext5]) -> Ext5 {
    assert_eq!(v.len(), 1 << point.len());
    let mut cur = v.to_vec();
    for r in point {
        cur = fold(&cur, *r);
    }
    cur[0]
}

/// The multilinear extension of a base-field table at `point`.
pub fn mle_eval_base(v: &[Fp], point: &[Ext5]) -> Ext5 {
    assert_eq!(v.len(), 1 << point.len());
    if point.is_empty() {
        return Ext5::from_base(v[0]);
    }
    let mut cur = fold_base(v, point[0]);
    for r in &point[1..] {
        cur = fold(&cur, *r);
    }
    cur[0]
}

/// The value at `r` of the degree-`< evals.len()` polynomial with `p(i) = evals[i]`.
pub fn interpolate_at(evals: &[Ext5], r: Ext5) -> Ext5 {
    let n = evals.len();
    let xs: Vec<Ext5> = (0..n).map(|i| Ext5::from_u64(i as u64)).collect();
    let mut total = Ext5::ZERO;
    for i in 0..n {
        let mut num = Ext5::ONE;
        let mut den = Ext5::ONE;
        for j in 0..n {
            if i != j {
                num *= r - xs[j];
                den *= xs[i] - xs[j];
            }
        }
        total += evals[i] * num * den.inverse();
    }
    total
}

/// Coefficients (low to high) of the polynomial through `(i, evals[i])`, `i = 0..n`.
pub fn interpolate_coeffs(evals: &[Ext5]) -> Vec<Ext5> {
    let n = evals.len();
    let mut coeffs = vec![Ext5::ZERO; n];
    for i in 0..n {
        // basis_i(x) = prod_{j != i} (x - j) / (i - j)
        let mut basis = vec![Ext5::ONE];
        let mut den = Ext5::ONE;
        for j in 0..n {
            if i == j {
                continue;
            }
            let xj = Ext5::from_u64(j as u64);
            let mut next = vec![Ext5::ZERO; basis.len() + 1];
            for (k, b) in basis.iter().enumerate() {
                next[k + 1] += *b;
                next[k] -= *b * xj;
            }
            basis = next;
            den *= Ext5::from_u64(i as u64) - xj;
        }
        let scale = evals[i] * den.inverse();
        for (c, b) in coeffs.iter_mut().zip(&basis) {
            *c += *b * scale;
        }
    }
    coeffs
}

/// Horner evaluation of coefficients (low to high).
pub fn horner(coeffs: &[Ext5], x: Ext5) -> Ext5 {
    coeffs.iter().rev().fold(Ext5::ZERO, |acc, c| acc * x + *c)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rng::SplitMix64;

    #[test]
    fn eq_and_mle_agree() {
        let mut rng = SplitMix64::new(5);
        let point: Vec<Ext5> = (0..4).map(|_| rng.ext5()).collect();
        let table = eq_table(&point);
        let v: Vec<Ext5> = (0..16).map(|_| rng.ext5()).collect();
        let direct: Ext5 = v.iter().zip(&table).map(|(a, b)| *a * *b).sum();
        assert_eq!(mle_eval(&v, &point), direct);
        for (i, t) in table.iter().enumerate() {
            assert_eq!(*t, eq_at_index(&point, i));
        }
        let other: Vec<Ext5> = (0..4).map(|_| rng.ext5()).collect();
        assert_eq!(eq_eval(&point, &other), mle_eval(&eq_table(&point), &other));
        let base: Vec<Fp> = (0..16).map(|_| rng.fp()).collect();
        let lifted: Vec<Ext5> = base.iter().map(|b| Ext5::from_base(*b)).collect();
        assert_eq!(mle_eval_base(&base, &point), mle_eval(&lifted, &point));
    }

    #[test]
    fn interpolation() {
        let mut rng = SplitMix64::new(6);
        let coeffs: Vec<Ext5> = (0..5).map(|_| rng.ext5()).collect();
        let evals: Vec<Ext5> = (0..5).map(|i| horner(&coeffs, Ext5::from_u64(i))).collect();
        let r = rng.ext5();
        assert_eq!(interpolate_at(&evals, r), horner(&coeffs, r));
        assert_eq!(interpolate_coeffs(&evals), coeffs);
    }
}
