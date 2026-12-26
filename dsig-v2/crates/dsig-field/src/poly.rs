//! Multilinear and univariate helpers generic over [`Field`], shared by prime and binary
//! protocols.
//!
//! Convention: a multilinear table `v` of length `2^k` is indexed little-endian: variable `i`
//! is bit `i` of the index. Sumchecks bind variable 0 first, folding adjacent pairs
//! `(v[2j], v[2j+1])`.

use crate::ext5::Ext5;
#[cfg(feature = "alloc")]
use alloc::vec;
#[cfg(feature = "alloc")]
use alloc::vec::Vec;
use crate::field::Field;
use crate::fp::Fp;
use crate::par;

/// Variables of the table of the low coordinates that [`eq_table`] multiplies by each entry of
/// the high coordinates' table: `2^EQ_LOW` entries, in a core's L2 for a 40-byte field.
const EQ_LOW: usize = 12;

/// `eq(point, x)` for every `x` in `{0,1}^k`, little-endian.
///
/// Up to [`EQ_LOW`] coordinates the table doubles in place, one layer per coordinate. Past that,
/// `eq(point, x) = eq(point_lo, x_lo) eq(point_hi, x_hi)` for the low `EQ_LOW` coordinates and
/// the rest: the two small tables, then one parallel pass that writes each entry once as their
/// product, where the doubling went over the whole table once per coordinate. The entries are
/// the same field elements: each is the product of one factor per coordinate (`r_i` or
/// `1 - r_i`), and the fields here store elements canonically, so they are the same bits.
pub fn eq_table<F: Field>(point: &[F]) -> Vec<F> {
    if point.len() <= EQ_LOW {
        return eq_table_doubling(point);
    }
    let lo = eq_table_doubling(&point[..EQ_LOW]);
    let hi = eq_table(&point[EQ_LOW..]);
    crate::traffic::pass::<F>(1 << point.len(), 0, 1);
    let block = lo.len();
    par::fill_vec_aligned(1 << point.len(), F::ZERO, block, 1, |off, part| {
        for (b, out) in part.chunks_exact_mut(block).enumerate() {
            F::scale_into(hi[off / block + b], &lo, out);
        }
    })
}

/// [`eq_table`] by doubling: the table of the first `i` coordinates splits into its products by
/// `1 - r_i` and by `r_i`.
fn eq_table_doubling<F: Field>(point: &[F]) -> Vec<F> {
    const CHUNK: usize = 1 << 12;
    // Every layer reads and writes the part it doubles: about twice the table, each way.
    crate::traffic::pass::<F>(2 << point.len(), 1, 1);
    let mut table = par::fill_vec(1 << point.len(), F::ZERO, CHUNK, |_, _| {});
    table[0] = F::ONE;
    for (i, &r) in point.iter().enumerate() {
        if r == F::ZERO {
            continue;
        }
        // `t` splits into `t (1 - r)` at `j` and `t r` at `j + 2^i`.
        let (lo, hi) = table[..2 << i].split_at_mut(1 << i);
        par::for_each_chunk_mut(hi, CHUNK, |off, h| F::scale_into(r, &lo[off..off + h.len()], h));
        let hi = &*hi;
        par::for_each_chunk_mut(lo, CHUNK, |off, l| {
            for (t, &h) in l.iter_mut().zip(&hi[off..]) {
                *t -= h;
            }
        });
    }
    table
}

/// `eq(a, b) = prod_i (a_i b_i + (1 - a_i)(1 - b_i)) = prod_i (1 - a_i - b_i + 2 a_i b_i)`.
/// Holds in every characteristic (in characteristic 2, `2 a_i b_i = 0` and `-` is XOR).
pub fn eq_eval<F: Field>(a: &[F], b: &[F]) -> F {
    assert_eq!(a.len(), b.len());
    a.iter()
        .zip(b)
        .map(|(&x, &y)| {
            let xy = x * y;
            F::ONE - x - y + xy + xy
        })
        .product()
}

/// `eq(point, idx)` for a single hypercube point `idx`.
pub fn eq_at_index<F: Field>(point: &[F], idx: usize) -> F {
    point
        .iter()
        .enumerate()
        .map(|(i, &r)| if (idx >> i) & 1 == 1 { r } else { F::ONE - r })
        .product()
}

/// Fold variable 0 of a table at `r`: `v'[j] = v[2j] + r (v[2j+1] - v[2j])`.
/// Small tables run inline on the calling thread; large tables parallelize across worker threads.
pub fn fold<F: Field>(v: &[F], r: F) -> Vec<F> {
    crate::traffic::pass::<F>(v.len() / 2, 2, 1);
    if r == F::ZERO {
        return v.iter().step_by(2).copied().collect();
    }
    if r == F::ONE {
        return v.iter().skip(1).step_by(2).copied().collect();
    }
    par::fill_vec(v.len() / 2, F::ZERO, FOLD_CHUNK, |off, part| fold_part(v, r, off, part))
}

const FOLD_CHUNK: usize = 1 << 13;

/// `part` of the fold of `src` at `r`, starting at output `off`.
fn fold_part<F: Field>(src: &[F], r: F, off: usize, part: &mut [F]) {
    let src = &src[2 * off..2 * (off + part.len())];
    if r == F::ZERO || r == F::ONE {
        let at = (r == F::ONE) as usize;
        for (d, p) in part.iter_mut().zip(src.chunks_exact(2)) {
            *d = p[at];
        }
    } else {
        F::fold_pairs(src, r, part);
    }
}

/// [`fold`] into a caller buffer: `dst[j] = src[2j] + r (src[2j+1] - src[2j])` for
/// `j < src.len() / 2` (`dst` must not alias `src`; ping-pong two buffers across rounds).
pub fn fold_into<F: Field>(src: &[F], r: F, dst: &mut [F]) {
    assert_eq!(dst.len(), src.len() / 2);
    crate::traffic::pass::<F>(dst.len(), 2, 1);
    par::for_each_chunk_mut(dst, FOLD_CHUNK, |off, part| fold_part(src, r, off, part));
}

/// [`fold`] of a base-field `Fp` table into `Ext5`.
pub fn fold_base(v: &[Fp], r: Ext5) -> Vec<Ext5> {
    if r == Ext5::ZERO {
        return v.iter().step_by(2).map(|&x| Ext5::from_base(x)).collect();
    }
    if r == Ext5::ONE {
        return v.iter().skip(1).step_by(2).map(|&x| Ext5::from_base(x)).collect();
    }
    v.chunks_exact(2)
        .map(|p| if p[0] == p[1] { Ext5::from_base(p[0]) } else { r * (p[1] - p[0]) + p[0] })
        .collect()
}

/// The multilinear extension of `v` at `point`.
pub fn mle_eval<F: Field>(v: &[F], point: &[F]) -> F {
    assert_eq!(v.len(), 1 << point.len());
    match point.split_first() {
        None => v[0],
        Some((&r, rest)) => finish_mle(fold(v, r), rest),
    }
}

// The first fold reads the caller's table directly. Alternate the two largest
// outputs for the remaining folds, keeping the field's batched fold kernel.
fn finish_mle<F: Field>(mut src: Vec<F>, point: &[F]) -> F {
    let Some((&r, rest)) = point.split_first() else { return src[0] };
    let mut dst = fold(&src, r);
    for &r in rest {
        src.truncate(dst.len() / 2);
        fold_into(&dst, r, &mut src);
        core::mem::swap(&mut src, &mut dst);
    }
    dst[0]
}

/// The multilinear extension of a base-field `Fp` table at `point`.
pub fn mle_eval_base(v: &[Fp], point: &[Ext5]) -> Ext5 {
    assert_eq!(v.len(), 1 << point.len());
    if point.is_empty() {
        return Ext5::from_base(v[0]);
    }
    if point.len() < 8 {
        return finish_mle(fold_base(v, point[0]), &point[1..]);
    }
    // Index i = block * lo.len() + j has weight hi[block] * lo[j].
    // Keep at most 40 KiB of low weights hot, and reduce the five limbs
    // once per 64 base-field products instead of folding an Ext5 table.
    let split = point.len().div_ceil(2).clamp(6, 10);
    let lo = eq_table(&point[..split]);
    let hi = eq_table(&point[split..]);
    par::fold_range(
        hi.len(),
        FOLD_CHUNK / lo.len(),
        || Ext5::ZERO,
        |sum, block| {
            let row = &v[block * lo.len()..][..lo.len()];
            sum + hi[block] * crate::ext5::dot_base(&lo, row)
        },
        |a, b| a + b,
    )
}

/// Evaluate the degree-`< evals.len()` polynomial satisfying `p(domain_node(i)) = evals[i]` at `r`,
/// using `O(n)` prefix/suffix products and a single Montgomery batch inversion.
pub fn interpolate_at<F: Field>(evals: &[F], r: F) -> F {
    let n = evals.len();
    if n == 0 {
        return F::ZERO;
    }
    if n == 1 {
        return evals[0];
    }
    let xs: Vec<F> = (0..n).map(|i| F::domain_node(i as u64)).collect();
    let mut pref = vec![F::ONE; n];
    for i in 1..n {
        pref[i] = pref[i - 1] * (r - xs[i - 1]);
    }
    let mut dens = vec![F::ONE; n];
    for i in 0..n {
        let mut d = F::ONE;
        for j in 0..n {
            if i != j {
                d *= xs[i] - xs[j];
            }
        }
        dens[i] = d;
    }
    // Batch-invert `dens` with a single field inversion.
    let mut d_pref = vec![F::ONE; n];
    d_pref[0] = dens[0];
    for i in 1..n {
        d_pref[i] = d_pref[i - 1] * dens[i];
    }
    let mut inv_acc = d_pref[n - 1].inverse();
    let mut suff = F::ONE;
    let mut total = F::ZERO;
    for i in (0..n).rev() {
        let d_inv = if i > 0 { inv_acc * d_pref[i - 1] } else { inv_acc };
        inv_acc *= dens[i];
        total += evals[i] * d_inv * (pref[i] * suff);
        suff *= r - xs[i];
    }
    total
}

/// Coefficients (low to high) of the polynomial through `(domain_node(i), evals[i])`, `i = 0..n`.
pub fn interpolate_coeffs<F: Field>(evals: &[F]) -> Vec<F> {
    let n = evals.len();
    let mut coeffs = vec![F::ZERO; n];
    for i in 0..n {
        let xi = F::domain_node(i as u64);
        let mut basis = vec![F::ONE];
        let mut den = F::ONE;
        for j in 0..n {
            if i == j {
                continue;
            }
            let xj = F::domain_node(j as u64);
            let mut next = vec![F::ZERO; basis.len() + 1];
            for (k, &b) in basis.iter().enumerate() {
                next[k + 1] += b;
                next[k] -= b * xj;
            }
            basis = next;
            den *= xi - xj;
        }
        let scale = evals[i] * den.inverse();
        for (c, &b) in coeffs.iter_mut().zip(&basis) {
            *c += b * scale;
        }
    }
    coeffs
}

/// Horner evaluation of coefficients (low to high).
pub fn horner<F: Field>(coeffs: &[F], x: F) -> F {
    coeffs.iter().rev().fold(F::ZERO, |acc, &c| acc * x + c)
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

        // Base-field `Fp` generic instantiation agrees with `Ext5` lift.
        let fp_pt: Vec<Fp> = (0..4).map(|_| rng.fp()).collect();
        let fp_eq = eq_table(&fp_pt);
        assert_eq!(mle_eval(&base, &fp_pt), base.iter().zip(&fp_eq).map(|(a, b)| *a * *b).sum());
    }

    #[test]
    fn mle_buffers_and_base_blocks_match_adjacent_pair_folds() {
        let mut rng = SplitMix64::new(131);
        for k in [0, 1, 2, 3, 7, 8, 13, 16] {
            let base: Vec<_> = (0..1 << k).map(|_| rng.fp()).collect();
            let values: Vec<_> = base.iter().copied().map(Ext5::from_base).collect();
            let mut point: Vec<_> = (0..k).map(|_| rng.ext5()).collect();
            for endpoints in [false, true] {
                if endpoints && k >= 3 {
                    point[1] = Ext5::ONE;
                    point[k - 1] = Ext5::ZERO;
                }
                let expected = point.iter().fold(values.clone(), |v, &r| fold(&v, r))[0];
                assert_eq!(mle_eval(&values, &point), expected);
                assert_eq!(mle_eval_base(&base, &point), expected);
            }
        }
    }

    /// Past `EQ_LOW` coordinates the table is the product of two small tables: the same entries
    /// as doubling over every coordinate, a zero coordinate included.
    #[test]
    fn split_eq_table_is_the_doubled_table() {
        let mut rng = SplitMix64::new(7);
        for k in [EQ_LOW + 1, EQ_LOW + 4] {
            let mut point: Vec<Ext5> = (0..k).map(|_| rng.ext5()).collect();
            point[1] = Ext5::ZERO;
            point[k - 2] = Ext5::ZERO;
            assert_eq!(eq_table(&point), eq_table_doubling(&point), "Ext5, {k} coordinates");
            let fp_pt: Vec<Fp> = (0..k).map(|_| rng.fp()).collect();
            assert_eq!(eq_table(&fp_pt), eq_table_doubling(&fp_pt), "Fp, {k} coordinates");
        }
    }

    #[test]
    fn interpolation() {
        let mut rng = SplitMix64::new(6);
        let coeffs: Vec<Ext5> = (0..5).map(|_| rng.ext5()).collect();
        let evals: Vec<Ext5> = (0..5).map(|i| horner(&coeffs, Ext5::from_u64(i))).collect();
        let r = rng.ext5();
        assert_eq!(interpolate_at(&evals, r), horner(&coeffs, r));
        assert_eq!(interpolate_coeffs(&evals), coeffs);
        // Check evaluation at nodes themselves (`r == domain_node(i)`).
        for i in 0..5 {
            assert_eq!(interpolate_at(&evals, Ext5::from_u64(i as u64)), evals[i]);
        }
    }
}
