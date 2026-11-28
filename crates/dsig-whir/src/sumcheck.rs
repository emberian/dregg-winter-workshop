//! The weight `W = sum_j coef_j eq(p_j, .)` WHIR's sumcheck runs against, shared by prover
//! and verifier, and the dense prover kernels.
//!
//! A term enters at a round whose polynomial has `vars - offset` variables; its point covers
//! exactly those variables. Evaluation claims enter with offset `0` and point `(z, 0)` (the
//! trailing `0` only in zero-knowledge mode, see [`crate::zk`]); an out-of-domain or shift
//! constraint `P(y) = v` on the univariate view enters as `pow(y) = (y, y^2, y^4, ...)`.

use dsig_field::ext5::dot_base;
use dsig_field::poly::{eq_eval, eq_table};
use dsig_field::{Ext5, Fp, Transcript, par};

use crate::domain::{mle_eval_coeffs, pow_point_base};

#[derive(Clone, Debug, PartialEq)]
pub struct Term {
    pub coef: Ext5,
    pub offset: usize,
    pub point: Vec<Ext5>,
}

/// `(c0, c2)` of `h(X) = c0 + c1 X + c2 X^2`, absorbed, and the new claim at the challenge.
pub fn sumcheck_step(t: &mut Transcript, claim: Ext5, msg: [Ext5; 2]) -> (Ext5, Ext5) {
    t.absorb_ext(b"whir/sumcheck", &msg);
    let r = t.challenge_ext();
    let [c0, c2] = msg;
    let c1 = claim - c0 - c0 - c2;
    (r, c0 + r * (c1 + r * c2))
}

/// `gamma, gamma^2, ...` for `n` new constraints.
pub fn powers_from_one(gamma: Ext5, n: usize) -> Vec<Ext5> {
    core::iter::successors(Some(gamma), |g| Some(*g * gamma)).take(n).collect()
}

/// `sum_j coef_j eq(head_j, r[offset_j..]) P(tail_j)` for the final polynomial `P` (monomial
/// coefficients on `final_vars` variables); `r` holds every sumcheck challenge.
pub fn final_weighted_sum(terms: &[Term], r: &[Ext5], final_poly: &[Ext5], final_vars: usize) -> Ext5 {
    terms
        .iter()
        .map(|term| {
            let head = term.point.len() - final_vars;
            let (h, tail) = term.point.split_at(head);
            term.coef * eq_eval(h, &r[term.offset..]) * mle_eval_coeffs(final_poly, tail)
        })
        .sum()
}

/// `(c0, c2)` of the dense sumcheck of `sum_x g(x) w(x)` binding variable 0.
pub fn dense_message(g: &[Ext5], w: &[Ext5]) -> [Ext5; 2] {
    let half = g.len() / 2;
    let (c0, c2) = par::fold_range(
        half,
        1 << 12,
        || (Ext5::ZERO, Ext5::ZERO),
        |(a, b), j| {
            let (g0, g1, w0, w1) = (g[2 * j], g[2 * j + 1], w[2 * j], w[2 * j + 1]);
            (a + g0 * w0, b + (g1 - g0) * (w1 - w0))
        },
        |x, y| (x.0 + y.0, x.1 + y.1),
    );
    [c0, c2]
}

/// Fold variable 0 of a hypercube table at `r`, in parallel.
pub fn fold_hyper(v: &[Ext5], r: Ext5) -> Vec<Ext5> {
    if r == Ext5::ZERO {
        return v.iter().step_by(2).copied().collect();
    }
    if r == Ext5::ONE {
        return v.iter().skip(1).step_by(2).copied().collect();
    }
    par::map_range(v.len() / 2, 1 << 13, |j| {
        let (lo, hi) = (v[2 * j], v[2 * j + 1]);
        if lo == hi { lo } else { lo + r * (hi - lo) }
    })
}

/// Fold variable 0 of monomial coefficients at `r`: `c'_j = c_2j + r c_2j+1`.
pub fn fold_coeffs(c: &[Ext5], r: Ext5) -> Vec<Ext5> {
    par::map_range(c.len().div_ceil(2), 1 << 13, |j| {
        let lo = c[2 * j];
        c.get(2 * j + 1).map_or(lo, |hi| lo + r * *hi)
    })
}

/// `w += coef eq(point, .)` for an extension point.
pub fn add_ext_term(w: &mut [Ext5], coef: Ext5, point: &[Ext5]) {
    let half = point.len() / 2;
    let lo = eq_table(&point[..half]);
    let hi = eq_table(&point[half..]);
    let width = lo.len();
    crate::domain::for_each_block_mut(w, width, 1 << 12, |off, part| {
        for (k, row) in part.chunks_exact_mut(width).enumerate() {
            let h = hi[off / width + k];
            if h == Ext5::ZERO {
                continue;
            }
            let s = coef * h;
            for (o, l) in row.iter_mut().zip(&lo) {
                if *l != Ext5::ZERO {
                    *o += s * *l;
                }
            }
        }
    });
}

/// `w += sum_j coefs_j eq(pow(y_j), .)` for base-field points `y_j`, via the split
/// `eq(p, (lo, hi)) = eq(p_lo, lo) eq(p_hi, hi)`: per row, `5 |ys|` lazily reduced products
/// per entry.
pub fn add_base_pow_terms(w: &mut [Ext5], coefs: &[Ext5], ys: &[Fp]) {
    if ys.is_empty() {
        return;
    }
    let vars = w.len().trailing_zeros() as usize;
    let a = vars / 2;
    let width = 1usize << a;
    let n = ys.len();
    let mut lo_t = vec![Fp::ZERO; width * n];
    let mut his = Vec::with_capacity(n);
    for (j, y) in ys.iter().enumerate() {
        let p = pow_point_base(*y, vars);
        for (lo, v) in eq_table(&p[..a]).into_iter().enumerate() {
            lo_t[lo * n + j] = v;
        }
        his.push(eq_table(&p[a..]));
    }
    crate::domain::for_each_block_mut(w, width, 1 << 12, |off, part| {
        let mut u = vec![Ext5::ZERO; n];
        for (k, row) in part.chunks_exact_mut(width).enumerate() {
            let hi = off / width + k;
            for (uj, (c, h)) in u.iter_mut().zip(coefs.iter().zip(&his)) {
                *uj = c.mul_base(h[hi]);
            }
            for (lo, o) in row.iter_mut().enumerate() {
                *o += dot_base(&u, &lo_t[lo * n..(lo + 1) * n]);
            }
        }
    });
}

/// `<a, b>` in parallel.
pub fn inner(a: &[Ext5], b: &[Ext5]) -> Ext5 {
    par::fold_range(a.len(), 1 << 12, || Ext5::ZERO, |s, j| s + a[j] * b[j], |x, y| x + y)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::pow_point;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn weight_kernels_match_eq_tables() {
        let mut rng = SplitMix64::new(3);
        let vars = 7;
        let mut w = vec![Ext5::ZERO; 1 << vars];
        let coefs: Vec<Ext5> = (0..5).map(|_| rng.ext5()).collect();
        let ys: Vec<Fp> = (0..5).map(|_| rng.fp()).collect();
        add_base_pow_terms(&mut w, &coefs, &ys);
        let z: Vec<Ext5> = (0..vars).map(|_| rng.ext5()).collect();
        let cz = rng.ext5();
        add_ext_term(&mut w, cz, &z);
        let mut expect = vec![Ext5::ZERO; 1 << vars];
        for (c, y) in coefs.iter().zip(&ys) {
            let t = eq_table(&pow_point(Ext5::from_base(*y), vars));
            expect.iter_mut().zip(&t).for_each(|(e, v)| *e += *c * *v);
        }
        eq_table(&z).iter().zip(expect.iter_mut()).for_each(|(v, e)| *e += cz * *v);
        assert_eq!(w, expect);
    }
}
