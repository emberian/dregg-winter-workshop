// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The cyclic algebra of `R = Z[X, W] / (X^n + 1, O_W)` (`O_W = C_127^(7)`, `deg_W = 18`) under
//! `tau = (X -> X^5, W -> sigma(W))`, and its matrix-product (PPMM) form, after eprint 2026/3066 Theorems 1 and 3.
//!
//! **Group.** `K = Q(zeta_2n) Q(eta_127)` with `gcd(2n, 127) = 1`, so `Gal(K / Q) = (Z/2n)^* x C_18`. For
//! `n = 512` that is `(C_2 x C_256) x (C_2 x C_9) = C_2 x C_2 x C_2304` (`C_256 x C_9 = C_2304`). The group is not
//! cyclic; its exponent, and so the largest cyclic subgroup, is `lcm(256, 18) = lcm(256, 9) = 2304`, and
//! `tau = (5, sigma)` generates one. [`gal_torsion_count`] pins the isomorphism class by counting `m`-torsion.
//!
//! **Algebra.** `d = ord(tau) = lcm(n / 2, 18)`. `Lambda = (+)_{t < d} R tau^t` with
//! `(x tau^a)(y tau^b) = x tau^a(y) tau^(a + b)` acts on `R` by `f(v) = sum_t x_t tau^t(v)`. The fixed ring of
//! `tau` has rank `18 n / d = 4`, and modulo a prime `q = 1 mod 2n * 127` the `18 n` evaluation points of `R`
//! fall into `4` `tau`-orbits `p_i = tau^i p_0` of length `d`. On orbit `O`,
//! `(f v)(p_i) = sum_t x_t(p_i) v(p_(i + t))`, so `f |-> (M_O(f))_O`, `M_O(f)[i][i + t] = x_t(p_i)`, is an
//! isomorphism `Lambda (x) F_q -> M_d(F_q)^4`, and a product in `Lambda` is four `d x d` matrix products
//! ([`CyclicAlgebra::mul_ppmm`]).
//!
//! For `n = 512` this gives `d = 2304` over a rank-4 fixed ring. 3066 gets `d b = N / 2` over a power-of-two ring
//! of the same size; here `4 d = N = 9216`, but the four orbits are over a degree-4 base, not a batch.
//! The plaintext primes `T_PRIMES` are `1 mod 127` but not `1 mod 1024`, so an exact-plaintext PPMM modulo `t`
//! does not get the `4 x M_2304` split from slots; that needs `t = 1 mod 2n * 127`.

use crate::c127_ctct_lora::{normal_basis_mul_table, C127Ring, DEG_W, RNS_PRIMES};

fn mulmod(a: u64, b: u64, m: u64) -> u64 {
    ((a as u128 * b as u128) % m as u128) as u64
}

fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

fn lcm(a: u64, b: u64) -> u64 {
    a / gcd(a, b) * b
}

/// Multiplicative order of a unit `u` modulo `m`.
pub fn mult_order(u: u64, m: u64) -> u64 {
    assert_eq!(gcd(u, m), 1);
    let (mut x, mut k) = (u % m, 1);
    while x != 1 % m {
        x = mulmod(x, u, m);
        k += 1;
    }
    k
}

/// Order of `(u, w)` in `(Z/2n)^* x Z/18`.
pub fn gal_order(two_n: u64, u: u64, w: u64) -> u64 {
    lcm(mult_order(u, two_n), DEG_W as u64 / gcd(w % DEG_W as u64, DEG_W as u64))
}

/// `#{g in (Z/2n)^* x Z/18 : g^m = 1}`, by enumeration.
pub fn gal_torsion_count(two_n: u64, m: u64) -> usize {
    (1..two_n)
        .step_by(2)
        .flat_map(|u| (0..DEG_W as u64).map(move |w| (u, w)))
        .filter(|&(u, w)| m % gal_order(two_n, u, w) == 0)
        .count()
}

/// `#{g : g^m = 1}` in `C_(n_1) x ... x C_(n_k)`: `prod_i gcd(m, n_i)`.
pub fn cyclic_product_torsion(factors: &[u64], m: u64) -> usize {
    factors.iter().map(|&f| gcd(m, f) as usize).product()
}

/// `tau` on evaluation points `(slot l, NTT index x)` of `R` modulo `RNS_PRIMES[0]`.
fn tau_point(ring: &C127Ring, (l, x): (usize, usize)) -> (usize, usize) {
    ((l + 1) % DEG_W, ring.galois_index(0, 5, x))
}

/// The `tau`-orbits of the `18 n` evaluation points, each listed as `p_0, tau p_0, tau^2 p_0, ...`.
pub fn tau_orbits(ring: &C127Ring) -> Vec<Vec<(usize, usize)>> {
    let n = ring.n;
    let mut seen = vec![false; DEG_W * n];
    let mut orbits = Vec::new();
    for start in 0..DEG_W * n {
        if seen[start] {
            continue;
        }
        let mut orbit = Vec::new();
        let mut p = (start / n, start % n);
        while !seen[p.0 * n + p.1] {
            seen[p.0 * n + p.1] = true;
            orbit.push(p);
            p = tau_point(ring, p);
        }
        assert_eq!(p, (start / n, start % n), "tau permutes the points");
        orbits.push(orbit);
    }
    orbits
}

/// `R` modulo `q = RNS_PRIMES[0]` in the coefficient domain, `[w n + x]` (normal basis `eta_w`, monomial `X^x`).
pub struct CoefRing {
    pub n: usize,
    pub q: u64,
    table: Vec<[[i64; DEG_W]; DEG_W]>,
}

impl CoefRing {
    pub fn new(n: usize) -> Self {
        Self { n, q: RNS_PRIMES[0], table: normal_basis_mul_table() }
    }

    pub fn len(&self) -> usize {
        DEG_W * self.n
    }

    /// Schoolbook product: negacyclic convolution per pair of normal-basis coordinates, then the integer
    /// structure constants `eta_a eta_b = sum_k c[a][b][k] eta_k`.
    pub fn mul(&self, a: &[u64], b: &[u64]) -> Vec<u64> {
        let (n, q) = (self.n, self.q);
        let mut out = vec![0u64; self.len()];
        for wa in 0..DEG_W {
            for wb in 0..DEG_W {
                let mut conv = vec![0u64; n];
                for i in 0..n {
                    let ai = a[wa * n + i];
                    if ai == 0 {
                        continue;
                    }
                    for j in 0..n {
                        let v = mulmod(ai, b[wb * n + j], q);
                        let (k, neg) = if i + j < n { (i + j, false) } else { (i + j - n, true) };
                        conv[k] = if neg { (conv[k] + q - v) % q } else { (conv[k] + v) % q };
                    }
                }
                for k in 0..DEG_W {
                    let c = self.table[wa][wb][k];
                    if c == 0 {
                        continue;
                    }
                    let cm = c.rem_euclid(q as i64) as u64;
                    for x in 0..n {
                        out[k * n + x] = (out[k * n + x] + mulmod(cm, conv[x], q)) % q;
                    }
                }
            }
        }
        out
    }

    /// `tau(a)`: `X^x -> X^(5 x mod 2n)` (sign past `n`), `eta_w -> sigma(eta_w) = eta_(w + 1)`.
    pub fn tau(&self, a: &[u64]) -> Vec<u64> {
        let (n, q) = (self.n, self.q);
        let mut out = vec![0u64; self.len()];
        for w in 0..DEG_W {
            for x in 0..n {
                let e = (5 * x) % (2 * n);
                let (pos, neg) = if e < n { (e, false) } else { (e - n, true) };
                let v = a[w * n + x];
                let d = &mut out[((w + 1) % DEG_W) * n + pos];
                *d = if neg { (*d + q - v) % q } else { (*d + v) % q };
            }
        }
        out
    }

    pub fn tau_pow(&self, a: &[u64], k: usize) -> Vec<u64> {
        (0..k).fold(a.to_vec(), |acc, _| self.tau(&acc))
    }
}

/// `Lambda = (+)_{t < d} R tau^t`; an element is `d` coefficient-domain ring elements `x_t`.
pub struct CyclicAlgebra {
    pub ring: CoefRing,
    pub d: usize,
}

impl CyclicAlgebra {
    pub fn new(n: usize) -> Self {
        Self { ring: CoefRing::new(n), d: lcm(n as u64 / 2, DEG_W as u64) as usize }
    }

    /// `sum_{a, b} x_a tau^a(y_b) tau^(a + b mod d)` in the coefficient domain.
    pub fn mul_naive(&self, f: &[Vec<u64>], g: &[Vec<u64>]) -> Vec<Vec<u64>> {
        let (d, q) = (self.d, self.ring.q);
        let mut out = vec![vec![0u64; self.ring.len()]; d];
        for (bi, y) in g.iter().enumerate() {
            let mut ty = y.clone();
            for (a, x) in f.iter().enumerate() {
                let prod = self.ring.mul(x, &ty);
                for (o, p) in out[(a + bi) % d].iter_mut().zip(prod) {
                    *o = (*o + p) % q;
                }
                ty = self.ring.tau(&ty);
            }
        }
        out
    }

    /// `f(v) = sum_t x_t tau^t(v)`.
    pub fn apply(&self, f: &[Vec<u64>], v: &[u64]) -> Vec<u64> {
        let q = self.ring.q;
        let mut out = vec![0u64; self.ring.len()];
        let mut tv = v.to_vec();
        for x in f {
            for (o, p) in out.iter_mut().zip(self.ring.mul(x, &tv)) {
                *o = (*o + p) % q;
            }
            tv = self.ring.tau(&tv);
        }
        out
    }

    fn to_eval(&self, er: &C127Ring, a: &[u64]) -> Vec<u64> {
        let ctx = er.pr[0].ctx();
        let mut v: Vec<u64> = a.iter().map(|&c| ctx.to_mont(c)).collect();
        er.fwd_r(0, &mut v);
        v
    }

    fn from_eval(&self, er: &C127Ring, mut v: Vec<u64>) -> Vec<u64> {
        er.inv_r(0, &mut v);
        let ctx = er.pr[0].ctx();
        v.iter().map(|&c| ctx.from_mont(c)).collect()
    }

    /// The `d x d` matrices `M_O(f)[i][(i + t) mod d] = x_t(p_i)`, one per orbit (Montgomery form).
    pub fn matrices(&self, er: &C127Ring, orbits: &[Vec<(usize, usize)>], f: &[Vec<u64>]) -> Vec<Vec<u64>> {
        let (d, n) = (self.d, er.n);
        let ev: Vec<Vec<u64>> = f.iter().map(|x| self.to_eval(er, x)).collect();
        orbits
            .iter()
            .map(|orb| {
                assert_eq!(orb.len(), d);
                let mut m = vec![0u64; d * d];
                for (i, &(l, x)) in orb.iter().enumerate() {
                    for (t, et) in ev.iter().enumerate() {
                        m[i * d + (i + t) % d] = et[l * n + x];
                    }
                }
                m
            })
            .collect()
    }

    /// The inverse of [`Self::matrices`].
    pub fn from_matrices(&self, er: &C127Ring, orbits: &[Vec<(usize, usize)>], ms: &[Vec<u64>]) -> Vec<Vec<u64>> {
        let (d, n) = (self.d, er.n);
        let mut ev = vec![vec![0u64; DEG_W * n]; d];
        for (orb, m) in orbits.iter().zip(ms) {
            for (i, &(l, x)) in orb.iter().enumerate() {
                for (t, et) in ev.iter_mut().enumerate() {
                    et[l * n + x] = m[i * d + (i + t) % d];
                }
            }
        }
        ev.into_iter().map(|v| self.from_eval(er, v)).collect()
    }

    /// `f g` as four `d x d` matrix products modulo `q` (PPMM).
    pub fn mul_ppmm(&self, er: &C127Ring, orbits: &[Vec<(usize, usize)>], f: &[Vec<u64>], g: &[Vec<u64>]) -> Vec<Vec<u64>> {
        let d = self.d;
        let ctx = er.pr[0].ctx();
        let q = er.pr[0].p;
        let (mf, mg) = (self.matrices(er, orbits, f), self.matrices(er, orbits, g));
        let prod: Vec<Vec<u64>> = mf
            .iter()
            .zip(&mg)
            .map(|(a, b)| {
                let mut c = vec![0u64; d * d];
                for i in 0..d {
                    for k in 0..d {
                        let aik = a[i * d + k];
                        for j in 0..d {
                            let s = c[i * d + j] + ctx.mul(aik, b[k * d + j]);
                            c[i * d + j] = if s >= q { s - q } else { s };
                        }
                    }
                }
                c
            })
            .collect();
        self.from_matrices(er, orbits, &prod)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn divisors(m: u64) -> Vec<u64> {
        (1..=m).filter(|d| m % d == 0).collect()
    }

    #[test]
    fn galois_group_of_degree_9216_is_c2_c2_c2304() {
        let two_n = 1024;
        assert_eq!(mult_order(5, two_n), 256);
        assert_eq!(gcd(256, 18), 2);
        assert_eq!(lcm(256, 18), 2304);
        assert_eq!(lcm(256, 9), 2304);
        // `tau = (5, sigma)` has order 2304.
        assert_eq!(gal_order(two_n, 5, 1), 2304);
        let order = 512 * DEG_W as u64;
        assert_eq!(order, 9216);
        // The m-torsion counts of a finite abelian group fix its isomorphism class.
        for m in divisors(order) {
            assert_eq!(gal_torsion_count(two_n, m), cyclic_product_torsion(&[2, 2, 2304], m), "m = {m}");
        }
        // Refutations: not cyclic, and `C_2 x C_256 x C_18` is not `C_2 x C_4608`.
        assert_eq!(gal_torsion_count(two_n, 2304), 9216, "exponent 2304: no element of order 4608 or 9216");
        assert_ne!(gal_torsion_count(two_n, 2), cyclic_product_torsion(&[2, 4608], 2));
        assert_ne!(gal_torsion_count(two_n, 2), cyclic_product_torsion(&[9216], 2));
        let max = (1..two_n)
            .step_by(2)
            .flat_map(|u| (0..18).map(move |w| gal_order(two_n, u, w)))
            .max()
            .unwrap();
        assert_eq!(max, 2304);
    }

    #[test]
    fn tau_has_four_orbits_of_length_2304_at_n_512() {
        let ring = C127Ring::new(512);
        let orbits = tau_orbits(&ring);
        assert_eq!(orbits.len(), 4);
        assert!(orbits.iter().all(|o| o.len() == 2304));
        for n in [4usize, 8, 16, 64] {
            let r = C127Ring::new(n);
            let d = lcm(n as u64 / 2, 18) as usize;
            let orbits = tau_orbits(&r);
            assert!(orbits.len() == 4 && orbits.iter().all(|o| o.len() == d), "n = {n}");
        }
    }

    fn rnd(seed: &mut u64, len: usize, q: u64) -> Vec<u64> {
        (0..len)
            .map(|_| {
                *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                (*seed >> 11) % q
            })
            .collect()
    }

    #[test]
    fn coefficient_ring_and_tau_agree_with_the_evaluation_domain() {
        let n = 8;
        let (cr, er) = (CoefRing::new(n), C127Ring::new(n));
        let alg = CyclicAlgebra::new(n);
        let mut s = 7u64;
        let (a, b) = (rnd(&mut s, cr.len(), cr.q), rnd(&mut s, cr.len(), cr.q));
        let (ea, eb, eab) = (alg.to_eval(&er, &a), alg.to_eval(&er, &b), alg.to_eval(&er, &cr.mul(&a, &b)));
        let ctx = er.pr[0].ctx();
        assert!(ea.iter().zip(&eb).zip(&eab).all(|((&x, &y), &z)| ctx.mul(x, y) == z), "product is pointwise");
        let eta = alg.to_eval(&er, &cr.tau(&a));
        for l in 0..DEG_W {
            for x in 0..n {
                let (l2, x2) = tau_point(&er, (l, x));
                assert_eq!(eta[l * n + x], ea[l2 * n + x2], "(tau a)(p) = a(tau p)");
            }
        }
        // `tau` is a ring automorphism of order exactly `d`.
        assert_eq!(cr.tau(&cr.mul(&a, &b)), cr.mul(&cr.tau(&a), &cr.tau(&b)));
        assert_eq!(cr.tau_pow(&a, alg.d), a);
        assert_ne!(cr.tau_pow(&a, alg.d / 2), a);
        assert_ne!(cr.tau_pow(&a, alg.d / 3), a);
    }

    #[test]
    fn cyclic_algebra_product_is_composition_and_equals_ppmm() {
        let n = 8;
        let alg = CyclicAlgebra::new(n);
        let er = C127Ring::new(n);
        let orbits = tau_orbits(&er);
        assert_eq!((alg.d, orbits.len()), (36, 4));
        let q = alg.ring.q;
        let mut s = 0xC0FFEEu64;
        let f: Vec<Vec<u64>> = (0..alg.d).map(|_| rnd(&mut s, alg.ring.len(), q)).collect();
        let g: Vec<Vec<u64>> = (0..alg.d).map(|_| rnd(&mut s, alg.ring.len(), q)).collect();
        let v = rnd(&mut s, alg.ring.len(), q);
        let fg = alg.mul_naive(&f, &g);
        assert_eq!(alg.apply(&fg, &v), alg.apply(&f, &alg.apply(&g, &v)), "Lambda acts on R");
        // The map to `M_d(F_q)^4` is a bijection and turns the algebra product into four matrix products.
        assert_eq!(alg.from_matrices(&er, &orbits, &alg.matrices(&er, &orbits, &f)), f);
        assert_eq!(alg.mul_ppmm(&er, &orbits, &f, &g), fg);
        // Falsifier: listing each orbit against `tau` (`p_0, tau^-1 p_0, ...`) breaks multiplicativity.
        let shifted: Vec<Vec<(usize, usize)>> = orbits
            .iter()
            .map(|o| (0..o.len()).map(|i| o[(o.len() - i) % o.len()]).collect::<Vec<_>>())
            .collect();
        assert_ne!(alg.mul_ppmm(&er, &shifted, &f, &g), fg, "orbit order must follow tau");
        // Falsifier: one perturbed matrix entry is caught.
        let mut mf = alg.matrices(&er, &orbits, &f);
        mf[2][5] = er.pr[0].ctx().to_mont((er.pr[0].ctx().from_mont(mf[2][5]) + 1) % q);
        assert_ne!(alg.from_matrices(&er, &orbits, &mf), f);
    }
}
