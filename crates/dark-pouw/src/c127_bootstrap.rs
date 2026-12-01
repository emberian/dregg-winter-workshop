// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Exact homomorphic refresh for the C127 ring at toy parameters: bootstrapping with an integrated truncation
//! `x -> round(x M / p)`, checked bit for bit against decrypt, truncate, re-encrypt
//! (`notes/fhe-exact-bootstrap.md`).
//!
//! Self-contained: the deployed scheme (`c127_ctct_lora`) fixes two data primes and a CRT pair of plaintext
//! primes at compile time, and the refresh needs a single prime-power plaintext modulus `p^e` and a modulus
//! chain. This module reuses only [`normal_basis_mul_table`] from it and keeps its own naive arithmetic, sized
//! for `n = 4` (`N = 72`). It is a correctness reference, not a fast or secure implementation: the toy ring has
//! no security and the sampler is a deterministic test PRNG.
//!
//! **Ring.** `R = Z[X, W] / (X^n + 1, O_W)`, `O_W = C_127^(7)` with normal basis `eta_0 .. eta_17`
//! (`eta_w = sum_{h in <2>} zeta^(3^w h)`). An element is stored as `18 n` coefficients, index `w n + i` for
//! `eta_w X^i`.
//!
//! **Slots.** For a modulus `m = p^e` with `p = 1 mod 127` and `p = 1 mod 2n`, `R / m = (Z / m)^(18 n)`: slot
//! `(l, k)` evaluates `eta_w -> omega_((l + w) mod 18)` (the deployed `slot_matrices` ordering) and
//! `X -> psi^(2k + 1)`, with `zeta` and `psi` Teichmüller lifts of roots modulo `p`, so the slot maps modulo
//! `p, p^2, p^3` are reductions of one another. The same transform with `m` a chain prime is the evaluation
//! domain of the ciphertext arithmetic.
//!
//! **Values.** The integers the C127 client truncates are `W`-slot values of each `X` coefficient,
//! `v[l][i] = sum_w omega_(l + w) a[w][i]` (the deployed `TMod` encoding, here modulo `p^e`).
//!
//! Stages (see the note, section 6): 1 encoding modulo `p^e`; 2 digit-retain polynomials; 3 leveled chain,
//! BGV mod-switch, `ct x ct` with relinearization; 4 Galois maps and the slot linear maps; 5 ModRaise and the
//! refresh.

use crate::c127_ctct_lora::{normal_basis_mul_table, DEG_W};

pub const NW: usize = DEG_W;
/// Toy ring degree in `X`.
pub const TOY_N: usize = 4;
/// Toy plaintext prime: `= 1 mod 127 * 8`, so every slot of `R / p^e` has degree 1 at `n = 4`.
pub const TOY_P: u64 = 3_049;

// ---------------------------------------------------------------------------------------------------------
// Modular arithmetic for moduli below 2^62.

#[inline]
pub(crate) fn mulmod(a: u64, b: u64, m: u64) -> u64 {
    ((a as u128 * b as u128) % m as u128) as u64
}

#[inline]
pub(crate) fn addmod(a: u64, b: u64, m: u64) -> u64 {
    let s = a + b;
    if s >= m {
        s - m
    } else {
        s
    }
}

#[inline]
pub(crate) fn submod(a: u64, b: u64, m: u64) -> u64 {
    if a >= b {
        a - b
    } else {
        a + m - b
    }
}

pub(crate) fn powmod(mut b: u64, mut e: u64, m: u64) -> u64 {
    let mut acc = 1 % m;
    b %= m;
    while e > 0 {
        if e & 1 == 1 {
            acc = mulmod(acc, b, m);
        }
        b = mulmod(b, b, m);
        e >>= 1;
    }
    acc
}

/// Inverse modulo any `m` by extended Euclid; `None` if `gcd(a, m) != 1`.
pub(crate) fn invmod(a: u64, m: u64) -> Option<u64> {
    let (mut r0, mut r1) = (m as i128, (a % m) as i128);
    let (mut s0, mut s1) = (0i128, 1i128);
    while r1 != 0 {
        let q = r0 / r1;
        (r0, r1) = (r1, r0 - q * r1);
        (s0, s1) = (s1, s0 - q * s1);
    }
    (r0 == 1).then(|| s0.rem_euclid(m as i128) as u64)
}

/// `v mod m` for a signed `v`.
#[inline]
pub(crate) fn from_i128(v: i128, m: u64) -> u64 {
    v.rem_euclid(m as i128) as u64
}

/// Centred representative in `(-m/2, m/2]`.
#[inline]
pub(crate) fn centered(v: u64, m: u64) -> i64 {
    if v > m / 2 {
        v as i64 - m as i64
    } else {
        v as i64
    }
}

/// Inverse of a square matrix modulo `m = p^e` (pivots must be units, i.e. nonzero modulo `p`).
fn mat_inv(a: &[Vec<u64>], m: u64, p: u64) -> Vec<Vec<u64>> {
    let d = a.len();
    let mut a: Vec<Vec<u64>> = a.to_vec();
    let mut inv: Vec<Vec<u64>> = (0..d).map(|i| (0..d).map(|j| (i == j) as u64).collect()).collect();
    for col in 0..d {
        let piv = (col..d).find(|&r| a[r][col] % p != 0).expect("matrix is not invertible modulo p");
        a.swap(piv, col);
        inv.swap(piv, col);
        let pinv = invmod(a[col][col], m).unwrap();
        for k in 0..d {
            a[col][k] = mulmod(a[col][k], pinv, m);
            inv[col][k] = mulmod(inv[col][k], pinv, m);
        }
        for r in 0..d {
            if r != col && a[r][col] != 0 {
                let f = a[r][col];
                for k in 0..d {
                    a[r][k] = submod(a[r][k], mulmod(f, a[col][k], m), m);
                    inv[r][k] = submod(inv[r][k], mulmod(f, inv[col][k], m), m);
                }
            }
        }
    }
    inv
}

// ---------------------------------------------------------------------------------------------------------
// Stage 1: slot transforms modulo p^e (and modulo chain primes).

/// A root of unity of order `r` modulo `p^e` that is the Teichmüller lift of a primitive `r`-th root modulo
/// `p` (`r | p - 1`, `r` = 127 or a power of two). Deterministic: the first base `g = 2, 3, ..` that works.
pub fn teichmuller_root(p: u64, e: u32, r: u64) -> u64 {
    assert_eq!((p - 1) % r, 0, "r must divide p - 1");
    let m = p.pow(e);
    for g in 2u64.. {
        let z = powmod(g, (p - 1) / r, p);
        let primitive = if r.is_power_of_two() { powmod(z, r / 2, p) == p - 1 } else { z != 1 };
        if primitive {
            return powmod(z, p.pow(e - 1), m);
        }
    }
    unreachable!()
}

/// The slot transform of `R / m` for `m = p^e` (`e = 1` for a chain prime).
#[derive(Clone)]
pub struct SlotTr {
    pub n: usize,
    pub p: u64,
    pub m: u64,
    /// `wf[l][w] = omega_((l + w) mod 18)`, `wi` its inverse.
    pub wf: Vec<Vec<u64>>,
    pub wi: Vec<Vec<u64>>,
    /// `xf[k][i] = psi_k^i`, `psi_k = psi^(2k + 1)`; `xi` its inverse.
    pub xf: Vec<Vec<u64>>,
    pub xi: Vec<Vec<u64>>,
    /// `psi`, a primitive `2n`-th root of unity modulo `m`.
    pub psi: u64,
}

impl SlotTr {
    pub fn new(p: u64, e: u32, n: usize) -> Self {
        assert!(n.is_power_of_two() && n >= 1);
        assert_eq!((p - 1) % 127, 0, "p must be 1 mod 127");
        assert_eq!((p - 1) % (2 * n as u64), 0, "p must be 1 mod 2n");
        let m = p.pow(e);
        assert!(m < 1 << 62);
        let zeta = teichmuller_root(p, e, 127);
        let psi = teichmuller_root(p, e, 2 * n as u64);
        let h7: Vec<u64> = (0..7).map(|i| 1u64 << i).collect();
        let omega: Vec<u64> = (0..NW)
            .map(|k| {
                let g = powmod(3, k as u64, 127);
                h7.iter().fold(0u64, |acc, &h| addmod(acc, powmod(zeta, (g * h) % 127, m), m))
            })
            .collect();
        let wf: Vec<Vec<u64>> = (0..NW).map(|l| (0..NW).map(|w| omega[(l + w) % NW]).collect()).collect();
        let xf: Vec<Vec<u64>> =
            (0..n).map(|k| (0..n).map(|i| powmod(powmod(psi, 2 * k as u64 + 1, m), i as u64, m)).collect()).collect();
        let wi = mat_inv(&wf, m, p);
        let xi = mat_inv(&xf, m, p);
        Self { n, p, m, wf, wi, xf, xi, psi }
    }

    pub fn len(&self) -> usize {
        NW * self.n
    }

    /// Coefficients `[w n + i]` to slots `[l n + k]`.
    pub fn forward(&self, a: &[u64]) -> Vec<u64> {
        let (n, m) = (self.n, self.m);
        let mut tmp = vec![0u64; NW * n];
        for w in 0..NW {
            for k in 0..n {
                tmp[w * n + k] = (0..n).fold(0u64, |acc, i| addmod(acc, mulmod(a[w * n + i], self.xf[k][i], m), m));
            }
        }
        let mut v = vec![0u64; NW * n];
        for l in 0..NW {
            for k in 0..n {
                v[l * n + k] = (0..NW).fold(0u64, |acc, w| addmod(acc, mulmod(self.wf[l][w], tmp[w * n + k], m), m));
            }
        }
        v
    }

    /// Slots `[l n + k]` to coefficients `[w n + i]`.
    pub fn inverse(&self, v: &[u64]) -> Vec<u64> {
        let (n, m) = (self.n, self.m);
        let mut tmp = vec![0u64; NW * n];
        for w in 0..NW {
            for k in 0..n {
                tmp[w * n + k] = (0..NW).fold(0u64, |acc, l| addmod(acc, mulmod(self.wi[w][l], v[l * n + k], m), m));
            }
        }
        let mut a = vec![0u64; NW * n];
        for w in 0..NW {
            for i in 0..n {
                a[w * n + i] = (0..n).fold(0u64, |acc, k| addmod(acc, mulmod(self.xi[i][k], tmp[w * n + k], m), m));
            }
        }
        a
    }

    /// C127 values `[l n + i]` (`W`-slot `l`, `X` coefficient `i`) to coefficients: the `TMod::encode` map.
    pub fn encode_values(&self, vals: &[u64]) -> Vec<u64> {
        self.w_apply(&self.wi, vals)
    }

    /// Coefficients to C127 values: the `TMod::decode` map.
    pub fn decode_values(&self, a: &[u64]) -> Vec<u64> {
        self.w_apply(&self.wf, a)
    }

    fn w_apply(&self, mat: &[Vec<u64>], x: &[u64]) -> Vec<u64> {
        let (n, m) = (self.n, self.m);
        let mut out = vec![0u64; NW * n];
        for r in 0..NW {
            for i in 0..n {
                out[r * n + i] = (0..NW).fold(0u64, |acc, c| addmod(acc, mulmod(mat[r][c], x[c * n + i], m), m));
            }
        }
        out
    }
}

/// The ring product in the coefficient domain modulo `m`, from the normal-basis multiplication table and the
/// negacyclic product in `X`. Independent of [`SlotTr`]; the reference the slot product is checked against.
pub fn ring_mul_naive(x: &[u64], y: &[u64], n: usize, m: u64) -> Vec<u64> {
    let table = normal_basis_mul_table();
    let mut out = vec![0u64; NW * n];
    for a in 0..NW {
        for b in 0..NW {
            for i in 0..n {
                let xa = x[a * n + i];
                if xa == 0 {
                    continue;
                }
                for j in 0..n {
                    let prod = mulmod(xa, y[b * n + j], m);
                    let (deg, neg) = ((i + j) % n, i + j >= n);
                    for k in 0..NW {
                        let c = table[a][b][k];
                        if c == 0 {
                            continue;
                        }
                        let term = mulmod(prod, from_i128(c as i128, m), m);
                        let slot = &mut out[k * n + deg];
                        *slot = if neg { submod(*slot, term, m) } else { addmod(*slot, term, m) };
                    }
                }
            }
        }
    }
    out
}

// ---------------------------------------------------------------------------------------------------------
// Stage 2: digit-retain polynomials modulo p^e.

/// Coefficients (ascending, modulo `p^e`) of a polynomial `f` with `f(a + p z) = a (mod p^e)` for every
/// integer `|a| <= bound` and every `z`.
///
/// Construction: Hermite interpolation with every node `a` of multiplicity `e`, `f(a) = a` and
/// `f^(j)(a) / j! = 0` for `0 < j < e`. Then the Taylor expansion `f(a + p z) = sum_j f^(j)(a) / j! (p z)^j`
/// (integer coefficients for an integer polynomial) leaves `a` modulo `p^e`. The nodes are distinct modulo `p`
/// (`2 bound < p`), so every divided-difference denominator is a unit. Degree `e (2 bound + 1) - 1`.
///
/// `bound = (p - 1) / 2` is the full-range lowest-digit retain of Chen and Han (eprint 2022/1363, Lemma 4),
/// here of degree `2p - 1` for `e = 2` instead of their `p`: the Hermite form is simpler to check and costs one
/// level more. Smaller bounds are the bounded-digit polynomials of the refresh (noise digit, lift).
pub fn digit_retain_poly(p: u64, e: u32, bound: u64) -> Vec<u64> {
    assert!(2 * bound < p, "nodes must be distinct modulo p");
    let m = p.pow(e);
    let mult = e as usize;
    let nodes: Vec<i64> = (-(bound as i64)..=bound as i64).collect();
    let zs: Vec<i64> = nodes.iter().flat_map(|&a| std::iter::repeat(a).take(mult)).collect();
    let d = zs.len();
    // Inverses of the node differences 1 ..= 2 bound.
    let inv_diff: Vec<u64> = (0..=2 * bound).map(|x| if x == 0 { 0 } else { invmod(x, m).unwrap() }).collect();
    let mut q: Vec<u64> = zs.iter().map(|&a| from_i128(a as i128, m)).collect();
    for r in 1..d {
        for k in (r..d).rev() {
            if zs[k] == zs[k - r] {
                // A divided difference over `r + 1` equal nodes is `f^(r)(a) / r!`, here 0 (`r < e`).
                q[k] = 0;
            } else {
                let diff = zs[k] - zs[k - r];
                debug_assert!(diff > 0);
                q[k] = mulmod(submod(q[k], q[k - 1], m), inv_diff[diff as usize], m);
            }
        }
    }
    // Newton form `q[0] + (x - z_0)(q[1] + (x - z_1)(..))` to monomials.
    let mut poly = vec![q[d - 1]];
    for r in (0..d - 1).rev() {
        let z = from_i128(zs[r] as i128, m);
        let mut next = vec![0u64; poly.len() + 1];
        for (i, &c) in poly.iter().enumerate() {
            next[i + 1] = addmod(next[i + 1], c, m);
            next[i] = submod(next[i], mulmod(c, z, m), m);
        }
        next[0] = addmod(next[0], q[r], m);
        poly = next;
    }
    poly
}

/// Horner evaluation modulo `m`.
pub fn poly_eval(coeffs: &[u64], x: u64, m: u64) -> u64 {
    coeffs.iter().rev().fold(0u64, |acc, &c| addmod(mulmod(acc, x, m), c, m))
}

/// Balanced lowest digit of `x` modulo `p`, in `(-p/2, p/2)` (`p` odd).
pub fn balanced_digit(x: u64, p: u64) -> i64 {
    centered(x % p, p)
}

/// `f(x)` at every `x = start, start + 1, .., start + count - 1` modulo `m`, by forward differences: `deg + 1`
/// Horner evaluations to seed, then `deg` additions per point. For exhaustive checks over `Z / m`.
pub fn poly_eval_range(coeffs: &[u64], start: u64, count: usize, m: u64) -> Vec<u64> {
    let deg = coeffs.len() - 1;
    let mut diffs: Vec<u64> = (0..=deg as u64).map(|j| poly_eval(coeffs, (start + j) % m, m)).collect();
    for lvl in 1..=deg {
        for j in (lvl..=deg).rev() {
            diffs[j] = submod(diffs[j], diffs[j - 1], m);
        }
    }
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(diffs[0]);
        for j in 0..deg {
            diffs[j] = addmod(diffs[j], diffs[j + 1], m);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::par::par_map;

    /// Deterministic test PRNG (splitmix64).
    pub(super) struct Rng(pub u64);
    impl Rng {
        pub fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        }
        pub fn below(&mut self, m: u64) -> u64 {
            self.next() % m
        }
    }

    // ----- stage 1 -----

    #[test]
    fn toy_prime_splits_every_slot() {
        assert_eq!((TOY_P - 1) % (127 * 2 * TOY_N as u64), 0);
        assert!((2..TOY_P).take_while(|d| d * d <= TOY_P).all(|d| TOY_P % d != 0));
    }

    #[test]
    fn slot_transform_round_trips_and_ring_product_is_slotwise_modulo_p_e() {
        let mut rng = Rng(1);
        for e in 1..=3 {
            let tr = SlotTr::new(TOY_P, e, TOY_N);
            let m = tr.m;
            for _ in 0..4 {
                let a: Vec<u64> = (0..tr.len()).map(|_| rng.below(m)).collect();
                let b: Vec<u64> = (0..tr.len()).map(|_| rng.below(m)).collect();
                assert_eq!(tr.inverse(&tr.forward(&a)), a, "e = {e}");
                assert_eq!(tr.forward(&tr.inverse(&a)), a, "e = {e}");
                let (fa, fb) = (tr.forward(&a), tr.forward(&b));
                let slotwise: Vec<u64> = fa.iter().zip(&fb).map(|(&x, &y)| mulmod(x, y, m)).collect();
                assert_eq!(tr.forward(&ring_mul_naive(&a, &b, TOY_N, m)), slotwise, "e = {e}");
                assert_eq!(tr.decode_values(&tr.encode_values(&a)), a);
                assert_eq!(tr.encode_values(&tr.decode_values(&a)), a);
            }
        }
    }

    #[test]
    fn the_unit_evaluates_to_one_in_every_slot() {
        // `1 = -sum_w eta_w` in the normal basis.
        let tr = SlotTr::new(TOY_P, 3, TOY_N);
        let mut one = vec![0u64; tr.len()];
        for w in 0..NW {
            one[w * TOY_N] = tr.m - 1;
        }
        assert!(tr.forward(&one).iter().all(|&v| v == 1));
    }

    #[test]
    fn slot_maps_modulo_p_powers_are_reductions_of_each_other() {
        let t3 = SlotTr::new(TOY_P, 3, TOY_N);
        let mut rng = Rng(2);
        let a: Vec<u64> = (0..t3.len()).map(|_| rng.below(t3.m)).collect();
        let v3 = t3.forward(&a);
        for e in 1..=2 {
            let te = SlotTr::new(TOY_P, e, TOY_N);
            let ae: Vec<u64> = a.iter().map(|&x| x % te.m).collect();
            let ve: Vec<u64> = v3.iter().map(|&x| x % te.m).collect();
            assert_eq!(te.forward(&ae), ve, "e = {e}");
        }
    }

    #[test]
    fn slot_matrix_modulo_p_is_the_deployed_one() {
        // Same omega ordering and the same choice of 127th root (first base whose power is not 1).
        let (fwd, _) = crate::c127_ctct_lora::slot_matrices(TOY_P);
        let tr = SlotTr::new(TOY_P, 1, TOY_N);
        for l in 0..NW {
            assert_eq!(tr.wf[l].as_slice(), fwd[l].as_slice(), "row {l}");
        }
    }

    #[test]
    fn a_perturbed_slot_matrix_breaks_the_slotwise_product() {
        let mut tr = SlotTr::new(TOY_P, 2, TOY_N);
        tr.wf[3][5] = addmod(tr.wf[3][5], 1, tr.m);
        let mut rng = Rng(3);
        let m = tr.m;
        let a: Vec<u64> = (0..tr.len()).map(|_| rng.below(m)).collect();
        let b: Vec<u64> = (0..tr.len()).map(|_| rng.below(m)).collect();
        let (fa, fb) = (tr.forward(&a), tr.forward(&b));
        let slotwise: Vec<u64> = fa.iter().zip(&fb).map(|(&x, &y)| mulmod(x, y, m)).collect();
        assert_ne!(tr.forward(&ring_mul_naive(&a, &b, TOY_N, m)), slotwise);
    }

    // ----- stage 2 -----

    /// Every `x` in `Z / p^e` whose balanced lowest digit `a` has `|a| <= bound` satisfies `f(x) = a`.
    /// Exhaustive over `Z / p^e`, in parallel chunks of consecutive residues.
    fn retain_holds_everywhere(coeffs: &[u64], p: u64, e: u32, bound: u64) -> bool {
        let m = p.pow(e);
        let chunk = 1usize << 16;
        let chunks = (m as usize).div_ceil(chunk);
        par_map(chunks, |c| {
            let start = (c * chunk) as u64;
            let count = chunk.min(m as usize - c * chunk);
            let vals = poly_eval_range(coeffs, start, count, m);
            vals.iter().enumerate().all(|(off, &fx)| {
                let a = balanced_digit(start + off as u64, p);
                a.unsigned_abs() > bound || fx == from_i128(a as i128, m)
            })
        })
        .into_iter()
        .all(|ok| ok)
    }

    #[test]
    fn digit_retain_is_exact_exhaustively_at_small_primes() {
        for (p, e) in [(17u64, 2u32), (17, 3), (101, 3)] {
            for bound in [0, 1, 3, (p - 1) / 2] {
                let f = digit_retain_poly(p, e, bound);
                assert_eq!(f.len() as u64, e as u64 * (2 * bound + 1));
                assert!(retain_holds_everywhere(&f, p, e, bound), "p = {p}, e = {e}, bound = {bound}");
            }
        }
    }

    #[test]
    fn full_range_lowest_digit_retain_is_exact_on_all_of_z_mod_p2_at_the_toy_prime() {
        let f = digit_retain_poly(TOY_P, 2, (TOY_P - 1) / 2);
        assert_eq!(f.len() as u64, 2 * TOY_P);
        assert!(retain_holds_everywhere(&f, TOY_P, 2, (TOY_P - 1) / 2));
    }

    #[test]
    fn lift_polynomial_is_exact_on_all_of_z_mod_p2_at_the_toy_prime() {
        let f = digit_retain_poly(TOY_P, 2, 64);
        assert!(retain_holds_everywhere(&f, TOY_P, 2, 64));
    }

    #[test]
    fn noise_digit_polynomial_at_the_toy_prime_on_all_digits_and_sampled_upper_digits() {
        // `Z / p^3` has 2.8e10 elements, too many to sweep; every digit `|a| <= 505` with 64 upper parts each.
        let (e, bound) = (3u32, 505u64);
        let m = TOY_P.pow(e);
        let f = digit_retain_poly(TOY_P, e, bound);
        let mut rng = Rng(4);
        for a in -(bound as i64)..=bound as i64 {
            for s in 0..64 {
                let z = if s == 0 { 0 } else { rng.below(TOY_P * TOY_P) };
                let x = from_i128(a as i128 + TOY_P as i128 * z as i128, m);
                assert_eq!(poly_eval(&f, x, m), from_i128(a as i128, m), "a = {a}, z = {z}");
            }
        }
    }

    #[test]
    fn digit_retain_fails_just_outside_its_bound() {
        let (p, e, bound) = (101u64, 3u32, 10u64);
        let m = p.pow(e);
        let f = digit_retain_poly(p, e, bound);
        let outside = (0..m).filter(|&x| balanced_digit(x, p).unsigned_abs() == bound + 1);
        assert!(outside.into_iter().any(|x| poly_eval(&f, x, m) != from_i128(balanced_digit(x, p) as i128, m)));
    }

    #[test]
    fn digit_retain_with_one_perturbed_coefficient_is_wrong_somewhere() {
        let (p, e) = (101u64, 3u32);
        let bound = (p - 1) / 2;
        let mut f = digit_retain_poly(p, e, bound);
        let mid = f.len() / 2;
        f[mid] = addmod(f[mid], 1, p.pow(e));
        assert!(!retain_holds_everywhere(&f, p, e, bound));
    }

    #[test]
    fn removing_the_lowest_digit_gives_the_rounded_quotient() {
        // `(x - f(x)) / p = round(x / p)` on the centred representative, the truncation of the refresh.
        let (p, e) = (101u64, 2u32);
        let m = p.pow(e);
        let f = digit_retain_poly(p, e, (p - 1) / 2);
        for x in 0..m {
            let d = submod(x, poly_eval(&f, x, m), m);
            assert_eq!(d % p, 0);
            let q = centered(d / p, p);
            let xc = centered(x, m) as f64;
            assert_eq!(q, (xc / p as f64).round() as i64, "x = {x}");
        }
    }
}
