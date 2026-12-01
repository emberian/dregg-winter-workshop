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


// ---------------------------------------------------------------------------------------------------------
// Stage 3: a leveled toy BGV over a prime chain, mod-switching, `ct x ct` with relinearization.

/// Deterministic PRNG (splitmix64) for the toy keys and encryptions. Not a cryptographic sampler: the toy ring
/// has no security, and determinism makes every test reproducible.
pub struct ToyRng(pub u64);

impl ToyRng {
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

    /// `-1, 0, 1` with probability `1/4, 1/2, 1/4` (`CBD(1)`, as the deployed scheme samples noise).
    pub fn cbd1(&mut self) -> i64 {
        let b = self.next();
        (b & 1) as i64 - ((b >> 1) & 1) as i64
    }

    /// Uniform ternary.
    pub fn ternary(&mut self) -> i64 {
        self.below(3) as i64 - 1
    }
}

/// Deterministic Miller-Rabin for `u64`.
pub fn is_prime_u64(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    for p in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        if n % p == 0 {
            return n == p;
        }
    }
    let (mut d, mut r) = (n - 1, 0);
    while d % 2 == 0 {
        d /= 2;
        r += 1;
    }
    'witness: for a in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        let mut x = powmod(a, d, n);
        if x == 1 || x == n - 1 {
            continue;
        }
        for _ in 1..r {
            x = mulmod(x, x, n);
            if x == n - 1 {
                continue 'witness;
            }
        }
        return false;
    }
    true
}

/// The largest `count` primes below `2^61` that are `= 1 mod 127 * 2n * p^3`. Every one splits `R` completely
/// (evaluation domain) and is `= 1` modulo every plaintext modulus `p, p^2, p^3`, so mod-switching and the
/// special-prime division leave the plaintext unchanged.
pub fn chain_primes(n: usize, p: u64, count: usize) -> Vec<u64> {
    let step = 127 * 2 * n as u64 * p.pow(3);
    let mut k = ((1u64 << 61) - 1) / step;
    let mut out = Vec::with_capacity(count);
    while out.len() < count {
        let q = 1 + k * step;
        if is_prime_u64(q) {
            out.push(q);
        }
        k -= 1;
    }
    out
}

/// A ring element in the evaluation domain modulo the primes `0 ..= lvl` of the chain (`res[j]`, `18 n`
/// slots each).
pub type Rns = Vec<Vec<u64>>;

/// BGV ciphertext `(b, a)`, `b + a s = m + t E (mod q_0 .. q_lvl)`, in the evaluation domain.
#[derive(Clone)]
pub struct Ct {
    pub lvl: usize,
    pub t: u64,
    pub b: Rns,
    pub a: Rns,
}

/// Hybrid key-switching key with one RNS digit per data prime (`alpha = 1`, as `c127_ctct_lora::KsKey`) and the
/// special modulus `P = q_L q_(L+1)`: digit `i`, prime `j`: `b = -a s + T e + [j == i] (P mod q_j) s'`.
pub struct KsKey {
    pub b: Vec<Rns>,
    pub a: Vec<Rns>,
}

/// The toy scheme: `L` data primes, two special primes, plaintext moduli `p^e` (`e <= 3`).
pub struct Toy {
    pub n: usize,
    pub p: u64,
    /// Data primes `0 .. L`, then the special primes `L`, `L + 1`.
    pub q: Vec<u64>,
    pub tr: Vec<SlotTr>,
    /// Slot transform modulo `p^3`; reductions give `p^2` and `p`.
    pub ptr: [SlotTr; 3],
    pub l: usize,
    s: Vec<i64>,
    s_eval: Rns,
    relin: KsKey,
}

impl Toy {
    /// Keys for `s^2` only; Galois keys are generated by [`Toy::galois_keys`].
    pub fn new(n: usize, p: u64, l: usize, rng: &mut ToyRng) -> Self {
        let q = chain_primes(n, p, l + 2);
        let tr: Vec<SlotTr> = q.iter().map(|&qj| SlotTr::new(qj, 1, n)).collect();
        let ptr = [SlotTr::new(p, 1, n), SlotTr::new(p, 2, n), SlotTr::new(p, 3, n)];
        let s: Vec<i64> = (0..NW * n).map(|_| rng.ternary()).collect();
        let s_eval: Rns = (0..q.len()).map(|j| tr[j].forward(&lift(&s, q[j]))).collect();
        let mut toy = Self { n, p, q, tr, ptr, l, s, s_eval, relin: KsKey { b: vec![], a: vec![] } };
        let s2: Rns = (0..toy.q.len()).map(|j| pmul(&toy.s_eval[j], &toy.s_eval[j], toy.q[j])).collect();
        toy.relin = toy.ks_keygen(&s2, rng);
        toy
    }

    pub fn len(&self) -> usize {
        NW * self.n
    }

    /// Noise multiple of every key: `p^3`, a multiple of every plaintext modulus in use.
    fn key_t(&self) -> u64 {
        self.p.pow(3)
    }

    pub fn plain_tr(&self, t: u64) -> &SlotTr {
        self.ptr.iter().find(|tr| tr.m == t).expect("plaintext modulus must be p, p^2 or p^3")
    }

    fn ks_keygen(&self, target: &Rns, rng: &mut ToyRng) -> KsKey {
        let nq = self.q.len();
        let pp = [self.q[self.l], self.q[self.l + 1]];
        let mut kb = Vec::with_capacity(self.l);
        let mut ka = Vec::with_capacity(self.l);
        for i in 0..self.l {
            let e: Vec<i64> = (0..self.len()).map(|_| rng.cbd1() * self.key_t() as i64).collect();
            let (mut bi, mut ai) = (Vec::with_capacity(nq), Vec::with_capacity(nq));
            for j in 0..nq {
                let qj = self.q[j];
                let a: Vec<u64> = (0..self.len()).map(|_| rng.below(qj)).collect();
                let ee = self.tr[j].forward(&lift(&e, qj));
                let pmod = mulmod(pp[0] % qj, pp[1] % qj, qj);
                let b: Vec<u64> = (0..self.len())
                    .map(|x| {
                        let mut v = submod(ee[x], mulmod(a[x], self.s_eval[j][x], qj), qj);
                        if j == i {
                            v = addmod(v, mulmod(pmod, target[j][x], qj), qj);
                        }
                        v
                    })
                    .collect();
                bi.push(b);
                ai.push(a);
            }
            kb.push(bi);
            ka.push(ai);
        }
        KsKey { b: kb, a: ka }
    }

    /// Encrypts plaintext coefficients (`[w n + i]`, modulo `t`) at level `lvl`.
    pub fn encrypt(&self, m: &[u64], t: u64, lvl: usize, rng: &mut ToyRng) -> Ct {
        let e: Vec<i64> = (0..self.len()).map(|x| rng.cbd1() * t as i64 + centered(m[x] % t, t)).collect();
        let (mut b, mut a) = (Vec::new(), Vec::new());
        for j in 0..=lvl {
            let qj = self.q[j];
            let aj: Vec<u64> = (0..self.len()).map(|_| rng.below(qj)).collect();
            let ej = self.tr[j].forward(&lift(&e, qj));
            b.push((0..self.len()).map(|x| submod(ej[x], mulmod(aj[x], self.s_eval[j][x], qj), qj)).collect());
            a.push(aj);
        }
        Ct { lvl, t, b, a }
    }

    /// Plaintext coefficients modulo `t` and `log2` of the largest `|b + a s|` at level 0.
    pub fn decrypt(&self, ct: &Ct) -> (Vec<u64>, f64) {
        let mut ct = ct.clone();
        while ct.lvl > 0 {
            self.mod_switch(&mut ct);
        }
        let q0 = self.q[0];
        let v: Vec<u64> = (0..self.len()).map(|x| addmod(ct.b[0][x], mulmod(ct.a[0][x], self.s_eval[0][x], q0), q0)).collect();
        let c = self.tr[0].inverse(&v);
        let mut mx = 0u64;
        let m = c
            .iter()
            .map(|&x| {
                let xc = centered(x, q0);
                mx = mx.max(xc.unsigned_abs());
                from_i128(xc as i128, ct.t)
            })
            .collect();
        (m, if mx == 0 { 0.0 } else { (mx as f64).log2() })
    }

    /// Drops prime `drop` from residues over `primes` (indices into the chain), BGV-correctly for plaintext
    /// modulus `t`: `c' = (c - delta) / q_drop` with `delta = t [c t^{-1}]_{q_drop}`, so `delta = c (mod q_drop)`,
    /// `delta = 0 (mod t)`, and the plaintext is multiplied by `q_drop^{-1} = 1 (mod t)`. With
    /// `with_t_multiple = false` the correction is plain rounding (`delta = [c]_{q_drop}`); only tests use that.
    fn drop_prime(&self, res: &mut Rns, primes: &[usize], drop: usize, t: u64, with_t_multiple: bool) {
        let pos = primes.iter().position(|&j| j == drop).unwrap();
        let qd = self.q[drop];
        let cd = self.tr[drop].inverse(&res[pos]);
        let tinv = invmod(t % qd, qd).unwrap();
        let delta: Vec<i128> = cd
            .iter()
            .map(|&c| if with_t_multiple { t as i128 * centered(mulmod(c, tinv, qd), qd) as i128 } else { centered(c, qd) as i128 })
            .collect();
        res.remove(pos);
        for (r, &j) in res.iter_mut().zip(primes.iter().filter(|&&j| j != drop)) {
            let qj = self.q[j];
            let dj = self.tr[j].forward(&delta.iter().map(|&d| from_i128(d, qj)).collect::<Vec<_>>());
            let qinv = invmod(qd % qj, qj).unwrap();
            for (x, &d) in r.iter_mut().zip(&dj) {
                *x = mulmod(submod(*x, d, qj), qinv, qj);
            }
        }
    }

    /// Drops the top data prime.
    pub fn mod_switch(&self, ct: &mut Ct) {
        assert!(ct.lvl > 0, "no prime left to drop");
        let primes: Vec<usize> = (0..=ct.lvl).collect();
        self.drop_prime(&mut ct.b, &primes, ct.lvl, ct.t, true);
        self.drop_prime(&mut ct.a, &primes, ct.lvl, ct.t, true);
        ct.lvl -= 1;
    }

    pub fn mod_switch_to(&self, ct: &mut Ct, lvl: usize) {
        assert!(ct.lvl >= lvl);
        while ct.lvl > lvl {
            self.mod_switch(ct);
        }
    }

    /// The RNS digits of `c` (level `lvl`): digit `i` is the centred residue `[c]_{q_i}`, extended to every prime
    /// of `0 ..= lvl` and the two special primes. `out[i][k]` over the primes `[0 ..= lvl, L, L + 1]`.
    fn digits(&self, c: &Rns, lvl: usize) -> Vec<Rns> {
        let primes = self.ks_primes(lvl);
        crate::par::par_map(lvl + 1, |i| {
            let ci = self.tr[i].inverse(&c[i]);
            let qi = self.q[i];
            let cc: Vec<i64> = ci.iter().map(|&x| centered(x, qi)).collect();
            primes.iter().map(|&j| self.tr[j].forward(&lift(&cc, self.q[j]))).collect()
        })
    }

    fn ks_primes(&self, lvl: usize) -> Vec<usize> {
        (0..=lvl).chain([self.l, self.l + 1]).collect()
    }

    /// `sum_i perm(D_i) * key_i` over `Q P`, then division by `P` (two BGV-correct drops): `(u_0, u_1)` with
    /// `u_0 + u_1 s = c s' (mod Q)` plus noise in `t Z`. `perm` permutes slots (identity for relinearization).
    fn ks_apply(&self, digits: &[Rns], key: &KsKey, lvl: usize, t: u64, perm: Option<&[usize]>) -> (Rns, Rns) {
        let primes = self.ks_primes(lvl);
        let mut u = [vec![vec![0u64; self.len()]; primes.len()], vec![vec![0u64; self.len()]; primes.len()]];
        for (k, &j) in primes.iter().enumerate() {
            let qj = self.q[j];
            for (i, d) in digits.iter().enumerate() {
                let dv = &d[k];
                for (comp, kc) in [&key.b, &key.a].into_iter().enumerate() {
                    let kv = &kc[i][j];
                    let acc = &mut u[comp][k];
                    for x in 0..self.len() {
                        let src = perm.map_or(x, |pm| pm[x]);
                        acc[x] = addmod(acc[x], mulmod(dv[src], kv[x], qj), qj);
                    }
                }
            }
        }
        let [mut u0, mut u1] = u;
        let mut ps = primes.clone();
        for drop in [self.l + 1, self.l] {
            self.drop_prime(&mut u0, &ps, drop, t, true);
            self.drop_prime(&mut u1, &ps, drop, t, true);
            ps.retain(|&j| j != drop);
        }
        (u0, u1)
    }

    pub fn add(&self, x: &Ct, y: &Ct) -> Ct {
        assert_eq!(x.t, y.t);
        let (mut x, mut y) = (x.clone(), y.clone());
        let lvl = x.lvl.min(y.lvl);
        self.mod_switch_to(&mut x, lvl);
        self.mod_switch_to(&mut y, lvl);
        for j in 0..=lvl {
            let qj = self.q[j];
            for v in 0..self.len() {
                x.b[j][v] = addmod(x.b[j][v], y.b[j][v], qj);
                x.a[j][v] = addmod(x.a[j][v], y.a[j][v], qj);
            }
        }
        x
    }

    pub fn neg(&self, x: &Ct) -> Ct {
        let mut x = x.clone();
        for j in 0..=x.lvl {
            let qj = self.q[j];
            for v in 0..self.len() {
                x.b[j][v] = submod(0, x.b[j][v], qj);
                x.a[j][v] = submod(0, x.a[j][v], qj);
            }
        }
        x
    }

    /// Multiplies by an integer `c` (centred representative modulo `t`); no level is consumed.
    pub fn mul_int(&self, x: &Ct, c: i64) -> Ct {
        let mut x = x.clone();
        for j in 0..=x.lvl {
            let qj = self.q[j];
            let cj = from_i128(c as i128, qj);
            for v in 0..self.len() {
                x.b[j][v] = mulmod(x.b[j][v], cj, qj);
                x.a[j][v] = mulmod(x.a[j][v], cj, qj);
            }
        }
        x
    }

    /// Adds the plaintext with coefficients `m` (modulo `x.t`, centred) to `x`.
    pub fn add_plain(&self, x: &Ct, m: &[u64]) -> Ct {
        let mc: Vec<i64> = m.iter().map(|&v| centered(v % x.t, x.t)).collect();
        let mut x = x.clone();
        for j in 0..=x.lvl {
            let qj = self.q[j];
            let mj = self.tr[j].forward(&lift(&mc, qj));
            for v in 0..self.len() {
                x.b[j][v] = addmod(x.b[j][v], mj[v], qj);
            }
        }
        x
    }

    /// Multiplies by the plaintext with coefficients `m` (modulo `x.t`, centred); no level is consumed.
    pub fn mul_plain(&self, x: &Ct, m: &[u64]) -> Ct {
        let mc: Vec<i64> = m.iter().map(|&v| centered(v % x.t, x.t)).collect();
        let mut x = x.clone();
        for j in 0..=x.lvl {
            let qj = self.q[j];
            let mj = self.tr[j].forward(&lift(&mc, qj));
            for v in 0..self.len() {
                x.b[j][v] = mulmod(x.b[j][v], mj[v], qj);
                x.a[j][v] = mulmod(x.a[j][v], mj[v], qj);
            }
        }
        x
    }

    /// `x y`, relinearized, then one mod-switch.
    pub fn mul(&self, x: &Ct, y: &Ct) -> Ct {
        self.mul_with_key(x, y, &self.relin)
    }

    fn mul_with_key(&self, x: &Ct, y: &Ct, key: &KsKey) -> Ct {
        assert_eq!(x.t, y.t);
        let (mut x, mut y) = (x.clone(), y.clone());
        let lvl = x.lvl.min(y.lvl);
        assert!(lvl > 0, "multiplication needs a level to drop");
        self.mod_switch_to(&mut x, lvl);
        self.mod_switch_to(&mut y, lvl);
        let (mut d0, mut d1, mut d2) = (Vec::new(), Vec::new(), Vec::new());
        for j in 0..=lvl {
            let qj = self.q[j];
            d0.push(pmul(&x.b[j], &y.b[j], qj));
            let cross: Vec<u64> =
                (0..self.len()).map(|v| addmod(mulmod(x.b[j][v], y.a[j][v], qj), mulmod(x.a[j][v], y.b[j][v], qj), qj)).collect();
            d1.push(cross);
            d2.push(pmul(&x.a[j], &y.a[j], qj));
        }
        let (u0, u1) = self.ks_apply(&self.digits(&d2, lvl), key, lvl, x.t, None);
        for j in 0..=lvl {
            let qj = self.q[j];
            for v in 0..self.len() {
                d0[j][v] = addmod(d0[j][v], u0[j][v], qj);
                d1[j][v] = addmod(d1[j][v], u1[j][v], qj);
            }
        }
        let mut out = Ct { lvl, t: x.t, b: d0, a: d1 };
        self.mod_switch(&mut out);
        out
    }

    /// The secret key's coefficients (tests and the bootstrapping key).
    pub fn secret(&self) -> &[i64] {
        &self.s
    }
}


// ---------------------------------------------------------------------------------------------------------
// Stage 4: Galois maps and the slot linear maps (CoeffToSlot, W-decode, SlotToCoeff).

/// Galois element `(h, j)`: `X -> X^h` (`h` odd modulo `2n`) and `eta_w -> eta_(w + j)` (`sigma^j`,
/// `zeta -> zeta^(3^j)`). The group `(Z/2n)^* x C_18` has order `18 n` and acts simply transitively on slots.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Gal {
    pub h: usize,
    pub j: usize,
}

/// All `18 n` elements, identity first.
pub fn galois_group(n: usize) -> Vec<Gal> {
    (1..2 * n).step_by(2).flat_map(|h| (0..NW).map(move |j| Gal { h, j })).collect()
}

/// Slot permutation of `g`: `sigma_g(v)[l n + k] = v[src[l n + k]]`, `src = ((l + j) mod 18) n + k'` with
/// `2k' + 1 = h (2k + 1) (mod 2n)`, because `sigma_g(x)` evaluated at `(l, k)` is `x` at
/// `(eta_w -> omega_(l + j + w), X -> psi_k^h)`.
pub fn galois_src(g: Gal, n: usize) -> Vec<usize> {
    let mut src = vec![0usize; NW * n];
    for l in 0..NW {
        for k in 0..n {
            let kk = (g.h * (2 * k + 1)) % (2 * n);
            src[l * n + k] = ((l + g.j) % NW) * n + (kk - 1) / 2;
        }
    }
    src
}

/// `sigma_g` on coefficients modulo `m`: `eta_w X^i -> eta_(w + j) X^(h i)` with the negacyclic sign. The
/// reference [`galois_src`] is checked against.
pub fn galois_coeffs(a: &[u64], g: Gal, n: usize, m: u64) -> Vec<u64> {
    let mut out = vec![0u64; NW * n];
    for w in 0..NW {
        for i in 0..n {
            let e = (g.h * i) % (2 * n);
            let (deg, neg) = (e % n, e >= n);
            let v = a[w * n + i];
            out[((w + g.j) % NW) * n + deg] = if neg { submod(0, v, m) } else { v };
        }
    }
    out
}

/// Key-switching keys for every non-identity Galois element.
pub struct GaloisKeys {
    pub group: Vec<Gal>,
    pub src: Vec<Vec<usize>>,
    keys: Vec<Option<KsKey>>,
}

impl Toy {
    pub fn galois_keys(&self, rng: &mut ToyRng) -> GaloisKeys {
        let group = galois_group(self.n);
        let src: Vec<Vec<usize>> = group.iter().map(|&g| galois_src(g, self.n)).collect();
        let keys = group
            .iter()
            .zip(&src)
            .map(|(&g, sr)| {
                (g != Gal { h: 1, j: 0 }).then(|| {
                    let target: Rns = self.s_eval.iter().map(|v| sr.iter().map(|&x| v[x]).collect()).collect();
                    self.ks_keygen(&target, rng)
                })
            })
            .collect();
        GaloisKeys { group, src, keys }
    }

    /// `sigma_g(ct)` for group element index `gi`, switched back to `s`. No level is consumed.
    pub fn apply_galois(&self, ct: &Ct, gk: &GaloisKeys, gi: usize) -> Ct {
        let digits = self.digits(&ct.a, ct.lvl);
        self.galois_from_digits(ct, &digits, gk, gi, gi)
    }

    /// `sigma_g(ct)` with the key of element `key_gi` (equal to `gi` except in a corruption test).
    fn galois_from_digits(&self, ct: &Ct, digits: &[Rns], gk: &GaloisKeys, gi: usize, key_gi: usize) -> Ct {
        let src = &gk.src[gi];
        let perm = |v: &Vec<u64>| -> Vec<u64> { src.iter().map(|&x| v[x]).collect() };
        let Some(key) = &gk.keys[key_gi] else {
            return ct.clone();
        };
        let (u0, u1) = self.ks_apply(digits, key, ct.lvl, ct.t, Some(src));
        let b = (0..=ct.lvl)
            .map(|j| {
                let pb = perm(&ct.b[j]);
                pb.iter().zip(&u0[j]).map(|(&x, &y)| addmod(x, y, self.q[j])).collect()
            })
            .collect();
        Ct { lvl: ct.lvl, t: ct.t, b, a: u1 }
    }

    /// `sum_g diag_g * sigma_g(ct)` (slot vectors modulo `ct.t`), hoisted: the digits of `a` are extended once
    /// and permuted per element. One level.
    pub fn linear_map(&self, ct: &Ct, diags: &[Vec<u64>], gk: &GaloisKeys) -> Ct {
        assert_eq!(diags.len(), gk.group.len());
        let tr = self.plain_tr(ct.t);
        let digits = self.digits(&ct.a, ct.lvl);
        let mut acc: Option<Ct> = None;
        for (gi, d) in diags.iter().enumerate() {
            if d.iter().all(|&v| v == 0) {
                continue;
            }
            let rot = self.galois_from_digits(ct, &digits, gk, gi, gi);
            let term = self.mul_plain(&rot, &tr.inverse(d));
            acc = Some(match acc {
                None => term,
                Some(a) => self.add(&a, &term),
            });
        }
        let mut out = acc.expect("linear map with all-zero diagonals");
        self.mod_switch(&mut out);
        out
    }
}

/// Generalized diagonals of a slot matrix: `diag_g[s] = mat[s][src_g[s]]`, so that
/// `sum_g diag_g * sigma_g(v) = mat v` (the group acts simply transitively on slots).
pub fn matrix_diagonals(mat: &[Vec<u64>], gk_src: &[Vec<usize>]) -> Vec<Vec<u64>> {
    gk_src.iter().map(|src| (0..mat.len()).map(|s| mat[s][src[s]]).collect()).collect()
}

/// CoeffToSlot modulo `tr.m`: slot `w n + i` receives the coefficient of `eta_w X^i`. The matrix sends the slot
/// vector of `x` to the coefficient vector of `x`, i.e. the inverse slot transform.
pub fn coeff_to_slot_matrix(tr: &SlotTr) -> Vec<Vec<u64>> {
    let (n, m) = (tr.n, tr.m);
    let mut mat = vec![vec![0u64; NW * n]; NW * n];
    for w in 0..NW {
        for i in 0..n {
            for l in 0..NW {
                for k in 0..n {
                    mat[w * n + i][l * n + k] = mulmod(tr.wi[w][l], tr.xi[i][k], m);
                }
            }
        }
    }
    mat
}

/// `W`-decode on coefficient slots: slot `l n + i` receives `sum_w omega_(l + w) a[w][i]`, the C127 value.
pub fn w_decode_matrix(tr: &SlotTr) -> Vec<Vec<u64>> {
    let n = tr.n;
    let mut mat = vec![vec![0u64; NW * n]; NW * n];
    for l in 0..NW {
        for i in 0..n {
            for w in 0..NW {
                mat[l * n + i][w * n + i] = tr.wf[l][w];
            }
        }
    }
    mat
}

/// `W`-encode followed by SlotToCoeff: from value slots `y[l n + i]` to the ciphertext whose plaintext has C127
/// values `y`. Its slots are `forward(encode_values(y))[l n + k] = sum_i psi_k^i y[l n + i]` (`wf wi = 1`).
pub fn values_to_plaintext_matrix(tr: &SlotTr) -> Vec<Vec<u64>> {
    let n = tr.n;
    let mut mat = vec![vec![0u64; NW * n]; NW * n];
    for l in 0..NW {
        for k in 0..n {
            for i in 0..n {
                mat[l * n + k][l * n + i] = tr.xf[k][i];
            }
        }
    }
    mat
}

pub fn mat_vec(mat: &[Vec<u64>], v: &[u64], m: u64) -> Vec<u64> {
    mat.iter().map(|row| row.iter().zip(v).fold(0u64, |acc, (&a, &b)| addmod(acc, mulmod(a, b, m), m))).collect()
}


// ---------------------------------------------------------------------------------------------------------
// Stage 5: polynomial evaluation on ciphertexts, ModRaise and the refresh.

impl Toy {
    /// Adds the integer constant `c` (centred modulo `ct.t`) to every slot: `1` evaluates to `1` in every slot.
    pub fn add_const(&self, ct: &Ct, c: i64) -> Ct {
        let mut ct = ct.clone();
        for j in 0..=ct.lvl {
            let cj = from_i128(c as i128, self.q[j]);
            for v in ct.b[j].iter_mut() {
                *v = addmod(*v, cj, self.q[j]);
            }
        }
        ct
    }

    /// The trivial encryption `(c, 0)` of a constant at level `lvl`.
    fn const_ct(&self, c: i64, t: u64, lvl: usize) -> Ct {
        let zero = vec![vec![0u64; self.len()]; lvl + 1];
        self.add_const(&Ct { lvl, t, b: zero.clone(), a: zero }, c)
    }

    /// Divides the plaintext by `p`: requires every slot to be `= 0 (mod p)`. Multiplies by `p^{-1}` modulo the
    /// ciphertext primes, so `b + a s = p y + t E` becomes `y + (t / p) E`, plaintext modulus `t / p`.
    pub fn div_p(&self, ct: &Ct) -> Ct {
        assert!(ct.t % self.p == 0 && ct.t > self.p);
        let mut out = self.mul_int_mod_q(ct, |q| invmod(self.p, q).unwrap());
        out.t /= self.p;
        out
    }

    fn mul_int_mod_q(&self, ct: &Ct, c_of: impl Fn(u64) -> u64) -> Ct {
        let mut ct = ct.clone();
        for j in 0..=ct.lvl {
            let qj = self.q[j];
            let cj = c_of(qj);
            for v in 0..self.len() {
                ct.b[j][v] = mulmod(ct.b[j][v], cj, qj);
                ct.a[j][v] = mulmod(ct.a[j][v], cj, qj);
            }
        }
        ct
    }

    /// `f(x)` slotwise for `f` with coefficients modulo `x.t` (ascending), with log depth: baby powers
    /// `x^1 .. x^k`, giant powers `x^(k 2^i)`, and the split `f = f_lo + x^(k 2^(m-1)) f_hi`. Depth
    /// `log2 k + 1 + m` for `deg f < k 2^m`.
    pub fn eval_poly(&self, x: &Ct, coeffs: &[u64]) -> Ct {
        let len = coeffs.len();
        let k = 1usize << ((len as f64).sqrt().log2().round() as u32).max(1);
        let mut baby: Vec<Option<Ct>> = vec![None; k + 1];
        baby[1] = Some(x.clone());
        for i in 2..=k {
            let hi = 1usize << (usize::BITS - 1 - i.leading_zeros());
            let lo = i - hi;
            baby[i] = Some(if lo == 0 {
                let h = baby[hi / 2].as_ref().unwrap();
                self.mul(h, h)
            } else {
                self.mul(baby[hi].as_ref().unwrap(), baby[lo].as_ref().unwrap())
            });
        }
        let baby: Vec<Ct> = baby.into_iter().skip(1).map(Option::unwrap).collect(); // baby[i - 1] = x^i
        let mut m = 0;
        while k << m < len {
            m += 1;
        }
        let mut giant = vec![baby[k - 1].clone()];
        for i in 1..m {
            let g = giant[i - 1].clone();
            giant.push(self.mul(&g, &g));
        }
        self.eval_rec(coeffs, k, m, &baby, &giant, x.t)
    }

    fn eval_rec(&self, c: &[u64], k: usize, m: usize, baby: &[Ct], giant: &[Ct], t: u64) -> Ct {
        if m == 0 {
            // `c_0 + sum_{1 <= i < k} c_i x^i`, then one mod-switch.
            let mut acc: Option<Ct> = None;
            for (i, &ci) in c.iter().enumerate().skip(1) {
                if ci == 0 {
                    continue;
                }
                let term = self.mul_int(&baby[i - 1], centered(ci, t));
                acc = Some(match acc {
                    None => term,
                    Some(a) => self.add(&a, &term),
                });
            }
            let c0 = centered(c.first().copied().unwrap_or(0), t);
            return match acc {
                None => self.const_ct(c0, t, baby[k - 1].lvl.saturating_sub(1)),
                Some(mut a) => {
                    self.mod_switch(&mut a);
                    self.add_const(&a, c0)
                }
            };
        }
        let split = (k << (m - 1)).min(c.len());
        let lo = self.eval_rec(&c[..split], k, m - 1, baby, giant, t);
        if split == c.len() || c[split..].iter().all(|&v| v == 0) {
            return lo;
        }
        let hi = self.eval_rec(&c[split..], k, m - 1, baby, giant, t);
        self.add(&lo, &self.mul(&giant[m - 1], &hi))
    }

    /// ModRaise of a level-0 ciphertext with plaintext modulus `p^2` to an encryption of
    /// `w = p x + J (mod p^3)` under plaintext modulus `p^3`, `x` the plaintext coefficients and
    /// `|J| <= (1 + 14 |s|_1) / 2 + 1` (BGV form, eprint 2022/1363 eq. 8, with `q_0 = 1 mod p^3`):
    /// `c'_i = [p c_i]_{q_0}`, `w = [c'_0 + c'_1 s]_{p^3}`, evaluated as `c'_0 + c'_1 Enc(s)`.
    pub fn mod_raise(&self, ct: &Ct, bk: &Ct) -> Ct {
        assert_eq!(ct.lvl, 0, "ModRaise starts from level 0");
        assert_eq!(ct.t, self.p * self.p);
        let (q0, t3) = (self.q[0], self.p.pow(3));
        assert_eq!(bk.t, t3);
        let raise = |c: &Vec<u64>| -> Vec<u64> {
            self.tr[0].inverse(c).iter().map(|&v| from_i128(centered(mulmod(v, self.p, q0), q0) as i128, t3)).collect()
        };
        let (c0, c1) = (raise(&ct.b[0]), raise(&ct.a[0]));
        let mut out = self.add_plain(&self.mul_plain(bk, &c1), &c0);
        self.mod_switch(&mut out);
        out
    }

    /// The bootstrapping key: `Enc(s)` with plaintext modulus `p^3` at the top level.
    pub fn bootstrap_key(&self, rng: &mut ToyRng) -> Ct {
        let t3 = self.p.pow(3);
        self.encrypt(&lift(&self.s, t3), t3, self.l - 1, rng)
    }

    /// Worst-case ModRaise noise digit for this key: `(1 + 14 |s|_1) / 2 + 1`, from the normal-basis table
    /// (an output coordinate draws on at most 14 table terms per nonzero coordinate of `s`).
    pub fn noise_digit_bound(&self) -> u64 {
        let table = normal_basis_mul_table();
        let per = (0..NW)
            .flat_map(|b| (0..NW).map(move |k| (b, k)))
            .map(|(b, k)| (0..NW).map(|a| table[a][b][k].unsigned_abs()).sum::<u64>())
            .max()
            .unwrap();
        let weight = self.s.iter().filter(|&&v| v != 0).count() as u64;
        (1 + per * weight) / 2 + 1
    }
}

/// What a refresh needs besides the evaluator: Galois keys, the bootstrapping key, the three polynomials and the
/// three slot maps.
pub struct RefreshKit {
    pub gk: GaloisKeys,
    pub bk: Ct,
    /// Noise digit, modulo `p^3`, bound [`Toy::noise_digit_bound`].
    pub noise_poly: Vec<u64>,
    /// Full-range lowest-digit retain modulo `p^2`.
    pub digit_poly: Vec<u64>,
    /// Lift of `|y| <= lift_bound` from `y + p g` modulo `p^2`.
    pub lift_poly: Vec<u64>,
    pub lift_bound: u64,
    pub cts_diags: Vec<Vec<u64>>,
    pub wdec_diags: Vec<Vec<u64>>,
    pub stc_diags: Vec<Vec<u64>>,
}

/// One deliberate corruption of the refresh, for the tests that show each step is load-bearing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RefreshMutation {
    None,
    /// One coefficient of the full-range digit polynomial plus one.
    PerturbDigitPolyCoefficient,
    /// The noise digit is not subtracted before the division by `p`.
    SkipNoiseDigit,
    /// One entry of one CoeffToSlot diagonal plus one.
    PerturbCoeffToSlotDiagonal,
}

impl RefreshKit {
    pub fn new(toy: &Toy, lift_bound: u64, rng: &mut ToyRng) -> Self {
        let gk = toy.galois_keys(rng);
        let bk = toy.bootstrap_key(rng);
        let p = toy.p;
        let noise_poly = digit_retain_poly(p, 3, toy.noise_digit_bound());
        let digit_poly = digit_retain_poly(p, 2, (p - 1) / 2);
        let lift_poly = digit_retain_poly(p, 2, lift_bound);
        let cts_diags = matrix_diagonals(&coeff_to_slot_matrix(toy.plain_tr(p.pow(3))), &gk.src);
        let wdec_diags = matrix_diagonals(&w_decode_matrix(toy.plain_tr(p * p)), &gk.src);
        let stc_diags = matrix_diagonals(&values_to_plaintext_matrix(toy.plain_tr(p * p)), &gk.src);
        Self { gk, bk, noise_poly, digit_poly, lift_poly, lift_bound, cts_diags, wdec_diags, stc_diags }
    }
}

impl Toy {
    /// Exact refresh with truncation: a ciphertext with plaintext modulus `p^2` and C127 values `v` becomes a
    /// fresh-level ciphertext with C127 values `round(v M / p)`, provided `|v M| < p^2 / 2` and
    /// `|round(v M / p)| <= kit.lift_bound` (the caller's bound; the refresh cannot see the plaintext).
    ///
    /// Steps: multiply by `M`; ModRaise (`w = p x + J` modulo `p^3`); CoeffToSlot; subtract the noise digit `J`
    /// and divide by `p` (modulus `p^2`); `W`-decode to the values `u = v M`; subtract the lowest digit of `u` and
    /// divide by `p` (modulus `p`, slots `round(u / p) mod p`); reinterpret modulo `p^2` (BGV: the top digit is
    /// the old noise modulo `p`) and lift; `W`-encode and SlotToCoeff.
    ///
    /// `input_bound` is the caller's worst-case bound on the centered `|b + a s|` of `ct` at level 0 (the
    /// decrypted integer `m + t e` modulo `q_0`). ModRaise's noise digit stays inside [`Toy::noise_digit_bound`]
    /// only while `p |M| input_bound < q_0` (the rounding term `|p (b + a s) M| / q_0` must stay below 1); a call
    /// that cannot certify that is refused rather than run to a wrong plaintext.
    pub fn refresh(&self, ct: &Ct, mult: i64, input_bound: u128, kit: &RefreshKit, mutation: RefreshMutation) -> Result<Ct, String> {
        let p = self.p;
        assert_eq!(ct.t, p * p, "the refresh input has plaintext modulus p^2");
        let need = (p as u128).checked_mul(mult.unsigned_abs() as u128).and_then(|v| v.checked_mul(input_bound));
        if !matches!(need, Some(v) if v < self.q[0] as u128) {
            return Err(format!("p |M| input_bound = {p} x {} x {input_bound} does not stay below q_0 = {}", mult.unsigned_abs(), self.q[0]));
        }
        let mut x = ct.clone();
        self.mod_switch_to(&mut x, 0);
        let x = self.mul_int(&x, mult);
        let w = self.mod_raise(&x, &kit.bk);
        let mut cts = kit.cts_diags.clone();
        if mutation == RefreshMutation::PerturbCoeffToSlotDiagonal {
            cts[7][11] = addmod(cts[7][11], 1, p.pow(3));
        }
        let w = self.linear_map(&w, &cts, &kit.gk);
        let px = if mutation == RefreshMutation::SkipNoiseDigit {
            w
        } else {
            let j = self.eval_poly(&w, &kit.noise_poly);
            self.add(&w, &self.neg(&j))
        };
        let xs = self.div_p(&px);
        let u = self.linear_map(&xs, &kit.wdec_diags, &kit.gk);
        let mut digit = kit.digit_poly.clone();
        if mutation == RefreshMutation::PerturbDigitPolyCoefficient {
            let mid = digit.len() / 2;
            digit[mid] = addmod(digit[mid], 1, p * p);
        }
        let u0 = self.eval_poly(&u, &digit);
        let mut y = self.div_p(&self.add(&u, &self.neg(&u0)));
        y.t = p * p;
        let y = self.eval_poly(&y, &kit.lift_poly);
        Ok(self.linear_map(&y, &kit.stc_diags, &kit.gk))
    }

    /// The client refresh the server-side one must reproduce: decrypt, `round(v M / p)` on the C127 values,
    /// re-encrypt at level `lvl`.
    pub fn client_refresh(&self, ct: &Ct, mult: i64, lvl: usize, rng: &mut ToyRng) -> Ct {
        let p = self.p;
        let t = p * p;
        let tr = self.plain_tr(t);
        let vals = tr.decode_values(&self.decrypt(ct).0);
        let out: Vec<u64> = vals
            .iter()
            .map(|&v| {
                let u = centered(v, t) as i128 * mult as i128;
                assert!(u.unsigned_abs() < (t / 2) as u128, "|v M| must stay below p^2 / 2");
                let r = (u as f64 / p as f64).round() as i128;
                debug_assert_eq!((u - r * p as i128).unsigned_abs() as u64 <= p / 2, true);
                from_i128(r, t)
            })
            .collect();
        self.encrypt(&tr.encode_values(&out), t, lvl, rng)
    }
}

/// Signed coefficients modulo `q`.
fn lift(v: &[i64], q: u64) -> Vec<u64> {
    v.iter().map(|&x| from_i128(x as i128, q)).collect()
}

fn pmul(x: &[u64], y: &[u64], q: u64) -> Vec<u64> {
    x.iter().zip(y).map(|(&a, &b)| mulmod(a, b, q)).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::par::par_map;

    use super::ToyRng as Rng;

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
        // `Z / p^3` has 2.8e10 elements, too many to sweep; every digit up to the refresh's own bound, with 64
        // upper parts each.
        let (e, bound) = (3u32, refresh_setup().0.noise_digit_bound());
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

    // ----- stage 3 -----

    fn toy(l: usize, seed: u64) -> (Toy, Rng) {
        let mut rng = Rng(seed);
        (Toy::new(TOY_N, TOY_P, l, &mut rng), rng)
    }

    fn rand_plain(rng: &mut Rng, len: usize, t: u64) -> Vec<u64> {
        (0..len).map(|_| rng.below(t)).collect()
    }

    #[test]
    fn chain_primes_are_prime_and_one_modulo_every_plaintext_modulus() {
        let q = chain_primes(TOY_N, TOY_P, 8);
        for &qj in &q {
            assert!(is_prime_u64(qj) && qj < 1 << 61);
            assert_eq!(qj % TOY_P.pow(3), 1);
            assert_eq!((qj - 1) % (127 * 2 * TOY_N as u64), 0);
        }
    }

    #[test]
    fn encrypt_decrypt_and_mod_switch_preserve_the_plaintext() {
        let (toy, mut rng) = toy(6, 10);
        for e in 1..=3 {
            let t = TOY_P.pow(e);
            let m = rand_plain(&mut rng, toy.len(), t);
            let mut ct = toy.encrypt(&m, t, 5, &mut rng);
            while ct.lvl > 0 {
                assert_eq!(toy.decrypt(&ct).0, m);
                toy.mod_switch(&mut ct);
            }
            assert_eq!(toy.decrypt(&ct).0, m);
        }
    }

    #[test]
    fn mod_switch_without_the_t_multiple_corrupts_the_plaintext() {
        let (toy, mut rng) = toy(3, 11);
        let t = TOY_P.pow(2);
        let m = rand_plain(&mut rng, toy.len(), t);
        let mut ct = toy.encrypt(&m, t, 2, &mut rng);
        let primes: Vec<usize> = (0..=2).collect();
        toy.drop_prime(&mut ct.b, &primes, 2, t, false);
        toy.drop_prime(&mut ct.a, &primes, 2, t, false);
        ct.lvl = 1;
        assert_ne!(toy.decrypt(&ct).0, m);
    }

    #[test]
    fn ct_x_ct_is_the_ring_product_through_a_chain_of_squarings() {
        let (toy, mut rng) = toy(12, 12);
        for e in [2u32, 3] {
            let t = TOY_P.pow(e);
            let m1 = rand_plain(&mut rng, toy.len(), t);
            let m2 = rand_plain(&mut rng, toy.len(), t);
            let (c1, c2) = (toy.encrypt(&m1, t, 11, &mut rng), toy.encrypt(&m2, t, 11, &mut rng));
            let mut want = ring_mul_naive(&m1, &m2, TOY_N, t);
            let mut ct = toy.mul(&c1, &c2);
            assert_eq!(toy.decrypt(&ct).0, want, "e = {e}");
            for step in 0..9 {
                ct = toy.mul(&ct, &ct);
                want = ring_mul_naive(&want, &want, TOY_N, t);
                let (got, noise) = toy.decrypt(&ct);
                assert_eq!(got, want, "e = {e}, squaring {step}, noise 2^{noise:.1}");
            }
        }
    }

    #[test]
    fn relinearizing_with_the_key_for_s_instead_of_s_squared_corrupts_the_product() {
        let (toy, mut rng) = toy(3, 13);
        let t = TOY_P.pow(2);
        let wrong = toy.ks_keygen(&toy.s_eval.clone(), &mut rng);
        let m1 = rand_plain(&mut rng, toy.len(), t);
        let m2 = rand_plain(&mut rng, toy.len(), t);
        let (c1, c2) = (toy.encrypt(&m1, t, 2, &mut rng), toy.encrypt(&m2, t, 2, &mut rng));
        assert_ne!(toy.decrypt(&toy.mul_with_key(&c1, &c2, &wrong)).0, ring_mul_naive(&m1, &m2, TOY_N, t));
    }

    #[test]
    fn plaintext_operations_match_the_ring() {
        let (toy, mut rng) = toy(3, 14);
        let t = TOY_P.pow(3);
        let m1 = rand_plain(&mut rng, toy.len(), t);
        let m2 = rand_plain(&mut rng, toy.len(), t);
        let c1 = toy.encrypt(&m1, t, 2, &mut rng);
        let sum: Vec<u64> = m1.iter().zip(&m2).map(|(&a, &b)| addmod(a, b, t)).collect();
        assert_eq!(toy.decrypt(&toy.add_plain(&c1, &m2)).0, sum);
        assert_eq!(toy.decrypt(&toy.mul_plain(&c1, &m2)).0, ring_mul_naive(&m1, &m2, TOY_N, t));
        let neg: Vec<u64> = m1.iter().map(|&a| submod(0, a, t)).collect();
        assert_eq!(toy.decrypt(&toy.neg(&c1)).0, neg);
        let tripled: Vec<u64> = m1.iter().map(|&a| mulmod(a, 3, t)).collect();
        assert_eq!(toy.decrypt(&toy.mul_int(&c1, 3)).0, tripled);
    }

    // ----- stage 4 -----

    #[test]
    fn galois_slot_permutation_is_the_coefficient_automorphism_and_simply_transitive() {
        let tr = SlotTr::new(TOY_P, 3, TOY_N);
        let mut rng = Rng(20);
        let a: Vec<u64> = (0..tr.len()).map(|_| rng.below(tr.m)).collect();
        let fa = tr.forward(&a);
        let group = galois_group(TOY_N);
        assert_eq!(group.len(), NW * TOY_N);
        for &g in &group {
            let src = galois_src(g, TOY_N);
            let permuted: Vec<u64> = src.iter().map(|&x| fa[x]).collect();
            assert_eq!(tr.forward(&galois_coeffs(&a, g, TOY_N, tr.m)), permuted, "{g:?}");
        }
        for s in 0..tr.len() {
            let mut seen: Vec<usize> = group.iter().map(|&g| galois_src(g, TOY_N)[s]).collect();
            seen.sort_unstable();
            assert_eq!(seen, (0..tr.len()).collect::<Vec<_>>());
        }
    }

    #[test]
    fn homomorphic_galois_maps_decrypt_to_the_automorphism() {
        let (toy, mut rng) = toy(3, 21);
        let gk = toy.galois_keys(&mut rng);
        let t = TOY_P.pow(3);
        let m = rand_plain(&mut rng, toy.len(), t);
        let ct = toy.encrypt(&m, t, 2, &mut rng);
        for (gi, &g) in gk.group.iter().enumerate() {
            assert_eq!(toy.decrypt(&toy.apply_galois(&ct, &gk, gi)).0, galois_coeffs(&m, g, TOY_N, t), "{g:?}");
        }
        // The key of another element switches to the wrong secret.
        let digits = toy.digits(&ct.a, ct.lvl);
        let wrong = toy.galois_from_digits(&ct, &digits, &gk, 5, 6);
        assert_ne!(toy.decrypt(&wrong).0, galois_coeffs(&m, gk.group[5], TOY_N, t));
    }

    #[test]
    fn linear_maps_decrypt_to_the_matrix_product_on_slots() {
        let (toy, mut rng) = toy(5, 22);
        let gk = toy.galois_keys(&mut rng);
        for e in [2u32, 3] {
            let t = TOY_P.pow(e);
            let tr = toy.plain_tr(t).clone();
            let m = rand_plain(&mut rng, toy.len(), t);
            let ct = toy.encrypt(&m, t, 4, &mut rng);
            let v = tr.forward(&m);
            let random: Vec<Vec<u64>> = (0..toy.len()).map(|_| rand_plain(&mut rng, toy.len(), t)).collect();
            for (name, mat) in [
                ("random", random),
                ("coeff_to_slot", coeff_to_slot_matrix(&tr)),
                ("w_decode", w_decode_matrix(&tr)),
                ("values_to_plaintext", values_to_plaintext_matrix(&tr)),
            ] {
                let out = toy.linear_map(&ct, &matrix_diagonals(&mat, &gk.src), &gk);
                assert_eq!(tr.forward(&toy.decrypt(&out).0), mat_vec(&mat, &v, t), "{name}, e = {e}");
            }
            // CoeffToSlot puts the coefficients in the slots; W-decode then gives the C127 values; the last map
            // returns a plaintext whose C127 values are the slot values.
            let cts = toy.linear_map(&ct, &matrix_diagonals(&coeff_to_slot_matrix(&tr), &gk.src), &gk);
            assert_eq!(tr.forward(&toy.decrypt(&cts).0), m);
            let vals = toy.linear_map(&cts, &matrix_diagonals(&w_decode_matrix(&tr), &gk.src), &gk);
            assert_eq!(tr.forward(&toy.decrypt(&vals).0), tr.decode_values(&m));
            let back = toy.linear_map(&vals, &matrix_diagonals(&values_to_plaintext_matrix(&tr), &gk.src), &gk);
            assert_eq!(toy.decrypt(&back).0, m);
        }
    }

    #[test]
    fn a_perturbed_coeff_to_slot_diagonal_gives_wrong_slots() {
        let (toy, mut rng) = toy(2, 23);
        let gk = toy.galois_keys(&mut rng);
        let t = TOY_P.pow(3);
        let tr = toy.plain_tr(t).clone();
        let m = rand_plain(&mut rng, toy.len(), t);
        let ct = toy.encrypt(&m, t, 1, &mut rng);
        let mut diags = matrix_diagonals(&coeff_to_slot_matrix(&tr), &gk.src);
        diags[7][11] = addmod(diags[7][11], 1, t);
        assert_ne!(tr.forward(&toy.decrypt(&toy.linear_map(&ct, &diags, &gk)).0), m);
    }

    // ----- stage 5 -----

    /// Chain length for the refresh: 41 levels of depth plus margin.
    const REFRESH_LEVELS: usize = 44;
    const LIFT_BOUND: u64 = 64;

    fn refresh_setup() -> &'static (Toy, RefreshKit) {
        static SETUP: std::sync::OnceLock<(Toy, RefreshKit)> = std::sync::OnceLock::new();
        SETUP.get_or_init(|| {
            let mut rng = Rng(50);
            let toy = Toy::new(TOY_N, TOY_P, REFRESH_LEVELS, &mut rng);
            let kit = RefreshKit::new(&toy, LIFT_BOUND, &mut rng);
            (toy, kit)
        })
    }

    /// Values `v` with `|round(v M / p)| <= LIFT_BOUND` (so also `|v M| < p^2 / 2`), including the extremes.
    fn refresh_values(rng: &mut Rng, len: usize, mult: i64) -> Vec<i64> {
        let lim = ((LIFT_BOUND as i64) * TOY_P as i64 + (TOY_P as i64 - 1) / 2) / mult;
        let mut v: Vec<i64> = (0..len).map(|_| rng.below(2 * lim as u64 + 1) as i64 - lim).collect();
        v[0] = lim;
        v[1] = -lim;
        v[2] = 0;
        v
    }

    fn encrypt_values(toy: &Toy, v: &[i64], lvl: usize, rng: &mut Rng) -> Ct {
        let t = TOY_P * TOY_P;
        let tr = toy.plain_tr(t);
        toy.encrypt(&tr.encode_values(&lift(v, t)), t, lvl, rng)
    }

    fn decrypt_values(toy: &Toy, ct: &Ct) -> Vec<i64> {
        let tr = toy.plain_tr(ct.t);
        tr.decode_values(&toy.decrypt(ct).0).iter().map(|&x| centered(x, ct.t)).collect()
    }

    fn rounded(v: &[i64], mult: i64) -> Vec<i64> {
        v.iter().map(|&x| ((x * mult) as f64 / TOY_P as f64).round() as i64).collect()
    }

    #[test]
    fn eval_poly_on_ciphertexts_is_the_slotwise_polynomial() {
        let (toy, mut rng) = toy(16, 51);
        let t = TOY_P.pow(2);
        let tr = toy.plain_tr(t).clone();
        let m = rand_plain(&mut rng, toy.len(), t);
        let ct = toy.encrypt(&m, t, 15, &mut rng);
        for deg in [1usize, 2, 5, 17, 100, 257] {
            let f = rand_plain(&mut rng, deg + 1, t);
            let want: Vec<u64> = tr.forward(&m).iter().map(|&x| poly_eval(&f, x, t)).collect();
            assert_eq!(tr.forward(&toy.decrypt(&toy.eval_poly(&ct, &f)).0), want, "deg {deg}");
        }
    }

    #[test]
    fn mod_raise_gives_p_x_plus_a_bounded_noise_digit() {
        let (toy, mut rng) = toy(3, 52);
        let bk = toy.bootstrap_key(&mut rng);
        let (t2, t3) = (TOY_P * TOY_P, TOY_P.pow(3));
        let bound = toy.noise_digit_bound() as i64;
        let m = rand_plain(&mut rng, toy.len(), t2);
        let ct = toy.encrypt(&m, t2, 0, &mut rng);
        let w = toy.decrypt(&toy.mod_raise(&ct, &bk)).0;
        for (&wi, &mi) in w.iter().zip(&m) {
            let mc = centered(mi, t2) as i128;
            let j = centered(submod(wi, from_i128(TOY_P as i128 * mc, t3), t3), t3);
            assert!(j.abs() <= bound, "noise digit {j} above {bound}");
        }
    }

    /// The test harness holds the key, so it certifies the input bound by decrypting.
    fn measured_bound(toy: &Toy, ct: &Ct) -> u128 {
        let mut c = ct.clone();
        toy.mod_switch_to(&mut c, 0);
        2f64.powf(toy.decrypt(&c).1).ceil() as u128 + 1
    }

    /// An input whose `p |M| bound` reaches `q_0` would push ModRaise's noise digit past the noise polynomial's
    /// range; the refresh must refuse it.
    #[test]
    fn refresh_refuses_an_input_bound_that_breaks_mod_raise() {
        let (toy, kit) = refresh_setup();
        let mut rng = Rng(56);
        let ct = encrypt_values(toy, &vec![0i64; toy.len()], 0, &mut rng);
        let bound = measured_bound(toy, &ct);
        let m_bad = (toy.q[0] as u128 / (toy.p as u128 * bound) + 1) as i64;
        assert!(toy.refresh(&ct, m_bad, bound, kit, RefreshMutation::None).is_err());
        assert!(toy.refresh(&ct, 1, u128::MAX, kit, RefreshMutation::None).is_err(), "an overflowing bound");
    }

    #[test]
    fn refresh_is_bit_exact_against_decrypt_round_reencrypt() {
        let (toy, kit) = refresh_setup();
        let mut rng = Rng(53);
        for mult in [1i64, 7] {
            let v = refresh_values(&mut rng, toy.len(), mult);
            let ct = encrypt_values(toy, &v, 0, &mut rng);
            let out = toy.refresh(&ct, mult, measured_bound(toy, &ct), kit, RefreshMutation::None).expect("fits");
            assert!(out.lvl >= 1, "level {} left after the refresh", out.lvl);
            eprintln!("refresh M = {mult}: noise digit bound B = {}, output level {}", toy.noise_digit_bound(), out.lvl);
            let client = toy.client_refresh(&ct, mult, out.lvl, &mut rng);
            let got = decrypt_values(toy, &out);
            assert_eq!(got, rounded(&v, mult), "M = {mult}");
            assert_eq!(got, decrypt_values(toy, &client), "M = {mult}");
        }
    }

    #[test]
    fn refresh_composes_with_plaintext_products_three_times() {
        let (toy, kit) = refresh_setup();
        let mut rng = Rng(54);
        let mut v = refresh_values(&mut rng, toy.len(), 1);
        let mut ct = encrypt_values(toy, &v, 0, &mut rng);
        for round in 0..3 {
            ct = toy.refresh(&ct, 1, measured_bound(toy, &ct), kit, RefreshMutation::None).expect("fits");
            v = rounded(&v, 1);
            assert_eq!(decrypt_values(toy, &ct), v, "round {round}");
            // A plaintext product that brings the values back up: `|y| <= 64` times 3,000 stays below the bound.
            ct = toy.mul_int(&ct, 3000);
            v = v.iter().map(|&x| x * 3000).collect();
            assert_eq!(decrypt_values(toy, &ct), v, "round {round}, after the product");
        }
    }

    fn refresh_with(mutation: RefreshMutation) -> (Vec<i64>, Vec<i64>) {
        let (toy, kit) = refresh_setup();
        let mut rng = Rng(55);
        let v = refresh_values(&mut rng, toy.len(), 1);
        let ct = encrypt_values(toy, &v, 0, &mut rng);
        (decrypt_values(toy, &toy.refresh(&ct, 1, measured_bound(toy, &ct), kit, mutation).expect("fits")), rounded(&v, 1))
    }

    #[test]
    fn refresh_with_a_perturbed_digit_polynomial_coefficient_is_wrong() {
        let (got, want) = refresh_with(RefreshMutation::PerturbDigitPolyCoefficient);
        assert_ne!(got, want);
    }

    #[test]
    fn refresh_without_the_noise_digit_step_is_wrong() {
        let (got, want) = refresh_with(RefreshMutation::SkipNoiseDigit);
        assert_ne!(got, want);
    }

    #[test]
    fn refresh_with_a_perturbed_coeff_to_slot_diagonal_is_wrong() {
        let (got, want) = refresh_with(RefreshMutation::PerturbCoeffToSlotDiagonal);
        assert_ne!(got, want);
    }
}
