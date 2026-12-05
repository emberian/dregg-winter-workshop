//! RNS arithmetic in `R_q = Z_q[X]/(X^N + 1)` for `q = p * Delta`, and the exact rounding `R_q -> R_p`.
//!
//! A ring element mod `q` is stored limb-major: `L` blocks of `N` residues, block `i` modulo `moduli[i]`.
//! Limb 0 is always the share modulus `p`; `Delta` is the product of the remaining one or two limbs.
//!
//! **Domains.** Data polynomials are kept in plain form (coefficient or NTT). Public constants that are only
//! ever multiplied pointwise against data are stored in Montgomery form, so `Mont64Ctx::mul(data, const_mont)`
//! returns the plain product with one reduction. [`NegacyclicNtt::forward`] and `inverse` are linear and their
//! twiddles are Montgomery-form, so plain input gives plain output.
//!
//! **Rounding** ([`Rns::round_to_p`]). For `u in Z_q` given by residues `(u_p, u_Delta)`, let `c = u mod Delta` in
//! `[0, Delta)`. Then `u - c` is a multiple of `Delta`, and `floor(u / Delta) mod p = (u_p - c) * Delta^{-1} mod p`
//! exactly. With three limbs, `c` is rebuilt from its two residues by Garner's formula in `u128`. No division by
//! a non-power-of-two is approximated: the map is exact on every input.

use hfhss_benches::{Mont64Ctx, NegacyclicNtt};

/// `p = 2^61 - 2^54 + 1`, the share modulus (2-adicity 54).
pub const P61: u64 = dark_nonlin::field61::P61;
/// Largest prime `< 2^62` with `2^16 | q - 1`.
pub const Q62A: u64 = 0x3fff_ffff_ffff_0001;
/// Second largest prime `< 2^62` with `2^16 | q - 1`.
pub const Q62B: u64 = 0x3fff_ffff_ffe8_0001;
/// Small NTT primes (`2^16 | q - 1`) for the reduced-gap rounding experiments.
pub const Q17: u64 = 65537;
pub const Q30: u64 = 0x3ffc_0001;
pub const Q42: u64 = 0x3ff_ffe8_0001;

/// An RNS basis `q = p * Delta` with negacyclic NTT tables for each limb.
pub struct Rns {
    pub n: usize,
    pub moduli: Vec<u64>,
    pub ntt: Vec<NegacyclicNtt>,
    /// `Delta = prod moduli[1..]` (fits `u128` because at most two limbs below `2^62`).
    pub delta: u128,
    /// `Delta^{-1} mod p` in Montgomery form of limb 0.
    delta_inv_mont_p: u64,
    /// `moduli[1]^{-1} mod moduli[2]` in Montgomery form of limb 2 (three limbs only).
    garner_inv_mont: u64,
}

impl Rns {
    /// `moduli[0]` is `p`; one or two further limbs make up `Delta`. Every modulus must be an odd prime below
    /// `2^62` with `2N | q - 1`, and all must be distinct.
    pub fn new(n: usize, moduli: &[u64]) -> Self {
        assert!(moduli.len() == 2 || moduli.len() == 3, "q = p * Delta with Delta one or two limbs");
        for (i, &a) in moduli.iter().enumerate() {
            assert!(is_prime_u64(a), "modulus {a} is not prime");
            assert!(a < (1u64 << 62) && (a - 1) % (2 * n as u64) == 0, "modulus {a} is not NTT-friendly at N={n}");
            for &b in &moduli[i + 1..] {
                assert_ne!(a, b);
            }
        }
        let ntt: Vec<NegacyclicNtt> = moduli.iter().map(|&q| NegacyclicNtt::new(n, q)).collect();
        let delta: u128 = moduli[1..].iter().map(|&q| q as u128).product();
        let p = moduli[0];
        let delta_mod_p = (delta % p as u128) as u64;
        let delta_inv = pow_mod(delta_mod_p, p - 2, p);
        let delta_inv_mont_p = ntt[0].ctx.to_mont(delta_inv);
        let garner_inv_mont = if moduli.len() == 3 {
            let (q1, q2) = (moduli[1], moduli[2]);
            ntt[2].ctx.to_mont(pow_mod(q1 % q2, q2 - 2, q2))
        } else {
            0
        };
        Self { n, moduli: moduli.to_vec(), ntt, delta, delta_inv_mont_p, garner_inv_mont }
    }

    pub fn limbs(&self) -> usize {
        self.moduli.len()
    }
    pub fn p(&self) -> u64 {
        self.moduli[0]
    }
    pub fn ctx(&self, limb: usize) -> &Mont64Ctx {
        &self.ntt[limb].ctx
    }
    /// `log2 q`.
    pub fn log2_q(&self) -> f64 {
        self.moduli.iter().map(|&q| (q as f64).log2()).sum()
    }
    pub fn zero(&self) -> Vec<u64> {
        vec![0; self.limbs() * self.n]
    }

    /// Centered lift of a polynomial mod `p` (coefficients in `[0, p)`, read as `(-p/2, p/2]`) into every limb.
    pub fn lift_from_p(&self, src: &[u64], out: &mut [u64]) {
        let n = self.n;
        let p = self.p();
        let half = p / 2;
        debug_assert_eq!(src.len(), n);
        out[..n].copy_from_slice(src);
        for (l, &q) in self.moduli.iter().enumerate().skip(1) {
            let dst = &mut out[l * n..(l + 1) * n];
            if q > p {
                // A centered value has |v| < p < q, so one conditional add suffices.
                for (d, &v) in dst.iter_mut().zip(src) {
                    *d = if v > half { q - (p - v) } else { v };
                }
            } else {
                for (d, &v) in dst.iter_mut().zip(src) {
                    *d = if v > half { (q - (p - v) % q) % q } else { v % q };
                }
            }
        }
    }

    /// Lift signed small coefficients into every limb.
    pub fn from_signed(&self, src: &[i64]) -> Vec<u64> {
        let n = self.n;
        let mut out = self.zero();
        for (l, &q) in self.moduli.iter().enumerate() {
            for (d, &v) in out[l * n..(l + 1) * n].iter_mut().zip(src) {
                *d = v.rem_euclid(q as i64) as u64;
            }
        }
        out
    }

    pub fn forward(&self, a: &mut [u64]) {
        for (l, t) in self.ntt.iter().enumerate() {
            t.forward(&mut a[l * self.n..(l + 1) * self.n]);
        }
    }
    pub fn inverse(&self, a: &mut [u64]) {
        for (l, t) in self.ntt.iter().enumerate() {
            t.inverse(&mut a[l * self.n..(l + 1) * self.n]);
        }
    }

    /// Convert a plain-form element to Montgomery form, limb by limb.
    pub fn to_mont(&self, a: &mut [u64]) {
        for (l, t) in self.ntt.iter().enumerate() {
            for v in &mut a[l * self.n..(l + 1) * self.n] {
                *v = t.ctx.to_mont(*v);
            }
        }
    }

    /// `acc += a * b_mont` pointwise (plain result).
    pub fn mul_acc(&self, acc: &mut [u64], a: &[u64], b_mont: &[u64]) {
        for (l, t) in self.ntt.iter().enumerate() {
            let q = t.ctx.q;
            let r = l * self.n..(l + 1) * self.n;
            for ((c, &x), &y) in acc[r.clone()].iter_mut().zip(&a[r.clone()]).zip(&b_mont[r]) {
                let s = *c + t.ctx.mul(x, y);
                *c = if s >= q { s - q } else { s };
            }
        }
    }
    /// `acc -= a * b_mont` pointwise.
    pub fn mul_sub(&self, acc: &mut [u64], a: &[u64], b_mont: &[u64]) {
        for (l, t) in self.ntt.iter().enumerate() {
            let q = t.ctx.q;
            let r = l * self.n..(l + 1) * self.n;
            for ((c, &x), &y) in acc[r.clone()].iter_mut().zip(&a[r.clone()]).zip(&b_mont[r]) {
                let m = t.ctx.mul(x, y);
                *c = if *c >= m { *c - m } else { *c + q - m };
            }
        }
    }
    /// `out = a * b_mont` pointwise.
    pub fn mul(&self, out: &mut [u64], a: &[u64], b_mont: &[u64]) {
        for (l, t) in self.ntt.iter().enumerate() {
            let r = l * self.n..(l + 1) * self.n;
            for ((c, &x), &y) in out[r.clone()].iter_mut().zip(&a[r.clone()]).zip(&b_mont[r]) {
                *c = t.ctx.mul(x, y);
            }
        }
    }
    pub fn add_assign(&self, acc: &mut [u64], a: &[u64]) {
        for (l, &q) in self.moduli.iter().enumerate() {
            let r = l * self.n..(l + 1) * self.n;
            for (c, &x) in acc[r.clone()].iter_mut().zip(&a[r]) {
                let s = *c + x;
                *c = if s >= q { s - q } else { s };
            }
        }
    }
    pub fn sub_assign(&self, acc: &mut [u64], a: &[u64]) {
        for (l, &q) in self.moduli.iter().enumerate() {
            let r = l * self.n..(l + 1) * self.n;
            for (c, &x) in acc[r.clone()].iter_mut().zip(&a[r]) {
                *c = if *c >= x { *c - x } else { *c + q - x };
            }
        }
    }

    /// `out[j] = floor(u_j / Delta) mod p` for a coefficient-domain element `u` of `R_q`.
    pub fn round_to_p(&self, u: &[u64], out: &mut [u64]) {
        let n = self.n;
        let c0 = &self.ntt[0].ctx;
        let p = c0.q;
        match self.limbs() {
            2 => {
                for j in 0..n {
                    let c = u[n + j] as u128;
                    out[j] = self.finish_round(c0, p, u[j], c);
                }
            }
            3 => {
                let (q1, q2) = (self.moduli[1], self.moduli[2]);
                let c2 = &self.ntt[2].ctx;
                for j in 0..n {
                    let r1 = u[n + j];
                    let r2 = u[2 * n + j];
                    let r1m = if r1 >= q2 { r1 % q2 } else { r1 };
                    let d = if r2 >= r1m { r2 - r1m } else { r2 + q2 - r1m };
                    let h = c2.mul(d, self.garner_inv_mont);
                    let c = r1 as u128 + (q1 as u128) * (h as u128);
                    out[j] = self.finish_round(c0, p, u[j], c);
                }
            }
            _ => unreachable!(),
        }
    }

    #[inline(always)]
    fn finish_round(&self, c0: &Mont64Ctx, p: u64, u_p: u64, c: u128) -> u64 {
        // c < Delta < p * 2^64, so redc(c) = c R^{-1} mod p and one more Montgomery product by R^2 gives c mod p.
        let c_mod_p = c0.mul(c0.redc(c), c0.r2);
        let diff = if u_p >= c_mod_p { u_p - c_mod_p } else { u_p + p - c_mod_p };
        c0.mul(diff, self.delta_inv_mont_p)
    }

    /// Centered representative of a residue mod `p`.
    pub fn center_p(&self, v: u64) -> i64 {
        let p = self.p();
        if v > p / 2 {
            -((p - v) as i64)
        } else {
            v as i64
        }
    }

    /// Coefficient `j` of a coefficient-domain element as the integer in `[0, q)` (CRT; diagnostics and tests).
    pub fn crt_coeff(&self, u: &[u64], j: usize) -> num_bigint::BigUint {
        use num_bigint::BigUint;
        let n = self.n;
        let q: BigUint = self.moduli.iter().map(|&m| BigUint::from(m)).product();
        let mut acc = BigUint::from(0u32);
        for (l, &ql) in self.moduli.iter().enumerate() {
            let m = &q / BigUint::from(ql);
            let m_mod = (&m % BigUint::from(ql)).to_u64_digits().first().copied().unwrap_or(0);
            let inv = pow_mod(m_mod, ql - 2, ql);
            acc += m * BigUint::from(((u[l * n + j] as u128 * inv as u128) % ql as u128) as u64);
        }
        acc % q
    }

    /// Centered representative mod `q` of coefficient `j`, which must fit `i128` (diagnostics and tests).
    pub fn center_q(&self, u: &[u64], j: usize) -> i128 {
        use num_bigint::{BigInt, BigUint};
        let q: BigUint = self.moduli.iter().map(|&m| BigUint::from(m)).product();
        let v = self.crt_coeff(u, j);
        let c: BigInt = if &v > &(&q >> 1) { BigInt::from(v) - BigInt::from(q) } else { BigInt::from(v) };
        i128::try_from(c).expect("centered coefficient does not fit i128")
    }
}

/// Deterministic Miller–Rabin for `u64` (the first twelve prime bases are exact below `3.3 * 10^24`).
pub fn is_prime_u64(n: u64) -> bool {
    const BASES: [u64; 12] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];
    if n < 2 {
        return false;
    }
    for &b in &BASES {
        if n % b == 0 {
            return n == b;
        }
    }
    let s = (n - 1).trailing_zeros();
    let d = (n - 1) >> s;
    'base: for &a in &BASES {
        let mut x = pow_mod(a, d, n);
        if x == 1 || x == n - 1 {
            continue;
        }
        for _ in 1..s {
            x = ((x as u128 * x as u128) % n as u128) as u64;
            if x == n - 1 {
                continue 'base;
            }
        }
        return false;
    }
    true
}

pub fn pow_mod(b: u64, mut e: u64, m: u64) -> u64 {
    let mut r = 1u128;
    let mut bb = (b % m) as u128;
    let mm = m as u128;
    while e > 0 {
        if e & 1 == 1 {
            r = r * bb % mm;
        }
        bb = bb * bb % mm;
        e >>= 1;
    }
    r as u64
}

/// Public pseudorandom offsets in `R_q`, from AES-128 in counter mode under a public key. Both parties add the
/// same offset before rounding. Modelling AES as a PRF and the shares as independent of the offset, the garbler's
/// pre-rounding value is then uniform mod `q` and the rounding-failure probability is `|noise_j| / Delta` per
/// coefficient, at zero communication.
pub struct PublicPrg {
    aes: dark_nonlin::aes_ggm::Aes128,
}

impl PublicPrg {
    pub fn new(seed: [u8; 16]) -> Self {
        Self { aes: dark_nonlin::aes_ggm::Aes128::new(&seed) }
    }

    /// Fill `out` (limb-major, `components` ring elements) with uniform residues for operation `id`, by
    /// rejection sampling below the next power of two of each modulus.
    pub fn fill(&self, rns: &Rns, id: u64, components: usize, out: &mut [u64]) {
        let n = rns.n;
        let l = rns.limbs();
        debug_assert_eq!(out.len(), components * l * n);
        let mut ctr = 0u64;
        let mut buf: Vec<[u8; 16]> = vec![[0u8; 16]; 64];
        let mut words: Vec<u64> = Vec::with_capacity(128);
        let mut pos = 0usize;
        for c in 0..components {
            for (li, &q) in rns.moduli.iter().enumerate() {
                let mask = if q.is_power_of_two() { q - 1 } else { (1u64 << (64 - q.leading_zeros())) - 1 };
                let base = (c * l + li) * n;
                let mut j = 0;
                while j < n {
                    if pos == words.len() {
                        for (k, b) in buf.iter_mut().enumerate() {
                            b[..8].copy_from_slice(&id.to_le_bytes());
                            b[8..].copy_from_slice(&(ctr + k as u64).to_le_bytes());
                        }
                        ctr += buf.len() as u64;
                        self.aes.encrypt_blocks(&mut buf);
                        words.clear();
                        for b in &buf {
                            words.push(u64::from_le_bytes(b[..8].try_into().unwrap()));
                            words.push(u64::from_le_bytes(b[8..].try_into().unwrap()));
                        }
                        pos = 0;
                    }
                    let w = words[pos] & mask;
                    pos += 1;
                    if w < q {
                        out[base + j] = w;
                        j += 1;
                    }
                }
            }
        }
    }
}

/// Secret randomness (secret keys, errors, MAC keys) from ChaCha20.
pub type SecretRng = rand_chacha::ChaCha20Rng;

/// Uniform ternary secret in `{-1, 0, 1}^N`.
pub fn sample_ternary(rng: &mut impl rand::RngCore, n: usize) -> Vec<i64> {
    (0..n)
        .map(|_| loop {
            let b = rng.next_u32() & 3;
            if b < 3 {
                break b as i64 - 1;
            }
        })
        .collect()
}

/// Centered binomial error with parameter `ETA` (variance `ETA/2`, support `[-ETA, ETA]`).
pub const ETA: u32 = 21;
pub fn sample_cbd(rng: &mut impl rand::RngCore, n: usize) -> Vec<i64> {
    (0..n)
        .map(|_| {
            let a = rng.next_u64();
            let m = (1u64 << ETA) - 1;
            (a & m).count_ones() as i64 - ((a >> ETA) & m).count_ones() as i64
        })
        .collect()
}

/// Uniform element of `R_q` (limb-major).
pub fn sample_uniform(rng: &mut impl rand::RngCore, rns: &Rns) -> Vec<u64> {
    let mut out = rns.zero();
    for (l, &q) in rns.moduli.iter().enumerate() {
        let mask = (1u64 << (64 - q.leading_zeros())) - 1;
        for v in &mut out[l * rns.n..(l + 1) * rns.n] {
            *v = loop {
                let w = rng.next_u64() & mask;
                if w < q {
                    break w;
                }
            };
        }
    }
    out
}

/// Uniform residues mod `p` in `[-(p-1)/2 + m, (p-1)/2 - m]`, stored in `[0, p)`: a MAC key `k` drawn here keeps
/// `k + v` inside `(-p/2, p/2]` for every `|v| <= m`, so the centered lift of a fresh tag never wraps.
pub fn sample_key_mod_p(rng: &mut impl rand::RngCore, p: u64, n: usize, margin: u64) -> Vec<u64> {
    let half = (p - 1) / 2 - margin;
    let width = 2 * half + 1;
    let mask = (1u64 << (64 - width.leading_zeros())) - 1;
    (0..n)
        .map(|_| loop {
            let w = rng.next_u64() & mask;
            if w < width {
                let c = w as i64 - half as i64;
                break if c < 0 { p - c.unsigned_abs() } else { c as u64 };
            }
        })
        .collect()
}

/// Negacyclic product of two signed polynomials over `Z` (schoolbook; for tests and clear references).
pub fn negacyclic_mul_i64(a: &[i64], b: &[i64]) -> Vec<i64> {
    let n = a.len();
    let mut out = vec![0i128; n];
    for (i, &ai) in a.iter().enumerate() {
        if ai == 0 {
            continue;
        }
        for (j, &bj) in b.iter().enumerate() {
            let k = i + j;
            let prod = ai as i128 * bj as i128;
            if k < n {
                out[k] += prod;
            } else {
                out[k - n] -= prod;
            }
        }
    }
    out.into_iter().map(|v| i64::try_from(v).expect("clear product overflows i64")).collect()
}

/// Encode a signed polynomial mod `p` (`[0, p)`).
pub fn to_mod_p(v: &[i64], p: u64) -> Vec<u64> {
    v.iter().map(|&x| x.rem_euclid(p as i64) as u64).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigUint;
    use rand::{RngCore, SeedableRng};

    fn check_round(n: usize, moduli: &[u64]) {
        let rns = Rns::new(n, moduli);
        let mut rng = SecretRng::seed_from_u64(7);
        let u = sample_uniform(&mut rng, &rns);
        let mut u = u;
        // Boundary coefficients: u = q - 1 (every residue q_i - 1, so c = Delta - 1), u = 0, and for three limbs
        // a residue r1 >= q2 (the Garner reduction branch, otherwise hit with probability ~2^-41).
        for (l, &q) in moduli.iter().enumerate() {
            u[l * n] = q - 1;
            u[l * n + 1] = 0;
        }
        if moduli.len() == 3 && moduli[1] > moduli[2] {
            u[n + 2] = moduli[1] - 1;
            u[n + 3] = moduli[2] + 5;
        }
        let mut out = vec![0u64; n];
        rns.round_to_p(&u, &mut out);
        for j in 0..n {
            let uq = rns.crt_coeff(&u, j);
            let expect = (uq / BigUint::from(rns.delta)) % BigUint::from(moduli[0]);
            assert_eq!(BigUint::from(out[j]), expect, "coefficient {j}");
        }
    }

    #[test]
    fn round_to_p_equals_floor_division_two_and_three_limbs() {
        check_round(1 << 10, &[P61, Q62A]);
        check_round(1 << 10, &[P61, Q62A, Q62B]);
        check_round(1 << 10, &[Q30, Q42]);
        check_round(1 << 10, &[P61, Q17]);
    }

    /// Every published modulus is prime and has the stated size (the 42-bit constant was once mistyped as a
    /// 46-bit composite, which only surfaced as a panic deep in the NTT table setup).
    #[test]
    fn published_moduli_are_prime_with_stated_sizes() {
        for (q, bits) in [(P61, 61), (Q62A, 62), (Q62B, 62), (Q17, 17), (Q30, 30), (Q42, 42)] {
            assert!(is_prime_u64(q), "{q:#x} is not prime");
            assert_eq!(64 - q.leading_zeros(), bits, "{q:#x} has the wrong size");
            assert_eq!((q - 1) % (1 << 16), 0, "{q:#x} is not 1 mod 2^16");
        }
        assert!(!is_prime_u64(0x3fff_ffe8_0001));
        assert!(!is_prime_u64(3215031751)); // strong pseudoprime to bases 2, 3, 5, 7
    }

    #[test]
    #[should_panic(expected = "is not prime")]
    fn rns_rejects_composite_modulus_up_front() {
        // 1 mod 2^16 and composite (the mistyped constant): rejected by Rns::new itself.
        let _ = Rns::new(1 << 10, &[P61, 0x3fff_ffe8_0001]);
    }

    #[test]
    fn ntt_product_matches_schoolbook_negacyclic() {
        let n = 1 << 9;
        let rns = Rns::new(n, &[P61, Q62A, Q62B]);
        let mut rng = SecretRng::seed_from_u64(3);
        let a = sample_cbd(&mut rng, n);
        let b: Vec<i64> = (0..n).map(|_| (rng.next_u64() % 2001) as i64 - 1000).collect();
        let mut ah = rns.from_signed(&a);
        let mut bh = rns.from_signed(&b);
        rns.forward(&mut ah);
        rns.forward(&mut bh);
        rns.to_mont(&mut bh);
        let mut c = rns.zero();
        rns.mul(&mut c, &ah, &bh);
        rns.inverse(&mut c);
        let clear = negacyclic_mul_i64(&a, &b);
        for j in 0..n {
            assert_eq!(rns.center_q(&c, j), clear[j] as i128);
        }
    }
}
