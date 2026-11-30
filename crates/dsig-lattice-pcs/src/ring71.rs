//! `R = Z_{p61}[X] / Phi_71(X)`, `Phi_71 = 1 + X + ... + X^70`: a cyclotomic ring of degree 70
//! that is a field modulo `p61`.
//!
//! `p61` has multiplicative order 70 modulo 71, so `Phi_71` is irreducible over `F_{p61}` and
//! `R_q = F_{p61^70}`. Every nonzero element is invertible, so a polynomial identity of degree `d`
//! over `R_q` checked at one challenge drawn from a set `C` of distinct elements errs with
//! probability at most `d / |C|`, with no assumption on how the challenge distributes over NTT
//! slots (there is one slot). This is the ring proposed in `notes/compress.md`; the shipped ring
//! is [`crate::ring64`] (`X^64 + 1`, 64 linear slots).
//!
//! **Representation.** [`Ring71Coeff`] is the power basis `c_0 + c_1 X + ... + c_69 X^69`.
//! Products are computed modulo `X^71 - 1` (a cyclic convolution) and then reduced by
//! `X^70 = -(1 + X + ... + X^69)`: `c_i = h_i - h_70`. In this basis
//! `||a b||_inf <= 2 ||a||_1 ||b||_inf` (expansion factor 2).
//!
//! **Arithmetic.** A product of two elements has degree at most 138, so it is exact in a
//! length-256 cyclic NTT over `F_{p61}` (`2^54 | p61 - 1`). [`Ring71Ntt`] is the evaluation of a
//! reduced element at the 256th roots of unity; [`Ring71Acc`] is the evaluation of a sum of
//! products (degree at most 138), reduced once by [`Ring71Acc::reduce`]. Matrix-vector products
//! therefore cost one pointwise multiply-accumulate per entry and one inverse NTT and reduction
//! per output.

use std::sync::OnceLock;

use dsig_field::fp::{Fp, P};
use dsig_field::transcript::Transcript;

use crate::ring64::{centered_fp, fp_from_signed};

/// Degree of `Phi_71`: coefficients per ring element.
pub const DEG71: usize = 70;
/// `71`: the cyclotomic index.
pub const IDX71: usize = 71;
/// NTT length: products have degree at most `2 * 69 = 138 < 256`.
pub const NTT71_LEN: usize = 256;
/// Bitpacked wire width: `70 * 61 = 4270` bits, 534 bytes (the two top bits are zero).
pub const RING71_WIRE_BYTES: usize = 534;

/// Power-basis element of `Z_{p61}[X] / Phi_71(X)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ring71Coeff(pub [Fp; DEG71]);

/// Evaluation of a reduced element (degree at most 69) at the 256th roots of unity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ring71Ntt(pub [Fp; NTT71_LEN]);

/// Evaluation of a sum of products of reduced elements (degree at most 138), not yet reduced.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ring71Acc(pub [Fp; NTT71_LEN]);

struct Tables {
    /// Twiddles of stage `s` (butterfly span `2^(s+1)`): `w_{2^(s+1)}^j`, `j < 2^s`.
    stages: Vec<Vec<Fp>>,
    /// The same for the inverse transform.
    inv_stages: Vec<Vec<Fp>>,
    inv_n: Fp,
}

fn tables() -> &'static Tables {
    static TAB: OnceLock<Tables> = OnceLock::new();
    TAB.get_or_init(|| {
        let stage = |inverse: bool| -> Vec<Vec<Fp>> {
            (0..8)
                .map(|s| {
                    let w = Fp::two_adic_generator(s + 1);
                    let w = if inverse { w.inverse() } else { w };
                    core::iter::successors(Some(Fp::ONE), |x| Some(*x * w)).take(1 << s).collect()
                })
                .collect()
        };
        Tables { stages: stage(false), inv_stages: stage(true), inv_n: Fp::new(NTT71_LEN as u64).inverse() }
    })
}

/// In-place cyclic NTT of length 256 (natural order in and out).
fn ntt256(a: &mut [Fp; NTT71_LEN], stages: &[Vec<Fp>]) {
    let shift = usize::BITS - 8;
    for i in 0..NTT71_LEN {
        let j = i.reverse_bits() >> shift;
        if i < j {
            a.swap(i, j);
        }
    }
    for (s, tw) in stages.iter().enumerate() {
        let half = 1usize << s;
        for base in (0..NTT71_LEN).step_by(2 * half) {
            for j in 0..half {
                let u = a[base + j];
                let v = a[base + j + half] * tw[j];
                a[base + j] = u + v;
                a[base + j + half] = u - v;
            }
        }
    }
}

impl Ring71Coeff {
    pub const ZERO: Self = Self([Fp::ZERO; DEG71]);

    pub fn one() -> Self {
        let mut c = [Fp::ZERO; DEG71];
        c[0] = Fp::ONE;
        Self(c)
    }

    pub fn from_signed(coeffs: &[i64; DEG71]) -> Self {
        Self(coeffs.map(fp_from_signed))
    }

    /// Coefficients lifted to `(-p/2, p/2]`.
    pub fn centered(&self) -> [i64; DEG71] {
        self.0.map(centered_fp)
    }

    pub fn norm_inf(&self) -> u64 {
        self.0.iter().map(|&c| centered_fp(c).unsigned_abs()).max().unwrap_or(0)
    }

    pub fn norm_l1(&self) -> u128 {
        self.0.iter().map(|&c| centered_fp(c).unsigned_abs() as u128).sum()
    }

    pub fn add(&self, rhs: &Self) -> Self {
        Self(core::array::from_fn(|i| self.0[i] + rhs.0[i]))
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        Self(core::array::from_fn(|i| self.0[i] - rhs.0[i]))
    }

    pub fn to_ntt(&self) -> Ring71Ntt {
        let mut a = [Fp::ZERO; NTT71_LEN];
        a[..DEG71].copy_from_slice(&self.0);
        ntt256(&mut a, &tables().stages);
        Ring71Ntt(a)
    }

    /// The product, by schoolbook convolution modulo `X^71 - 1` and reduction by `Phi_71`.
    /// Reference for the NTT path.
    pub fn mul_schoolbook(&self, rhs: &Self) -> Self {
        let mut h = [Fp::ZERO; IDX71];
        for i in 0..DEG71 {
            for j in 0..DEG71 {
                h[(i + j) % IDX71] += self.0[i] * rhs.0[j];
            }
        }
        reduce_cyclic(&h)
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        self.to_ntt().mul(&rhs.to_ntt()).reduce()
    }

    pub fn is_zero(&self) -> bool {
        self.0.iter().all(|&c| c == Fp::ZERO)
    }

    /// The inverse in the field `F_{p61}[X] / Phi_71`, by the extended Euclidean algorithm over
    /// `F_{p61}[X]`; `None` for zero.
    pub fn inverse(&self) -> Option<Self> {
        if self.is_zero() {
            return None;
        }
        // Invariant: s_i * a = r_i (mod Phi_71). Start from (r0, s0) = (Phi_71, 0), (r1, s1) = (a, 1).
        let mut r0: Vec<Fp> = vec![Fp::ONE; IDX71];
        let mut r1: Vec<Fp> = trim(self.0.to_vec());
        let mut s0: Vec<Fp> = Vec::new();
        let mut s1: Vec<Fp> = vec![Fp::ONE];
        while !r1.is_empty() {
            let (q, r) = poly_divmod(&r0, &r1);
            let s2 = poly_sub(&s0, &poly_mul(&q, &s1));
            r0 = std::mem::replace(&mut r1, r);
            s0 = std::mem::replace(&mut s1, s2);
        }
        // `r0` is a nonzero constant because `Phi_71` is irreducible and `a != 0`.
        if r0.len() != 1 {
            return None;
        }
        let c = r0[0].inverse();
        let mut h = [Fp::ZERO; IDX71];
        // Reduce `s0 * c` modulo `X^71 - 1`, then by `Phi_71`.
        for (i, &v) in s0.iter().enumerate() {
            h[i % IDX71] += v * c;
        }
        Some(reduce_cyclic(&h))
    }

    /// 61-bit little-endian packing of the 70 coefficients.
    pub fn to_wire_bytes(&self) -> [u8; RING71_WIRE_BYTES] {
        let mut out = [0u8; RING71_WIRE_BYTES];
        let mut bit = 0usize;
        for c in &self.0 {
            let v = c.value();
            for b in 0..61 {
                if (v >> b) & 1 == 1 {
                    out[bit >> 3] |= 1 << (bit & 7);
                }
                bit += 1;
            }
        }
        out
    }

    /// Inverse of [`Self::to_wire_bytes`]; `None` for a coefficient `>= p` or a nonzero pad bit.
    pub fn from_wire_bytes(bytes: &[u8; RING71_WIRE_BYTES]) -> Option<Self> {
        let mut out = [Fp::ZERO; DEG71];
        let mut bit = 0usize;
        for slot in &mut out {
            let mut v = 0u64;
            for b in 0..61 {
                v |= (((bytes[bit >> 3] >> (bit & 7)) & 1) as u64) << b;
                bit += 1;
            }
            *slot = Fp::from_canonical(v)?;
        }
        if bytes[RING71_WIRE_BYTES - 1] >> 6 != 0 {
            return None;
        }
        Some(Self(out))
    }
}

/// Slots of the CRT evaluation domain on the subgroup of order 128.
pub const CRT71_LO: usize = 128;
/// Slots on the coset `G <w_16>`, `G = w_2048`.
pub const CRT71_HI: usize = 16;
/// `128 + 16 = 144` slots: the modulus `M = (X^128 - 1)(X^16 - C)`, `C = G^16 = w_128`, has
/// degree 144, above the degree 138 of any sum of products of reduced elements. The two factors
/// are coprime because a common root `r` would give `C^8 = r^128 = 1`, and `C^8 = w_16 != 1`.
/// The bilinear complexity of multiplication in `F_{p^70}` is `2 * 70 - 1 = 139`, so no
/// evaluation-based product of reduced elements needs fewer than 139 slots; the 256-slot NTT
/// above uses 256.
pub const CRT71_LEN: usize = CRT71_LO + CRT71_HI;

struct CrtTables {
    /// `G^j`, `j < 16`.
    g_pow: [Fp; CRT71_HI],
    /// `G^-j / (16 (C^8 - 1))`, `j < 16`: the coset interpolation and the CRT factor in one.
    g_inv_pow: [Fp; CRT71_HI],
    /// `C^k`, `k < 8`.
    c_pow: [Fp; 8],
    /// `1 / 128`.
    inv_lo: Fp,
    /// `1 / (C^8 - 1)`.
    inv_c8m1: Fp,
}

fn crt_tables() -> &'static CrtTables {
    static TAB: OnceLock<CrtTables> = OnceLock::new();
    TAB.get_or_init(|| {
        let g = Fp::two_adic_generator(11);
        let c = g.pow(CRT71_HI as u64);
        let c8m1 = c.pow(8) - Fp::ONE;
        assert_ne!(c8m1, Fp::ZERO, "X^128 - 1 and X^16 - C must be coprime");
        let inv_c8m1 = c8m1.inverse();
        let ginv = g.inverse();
        let inv_hi = Fp::new(CRT71_HI as u64).inverse();
        CrtTables {
            g_pow: core::array::from_fn(|j| g.pow(j as u64)),
            g_inv_pow: core::array::from_fn(|j| ginv.pow(j as u64) * inv_hi * inv_c8m1),
            c_pow: core::array::from_fn(|k| c.pow(k as u64)),
            inv_lo: Fp::new(CRT71_LO as u64).inverse(),
            inv_c8m1,
        }
    })
}

/// In-place cyclic NTT of length `a.len() = 2^stages.len()` (natural order in and out), with
/// the stage twiddles of [`tables`].
fn ntt_pow2(a: &mut [Fp], stages: &[Vec<Fp>]) {
    let n = a.len();
    debug_assert_eq!(n, 1 << stages.len());
    let shift = usize::BITS - stages.len() as u32;
    for i in 0..n {
        let j = i.reverse_bits() >> shift;
        if i < j {
            a.swap(i, j);
        }
    }
    for (s, tw) in stages.iter().enumerate() {
        let half = 1usize << s;
        for base in (0..n).step_by(2 * half) {
            for j in 0..half {
                let u = a[base + j];
                let v = a[base + j + half] * tw[j];
                a[base + j] = u + v;
                a[base + j + half] = u - v;
            }
        }
    }
}

/// The evaluation of a reduced element on the CRT domain: slots `0..128` are `a(w_128^i)`,
/// slots `128..144` are `a(G w_16^i)`.
pub fn crt_forward(a: &[Fp; DEG71]) -> [Fp; CRT71_LEN] {
    let t = tables();
    let ct = crt_tables();
    let mut out = [Fp::ZERO; CRT71_LEN];
    let (lo, hi) = out.split_at_mut(CRT71_LO);
    lo[..DEG71].copy_from_slice(a);
    ntt_pow2(lo, &t.stages[..7]);
    // `a(G Y)` modulo `Y^16 - 1`: coefficient `16k + j` contributes `C^k G^j a_{16k+j}` to `Y^j`.
    for (m, &v) in a.iter().enumerate() {
        hi[m % CRT71_HI] += v * ct.c_pow[m / CRT71_HI];
    }
    for (h, &g) in hi.iter_mut().zip(&ct.g_pow) {
        *h *= g;
    }
    ntt_pow2(hi, &t.stages[..4]);
    out
}

/// The unique polynomial `h` of degree below 144 with the evaluations `v` on the CRT domain,
/// reduced modulo `X^71 - 1` and by `Phi_71`. Exact for any sum of products of reduced elements.
///
/// `r1 = h mod (X^128 - 1)` and `r2 = h mod (X^16 - C)` are the two interpolations. Since
/// `X^128 = C^8` modulo `X^16 - C`, `h = r1 + (X^128 - 1) t` with
/// `t = (r2 - (r1 mod (X^16 - C))) / (C^8 - 1)`.
pub fn crt_reduce(v: &[Fp; CRT71_LEN]) -> Ring71Coeff {
    let tb = tables();
    let ct = crt_tables();
    let mut r1 = [Fp::ZERO; CRT71_LO];
    r1.copy_from_slice(&v[..CRT71_LO]);
    ntt_pow2(&mut r1, &tb.inv_stages[..7]);
    for x in &mut r1 {
        *x *= ct.inv_lo;
    }
    let mut u = [Fp::ZERO; CRT71_HI];
    u.copy_from_slice(&v[CRT71_LO..]);
    ntt_pow2(&mut u, &tb.inv_stages[..4]);
    // `t_j = r2_j / (C^8 - 1) - sum_k C^k r1_{16k+j} / (C^8 - 1)`.
    let mut t = [Fp::ZERO; CRT71_HI];
    for j in 0..CRT71_HI {
        let mut s = Fp::ZERO;
        for k in 0..8 {
            s += ct.c_pow[k] * r1[CRT71_HI * k + j];
        }
        t[j] = u[j] * ct.g_inv_pow[j] - s * ct.inv_c8m1;
    }
    // `h = r1 + X^128 t - t`, folded modulo `X^71 - 1`.
    let mut h = [Fp::ZERO; IDX71];
    for (k, &x) in r1.iter().enumerate() {
        h[k % IDX71] += x;
    }
    for (j, &x) in t.iter().enumerate() {
        h[j] -= x;
        h[(CRT71_LO + j) % IDX71] += x;
    }
    reduce_cyclic(&h)
}

/// `h` modulo `X^71 - 1` (71 coefficients) reduced by `Phi_71`: `c_i = h_i - h_70`.
fn reduce_cyclic(h: &[Fp; IDX71]) -> Ring71Coeff {
    let top = h[DEG71];
    Ring71Coeff(core::array::from_fn(|i| h[i] - top))
}

fn trim(mut v: Vec<Fp>) -> Vec<Fp> {
    while v.last() == Some(&Fp::ZERO) {
        v.pop();
    }
    v
}

fn poly_mul(a: &[Fp], b: &[Fp]) -> Vec<Fp> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = vec![Fp::ZERO; a.len() + b.len() - 1];
    for (i, &x) in a.iter().enumerate() {
        for (j, &y) in b.iter().enumerate() {
            out[i + j] += x * y;
        }
    }
    trim(out)
}

fn poly_sub(a: &[Fp], b: &[Fp]) -> Vec<Fp> {
    let n = a.len().max(b.len());
    trim((0..n).map(|i| a.get(i).copied().unwrap_or(Fp::ZERO) - b.get(i).copied().unwrap_or(Fp::ZERO)).collect())
}

/// `a = q b + r` with `deg r < deg b`; `b` nonzero and trimmed.
fn poly_divmod(a: &[Fp], b: &[Fp]) -> (Vec<Fp>, Vec<Fp>) {
    let mut r = trim(a.to_vec());
    let lead_inv = b.last().expect("nonzero divisor").inverse();
    let mut q = vec![Fp::ZERO; r.len().saturating_sub(b.len()) + 1];
    while r.len() >= b.len() && !r.is_empty() {
        let shift = r.len() - b.len();
        let c = *r.last().unwrap() * lead_inv;
        q[shift] = c;
        for (i, &y) in b.iter().enumerate() {
            r[shift + i] -= c * y;
        }
        r = trim(r);
    }
    (trim(q), r)
}

impl Ring71Ntt {
    pub const ZERO: Self = Self([Fp::ZERO; NTT71_LEN]);

    pub fn add(&self, rhs: &Self) -> Self {
        Self(core::array::from_fn(|i| self.0[i] + rhs.0[i]))
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        Self(core::array::from_fn(|i| self.0[i] - rhs.0[i]))
    }

    pub fn scale_fp(&self, s: Fp) -> Self {
        Self(self.0.map(|x| x * s))
    }

    /// The product of two reduced elements, not yet reduced.
    pub fn mul(&self, rhs: &Self) -> Ring71Acc {
        Ring71Acc(core::array::from_fn(|i| self.0[i] * rhs.0[i]))
    }

    pub fn to_coeff(&self) -> Ring71Coeff {
        Ring71Acc(self.0).reduce()
    }
}

impl Ring71Acc {
    pub const ZERO: Self = Self([Fp::ZERO; NTT71_LEN]);

    pub fn add(&self, rhs: &Self) -> Self {
        Self(core::array::from_fn(|i| self.0[i] + rhs.0[i]))
    }

    pub fn add_assign(&mut self, rhs: &Self) {
        for (a, b) in self.0.iter_mut().zip(&rhs.0) {
            *a += *b;
        }
    }

    /// Inverse NTT, then reduction modulo `X^71 - 1` and by `Phi_71`. Exact for any sum of
    /// products of reduced elements: their degree is at most 138, below 256.
    pub fn reduce(&self) -> Ring71Coeff {
        let t = tables();
        let mut a = self.0;
        ntt256(&mut a, &t.inv_stages);
        let mut h = [Fp::ZERO; IDX71];
        for (k, v) in a.iter().enumerate() {
            h[k % IDX71] += *v * t.inv_n;
        }
        reduce_cyclic(&h)
    }
}

/// `sum_i a_i b_i` over reduced elements, reduced once.
pub fn dot71(a: &[Ring71Ntt], b: &[Ring71Ntt]) -> Ring71Coeff {
    assert_eq!(a.len(), b.len());
    let mut acc = [0u128; NTT71_LEN];
    let mut out = Ring71Acc::ZERO;
    for (k, (x, y)) in a.iter().zip(b).enumerate() {
        for s in 0..NTT71_LEN {
            acc[s] += x.0[s].value() as u128 * y.0[s].value() as u128;
        }
        // Each product is below `p^2 < 2^122`; folding every 32 keeps the sum below `2^127`.
        if k % 32 == 31 {
            out.add_assign(&Ring71Acc(acc.map(Fp::from_u128)));
            acc = [0u128; NTT71_LEN];
        }
    }
    out.add_assign(&Ring71Acc(acc.map(Fp::from_u128)));
    out.reduce()
}

/// A challenge with exactly `weight` nonzero coefficients, each in `{-2, -1, 1, 2}`, uniform over
/// the `C(70, weight) 4^weight` such elements. Positions are drawn without replacement (7 bits,
/// rejected above 69 or repeated), values from 2 bits each.
pub fn sample_challenge71(tr: &mut Transcript, domain: &[u8], label: &[u8], weight: usize) -> Ring71Coeff {
    assert!(weight <= DEG71);
    tr.absorb(domain, label);
    let mut coeffs = [0i64; DEG71];
    let mut placed = 0;
    while placed < weight {
        let pos = tr.challenge_index(7);
        if pos >= DEG71 || coeffs[pos] != 0 {
            continue;
        }
        let v = tr.challenge_index(2) as i64;
        coeffs[pos] = [1, -1, 2, -2][v as usize];
        placed += 1;
    }
    Ring71Coeff::from_signed(&coeffs)
}

/// Challenge weight of the Akita tier folds: `|C| = C(70, 32) 4^32 ~ 2^130.2`.
pub const TIER_WEIGHT71: usize = 32;
/// Challenge weight of the LaBRADOR fold: `|C| = C(70, 34) 4^34 ~ 2^134.6`.
pub const FOLD_WEIGHT71: usize = 34;

/// A uniform element (70 independent uniform coefficients), for batching linear constraints.
pub fn sample_uniform71(tr: &mut Transcript, label: &[u8]) -> Ring71Coeff {
    tr.absorb(b"ring71/uniform", label);
    Ring71Coeff(core::array::from_fn(|_| tr.challenge_fp()))
}

/// `log2 (C(70, w) 4^w)`: the size of the challenge set of weight `w`.
pub fn challenge_set_log2(weight: usize) -> f64 {
    let mut c = 1.0f64;
    for i in 0..weight {
        c *= (DEG71 - i) as f64 / (i + 1) as f64;
    }
    c.log2() + 2.0 * weight as f64
}

const _: () = assert!(P % IDX71 as u64 != 1);

#[cfg(test)]
mod tests {
    use dsig_field::rng::SplitMix64;

    use super::*;

    fn random(rng: &mut SplitMix64) -> Ring71Coeff {
        Ring71Coeff(core::array::from_fn(|_| rng.fp()))
    }

    fn short(rng: &mut SplitMix64, bound: i64) -> Ring71Coeff {
        Ring71Coeff::from_signed(&core::array::from_fn(|_| (rng.next_u64() % (2 * bound as u64 + 1)) as i64 - bound))
    }

    #[test]
    fn order_of_p61_mod_71_is_70() {
        let mut x = 1u64;
        let p = P % IDX71 as u64;
        for k in 1..=70u64 {
            x = x * p % IDX71 as u64;
            assert_eq!(x == 1, k == 70, "p61^{k} mod 71");
        }
    }

    #[test]
    fn ntt_product_matches_schoolbook_and_ring_laws_hold() {
        let mut rng = SplitMix64::new(71);
        for _ in 0..40 {
            let (a, b, c) = (random(&mut rng), random(&mut rng), random(&mut rng));
            assert_eq!(a.mul(&b), a.mul_schoolbook(&b));
            assert_eq!(a.mul(&b), b.mul(&a));
            assert_eq!(a.mul(&b).mul(&c), a.mul(&b.mul(&c)));
            assert_eq!(a.mul(&b.add(&c)), a.mul(&b).add(&a.mul(&c)));
            assert_eq!(a.mul(&Ring71Coeff::one()), a);
            assert_eq!(a.to_ntt().to_coeff(), a);
        }
        // `X^71 = 1` and `1 + X + ... + X^70 = 0` in the ring.
        let mut x = [Fp::ZERO; DEG71];
        x[1] = Fp::ONE;
        let x = Ring71Coeff(x);
        let mut pw = Ring71Coeff::one();
        let mut sum = Ring71Coeff::ZERO;
        for _ in 0..IDX71 {
            sum = sum.add(&pw);
            pw = pw.mul(&x);
        }
        assert_eq!(pw, Ring71Coeff::one());
        assert!(sum.is_zero());
    }

    fn crt_mul(a: &Ring71Coeff, b: &Ring71Coeff) -> Ring71Coeff {
        let (x, y) = (crt_forward(&a.0), crt_forward(&b.0));
        crt_reduce(&core::array::from_fn(|i| x[i] * y[i]))
    }

    #[test]
    fn crt_product_matches_schoolbook() {
        let mut rng = SplitMix64::new(171);
        for _ in 0..40 {
            let (a, b) = (random(&mut rng), random(&mut rng));
            assert_eq!(crt_mul(&a, &b), a.mul_schoolbook(&b));
            assert_eq!(crt_reduce(&crt_forward(&a.0)), a);
        }
        // The extreme degrees: `X^69 * X^69 = X^138` and the all-ones element squared.
        let mut x69 = [Fp::ZERO; DEG71];
        x69[69] = Fp::ONE;
        let x69 = Ring71Coeff(x69);
        assert_eq!(crt_mul(&x69, &x69), x69.mul_schoolbook(&x69));
        let ones = Ring71Coeff([Fp::ONE; DEG71]);
        assert_eq!(crt_mul(&ones, &ones), ones.mul_schoolbook(&ones));
        let neg = Ring71Coeff([-Fp::ONE; DEG71]);
        assert_eq!(crt_mul(&neg, &ones), neg.mul_schoolbook(&ones));
    }

    #[test]
    fn crt_sum_of_products_reduces_once() {
        let mut rng = SplitMix64::new(172);
        let mut acc = [Fp::ZERO; CRT71_LEN];
        let mut want = Ring71Coeff::ZERO;
        for _ in 0..100 {
            let (a, b) = (random(&mut rng), random(&mut rng));
            let (x, y) = (crt_forward(&a.0), crt_forward(&b.0));
            for i in 0..CRT71_LEN {
                acc[i] += x[i] * y[i];
            }
            want = want.add(&a.mul_schoolbook(&b));
        }
        assert_eq!(crt_reduce(&acc), want);
    }

    /// The coset slots carry the product's top: with them zeroed (only `X^128 - 1`, degree
    /// 128 < 139), the product `X^69 * X^69 = X^138` wraps to `X^10` and is reduced wrongly.
    #[test]
    fn tooth_crt_without_the_coset_slots_is_wrong() {
        let mut x69 = [Fp::ZERO; DEG71];
        x69[69] = Fp::ONE;
        let x = crt_forward(&x69);
        let mut prod: [Fp; CRT71_LEN] = core::array::from_fn(|i| x[i] * x[i]);
        let right = crt_reduce(&prod);
        assert_eq!(right, Ring71Coeff(x69).mul_schoolbook(&Ring71Coeff(x69)));
        for s in &mut prod[CRT71_LO..] {
            *s = Fp::ZERO;
        }
        assert_ne!(crt_reduce(&prod), right);
    }

    /// The certificate `lean/Dsig/Crypto/Ring71CrtData.lean` checked by `Dsig.Crypto.Ring71Crt`:
    /// the points `x_s = crt_forward(X)[s]` and the columns `col_s = crt_reduce(e_s)`.
    fn crt_certificate() -> (Vec<u64>, Vec<[u64; DEG71]>) {
        let mut x = [Fp::ZERO; DEG71];
        x[1] = Fp::ONE;
        let pts: Vec<Fp> = crt_forward(&x).to_vec();
        // The forward map is the evaluation at the points: on the basis `X^i`, slot `s` is `x_s^i`.
        for i in 0..DEG71 {
            let mut e = [Fp::ZERO; DEG71];
            e[i] = Fp::ONE;
            let v = crt_forward(&e);
            for s in 0..CRT71_LEN {
                assert_eq!(v[s], pts[s].pow(i as u64), "crt_forward(X^{i})[{s}]");
            }
        }
        let cols = (0..CRT71_LEN)
            .map(|s| {
                let mut e = [Fp::ZERO; CRT71_LEN];
                e[s] = Fp::ONE;
                crt_reduce(&e).0.map(|c| c.value())
            })
            .collect();
        (pts.iter().map(|p| p.value()).collect(), cols)
    }

    fn crt_certificate_lean() -> String {
        let (pts, cols) = crt_certificate();
        let join = |v: &[u64]| v.iter().map(u64::to_string).collect::<Vec<_>>().join(", ");
        let mut out = String::from(
            "/-!\n# `Dsig.Crypto.Ring71CrtData` — the 144-slot evaluation circuit of `ring71.rs`\n\n\
             Generated by `ring71::tests::crt_certificate_is_the_lean_data` \
             (`RING71_CRT_WRITE=1` rewrites it).\n\
             `crt71Pts[s] = crt_forward(X)[s]`; `crt71Cols[s] = crt_reduce(e_s)`, 70 coefficients.\n-/\n\n\
             namespace Dsig.BinField\n\n",
        );
        out += &format!("def crt71Pts : List Nat := [{}]\n\n", join(&pts));
        // One definition per column: a single 144 x 70 literal nests past the elaborator's
        // recursion depth.
        for (s, c) in cols.iter().enumerate() {
            out += &format!("def crt71Col{s} : List Nat := [{}]\n", join(c));
        }
        let names: Vec<String> = (0..cols.len()).map(|s| format!("crt71Col{s}")).collect();
        out += &format!("\ndef crt71Cols : List (List Nat) := [{}", names.join(", "));
        out += "]\n\nend Dsig.BinField\n";
        out
    }

    /// Pins `crt_forward` and `crt_reduce` to the data the Lean kernel checks. Both maps are
    /// `F_p`-linear (compositions of NTTs, scalings and sums), so their values on a basis
    /// determine them: `crt_forward` on `X^i` (in `crt_certificate`) and `crt_reduce` on `e_s`.
    #[test]
    fn crt_certificate_is_the_lean_data() {
        let want = crt_certificate_lean();
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lean/Dsig/Crypto/Ring71CrtData.lean");
        if std::env::var_os("RING71_CRT_WRITE").is_some() {
            std::fs::write(path, &want).unwrap();
        }
        let have = std::fs::read_to_string(path).expect("lean/Dsig/Crypto/Ring71CrtData.lean");
        assert!(have == want, "Ring71CrtData.lean differs from crt_forward / crt_reduce; RING71_CRT_WRITE=1 regenerates");
    }

    #[test]
    fn dot_matches_the_sum_of_products() {
        let mut rng = SplitMix64::new(72);
        let a: Vec<Ring71Coeff> = (0..100).map(|_| random(&mut rng)).collect();
        let b: Vec<Ring71Coeff> = (0..100).map(|_| random(&mut rng)).collect();
        let want = a.iter().zip(&b).fold(Ring71Coeff::ZERO, |acc, (x, y)| acc.add(&x.mul_schoolbook(y)));
        let an: Vec<Ring71Ntt> = a.iter().map(Ring71Coeff::to_ntt).collect();
        let bn: Vec<Ring71Ntt> = b.iter().map(Ring71Coeff::to_ntt).collect();
        assert_eq!(dot71(&an, &bn), want);
    }

    #[test]
    fn expansion_factor_two() {
        let mut rng = SplitMix64::new(73);
        let mut tr = Transcript::new(b"ring71-test");
        for i in 0..200u32 {
            let c = sample_challenge71(&mut tr, b"t", &i.to_le_bytes(), TIER_WEIGHT71);
            let u = short(&mut rng, 2047);
            let prod = c.mul(&u);
            assert!(prod.norm_inf() as u128 <= 2 * c.norm_l1() * u.norm_inf() as u128);
        }
    }

    #[test]
    fn every_nonzero_element_is_invertible() {
        let mut rng = SplitMix64::new(74);
        for _ in 0..20 {
            let a = random(&mut rng);
            assert_eq!(a.mul(&a.inverse().unwrap()), Ring71Coeff::one());
        }
        // Differences of distinct challenges are units, as in any field.
        let mut tr = Transcript::new(b"ring71-test");
        for i in 0..20u32 {
            let c1 = sample_challenge71(&mut tr, b"t", &i.to_le_bytes(), FOLD_WEIGHT71);
            let c2 = sample_challenge71(&mut tr, b"t", &(i + 100).to_le_bytes(), FOLD_WEIGHT71);
            let d = c1.sub(&c2);
            assert!(!d.is_zero());
            assert_eq!(d.mul(&d.inverse().unwrap()), Ring71Coeff::one());
        }
        assert!(Ring71Coeff::ZERO.inverse().is_none());
    }

    #[test]
    fn challenges_have_the_stated_shape_and_set_sizes() {
        let mut tr = Transcript::new(b"ring71-test");
        for (w, min_bits) in [(TIER_WEIGHT71, 130.0), (FOLD_WEIGHT71, 134.5)] {
            assert!(challenge_set_log2(w) >= min_bits, "{} < {min_bits}", challenge_set_log2(w));
            for i in 0..50u32 {
                let c = sample_challenge71(&mut tr, b"t", &i.to_le_bytes(), w);
                let cs = c.centered();
                assert_eq!(cs.iter().filter(|&&v| v != 0).count(), w);
                assert!(cs.iter().all(|&v| v.abs() <= 2));
            }
        }
    }

    #[test]
    fn wire_roundtrip_and_non_canonical_encodings() {
        let mut rng = SplitMix64::new(75);
        let a = random(&mut rng);
        let w = a.to_wire_bytes();
        assert_eq!(Ring71Coeff::from_wire_bytes(&w), Some(a));
        let mut pad = w;
        pad[RING71_WIRE_BYTES - 1] |= 0x80;
        assert!(Ring71Coeff::from_wire_bytes(&pad).is_none());
        let mut big = [0u8; RING71_WIRE_BYTES];
        big[..8].copy_from_slice(&((1u64 << 61) - 1).to_le_bytes());
        assert!(Ring71Coeff::from_wire_bytes(&big).is_none());
    }

    /// The shipped ring has fold challenges whose difference is a zero divisor; this ring does not.
    ///
    /// `D` has 18 coefficients `+-1` and vanishes at one NTT slot of `X^64 + 1` modulo `p61` (found by
    /// lattice reduction of `{d : d(r) = 0}` for a primitive 128th root `r`, a lattice of
    /// determinant `p61` in dimension 64, so it has vectors of length about 2). Splitting its
    /// support between two weight-16 `+-1` challenges `x` and `x'` with seven common coefficients
    /// gives two valid `LaBRADOR` fold challenges of the shipped ring (`sample_fold_challenge`'s
    /// set: 16 coefficients `+-1`, units) with `x - x' = D` a zero divisor. A two-transcript
    /// extractor that divides by `x - x'` fails for that pair, and an error supported on that slot
    /// is invisible to it. In `Z_p61[X] / Phi_71` every difference of distinct challenges is a unit
    /// (`every_nonzero_element_is_invertible`; `Dsig.Crypto.Phi71Field` for the field itself).
    #[test]
    fn tooth_the_shipped_ring_has_challenge_pairs_with_a_zero_divisor_difference() {
        use crate::ring64::{RING_DIM, Ring64Coeff};
        const D: [i64; RING_DIM] = [0, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, -1, 0, 1, 0, 0, 1, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0];
        let support: Vec<usize> = (0..RING_DIM).filter(|&k| D[k] != 0).collect();
        let free: Vec<usize> = (0..RING_DIM).filter(|&k| D[k] == 0).collect();
        assert_eq!(support.len(), 18);
        let (mut x, mut y) = ([0i64; RING_DIM], [0i64; RING_DIM]);
        for (n, &k) in support.iter().enumerate() {
            if n % 2 == 0 { x[k] = D[k] } else { y[k] = -D[k] }
        }
        for &k in &free[..7] {
            x[k] = 1;
            y[k] = 1;
        }
        let (xr, yr) = (Ring64Coeff::from_signed(x), Ring64Coeff::from_signed(y));
        for c in [&xr, &yr] {
            assert_eq!(c.norm_l1(), 16, "weight-16 +-1 challenge");
            assert_eq!(c.norm_inf(), 1);
            assert!(c.to_ntt().is_unit(), "in the unit-filtered challenge set");
        }
        let diff = xr.to_ntt().sub(&yr.to_ntt());
        assert_eq!(diff.to_coeff(), Ring64Coeff::from_signed(D));
        assert!(!diff.is_unit(), "x - x' is a zero divisor");
        assert!(diff.0.iter().any(|&s| s == Fp::ZERO));
        assert_ne!(xr, yr);

        // One such pair in Phi_71: two weight-16 elements differ by a unit, as every pair does in a field.
        let mut a = [0i64; DEG71];
        let mut b = [0i64; DEG71];
        for k in 0..16 {
            a[k] = 1;
            b[k + 9] = 1;
        }
        let d71 = Ring71Coeff::from_signed(&a).sub(&Ring71Coeff::from_signed(&b));
        assert_eq!(d71.mul(&d71.inverse().unwrap()), Ring71Coeff::one());
    }
}
