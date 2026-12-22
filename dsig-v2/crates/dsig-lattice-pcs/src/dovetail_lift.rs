// SPDX-License-Identifier: AGPL-3.0-or-later
//! Dovetail (Centelles, Dao, Thaler, Dec 2026) on one `OuterLab71` bit column: a binary-field
//! claim and integer word claims on the same committed bits, proved by one `FastBool` opening.
//!
//! The committed table `U ∈ {0,1}^N`, `N = 2^(h+1)`, has two halves:
//!
//! * **hash region** `[0, 2^h)`: bits a binary-field protocol (a data-parallel Keccak / BLAKE3 /
//!   XOR-AND GKR over `GF(2^128) = GF(2)[X]/(X^128 + X^7 + X^2 + X + 1)`) ends on, as one claim
//!   `Σ_x eq(r_H, x) U(x) = v_h`.
//! * **word region** `[2^h, 2^(h+1))`: `T` integers `a_t ∈ [0, M]`, each in
//!   `n = ⌊log₂ M⌋ + 1` bits with Dovetail's top weight `M + 1 - 2^(n-1)` on the last bit
//!   (Lemma 3.1), and one integer balance claim `Σ_t a_t = S`.
//!
//! **Binary-to-prime lift (Lemma 3.4).** The address splits into chunks `(w_1, w_2, w_3)`, so
//! `eq(r_H, x) = Π_j eq(r_j, x_j)`. The prover sends the unreduced
//! `C_H(X) = Σ_x U(x) Π_j ℓ_j(x_j; X) ∈ ℕ[X]` ([`lift_poly`], `382` coefficients, each below
//! `2^h · 128^2 < p`), `ℓ_j` the `{0,1}`-coefficient lift of `eq(r_j, x_j)`. The verifier checks
//! every coefficient is canonical (`< p`) and that `(C' mod 2) mod φ = v_h` ([`lift_parity`]), draws
//! `ξ ∈ Ext5`, and the claim becomes the linear claim `Σ_x U(x) Π_j ℓ_j(x_j; ξ) = C'(ξ)` over
//! `Ext5` on the committed bits.
//!
//! **Words.** With `U` binary every top-weight word lies in `[0, M]`, and `T·M < p` keeps
//! `Σ_t a_t` from wrapping, so the balance claim holds over `ℤ` once it holds over `Fp61`.
//!
//! **One opening.** Both linear claims are batched with a challenge `ρ` into one structured
//! [`LinearForm`] ([`DovetailForm`]); [`prove_open_linear`] runs it together with the `FastBool`
//! bit test, and the verifier evaluates the form at the sumcheck point in
//! `O(2^w_1 + 2^w_2 + 2^w_3 + 2^⌈log₂ n⌉ + h)`, never expanding `N` weights.
//!
//! Lean: `Dsig.Crypto.DovetailBitLift` (`topWeight_image`, `lift_fidelity`, `liftCH_bounds`,
//! `lift_sound_fp61`) states and proves both reductions for any modulus `φ` and chunking; the
//! constants `LIFT_DEG = 381` and the no-wrap bound match `dovetail_mldsa_noWrap_p61`.

use alloc::vec;
use alloc::vec::Vec;

use dsig_field::ext5::Ext5;
use dsig_field::fp::{Fp, P};
use dsig_field::par;
use dsig_field::poly::mle_eval;
use dsig_field::transcript::WordChannel;

use crate::commit::{OuterLab71Commitment, OuterLab71ProverState};
use crate::jl::ProveError;
use crate::params::{ColumnKind, OuterLab71Params};
use crate::prover::{LinearForm, OuterLab71Proof, prove_open_linear};
use crate::verifier::{OuterLab71VerifyError, verify_open_linear};

/// Degree of the binary field `GF(2^128)` over `GF(2)`.
pub const GF128_DEG: usize = 128;
/// Number of address chunks of the lift.
pub const LIFT_CHUNKS: usize = 3;
/// `deg C_H ≤ k (d - 1) = 381`.
pub const LIFT_DEG: usize = LIFT_CHUNKS * (GF128_DEG - 1);
/// Coefficients of `C_H` on the wire.
pub const LIFT_COEFFS: usize = LIFT_DEG + 1;

// ---------------------------------------------------------------------------------------------
// GF(2^128), polynomial basis

/// `GF(2)[X] / (X^128 + X^7 + X^2 + X + 1)`, bit `i` the coefficient of `X^i`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Gf128(pub u128);

/// `X^128 mod φ`.
const X128_MOD: u128 = 0x87;

#[inline]
fn clmul64(a: u64, b: u64) -> u128 {
    // 4-bit windows of `b`: sixteen precomputed multiples of `a`.
    let mut tab = [0u128; 16];
    let a = a as u128;
    for i in 1..16usize {
        tab[i] = if i & 1 == 1 { tab[i - 1] ^ a } else { tab[i >> 1] << 1 };
    }
    let mut r = 0u128;
    for w in (0..16).rev() {
        r = (r << 4) ^ tab[((b >> (4 * w)) & 15) as usize];
    }
    r
}

#[inline]
fn clmul128(a: u128, b: u128) -> (u128, u128) {
    let (a0, a1) = (a as u64, (a >> 64) as u64);
    let (b0, b1) = (b as u64, (b >> 64) as u64);
    let lo = clmul64(a0, b0);
    let hi = clmul64(a1, b1);
    let mid = clmul64(a0 ^ a1, b0 ^ b1) ^ lo ^ hi;
    (lo ^ (mid << 64), hi ^ (mid >> 64))
}

#[inline]
fn reduce256(lo: u128, hi: u128) -> u128 {
    // `hi X^128 = hi (X^7 + X^2 + X + 1)`; the bits pushed past `X^127` fold once more.
    let t = (hi >> 121) ^ (hi >> 126) ^ (hi >> 127);
    let lo = lo ^ hi ^ (hi << 1) ^ (hi << 2) ^ (hi << 7);
    lo ^ t ^ (t << 1) ^ (t << 2) ^ (t << 7)
}

impl Gf128 {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    #[inline]
    pub fn add(self, o: Self) -> Self {
        Self(self.0 ^ o.0)
    }

    #[inline]
    pub fn mul(self, o: Self) -> Self {
        let (lo, hi) = clmul128(self.0, o.0);
        Self(reduce256(lo, hi))
    }

    pub fn to_le_bytes(self) -> [u8; 16] {
        self.0.to_le_bytes()
    }
}

/// `eq(r, x)` over `GF(2^128)` for every `x ∈ {0,1}^k`, little-endian (`1 - r = 1 + r`).
pub fn eq_table_gf128(r: &[Gf128]) -> Vec<Gf128> {
    let mut t = vec![Gf128::ZERO; 1 << r.len()];
    t[0] = Gf128::ONE;
    for (i, &ri) in r.iter().enumerate() {
        let one_plus = Gf128::ONE.add(ri);
        let (lo, hi) = t[..2 << i].split_at_mut(1 << i);
        for (l, h) in lo.iter_mut().zip(hi.iter_mut()) {
            *h = l.mul(ri);
            *l = l.mul(one_plus);
        }
    }
    t
}

// ---------------------------------------------------------------------------------------------
// Layout and top-weight words

/// Shape of the committed table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DovetailLayout {
    /// Address bits `(w_1, w_2, w_3)` of the lift chunks, low to high; `h = w_1 + w_2 + w_3`.
    pub chunks: [usize; LIFT_CHUNKS],
    /// Upper end `M ≥ 1` of every word's range `[0, M]`.
    pub word_max: u64,
    /// Number of words `T`.
    pub num_words: usize,
}

impl DovetailLayout {
    /// `h`, the address bits of the hash region.
    pub fn hash_vars(&self) -> usize {
        self.chunks.iter().sum()
    }

    /// `log₂ N = h + 1`.
    pub fn num_vars(&self) -> usize {
        self.hash_vars() + 1
    }

    /// `n = ⌊log₂ M⌋ + 1` bits per word.
    pub fn word_bits(&self) -> usize {
        (64 - self.word_max.leading_zeros()) as usize
    }

    /// Each word occupies `2^word_log ≥ n` consecutive cells.
    pub fn word_log(&self) -> usize {
        self.word_bits().next_power_of_two().trailing_zeros() as usize
    }

    /// The top weight `M + 1 - 2^(n-1)`.
    pub fn top_weight(&self) -> u64 {
        self.word_max + 1 - (1u64 << (self.word_bits() - 1))
    }

    /// Weights of the `2^word_log` cells of a word: `(1, 2, …, 2^(n-2), M + 1 - 2^(n-1), 0, …)`.
    pub fn word_weights(&self) -> Vec<u64> {
        let n = self.word_bits();
        let mut w: Vec<u64> = (0..n - 1).map(|k| 1u64 << k).collect();
        w.push(self.top_weight());
        w.resize(1 << self.word_log(), 0);
        w
    }

    /// The shape fits the opening (`12 ≤ log₂ N ≤ 28`), the words fit their region, and neither
    /// `C_H` nor `Σ_t a_t` can reach `p` (`2^h · 128^2 < p`, `T · M < p`).
    pub fn is_valid(&self) -> bool {
        let h = self.hash_vars();
        let nv = self.num_vars();
        (12..=28).contains(&nv)
            && self.word_max >= 1
            && self.word_bits() < 63
            && (self.num_words << self.word_log()) <= (1usize << h)
            && ((1u128 << h) * (GF128_DEG as u128).pow(LIFT_CHUNKS as u32 - 1)) < P as u128
            && (self.num_words as u128) * (self.word_max as u128) < P as u128
    }

    /// Dovetail's encoder: low binary when `a < 2^(n-1)`, otherwise the top bit and the low bits
    /// of `a - (M + 1 - 2^(n-1))` (`topWeightEncode`).
    pub fn encode_word(&self, a: u64) -> u64 {
        assert!(a <= self.word_max);
        let n = self.word_bits();
        let half = 1u64 << (n - 1);
        if a < half { a } else { (a - self.top_weight()) | half }
    }

    /// `Σ_k wt_k b_k` (`topWeightEval`).
    pub fn decode_word(&self, bits: u64) -> u64 {
        self.word_weights().iter().enumerate().map(|(k, &w)| w * ((bits >> k) & 1)).sum()
    }

    /// First cell of word `t`.
    pub fn word_cell(&self, t: usize) -> usize {
        (1usize << self.hash_vars()) + (t << self.word_log())
    }
}

#[inline]
fn bit_at(bits: &[u64], x: usize) -> bool {
    (bits[x >> 6] >> (x & 63)) & 1 == 1
}

/// Write the top-weight encodings of `values` into the word region of `bits`.
pub fn place_words(layout: &DovetailLayout, bits: &mut [u64], values: &[u64]) {
    assert_eq!(values.len(), layout.num_words);
    for (t, &a) in values.iter().enumerate() {
        let enc = layout.encode_word(a);
        let base = layout.word_cell(t);
        for k in 0..(1usize << layout.word_log()) {
            let x = base + k;
            let b = (enc >> k) & 1;
            bits[x >> 6] = (bits[x >> 6] & !(1u64 << (x & 63))) | (b << (x & 63));
        }
    }
}

/// `Σ_t a_t` read off the committed word region.
pub fn word_balance(layout: &DovetailLayout, bits: &[u64]) -> u64 {
    (0..layout.num_words)
        .map(|t| {
            let base = layout.word_cell(t);
            let enc = (0..(1usize << layout.word_log()))
                .fold(0u64, |acc, k| acc | ((bit_at(bits, base + k) as u64) << k));
            layout.decode_word(enc)
        })
        .sum()
}

// ---------------------------------------------------------------------------------------------
// The binary claim and the lift

fn chunk_points<'a>(layout: &DovetailLayout, r_h: &'a [Gf128]) -> [&'a [Gf128]; LIFT_CHUNKS] {
    let [w1, w2, _] = layout.chunks;
    [&r_h[..w1], &r_h[w1..w1 + w2], &r_h[w1 + w2..]]
}

/// `Σ_{x < 2^h} eq(r_H, x) U(x)` over `GF(2^128)`: the claim a binary-field protocol on the hash
/// region hands over.
pub fn hash_claim(layout: &DovetailLayout, r_h: &[Gf128], bits: &[u64]) -> Gf128 {
    assert_eq!(r_h.len(), layout.hash_vars());
    let [p1, p2, p3] = chunk_points(layout, r_h);
    let (e1, e2, e3) = (eq_table_gf128(p1), eq_table_gf128(p2), eq_table_gf128(p3));
    let [w1, w2, _] = layout.chunks;
    let parts = par::map_range(e3.len(), 1, |x3| {
        let mut acc3 = Gf128::ZERO;
        for (x2, &f2) in e2.iter().enumerate() {
            let base = (x2 << w1) | (x3 << (w1 + w2));
            let mut acc1 = Gf128::ZERO;
            for (x1, &f1) in e1.iter().enumerate() {
                if bit_at(bits, base | x1) {
                    acc1 = acc1.add(f1);
                }
            }
            acc3 = acc3.add(acc1.mul(f2));
        }
        acc3.mul(e3[x3])
    });
    parts.into_iter().fold(Gf128::ZERO, Gf128::add)
}

#[inline]
fn add_bits<const L: usize>(acc: &mut [u64; L], mut v: u128, scale: &[u64], off: usize) {
    // `acc[i + j] += scale[j]` for every set bit `i` of `v`.
    while v != 0 {
        let i = v.trailing_zeros() as usize;
        v &= v - 1;
        for (a, &s) in acc[off + i..off + i + scale.len()].iter_mut().zip(scale) {
            *a += s;
        }
    }
}

/// The prover's `C_H(X) = Σ_x U(x) ℓ_1(x_1; X) ℓ_2(x_2; X) ℓ_3(x_3; X)` over `ℕ`, computed through
/// the tensor structure: `Σ_{x_3} ℓ_3 · Σ_{x_2} ℓ_2 · Σ_{x_1} ℓ_1 U`.
pub fn lift_poly(layout: &DovetailLayout, r_h: &[Gf128], bits: &[u64]) -> Vec<u64> {
    assert_eq!(r_h.len(), layout.hash_vars());
    let [p1, p2, p3] = chunk_points(layout, r_h);
    let (e1, e2, e3) = (eq_table_gf128(p1), eq_table_gf128(p2), eq_table_gf128(p3));
    let [w1, w2, _] = layout.chunks;
    let one = [1u64];
    let parts = par::map_range(e3.len(), 1, |x3| {
        let mut b = [0u64; 2 * GF128_DEG - 1];
        for (x2, &f2) in e2.iter().enumerate() {
            let base = (x2 << w1) | (x3 << (w1 + w2));
            let mut a = [0u64; GF128_DEG];
            let mut any = false;
            for (x1, &f1) in e1.iter().enumerate() {
                if bit_at(bits, base | x1) {
                    add_bits(&mut a, f1.0, &one, 0);
                    any = true;
                }
            }
            if any {
                add_bits(&mut b, f2.0, &a, 0);
            }
        }
        let mut c = [0u64; LIFT_COEFFS];
        add_bits(&mut c, e3[x3].0, &b, 0);
        c
    });
    let mut c = vec![0u64; LIFT_COEFFS];
    for part in parts {
        for (ci, pi) in c.iter_mut().zip(part.iter()) {
            *ci += pi;
        }
    }
    c
}

/// `(C mod 2) mod φ`: the parity check of the lift.
pub fn lift_parity(c: &[u64]) -> Gf128 {
    let mut limbs = [0u128; LIFT_COEFFS.div_ceil(GF128_DEG)];
    for (i, &ci) in c.iter().enumerate() {
        limbs[i / GF128_DEG] |= ((ci & 1) as u128) << (i % GF128_DEG);
    }
    let x128 = Gf128(X128_MOD);
    limbs.iter().rev().fold(Gf128::ZERO, |acc, &l| acc.mul(x128).add(Gf128(l)))
}

/// `C(ξ)` over `Ext5`.
pub fn lift_eval(c: &[u64], xi: Ext5) -> Ext5 {
    c.iter().rev().fold(Ext5::ZERO, |acc, &ci| acc * xi + Ext5::from(Fp::new(ci)))
}

/// Byte tables of `Σ_{bits t of byte b} ξ^(8q + t)`, for evaluating a `{0,1}`-coefficient
/// polynomial of degree `< 128` at `ξ` with sixteen additions.
struct LiftLut(Vec<[Ext5; 256]>);

impl LiftLut {
    fn new(xi: Ext5) -> Self {
        let mut pow = Ext5::ONE;
        let mut tabs = vec![[Ext5::ZERO; 256]; GF128_DEG / 8];
        for tab in tabs.iter_mut() {
            let mut p8 = [Ext5::ZERO; 8];
            for p in p8.iter_mut() {
                *p = pow;
                pow *= xi;
            }
            for b in 1..256usize {
                tab[b] = tab[b & (b - 1)] + p8[b.trailing_zeros() as usize];
            }
        }
        Self(tabs)
    }

    fn eval(&self, v: Gf128) -> Ext5 {
        v.to_le_bytes().iter().zip(&self.0).map(|(&b, tab)| tab[b as usize]).sum()
    }
}

/// `Σ_{t < T} eq(z, t)`, the multilinear extension of the prefix indicator `[t < T]`.
fn prefix_indicator_mle(num_words: usize, z: &[Ext5]) -> Ext5 {
    if num_words >= (1usize << z.len()) {
        return Ext5::ONE;
    }
    let mut acc = Ext5::ZERO;
    let mut prefix = Ext5::ONE;
    for i in (0..z.len()).rev() {
        if (num_words >> i) & 1 == 1 {
            acc += prefix * (Ext5::ONE - z[i]);
            prefix *= z[i];
        } else {
            prefix *= Ext5::ONE - z[i];
        }
    }
    acc
}

// ---------------------------------------------------------------------------------------------
// The batched linear form

/// `W(x) = [x < 2^h] Π_j ℓ_j(x_j; ξ) + ρ [x = 2^h + 2^(log n) t + k, t < T] wt_k`.
pub struct DovetailForm {
    layout: DovetailLayout,
    r_h: Vec<Gf128>,
    xi: Ext5,
    rho: Ext5,
    lifted: [Vec<Ext5>; LIFT_CHUNKS],
    word_w: Vec<Ext5>,
}

impl DovetailForm {
    pub fn new(layout: DovetailLayout, r_h: &[Gf128], xi: Ext5, rho: Ext5) -> Self {
        let lut = LiftLut::new(xi);
        let pts = chunk_points(&layout, r_h);
        let lifted = pts.map(|p| eq_table_gf128(p).into_iter().map(|e| lut.eval(e)).collect::<Vec<_>>());
        let word_w = layout.word_weights().into_iter().map(|w| Ext5::from(Fp::new(w))).collect();
        Self { layout, r_h: r_h.to_vec(), xi, rho, lifted, word_w }
    }
}

impl LinearForm for DovetailForm {
    fn num_weights(&self) -> usize {
        1 << self.layout.num_vars()
    }

    fn absorb<T: WordChannel>(&self, tr: &mut T) {
        let l = &self.layout;
        let mut desc = Vec::with_capacity(48 + 16 * self.r_h.len());
        for w in l.chunks {
            desc.extend_from_slice(&(w as u64).to_le_bytes());
        }
        desc.extend_from_slice(&l.word_max.to_le_bytes());
        desc.extend_from_slice(&(l.num_words as u64).to_le_bytes());
        for r in &self.r_h {
            desc.extend_from_slice(&r.to_le_bytes());
        }
        tr.absorb_bytes(b"dovetail/form", &desc);
        tr.absorb_field(b"dovetail/form-chals", &[self.xi, self.rho]);
    }

    fn weights(&self) -> Vec<Ext5> {
        let l = &self.layout;
        let h = l.hash_vars();
        let [w1, w2, _] = l.chunks;
        let mut w = vec![Ext5::ZERO; 1 << l.num_vars()];
        let (hash, words) = w.split_at_mut(1 << h);
        let [t1, t2, t3] = &self.lifted;
        par::for_each_aligned_chunk_mut(hash, 1 << w1, 64, |off, part| {
            for (b, row) in part.chunks_exact_mut(1 << w1).enumerate() {
                let hi = (off >> w1) + b;
                let s = t2[hi & ((1 << w2) - 1)] * t3[hi >> w2];
                for (o, &a) in row.iter_mut().zip(t1) {
                    *o = a * s;
                }
            }
        });
        let wl = l.word_log();
        for t in 0..l.num_words {
            for (k, &wk) in self.word_w.iter().enumerate() {
                words[(t << wl) + k] = self.rho * wk;
            }
        }
        w
    }

    fn weight_at(&self, z: &[Ext5]) -> Ext5 {
        let l = &self.layout;
        let h = l.hash_vars();
        let [w1, w2, _] = l.chunks;
        let wl = l.word_log();
        let [t1, t2, t3] = &self.lifted;
        let hash = mle_eval(t1, &z[..w1]) * mle_eval(t2, &z[w1..w1 + w2]) * mle_eval(t3, &z[w1 + w2..h]);
        let word = mle_eval(&self.word_w, &z[..wl]) * prefix_indicator_mle(l.num_words, &z[wl..h]);
        (Ext5::ONE - z[h]) * hash + z[h] * self.rho * word
    }
}

// ---------------------------------------------------------------------------------------------
// Protocol

/// Public statement: the binary claim `(r_H, v_h)` on the hash region and the balance `S`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DovetailStatement {
    pub layout: DovetailLayout,
    pub r_h: Vec<Gf128>,
    pub v_h: Gf128,
    pub balance: u64,
}

/// The lift polynomial `C'` and one `OuterLab71` opening of the batched form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DovetailProof {
    pub c_prime: Vec<u64>,
    pub opening: OuterLab71Proof,
}

/// Bytes of `C'` on the wire: `382` coefficients of 61 bits, little-endian bit stream.
pub const LIFT_WIRE_BYTES: usize = (LIFT_COEFFS * 61).div_ceil(8);

impl DovetailProof {
    /// `C'` as `382` canonical 61-bit integers, plus the opening.
    pub fn wire_bytes(&self) -> usize {
        LIFT_WIRE_BYTES + self.opening.wire_bytes()
    }

    /// `C'` packed 61 bits per coefficient, then [`OuterLab71Proof::to_bytes`].
    pub fn to_bytes(&self) -> Vec<u8> {
        assert_eq!(self.c_prime.len(), LIFT_COEFFS);
        let mut out = vec![0u8; LIFT_WIRE_BYTES];
        for (i, &c) in self.c_prime.iter().enumerate() {
            assert!(c < 1 << 61);
            for b in 0..61 {
                let bit = i * 61 + b;
                out[bit / 8] |= (((c >> b) & 1) as u8) << (bit % 8);
            }
        }
        out.extend_from_slice(&self.opening.to_bytes());
        out
    }

    pub fn from_bytes(params: &OuterLab71Params, bytes: &[u8]) -> Option<Self> {
        if bytes.len() < LIFT_WIRE_BYTES {
            return None;
        }
        let (lift, rest) = bytes.split_at(LIFT_WIRE_BYTES);
        // The three padding bits after the last coefficient are zero.
        if lift[LIFT_WIRE_BYTES - 1] >> ((LIFT_COEFFS * 61) % 8) != 0 {
            return None;
        }
        let c_prime = (0..LIFT_COEFFS)
            .map(|i| (0..61).fold(0u64, |acc, b| {
                let bit = i * 61 + b;
                acc | ((((lift[bit / 8] >> (bit % 8)) & 1) as u64) << b)
            }))
            .collect();
        let opening = OuterLab71Proof::from_bytes(params, ColumnKind::Bit, rest)?;
        Some(Self { c_prime, opening })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DovetailVerifyError {
    Layout,
    LiftLength,
    /// A coefficient of `C'` is not in `[0, p - 1]`.
    NonCanonical,
    /// `(C' mod 2) mod φ ≠ v_h`.
    Parity,
    Opening(OuterLab71VerifyError),
}

fn absorb_statement<T: WordChannel>(tr: &mut T, root: &OuterLab71Commitment, st: &DovetailStatement) {
    tr.absorb_bytes(b"dovetail/root", &root.to_wire_bytes());
    tr.absorb_bytes(b"dovetail/v_h", &st.v_h.to_le_bytes());
    tr.absorb_bytes(b"dovetail/balance", &st.balance.to_le_bytes());
}

fn draw_lift_chals<T: WordChannel>(tr: &mut T, c: &[u64]) -> (Ext5, Ext5) {
    let cf: Vec<Fp> = c.iter().map(|&v| Fp::new(v)).collect();
    tr.absorb_field(b"dovetail/lift", &cf);
    (tr.challenge::<Ext5>(), tr.challenge::<Ext5>())
}

/// Prove the statement for the committed `bits` (`state` from [`crate::commit::commit_bits_packed`]).
pub fn prove<T: WordChannel + Clone>(
    params: &OuterLab71Params,
    state: &OuterLab71ProverState,
    bits: &[u64],
    st: &DovetailStatement,
    tr: &mut T,
) -> Result<DovetailProof, ProveError> {
    if !st.layout.is_valid() || params.shape.num_vars != st.layout.num_vars() {
        return Err(ProveError::Shape);
    }
    absorb_statement(tr, &state.root, st);
    let c_prime = lift_poly(&st.layout, &st.r_h, bits);
    let (xi, rho) = draw_lift_chals(tr, &c_prime);
    let form = DovetailForm::new(st.layout, &st.r_h, xi, rho);
    let (v, opening) = prove_open_linear(params, state, &form, tr)?;
    debug_assert_eq!(v, lift_eval(&c_prime, xi) + rho * Ext5::from(Fp::new(st.balance)));
    Ok(DovetailProof { c_prime, opening })
}

/// Verify: canonical `C'`, the parity check, then one opening of the batched form at
/// `C'(ξ) + ρ S`.
pub fn verify<T: WordChannel>(
    params: &OuterLab71Params,
    root: &OuterLab71Commitment,
    st: &DovetailStatement,
    proof: &DovetailProof,
    tr: &mut T,
) -> Result<(), DovetailVerifyError> {
    let l = &st.layout;
    if !l.is_valid() || params.shape.num_vars != l.num_vars() || st.r_h.len() != l.hash_vars() {
        return Err(DovetailVerifyError::Layout);
    }
    if (st.balance as u128) >= P as u128 {
        return Err(DovetailVerifyError::Layout);
    }
    if proof.c_prime.len() != LIFT_COEFFS {
        return Err(DovetailVerifyError::LiftLength);
    }
    if proof.c_prime.iter().any(|&c| c >= P) {
        return Err(DovetailVerifyError::NonCanonical);
    }
    if lift_parity(&proof.c_prime) != st.v_h {
        return Err(DovetailVerifyError::Parity);
    }
    absorb_statement(tr, root, st);
    let (xi, rho) = draw_lift_chals(tr, &proof.c_prime);
    let form = DovetailForm::new(*l, &st.r_h, xi, rho);
    let v = lift_eval(&proof.c_prime, xi) + rho * Ext5::from(Fp::new(st.balance));
    verify_open_linear(params, root, &form, v, ColumnKind::Bit, None, &proof.opening, tr)
        .map_err(DovetailVerifyError::Opening)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::commit::commit_bits_packed;
    use dsig_field::rng::SplitMix64;
    use dsig_field::transcript::Transcript;

    fn gf_rand(rng: &mut SplitMix64) -> Gf128 {
        Gf128(((rng.next_u64() as u128) << 64) | rng.next_u64() as u128)
    }

    #[test]
    fn gf128_reduction_and_field_laws() {
        // `X^127 · X = X^128 = X^7 + X^2 + X + 1`.
        assert_eq!(Gf128(1 << 127).mul(Gf128(2)), Gf128(0x87));
        let mut rng = SplitMix64::new(1);
        for _ in 0..200 {
            let (a, b, c) = (gf_rand(&mut rng), gf_rand(&mut rng), gf_rand(&mut rng));
            assert_eq!(a.mul(b), b.mul(a));
            assert_eq!(a.mul(b).mul(c), a.mul(b.mul(c)));
            assert_eq!(a.mul(b.add(c)), a.mul(b).add(a.mul(c)));
        }
        // Schoolbook check of one product.
        let (a, b) = (gf_rand(&mut rng), gf_rand(&mut rng));
        let mut acc = Gf128::ZERO;
        let mut sh = a;
        for i in 0..128 {
            if (b.0 >> i) & 1 == 1 {
                acc = acc.add(sh);
            }
            sh = sh.mul(Gf128(2));
        }
        assert_eq!(acc, a.mul(b));
    }

    #[test]
    fn top_weight_words_cover_exactly_the_range() {
        for m in [1u64, 2, 5, 80, 95_231, 261_986] {
            let l = DovetailLayout { chunks: [6, 3, 3], word_max: m, num_words: 1 };
            let n = l.word_bits();
            assert!(1u64 << (n - 1) <= m && m < 1u64 << n);
            if n <= 18 {
                let mut hit = vec![false; m as usize + 1];
                for bits in 0..(1u64 << n) {
                    let v = l.decode_word(bits);
                    assert!(v <= m);
                    hit[v as usize] = true;
                }
                assert!(hit.iter().all(|&h| h));
            }
            for a in [0, m / 3, m / 2, m.saturating_sub(1), m] {
                assert_eq!(l.decode_word(l.encode_word(a)), a);
            }
        }
        let l80 = DovetailLayout { chunks: [6, 3, 3], word_max: 80, num_words: 1 };
        assert_eq!(l80.word_weights(), vec![1, 2, 4, 8, 16, 32, 17, 0]);
        // Standard binary would reach 127 on seven bits.
        assert_eq!(l80.decode_word(0x7f), 80);
    }

    /// `C_H` against its definition, term by term, on a small table.
    #[test]
    fn lift_poly_matches_definition_and_reduces_to_the_claim() {
        let layout = DovetailLayout { chunks: [3, 2, 2], word_max: 5, num_words: 2 };
        let h = layout.hash_vars();
        let mut rng = SplitMix64::new(7);
        let bits: Vec<u64> = (0..(2usize << h).div_ceil(64)).map(|_| rng.next_u64()).collect();
        let r_h: Vec<Gf128> = (0..h).map(|_| gf_rand(&mut rng)).collect();
        let c = lift_poly(&layout, &r_h, &bits);

        let [p1, p2, p3] = chunk_points(&layout, &r_h);
        let (e1, e2, e3) = (eq_table_gf128(p1), eq_table_gf128(p2), eq_table_gf128(p3));
        let mut direct = vec![0u64; LIFT_COEFFS];
        for x in 0..(1usize << h) {
            if !bit_at(&bits, x) {
                continue;
            }
            let (x1, x2, x3) = (x & 7, (x >> 3) & 3, x >> 5);
            for i in 0..128 {
                for j in 0..128 {
                    for k in 0..128 {
                        if (e1[x1].0 >> i) & (e2[x2].0 >> j) & (e3[x3].0 >> k) & 1 == 1 {
                            direct[i + j + k] += 1;
                        }
                    }
                }
            }
        }
        assert_eq!(c, direct);
        // Lemma 3.4 fidelity: `(C_H mod 2) mod φ` is the binary claim, which is also
        // `Σ_x eq(r_H, x) U(x)` with the unsplit point.
        let full = eq_table_gf128(&r_h);
        let v_h = (0..1usize << h).filter(|&x| bit_at(&bits, x)).fold(Gf128::ZERO, |a, x| a.add(full[x]));
        assert_eq!(hash_claim(&layout, &r_h, &bits), v_h);
        assert_eq!(lift_parity(&c), v_h);
        // No wrap: every coefficient below `2^h · 128^2`.
        assert!(c.iter().all(|&ci| (ci as u128) < (1u128 << h) * 128 * 128));
    }

    #[test]
    fn form_weight_at_is_the_mle_of_its_weights() {
        let mut rng = SplitMix64::new(9);
        for layout in [
            DovetailLayout { chunks: [6, 3, 3], word_max: 80, num_words: 300 },
            DovetailLayout { chunks: [3, 3, 7], word_max: 261_874, num_words: 256 },
            DovetailLayout { chunks: [1, 9, 4], word_max: 5, num_words: 1000 },
        ] {
            assert!(layout.is_valid());
            let r_h: Vec<Gf128> = (0..layout.hash_vars()).map(|_| gf_rand(&mut rng)).collect();
            let (xi, rho) = (rng.ext5(), rng.ext5());
            let form = DovetailForm::new(layout, &r_h, xi, rho);
            let w = form.weights();
            // Spot entries against the definition.
            let lut = LiftLut::new(xi);
            let full = eq_table_gf128(&r_h);
            let [w1, w2, _] = layout.chunks;
            let [p1, p2, p3] = chunk_points(&layout, &r_h);
            let (e1, e2, e3) = (eq_table_gf128(p1), eq_table_gf128(p2), eq_table_gf128(p3));
            for x in [0usize, 1, 77, (1 << layout.hash_vars()) - 1] {
                let (x1, x2, x3) = (x & ((1 << w1) - 1), (x >> w1) & ((1 << w2) - 1), x >> (w1 + w2));
                assert_eq!(e1[x1].mul(e2[x2]).mul(e3[x3]), full[x]);
                assert_eq!(w[x], lut.eval(e1[x1]) * lut.eval(e2[x2]) * lut.eval(e3[x3]));
            }
            for _ in 0..3 {
                let z: Vec<Ext5> = (0..layout.num_vars()).map(|_| rng.ext5()).collect();
                assert_eq!(form.weight_at(&z), mle_eval(&w, &z));
            }
        }
        for t in [0usize, 1, 299, 300, 511] {
            let z: Vec<Ext5> = (0..9).map(|i| Ext5::from(Fp::new(((t >> i) & 1) as u64))).collect();
            let want = if t < 300 { Ext5::ONE } else { Ext5::ZERO };
            assert_eq!(prefix_indicator_mle(300, &z), want);
        }
    }

    struct Fixture {
        params: OuterLab71Params,
        bits: Vec<u64>,
        st: DovetailStatement,
    }

    fn fixture(seed: u64, layout: DovetailLayout) -> Fixture {
        assert!(layout.is_valid());
        let nv = layout.num_vars();
        let params = OuterLab71Params::setup_norm1(nv, [0x5d; 32]).unwrap();
        let mut rng = SplitMix64::new(seed);
        let mut bits = vec![0u64; params.shape.num_rings()];
        for w in bits[..(1usize << layout.hash_vars()) / 64].iter_mut() {
            *w = rng.next_u64();
        }
        let values: Vec<u64> = (0..layout.num_words).map(|_| rng.next_u64() % (layout.word_max + 1)).collect();
        place_words(&layout, &mut bits, &values);
        let r_h: Vec<Gf128> = (0..layout.hash_vars()).map(|_| gf_rand(&mut rng)).collect();
        let v_h = hash_claim(&layout, &r_h, &bits);
        let balance = values.iter().sum();
        assert_eq!(word_balance(&layout, &bits), balance);
        Fixture { params, bits, st: DovetailStatement { layout, r_h, v_h, balance } }
    }

    fn run_verify(f: &Fixture, root: &OuterLab71Commitment, st: &DovetailStatement, proof: &DovetailProof) -> Result<(), DovetailVerifyError> {
        verify(&f.params, root, st, proof, &mut Transcript::new(b"dovetail-test"))
    }

    #[test]
    fn dovetail_one_opening_completeness_and_refusals() {
        let layout = DovetailLayout { chunks: [7, 3, 3], word_max: 80, num_words: 200 };
        let f = fixture(11, layout);
        let state = commit_bits_packed(&f.params, &f.bits, [0x77; 32]);
        let proof = prove(&f.params, &state, &f.bits, &f.st, &mut Transcript::new(b"dovetail-test")).unwrap();
        assert_eq!(proof.c_prime.len(), LIFT_COEFFS);
        assert!(proof.opening.fastbool_proj.is_some());
        run_verify(&f, &state.root, &f.st, &proof).unwrap();
        let bytes = proof.to_bytes();
        assert_eq!(bytes.len(), proof.wire_bytes());
        assert_eq!(DovetailProof::from_bytes(&f.params, &bytes).as_ref(), Some(&proof));

        // A false binary claim with the honest `C_H`: parity check.
        let mut st_bad = f.st.clone();
        st_bad.v_h = st_bad.v_h.add(Gf128(1 << 40));
        assert_eq!(run_verify(&f, &state.root, &st_bad, &proof), Err(DovetailVerifyError::Parity));

        // A false binary claim with a `C'` adjusted to pass parity: the opening refuses.
        let mut forged = proof.clone();
        forged.c_prime[40] ^= 1;
        assert_eq!(lift_parity(&forged.c_prime), st_bad.v_h);
        assert!(matches!(run_verify(&f, &state.root, &st_bad, &forged), Err(DovetailVerifyError::Opening(_))));

        // `C'` altered by 2 (parity unchanged, the claim still true): the opening refuses.
        let mut plus2 = proof.clone();
        plus2.c_prime[190] += 2;
        assert!(matches!(run_verify(&f, &state.root, &f.st, &plus2), Err(DovetailVerifyError::Opening(_))));

        // `C'` with `p` added to a coefficient: agrees with `C_H` at every point of `Fp61` and
        // flips parity, so the canonicality check must refuse it first.
        let mut plus_p = proof.clone();
        plus_p.c_prime[3] += P;
        assert_eq!(run_verify(&f, &state.root, &f.st, &plus_p), Err(DovetailVerifyError::NonCanonical));

        // A wrong balance (one more than the committed words sum to).
        let mut st_bal = f.st.clone();
        st_bal.balance += 1;
        assert!(matches!(run_verify(&f, &state.root, &st_bal, &proof), Err(DovetailVerifyError::Opening(_))));

        // Short `C'`.
        let mut short = proof.clone();
        short.c_prime.pop();
        assert_eq!(run_verify(&f, &state.root, &f.st, &short), Err(DovetailVerifyError::LiftLength));
    }

    /// A word cell holding `2` (the word then decodes past what its bits allow); the `FastBool`
    /// bit test in the same opening refuses it.
    #[test]
    fn non_bit_word_cell_is_refused_by_the_bit_test() {
        use crate::commit::commit_raw_limbs;
        use crate::ring71::Ring71Coeff;
        let layout = DovetailLayout { chunks: [7, 3, 3], word_max: 80, num_words: 4 };
        let f = fixture(12, layout);
        let shape = f.params.shape;
        let n = shape.num_scalars();
        let mut evals = vec![Fp::ZERO; n];
        for (x, e) in evals.iter_mut().enumerate() {
            if bit_at(&f.bits, x) {
                *e = Fp::ONE;
            }
        }
        // Word 0's top bit holds 2. The prover claims the balance the committed integers really
        // sum to, so the linear claims all hold; only the bit test stands in the way.
        let cell = layout.word_cell(0) + layout.word_bits() - 1;
        evals[cell] = Fp::new(2);
        let ww = layout.word_weights();
        let balance: u64 = (0..layout.num_words)
            .map(|t| ww.iter().enumerate().map(|(k, &w)| w * evals[layout.word_cell(t) + k].value()).sum::<u64>())
            .sum();
        let mut limbs: Vec<Vec<Ring71Coeff>> = (0..shape.m_rows).map(|_| vec![Ring71Coeff::ZERO; shape.n_col]).collect();
        for (x, &e) in evals.iter().enumerate() {
            let ring = x / 64;
            limbs[ring / shape.n_col][ring % shape.n_col].0[x % 64] = e;
        }
        let state = commit_raw_limbs(&f.params, ColumnKind::Bit, evals, limbs, [0x78; 32]);
        let mut st = f.st.clone();
        st.balance = balance;
        let proof = prove(&f.params, &state, &f.bits, &st, &mut Transcript::new(b"dovetail-test")).unwrap();
        assert_eq!(
            run_verify(&f, &state.root, &st, &proof),
            Err(DovetailVerifyError::Opening(OuterLab71VerifyError::SumcheckFinalMismatch))
        );
    }
}
