// SPDX-License-Identifier: AGPL-3.0-or-later
//! Dovetail (Centelles, Dao, Thaler, Dec 2026) on one `OuterLab71` bit column: a binary-field
//! claim and integer word claims on the same committed bits, proved by one `FastBool` opening.
//!
//! The committed table `U ∈ {0,1}^N`, `N = 2^(h+1)`, has two halves:
//!
//! * **hash region** `[0, 2^h)`: bits a binary-field protocol (the batched Keccak GKR of
//!   `dsig-keccak-gkr` through `crate::keccak_dovetail`, or any XOR-AND GKR) ends on, as one
//!   claim `Σ_x eq(r_H, x) U(x) = v_h` over a [`HashField`].
//! * **word region** `[2^h, 2^(h+1))`: `T` integers `a_t ∈ [0, M]`, each in
//!   `n = ⌊log₂ M⌋ + 1` bits with Dovetail's top weight `M + 1 - 2^(n-1)` on the last bit
//!   (Lemma 3.1), and one integer balance claim `Σ_t a_t = S`.
//!
//! **Binary-to-prime lift (Lemma 3.4).** The address splits into chunks `(w_1, w_2, w_3)`, so
//! `eq(r_H, x) = Π_j eq(r_j, x_j)`. The prover sends the unreduced
//! `C_H(X) = Σ_x U(x) Π_j ℓ_j(x_j; X) ∈ ℕ[X]` ([`lift_poly`], `3(d - 1) + 1` coefficients, each
//! below `2^h · d^2 < p`), `ℓ_j` the `{0,1}`-coefficient lift of `eq(r_j, x_j)`. The verifier checks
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
//! `O(2^w_1 + 2^w_2 + 2^w_3 + 2^⌈log₂ n⌉ + h)`, never expanding `N` weights. Neither does the
//! prover: the form is three rank-one terms split above chunks 1 and 2
//! ([`LinearForm::factored_weights`]), so the bit sumcheck runs on the packed words and tables of
//! `2^(w_1 + w_2)` entries, and the opening's bytes are those of the dense table.
//!
//! **The field of the claim** is any [`HashField`]: `GF(2)[X]/(φ)` of degree `d = 64 · WORDS`, read
//! through coefficient vectors in the polynomial basis. [`Gf128`] is `d = 128` (`C_H` of degree
//! `381`); the 320-bit tower of `dsig-binfield`, through its polynomial-basis isomorphism
//! (`crate::keccak_dovetail`, feature `keccak`), is `d = 320` (degree `957`, each coefficient below `2^h · 320^2`).
//!
//! Lean: `Dsig.Crypto.DovetailBitLift` (`topWeight_image`, `lift_fidelity`, `liftCH_bounds`,
//! `lift_sound_fp61`) states and proves both reductions for any modulus `φ` and chunking; the
//! degree `381` and the no-wrap bound at `d = 128` match `dovetail_mldsa_noWrap_p61`.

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

/// Number of address chunks of the lift.
pub const LIFT_CHUNKS: usize = 3;

// ---------------------------------------------------------------------------------------------
// The binary field of the claim

/// A binary field `GF(2)[X] / (φ)` of degree `d = 64 · WORDS` in which a binary protocol hands over
/// its claim. The lift reads each element through its coefficient vector in the polynomial basis
/// ([`HashField::poly_words`]); the field may compute in another basis (the 320-bit tower of
/// `dsig-binfield`) as long as `poly_words` is a ring isomorphism onto `GF(2)[X]/(φ)`.
pub trait HashField: Copy + PartialEq + core::fmt::Debug + Send + Sync {
    /// 64-bit words of a coefficient vector; the degree is `64 · WORDS`.
    const WORDS: usize;
    const ZERO: Self;
    const ONE: Self;
    fn add(self, o: Self) -> Self;
    fn mul(self, o: Self) -> Self;
    /// `φ - X^d`, `WORDS` words, bit `i` the coefficient of `X^i`.
    fn phi_low() -> &'static [u64];
    /// The coefficient vector of `self` in `GF(2)[X]/(φ)` into `out` (`WORDS` words).
    fn poly_words(self, out: &mut [u64]);
    /// The bytes a transcript binds.
    fn encode(self, out: &mut Vec<u8>);

    /// `eq(r, x)` for every `x ∈ {0,1}^k`, little-endian (`1 - r = 1 + r`).
    fn eq_table(r: &[Self]) -> Vec<Self> {
        let mut t = vec![Self::ZERO; 1 << r.len()];
        t[0] = Self::ONE;
        for (i, &ri) in r.iter().enumerate() {
            let one_plus = Self::ONE.add(ri);
            let (lo, hi) = t[..2 << i].split_at_mut(1 << i);
            for (l, h) in lo.iter_mut().zip(hi.iter_mut()) {
                *h = l.mul(ri);
                *l = l.mul(one_plus);
            }
        }
        t
    }
}

/// `d`, the degree of `F` over `GF(2)`.
pub const fn field_degree<F: HashField>() -> usize {
    64 * F::WORDS
}

/// `deg C_H ≤ k (d - 1)`: `381` over `GF(2^128)`, `957` over the 320-bit tower.
pub const fn lift_deg<F: HashField>() -> usize {
    LIFT_CHUNKS * (field_degree::<F>() - 1)
}

/// Coefficients of `C_H` on the wire.
pub const fn lift_coeffs<F: HashField>() -> usize {
    lift_deg::<F>() + 1
}

/// Bytes of `C'` on the wire: 61 bits a coefficient, little-endian bit stream.
pub const fn lift_wire_bytes<F: HashField>() -> usize {
    (lift_coeffs::<F>() * 61).div_ceil(8)
}

/// `C'` as its wire bytes.
pub fn pack_lift(c_prime: &[u64]) -> Vec<u8> {
    let mut out = vec![0u8; (c_prime.len() * 61).div_ceil(8)];
    for (i, &c) in c_prime.iter().enumerate() {
        assert!(c < 1 << 61);
        for b in 0..61 {
            let bit = i * 61 + b;
            out[bit / 8] |= (((c >> b) & 1) as u8) << (bit % 8);
        }
    }
    out
}

/// The `C'` of [`pack_lift`]: `None` unless `bytes` has the length of a lift over `F` and the
/// padding bits after the last coefficient are zero. [`check_lift`] refuses coefficients `>= P`.
pub fn unpack_lift<F: HashField>(bytes: &[u8]) -> Option<Vec<u64>> {
    let bits = lift_coeffs::<F>() * 61;
    if bytes.len() != bits.div_ceil(8) || (!bits.is_multiple_of(8) && bytes[bits / 8] >> (bits % 8) != 0) {
        return None;
    }
    let bit = |x: usize| ((bytes[x / 8] >> (x % 8)) & 1) as u64;
    Some((0..lift_coeffs::<F>()).map(|i| (0..61).fold(0u64, |acc, b| acc | bit(i * 61 + b) << b)).collect())
}

// ---------------------------------------------------------------------------------------------
// GF(2^128), polynomial basis

/// `GF(2)[X] / (X^128 + X^7 + X^2 + X + 1)`, bit `i` the coefficient of `X^i`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Gf128(pub u128);

/// `X^128 mod φ`.
const X128_MOD: u128 = 0x87;
const GF128_PHI_LOW: [u64; 2] = [X128_MOD as u64, 0];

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

impl HashField for Gf128 {
    const WORDS: usize = 2;
    const ZERO: Self = Self(0);
    const ONE: Self = Self(1);

    #[inline]
    fn add(self, o: Self) -> Self {
        Gf128::add(self, o)
    }

    #[inline]
    fn mul(self, o: Self) -> Self {
        Gf128::mul(self, o)
    }

    fn phi_low() -> &'static [u64] {
        &GF128_PHI_LOW
    }

    #[inline]
    fn poly_words(self, out: &mut [u64]) {
        out[0] = self.0 as u64;
        out[1] = (self.0 >> 64) as u64;
    }

    fn encode(self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.to_le_bytes());
    }
}

/// `eq(r, x)` over `GF(2^128)` for every `x ∈ {0,1}^k`, little-endian (`1 - r = 1 + r`).
pub fn eq_table_gf128(r: &[Gf128]) -> Vec<Gf128> {
    <Gf128 as HashField>::eq_table(r)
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

    /// The shape fits the opening (`12 ≤ log₂ N ≤ 28`), the words fit their region, and for a
    /// claim over `F` (degree `d`) neither `C_H` nor `Σ_t a_t` can reach `p` (`2^h · d^2 < p`,
    /// `T · M < p`).
    pub fn is_valid<F: HashField>(&self) -> bool {
        let h = self.hash_vars();
        let nv = self.num_vars();
        (12..=28).contains(&nv)
            && self.chunks.iter().all(|&w| w >= 1)
            && self.word_max >= 1
            && self.word_bits() < 63
            && (self.num_words << self.word_log()) <= (1usize << h)
            && ((1u128 << h) * (field_degree::<F>() as u128).pow(LIFT_CHUNKS as u32 - 1)) < P as u128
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

fn chunk_points<'a, F: HashField>(layout: &DovetailLayout, r_h: &'a [F]) -> [&'a [F]; LIFT_CHUNKS] {
    split_chunks(layout.chunks, r_h)
}

fn split_chunks<F: HashField>(chunks: [usize; LIFT_CHUNKS], r_h: &[F]) -> [&[F]; LIFT_CHUNKS] {
    let [w1, w2, _] = chunks;
    [&r_h[..w1], &r_h[w1..w1 + w2], &r_h[w1 + w2..]]
}

/// `Σ_{x < 2^h} eq(r_H, x) U(x)` over `F`: the claim a binary-field protocol on the hash region
/// hands over.
pub fn hash_claim<F: HashField>(layout: &DovetailLayout, r_h: &[F], bits: &[u64]) -> F {
    assert_eq!(r_h.len(), layout.hash_vars());
    let [p1, p2, p3] = chunk_points(layout, r_h);
    let (e1, e2, e3) = (F::eq_table(p1), F::eq_table(p2), F::eq_table(p3));
    let [w1, w2, _] = layout.chunks;
    let parts = par::map_range(e3.len(), 1, |x3| {
        let mut acc3 = F::ZERO;
        for (x2, &f2) in e2.iter().enumerate() {
            let base = (x2 << w1) | (x3 << (w1 + w2));
            let mut acc1 = F::ZERO;
            for (x1, &f1) in e1.iter().enumerate() {
                if bit_at(bits, base | x1) {
                    acc1 = acc1.add(f1);
                }
            }
            acc3 = acc3.add(acc1.mul(f2));
        }
        acc3.mul(e3[x3])
    });
    parts.into_iter().fold(F::ZERO, F::add)
}

/// The coefficient vectors of `eq(r, x)`, `x ∈ {0,1}^k`, `WORDS` words each, flat.
fn eq_poly_words<F: HashField>(r: &[F]) -> Vec<u64> {
    let t = F::eq_table(r);
    let mut out = vec![0u64; t.len() * F::WORDS];
    for (e, o) in t.iter().zip(out.chunks_exact_mut(F::WORDS)) {
        e.poly_words(o);
    }
    out
}

#[inline]
fn add_bits(acc: &mut [u64], v: &[u64], scale: &[u64]) {
    // `acc[i + j] += scale[j]` for every set bit `i` of the coefficient vector `v`.
    for (w, &word) in v.iter().enumerate() {
        let mut word = word;
        while word != 0 {
            let i = 64 * w + word.trailing_zeros() as usize;
            word &= word - 1;
            for (a, &s) in acc[i..i + scale.len()].iter_mut().zip(scale) {
                *a += s;
            }
        }
    }
}

/// The prover's `C_H(X) = Σ_x U(x) ℓ_1(x_1; X) ℓ_2(x_2; X) ℓ_3(x_3; X)` over `ℕ`, computed through
/// the tensor structure: `Σ_{x_3} ℓ_3 · Σ_{x_2} ℓ_2 · Σ_{x_1} ℓ_1 U`.
pub fn lift_poly<F: HashField>(layout: &DovetailLayout, r_h: &[F], bits: &[u64]) -> Vec<u64> {
    lift_poly_chunks(layout.chunks, r_h, bits)
}

/// [`lift_poly`] over the cells `[0, 2^(w_1 + w_2 + w_3))` of `bits`, chunks `(w_1, w_2, w_3)`.
pub fn lift_poly_chunks<F: HashField>(chunks: [usize; LIFT_CHUNKS], r_h: &[F], bits: &[u64]) -> Vec<u64> {
    assert_eq!(r_h.len(), chunks.iter().sum::<usize>());
    let (d, wd) = (field_degree::<F>(), F::WORDS);
    let [p1, p2, p3] = split_chunks(chunks, r_h);
    let (e1, e2, e3) = (eq_poly_words(p1), eq_poly_words(p2), eq_poly_words(p3));
    let [w1, w2, w3] = chunks;
    let one = [1u64];
    let parts = par::map_range(1 << w3, 1, |x3| {
        let mut b = vec![0u64; 2 * d - 1];
        let mut a = vec![0u64; d];
        for x2 in 0..1usize << w2 {
            let base = (x2 << w1) | (x3 << (w1 + w2));
            a.iter_mut().for_each(|v| *v = 0);
            let mut any = false;
            for x1 in 0..1usize << w1 {
                if bit_at(bits, base | x1) {
                    add_bits(&mut a, &e1[x1 * wd..(x1 + 1) * wd], &one);
                    any = true;
                }
            }
            if any {
                add_bits(&mut b, &e2[x2 * wd..(x2 + 1) * wd], &a);
            }
        }
        let mut c = vec![0u64; lift_coeffs::<F>()];
        add_bits(&mut c, &e3[x3 * wd..(x3 + 1) * wd], &b);
        c
    });
    let mut c = vec![0u64; lift_coeffs::<F>()];
    for part in parts {
        for (ci, pi) in c.iter_mut().zip(part.iter()) {
            *ci += pi;
        }
    }
    c
}

/// `(C mod 2) mod φ`, as the coefficient vector of an element of `F` (`WORDS` words): the parity
/// check of the lift.
pub fn lift_parity<F: HashField>(c: &[u64]) -> Vec<u64> {
    let d = field_degree::<F>();
    let len = c.len().max(d);
    let mut bits = vec![0u64; len.div_ceil(64) + F::WORDS];
    for (i, &ci) in c.iter().enumerate() {
        bits[i / 64] |= (ci & 1) << (i % 64);
    }
    // Clear every bit `k ≥ d` from the top: `X^k = X^(k-d) (φ - X^d)`.
    let low = F::phi_low();
    for k in (d..len).rev() {
        if (bits[k / 64] >> (k % 64)) & 1 == 1 {
            bits[k / 64] ^= 1 << (k % 64);
            let sh = k - d;
            for (j, &lw) in low.iter().enumerate() {
                if lw == 0 {
                    continue;
                }
                let (q, r) = (j + sh / 64, sh % 64);
                bits[q] ^= lw << r;
                if r != 0 {
                    bits[q + 1] ^= lw >> (64 - r);
                }
            }
        }
    }
    bits.truncate(F::WORDS);
    bits
}

/// `C(ξ)` over `Ext5`.
pub fn lift_eval(c: &[u64], xi: Ext5) -> Ext5 {
    c.iter().rev().fold(Ext5::ZERO, |acc, &ci| acc * xi + Ext5::from(Fp::new(ci)))
}

/// Byte tables of `Σ_{bits t of byte b} ξ^(8q + t)`, for evaluating a `{0,1}`-coefficient
/// polynomial of degree `< d` at `ξ` with `d / 8` additions.
struct LiftLut(Vec<[Ext5; 256]>);

impl LiftLut {
    fn new(xi: Ext5, degree: usize) -> Self {
        let mut pow = Ext5::ONE;
        let mut tabs = vec![[Ext5::ZERO; 256]; degree / 8];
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

    fn eval_words(&self, v: &[u64]) -> Ext5 {
        let mut acc = Ext5::ZERO;
        for (w, &word) in v.iter().enumerate() {
            for (q, byte) in word.to_le_bytes().into_iter().enumerate() {
                acc += self.0[8 * w + q][byte as usize];
            }
        }
        acc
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

/// The lifted binary claim as weights on the cells `[0, 2^h)`, `h = w_1 + w_2 + w_3`:
/// `x ↦ Π_j ℓ_j(x_j; ξ)`. A building block of [`DovetailForm`] and of any form that puts more
/// linear claims on the same table.
pub struct HashLift {
    chunks: [usize; LIFT_CHUNKS],
    lifted: [Vec<Ext5>; LIFT_CHUNKS],
    /// The bytes of `r_H` the transcript binds.
    r_h_bytes: Vec<u8>,
}

impl HashLift {
    pub fn new<F: HashField>(chunks: [usize; LIFT_CHUNKS], r_h: &[F], xi: Ext5) -> Self {
        assert_eq!(r_h.len(), chunks.iter().sum::<usize>());
        let lut = LiftLut::new(xi, field_degree::<F>());
        let lifted = split_chunks(chunks, r_h).map(|p| {
            eq_poly_words(p).chunks_exact(F::WORDS).map(|e| lut.eval_words(e)).collect::<Vec<_>>()
        });
        let mut r_h_bytes = Vec::with_capacity(8 * F::WORDS * r_h.len());
        for r in r_h {
            r.encode(&mut r_h_bytes);
        }
        Self { chunks, lifted, r_h_bytes }
    }

    /// `h`.
    pub fn vars(&self) -> usize {
        self.chunks.iter().sum()
    }

    /// The bound description: chunk widths, then `r_H`.
    pub fn descriptor(&self) -> Vec<u8> {
        let mut desc = Vec::with_capacity(24 + self.r_h_bytes.len());
        for w in self.chunks {
            desc.extend_from_slice(&(w as u64).to_le_bytes());
        }
        desc.extend_from_slice(&self.r_h_bytes);
        desc
    }

    /// Write the weights of the cells `[0, 2^h)` into `out` (`2^h` entries).
    pub fn fill(&self, out: &mut [Ext5]) {
        let [w1, w2, _] = self.chunks;
        assert_eq!(out.len(), 1 << self.vars());
        let [t1, t2, t3] = &self.lifted;
        par::for_each_aligned_chunk_mut(out, 1 << w1, 64, |off, part| {
            for (b, row) in part.chunks_exact_mut(1 << w1).enumerate() {
                let hi = (off >> w1) + b;
                let s = t2[hi & ((1 << w2) - 1)] * t3[hi >> w2];
                for (o, &a) in row.iter_mut().zip(t1) {
                    *o = a * s;
                }
            }
        });
    }

    /// The weights as `lo ⊗ top`: `lo[x_1 + 2^w_1 x_2] = ℓ_1(x_1) ℓ_2(x_2)` over chunks 1 and 2,
    /// and `top = ℓ_3` over chunk 3.
    pub fn split_top(&self) -> (Vec<Ext5>, &[Ext5]) {
        let [w1, w2, _] = self.chunks;
        let [t1, t2, t3] = &self.lifted;
        ((0..1usize << (w1 + w2)).map(|z| t1[z & ((1 << w1) - 1)] * t2[z >> w1]).collect(), t3)
    }

    /// The multilinear extension of the weights at `z` (`h` coordinates), in
    /// `O(2^w_1 + 2^w_2 + 2^w_3)`.
    pub fn weight_at(&self, z: &[Ext5]) -> Ext5 {
        let [w1, w2, _] = self.chunks;
        let [t1, t2, t3] = &self.lifted;
        mle_eval(t1, &z[..w1]) * mle_eval(t2, &z[w1..w1 + w2]) * mle_eval(t3, &z[w1 + w2..self.vars()])
    }
}

/// The verifier's checks on `C'` before any challenge: its length, every coefficient canonical
/// (`< p`), and `(C' mod 2) mod φ = v_h`.
pub fn check_lift<F: HashField>(c_prime: &[u64], v_h: F) -> Result<(), DovetailVerifyError> {
    if c_prime.len() != lift_coeffs::<F>() {
        return Err(DovetailVerifyError::LiftLength);
    }
    if c_prime.iter().any(|&c| c >= P) {
        return Err(DovetailVerifyError::NonCanonical);
    }
    let mut v = vec![0u64; F::WORDS];
    v_h.poly_words(&mut v);
    if lift_parity::<F>(c_prime) != v {
        return Err(DovetailVerifyError::Parity);
    }
    Ok(())
}

/// `W(x) = [x < 2^h] Π_j ℓ_j(x_j; ξ) + ρ [x = 2^h + 2^(log n) t + k, t < T] wt_k`.
pub struct DovetailForm {
    layout: DovetailLayout,
    lift: HashLift,
    xi: Ext5,
    rho: Ext5,
    word_w: Vec<Ext5>,
}

impl DovetailForm {
    pub fn new<F: HashField>(layout: DovetailLayout, r_h: &[F], xi: Ext5, rho: Ext5) -> Self {
        let lift = HashLift::new(layout.chunks, r_h, xi);
        let word_w = layout.word_weights().into_iter().map(|w| Ext5::from(Fp::new(w))).collect();
        Self { layout, lift, xi, rho, word_w }
    }
}

impl LinearForm for DovetailForm {
    fn num_weights(&self) -> usize {
        1 << self.layout.num_vars()
    }

    fn absorb<T: WordChannel>(&self, tr: &mut T) {
        let l = &self.layout;
        let mut desc = Vec::with_capacity(48 + self.lift.r_h_bytes.len());
        for w in l.chunks {
            desc.extend_from_slice(&(w as u64).to_le_bytes());
        }
        desc.extend_from_slice(&l.word_max.to_le_bytes());
        desc.extend_from_slice(&(l.num_words as u64).to_le_bytes());
        desc.extend_from_slice(&self.lift.r_h_bytes);
        tr.absorb_bytes(b"dovetail/form", &desc);
        tr.absorb_field(b"dovetail/form-chals", &[self.xi, self.rho]);
    }

    fn weights(&self) -> Vec<Ext5> {
        let l = &self.layout;
        let h = l.hash_vars();
        let mut w = vec![Ext5::ZERO; 1 << l.num_vars()];
        let (hash, words) = w.split_at_mut(1 << h);
        self.lift.fill(hash);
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
        let wl = l.word_log();
        let hash = self.lift.weight_at(&z[..h]);
        let word = mle_eval(&self.word_w, &z[..wl]) * prefix_indicator_mle(l.num_words, &z[wl..h]);
        (Ext5::ONE - z[h]) * hash + z[h] * self.rho * word
    }

    /// Three rank-one terms split above chunks 1 and 2 (`lo` over `(x_1, x_2)`, `hi` over
    /// `(x_3, x_h)`): the hash region `[x_h = 0] ℓ_3(x_3) · ℓ_1 ⊗ ℓ_2`; with the word index
    /// `t = (t_z, t_3)` cut at the same bit, the words below the boundary chunk,
    /// `[x_h = 1][t_3 < T >> b'] ρ wt_k`, and those in it, `[x_h = 1][t_3 = T >> b'] ρ wt_k [t_z < T mod 2^b']`
    /// (`b' = w_1 + w_2 - log n`). `None` when a word is wider than chunks 1 and 2 together.
    fn factored_weights(&self) -> Option<Vec<(Vec<Ext5>, Vec<Ext5>)>> {
        let l = &self.layout;
        let [w1, w2, w3] = l.chunks;
        let b = w1 + w2;
        let wl = l.word_log();
        if wl > b {
            return None;
        }
        let (lo_hash, t3) = self.lift.split_top();
        let mut hi_hash = vec![Ext5::ZERO; 2 << w3];
        hi_hash[..1 << w3].copy_from_slice(t3);
        let mut terms = vec![(lo_hash, hi_hash)];
        let tz_bits = b - wl;
        let (t_hi, t_lo) = (l.num_words >> tz_bits, l.num_words & ((1 << tz_bits) - 1));
        let word_lo = |limit: usize| -> Vec<Ext5> {
            (0..1usize << b)
                .map(|z| if (z >> wl) < limit { self.word_w[z & ((1 << wl) - 1)] } else { Ext5::ZERO })
                .collect()
        };
        if t_hi > 0 {
            let mut hi = vec![Ext5::ZERO; 2 << w3];
            hi[1 << w3..(1 << w3) + t_hi].fill(self.rho);
            terms.push((word_lo(1 << tz_bits), hi));
        }
        if t_lo > 0 {
            let mut hi = vec![Ext5::ZERO; 2 << w3];
            hi[(1 << w3) + t_hi] = self.rho;
            terms.push((word_lo(t_lo), hi));
        }
        Some(terms)
    }
}

// ---------------------------------------------------------------------------------------------
// Protocol

/// Public statement: the binary claim `(r_H, v_h)` over `F` on the hash region and the balance `S`.
#[derive(Clone, Debug, PartialEq)]
pub struct DovetailStatement<F: HashField> {
    pub layout: DovetailLayout,
    pub r_h: Vec<F>,
    pub v_h: F,
    pub balance: u64,
}

/// The lift polynomial `C'` and one `OuterLab71` opening of the batched form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DovetailProof {
    pub c_prime: Vec<u64>,
    pub opening: OuterLab71Proof,
}

impl DovetailProof {
    /// `C'` as canonical 61-bit integers, plus the opening.
    pub fn wire_bytes(&self) -> usize {
        (self.c_prime.len() * 61).div_ceil(8) + self.opening.wire_bytes()
    }

    /// `C'` packed 61 bits per coefficient, then [`OuterLab71Proof::to_bytes`].
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = pack_lift(&self.c_prime);
        out.extend_from_slice(&self.opening.to_bytes());
        out
    }

    /// The proof of a claim over `F` (`C'` has [`lift_coeffs::<F>`] coefficients).
    pub fn from_bytes<F: HashField>(params: &OuterLab71Params, bytes: &[u8]) -> Option<Self> {
        let (lift, rest) = bytes.split_at_checked(lift_wire_bytes::<F>())?;
        let c_prime = unpack_lift::<F>(lift)?;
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

fn absorb_statement<T: WordChannel, F: HashField>(tr: &mut T, root: &OuterLab71Commitment, st: &DovetailStatement<F>) {
    tr.absorb_bytes(b"dovetail/root", &root.to_wire_bytes());
    let mut v = Vec::with_capacity(8 * F::WORDS);
    st.v_h.encode(&mut v);
    tr.absorb_bytes(b"dovetail/v_h", &v);
    tr.absorb_bytes(b"dovetail/balance", &st.balance.to_le_bytes());
}

fn draw_lift_chals<T: WordChannel>(tr: &mut T, c: &[u64]) -> (Ext5, Ext5) {
    let cf: Vec<Fp> = c.iter().map(|&v| Fp::new(v)).collect();
    tr.absorb_field(b"dovetail/lift", &cf);
    (tr.challenge::<Ext5>(), tr.challenge::<Ext5>())
}

/// Prove the statement for the committed `bits` (`state` from [`crate::commit::commit_bits_packed`]).
pub fn prove<T: WordChannel + Clone, F: HashField>(
    params: &OuterLab71Params,
    state: &OuterLab71ProverState,
    bits: &[u64],
    st: &DovetailStatement<F>,
    tr: &mut T,
) -> Result<DovetailProof, ProveError> {
    if !st.layout.is_valid::<F>() || params.shape.num_vars != st.layout.num_vars() {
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
pub fn verify<T: WordChannel, F: HashField>(
    params: &OuterLab71Params,
    root: &OuterLab71Commitment,
    st: &DovetailStatement<F>,
    proof: &DovetailProof,
    tr: &mut T,
) -> Result<(), DovetailVerifyError> {
    let l = &st.layout;
    if !l.is_valid::<F>() || params.shape.num_vars != l.num_vars() || st.r_h.len() != l.hash_vars() {
        return Err(DovetailVerifyError::Layout);
    }
    if (st.balance as u128) >= P as u128 {
        return Err(DovetailVerifyError::Layout);
    }
    check_lift(&proof.c_prime, st.v_h)?;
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
    use crate::ring71::SecurityTier;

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
        let mut direct = vec![0u64; lift_coeffs::<Gf128>()];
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
        assert_eq!(lift_parity::<Gf128>(&c), vec![v_h.0 as u64, (v_h.0 >> 64) as u64]);
        // The generic reduction against the Horner form `Σ_q limb_q X^(128 q)` in `GF(2^128)`.
        let mut limbs = [0u128; 3];
        for (i, &ci) in c.iter().enumerate() {
            limbs[i / 128] |= ((ci & 1) as u128) << (i % 128);
        }
        let horner = limbs.iter().rev().fold(Gf128::ZERO, |acc, &l| acc.mul(Gf128(X128_MOD)).add(Gf128(l)));
        assert_eq!(horner, v_h);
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
            assert!(layout.is_valid::<Gf128>());
            let r_h: Vec<Gf128> = (0..layout.hash_vars()).map(|_| gf_rand(&mut rng)).collect();
            let (xi, rho) = (rng.ext5(), rng.ext5());
            let form = DovetailForm::new(layout, &r_h, xi, rho);
            let w = form.weights();
            // Spot entries against the definition.
            let lut = LiftLut::new(xi, 128);
            let full = eq_table_gf128(&r_h);
            let [w1, w2, _] = layout.chunks;
            let [p1, p2, p3] = chunk_points(&layout, &r_h);
            let (e1, e2, e3) = (eq_table_gf128(p1), eq_table_gf128(p2), eq_table_gf128(p3));
            for x in [0usize, 1, 77, (1 << layout.hash_vars()) - 1] {
                let (x1, x2, x3) = (x & ((1 << w1) - 1), (x >> w1) & ((1 << w2) - 1), x >> (w1 + w2));
                assert_eq!(e1[x1].mul(e2[x2]).mul(e3[x3]), full[x]);
                let ev = |e: Gf128| lut.eval_words(&[e.0 as u64, (e.0 >> 64) as u64]);
                assert_eq!(w[x], ev(e1[x1]) * ev(e2[x2]) * ev(e3[x3]));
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
        st: DovetailStatement<Gf128>,
    }

    fn fixture(seed: u64, layout: DovetailLayout) -> Fixture {
        assert!(layout.is_valid::<Gf128>());
        let nv = layout.num_vars();
        let params = OuterLab71Params::setup_norm1_for_tier(nv, SecurityTier::Everyday80, [0x5d; 32]).unwrap();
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

    fn run_verify(f: &Fixture, root: &OuterLab71Commitment, st: &DovetailStatement<Gf128>, proof: &DovetailProof) -> Result<(), DovetailVerifyError> {
        verify(&f.params, root, st, proof, &mut Transcript::new(b"dovetail-test"))
    }

    #[test]
    fn dovetail_one_opening_completeness_and_refusals() {
        let layout = DovetailLayout { chunks: [7, 3, 3], word_max: 80, num_words: 200 };
        let f = fixture(11, layout);
        let state = commit_bits_packed(&f.params, &f.bits, [0x77; 32]);
        let proof = prove(&f.params, &state, &f.bits, &f.st, &mut Transcript::new(b"dovetail-test")).unwrap();
        assert_eq!(proof.c_prime.len(), lift_coeffs::<Gf128>());
        assert!(proof.opening.fastbool_proj.is_some());
        run_verify(&f, &state.root, &f.st, &proof).unwrap();
        let bytes = proof.to_bytes();
        assert_eq!(bytes.len(), proof.wire_bytes());
        assert_eq!(DovetailProof::from_bytes::<Gf128>(&f.params, &bytes).as_ref(), Some(&proof));

        // A false binary claim with the honest `C_H`: parity check.
        let mut st_bad = f.st.clone();
        st_bad.v_h = st_bad.v_h.add(Gf128(1 << 40));
        assert_eq!(run_verify(&f, &state.root, &st_bad, &proof), Err(DovetailVerifyError::Parity));

        // A false binary claim with a `C'` adjusted to pass parity: the opening refuses.
        let mut forged = proof.clone();
        forged.c_prime[40] ^= 1;
        assert_eq!(lift_parity::<Gf128>(&forged.c_prime), vec![st_bad.v_h.0 as u64, (st_bad.v_h.0 >> 64) as u64]);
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

    /// The factored terms expand to `weights()`, and an opening through them has the bytes of
    /// the dense opening (the same field values reach the transcript).
    #[test]
    fn factored_weights_expand_to_the_dense_table_and_open_identically() {
        use crate::sumcheck::expand_factored;
        struct DenseOnly<'a>(&'a DovetailForm);
        impl LinearForm for DenseOnly<'_> {
            fn num_weights(&self) -> usize {
                self.0.num_weights()
            }
            fn absorb<T: WordChannel>(&self, tr: &mut T) {
                self.0.absorb(tr)
            }
            fn weights(&self) -> Vec<Ext5> {
                self.0.weights()
            }
            fn weight_at(&self, z: &[Ext5]) -> Ext5 {
                self.0.weight_at(z)
            }
        }
        let mut rng = SplitMix64::new(21);
        for layout in [
            DovetailLayout { chunks: [6, 3, 3], word_max: 80, num_words: 300 },
            DovetailLayout { chunks: [3, 3, 7], word_max: 261_874, num_words: 256 },
            DovetailLayout { chunks: [1, 9, 4], word_max: 5, num_words: 1000 },
            // Every word slot full, and a count on a chunk boundary.
            DovetailLayout { chunks: [4, 4, 5], word_max: 80, num_words: 1 << 10 },
            DovetailLayout { chunks: [4, 4, 5], word_max: 80, num_words: 3 << 5 },
            DovetailLayout { chunks: [3, 3, 7], word_max: 261_874, num_words: 1 },
        ] {
            assert!(layout.is_valid::<Gf128>(), "{layout:?}");
            let r_h: Vec<Gf128> = (0..layout.hash_vars()).map(|_| gf_rand(&mut rng)).collect();
            let form = DovetailForm::new(layout, &r_h, rng.ext5(), rng.ext5());
            let terms = form.factored_weights().expect("words fit chunks 1 and 2");
            assert_eq!(expand_factored(terms.iter().map(|(lo, hi)| (&lo[..], &hi[..]))), form.weights(), "{layout:?}");
        }
        // A word wider than chunks 1 and 2: no factored table.
        let wide = DovetailLayout { chunks: [2, 2, 9], word_max: 261_874, num_words: 4 };
        assert!(wide.is_valid::<Gf128>());
        assert!(DovetailForm::new(wide, &vec![Gf128::ONE; 13], Ext5::ONE, Ext5::ONE).factored_weights().is_none());

        let f = fixture(23, DovetailLayout { chunks: [7, 3, 3], word_max: 80, num_words: 200 });
        let state = commit_bits_packed(&f.params, &f.bits, [0x79; 32]);
        let form = DovetailForm::new(f.st.layout, &f.st.r_h, rng.ext5(), rng.ext5());
        let (v, factored) = prove_open_linear(&f.params, &state, &form, &mut Transcript::new(b"dovetail-form")).unwrap();
        let (v_dense, dense) =
            prove_open_linear(&f.params, &state, &DenseOnly(&form), &mut Transcript::new(b"dovetail-form")).unwrap();
        assert_eq!(v, v_dense);
        assert_eq!(factored.to_bytes(), dense.to_bytes());
    }
}
