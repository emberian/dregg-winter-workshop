// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared FIPS 203 ML-KEM core: one `q = 3329` arithmetic, NTT, CBD sampler, `SampleNTT`,
//! `ByteEncode`/`ByteDecode`, K-PKE and FO decapsulation, instantiated by [`crate::mlkem768`]
//! (`k = 3, d_u = 10, d_v = 4`) and [`crate::mlkem1024`] (`k = 4, d_u = 11, d_v = 5`).
//! Both sets use `eta_1 = eta_2 = 2`, so the only CBD is `CBD_2`.
//!
//! # Side channels
//!
//! Every operation on secret data (`s`, `m`, `K`, `r`, `z`) is branch-free and has a
//! secret-independent memory access pattern: residues stay canonical through a Barrett reduction
//! that never branches, compression is a multiply-shift, and the only data-dependent loop
//! (`SampleNTT` rejection sampling) consumes the public seed `rho`.
//!
//! Decapsulation follows FIPS 203 Algorithm 18 and closes the two implementation attacks on the
//! Fujisaki-Okamoto re-encryption check that ePrint 2026/1682 and 2026/2069 exploit:
//!
//! * **Incomplete comparison (2026/1682).** [`ct_eq_full`] compares the re-encrypted ciphertext
//!   against *every* byte of the received one, both the `u` and the `v` part, by OR-accumulating
//!   byte differences with no early exit; each accumulation step passes through
//!   [`core::hint::black_box`], so the optimiser cannot turn the reduction into a short-circuiting
//!   search. The integration test `tests/mlkem.rs` flips one bit in every ciphertext byte position
//!   of both parameter sets and requires the implicit-rejection key for each.
//! * **Faulted booleanisation (2026/2069).** The difference is accumulated twice, forwards and
//!   backwards, and both accumulators must be zero. The shared secret is then chosen by one
//!   masked select whose all-zero mask yields the rejection key `J(z || c)`, which is always
//!   computed. Skipping or corrupting a single instruction of the comparison or the mask
//!   derivation therefore yields `J(z || c)`, never `K'`. This is a software countermeasure
//!   against single faults on the comparison only; it does not make the whole decapsulation
//!   fault-resistant, and the implementation is unmasked (no defence against power or EM
//!   analysis such as ePrint 2026/2448).

#![forbid(unsafe_code)]

use core::fmt;
use core::hint::black_box;
use dsig_field::keccak::{sha3_256, sha3_512_parts, shake256_parts, Shake128, Shake256, TurboShake256};
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq};
use zeroize::Zeroize;

/// An ML-KEM input was not a canonical FIPS 203 encoding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MlKemError {
    /// An encapsulation key contains a 12-bit coefficient outside `0..3329` (FIPS 203 §7.2
    /// modulus check).
    InvalidKey,
    /// A decapsulation key fails the FIPS 203 §7.3 hash check (`H(ek)` does not match the
    /// embedded hash) or embeds a non-canonical encapsulation key.
    InvalidDecapsKey,
}

impl fmt::Display for MlKemError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidKey => f.write_str("invalid or non-canonical ML-KEM encapsulation key"),
            Self::InvalidDecapsKey => {
                f.write_str("ML-KEM decapsulation key fails the FIPS 203 hash or modulus check")
            }
        }
    }
}

#[cfg(feature = "std")]
impl std::error::Error for MlKemError {}

pub(crate) const Q: u16 = 3329;
/// Bytes of one `ByteEncode_12` polynomial.
pub(crate) const POLY_BYTES: usize = 384;
/// Length of every ML-KEM shared secret in bytes.
pub const SHARED_SECRET_BYTES: usize = 32;
/// Length of the ML-KEM keygen seed `(d || z)` in bytes.
pub const SEED_BYTES: usize = 64;

/// Zeroizing 256-coefficient polynomial over `Z_3329`, coefficients always canonical.
#[derive(Clone)]
pub(crate) struct Poly([u16; 256]);

impl Poly {
    fn zero() -> Self {
        Self([0u16; 256])
    }
}

impl Drop for Poly {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

impl Zeroize for Poly {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

/// Constant-time Barrett reduction modulo `3329`, exact for `z < 41_000_000`
/// (`20_642_679 = ceil(2^36 / 3329)`, error term `1655 z / 2^36 < 1`).
#[inline(always)]
const fn ct_mod_3329(z: u32) -> u16 {
    let q = ((z as u64).wrapping_mul(20_642_679)) >> 36;
    z.wrapping_sub((q as u32).wrapping_mul(3329)) as u16
}

#[inline(always)]
fn fq_add(a: u16, b: u16) -> u16 {
    ct_mod_3329((a as u32).wrapping_add(b as u32))
}

#[inline(always)]
fn fq_sub(a: u16, b: u16) -> u16 {
    ct_mod_3329((a as u32).wrapping_add(Q as u32).wrapping_sub(b as u32))
}

#[inline(always)]
const fn fq_mul(a: u16, b: u16) -> u16 {
    ct_mod_3329((a as u32).wrapping_mul(b as u32))
}

/// `Compress_d(x) = round(2^d x / q) mod 2^d` for canonical `x`, `d <= 11`
/// (the Barrett quotient is exact because `x 2^d + 1664 < 41_000_000`).
#[inline(always)]
fn compress<const D: usize>(x: u16) -> u16 {
    let num = ((x as u64) << D).wrapping_add(1664);
    let q = num.wrapping_mul(20_642_679) >> 36;
    (q as u16) & ((1u16 << D) - 1)
}

/// `Decompress_d(y) = round(q y / 2^d)`.
#[inline(always)]
fn decompress<const D: usize>(y: u16) -> u16 {
    let num = (y as u32).wrapping_mul(3329).wrapping_add(1u32 << (D - 1));
    (num >> D) as u16
}

const ZETAS: [u16; 128] = {
    let mut roots = [0u16; 128];
    let mut x = 1u16;
    let mut i = 0u8;
    while i < 128 {
        roots[(i.reverse_bits() >> 1) as usize] = x;
        x = fq_mul(x, 17);
        i += 1;
    }
    roots
};

fn ntt(p: &mut Poly) {
    let mut k = 1usize;
    let mut shift = 7usize;
    while shift >= 1 {
        let len = 1usize << shift;
        let mut start = 0usize;
        while start < 256 {
            let zeta = ZETAS[k];
            k += 1;
            for j in start..start + len {
                let t = fq_mul(zeta, p.0[j + len]);
                p.0[j + len] = fq_sub(p.0[j], t);
                p.0[j] = fq_add(p.0[j], t);
            }
            start += 2 * len;
        }
        shift -= 1;
    }
}

fn inv_ntt(p: &mut Poly) {
    let mut k = 127usize;
    let mut shift = 1usize;
    while shift <= 7 {
        let len = 1usize << shift;
        let mut start = 0usize;
        while start < 256 {
            let zeta = ZETAS[k];
            k -= 1;
            for j in start..start + len {
                let (a, b) = (p.0[j], p.0[j + len]);
                p.0[j] = fq_add(a, b);
                p.0[j + len] = fq_mul(zeta, fq_sub(b, a));
            }
            start += 2 * len;
        }
        shift += 1;
    }
    // 3303 = 128^{-1} mod 3329
    for c in p.0.iter_mut() {
        *c = fq_mul(*c, 3303);
    }
}

/// `out += a ∘ b` in the NTT domain (FIPS 203 `MultiplyNTTs` with `BaseCaseMultiply`).
fn accumulate(out: &mut Poly, a: &Poly, b: &Poly) {
    for i in 0..128 {
        let root = ZETAS[64 + (i >> 1)];
        let gamma = if (i & 1) == 0 { root } else { Q - root }; // public index
        let j = 2 * i;
        let p0 = fq_add(fq_mul(a.0[j], b.0[j]), fq_mul(fq_mul(a.0[j + 1], b.0[j + 1]), gamma));
        let p1 = fq_add(fq_mul(a.0[j], b.0[j + 1]), fq_mul(a.0[j + 1], b.0[j]));
        out.0[j] = fq_add(out.0[j], p0);
        out.0[j + 1] = fq_add(out.0[j + 1], p1);
    }
}

/// FIPS 203 `SampleNTT(rho || j || i)`: entry `A_hat[row][col]`. Rejection sampling on public data.
fn sample_matrix(rho: &[u8], row: usize, col: usize) -> Poly {
    let mut xof = Shake128::new();
    xof.update(rho);
    xof.update(&[col as u8, row as u8]);
    let mut out = Poly::zero();
    let mut pos = 0usize;
    // One SHAKE128 block at a time: 168 bytes, 56 triples.
    let mut block = [0u8; 168];
    while pos < 256 {
        xof.squeeze(&mut block);
        for triple in block.chunks_exact(3) {
            let d0 = (triple[0] as u16) | (((triple[1] as u16) & 0x0f) << 8);
            let d1 = ((triple[1] as u16) >> 4) | ((triple[2] as u16) << 4);
            for d in [d0, d1] {
                if d < Q && pos < 256 {
                    out.0[pos] = d;
                    pos += 1;
                }
            }
        }
    }
    out
}

/// FIPS 203 `SamplePolyCBD_2(PRF_2(seed, nonce))`.
fn sample_cbd2(seed: &[u8], nonce: u8) -> Poly {
    let mut xof = Shake256::new();
    xof.update(seed);
    xof.update(&[nonce]);
    let mut bytes = [0u8; 128];
    xof.finalize_into(&mut bytes);
    let mut out = Poly::zero();
    for i in 0..256 {
        let x = bytes[i >> 1] >> ((i & 1) * 4);
        let a = ((x & 1) + ((x >> 1) & 1)) as u16;
        let b = (((x >> 2) & 1) + ((x >> 3) & 1)) as u16;
        out.0[i] = fq_sub(a, b);
    }
    bytes.zeroize();
    out
}

pub(crate) fn sample_cbd2_ntt(seed: &[u8], nonce: u8) -> Poly {
    let mut p = sample_cbd2(seed, nonce);
    ntt(&mut p);
    p
}

/// `ByteEncode_D` of already-mapped coefficients `x < 2^D`, LSB first.
fn byte_encode<const D: usize>(x: &[u16; 256], out: &mut [u8]) {
    debug_assert_eq!(out.len(), 32 * D);
    out.fill(0);
    for (i, &c) in x.iter().enumerate() {
        for bit in 0..D {
            let j = i * D + bit;
            out[j >> 3] |= (((c >> bit) & 1) as u8) << (j & 7);
        }
    }
}

/// `ByteDecode_D` without the final map: raw `D`-bit integers.
fn byte_decode<const D: usize>(input: &[u8]) -> [u16; 256] {
    debug_assert_eq!(input.len(), 32 * D);
    let mut out = [0u16; 256];
    for (i, c) in out.iter_mut().enumerate() {
        for bit in 0..D {
            let j = i * D + bit;
            *c |= (((input[j >> 3] >> (j & 7)) & 1) as u16) << bit;
        }
    }
    out
}

/// `ByteEncode_D(Compress_D(p))`.
fn pack_compressed<const D: usize>(p: &Poly, out: &mut [u8]) {
    let mut x = [0u16; 256];
    for (xi, &c) in x.iter_mut().zip(p.0.iter()) {
        *xi = compress::<D>(c);
    }
    byte_encode::<D>(&x, out);
    x.zeroize();
}

/// `Decompress_D(ByteDecode_D(input))`.
fn unpack_decompressed<const D: usize>(input: &[u8]) -> Poly {
    let mut raw = byte_decode::<D>(input);
    let mut out = Poly::zero();
    for (o, &r) in out.0.iter_mut().zip(raw.iter()) {
        *o = decompress::<D>(r);
    }
    raw.zeroize();
    out
}

fn pack12(p: &Poly, out: &mut [u8]) {
    byte_encode::<12>(&p.0, out);
}

/// `ByteDecode_12` with the modulus check: `None` if any coefficient is `>= q` (public data only).
fn unpack12_checked(input: &[u8]) -> Option<Poly> {
    let raw = byte_decode::<12>(input);
    if raw.iter().any(|&x| x >= Q) {
        return None;
    }
    Some(Poly(raw))
}

/// `ByteDecode_12` of secret data, reducing modulo `q` as FIPS 203 §4.2.1 specifies, in constant time.
fn unpack12_secret(input: &[u8]) -> Poly {
    let mut raw = byte_decode::<12>(input);
    let mut out = Poly::zero();
    for (o, &r) in out.0.iter_mut().zip(raw.iter()) {
        *o = ct_mod_3329(r as u32);
    }
    raw.zeroize();
    out
}

/// FIPS 203 §7.2 encapsulation key modulus check for an `ek` of rank `K` (`384 K + 32` bytes).
pub(crate) fn validate_ek<const K: usize>(ek: &[u8]) -> Result<(), MlKemError> {
    debug_assert_eq!(ek.len(), POLY_BYTES * K + 32);
    for i in 0..K {
        unpack12_checked(&ek[i * POLY_BYTES..(i + 1) * POLY_BYTES]).ok_or(MlKemError::InvalidKey)?;
    }
    Ok(())
}

/// Constant-time equality of two equal-length byte strings over their **full** length, hardened
/// against early exit and against a single fault on the comparison (see the module docs).
///
/// The lengths are public parameters of the ML-KEM set; unequal lengths are a caller bug.
#[inline(never)]
pub(crate) fn ct_eq_full(a: &[u8], b: &[u8]) -> Choice {
    assert_eq!(a.len(), b.len(), "ML-KEM ciphertext lengths are fixed per parameter set");
    let mut fwd = 0u8;
    for (x, y) in a.iter().zip(b.iter()) {
        fwd = black_box(fwd | (x ^ y));
    }
    let mut rev = 0u8;
    for (x, y) in a.iter().zip(b.iter()).rev() {
        rev = black_box(rev | (x ^ y));
    }
    black_box(fwd).ct_eq(&0u8) & black_box(rev).ct_eq(&0u8)
}

/// `A_hat[i][j] = SampleNTT(rho || j || i)` for all `i, j < K` (FIPS 203 Algorithm 13, lines 3–7).
pub(crate) fn expand_matrix<const K: usize>(rho: &[u8]) -> [[Poly; K]; K] {
    core::array::from_fn(|i| core::array::from_fn(|j| sample_matrix(rho, i, j)))
}

/// `t_hat` of an encapsulation key, or `None` when a coefficient is not canonical.
fn unpack_t<const K: usize>(ek: &[u8]) -> Option<[Poly; K]> {
    let mut t: [Poly; K] = core::array::from_fn(|_| Poly::zero());
    for (ti, bytes) in t.iter_mut().zip(ek.chunks_exact(POLY_BYTES)) {
        *ti = unpack12_checked(bytes)?;
    }
    Some(t)
}

/// K-PKE.Encrypt (FIPS 203 Algorithm 14) of `message` under `ek` with randomness `coins`,
/// writing the `32 (d_u K + d_v)`-byte ciphertext to `ct`. Fails only on a non-canonical `ek`, before
/// writing anything.
pub(crate) fn kpke_encrypt<const K: usize, const DU: usize, const DV: usize>(
    ek: &[u8],
    message: &[u8; 32],
    coins: &[u8],
    ct: &mut [u8],
) -> Result<(), MlKemError> {
    debug_assert_eq!(ek.len(), POLY_BYTES * K + 32);
    let t = unpack_t::<K>(ek).ok_or(MlKemError::InvalidKey)?;
    let a = expand_matrix::<K>(&ek[POLY_BYTES * K..]);
    kpke_encrypt_expanded::<K, DU, DV>(&a, &t, message, coins, ct);
    Ok(())
}

/// K-PKE.Encrypt (Algorithm 14, lines 9–23) with `A_hat` and `t_hat` already expanded.
pub(crate) fn kpke_encrypt_expanded<const K: usize, const DU: usize, const DV: usize>(
    a: &[[Poly; K]; K],
    t: &[Poly; K],
    message: &[u8; 32],
    coins: &[u8],
    ct: &mut [u8],
) {
    debug_assert_eq!(ct.len(), 32 * (DU * K + DV));
    let y: [Poly; K] = core::array::from_fn(|i| sample_cbd2_ntt(coins, i as u8));
    let u_bytes = 32 * DU;
    let mut v = Poly::zero();
    for i in 0..K {
        accumulate(&mut v, &t[i], &y[i]);
        // u_i = NTT^{-1}(sum_j A_hat[j][i] ∘ y_j) + e1_i  (A_hat transposed)
        let mut u = Poly::zero();
        for (j, yj) in y.iter().enumerate() {
            accumulate(&mut u, &a[j][i], yj);
        }
        inv_ntt(&mut u);
        let e1 = sample_cbd2(coins, (K + i) as u8);
        for (uc, &ec) in u.0.iter_mut().zip(e1.0.iter()) {
            *uc = fq_add(*uc, ec);
        }
        pack_compressed::<DU>(&u, &mut ct[u_bytes * i..u_bytes * (i + 1)]);
    }
    inv_ntt(&mut v);
    let e2 = sample_cbd2(coins, (2 * K) as u8);
    let m = unpack_decompressed::<1>(message);
    for idx in 0..256 {
        v.0[idx] = fq_add(v.0[idx], fq_add(e2.0[idx], m.0[idx]));
    }
    pack_compressed::<DV>(&v, &mut ct[u_bytes * K..]);
}

/// `t_hat = A_hat ∘ s_hat + e_hat` (FIPS 203 Algorithm 13, lines 18–20) for the expanded matrix of
/// `rho`, the secret `s_hat` and the NTT-domain errors `error(i)`, written as
/// `ek = ByteEncode_12(t_hat) || rho` (`384 K + 32` bytes) and returned. Key generation and the
/// diversified addresses of [`crate::mlkem_diversified`] both call it.
pub(crate) fn public_share<const K: usize>(
    a: &[[Poly; K]; K],
    rho: &[u8],
    s: &[Poly; K],
    mut error: impl FnMut(usize) -> Poly,
    ek: &mut [u8],
) -> [Poly; K] {
    debug_assert_eq!(ek.len(), POLY_BYTES * K + 32);
    let t: [Poly; K] = core::array::from_fn(|i| {
        let mut t = error(i);
        for (j, sj) in s.iter().enumerate() {
            accumulate(&mut t, &a[i][j], sj);
        }
        t
    });
    for (i, ti) in t.iter().enumerate() {
        pack12(ti, &mut ek[POLY_BYTES * i..POLY_BYTES * (i + 1)]);
    }
    ek[POLY_BYTES * K..].copy_from_slice(rho);
    t
}

/// K-PKE.Decrypt (FIPS 203 Algorithm 15) under the NTT-domain secret `s_hat`:
/// `m = ByteEncode_1(Compress_1(v' - NTT^{-1}(s_hat^T ∘ NTT(u'))))`.
pub(crate) fn kpke_decrypt<const K: usize, const DU: usize, const DV: usize>(
    s: &[Poly; K],
    ct: &[u8],
    m: &mut [u8; 32],
) {
    debug_assert_eq!(ct.len(), 32 * (DU * K + DV));
    let u_bytes = 32 * DU;
    let mut dot = Poly::zero();
    for (i, si) in s.iter().enumerate() {
        let mut u = unpack_decompressed::<DU>(&ct[u_bytes * i..u_bytes * (i + 1)]);
        ntt(&mut u);
        accumulate(&mut dot, si, &u);
    }
    inv_ntt(&mut dot);
    let mut w = unpack_decompressed::<DV>(&ct[u_bytes * K..]);
    for (wc, &dc) in w.0.iter_mut().zip(dot.0.iter()) {
        *wc = fq_sub(*wc, dc);
    }
    pack_compressed::<1>(&w, m);
}

/// Secret half of an ML-KEM decapsulation key of rank `K`; the set-specific wrapper owns `ek`.
pub(crate) struct DecapsCore<const K: usize> {
    /// `s_hat` in the NTT domain.
    s: [Poly; K],
    /// `H(ek) = SHA3-256(ek)`.
    ek_hash: [u8; 32],
    /// Implicit-rejection seed.
    z: [u8; 32],
    /// `A_hat` and `t_hat` of `ek`, expanded once: every decapsulation re-encrypts under them.
    a: [[Poly; K]; K],
    t: [Poly; K],
}

impl<const K: usize> Drop for DecapsCore<K> {
    fn drop(&mut self) {
        for p in self.s.iter_mut() {
            p.zeroize();
        }
        self.z.zeroize();
    }
}

impl<const K: usize> DecapsCore<K> {
    /// ML-KEM.KeyGen_internal (FIPS 203 Algorithm 16), writing `ek` (`384 K + 32` bytes).
    pub(crate) fn keygen(d: &[u8; 32], z: &[u8; 32], ek: &mut [u8]) -> Self {
        debug_assert_eq!(ek.len(), POLY_BYTES * K + 32);
        let mut seeds = sha3_512_parts(&[d, &[K as u8]]);
        let (rho, sigma) = seeds.split_at(32);
        let s: [Poly; K] = core::array::from_fn(|i| sample_cbd2_ntt(sigma, i as u8));
        let a = expand_matrix::<K>(rho);
        let t = public_share::<K>(&a, rho, &s, |i| sample_cbd2_ntt(sigma, (K + i) as u8), ek);
        let ek_hash = sha3_256(ek);
        seeds.zeroize();
        Self { s, ek_hash, z: *z, a, t }
    }

    /// Parse `dk = ByteEncode_12(s_hat) || ek || H(ek) || z` (`768 K + 96` bytes), copying `ek`
    /// out. Runs the FIPS 203 §7.3 hash check, and additionally the §7.2 modulus check on the
    /// embedded `ek` so that decapsulation can never fail afterwards.
    pub(crate) fn from_bytes(dk: &[u8], ek: &mut [u8]) -> Result<Self, MlKemError> {
        let ek_len = POLY_BYTES * K + 32;
        debug_assert_eq!(dk.len(), POLY_BYTES * K + ek_len + 64);
        debug_assert_eq!(ek.len(), ek_len);
        let ek_in = &dk[POLY_BYTES * K..POLY_BYTES * K + ek_len];
        let h_in = &dk[POLY_BYTES * K + ek_len..POLY_BYTES * K + ek_len + 32];
        // `ek` and `H(ek)` are public, so a variable-time check is fine here.
        if sha3_256(ek_in)[..] != h_in[..] {
            return Err(MlKemError::InvalidDecapsKey);
        }
        let t = unpack_t::<K>(ek_in).ok_or(MlKemError::InvalidDecapsKey)?;
        ek.copy_from_slice(ek_in);
        let s: [Poly; K] = core::array::from_fn(|i| unpack12_secret(&dk[i * POLY_BYTES..(i + 1) * POLY_BYTES]));
        let mut ek_hash = [0u8; 32];
        ek_hash.copy_from_slice(h_in);
        let mut z = [0u8; 32];
        z.copy_from_slice(&dk[dk.len() - 32..]);
        Ok(Self { s, ek_hash, z, a: expand_matrix::<K>(&ek_in[POLY_BYTES * K..]), t })
    }

    /// Serialise `dk = ByteEncode_12(s_hat) || ek || H(ek) || z` into `out` (`768 K + 96` bytes).
    pub(crate) fn to_bytes(&self, ek: &[u8], out: &mut [u8]) {
        let ek_len = POLY_BYTES * K + 32;
        debug_assert_eq!(out.len(), POLY_BYTES * K + ek_len + 64);
        for (i, si) in self.s.iter().enumerate() {
            pack12(si, &mut out[POLY_BYTES * i..POLY_BYTES * (i + 1)]);
        }
        out[POLY_BYTES * K..POLY_BYTES * K + ek_len].copy_from_slice(ek);
        out[POLY_BYTES * K + ek_len..POLY_BYTES * K + ek_len + 32].copy_from_slice(&self.ek_hash);
        let n = out.len();
        out[n - 32..].copy_from_slice(&self.z);
    }

    /// ML-KEM.Decaps_internal (FIPS 203 Algorithm 18) with constant-time full-length FO comparison
    /// and implicit rejection. `scratch` holds the re-encryption and must be `ct.len()` bytes.
    pub(crate) fn decapsulate<const DU: usize, const DV: usize>(
        &self,
        ct: &[u8],
        scratch: &mut [u8],
    ) -> [u8; SHARED_SECRET_BYTES] {
        debug_assert_eq!(ct.len(), 32 * (DU * K + DV));
        let mut m = [0u8; 32];
        kpke_decrypt::<K, DU, DV>(&self.s, ct, &mut m);

        // (K', r') = G(m' || H(ek)); K_bar = J(z || c); c' = K-PKE.Encrypt(ek, m', r')
        let mut kr = sha3_512_parts(&[&m, &self.ek_hash]);
        let mut reject = [0u8; SHARED_SECRET_BYTES];
        shake256_parts(&[&self.z, ct], &mut reject);
        kpke_encrypt_expanded::<K, DU, DV>(&self.a, &self.t, &m, &kr[32..], scratch);
        m.zeroize();

        // Full-length, fault-hardened comparison; on mismatch the masked select keeps J(z || c).
        let ct_ok = ct_eq_full(scratch, ct);
        let mut out = reject;
        for (o, &k) in out.iter_mut().zip(kr.iter()) {
            o.conditional_assign(&k, ct_ok);
        }
        kr.zeroize();
        reject.zeroize();
        scratch.zeroize();
        out
    }
}

/// ML-KEM.Encaps_internal (FIPS 203 Algorithm 17): `(K, c)` from 32-byte randomness `m`.
pub(crate) fn encapsulate_deterministic<const K: usize, const DU: usize, const DV: usize>(
    ek: &[u8],
    m: &[u8; 32],
    ct: &mut [u8],
) -> Result<[u8; SHARED_SECRET_BYTES], MlKemError> {
    let h = sha3_256(ek);
    let mut kr = sha3_512_parts(&[m, &h]);
    let res = kpke_encrypt::<K, DU, DV>(ek, m, &kr[32..], ct);
    let mut ss = [0u8; SHARED_SECRET_BYTES];
    ss.copy_from_slice(&kr[..32]);
    kr.zeroize();
    match res {
        Ok(()) => Ok(ss),
        Err(e) => {
            ss.zeroize();
            ct.fill(0);
            Err(e)
        }
    }
}

/// Public API of one ML-KEM parameter set over the shared core, with fixed-size arrays.
macro_rules! mlkem_parameter_set {
    (
        name: $name:literal,
        key: $Key:ident,
        error: $Error:ident,
        k: $k:literal,
        du: $du:literal,
        dv: $dv:literal $(,)?
    ) => {
        use zeroize::Zeroizing;

        pub use $crate::mlkem::{SEED_BYTES, SHARED_SECRET_BYTES};

        #[doc = concat!("Error type of ", $name, " (shared by every ML-KEM parameter set).")]
        pub type $Error = $crate::mlkem::MlKemError;

        #[doc = concat!("Module rank `k` of ", $name, ".")]
        pub const K: usize = $k;
        #[doc = concat!("Ciphertext `u` compression width `d_u` of ", $name, ".")]
        pub const DU: usize = $du;
        #[doc = concat!("Ciphertext `v` compression width `d_v` of ", $name, ".")]
        pub const DV: usize = $dv;
        #[doc = concat!("Length of the `t_hat` public key part of an ", $name, " key (`384 k`).")]
        pub const PK_T_BYTES: usize = 384 * K;
        #[doc = concat!("Length of an ", $name, " encapsulation (public) key in bytes (`384 k + 32`).")]
        pub const EK_BYTES: usize = PK_T_BYTES + 32;
        #[doc = concat!("Length of an ", $name, " decapsulation key in bytes (`768 k + 96`).")]
        pub const DK_BYTES: usize = 768 * K + 96;
        #[doc = concat!("Length of the `u` part of an ", $name, " ciphertext (`32 d_u k`).")]
        pub const CT_U_BYTES: usize = 32 * DU * K;
        #[doc = concat!("Length of the `v` part of an ", $name, " ciphertext (`32 d_v`).")]
        pub const CT_V_BYTES: usize = 32 * DV;
        #[doc = concat!("Length of an ", $name, " ciphertext in bytes (`32 (d_u k + d_v)`).")]
        pub const CT_BYTES: usize = CT_U_BYTES + CT_V_BYTES;

        #[doc = concat!("FIPS 203 §7.2 modulus check for a shared-matrix `t_hat` vector (`384 k` bytes).")]
        pub fn validate_shared_t(t_bytes: &[u8; PK_T_BYTES]) -> Result<(), $Error> {
            $crate::mlkem::validate_shared_t::<K>(t_bytes)
        }

        #[doc = concat!("Constant-time fault-hardened full-length byte equality.")]
        pub fn ct_eq_full_bytes(a: &[u8], b: &[u8]) -> bool {
            a.len() == b.len() && bool::from($crate::mlkem::ct_eq_full(a, b))
        }

        #[doc = concat!("Self-custodied shared-matrix ", $name, " role keypair (`t_hat = A(rho) s_hat + e_hat`, zero PKG).")]
        pub struct SharedMatrixRoleKey {
            core: $crate::mlkem::SharedRoleCore<K>,
            public_t: [u8; PK_T_BYTES],
        }

        impl SharedMatrixRoleKey {
            #[doc = concat!("Derive a deterministic shared-matrix ", $name, " keypair under public matrix seed `rho` and secret seed `sigma`.")]
            pub fn keygen_with_shared_rho(rho: &[u8; 32], sigma: &[u8; 32]) -> Self {
                let mut public_t = [0u8; PK_T_BYTES];
                let core = $crate::mlkem::SharedRoleCore::<K>::keygen(rho, sigma, &mut public_t);
                Self { core, public_t }
            }

            #[doc = concat!("Public `384 k`-byte `ByteEncode_12(t_hat)` vector for registration.")]
            #[inline]
            pub fn public_t(&self) -> &[u8; PK_T_BYTES] {
                &self.public_t
            }

            #[doc = concat!("Decrypt one `32 d_v`-byte slot `v` against the shared `32 d_u k`-byte header `u`.")]
            pub fn decrypt_slot(&self, u_bytes: &[u8; CT_U_BYTES], v_bytes: &[u8; CT_V_BYTES]) -> [u8; 32] {
                self.core.decrypt_slot::<DU, DV>(u_bytes, v_bytes)
            }
        }

        #[doc = concat!("Zeroizing prepared shared-matrix encryption context for ", $name, ": samples `y` in the NTT domain once for all policy slots.")]
        pub struct SharedMatrixEncapsContext {
            core: $crate::mlkem::SharedMatrixEncapsSession<K>,
            shared_u: [u8; CT_U_BYTES],
        }

        impl SharedMatrixEncapsContext {
            #[doc = concat!("Sample ephemeral secret `y` in NTT form once and compute the shared `32 d_u k`-byte header `U`.")]
            pub fn new(rho: &[u8; 32], r_coins: &[u8; 32]) -> Self {
                let mut shared_u = [0u8; CT_U_BYTES];
                let core = $crate::mlkem::SharedMatrixEncapsSession::<K>::new::<DU>(rho, r_coins, &mut shared_u);
                Self { core, shared_u }
            }

            #[doc = concat!("Shared `32 d_u k`-byte compressed ciphertext header `U`.")]
            #[inline]
            pub fn shared_u(&self) -> &[u8; CT_U_BYTES] {
                &self.shared_u
            }

            #[doc = concat!("Compute one `32 d_v`-byte per-slot carrier `v_j` reusing the cached `y` NTT without resampling.")]
            pub fn encrypt_slot(
                &self,
                t_bytes: &[u8; PK_T_BYTES],
                ev_coins: &[u8; 32],
                message: &[u8; 32],
            ) -> Result<[u8; CT_V_BYTES], $Error> {
                let mut v_out = [0u8; CT_V_BYTES];
                self.core.encrypt_slot::<DV>(t_bytes, ev_coins, message, &mut v_out)?;
                Ok(v_out)
            }
        }

        #[doc = concat!("Begin a multi-slot shared-matrix ", $name, " encryption session, sampling `y` NTT once for `U` and every `v_j`.")]
        pub fn begin_shared_encryption(rho: &[u8; 32], r_coins: &[u8; 32]) -> SharedMatrixEncapsContext {
            SharedMatrixEncapsContext::new(rho, r_coins)
        }

        #[doc = concat!("Compute the shared `32 d_u k`-byte compressed header `U = Compress_du(A(rho)^T r + e_u)` once across all policy slots.")]
        pub fn encrypt_shared_u(rho: &[u8; 32], r_coins: &[u8; 32]) -> [u8; CT_U_BYTES] {
            let mut u_out = [0u8; CT_U_BYTES];
            $crate::mlkem::encrypt_shared_u::<K, DU>(rho, r_coins, &mut u_out);
            u_out
        }

        #[doc = concat!("Compute one `32 d_v`-byte per-slot carrier `v_j = Compress_dv(t_j^T r + e_{v,j} + Decompress_1(m))` reusing `r_coins`.")]
        pub fn encrypt_shared_v(
            t_bytes: &[u8; PK_T_BYTES],
            r_coins: &[u8; 32],
            ev_coins: &[u8; 32],
            message: &[u8; 32],
        ) -> Result<[u8; CT_V_BYTES], $Error> {
            let mut v_out = [0u8; CT_V_BYTES];
            $crate::mlkem::encrypt_shared_v::<K, DV>(t_bytes, r_coins, ev_coins, message, &mut v_out)?;
            Ok(v_out)
        }

        /// Most seats of an `eph_root` tree.
        pub const WIBE_EPH_MAX_SEATS: usize = $crate::mlkem::WIBE_EPH_MAX_SEATS;

        /// Leaf digest of an `eph_root` tree (`TurboSHAKE256_0x1F("DRG/WIBE/EPH-LEAF/v1" || u32_le(j) || ek_j)`).
        pub fn wibe_eph_leaf_digest(seat_idx: usize, ek_eph: &[u8; EK_BYTES]) -> [u8; 32] {
            $crate::mlkem::wibe_eph_leaf_digest(seat_idx, ek_eph)
        }

        /// Inner node digest of an `eph_root` tree (`TurboSHAKE256_0x1F("DRG/WIBE/EPH-NODE/v1" || left || right)`).
        pub fn wibe_eph_node_digest(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
            $crate::mlkem::wibe_eph_node_digest(left, right)
        }

        /// Whether `(seat_idx, ek_eph)` opens to `eph_root` in a tree of `n_seats` leaves; see
        /// [`crate::mlkem::verify_wibe_eph_merkle_proof`].
        pub fn verify_wibe_eph_merkle_proof(
            eph_root: &[u8; 32],
            seat_idx: usize,
            n_seats: usize,
            ek_eph: &[u8; EK_BYTES],
            merkle_path: &[[u8; 32]],
        ) -> bool {
            $crate::mlkem::verify_wibe_eph_merkle_proof(eph_root, seat_idx, n_seats, ek_eph, merkle_path)
        }

        #[doc = concat!("FIPS 203 §7.2 encapsulation key modulus check: every one of the `256 k` 12-bit coefficients of an ", $name, " key is `< 3329`.")]
        pub fn validate_ek(ek: &[u8; EK_BYTES]) -> Result<(), $Error> {
            $crate::mlkem::validate_ek::<K>(ek)
        }

        #[doc = concat!("FIPS 203 ", $name, " decapsulation key (secret parts zeroized on drop).")]
        pub struct $Key {
            core: $crate::mlkem::DecapsCore<K>,
            ek: [u8; EK_BYTES],
        }

        impl $Key {
            #[doc = concat!("Deterministic FIPS 203 ", $name, " key generation (`ML-KEM.KeyGen_internal`) from the `(d, z)` seeds.")]
            pub fn keygen_from_seed(d: &[u8; 32], z: &[u8; 32]) -> Self {
                let mut ek = [0u8; EK_BYTES];
                let core = $crate::mlkem::DecapsCore::<K>::keygen(d, z, &mut ek);
                Self { core, ek }
            }

            #[doc = concat!("Generate a fresh ", $name, " key pair from a cryptographically secure RNG.")]
            #[cfg(feature = "std")]
            pub fn from_rng<R: rand::RngCore + rand::CryptoRng>(rng: &mut R) -> Self {
                let mut d = Zeroizing::new([0u8; 32]);
                let mut z = Zeroizing::new([0u8; 32]);
                rng.fill_bytes(&mut d[..]);
                rng.fill_bytes(&mut z[..]);
                Self::keygen_from_seed(&d, &z)
            }

            #[doc = concat!("Generate a fresh ", $name, " key pair from the OS CSPRNG.")]
            #[cfg(feature = "std")]
            pub fn generate() -> Self {
                Self::from_rng(&mut rand::rngs::OsRng)
            }

            #[doc = concat!("Parse a FIPS 203 ", $name, " decapsulation key `dk = ByteEncode_12(s_hat) || ek || H(ek) || z`, refusing one that fails the §7.3 hash check or embeds a non-canonical `ek`.")]
            pub fn from_bytes(dk: &[u8; DK_BYTES]) -> Result<Self, $Error> {
                let mut ek = [0u8; EK_BYTES];
                let core = $crate::mlkem::DecapsCore::<K>::from_bytes(dk, &mut ek)?;
                Ok(Self { core, ek })
            }

            #[doc = concat!("The FIPS 203 ", $name, " decapsulation key encoding (zeroized when dropped).")]
            pub fn to_bytes(&self) -> Zeroizing<[u8; DK_BYTES]> {
                let mut out = Zeroizing::new([0u8; DK_BYTES]);
                self.core.to_bytes(&self.ek, &mut out[..]);
                out
            }

            #[doc = concat!("The ", $name, " encapsulation key.")]
            #[inline]
            pub fn encapsulation_key(&self) -> &[u8; EK_BYTES] {
                &self.ek
            }

            /// BLAKE3 digest of the encapsulation key (the hash identity and transport layers pin).
            pub fn encapsulation_key_hash(&self) -> [u8; 32] {
                *blake3::hash(&self.ek).as_bytes()
            }

            #[doc = concat!("FIPS 203 ", $name, " decapsulation with constant-time full-length ciphertext comparison and implicit rejection: a ciphertext that does not re-encrypt bit-for-bit yields `J(z || c)`. Never fails for a key built by this type (its `ek` is canonical by construction).")]
            pub fn decapsulate(&self, ct: &[u8; CT_BYTES]) -> Result<[u8; SHARED_SECRET_BYTES], $Error> {
                let mut scratch = [0u8; CT_BYTES];
                Ok(self.core.decapsulate::<DU, DV>(ct, &mut scratch))
            }
        }

        #[doc = concat!("Deterministic FIPS 203 ", $name, " encapsulation (`ML-KEM.Encaps_internal`) given 32-byte randomness `m`.")]
        pub fn encapsulate_deterministic(
            ek: &[u8; EK_BYTES],
            m: &[u8; 32],
        ) -> Result<([u8; CT_BYTES], [u8; SHARED_SECRET_BYTES]), $Error> {
            let mut ct = [0u8; CT_BYTES];
            let ss = $crate::mlkem::encapsulate_deterministic::<K, DU, DV>(ek, m, &mut ct)?;
            Ok((ct, ss))
        }

        #[doc = concat!("Randomized FIPS 203 ", $name, " encapsulation using a cryptographically secure RNG.")]
        #[cfg(feature = "std")]
        pub fn encapsulate_with_rng<R: rand::RngCore + rand::CryptoRng>(
            ek: &[u8; EK_BYTES],
            rng: &mut R,
        ) -> Result<([u8; CT_BYTES], [u8; SHARED_SECRET_BYTES]), $Error> {
            let mut m = [0u8; 32];
            rng.fill_bytes(&mut m);
            let res = encapsulate_deterministic(ek, &m);
            zeroize::Zeroize::zeroize(&mut m);
            res
        }

        #[doc = concat!("Randomized FIPS 203 ", $name, " encapsulation using the OS CSPRNG.")]
        #[cfg(feature = "std")]
        pub fn encapsulate(ek: &[u8; EK_BYTES]) -> Result<([u8; CT_BYTES], [u8; SHARED_SECRET_BYTES]), $Error> {
            encapsulate_with_rng(ek, &mut rand::rngs::OsRng)
        }
    };
}

pub(crate) use mlkem_parameter_set;

// ---------------------------------------------------------------------------------------------
// Additively shared decapsulation keys, and arithmetic on the key space (multi-party use).
// ---------------------------------------------------------------------------------------------
// They return owned key encodings, so they need `alloc`.

#[cfg(feature = "alloc")]
use alloc::{vec, vec::Vec};

/// One party's additive share `s_hat_i` of a decapsulation key `s_hat = sum_i s_hat_i` of rank `K`
/// (`eta_1 = 2`: ML-KEM-768 and ML-KEM-1024), for parties that generate a key together and
/// decapsulate together without any of them holding `s_hat`.
///
/// Each party samples its own `(s_i, e_i)` from the FIPS 203 distribution and publishes
/// `t_hat_i = A_hat s_hat_i + e_hat_i`; the joint key is `t_hat = sum_i t_hat_i`
/// ([`combine_encapsulation_key`]), an ordinary encapsulation key that any ML-KEM peer can use.
/// What the other parties see of party `i` is an MLWE sample with the standard parameters. The
/// joint secret and error are sums of `n` centred binomials, so the decryption noise is wider than
/// FIPS 203's: the probability that an honestly made ciphertext rounds to the wrong message is
/// below `2^-83` for two parties, `2^-55` for three and `2^-32` for five at rank 3 (against
/// `2^-164` for one), and grows with `n`. Use this for single-use keys where a failure is a retry.
#[cfg(feature = "alloc")]
pub struct AdditiveKeyShare<const K: usize> {
    /// `s_hat_i` in the NTT domain.
    s: [Poly; K],
}

#[cfg(feature = "alloc")]
impl<const K: usize> Drop for AdditiveKeyShare<K> {
    fn drop(&mut self) {
        for p in self.s.iter_mut() {
            p.zeroize();
        }
    }
}

#[cfg(feature = "alloc")]
impl<const K: usize> AdditiveKeyShare<K> {
    /// Sample this party's `(s_i, e_i)` from the secret seed `sigma` under the public matrix seed
    /// `rho`; returns the share and `ByteEncode_12(A_hat s_hat_i + e_hat_i)` (`384 K` bytes).
    pub fn generate(rho: &[u8; 32], sigma: &[u8; 32]) -> (Self, Vec<u8>) {
        let s: [Poly; K] = core::array::from_fn(|i| sample_cbd2_ntt(sigma, i as u8));
        let mut public = vec![0u8; POLY_BYTES * K];
        for i in 0..K {
            let mut t = sample_cbd2_ntt(sigma, (K + i) as u8);
            for (j, sj) in s.iter().enumerate() {
                accumulate(&mut t, &sample_matrix(rho, i, j), sj);
            }
            pack12(&t, &mut public[POLY_BYTES * i..POLY_BYTES * (i + 1)]);
        }
        (Self { s }, public)
    }

    /// This party's additive share modulo `q` of `w = v' - NTT^{-1}(s_hat^T ∘ NTT(u'))`, the
    /// polynomial whose rounding `Compress_1` is the encapsulated message: its
    /// `-NTT^{-1}(s_hat_i^T ∘ NTT(u'))`, plus `v'` for the one party with `holds_v`. Linear in the
    /// share, so it needs no interaction. `None` if `ct` is not `32 (DU K + DV)` bytes.
    ///
    /// The shares must never be opened: `w` itself reveals the noise and with it the key. Round
    /// them inside a multi-party computation.
    pub fn decapsulation_share<const DU: usize, const DV: usize>(&self, ct: &[u8], holds_v: bool) -> Option<[u16; 256]> {
        if ct.len() != 32 * (DU * K + DV) {
            return None;
        }
        let u_bytes = 32 * DU;
        let mut dot = Poly::zero();
        for (i, si) in self.s.iter().enumerate() {
            let mut u = unpack_decompressed::<DU>(&ct[u_bytes * i..u_bytes * (i + 1)]);
            ntt(&mut u);
            accumulate(&mut dot, si, &u);
        }
        inv_ntt(&mut dot);
        let v = if holds_v { unpack_decompressed::<DV>(&ct[u_bytes * K..]) } else { Poly::zero() };
        Some(core::array::from_fn(|i| fq_sub(v.0[i], dot.0[i])))
    }
}

/// The joint encapsulation key `ByteEncode_12(sum_i t_hat_i) || rho` of the parties' public
/// shares ([`AdditiveKeyShare::generate`]). Rejects empty share lists, non-canonical coefficients,
/// and all-zero cancelling aggregates (`MlKemError::InvalidKey`). Callers MUST commit to every
/// party's public share before opening to prevent adaptive rogue-key cancellation.
#[cfg(feature = "alloc")]
pub fn combine_encapsulation_key<const K: usize>(rho: &[u8; 32], shares: &[&[u8]]) -> Result<Vec<u8>, MlKemError> {
    if shares.is_empty() {
        return Err(MlKemError::InvalidKey);
    }
    let mut sum: [Poly; K] = core::array::from_fn(|_| Poly::zero());
    for share in shares {
        if share.len() != POLY_BYTES * K {
            return Err(MlKemError::InvalidKey);
        }
        for (i, acc) in sum.iter_mut().enumerate() {
            let t = unpack12_checked(&share[POLY_BYTES * i..POLY_BYTES * (i + 1)]).ok_or(MlKemError::InvalidKey)?;
            for (a, &b) in acc.0.iter_mut().zip(t.0.iter()) {
                *a = fq_add(*a, b);
            }
        }
    }
    let mut non_zero = 0u16;
    for t in &sum {
        for &c in &t.0 {
            non_zero |= c;
        }
    }
    if non_zero == 0 {
        return Err(MlKemError::InvalidKey);
    }
    let mut ek = vec![0u8; POLY_BYTES * K + 32];
    for (i, t) in sum.iter().enumerate() {
        pack12(t, &mut ek[POLY_BYTES * i..POLY_BYTES * (i + 1)]);
    }
    ek[POLY_BYTES * K..].copy_from_slice(rho);
    Ok(ek)
}

/// A uniform element of `R_q^K` in the NTT domain, expanded from `seed` with `SHAKE128` as
/// `SampleNTT` expands a matrix entry (the column byte `0xFF` is never a matrix index).
#[cfg(feature = "alloc")]
fn uniform_vector<const K: usize>(seed: &[u8; 32]) -> [Poly; K] {
    core::array::from_fn(|i| sample_matrix(seed, i, 0xFF))
}

/// The encapsulation key `(t_hat ± U(seed), rho)` for `ek = (t_hat, rho)`, where `U(seed)` is a
/// uniform element of `R_q^K` expanded from `seed`: the group operation of the key space that
/// oblivious transfer from a key encapsulation mechanism needs (Masny-Rindal). Public data only.
#[cfg(feature = "alloc")]
pub fn offset_encapsulation_key<const K: usize>(ek: &[u8], seed: &[u8; 32], subtract: bool) -> Result<Vec<u8>, MlKemError> {
    if ek.len() != POLY_BYTES * K + 32 {
        return Err(MlKemError::InvalidKey);
    }
    let offset = uniform_vector::<K>(seed);
    let mut out = ek.to_vec();
    for (i, o) in offset.iter().enumerate() {
        let mut t = unpack12_checked(&ek[POLY_BYTES * i..POLY_BYTES * (i + 1)]).ok_or(MlKemError::InvalidKey)?;
        for (a, &b) in t.0.iter_mut().zip(o.0.iter()) {
            *a = if subtract { fq_sub(*a, b) } else { fq_add(*a, b) };
        }
        pack12(&t, &mut out[POLY_BYTES * i..POLY_BYTES * (i + 1)]);
    }
    Ok(out)
}

/// A uniform element of the key space with matrix seed `rho`: `(U(seed), rho)`. Nobody knows a
/// decapsulation key for it.
#[cfg(feature = "alloc")]
pub fn uniform_encapsulation_key<const K: usize>(rho: &[u8; 32], seed: &[u8; 32]) -> Vec<u8> {
    let mut ek = vec![0u8; POLY_BYTES * K + 32];
    for (i, t) in uniform_vector::<K>(seed).iter().enumerate() {
        pack12(t, &mut ek[POLY_BYTES * i..POLY_BYTES * (i + 1)]);
    }
    ek[POLY_BYTES * K..].copy_from_slice(rho);
    ek
}

// ---------------------------------------------------------------------------------------------
// Shared-matrix multi-recipient K-PKE (`DRGRABE1` zero-PKG policy slots, `no_std` compatible).
// ---------------------------------------------------------------------------------------------

/// FIPS 203 §7.2 modulus check on a shared-matrix `t_hat` encoding (`384 K` bytes).
pub(crate) fn validate_shared_t<const K: usize>(t_bytes: &[u8]) -> Result<(), MlKemError> {
    debug_assert_eq!(t_bytes.len(), POLY_BYTES * K);
    for i in 0..K {
        unpack12_checked(&t_bytes[i * POLY_BYTES..(i + 1) * POLY_BYTES])
            .ok_or(MlKemError::InvalidKey)?;
    }
    Ok(())
}

/// Secret half `s_hat` of a self-custodied shared-matrix role key (zeroized on drop).
pub(crate) struct SharedRoleCore<const K: usize> {
    s: [Poly; K],
}

impl<const K: usize> Drop for SharedRoleCore<K> {
    fn drop(&mut self) {
        for p in self.s.iter_mut() {
            p.zeroize();
        }
    }
}

impl<const K: usize> SharedRoleCore<K> {
    /// Generate `(s_hat, t_hat = A_hat(rho) s_hat + e_hat)` from public matrix seed `rho` and
    /// secret seed `sigma`, packing `t_hat` into `public_t` (`384 K` bytes).
    pub(crate) fn keygen(rho: &[u8; 32], sigma: &[u8; 32], public_t: &mut [u8]) -> Self {
        debug_assert_eq!(public_t.len(), POLY_BYTES * K);
        let s: [Poly; K] = core::array::from_fn(|i| sample_cbd2_ntt(sigma, i as u8));
        for i in 0..K {
            let mut t = sample_cbd2_ntt(sigma, (K + i) as u8);
            for (j, sj) in s.iter().enumerate() {
                accumulate(&mut t, &sample_matrix(rho, i, j), sj);
            }
            pack12(&t, &mut public_t[POLY_BYTES * i..POLY_BYTES * (i + 1)]);
        }
        Self { s }
    }

    /// Recover 32-byte message `m = Compress_1(Decompress_dv(v) - s^T Decompress_du(u))`.
    pub(crate) fn decrypt_slot<const DU: usize, const DV: usize>(
        &self,
        u_bytes: &[u8],
        v_bytes: &[u8],
    ) -> [u8; 32] {
        debug_assert_eq!(u_bytes.len(), 32 * DU * K);
        debug_assert_eq!(v_bytes.len(), 32 * DV);
        let u_stride = 32 * DU;
        let mut dot = Poly::zero();
        for (i, si) in self.s.iter().enumerate() {
            let mut u = unpack_decompressed::<DU>(&u_bytes[u_stride * i..u_stride * (i + 1)]);
            ntt(&mut u);
            accumulate(&mut dot, si, &u);
        }
        inv_ntt(&mut dot);
        let mut w = unpack_decompressed::<DV>(v_bytes);
        for (wc, &dc) in w.0.iter_mut().zip(dot.0.iter()) {
            *wc = fq_sub(*wc, dc);
        }
        let mut m = [0u8; 32];
        pack_compressed::<1>(&w, &mut m);
        m
    }
}

/// Shared-matrix K-PKE encryption state, zeroized on drop: samples `y` in the NTT domain once and
/// reuses it across the shared header `U` and every policy slot `v_j`.
pub(crate) struct SharedMatrixEncapsSession<const K: usize> {
    y: [Poly; K],
}

impl<const K: usize> Drop for SharedMatrixEncapsSession<K> {
    fn drop(&mut self) {
        for p in self.y.iter_mut() {
            p.zeroize();
        }
    }
}

impl<const K: usize> SharedMatrixEncapsSession<K> {
    /// Sample ephemeral `y` in NTT form once and write the compressed header `U` into `u_out`.
    pub(crate) fn new<const DU: usize>(
        rho: &[u8; 32],
        r_coins: &[u8; 32],
        u_out: &mut [u8],
    ) -> Self {
        debug_assert_eq!(u_out.len(), 32 * DU * K);
        let y: [Poly; K] = core::array::from_fn(|i| sample_cbd2_ntt(r_coins, i as u8));
        let u_stride = 32 * DU;
        for i in 0..K {
            let mut u = Poly::zero();
            for (j, yj) in y.iter().enumerate() {
                accumulate(&mut u, &sample_matrix(rho, j, i), yj);
            }
            inv_ntt(&mut u);
            let e1 = sample_cbd2(r_coins, (K + i) as u8);
            for (uc, &ec) in u.0.iter_mut().zip(e1.0.iter()) {
                *uc = fq_add(*uc, ec);
            }
            pack_compressed::<DU>(&u, &mut u_out[u_stride * i..u_stride * (i + 1)]);
        }
        Self { y }
    }

    /// Compute one `32 DV`-byte slot carrier `v_j = Compress_dv(t_j^T r + e_{v,j} + Decompress_1(m))`
    /// reusing the already-sampled NTT vector `self.y`.
    pub(crate) fn encrypt_slot<const DV: usize>(
        &self,
        t_bytes: &[u8],
        ev_coins: &[u8; 32],
        message: &[u8; 32],
        v_out: &mut [u8],
    ) -> Result<(), MlKemError> {
        debug_assert_eq!(t_bytes.len(), POLY_BYTES * K);
        debug_assert_eq!(v_out.len(), 32 * DV);
        let mut v = Poly::zero();
        for i in 0..K {
            let t = unpack12_checked(&t_bytes[i * POLY_BYTES..(i + 1) * POLY_BYTES])
                .ok_or(MlKemError::InvalidKey)?;
            accumulate(&mut v, &t, &self.y[i]);
        }
        inv_ntt(&mut v);
        let e2 = sample_cbd2(ev_coins, 0);
        let m = unpack_decompressed::<1>(message);
        for idx in 0..256 {
            v.0[idx] = fq_add(v.0[idx], fq_add(e2.0[idx], m.0[idx]));
        }
        pack_compressed::<DV>(&v, v_out);
        Ok(())
    }
}

/// Compute the shared compressed ciphertext header `U = Compress_du(A(rho)^T r + e_u)` once for
/// all slots under shared matrix seed `rho` and encryption randomness `r_coins`.
pub(crate) fn encrypt_shared_u<const K: usize, const DU: usize>(
    rho: &[u8; 32],
    r_coins: &[u8; 32],
    u_out: &mut [u8],
) {
    let _session = SharedMatrixEncapsSession::<K>::new::<DU>(rho, r_coins, u_out);
}

/// Compute one `32 DV`-byte slot carrier `v_j = Compress_dv(t_j^T r + e_{v,j} + Decompress_1(m))`
/// reusing `r_coins` with independent slot noise `ev_coins`.
pub(crate) fn encrypt_shared_v<const K: usize, const DV: usize>(
    t_bytes: &[u8],
    r_coins: &[u8; 32],
    ev_coins: &[u8; 32],
    message: &[u8; 32],
    v_out: &mut [u8],
) -> Result<(), MlKemError> {
    let session = SharedMatrixEncapsSession::<K> {
        y: core::array::from_fn(|i| sample_cbd2_ntt(r_coins, i as u8)),
    };
    session.encrypt_slot::<DV>(t_bytes, ev_coins, message, v_out)
}

// ---------------------------------------------------------------------------------------------
// Merkle tree over a cohort's one-time encapsulation keys (`eph_root`).
// ---------------------------------------------------------------------------------------------

/// RFC 9861 `TurboSHAKE256` domain byte (`0x1F`) used by `eph_root` trees.
const WIBE_EPH_TURBOSHAKE_DOMAIN: u8 = 0x1F;
/// Most seats of an `eph_root` tree.
pub const WIBE_EPH_MAX_SEATS: usize = 64;

/// Leaf digest of an `eph_root` tree:
/// `TurboSHAKE256_0x1F("DRG/WIBE/EPH-LEAF/v1" || u32_le(seat_idx) || ek_eph)`.
/// Panics unless `seat_idx < WIBE_EPH_MAX_SEATS`.
pub fn wibe_eph_leaf_digest(seat_idx: usize, ek_eph: &[u8]) -> [u8; 32] {
    assert!(seat_idx < WIBE_EPH_MAX_SEATS, "seat {seat_idx} of at most {WIBE_EPH_MAX_SEATS}");
    let mut h = TurboShake256::new(WIBE_EPH_TURBOSHAKE_DOMAIN);
    h.absorb(b"DRG/WIBE/EPH-LEAF/v1");
    h.absorb_u32(seat_idx as u32);
    h.absorb(ek_eph);
    let mut out = [0u8; 32];
    h.squeeze(&mut out);
    out
}

/// Inner node digest of an `eph_root` tree:
/// `TurboSHAKE256_0x1F("DRG/WIBE/EPH-NODE/v1" || left || right)`.
pub fn wibe_eph_node_digest(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut h = TurboShake256::new(WIBE_EPH_TURBOSHAKE_DOMAIN);
    h.absorb(b"DRG/WIBE/EPH-NODE/v1");
    h.absorb(left);
    h.absorb(right);
    let mut out = [0u8; 32];
    h.squeeze(&mut out);
    out
}

/// Whether `(seat_idx, ek_eph)` opens to `eph_root` in a tree of `n_seats` leaves padded to a power of
/// two. Refuses `n_seats` outside `1..=WIBE_EPH_MAX_SEATS`, `seat_idx >= n_seats` and a path of another
/// depth.
pub fn verify_wibe_eph_merkle_proof(
    eph_root: &[u8; 32],
    seat_idx: usize,
    n_seats: usize,
    ek_eph: &[u8],
    merkle_path: &[[u8; 32]],
) -> bool {
    if n_seats == 0 || n_seats > WIBE_EPH_MAX_SEATS || seat_idx >= n_seats {
        return false;
    }
    let Some(width) = n_seats.checked_next_power_of_two() else {
        return false;
    };
    let expected_depth = width.trailing_zeros() as usize;
    if merkle_path.len() != expected_depth {
        return false;
    }
    let mut acc = wibe_eph_leaf_digest(seat_idx, ek_eph);
    let mut idx = seat_idx;
    for sib in merkle_path {
        acc = if (idx & 1) == 0 {
            wibe_eph_node_digest(&acc, sib)
        } else {
            wibe_eph_node_digest(sib, &acc)
        };
        idx >>= 1;
    }
    bool::from(acc.ct_eq(eph_root))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mlkem1024;

    #[test]
    fn shared_matrix_encaps_context_matches_single_slot_encrypt_bit_for_bit() {
        let rho = [0x17u8; 32];
        let r_coins = [0x29u8; 32];
        let message = [0xA5u8; 32];
        let ctx = mlkem1024::begin_shared_encryption(&rho, &r_coins);
        assert_eq!(*ctx.shared_u(), mlkem1024::encrypt_shared_u(&rho, &r_coins));
        for slot in 0..12u8 {
            let role = mlkem1024::SharedMatrixRoleKey::keygen_with_shared_rho(&rho, &[0x40 + slot; 32]);
            let ev_coins = [0x80 + slot; 32];
            let v_cached = ctx.encrypt_slot(role.public_t(), &ev_coins, &message).unwrap();
            let v_direct = mlkem1024::encrypt_shared_v(role.public_t(), &r_coins, &ev_coins, &message).unwrap();
            assert_eq!(v_cached, v_direct);
            assert_eq!(role.decrypt_slot(ctx.shared_u(), &v_cached), message);
        }
    }

    #[test]
    fn combine_encapsulation_key_rejects_empty_and_zero_aggregate() {
        let rho = [0x11u8; 32];
        assert_eq!(combine_encapsulation_key::<4>(&rho, &[]), Err(MlKemError::InvalidKey));
        let zero_share = vec![0u8; POLY_BYTES * 4];
        assert_eq!(
            combine_encapsulation_key::<4>(&rho, &[zero_share.as_slice()]),
            Err(MlKemError::InvalidKey)
        );
        // Two shares that cancel to zero are refused too.
        let (_, share_a) = AdditiveKeyShare::<4>::generate(&rho, &[0x21u8; 32]);
        let mut neg_a = vec![0u8; POLY_BYTES * 4];
        for i in 0..4 {
            let t = unpack12_checked(&share_a[POLY_BYTES * i..POLY_BYTES * (i + 1)]).unwrap();
            let mut neg = Poly::zero();
            for j in 0..256 {
                neg.0[j] = if t.0[j] == 0 { 0 } else { Q - t.0[j] };
            }
            pack12(&neg, &mut neg_a[POLY_BYTES * i..POLY_BYTES * (i + 1)]);
        }
        assert_eq!(
            combine_encapsulation_key::<4>(&rho, &[share_a.as_slice(), neg_a.as_slice()]),
            Err(MlKemError::InvalidKey)
        );
    }

    #[test]
    fn wibe_eph_merkle_verifier_enforces_seat_caps_without_overflow() {
        let root = [0x33u8; 32];
        let ek = [0x44u8; mlkem1024::EK_BYTES];
        assert!(!mlkem1024::verify_wibe_eph_merkle_proof(&root, 0, 0, &ek, &[]));
        assert!(!mlkem1024::verify_wibe_eph_merkle_proof(&root, 0, usize::MAX, &ek, &[]));
        assert!(!mlkem1024::verify_wibe_eph_merkle_proof(&root, 0, WIBE_EPH_MAX_SEATS + 1, &ek, &[]));
        assert!(!mlkem1024::verify_wibe_eph_merkle_proof(&root, 3, 3, &ek, &[[0u8; 32]; 2]));
        let single_root = mlkem1024::wibe_eph_leaf_digest(0, &ek);
        assert!(mlkem1024::verify_wibe_eph_merkle_proof(&single_root, 0, 1, &ek, &[]));
    }

    #[test]
    #[should_panic(expected = "seat 4294967296 of at most 64")]
    fn wibe_eph_leaf_of_a_seat_past_the_cap_has_no_digest() {
        mlkem1024::wibe_eph_leaf_digest(1 << 32, &[0x44; mlkem1024::EK_BYTES]);
    }
}
