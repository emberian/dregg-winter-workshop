// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure-Rust, constant-time, `#![forbid(unsafe_code)]` FIPS 203 ML-KEM-768
//! with canonical residues throughout the NTT and automatic secret zeroization.

use sha3::digest::{Digest, ExtendableOutput, Update, XofReader};
use sha3::{Sha3_256, Sha3_512, Shake128, Shake256};
use subtle::{ConditionallySelectable, ConstantTimeEq};
use zeroize::Zeroize;

use crate::error::IdError;

const Q: u16 = 3329;

/// Length of an ML-KEM-768 encapsulation (public) key in bytes.
pub const EK_BYTES: usize = 1184;
/// Length of an ML-KEM-768 ciphertext in bytes.
pub const CT_BYTES: usize = 1088;
/// Length of an ML-KEM-768 shared secret in bytes.
pub const SHARED_SECRET_BYTES: usize = 32;
/// Length of the ML-KEM-768 keygen seed `(d || z)` in bytes.
pub const SEED_BYTES: usize = 64;

/// Zeroizing 256-coefficient polynomial over `Z_3329`.
#[derive(Clone)]
struct Poly([u16; 256]);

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

type Vector = [Poly; 3];

/// Constant-time Barrett reduction modulo `3329` for `z < 3329 * 3329`.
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

#[inline(always)]
fn ct_compress<const D: u32>(x: u16) -> u16 {
    let num = ((x as u64) << D).wrapping_add(1664);
    let q = num.wrapping_mul(20_642_679) >> 36;
    (q as u16) & ((1u16 << D) - 1)
}

#[inline(always)]
fn ct_decompress<const D: u32>(y: u16) -> u16 {
    let num = (y as u32)
        .wrapping_mul(3329)
        .wrapping_add(1u32 << (D - 1));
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
            let mut j = 0usize;
            while j < len {
                let a = p.0[start + j];
                let b = p.0[start + len + j];
                let t = fq_mul(zeta, b);
                p.0[start + len + j] = fq_sub(a, t);
                p.0[start + j] = fq_add(a, t);
                j += 1;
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
            let mut j = 0usize;
            while j < len {
                let a = p.0[start + j];
                let b = p.0[start + len + j];
                let diff = fq_sub(b, a);
                p.0[start + j] = fq_add(a, b);
                p.0[start + len + j] = fq_mul(zeta, diff);
                j += 1;
            }
            start += 2 * len;
        }
        shift += 1;
    }
    let mut i = 0usize;
    while i < 256 {
        p.0[i] = fq_mul(p.0[i], 3303);
        i += 1;
    }
}

fn accumulate(out: &mut Poly, a: &Poly, b: &Poly) {
    let mut i = 0usize;
    while i < 128 {
        let root = ZETAS[64 + (i >> 1)];
        let gamma = if (i & 1) == 0 { root } else { Q - root };
        let j = 2 * i;
        let p0 = fq_add(
            fq_mul(a.0[j], b.0[j]),
            fq_mul(fq_mul(a.0[j + 1], b.0[j + 1]), gamma),
        );
        let p1 = fq_add(fq_mul(a.0[j], b.0[j + 1]), fq_mul(a.0[j + 1], b.0[j]));
        out.0[j] = fq_add(out.0[j], p0);
        out.0[j + 1] = fq_add(out.0[j + 1], p1);
        i += 1;
    }
}

fn sample_matrix(rho: &[u8], row: usize, col: usize) -> Poly {
    let mut xof = Shake128::default();
    xof.update(rho);
    xof.update(&[col as u8, row as u8]);
    let mut reader = xof.finalize_xof();

    let mut out = Poly::zero();
    let mut pos = 0usize;
    while pos < 256 {
        let mut triple = [0u8; 3];
        XofReader::read(&mut reader, &mut triple);
        let a = triple[0] as u16;
        let b = triple[1] as u16;
        let c = triple[2] as u16;
        let d0 = a | ((b & 0x0f) << 8);
        let d1 = (b >> 4) | (c << 4);
        if d0 < Q {
            out.0[pos] = d0;
            pos += 1;
        }
        if d1 < Q && pos < 256 {
            out.0[pos] = d1;
            pos += 1;
        }
    }
    out
}

fn sample_cbd2(seed: &[u8], nonce: u8) -> Poly {
    let mut xof = Shake256::default();
    xof.update(seed);
    xof.update(&[nonce]);
    let mut bytes = [0u8; 128];
    XofReader::read(&mut xof.finalize_xof(), &mut bytes);

    let mut out = Poly::zero();
    let mut i = 0usize;
    while i < 256 {
        let x = bytes[i >> 1] >> ((i & 1) * 4);
        let a = ((x & 1) + ((x >> 1) & 1)) as u16;
        let b = (((x >> 2) & 1) + ((x >> 3) & 1)) as u16;
        out.0[i] = fq_sub(a, b);
        i += 1;
    }
    bytes.zeroize();
    out
}

fn sample_cbd2_ntt(seed: &[u8], nonce: u8) -> Poly {
    let mut p = sample_cbd2(seed, nonce);
    ntt(&mut p);
    p
}

fn pack<const D: usize>(p: &Poly, out: &mut [u8], encode: fn(u16) -> u16) {
    out.fill(0);
    let mut i = 0usize;
    while i < 256 {
        let x = encode(p.0[i]);
        let mut bit = 0usize;
        while bit < D {
            let j = i * D + bit;
            out[j >> 3] |= (((x >> bit) & 1) as u8) << (j & 7);
            bit += 1;
        }
        i += 1;
    }
}

fn unpack<const D: usize>(input: &[u8], decode: fn(u16) -> u16) -> Poly {
    let mut out = Poly::zero();
    let mut i = 0usize;
    while i < 256 {
        let mut x = 0u16;
        let mut bit = 0usize;
        while bit < D {
            let j = i * D + bit;
            x |= (((input[j >> 3] >> (j & 7)) & 1) as u16) << bit;
            bit += 1;
        }
        out.0[i] = decode(x);
        i += 1;
    }
    out
}

#[inline]
fn sha3_256(data: &[u8]) -> [u8; 32] {
    let mut h = Sha3_256::new();
    Digest::update(&mut h, data);
    let out = h.finalize();
    let mut res = [0u8; 32];
    res.copy_from_slice(&out);
    res
}

#[inline]
fn sha3_512_parts(parts: &[&[u8]]) -> [u8; 64] {
    let mut h = Sha3_512::new();
    for p in parts {
        Digest::update(&mut h, p);
    }
    let out = h.finalize();
    let mut res = [0u8; 64];
    res.copy_from_slice(&out);
    res
}

#[inline]
fn shake256_32_parts(parts: &[&[u8]]) -> [u8; 32] {
    let mut xof = Shake256::default();
    for p in parts {
        xof.update(p);
    }
    let mut out = [0u8; 32];
    XofReader::read(&mut xof.finalize_xof(), &mut out);
    out
}

/// FIPS 203 §7.2 encapsulation key modulus check: verifies all 768 12-bit coefficients are `< 3329`.
pub fn validate_ek(ek: &[u8; EK_BYTES]) -> Result<(), IdError> {
    for i in 0..3 {
        let t = unpack::<12>(&ek[i * 384..(i + 1) * 384], core::convert::identity);
        if t.0.iter().any(|&x| x >= Q) {
            return Err(IdError::InvalidMlKemKey);
        }
    }
    Ok(())
}

fn kpke_encrypt(
    ek: &[u8; EK_BYTES],
    message: &[u8; 32],
    coins: &[u8],
) -> Result<[u8; CT_BYTES], IdError> {
    let rho = &ek[1152..];
    let y: Vector = [
        sample_cbd2_ntt(coins, 0),
        sample_cbd2_ntt(coins, 1),
        sample_cbd2_ntt(coins, 2),
    ];
    let mut ct = [0u8; CT_BYTES];
    let mut v = Poly::zero();

    for i in 0..3 {
        let t = unpack::<12>(&ek[i * 384..(i + 1) * 384], core::convert::identity);
        if t.0.iter().any(|&x| x >= Q) {
            return Err(IdError::InvalidMlKemKey);
        }
        accumulate(&mut v, &t, &y[i]);

        let mut u = Poly::zero();
        for (j, yj) in y.iter().enumerate() {
            accumulate(&mut u, &sample_matrix(rho, j, i), yj);
        }
        inv_ntt(&mut u);
        let e = sample_cbd2(coins, (i + 3) as u8);
        for idx in 0..256 {
            u.0[idx] = fq_add(u.0[idx], e.0[idx]);
        }
        pack::<10>(&u, &mut ct[320 * i..320 * (i + 1)], ct_compress::<10>);
    }

    inv_ntt(&mut v);
    let e2 = sample_cbd2(coins, 6);
    let m = unpack::<1>(message, ct_decompress::<1>);
    for idx in 0..256 {
        v.0[idx] = fq_add(v.0[idx], fq_add(e2.0[idx], m.0[idx]));
    }
    pack::<4>(&v, &mut ct[960..], ct_compress::<4>);
    Ok(ct)
}

/// FIPS 203 ML-KEM-768 decapsulation key (automatically zeroized on drop).
pub struct MlKem768DecapsKey {
    s: Vector,
    ek: [u8; EK_BYTES],
    ek_hash_sha3: [u8; 32],
    z: [u8; 32],
}

impl Drop for MlKem768DecapsKey {
    fn drop(&mut self) {
        self.s[0].zeroize();
        self.s[1].zeroize();
        self.s[2].zeroize();
        self.z.zeroize();
    }
}

impl MlKem768DecapsKey {
    /// Deterministic FIPS 203 ML-KEM-768 key generation from `(d, z)` seeds.
    pub fn keygen_from_seed(d: &[u8; 32], z: &[u8; 32]) -> Self {
        let mut seeds = sha3_512_parts(&[d, &[3u8]]);
        let (rho, sigma) = seeds.split_at(32);
        let s: Vector = [
            sample_cbd2_ntt(sigma, 0),
            sample_cbd2_ntt(sigma, 1),
            sample_cbd2_ntt(sigma, 2),
        ];

        let mut ek = [0u8; EK_BYTES];
        for i in 0..3 {
            let mut t = sample_cbd2_ntt(sigma, (i + 3) as u8);
            for (j, sj) in s.iter().enumerate() {
                accumulate(&mut t, &sample_matrix(rho, i, j), sj);
            }
            pack::<12>(
                &t,
                &mut ek[384 * i..384 * (i + 1)],
                core::convert::identity,
            );
        }
        ek[1152..].copy_from_slice(rho);
        let ek_hash_sha3 = sha3_256(&ek);
        seeds.zeroize();

        Self {
            s,
            ek,
            ek_hash_sha3,
            z: *z,
        }
    }

    /// Generate a fresh ML-KEM-768 keypair from a cryptographically secure RNG.
    #[cfg(feature = "std")]
    pub fn from_rng<R: rand::RngCore + rand::CryptoRng>(rng: &mut R) -> Self {
        let mut d = [0u8; 32];
        let mut z = [0u8; 32];
        rng.fill_bytes(&mut d);
        rng.fill_bytes(&mut z);
        let dk = Self::keygen_from_seed(&d, &z);
        d.zeroize();
        z.zeroize();
        dk
    }

    /// Generate a fresh ML-KEM-768 keypair from the OS CSPRNG.
    #[cfg(feature = "std")]
    pub fn generate() -> Self {
        Self::from_rng(&mut rand::rngs::OsRng)
    }

    #[inline]
    pub fn encapsulation_key(&self) -> &[u8; EK_BYTES] {
        &self.ek
    }

    /// BLAKE3 digest of the 1,184-byte encapsulation key (for `NodeDescriptor::mlkem768_ek_hash`).
    pub fn encapsulation_key_hash(&self) -> [u8; 32] {
        *blake3::hash(&self.ek).as_bytes()
    }

    /// FIPS 203 ML-KEM-768 constant-time decapsulation with implicit rejection.
    pub fn decapsulate(&self, ct: &[u8; CT_BYTES]) -> Result<[u8; SHARED_SECRET_BYTES], IdError> {
        let mut dot = Poly::zero();
        for (i, si) in self.s.iter().enumerate() {
            let mut u = unpack::<10>(&ct[i * 320..(i + 1) * 320], ct_decompress::<10>);
            ntt(&mut u);
            accumulate(&mut dot, si, &u);
        }
        inv_ntt(&mut dot);

        let mut v = unpack::<4>(&ct[960..], ct_decompress::<4>);
        for idx in 0..256 {
            v.0[idx] = fq_sub(v.0[idx], dot.0[idx]);
        }
        let mut m = [0u8; 32];
        pack::<1>(&v, &mut m, ct_compress::<1>);

        let mut kr = sha3_512_parts(&[&m, &self.ek_hash_sha3]);
        let check_ct = kpke_encrypt(&self.ek, &m, &kr[32..])?;
        let mut reject = shake256_32_parts(&[&self.z, ct]);

        let ct_ok = check_ct.ct_eq(ct);
        let mut out = [0u8; SHARED_SECRET_BYTES];
        for i in 0..SHARED_SECRET_BYTES {
            out[i] = u8::conditional_select(&reject[i], &kr[i], ct_ok);
        }

        m.zeroize();
        kr.zeroize();
        reject.zeroize();
        Ok(out)
    }
}

/// Deterministic FIPS 203 ML-KEM-768 encapsulation given 32-byte randomness `m`.
pub fn encapsulate_deterministic(
    ek: &[u8; EK_BYTES],
    m: &[u8; 32],
) -> Result<([u8; CT_BYTES], [u8; SHARED_SECRET_BYTES]), IdError> {
    let h = sha3_256(ek);
    let mut kr = sha3_512_parts(&[m, &h]);
    let ct = kpke_encrypt(ek, m, &kr[32..])?;
    let mut ss = [0u8; SHARED_SECRET_BYTES];
    ss.copy_from_slice(&kr[..32]);
    kr.zeroize();
    Ok((ct, ss))
}

/// Randomized FIPS 203 ML-KEM-768 encapsulation using a cryptographically secure RNG.
#[cfg(feature = "std")]
pub fn encapsulate_with_rng<R: rand::RngCore + rand::CryptoRng>(
    ek: &[u8; EK_BYTES],
    rng: &mut R,
) -> Result<([u8; CT_BYTES], [u8; SHARED_SECRET_BYTES]), IdError> {
    let mut m = [0u8; 32];
    rng.fill_bytes(&mut m);
    let res = encapsulate_deterministic(ek, &m);
    m.zeroize();
    res
}

/// Randomized FIPS 203 ML-KEM-768 encapsulation using the OS CSPRNG.
#[cfg(feature = "std")]
pub fn encapsulate(
    ek: &[u8; EK_BYTES],
) -> Result<([u8; CT_BYTES], [u8; SHARED_SECRET_BYTES]), IdError> {
    encapsulate_with_rng(ek, &mut rand::rngs::OsRng)
}
