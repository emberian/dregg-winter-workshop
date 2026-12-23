// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fast `M61 = 2^61 - 1` prime-field arithmetic, generic prime-field arithmetic (supporting 58-bit Proth
//! `Q_STREAM` and arbitrary primes `< 2^62`), Packed Shamir Secret Sharing (`l` slots, `N` holders, privacy
//! threshold `t`, polynomial degree `d = t + l - 1`), and verified openings.
//!
//! Every opening ([`PssContext::open_verified`] and its `open_d` / `open_2d` / `open_high` / `dik_deg_red`
//! wrappers) runs an `O(N)` powers-of-`rho` `SCRAPE` dual-codeword check over all `N` shares before trusting
//! the first `deg + 1`; on failure it runs the `O(N^2)` Reed-Solomon decoder [`berlekamp_welch_decode_mod`],
//! corrects up to `(N - deg - 1) / 2` liars and blames them. Openings with no redundancy (`N < deg + 2`) and
//! corruption beyond the decoding radius return an error, never unchecked slots.
//!
//! The vector kernels need canonical words (`< q`). Shares come from other parties, so every opening checks that
//! first and treats a larger word as a lie.

use std::fmt;
use std::sync::Arc;

use crate::simd_m61::{
    m61_add_const_inplace, m61_add_mul_scalar_assign, m61_add_slice, m61_barycentric_denoms,
    m61_dot_simd, m61_horner_eval_multi, m61_matvec_flat, m61_mul_inplace, m61_mul_scalar_inplace,
    m61_mul_slice, m61_mul_sub_const_inplace, m61_scrape_dual_dot, m61_scrape_dual_weights,
    m61_sub_mul_scalar_assign, m61_sub_slice, qstream_add_const_inplace, qstream_add_slice,
    qstream_barycentric_denoms, qstream_dot_simd, qstream_horner_eval_multi, qstream_matvec_flat,
    qstream_mul_inplace, qstream_mul_scalar_inplace, qstream_mul_slice,
    qstream_mul_sub_const_inplace, qstream_scrape_dual_dot, qstream_scrape_dual_weights,
    qstream_sub_mul_scalar_assign, qstream_sub_slice,
};
use crate::stream_bridge::{add_qstream, inv_qstream, mul_qstream, sub_qstream};

/// Mersenne-61 prime `2^61 - 1` (`0x1fff_ffff_ffff_ffff`).
pub const M61: u64 = (1u64 << 61) - 1;

/// Mersenne-31 prime `2^31 - 1`.
pub const M31: u64 = (1u64 << 31) - 1;

/// Canonical 58-bit Delta-aligned Proth prime from `dark-pouw::stream_reinspire` (`2^58 - 9 * 2^28 + 1`, `r_Q == 1`).
pub const Q_STREAM: u64 = dark_pouw::stream_reinspire::Q_STREAM;

// =========================================================================================================
// Fast M61 arithmetic
// =========================================================================================================

/// `(a + b) mod M61` for canonical `a, b < M61`.
#[inline(always)]
pub fn m61_add(a: u64, b: u64) -> u64 {
    debug_assert!(a < M61 && b < M61);
    let s = a + b;
    let s = (s & M61) + (s >> 61);
    if s >= M61 { s - M61 } else { s }
}

/// `(a - b) mod M61` for canonical `a, b < M61`.
#[inline(always)]
pub fn m61_sub(a: u64, b: u64) -> u64 {
    debug_assert!(a < M61 && b < M61);
    if a >= b { a - b } else { a + M61 - b }
}

/// `-a mod M61` for canonical `a < M61`.
#[inline(always)]
pub fn m61_neg(a: u64) -> u64 {
    debug_assert!(a < M61);
    if a == 0 { 0 } else { M61 - a }
}

/// Exact reduction of any `u128` modulo `M61 = 2^61 - 1`.
#[inline(always)]
pub fn m61_reduce128(x: u128) -> u64 {
    let lo = (x as u64) & M61;
    let mid = ((x >> 61) as u64) & M61;
    let hi = (x >> 122) as u64;
    let s = lo + mid + hi;
    let s = (s & M61) + (s >> 61);
    if s >= M61 { s - M61 } else { s }
}

/// `(a * b) mod M61` for canonical `a, b < M61`.
#[inline(always)]
pub fn m61_mul(a: u64, b: u64) -> u64 {
    debug_assert!(a < M61 && b < M61);
    let p = (a as u128) * (b as u128);
    let lo = (p as u64) & M61;
    let hi = (p >> 61) as u64;
    let s = lo + hi;
    let s = (s & M61) + (s >> 61);
    if s >= M61 { s - M61 } else { s }
}

/// Modular exponentiation `base^exp mod M61`.
#[inline]
pub fn m61_pow(mut base: u64, mut exp: u64) -> u64 {
    let mut acc = 1u64;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = m61_mul(acc, base);
        }
        base = m61_mul(base, base);
        exp >>= 1;
    }
    acc
}

/// Multiplicative inverse in `F_M61` (`a != 0`) via short addition chain for `M61 - 2 = 2^61 - 3`
/// (`60` squarings + `10` multiplications vs `60 + 60` in binary exponentiation).
#[inline]
pub fn m61_inv(a: u64) -> u64 {
    assert_ne!(a, 0, "m61_inv(0)");
    let sq_n = |mut x: u64, n: usize| -> u64 {
        for _ in 0..n {
            x = m61_mul(x, x);
        }
        x
    };
    let e2 = m61_mul(m61_mul(a, a), a); // 2^2 - 1
    let e3 = m61_mul(m61_mul(e2, e2), a); // 2^3 - 1
    let e6 = m61_mul(sq_n(e3, 3), e3); // 2^6 - 1
    let e7 = m61_mul(m61_mul(e6, e6), a); // 2^7 - 1
    let e14 = m61_mul(sq_n(e7, 7), e7); // 2^14 - 1
    let e28 = m61_mul(sq_n(e14, 14), e14); // 2^28 - 1
    let e29 = m61_mul(m61_mul(e28, e28), a); // 2^29 - 1
    let e58 = m61_mul(sq_n(e29, 29), e29); // 2^58 - 1
    let e59 = m61_mul(m61_mul(e58, e58), a); // 2^59 - 1
    m61_mul(sq_n(e59, 2), a) // 4 * (2^59 - 1) + 1 = 2^61 - 3
}

/// Montgomery batch inversion over `F_M61`: 1 inversion + `3n` multiplications.
pub fn m61_batch_inv(vals: &[u64]) -> Vec<u64> {
    let n = vals.len();
    if n == 0 {
        return Vec::new();
    }
    let mut pref = Vec::with_capacity(n);
    let mut acc = 1u64;
    for &v in vals {
        assert_ne!(v, 0, "m61_batch_inv encountered zero");
        acc = m61_mul(acc, v);
        pref.push(acc);
    }
    let mut inv_acc = m61_inv(acc);
    let mut out = vec![0u64; n];
    for i in (1..n).rev() {
        out[i] = m61_mul(inv_acc, pref[i - 1]);
        inv_acc = m61_mul(inv_acc, vals[i]);
    }
    out[0] = inv_acc;
    out
}

/// Square root in `F_M61`: since `M61 == 3 (mod 4)`, `sqrt(a) = a^((M61 + 1) / 4) = a^(2^59)`.
#[inline]
pub fn m61_sqrt(a: u64) -> Option<u64> {
    if a == 0 {
        return Some(0);
    }
    let mut r = a;
    for _ in 0..59 {
        r = m61_mul(r, r);
    }
    if m61_mul(r, r) == a { Some(r) } else { None }
}

/// Lift signed integer into `F_M61`.
#[inline(always)]
pub fn m61_from_i128(v: i128) -> u64 {
    let r = m61_reduce128(v.unsigned_abs());
    if v < 0 { m61_neg(r) } else { r }
}

/// Lift signed `i64` into `F_M61`.
#[inline(always)]
pub fn m61_from_i64(v: i64) -> u64 {
    m61_from_i128(v as i128)
}

/// Centered signed representative in `[-(M61 - 1)/2, (M61 - 1)/2]`.
#[inline(always)]
pub fn m61_to_signed(v: u64) -> i64 {
    debug_assert!(v < M61);
    if v > M61 / 2 { (v as i128 - M61 as i128) as i64 } else { v as i64 }
}

/// Fast SIMD-accelerated inner product `<a, b> mod M61`.
#[inline]
pub fn m61_dot(a: &[u64], b: &[u64]) -> u64 {
    m61_dot_simd(a, b)
}

// =========================================================================================================
// Generic prime-field arithmetic (q < 2^62, fast-pathed when q == M61 or q == Q_STREAM)
// =========================================================================================================

#[inline(always)]
pub fn mod_add(a: u64, b: u64, q: u64) -> u64 {
    if q == M61 {
        m61_add(a, b)
    } else if q == Q_STREAM {
        add_qstream(a, b)
    } else {
        let s = (a as u128).wrapping_add(b as u128);
        if s >= q as u128 { (s - q as u128) as u64 } else { s as u64 }
    }
}

#[inline(always)]
pub fn mod_sub(a: u64, b: u64, q: u64) -> u64 {
    if q == M61 {
        m61_sub(a, b)
    } else if q == Q_STREAM {
        sub_qstream(a, b)
    } else if a >= b {
        a.wrapping_sub(b)
    } else {
        ((a as u128).wrapping_add(q as u128).wrapping_sub(b as u128)) as u64
    }
}

#[inline(always)]
pub fn mod_neg(a: u64, q: u64) -> u64 {
    if a == 0 { 0 } else { q.wrapping_sub(a) }
}

#[inline(always)]
pub fn mod_mul(a: u64, b: u64, q: u64) -> u64 {
    if q == M61 {
        m61_mul(a, b)
    } else if q == Q_STREAM {
        mul_qstream(a, b)
    } else {
        ((a as u128).wrapping_mul(b as u128) % q as u128) as u64
    }
}

pub fn mod_pow(mut base: u64, mut exp: u64, q: u64) -> u64 {
    if q == M61 {
        return m61_pow(base, exp);
    }
    if q == Q_STREAM {
        return crate::stream_bridge::pow_qstream(base, exp);
    }
    let mut r = 1u64;
    while exp > 0 {
        if exp & 1 == 1 {
            r = mod_mul(r, base, q);
        }
        base = mod_mul(base, base, q);
        exp >>= 1;
    }
    r
}

#[inline]
pub fn mod_inv(a: u64, q: u64) -> u64 {
    assert_ne!(a, 0, "mod_inv(0)");
    let inv = if q == M61 {
        m61_inv(a)
    } else if q == Q_STREAM {
        inv_qstream(a)
    } else {
        mod_pow(a, q - 2, q)
    };
    assert_eq!(mod_mul(a, inv, q), 1, "mod_inv failed: modulus q={q} is not prime or not coprime to {a}");
    inv
}

#[inline(always)]
pub fn mod_from_i128(v: i128, q: u64) -> u64 {
    v.rem_euclid(q as i128) as u64
}

#[inline(always)]
pub fn mod_to_signed(v: u64, q: u64) -> i64 {
    if v > q / 2 { (v as i128 - q as i128) as i64 } else { v as i64 }
}

#[inline]
pub fn mod_dot(a: &[u64], b: &[u64], q: u64) -> u64 {
    if q == M61 {
        return m61_dot_simd(a, b);
    }
    if q == Q_STREAM {
        return qstream_dot_simd(a, b);
    }
    debug_assert_eq!(a.len(), b.len());
    let mut acc = 0u128;
    let q128 = q as u128;
    for (&x, &y) in a.iter().zip(b) {
        acc = acc.wrapping_add((x as u128).wrapping_mul(y as u128));
        if acc >= (1u128 << 124) {
            acc %= q128;
        }
    }
    (acc % q128) as u64
}

/// `out = a + b`.
pub(crate) fn vec_add_mod(a: &[u64], b: &[u64], out: &mut [u64], q: u64) {
    if q == M61 {
        m61_add_slice(a, b, out);
    } else if q == Q_STREAM {
        qstream_add_slice(a, b, out);
    } else {
        for ((o, &x), &y) in out.iter_mut().zip(a).zip(b) {
            *o = mod_add(x, y, q);
        }
    }
}

/// `out = a - b`.
fn vec_sub_mod(a: &[u64], b: &[u64], out: &mut [u64], q: u64) {
    if q == M61 {
        m61_sub_slice(a, b, out);
    } else if q == Q_STREAM {
        qstream_sub_slice(a, b, out);
    } else {
        for ((o, &x), &y) in out.iter_mut().zip(a).zip(b) {
            *o = mod_sub(x, y, q);
        }
    }
}

/// `out = a * b`, entrywise.
fn vec_mul_mod(a: &[u64], b: &[u64], out: &mut [u64], q: u64) {
    if q == M61 {
        m61_mul_slice(a, b, out);
    } else if q == Q_STREAM {
        qstream_mul_slice(a, b, out);
    } else {
        for ((o, &x), &y) in out.iter_mut().zip(a).zip(b) {
            *o = mod_mul(x, y, q);
        }
    }
}

/// `dst *= src`, entrywise.
fn vec_mul_assign_mod(dst: &mut [u64], src: &[u64], q: u64) {
    if q == M61 {
        m61_mul_inplace(dst, src);
    } else if q == Q_STREAM {
        qstream_mul_inplace(dst, src);
    } else {
        for (d, &x) in dst.iter_mut().zip(src) {
            *d = mod_mul(*d, x, q);
        }
    }
}

/// `dst -= s * src`.
fn vec_sub_scaled_mod(dst: &mut [u64], src: &[u64], s: u64, q: u64) {
    if q == M61 {
        m61_sub_mul_scalar_assign(dst, src, s);
    } else if q == Q_STREAM {
        qstream_sub_mul_scalar_assign(dst, src, s);
    } else {
        for (d, &x) in dst.iter_mut().zip(src) {
            *d = mod_sub(*d, mod_mul(s, x, q), q);
        }
    }
}

/// `out = mat * x` for a row-major `rows x cols` matrix.
pub(crate) fn matvec_mod(mat: &[u64], rows: usize, cols: usize, x: &[u64], out: &mut [u64], q: u64) {
    if q == M61 {
        m61_matvec_flat(mat, rows, cols, x, out);
    } else if q == Q_STREAM {
        qstream_matvec_flat(mat, rows, cols, x, out);
    } else {
        for (o, row) in out.iter_mut().zip(mat.chunks_exact(cols)) {
            *o = mod_dot(row, x, q);
        }
    }
}

/// `out[i] = scale[i] * P(xs[i])` for `P` given by its coefficients.
pub(crate) fn poly_eval_multi_mod(coeffs: &[u64], xs: &[u64], scale: Option<&[u64]>, out: &mut [u64], q: u64) {
    if q == M61 {
        m61_horner_eval_multi(coeffs, xs, scale, out);
    } else if q == Q_STREAM {
        qstream_horner_eval_multi(coeffs, xs, scale, out);
    } else {
        for (i, (o, &x)) in out.iter_mut().zip(xs).enumerate() {
            let v = poly_eval_mod(coeffs, x, q);
            *o = scale.map_or(v, |w| mod_mul(w[i], v, q));
        }
    }
}

/// Domain separator for BLAKE3 Fiat-Shamir `SCRAPE` dual Reed-Solomon verification transcripts.
pub const SCRAPE_FS_DOMAIN: &[u8] = b"DRG-SCRAPE-FS-v1";

/// Cryptographic BLAKE3 commitment to a single `M61` share vector (`len` + little-endian words).
pub fn commit_share_vec(shares: &[u64]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(SCRAPE_FS_DOMAIN);
    h.update(b"/share-vec");
    h.update(&(shares.len() as u64).to_le_bytes());
    for &v in shares {
        h.update(&v.to_le_bytes());
    }
    *h.finalize().as_bytes()
}

/// Cryptographic BLAKE3 commitment to a dealer's double-sharing `(dealer_id, sh_d, sh_2d)`.
pub fn commit_dealer_double_shares(dealer_id: usize, sh_d: &[u64], sh_2d: &[u64]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(SCRAPE_FS_DOMAIN);
    h.update(b"/dealer-double");
    h.update(&(dealer_id as u64).to_le_bytes());
    h.update(&(sh_d.len() as u64).to_le_bytes());
    for &v in sh_d {
        h.update(&v.to_le_bytes());
    }
    h.update(&(sh_2d.len() as u64).to_le_bytes());
    for &v in sh_2d {
        h.update(&v.to_le_bytes());
    }
    *h.finalize().as_bytes()
}

/// Derive `dual_deg + 1` uniform `F_M61` coefficients for the `SCRAPE` dual polynomial `g(X)` from a
/// BLAKE3 Fiat-Shamir transcript binding [`SCRAPE_FS_DOMAIN`], `sub_domain`, `(n, deg, l)`, and ALL
/// share commitments before drawing dual weights. Returns `(g_coeffs, transcript_digest)`.
pub fn derive_scrape_dual_coeffs(
    sub_domain: &[u8],
    n: usize,
    deg: usize,
    l: usize,
    commitments: &[[u8; 32]],
    dual_deg: usize,
) -> (Vec<u64>, [u8; 32]) {
    let mut h = blake3::Hasher::new();
    h.update(SCRAPE_FS_DOMAIN);
    h.update(sub_domain);
    h.update(&(n as u64).to_le_bytes());
    h.update(&(deg as u64).to_le_bytes());
    h.update(&(l as u64).to_le_bytes());
    h.update(&(commitments.len() as u64).to_le_bytes());
    for c in commitments {
        h.update(c);
    }
    let digest = *h.finalize().as_bytes();
    let mut xof_h = blake3::Hasher::new();
    xof_h.update(SCRAPE_FS_DOMAIN);
    xof_h.update(b"/xof");
    xof_h.update(&digest);
    let mut xof = xof_h.finalize_xof();
    let mut coeffs = Vec::with_capacity(dual_deg + 1);
    let mut word = [0u8; 8];
    while coeffs.len() <= dual_deg {
        xof.fill(&mut word);
        let v = u64::from_le_bytes(word) & M61;
        if v < M61 {
            coeffs.push(v);
        }
    }
    (coeffs, digest)
}

const CSPRNG_BUF_BYTES: usize = 512;

#[derive(Clone)]
enum RngCore {
    SplitMix64(u64),
    Blake3Csprng {
        reader: blake3::OutputReader,
        blocks_refilled: u64,
        buf: [u8; CSPRNG_BUF_BYTES],
        pos: usize,
    },
}

impl Drop for RngCore {
    fn drop(&mut self) {
        use zeroize::Zeroize;
        if let Self::Blake3Csprng { blocks_refilled, buf, pos, .. } = self {
            blocks_refilled.zeroize();
            buf.zeroize();
            *pos = CSPRNG_BUF_BYTES;
        }
    }
}

/// Randomness stream supporting both deterministic SplitMix64 (for reproducible test harnesses) and
/// 256-bit keyed BLAKE3 CSPRNG seeded from OS entropy or caller-supplied `[u8; 32]` session keys.
#[derive(Clone)]
pub struct FountainRng {
    core: RngCore,
}

impl fmt::Debug for FountainRng {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.core {
            RngCore::SplitMix64(s) => f.debug_tuple("FountainRng::SplitMix64").field(s).finish(),
            RngCore::Blake3Csprng { blocks_refilled, .. } => f
                .debug_struct("FountainRng::Blake3Csprng")
                .field("key", &"[redacted]")
                .field("blocks_refilled", blocks_refilled)
                .finish(),
        }
    }
}

impl FountainRng {
    /// Deterministic SplitMix64 stream (for unit tests and reproducible non-secret harnesses).
    pub fn new(seed: u64) -> Self {
        Self {
            core: RngCore::SplitMix64(seed),
        }
    }

    /// Cryptographically secure 256-bit keyed BLAKE3 CSPRNG from a caller-supplied 32-byte seed.
    pub fn from_seed_32(seed: [u8; 32]) -> Self {
        let mut h = blake3::Hasher::new_keyed(&seed);
        h.update(b"DRG-FOUNTAIN-CSPRNG-v1");
        Self {
            core: RngCore::Blake3Csprng {
                reader: h.finalize_xof(),
                blocks_refilled: 0,
                buf: [0u8; CSPRNG_BUF_BYTES],
                pos: CSPRNG_BUF_BYTES,
            },
        }
    }

    /// Domain-separated 256-bit keyed BLAKE3 CSPRNG derived from `session_seed`, `domain`, and `nonce`.
    pub fn from_seed_with_domain(session_seed: &[u8; 32], domain: &[u8], nonce: u64) -> Self {
        let mut h = blake3::Hasher::new_keyed(session_seed);
        h.update(domain);
        h.update(&nonce.to_le_bytes());
        Self::from_seed_32(*h.finalize().as_bytes())
    }

    /// Cryptographically secure 256-bit keyed BLAKE3 CSPRNG seeded directly from the OS CSPRNG (`getrandom`).
    pub fn from_os_random() -> Self {
        let mut seed = [0u8; 32];
        getrandom::getrandom(&mut seed).expect("OS CSPRNG unavailable");
        Self::from_seed_32(seed)
    }

    /// Fill `dst` with random bytes.
    pub fn fill_bytes(&mut self, dst: &mut [u8]) {
        for chunk in dst.chunks_mut(8) {
            let w = self.next_u64().to_le_bytes();
            chunk.copy_from_slice(&w[..chunk.len()]);
        }
    }

    #[inline(always)]
    pub fn next_u64(&mut self) -> u64 {
        match &mut self.core {
            RngCore::SplitMix64(state) => {
                *state = state.wrapping_add(0x9e3779b97f4a7c15);
                let mut z = *state;
                z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
                z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
                z ^ (z >> 31)
            }
            RngCore::Blake3Csprng { reader, blocks_refilled, buf, pos } => {
                if *pos + 8 > CSPRNG_BUF_BYTES {
                    // Single 512-byte (8-block) fill dispatches into BLAKE3's 8-way AVX2 XOF kernel.
                    reader.fill(buf);
                    *blocks_refilled = blocks_refilled.wrapping_add(1);
                    *pos = 0;
                }
                let word = u64::from_le_bytes(buf[*pos..*pos + 8].try_into().unwrap());
                *pos += 8;
                word
            }
        }
    }

    #[inline]
    pub fn next_m61(&mut self) -> u64 {
        loop {
            let v = self.next_u64() & M61;
            if v < M61 {
                return v;
            }
        }
    }

    #[inline]
    pub fn next_below(&mut self, q: u64) -> u64 {
        if q == M61 {
            return self.next_m61();
        }
        let mask = q.next_power_of_two() - 1;
        loop {
            let v = self.next_u64() & mask;
            if v < q {
                return v;
            }
        }
    }

    #[inline]
    pub fn next_f64(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 * (1.0 / (1u64 << 53) as f64)
    }

    /// Standard normal `N(0, 1)` via Box-Muller.
    pub fn next_normal(&mut self) -> f64 {
        let u1 = self.next_f64().max(1e-15);
        let u2 = self.next_f64();
        (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
    }

    /// Centered binomial `CBD(eta)` (supports arbitrary `eta`, e.g., `eta = 512` for `STREAM_CBD_ETA`).
    pub fn next_cbd(&mut self, eta: u32) -> i64 {
        if eta == 0 {
            return 0;
        }
        if eta <= 32 {
            let r = self.next_u64();
            let mask = if eta == 32 { u32::MAX as u64 } else { (1u64 << eta) - 1 };
            return (r & mask).count_ones() as i64 - ((r >> eta) & mask).count_ones() as i64;
        }
        let mut acc = 0i64;
        let mut rem = eta;
        while rem >= 64 {
            let a = self.next_u64();
            let b = self.next_u64();
            acc += a.count_ones() as i64 - b.count_ones() as i64;
            rem -= 64;
        }
        if rem > 0 {
            let mask = (1u64 << rem) - 1;
            let x = self.next_u64();
            if rem <= 32 {
                acc += (x & mask).count_ones() as i64 - ((x >> rem) & mask).count_ones() as i64;
            } else {
                let y = self.next_u64();
                acc += (x & mask).count_ones() as i64 - (y & mask).count_ones() as i64;
            }
        }
        acc
    }
}

// =========================================================================================================
// Polynomial & Lagrange interpolation primitives over F_q / F_M61
// =========================================================================================================

/// Evaluate `coeffs[0] + coeffs[1] x + ... + coeffs[d] x^d mod q` via Horner's method.
#[inline]
pub fn poly_eval_mod(coeffs: &[u64], x: u64, q: u64) -> u64 {
    let mut acc = 0u64;
    for &c in coeffs.iter().rev() {
        acc = mod_add(mod_mul(acc, x, q), c, q);
    }
    acc
}

/// Evaluate polynomial mod `M61`.
#[inline]
pub fn poly_eval_m61(coeffs: &[u64], x: u64) -> u64 {
    let mut acc = 0u64;
    for &c in coeffs.iter().rev() {
        acc = m61_add(m61_mul(acc, x), c);
    }
    acc
}

/// Barycentric weights `v_j = 1 / prod_{k != j} (xs[j] - xs[k]) mod q`.
pub fn barycentric_weights_mod(xs: &[u64], q: u64) -> Vec<u64> {
    let denoms = if q == M61 {
        m61_barycentric_denoms(xs)
    } else if q == Q_STREAM {
        qstream_barycentric_denoms(xs)
    } else {
        let n = xs.len();
        let mut d = vec![1u64; n];
        for j in 0..n {
            let mut prod = 1u64;
            for k in 0..n {
                if j != k {
                    prod = mod_mul(prod, mod_sub(xs[j], xs[k], q), q);
                }
            }
            d[j] = prod;
        }
        d
    };
    mod_batch_inv(&denoms, q)
}

/// Precompute Lagrange evaluation matrix `W` (`ts.len() x xs.len()`) so `P(ts[r]) = <W[r], P(xs)>`.
pub fn lagrange_matrix_mod(xs: &[u64], ts: &[u64], q: u64) -> Vec<Vec<u64>> {
    let m = xs.len();
    let bary = barycentric_weights_mod(xs, q);
    let mut out = vec![vec![0u64; m]; ts.len()];
    let mut active_rows: Vec<(usize, u64)> = Vec::with_capacity(ts.len());
    let mut all_diffs: Vec<u64> = Vec::with_capacity(ts.len() * m);
    for (r, &t) in ts.iter().enumerate() {
        if let Some(pos) = xs.iter().position(|&x| x == t) {
            out[r][pos] = 1;
            continue;
        }
        let mut full = 1u64;
        for &xi in xs {
            let d = mod_sub(t, xi, q);
            all_diffs.push(d);
            full = mod_mul(full, d, q);
        }
        active_rows.push((r, full));
    }
    if active_rows.is_empty() {
        return out;
    }
    let all_inv = mod_batch_inv(&all_diffs, q);
    for (idx, &(r, full)) in active_rows.iter().enumerate() {
        let inv_row = &all_inv[idx * m..(idx + 1) * m];
        if q == M61 {
            m61_mul_slice(inv_row, &bary, &mut out[r]);
            m61_mul_scalar_inplace(&mut out[r], full);
        } else if q == Q_STREAM {
            qstream_mul_slice(inv_row, &bary, &mut out[r]);
            qstream_mul_scalar_inplace(&mut out[r], full);
        } else {
            for i in 0..m {
                out[r][i] = mod_mul(mod_mul(full, inv_row[i], q), bary[i], q);
            }
        }
    }
    out
}

/// Montgomery batch inversion over any prime `q < 2^62` (`M61` fast path): 1 inversion + `3n` multiplications.
pub fn mod_batch_inv(vals: &[u64], q: u64) -> Vec<u64> {
    if q == M61 {
        return m61_batch_inv(vals);
    }
    let n = vals.len();
    if n == 0 {
        return Vec::new();
    }
    let mut pref = Vec::with_capacity(n);
    let mut acc = 1u64;
    for &v in vals {
        assert_ne!(v, 0, "mod_batch_inv encountered zero");
        acc = mod_mul(acc, v, q);
        pref.push(acc);
    }
    let mut inv_acc = mod_inv(acc, q);
    let mut out = vec![0u64; n];
    for i in (1..n).rev() {
        out[i] = mod_mul(inv_acc, pref[i - 1], q);
        inv_acc = mod_mul(inv_acc, vals[i], q);
    }
    out[0] = inv_acc;
    out
}

/// Coefficients of the monic `prod_i (X - xs[i])`.
fn vanishing_poly_mod(xs: &[u64], q: u64) -> Vec<u64> {
    let mut prod = vec![0u64; xs.len() + 1];
    prod[0] = 1;
    for (k, &xk) in xs.iter().enumerate() {
        for j in (1..=k + 1).rev() {
            prod[j] = mod_sub(prod[j - 1], mod_mul(xk, prod[j], q), q);
        }
        prod[0] = mod_neg(mod_mul(xk, prod[0], q), q);
    }
    prod
}

/// Coefficients of the polynomial of degree `< xs.len()` through `(xs[i], ys[i])`, `vanishing` being
/// [`vanishing_poly_mod`] of `xs`.
fn poly_interp_with(vanishing: &[u64], xs: &[u64], ys: &[u64], q: u64) -> Vec<u64> {
    let m = xs.len();
    let bary = barycentric_weights_mod(xs, q);
    let mut coeffs = vec![0u64; m];
    let mut quot = vec![0u64; m];
    for i in 0..m {
        let scale = mod_mul(ys[i], bary[i], q);
        if scale == 0 {
            continue;
        }
        quot[m - 1] = vanishing[m];
        for j in (0..m - 1).rev() {
            quot[j] = mod_add(vanishing[j + 1], mod_mul(xs[i], quot[j + 1], q), q);
        }
        vec_sub_scaled_mod(&mut coeffs, &quot, mod_neg(scale, q), q);
    }
    coeffs
}

/// Interpolate polynomial of degree `<= xs.len() - 1` through `(xs[i], ys[i])` mod prime `q`, returning coefficients.
pub fn poly_interp_mod(xs: &[u64], ys: &[u64], q: u64) -> Vec<u64> {
    assert_eq!(xs.len(), ys.len());
    if xs.is_empty() {
        return Vec::new();
    }
    poly_interp_with(&vanishing_poly_mod(xs, q), xs, ys, q)
}

/// Interpolate polynomial of degree `<= xs.len() - 1` through `(xs[i], ys[i])` mod `M61`, returning coefficients.
pub fn poly_interp_m61(xs: &[u64], ys: &[u64]) -> Vec<u64> {
    poly_interp_mod(xs, ys, M61)
}

/// Exact polynomial long division `num / den` over `F_q`. Returns `(quotient, remainder)`.
pub fn poly_div_rem_mod(num: &[u64], den: &[u64], q: u64) -> (Vec<u64>, Vec<u64>) {
    let mut rem = num.to_vec();
    while rem.len() > 1 && *rem.last().unwrap() == 0 {
        rem.pop();
    }
    let mut d_len = den.len();
    while d_len > 1 && den[d_len - 1] == 0 {
        d_len -= 1;
    }
    assert!(d_len > 0 && den[d_len - 1] != 0, "polynomial division by zero");
    let d_deg = d_len - 1;
    if rem.len() < d_len {
        return (vec![0], rem);
    }
    let inv_lead = mod_inv(den[d_deg], q);
    let q_len = rem.len() - d_deg;
    let mut quot = vec![0u64; q_len];
    for k in (0..q_len).rev() {
        let c = mod_mul(rem[k + d_deg], inv_lead, q);
        quot[k] = c;
        if c != 0 {
            for j in 0..=d_deg {
                rem[k + j] = mod_sub(rem[k + j], mod_mul(c, den[j], q), q);
            }
        }
    }
    while rem.len() > 1 && *rem.last().unwrap() == 0 {
        rem.pop();
    }
    while quot.len() > 1 && *quot.last().unwrap() == 0 {
        quot.pop();
    }
    (quot, rem)
}

/// Exact polynomial long division `num / den` over `F_M61`. Returns `(quotient, remainder)`.
pub fn poly_div_rem_m61(num: &[u64], den: &[u64]) -> (Vec<u64>, Vec<u64>) {
    poly_div_rem_mod(num, den, M61)
}

// =========================================================================================================
// Reed-Solomon decoding over F_q
// =========================================================================================================

/// Output of [`berlekamp_welch_decode_mod`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BerlekampWelchResult {
    /// Recovered polynomial coefficients (length `<= deg + 1`).
    pub poly: Vec<u64>,
    /// Indices into the input `(xs, ys)` slice whose evaluation disagreed with `poly`.
    pub liar_positions: Vec<usize>,
}

/// Errors of verified openings and Reed-Solomon decoding. Every variant is a fail-closed abort: no opening
/// ever returns slots it could not check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DecodeError {
    InsufficientShares { have: usize, need: usize },
    TooManyErrors { max_correctable: usize },
    /// `received <= deg + 1`: the shares carry no redundancy, so a corrupted share cannot even be detected.
    NoRedundancy { deg: usize, received: usize },
    /// Share vector length did not match the committee size.
    ShareLengthMismatch { got: usize, expected: usize },
    /// The King's per-holder broadcast does not lie on one degree-`(l - 1)` polynomial.
    KingBroadcastInconsistent,
    /// The King's broadcast is a valid degree-`(l - 1)` encoding of the wrong slot values.
    KingBroadcastMismatch { slot: usize },
}

impl fmt::Display for DecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InsufficientShares { have, need } => {
                write!(f, "insufficient shares for decoding: have {have}, need at least {need}")
            }
            Self::TooManyErrors { max_correctable } => {
                write!(f, "corrupted shares exceed the unique decoding radius e={max_correctable}")
            }
            Self::NoRedundancy { deg, received } => {
                write!(
                    f,
                    "refusing unverifiable opening: {received} shares of a degree-{deg} polynomial carry no redundancy (need >= {})",
                    deg + 2
                )
            }
            Self::ShareLengthMismatch { got, expected } => {
                write!(f, "share vector length mismatch: got {got}, expected {expected}")
            }
            Self::KingBroadcastInconsistent => {
                write!(f, "King broadcast is not a degree-(l-1) encoding (inconsistent per-holder values)")
            }
            Self::KingBroadcastMismatch { slot } => {
                write!(f, "King broadcast disagrees with the verified opening at slot {slot}")
            }
        }
    }
}

impl std::error::Error for DecodeError {}

fn trim_poly(p: &mut Vec<u64>) {
    while p.last() == Some(&0) {
        p.pop();
    }
}

/// Unique Reed-Solomon decoding over a prime `q < 2^62`: the polynomial of degree `<= deg` that agrees with all
/// but at most `e = (m - deg - 1) / 2` of the `m` received points `(xs[i], ys[i])`, and the points it disagrees
/// with. Dropouts are simply absent from `xs`. The `xs` must be distinct.
///
/// A word `ys[i] >= q` is no field element, so its sender is a known liar: it is reported and left out, and the
/// remaining points must still carry redundancy.
///
/// Solves the Berlekamp-Welch key equation `N(x_i) = y_i E(x_i)` (`deg N <= deg + e`, `deg E <= e`) by the
/// partial extended Euclidean algorithm on `prod (X - x_i)` and the interpolant of `ys` (Gao's decoder), so it
/// costs `O(m^2)` multiplications instead of the `O(m^3)` of eliminating the linear system.
pub fn berlekamp_welch_decode_mod(
    xs: &[u64],
    ys: &[u64],
    deg: usize,
    q: u64,
) -> Result<BerlekampWelchResult, DecodeError> {
    let m = xs.len();
    assert_eq!(m, ys.len());
    if ys.iter().any(|&y| y >= q) {
        let (kept, mut liars): (Vec<usize>, Vec<usize>) = (0..m).partition(|&i| ys[i] < q);
        if kept.len() < deg + 2 {
            return Err(DecodeError::NoRedundancy { deg, received: kept.len() });
        }
        let kx: Vec<u64> = kept.iter().map(|&i| xs[i]).collect();
        let ky: Vec<u64> = kept.iter().map(|&i| ys[i]).collect();
        let rest = berlekamp_welch_decode_mod(&kx, &ky, deg, q)?;
        liars.extend(rest.liar_positions.iter().map(|&p| kept[p]));
        liars.sort_unstable();
        return Ok(BerlekampWelchResult { poly: rest.poly, liar_positions: liars });
    }
    if m < deg + 1 {
        return Err(DecodeError::InsufficientShares { have: m, need: deg + 1 });
    }
    let max_e = (m - deg - 1) / 2;
    let too_many = DecodeError::TooManyErrors { max_correctable: max_e };

    let mut r0 = vanishing_poly_mod(xs, q);
    let mut r1 = poly_interp_with(&r0, xs, ys, q);
    trim_poly(&mut r1);
    if r1.len() <= deg + 1 {
        r1.resize(deg + 1, 0);
        return Ok(BerlekampWelchResult { poly: r1, liar_positions: Vec::new() });
    }
    if max_e == 0 {
        return Err(too_many);
    }

    // Invariant: r_i = t_i * interpolant (mod vanishing). Stop once deg(r1) < (m + deg + 1) / 2.
    let mut t0: Vec<u64> = Vec::new();
    let mut t1: Vec<u64> = vec![1];
    while !r1.is_empty() && 2 * (r1.len() - 1) >= m + deg + 1 {
        let inv_lead = mod_inv(r1[r1.len() - 1], q);
        while r0.len() >= r1.len() {
            let shift = r0.len() - r1.len();
            let c = mod_mul(r0[r0.len() - 1], inv_lead, q);
            vec_sub_scaled_mod(&mut r0[shift..], &r1, c, q);
            trim_poly(&mut r0);
            if t0.len() < shift + t1.len() {
                t0.resize(shift + t1.len(), 0);
            }
            vec_sub_scaled_mod(&mut t0[shift..shift + t1.len()], &t1, c, q);
        }
        trim_poly(&mut t0);
        std::mem::swap(&mut r0, &mut r1);
        std::mem::swap(&mut t0, &mut t1);
    }

    if r1.is_empty() {
        r1.push(0);
    }
    let (mut poly, rem) = poly_div_rem_mod(&r1, &t1, q);
    if rem.iter().any(|&c| c != 0) || poly.len() > deg + 1 {
        return Err(too_many);
    }
    poly.resize(deg + 1, 0);
    let mut evals = vec![0u64; m];
    poly_eval_multi_mod(&poly, xs, None, &mut evals, q);
    let liar_positions: Vec<usize> = (0..m).filter(|&i| evals[i] != ys[i]).collect();
    if liar_positions.len() > max_e {
        return Err(too_many);
    }
    Ok(BerlekampWelchResult { poly, liar_positions })
}

/// [`berlekamp_welch_decode_mod`] over `F_M61`.
pub fn berlekamp_welch_decode_m61(
    xs: &[u64],
    ys: &[u64],
    deg: usize,
) -> Result<BerlekampWelchResult, DecodeError> {
    berlekamp_welch_decode_mod(xs, ys, deg, M61)
}

// =========================================================================================================
// O(N) Powers-of-rho SCRAPE Dual Reed-Solomon Check
// =========================================================================================================

/// Fiat-Shamir challenge `rho in [1, q)` for one `SCRAPE` check, binding [`SCRAPE_FS_DOMAIN`], `sub_domain`,
/// `(q, deg, l)`, every evaluation point and every received share value.
pub fn scrape_rho(sub_domain: &[u8], q: u64, deg: usize, l: usize, xs: &[u64], ys: &[u64]) -> u64 {
    let mut h = blake3::Hasher::new();
    h.update(SCRAPE_FS_DOMAIN);
    h.update(sub_domain);
    h.update(&q.to_le_bytes());
    h.update(&(deg as u64).to_le_bytes());
    h.update(&(l as u64).to_le_bytes());
    h.update(&(xs.len() as u64).to_le_bytes());
    for &x in xs {
        h.update(&x.to_le_bytes());
    }
    for &y in ys {
        h.update(&y.to_le_bytes());
    }
    let mut xof = h.finalize_xof();
    let mask = q.next_power_of_two() - 1;
    let mut word = [0u8; 8];
    loop {
        xof.fill(&mut word);
        let v = u64::from_le_bytes(word) & mask;
        if v != 0 && v < q {
            return v;
        }
    }
}

/// `SCRAPE` dual-codeword test: returns `true` iff `ys` is consistent with a polynomial of degree `<= deg`
/// through `xs`, except with probability `<= (m - deg - 2) / q` over `rho`.
///
/// `(ys_j)` lies on a degree-`<= deg` polynomial iff every syndrome `s_k = sum_j w_j x_j^k y_j` vanishes for
/// `k < m - deg - 1` (`w_j` the barycentric weights of `xs`, i.e. the generalized-RS dual code). The test
/// evaluates the single combination `S(rho) = sum_k rho^k s_k = sum_j w_j y_j G_j` with the closed form
/// `G_j = ((rho x_j)^D - 1) / (rho x_j - 1)`, so it costs `O(m log D)` multiplications plus one batch inversion
/// and one dot product. A nonzero syndrome vector makes `S` a nonzero polynomial of degree `< D` in `rho`.
///
/// Requires `m >= deg + 2` (with `m == deg + 1` there is no dual code and nothing can be detected).
pub fn scrape_dual_check(xs: &[u64], bary: &[u64], ys: &[u64], deg: usize, rho: u64, q: u64) -> bool {
    let m = xs.len();
    assert_eq!(ys.len(), m);
    assert_eq!(bary.len(), m);
    assert!(m >= deg + 2, "scrape_dual_check needs m >= deg + 2");
    let dual_len = (m - deg - 1) as u64;
    if q == M61 {
        return m61_scrape_dual_dot(xs, bary, ys, dual_len, rho) == 0;
    }
    if q == Q_STREAM {
        return qstream_scrape_dual_dot(xs, bary, ys, dual_len, rho) == 0;
    }
    mod_dot(&scrape_dual_weights(xs, bary, deg, rho, q), ys, q) == 0
}

/// The weights `w_j G_j` of [`scrape_dual_check`]: one random dual codeword of the degree-`deg` RS code on `xs`.
/// Computed once, it screens any number of received columns at `m` multiplications each, which is how a batch
/// of openings that share one evaluation set (every coefficient of a shard reply) is checked in one pass.
pub fn scrape_dual_weights(xs: &[u64], bary: &[u64], deg: usize, rho: u64, q: u64) -> Vec<u64> {
    let m = xs.len();
    assert_eq!(bary.len(), m);
    assert!(m >= deg + 2, "scrape_dual_check needs m >= deg + 2");
    let dual_len = (m - deg - 1) as u64;
    if q == M61 {
        let mut res = vec![0u64; m];
        m61_scrape_dual_weights(xs, bary, dual_len, rho, &mut res);
        return res;
    }
    if q == Q_STREAM {
        let mut res = vec![0u64; m];
        qstream_scrape_dual_weights(xs, bary, dual_len, rho, &mut res);
        return res;
    }
    let mut num = Vec::with_capacity(m);
    let mut den = Vec::with_capacity(m);
    for &x in xs {
        let t = mod_mul(rho, x, q);
        if t == 1 {
            num.push(dual_len % q);
            den.push(1);
        } else {
            num.push(mod_sub(mod_pow(t, dual_len, q), 1, q));
            den.push(mod_sub(t, 1, q));
        }
    }
    let den_inv = mod_batch_inv(&den, q);
    (0..m).map(|j| mod_mul(mod_mul(bary[j], num[j], q), den_inv[j], q)).collect()
}

// =========================================================================================================
// Packed Shamir Context (`l` slots, `N` holders, threshold `t`, degree `d = t + l - 1`)
// =========================================================================================================

/// Contiguous flat SIMD-friendly mirrors of [`PssContext`]'s Lagrange matrices (shared via `Arc` on clone).
#[derive(Debug)]
struct PssFlatTables {
    /// Row-major `n x l` mirror of `l_to_alpha`.
    l_to_alpha_flat: Vec<u64>,
    /// Row-major `l x (d + 1)` mirror of `d_to_beta`.
    d_to_beta_flat: Vec<u64>,
    /// Row-major `l x (d + l)` mirror of `dl_to_beta`.
    dl_to_beta_flat: Option<Vec<u64>>,
    /// Column-major `(d + l) x l` transpose of `dl_to_beta` (holder-contiguous for local Lagrange + FWHT).
    dl_to_beta_col_flat: Option<Vec<u64>>,
    /// Row-major `l x (2d + 1)` mirror of `d2_to_beta`.
    d2_to_beta_flat: Option<Vec<u64>>,
    /// Holder-major `n x l` table of `(betas[s] - alphas[h])^{-1} mod q` for zero-inversion subset interpolation.
    inv_alpha_to_beta_col: Vec<u64>,
    /// Full vanishing products `full_l_beta[s] = prod_{h=0}^{n-1} (betas[s] - alphas[h]) mod q` (`len = l`).
    full_l_beta: Vec<u64>,
}

fn flatten_rows(mat: &[Vec<u64>]) -> Vec<u64> {
    let rows = mat.len();
    let cols = mat.first().map_or(0, Vec::len);
    let mut flat = Vec::with_capacity(rows * cols);
    for r in mat {
        flat.extend_from_slice(r);
    }
    flat
}

fn flatten_cols_transposed(mat: &[Vec<u64>]) -> Vec<u64> {
    let rows = mat.len();
    let cols = mat.first().map_or(0, Vec::len);
    let mut flat = vec![0u64; cols * rows];
    for r in 0..rows {
        for c in 0..cols {
            flat[c * rows + r] = mat[r][c];
        }
    }
    flat
}

/// Fixed evaluation-coset Packed Shamir context over prime `q` (`M61` or `Q_STREAM`).
///
/// Uses canonical disjoint public points:
/// - secret slots `betas = [1, 2, ..., l]`
/// - holder evaluation points `alphas = [l + 1, l + 2, ..., l + n]`
/// so the same slot/holder indices carry cleanly across `M61 <-> Q_STREAM`.
#[derive(Clone, Debug)]
pub struct PssContext {
    pub q: u64,
    pub n: usize,
    pub l: usize,
    pub t: usize,
    pub d: usize,
    pub betas: Vec<u64>,
    pub alphas: Vec<u64>,
    /// Barycentric weights for all `n` holder points `alphas`.
    pub alpha_bary: Vec<u64>,
    /// `n x l` matrix mapping `l` slot values to degree-`(l-1)` public polynomial evaluations at `alphas`.
    pub l_to_alpha: Vec<Vec<u64>>,
    /// `l x (d + 1)` matrix reconstructing `l` slots from the first `d + 1` holder shares.
    pub d_to_beta: Vec<Vec<u64>>,
    /// `l x (d + l)` matrix reconstructing `l` slots from the first `d + l` holder shares (if `d + l <= n`).
    pub dl_to_beta: Option<Vec<Vec<u64>>>,
    /// `l x (2d + 1)` matrix reconstructing `l` slots from the first `2d + 1` holder shares (if `2d + 1 <= n`).
    pub d2_to_beta: Option<Vec<Vec<u64>>>,
    /// Precomputed linear-functional fold weights `w_j = sum_{s=0}^{l-1} lambda_j^{(2d)}(beta_s)` (`len = 2d + 1`)
    /// so a King sums all `l` slots in one dot product (correlated sum-pair `RMSNorm`).
    pub d2_sum_weights: Option<Vec<u64>>,
    /// Vanishing polynomial evaluations `mu(alpha_i) = prod_{s=0}^{l-1} (alpha_i - beta_s)`.
    pub mu_alpha: Vec<u64>,
    /// Precomputed `mu(alpha_i)^{-1} mod q` for `mu`-Quotient `SCRAPE`.
    pub mu_alpha_inv: Vec<u64>,
    flat: Arc<PssFlatTables>,
}

/// Outcome of [`PssContext::king_open_arrivals`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KingOpeningResult {
    /// The King of this batch (`batch_idx % n`).
    pub king_id: usize,
    /// Reconstructed `l` secret slot values.
    pub slots: Vec<u64>,
    /// Compressed degree-`(l - 1)` polynomial evaluations `C(alpha_i)` sent from King to each holder (`1` scalar = `8 B`).
    pub compressed_evals: Vec<u64>,
    /// Wire cost per holder (`16 B`: 1 scalar up to King + 1 scalar down from King).
    pub bytes_per_holder: usize,
    /// Whether nobody was blamed, so the fastest `deg + 1` arrivals were interpolated directly.
    pub optimistic_hit: bool,
    /// Sorted holder ids that sent a wrong, conflicting or out-of-range value.
    pub blamed_holders: Vec<usize>,
}

/// Outcome of a verified opening ([`PssContext::open_verified`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedOpening {
    /// Reconstructed `l` slot values.
    pub slots: Vec<u64>,
    /// Holders whose shares were corrected (empty when `SCRAPE` passed).
    pub blamed_holders: Vec<usize>,
    /// Whether the `SCRAPE` check passed, so no decoding was needed.
    pub optimistic_hit: bool,
}

/// Output of [`PssContext::dik_deg_red`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DegreeReduction {
    /// Fresh degree-`d` shares at all `N` holders.
    pub shares: Vec<u64>,
    /// Holders blamed by the verified degree-`2d` masked opening.
    pub blamed_holders: Vec<usize>,
}

impl PssContext {
    /// Construct a Packed Shamir context over `M61 = 2^61 - 1`.
    pub fn new_m61(n: usize, l: usize, t: usize) -> Self {
        Self::new_mod_q(M61, n, l, t)
    }

    /// Construct a Packed Shamir context over 58-bit Proth `Q_STREAM`.
    pub fn new_q_stream(n: usize, l: usize, t: usize) -> Self {
        Self::new_mod_q(Q_STREAM, n, l, t)
    }

    /// `l = 128` Bonsai-27B context (`N = 384, l = 128, t = 64 -> d = 191, 2d = 382 < 384`).
    pub fn bonsai_l128_n384() -> Self {
        Self::new_m61(384, 128, 64)
    }

    /// `l = 128` context with guaranteed output delivery (`N = 512, l = 128, t = 64 -> d = 191, 2d = 382, dual(2d) = 129 > 2t`).
    pub fn bonsai_l128_god() -> Self {
        Self::new_m61(512, 128, 64)
    }

    /// `l = 64` context with guaranteed output delivery (`N = 256, l = 64, t = 24 -> d = 87, 2d = 174, dual(2d) = 81 > 2t`).
    pub fn bonsai_l64_god() -> Self {
        Self::new_m61(256, 64, 24)
    }

    /// Generic Packed Shamir context over any prime `q > n + l`.
    pub fn new_mod_q(q: u64, n: usize, l: usize, t: usize) -> Self {
        assert!(l >= 1, "packing factor l must be >= 1");
        let d = t + l - 1;
        assert!(n >= d + 1, "committee N={n} must be >= d + 1 = {}", d + 1);
        assert!(q > (n + l) as u64, "modulus q={q} must exceed n + l = {}", n + l);

        let betas: Vec<u64> = (1..=l as u64).collect();
        let alphas: Vec<u64> = ((l + 1) as u64..=(l + n) as u64).collect();
        let alpha_bary = barycentric_weights_mod(&alphas, q);
        let l_to_alpha = lagrange_matrix_mod(&betas, &alphas, q);
        let d_to_beta = lagrange_matrix_mod(&alphas[..=d], &betas, q);
        let d_high = d + l - 1;
        let dl_to_beta = if d_high + 1 <= n {
            Some(lagrange_matrix_mod(&alphas[..=d_high], &betas, q))
        } else {
            None
        };
        let (d2_to_beta, d2_sum_weights) = if 2 * d + 1 <= n {
            let mat = lagrange_matrix_mod(&alphas[..=2 * d], &betas, q);
            let mut sum_w = vec![0u64; 2 * d + 1];
            for s in 0..l {
                for j in 0..=2 * d {
                    sum_w[j] = mod_add(sum_w[j], mat[s][j], q);
                }
            }
            (Some(mat), Some(sum_w))
        } else {
            (None, None)
        };
        let mu_alpha: Vec<u64> = alphas
            .iter()
            .map(|&a| betas.iter().fold(1u64, |acc, &b| mod_mul(acc, mod_sub(a, b, q), q)))
            .collect();
        let mu_alpha_inv = mod_batch_inv(&mu_alpha, q);
        let mut diffs_h_s = Vec::with_capacity(n * l);
        let mut full_l_beta = vec![1u64; l];
        for &a in &alphas {
            for (s, &b) in betas.iter().enumerate() {
                let d_ba = mod_sub(b, a, q);
                diffs_h_s.push(d_ba);
                full_l_beta[s] = mod_mul(full_l_beta[s], d_ba, q);
            }
        }
        let inv_alpha_to_beta_col = mod_batch_inv(&diffs_h_s, q);
        let flat = Arc::new(PssFlatTables {
            l_to_alpha_flat: flatten_rows(&l_to_alpha),
            d_to_beta_flat: flatten_rows(&d_to_beta),
            dl_to_beta_flat: dl_to_beta.as_deref().map(flatten_rows),
            dl_to_beta_col_flat: dl_to_beta.as_deref().map(flatten_cols_transposed),
            d2_to_beta_flat: d2_to_beta.as_deref().map(flatten_rows),
            inv_alpha_to_beta_col,
            full_l_beta,
        });

        Self {
            q,
            n,
            l,
            t,
            d,
            betas,
            alphas,
            alpha_bary,
            l_to_alpha,
            d_to_beta,
            dl_to_beta,
            d2_to_beta,
            d2_sum_weights,
            mu_alpha,
            mu_alpha_inv,
            flat,
        }
    }

    /// High-degree threshold produced by multiplying a degree-`d` share by a public degree-`(l-1)` polynomial.
    #[inline]
    pub fn deg_high(&self) -> usize {
        self.d + self.l - 1
    }

    /// Contiguous row `p` (`len = l`) of `l_to_alpha` from the flat SIMD table.
    #[inline]
    pub(crate) fn l_to_alpha_row(&self, p: usize) -> &[u64] {
        &self.flat.l_to_alpha_flat[p * self.l..(p + 1) * self.l]
    }

    /// Contiguous column `p` (`len = l`) of `dl_to_beta` (`[dl_to_beta[0][p], ..., dl_to_beta[l-1][p]]`).
    #[inline]
    pub(crate) fn dl_to_beta_col(&self, p: usize) -> Option<&[u64]> {
        self.flat
            .dl_to_beta_col_flat
            .as_deref()
            .map(|buf| &buf[p * self.l..(p + 1) * self.l])
    }

    /// Encode public `l` slot values into `out` (`len = N`) using the flat SIMD Lagrange table.
    #[inline]
    pub(crate) fn encode_public_into(&self, slots: &[u64], out: &mut [u64]) {
        assert_eq!(slots.len(), self.l);
        assert_eq!(out.len(), self.n);
        matvec_mod(&self.flat.l_to_alpha_flat, self.n, self.l, slots, out, self.q);
    }

    /// Encode public `l` slot values as degree-`(l - 1)` polynomial evaluations at all `N` holder points.
    pub fn encode_public(&self, slots: &[u64]) -> Vec<u64> {
        let mut out = vec![0u64; self.n];
        self.encode_public_into(slots, &mut out);
        out
    }

    /// Generate a uniformly random zero-slot blinding polynomial `mu(X) * U(X)` into `out` (`len = N`),
    /// reusing `coeffs_buf` to avoid inner-loop heap allocations.
    pub(crate) fn rand_zero_into(
        &self,
        deg: usize,
        rng: &mut FountainRng,
        coeffs_buf: &mut Vec<u64>,
        out: &mut [u64],
    ) {
        assert!(deg >= self.l, "zero-slot blinding requires deg={deg} >= l={}", self.l);
        assert_eq!(out.len(), self.n);
        let free = deg + 1 - self.l;
        coeffs_buf.clear();
        coeffs_buf.reserve(free);
        for _ in 0..free {
            coeffs_buf.push(rng.next_below(self.q));
        }
        poly_eval_multi_mod(coeffs_buf, &self.alphas, Some(&self.mu_alpha), out, self.q);
    }

    /// Generate a uniformly random zero-slot blinding polynomial `mu(X) * U(X)` of degree `<= deg` (`deg >= l`).
    pub fn rand_zero(&self, deg: usize, rng: &mut FountainRng) -> Vec<u64> {
        let mut coeffs = Vec::with_capacity(deg.saturating_add(1).saturating_sub(self.l));
        let mut out = vec![0u64; self.n];
        self.rand_zero_into(deg, rng, &mut coeffs, &mut out);
        out
    }

    /// Deal fresh degree-`deg` packed Shamir shares of `slots` (`deg >= l - 1`).
    pub fn share_deg(&self, slots: &[u64], deg: usize, rng: &mut FountainRng) -> Vec<u64> {
        assert_eq!(slots.len(), self.l);
        assert!(deg + 1 >= self.l, "deg+1={} < l={}", deg + 1, self.l);
        let base = self.encode_public(slots);
        self.add_zero_mask(&base, deg, rng)
    }

    /// `base` plus a fresh zero-slot mask of degree `<= deg` (none when `deg = l - 1` leaves no freedom).
    fn add_zero_mask(&self, base: &[u64], deg: usize, rng: &mut FountainRng) -> Vec<u64> {
        if deg + 1 == self.l {
            return base.to_vec();
        }
        let mut out = vec![0u64; self.n];
        vec_add_mod(base, &self.rand_zero(deg, rng), &mut out, self.q);
        out
    }

    /// Deal fresh degree-`d` packed Shamir shares.
    pub fn share_d(&self, slots: &[u64], rng: &mut FountainRng) -> Vec<u64> {
        self.share_deg(slots, self.d, rng)
    }

    /// Deal a replicated scalar `val` into `out` (`len = N`) at degree `d` without `encode_public`
    /// (the unique degree-`(l - 1)` polynomial equal to `val` at all `l` slots is the constant `val`).
    #[inline]
    pub(crate) fn share_replicated_into(
        &self,
        val: u64,
        rng: &mut FountainRng,
        coeffs_buf: &mut Vec<u64>,
        out: &mut [u64],
    ) {
        assert_eq!(out.len(), self.n);
        if self.d + 1 == self.l {
            out.fill(val);
            return;
        }
        self.rand_zero_into(self.d, rng, coeffs_buf, out);
        if val == 0 {
            return;
        }
        if self.q == M61 {
            m61_add_const_inplace(out, val);
        } else if self.q == Q_STREAM {
            qstream_add_const_inplace(out, val);
        } else {
            for x in out.iter_mut() {
                *x = mod_add(*x, val, self.q);
            }
        }
    }

    /// Deal a replicated scalar `val` into all `l` slots at degree `d`.
    pub fn share_replicated(&self, val: u64, rng: &mut FountainRng) -> Vec<u64> {
        let mut coeffs = Vec::with_capacity(self.t);
        let mut out = vec![0u64; self.n];
        self.share_replicated_into(val, rng, &mut coeffs, &mut out);
        out
    }

    /// Deal a double-sharing `([[slots]]_d, [[slots]]_{2d})` with independent random zero-slot masks.
    pub fn share_double(&self, slots: &[u64], rng: &mut FountainRng) -> (Vec<u64>, Vec<u64>) {
        assert!(2 * self.d + 1 <= self.n, "double-sharing requires 2d+1 <= N");
        let base = self.encode_public(slots);
        let sh_d = self.add_zero_mask(&base, self.d, rng);
        let sh_2d = self.add_zero_mask(&base, 2 * self.d, rng);
        (sh_d, sh_2d)
    }

    /// Verified opening of `l` slots from all `N` holder contributions to a degree-`<= deg` sharing.
    ///
    /// One `SCRAPE` check ([`scrape_dual_check`], with a Fiat-Shamir `rho` bound to every received share), then
    /// interpolation of the first `deg + 1` shares. If the check fails, [`berlekamp_welch_decode_mod`] corrects up
    /// to `(N - deg - 1) / 2` liars and blames them exactly; beyond that radius the opening is an error. With
    /// `N < deg + 2` the shares carry no redundancy and the opening is [`DecodeError::NoRedundancy`].
    pub fn open_verified(&self, shares: &[u64], deg: usize) -> Result<VerifiedOpening, DecodeError> {
        if self.scrape_passes(shares, deg)? {
            return Ok(VerifiedOpening {
                slots: self.interpolate_first(shares, deg),
                blamed_holders: Vec::new(),
                optimistic_hit: true,
            });
        }
        let bw = berlekamp_welch_decode_mod(&self.alphas, shares, deg, self.q)?;
        Ok(VerifiedOpening {
            slots: self.slots_of(&bw.poly),
            blamed_holders: bw.liar_positions,
            optimistic_hit: false,
        })
    }

    /// Slot values `P(betas)` of a decoded polynomial.
    pub(crate) fn slots_of(&self, poly: &[u64]) -> Vec<u64> {
        let mut slots = vec![0u64; self.l];
        poly_eval_multi_mod(poly, &self.betas, None, &mut slots, self.q);
        slots
    }

    /// The `O(N)` `SCRAPE` check alone: `Ok(true)` iff all `N` shares are canonical and lie on one
    /// degree-`<= deg` polynomial (up to `(N - deg - 2) / q` false-accept probability). Errors when the check is
    /// impossible.
    pub fn scrape_passes(&self, shares: &[u64], deg: usize) -> Result<bool, DecodeError> {
        if shares.len() != self.n {
            return Err(DecodeError::ShareLengthMismatch {
                got: shares.len(),
                expected: self.n,
            });
        }
        if self.n < deg + 2 {
            return Err(DecodeError::NoRedundancy { deg, received: self.n });
        }
        if shares.iter().any(|&v| v >= self.q) {
            return Ok(false);
        }
        let rho = scrape_rho(b"/open", self.q, deg, self.l, &[self.n as u64], shares);
        Ok(scrape_dual_check(&self.alphas, &self.alpha_bary, shares, deg, rho, self.q))
    }

    /// Verified opening of a degree-`d` sharing (see [`Self::open_verified`]).
    pub fn open_d(&self, shares: &[u64]) -> Result<VerifiedOpening, DecodeError> {
        self.open_verified(shares, self.d)
    }

    /// Verified opening of a degree-`(d + l - 1)` sharing (see [`Self::open_verified`]).
    pub fn open_high(&self, shares: &[u64]) -> Result<VerifiedOpening, DecodeError> {
        self.open_verified(shares, self.deg_high())
    }

    /// Verified opening of a degree-`2d` sharing (see [`Self::open_verified`]).
    pub fn open_2d(&self, shares: &[u64]) -> Result<VerifiedOpening, DecodeError> {
        self.open_verified(shares, 2 * self.d)
    }

    /// Interpolate the `l` slots from the first `deg + 1` shares. Callers must have verified the shares.
    fn interpolate_first(&self, shares: &[u64], deg: usize) -> Vec<u64> {
        let k = deg + 1;
        let flat_mat = if deg == self.d {
            Some(self.flat.d_to_beta_flat.as_slice())
        } else if deg == 2 * self.d {
            self.flat.d2_to_beta_flat.as_deref()
        } else if deg == self.deg_high() {
            self.flat.dl_to_beta_flat.as_deref()
        } else {
            None
        };
        if let Some(m) = flat_mat {
            let mut out = vec![0u64; self.l];
            matvec_mod(m, self.l, k, &shares[..k], &mut out, self.q);
            return out;
        }
        self.interpolate_points(&self.alphas[..k], &shares[..k])
    }

    /// Direct 1st-form barycentric interpolation of `P(betas)` from `(xs, values)` disjoint from `betas`:
    /// one batch inversion over `bary_denoms ++ (beta_s - xs_j)`, then one matrix-vector product.
    fn interpolate_points(&self, xs: &[u64], values: &[u64]) -> Vec<u64> {
        let k = xs.len();
        let l = self.l;
        let q = self.q;
        debug_assert_eq!(k, values.len());

        let bary_denoms = if q == M61 {
            m61_barycentric_denoms(xs)
        } else if q == Q_STREAM {
            qstream_barycentric_denoms(xs)
        } else {
            let mut d = vec![1u64; k];
            for j in 0..k {
                let mut prod = 1u64;
                for r in 0..k {
                    if j != r {
                        prod = mod_mul(prod, mod_sub(xs[j], xs[r], q), q);
                    }
                }
                d[j] = prod;
            }
            d
        };

        let mut to_inv = Vec::with_capacity(k + l * k);
        to_inv.extend_from_slice(&bary_denoms);
        let mut l_prod = vec![1u64; l];
        for s in 0..l {
            let bs = self.betas[s];
            let mut full = 1u64;
            for &xj in xs {
                let d = mod_sub(bs, xj, q);
                to_inv.push(d);
                full = mod_mul(full, d, q);
            }
            l_prod[s] = full;
        }

        let inv_all = mod_batch_inv(&to_inv, q);
        let bary = &inv_all[..k];
        let inv_diffs = &inv_all[k..];

        let mut wy = vec![0u64; k];
        vec_mul_mod(bary, values, &mut wy, q);
        let mut slots = vec![0u64; l];
        matvec_mod(inv_diffs, l, k, &wy, &mut slots, q);
        vec_mul_assign_mod(&mut slots, &l_prod, q);
        slots
    }

    /// Compute barycentric weights for a subset of unique holder IDs `ids` (`xs[j] = self.alphas[ids[j]]`)
    /// in `O(|ids| * (N - |ids|))` with no modular inversion whenever dropouts `< |ids|`:
    /// `bary_S[j] = alpha_bary[id_j] * prod_{d not in S} (alphas[id_j] - alphas[d])`.
    pub(crate) fn subset_barycentric_weights(&self, ids: &[usize], xs: &[u64]) -> Vec<u64> {
        let m = ids.len();
        debug_assert_eq!(m, xs.len());
        let mut present = vec![false; self.n];
        let mut all_unique = true;
        for &id in ids {
            if id >= self.n || present[id] {
                all_unique = false;
                break;
            }
            present[id] = true;
        }
        if all_unique && self.n.saturating_sub(m) < m {
            let mut bary: Vec<u64> = ids.iter().map(|&id| self.alpha_bary[id]).collect();
            for (h, &is_in) in present.iter().enumerate() {
                if !is_in {
                    let ah = self.alphas[h];
                    if self.q == M61 {
                        m61_mul_sub_const_inplace(&mut bary, xs, ah);
                    } else if self.q == Q_STREAM {
                        qstream_mul_sub_const_inplace(&mut bary, xs, ah);
                    } else {
                        for (b, &x) in bary.iter_mut().zip(xs) {
                            *b = mod_mul(*b, mod_sub(x, ah, self.q), self.q);
                        }
                    }
                }
            }
            return bary;
        }
        barycentric_weights_mod(xs, self.q)
    }

    /// Interpolate the `l` slots from an arbitrary responder subset `(holder_ids, values)` of length `deg + 1`.
    /// Callers must have verified the subset against the full arrival set first.
    ///
    /// With distinct ids the precomputed `inv_alpha_to_beta_col` (`n x l`) and `full_l_beta` (`l`) give the
    /// first-form barycentric interpolation without an inversion.
    fn interpolate_subset(&self, holder_ids: &[usize], values: &[u64], deg: usize) -> Vec<u64> {
        assert_eq!(holder_ids.len(), deg + 1);
        assert_eq!(values.len(), deg + 1);
        if holder_ids.iter().enumerate().all(|(i, &id)| i == id) {
            return self.interpolate_first(values, deg);
        }
        let k = holder_ids.len();
        let l = self.l;
        let q = self.q;
        let xs: Vec<u64> = holder_ids.iter().map(|&id| self.alphas[id]).collect();

        let mut present = vec![false; self.n];
        let mut all_unique = true;
        for &id in holder_ids {
            if id >= self.n || present[id] {
                all_unique = false;
                break;
            }
            present[id] = true;
        }
        if !all_unique {
            return self.interpolate_points(&xs, values);
        }

        // 1. Barycentric weights of `holder_ids`.
        let bary = self.subset_barycentric_weights(holder_ids, &xs);

        // 2. wy[j] = bary[j] * values[j]
        let mut wy = vec![0u64; k];
        vec_mul_mod(&bary, values, &mut wy, q);

        // 3. acc[0..l] = sum_{j=0}^{k-1} wy[j] * inv_alpha_to_beta_col[id_j][0..l] 
        let inv_col = &self.flat.inv_alpha_to_beta_col;
        let mut acc = vec![0u64; l];
        for j in 0..k {
            let col = &inv_col[holder_ids[j] * l..(holder_ids[j] + 1) * l];
            let s = wy[j];
            if s == 0 {
                continue;
            }
            if q == M61 {
                m61_add_mul_scalar_assign(&mut acc, col, s);
            } else {
                for r in 0..l {
                    acc[r] = mod_add(acc[r], mod_mul(col[r], s, q), q);
                }
            }
        }

        // 4. L_S[0..l] = full_l_beta[0..l] * prod_{d not in holder_ids} inv_alpha_to_beta_col[d][0..l]
        let mut l_sub = self.flat.full_l_beta.clone();
        for (h, &is_in) in present.iter().enumerate() {
            if !is_in {
                let col = &inv_col[h * l..(h + 1) * l];
                vec_mul_assign_mod(&mut l_sub, col, q);
            }
        }

        // 5. slots[s] = acc[s] * L_S[s]
        vec_mul_assign_mod(&mut acc, &l_sub, q);
        acc
    }

    /// Holder-side check of a King's per-holder broadcast `claimed_evals[i] = C(alpha_i)` for the masked
    /// opening of `masked` (degree `<= deg`).
    ///
    /// The masked shares are uniformly random, so the King's output is a deterministic function of public data:
    /// every holder can require that (1) `claimed_evals` lies on one degree-`(l - 1)` polynomial (no per-holder
    /// equivocation) and (2) its slots equal the verified opening of `masked`. Returns the verified slots.
    pub fn check_king_broadcast(
        &self,
        masked: &[u64],
        deg: usize,
        claimed_evals: &[u64],
    ) -> Result<Vec<u64>, DecodeError> {
        if claimed_evals.len() != self.n {
            return Err(DecodeError::ShareLengthMismatch {
                got: claimed_evals.len(),
                expected: self.n,
            });
        }
        if claimed_evals.iter().any(|&v| v >= self.q) {
            return Err(DecodeError::KingBroadcastInconsistent);
        }
        let deg_pub = self.l - 1;
        let rho = scrape_rho(b"/king-broadcast", self.q, deg_pub, self.l, &[self.n as u64], claimed_evals);
        if !scrape_dual_check(&self.alphas, &self.alpha_bary, claimed_evals, deg_pub, rho, self.q) {
            return Err(DecodeError::KingBroadcastInconsistent);
        }
        let opened = self.open_verified(masked, deg)?;
        let claimed_slots = self.interpolate_first(claimed_evals, deg_pub);
        if let Some(slot) = (0..self.l).find(|&s| claimed_slots[s] != opened.slots[s]) {
            return Err(DecodeError::KingBroadcastMismatch { slot });
        }
        Ok(opened.slots)
    }

    /// Rotating-King `DIK` degree reduction (`1` round, `16 B`/party/poly): reduces `z_2d` (degree `<= 2d`) to a
    /// fresh degree-`d` sharing using an offline double-sharing `(r_d, r_2d)`. The masked degree-`2d` opening is
    /// verified ([`Self::open_2d`]); liars corrected by Berlekamp-Welch are reported in `blamed_holders`.
    pub fn dik_deg_red(&self, z_2d: &[u64], r_d: &[u64], r_2d: &[u64]) -> Result<DegreeReduction, DecodeError> {
        for v in [z_2d, r_d, r_2d] {
            if v.len() != self.n {
                return Err(DecodeError::ShareLengthMismatch {
                    got: v.len(),
                    expected: self.n,
                });
            }
        }
        let mut masked = vec![0u64; self.n];
        vec_add_mod(z_2d, r_2d, &mut masked, self.q);
        let opened = self.open_2d(&masked)?;
        let c_evals = self.encode_public(&opened.slots);
        let mut shares = vec![0u64; self.n];
        vec_sub_mod(&c_evals, r_d, &mut shares, self.q);
        Ok(DegreeReduction {
            shares,
            blamed_holders: opened.blamed_holders,
        })
    }

    /// Check whether `shares` (all `N` evaluations) lie on a polynomial of degree `<= deg`.
    pub fn has_max_degree(&self, shares: &[u64], deg: usize) -> bool {
        assert_eq!(shares.len(), self.n);
        if deg + 1 >= self.n {
            return true;
        }
        let w = lagrange_matrix_mod(&self.alphas[..=deg], &self.alphas[deg + 1..], self.q);
        for (idx, row) in w.iter().enumerate() {
            if mod_dot(row, &shares[..=deg], self.q) != shares[deg + 1 + idx] {
                return false;
            }
        }
        true
    }

    /// King opening over `M61` from whoever answered: one `O(m)` `SCRAPE` check over all `m` arrivals, then
    /// interpolation of the fastest `deg + 1`, or Reed-Solomon decoding when the check fails.
    ///
    /// `arrivals` is ordered by arrival: `(holder_id, share_value)`. Dropouts are omitted, liars supply
    /// corrupted values. A holder that answers with two different values, or with a word `>= M61`, is blamed and
    /// treated as a dropout; an identical retransmission is ignored; an id outside the committee is ignored. The
    /// Fiat-Shamir `rho` binds `batch_idx` and every value used. With only `deg + 1` arrivals nothing can be
    /// checked, and the opening fails with [`DecodeError::NoRedundancy`].
    pub fn king_open_arrivals(
        &self,
        batch_idx: usize,
        arrivals: &[(usize, u64)],
        deg: usize,
    ) -> Result<KingOpeningResult, DecodeError> {
        assert_eq!(self.q, M61, "king_open_arrivals requires M61");
        let mut first: Vec<Option<u64>> = vec![None; self.n];
        let mut blamed_holders = Vec::new();
        for &(id, v) in arrivals.iter().filter(|a| a.0 < self.n) {
            let seen = *first[id].get_or_insert(v);
            if v >= M61 || seen != v {
                blamed_holders.push(id);
            }
        }
        blamed_holders.sort_unstable();
        blamed_holders.dedup();
        for &id in &blamed_holders {
            first[id] = None;
        }
        // `take` keeps one copy of each remaining holder, in arrival order.
        let (ids, ys): (Vec<usize>, Vec<u64>) = arrivals
            .iter()
            .filter(|a| a.0 < self.n)
            .filter_map(|&(id, _)| first[id].take().map(|v| (id, v)))
            .unzip();
        let m = ids.len();
        if m < deg + 1 {
            return Err(DecodeError::InsufficientShares { have: m, need: deg + 1 });
        }
        if m < deg + 2 {
            return Err(DecodeError::NoRedundancy { deg, received: m });
        }

        let xs: Vec<u64> = ids.iter().map(|&id| self.alphas[id]).collect();
        let bary = self.subset_barycentric_weights(&ids, &xs);
        let mut sub = [0u8; 22];
        sub[..14].copy_from_slice(b"/king-arrivals");
        sub[14..].copy_from_slice(&(batch_idx as u64).to_le_bytes());
        let rho = scrape_rho(&sub, M61, deg, self.l, &xs, &ys);
        let slots = if scrape_dual_check(&xs, &bary, &ys, deg, rho, M61) {
            self.interpolate_subset(&ids[..=deg], &ys[..=deg], deg)
        } else {
            let decoded = berlekamp_welch_decode_m61(&xs, &ys, deg)?;
            blamed_holders.extend(decoded.liar_positions.iter().map(|&pos| ids[pos]));
            blamed_holders.sort_unstable();
            self.slots_of(&decoded.poly)
        };
        Ok(KingOpeningResult {
            king_id: batch_idx % self.n,
            compressed_evals: self.encode_public(&slots),
            slots,
            bytes_per_holder: 16, // 8 B up + 8 B down
            optimistic_hit: blamed_holders.is_empty(),
            blamed_holders,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn distinct_below(rng: &mut FountainRng, n: usize, count: usize) -> Vec<usize> {
        let mut ids: Vec<usize> = (0..n).collect();
        for i in 0..count {
            let j = i + rng.next_below((n - i) as u64) as usize;
            ids.swap(i, j);
        }
        ids.truncate(count);
        ids.sort_unstable();
        ids
    }

    #[test]
    fn decoder_corrects_exactly_the_liars_up_to_the_radius_and_errs_beyond() {
        let mut rng = FountainRng::new(0x6A0);
        for q in [M61, Q_STREAM, 65_537] {
            for (m, deg) in [(2, 0), (3, 0), (9, 1), (22, 12), (23, 12), (64, 40), (97, 7)] {
                let max_e = (m - deg - 1) / 2;
                let xs: Vec<u64> = distinct_below(&mut rng, 300, m).iter().map(|&x| x as u64 + 5).collect();
                for lead_zero in [false, true] {
                    let mut poly: Vec<u64> = (0..=deg).map(|_| rng.next_below(q)).collect();
                    if lead_zero {
                        poly.fill(0);
                    }
                    let clean: Vec<u64> = xs.iter().map(|&x| poly_eval_mod(&poly, x, q)).collect();
                    for e in 0..=max_e + 2 {
                        if e > m {
                            continue;
                        }
                        let liars = distinct_below(&mut rng, m, e);
                        let mut ys = clean.clone();
                        for &i in &liars {
                            ys[i] = mod_add(ys[i], 1 + rng.next_below(q - 1), q);
                        }
                        let got = berlekamp_welch_decode_mod(&xs, &ys, deg, q);
                        if e <= max_e {
                            let got = got.unwrap_or_else(|err| panic!("q={q} m={m} deg={deg} e={e}: {err}"));
                            assert_eq!((got.poly, got.liar_positions), (poly.clone(), liars), "q={q} m={m} e={e}");
                        } else if let Ok(other) = got {
                            // Past the radius a decode may exist, but only one that is itself within the radius.
                            let off = (0..m).filter(|&i| poly_eval_mod(&other.poly, xs[i], q) != ys[i]).count();
                            assert!(off <= max_e && other.poly != poly);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn words_outside_the_field_are_blamed_and_never_enter_the_arithmetic() {
        let mut rng = FountainRng::new(0x6A1);
        let ctx = PssContext::new_m61(22, 4, 3);
        let slots: Vec<u64> = (0..ctx.l).map(|_| rng.next_m61()).collect();
        let shares = ctx.share_d(&slots, &mut rng);
        // 5 and u64::MAX - 5 below are congruent to nothing the kernels accept; 9 is congruent to its own share.
        let mut bad = shares.clone();
        bad[5] = u64::MAX;
        bad[9] += M61;
        bad[2] = m61_add(bad[2], 1);
        let opened = ctx.open_d(&bad).unwrap();
        assert_eq!((opened.slots, opened.blamed_holders), (slots.clone(), vec![2, 5, 9]));
        assert!(!opened.optimistic_hit);

        // A word outside the field is an erasure: what is left must still be checkable.
        let deg = ctx.d;
        let (xs, mut ys) = (ctx.alphas[..deg + 2].to_vec(), shares[..deg + 2].to_vec());
        ys[0] = M61;
        assert_eq!(
            berlekamp_welch_decode_m61(&xs, &ys, deg),
            Err(DecodeError::NoRedundancy { deg, received: deg + 1 })
        );

        // The same congruent word in a King broadcast is an inconsistent broadcast.
        let mut evals = ctx.encode_public(&slots);
        assert_eq!(ctx.check_king_broadcast(&shares, deg, &evals).unwrap(), slots);
        evals[3] += M61;
        assert_eq!(ctx.check_king_broadcast(&shares, deg, &evals), Err(DecodeError::KingBroadcastInconsistent));
    }

    #[test]
    fn king_opening_survives_repeated_conflicting_and_foreign_arrivals() {
        let mut rng = FountainRng::new(0x6A2);
        let ctx = PssContext::new_m61(22, 4, 3);
        let slots: Vec<u64> = (0..ctx.l).map(|_| rng.next_m61()).collect();
        let shares = ctx.share_d(&slots, &mut rng);
        let mut arrivals: Vec<(usize, u64)> = (0..ctx.n).rev().map(|i| (i, shares[i])).collect();
        arrivals.push((7, shares[7]));
        arrivals.push((ctx.n, 1));
        arrivals.push((usize::MAX, 1));
        let clean = ctx.king_open_arrivals(3, &arrivals, ctx.d).unwrap();
        assert_eq!((clean.slots, clean.blamed_holders), (slots.clone(), Vec::new()));

        arrivals.push((4, m61_add(shares[4], 1)));
        arrivals[0].1 += M61;
        arrivals[1].1 = m61_add(arrivals[1].1, 9);
        let got = ctx.king_open_arrivals(3, &arrivals, ctx.d).unwrap();
        assert_eq!((got.slots, got.blamed_holders), (slots, vec![4, 20, 21]));

        // Repeating one share does not make up for missing holders.
        let few: Vec<(usize, u64)> = (0..ctx.n).map(|i| (i % (ctx.d + 1), shares[i % (ctx.d + 1)])).collect();
        assert_eq!(
            ctx.king_open_arrivals(3, &few, ctx.d),
            Err(DecodeError::NoRedundancy { deg: ctx.d, received: ctx.d + 1 })
        );
    }
}
