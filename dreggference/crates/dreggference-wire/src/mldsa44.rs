// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-alloc FIPS 204 `ML-DSA-44` verification (`#![no_std]`, no heap, at most ~2.5 KiB of stack per
//! frame) for the SBF program and for host code.
//!
//! Verification only touches public data, so it uses plain `%` reduction (one SBF `mod` instruction)
//! instead of constant-time arithmetic. It is split into resumable pieces so the SBF program can spread
//! one verification over several transactions:
//!
//! 1. [`Mldsa44Cursor::begin`] checks lengths, decodes the signature strictly (hint encoding and the
//!    `||z||_inf < gamma1 - beta` bound), computes `mu = H(H(pk) || 0 || |ctx| || ctx || msg)` and starts
//!    the `c~' = H(mu || w1Encode(w1'))` sponge.
//! 2. [`Mldsa44Cursor::step_rows`] computes `w1'_i = UseHint(h_i, NTT^-1(sum_j A_ij z^_j - c^ t1^_i 2^d))`
//!    for the next rows and absorbs their encoding. `A_ij` is sampled straight into the accumulator,
//!    so the matrix is never stored.
//! 3. [`Mldsa44Cursor::finish`] squeezes `c~'` and compares it with the signature's `c~`.
//!
//! [`mldsa44_verify`] runs all three. The cursor serializes to [`MLDSA44_CURSOR_LEN`] bytes.

use dsig_field::keccak::keccak_f;

pub const MLDSA44_PK_LEN: usize = 1312;
pub const MLDSA44_SIG_LEN: usize = 2420;
/// Serialized [`Mldsa44Cursor`]: sponge lanes (`200 B`) || sponge position || next row.
pub const MLDSA44_CURSOR_LEN: usize = 25 * 8 + 1 + 1;
/// Rows of `A` (and polynomials of `w1'`).
pub const MLDSA44_ROWS: usize = K;

const Q: u32 = 8_380_417;
const N: usize = 256;
const K: usize = 4;
const L: usize = 4;
const D: u32 = 13;
const TAU: usize = 39;
const BETA: u32 = 78;
const GAMMA1: i32 = 1 << 17;
const GAMMA2: u32 = (Q - 1) / 88;
const OMEGA: usize = 80;
const C_TILDE_LEN: usize = 32;
const Z_POLY_BYTES: usize = 576;
const T1_POLY_BYTES: usize = 320;
const W1_POLY_BYTES: usize = 192;
const HINT_OFF: usize = C_TILDE_LEN + L * Z_POLY_BYTES;
const SHAKE128_RATE: usize = 168;
const SHAKE256_RATE: usize = 136;

const fn mulq(a: u32, b: u32) -> u32 {
    ((a as u64 * b as u64) % Q as u64) as u32
}

const fn addq(a: u32, b: u32) -> u32 {
    let s = a + b;
    if s >= Q {
        s - Q
    } else {
        s
    }
}

const fn subq(a: u32, b: u32) -> u32 {
    if a >= b {
        a - b
    } else {
        a + Q - b
    }
}

const fn powq(mut base: u32, mut exp: u32) -> u32 {
    let mut acc = 1u32;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = mulq(acc, base);
        }
        base = mulq(base, base);
        exp >>= 1;
    }
    acc
}

/// `ZETAS[i] = 1753^{BitRev_8(i)} mod q` (FIPS 204 Appendix B).
const ZETAS: [u32; N] = {
    let mut z = [0u32; N];
    let mut i = 0;
    while i < N {
        z[i] = powq(1753, (i as u8).reverse_bits() as u32);
        i += 1;
    }
    z
};
const INV_256: u32 = 8_347_681;

fn ntt(a: &mut [u32; N]) {
    let mut m = 0;
    let mut len = 128;
    while len >= 1 {
        let mut start = 0;
        while start < N {
            m += 1;
            let z = ZETAS[m];
            for j in start..start + len {
                let t = mulq(z, a[j + len]);
                a[j + len] = subq(a[j], t);
                a[j] = addq(a[j], t);
            }
            start += 2 * len;
        }
        len >>= 1;
    }
}

fn inv_ntt(a: &mut [u32; N]) {
    let mut m = N;
    let mut len = 1;
    while len < N {
        let mut start = 0;
        while start < N {
            m -= 1;
            let z = Q - ZETAS[m];
            for j in start..start + len {
                let t = a[j];
                a[j] = addq(t, a[j + len]);
                a[j + len] = mulq(z, subq(t, a[j + len]));
            }
            start += 2 * len;
        }
        len <<= 1;
    }
    for c in a.iter_mut() {
        *c = mulq(*c, INV_256);
    }
}

/// FIPS 202 `SHAKE128` / `SHAKE256` over `Keccak-f[1600]`.
#[derive(Clone)]
struct Shake {
    st: [u64; 25],
    pos: usize,
    rate: usize,
}

impl Shake {
    const fn new(rate: usize) -> Self {
        Self { st: [0; 25], pos: 0, rate }
    }

    fn absorb(&mut self, mut data: &[u8]) {
        while !data.is_empty() {
            if self.pos % 8 == 0 && data.len() >= 8 {
                self.st[self.pos / 8] ^= u64::from_le_bytes(data[..8].try_into().unwrap());
                self.pos += 8;
                data = &data[8..];
            } else {
                self.st[self.pos / 8] ^= (data[0] as u64) << (8 * (self.pos % 8));
                self.pos += 1;
                data = &data[1..];
            }
            if self.pos == self.rate {
                keccak_f(&mut self.st);
                self.pos = 0;
            }
        }
    }

    /// Pad with the SHAKE domain `0x1F` and switch to squeezing.
    fn finalize(&mut self) {
        self.st[self.pos / 8] ^= 0x1F << (8 * (self.pos % 8));
        self.st[(self.rate - 1) / 8] ^= 0x80 << (8 * ((self.rate - 1) % 8));
        keccak_f(&mut self.st);
        self.pos = 0;
    }

    fn squeeze(&mut self, out: &mut [u8]) {
        for o in out {
            if self.pos == self.rate {
                keccak_f(&mut self.st);
                self.pos = 0;
            }
            *o = (self.st[self.pos / 8] >> (8 * (self.pos % 8))) as u8;
            self.pos += 1;
        }
    }
}

/// The four signed coefficients `gamma1 - v` packed in 9 bytes (18 bits each).
fn z_group(src: &[u8]) -> [i32; 4] {
    let lo = u64::from_le_bytes(src[..8].try_into().unwrap());
    let hi = src[8] as u64;
    [
        GAMMA1 - (lo & 0x3_FFFF) as i32,
        GAMMA1 - ((lo >> 18) & 0x3_FFFF) as i32,
        GAMMA1 - ((lo >> 36) & 0x3_FFFF) as i32,
        GAMMA1 - (((lo >> 54) | (hi << 10)) & 0x3_FFFF) as i32,
    ]
}

/// `z_j` reduced mod `q` (no range check; [`Mldsa44Cursor::begin`] did it).
fn z_coeffs(sig: &[u8], j: usize, out: &mut [u32; N]) {
    let base = C_TILDE_LEN + j * Z_POLY_BYTES;
    for i in 0..64 {
        for (t, v) in z_group(&sig[base + 9 * i..base + 9 * i + 9]).into_iter().enumerate() {
            out[4 * i + t] = if v < 0 { (v + Q as i32) as u32 } else { v as u32 };
        }
    }
}

/// `||z||_inf < gamma1 - beta` over all `L` polynomials.
fn z_in_range(sig: &[u8]) -> bool {
    let bound = GAMMA1 - BETA as i32;
    sig[C_TILDE_LEN..HINT_OFF]
        .chunks_exact(9)
        .all(|g| z_group(g).iter().all(|&v| v < bound && v > -bound))
}

/// Strict `HintBitUnpack` (FIPS 204 Algorithm 21): per-row counts non-decreasing and at most `omega`,
/// indices strictly increasing within a row, unused index bytes zero.
fn hints_well_formed(sig: &[u8]) -> bool {
    let y = &sig[HINT_OFF..];
    let mut index = 0usize;
    for i in 0..K {
        let end = y[OMEGA + i] as usize;
        if end < index || end > OMEGA {
            return false;
        }
        for first in index..end {
            if first > index && y[first] <= y[first - 1] {
                return false;
            }
        }
        index = end;
    }
    y[index..OMEGA].iter().all(|&b| b == 0)
}

fn t1_coeffs(pk: &[u8], i: usize, out: &mut [u32; N]) {
    let b = &pk[32 + i * T1_POLY_BYTES..32 + (i + 1) * T1_POLY_BYTES];
    for g in 0..64 {
        let (b0, b1, b2, b3, b4) = (
            b[5 * g] as u32,
            b[5 * g + 1] as u32,
            b[5 * g + 2] as u32,
            b[5 * g + 3] as u32,
            b[5 * g + 4] as u32,
        );
        out[4 * g] = (b0 | (b1 << 8)) & 0x3FF;
        out[4 * g + 1] = ((b1 >> 2) | (b2 << 6)) & 0x3FF;
        out[4 * g + 2] = ((b2 >> 4) | (b3 << 4)) & 0x3FF;
        out[4 * g + 3] = ((b3 >> 6) | (b4 << 2)) & 0x3FF;
    }
}

/// `SampleInBall(c~)` (FIPS 204 Algorithm 29) with `tau = 39`.
fn sample_in_ball(c_tilde: &[u8], out: &mut [u32; N]) {
    let mut h = Shake::new(SHAKE256_RATE);
    h.absorb(c_tilde);
    h.finalize();
    let mut signs = [0u8; 8];
    h.squeeze(&mut signs);
    let mut signs = u64::from_le_bytes(signs);
    *out = [0u32; N];
    for i in N - TAU..N {
        let j = loop {
            let mut b = [0u8; 1];
            h.squeeze(&mut b);
            if (b[0] as usize) <= i {
                break b[0] as usize;
            }
        };
        out[i] = out[j];
        out[j] = if signs & 1 == 1 { Q - 1 } else { 1 };
        signs >>= 1;
    }
}

/// `(r1, r0)` of FIPS 204 `Decompose` for `gamma2 = (q - 1) / 88`.
fn decompose(r: u32) -> (u32, i32) {
    let alpha = 2 * GAMMA2;
    let mut r0 = (r % alpha) as i32;
    if r0 > GAMMA2 as i32 {
        r0 -= alpha as i32;
    }
    let diff = r as i32 - r0;
    if diff == (Q - 1) as i32 {
        (0, r0 - 1)
    } else {
        ((diff / alpha as i32) as u32, r0)
    }
}

/// FIPS 204 `UseHint` with `m = (q - 1) / (2 gamma2) = 44`.
fn use_hint(hint: bool, r: u32) -> u32 {
    let (r1, r0) = decompose(r);
    if !hint {
        r1
    } else if r0 > 0 {
        (r1 + 1) % 44
    } else {
        (r1 + 43) % 44
    }
}

/// `acc += A_ij o NTT(z_j)`, sampling `A_ij` (FIPS 204 `RejNTTPoly`) straight into the sum.
#[inline(never)]
fn accumulate_az(acc: &mut [u32; N], rho: &[u8], sig: &[u8], i: usize, j: usize) {
    let mut z_hat = [0u32; N];
    z_coeffs(sig, j, &mut z_hat);
    ntt(&mut z_hat);
    let mut xof = Shake::new(SHAKE128_RATE);
    xof.absorb(rho);
    xof.absorb(&[j as u8, i as u8]);
    xof.finalize();
    let mut buf = [0u8; SHAKE128_RATE];
    let mut idx = 0;
    while idx < N {
        xof.squeeze(&mut buf);
        let mut pos = 0;
        while pos + 3 <= SHAKE128_RATE && idx < N {
            let cand = (buf[pos] as u32 | (buf[pos + 1] as u32) << 8 | (buf[pos + 2] as u32) << 16) & 0x7F_FFFF;
            pos += 3;
            if cand < Q {
                acc[idx] = addq(acc[idx], mulq(cand, z_hat[idx]));
                idx += 1;
            }
        }
    }
}

/// `acc -= NTT(c) o NTT(t1_i 2^d)`.
#[inline(never)]
fn subtract_ct1(acc: &mut [u32; N], pk: &[u8], sig: &[u8], i: usize) {
    let mut c_hat = [0u32; N];
    sample_in_ball(&sig[..C_TILDE_LEN], &mut c_hat);
    ntt(&mut c_hat);
    let mut t_hat = [0u32; N];
    t1_coeffs(pk, i, &mut t_hat);
    for c in t_hat.iter_mut() {
        *c = (*c << D) % Q;
    }
    ntt(&mut t_hat);
    for k in 0..N {
        acc[k] = subq(acc[k], mulq(c_hat[k], t_hat[k]));
    }
}

/// `w1Encode(w1'_i)` (6 bits per coefficient).
#[inline(never)]
fn w1_row(pk: &[u8], sig: &[u8], i: usize, out: &mut [u8; W1_POLY_BYTES]) {
    let mut acc = [0u32; N];
    for j in 0..L {
        accumulate_az(&mut acc, &pk[..32], sig, i, j);
    }
    subtract_ct1(&mut acc, pk, sig, i);
    inv_ntt(&mut acc);
    let y = &sig[HINT_OFF..];
    let start = if i == 0 { 0 } else { y[OMEGA + i - 1] as usize };
    let end = y[OMEGA + i] as usize;
    let mut next = start;
    let mut w1 = [0u8; N];
    for (k, slot) in w1.iter_mut().enumerate() {
        let hint = next < end && y[next] as usize == k;
        if hint {
            next += 1;
        }
        *slot = use_hint(hint, acc[k]) as u8;
    }
    for g in 0..64 {
        let (c0, c1, c2, c3) = (w1[4 * g], w1[4 * g + 1], w1[4 * g + 2], w1[4 * g + 3]);
        out[3 * g] = c0 | (c1 << 6);
        out[3 * g + 1] = (c1 >> 2) | (c2 << 4);
        out[3 * g + 2] = (c2 >> 4) | (c3 << 2);
    }
}

/// Resumable `ML-DSA-44` verification state.
#[derive(Clone)]
pub struct Mldsa44Cursor {
    sponge: Shake,
    next_row: u8,
}

impl Mldsa44Cursor {
    /// Length and encoding checks, `mu`, and the start of the challenge sponge. `None` rejects.
    pub fn begin(pk: &[u8], msg: &[u8], ctx: &[u8], sig: &[u8]) -> Option<Self> {
        if pk.len() != MLDSA44_PK_LEN
            || sig.len() != MLDSA44_SIG_LEN
            || ctx.len() > 255
            || !hints_well_formed(sig)
            || !z_in_range(sig)
        {
            return None;
        }
        let mut tr = [0u8; 64];
        let mut h = Shake::new(SHAKE256_RATE);
        h.absorb(pk);
        h.finalize();
        h.squeeze(&mut tr);
        let mut mu = [0u8; 64];
        let mut h = Shake::new(SHAKE256_RATE);
        h.absorb(&tr);
        h.absorb(&[0, ctx.len() as u8]);
        h.absorb(ctx);
        h.absorb(msg);
        h.finalize();
        h.squeeze(&mut mu);
        let mut sponge = Shake::new(SHAKE256_RATE);
        sponge.absorb(&mu);
        Some(Self { sponge, next_row: 0 })
    }

    /// Rows of `w1'` already absorbed (`0..=4`).
    pub fn rows_done(&self) -> usize {
        self.next_row as usize
    }

    /// Process up to `max_rows` further rows. `pk` and `sig` must be the bytes given to [`Self::begin`].
    pub fn step_rows(&mut self, pk: &[u8], sig: &[u8], max_rows: usize) {
        if pk.len() != MLDSA44_PK_LEN || sig.len() != MLDSA44_SIG_LEN {
            return;
        }
        let mut done = 0;
        while (self.next_row as usize) < K && done < max_rows {
            let mut enc = [0u8; W1_POLY_BYTES];
            w1_row(pk, sig, self.next_row as usize, &mut enc);
            self.sponge.absorb(&enc);
            self.next_row += 1;
            done += 1;
        }
    }

    /// `true` iff every row is done and `c~' == c~`.
    pub fn finish(&self, sig: &[u8]) -> bool {
        if self.next_row as usize != K || sig.len() != MLDSA44_SIG_LEN {
            return false;
        }
        let mut sponge = self.sponge.clone();
        sponge.finalize();
        let mut c_prime = [0u8; C_TILDE_LEN];
        sponge.squeeze(&mut c_prime);
        c_prime[..] == sig[..C_TILDE_LEN]
    }

    pub fn to_bytes(&self) -> [u8; MLDSA44_CURSOR_LEN] {
        let mut out = [0u8; MLDSA44_CURSOR_LEN];
        for (dst, word) in out.chunks_exact_mut(8).zip(self.sponge.st.iter()) {
            dst.copy_from_slice(&word.to_le_bytes());
        }
        out[200] = self.sponge.pos as u8;
        out[201] = self.next_row;
        out
    }

    pub fn from_bytes(src: &[u8]) -> Option<Self> {
        if src.len() != MLDSA44_CURSOR_LEN || src[200] as usize >= SHAKE256_RATE || src[201] as usize > K {
            return None;
        }
        let mut sponge = Shake::new(SHAKE256_RATE);
        for (word, chunk) in sponge.st.iter_mut().zip(src[..200].chunks_exact(8)) {
            *word = u64::from_le_bytes(chunk.try_into().unwrap());
        }
        sponge.pos = src[200] as usize;
        Some(Self { sponge, next_row: src[201] })
    }
}

/// FIPS 204 `ML-DSA.Verify(pk, M, sig, ctx)` for `ML-DSA-44` (pure, no pre-hash).
pub fn mldsa44_verify(pk: &[u8], msg: &[u8], ctx: &[u8], sig: &[u8]) -> bool {
    let Some(mut cursor) = Mldsa44Cursor::begin(pk, msg, ctx, sig) else {
        return false;
    };
    cursor.step_rows(pk, sig, K);
    cursor.finish(sig)
}

/// [`derive_mldsa44_seed`] domain turning a worker's `Ed448` seed into its `ML-DSA-44` seed
/// (`WORKER_MLDSA44_SEED_DOMAIN` in `dark-pouw/dpw-receipt.h`).
pub const WORKER_MLDSA44_SEED_DOMAIN: &[u8] = b"dreggference/mldsa44-seed/v1";

/// `SHAKE256(domain || seed, 32)`: the `ML-DSA-44` key-generation seed `xi` derived from another
/// secret seed, so one secret file holds both a classical identity and its post-quantum key.
pub fn derive_mldsa44_seed(domain: &[u8], seed: &[u8]) -> [u8; 32] {
    let mut h = Shake::new(SHAKE256_RATE);
    h.absorb(domain);
    h.absorb(seed);
    h.finalize();
    let mut xi = [0u8; 32];
    h.squeeze(&mut xi);
    xi
}
