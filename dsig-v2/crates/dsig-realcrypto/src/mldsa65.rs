//! FIPS 204 (August 2024) ML-DSA-65 signature verification.
//!
//! Implements Algorithm 3 (`ML-DSA.Verify`, pure, with a context string) and Algorithm 8
//! (`ML-DSA.Verify_internal`) for the ML-DSA-65 parameter set of Table 1. SHAKE128/SHAKE256
//! are sponges over [`dsig_field::keccak::keccak_f`]; [`verify_trace`] additionally records every
//! Keccak-f input state together with the decoded and intermediate values a circuit has to
//! constrain.
//!
//! Arithmetic is plain reduction modulo `q` on `i64`.

use dsig_field::keccak::{Fips202Sponge, RATE as SHAKE256_RATE, RATE_128 as SHAKE128_RATE, State, keccak_f};
pub use dsig_field::keccak::{shake128, shake256};

/// The modulus `q = 2^23 - 2^13 + 1`.
pub const Q: i64 = 8_380_417;
/// Polynomial degree `n`.
pub const N: usize = 256;
/// Dropped bits of `t`, `d`.
pub const D: u32 = 13;
/// Number of `±1` coefficients of the challenge, `tau`.
pub const TAU: usize = 49;
/// Collision strength `lambda`; `c_tilde` has `lambda / 4 = 48` bytes.
pub const LAMBDA: usize = 192;
/// Byte length of the commitment hash `c_tilde`.
pub const CTILDE_BYTES: usize = LAMBDA / 4;
/// Coefficient range of `y`, `gamma1 = 2^19`.
pub const GAMMA1: i64 = 1 << 19;
/// Low-order rounding range, `gamma2 = (q - 1) / 32`.
pub const GAMMA2: i64 = (Q - 1) / 32;
/// Rows of `A`.
pub const K: usize = 6;
/// Columns of `A`.
pub const L: usize = 5;
/// Private-key coefficient range `eta`.
pub const ETA: i64 = 4;
/// `beta = tau * eta`.
pub const BETA: i64 = TAU as i64 * ETA;
/// Maximum number of ones in the hint, `omega`.
pub const OMEGA: usize = 55;

/// Encoded public key length (Table 2).
pub const PK_BYTES: usize = 32 + K * 320;
/// Encoded signature length (Table 2).
pub const SIG_BYTES: usize = CTILDE_BYTES + L * 640 + OMEGA + K;
/// Byte length of `w1Encode(w1)` (Algorithm 28): `k` polynomials of 4-bit coefficients.
pub const W1_BYTES: usize = K * N / 2;

const _: () = assert!(PK_BYTES == 1952 && SIG_BYTES == 3309);

/// A polynomial in `R_q` with coefficients in `[0, q)`.
type Poly = [i64; N];

// ---------------------------------------------------------------------------------------------
// SHAKE (FIPS 202) over `dsig_field::keccak::Fips202Sponge`, logging every permutation input.
// ---------------------------------------------------------------------------------------------

/// Which hash invocation of Algorithm 8 a Keccak-f call belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeccakSite {
    /// `RejNTTPoly(rho || s || r)` for entry `A[r][s]` (Algorithms 30, 32; SHAKE128).
    ExpandA { r: u8, s: u8 },
    /// `tr = H(pk, 64)` (Algorithm 8 step 6).
    Tr,
    /// `mu = H(tr || M', 64)` (Algorithm 8 step 7).
    Mu,
    /// `SampleInBall(c_tilde)` (Algorithm 29).
    SampleInBall,
    /// `c_tilde' = H(mu || w1Encode(w1'), lambda / 4)` (Algorithm 8 step 12).
    Commitment,
}

#[derive(Default)]
struct KeccakLog {
    inputs: Vec<State>,
    sites: Vec<KeccakSite>,
}

struct Shake<'a, const RATE_BYTES: usize> {
    inner: Fips202Sponge<RATE_BYTES>,
    site: KeccakSite,
    log: &'a mut KeccakLog,
}

impl<'a, const RATE_BYTES: usize> Shake<'a, RATE_BYTES> {
    fn new(site: KeccakSite, log: &'a mut KeccakLog) -> Self {
        Self { inner: Fips202Sponge::new(), site, log }
    }

    fn absorb(&mut self, data: &[u8]) {
        let site = self.site;
        let log = &mut *self.log;
        self.inner.absorb_with(data, |st| {
            log.inputs.push(*st);
            log.sites.push(site);
            keccak_f(st);
        });
    }

    fn squeeze(&mut self, out: &mut [u8]) {
        let site = self.site;
        let log = &mut *self.log;
        self.inner.squeeze_with(0x1F, out, |st| {
            log.inputs.push(*st);
            log.sites.push(site);
            keccak_f(st);
        });
    }

    fn squeeze_byte(&mut self) -> u8 {
        let mut b = [0u8];
        self.squeeze(&mut b);
        b[0]
    }
}

/// `H(parts[0] || parts[1] || ..., OUT)`, logged under `site`.
fn h_logged<const OUT: usize>(parts: &[&[u8]], site: KeccakSite, log: &mut KeccakLog) -> [u8; OUT] {
    let mut s = Shake::<SHAKE256_RATE>::new(site, log);
    for p in parts {
        s.absorb(p);
    }
    let mut out = [0u8; OUT];
    s.squeeze(&mut out);
    out
}

// ---------------------------------------------------------------------------------------------
// NTT (Algorithms 41, 42)
// ---------------------------------------------------------------------------------------------

const fn pow_mod(mut b: i64, mut e: u32) -> i64 {
    let mut r = 1i64;
    b %= Q;
    while e > 0 {
        if e & 1 == 1 {
            r = r * b % Q;
        }
        b = b * b % Q;
        e >>= 1;
    }
    r
}

/// `zetas[m] = 1753^BitRev8(m) mod q` (Appendix B).
const ZETAS: [i64; N] = {
    let mut z = [0i64; N];
    let mut m = 0;
    while m < N {
        z[m] = pow_mod(1753, (m as u8).reverse_bits() as u32);
        m += 1;
    }
    z
};

/// `256^{-1} mod q` (Algorithm 42 step 21).
const N_INV: i64 = 8_347_681;

const _: () = assert!(N_INV * 256 % Q == 1);

/// Algorithm 41 `NTT` on coefficients in `[0, q)`.
pub fn ntt(w: &mut Poly) {
    let mut m = 0;
    let mut len = 128;
    while len >= 1 {
        let mut start = 0;
        while start < N {
            m += 1;
            let z = ZETAS[m];
            for j in start..start + len {
                let t = z * w[j + len] % Q;
                w[j + len] = (w[j] - t).rem_euclid(Q);
                w[j] = (w[j] + t) % Q;
            }
            start += 2 * len;
        }
        len /= 2;
    }
}

/// Algorithm 42 `NTT^{-1}`.
pub fn ntt_inv(w: &mut Poly) {
    let mut m = N;
    let mut len = 1;
    while len < N {
        let mut start = 0;
        while start < N {
            m -= 1;
            let z = Q - ZETAS[m];
            for j in start..start + len {
                let t = w[j];
                w[j] = (t + w[j + len]) % Q;
                w[j + len] = z * (t - w[j + len]).rem_euclid(Q) % Q;
            }
            start += 2 * len;
        }
        len *= 2;
    }
    for c in w.iter_mut() {
        *c = *c * N_INV % Q;
    }
}

// ---------------------------------------------------------------------------------------------
// Sampling (Algorithms 29, 30, 32)
// ---------------------------------------------------------------------------------------------

/// Algorithm 30 `RejNTTPoly(rho')` with `rho' = rho || s || r`, using Algorithm 14
/// `CoeffFromThreeBytes`.
fn rej_ntt_poly(rho: &[u8; 32], r: u8, s: u8, log: &mut KeccakLog) -> Poly {
    let mut g = Shake::<SHAKE128_RATE>::new(KeccakSite::ExpandA { r, s }, log);
    g.absorb(rho);
    g.absorb(&[s, r]);
    let mut a = [0i64; N];
    let mut j = 0;
    while j < N {
        let mut b = [0u8; 3];
        g.squeeze(&mut b);
        let z = (((b[2] & 0x7F) as i64) << 16) | ((b[1] as i64) << 8) | b[0] as i64;
        if z < Q {
            a[j] = z;
            j += 1;
        }
    }
    a
}

/// Algorithm 32 `ExpandA(rho)`: `A_hat[r][s] = RejNTTPoly(rho || IntegerToBytes(s, 1) ||
/// IntegerToBytes(r, 1))`.
fn expand_a(rho: &[u8; 32], log: &mut KeccakLog) -> Vec<[Poly; L]> {
    (0..K as u8)
        .map(|r| core::array::from_fn(|s| rej_ntt_poly(rho, r, s as u8, log)))
        .collect()
}

/// Algorithm 32 `ExpandA(rho)`: `A_hat[r][s]` for `r < k`, `s < l`, coefficients in `[0, q)`.
pub fn expand_a_hat(rho: &[u8; 32]) -> Vec<[[i64; N]; L]> {
    expand_a(rho, &mut KeccakLog::default())
}

/// Algorithm 8 step 9: `w'_approx = NTT^{-1}(A_hat o NTT(z) - NTT(c) o NTT(t1 * 2^d))`,
/// coefficients in `[0, q)`. `z` and `c` are centered.
pub fn w_approx(a_hat: &[[[i64; N]; L]], t1: &[[u16; N]], c: &[i32; N], z: &[[i32; N]]) -> Vec<[i64; N]> {
    let to_poly = |f: &dyn Fn(usize) -> i64| -> Poly { core::array::from_fn(|i| f(i).rem_euclid(Q)) };
    let mut c_hat = to_poly(&|i| c[i] as i64);
    ntt(&mut c_hat);
    let z_hat: Vec<Poly> = z
        .iter()
        .map(|zi| {
            let mut p = to_poly(&|j| zi[j] as i64);
            ntt(&mut p);
            p
        })
        .collect();
    (0..K)
        .map(|r| {
            let mut t_hat = to_poly(&|j| (t1[r][j] as i64) << D);
            ntt(&mut t_hat);
            let mut acc: Poly = core::array::from_fn(|j| (Q - c_hat[j] * t_hat[j] % Q) % Q);
            for (a, zs) in a_hat[r].iter().zip(&z_hat) {
                for j in 0..N {
                    acc[j] = (acc[j] + a[j] * zs[j]) % Q;
                }
            }
            ntt_inv(&mut acc);
            acc
        })
        .collect()
}

/// `A = NTT^{-1}(A_hat)`: the coefficient form of every entry of `A_hat`, in `[0, q)`.
pub fn a_from_a_hat(a_hat: &[[[i64; N]; L]]) -> Vec<[[i64; N]; L]> {
    a_hat
        .iter()
        .map(|row| {
            core::array::from_fn(|s| {
                let mut p = row[s];
                ntt_inv(&mut p);
                p
            })
        })
        .collect()
}

/// `P = sum_s A_rs z_s - 2^d c t1_r` over `Z[X]`, unreduced: `2 n - 1` coefficients. `a_row` is
/// row `r` of `A` in coefficient form, `z` and `c` centered. Every coefficient is below
/// `l n q gamma1 + n 2^(d + 10) < 2^53` in absolute value.
pub fn residue_product(a_row: &[[i64; N]; L], t1_r: &[u16; N], c: &[i32; N], z: &[[i32; N]]) -> Vec<i64> {
    let mut p = vec![0i64; 2 * N - 1];
    for (a, zs) in a_row.iter().zip(z) {
        for i in 0..N {
            for j in 0..N {
                p[i + j] += a[i] * zs[j] as i64;
            }
        }
    }
    for i in 0..N {
        let t = (t1_r[i] as i64) << D;
        for j in 0..N {
            p[i + j] -= t * c[j] as i64;
        }
    }
    p
}

/// Algorithm 29 `SampleInBall` reading only the first `blocks` rate blocks of
/// `SHAKE256(c_tilde)`, as Lean `Dsig.Emit.MlDsa.sampleInBall blocks`: `None` when they run out
/// before every index is placed; otherwise the streaming sampler's result.
pub fn sample_in_ball_blocks(c_tilde: &[u8; CTILDE_BYTES], blocks: usize) -> Option<[i32; N]> {
    let mut s = vec![0u8; SHAKE256_RATE * blocks];
    shake256(c_tilde, &mut s);
    let signs = u64::from_le_bytes(s[..8].try_into().expect("8 bytes"));
    let mut c = [0i32; N];
    let mut bytes = s[8..].iter();
    for i in (N - TAU)..N {
        let j = loop {
            let j = *bytes.next()? as usize;
            if j <= i {
                break j;
            }
        };
        c[i] = c[j];
        c[j] = if (signs >> (i + TAU - N)) & 1 == 1 { -1 } else { 1 };
    }
    Some(c)
}

/// Algorithm 29 `SampleInBall(rho)` on the full `lambda / 4`-byte `c_tilde`. Coefficients in
/// `{-1, 0, 1}`.
fn sample_in_ball(c_tilde: &[u8; CTILDE_BYTES], log: &mut KeccakLog) -> [i32; N] {
    let mut c = [0i32; N];
    let mut hs = Shake::<SHAKE256_RATE>::new(KeccakSite::SampleInBall, log);
    hs.absorb(c_tilde);
    let mut s = [0u8; 8];
    hs.squeeze(&mut s);
    let signs = u64::from_le_bytes(s);
    for i in (N - TAU)..N {
        let mut j = hs.squeeze_byte() as usize;
        while j > i {
            j = hs.squeeze_byte() as usize;
        }
        c[i] = c[j];
        c[j] = if (signs >> (i + TAU - N)) & 1 == 1 { -1 } else { 1 };
    }
    c
}

// ---------------------------------------------------------------------------------------------
// Rounding (Algorithms 36, 40)
// ---------------------------------------------------------------------------------------------

/// Algorithm 36 `Decompose(r)`: `r = r1 * 2 gamma2 + r0` with `r0` centered in
/// `(-gamma2, gamma2]`, except that `r+ - r0 = q - 1` maps to `(0, r0 - 1)`.
pub fn decompose(r: i64) -> (i64, i64) {
    let rp = r.rem_euclid(Q);
    let mut r0 = rp % (2 * GAMMA2);
    if r0 > GAMMA2 {
        r0 -= 2 * GAMMA2;
    }
    if rp - r0 == Q - 1 { (0, r0 - 1) } else { ((rp - r0) / (2 * GAMMA2), r0) }
}

/// Algorithm 37 `HighBits(r)`.
pub fn high_bits(r: i64) -> i64 {
    decompose(r).0
}

/// Algorithm 40 `UseHint(h, r)` with `m = (q - 1) / (2 gamma2) = 16`.
pub fn use_hint(h: bool, r: i64) -> i64 {
    const M: i64 = (Q - 1) / (2 * GAMMA2);
    let (r1, r0) = decompose(r);
    match (h, r0 > 0) {
        (true, true) => (r1 + 1).rem_euclid(M),
        (true, false) => (r1 - 1).rem_euclid(M),
        (false, _) => r1,
    }
}

// ---------------------------------------------------------------------------------------------
// Encodings (Algorithms 16-28)
// ---------------------------------------------------------------------------------------------

/// Little-endian bit field `[off, off + width)` of `bytes` (`width <= 32`).
fn read_bits(bytes: &[u8], off: usize, width: usize) -> u32 {
    let mut v = 0u64;
    let first = off / 8;
    let last = (off + width - 1) / 8;
    for (k, &b) in bytes[first..=last].iter().enumerate() {
        v |= (b as u64) << (8 * k);
    }
    ((v >> (off % 8)) & ((1u64 << width) - 1)) as u32
}

/// A decoded ML-DSA-65 public key (Algorithm 23 `pkDecode`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicKey {
    /// Seed of `A`.
    pub rho: [u8; 32],
    /// `t1`, `k` polynomials of 10-bit coefficients (Algorithm 18 `SimpleBitUnpack`).
    pub t1: Vec<[u16; N]>,
    /// The encoded key, hashed into `tr`.
    pub bytes: Vec<u8>,
}

impl PublicKey {
    /// Algorithm 23 `pkDecode`. Every 10-bit pattern is a valid `t1` coefficient, so only the
    /// length is checked.
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != PK_BYTES {
            return None;
        }
        let rho: [u8; 32] = b[..32].try_into().ok()?;
        let t1 = b[32..]
            .chunks_exact(320)
            .map(|z| core::array::from_fn(|i| read_bits(z, 10 * i, 10) as u16))
            .collect();
        Some(Self { rho, t1, bytes: b.to_vec() })
    }
}

/// A decoded ML-DSA-65 signature (Algorithm 27 `sigDecode`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    /// Commitment hash `c_tilde`.
    pub c_tilde: [u8; CTILDE_BYTES],
    /// Response `z`, `l` polynomials with centered coefficients in `[-gamma1 + 1, gamma1]`.
    pub z: Vec<[i32; N]>,
    /// Hint `h`, `k` polynomials of 0/1 coefficients.
    pub h: Vec<[bool; N]>,
}

impl Signature {
    /// Algorithm 27 `sigDecode`; `None` on a wrong length or when Algorithm 21 returns `⊥`.
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != SIG_BYTES {
            return None;
        }
        let c_tilde: [u8; CTILDE_BYTES] = b[..CTILDE_BYTES].try_into().ok()?;
        let zb = &b[CTILDE_BYTES..CTILDE_BYTES + L * 640];
        let z = zb.chunks_exact(640).map(bit_unpack_gamma1).collect();
        let h = hint_bit_unpack(&b[CTILDE_BYTES + L * 640..])?;
        Some(Self { c_tilde, z, h })
    }

    /// Algorithm 26 `sigEncode`, the inverse of [`Signature::from_bytes`]. Panics on what the encoding
    /// cannot hold: another number of polynomials, a `z` coefficient outside `[-gamma1 + 1, gamma1]`,
    /// or more than `omega` ones in `h`.
    pub fn to_bytes(&self) -> Vec<u8> {
        assert!(self.z.len() == L && self.h.len() == K, "l polynomials in z and k in h");
        assert!(self.z.iter().flatten().all(|&c| (1 - GAMMA1..=GAMMA1).contains(&(c as i64))), "z coefficient out of range");
        assert!(self.h.iter().flatten().filter(|&&b| b).count() <= OMEGA, "more than omega hints");
        let mut out = self.c_tilde.to_vec();
        for p in &self.z {
            let mut acc = 0u64;
            let mut nbits = 0;
            for &c in p {
                acc |= ((GAMMA1 - c as i64) as u64) << nbits;
                nbits += 20;
                while nbits >= 8 {
                    out.push(acc as u8);
                    acc >>= 8;
                    nbits -= 8;
                }
            }
        }
        let mut y = [0u8; OMEGA + K];
        let mut index = 0;
        for (i, p) in self.h.iter().enumerate() {
            for (j, &bit) in p.iter().enumerate() {
                if bit {
                    y[index] = j as u8;
                    index += 1;
                }
            }
            y[OMEGA + i] = index as u8;
        }
        out.extend_from_slice(&y);
        out
    }
}

/// Algorithm 19 `BitUnpack(v, gamma1 - 1, gamma1)`: 20-bit fields `x`, coefficient `gamma1 - x`.
fn bit_unpack_gamma1(v: &[u8]) -> [i32; N] {
    core::array::from_fn(|i| (GAMMA1 - read_bits(v, 20 * i, 20) as i64) as i32)
}

/// Algorithm 21 `HintBitUnpack(y)`, with all of its `⊥` conditions: per-polynomial cumulative
/// counts must be non-decreasing and at most `omega`, indices within a polynomial strictly
/// increasing, and the unused index bytes zero.
fn hint_bit_unpack(y: &[u8]) -> Option<Vec<[bool; N]>> {
    debug_assert_eq!(y.len(), OMEGA + K);
    let mut h = vec![[false; N]; K];
    let mut index = 0usize;
    for (i, hi) in h.iter_mut().enumerate() {
        let end = y[OMEGA + i] as usize;
        if end < index || end > OMEGA {
            return None;
        }
        let first = index;
        while index < end {
            if index > first && y[index - 1] >= y[index] {
                return None;
            }
            hi[y[index] as usize] = true;
            index += 1;
        }
    }
    if y[index..OMEGA].iter().any(|&b| b != 0) {
        return None;
    }
    Some(h)
}

/// Algorithm 28 `w1Encode(w1)`: `SimpleBitPack(w1[i], 15)`, 4 bits per coefficient.
pub fn w1_encode(w1: &[[u8; N]]) -> Vec<u8> {
    w1.iter().flat_map(|p| p.chunks_exact(2).map(|c| c[0] | (c[1] << 4))).collect()
}

/// `||z||_inf < gamma1 - beta` (Algorithm 8 step 13, first conjunct).
pub fn z_norm_ok(z: &[[i32; N]]) -> bool {
    z.iter().flatten().all(|&c| (c as i64).abs() < GAMMA1 - BETA)
}

// ---------------------------------------------------------------------------------------------
// Verification (Algorithms 3, 8)
// ---------------------------------------------------------------------------------------------

/// The witness of one run of Algorithm 8 `ML-DSA.Verify_internal`.
#[derive(Clone, Debug)]
pub struct VerifyTrace {
    /// Decoded public key (`rho`, `t1`).
    pub pk: PublicKey,
    /// Commitment hash `c_tilde` from the signature.
    pub c_tilde: [u8; CTILDE_BYTES],
    /// Response `z` (`l` polynomials, centered coefficients).
    pub z: Vec<[i32; N]>,
    /// Hint `h` (`k` polynomials).
    pub h: Vec<[bool; N]>,
    /// `tr = H(pk, 64)`.
    pub tr: [u8; 64],
    /// `mu = H(tr || M', 64)`.
    pub mu: [u8; 64],
    /// Challenge `c = SampleInBall(c_tilde)`, coefficients in `{-1, 0, 1}`.
    pub c: [i32; N],
    /// `w'_approx = NTT^{-1}(A_hat o NTT(z) - NTT(c) o NTT(t1 * 2^d))`, coefficients in `[0, q)`.
    pub w_approx: Vec<[i64; N]>,
    /// `w1' = UseHint(h, w'_approx)` (`k` polynomials, coefficients in `[0, 16)`).
    pub w1: Vec<[u8; N]>,
    /// Recomputed `c_tilde' = H(mu || w1Encode(w1'), lambda / 4)`.
    pub c_tilde_prime: [u8; CTILDE_BYTES],
    /// Every Keccak-f[1600] input state, in call order.
    pub keccak_inputs: Vec<State>,
    /// The hash invocation each entry of `keccak_inputs` belongs to.
    pub keccak_sites: Vec<KeccakSite>,
    /// `||z||_inf < gamma1 - beta`.
    pub z_norm_ok: bool,
    /// `c_tilde == c_tilde'`.
    pub c_tilde_ok: bool,
    /// `z_norm_ok && c_tilde_ok`: the return value of Algorithm 8.
    pub accepted: bool,
}

/// Algorithm 8 `ML-DSA.Verify_internal(pk, M', sigma)` with its full witness. `None` when `pk` or
/// `sig` has the wrong length or the hint encoding is malformed (step 3, `h = ⊥`).
pub fn verify_trace(pk: &[u8], m_prime: &[u8], sig: &[u8]) -> Option<VerifyTrace> {
    let pk = PublicKey::from_bytes(pk)?;
    let Signature { c_tilde, z, h } = Signature::from_bytes(sig)?;
    let mut log = KeccakLog::default();

    let a_hat = expand_a(&pk.rho, &mut log);
    let tr: [u8; 64] = h_logged(&[&pk.bytes], KeccakSite::Tr, &mut log);
    let mu: [u8; 64] = h_logged(&[&tr, m_prime], KeccakSite::Mu, &mut log);
    let c = sample_in_ball(&c_tilde, &mut log);

    let w_approx = w_approx(&a_hat, &pk.t1, &c, &z);
    let w1: Vec<[u8; N]> =
        w_approx.iter().zip(&h).map(|(w, hr)| core::array::from_fn(|j| use_hint(hr[j], w[j]) as u8)).collect();

    let c_tilde_prime: [u8; CTILDE_BYTES] =
        h_logged(&[&mu, &w1_encode(&w1)], KeccakSite::Commitment, &mut log);
    let z_norm_ok = z_norm_ok(&z);
    let c_tilde_ok = c_tilde == c_tilde_prime;
    Some(VerifyTrace {
        pk,
        c_tilde,
        z,
        h,
        tr,
        mu,
        c,
        w_approx,
        w1,
        c_tilde_prime,
        keccak_inputs: log.inputs,
        keccak_sites: log.sites,
        z_norm_ok,
        c_tilde_ok,
        accepted: z_norm_ok && c_tilde_ok,
    })
}

/// Algorithm 8 `ML-DSA.Verify_internal` on the already-formatted message `M'`.
pub fn verify_internal(pk: &[u8], m_prime: &[u8], sig: &[u8]) -> bool {
    verify_trace(pk, m_prime, sig).is_some_and(|t| t.accepted)
}

/// Algorithm 3 step 5: `M' = IntegerToBytes(0, 1) || IntegerToBytes(|ctx|, 1) || ctx || M`, or
/// `None` when `|ctx| > 255`.
pub fn format_message(msg: &[u8], ctx: &[u8]) -> Option<Vec<u8>> {
    let len = u8::try_from(ctx.len()).ok()?;
    let mut m = Vec::with_capacity(2 + ctx.len() + msg.len());
    m.extend_from_slice(&[0, len]);
    m.extend_from_slice(ctx);
    m.extend_from_slice(msg);
    Some(m)
}

/// Algorithm 3 `ML-DSA.Verify(pk, M, sigma, ctx)` (pure ML-DSA, `|ctx| <= 255`).
pub fn verify(pk: &[u8], msg: &[u8], ctx: &[u8], sig: &[u8]) -> bool {
    format_message(msg, ctx).is_some_and(|m| verify_internal(pk, &m, sig))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hex;

    #[test]
    fn shake_empty_vectors() {
        let mut o = [0u8; 32];
        shake128(b"", &mut o);
        assert_eq!(o.to_vec(), hex("7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26"));
        shake256(b"", &mut o);
        assert_eq!(o.to_vec(), hex("46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"));
    }

    #[test]
    fn shake_multiblock_vectors() {
        // Python hashlib: shake_128(bytes(range(256)) * 2).hexdigest(400)[-64:], and likewise.
        let input: Vec<u8> = (0..512).map(|i| i as u8).collect();
        let mut o = [0u8; 400];
        shake128(&input, &mut o);
        assert_eq!(o[368..].to_vec(), hex(SHAKE128_512_TAIL));
        shake256(&input, &mut o);
        assert_eq!(o[368..].to_vec(), hex(SHAKE256_512_TAIL));
        let mut a = [0u8; 168];
        let mut b = [0u8; 136];
        shake128(&input[..168], &mut a);
        shake256(&input[..136], &mut b);
        assert_eq!(a[..16].to_vec(), hex(SHAKE128_RATE_HEAD));
        assert_eq!(b[..16].to_vec(), hex(SHAKE256_RATE_HEAD));
    }

    const SHAKE128_512_TAIL: &str = "82cf694b47aa92dba1d24cde24937bad87de4eb7d263145c18d0ce38f2a0212e";
    const SHAKE256_512_TAIL: &str = "7c2c81aeb75ef26dbceca2e57798cb51e083e7e83b2fd42354031cbfb4f49bfc";
    const SHAKE128_RATE_HEAD: &str = "f15277eb61c4908d44a2853f3cde071a";
    const SHAKE256_RATE_HEAD: &str = "b7ff4073b3f5a8eabd6e17705ca7f676";

    #[test]
    fn ntt_roundtrip_and_convolution() {
        let a: Poly = core::array::from_fn(|i| (i as i64 * 7919 + 3) % Q);
        let b: Poly = core::array::from_fn(|i| (i as i64 * i as i64 * 31 + 11) % Q);
        let mut x = a;
        ntt(&mut x);
        ntt_inv(&mut x);
        assert_eq!(x, a);
        // Negacyclic schoolbook product in Z_q[X]/(X^256 + 1).
        let mut want = [0i64; N];
        for i in 0..N {
            for j in 0..N {
                let p = a[i] * b[j] % Q;
                let k = i + j;
                if k < N {
                    want[k] = (want[k] + p) % Q;
                } else {
                    want[k - N] = (want[k - N] - p).rem_euclid(Q);
                }
            }
        }
        let (mut ah, mut bh) = (a, b);
        ntt(&mut ah);
        ntt(&mut bh);
        let mut prod: Poly = core::array::from_fn(|i| ah[i] * bh[i] % Q);
        ntt_inv(&mut prod);
        assert_eq!(prod, want);
    }

    #[test]
    fn zetas_table_anchors() {
        assert_eq!(ZETAS[0], 1);
        assert_eq!(ZETAS[1], 4_808_194);
        assert_eq!(ZETAS[2], 3_765_607);
    }

    #[test]
    fn decompose_reconstructs() {
        for r in (0..Q).step_by(997).chain([0, 1, GAMMA2, GAMMA2 + 1, Q - GAMMA2, Q - 2, Q - 1]) {
            let (r1, r0) = decompose(r);
            assert!((0..16).contains(&r1));
            assert!((-GAMMA2..=GAMMA2).contains(&r0));
            assert_eq!((r1 * 2 * GAMMA2 + r0).rem_euclid(Q), r);
        }
        assert_eq!(decompose(Q - 1), (0, -1));
    }

    #[test]
    fn z_norm_boundary() {
        let mut z = vec![[0i32; N]; L];
        z[2][17] = (GAMMA1 - BETA - 1) as i32;
        assert!(z_norm_ok(&z));
        z[2][17] = -((GAMMA1 - BETA - 1) as i32);
        assert!(z_norm_ok(&z));
        z[2][17] = (GAMMA1 - BETA) as i32;
        assert!(!z_norm_ok(&z));
        z[2][17] = -((GAMMA1 - BETA) as i32);
        assert!(!z_norm_ok(&z));
    }

    #[test]
    fn signature_encoding_holds_its_bounds_and_nothing_beyond() {
        let mut s = Signature { c_tilde: [9; CTILDE_BYTES], z: vec![[0; N]; L], h: vec![[false; N]; K] };
        (s.z[0][0], s.z[4][255]) = (GAMMA1 as i32, 1 - GAMMA1 as i32);
        s.h[5][..OMEGA].fill(true);
        assert_eq!(Signature::from_bytes(&s.to_bytes()), Some(s.clone()));
        let refused = |s: Signature| std::panic::catch_unwind(move || s.to_bytes()).is_err();
        let mut bad = s.clone();
        bad.h[0][0] = true;
        assert!(refused(bad), "omega + 1 hints");
        let mut bad = s.clone();
        bad.z[1][7] = -(GAMMA1 as i32);
        assert!(refused(bad), "z = -gamma1");
    }

    #[test]
    fn hint_unpack_rejections() {
        let mut y = [0u8; OMEGA + K];
        assert!(hint_bit_unpack(&y).is_some());
        // Two ones in poly 0 at indices 3, 9; one in poly 1 at 4.
        y[..3].copy_from_slice(&[3, 9, 4]);
        y[OMEGA..].copy_from_slice(&[2, 3, 3, 3, 3, 3]);
        let h = hint_bit_unpack(&y).unwrap();
        assert!(h[0][3] && h[0][9] && h[1][4]);
        let mut bad = y;
        bad[OMEGA + 5] = OMEGA as u8 + 1;
        assert!(hint_bit_unpack(&bad).is_none(), "count beyond omega");
        let mut bad = y;
        bad[OMEGA + 1] = 1;
        assert!(hint_bit_unpack(&bad).is_none(), "decreasing cumulative count");
        let mut bad = y;
        bad[..2].copy_from_slice(&[9, 3]);
        assert!(hint_bit_unpack(&bad).is_none(), "decreasing indices");
        let mut bad = y;
        bad[1] = 3;
        assert!(hint_bit_unpack(&bad).is_none(), "repeated index");
        let mut bad = y;
        bad[OMEGA - 1] = 1;
        assert!(hint_bit_unpack(&bad).is_none(), "nonzero padding");
    }
}
