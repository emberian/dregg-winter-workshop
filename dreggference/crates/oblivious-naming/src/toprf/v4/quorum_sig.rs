// SPDX-License-Identifier: AGPL-3.0-or-later
//! One signature of a committee of up to 1,024 seats (`DRGCER05`).
//!
//! The verifier holds a key `(rho, beta2, b_hat)`, a 32-byte message and a signature
//! `(pool, ctr, c_tilde, z, z')` and knows nothing of the threshold, the committee's size or who
//! signed. It accepts when `z, z', b_hat` are canonical, `|(z, z')|_inf <= 2^52 - 1` and
//! `|z|^2 + |z'|^2 <= beta2` on centred representatives, the challenge `c = ball(c_tilde)` is
//! ternary of weight 32 under the cap `256 |(c c*)^4|^2 <= 256^8`, and
//! `c_tilde = H(digest(vk), pool, ctr, msg, w)` for `w = A z + z' - c b` in
//! `Z_q[X]/(X^256 + 1)`, `q = 2^56 - 2^35 + 2^30 + 1`, `A = expand(rho)` of 11 by 11 polynomials.
//! The Lean model is `PanZk.Zkvm.QuorumCert` (`certVerify`, `Accepts`, `cert_accept_iff`); the key and
//! the matrix are stored transformed, which the model calls `decode`.
//!
//! The second half of the file is a signer for tests: a dealer that holds the key polynomial and a
//! pool's nonce polynomial, seats that answer with a partial and its opening, and the combiner that
//! checks each seat against its anchors and names the first that fails. Its secrets are uniform in
//! small intervals and its pools have one column, so it shows that the algebra and the norms work
//! for a threshold `t` of `n <= 1024`; it is not the paper's Gaussian pools and makes no claim of
//! secrecy.
use crate::{tshake32, tshake_into};
use std::sync::OnceLock;

pub const Q: u64 = 72_057_560_751_931_393;
pub const N: usize = 256;
pub const K: usize = 11;
pub const L: usize = 11;
pub const KAPPA: usize = 32;
pub const B_INF: u64 = (1 << 52) - 1;
/// `256^8`.
pub const SPECTRAL_CAP: u128 = 1 << 64;
pub const VK_BYTES: usize = 32 + 16 + K * N * 7;
pub const SIG_BYTES: usize = 4 + 4 + 32 + (K + L) * N * 7;

/// `2^56 mod q`.
const DELTA: u64 = (1 << 35) - (1 << 30) - 1;
const M56: u64 = (1 << 56) - 1;
const TAG_A: &[u8; 16] = b"DRGQSIG/A/v1\0\0\0\0";
const TAG_BALL: &[u8; 16] = b"DRGQSIG/BALL/v1\0";
const TAG_VK: &[u8; 16] = b"DRGQSIG/VK/v1\0\0\0";
const TAG_C: &[u8; 16] = b"DRGQSIG/C/v1\0\0\0\0";
/// Words squeezed for one polynomial of `A`: sixteen blocks of seventeen.
const A_WORDS: usize = 272;

pub type Poly = [u64; N];

#[inline]
fn fold(x: u128) -> u128 {
    (x & M56 as u128) + (x >> 56) * DELTA as u128
}

/// `x mod q`.
#[inline]
pub fn red(x: u128) -> u64 {
    let mut t = fold(fold(fold(fold(x)))) as u64;
    while t >= Q {
        t -= Q;
    }
    t
}

#[inline]
pub fn add(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= Q {
        s - Q
    } else {
        s
    }
}

#[inline]
pub fn sub(a: u64, b: u64) -> u64 {
    if a >= b {
        a - b
    } else {
        a + Q - b
    }
}

#[inline]
pub fn mul(a: u64, b: u64) -> u64 {
    red(a as u128 * b as u128)
}

pub fn pow(mut a: u64, mut e: u64) -> u64 {
    let mut r = 1;
    while e > 0 {
        if e & 1 == 1 {
            r = mul(r, a);
        }
        a = mul(a, a);
        e >>= 1;
    }
    r
}

pub fn inv(a: u64) -> u64 {
    pow(a, Q - 2)
}

/// `psi^brv(k)` for `psi = 5^((q - 1) / 512)`, a root of `X^256 + 1`.
fn zetas() -> &'static [u64; N] {
    static Z: OnceLock<[u64; N]> = OnceLock::new();
    Z.get_or_init(|| {
        let psi = pow(5, (Q - 1) / 512);
        core::array::from_fn(|k| pow(psi, (k as u8).reverse_bits() as u64))
    })
}

/// The forward transform, in place (the layers of FIPS 204's Algorithm 41 over this field).
pub fn ntt(a: &mut Poly) {
    let z = zetas();
    let (mut k, mut len) = (0usize, 128usize);
    while len >= 1 {
        let mut start = 0;
        while start < N {
            k += 1;
            let zeta = z[k];
            for j in start..start + len {
                let t = mul(zeta, a[j + len]);
                a[j + len] = sub(a[j], t);
                a[j] = add(a[j], t);
            }
            start += 2 * len;
        }
        len /= 2;
    }
}

/// The inverse transform, in place.
pub fn intt(a: &mut Poly) {
    let z = zetas();
    let (mut k, mut len) = (N, 1usize);
    while len < N {
        let mut start = 0;
        while start < N {
            k -= 1;
            let zeta = Q - z[k];
            for j in start..start + len {
                let t = a[j];
                a[j] = add(t, a[j + len]);
                a[j + len] = mul(zeta, sub(t, a[j + len]));
            }
            start += 2 * len;
        }
        len *= 2;
    }
    let f = inv(N as u64);
    for x in a.iter_mut() {
        *x = mul(*x, f);
    }
}

fn to_ntt(p: &Poly) -> Poly {
    let mut a = *p;
    ntt(&mut a);
    a
}

fn from_ntt(p: &Poly) -> Poly {
    let mut a = *p;
    intt(&mut a);
    a
}

/// The magnitude of the representative nearest zero.
#[inline]
pub fn centred_abs(x: u64) -> u64 {
    if x > Q / 2 {
        Q - x
    } else {
        x
    }
}

/// Polynomial `(r, s)` of `A`, transformed: word `k < 256` of its stream, low 56 bits. `None` when
/// one of the 272 words squeezed has its low 56 bits at or above `q`.
pub fn expand_poly(rho: &[u8; 32], r: usize, s: usize) -> Option<Poly> {
    let mut buf = vec![0u8; 8 * A_WORDS];
    tshake_into(&[TAG_A, rho, &((s as u64) | ((r as u64) << 8)).to_le_bytes()], &mut buf);
    let mut out = [0u64; N];
    let mut ok = true;
    for (k, w) in buf.chunks_exact(8).enumerate() {
        let c = u64::from_le_bytes(w.try_into().unwrap()) & M56;
        ok &= c < Q;
        if k < N {
            out[k] = c;
        }
    }
    ok.then_some(out)
}

/// `A`, transformed, row by row; `None` for a seed with a candidate at or above `q`.
pub fn expand_a(rho: &[u8; 32]) -> Option<Vec<Poly>> {
    let mut a = Vec::with_capacity(K * L);
    for r in 0..K {
        for s in 0..L {
            a.push(expand_poly(rho, r, s)?);
        }
    }
    Some(a)
}

/// FIPS 204's `SampleInBall` with weight 32 over a 272-byte stream of the seed.
pub fn ball(c_tilde: &[u8; 32]) -> Option<[i8; N]> {
    let mut s = [0u8; 272];
    tshake_into(&[TAG_BALL, c_tilde], &mut s);
    let mut signs = u64::from_le_bytes(s[..8].try_into().unwrap());
    let mut c = [0i8; N];
    let mut i = N - KAPPA;
    for &j in &s[8..] {
        if i == N {
            break;
        }
        let j = j as usize;
        if j <= i {
            c[i] = c[j];
            c[j] = if signs & 1 == 1 { -1 } else { 1 };
            signs >>= 1;
            i += 1;
        }
    }
    (i == N).then_some(c)
}

fn negacyclic_i(a: &[i128; N], b: &[i128; N]) -> [i128; N] {
    let mut out = [0i128; N];
    for i in 0..N {
        if a[i] == 0 {
            continue;
        }
        for j in 0..N {
            if i + j < N {
                out[i + j] += a[i] * b[j];
            } else {
                out[i + j - N] -= a[i] * b[j];
            }
        }
    }
    out
}

/// `256 |(c c*)^4|^2 <= 256^8` over the integers, `c*(X) = c(1/X)`.
pub fn spectral_ok(c: &[i8; N]) -> bool {
    let ci: [i128; N] = core::array::from_fn(|j| c[j] as i128);
    let mut cs = [0i128; N];
    cs[0] = ci[0];
    for j in 1..N {
        cs[j] = -ci[N - j];
    }
    let d = negacyclic_i(&ci, &cs);
    let d2 = negacyclic_i(&d, &d);
    let d4 = negacyclic_i(&d2, &d2);
    // The cap is 2^64, so a coefficient above 2^28 already exceeds it; below that the squares and
    // their sum are exact in a u128. The challenge is the signer's, so nothing here may overflow.
    if d4.iter().any(|x| x.unsigned_abs() > 1 << 28) {
        return false;
    }
    let s: u128 = d4.iter().map(|x| x.unsigned_abs() * x.unsigned_abs()).sum();
    N as u128 * s <= SPECTRAL_CAP
}

fn weight_ok(c: &[i8; N]) -> bool {
    c.iter().all(|x| (-1..=1).contains(x)) && c.iter().filter(|x| **x != 0).count() == KAPPA
}

fn c_poly(c: &[i8; N]) -> Poly {
    core::array::from_fn(|j| match c[j] {
        0 => 0,
        1 => 1,
        _ => Q - 1,
    })
}

fn words(polys: &[Poly]) -> Vec<u8> {
    let mut out = Vec::with_capacity(8 * N * polys.len());
    for p in polys {
        for x in p {
            out.extend_from_slice(&x.to_le_bytes());
        }
    }
    out
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyingKey {
    pub rho: [u8; 32],
    pub beta2: u128,
    /// `NTT(b)`, eleven polynomials.
    pub b_hat: Vec<Poly>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    pub pool: u32,
    pub ctr: u32,
    pub c_tilde: [u8; 32],
    pub z: Vec<Poly>,
    pub zp: Vec<Poly>,
}

fn put7(out: &mut Vec<u8>, polys: &[Poly]) {
    for p in polys {
        for x in p {
            out.extend_from_slice(&x.to_le_bytes()[..7]);
        }
    }
}

fn get7(bytes: &[u8], count: usize) -> Option<Vec<Poly>> {
    if bytes.len() != 7 * N * count {
        return None;
    }
    let mut out = Vec::with_capacity(count);
    for chunk in bytes.chunks_exact(7 * N) {
        let mut p = [0u64; N];
        for (x, b) in p.iter_mut().zip(chunk.chunks_exact(7)) {
            let mut w = [0u8; 8];
            w[..7].copy_from_slice(b);
            *x = u64::from_le_bytes(w);
            if *x >= Q {
                return None;
            }
        }
        out.push(p);
    }
    Some(out)
}

impl VerifyingKey {
    /// `ts12("DRGQSIG/VK/v1" || rho || beta2 || b_hat)`, the key's and the squares' bound's words.
    pub fn digest(&self) -> [u8; 32] {
        tshake32(&[TAG_VK, &self.rho, &self.beta2.to_le_bytes(), &words(&self.b_hat)])
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(VK_BYTES);
        out.extend_from_slice(&self.rho);
        out.extend_from_slice(&self.beta2.to_le_bytes());
        put7(&mut out, &self.b_hat);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != VK_BYTES {
            return None;
        }
        Some(Self {
            rho: bytes[..32].try_into().ok()?,
            beta2: u128::from_le_bytes(bytes[32..48].try_into().ok()?),
            b_hat: get7(&bytes[48..], K)?,
        })
    }
}

impl Signature {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(SIG_BYTES);
        out.extend_from_slice(&self.pool.to_le_bytes());
        out.extend_from_slice(&self.ctr.to_le_bytes());
        out.extend_from_slice(&self.c_tilde);
        put7(&mut out, &self.z);
        put7(&mut out, &self.zp);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != SIG_BYTES {
            return None;
        }
        let split = 40 + 7 * N * L;
        Some(Self {
            pool: u32::from_le_bytes(bytes[..4].try_into().ok()?),
            ctr: u32::from_le_bytes(bytes[4..8].try_into().ok()?),
            c_tilde: bytes[8..40].try_into().ok()?,
            z: get7(&bytes[40..split], L)?,
            zp: get7(&bytes[split..], K)?,
        })
    }
}

/// `ts12("DRGQSIG/C/v1" || digest(vk) || pool || ctr || msg || w)`, twelve words and then `w`'s.
pub fn challenge_seed(digest: &[u8; 32], pool: u32, ctr: u32, msg: &[u8; 32], w: &[Poly]) -> [u8; 32] {
    tshake32(&[
        TAG_C,
        digest,
        &(pool as u64).to_le_bytes(),
        &(ctr as u64).to_le_bytes(),
        msg,
        &words(w),
    ])
}

/// Row `r` of `M v` for a transformed matrix of `cols` columns and transformed `v`.
fn mat_vec(mat: &[Poly], rows: usize, cols: usize, v_hat: &[Poly]) -> Vec<Poly> {
    (0..rows)
        .map(|r| {
            let mut out = [0u64; N];
            for (j, o) in out.iter_mut().enumerate() {
                let mut acc = 0u128;
                for s in 0..cols {
                    acc += mat[r * cols + s][j] as u128 * v_hat[s][j] as u128;
                }
                *o = red(acc);
            }
            out
        })
        .collect()
}

/// `w = A z + z' - c b`, canonical coefficients.
fn w_of(a_hat: &[Poly], b_hat: &[Poly], c: &[i8; N], z: &[Poly], zp: &[Poly]) -> Vec<Poly> {
    let c_hat = to_ntt(&c_poly(c));
    let z_hat: Vec<Poly> = z.iter().map(to_ntt).collect();
    let mut v = mat_vec(a_hat, K, L, &z_hat);
    for (r, row) in v.iter_mut().enumerate() {
        for j in 0..N {
            row[j] = sub(row[j], mul(c_hat[j], b_hat[r][j]));
        }
        intt(row);
        for j in 0..N {
            row[j] = add(row[j], zp[r][j]);
        }
    }
    v
}

fn canonical(polys: &[Poly], count: usize) -> bool {
    polys.len() == count && polys.iter().all(|p| p.iter().all(|x| *x < Q))
}

/// Both norm checks on centred representatives.
pub fn norms_ok(z: &[Poly], zp: &[Poly], beta2: u128) -> bool {
    let mut sum = 0u128;
    for x in z.iter().chain(zp).flat_map(|p| p.iter()) {
        let a = centred_abs(*x);
        if a > B_INF {
            return false;
        }
        sum += a as u128 * a as u128;
    }
    sum <= beta2
}

/// **The verifier.**
pub fn verify(vk: &VerifyingKey, msg: &[u8; 32], sig: &Signature) -> bool {
    if !(canonical(&vk.b_hat, K) && canonical(&sig.z, L) && canonical(&sig.zp, K)) {
        return false;
    }
    if !norms_ok(&sig.z, &sig.zp, vk.beta2) {
        return false;
    }
    let (Some(a_hat), Some(c)) = (expand_a(&vk.rho), ball(&sig.c_tilde)) else {
        return false;
    };
    if !(weight_ok(&c) && spectral_ok(&c)) {
        return false;
    }
    let w = w_of(&a_hat, &vk.b_hat, &c, &sig.z, &sig.zp);
    sig.c_tilde == challenge_seed(&vk.digest(), sig.pool, sig.ctr, msg, &w)
}

/// The first counter whose seed gives a challenge under the cap: `(ctr, c_tilde, c)`.
pub fn challenge(vk: &VerifyingKey, pool: u32, w: &[Poly], msg: &[u8; 32]) -> Option<(u32, [u8; 32], [i8; N])> {
    let digest = vk.digest();
    (0..1024u32).find_map(|ctr| {
        let c_tilde = challenge_seed(&digest, pool, ctr, msg, w);
        let c = ball(&c_tilde)?;
        spectral_ok(&c).then_some((ctr, c_tilde, c))
    })
}

// ---------------------------------------------------------------------------------------------
// A signer for tests: dealer, seats, combiner.
// ---------------------------------------------------------------------------------------------

/// Rows of `B0` and length of an opening.
pub const K0: usize = 9;
pub const MR: usize = 31;
/// Nonce coefficients are uniform in `[-Y, Y]`.
pub const Y_BOUND: u64 = 1 << 40;
/// Key, error and key-opening coefficients are uniform in `[-E, E]`.
pub const E_BOUND: u64 = 2;
/// An opening `r_z = r_y + c r_s` is within this.
pub const R_BOUND: u64 = Y_BOUND + KAPPA as u64 * E_BOUND;

struct Rng(u64);

impl Rng {
    fn new(seed: &[u8; 32], label: &[u8], index: u64) -> Self {
        let d = tshake32(&[b"DRGQSIG/FIXTURE/v1", seed, label, &index.to_le_bytes()]);
        Self(u64::from_le_bytes(d[..8].try_into().unwrap()))
    }

    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn field(&mut self) -> u64 {
        loop {
            let x = self.word() & M56;
            if x < Q {
                return x;
            }
        }
    }

    /// Uniform in `[-bound, bound]`, as a residue.
    fn small(&mut self, bound: u64) -> u64 {
        let x = self.word() % (2 * bound + 1);
        if x <= bound {
            x
        } else {
            Q - (x - bound)
        }
    }

    fn small_polys(&mut self, count: usize, bound: u64) -> Vec<Poly> {
        (0..count).map(|_| core::array::from_fn(|_| self.small(bound))).collect()
    }

    fn field_polys(&mut self, count: usize) -> Vec<Poly> {
        (0..count).map(|_| core::array::from_fn(|_| self.field())).collect()
    }
}

fn flat(polys: &[Poly]) -> Vec<u64> {
    polys.iter().flat_map(|p| p.iter().copied()).collect()
}

fn unflat(v: &[u64]) -> Vec<Poly> {
    v.chunks_exact(N).map(|c| c.try_into().unwrap()).collect()
}

/// The values at `x <= 1024` of polynomials given by their coefficient vectors, lowest first.
fn eval_shares(coeffs: &[Vec<u64>], x: u64) -> Vec<u64> {
    let mut acc = coeffs[coeffs.len() - 1].clone();
    for c in coeffs[..coeffs.len() - 1].iter().rev() {
        for (a, &f) in acc.iter_mut().zip(c) {
            let v = *a as u128 * x as u128 + f as u128;
            *a = ((v as u64) & M56) + ((v >> 56) as u64) * DELTA;
        }
    }
    for a in acc.iter_mut() {
        *a = red(*a as u128);
    }
    acc
}

/// The anchors' key, transformed.
pub struct CommitKey {
    b0: Vec<Poly>,
    b1: Vec<Poly>,
}

/// `C(a; r) = (B0 r, B1 r + a)`, transformed.
#[derive(Clone, PartialEq, Eq)]
pub struct Anchor {
    top: Vec<Poly>,
    bot: Vec<Poly>,
}

fn anchor(ck: &CommitKey, a_hat: &[Poly], r_hat: &[Poly]) -> Anchor {
    let top = mat_vec(&ck.b0, K0, MR, r_hat);
    let mut bot = mat_vec(&ck.b1, L, MR, r_hat);
    for (b, a) in bot.iter_mut().zip(a_hat) {
        for j in 0..N {
            b[j] = add(b[j], a[j]);
        }
    }
    Anchor { top, bot }
}

/// The dealer of a key for `n` seats with threshold `t`.
pub struct Committee {
    pub vk: VerifyingKey,
    pub n: usize,
    pub t: usize,
    pub ck: CommitKey,
    a_hat: Vec<Poly>,
    /// The key polynomial's `t` coefficients, each `L` polynomials flat; the first is the key.
    f: Vec<Vec<u64>>,
    seed: [u8; 32],
}

/// What seat `id` holds of the key: its share and the opening of its public anchor.
pub struct Seat {
    pub id: usize,
    pub anchor: Anchor,
    share_hat: Vec<Poly>,
    rs_hat: Vec<Poly>,
}

/// A pool: the public header `w = A y + y'` and, with the dealer, the nonce polynomial.
pub struct Pool {
    pub id: u32,
    pub w: Vec<Poly>,
    w_hat: Vec<Poly>,
    g: Vec<Vec<u64>>,
    seed: [u8; 32],
}

/// What a seat holds of a pool.
pub struct SeatNonce {
    pub anchor: Anchor,
    y: Vec<Poly>,
    ry: Vec<Poly>,
}

/// What a seat sends: its partial and the partial's opening.
#[derive(Clone)]
pub struct Partial {
    pub seat: usize,
    pub z: Vec<Poly>,
    pub rz: Vec<Poly>,
}

impl Committee {
    pub fn deal(seed: [u8; 32], n: usize, t: usize) -> Self {
        assert!((1..=1024).contains(&n) && (1..=n).contains(&t));
        let (rho, a_hat) = (0u64..)
            .find_map(|i| {
                let rho = tshake32(&[b"DRGQSIG/FIXTURE/RHO/v1", &seed, &i.to_le_bytes()]);
                expand_a(&rho).map(|a| (rho, a))
            })
            .unwrap();
        let mut rng = Rng::new(&seed, b"key", 0);
        let s = rng.small_polys(L, E_BOUND);
        let e = rng.small_polys(K, E_BOUND);
        let mut f = vec![flat(&s)];
        for _ in 1..t {
            f.push(flat(&rng.field_polys(L)));
        }
        let s_hat: Vec<Poly> = s.iter().map(to_ntt).collect();
        let mut b_hat = mat_vec(&a_hat, K, L, &s_hat);
        for (b, e) in b_hat.iter_mut().zip(&e) {
            let e_hat = to_ntt(e);
            for j in 0..N {
                b[j] = add(b[j], e_hat[j]);
            }
        }
        let bound = (Y_BOUND + KAPPA as u64 * E_BOUND) as u128;
        let beta2 = ((K + L) * N) as u128 * bound * bound;
        let ck = CommitKey { b0: rng.field_polys(K0 * MR), b1: rng.field_polys(L * MR) };
        Self { vk: VerifyingKey { rho, beta2, b_hat }, n, t, ck, a_hat, f, seed }
    }

    pub fn seat(&self, id: usize) -> Seat {
        assert!((1..=self.n).contains(&id));
        let share_hat: Vec<Poly> = unflat(&eval_shares(&self.f, id as u64)).iter().map(to_ntt).collect();
        let rs = Rng::new(&self.seed, b"rs", id as u64).small_polys(MR, E_BOUND);
        let rs_hat: Vec<Poly> = rs.iter().map(to_ntt).collect();
        let anchor = anchor(&self.ck, &share_hat, &rs_hat);
        Seat { id, anchor, share_hat, rs_hat }
    }

    /// A pool whose nonce coefficients are uniform in `[-y_bound, y_bound]`.
    pub fn pool(&self, id: u32, y_bound: u64) -> Pool {
        let seed = tshake32(&[b"DRGQSIG/FIXTURE/POOL/v1", &self.seed, &id.to_le_bytes()]);
        let mut rng = Rng::new(&seed, b"pool", 0);
        let y = rng.small_polys(L, y_bound);
        let yp = rng.small_polys(K, y_bound);
        let mut g = vec![flat(&y)];
        for _ in 1..self.t {
            g.push(flat(&rng.field_polys(L)));
        }
        let y_hat: Vec<Poly> = y.iter().map(to_ntt).collect();
        let mut w_hat = mat_vec(&self.a_hat, K, L, &y_hat);
        for (w, yp) in w_hat.iter_mut().zip(&yp) {
            let yp_hat = to_ntt(yp);
            for j in 0..N {
                w[j] = add(w[j], yp_hat[j]);
            }
        }
        let w = w_hat.iter().map(from_ntt).collect();
        Pool { id, w, w_hat, g, seed }
    }

    /// Seat `id`'s share of the pool's nonce and its anchor.
    pub fn nonce(&self, pool: &Pool, id: usize) -> SeatNonce {
        assert!((1..=self.n).contains(&id));
        let y = unflat(&eval_shares(&pool.g, id as u64));
        let ry = Rng::new(&pool.seed, b"ry", id as u64).small_polys(MR, Y_BOUND);
        let y_hat: Vec<Poly> = y.iter().map(to_ntt).collect();
        let ry_hat: Vec<Poly> = ry.iter().map(to_ntt).collect();
        SeatNonce { anchor: anchor(&self.ck, &y_hat, &ry_hat), y, ry }
    }

    /// Check each partial against its seat's anchors, then combine. `Err(seat)` names the first
    /// seat whose partial fails its check.
    pub fn combine(
        &self,
        pool: &Pool,
        ctr: u32,
        c_tilde: [u8; 32],
        c: &[i8; N],
        parts: &[(Partial, Anchor, Anchor)],
    ) -> Result<Signature, usize> {
        let c_hat = to_ntt(&c_poly(c));
        for (p, cy, cs) in parts {
            if !seat_ok(&self.ck, &c_hat, p, cy, cs) {
                return Err(p.seat);
            }
        }
        let ids: Vec<u64> = parts.iter().map(|(p, _, _)| p.seat as u64).collect();
        let mut z = vec![[0u64; N]; L];
        for (p, _, _) in parts {
            let lambda = lagrange_at_zero(&ids, p.seat as u64);
            for (zs, ps) in z.iter_mut().zip(&p.z) {
                for j in 0..N {
                    zs[j] = add(zs[j], mul(lambda, ps[j]));
                }
            }
        }
        let z_hat: Vec<Poly> = z.iter().map(to_ntt).collect();
        let az = mat_vec(&self.a_hat, K, L, &z_hat);
        let zp = (0..K)
            .map(|r| {
                let mut row = [0u64; N];
                for j in 0..N {
                    row[j] = sub(add(pool.w_hat[r][j], mul(c_hat[j], self.vk.b_hat[r][j])), az[r][j]);
                }
                intt(&mut row);
                row
            })
            .collect();
        Ok(Signature { pool: pool.id, ctr, c_tilde, z, zp })
    }
}

/// `prod_{j != i} j / (j - i)`.
pub fn lagrange_at_zero(ids: &[u64], i: u64) -> u64 {
    let (mut num, mut den) = (1u64, 1u64);
    for &j in ids {
        if j != i {
            num = mul(num, j);
            den = mul(den, sub(j, i));
        }
    }
    mul(num, inv(den))
}

/// The seat's partial under the challenge `c`: `z = y + c s` and the opening `r_z = r_y + c r_s`.
pub fn partial(seat: &Seat, nonce: &SeatNonce, c: &[i8; N]) -> Partial {
    let c_hat = to_ntt(&c_poly(c));
    let lift = |base: &[Poly], hat: &[Poly]| -> Vec<Poly> {
        base.iter()
            .zip(hat)
            .map(|(b, h)| {
                let mut t: Poly = core::array::from_fn(|j| mul(c_hat[j], h[j]));
                intt(&mut t);
                core::array::from_fn(|j| add(b[j], t[j]))
            })
            .collect()
    };
    Partial { seat: seat.id, z: lift(&nonce.y, &seat.share_hat), rz: lift(&nonce.ry, &seat.rs_hat) }
}

/// `C(z; r_z) = C_y + c C_s` with `r_z` within `R_BOUND`.
fn seat_ok(ck: &CommitKey, c_hat: &Poly, p: &Partial, cy: &Anchor, cs: &Anchor) -> bool {
    if !(canonical(&p.z, L) && canonical(&p.rz, MR)) {
        return false;
    }
    if p.rz.iter().any(|r| r.iter().any(|x| centred_abs(*x) > R_BOUND)) {
        return false;
    }
    let z_hat: Vec<Poly> = p.z.iter().map(to_ntt).collect();
    let rz_hat: Vec<Poly> = p.rz.iter().map(to_ntt).collect();
    let got = anchor(ck, &z_hat, &rz_hat);
    let want = |y: &[Poly], s: &[Poly]| -> Vec<Poly> {
        y.iter()
            .zip(s)
            .map(|(y, s)| core::array::from_fn(|j| add(y[j], mul(c_hat[j], s[j]))))
            .collect()
    };
    got.top == want(&cy.top, &cs.top) && got.bot == want(&cy.bot, &cs.bot)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    fn schoolbook(a: &Poly, b: &Poly) -> Poly {
        let mut out = [0u64; N];
        for i in 0..N {
            for j in 0..N {
                let p = mul(a[i], b[j]);
                if i + j < N {
                    out[i + j] = add(out[i + j], p);
                } else {
                    out[i + j - N] = sub(out[i + j - N], p);
                }
            }
        }
        out
    }

    /// Sign `msg` on `pool` with the seats `ids`; `plant` may change the challenge the seats use.
    fn sign_with(
        com: &Committee,
        pool: &Pool,
        ids: &[usize],
        msg: &[u8; 32],
        plant: impl Fn(&mut [i8; N]),
        spoil: impl Fn(&mut Partial),
    ) -> Result<Signature, usize> {
        let (ctr, c_tilde, mut c) = challenge(&com.vk, pool.id, &pool.w, msg).unwrap();
        plant(&mut c);
        let parts: Vec<(Partial, Anchor, Anchor)> = ids
            .iter()
            .map(|&id| {
                let (seat, nonce) = (com.seat(id), com.nonce(pool, id));
                let mut p = partial(&seat, &nonce, &c);
                spoil(&mut p);
                (p, nonce.anchor, seat.anchor)
            })
            .collect();
        com.combine(pool, ctr, c_tilde, &c, &parts)
    }

    #[test]
    fn quorum_sig_field_and_transform() {
        let mut rng = Rng(7);
        for _ in 0..2000 {
            let (a, b) = (rng.field(), rng.field());
            assert_eq!(mul(a, b) as u128, a as u128 * b as u128 % Q as u128);
        }
        assert_eq!(Q, (1 << 56) - (1 << 35) + (1 << 30) + 1);
        assert_eq!(pow(zetas()[1], 2), Q - 1, "zetas[1] is a square root of -1");
        let a = rng.field_polys(1)[0];
        let b = rng.field_polys(1)[0];
        assert_eq!(from_ntt(&to_ntt(&a)), a);
        let (ah, bh) = (to_ntt(&a), to_ntt(&b));
        let prod: Poly = core::array::from_fn(|j| mul(ah[j], bh[j]));
        assert_eq!(from_ntt(&prod), schoolbook(&a, &b));
    }

    #[test]
    fn quorum_sig_refuses_a_seed_with_a_candidate_at_or_above_q() {
        let bad = (0u64..5000)
            .map(|i| tshake32(&[b"seed", &i.to_le_bytes()]))
            .find(|rho| expand_a(rho).is_none())
            .expect("about one seed in seventy is refused");
        let com = Committee::deal([3; 32], 4, 2);
        let pool = com.pool(1, Y_BOUND);
        let msg = [9; 32];
        let sig = sign_with(&com, &pool, &[1, 3], &msg, |_| {}, |_| {}).unwrap();
        assert!(verify(&com.vk, &msg, &sig));
        let mut vk = com.vk.clone();
        vk.rho = bad;
        assert!(!verify(&vk, &msg, &sig));
    }

    #[test]
    fn quorum_sig_committee_1024_threshold_2() {
        let com = Committee::deal([1; 32], 1024, 2);
        let pool = com.pool(7, Y_BOUND);
        let msg = tshake32(&[b"DRGTOPRF/ISSUED/v5", b"a registration"]);
        let sig = sign_with(&com, &pool, &[1, 1024], &msg, |_| {}, |_| {}).unwrap();
        assert!(verify(&com.vk, &msg, &sig));
        assert_eq!(com.vk.to_bytes().len(), 19_760);
        assert_eq!(sig.to_bytes().len(), 39_464);
        assert_eq!(Signature::from_bytes(&sig.to_bytes()).unwrap(), sig);
        assert_eq!(VerifyingKey::from_bytes(&com.vk.to_bytes()).unwrap(), com.vk);
        // Any two seats give the same signature.
        let other = sign_with(&com, &pool, &[77, 512], &msg, |_| {}, |_| {}).unwrap();
        assert_eq!(other, sig);
        // One seat is not a quorum: its partial alone is not short.
        let alone = sign_with(&com, &pool, &[512], &msg, |_| {}, |_| {}).unwrap();
        assert!(!norms_ok(&alone.z, &alone.zp, com.vk.beta2));
        assert!(!verify(&com.vk, &msg, &alone));
        // The signature is of this message.
        assert!(!verify(&com.vk, &tshake32(&[b"DRGTOPRF/ISSUED/v5", b"another registration"]), &sig));
        // Seats that answer a challenge of weight 31 sign nothing.
        let light = sign_with(
            &com,
            &pool,
            &[1, 1024],
            &msg,
            |c| {
                let i = c.iter().position(|x| *x != 0).unwrap();
                c[i] = 0;
            },
            |_| {},
        )
        .unwrap();
        assert!(norms_ok(&light.z, &light.zp, com.vk.beta2));
        assert!(!verify(&com.vk, &msg, &light));
        // A seat that adds one to its partial is the seat the combiner names.
        let named = sign_with(&com, &pool, &[1, 1024], &msg, |_| {}, |p| {
            if p.seat == 1024 {
                p.z[0][0] = add(p.z[0][0], 1);
            }
        });
        assert_eq!(named.unwrap_err(), 1024);
        // The transformed verifier computes the coefficient form's `w`.
        let (a_hat, c) = (expand_a(&com.vk.rho).unwrap(), ball(&sig.c_tilde).unwrap());
        let cq = c_poly(&c);
        let slow: Vec<Poly> = (0..K)
            .map(|r| {
                let mut row = sig.zp[r];
                for s in 0..L {
                    let p = schoolbook(&from_ntt(&a_hat[r * L + s]), &sig.z[s]);
                    for j in 0..N {
                        row[j] = add(row[j], p[j]);
                    }
                }
                let cb = schoolbook(&cq, &from_ntt(&com.vk.b_hat[r]));
                core::array::from_fn(|j| sub(row[j], cb[j]))
            })
            .collect();
        assert_eq!(slow, w_of(&a_hat, &com.vk.b_hat, &c, &sig.z, &sig.zp));
        assert_eq!(slow, pool.w);
    }

    #[test]
    fn quorum_sig_committee_1024_threshold_683() {
        let t0 = Instant::now();
        let com = Committee::deal([2; 32], 1024, 683);
        let pool = com.pool(11, Y_BOUND);
        println!("deal key and pool: {:?}", t0.elapsed());
        let ids: Vec<usize> = (1..=1024).filter(|i| i % 3 != 0).collect();
        assert_eq!(ids.len(), 683);
        let msg = tshake32(&[b"DRGTOPRF/ISSUED/v5", b"a registration"]);
        let (ctr, c_tilde, c) = challenge(&com.vk, pool.id, &pool.w, &msg).unwrap();
        let t1 = Instant::now();
        let held: Vec<(Seat, SeatNonce)> = ids.iter().map(|&id| (com.seat(id), com.nonce(&pool, id))).collect();
        println!("683 seats' shares and anchors: {:?}", t1.elapsed());
        let t2 = Instant::now();
        let parts: Vec<(Partial, Anchor, Anchor)> = held
            .iter()
            .map(|(seat, nonce)| (partial(seat, nonce, &c), nonce.anchor.clone(), seat.anchor.clone()))
            .collect();
        println!("sign, per seat: {:?}", t2.elapsed() / 683);
        let t3 = Instant::now();
        let sig = com.combine(&pool, ctr, c_tilde, &c, &parts).unwrap();
        println!("combine 683 partials with their checks: {:?}", t3.elapsed());
        let t4 = Instant::now();
        assert!(verify(&com.vk, &msg, &sig));
        println!("verify: {:?}", t4.elapsed());
        // 682 partials are one short of the threshold.
        let short = com.combine(&pool, ctr, c_tilde, &c, &parts[..682]).unwrap();
        assert!(!norms_ok(&short.z, &short.zp, com.vk.beta2));
        assert!(!verify(&com.vk, &msg, &short));
        // A pool whose nonce is too wide gives `z` over the bound.
        let wide = com.pool(12, 1 << 53);
        let (ctr, c_tilde, c) = challenge(&com.vk, wide.id, &wide.w, &msg).unwrap();
        let parts: Vec<(Partial, Anchor, Anchor)> = held
            .iter()
            .map(|(seat, _)| {
                let nonce = com.nonce(&wide, seat.id);
                (partial(seat, &nonce, &c), nonce.anchor, seat.anchor.clone())
            })
            .collect();
        // The openings of this pool are as wide as the others', so the seats' checks pass.
        let over = com.combine(&wide, ctr, c_tilde, &c, &parts).unwrap();
        assert!(over.z.iter().flatten().any(|x| centred_abs(*x) > B_INF));
        assert!(!verify(&com.vk, &msg, &over));
    }
}
