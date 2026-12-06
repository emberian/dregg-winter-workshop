// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Fast `M61 = 2^61 - 1` prime-field arithmetic, generic prime-field arithmetic (supporting 58-bit Proth
//! `Q_STREAM` and arbitrary primes `< 2^62`), Packed Shamir Secret Sharing (`l` slots, `N` holders, privacy
//! threshold `t`, polynomial degree `d = t + l - 1`), and verified openings.
//!
//! Every opening ([`PssContext::open_verified`] and its `open_d` / `open_2d` / `open_high` / `dik_deg_red`
//! wrappers) runs an `O(N)` powers-of-`rho` `SCRAPE` dual-codeword check over all `N` shares before trusting
//! the first `deg + 1`; on failure it falls back to Berlekamp-Welch, corrects up to `(N - deg - 1) / 2` liars
//! and blames them. Openings with no redundancy (`N < deg + 2`) and corruption beyond the decoding radius abort
//! instead of returning unchecked slots.

use std::fmt;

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

/// Multiplicative inverse in `F_M61` (`a != 0`).
#[inline]
pub fn m61_inv(a: u64) -> u64 {
    assert_ne!(a, 0, "m61_inv(0)");
    m61_pow(a, M61 - 2)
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

/// Fast chunked inner product `<a, b> mod M61` (32-term lazy `u128` chunks cannot overflow: `32 * 2^122 < 2^128`).
#[inline]
pub fn m61_dot(a: &[u64], b: &[u64]) -> u64 {
    debug_assert_eq!(a.len(), b.len());
    let mut res = 0u64;
    for (ca, cb) in a.chunks(32).zip(b.chunks(32)) {
        let mut acc = 0u128;
        for (&x, &y) in ca.iter().zip(cb) {
            acc += (x as u128) * (y as u128);
        }
        res = m61_add(res, m61_reduce128(acc));
    }
    res
}

// =========================================================================================================
// Generic prime-field arithmetic (q < 2^62, fast-pathed when q == M61)
// =========================================================================================================

#[inline(always)]
pub fn mod_add(a: u64, b: u64, q: u64) -> u64 {
    let s = a as u128 + b as u128;
    if s >= q as u128 { (s - q as u128) as u64 } else { s as u64 }
}

#[inline(always)]
pub fn mod_sub(a: u64, b: u64, q: u64) -> u64 {
    if a >= b { a - b } else { (a as u128 + q as u128 - b as u128) as u64 }
}

#[inline(always)]
pub fn mod_neg(a: u64, q: u64) -> u64 {
    if a == 0 { 0 } else { q - a }
}

#[inline(always)]
pub fn mod_mul(a: u64, b: u64, q: u64) -> u64 {
    if q == M61 {
        m61_mul(a, b)
    } else {
        ((a as u128 * b as u128) % q as u128) as u64
    }
}

pub fn mod_pow(mut base: u64, mut exp: u64, q: u64) -> u64 {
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
    let inv = if q == M61 { m61_inv(a) } else { mod_pow(a, q - 2, q) };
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
        return m61_dot(a, b);
    }
    debug_assert_eq!(a.len(), b.len());
    let mut acc = 0u128;
    let q128 = q as u128;
    for (&x, &y) in a.iter().zip(b) {
        acc += (x as u128) * (y as u128);
        if acc >= (1u128 << 124) {
            acc %= q128;
        }
    }
    (acc % q128) as u64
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

#[derive(Clone)]
enum RngCore {
    SplitMix64(u64),
    Blake3Csprng {
        key: [u8; 32],
        counter: u64,
        buf: [u8; 64],
        pos: usize,
    },
}

impl Drop for RngCore {
    fn drop(&mut self) {
        use zeroize::Zeroize;
        if let Self::Blake3Csprng { key, counter, buf, pos } = self {
            key.zeroize();
            counter.zeroize();
            buf.zeroize();
            *pos = 64;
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
            RngCore::Blake3Csprng { counter, .. } => f
                .debug_struct("FountainRng::Blake3Csprng")
                .field("key", &"[redacted]")
                .field("counter", counter)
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
        Self {
            core: RngCore::Blake3Csprng {
                key: seed,
                counter: 0,
                buf: [0u8; 64],
                pos: 64,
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
            RngCore::Blake3Csprng { key, counter, buf, pos } => {
                if *pos + 8 > buf.len() {
                    let mut h = blake3::Hasher::new_keyed(key);
                    h.update(b"DRG-FOUNTAIN-CSPRNG-v1");
                    h.update(&counter.to_le_bytes());
                    h.finalize_xof().fill(buf);
                    *counter = counter.wrapping_add(1);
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

    /// Centered binomial `CBD(eta)` (supports arbitrary `eta`, e.g., `eta = 256` for `STREAM_CBD_ETA`).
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
    let n = xs.len();
    let mut denoms = vec![1u64; n];
    for j in 0..n {
        let mut prod = 1u64;
        for k in 0..n {
            if j != k {
                prod = mod_mul(prod, mod_sub(xs[j], xs[k], q), q);
            }
        }
        denoms[j] = prod;
    }
    if q == M61 {
        m61_batch_inv(&denoms)
    } else {
        denoms.into_iter().map(|d| mod_inv(d, q)).collect()
    }
}

/// Precompute Lagrange evaluation matrix `W` (`ts.len() x xs.len()`) so `P(ts[r]) = <W[r], P(xs)>`.
pub fn lagrange_matrix_mod(xs: &[u64], ts: &[u64], q: u64) -> Vec<Vec<u64>> {
    let m = xs.len();
    let bary = barycentric_weights_mod(xs, q);
    let mut out = vec![vec![0u64; m]; ts.len()];
    let mut diffs = vec![0u64; m];
    for (r, &t) in ts.iter().enumerate() {
        if let Some(pos) = xs.iter().position(|&x| x == t) {
            out[r][pos] = 1;
            continue;
        }
        let mut full = 1u64;
        for i in 0..m {
            diffs[i] = mod_sub(t, xs[i], q);
            full = mod_mul(full, diffs[i], q);
        }
        let inv_diffs = if q == M61 {
            m61_batch_inv(&diffs)
        } else {
            diffs.iter().map(|&d| mod_inv(d, q)).collect()
        };
        for i in 0..m {
            out[r][i] = mod_mul(mod_mul(full, inv_diffs[i], q), bary[i], q);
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

/// Interpolate polynomial of degree `<= xs.len() - 1` through `(xs[i], ys[i])` mod prime `q`, returning coefficients.
pub fn poly_interp_mod(xs: &[u64], ys: &[u64], q: u64) -> Vec<u64> {
    let m = xs.len();
    assert_eq!(m, ys.len());
    if m == 0 {
        return Vec::new();
    }
    let mut prod = vec![0u64; m + 1];
    prod[0] = 1;
    for (k, &xk) in xs.iter().enumerate() {
        for j in (1..=k + 1).rev() {
            prod[j] = mod_sub(prod[j - 1], mod_mul(xk, prod[j], q), q);
        }
        prod[0] = mod_neg(mod_mul(xk, prod[0], q), q);
    }
    let bary = barycentric_weights_mod(xs, q);
    let mut coeffs = vec![0u64; m];
    let mut quot = vec![0u64; m];
    for i in 0..m {
        let scale = mod_mul(ys[i], bary[i], q);
        if scale == 0 {
            continue;
        }
        quot[m - 1] = prod[m];
        for j in (0..m - 1).rev() {
            quot[j] = mod_add(prod[j + 1], mod_mul(xs[i], quot[j + 1], q), q);
        }
        for j in 0..m {
            coeffs[j] = mod_add(coeffs[j], mod_mul(scale, quot[j], q), q);
        }
    }
    coeffs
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
// Berlekamp-Welch Reed-Solomon Error & Erasure Decoder over F_q
// =========================================================================================================

/// Output of Berlekamp-Welch decoding.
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
                write!(f, "corrupted shares exceed unique Berlekamp-Welch radius e={max_correctable}")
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

/// Exact Berlekamp-Welch decoder over prime `q < 2^62` for a degree `<= deg` polynomial given `m = xs.len()`
/// responding shares `(xs[i], ys[i])`, correcting up to `e = (m - deg - 1) / 2` Byzantine liars (dropouts are
/// simply absent from `xs`).
///
/// Solves the homogeneous linear system `Q(x_i) - y_i E(x_i) = 0` (`deg(Q) <= deg + e`, `deg(E) <= e`):
/// any nonzero nullspace vector `(Q, E)` satisfies `Q(X) / E(X) = P(X)` identically with zero remainder
/// whenever the actual error count is `<= e`.
pub fn berlekamp_welch_decode_mod(
    xs: &[u64],
    ys: &[u64],
    deg: usize,
    q: u64,
) -> Result<BerlekampWelchResult, DecodeError> {
    let m = xs.len();
    assert_eq!(m, ys.len());
    if m < deg + 1 {
        return Err(DecodeError::InsufficientShares { have: m, need: deg + 1 });
    }
    let max_e = (m - deg - 1) / 2;
    if max_e == 0 {
        // Detection only: unique interpolation on deg + 1 points, any disagreeing extra point is uncorrectable.
        let poly = poly_interp_mod(&xs[..=deg], &ys[..=deg], q);
        if (0..m).all(|i| poly_eval_mod(&poly, xs[i], q) == ys[i]) {
            return Ok(BerlekampWelchResult { poly, liar_positions: Vec::new() });
        }
        return Err(DecodeError::TooManyErrors { max_correctable: 0 });
    }

    // Unknowns: q_0..q_{deg+max_e} (count = deg + max_e + 1), e_0..e_{max_e} (count = max_e + 1).
    let n_q = deg + max_e + 1;
    let n_e = max_e + 1;
    let ncols = n_q + n_e;
    let mut mat = vec![vec![0u64; ncols]; m];
    for i in 0..m {
        let x = xs[i];
        let neg_y = mod_neg(ys[i], q);
        let mut xp = 1u64;
        for j in 0..n_q {
            mat[i][j] = xp;
            xp = mod_mul(xp, x, q);
        }
        let mut xp_e = 1u64;
        for j in 0..n_e {
            mat[i][n_q + j] = mod_mul(neg_y, xp_e, q);
            xp_e = mod_mul(xp_e, x, q);
        }
    }

    // Reduced row echelon form to extract a nonzero nullspace vector.
    let mut pivot_cols = Vec::with_capacity(ncols);
    let mut row = 0usize;
    for col in 0..ncols {
        if row >= m {
            break;
        }
        let Some(piv) = (row..m).find(|&r| mat[r][col] != 0) else {
            continue;
        };
        mat.swap(row, piv);
        let inv = mod_inv(mat[row][col], q);
        for c in col..ncols {
            mat[row][c] = mod_mul(mat[row][c], inv, q);
        }
        for r in 0..m {
            if r != row && mat[r][col] != 0 {
                let factor = mat[r][col];
                for c in col..ncols {
                    let sub = mod_mul(factor, mat[row][c], q);
                    mat[r][c] = mod_sub(mat[r][c], sub, q);
                }
            }
        }
        pivot_cols.push(col);
        row += 1;
    }

    let mut is_pivot = vec![false; ncols];
    for &pc in &pivot_cols {
        is_pivot[pc] = true;
    }
    let Some(free_col) = (0..ncols).rev().find(|&c| !is_pivot[c]) else {
        return Err(DecodeError::TooManyErrors { max_correctable: max_e });
    };

    let mut sol = vec![0u64; ncols];
    sol[free_col] = 1;
    for (r, &pc) in pivot_cols.iter().enumerate() {
        sol[pc] = mod_neg(mat[r][free_col], q);
    }

    let q_poly = &sol[..n_q];
    let e_poly = &sol[n_q..];
    if e_poly.iter().all(|&c| c == 0) {
        return Err(DecodeError::TooManyErrors { max_correctable: max_e });
    }
    let (mut p_poly, rem) = poly_div_rem_mod(q_poly, e_poly, q);
    if rem.iter().any(|&c| c != 0) || p_poly.len() > deg + 1 {
        return Err(DecodeError::TooManyErrors { max_correctable: max_e });
    }
    p_poly.resize(deg + 1, 0);

    let liars: Vec<usize> = (0..m).filter(|&i| poly_eval_mod(&p_poly, xs[i], q) != ys[i]).collect();
    if liars.len() > max_e {
        return Err(DecodeError::TooManyErrors { max_correctable: max_e });
    }
    Ok(BerlekampWelchResult { poly: p_poly, liar_positions: liars })
}

/// Exact Berlekamp-Welch decoder over `F_M61` (see [`berlekamp_welch_decode_mod`]).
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
/// and ONE dot product. A nonzero syndrome vector makes `S` a nonzero polynomial of degree `< D` in `rho`.
///
/// Requires `m >= deg + 2` (with `m == deg + 1` there is no dual code and nothing can be detected).
pub fn scrape_dual_check(xs: &[u64], bary: &[u64], ys: &[u64], deg: usize, rho: u64, q: u64) -> bool {
    assert_eq!(ys.len(), xs.len());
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
    /// so King sums all `l` slots in ONE dot product (Correlated Sum-Pair `RMSNorm`).
    pub d2_sum_weights: Option<Vec<u64>>,
    /// Vanishing polynomial evaluations `mu(alpha_i) = prod_{s=0}^{l-1} (alpha_i - beta_s)`.
    pub mu_alpha: Vec<u64>,
    /// Precomputed `mu(alpha_i)^{-1} mod q` for `mu`-Quotient `SCRAPE`.
    pub mu_alpha_inv: Vec<u64>,
}

/// Outcome of a Rotating-King opening (optimistic `p50` fastest-`k` path + end-of-layer `SCRAPE` fallback).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KingOpeningResult {
    /// Rotating King holder ID (`batch_idx % n`).
    pub king_id: usize,
    /// Reconstructed `l` secret slot values.
    pub slots: Vec<u64>,
    /// Compressed degree-`(l - 1)` polynomial evaluations `C(alpha_i)` sent from King to each holder (`1` scalar = `8 B`).
    pub compressed_evals: Vec<u64>,
    /// Wire cost per holder (`16 B`: 1 scalar up to King + 1 scalar down from King).
    pub bytes_per_holder: usize,
    /// Whether the optimistic fastest-`(deg + 1)` reconstruction passed `SCRAPE` without invoking fallback.
    pub optimistic_hit: bool,
    /// Holder IDs caught lying during Berlekamp-Welch fallback (empty on happy path).
    pub blamed_holders: Vec<usize>,
}

/// Outcome of a verified opening ([`PssContext::open_verified`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedOpening {
    /// Reconstructed `l` slot values.
    pub slots: Vec<u64>,
    /// Holders whose shares Berlekamp-Welch corrected (empty when `SCRAPE` passed).
    pub blamed_holders: Vec<usize>,
    /// Whether the `O(N)` `SCRAPE` check passed so no decoding was needed.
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

    /// Production `l = 128` Bonsai-27B context (`N = 384, l = 128, t = 64 -> d = 191, 2d = 382 < 384`).
    pub fn bonsai_l128_n384() -> Self {
        Self::new_m61(384, 128, 64)
    }

    /// Production `l = 128` full-GOD context (`N = 512, l = 128, t = 64 -> d = 191, 2d = 382, dual(2d) = 129 > 2t`).
    pub fn bonsai_l128_god() -> Self {
        Self::new_m61(512, 128, 64)
    }

    /// Production `l = 64` full-GOD context (`N = 256, l = 64, t = 24 -> d = 87, 2d = 174, dual(2d) = 81 > 2t`).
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
        let mu_alpha_inv = if q == M61 {
            m61_batch_inv(&mu_alpha)
        } else {
            mu_alpha.iter().map(|&v| mod_inv(v, q)).collect()
        };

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
        }
    }

    /// High-degree threshold produced by multiplying a degree-`d` share by a public degree-`(l-1)` polynomial.
    #[inline]
    pub fn deg_high(&self) -> usize {
        self.d + self.l - 1
    }

    /// Encode public `l` slot values as degree-`(l - 1)` polynomial evaluations at all `N` holder points.
    pub fn encode_public(&self, slots: &[u64]) -> Vec<u64> {
        assert_eq!(slots.len(), self.l);
        (0..self.n).map(|i| mod_dot(&self.l_to_alpha[i], slots, self.q)).collect()
    }

    /// Generate a uniformly random zero-slot blinding polynomial `mu(X) * U(X)` of exact degree `deg >= l`.
    pub fn rand_zero(&self, deg: usize, rng: &mut FountainRng) -> Vec<u64> {
        assert!(deg >= self.l, "zero-slot blinding requires deg={deg} >= l={}", self.l);
        let free = deg + 1 - self.l;
        let coeffs: Vec<u64> = (0..free).map(|_| rng.next_below(self.q)).collect();
        (0..self.n)
            .map(|i| {
                let u_val = poly_eval_mod(&coeffs, self.alphas[i], self.q);
                mod_mul(self.mu_alpha[i], u_val, self.q)
            })
            .collect()
    }

    /// Deal fresh degree-`deg` packed Shamir shares of `slots` (`deg >= l - 1`).
    pub fn share_deg(&self, slots: &[u64], deg: usize, rng: &mut FountainRng) -> Vec<u64> {
        assert_eq!(slots.len(), self.l);
        assert!(deg + 1 >= self.l, "deg+1={} < l={}", deg + 1, self.l);
        let base = self.encode_public(slots);
        if deg + 1 == self.l {
            return base;
        }
        let z = self.rand_zero(deg, rng);
        (0..self.n).map(|i| mod_add(base[i], z[i], self.q)).collect()
    }

    /// Deal fresh degree-`d` packed Shamir shares.
    pub fn share_d(&self, slots: &[u64], rng: &mut FountainRng) -> Vec<u64> {
        self.share_deg(slots, self.d, rng)
    }

    /// Deal a replicated scalar `val` into all `l` slots at degree `d`.
    pub fn share_replicated(&self, val: u64, rng: &mut FountainRng) -> Vec<u64> {
        let slots = vec![val; self.l];
        self.share_d(&slots, rng)
    }

    /// Deal a double-sharing `([[slots]]_d, [[slots]]_{2d})` with independent random zero-slot masks.
    pub fn share_double(&self, slots: &[u64], rng: &mut FountainRng) -> (Vec<u64>, Vec<u64>) {
        assert!(2 * self.d + 1 <= self.n, "double-sharing requires 2d+1 <= N");
        (self.share_deg(slots, self.d, rng), self.share_deg(slots, 2 * self.d, rng))
    }

    /// Verified opening of `l` slots from ALL `N` holder contributions to a degree-`<= deg` sharing.
    ///
    /// Happy path: ONE `O(N)` powers-of-`rho` `SCRAPE` dual-codeword check ([`scrape_dual_check`], Fiat-Shamir
    /// `rho` bound to every received share) followed by interpolation of the first `deg + 1` shares. If `SCRAPE`
    /// fires, Berlekamp-Welch decodes over all `N` shares, corrects up to `(N - deg - 1) / 2` liars and blames
    /// them exactly; beyond that radius the opening aborts. With `N < deg + 2` the shares carry no redundancy
    /// and the opening refuses to run ([`DecodeError::NoRedundancy`]) instead of interpolating unchecked.
    pub fn open_verified(&self, shares: &[u64], deg: usize) -> Result<VerifiedOpening, DecodeError> {
        if self.scrape_passes(shares, deg)? {
            return Ok(VerifiedOpening {
                slots: self.interpolate_first(shares, deg),
                blamed_holders: Vec::new(),
                optimistic_hit: true,
            });
        }
        let bw = berlekamp_welch_decode_mod(&self.alphas, shares, deg, self.q)?;
        let slots = self.betas.iter().map(|&b| poly_eval_mod(&bw.poly, b, self.q)).collect();
        Ok(VerifiedOpening {
            slots,
            blamed_holders: bw.liar_positions,
            optimistic_hit: false,
        })
    }

    /// The `O(N)` `SCRAPE` check alone: `Ok(true)` iff all `N` shares lie on one degree-`<= deg` polynomial
    /// (up to `(N - deg - 2) / q` false-accept probability). Errors when the check is impossible.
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
        let mat = if deg == self.d {
            Some(&self.d_to_beta)
        } else if deg == 2 * self.d {
            self.d2_to_beta.as_ref()
        } else if deg == self.deg_high() {
            self.dl_to_beta.as_ref()
        } else {
            None
        };
        match mat {
            Some(m) => (0..self.l).map(|s| mod_dot(&m[s], &shares[..k], self.q)).collect(),
            None => {
                let m = lagrange_matrix_mod(&self.alphas[..k], &self.betas, self.q);
                (0..self.l).map(|s| mod_dot(&m[s], &shares[..k], self.q)).collect()
            }
        }
    }

    /// Interpolate the `l` slots from an arbitrary responder subset `(holder_ids, values)` of length `deg + 1`.
    /// Callers must have verified the subset against the full arrival set first.
    fn interpolate_subset(&self, holder_ids: &[usize], values: &[u64], deg: usize) -> Vec<u64> {
        assert_eq!(holder_ids.len(), deg + 1);
        assert_eq!(values.len(), deg + 1);
        let xs: Vec<u64> = holder_ids.iter().map(|&id| self.alphas[id]).collect();
        let mat = lagrange_matrix_mod(&xs, &self.betas, self.q);
        (0..self.l).map(|s| mod_dot(&mat[s], values, self.q)).collect()
    }

    /// Holder-side check of a King's per-holder broadcast `claimed_evals[i] = C(alpha_i)` for the masked
    /// opening of `masked` (degree `<= deg`).
    ///
    /// The masked shares are uniformly random, so the King's output is a deterministic function of public data:
    /// every holder can require that (1) `claimed_evals` lies on ONE degree-`(l - 1)` polynomial (no per-holder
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
        let masked: Vec<u64> = (0..self.n).map(|i| mod_add(z_2d[i], r_2d[i], self.q)).collect();
        let opened = self.open_2d(&masked)?;
        let c_evals = self.encode_public(&opened.slots);
        Ok(DegreeReduction {
            shares: (0..self.n).map(|i| mod_sub(c_evals[i], r_d[i], self.q)).collect(),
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

    /// Grief-free Rotating-King opening over `M61` with `p50` fastest-`(deg + 1)` optimistic path +
    /// `O(m)` powers-of-`rho` `SCRAPE` over ALL responders + Berlekamp-Welch fallback.
    ///
    /// `arrivals` is ordered by arrival latency: `(holder_id, share_value)` for every responding holder
    /// (dropouts are simply omitted; liars supply corrupted values). The Fiat-Shamir `rho` binds `batch_idx`
    /// and every `(holder_id, share_value)` entry. With only `deg + 1` arrivals nothing can be checked, so the
    /// opening fails closed with [`DecodeError::NoRedundancy`] rather than trusting the fastest responders.
    pub fn rotating_king_open_grief_free(
        &self,
        batch_idx: usize,
        arrivals: &[(usize, u64)],
        deg: usize,
    ) -> Result<KingOpeningResult, DecodeError> {
        assert_eq!(self.q, M61, "Berlekamp-Welch grief-free King opening requires M61");
        let king_id = batch_idx % self.n;
        let m = arrivals.len();
        if m < deg + 1 {
            return Err(DecodeError::InsufficientShares { have: m, need: deg + 1 });
        }
        if m < deg + 2 {
            return Err(DecodeError::NoRedundancy { deg, received: m });
        }

        let all_xs: Vec<u64> = arrivals.iter().map(|&(id, _)| self.alphas[id]).collect();
        let all_ys: Vec<u64> = arrivals.iter().map(|&(_, v)| v).collect();
        let bary = if m == self.n && arrivals.iter().enumerate().all(|(i, &(id, _))| i == id) {
            self.alpha_bary.clone()
        } else {
            barycentric_weights_mod(&all_xs, M61)
        };
        let mut sub = b"/king-arrivals".to_vec();
        sub.extend_from_slice(&(batch_idx as u64).to_le_bytes());
        let rho = scrape_rho(&sub, M61, deg, self.l, &all_xs, &all_ys);

        if scrape_dual_check(&all_xs, &bary, &all_ys, deg, rho, M61) {
            let fast = &arrivals[..=deg];
            let fast_ids: Vec<usize> = fast.iter().map(|&(id, _)| id).collect();
            let fast_vals: Vec<u64> = fast.iter().map(|&(_, v)| v).collect();
            let slots = self.interpolate_subset(&fast_ids, &fast_vals, deg);
            let compressed_evals = self.encode_public(&slots);
            return Ok(KingOpeningResult {
                king_id,
                slots,
                compressed_evals,
                bytes_per_holder: 16, // 8B up + 8B down
                optimistic_hit: true,
                blamed_holders: Vec::new(),
            });
        }

        // SCRAPE detected corruption: Berlekamp-Welch over ALL responding arrivals.
        let bw = berlekamp_welch_decode_m61(&all_xs, &all_ys, deg)?;
        let slots: Vec<u64> = self.betas.iter().map(|&b| poly_eval_m61(&bw.poly, b)).collect();
        let compressed_evals = self.encode_public(&slots);
        let blamed_holders: Vec<usize> = bw.liar_positions.iter().map(|&pos| arrivals[pos].0).collect();

        Ok(KingOpeningResult {
            king_id,
            slots,
            compressed_evals,
            bytes_per_holder: 16,
            optimistic_hit: false,
            blamed_holders,
        })
    }
}
