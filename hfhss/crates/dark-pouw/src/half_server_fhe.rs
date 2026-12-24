// SPDX-License-Identifier: AGPL-3.0-or-later
//! 1.5-server monomial-assisted FHE: table lookups on encrypted activations with no blind rotation and no client
//! round trip.
//!
//! * **Server** (heavy, untrusted): public weights `W`, the client public keys, and a per-request key switching key
//!   `ksk_{client -> helper}` that is wiped when the request retires. Holds neither secret key.
//! * **Helper** (small, weightless, not colluding with the server): one per-request secret `s_h` and the client's
//!   public key `pk_c`, both received from the client. Never sees `ksk_{client -> helper}`.
//!
//! Activations are LWE ciphertexts under the client key `s_c` with message modulus `M <= 64`. At a table lookup
//! `f` the server draws a uniform `mu in Z_M`, key switches `Enc(x + mu)` to `s_h`, re-randomises it under `pk_h`,
//! floods its noise and sends the one scalar ciphertext. The helper decrypts `u = x + mu mod M`, which is uniform,
//! and answers `Enc_{pk_c}(X^{-u})`. The constant coefficient of `X^{-u} * P_mu(X)` with
//! `P_mu(X) = sum_{w < M} f(w - mu) X^w` is `f(x)`, so one sparse plaintext product yields `Enc_{s_c}(f(x))`.
//!
//! ## What each protection is for
//!
//! * **Blinding** `mu` hides the message from the helper exactly.
//! * **Flooding** hides the ciphertext noise, which otherwise carries the helper's own earlier encryption noise
//!   convolved with the earlier blinded table. The channel is statistical: one query leaks at most
//!   `delta / (2 F + 1)` in total variation, where `delta` is the public worst-case bound on the unflooded noise and
//!   `F` the flood radius. With `q ~ 2^58`, `M = 64` and `n = 2048` the key switch alone makes this `2^-19` per lookup, not negligible; the server
//!   accumulates the bound and refuses to exceed [`HalfParams::leak_budget_log2`].
//! * **Re-randomisation** under `pk_h` hides the `a` part of the key switch, which is a public function of the
//!   input ciphertext.
//! * **Key binding**: `s_h` and `pk_c` reach the helper together from the client. A server that opens a request of
//!   its own gets its own `s_h`, so it cannot replay a victim's query and receive the answer under its own key.
//! * **Canaries**: the server mixes in queries that encrypt values it knows, built by the same code path as real
//!   ones. After the helper has answered, the server opens a canary by revealing its construction; the helper
//!   checks the construction reproduces the query byte for byte and only then reveals the response seed. A real
//!   query cannot be passed off as a canary, so the server cannot use openings to unblind it. A helper that
//!   corrupts `k` answers escapes detection only if none of them is a canary: at the 1% rate a single targeted
//!   corruption is usually missed.
//!
//! Server and helper together recover `s_c` (`ksk` decrypts under `s_h`): non-collusion is the trust assumption.
//! The server is trusted to blind: a server that sends `mu = 0` shows `x` to the helper. Nothing here proves the
//! server applied `W` or `f` correctly.
//!
//! Formalized in `lean/Hfhss/HalfServerFhe.lean`.

use crate::bonsai_ternary_pouw::IntWeight;
use crate::c127_ctct_lora::zeroize_slice;
use crate::par::par_map;
use crate::stream_reinspire::{
    addq, cbd, center_q, decompose, expand_ksk_a, mulq, negq, res_q, subq, StreamParams,
    StreamReinsPireProfile, Q_STREAM, STREAM_CBD_ETA,
};

/// Exact negacyclic product `p * d` in `Z_q[X] / (X^n + 1)` (`p` canonical mod `Q_STREAM`, `d` small signed)
/// through the cached `Q_STREAM` NTT tables.
fn ring_mul_small(p: &[u64], d: &[i64]) -> Vec<u64> {
    use crate::stream_reinspire::ntt_q_simd::{forward_bitrev, inverse_bitrev_scaled, NttQTables};
    assert_eq!(p.len(), d.len());
    let t = NttQTables::for_degree(p.len());
    let mut a = p.to_vec();
    let mut b: Vec<u64> = d.iter().map(|&v| res_q(v as i128)).collect();
    forward_bitrev(&mut a, &t);
    forward_bitrev(&mut b, &t);
    for (x, &y) in a.iter_mut().zip(&b) {
        *x = mulq(*x, y);
    }
    inverse_bitrev_scaled(&mut a, &t);
    a
}

/// Signed base-`2^z_bits` gadget digits of every coefficient: `out[l][c]` is digit `l` of `p[c]`.
fn decompose_poly(p: &[u64], z_bits: u32, ell: usize) -> Vec<Vec<i64>> {
    let mut out = vec![vec![0i64; p.len()]; ell];
    for (c, &v) in p.iter().enumerate() {
        for (l, d) in decompose(v, z_bits, ell).into_iter().enumerate() {
            out[l][c] = d;
        }
    }
    out
}
use crate::xof::{ds, Digest, FieldStream, SeedSource, Ts};

/// Ciphertext modulus of the scalar sent to the helper is `2^HALF_WIRE_BITS`.
pub const HALF_WIRE_BITS: u32 = 22;
/// Bits of a residue mod `Q_STREAM` on the wire.
const Q_BITS: usize = (u64::BITS - Q_STREAM.leading_zeros()) as usize;
/// Key switching gadget: `(2^11)^6 > q`, so every digit is at most `2^10`, which [`HalfParams::ks_noise_bound`] takes for granted
/// (Lean `gadget_covers`).
pub const HALF_Z_BITS: u32 = 11;
pub const HALF_ELL: usize = 6;
const _: () = assert!(HALF_Z_BITS as usize * HALF_ELL > Q_BITS);
/// Lower bound on the fraction of helper queries that are canaries, in permille.
pub const HALF_CANARY_PERMILLE: usize = 10;
/// Default cap on the accumulated noise-channel total variation of one request: `2^-8`.
pub const HALF_LEAK_BUDGET_LOG2: i32 = -8;
/// Largest message modulus.
pub const HALF_M_MAX: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HalfError {
    Params,
    Shape,
    /// The tracked noise bound of a ciphertext is too large to flood and still decode.
    NoiseBudget,
    /// The request would exceed its noise-channel leakage budget.
    LeakBudget,
    /// A canary answer did not match its recomputation, or the helper refused to open it.
    CanaryMismatch,
    /// The helper was asked to open a query that is not a canary of the stated construction.
    NotACanary,
    /// The request was retired; its key switching key is gone.
    Retired,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HalfParams {
    n: usize,
    /// Message modulus `M`.
    pub m: usize,
    pub leak_budget_log2: i32,
    profile: Option<StreamReinsPireProfile>,
}

impl HalfParams {
    pub fn production(profile: StreamReinsPireProfile, m: usize) -> Result<Self, HalfError> {
        let p = profile.params();
        if !p.executable() {
            return Err(HalfError::Params);
        }
        Self { n: p.n, m, leak_budget_log2: HALF_LEAK_BUDGET_LOG2, profile: Some(profile) }.validated()
    }

    /// Small ring for tests. Not secure.
    pub fn insecure_test(n: usize, m: usize) -> Result<Self, HalfError> {
        if !n.is_power_of_two() || !(8..=4096).contains(&n) {
            return Err(HalfError::Params);
        }
        Self { n, m, leak_budget_log2: HALF_LEAK_BUDGET_LOG2, profile: None }.validated()
    }

    fn validated(self) -> Result<Self, HalfError> {
        if self.m < 2 || self.m > HALF_M_MAX || self.m > self.n || self.max_unflooded_noise() < self.ks_noise_bound() {
            return Err(HalfError::Params);
        }
        Ok(self)
    }

    pub fn n(&self) -> usize {
        self.n
    }

    pub fn profile(&self) -> Option<StreamReinsPireProfile> {
        self.profile
    }

    pub fn delta(&self) -> u64 {
        Q_STREAM / self.m as u64
    }

    /// `q - M * Delta`: the error of one wrap of the message modulus.
    pub fn wrap_residue(&self) -> u64 {
        Q_STREAM % self.m as u64
    }

    /// Flood radius `F = Delta/2 - Delta/16`.
    pub fn flood_radius(&self) -> u64 {
        self.delta() / 2 - self.delta() / 16
    }

    /// Worst-case noise of a public-key ring encryption, per coefficient: `e_pk * v + e0 + e1 * s`.
    pub fn pk_noise_bound(&self) -> u64 {
        (2 * self.n as u64 + 1) * STREAM_CBD_ETA as u64
    }

    /// Worst-case key switching noise of one scalar.
    pub fn ks_noise_bound(&self) -> u64 {
        (self.n * HALF_ELL) as u64 * (1u64 << (HALF_Z_BITS - 1)) * STREAM_CBD_ETA as u64
    }

    /// Largest `delta` such that a query with noise `F + delta` still decrypts after the switch to
    /// `2^HALF_WIRE_BITS`: `(F + delta) 2^w / q + n/2 + 2 < 2^w / (2 M)`.
    pub fn max_unflooded_noise(&self) -> u64 {
        let wire = 1u128 << HALF_WIRE_BITS;
        let room = (wire / (2 * self.m as u128)).saturating_sub(self.n as u128 / 2 + 3);
        let total = room * Q_STREAM as u128 / wire;
        (total as u64).saturating_sub(self.flood_radius() + self.pk_noise_bound() + 1)
    }

    /// Wire bytes of one blinded scalar query.
    pub fn query_bytes(&self) -> usize {
        ((self.n + 1) * HALF_WIRE_BITS as usize).div_ceil(8)
    }

    /// Wire bytes of one helper answer.
    pub fn answer_bytes(&self) -> usize {
        (2 * self.n * Q_BITS).div_ceil(8)
    }

    /// Wire bytes of the client's upload to the server: `pk_c`, `pk_h` (seeded `a`) and `ksk` (seeded `a`).
    pub fn server_upload_bytes(&self) -> usize {
        32 + ((2 + HALF_ELL) * self.n * Q_BITS).div_ceil(8)
    }

    /// Wire bytes of the client's ticket to the helper: `pk_c`, `pk_h` (seeded `a`) and the helper seed.
    pub fn helper_ticket_bytes(&self) -> usize {
        96 + (2 * self.n * Q_BITS).div_ceil(8)
    }

    fn gadget(&self) -> StreamParams {
        let mut p = StreamParams::insecure_test(self.n);
        p.z_bits = HALF_Z_BITS;
        p.ell = HALF_ELL;
        p
    }
}

// ---------------------------------------------------------------------------------------------------------
// Sampling and ring helpers
// ---------------------------------------------------------------------------------------------------------

fn xof(seed: &Digest, label: &[u8], extra: &[u64]) -> FieldStream {
    let mut h = Ts::new(ds::NOISE);
    h.absorb(b"dark-pouw/half-server/v1").absorb_u64(label.len() as u64).absorb(label).absorb(seed);
    for &e in extra {
        h.absorb_u64(e);
    }
    h.reader()
}

fn derive(seed: &Digest, label: &[u8], data: &[u64]) -> Digest {
    let mut h = Ts::new(ds::SEED);
    h.absorb(b"dark-pouw/half-server/derive/v1").absorb_u64(label.len() as u64).absorb(label).absorb(seed);
    h.absorb_u64(data.len() as u64);
    for &d in data {
        h.absorb_u64(d);
    }
    h.digest()
}

fn uniform_poly(st: &mut FieldStream, n: usize) -> Vec<u64> {
    (0..n).map(|_| st.next_below(Q_STREAM)).collect()
}

fn ternary(st: &mut FieldStream, n: usize) -> Vec<i64> {
    (0..n).map(|_| st.next_below(3) as i64 - 1).collect()
}

fn noise_poly(st: &mut FieldStream, n: usize) -> Vec<i64> {
    (0..n).map(|_| cbd(st)).collect()
}

/// Constant coefficient of `p * d mod (X^n + 1, q)`.
fn coeff0(p: &[u64], d: &[i64]) -> u64 {
    let n = p.len();
    let mut acc = p[0] as i128 * d[0] as i128;
    for i in 1..n {
        acc -= p[i] as i128 * d[n - i] as i128;
    }
    res_q(acc)
}

/// The involution `a_0 = c_0`, `a_i = -c_{n-i}` between a ring element and the LWE vector of the constant
/// coefficient of its product with a secret.
fn extract_vector(c: &[u64]) -> Vec<u64> {
    let n = c.len();
    (0..n).map(|i| if i == 0 { c[0] } else { negq(c[n - i]) }).collect()
}

fn inner(a: &[u64], s: &[i64]) -> u64 {
    res_q(a.iter().zip(s).map(|(&x, &y)| x as i128 * y as i128).sum())
}

fn scaled(delta: u64, v: i64) -> u64 {
    res_q(delta as i128 * v as i128)
}

/// Representative of `v mod m` in `[-floor(m/2), ceil(m/2))`.
pub fn center_mod(v: i64, m: usize) -> i64 {
    let m = m as i64;
    let r = v.rem_euclid(m);
    if r >= m - m / 2 { r - m } else { r }
}

// ---------------------------------------------------------------------------------------------------------
// Keys and ciphertexts
// ---------------------------------------------------------------------------------------------------------

/// Ring public key `(b = -a s + e, a)`, `a` expanded from a public seed.
#[derive(Clone, PartialEq, Eq)]
pub struct RingPk {
    pub b: Vec<u64>,
    pub a: Vec<u64>,
}

impl RingPk {
    fn gen(s: &[i64], a_seed: &Digest, noise: &mut FieldStream) -> Self {
        let n = s.len();
        let a = uniform_poly(&mut xof(a_seed, b"pk-a", &[n as u64]), n);
        let b = ring_mul_small(&a, s).into_iter().map(|v| addq(negq(v), res_q(cbd(noise) as i128))).collect();
        Self { b, a }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RingCt {
    pub c0: Vec<u64>,
    pub c1: Vec<u64>,
}

/// An activation under `s_c`: phase `b + <a, s_c> = Delta x + noise (mod q)`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct LweCt {
    pub a: Vec<u64>,
    pub b: u64,
    /// Public worst-case bound on `|noise|`, tracked from public quantities only.
    pub noise: u64,
}

/// A blinded scalar under `s_h`, modulo `2^HALF_WIRE_BITS`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct HelperQuery {
    pub a: Vec<u32>,
    pub b: u32,
}

impl HelperQuery {
    fn words(&self) -> Vec<u64> {
        self.a.iter().chain(std::iter::once(&self.b)).map(|&v| v as u64).collect()
    }
}

/// Flooded, re-randomised helper query from a base `(c1, b)` under `s_h`. Real queries and canaries both come from
/// here, differing only in the base.
fn form_query(p: &HalfParams, pk_h: &RingPk, base_c1: Option<&[u64]>, base_b: u64, seed: &Digest) -> HelperQuery {
    let mut st = xof(seed, b"form", &[p.n as u64, p.m as u64]);
    let v = ternary(&mut st, p.n);
    let e0 = cbd(&mut st);
    let e1 = noise_poly(&mut st, p.n);
    let f = p.flood_radius();
    let flood = st.next_below(2 * f + 1) as i64 - f as i64;
    let mut c1 = ring_mul_small(&pk_h.a, &v);
    for (i, c) in c1.iter_mut().enumerate() {
        *c = addq(*c, res_q(e1[i] as i128));
        if let Some(base) = base_c1 {
            *c = addq(*c, base[i]);
        }
    }
    let b = addq(addq(base_b, coeff0(&pk_h.b, &v)), res_q(e0 as i128 + flood as i128));
    let switch = |x: u64| ((((x as u128) << HALF_WIRE_BITS) + Q_STREAM as u128 / 2) / Q_STREAM as u128) as u32 & ((1 << HALF_WIRE_BITS) - 1);
    HelperQuery { a: extract_vector(&c1).into_iter().map(switch).collect(), b: switch(b) }
}

fn canary_query(p: &HalfParams, pk_h: &RingPk, u: usize, seed: &Digest) -> HelperQuery {
    form_query(p, pk_h, None, scaled(p.delta(), u as i64), seed)
}

/// `Enc_{pk}(Delta X^{-u})` in `Z_q[X]/(X^n + 1)`: `X^0` for `u = 0`, `-X^{n-u}` otherwise.
fn encrypt_monomial(p: &HalfParams, pk: &RingPk, u: usize, seed: &Digest) -> RingCt {
    let mut st = xof(seed, b"monomial", &[p.n as u64, p.m as u64]);
    let v = ternary(&mut st, p.n);
    let e0 = noise_poly(&mut st, p.n);
    let e1 = noise_poly(&mut st, p.n);
    let mut c0 = ring_mul_small(&pk.b, &v);
    let mut c1 = ring_mul_small(&pk.a, &v);
    for i in 0..p.n {
        c0[i] = addq(c0[i], res_q(e0[i] as i128));
        c1[i] = addq(c1[i], res_q(e1[i] as i128));
    }
    if u == 0 {
        c0[0] = addq(c0[0], p.delta());
    } else {
        c0[p.n - u] = subq(c0[p.n - u], p.delta());
    }
    RingCt { c0, c1 }
}

// ---------------------------------------------------------------------------------------------------------
// Client
// ---------------------------------------------------------------------------------------------------------

/// What the client hands the helper, over a channel the server cannot read or forge.
pub struct HelperTicket {
    params: HalfParams,
    pk_c: RingPk,
    pk_h: RingPk,
    helper_seed: Digest,
}

impl Drop for HelperTicket {
    fn drop(&mut self) {
        zeroize_slice(&mut self.helper_seed, 0u8);
    }
}

/// What the client uploads to the server for one request.
pub struct ServerKeys {
    params: HalfParams,
    pk_c: RingPk,
    pk_h: RingPk,
    ksk_a: Vec<Vec<u64>>,
    ksk_b: Vec<Vec<u64>>,
}

impl ServerKeys {
    fn wipe(&mut self) {
        for row in &mut self.ksk_b {
            zeroize_slice(row, 0u64);
        }
        self.ksk_b.clear();
    }
}

impl Drop for ServerKeys {
    fn drop(&mut self) {
        self.wipe();
    }
}

/// The client side of one request. `s_c` is wiped on drop, and decrypting consumes the request.
pub struct ClientRequest {
    params: HalfParams,
    s_c: Vec<i64>,
    noise_seed: Digest,
    sent: u64,
}

impl Drop for ClientRequest {
    fn drop(&mut self) {
        zeroize_slice(&mut self.s_c, 0i64);
        zeroize_slice(&mut self.noise_seed, 0u8);
    }
}

fn helper_secret(p: &HalfParams, helper_seed: &Digest) -> Vec<i64> {
    ternary(&mut xof(helper_seed, b"helper-secret", &[p.n as u64]), p.n)
}

/// Mint the keys of one request.
pub fn open_request(params: &HalfParams, entropy: &SeedSource) -> (ClientRequest, HelperTicket, ServerKeys) {
    let p = *params;
    let mut master = entropy.draw(b"dark-pouw/half-server/client");
    let crs = entropy.draw(b"dark-pouw/half-server/crs");
    let mut helper_seed = derive(&master, b"helper-seed", &[]);
    let s_c = ternary(&mut xof(&master, b"client-secret", &[p.n as u64]), p.n);
    let mut s_h = helper_secret(&p, &helper_seed);
    let pk_c = RingPk::gen(&s_c, &derive(&crs, b"pk-c", &[]), &mut xof(&master, b"pk-c-noise", &[]));
    let pk_h = RingPk::gen(&s_h, &derive(&crs, b"pk-h", &[]), &mut xof(&master, b"pk-h-noise", &[]));
    let ksk_a = expand_ksk_a(&crs, &p.gadget());
    let mut st = xof(&master, b"ksk-noise", &[]);
    let ksk_b = ksk_a
        .iter()
        .enumerate()
        .map(|(l, a)| {
            let g = res_q(1i128 << (HALF_Z_BITS as usize * l));
            ring_mul_small(a, &s_h)
                .into_iter()
                .zip(&s_c)
                .map(|(as_h, &s)| addq(addq(negq(as_h), res_q(cbd(&mut st) as i128)), mulq(g, res_q(s as i128))))
                .collect()
        })
        .collect();
    let client = ClientRequest { params: p, s_c, noise_seed: derive(&master, b"query-noise", &[]), sent: 0 };
    let ticket = HelperTicket { params: p, pk_c: pk_c.clone(), pk_h: pk_h.clone(), helper_seed };
    let keys = ServerKeys { params: p, pk_c, pk_h, ksk_a, ksk_b };
    zeroize_slice(&mut s_h, 0i64);
    zeroize_slice(&mut master, 0u8);
    zeroize_slice(&mut helper_seed, 0u8);
    (client, ticket, keys)
}

impl ClientRequest {
    /// Symmetric LWE encryption of `x` (each in the centered range of `Z_M`).
    pub fn encrypt(&mut self, x: &[i64]) -> Result<Vec<LweCt>, HalfError> {
        let p = self.params;
        if x.iter().any(|&v| center_mod(v, p.m) != v) {
            return Err(HalfError::Shape);
        }
        let first = self.sent;
        self.sent += x.len() as u64;
        Ok(par_map(x.len(), |i| {
            let mut st = xof(&self.noise_seed, b"lwe", &[first + i as u64]);
            let a = uniform_poly(&mut st, p.n);
            let e = cbd(&mut st);
            let b = addq(negq(inner(&a, &self.s_c)), addq(scaled(p.delta(), x[i]), res_q(e as i128)));
            LweCt { a, b, noise: STREAM_CBD_ETA as u64 }
        }))
    }

    fn phase(&self, ct: &LweCt) -> u64 {
        addq(ct.b, inner(&ct.a, &self.s_c))
    }

    fn decode(&self, ct: &LweCt) -> i64 {
        let q = Q_STREAM as u128;
        let v = ((self.phase(ct) as u128 * self.params.m as u128 + q / 2) / q) as i64;
        center_mod(v, self.params.m)
    }

    /// Signed distance of the phase of `ct` from `Delta * x`.
    pub fn noise_of(&self, ct: &LweCt, x: i64) -> i64 {
        center_q(subq(self.phase(ct), scaled(self.params.delta(), x)))
    }

    /// Decrypt the outputs and end the request.
    pub fn finish(self, out: &[LweCt]) -> Result<Vec<i64>, HalfError> {
        if out.iter().any(|c| c.a.len() != self.params.n) {
            return Err(HalfError::Shape);
        }
        Ok(out.iter().map(|c| self.decode(c)).collect())
    }
}

// ---------------------------------------------------------------------------------------------------------
// Helper
// ---------------------------------------------------------------------------------------------------------

/// The interface the server speaks to.
pub trait HelperLink: Sync {
    fn answer(&self, q: &HelperQuery) -> Result<RingCt, HalfError>;
    /// Given the construction `(u, canary_seed)` of a query, return the seed of its answer.
    fn open_canary(&self, q: &HelperQuery, u: usize, canary_seed: &Digest) -> Result<Digest, HalfError>;
}

/// The honest helper of one request. It keeps nothing between queries.
pub struct Helper {
    ticket: HelperTicket,
    s_h: Vec<i64>,
}

impl Drop for Helper {
    fn drop(&mut self) {
        zeroize_slice(&mut self.s_h, 0i64);
    }
}

impl Helper {
    pub fn admit(ticket: HelperTicket) -> Self {
        let s_h = helper_secret(&ticket.params, &ticket.helper_seed);
        Self { ticket, s_h }
    }

    /// `u = round(M * phase / 2^w) mod M`: everything the helper learns from a query's message.
    pub fn decrypt_blinded(&self, q: &HelperQuery) -> usize {
        let m = self.ticket.params.m as u64;
        ((self.wire_phase(q) as u64 * m + (1 << (HALF_WIRE_BITS - 1))) >> HALF_WIRE_BITS) as usize % m as usize
    }

    fn wire_phase(&self, q: &HelperQuery) -> u32 {
        let ip = q.a.iter().zip(&self.s_h).fold(0u32, |acc, (&a, &s)| acc.wrapping_add(a.wrapping_mul(s as u32)));
        q.b.wrapping_add(ip) & ((1 << HALF_WIRE_BITS) - 1)
    }

    /// Signed noise of a query against `u`, in units of `2^-w`: the helper's view of the noise channel.
    pub fn observed_noise(&self, q: &HelperQuery) -> i64 {
        let m = self.ticket.params.m as u64;
        let centre = ((self.decrypt_blinded(q) as u64) << HALF_WIRE_BITS) / m;
        let d = (self.wire_phase(q) as i64 - centre as i64).rem_euclid(1 << HALF_WIRE_BITS);
        if d >= 1 << (HALF_WIRE_BITS - 1) { d - (1 << HALF_WIRE_BITS) } else { d }
    }

    /// The answer seed is bound to the whole query: one query always yields one answer, and two queries never share
    /// encryption randomness (which would show the server the difference of their `u`).
    fn answer_seed(&self, q: &HelperQuery) -> Digest {
        derive(&self.ticket.helper_seed, b"answer", &q.words())
    }
}

impl HelperLink for Helper {
    fn answer(&self, q: &HelperQuery) -> Result<RingCt, HalfError> {
        if q.a.len() != self.ticket.params.n {
            return Err(HalfError::Shape);
        }
        Ok(encrypt_monomial(&self.ticket.params, &self.ticket.pk_c, self.decrypt_blinded(q), &self.answer_seed(q)))
    }

    fn open_canary(&self, q: &HelperQuery, u: usize, canary_seed: &Digest) -> Result<Digest, HalfError> {
        let p = &self.ticket.params;
        if u >= p.m || canary_query(p, &self.ticket.pk_h, u, canary_seed) != *q {
            return Err(HalfError::NotACanary);
        }
        Ok(self.answer_seed(q))
    }
}

// ---------------------------------------------------------------------------------------------------------
// Server
// ---------------------------------------------------------------------------------------------------------

/// A public table `f : Z_M -> Z_M`, stored centered and indexed by residue.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lut {
    values: Vec<i64>,
}

impl Lut {
    /// Tabulate `f` on the centered representatives of `Z_M`; outputs are reduced mod `M`.
    pub fn from_fn(m: usize, f: impl Fn(i64) -> i64) -> Self {
        Self { values: (0..m).map(|r| center_mod(f(center_mod(r as i64, m)), m)).collect() }
    }

    pub fn eval(&self, x: i64) -> i64 {
        self.values[x.rem_euclid(self.values.len() as i64) as usize]
    }

    pub fn l1(&self) -> u64 {
        self.values.iter().map(|v| v.unsigned_abs()).sum()
    }

    /// `P_mu[w] = f(w - mu)`.
    fn blinded_poly(&self, mu: usize) -> Vec<i64> {
        let m = self.values.len();
        (0..m).map(|w| self.values[(w + m - mu) % m]).collect()
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct HalfStats {
    pub lookups: u64,
    pub canaries: u64,
    pub rounds: u64,
    /// `sum delta` over real queries; the total variation bound of the noise channel is this over `2 F + 1`.
    pub leak_numerator: u128,
    pub max_unflooded_bound: u64,
    pub server_to_helper_bytes: u64,
    pub helper_to_server_bytes: u64,
}

/// The server side of one request.
pub struct Server {
    keys: ServerKeys,
    seed: Digest,
    batches: u64,
    live: bool,
    stats: HalfStats,
}

enum Slot {
    Real { item: usize, mu: usize },
    Canary { u: usize, seed: Digest },
}

impl Server {
    pub fn new(keys: ServerKeys, entropy: &SeedSource) -> Self {
        Self { keys, seed: entropy.draw(b"dark-pouw/half-server/server"), batches: 0, live: true, stats: HalfStats::default() }
    }

    pub fn params(&self) -> &HalfParams {
        &self.keys.params
    }

    pub fn stats(&self) -> HalfStats {
        self.stats
    }

    pub fn is_live(&self) -> bool {
        self.live
    }

    /// `log2` of the accumulated total variation bound of the noise channel (`-inf` before any query).
    pub fn leak_log2(&self) -> f64 {
        (self.stats.leak_numerator as f64 / (2.0 * self.params().flood_radius() as f64 + 1.0)).log2()
    }

    /// Wipe the key switching key and end the request.
    pub fn retire(mut self) -> HalfStats {
        self.poison();
        self.stats
    }

    fn poison(&mut self) {
        self.live = false;
        self.keys.wipe();
        zeroize_slice(&mut self.seed, 0u8);
    }

    /// `w * x` for an integer matrix `w` of `w.k` inputs and `w.n` outputs (row-major `[input][output]`).
    pub fn linear(&self, w: &IntWeight, x: &[LweCt]) -> Result<Vec<LweCt>, HalfError> {
        let p = *self.params();
        if x.len() != w.k || x.iter().any(|c| c.a.len() != p.n) {
            return Err(HalfError::Shape);
        }
        Ok(par_map(w.n, |col| {
            let mut a = vec![0i128; p.n];
            let (mut b, mut noise, mut l1) = (0i128, 0u64, 0u64);
            for (k, ct) in x.iter().enumerate() {
                let c = w.w[k * w.n + col] as i128;
                if c == 0 {
                    continue;
                }
                for (acc, &v) in a.iter_mut().zip(&ct.a) {
                    *acc += c * v as i128;
                }
                b += c * ct.b as i128;
                noise = noise.saturating_add(ct.noise.saturating_mul(c.unsigned_abs() as u64));
                l1 += c.unsigned_abs() as u64;
            }
            noise = noise.saturating_add(p.wrap_residue() * (l1 + 1));
            LweCt { a: a.into_iter().map(res_q).collect(), b: res_q(b), noise }
        }))
    }

    fn combine(&self, x: &[LweCt], y: &[LweCt], sign: i64) -> Result<Vec<LweCt>, HalfError> {
        let n = self.params().n;
        if x.len() != y.len() || x.iter().chain(y).any(|c| c.a.len() != n) {
            return Err(HalfError::Shape);
        }
        let op = |u: u64, v: u64| if sign > 0 { addq(u, v) } else { subq(u, v) };
        Ok(x.iter()
            .zip(y)
            .map(|(u, v)| LweCt {
                a: u.a.iter().zip(&v.a).map(|(&s, &t)| op(s, t)).collect(),
                b: op(u.b, v.b),
                noise: u.noise.saturating_add(v.noise).saturating_add(2 * self.params().wrap_residue()),
            })
            .collect())
    }

    pub fn add(&self, x: &[LweCt], y: &[LweCt]) -> Result<Vec<LweCt>, HalfError> {
        self.combine(x, y, 1)
    }

    pub fn sub(&self, x: &[LweCt], y: &[LweCt]) -> Result<Vec<LweCt>, HalfError> {
        self.combine(x, y, -1)
    }

    /// Key switch `Enc_{s_c}(x + mu)` to `s_h` and form the flooded query.
    fn blind_query(&self, ct: &LweCt, mu: usize, seed: &Digest) -> HelperQuery {
        let p = self.params();
        let digits = decompose_poly(&extract_vector(&ct.a), HALF_Z_BITS, HALF_ELL);
        let mut c1 = vec![0u64; p.n];
        let mut b = addq(ct.b, scaled(p.delta(), mu as i64));
        for ((d, a), kb) in digits.iter().zip(&self.keys.ksk_a).zip(&self.keys.ksk_b) {
            for (c, v) in c1.iter_mut().zip(ring_mul_small(a, d)) {
                *c = addq(*c, v);
            }
            b = addq(b, coeff0(kb, d));
        }
        form_query(p, &self.keys.pk_h, Some(&c1), b, seed)
    }

    /// `Enc_{s_c}(f(x))` from the helper's `Enc_{s_c}(X^{-u})`: constant coefficient of the product with `P_mu`.
    fn extract(&self, answer: &RingCt, lut: &Lut, mu: usize) -> LweCt {
        let p = self.params();
        let n = p.n;
        let poly = lut.blinded_poly(mu);
        let mut d1 = vec![0i128; n];
        let mut b = 0i128;
        for (w, &c) in poly.iter().enumerate() {
            if c == 0 {
                continue;
            }
            let c = c as i128;
            for i in 0..n - w {
                d1[i + w] += c * answer.c1[i] as i128;
            }
            for i in n - w..n {
                d1[i + w - n] -= c * answer.c1[i] as i128;
            }
            if w == 0 {
                b += c * answer.c0[0] as i128;
            } else {
                b -= c * answer.c0[n - w] as i128;
            }
        }
        let d1: Vec<u64> = d1.into_iter().map(res_q).collect();
        LweCt { a: extract_vector(&d1), b: res_q(b), noise: lut.l1() * p.pk_noise_bound() }
    }

    /// One round with the helper: `out[i] = Enc(luts[i](x_i))`. Canaries are mixed in at uniformly random positions;
    /// any failed canary retires the request.
    pub fn lookup(&mut self, helper: &dyn HelperLink, items: &[(&LweCt, &Lut)]) -> Result<Vec<LweCt>, HalfError> {
        if !self.live {
            return Err(HalfError::Retired);
        }
        let p = *self.params();
        if items.is_empty() || items.iter().any(|(c, l)| c.a.len() != p.n || l.values.len() != p.m) {
            return Err(HalfError::Shape);
        }
        let mut leak = self.stats.leak_numerator;
        let mut worst = self.stats.max_unflooded_bound;
        for (ct, _) in items {
            let delta = ct.noise.saturating_add(p.wrap_residue()).saturating_add(p.ks_noise_bound());
            if delta > p.max_unflooded_noise() {
                return Err(HalfError::NoiseBudget);
            }
            leak += delta as u128;
            worst = worst.max(delta);
        }
        if (leak as f64 / (2.0 * p.flood_radius() as f64 + 1.0)).log2() > p.leak_budget_log2 as f64 {
            return Err(HalfError::LeakBudget);
        }

        let batch = self.batches;
        self.batches += 1;
        let canaries = (items.len() * HALF_CANARY_PERMILLE).div_ceil(1000 - HALF_CANARY_PERMILLE).max(1);
        let total = items.len() + canaries;
        let mut st = xof(&self.seed, b"batch", &[batch]);
        let mut slots: Vec<Slot> = Vec::with_capacity(total);
        for item in 0..items.len() {
            slots.push(Slot::Real { item, mu: st.next_below(p.m as u64) as usize });
        }
        for c in 0..canaries {
            let u = st.next_below(p.m as u64) as usize;
            slots.push(Slot::Canary { u, seed: derive(&self.seed, b"canary", &[batch, c as u64]) });
        }
        for i in (1..total).rev() {
            slots.swap(i, st.next_below(i as u64 + 1) as usize);
        }
        let queries: Vec<HelperQuery> = par_map(total, |i| match &slots[i] {
            Slot::Real { item, mu } => self.blind_query(items[*item].0, *mu, &derive(&self.seed, b"real", &[batch, i as u64])),
            Slot::Canary { u, seed } => canary_query(&p, &self.keys.pk_h, *u, seed),
        });
        self.stats.rounds += 1;
        self.stats.lookups += items.len() as u64;
        self.stats.canaries += canaries as u64;
        self.stats.leak_numerator = leak;
        self.stats.max_unflooded_bound = worst;
        self.stats.server_to_helper_bytes += (total * p.query_bytes()) as u64;
        self.stats.helper_to_server_bytes += (total * p.answer_bytes()) as u64;

        // Every answer is in hand before any canary is opened.
        let answers: Vec<Result<RingCt, HalfError>> = par_map(total, |i| helper.answer(&queries[i]));
        let ok = (0..total).all(|i| match (&answers[i], &slots[i]) {
            (Ok(ans), _) if ans.c0.len() != p.n || ans.c1.len() != p.n || ans.c0.iter().chain(&ans.c1).any(|&v| v >= Q_STREAM) => false,
            (Ok(ans), Slot::Canary { u, seed }) => {
                helper.open_canary(&queries[i], *u, seed).is_ok_and(|s| encrypt_monomial(&p, &self.keys.pk_c, *u, &s) == *ans)
            }
            (Ok(_), Slot::Real { .. }) => true,
            (Err(_), _) => false,
        });
        if !ok {
            self.poison();
            return Err(HalfError::CanaryMismatch);
        }
        let mut place = vec![(0usize, 0usize); items.len()];
        for (i, s) in slots.iter().enumerate() {
            if let Slot::Real { item, mu } = s {
                place[*item] = (i, *mu);
            }
        }
        Ok(par_map(items.len(), |item| {
            let (i, mu) = place[item];
            let ans = answers[i].as_ref().expect("checked above");
            self.extract(ans, items[item].1, mu)
        }))
    }

    /// The same table on every ciphertext.
    pub fn map(&mut self, helper: &dyn HelperLink, x: &[LweCt], lut: &Lut) -> Result<Vec<LweCt>, HalfError> {
        let items: Vec<(&LweCt, &Lut)> = x.iter().map(|c| (c, lut)).collect();
        self.lookup(helper, &items)
    }
}

// ---------------------------------------------------------------------------------------------------------
// Gated feed-forward network over ternary weights
// ---------------------------------------------------------------------------------------------------------

/// `x -> out(down * requant(silu(gate x) * clip(up x)))` over `Z_64`, with the product evaluated as
/// `floor((g + u)^2 / 4) - floor((g - u)^2 / 4)`.
pub struct GatedFfnLayer {
    pub gate: IntWeight,
    pub up: IntWeight,
    pub down: IntWeight,
}

/// The tables of the network.
pub struct FfnLuts {
    pub silu: Lut,
    pub clip: Lut,
    pub quarter_square: Lut,
    pub requant: Lut,
    pub gelu: Lut,
}

/// `4 * silu(v / 4)`-style activations, quantised to small integers.
pub fn ffn_luts(m: usize) -> FfnLuts {
    let silu = |v: f64| v / (1.0 + (-v).exp());
    let gelu = |v: f64| {
        let t = std::f64::consts::FRAC_2_PI.sqrt() * (v + 0.044715 * v * v * v);
        0.5 * v * (1.0 + t.tanh())
    };
    FfnLuts {
        silu: Lut::from_fn(m, move |v| ((4.0 * silu(v as f64 / 4.0)).round() as i64).clamp(-1, 4)),
        clip: Lut::from_fn(m, |v| v.clamp(-4, 4)),
        quarter_square: Lut::from_fn(m, |v| v * v / 4),
        requant: Lut::from_fn(m, |v| (v as f64 / 4.0).round() as i64),
        gelu: Lut::from_fn(m, move |v| ((4.0 * gelu(v as f64 / 4.0)).round() as i64).clamp(-4, 4)),
    }
}

/// `round(15 / sqrt(max(v, 1)))`: a quantised inverse square root.
pub fn inv_sqrt_lut(m: usize) -> Lut {
    Lut::from_fn(m, |v| (15.0 / (v.max(1) as f64).sqrt()).round() as i64)
}

impl GatedFfnLayer {
    /// A random ternary layer with at most `row_nnz` nonzeros feeding each output.
    pub fn random(d: usize, h: usize, row_nnz: usize, seed: &Digest, layer: u64) -> Self {
        let make = |k: usize, n: usize, tag: u64| {
            let mut st = xof(seed, b"ffn-weight", &[layer, tag]);
            let mut w = vec![0i8; k * n];
            for col in 0..n {
                let mut placed = 0;
                while placed < row_nnz.min(k) {
                    let r = st.next_below(k as u64) as usize;
                    if w[r * n + col] == 0 {
                        w[r * n + col] = if st.next_below(2) == 0 { 1 } else { -1 };
                        placed += 1;
                    }
                }
            }
            IntWeight::from_integers(k, n, w).expect("nonempty layer")
        };
        Self { gate: make(d, h, 0), up: make(d, h, 1), down: make(h, d, 2) }
    }

    /// Cleartext reference. The linear sums are reduced mod `M` exactly as the ciphertexts are.
    pub fn eval_clear(&self, x: &[i64], l: &FfnLuts, m: usize) -> Vec<i64> {
        let lin = |w: &IntWeight, x: &[i64]| -> Vec<i64> {
            (0..w.n).map(|c| center_mod((0..w.k).map(|k| w.w[k * w.n + c] as i64 * x[k]).sum(), m)).collect()
        };
        let g: Vec<i64> = lin(&self.gate, x).iter().map(|&v| l.silu.eval(v)).collect();
        let u: Vec<i64> = lin(&self.up, x).iter().map(|&v| l.clip.eval(v)).collect();
        let p: Vec<i64> = g
            .iter()
            .zip(&u)
            .map(|(&a, &b)| l.requant.eval(center_mod(l.quarter_square.eval(a + b) - l.quarter_square.eval(a - b), m)))
            .collect();
        lin(&self.down, &p).iter().map(|&v| l.gelu.eval(v)).collect()
    }

    /// Four helper rounds, `5 h + d` lookups in all.
    pub fn eval(&self, server: &mut Server, helper: &dyn HelperLink, x: &[LweCt], l: &FfnLuts) -> Result<Vec<LweCt>, HalfError> {
        let pre_g = server.linear(&self.gate, x)?;
        let pre_u = server.linear(&self.up, x)?;
        let h = pre_g.len();
        let items: Vec<(&LweCt, &Lut)> = pre_g.iter().map(|c| (c, &l.silu)).chain(pre_u.iter().map(|c| (c, &l.clip))).collect();
        let act = server.lookup(helper, &items)?;
        let (g, u) = act.split_at(h);
        let mut sq_in = server.add(g, u)?;
        sq_in.extend(server.sub(g, u)?);
        let sq = server.map(helper, &sq_in, &l.quarter_square)?;
        let (s, t) = sq.split_at(h);
        let prod = server.sub(s, t)?;
        let p = server.map(helper, &prod, &l.requant)?;
        let down = server.linear(&self.down, &p)?;
        server.map(helper, &down, &l.gelu)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SEEDS: SeedSource = SeedSource::FixedForBenchmark(b"half-server-test");

    fn setup(p: &HalfParams) -> (ClientRequest, Helper, Server) {
        let (client, ticket, keys) = open_request(p, &SEEDS);
        let helper = Helper::admit(ticket);
        (client, helper, Server::new(keys, &SEEDS))
    }

    fn test_params() -> HalfParams {
        let mut p = HalfParams::insecure_test(256, 64).unwrap();
        p.leak_budget_log2 = 0;
        p
    }

    #[test]
    fn every_input_of_every_table_is_exact() {
        for p in [test_params(), HalfParams::insecure_test(64, 17).map(|mut p| { p.leak_budget_log2 = 0; p }).unwrap()] {
            let (mut client, helper, mut server) = setup(&p);
            let m = p.m;
            let xs: Vec<i64> = (0..m).map(|r| center_mod(r as i64, m)).collect();
            let cts = client.encrypt(&xs).unwrap();
            let mut luts = vec![inv_sqrt_lut(m), Lut::from_fn(m, |v| 3 * v + 1)];
            let f = ffn_luts(m);
            luts.extend([f.silu, f.gelu, f.quarter_square]);
            let mut outs = Vec::new();
            for l in &luts {
                outs.push(server.map(&helper, &cts, l).unwrap());
            }
            for (l, out) in luts.iter().zip(&outs) {
                for (&x, ct) in xs.iter().zip(out) {
                    assert!(client.noise_of(ct, l.eval(x)).unsigned_abs() <= ct.noise);
                }
            }
            let flat: Vec<LweCt> = outs.concat();
            let want: Vec<i64> = luts.iter().flat_map(|l| xs.iter().map(|&x| l.eval(x))).collect();
            assert_eq!(client.finish(&flat).unwrap(), want);
        }
    }

    #[test]
    fn multi_layer_gated_ffn_matches_cleartext() {
        let p = test_params();
        let (mut client, helper, mut server) = setup(&p);
        let luts = ffn_luts(p.m);
        let layers: Vec<GatedFfnLayer> = (0..3).map(|i| GatedFfnLayer::random(8, 8, 6, &[7; 32], i)).collect();
        let mut clear: Vec<i64> = vec![3, -2, 4, 0, -4, 1, 2, -1];
        let mut enc = client.encrypt(&clear).unwrap();
        for l in &layers {
            enc = l.eval(&mut server, &helper, &enc, &luts).unwrap();
            clear = l.eval_clear(&clear, &luts, p.m);
        }
        assert_eq!(server.stats().rounds, 12);
        assert_eq!(client.finish(&enc).unwrap(), clear);
        assert!(clear.iter().any(|&v| v != 0));
    }

    /// For a fixed `x` the helper's decryptions cover `Z_M` evenly, and the noise it sees is flood-sized.
    #[test]
    fn helper_view_is_blinded_and_flooded() {
        let p = HalfParams::insecure_test(64, 8).unwrap();
        let (mut client, helper, server) = setup(&p);
        let ct = &client.encrypt(&[3]).unwrap()[0];
        let mut hist = [0usize; 8];
        let mut big = 0;
        let trials = 1600;
        for t in 0..trials {
            let mu = t % 8;
            let q = server.blind_query(ct, mu, &derive(&[1; 32], b"t", &[t as u64]));
            assert_eq!(helper.decrypt_blinded(&q), (3 + mu) % 8);
            hist[helper.decrypt_blinded(&q)] += 1;
            if helper.observed_noise(&q).unsigned_abs() > (1 << HALF_WIRE_BITS) / (8 * p.m as u64) {
                big += 1;
            }
        }
        assert_eq!(hist, [200; 8]);
        // Uniform flood of radius 7 Delta / 16: about 5/7 of the samples exceed Delta / 8.
        assert!(big > trials / 2, "{big}");
    }

    /// Without re-randomisation the `a` part of a query would be a public function of the input ciphertext.
    #[test]
    fn query_a_part_is_rerandomised() {
        let p = test_params();
        let (mut client, _helper, server) = setup(&p);
        let ct = &client.encrypt(&[1]).unwrap()[0];
        let q1 = server.blind_query(ct, 5, &[1; 32]);
        let q2 = server.blind_query(ct, 5, &[2; 32]);
        let same = q1.a.iter().zip(&q2.a).filter(|(x, y)| x == y).count();
        assert!(same < p.n / 8, "{same}");
    }

    /// A server that opens its own request cannot have the victim's query answered under its own key.
    #[test]
    fn replay_under_another_ticket_learns_nothing() {
        let p = test_params();
        let (mut victim, helper, server) = setup(&p);
        let other = SeedSource::FixedForBenchmark(b"attacker");
        let (_, ticket, _) = open_request(&p, &other);
        let rogue = Helper::admit(ticket);
        let ct = &victim.encrypt(&[9]).unwrap()[0];
        let hits = (0..256)
            .filter(|&t| {
                let mu = t % p.m;
                let q = server.blind_query(ct, mu, &derive(&[3; 32], b"t", &[t as u64]));
                assert_eq!(helper.decrypt_blinded(&q), (9 + mu) % p.m);
                rogue.decrypt_blinded(&q) == (9 + mu) % p.m
            })
            .count();
        assert!(hits < 20, "{hits}");
    }

    /// A server cannot unblind a real query by asking the helper to open it.
    #[test]
    fn opening_a_real_query_is_refused() {
        let p = test_params();
        let (mut client, helper, server) = setup(&p);
        let ct = &client.encrypt(&[-7]).unwrap()[0];
        let seed = [4; 32];
        let q = server.blind_query(ct, 11, &seed);
        let u = helper.decrypt_blinded(&q);
        for guess in 0..p.m {
            assert_eq!(helper.open_canary(&q, guess, &seed), Err(HalfError::NotACanary));
        }
        let canary = canary_query(&p, &server.keys.pk_h, u, &seed);
        assert!(helper.open_canary(&canary, u, &seed).is_ok());
        assert_eq!(helper.open_canary(&canary, (u + 1) % p.m, &seed), Err(HalfError::NotACanary));
    }

    #[test]
    fn answers_are_bound_to_queries() {
        let p = test_params();
        let (_, helper, server) = setup(&p);
        let a = canary_query(&p, &server.keys.pk_h, 2, &[5; 32]);
        let b = canary_query(&p, &server.keys.pk_h, 2, &[6; 32]);
        assert_eq!(helper.answer(&a).unwrap(), helper.answer(&a).unwrap());
        assert_ne!(helper.answer(&a).unwrap().c1, helper.answer(&b).unwrap().c1);
    }

    /// Answers `999 * X^0` in the clear for the queries `bad` selects.
    struct Cheater<'a> {
        honest: &'a Helper,
        seen: std::sync::atomic::AtomicUsize,
        every: usize,
    }

    impl HelperLink for Cheater<'_> {
        fn answer(&self, q: &HelperQuery) -> Result<RingCt, HalfError> {
            let i = self.seen.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            if i % self.every != 0 {
                return self.honest.answer(q);
            }
            let p = &self.honest.ticket.params;
            let mut c0 = vec![0u64; p.n];
            c0[0] = mulq(999, p.delta());
            Ok(RingCt { c0, c1: vec![0u64; p.n] })
        }

        fn open_canary(&self, q: &HelperQuery, u: usize, s: &Digest) -> Result<Digest, HalfError> {
            self.honest.open_canary(q, u, s)
        }
    }

    #[test]
    fn non_monomial_helper_is_caught_and_the_request_retired() {
        let p = test_params();
        let (mut client, helper, mut server) = setup(&p);
        let cts = client.encrypt(&[1, 2, 3]).unwrap();
        let cheat = Cheater { honest: &helper, seen: Default::default(), every: 1 };
        let lut = inv_sqrt_lut(p.m);
        assert_eq!(server.map(&cheat, &cts, &lut), Err(HalfError::CanaryMismatch));
        assert!(!server.is_live() && server.keys.ksk_b.is_empty());
        assert_eq!(server.map(&helper, &cts, &lut), Err(HalfError::Retired));
    }

    #[test]
    fn budgets_refuse_before_any_query_leaves() {
        let mut p = test_params();
        p.leak_budget_log2 = -60;
        let (mut client, helper, mut server) = setup(&p);
        let cts = client.encrypt(&[1]).unwrap();
        let lut = inv_sqrt_lut(p.m);
        assert_eq!(server.map(&helper, &cts, &lut), Err(HalfError::LeakBudget));
        let mut loud = cts[0].clone();
        loud.noise = p.max_unflooded_noise();
        assert_eq!(server.map(&helper, &[loud], &lut), Err(HalfError::NoiseBudget));
        assert_eq!(server.stats(), HalfStats::default());
        assert!(client.encrypt(&[32]).is_err());
    }

    #[test]
    fn production_profiles_validate() {
        for prof in [StreamReinsPireProfile::Everyday80, StreamReinsPireProfile::Standard128] {
            let p = HalfParams::production(prof, 64).unwrap();
            assert!(p.max_unflooded_noise() > 1 << 40);
        }
        assert!(HalfParams::production(StreamReinsPireProfile::Std128L127, 64).is_err());
        assert!(HalfParams::insecure_test(64, 65).is_err());
    }
}
