// SPDX-License-Identifier: AGPL-3.0-or-later
//! Encryption, 4-bound `KeyValid`, deterministic FO reopening, and decryption (`pqtr-c1` spec §10).
//!
//! `F_id = [1 | a | b | h_id]`, identity key `z = (z_full0, z1, c0, z3)` with `F_id z = t`.
//! Ciphertext: `u0 = a r + e0`, `u1 = round(b r + e1)`, `u2 = round(h_id r + e2)`,
//! `v = round(t r + e' + Encode(seed))` on the first 256 coefficients, plus a key-committing
//! ChaCha20-Poly1305 body (`commitment || ciphertext || tag`, bit-identical to `pqtr_core::body`).
//!
//! 100% `no_std`/`alloc`-only (`#![forbid(unsafe_code)]`): compiles identically in `panzk-zkvm`
//! and in `prover-wasm` (`wasm32-unknown-unknown`) for zero-round-trip offline sealing.

use super::alloc::vec;
use super::alloc::vec::Vec;

use chacha20poly1305::{
    ChaCha20Poly1305, KeyInit,
    aead::{Aead, Payload},
};
use dsig_field::keccak::shake256_parts;
use zeroize::{Zeroize, Zeroizing};

use super::gauss::{GaussianSampler, ShakeRng, ct_eq, sqrt_f64};
use super::pack::{pack_bits, pack_centered, unpack_bits, unpack_centered};
use super::params::{C1Params, KEM_MSG_BITS, TibeProfile};
use super::ring::{Hash32, Hasher, NttPoly, Poly, RingCtx};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum C1Error {
    KeyEquation,
    KeyNorm,
    KeyHighPart,
    KeyIdentityBlockNorm,
    MalformedCiphertext,
    MalformedKey,
    FoReencryptionMismatch,
    KeyCommitment,
    AeadAuthentication,
}

/// Key-committing AEAD body overhead (`32 B` commitment + `16 B` Poly1305 tag).
pub const BODY_OVERHEAD: usize = 48;

fn body_commitment(key: &[u8; 32]) -> [u8; 32] {
    let mut out = [0u8; 32];
    shake256_parts(&[b"pqtr/v1/key-commit", key], &mut out);
    out
}

/// Seal `msg` under a single-use `key` with key-committing ChaCha20-Poly1305 (bit-identical to `pqtr_core::body::seal`).
pub fn body_seal(key: &[u8; 32], aad: &[u8], msg: &[u8]) -> Result<Vec<u8>, C1Error> {
    let ciphertext = ChaCha20Poly1305::new(key.into())
        .encrypt(&Default::default(), Payload { msg, aad })
        .map_err(|_| C1Error::AeadAuthentication)?;
    let mut out = Vec::with_capacity(msg.len() + BODY_OVERHEAD);
    out.extend_from_slice(&body_commitment(key));
    out.extend_from_slice(&ciphertext);
    Ok(out)
}

/// Open a key-committing ChaCha20-Poly1305 body (bit-identical to `pqtr_core::body::open`).
pub fn body_open(key: &[u8; 32], aad: &[u8], body: &[u8]) -> Result<Vec<u8>, C1Error> {
    if body.len() < BODY_OVERHEAD {
        return Err(C1Error::AeadAuthentication);
    }
    let (claim, msg) = body.split_at(32);
    let actual = Zeroizing::new(body_commitment(key));
    if !ct_eq(&*actual, claim) {
        return Err(C1Error::KeyCommitment);
    }
    ChaCha20Poly1305::new(key.into())
        .decrypt(&Default::default(), Payload { msg, aad })
        .map_err(|_| C1Error::AeadAuthentication)
}

/// `mpk = (rho_a, rho_t, b)` with `b` at full precision (`31,296 B` at `P_R4096`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MasterPubKey {
    pub profile: TibeProfile,
    pub rho_a: Hash32,
    pub rho_t: Hash32,
    pub b: Poly,
}

impl MasterPubKey {
    /// Raw `pqtr-c1` bytes: `rho_a || rho_t || pack_bits(b)`.
    pub fn to_raw_bytes(&self) -> Vec<u8> {
        let params = self.profile.params();
        let mut out = Vec::with_capacity(params.mpk_bytes());
        out.extend_from_slice(&self.rho_a);
        out.extend_from_slice(&self.rho_t);
        pack_bits(&self.b.0, params.q_bits, &mut out);
        out
    }

    pub fn from_raw_bytes(profile: TibeProfile, bytes: &[u8]) -> Option<Self> {
        let params = profile.params();
        if bytes.len() != params.mpk_bytes() {
            return None;
        }
        Some(Self {
            profile,
            rho_a: bytes[..32].try_into().ok()?,
            rho_t: bytes[32..64].try_into().ok()?,
            b: Poly(unpack_bits(&bytes[64..], params.d, params.q_bits, params.q)?),
        })
    }

    /// Self-describing wire bytes: `profile_tag:u8 || rho_a || rho_t || pack_bits(b)`.
    pub fn to_bytes(&self) -> Vec<u8> {
        let raw = self.to_raw_bytes();
        let mut out = Vec::with_capacity(1 + raw.len());
        out.push(self.profile as u8);
        out.extend_from_slice(&raw);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let (&tag, rest) = bytes.split_first()?;
        let profile = TibeProfile::from_tag(tag)?;
        Self::from_raw_bytes(profile, rest)
    }

    pub fn digest(&self) -> Hash32 {
        Hasher::new(b"c1v2/mpk")
            .hash(&self.rho_a)
            .hash(&self.rho_t)
            .u64s(&self.b.0)
            .finish()
    }
}

/// Expanded master public key ready for fast offline sealing and decryption.
#[derive(Clone, Debug)]
pub struct Mpk {
    pub key: MasterPubKey,
    pub a: NttPoly,
    pub b: NttPoly,
    pub t: Poly,
    pub t_ntt: NttPoly,
    pub digest: Hash32,
}

impl Mpk {
    pub fn new(ring: &RingCtx, key: MasterPubKey) -> Self {
        assert_eq!(ring.params.d, key.b.0.len());
        let digest = key.digest();
        let t = ring.expand_t(&key.rho_t);
        let t_ntt = ring.ntt(&t);
        Self {
            a: ring.expand_a(&key.rho_a),
            b: ring.ntt(&key.b),
            t,
            t_ntt,
            digest,
            key,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ciphertext {
    pub kem_bytes: Vec<u8>,
    pub body: Vec<u8>,
}

impl Ciphertext {
    pub fn byte_len(&self) -> usize {
        self.kem_bytes.len() + self.body.len()
    }

    /// Flat canonical wire encoding: `kem_bytes || body` (exact KEM length fixed by profile).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.byte_len());
        out.extend_from_slice(&self.kem_bytes);
        out.extend_from_slice(&self.body);
        out
    }

    pub fn from_bytes(params: &C1Params, bytes: &[u8]) -> Option<Self> {
        let kem_len = params.ct_kem_bytes();
        if bytes.len() < kem_len + BODY_OVERHEAD {
            return None;
        }
        Some(Self {
            kem_bytes: bytes[..kem_len].to_vec(),
            body: bytes[kem_len..].to_vec(),
        })
    }
}

/// Extracted identity key `z = (z_full0, z1, c0, z3)` satisfying `F_id z = t`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IdentityKey {
    pub z_full0: Poly,
    pub z1: Poly,
    pub c0: Poly,
    pub z3: Poly,
}

impl Zeroize for IdentityKey {
    fn zeroize(&mut self) {
        self.z_full0.zeroize();
        self.z1.zeroize();
        self.c0.zeroize();
        self.z3.zeroize();
    }
}

impl IdentityKey {
    pub fn complete(
        ring: &RingCtx,
        mpk: &Mpk,
        h_id: &NttPoly,
        z1: Poly,
        c0: Poly,
        z3: Poly,
    ) -> Self {
        let az1 = ring.mul(&mpk.a, &z1);
        let bc0 = ring.mul(&mpk.b, &c0);
        let hz3 = ring.mul(h_id, &z3);
        let z_full0 = ring.sub(&mpk.t, &ring.add(&az1, &ring.add(&bc0, &hz3)));
        Self {
            z_full0,
            z1,
            c0,
            z3,
        }
    }

    pub fn to_posted_bytes(&self, ring: &RingCtx) -> Vec<u8> {
        let mut out = Vec::new();
        pack_centered(ring.m, &self.z1.0, &mut out);
        pack_centered(ring.m, &self.c0.0, &mut out);
        pack_centered(ring.m, &self.z3.0, &mut out);
        out
    }

    pub fn from_posted_bytes(
        ring: &RingCtx,
        mpk: &Mpk,
        id: &[u8],
        bytes: &[u8],
    ) -> Result<Self, C1Error> {
        let d = ring.d;
        let (z1, n1) = unpack_centered(ring.m, bytes, d).ok_or(C1Error::MalformedKey)?;
        let (c0, n2) = unpack_centered(ring.m, &bytes[n1..], d).ok_or(C1Error::MalformedKey)?;
        let (z3, n3) =
            unpack_centered(ring.m, &bytes[n1 + n2..], d).ok_or(C1Error::MalformedKey)?;
        if n1 + n2 + n3 != bytes.len() {
            return Err(C1Error::MalformedKey);
        }
        let h_id = ring.expand_h_id(id);
        Ok(Self::complete(ring, mpk, &h_id, Poly(z1), Poly(c0), Poly(z3)))
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct KeyBounds {
    pub b_z: f64,
    pub c0_inf: u64,
    pub b_3: f64,
}

/// Full 4-bound `KeyValid`: `F_id z = t`, `||z||_2 <= B_z`, `||c0||_inf <= M`, `||z3||_2 <= B_3`.
pub fn key_valid(
    ring: &RingCtx,
    mpk: &Mpk,
    bounds: &KeyBounds,
    id: &[u8],
    key: &IdentityKey,
) -> Result<(), C1Error> {
    let d = ring.d;
    if [&key.z_full0, &key.z1, &key.c0, &key.z3]
        .iter()
        .any(|p| p.0.len() != d || p.0.iter().any(|&c| c >= ring.m.q))
    {
        return Err(C1Error::MalformedKey);
    }
    let h_id = ring.expand_h_id(id);
    let az1 = ring.mul(&mpk.a, &key.z1);
    let bc0 = ring.mul(&mpk.b, &key.c0);
    let hz3 = ring.mul(&h_id, &key.z3);
    let lhs = ring.add(&ring.add(&key.z_full0, &az1), &ring.add(&bc0, &hz3));
    if lhs != mpk.t {
        return Err(C1Error::KeyEquation);
    }
    let norm = sqrt_f64(ring.norm_sq(&[&key.z_full0, &key.z1, &key.c0, &key.z3]));
    if norm > bounds.b_z {
        return Err(C1Error::KeyNorm);
    }
    if key
        .c0
        .0
        .iter()
        .any(|&c| ring.m.to_centered(c).unsigned_abs() > bounds.c0_inf)
    {
        return Err(C1Error::KeyHighPart);
    }
    if sqrt_f64(ring.norm_sq(&[&key.z3])) > bounds.b_3 {
        return Err(C1Error::KeyIdentityBlockNorm);
    }
    Ok(())
}

fn fo_expand(
    mpk_digest: &Hash32,
    id: &[u8],
    seed: &[u8; 32],
) -> (Zeroizing<[u8; 32]>, Zeroizing<[u8; 64]>) {
    let mut out = Zeroizing::new([0u8; 96]);
    shake256_parts(
        &[
            b"c1v2/fo",
            mpk_digest,
            &(id.len() as u64).to_le_bytes(),
            id,
            seed,
        ],
        &mut *out,
    );
    let mut key = Zeroizing::new([0u8; 32]);
    let mut coins = Zeroizing::new([0u8; 64]);
    key.copy_from_slice(&out[..32]);
    coins.copy_from_slice(&out[32..]);
    (key, coins)
}

fn aead_context(mpk_digest: &Hash32, id: &[u8], kem_bytes: &[u8], aad: &[u8]) -> Hash32 {
    Hasher::new(b"c1v2/aead-ad")
        .hash(mpk_digest)
        .bytes(id)
        .bytes(kem_bytes)
        .bytes(aad)
        .finish()
}

pub struct EncRandomness {
    pub r: Poly,
    pub e0: Poly,
    pub e1: Poly,
    pub e2: Poly,
    pub e_prime: Poly,
}

pub fn sample_enc_randomness(ring: &RingCtx, coins: &[u8; 64]) -> EncRandomness {
    let sampler = GaussianSampler::new(ring.params.sigma_r);
    let mut rng = ShakeRng::from_parts(&[b"c1v2/enc-coins", coins]);
    let mut next = || sampler.sample_poly(ring.m, ring.d, &mut rng);
    EncRandomness {
        r: next(),
        e0: next(),
        e1: next(),
        e2: next(),
        e_prime: next(),
    }
}

fn kem_encrypt(
    ring: &RingCtx,
    mpk: &Mpk,
    h_id: &NttPoly,
    seed: &[u8; 32],
    coins: &[u8; 64],
) -> Vec<u8> {
    let p = &ring.params;
    let m = ring.m;
    let rnd = sample_enc_randomness(ring, coins);
    let r_ntt = ring.ntt(&rnd.r);
    let u0 = ring.add(&ring.inv_ntt(&ring.ntt_mul(&mpk.a, &r_ntt)), &rnd.e0);
    let u1 = ring.add(&ring.inv_ntt(&ring.ntt_mul(&mpk.b, &r_ntt)), &rnd.e1);
    let u2 = ring.add(&ring.inv_ntt(&ring.ntt_mul(h_id, &r_ntt)), &rnd.e2);
    let mut v = ring.add(&ring.inv_ntt(&ring.ntt_mul(&mpk.t_ntt, &r_ntt)), &rnd.e_prime);
    let half_q = p.q >> 1;
    for i in 0..KEM_MSG_BITS {
        let bit = ((seed[i >> 3] >> (i & 7)) & 1) as u64;
        v.0[i] = m.add(v.0[i], half_q & bit.wrapping_neg());
    }
    let drop = |x: &[u64], nu: u32| -> Vec<u64> { x.iter().map(|&c| m.bit_drop(c, nu)).collect() };
    let mut out = Vec::with_capacity(p.ct_kem_bytes());
    pack_bits(&u0.0, p.q_bits, &mut out);
    pack_bits(&drop(&u1.0, p.nu_u1), p.q_bits - p.nu_u1, &mut out);
    pack_bits(&drop(&u2.0, p.nu_u2), p.q_bits - p.nu_u2, &mut out);
    pack_bits(
        &drop(&v.0[..KEM_MSG_BITS], p.nu_v),
        p.q_bits - p.nu_v,
        &mut out,
    );
    debug_assert_eq!(out.len(), p.ct_kem_bytes());
    out
}

/// Offline zero-round-trip IBE encryption (`Enc(mpk, id, msg, aad; seed)`).
/// `seed` MUST be uniform, secret, and used once per ciphertext.
pub fn encrypt_with_seed(
    ring: &RingCtx,
    mpk: &Mpk,
    id: &[u8],
    msg: &[u8],
    aad: &[u8],
    seed: [u8; 32],
) -> Ciphertext {
    let seed = Zeroizing::new(seed);
    let (key, coins) = fo_expand(&mpk.digest, id, &seed);
    let h_id = ring.expand_h_id(id);
    let kem_bytes = kem_encrypt(ring, mpk, &h_id, &seed, &coins);
    let ad = aead_context(&mpk.digest, id, &kem_bytes, aad);
    let body = body_seal(&key, &ad, msg).expect("ChaCha20-Poly1305 seal");
    Ciphertext { kem_bytes, body }
}

/// Deterministic FO reopening given the recovered 32-byte KEM seed (`tape`), requiring NO secret key!
/// Any verifier rebuilds `kem_bytes` from `(mpk, id, seed)`, compares in constant time, and opens the body.
pub fn reopen_with_seed(
    ring: &RingCtx,
    mpk: &Mpk,
    id: &[u8],
    ct: &Ciphertext,
    aad: &[u8],
    seed: &[u8; 32],
) -> Result<Vec<u8>, C1Error> {
    if ct.kem_bytes.len() != ring.params.ct_kem_bytes() {
        return Err(C1Error::MalformedCiphertext);
    }
    let (aead_key, coins) = fo_expand(&mpk.digest, id, seed);
    let h_id = ring.expand_h_id(id);
    let expected = kem_encrypt(ring, mpk, &h_id, seed, &coins);
    if !ct_eq(&expected, &ct.kem_bytes) {
        return Err(C1Error::FoReencryptionMismatch);
    }
    let ad = aead_context(&mpk.digest, id, &ct.kem_bytes, aad);
    body_open(&aead_key, &ad, &ct.body)
}

fn unpack_kem(p: &C1Params, bytes: &[u8]) -> Option<(Vec<u64>, Vec<u64>, Vec<u64>, Vec<u64>)> {
    if bytes.len() != p.ct_kem_bytes() {
        return None;
    }
    let d = p.d;
    let w1 = p.q_bits - p.nu_u1;
    let w2 = p.q_bits - p.nu_u2;
    let wv = p.q_bits - p.nu_v;
    let l0 = (d * p.q_bits as usize).div_ceil(8);
    let l1 = (d * w1 as usize).div_ceil(8);
    let l2 = (d * w2 as usize).div_ceil(8);
    let u0 = unpack_bits(&bytes[..l0], d, p.q_bits, p.q)?;
    let u1 = unpack_bits(&bytes[l0..l0 + l1], d, w1, 1 << w1)?;
    let u2 = unpack_bits(&bytes[l0 + l1..l0 + l1 + l2], d, w2, 1 << w2)?;
    let v = unpack_bits(&bytes[l0 + l1 + l2..], KEM_MSG_BITS, wv, 1 << wv)?;
    let ok = |x: &[u64], nu: u32| x.iter().all(|&c| (c << nu) < p.q);
    (ok(&u1, p.nu_u1) && ok(&u2, p.nu_u2) && ok(&v, p.nu_v)).then_some((u0, u1, u2, v))
}

fn rounding_bias(ring: &RingCtx, key: &IdentityKey) -> Vec<u64> {
    let p = &ring.params;
    let m = ring.m;
    let mut y = vec![0i128; p.d];
    if p.nu_u1 > 0 {
        for (acc, &c) in y.iter_mut().zip(&key.c0.0) {
            *acc += m.to_centered(c) as i128;
        }
    }
    if p.nu_u2 > 0 {
        for (acc, &c) in y.iter_mut().zip(&key.z3.0) {
            *acc += m.to_centered(c) as i128;
        }
    }
    let total: i128 = y.iter().sum();
    let mut prefix = 0i128;
    (0..KEM_MSG_BITS)
        .map(|i| {
            prefix += y[i];
            (2 * prefix - total).div_euclid(2).rem_euclid(p.q as i128) as u64
        })
        .collect()
}

pub fn kem_decaps_raw(ring: &RingCtx, key: &IdentityKey, kem_bytes: &[u8]) -> Option<Vec<i64>> {
    let p = &ring.params;
    let m = ring.m;
    let (u0, u1, u2, v) = unpack_kem(p, kem_bytes)?;
    let lift = |x: Vec<u64>, nu: u32| Poly(x.into_iter().map(|c| c << nu).collect());
    let u0 = ring.ntt(&Poly(u0));
    let u1 = ring.ntt(&lift(u1, p.nu_u1));
    let u2 = ring.ntt(&lift(u2, p.nu_u2));
    let sum = ring.ntt_add(
        &ring.ntt_add(
            &ring.ntt_mul(&u0, &ring.ntt(&key.z1)),
            &ring.ntt_mul(&u1, &ring.ntt(&key.c0)),
        ),
        &ring.ntt_mul(&u2, &ring.ntt(&key.z3)),
    );
    let dot = ring.inv_ntt(&sum);
    let bias = rounding_bias(ring, key);
    Some(
        (0..KEM_MSG_BITS)
            .map(|i| m.to_centered(m.add(m.sub(v[i] << p.nu_v, dot.0[i]), bias[i])))
            .collect(),
    )
}

/// Full `Dec`: `KeyValid`, decapsulate `seed`, FO re-encryption check, key-committing AEAD open.
/// Returns `(recovered_seed, plaintext)` so the batch builder can place `recovered_seed` in `TibeKeyPart`.
pub fn decrypt_with_seed(
    ring: &RingCtx,
    mpk: &Mpk,
    bounds: &KeyBounds,
    id: &[u8],
    key: &IdentityKey,
    ct: &Ciphertext,
    aad: &[u8],
) -> Result<([u8; 32], Vec<u8>), C1Error> {
    key_valid(ring, mpk, bounds, id, key)?;
    let raw = kem_decaps_raw(ring, key, &ct.kem_bytes).ok_or(C1Error::MalformedCiphertext)?;
    let quarter_q = (ring.params.q >> 2) as i64;
    let mut seed = Zeroizing::new([0u8; 32]);
    for (i, &c) in raw.iter().enumerate() {
        let bit = (c.abs() > quarter_q) as u8;
        seed[i >> 3] |= bit << (i & 7);
    }
    let pt = reopen_with_seed(ring, mpk, id, ct, aad, &seed)?;
    Ok((*seed, pt))
}

pub fn decrypt(
    ring: &RingCtx,
    mpk: &Mpk,
    bounds: &KeyBounds,
    id: &[u8],
    key: &IdentityKey,
    ct: &Ciphertext,
    aad: &[u8],
) -> Result<Vec<u8>, C1Error> {
    decrypt_with_seed(ring, mpk, bounds, id, key, ct, aad).map(|(_, pt)| pt)
}
