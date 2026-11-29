// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Co-held components and the fingerprint checks of share encryption and partial decryption.
//!
//! Custodian `p` (the *owner*) splits every secret value it uses into two additive components modulo `Q5`,
//! one held with each peer: `v_p = v_p^(q) + v_p^(r)`. The key share `S_p` is split once at key generation.
//! Per batch, the noise, the decryption mask and the flooding term are *defined* as sums of two components
//! that owner and co-holder both derive from their pair seed, so each is inside its bound whenever one of
//! the two is honest. The message share arrives split from the client.
//!
//! Everything `p` then publishes is a public linear map of its components:
//!
//! - body share `B_p = A S_p + Delta x_p + e_p` (`T x K`);
//! - partial decryption `d_p = -A S_p W + m_p` (`T x N`), `m_p = rho_p + phi_p` (uniform mask plus flooding).
//!
//! The two co-holders share a secret key the owner does not know, `eta in Z_{Q5}^{K x TAU}` and
//! `xi in Z_{Q5}^{N x TAU}`, and each stores only a fingerprint of its key component, `S^(c) eta` and
//! `S^(c) W xi` (`D_LWE5 x TAU` each). Per batch a co-holder forms its half of the expected tag from the
//! fingerprint (`T x D_LWE5 x TAU` multiplications, no `T x D_LWE5 x N` product), the two exchange halves,
//! and accept the published matrix `Y` iff `Y key = half_q + half_r`.
//!
//! For a published `Y + e` the residual is `e key`, whatever the plaintext, the noise or the masks are: the
//! decision is taken on ciphertext-level data before anything is decrypted, so it carries no information
//! about them. `e != 0 mod Q5` is nonzero modulo one of the five primes, and survives all `TAU` key columns
//! with probability at most `229^-TAU < 2^-62` (`Hfhss.ActiveFhe.fingerprint_forgery_le_one`, `crt5_nonzero`).

use crate::gate::{Checked, Policy, Reject};
use crate::wf::KEY_ROWS;
use crate::zq::{self, D_LWE5, Q5};
use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::par::par_chunks_mut;
use dark_pouw::proof_freivalds::weight_digest_i8;
use dark_pouw::xof::{ds, Digest, Ts};

/// Independent key columns of every fingerprint.
pub const TAU: usize = 8;
// A deviation that is nonzero modulo the smallest prime of `Q5` passes with probability `229^-TAU`.
const _: () = assert!(229u128.pow(TAU as u32) > 1 << 62);

pub const fn next(p: usize) -> usize {
    (p + 1) % 3
}

pub const fn prev(p: usize) -> usize {
    (p + 2) % 3
}

/// Public context of one encryption batch. Every per-batch stream and every check is bound to it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BatchCtx {
    /// Digest of the three published key shares.
    pub key_id: Digest,
    pub seed_a: Digest,
    pub batch: u64,
    pub t: usize,
}

impl BatchCtx {
    pub fn digest(&self) -> Digest {
        let mut h = Ts::new(ds::LEAF);
        h.absorb(b"fhe-active/batch-ctx").absorb(&self.key_id).absorb(&self.seed_a).absorb_u64(self.batch).absorb_u64(self.t as u64);
        h.digest()
    }
}

/// Context of one decryption: the batch, the ciphertext being decrypted and the weight it was multiplied by.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DecCtx {
    pub batch: BatchCtx,
    pub ct_digest: Digest,
    pub w_digest: Digest,
}

impl DecCtx {
    pub fn digest(&self) -> Digest {
        let mut h = Ts::new(ds::LEAF);
        h.absorb(b"fhe-active/dec-ctx").absorb(&self.batch.digest()).absorb(&self.ct_digest).absorb(&self.w_digest);
        h.digest()
    }
}

fn scoped(pair_seed: &Digest, scope: &Digest) -> Digest {
    let mut h = Ts::new(ds::SEED);
    h.absorb(b"fhe-active/scoped").absorb(pair_seed).absorb(scope);
    h.digest()
}

// ---------------------------------------------------------------------------------------------------------
// Key components
// ---------------------------------------------------------------------------------------------------------

/// The component of `owner`'s key share that `owner` and `next(owner)` derive from their pair seed.
pub fn derived_key_component(pair_seed: &Digest, owner: usize, k: usize) -> Vec<u64> {
    zq::uniform_rows(pair_seed, b"fhe-active/key-component", &[owner as u64], D_LWE5, k)
}

/// Same for the error of the published key share.
pub fn derived_error_component(pair_seed: &Digest, owner: usize, k: usize) -> Vec<u64> {
    zq::uniform_rows(pair_seed, b"fhe-active/key-error-component", &[owner as u64], KEY_ROWS, k)
}

/// `value - derived mod Q5`: the component the owner sends to `prev(owner)`.
pub fn explicit_component(value: &[i8], derived: &[u64]) -> Vec<u64> {
    assert_eq!(value.len(), derived.len());
    value.iter().zip(derived).map(|(&v, &d)| zq::sub(zq::from_i64(v as i64), d)).collect()
}

/// A co-holder's component of `owner`'s key share and of its key-share error.
pub struct HeldKey {
    pub owner: usize,
    pub holder: usize,
    pub k: usize,
    /// `D_LWE5 x K`.
    pub s: Vec<u64>,
    /// `KEY_ROWS x K`.
    pub e: Vec<u64>,
}

impl HeldKey {
    pub fn well_shaped(&self) -> bool {
        self.s.len() == D_LWE5 * self.k && self.e.len() == KEY_ROWS * self.k && self.s.iter().chain(&self.e).all(|&v| v < Q5)
    }

    /// Fixes the component before `A_key` is drawn.
    pub fn digest(&self) -> Digest {
        let ctx = [self.owner as u64, self.holder as u64, self.k as u64];
        let mut h = Ts::new(ds::LEAF);
        h.absorb(&zq::digest_u64(b"fhe-active/held-s", &ctx, &self.s)).absorb(&zq::digest_u64(b"fhe-active/held-e", &ctx, &self.e));
        h.digest()
    }

    /// `A_key S^(c) + E^(c) mod Q5`: this holder's half of the published key share.
    pub fn key_share_half(&self, a_key: &[u64]) -> Vec<u64> {
        zq::add_vec(&zq::matmul(a_key, KEY_ROWS, D_LWE5, &self.s, self.k), &self.e)
    }
}

pub fn half_digest(owner: usize, half: &[u64]) -> Digest {
    zq::digest_u64(b"fhe-active/key-share-half", &[owner as u64], half)
}

/// Co-holder side of the key-share check: `P - my_half` must be the half whose digest the peer announced.
/// With both co-holders honest this holds iff `P = A_key (S^(q) + S^(r)) + E^(q) + E^(r)`; the components were
/// fixed before `A_key`, so a `P` proved to be `A_key S + E` for the committed `S` then forces
/// `S^(q) + S^(r) = S` except with probability `(3 / 229)^KEY_ROWS` (`Hfhss.ActiveFhe.coheld_binding_le_one`).
pub fn check_key_share_halves(policy: &Policy, owner: usize, p: &[u64], my_half: &[u64], peer_half_digest: &Digest) -> Result<(), Reject> {
    if !policy.coheld {
        return Ok(());
    }
    if p.len() != my_half.len() {
        return Err(Reject::Shape);
    }
    if half_digest(owner, &zq::sub_vec(p, my_half)) == *peer_half_digest { Ok(()) } else { Err(Reject::KeyShareComponents) }
}

// ---------------------------------------------------------------------------------------------------------
// Fingerprints
// ---------------------------------------------------------------------------------------------------------

/// The secret check key of one owner, derived from the pair seed of its two co-holders.
pub struct FpKey {
    pub owner: usize,
    pub k: usize,
    pub n: usize,
    /// `K x TAU`.
    pub eta: Vec<u64>,
    /// `N x TAU`.
    pub xi: Vec<u64>,
}

impl FpKey {
    pub fn derive(coholder_pair_seed: &Digest, owner: usize, key_id: &Digest, w_digest: &Digest, k: usize, n: usize) -> Self {
        let mut h = Ts::new(ds::LEAF);
        h.absorb(b"fhe-active/fp-scope").absorb(key_id).absorb(w_digest);
        let seed = scoped(coholder_pair_seed, &h.digest());
        Self {
            owner,
            k,
            n,
            eta: zq::uniform_rows(&seed, b"fhe-active/eta", &[owner as u64], k, TAU),
            xi: zq::uniform_rows(&seed, b"fhe-active/xi", &[owner as u64], n, TAU),
        }
    }
}

/// What a co-holder keeps of its key component once the weight is known: `2 * D_LWE5 * TAU` residues.
pub struct Fingerprint {
    pub owner: usize,
    pub holder: usize,
    pub w_digest: Digest,
    /// `S^(c) eta`, `D_LWE5 x TAU`.
    pub g: Vec<u64>,
    /// `S^(c) W xi`, `D_LWE5 x TAU`.
    pub f: Vec<u64>,
}

impl Fingerprint {
    pub fn build(held: &HeldKey, key: &FpKey, w: &IntWeight) -> Self {
        assert_eq!((held.owner, held.k, w.k, w.n), (key.owner, key.k, key.k, key.n));
        let w_xi = zq::matmul_small_left(&w.w, w.k, w.n, &key.xi, TAU);
        Self {
            owner: held.owner,
            holder: held.holder,
            w_digest: weight_digest_i8(&w.w, w.k, w.n),
            g: zq::matmul(&held.s, D_LWE5, held.k, &key.eta, TAU),
            f: zq::matmul(&held.s, D_LWE5, held.k, &w_xi, TAU),
        }
    }

    pub fn bytes(&self) -> usize {
        5 * (self.g.len() + self.f.len())
    }
}

// ---------------------------------------------------------------------------------------------------------
// Per-batch components derived from a pair seed (owner and one co-holder compute the same values)
// ---------------------------------------------------------------------------------------------------------

/// Noise component of `owner`'s body share: `+-1` w.p. `1/16` each. The six components of a ciphertext sum
/// to noise of variance `3/4` with `|e| <= 6`.
pub fn noise_component(pair_seed: &Digest, ctx: &BatchCtx, owner: usize, k: usize) -> Vec<i8> {
    let seed = scoped(pair_seed, &ctx.digest());
    let mut e = vec![0i8; ctx.t * k];
    par_chunks_mut(&mut e, k.max(1), |r, row| {
        let mut st = zq::stream(&seed, b"fhe-active/noise", &[owner as u64, r as u64]);
        for v in row {
            *v = if st.next_mod(8) == 0 { (st.next_mod(2) as i8) * 2 - 1 } else { 0 };
        }
    });
    e
}

/// Uniform mask component `rho` of `owner`'s partial decryption (`T x N`).
pub fn mask_component(pair_seed: &Digest, ctx: &DecCtx, owner: usize, n: usize) -> Vec<u64> {
    zq::uniform_rows(&scoped(pair_seed, &ctx.digest()), b"fhe-active/rho", &[owner as u64], ctx.batch.t, n)
}

/// Flooding component `phi` of `owner`'s partial decryption, uniform in `[-bound, bound]`.
pub fn flood_component(pair_seed: &Digest, ctx: &DecCtx, owner: usize, n: usize, bound: u64) -> Vec<i64> {
    let seed = scoped(pair_seed, &ctx.digest());
    let mut phi = vec![0i64; ctx.batch.t * n];
    par_chunks_mut(&mut phi, n.max(1), |r, row| {
        let mut st = zq::stream(&seed, b"fhe-active/phi", &[owner as u64, r as u64]);
        for v in row {
            *v = st.next_below(2 * bound + 1) as i64 - bound as i64;
        }
    });
    phi
}

/// `rho + phi mod Q5`: one co-held component of the mask `m_p`.
pub fn masked_flood(rho: &[u64], phi: &[i64]) -> Vec<u64> {
    rho.iter().zip(phi).map(|(&r, &f)| zq::add(r, zq::from_i64(f))).collect()
}

// ---------------------------------------------------------------------------------------------------------
// Share encryption
// ---------------------------------------------------------------------------------------------------------

/// A published body share.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BodyShare {
    pub owner: usize,
    pub ctx: BatchCtx,
    /// `T x K`, entries in `[0, Q5)`.
    pub body: Vec<u64>,
}

/// Owner side: `A S_p + Delta (x^(q) + x^(r)) + e^(q) + e^(r) mod Q5`. `a` is `T x D_LWE5`.
pub fn body_share(owner: usize, ctx: &BatchCtx, a: &[u64], s: &[i8], k: usize, delta: u64, x: [&[u64]; 2], e: [&[i8]; 2]) -> BodyShare {
    let t = ctx.t;
    let mut body = zq::matmul_small_right(a, t, D_LWE5, s, k);
    for (i, b) in body.iter_mut().enumerate() {
        let msg = zq::mul(delta % Q5, zq::add(x[0][i], x[1][i]));
        *b = zq::add(zq::add(*b, msg), zq::from_i64(e[0][i] as i64 + e[1][i] as i64));
    }
    BodyShare { owner, ctx: *ctx, body }
}

/// Co-holder side: `A (S^(c) eta) + (Delta x^(c) + e^(c)) eta`, `T x TAU`.
pub fn body_half(fp: &Fingerprint, key: &FpKey, a: &[u64], t: usize, delta: u64, x_comp: &[u64], e_comp: &[i8]) -> Vec<u64> {
    let k = key.k;
    let lin: Vec<u64> = x_comp.iter().zip(e_comp).map(|(&x, &e)| zq::add(zq::mul(delta % Q5, x), zq::from_i64(e as i64))).collect();
    zq::add_vec(&zq::matmul(a, t, D_LWE5, &fp.g, TAU), &zq::matmul(&lin, t, k, &key.eta, TAU))
}

/// Accepts a body share iff it is for the current batch and `body eta = half_mine + half_peer`.
/// `half_ctx` is the batch the two halves were computed for.
pub fn verify_body(
    policy: &Policy,
    current: &BatchCtx,
    half_ctx: &BatchCtx,
    msg: BodyShare,
    key: &FpKey,
    my_half: &[u64],
    peer_half: &[u64],
) -> Result<Checked<BodyShare>, Reject> {
    let t = msg.ctx.t;
    if msg.owner != key.owner || msg.body.len() != t * key.k || my_half.len() != t * TAU || peer_half.len() != t * TAU {
        return Err(Reject::Shape);
    }
    if msg.body.iter().any(|&v| v >= Q5) {
        return Err(Reject::Range);
    }
    if msg.ctx != *half_ctx || (policy.freshness && msg.ctx != *current) {
        return Err(Reject::Stale);
    }
    if policy.fingerprint && zq::matmul(&msg.body, t, key.k, &key.eta, TAU) != zq::add_vec(my_half, peer_half) {
        return Err(Reject::BodyFingerprint);
    }
    Ok(Checked::issue(msg, policy))
}

// ---------------------------------------------------------------------------------------------------------
// Partial decryption
// ---------------------------------------------------------------------------------------------------------

/// A published partial decryption.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartialDec {
    pub owner: usize,
    pub ctx: DecCtx,
    /// `T x N`, entries in `[0, Q5)`.
    pub d: Vec<u64>,
}

/// Owner side: `-A U_p + m^(q) + m^(r) mod Q5` with the hint `U_p = S_p W` (`D_LWE5 x N`).
pub fn partial_dec(owner: usize, ctx: &DecCtx, a: &[u64], hint: &[i32], n: usize, mask: [&[u64]; 2]) -> PartialDec {
    let t = ctx.batch.t;
    let au = zq::matmul_small_right(a, t, D_LWE5, hint, n);
    let d = au.iter().zip(mask[0]).zip(mask[1]).map(|((&v, &m0), &m1)| zq::add(zq::neg(v), zq::add(m0, m1))).collect();
    PartialDec { owner, ctx: *ctx, d }
}

/// Co-holder side: `-A (S^(c) W xi) + m^(c) xi`, `T x TAU`.
pub fn dec_half(fp: &Fingerprint, key: &FpKey, a: &[u64], t: usize, mask_comp: &[u64]) -> Vec<u64> {
    let af = zq::matmul(a, t, D_LWE5, &fp.f, TAU);
    let mx = zq::matmul(mask_comp, t, key.n, &key.xi, TAU);
    af.iter().zip(&mx).map(|(&v, &m)| zq::add(zq::neg(v), m)).collect()
}

/// Accepts a partial decryption iff it is for the current decryption, the fingerprint was built from the
/// weight being decrypted against, and `d xi = half_mine + half_peer`.
#[allow(clippy::too_many_arguments)]
pub fn verify_partial(
    policy: &Policy,
    current: &DecCtx,
    half_ctx: &DecCtx,
    msg: PartialDec,
    fp: &Fingerprint,
    key: &FpKey,
    my_half: &[u64],
    peer_half: &[u64],
) -> Result<Checked<PartialDec>, Reject> {
    let t = msg.ctx.batch.t;
    if msg.owner != key.owner || fp.owner != key.owner || msg.d.len() != t * key.n || my_half.len() != t * TAU || peer_half.len() != t * TAU {
        return Err(Reject::Shape);
    }
    if msg.d.iter().any(|&v| v >= Q5) {
        return Err(Reject::Range);
    }
    if fp.w_digest != current.w_digest {
        return Err(Reject::Weight);
    }
    if msg.ctx != *half_ctx || (policy.freshness && msg.ctx != *current) {
        return Err(Reject::Stale);
    }
    if policy.fingerprint && zq::matmul(&msg.d, t, key.n, &key.xi, TAU) != zq::add_vec(my_half, peer_half) {
        return Err(Reject::PartialFingerprint);
    }
    Ok(Checked::issue(msg, policy))
}
