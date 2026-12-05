// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Co-held components and the fingerprint checks of share encryption and partial decryption.
//!
//! **Keys by construction.** Custodian `p`'s key share is `S_p = T_{p,next} + T_{p,prev}`, where `T_{p,c}` is a
//! ternary matrix (`+-1` w.p. `1/6` each) that `p` and `c` both expand from their pair seed. `S_p` is short
//! whatever `p` does, because each co-holder computes its own component; no well-formedness proof is needed.
//! A corrupt custodian `k` knows `S_k` and one component of each other share. The part of `S = sum_p S_p` it does
//! not know is `T_{i,j} + T_{j,i}` for the other pair `{i, j}`: the sum of two independent ternary matrices of
//! variance `1/3`, the same distribution as `S_i + S_j` in the semi-honest key generation, so the security
//! estimate against one corrupt custodian is unchanged. What changes is the threshold: two colluding custodians
//! together know every component and hence the whole key.
//!
//! **Per-batch components.** The noise of `p`'s body share is `e_{p,next} + e_{p,prev}`, each `+-1` w.p. `1/8`
//! (variance `1/4`) from a pair seed; the unknown part for a corrupt custodian is again two components of
//! variance `1/4`, as in the semi-honest scheme. The uniform decryption mask `rho_p` is split the same way.
//!
//! **Checks.** Everything `p` publishes is a public linear map of co-held values:
//!
//! - body share `B_p = A S_p + Delta x_p + e_p + pi_p - pi_{next(p)}` (`T x K`), with the message component `x_p`
//!   known to `next(p)` and zero-sum pair masks `pi` ([`body_mask`]) so that no viewer can strip it;
//! - partial decryption `d_p = -A S_p W + rho_p` (`T x N`).
//!
//! The two co-holders share a key the owner does not know, `eta in Z_Q5^{K x TAU}` and `xi in Z_Q5^{N x TAU}`, and
//! each stores only fingerprints of its key component, `T eta` and `T W xi` (`D_LWE5 x TAU` each). Per batch a
//! co-holder forms its half of the expected tag (`T x D_LWE5 x TAU` multiplications, no `T x D_LWE5 x N` product),
//! the two exchange halves, and accept the published matrix `Y` iff `Y key = half_q + half_r`.
//!
//! For a published `Y + e` the residual is `e key`, whatever the plaintext, the noise or the masks: the decision
//! is taken on ciphertext-level data before anything is decrypted, so it carries no information about them.
//! `e != 0 mod Q5` is nonzero modulo one of the five primes and survives all `TAU` key columns with probability at
//! most `229^-TAU < 2^-128` (`Hfhss.ActiveFhe.fingerprint_tau_forgery_zq5`, which composes `crt5_nonzero` with the prime-field bound).

use super::gate::{Checked, Policy, Reject};
use super::zq::{self, D_LWE5, Q5};
use crate::bonsai_ternary_pouw::IntWeight;
use crate::par::par_chunks_mut;
use crate::proof_freivalds::weight_digest_i8;
use crate::xof::{ds, Digest, Ts};

/// Independent key columns of every fingerprint.
pub const TAU: usize = 17;
// A deviation that is nonzero modulo the smallest prime of `Q5` passes with probability `229^-TAU`.
const _: () = assert!(229u128.checked_pow(TAU as u32).is_none());
/// Largest `|e|` of a ciphertext's noise: six components of `|.| <= 1`.
pub const NOISE_ABS_MAX: u32 = 6;
/// Variance of a ciphertext's noise: six components of variance `1/4`.
pub const NOISE_VAR: f64 = 1.5;

pub const fn next(p: usize) -> usize {
    (p + 1) % 3
}

pub const fn prev(p: usize) -> usize {
    (p + 2) % 3
}

/// Public context of one encryption batch. Every per-batch stream and every check is bound to it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BatchCtx {
    /// Identifies the key: the session the pair seeds belong to.
    pub key_id: Digest,
    pub seed_a: Digest,
    pub batch: u64,
    pub t: usize,
}

impl BatchCtx {
    pub fn digest(&self) -> Digest {
        let mut h = Ts::new(ds::LEAF);
        h.absorb(b"coheld5/batch-ctx").absorb(&self.key_id).absorb(&self.seed_a).absorb_u64(self.batch).absorb_u64(self.t as u64);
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
        h.absorb(b"coheld5/dec-ctx").absorb(&self.batch.digest()).absorb(&self.ct_digest).absorb(&self.w_digest);
        h.digest()
    }
}

fn scoped(pair_seed: &Digest, scope: &Digest) -> Digest {
    let mut h = Ts::new(ds::SEED);
    h.absorb(b"coheld5/scoped").absorb(pair_seed).absorb(scope);
    h.digest()
}

// ---------------------------------------------------------------------------------------------------------
// Key components
// ---------------------------------------------------------------------------------------------------------

/// `T_{owner, c}` (`D_LWE5 x K`) from the pair seed of `owner` and `c`: `+-1` w.p. `1/6` each.
pub fn key_component(pair_seed: &Digest, owner: usize, key_id: &Digest, k: usize) -> Vec<i8> {
    let seed = scoped(pair_seed, key_id);
    let mut s = vec![0i8; D_LWE5 * k];
    par_chunks_mut(&mut s, k.max(1), |d, row| {
        let mut st = zq::stream(&seed, b"coheld5/key", &[owner as u64, d as u64]);
        for v in row {
            *v = match st.next_mod(6) {
                0 => -1,
                1 => 1,
                _ => 0,
            };
        }
    });
    s
}

/// `S_p = T_{p,next} + T_{p,prev}`, entries in `[-2, 2]`.
pub fn key_share(comp_next: &[i8], comp_prev: &[i8]) -> Vec<i8> {
    assert_eq!(comp_next.len(), comp_prev.len());
    comp_next.iter().zip(comp_prev).map(|(&a, &b)| a + b).collect()
}

/// A co-holder's component of `owner`'s key share.
pub struct HeldKey {
    pub owner: usize,
    pub holder: usize,
    pub k: usize,
    /// `D_LWE5 x K`, entries in `{-1, 0, 1}`.
    pub s: Vec<i8>,
}

impl HeldKey {
    pub fn derive(pair_seed: &Digest, owner: usize, holder: usize, key_id: &Digest, k: usize) -> Self {
        assert!(owner != holder);
        Self { owner, holder, k, s: key_component(pair_seed, owner, key_id, k) }
    }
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
        h.absorb(b"coheld5/fp-scope").absorb(key_id).absorb(w_digest);
        let seed = scoped(coholder_pair_seed, &h.digest());
        Self {
            owner,
            k,
            n,
            eta: zq::uniform_rows(&seed, b"coheld5/eta", &[owner as u64], k, TAU),
            xi: zq::uniform_rows(&seed, b"coheld5/xi", &[owner as u64], n, TAU),
        }
    }
}

/// What a co-holder keeps of its key component once the weight is known: `2 * D_LWE5 * TAU` residues.
pub struct Fingerprint {
    pub owner: usize,
    pub holder: usize,
    pub w_digest: Digest,
    /// `T eta`, `D_LWE5 x TAU`.
    pub g: Vec<u64>,
    /// `T W xi`, `D_LWE5 x TAU`.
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
            g: zq::matmul_small_left(&held.s, D_LWE5, held.k, &key.eta, TAU),
            f: zq::matmul_small_left(&held.s, D_LWE5, held.k, &w_xi, TAU),
        }
    }

    pub fn bytes(&self) -> usize {
        5 * (self.g.len() + self.f.len())
    }
}

// ---------------------------------------------------------------------------------------------------------
// Per-batch components derived from a pair seed (owner and one co-holder compute the same values)
// ---------------------------------------------------------------------------------------------------------

/// Noise component of `owner`'s body share (`T x K`): `+-1` w.p. `1/8` each.
pub fn noise_component(pair_seed: &Digest, ctx: &BatchCtx, owner: usize, k: usize) -> Vec<i8> {
    let seed = scoped(pair_seed, &ctx.digest());
    let mut e = vec![0i8; ctx.t * k];
    par_chunks_mut(&mut e, k.max(1), |r, row| {
        let mut st = zq::stream(&seed, b"coheld5/noise", &[owner as u64, r as u64]);
        for v in row {
            *v = if st.next_mod(4) == 0 { (st.next_mod(2) as i8) * 2 - 1 } else { 0 };
        }
    });
    e
}

/// Uniform mask component `rho` of `owner`'s partial decryption (`T x N`).
pub fn mask_component(pair_seed: &Digest, ctx: &DecCtx, owner: usize, n: usize) -> Vec<u64> {
    zq::uniform_rows(&scoped(pair_seed, &ctx.digest()), b"coheld5/rho", &[owner as u64], ctx.batch.t, n)
}

/// A uniform pad from a pair seed, for re-randomising additive shares (`label` separates uses).
pub fn pair_pad(pair_seed: &Digest, ctx: &BatchCtx, label: &[u8], len: usize) -> Vec<u64> {
    zq::uniform_rows(&scoped(pair_seed, &ctx.digest()), label, &[], 1, len)
}

// ---------------------------------------------------------------------------------------------------------
// Share encryption
// ---------------------------------------------------------------------------------------------------------

/// `pi_p`, the body mask of owner `p` (`T x K`), from the seed of the pair `{p, prev(p)}`. Owner `p` publishes
/// `B_p + pi_p - pi_{next(p)}`; the masks cancel in the sum of the three body shares. Without them a custodian
/// that knows the message component of a body share it receives (as `next(owner)`) could strip it to
/// `A T + e` for a key component it does not hold, under a single noise component: a weaker Matrix-LWE instance
/// than the ciphertext. With them every published body share carries a uniform mask from a pair the viewer is
/// not in, for every viewer other than the owner.
pub fn body_mask(pair_seed: &Digest, ctx: &BatchCtx, p: usize, k: usize) -> Vec<u64> {
    zq::uniform_rows(&scoped(pair_seed, &ctx.digest()), b"coheld5/body-mask", &[p as u64], ctx.t, k)
}

/// A published body share.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BodyShare {
    pub owner: usize,
    pub ctx: BatchCtx,
    /// `T x K`, entries in `[0, Q5)`.
    pub body: Vec<u64>,
}

/// Owner side: `A S_p + Delta x + e_next + e_prev + pi_p - pi_next mod Q5`. `a` is `T x D_LWE5`, `x` the owner's
/// message component, `pi = [pi_p, pi_{next(p)}]` the body masks ([`body_mask`]).
#[allow(clippy::too_many_arguments)]
pub fn body_share(owner: usize, ctx: &BatchCtx, a: &[u64], s: &[i8], k: usize, delta: u64, x: &[u64], e: [&[i8]; 2], pi: [&[u64]; 2]) -> BodyShare {
    let t = ctx.t;
    assert_eq!(x.len(), t * k);
    let mut body = zq::matmul_small_right(a, t, D_LWE5, s, k);
    for (i, b) in body.iter_mut().enumerate() {
        let msg = zq::mul(delta % Q5, x[i]);
        *b = zq::add(zq::add(*b, msg), zq::from_i64(e[0][i] as i64 + e[1][i] as i64));
        *b = zq::sub(zq::add(*b, pi[0][i]), pi[1][i]);
    }
    BodyShare { owner, ctx: *ctx, body }
}

/// A co-holder's signed part of the owner's body mask: `+pi_owner` for `prev(owner)`, `-pi_{next(owner)}` for
/// `next(owner)`. `pair_seed` is the seed this co-holder shares with the owner.
pub fn body_mask_part(pair_seed: &Digest, ctx: &BatchCtx, owner: usize, holder: usize, k: usize) -> Vec<u64> {
    if holder == prev(owner) {
        body_mask(pair_seed, ctx, owner, k)
    } else {
        assert_eq!(holder, next(owner));
        body_mask(pair_seed, ctx, holder, k).iter().map(|&v| zq::neg(v)).collect()
    }
}

/// Co-holder side: `A (T eta) + (Delta x_c + e_c + mask_c) eta`, `T x TAU`. `x_comp` is the message component this
/// co-holder knows (`None` for the one that knows none), `mask_c` its [`body_mask_part`].
#[allow(clippy::too_many_arguments)]
pub fn body_half(fp: &Fingerprint, key: &FpKey, a: &[u64], t: usize, delta: u64, x_comp: Option<&[u64]>, e_comp: &[i8], mask_c: &[u64]) -> Vec<u64> {
    let k = key.k;
    assert_eq!(e_comp.len(), t * k);
    assert_eq!(mask_c.len(), t * k);
    let lin: Vec<u64> = (0..t * k)
        .map(|i| {
            let xm = x_comp.map_or(0, |x| zq::mul(delta % Q5, x[i]));
            zq::add(zq::add(xm, zq::from_i64(e_comp[i] as i64)), mask_c[i])
        })
        .collect();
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

/// Owner side: `-A U_p + m_next + m_prev mod Q5` with the hint `U_p = S_p W` (`D_LWE5 x N`).
pub fn partial_dec(owner: usize, ctx: &DecCtx, a: &[u64], hint: &[i32], n: usize, mask: [&[u64]; 2]) -> PartialDec {
    let t = ctx.batch.t;
    let au = zq::matmul_small_right(a, t, D_LWE5, hint, n);
    let d = au.iter().zip(mask[0]).zip(mask[1]).map(|((&v, &m0), &m1)| zq::add(zq::neg(v), zq::add(m0, m1))).collect();
    PartialDec { owner, ctx: *ctx, d }
}

/// Co-holder side: `-A (T W xi) + m_c xi`, `T x TAU`.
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

/// Offline hint `U_p = S_p W` (`D_LWE5 x N`), `|U_p| <= 2 K 127`.
pub fn hint(s: &[i8], w: &IntWeight) -> Vec<i32> {
    let (k, n) = (w.k, w.n);
    assert_eq!(s.len(), D_LWE5 * k);
    assert!(2 * (k as u64) * 127 < 1 << 31);
    crate::par::par_map(D_LWE5, |d| {
        let mut row = vec![0i32; n];
        for kk in 0..k {
            let sv = s[d * k + kk] as i32;
            if sv != 0 {
                for (r, &x) in row.iter_mut().zip(&w.w[kk * n..(kk + 1) * n]) {
                    *r += sv * x as i32;
                }
            }
        }
        row
    })
    .concat()
}

/// Bernstein bound (`log2`) on `Pr[|sum_k w_k e_k| >= tau]` for the six-component noise of a ciphertext
/// (independent, zero mean, variance [`NOISE_VAR`], `|e| <= NOISE_ABS_MAX`), `sum w_k^2 = l2sq`, `|w_k| <= wmax`.
pub fn noise_tail_log2(l2sq: u64, wmax: u32, tau: f64) -> f64 {
    let v = NOISE_VAR * l2sq as f64;
    let b = NOISE_ABS_MAX as f64 * wmax as f64;
    1.0 - tau * tau / (2.0 * (v + b * tau / 3.0)) / std::f64::consts::LN_2
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn key_components_are_ternary_and_the_share_is_their_sum() {
        let t = key_component(&[1u8; 32], 0, &[2u8; 32], 5);
        let u = key_component(&[3u8; 32], 0, &[2u8; 32], 5);
        assert!(t.iter().all(|&v| (-1..=1).contains(&v)));
        let nz = t.iter().filter(|&&v| v != 0).count() as f64 / t.len() as f64;
        assert!((nz - 1.0 / 3.0).abs() < 0.02, "{nz}");
        let s = key_share(&t, &u);
        assert!(s.iter().zip(t.iter().zip(&u)).all(|(&s, (&a, &b))| s == a + b));
        // Owner and co-holder derive the same component; another owner, key id or seed gives another one.
        assert_eq!(t, key_component(&[1u8; 32], 0, &[2u8; 32], 5));
        assert_ne!(t, key_component(&[1u8; 32], 1, &[2u8; 32], 5));
        assert_ne!(t, key_component(&[1u8; 32], 0, &[9u8; 32], 5));
    }

    #[test]
    fn body_masks_cancel_in_the_ciphertext_and_each_co_holder_knows_its_part() {
        let ctx = BatchCtx { key_id: [1; 32], seed_a: [2; 32], batch: 3, t: 2 };
        let seed = |a: usize, b: usize| [(10 * a.min(b) + a.max(b)) as u8; 32];
        let k = 7;
        let pi: Vec<Vec<u64>> = (0..3).map(|p| body_mask(&seed(p, prev(p)), &ctx, p, k)).collect();
        for i in 0..ctx.t * k {
            let total = (0..3).fold(0u64, |acc, p| zq::sub(zq::add(acc, pi[p][i]), pi[next(p)][i]));
            assert_eq!(total, 0);
        }
        for owner in 0..3 {
            let parts = zq::add_vec(
                &body_mask_part(&seed(owner, prev(owner)), &ctx, owner, prev(owner), k),
                &body_mask_part(&seed(owner, next(owner)), &ctx, owner, next(owner), k),
            );
            assert_eq!(parts, zq::sub_vec(&pi[owner], &pi[next(owner)]));
        }
    }

    /// Two encryptions under one key: with distinct batches the body difference is not `Delta (x1 - x2)`; reusing
    /// the batch would make it exactly that, publishing the difference of the two plaintexts.
    #[test]
    fn distinct_batches_hide_plaintext_differences_and_reuse_would_not() {
        let (k, t) = (3, 2);
        let key_id = [4u8; 32];
        let s = key_share(&key_component(&[1u8; 32], 0, &key_id, k), &key_component(&[2u8; 32], 0, &key_id, k));
        let a = zq::uniform_rows(&[9u8; 32], b"a", &[], t, D_LWE5);
        let delta = 1u64 << 16;
        let (x1, x2): (Vec<u64>, Vec<u64>) = ((0..t * k).map(|i| i as u64).collect(), (0..t * k).map(|i| 3 * i as u64 + 1).collect());
        let enc = |batch: u64, x: &[u64]| {
            let ctx = BatchCtx { key_id, seed_a: [5; 32], batch, t };
            let e = [noise_component(&[1u8; 32], &ctx, 0, k), noise_component(&[2u8; 32], &ctx, 0, k)];
            let pi = [body_mask(&[2u8; 32], &ctx, 0, k), body_mask(&[1u8; 32], &ctx, 1, k)];
            body_share(0, &ctx, &a, &s, k, delta, x, [&e[0], &e[1]], [&pi[0], &pi[1]]).body
        };
        let msg_diff: Vec<u64> = x1.iter().zip(&x2).map(|(&p, &q)| zq::mul(delta, zq::sub(p, q))).collect();
        assert_ne!(zq::sub_vec(&enc(0, &x1), &enc(1, &x2)), msg_diff);
        assert_eq!(zq::sub_vec(&enc(0, &x1), &enc(0, &x2)), msg_diff);
    }

    #[test]
    fn noise_component_has_variance_one_quarter() {
        let ctx = BatchCtx { key_id: [1; 32], seed_a: [2; 32], batch: 0, t: 64 };
        let e = noise_component(&[5u8; 32], &ctx, 1, 1024);
        let var = e.iter().map(|&v| (v as f64).powi(2)).sum::<f64>() / e.len() as f64;
        assert!((var - 0.25).abs() < 0.01, "{var}");
    }
}
