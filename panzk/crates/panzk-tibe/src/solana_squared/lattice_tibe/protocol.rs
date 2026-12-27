// SPDX-License-Identifier: AGPL-3.0-or-later
//! Erasure-free adaptive lattice threshold IBE mempool protocol (`pqtr-c1` + `lattice-tier.md` §§2–3).
//!
//! Covers:
//! - Injective unbounded `(instance, epoch, seq, batch_id)` identity space ([`TibeBatchId`]);
//! - Hash-based key-committing DEM ([`dem_seal`], [`dem_open`], [`dem_key_commitment`]) for
//!   erasure-free adaptive dealing (`Theorem A-large'`, `Lemma X`);
//! - Durable post-lock single-syndrome & single-echo guard ([`LockGuard`]: `Lock`-before-`ω`);
//! - Interleaved RS-certified `ω` (`PreShare`), `Echo`, and `ζ` (`RelShare`) extraction + combiner
//!   with attributable off-polynomial blame;
//! - Deterministic FO-reopening batch key part ([`TibeKeyPart`], [`check_key_part`]) with one
//!   `PostedKey` per batch on voids (`FalseVoid` refusal) and exact void-reserve settlement
//!   ([`settle_void_reserves`]).
//!
//! 100% `no_std`/`alloc`-only (`#![forbid(unsafe_code)]`).

use super::alloc::collections::{BTreeMap, BTreeSet};
use super::alloc::vec;
use super::alloc::vec::Vec;

use dsig_field::keccak::Shake256;
use zeroize::Zeroize;

use super::gauss::{GaussianSampler, ShakeRng, ct_eq};
use super::ibe::{
    C1Error, Ciphertext, IdentityKey, KeyBounds, MasterPubKey, Mpk, decrypt_with_seed, key_valid,
    reopen_with_seed,
};
use super::pack::{pack_bits, unpack_bits};
use super::params::{C1Params, TibeSetup};
use super::ring::{Hash32, Hasher, Poly, RingCtx};
use super::shamir::{DecodeError, ShamirCtx};

// ---------------------------------------------------------------------------
// 1. Injective unbounded batch identity space
// ---------------------------------------------------------------------------

/// Unbounded TIBE batch identity `(instance, epoch, seq, batch_id)`.
///
/// One compact [`MasterPubKey`] covers every `(instance, epoch, seq, batch_id)` up to the
/// profile's release budget (`2^36` for `P_R4096*`), with zero `.reg` directories and zero
/// 256-batch limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TibeBatchId {
    pub instance: [u8; 32],
    pub epoch: u64,
    pub seq: u64,
    pub batch_id: [u8; 32],
}

impl TibeBatchId {
    /// Fixed-width 92-byte injective identity encoding:
    /// `"ssq/c1v2/id:" (12 B) || instance (32 B) || epoch (8 B LE) || seq (8 B LE) || batch_id (32 B)`.
    pub fn to_identity_bytes(&self) -> [u8; 92] {
        let mut out = [0u8; 92];
        out[..12].copy_from_slice(b"ssq/c1v2/id:");
        out[12..44].copy_from_slice(&self.instance);
        out[44..52].copy_from_slice(&self.epoch.to_le_bytes());
        out[52..60].copy_from_slice(&self.seq.to_le_bytes());
        out[60..92].copy_from_slice(&self.batch_id);
        out
    }

    pub fn from_identity_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != 92 || &bytes[..12] != b"ssq/c1v2/id:" {
            return None;
        }
        Some(Self {
            instance: bytes[12..44].try_into().ok()?,
            epoch: u64::from_le_bytes(bytes[44..52].try_into().ok()?),
            seq: u64::from_le_bytes(bytes[52..60].try_into().ok()?),
            batch_id: bytes[60..92].try_into().ok()?,
        })
    }

    pub fn slot_key(&self) -> (u64, u64) {
        (self.epoch, self.seq)
    }
}

// ---------------------------------------------------------------------------
// 2. Hash-based key-committing DEM (`pqtr-c1/src/dem.rs`, `usable.md` §1.4.1 / E3)
// ---------------------------------------------------------------------------

pub const DEM_OVERHEAD: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DemError {
    Short,
    KeyCommitment,
    Tag,
}

fn dem_shake(parts: &[&[u8]]) -> Shake256 {
    let mut h = Shake256::new();
    for p in parts {
        h.update(&(p.len() as u64).to_le_bytes());
        h.update(p);
    }
    h
}

fn dem_h32(parts: &[&[u8]]) -> [u8; 32] {
    let mut out = [0u8; 32];
    dem_shake(parts).finalize_into(&mut out);
    out
}

pub fn dem_key_commitment(key: &[u8; 32]) -> [u8; 32] {
    dem_h32(&[b"c1u/dem-kc", key])
}

fn dem_pad(key: &[u8; 32], ctx: &[u8], data: &mut [u8]) {
    let mut s = dem_shake(&[b"c1u/dem-pad", key, ctx]);
    let mut block = [0u8; 136];
    for chunk in data.chunks_mut(block.len()) {
        s.squeeze(&mut block[..chunk.len()]);
        for (d, p) in chunk.iter_mut().zip(&block) {
            *d ^= p;
        }
    }
    block.zeroize();
}

/// `Seal(K, ctx, m) = κ || c || τ` (bit-identical to `pqtr-c1/src/dem.rs`).
pub fn dem_seal(key: &[u8; 32], ctx: &[u8], m: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(m.len() + DEM_OVERHEAD);
    out.extend_from_slice(&dem_key_commitment(key));
    out.extend_from_slice(m);
    dem_pad(key, ctx, &mut out[32..]);
    let tag = dem_h32(&[b"c1u/dem-tag", key, ctx, &out[32..]]);
    out.extend_from_slice(&tag);
    out
}

/// Open a DEM envelope, verifying `κ` and `τ` in constant time before removing the pad.
pub fn dem_open(key: &[u8; 32], ctx: &[u8], body: &[u8]) -> Result<Vec<u8>, DemError> {
    if body.len() < DEM_OVERHEAD {
        return Err(DemError::Short);
    }
    let (kc, rest) = body.split_at(32);
    let (c, tag) = rest.split_at(rest.len() - 32);
    if !ct_eq(kc, &dem_key_commitment(key)) {
        return Err(DemError::KeyCommitment);
    }
    if !ct_eq(tag, &dem_h32(&[b"c1u/dem-tag", key, ctx, c])) {
        return Err(DemError::Tag);
    }
    let mut m = c.to_vec();
    dem_pad(key, ctx, &mut m);
    Ok(m)
}

// ---------------------------------------------------------------------------
// 3. Long-term master shares, cached Gaussian samplers, erasure-free DKG & Prep
// ---------------------------------------------------------------------------

/// One seat's long-term master secret share `([s']_i, [s]_i)`. Zeroized on drop.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MasterSeatShare {
    pub seat: usize,
    pub s_prime: Poly,
    pub s: Poly,
}

impl Drop for MasterSeatShare {
    fn drop(&mut self) {
        self.s_prime.zeroize();
        self.s.zeroize();
    }
}

impl MasterSeatShare {
    pub fn to_bytes(&self, params: &C1Params) -> Vec<u8> {
        let mut out = Vec::with_capacity(4 + 2 * params.ring_elem_bytes());
        out.extend_from_slice(&(self.seat as u32).to_le_bytes());
        pack_bits(&self.s_prime.0, params.q_bits, &mut out);
        pack_bits(&self.s.0, params.q_bits, &mut out);
        out
    }

    pub fn from_bytes(params: &C1Params, bytes: &[u8]) -> Option<Self> {
        let elem = params.ring_elem_bytes();
        if bytes.len() != 4 + 2 * elem {
            return None;
        }
        let seat = u32::from_le_bytes(bytes[..4].try_into().ok()?) as usize;
        let s_prime = Poly(unpack_bits(&bytes[4..4 + elem], params.d, params.q_bits, params.q)?);
        let s = Poly(unpack_bits(&bytes[4 + elem..], params.d, params.q_bits, params.q)?);
        Some(Self { seat, s_prime, s })
    }
}

/// One seat's share of a fresh Gaussian mask pool `([p0]_i, [p1]_i, [p3]_i)`. Zeroized on drop.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PoolShare {
    pub p0: Poly,
    pub p1: Poly,
    pub p3: Poly,
}

impl Drop for PoolShare {
    fn drop(&mut self) {
        self.p0.zeroize();
        self.p1.zeroize();
        self.p3.zeroize();
    }
}

impl PoolShare {
    pub fn to_bytes(&self, params: &C1Params) -> Vec<u8> {
        let mut out = Vec::with_capacity(3 * params.ring_elem_bytes());
        pack_bits(&self.p0.0, params.q_bits, &mut out);
        pack_bits(&self.p1.0, params.q_bits, &mut out);
        pack_bits(&self.p3.0, params.q_bits, &mut out);
        out
    }

    pub fn from_bytes(params: &C1Params, bytes: &[u8]) -> Option<Self> {
        let elem = params.ring_elem_bytes();
        if bytes.len() != 3 * elem {
            return None;
        }
        let p0 = Poly(unpack_bits(&bytes[..elem], params.d, params.q_bits, params.q)?);
        let p1 = Poly(unpack_bits(&bytes[elem..2 * elem], params.d, params.q_bits, params.q)?);
        let p3 = Poly(unpack_bits(&bytes[2 * elem..], params.d, params.q_bits, params.q)?);
        Some(Self { p0, p1, p3 })
    }
}

/// Cached Gaussian samplers for one [`C1Params`] profile so 1,024+ pools never rebuild CDT tables.
#[derive(Clone, Debug)]
pub struct PoolSampler {
    pub s_deal: GaussianSampler,
    pub p_deal: GaussianSampler,
    pub p_prime_deal: GaussianSampler,
}

impl PoolSampler {
    pub fn new(params: &C1Params) -> Self {
        Self {
            s_deal: GaussianSampler::new(params.sigma_s_deal),
            p_deal: GaussianSampler::new(params.sigma_p_deal),
            p_prime_deal: GaussianSampler::new(params.sigma_p_prime_deal),
        }
    }
}

/// Public seeds `rho_a`, `rho_t` fixed deterministically from `(instance, epoch, roster_root)`.
pub fn public_epoch_seeds(instance: &[u8; 32], epoch: u64, roster_root: &[u8; 32]) -> (Hash32, Hash32) {
    let base = Hasher::new(b"ssq/c1v2/epoch-seed")
        .hash(instance)
        .u64(epoch)
        .hash(roster_root)
        .finish();
    let rho_a = Hasher::new(b"c1v2/rho_a").hash(&base).finish();
    let rho_t = Hasher::new(b"c1v2/rho_t").hash(&base).finish();
    (rho_a, rho_t)
}

/// Output of an erasure-free epoch DKG: one compact [`MasterPubKey`] plus per-seat shares and public `vk_i`.
pub struct EpochDkgOutput {
    pub mpk: MasterPubKey,
    pub seat_shares: Vec<MasterSeatShare>,
    pub vk_shares: Vec<Poly>,
}

/// Run the erasure-free multi-dealer DKG over `dealer_seeds` (`(dealer_id, seat_weight, seed)`
/// with distinct dealers whose combined seat weight is at least `setup.prep_min_qualified()`).
///
/// Each dealer independently samples `(s'_j, s_j) ~ D_{sigma_s_deal}`, shares them at `setup.degree`,
/// seats sum their shares and compute `vk_i = [s']_i + a * [s]_i`, and `b = beta - P_B(0)` is decoded
/// via [`ShamirCtx::decode_interleaved`] (never interpolating a raw subset, spec §4 step 5).
pub fn run_epoch_dkg_weighted(
    setup: &TibeSetup,
    ring: &RingCtx,
    shamir: &ShamirCtx,
    sampler: &PoolSampler,
    rho_a: Hash32,
    rho_t: Hash32,
    dealer_seeds: &[(usize, usize, Hash32)],
) -> Result<EpochDkgOutput, DecodeError> {
    let mut seen = BTreeSet::new();
    let mut total_weight = 0usize;
    for &(dealer, weight, _) in dealer_seeds {
        if !seen.insert(dealer) {
            return Err(DecodeError::NotYetDecodable);
        }
        total_weight = total_weight.saturating_add(weight);
    }
    if total_weight < setup.prep_min_qualified() {
        return Err(DecodeError::NotYetDecodable);
    }
    let d = ring.d;
    let mut agg_s_prime = vec![ring.zero(); setup.n];
    let mut agg_s = vec![ring.zero(); setup.n];
    for &(dealer, _weight, seed) in dealer_seeds {
        let mut rng = ShakeRng::from_parts(&[
            b"ssq/c1v2/dkg-deal",
            &rho_a,
            &rho_t,
            &(dealer as u64).to_le_bytes(),
            &seed,
        ]);
        let sp = sampler.s_deal.sample_poly(ring.m, d, &mut rng);
        let s = sampler.s_deal.sample_poly(ring.m, d, &mut rng);
        let sp_shares = shamir.share(&sp.0, setup.degree, &mut rng);
        let s_shares = shamir.share(&s.0, setup.degree, &mut rng);
        for seat in 0..setup.n {
            for c in 0..d {
                agg_s_prime[seat].0[c] = ring.m.add(agg_s_prime[seat].0[c], sp_shares[seat][c]);
                agg_s[seat].0[c] = ring.m.add(agg_s[seat].0[c], s_shares[seat][c]);
            }
        }
    }
    let a = ring.expand_a(&rho_a);
    let mut vk_shares = Vec::with_capacity(setup.n);
    for seat in 0..setup.n {
        let vk = ring.add(&agg_s_prime[seat], &ring.mul(&a, &agg_s[seat]));
        vk_shares.push(vk);
    }
    let parties: Vec<usize> = (0..setup.n).collect();
    let refs: Vec<&[u64]> = vk_shares.iter().map(|p| p.0.as_slice()).collect();
    let comb_seed = Hasher::new(b"ssq/c1v2/dkg-vk-seed")
        .hash(&rho_a)
        .hash(&rho_t)
        .finish();
    let decoded = shamir.decode_interleaved(
        setup.degree,
        setup.agree_min(),
        &parties,
        &refs,
        &comb_seed,
    )?;
    let beta = ring.constant(setup.params.beta());
    let b = ring.sub(&beta, &Poly(decoded.value_at_zero));
    let mpk = MasterPubKey {
        profile: setup.params.profile,
        rho_a,
        rho_t,
        b,
    };
    let seat_shares = (0..setup.n)
        .map(|seat| MasterSeatShare {
            seat,
            s_prime: agg_s_prime[seat].clone(),
            s: agg_s[seat].clone(),
        })
        .collect();
    Ok(EpochDkgOutput {
        mpk,
        seat_shares,
        vk_shares,
    })
}

/// Equal-seat convenience wrapper around [`run_epoch_dkg_weighted`] (weight 1 per dealer).
pub fn run_epoch_dkg(
    setup: &TibeSetup,
    ring: &RingCtx,
    shamir: &ShamirCtx,
    sampler: &PoolSampler,
    rho_a: Hash32,
    rho_t: Hash32,
    dealer_seeds: &[(usize, Hash32)],
) -> Result<EpochDkgOutput, DecodeError> {
    let weighted: Vec<(usize, usize, Hash32)> = dealer_seeds.iter().map(|&(d, s)| (d, 1, s)).collect();
    run_epoch_dkg_weighted(setup, ring, shamir, sampler, rho_a, rho_t, &weighted)
}

/// One dealer's erasure-free Prep package for `pool` (hash-based DEM envelopes + key commitments, E3–E5).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DealerPoolPackage {
    pub dealer: usize,
    pub pool: u64,
    pub key_commits: Vec<Hash32>,
    pub envelopes: Vec<Vec<u8>>,
}

fn prep_dem_ctx(pool: u64, dealer: usize, recipient: usize) -> [u8; 24] {
    let mut out = [0u8; 24];
    out[..8].copy_from_slice(&pool.to_le_bytes());
    out[8..16].copy_from_slice(&(dealer as u64).to_le_bytes());
    out[16..24].copy_from_slice(&(recipient as u64).to_le_bytes());
    out
}

/// Derive a per-pool envelope key from an epoch pairwise root (erasure-free `Lemma X` / `Theorem A-large'`).
pub fn prep_envelope_key(pairwise_root: &Hash32, pool: u64, dealer: usize, recipient: usize) -> Hash32 {
    Hasher::new(b"c1a/ske")
        .hash(pairwise_root)
        .u64(pool)
        .u64(dealer as u64)
        .u64(recipient as u64)
        .finish()
}

/// Dealer `dealer` deals fresh Gaussian masks `(p0_j, p1_j, p3_j)` for `pool`, sealing each seat's
/// share under the hash-based key-committing DEM (`Lemma X`, zero randomness erasure needed).
pub fn dealer_deal_pool(
    setup: &TibeSetup,
    ring: &RingCtx,
    shamir: &ShamirCtx,
    sampler: &PoolSampler,
    pool: u64,
    dealer: usize,
    dealer_seed: &Hash32,
    pairwise_roots_to_seats: &[Hash32],
) -> DealerPoolPackage {
    assert_eq!(pairwise_roots_to_seats.len(), setup.n);
    let d = ring.d;
    let mut rng = ShakeRng::from_parts(&[
        b"ssq/c1v2/prep-deal",
        &pool.to_le_bytes(),
        &(dealer as u64).to_le_bytes(),
        dealer_seed,
    ]);
    let p0 = sampler.p_deal.sample_poly(ring.m, d, &mut rng);
    let p1 = sampler.p_deal.sample_poly(ring.m, d, &mut rng);
    let p3 = sampler.p_prime_deal.sample_poly(ring.m, d, &mut rng);
    let p0_shares = shamir.share(&p0.0, setup.degree, &mut rng);
    let p1_shares = shamir.share(&p1.0, setup.degree, &mut rng);
    let p3_shares = shamir.share(&p3.0, setup.degree, &mut rng);

    let mut key_commits = Vec::with_capacity(setup.n);
    let mut envelopes = Vec::with_capacity(setup.n);
    for seat in 0..setup.n {
        let share = PoolShare {
            p0: Poly(p0_shares[seat].clone()),
            p1: Poly(p1_shares[seat].clone()),
            p3: Poly(p3_shares[seat].clone()),
        };
        let raw = share.to_bytes(&ring.params);
        let env_key = prep_envelope_key(&pairwise_roots_to_seats[seat], pool, dealer, seat);
        let ctx = prep_dem_ctx(pool, dealer, seat);
        key_commits.push(dem_key_commitment(&env_key));
        envelopes.push(dem_seal(&env_key, &ctx, &raw));
    }
    DealerPoolPackage {
        dealer,
        pool,
        key_commits,
        envelopes,
    }
}

/// Seat `seat` verifies key commitments, opens its committed DEM envelopes from distinct qualified
/// dealers whose combined seat weight is `>= setup.prep_min_qualified()`, and sums its aggregate
/// [`PoolShare`] for `pool`.
pub fn receive_pool_share_weighted(
    setup: &TibeSetup,
    ring: &RingCtx,
    pool: u64,
    seat: usize,
    packages: &[(&DealerPoolPackage, Hash32, usize)],
) -> Result<PoolShare, DemError> {
    if seat >= setup.n {
        return Err(DemError::Short);
    }
    let mut seen = BTreeSet::new();
    let mut total_weight = 0usize;
    for &(pkg, _, weight) in packages {
        if !seen.insert(pkg.dealer) {
            return Err(DemError::Tag);
        }
        total_weight = total_weight.saturating_add(weight);
    }
    if total_weight < setup.prep_min_qualified() {
        return Err(DemError::Short);
    }
    let d = ring.d;
    let mut acc = PoolShare {
        p0: ring.zero(),
        p1: ring.zero(),
        p3: ring.zero(),
    };
    for &(pkg, pairwise_root, _) in packages {
        if pkg.pool != pool || pkg.envelopes.len() != setup.n || pkg.key_commits.len() != setup.n {
            return Err(DemError::Short);
        }
        let env_key = prep_envelope_key(&pairwise_root, pool, pkg.dealer, seat);
        if !ct_eq(&dem_key_commitment(&env_key), &pkg.key_commits[seat]) {
            return Err(DemError::KeyCommitment);
        }
        let ctx = prep_dem_ctx(pool, pkg.dealer, seat);
        let plain = dem_open(&env_key, &ctx, &pkg.envelopes[seat])?;
        let share = PoolShare::from_bytes(&ring.params, &plain).ok_or(DemError::Tag)?;
        for c in 0..d {
            acc.p0.0[c] = ring.m.add(acc.p0.0[c], share.p0.0[c]);
            acc.p1.0[c] = ring.m.add(acc.p1.0[c], share.p1.0[c]);
            acc.p3.0[c] = ring.m.add(acc.p3.0[c], share.p3.0[c]);
        }
    }
    Ok(acc)
}

/// Equal-seat convenience wrapper around [`receive_pool_share_weighted`] (weight 1 per dealer).
pub fn receive_pool_share(
    setup: &TibeSetup,
    ring: &RingCtx,
    pool: u64,
    seat: usize,
    packages: &[(&DealerPoolPackage, Hash32)],
) -> Result<PoolShare, DemError> {
    let weighted: Vec<(&DealerPoolPackage, Hash32, usize)> = packages.iter().map(|&(p, k)| (p, k, 1)).collect();
    receive_pool_share_weighted(setup, ring, pool, seat, &weighted)
}

// ---------------------------------------------------------------------------
// 4. Durable Lock-before-ω & Single-Echo Guard (`lattice-tier.md` §3, `SignsOnce.lean`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LockGuardError {
    /// A different `batch_id` or `pool` was already locked for this `(epoch, seq)`.
    ConflictingSlot,
    /// This `pool` was already locked to a different `(epoch, seq, batch_id)`.
    ConflictingPool,
    /// A different syndrome digest `w_digest` was already echoed for this `pool`.
    ConflictingEcho,
    /// Pool is not locked to this identity yet (`Lock`-before-`ω` violated).
    NotLocked,
    /// Pool has already emitted `ζ` and erased its share.
    PoolConsumed,
    /// Pool index exceeds the master key's release budget `Q`.
    BudgetExhausted,
}

/// Per-member durable guard enforcing the `Lock`-before-`ω` and single-echo invariants:
/// - At most one `(pool, batch_id)` is locked per `(epoch, seq)`;
/// - At most one `(epoch, seq, batch_id)` is locked per `pool`;
/// - `ω` is emitted ONLY after a `> 2/3`-stake lock record is durably persisted;
/// - At most one `w_digest` is echoed per `pool`;
/// - `ζ` consumes the pool share once and only for the echoed `w_digest`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LockGuard {
    pub locked_slots: BTreeMap<(u64, u64), (u64, [u8; 32])>,
    pub locked_pools: BTreeMap<u64, (u64, u64, [u8; 32])>,
    pub echoed_pools: BTreeMap<u64, Hash32>,
    pub consumed_pools: BTreeSet<u64>,
}

impl LockGuard {
    /// Record a verified `> 2/3`-stake batch lock before emitting `ω`.
    /// Idempotent for identical `(pool, id)`; refuses any equivocation on slot or pool.
    pub fn record_lock(
        &mut self,
        budget: u64,
        pool: u64,
        id: &TibeBatchId,
    ) -> Result<(), LockGuardError> {
        if pool >= budget {
            return Err(LockGuardError::BudgetExhausted);
        }
        let slot = id.slot_key();
        if let Some(&(prev_pool, prev_batch)) = self.locked_slots.get(&slot) {
            if prev_pool != pool || prev_batch != id.batch_id {
                return Err(LockGuardError::ConflictingSlot);
            }
        }
        if let Some(&(pe, ps, pb)) = self.locked_pools.get(&pool) {
            if pe != id.epoch || ps != id.seq || pb != id.batch_id {
                return Err(LockGuardError::ConflictingPool);
            }
        }
        self.locked_slots.insert(slot, (pool, id.batch_id));
        self.locked_pools.insert(pool, (id.epoch, id.seq, id.batch_id));
        Ok(())
    }

    /// Record a post-lock `(epoch, seq) -> (pool, batch_id)` binding during WAL replay or checks.
    pub fn bind_after_lock(
        &mut self,
        epoch: u64,
        seq: u64,
        pool: u64,
        batch_id: [u8; 32],
    ) -> Result<(), LockGuardError> {
        let id = TibeBatchId {
            instance: [0; 32],
            epoch,
            seq,
            batch_id,
        };
        self.record_lock(u64::MAX, pool, &id)
    }

    /// Check that `(pool, id)` is durably locked and not yet consumed before computing `ω`.
    pub fn check_omega_allowed(&self, pool: u64, id: &TibeBatchId) -> Result<(), LockGuardError> {
        if self.consumed_pools.contains(&pool) {
            return Err(LockGuardError::PoolConsumed);
        }
        match self.locked_pools.get(&pool) {
            Some(&(e, s, b)) if e == id.epoch && s == id.seq && b == id.batch_id => Ok(()),
            _ => Err(LockGuardError::NotLocked),
        }
    }

    /// Durably record the first certified `w_digest` echoed for `pool`.
    pub fn record_echo(&mut self, pool: u64, w_digest: Hash32) -> Result<(), LockGuardError> {
        if !self.locked_pools.contains_key(&pool) {
            return Err(LockGuardError::NotLocked);
        }
        if let Some(&prev) = self.echoed_pools.get(&pool) {
            if prev != w_digest {
                return Err(LockGuardError::ConflictingEcho);
            }
            return Ok(());
        }
        self.echoed_pools.insert(pool, w_digest);
        Ok(())
    }

    /// Mark `pool` consumed when emitting `ζ` for `w_digest`.
    pub fn consume_for_zeta(&mut self, pool: u64, w_digest: Hash32) -> Result<(), LockGuardError> {
        if self.consumed_pools.contains(&pool) {
            return Err(LockGuardError::PoolConsumed);
        }
        match self.echoed_pools.get(&pool) {
            Some(&d) if d == w_digest => {
                self.consumed_pools.insert(pool);
                Ok(())
            }
            Some(_) => Err(LockGuardError::ConflictingEcho),
            None => Err(LockGuardError::NotLocked),
        }
    }
}

// ---------------------------------------------------------------------------
// 5. Post-lock ω / Echo / ζ share extraction, RS certification & blame
// ---------------------------------------------------------------------------

/// One seat's syndrome share `ω_i = [p0]_i + a * [p1]_i + h_id * [p3]_i`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PreShare {
    pub seat: usize,
    pub pool: u64,
    pub omega: Poly,
}

impl PreShare {
    pub fn compute(ring: &RingCtx, mpk: &Mpk, id: &[u8], seat: usize, pool: u64, share: &PoolShare) -> Self {
        let h_id = ring.expand_h_id(id);
        let omega = ring.add(
            &share.p0,
            &ring.add(&ring.mul(&mpk.a, &share.p1), &ring.mul(&h_id, &share.p3)),
        );
        Self { seat, pool, omega }
    }

    pub fn to_bytes(&self, params: &C1Params) -> Vec<u8> {
        let mut out = Vec::with_capacity(12 + params.ring_elem_bytes());
        out.extend_from_slice(&(self.seat as u32).to_le_bytes());
        out.extend_from_slice(&self.pool.to_le_bytes());
        pack_bits(&self.omega.0, params.q_bits, &mut out);
        out
    }

    pub fn from_bytes(params: &C1Params, bytes: &[u8]) -> Option<Self> {
        if bytes.len() != 12 + params.ring_elem_bytes() {
            return None;
        }
        let seat = u32::from_le_bytes(bytes[..4].try_into().ok()?) as usize;
        let pool = u64::from_le_bytes(bytes[4..12].try_into().ok()?);
        let omega = Poly(unpack_bits(&bytes[12..], params.d, params.q_bits, params.q)?);
        Some(Self { seat, pool, omega })
    }
}

pub fn w_digest(pool: u64, id: &[u8], w: &Poly) -> Hash32 {
    Hasher::new(b"ssq/c1v2/w")
        .u64(pool)
        .bytes(id)
        .u64s(&w.0)
        .finish()
}

/// Certified syndrome `w = W(0)` decoded from `>= agree_min` consistent [`PreShare`]s.
#[derive(Clone, Debug)]
pub struct CertifiedOmega {
    pub w: Poly,
    pub w_digest: Hash32,
    pub agree_seats: Vec<usize>,
    pub off_seats: Vec<usize>,
}

/// Interleaved RS certification of `ω` shares (spec §7).
pub fn certify_omega(
    setup: &TibeSetup,
    shamir: &ShamirCtx,
    pool: u64,
    id: &[u8],
    shares: &[PreShare],
    salt: &Hash32,
) -> Result<CertifiedOmega, DecodeError> {
    let d = setup.params.d;
    let q = setup.params.q;
    let mut seen = vec![false; setup.n];
    let mut used: Vec<&PreShare> = Vec::with_capacity(shares.len());
    for s in shares {
        if s.pool != pool
            || s.seat >= setup.n
            || seen[s.seat]
            || s.omega.0.len() != d
            || s.omega.0.iter().any(|&c| c >= q)
        {
            continue;
        }
        seen[s.seat] = true;
        used.push(s);
    }
    used.sort_by_key(|s| s.seat);
    let parties: Vec<usize> = used.iter().map(|s| s.seat).collect();
    let refs: Vec<&[u64]> = used.iter().map(|s| s.omega.0.as_slice()).collect();
    let mut h = Hasher::new(b"ssq/c1v2/omega-seed").hash(salt).u64(pool).bytes(id);
    for s in &used {
        h = h.u64(s.seat as u64).u64s(&s.omega.0);
    }
    let seed = h.finish();
    let dec = shamir.decode_interleaved(setup.degree, setup.agree_min(), &parties, &refs, &seed)?;
    let w = Poly(dec.value_at_zero);
    let wd = w_digest(pool, id, &w);
    Ok(CertifiedOmega {
        w,
        w_digest: wd,
        agree_seats: dec.agree.into_iter().map(|i| used[i].seat).collect(),
        off_seats: dec.off.into_iter().map(|i| used[i].seat).collect(),
    })
}

/// One seat's key-extraction response share `ζ_i = (z1_i, z3_i)` for certified `w_digest`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelShare {
    pub seat: usize,
    pub pool: u64,
    pub w_digest: Hash32,
    pub z1: Poly,
    pub z3: Poly,
}

impl RelShare {
    /// Compute `z1_i = [p1]_i + [s]_i * c0`, `z3_i = [p3]_i` where `(c0, _) = Decomp_beta(t - w)`.
    pub fn compute(
        ring: &RingCtx,
        mpk: &Mpk,
        pool: u64,
        w_digest: Hash32,
        w: &Poly,
        master: &MasterSeatShare,
        pool_share: &PoolShare,
    ) -> Self {
        let (c0, _c1) = ring.decomp(&ring.sub(&mpk.t, w));
        let sc0 = ring.mul(&ring.ntt(&master.s), &c0);
        let z1 = ring.add(&pool_share.p1, &sc0);
        Self {
            seat: master.seat,
            pool,
            w_digest,
            z1,
            z3: pool_share.p3.clone(),
        }
    }

    pub fn to_bytes(&self, params: &C1Params) -> Vec<u8> {
        let mut out = Vec::with_capacity(44 + 2 * params.ring_elem_bytes());
        out.extend_from_slice(&(self.seat as u32).to_le_bytes());
        out.extend_from_slice(&self.pool.to_le_bytes());
        out.extend_from_slice(&self.w_digest);
        pack_bits(&self.z1.0, params.q_bits, &mut out);
        pack_bits(&self.z3.0, params.q_bits, &mut out);
        out
    }

    pub fn from_bytes(params: &C1Params, bytes: &[u8]) -> Option<Self> {
        let elem = params.ring_elem_bytes();
        if bytes.len() != 44 + 2 * elem {
            return None;
        }
        let seat = u32::from_le_bytes(bytes[..4].try_into().ok()?) as usize;
        let pool = u64::from_le_bytes(bytes[4..12].try_into().ok()?);
        let w_digest: Hash32 = bytes[12..44].try_into().ok()?;
        let z1 = Poly(unpack_bits(&bytes[44..44 + elem], params.d, params.q_bits, params.q)?);
        let z3 = Poly(unpack_bits(&bytes[44 + elem..], params.d, params.q_bits, params.q)?);
        Some(Self {
            seat,
            pool,
            w_digest,
            z1,
            z3,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CombineError {
    NotYetDecodable,
    Key(C1Error),
}

#[derive(Clone, Debug)]
pub struct CombinedKey {
    pub key: IdentityKey,
    pub agree_seats: Vec<usize>,
    pub off_seats: Vec<usize>,
}

/// Robust, attributable combiner `Comb`: interleaved RS-decodes `(z1, z3)` from `>= agree_min`
/// agreeing `RelShare`s, completes `z_full0`, and checks all 4 bounds of `KeyValid`.
#[allow(clippy::too_many_arguments)]
pub fn combine_zeta(
    setup: &TibeSetup,
    ring: &RingCtx,
    shamir: &ShamirCtx,
    mpk: &Mpk,
    pool: u64,
    id: &[u8],
    w: &Poly,
    shares: &[RelShare],
    salt: &Hash32,
) -> Result<CombinedKey, CombineError> {
    let d = ring.d;
    let q = setup.params.q;
    let wd = w_digest(pool, id, w);
    let mut seen = vec![false; setup.n];
    let mut used: Vec<(&RelShare, Vec<u64>)> = Vec::with_capacity(shares.len());
    for s in shares {
        if s.pool != pool
            || s.w_digest != wd
            || s.seat >= setup.n
            || seen[s.seat]
            || s.z1.0.len() != d
            || s.z3.0.len() != d
            || s.z1.0.iter().any(|&c| c >= q)
            || s.z3.0.iter().any(|&c| c >= q)
        {
            continue;
        }
        seen[s.seat] = true;
        let mut row = Vec::with_capacity(2 * d);
        row.extend_from_slice(&s.z1.0);
        row.extend_from_slice(&s.z3.0);
        used.push((s, row));
    }
    used.sort_by_key(|(s, _)| s.seat);
    let parties: Vec<usize> = used.iter().map(|(s, _)| s.seat).collect();
    let refs: Vec<&[u64]> = used.iter().map(|(_, r)| r.as_slice()).collect();
    let mut h = Hasher::new(b"ssq/c1v2/zeta-seed")
        .hash(salt)
        .u64(pool)
        .hash(&wd);
    for (s, r) in &used {
        h = h.u64(s.seat as u64).u64s(r);
    }
    let seed = h.finish();
    let dec = shamir
        .decode_interleaved(setup.degree, setup.agree_min(), &parties, &refs, &seed)
        .map_err(|_| CombineError::NotYetDecodable)?;
    let z1 = Poly(dec.value_at_zero[..d].to_vec());
    let z3 = Poly(dec.value_at_zero[d..].to_vec());
    let (c0, _c1) = ring.decomp(&ring.sub(&mpk.t, w));
    let h_id = ring.expand_h_id(id);
    let key = IdentityKey::complete(ring, mpk, &h_id, z1, c0, z3);
    key_valid(ring, mpk, &setup.key_bounds(), id, &key).map_err(CombineError::Key)?;
    Ok(CombinedKey {
        key,
        agree_seats: dec.agree.into_iter().map(|i| used[i].0.seat).collect(),
        off_seats: dec.off.into_iter().map(|i| used[i].0.seat).collect(),
    })
}

/// Exact full-column check whether a seat's row lies on the degree-`<= setup.degree` polynomial
/// defined by `basis` (`degree + 1` points). Used for attributable blame of lying seats.
pub fn row_on_polynomial(
    setup: &TibeSetup,
    shamir: &ShamirCtx,
    basis_seats: &[usize],
    basis_rows: &[&[u64]],
    candidate_seat: usize,
    candidate_row: &[u64],
) -> Option<bool> {
    let k = setup.degree + 1;
    if basis_seats.len() < k || basis_rows.len() < k || candidate_seat >= setup.n {
        return None;
    }
    if let Some(pos) = basis_seats[..k].iter().position(|&s| s == candidate_seat) {
        return Some(basis_rows[pos] == candidate_row);
    }
    let expected = shamir.interpolate_at_party(&basis_seats[..k], &basis_rows[..k], candidate_seat)?;
    Some(expected.as_slice() == candidate_row)
}

// ---------------------------------------------------------------------------
// 6. Deterministic FO Batch Opening (`TibeKeyPart`) & Void-Reserve Accounting
// ---------------------------------------------------------------------------

/// What a locked batch's TIBE key part states about one sealed order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TibeEntry {
    /// Order opened: carries the 32-byte KEM seed (`tape`) so every verifier deterministically
    /// re-encrypts and opens the order without needing any secret key.
    Opened { ticket: u32, seed: [u8; 32] },
    /// Order is malformed / does not decrypt under the batch's valid identity key.
    Void { ticket: u32 },
}

impl TibeEntry {
    pub fn ticket(&self) -> u32 {
        match self {
            Self::Opened { ticket, .. } | Self::Void { ticket } => *ticket,
        }
    }

    pub fn is_void(&self) -> bool {
        matches!(self, Self::Void { .. })
    }
}

/// What a locked batch carries for its TIBE-sealed orders: one entry per order, plus AT MOST ONE
/// self-verifying `PostedKey` (`IdentityKey::to_posted_bytes`) if and only if at least one order is void.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TibeKeyPart {
    pub entries: Vec<TibeEntry>,
    pub posted_key: Option<Vec<u8>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TibeInvalid {
    TicketOrder,
    VoidWithoutKey,
    KeyWithoutVoid,
    InvalidKey(C1Error),
    KeyTooLong,
    BadSeed(u32),
    /// A builder tried to mark an honestly encrypted ciphertext as void (`honest_never_voided`).
    FalseVoid(u32),
}

impl TibeKeyPart {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&(self.entries.len() as u32).to_le_bytes());
        for e in &self.entries {
            out.extend_from_slice(&e.ticket().to_le_bytes());
            match e {
                TibeEntry::Opened { seed, .. } => {
                    out.push(0);
                    out.extend_from_slice(seed);
                }
                TibeEntry::Void { .. } => out.push(1),
            }
        }
        match &self.posted_key {
            None => out.push(0),
            Some(k) => {
                out.push(1);
                out.extend_from_slice(&(k.len() as u32).to_le_bytes());
                out.extend_from_slice(k);
            }
        }
        out
    }

    pub fn decode(bytes: &[u8]) -> Option<Self> {
        const MAX_ORDERS: usize = 4_096;
        const MAX_KEY_BYTES: usize = 256 * 1024;
        if bytes.len() < 4 {
            return None;
        }
        let mut pos = 0usize;
        let n = u32::from_le_bytes(bytes[pos..pos + 4].try_into().ok()?) as usize;
        pos += 4;
        if n > MAX_ORDERS {
            return None;
        }
        let mut entries = Vec::with_capacity(n);
        for _ in 0..n {
            if pos + 5 > bytes.len() {
                return None;
            }
            let ticket = u32::from_le_bytes(bytes[pos..pos + 4].try_into().ok()?);
            let tag = bytes[pos + 4];
            pos += 5;
            match tag {
                0 => {
                    if pos + 32 > bytes.len() {
                        return None;
                    }
                    let seed: [u8; 32] = bytes[pos..pos + 32].try_into().ok()?;
                    pos += 32;
                    entries.push(TibeEntry::Opened { ticket, seed });
                }
                1 => entries.push(TibeEntry::Void { ticket }),
                _ => return None,
            }
        }
        let has_key = *bytes.get(pos)?;
        pos += 1;
        let posted_key = match has_key {
            0 => None,
            1 => {
                if pos + 4 > bytes.len() {
                    return None;
                }
                let len = u32::from_le_bytes(bytes[pos..pos + 4].try_into().ok()?) as usize;
                pos += 4;
                if len > MAX_KEY_BYTES || pos + len > bytes.len() {
                    return None;
                }
                let k = bytes[pos..pos + len].to_vec();
                pos += len;
                Some(k)
            }
            _ => return None,
        };
        (pos == bytes.len()).then_some(Self { entries, posted_key })
    }
}

/// Build a [`TibeKeyPart`] for a locked batch's orders given the combined [`IdentityKey`].
pub fn build_key_part(
    ring: &RingCtx,
    mpk: &Mpk,
    bounds: &KeyBounds,
    id: &[u8],
    key: &IdentityKey,
    orders: &[(u32, &[u8], &[u8])],
) -> Result<TibeKeyPart, C1Error> {
    key_valid(ring, mpk, bounds, id, key)?;
    let mut entries = Vec::with_capacity(orders.len());
    let mut any_void = false;
    for &(ticket, ct_bytes, aad) in orders {
        let opened = Ciphertext::from_bytes(&ring.params, ct_bytes)
            .and_then(|ct| decrypt_with_seed(ring, mpk, bounds, id, key, &ct, aad).ok());
        match opened {
            Some((seed, _)) => entries.push(TibeEntry::Opened { ticket, seed }),
            None => {
                any_void = true;
                entries.push(TibeEntry::Void { ticket });
            }
        }
    }
    Ok(TibeKeyPart {
        entries,
        posted_key: any_void.then(|| key.to_posted_bytes(ring)),
    })
}

/// Verify a [`TibeKeyPart`] and return `(ticket, Option<plaintext>)` in order.
///
/// Enforces:
/// - `honest_never_voided`: if any entry is `Void`, the posted `IdentityKey` must pass 4-bound
///   `KeyValid` and MUST fail to decrypt that ciphertext (`FalseVoid` otherwise);
/// - `malformed_never_opened`: every `Opened` entry must pass exact FO re-encryption + key-committing AEAD;
/// - `keyset_bounded_once_per_slot`: `posted_key` is present iff `voids > 0`, and bounded by `key_budget`.
#[allow(clippy::too_many_arguments)]
pub fn check_key_part(
    ring: &RingCtx,
    mpk: &Mpk,
    bounds: &KeyBounds,
    id: &[u8],
    key_budget_bytes: usize,
    orders: &[(u32, &[u8], &[u8])],
    part: &TibeKeyPart,
) -> Result<Vec<(u32, Option<Vec<u8>>)>, TibeInvalid> {
    if part.entries.len() != orders.len()
        || part
            .entries
            .iter()
            .zip(orders)
            .any(|(e, &(tk, _, _))| e.ticket() != tk)
    {
        return Err(TibeInvalid::TicketOrder);
    }
    let any_void = part.entries.iter().any(TibeEntry::is_void);
    let key = match (&part.posted_key, any_void) {
        (None, true) => return Err(TibeInvalid::VoidWithoutKey),
        (Some(_), false) => return Err(TibeInvalid::KeyWithoutVoid),
        (None, false) => None,
        (Some(raw), true) => {
            if raw.len() > key_budget_bytes {
                return Err(TibeInvalid::KeyTooLong);
            }
            let k = IdentityKey::from_posted_bytes(ring, mpk, id, raw)
                .map_err(TibeInvalid::InvalidKey)?;
            key_valid(ring, mpk, bounds, id, &k).map_err(TibeInvalid::InvalidKey)?;
            Some(k)
        }
    };
    let mut out = Vec::with_capacity(orders.len());
    for (entry, &(ticket, ct_bytes, aad)) in part.entries.iter().zip(orders) {
        match entry {
            TibeEntry::Opened { seed, .. } => {
                let ct = Ciphertext::from_bytes(&ring.params, ct_bytes)
                    .ok_or(TibeInvalid::BadSeed(ticket))?;
                let pt = reopen_with_seed(ring, mpk, id, &ct, aad, &seed)
                    .map_err(|_| TibeInvalid::BadSeed(ticket))?;
                out.push((ticket, Some(pt)));
            }
            TibeEntry::Void { .. } => {
                let k = key.as_ref().expect("void has valid posted key");
                if let Some(ct) = Ciphertext::from_bytes(&ring.params, ct_bytes) {
                    if decrypt_with_seed(ring, mpk, bounds, id, k, &ct, aad).is_ok() {
                        return Err(TibeInvalid::FalseVoid(ticket));
                    }
                }
                out.push((ticket, None));
            }
        }
    }
    Ok(out)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VoidSettled {
    pub charged: u64,
    pub refunded: u64,
}

/// Exact void-reserve settlement matching Lean `LatticeTibeMempool.void_reserve_conservation`:
/// opened orders pay `0` and receive full `reserved` refund; void orders split `cost` exactly
/// (`cost / v` plus `1` for the first `cost % v` void entries).
pub fn settle_void_reserves(
    entries: &[TibeEntry],
    reserved: u64,
    cost: u64,
) -> BTreeMap<u32, VoidSettled> {
    let voids = entries.iter().filter(|e| e.is_void()).count() as u64;
    let (each, rest) = if voids == 0 {
        (0, 0)
    } else {
        (cost / voids, cost % voids)
    };
    let mut seen_voids = 0u64;
    entries
        .iter()
        .map(|e| {
            let owed = if e.is_void() {
                let extra = u64::from(seen_voids < rest);
                seen_voids += 1;
                each + extra
            } else {
                0
            };
            let charged = owed.min(reserved);
            (
                e.ticket(),
                VoidSettled {
                    charged,
                    refunded: reserved - charged,
                },
            )
        })
        .collect()
}
