// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Silent `(t, N)`-threshold custodian correlation generator: replicated CNF/PRSS direct-stream
//! expansion keyed by depth-20 GGM puncturable PRFs (`3 <= N <= 64`, `1 <= t`, `2t < N`).
//!
//! For privacy threshold `t` (`2t < N`), every maximal unqualified coalition `A` of size `t` has a
//! complement `S_j = [N] \ A` of size `N - t` whose 32-byte seed is held exclusively by the
//! custodians in `S_j` (no dealer; no coalition of `<= t` custodians ever sees `S_j`). For `t = 1`
//! (`N` subsets, `S_j = [N] \ {j - 1 mod N}`), custodian `i` holds the `N - 1` subsets containing
//! `i` (`keys[0] = S_i`, `keys[1] = S_{i - 1}`, recovering the canonical 3-party pair layout at
//! `N = 3`).
//!
//! Because `2t < N`, every pair of subsets `(S_a, S_b)` satisfies `S_a ∩ S_b != ∅`, so every
//! product term `x_{S_a} y_{S_b}` and every MAC term `alpha_{S_a} x_{S_b}` has a unique canonical
//! owner in `S_a ∩ S_b`, producing zero-communication additive shares of `x`, `alpha x`, `y`,
//! `alpha y`, and `z = x y` re-randomized via CNF pseudorandom zero-sharing (PRZS). Opened values
//! carry `B61Ext5` MACs and triples / dot products are checked by `N`-party sacrifice.

use crate::field::{self, Ext5};
use crate::ggm::{GgmKey, Seed};
use crate::turboshake::{ds, TurboShake256};

pub const RING_N: usize = 1 << 14;
pub const BATCH_DEPTH: u32 = 20;
/// Ergonomic default committee size (3-of-3 honest-majority `t = 1` CNF).
pub const DEFAULT_PARTIES: usize = 3;
/// Backward-compatible alias for the default 3-party committee size.
pub const PARTIES: usize = DEFAULT_PARTIES;
/// Minimum committee size supporting zero-communication CNF Beaver multiplication (`2t < N`).
pub const MIN_PARTIES: usize = 3;
/// Maximum committee size (matching `hfhss_wire::erasure::MAX_CUSTODIANS` and `u64` subset masks).
pub const MAX_PARTIES: usize = 64;
/// Upper cap on `binom(N, t)` CNF components to prevent combinatorial blowup.
pub const MAX_CNF_SHARES: usize = 4096;

/// Public domain seed binding a realm's stream expansion (`O(1)` setup, zero NTT tables).
#[derive(Clone, Debug)]
pub struct PublicParams {
    pub public_seed: Seed,
}

impl PublicParams {
    pub fn new(public_seed: Seed) -> Self {
        Self { public_seed }
    }

    /// Direct `O(len)` `TurboSHAKE256` stream expansion for subset batch seed `batch_seed`.
    pub fn expand_len(&self, batch_seed: &Seed, label: u64, len: usize) -> Vec<u64> {
        let mut h = TurboShake256::new(ds::NOISE);
        h.absorb(&self.public_seed).absorb(batch_seed).absorb_u64(label).absorb_u64(len as u64);
        (0..len).map(|_| field::sample(&mut h)).collect()
    }

    /// Full `RING_N`-slot expansion (convenience wrapper over [`Self::expand_len`]).
    pub fn expand(&self, batch_seed: &Seed, label: u64) -> Vec<u64> {
        self.expand_len(batch_seed, label, RING_N)
    }
}

/// Seed material of one CNF qualified subset `S_j` as held by each of its members.
#[derive(Clone)]
pub struct PairKey {
    pub pair: usize,
    pub mask: u64,
    pub ggm: GgmKey,
    pub alpha: Ext5,
}

impl PairKey {
    /// Construct a 3-party (`t = 1`) pair key for `S_pair = {pair, (pair + 1) % 3}`.
    pub fn from_seed(pair: usize, seed: &Seed) -> Self {
        let mask = 0b111u64 ^ (1u64 << ((pair + 2) % 3));
        Self::from_seed_with_mask(pair, mask, seed)
    }

    /// Construct a generalized CNF subset key for subset `pair` with member bitmask `mask`.
    pub fn from_seed_with_mask(pair: usize, mask: u64, seed: &Seed) -> Self {
        let mut h = TurboShake256::new(ds::MAC_KEY);
        h.absorb(seed);
        let alpha = Ext5::sample(&mut h);
        let mut r = TurboShake256::new(ds::BATCH);
        r.absorb(seed);
        Self { pair, mask, ggm: GgmKey::new(r.digest32(), BATCH_DEPTH), alpha }
    }

    pub fn batch_seed(&self, b: u64) -> Result<Seed, PcgError> {
        self.ggm.eval(b).ok_or(PcgError::Punctured(b))
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum PcgError {
    Punctured(u64),
    MacCheck,
    TripleCheck,
    InvalidCommittee,
}

fn checked_binom(n: usize, k: usize) -> Option<usize> {
    let k = k.min(n.saturating_sub(k));
    let mut acc: u128 = 1;
    for i in 0..k {
        acc = acc.checked_mul((n - i) as u128)? / (i + 1) as u128;
        if acc > MAX_CNF_SHARES as u128 {
            return None;
        }
    }
    usize::try_from(acc).ok()
}

#[inline]
fn full_mask(n_parties: usize) -> u64 {
    if n_parties == 64 { u64::MAX } else { (1u64 << n_parties) - 1 }
}

/// Enumerate the canonical bitmasks of all `binom(n_parties, threshold)` CNF qualified subsets
/// `S_j = [n_parties] \ A` (`|A| = threshold`, `2 * threshold < n_parties`, `3 <= n_parties <= 64`).
///
/// For `threshold == 1`, component `j in 0..n_parties` excludes party `(j + n_parties - 1) % n_parties`,
/// matching the canonical 3-party pair ordering `S_0 = {0, 1}`, `S_1 = {1, 2}`, `S_2 = {2, 0}`.
pub fn cnf_subsets(n_parties: usize, threshold: usize) -> Result<Vec<u64>, PcgError> {
    if !(MIN_PARTIES..=MAX_PARTIES).contains(&n_parties) || threshold == 0 || 2 * threshold >= n_parties {
        return Err(PcgError::InvalidCommittee);
    }
    let count = checked_binom(n_parties, threshold).ok_or(PcgError::InvalidCommittee)?;
    let all = full_mask(n_parties);
    if threshold == 1 {
        return Ok((0..n_parties)
            .map(|j| all ^ (1u64 << ((j + n_parties - 1) % n_parties)))
            .collect());
    }
    let mut out = Vec::with_capacity(count);
    fn rec(start: usize, rem: usize, n: usize, all: u64, excluded: u64, out: &mut Vec<u64>) {
        if rem == 0 {
            out.push(all ^ excluded);
            return;
        }
        for i in start..=(n - rem) {
            rec(i + 1, rem - 1, n, all, excluded | (1u64 << i), out);
        }
    }
    rec(0, threshold, n_parties, all, 0, &mut out);
    debug_assert_eq!(out.len(), count);
    Ok(out)
}

#[inline]
fn canonical_owner(mask: u64, start: usize, n_parties: usize) -> usize {
    debug_assert_ne!(mask, 0);
    for off in 0..n_parties {
        let p = (start + off) % n_parties;
        if (mask >> p) & 1 == 1 {
            return p;
        }
    }
    unreachable!("non-empty subset mask within 0..n_parties")
}

/// Custodian `id`'s replicated view of one expanded vector across all held CNF subsets.
///
/// For `threshold == 1`, `own = x_{S_id}` and `prev = x_{S_{id - 1}}`, while `extra` holds the
/// remaining `N - 3` subsets containing `id` (empty for `N = 3`).
#[derive(Clone, Debug)]
pub struct Replicated {
    pub own: Vec<u64>,
    pub prev: Vec<u64>,
    pub extra: Vec<Vec<u64>>,
}

impl Replicated {
    #[inline]
    pub fn component(&self, idx: usize) -> &[u64] {
        match idx {
            0 => &self.own,
            1 => &self.prev,
            k => &self.extra[k - 2],
        }
    }

    #[inline]
    pub fn component_count(&self) -> usize {
        2 + self.extra.len()
    }
}

/// Additive share of an authenticated vector plus its replicated parts (needed for products).
#[derive(Clone, Debug)]
pub struct AuthShare {
    pub val: Vec<u64>,
    pub mac: Vec<Ext5>,
    pub rep: Replicated,
}

pub struct TripleShare {
    pub x: AuthShare,
    pub y: AuthShare,
    pub z: Vec<u64>,
}

pub struct CustodianPcg {
    pub id: usize,
    pub n_parties: usize,
    pub threshold: usize,
    /// Held CNF subset keys (`keys[0] = S_id`, `keys[1] = S_{id - 1}` when `threshold == 1`).
    pub keys: Vec<PairKey>,
}

const LBL_ZERO: u64 = 1 << 40;
const LBL_ZERO_MAC: u64 = 2 << 40;

fn zero_stream(seed: &Seed, label: u64, tag: u64) -> TurboShake256 {
    let mut h = TurboShake256::new(ds::ZERO);
    h.absorb(seed).absorb_u64(label).absorb_u64(tag);
    h
}

fn dot_slice(a: &[u64], b: &[u64]) -> u64 {
    let mut acc: u128 = 0;
    let mut out = 0u64;
    for k in 0..a.len() {
        acc += (a[k] as u128) * (b[k] as u128);
        if k % 16 == 15 {
            out = field::add(out, field::reduce(acc));
            acc = 0;
        }
    }
    field::add(out, field::reduce(acc))
}

impl CustodianPcg {
    /// Ergonomic 3-party (`(1, 3)` CNF) constructor: `seed_own` is `S_id`, `seed_prev` is `S_{id-1}`.
    pub fn new(id: usize, seed_own: &Seed, seed_prev: &Seed) -> Self {
        assert!(id < PARTIES, "3-party custodian id out of range");
        let prev_pair = (id + PARTIES - 1) % PARTIES;
        Self {
            id,
            n_parties: PARTIES,
            threshold: 1,
            keys: vec![
                PairKey::from_seed(id, seed_own),
                PairKey::from_seed(prev_pair, seed_prev),
            ],
        }
    }

    /// Construct custodian `id` of a `(threshold, n_parties)` CNF committee (`3 <= n_parties <= 64`,
    /// `2 * threshold < n_parties`) from ONLY the `(subset_idx, seed)` pairs containing `id`.
    pub fn new_committee(
        id: usize,
        n_parties: usize,
        threshold: usize,
        held_seeds: &[(usize, Seed)],
    ) -> Result<Self, PcgError> {
        let masks = cnf_subsets(n_parties, threshold)?;
        if id >= n_parties {
            return Err(PcgError::InvalidCommittee);
        }
        let mut expected_order: Vec<usize> = Vec::new();
        if threshold == 1 {
            let own = id;
            let prev = (id + n_parties - 1) % n_parties;
            expected_order.push(own);
            expected_order.push(prev);
            for (j, &mask) in masks.iter().enumerate() {
                if ((mask >> id) & 1 == 1) && j != own && j != prev {
                    expected_order.push(j);
                }
            }
        } else {
            for (j, &mask) in masks.iter().enumerate() {
                if (mask >> id) & 1 == 1 {
                    expected_order.push(j);
                }
            }
        }
        if held_seeds.len() != expected_order.len() {
            return Err(PcgError::InvalidCommittee);
        }
        let mut by_idx = std::collections::BTreeMap::new();
        for &(j, seed) in held_seeds {
            if j >= masks.len() || ((masks[j] >> id) & 1 == 0) || by_idx.insert(j, seed).is_some() {
                return Err(PcgError::InvalidCommittee);
            }
        }
        let keys = expected_order
            .into_iter()
            .map(|j| {
                let seed = by_idx.remove(&j).ok_or(PcgError::InvalidCommittee)?;
                Ok(PairKey::from_seed_with_mask(j, masks[j], &seed))
            })
            .collect::<Result<Vec<_>, PcgError>>()?;
        Ok(Self { id, n_parties, threshold, keys })
    }

    /// Distribute a full slice of `binom(n_parties, threshold)` subset seeds so each custodian `id`
    /// receives ONLY the subsets containing `id` (never seeing any excluded subset's seed).
    pub fn committee_from_subset_seeds(
        n_parties: usize,
        threshold: usize,
        subset_seeds: &[Seed],
    ) -> Result<Vec<Self>, PcgError> {
        let masks = cnf_subsets(n_parties, threshold)?;
        if subset_seeds.len() != masks.len() {
            return Err(PcgError::InvalidCommittee);
        }
        (0..n_parties)
            .map(|id| {
                let held: Vec<(usize, Seed)> = masks
                    .iter()
                    .enumerate()
                    .filter(|(_, m)| (*m >> id) & 1 == 1)
                    .map(|(j, _)| (j, subset_seeds[j]))
                    .collect();
                Self::new_committee(id, n_parties, threshold, &held)
            })
            .collect()
    }

    #[inline]
    pub fn n_parties(&self) -> usize {
        self.n_parties
    }

    #[inline]
    pub fn threshold(&self) -> usize {
        self.threshold
    }

    #[inline]
    fn val_owner(&self, comp_idx: usize, mask: u64) -> usize {
        canonical_owner(mask, comp_idx % self.n_parties, self.n_parties)
    }

    #[inline]
    fn pair_owner(&self, comp_a: usize, mask_a: u64, mask_b: u64) -> usize {
        canonical_owner(mask_a & mask_b, comp_a % self.n_parties, self.n_parties)
    }

    /// This custodian's additive share of the global MAC key `alpha = sum_j alpha_{S_j}`.
    pub fn alpha_share(&self) -> Ext5 {
        self.keys
            .iter()
            .filter(|k| self.val_owner(k.pair, k.mask) == self.id)
            .fold(Ext5::ZERO, |acc, k| acc.add(k.alpha))
    }

    pub fn seed_bytes(&self) -> usize {
        self.keys.iter().map(|k| k.ggm.size_bytes()).sum()
    }

    fn replicated_len(&self, pp: &PublicParams, b: u64, label: u64, len: usize) -> Result<Replicated, PcgError> {
        debug_assert!(self.keys.len() >= 2);
        let own = pp.expand_len(&self.keys[0].batch_seed(b)?, label, len);
        let prev = pp.expand_len(&self.keys[1].batch_seed(b)?, label, len);
        let mut extra = Vec::with_capacity(self.keys.len() - 2);
        for k in &self.keys[2..] {
            extra.push(pp.expand_len(&k.batch_seed(b)?, label, len));
        }
        Ok(Replicated { own, prev, extra })
    }

    /// Zero-communication SPDZ authentication of a scalar known to all members of CNF subset `S_pair`.
    pub fn pair_known_auth(&self, pair: usize, val: u64) -> (u64, Ext5) {
        let Some(comp) = self.keys.iter().find(|k| k.pair == pair) else {
            return (0, Ext5::ZERO);
        };
        let v_share = if self.val_owner(comp.pair, comp.mask) == self.id { val } else { 0 };
        let alpha_sum = self
            .keys
            .iter()
            .filter(|k| self.pair_owner(k.pair, k.mask, comp.mask) == self.id)
            .fold(Ext5::ZERO, |acc, k| acc.add(k.alpha));
        (v_share, alpha_sum.scale(val))
    }

    /// Pseudorandom zero-sharing over `Ext5` across all `n_parties` custodians (CNF PRZS).
    pub fn zero_share_ext5(&self, b: u64, label: u64, len: usize) -> Result<Vec<Ext5>, PcgError> {
        let mut out = vec![Ext5::ZERO; len];
        for key in &self.keys {
            let seed = key.batch_seed(b)?;
            let leader = key.mask.trailing_zeros() as usize;
            if self.id == leader {
                let mut m = key.mask ^ (1u64 << leader);
                while m != 0 {
                    let p = m.trailing_zeros() as usize;
                    m &= m - 1;
                    let tag = LBL_ZERO_MAC ^ ((key.pair as u64) << 16) ^ (p as u64);
                    let mut zs = zero_stream(&seed, label, tag);
                    for slot in &mut out {
                        *slot = slot.sub(Ext5::sample(&mut zs));
                    }
                }
            } else {
                let tag = LBL_ZERO_MAC ^ ((key.pair as u64) << 16) ^ (self.id as u64);
                let mut zs = zero_stream(&seed, label, tag);
                for slot in &mut out {
                    *slot = slot.add(Ext5::sample(&mut zs));
                }
            }
        }
        Ok(out)
    }

    /// Authenticated pseudorandom vector of exact length `len` (`O(M * len)` work, arbitrary length).
    pub fn auth_vector(&self, pp: &PublicParams, b: u64, label: u64, len: usize) -> Result<AuthShare, PcgError> {
        let rep = self.replicated_len(pp, b, label, len)?;
        let m_held = self.keys.len();

        let mut val = vec![0u64; len];
        for (idx, key) in self.keys.iter().enumerate() {
            if self.val_owner(key.pair, key.mask) == self.id {
                let src = rep.component(idx);
                for k in 0..len {
                    val[k] = field::add(val[k], src[k]);
                }
            }
        }

        // Group `sum_{ia: pair_owner(ia, ib) == id} alpha_{ia}` so each held component `ib` scales once.
        let mut alpha_for_b = vec![Ext5::ZERO; m_held];
        for (ib, kb) in self.keys.iter().enumerate() {
            let mut acc = Ext5::ZERO;
            for ka in &self.keys {
                if self.pair_owner(ka.pair, ka.mask, kb.mask) == self.id {
                    acc = acc.add(ka.alpha);
                }
            }
            alpha_for_b[ib] = acc;
        }

        let mut mac = self.zero_share_ext5(b, label, len)?;
        for (ib, &a_b) in alpha_for_b.iter().enumerate() {
            if a_b != Ext5::ZERO {
                let src = rep.component(ib);
                for k in 0..len {
                    mac[k] = mac[k].add(a_b.scale(src[k]));
                }
            }
        }

        Ok(AuthShare { val, mac, rep })
    }

    /// Pseudorandom zero-sharing over `F_p61` across all `n_parties` custodians (CNF PRZS).
    pub fn zero_share_fp(&self, b: u64, label: u64, len: usize) -> Result<Vec<u64>, PcgError> {
        let mut out = vec![0u64; len];
        for key in &self.keys {
            let seed = key.batch_seed(b)?;
            let leader = key.mask.trailing_zeros() as usize;
            if self.id == leader {
                let mut m = key.mask ^ (1u64 << leader);
                while m != 0 {
                    let p = m.trailing_zeros() as usize;
                    m &= m - 1;
                    let tag = LBL_ZERO ^ ((key.pair as u64) << 16) ^ (p as u64);
                    let mut zs = zero_stream(&seed, label, tag);
                    for slot in &mut out {
                        *slot = field::sub(*slot, field::sample(&mut zs));
                    }
                }
            } else {
                let tag = LBL_ZERO ^ ((key.pair as u64) << 16) ^ (self.id as u64);
                let mut zs = zero_stream(&seed, label, tag);
                for slot in &mut out {
                    *slot = field::add(*slot, field::sample(&mut zs));
                }
            }
        }
        Ok(out)
    }

    /// `2^14` slotwise authenticated Beaver triples for batch `b`.
    pub fn triples(&self, pp: &PublicParams, b: u64) -> Result<TripleShare, PcgError> {
        self.triples_len(pp, b, RING_N)
    }

    /// `len` slotwise authenticated Beaver triples for batch `b` (`O(M * len)` multiplies).
    pub fn triples_len(&self, pp: &PublicParams, b: u64, len: usize) -> Result<TripleShare, PcgError> {
        let x = self.auth_vector(pp, b, 0, len)?;
        let y = self.auth_vector(pp, b, 1, len)?;
        let mut z = self.zero_share_fp(b, 2, len)?;
        for (ia, ka) in self.keys.iter().enumerate() {
            let owned_bs: Vec<usize> = self
                .keys
                .iter()
                .enumerate()
                .filter(|(_, kb)| self.pair_owner(ka.pair, ka.mask, kb.mask) == self.id)
                .map(|(ib, _)| ib)
                .collect();
            if owned_bs.is_empty() {
                continue;
            }
            let xa = x.rep.component(ia);
            for k in 0..len {
                let mut y_sum = 0u64;
                for &ib in &owned_bs {
                    y_sum = field::add(y_sum, y.rep.component(ib)[k]);
                }
                z[k] = field::add(z[k], field::mul(xa[k], y_sum));
            }
        }
        Ok(TripleShare { x, y, z })
    }

    /// Local dot-product parts of `<x, y>` for 3-party replicated `x`, `y`:
    /// - `own_pair = <x.own, y.own>` (known to pair `S_id`),
    /// - `prev_pair = <x.prev, y.prev>` (known to pair `S_{id-1}`),
    /// - `cross = <x.prev, y.own> + <x.own, y.prev>` (known uniquely to `id`).
    pub fn dot_parts(&self, x: &Replicated, y: &Replicated) -> (u64, u64, u64) {
        assert_eq!(x.own.len(), y.own.len());
        let own_pair = dot_slice(&x.own, &y.own);
        let prev_pair = dot_slice(&x.prev, &y.prev);
        let cross = field::add(dot_slice(&x.prev, &y.own), dot_slice(&x.own, &y.prev));
        (own_pair, prev_pair, cross)
    }

    /// Additive share of `<x, y>` for replicated `x`, `y` across all `n_parties` custodians,
    /// zero-shared under `(b, label)`.
    pub fn dot_share(&self, x: &Replicated, y: &Replicated, b: u64, label: u64) -> Result<u64, PcgError> {
        let len = x.own.len();
        assert_eq!(y.own.len(), len);
        assert_eq!(x.component_count(), self.keys.len());
        assert_eq!(y.component_count(), self.keys.len());
        let mut acc = self.zero_share_fp(b, label, 1)?[0];
        let mut y_sum = vec![0u64; len];
        for (ia, ka) in self.keys.iter().enumerate() {
            let owned_bs: Vec<usize> = self
                .keys
                .iter()
                .enumerate()
                .filter(|(_, kb)| self.pair_owner(ka.pair, ka.mask, kb.mask) == self.id)
                .map(|(ib, _)| ib)
                .collect();
            if owned_bs.is_empty() {
                continue;
            }
            y_sum.fill(0);
            for &ib in &owned_bs {
                let yb = y.component(ib);
                for k in 0..len {
                    y_sum[k] = field::add(y_sum[k], yb[k]);
                }
            }
            acc = field::add(acc, dot_slice(x.component(ia), &y_sum));
        }
        Ok(acc)
    }

    /// Forward-secure deletion of batch `b` from every held subset key.
    pub fn puncture(&mut self, b: u64) {
        for k in self.keys.iter_mut() {
            k.ggm.puncture(b);
        }
    }
}

/// Fiat-Shamir challenge stream over a transcript digest.
pub fn challenge(transcript: &[u8]) -> TurboShake256 {
    let mut h = TurboShake256::new(ds::CHALLENGE);
    h.absorb(transcript);
    h
}

pub fn commit(data: &[u8]) -> [u8; 32] {
    let mut h = TurboShake256::new(ds::COMMIT);
    h.absorb(data);
    h.digest32()
}

/// Domain-separated commitment with party id and salt (prevents cross-party commitment replay).
pub fn commit_party(domain: &[u8], id: usize, salt: &[u8; 32], data: &[u8]) -> [u8; 32] {
    let mut h = TurboShake256::new(ds::COMMIT);
    h.absorb(domain).absorb_u64(id as u64).absorb(salt).absorb(data);
    h.digest32()
}

pub fn fp_bytes(v: &[u64]) -> Vec<u8> {
    v.iter().flat_map(|x| x.to_le_bytes()).collect()
}

/// Local SPDZ MAC-check term `sum_k chi_k (m_k - alpha_i v_k)` for publicly opened `v`.
pub fn mac_check_term(chi: &mut TurboShake256, alpha_i: Ext5, opened: &[u64], mac: &[Ext5]) -> Ext5 {
    let mut acc = Ext5::ZERO;
    for (v, m) in opened.iter().zip(mac) {
        let c = Ext5::sample(chi);
        acc = acc.add(c.mul(m.sub(alpha_i.scale(*v))));
    }
    acc
}

/// Per-party sacrifice of triple batch `t` (checked) against `t2` (consumed).
impl TripleShare {
    /// Round 0: commitment to this party's product shares (fixes `z` before `r` is known).
    pub fn sacrifice_commit(&self, t2: &TripleShare) -> [u8; 32] {
        let mut b = fp_bytes(&self.z);
        b.extend(fp_bytes(&t2.z));
        commit(&b)
    }

    /// Round 1: shares of `eps = r x - x'` and `delta = y - y'`.
    pub fn sacrifice_open(&self, t2: &TripleShare, r: u64) -> (Vec<u64>, Vec<u64>) {
        let n = self.z.len();
        (
            (0..n).map(|k| field::sub(field::mul(r, self.x.val[k]), t2.x.val[k])).collect(),
            (0..n).map(|k| field::sub(self.y.val[k], t2.y.val[k])).collect(),
        )
    }

    /// Round 2: MAC-check term on the opened `eps`, `delta` and the batched relation share
    /// `sum_k chi_k (r z - z' - r delta x - eps y + [id = 0] eps delta)`.
    pub fn sacrifice_verify(
        &self,
        t2: &TripleShare,
        id: usize,
        alpha_i: Ext5,
        r: u64,
        eps: &[u64],
        del: &[u64],
        transcript: &[u8],
    ) -> (Ext5, u64) {
        let n = self.z.len();
        let m_eps: Vec<Ext5> = (0..n).map(|k| self.x.mac[k].scale(r).sub(t2.x.mac[k])).collect();
        let m_del: Vec<Ext5> = (0..n).map(|k| self.y.mac[k].sub(t2.y.mac[k])).collect();
        let mut chi = challenge(transcript);
        let sigma = mac_check_term(&mut chi, alpha_i, eps, &m_eps).add(mac_check_term(&mut chi, alpha_i, del, &m_del));
        let mut chi2 = challenge(transcript);
        chi2.absorb_u64(0xC);
        let mut c = 0u64;
        for k in 0..n {
            let mut ck = field::sub(field::mul(r, self.z[k]), t2.z[k]);
            ck = field::sub(ck, field::mul(field::mul(r, del[k]), self.x.val[k]));
            ck = field::sub(ck, field::mul(eps[k], self.y.val[k]));
            if id == 0 {
                ck = field::add(ck, field::mul(eps[k], del[k]));
            }
            c = field::add(c, field::mul(field::sample(&mut chi2), ck));
        }
        (sigma, c)
    }
}

pub fn sacrifice_scalar(commits: &[[u8; 32]]) -> (u64, Vec<u8>) {
    let tr: Vec<u8> = commits.iter().flatten().copied().collect();
    (field::sample_nonzero(&mut challenge(&tr)), tr)
}

pub fn sacrifice_transcript(mut tr: Vec<u8>, eps: &[u64], del: &[u64]) -> Vec<u8> {
    tr.extend(fp_bytes(eps));
    tr.extend(fp_bytes(del));
    tr
}

/// Complete `N`-party sacrifice check of triple batch `t` against `t2` across `parties`.
pub fn sacrifice_check(
    parties: &[CustodianPcg],
    t: &[TripleShare],
    t2: &[TripleShare],
) -> Result<(), PcgError> {
    let n_parties = parties.len();
    if n_parties < MIN_PARTIES || n_parties != t.len() || n_parties != t2.len() {
        return Err(PcgError::InvalidCommittee);
    }
    let commits: Vec<[u8; 32]> = (0..n_parties).map(|i| t[i].sacrifice_commit(&t2[i])).collect();
    let (r, tr0) = sacrifice_scalar(&commits);
    let opened: Vec<(Vec<u64>, Vec<u64>)> = (0..n_parties).map(|i| t[i].sacrifice_open(&t2[i], r)).collect();
    let len = t[0].z.len();
    let mut eps = vec![0u64; len];
    let mut del = vec![0u64; len];
    for k in 0..len {
        for i in 0..n_parties {
            eps[k] = field::add(eps[k], opened[i].0[k]);
            del[k] = field::add(del[k], opened[i].1[k]);
        }
    }
    let tr = sacrifice_transcript(tr0, &eps, &del);
    let mut sigma = Ext5::ZERO;
    let mut c = 0u64;
    for i in 0..n_parties {
        let (si, ci) = t[i].sacrifice_verify(&t2[i], parties[i].id, parties[i].alpha_share(), r, &eps, &del, &tr);
        sigma = sigma.add(si);
        c = field::add(c, ci);
    }
    if sigma != Ext5::ZERO {
        return Err(PcgError::MacCheck);
    }
    if c != 0 {
        return Err(PcgError::TripleCheck);
    }
    Ok(())
}
