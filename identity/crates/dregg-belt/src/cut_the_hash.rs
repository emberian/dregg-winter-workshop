// SPDX-License-Identifier: AGPL-3.0-or-later
//! A `(t, N)` quorum over one [`jorts_keccak`](crate::jorts_keccak) key. No hash is evaluated on
//! shared secrets when signing: at staging every node a signature could show (each chain of each
//! leaf at each step below the chain's end) is split into Shamir shares, and a signature is `t`
//! parties' shares of the nodes its digits name, interpolated. The chain ends, the tree and the
//! search for the counter are public.
//!
//! What a party sends is hidden and authenticated. Each share limb `s` is an element of
//! `GF(2^128)`; the party sends `m = s + r`, with `r` a one-time mask it shares with the permit
//! holder, and the tag `tau = alpha * s + beta` it was dealt, where `alpha` and the one-time `beta`
//! are the holder's. The holder ([`Holder::open_permit`]) proceeds in this order:
//!
//! 1. the quorum: at least `t` openings, from distinct parties below `N`, of the requested leaf;
//! 2. its latch is readable and the leaf is the latch's next;
//! 3. every limb's residual `tau - (alpha * m + (beta - alpha * r))` is zero, tested on the masked
//!    values and under a random nonzero multiplier, with only "all zero or not" leaving the test;
//! 4. the leaf is bound to the request in the latch, durably;
//! 5. only now are masks removed, the nodes interpolated and the signature assembled, and it is
//!    released if [`verify_wire`](crate::jorts_keccak::verify_wire) accepts it.
//!
//! A refusal at 1 to 3 is the one value [`PermitError::Aborted`] and leaves the latch as it was:
//! the residual of an altered limb is `e_tag - alpha * e_value`, which depends on the alteration
//! and not on any share, so whether the holder aborts says nothing about the key. A wrong value
//! passes 3 with probability `2^-128` per limb. Lean: `PanZk.Custody.CutTheHash`.
//!
//! A party binds `(leaf, message, counter, salt)` in its own latch before it opens, and recomputes
//! the digits from the request, so no holder can have it open one leaf for two codewords. Two
//! signatures under one leaf therefore need `2 t` parties: when `N < 2 t` the leaf is signed once
//! even by a holder whose own latch is lost. For other `(t, N)` that rests on the holder's latch.

// The workspace's two clippy allowances; this crate has its own lint table.
#![allow(clippy::needless_range_loop, clippy::too_many_arguments)]

use alloc::vec;
use alloc::vec::Vec;
use core::ops::{Add, Mul};

use dsig_mldsa::ct::ct_eq_mask_u64;
use dsig_mldsa::keccak::{Shake256, cshake256_framed_32};
use dsig_mldsa::wipe::{SecretBytes, volatile_fill};

use crate::jorts_keccak::{
    Grinder, HostKeccak, KeyMaterial, LeafLog, MAX_CHAINS, MAX_N, Profile, PublicKey, Signed, assemble_wire, bind,
    chain_base, chain_steps, codeword, derive, leaf_digest, release_binding, salt_for,
};
use crate::BeltLatchRecord;

const TAG_POLY: &[u8] = b"DREGG.CTH.POLY/v1";
const TAG_MAC: &[u8] = b"DREGG.CTH.MAC/v1";
const TAG_ALPHA: &[u8] = b"DREGG.CTH.ALPHA/v1";
const TAG_BETA: &[u8] = b"DREGG.CTH.BETA/v1";
const TAG_BLIND: &[u8] = b"DREGG.CTH.BLIND/v1";
const TAG_MASK_KEY: &[u8] = b"DREGG.CTH.MASKKEY/v1";
const TAG_MASK: &[u8] = b"DREGG.CTH.MASK/v1";
const TAG_HOLDER_SALT: &[u8] = b"DREGG.CTH.SALTKEY/v1";

/// An element of `GF(2^128) = GF(2)[x] / (x^128 + x^7 + x^2 + x + 1)`; bit `i` is the coefficient
/// of `x^i`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Fe(pub u128);

/// Low 64 bits of the carry-less product, by integer products of every fourth bit.
#[inline]
fn bmul64(x: u64, y: u64) -> u64 {
    const M: [u64; 4] = [0x1111_1111_1111_1111, 0x2222_2222_2222_2222, 0x4444_4444_4444_4444, 0x8888_8888_8888_8888];
    let xs = [x & M[0], x & M[1], x & M[2], x & M[3]];
    let ys = [y & M[0], y & M[1], y & M[2], y & M[3]];
    let mut z = 0;
    for k in 0..4 {
        let mut acc = 0;
        for i in 0..4 {
            acc ^= xs[i].wrapping_mul(ys[(k + 4 - i) % 4]);
        }
        z |= acc & M[k];
    }
    z
}

/// The 127-bit carry-less product of two 64-bit polynomials.
#[inline]
fn clmul64(x: u64, y: u64) -> u128 {
    let lo = bmul64(x, y);
    let hi = bmul64(x.reverse_bits(), y.reverse_bits()).reverse_bits() >> 1;
    (u128::from(hi) << 64) | u128::from(lo)
}

// Addition in characteristic 2.
#[allow(clippy::suspicious_arithmetic_impl)]
impl Add for Fe {
    type Output = Self;

    #[inline]
    fn add(self, other: Self) -> Self {
        Self(self.0 ^ other.0)
    }
}

impl Mul for Fe {
    type Output = Self;

    /// The product, in time independent of both factors.
    fn mul(self, other: Self) -> Self {
        let (a0, a1) = (self.0 as u64, (self.0 >> 64) as u64);
        let (b0, b1) = (other.0 as u64, (other.0 >> 64) as u64);
        let (low, high) = (clmul64(a0, b0), clmul64(a1, b1));
        let mid = clmul64(a0 ^ a1, b0 ^ b1) ^ low ^ high;
        let (lo, hi) = (low ^ (mid << 64), high ^ (mid >> 64));
        // x^128 = x^7 + x^2 + x + 1, applied to `hi` and then to the seven bits that overflows.
        let over = (hi >> 127) ^ (hi >> 126) ^ (hi >> 121);
        Self(lo ^ hi ^ (hi << 1) ^ (hi << 2) ^ (hi << 7) ^ over ^ (over << 1) ^ (over << 2) ^ (over << 7))
    }
}

impl Fe {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    /// The inverse of a nonzero element (`0` for `0`): the power `2^128 - 2`.
    pub fn inv(self) -> Self {
        let (mut acc, mut sq) = (Self::ONE, self);
        for _ in 1..128 {
            sq = sq.mul(sq);
            acc = acc.mul(sq);
        }
        acc
    }

    fn from_bytes(bytes: &[u8]) -> Self {
        let mut le = [0u8; 16];
        le[..bytes.len()].copy_from_slice(bytes);
        Self(u128::from_le_bytes(le))
    }
}

/// `SHAKE256(len(tag) || tag || key || (len(field) || field)*)`, ready to squeeze.
fn xof(tag: &[u8], key: &[u8; 32], fields: &[&[u8]]) -> Shake256 {
    let mut sponge = Shake256::new();
    sponge.absorb(&[tag.len() as u8]);
    sponge.absorb(tag);
    sponge.absorb(key);
    for field in fields {
        sponge.absorb(&(field.len() as u32).to_le_bytes());
        sponge.absorb(field);
    }
    sponge.finalize(0x1F);
    sponge
}

fn next_fe(sponge: &mut Shake256) -> Fe {
    let mut bytes = [0u8; 16];
    sponge.squeeze(&mut bytes);
    let fe = Fe(u128::from_le_bytes(bytes));
    volatile_fill(&mut bytes, 0);
    fe
}

/// Limbs of an `n`-byte node: 16 bytes each, the last one shorter when `n` is not a multiple.
const fn limbs(profile: Profile) -> usize {
    profile.n().div_ceil(16)
}

const _: () = assert!(MAX_N <= 32, "a node is at most two limbs");

/// Position of limb 0 of `(leaf, chain, step)` in a party's shares.
fn slot(profile: Profile, leaf: usize, chain: usize, step: usize) -> usize {
    ((leaf * profile.chains() + chain) * (profile.w() - 1) + step) * limbs(profile)
}

/// The holder's MAC key: `alpha`, and the one-time `beta` of each share.
struct MacKey(SecretBytes<32>);

impl MacKey {
    fn alpha(&self) -> Fe {
        let alpha = next_fe(&mut xof(TAG_ALPHA, &self.0, &[]));
        // Zero would accept everything; it has probability 2^-128.
        Fe(alpha.0 | u128::from(alpha.0 == 0))
    }

    /// `beta` of each limb of party `party`'s share of `(leaf, chain, step)`.
    fn beta(&self, profile: Profile, party: u8, leaf: u32, chain: u32, step: u32) -> [Fe; 2] {
        let mut sponge = xof(TAG_BETA, &self.0, &[&[party], &leaf.to_le_bytes(), &chain.to_le_bytes(), &step.to_le_bytes()]);
        let mut out = [Fe::ZERO; 2];
        for b in out.iter_mut().take(limbs(profile)) {
            *b = next_fe(&mut sponge);
        }
        out
    }
}

/// The one-time masks of one party's opening of one request, a limb at a time in chain order.
fn mask_stream(mask_key: &[u8; 32], leaf: u32, binding: &[u8; 32]) -> Shake256 {
    xof(TAG_MASK, mask_key, &[&leaf.to_le_bytes(), binding])
}

/// What the holder asks the parties to open: one leaf for one message under one counter and salt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Request {
    pub leaf: u32,
    pub ctr: u32,
    /// `n` bytes.
    pub salt: Vec<u8>,
    pub msg: [u8; 32],
}

impl Request {
    /// The digits this request opens under `public`, when it is well formed and they add up.
    fn digits(&self, public: &PublicKey) -> Option<[u8; MAX_CHAINS]> {
        let profile = public.profile;
        if self.salt.len() != profile.n() || self.ctr >= profile.grind_limit() || self.leaf as usize >= profile.capacity() {
            return None;
        }
        codeword(&HostKeccak, profile, &public.seed, &public.root, self.leaf, &self.salt, self.ctr, &self.msg)
    }

    fn record(&self) -> BeltLatchRecord {
        let mut retry_salt = [0u8; 32];
        retry_salt[..self.salt.len()].copy_from_slice(&self.salt);
        BeltLatchRecord { epoch: u64::from(self.leaf), msg_digest: release_binding(&self.msg, self.ctr), retry_salt }
    }
}

/// One limb of an opening: the masked share and its tag.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MacShare {
    pub masked: Fe,
    pub tag: Fe,
}

/// A party's answer to a [`Request`]: its limbs of every chain whose digit is below the chain's
/// end, in chain order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening {
    pub party: u8,
    pub leaf: u32,
    pub shares: Vec<MacShare>,
}

/// Why a party did not open.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpenError<E> {
    Log(E),
    /// The request is malformed, its digits do not add up, or its leaf has no chains.
    BadRequest,
    /// The leaf is consumed, or bound to another request.
    LeafConsumed,
}

/// What one party holds: its shares and tags of every node, the mask key it shares with the
/// holder, and its own latch.
pub struct Party<L: LeafLog> {
    pub party: u8,
    public: PublicKey,
    active_leaves: usize,
    mask_key: SecretBytes<32>,
    /// `[leaf][chain][step][limb]`.
    shares: Vec<u128>,
    tags: Vec<u128>,
    /// Shares and tags below this position are erased.
    erased: usize,
    log: L,
}

impl<L: LeafLog> Drop for Party<L> {
    fn drop(&mut self) {
        volatile_fill(&mut self.shares, 0);
        volatile_fill(&mut self.tags, 0);
    }
}

impl<L: LeafLog> Party<L> {
    pub fn log(&self) -> &L {
        &self.log
    }

    /// Answer `request`. The party checks the request's digits itself, binds the request in its
    /// latch (a request it already bound is answered again with the same bytes; a second request
    /// for a bound or passed leaf is refused), and erases its shares of every earlier leaf.
    pub fn open(&mut self, request: &Request) -> Result<Opening, OpenError<L::Error>> {
        let profile = self.public.profile;
        let leaf = request.leaf as usize;
        let digits = request.digits(&self.public).ok_or(OpenError::BadRequest)?;
        if leaf >= self.active_leaves {
            return Err(OpenError::BadRequest);
        }
        let record = request.record();
        let state = self.log.load().map_err(OpenError::Log)?;
        if !(state.has_in_flight && state.record == record) {
            if record.epoch < state.next_epoch {
                return Err(OpenError::LeafConsumed);
            }
            bind(&mut self.log, &state, record).map_err(OpenError::Log)?.ok_or(OpenError::LeafConsumed)?;
        }
        let first = slot(profile, leaf, 0, 0);
        if self.erased < first {
            volatile_fill(&mut self.shares[self.erased..first], 0);
            volatile_fill(&mut self.tags[self.erased..first], 0);
            self.erased = first;
        }

        let mut masks = mask_stream(&self.mask_key, request.leaf, &record.msg_digest);
        let mut shares = Vec::with_capacity(profile.chains() * limbs(profile));
        for chain in 0..profile.chains() {
            let step = usize::from(digits[chain]);
            for limb in 0..limbs(profile) {
                let mask = next_fe(&mut masks);
                if step < profile.w() - 1 {
                    let at = slot(profile, leaf, chain, step) + limb;
                    shares.push(MacShare { masked: Fe(self.shares[at]).add(mask), tag: Fe(self.tags[at]) });
                }
            }
        }
        Ok(Opening { party: self.party, leaf: request.leaf, shares })
    }
}

/// Why the holder released nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PermitError<E> {
    /// Refused before the latch was written: the quorum, the leaf, the request or a share. The
    /// latch is unchanged and no mask was removed.
    Aborted,
    /// The latch could not be read or written.
    Log(E),
    /// The leaf is consumed and the assembled signature did not verify.
    Rejected,
}

/// The permit holder: the public key and tree, the chain ends, the MAC key, each party's mask key
/// and the latch whose next leaf is the only one it opens.
pub struct Holder<L: LeafLog> {
    key: KeyMaterial,
    threshold: u8,
    parties: u8,
    /// `[leaf][chain]`, `n` bytes each: what a digit at the chain's end shows. Public.
    ends: Vec<u8>,
    mac: MacKey,
    mask_keys: Vec<SecretBytes<32>>,
    salt_key: SecretBytes<32>,
    log: L,
}

impl<L: LeafLog> Holder<L> {
    pub fn key(&self) -> &KeyMaterial {
        &self.key
    }

    pub fn log(&self) -> &L {
        &self.log
    }

    /// The request for `msg` at the latch's next leaf. Nothing is written.
    pub fn begin(&self, msg: &[u8; 32]) -> Result<Request, PermitError<L::Error>> {
        let state = self.log.load().map_err(PermitError::Log)?;
        if state.next_epoch >= self.key.active_leaves as u64 {
            return Err(PermitError::Aborted);
        }
        let (profile, leaf) = (self.key.public.profile, state.next_epoch as u32);
        let salt = salt_for(profile, &self.salt_key, leaf, msg);
        let (ctr, _) = Grinder::new(&self.key.public, leaf, &salt, msg).grind().ok_or(PermitError::Aborted)?;
        Ok(Request { leaf, ctr, salt: salt[..profile.n()].to_vec(), msg: *msg })
    }

    /// Steps 1 to 5 of the module's description.
    pub fn open_permit(&mut self, request: &Request, openings: &[Opening]) -> Result<Signed, PermitError<L::Error>> {
        let profile = self.key.public.profile;
        let (n, per) = (profile.n(), limbs(profile));
        let leaf = request.leaf as usize;

        let digits = request.digits(&self.key.public).ok_or(PermitError::Aborted)?;
        let opened = (0..profile.chains()).filter(|&c| usize::from(digits[c]) < profile.w() - 1).count();
        let mut seen = [false; 256];
        let quorum = self.threshold >= 1
            && self.threshold <= self.parties
            && openings.len() >= usize::from(self.threshold)
            && openings.iter().all(|o| {
                let fresh = !core::mem::replace(&mut seen[usize::from(o.party)], true);
                fresh && o.party < self.parties && o.leaf == request.leaf && o.shares.len() == opened * per
            });
        let state = self.log.load().map_err(PermitError::Log)?;
        if !quorum || leaf >= self.key.active_leaves || u64::from(request.leaf) != state.next_epoch {
            return Err(PermitError::Aborted);
        }

        // Step 3. Every limb is tested; the loop does not stop at a failure.
        let record = request.record();
        let alpha = self.mac.alpha();
        let mut masks = vec![Fe::ZERO; openings.len() * opened * per];
        let mut failed = 0u128;
        for (o, opening) in openings.iter().enumerate() {
            let mask_key = &self.mask_keys[usize::from(opening.party)];
            let mut mask_xof = mask_stream(mask_key, request.leaf, &record.msg_digest);
            let mut blinds = xof(TAG_BLIND, &self.mac.0, &[&[opening.party], &request.leaf.to_le_bytes(), &record.msg_digest]);
            let mut at = 0;
            for chain in 0..profile.chains() {
                let step = usize::from(digits[chain]);
                let betas = if step < profile.w() - 1 {
                    self.mac.beta(profile, opening.party, request.leaf, chain as u32, step as u32)
                } else {
                    [Fe::ZERO; 2]
                };
                for limb in 0..per {
                    let mask = next_fe(&mut mask_xof);
                    if step == profile.w() - 1 {
                        continue;
                    }
                    let share = opening.shares[at];
                    let offset = betas[limb].add(alpha.mul(mask));
                    let residual = share.tag.add(alpha.mul(share.masked)).add(offset);
                    let blind = next_fe(&mut blinds);
                    failed |= Fe(blind.0 | 1).mul(residual).0;
                    masks[o * opened * per + at] = mask;
                    at += 1;
                }
            }
        }
        let ok = ct_eq_mask_u64((failed | (failed >> 64)) as u64, 0) & 1 == 1;
        if !ok {
            volatile_fill(&mut masks, Fe::ZERO);
            return Err(PermitError::Aborted);
        }

        // Step 4, read back.
        let bound = bind(&mut self.log, &state, record).map_err(PermitError::Log)?.ok_or(PermitError::Aborted)?;
        if self.log.load().map_err(PermitError::Log)? != bound {
            return Err(PermitError::Rejected);
        }

        // Step 5.
        let used = &openings[..usize::from(self.threshold)];
        let xs: Vec<Fe> = used.iter().map(|o| Fe(u128::from(o.party) + 1)).collect();
        let weights: Vec<Fe> = (0..xs.len())
            .map(|i| {
                (0..xs.len()).filter(|&j| j != i).fold(Fe::ONE, |w, j| w.mul(xs[j]).mul(xs[j].add(xs[i]).inv()))
            })
            .collect();
        let mut nodes = vec![0u8; profile.chains() * n];
        let mut at = 0;
        for chain in 0..profile.chains() {
            let node = &mut nodes[chain * n..(chain + 1) * n];
            if usize::from(digits[chain]) == profile.w() - 1 {
                let end = (leaf * profile.chains() + chain) * n;
                node.copy_from_slice(&self.ends[end..end + n]);
                continue;
            }
            for limb in 0..per {
                let mut value = Fe::ZERO;
                for (o, opening) in used.iter().enumerate() {
                    let share = opening.shares[at].masked.add(masks[o * opened * per + at]);
                    value = value.add(weights[o].mul(share));
                }
                let mut bytes = value.0.to_le_bytes();
                let take = (n - 16 * limb).min(16);
                node[16 * limb..16 * limb + take].copy_from_slice(&bytes[..take]);
                volatile_fill(&mut bytes, 0);
                at += 1;
            }
        }
        volatile_fill(&mut masks, Fe::ZERO);
        let wire = assemble_wire(&self.key, request.leaf, request.ctr, &request.salt, &nodes);
        volatile_fill(&mut nodes, 0);
        match self.key.public.verify(&request.msg, &wire) {
            Some(found) if found == request.leaf => Ok(Signed { leaf: request.leaf, wire }),
            _ => Err(PermitError::Rejected),
        }
    }
}

/// A staged quorum: the holder and the `N` parties, each over its own log.
pub struct Staged<L: LeafLog> {
    pub holder: Holder<L>,
    pub parties: Vec<Party<L>>,
}

/// Deal the key of [`keygen`](crate::jorts_keccak::keygen)`(profile, secret, active_leaves)` to a
/// holder and `parties` parties, any `threshold` of whom sign. `logs` gives the holder's log and
/// then one per party. The dealer's secrets are erased before this returns; whoever runs it must
/// erase `secret`.
pub fn stage<L: LeafLog>(
    profile: Profile,
    secret: &[u8; 32],
    threshold: u8,
    parties: u8,
    active_leaves: usize,
    logs: Vec<L>,
) -> Option<Staged<L>> {
    if threshold == 0
        || threshold > parties
        || active_leaves == 0
        || active_leaves > profile.capacity()
        || logs.len() != usize::from(parties) + 1
    {
        return None;
    }
    let (n, per, steps) = (profile.n(), limbs(profile), profile.w() - 1);
    let (seed, chains_secret, _) = derive(profile, secret);
    let id = [profile.id()];
    let poly_key = SecretBytes::new(cshake256_framed_32(TAG_POLY, &[&id, secret]));
    let mac = MacKey(SecretBytes::new(cshake256_framed_32(TAG_MAC, &[&id, secret])));
    let alpha = mac.alpha();
    let mask_key = |party: u8| SecretBytes::new(cshake256_framed_32(TAG_MASK_KEY, &[&id, secret, &[party]]));

    let size = active_leaves * profile.chains() * steps * per;
    let mut shares = vec![vec![0u128; size]; usize::from(parties)];
    let mut tags = vec![vec![0u128; size]; usize::from(parties)];
    let mut ends = vec![0u8; active_leaves * profile.chains() * n];
    let mut leaves = vec![0u8; active_leaves * n];
    let mut coeffs = vec![Fe::ZERO; usize::from(threshold)];
    let mut betas = vec![[Fe::ZERO; 2]; usize::from(parties)];
    let mut node = [0u8; MAX_N];
    for leaf in 0..active_leaves {
        let leaf_ends = &mut ends[leaf * profile.chains() * n..(leaf + 1) * profile.chains() * n];
        for chain in 0..profile.chains() {
            chain_base(profile, &seed, &chains_secret, leaf as u32, chain as u32, &mut node[..n]);
            for step in 0..steps {
                let at = slot(profile, leaf, chain, step);
                let fields: [&[u8]; 3] = [&(leaf as u32).to_le_bytes(), &(chain as u32).to_le_bytes(), &(step as u32).to_le_bytes()];
                let mut poly = xof(TAG_POLY, &poly_key, &fields);
                for (p, beta) in (0..parties).zip(&mut betas) {
                    *beta = mac.beta(profile, p, leaf as u32, chain as u32, step as u32);
                }
                for limb in 0..per {
                    coeffs[0] = Fe::from_bytes(&node[16 * limb..(16 * limb + 16).min(n)]);
                    for c in coeffs.iter_mut().skip(1) {
                        *c = next_fe(&mut poly);
                    }
                    for party in 0..parties {
                        let x = Fe(u128::from(party) + 1);
                        let share = coeffs.iter().rev().fold(Fe::ZERO, |acc, &c| acc.mul(x).add(c));
                        shares[usize::from(party)][at + limb] = share.0;
                        tags[usize::from(party)][at + limb] = alpha.mul(share).add(betas[usize::from(party)][limb]).0;
                    }
                }
                let mut next = [0u8; MAX_N];
                chain_steps(&HostKeccak, profile, &seed, leaf as u32, chain as u32, step, 1, &node[..n], &mut next[..n]);
                node = next;
                volatile_fill(&mut next, 0);
            }
            leaf_ends[chain * n..(chain + 1) * n].copy_from_slice(&node[..n]);
        }
        let digest = leaf_digest(&HostKeccak, profile, &seed, leaf as u32, leaf_ends);
        leaves[leaf * n..(leaf + 1) * n].copy_from_slice(&digest[..n]);
    }
    volatile_fill(&mut node, 0);
    volatile_fill(&mut coeffs, Fe::ZERO);
    volatile_fill(&mut betas, [Fe::ZERO; 2]);

    let key = KeyMaterial::from_leaves(profile, &seed, &leaves)?;
    let mut logs = logs.into_iter();
    let holder = Holder {
        key,
        threshold,
        parties,
        ends,
        mac,
        mask_keys: (0..parties).map(mask_key).collect(),
        salt_key: SecretBytes::new(cshake256_framed_32(TAG_HOLDER_SALT, &[&id, secret])),
        log: logs.next()?,
    };
    let mut out = Vec::with_capacity(usize::from(parties));
    for (party, (shares, tags)) in shares.into_iter().zip(tags).enumerate() {
        out.push(Party {
            party: party as u8,
            public: holder.key.public.clone(),
            active_leaves,
            mask_key: mask_key(party as u8),
            shares,
            tags,
            erased: 0,
            log: logs.next()?,
        });
    }
    Some(Staged { holder, parties: out })
}

#[cfg(test)]
mod tests;
