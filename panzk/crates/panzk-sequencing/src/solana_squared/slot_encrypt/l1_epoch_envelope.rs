// SPDX-License-Identifier: AGPL-3.0-or-later
//! Kind-3 inbox payloads. Only a release is indexed by the finalized record.
//!
//! This is a threshold construction over the slot ring, with FO re-encryption
//! and a ChaCha20-Poly1305 body. The dealer and the finalized L1 reader are
//! trusted inputs. Keep the hints and partials inside an authenticated, private
//! opening service. Only the checked outcome may be published. In particular,
//! finality alone does not prove a submitted ring ciphertext well formed.
//! The ring implementation is not hardened against local timing observation.

extern crate alloc;
use alloc::{
    collections::{BTreeMap, VecDeque},
    vec,
    vec::Vec,
};
use chacha20poly1305::{ChaCha20Poly1305, KeyInit, Nonce, aead::AeadInPlace};
use sha3::{Digest, Keccak256, digest::XofReader};
use zeroize::{Zeroize, Zeroizing};

use super::{
    D, Hash, Poly, RANK, Ring, Vector, read,
    wire::{compress, decompress, pack, unpack},
    xof,
    zq::Field,
};
use L1EnvelopeError::MalformedCiphertextVoid as Void;

#[path = "forced_action.rs"]
pub mod forced_action;

const BITS: usize = 25;
const DU: usize = 11;
const DV: usize = 5;
const U: usize = RANK * D * DU / 8;
const V: usize = D * DV / 8;
const MAX_PAYLOAD: usize = 2560;
const MAX_WEIGHT: usize = 2048;
const _: () = assert!(L1EpochEnvelope::OVERHEAD <= 2048);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum L1EnvelopeError {
    InvalidKey,
    PayloadTooLarge,
    Unfinalized,
    Erased,
    InvalidShare,
    InsufficientWeight,
    HintsExhausted,
    MalformedCiphertextVoid,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct L1EpochPublicKey {
    pub epoch: u64,
    pub threshold_weight: u64,
    pub seat_weights: Vec<u64>,
    pub matrix_seed: Hash,
    pub pk_poly: Vector,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct L1EpochEnvelope {
    pub epoch: u64,
    pub key_hash: Hash,
    pub u_ct: [u8; U],
    pub v_ct: [u8; V],
    pub ciphertext: Vec<u8>,
    pub tag: Hash,
}

impl L1EpochEnvelope {
    pub const OVERHEAD: usize = 8 + 32 + U + V + 32;
    pub const MAX_PLAINTEXT: usize = MAX_PAYLOAD - Self::OVERHEAD;

    /// Fixed-width fields and a single variable-length body before the tag.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(Self::OVERHEAD + self.ciphertext.len());
        out.extend(self.epoch.to_le_bytes());
        out.extend(self.key_hash);
        out.extend_from_slice(&self.u_ct);
        out.extend_from_slice(&self.v_ct);
        out.extend_from_slice(&self.ciphertext);
        out.extend(self.tag);
        out
    }

    pub fn from_bytes(raw: &[u8]) -> Result<Self, L1EnvelopeError> {
        if !(Self::OVERHEAD..=MAX_PAYLOAD).contains(&raw.len()) {
            return Err(Void);
        }
        let end = raw.len() - 32;
        Ok(Self {
            epoch: u64::from_le_bytes(raw[..8].try_into().unwrap()),
            key_hash: raw[8..40].try_into().unwrap(),
            u_ct: raw[40..40 + U].try_into().unwrap(),
            v_ct: raw[40 + U..40 + U + V].try_into().unwrap(),
            ciphertext: raw[40 + U + V..end].to_vec(),
            tag: raw[end..].try_into().unwrap(),
        })
    }

    /// Exactly the payload_hash committed by the inbox record.
    pub fn envelope_hash(&self) -> Hash {
        Keccak256::new()
            .chain_update(b"SSQPLD01")
            .chain_update(self.to_bytes())
            .finalize()
            .into()
    }
}

// Assign a distinct nonzero field point to each unit of voting weight.
// Factoring out the common unit does not change which coalitions qualify.
struct Layout {
    ranges: Vec<core::ops::Range<usize>>,
    threshold: usize,
    total: usize,
}

impl Layout {
    fn new(weights: &[u64], threshold: u64) -> Result<Self, L1EnvelopeError> {
        use L1EnvelopeError::InvalidKey;
        if threshold == 0
            || weights.is_empty()
            || weights.len() > MAX_WEIGHT
            || weights.contains(&0)
        {
            return Err(InvalidKey);
        }
        let unit = weights.iter().fold(0, |mut x, &y| {
            let mut y = y;
            while y != 0 {
                (x, y) = (y, x % y);
            }
            x
        });
        let sum: u128 = weights.iter().map(|&w| u128::from(w)).sum();
        if u128::from(threshold) > sum {
            return Err(InvalidKey);
        }
        if sum / u128::from(unit) <= MAX_WEIGHT as u128 {
            return Ok(Self::from_counts(
                weights.iter().map(|w| (w / unit) as usize),
                threshold.div_ceil(unit) as usize,
            ));
        }
        // Try small exact representations of the same weighted voting game.
        // Largest remainders only propose counts. The subset check decides.
        for budget in [
            weights.len(),
            8,
            16,
            32,
            64,
            128,
            256,
            512,
            1024,
            MAX_WEIGHT,
        ] {
            if budget < weights.len() {
                continue;
            }
            let scaled = |w: u64| u128::from(w) * budget as u128;
            let mut counts: Vec<_> = weights
                .iter()
                .map(|&w| (scaled(w) / sum) as usize)
                .collect();
            let left = budget - counts.iter().sum::<usize>();
            let mut order: Vec<_> = (0..weights.len()).collect();
            order.sort_unstable_by_key(|&i| (core::cmp::Reverse(scaled(weights[i]) % sum), i));
            for &i in &order[..left] {
                counts[i] += 1;
            }
            // Keep a point for every seat, including small stakeholders.
            for n in &mut counts {
                *n = (*n).max(1);
            }
            let total = counts.iter().sum::<usize>();
            if total > MAX_WEIGHT {
                continue;
            }
            if let Some(t) = Self::exact_threshold(weights, &counts, total, threshold.into()) {
                return Ok(Self::from_counts(counts.into_iter(), t));
            }
        }
        Err(InvalidKey)
    }

    fn from_counts(counts: impl Iterator<Item = usize>, threshold: usize) -> Self {
        let mut total = 0;
        let ranges = counts
            .map(|n| {
                let start = total;
                total += n;
                start..total
            })
            .collect();
        Self {
            ranges,
            threshold,
            total,
        }
    }

    // For each attainable point count, compute the least and greatest
    // original stake. The heaviest losing count must be strictly smaller
    // than the lightest winning count. Otherwise this rounding is unusable.
    fn exact_threshold(
        weights: &[u64],
        counts: &[usize],
        total: usize,
        threshold: u128,
    ) -> Option<usize> {
        let mut bounds = vec![(u128::MAX, 0u128); total + 1];
        bounds[0] = (0, 0);
        let mut used = 0;
        for (&stake, &n) in weights.iter().zip(counts) {
            let stake = u128::from(stake);
            for i in (0..=used).rev() {
                let (lo, hi) = bounds[i];
                if lo != u128::MAX {
                    let (min, max) = &mut bounds[i + n];
                    *min = (*min).min(lo + stake);
                    *max = (*max).max(hi + stake);
                }
            }
            used += n;
        }
        let first = bounds.iter().position(|&(_, max)| max >= threshold)?;
        bounds[first..]
            .iter()
            .all(|&(min, _)| min >= threshold)
            .then_some(first)
    }
}

fn matrix(ring: &Ring, field: &Field, seed: &Hash) -> Vector {
    let mut rng = xof(&[b"SSQEMAT1", seed]);
    ring.matrix(
        (0..RANK * RANK)
            .map(|_| core::array::from_fn(|_| field.sample(&mut rng) as i32))
            .collect(),
    )
}

fn short(rng: &mut impl XofReader) -> Poly {
    core::array::from_fn(|_| {
        let [b] = read(rng);
        i32::from(b & 1) - i32::from((b >> 1) & 1)
    })
}

// Independent Shamir polynomials per coefficient, with the same roster
// coordinates for secret and smudging shares. Point zero is never handed out.
fn share_poly(
    field: &Field,
    layout: &Layout,
    rng: &mut impl XofReader,
    secret: &Poly,
) -> Zeroizing<Vector> {
    let mut values = Zeroizing::new(vec![[0; D]; layout.total]);
    let mut coefficients = Zeroizing::new(vec![[0; D]; layout.threshold - 1]);
    for p in coefficients.iter_mut() {
        for c in p {
            *c = field.sample(rng) as i32;
        }
    }
    for (index, p) in values.iter_mut().enumerate() {
        let x = index as u32 + 1;
        for row in coefficients.iter().chain(core::iter::once(secret)) {
            for (c, &a) in p.iter_mut().zip(row) {
                *c = field.add(field.mul(*c as u32, x), field.signed(i64::from(a))) as i32;
            }
        }
    }
    values
}

struct Hint {
    joint: Hash,
    mask: Zeroizing<Vector>,
}

/// Private preprocessing for one seat. The first offset prevents a
/// replenishment from ever reusing an earlier block of masks.
pub struct L1EpochHints {
    seat: usize,
    key_hash: Hash,
    first: u64,
    masks: Vec<Hint>,
}

pub struct L1EpochSeatShare {
    seat: usize,
    epoch: u64,
    key_hash: Hash,
    secret: Zeroizing<Vector>,
    next_hint: u64,
    unused: VecDeque<Hint>,
    finalized: BTreeMap<(Hash, u64), (Hash, Hint)>,
}

impl L1EpochSeatShare {
    /// Check the public epoch binding before assigning an opening hint.
    pub fn matches_epoch(&self, envelope: &L1EpochEnvelope) -> bool {
        self.epoch == envelope.epoch && self.key_hash == envelope.key_hash
    }

    /// Each reader advances in the same finalized kind-3 record order.
    /// Skips in the vault sequence consume no masks. Re-reading the same
    /// record is idempotent. Persist this cursor or replay from epoch start.
    /// Only invoke after authenticating finality, vault and epoch key.
    pub fn record_finalized(
        &mut self,
        vault: &Hash,
        seq: u64,
        payload_hash: &Hash,
    ) -> Result<(), L1EnvelopeError> {
        if self.secret.is_empty() {
            return Err(L1EnvelopeError::Erased);
        }
        let binding = binding(vault, seq, payload_hash);
        if let Some((prior, _)) = self.finalized.get(&(*vault, seq)) {
            return if *prior == binding {
                Ok(())
            } else {
                Err(L1EnvelopeError::Unfinalized)
            };
        }
        let mask = self
            .unused
            .pop_front()
            .ok_or(L1EnvelopeError::HintsExhausted)?;
        self.finalized.insert((*vault, seq), (binding, mask));
        Ok(())
    }

    pub fn remaining_hints(&self) -> usize {
        self.unused.len()
    }

    /// Offset at which to append a new packet before the current one runs out.
    pub fn next_hint_offset(&self) -> u64 {
        self.next_hint
    }

    pub fn replenish(&mut self, hints: L1EpochHints) -> Result<(), L1EnvelopeError> {
        if self.secret.is_empty() {
            return Err(L1EnvelopeError::Erased);
        }
        if hints.key_hash != self.key_hash
            || hints.seat != self.seat
            || hints.first != self.next_hint
        {
            return Err(L1EnvelopeError::InvalidShare);
        }
        self.next_hint = self
            .next_hint
            .checked_add(hints.masks.len() as u64)
            .ok_or(L1EnvelopeError::InvalidShare)?;
        self.unused.extend(hints.masks);
        Ok(())
    }

    /// The reader calls this after the last record of this epoch settles.
    pub fn erase_for_settled_epoch(&mut self) {
        self.secret.zeroize();
        self.finalized.clear();
        self.unused.clear();
    }
}

// Zeroizing also covers drops of individual hints and temporary shares.
impl Drop for L1EpochSeatShare {
    fn drop(&mut self) {
        self.erase_for_settled_epoch();
    }
}

fn binding(vault: &Hash, seq: u64, hash: &Hash) -> Hash {
    read(&mut xof(&[b"SSQEBND1", vault, &seq.to_le_bytes(), hash]))
}

impl L1EpochPublicKey {
    /// SSQEKEY1 || epoch || threshold || count || weights || seed || b.
    /// Integers are little endian u64, canonical coefficients are u32.
    pub fn key_hash(&self) -> Hash {
        let mut h = Keccak256::new()
            .chain_update(b"SSQEKEY1")
            .chain_update(self.epoch.to_le_bytes())
            .chain_update(self.threshold_weight.to_le_bytes())
            .chain_update((self.seat_weights.len() as u64).to_le_bytes());
        for w in &self.seat_weights {
            h.update(w.to_le_bytes());
        }
        h.update(self.matrix_seed);
        for c in self.pk_poly.iter().flatten() {
            h.update(c.to_le_bytes());
        }
        h.finalize().into()
    }

    fn validate(&self, ring: &Ring) -> Result<Layout, L1EnvelopeError> {
        if self.pk_poly.len() != RANK
            || self
                .pk_poly
                .iter()
                .flatten()
                .any(|x| !(0..ring.q).contains(x))
        {
            return Err(L1EnvelopeError::InvalidKey);
        }
        Layout::new(&self.seat_weights, self.threshold_weight)
    }

    /// Trusted dealer. Use fresh private entropy each epoch, distribute the
    /// individual shares privately and erase the caller's seed afterwards.
    pub fn deal(
        epoch: u64,
        threshold_weight: u64,
        seat_weights: &[u64],
        seed: &Hash,
    ) -> Result<(Self, Vec<L1EpochSeatShare>), L1EnvelopeError> {
        let layout = Layout::new(seat_weights, threshold_weight)?;
        let ring = Ring::new(BITS);
        let field = Field::new(ring.q as u32, BITS);
        let mut rng = xof(&[b"SSQEGEN1", seed, &epoch.to_le_bytes()]);
        let matrix_seed = read(&mut rng);
        let mut s = Zeroizing::new(vec![[0; D]; RANK]);
        // Bound the worst possible contribution of compression at decryption.
        loop {
            for p in s.iter_mut() {
                *p = short(&mut rng);
            }
            if s.iter().flatten().filter(|&&x| x != 0).count() <= 800 {
                break;
            }
        }
        let mut pk_poly = ring.apply(&matrix(&ring, &field, &matrix_seed), &s, true);
        for p in &mut pk_poly {
            for (c, e) in p.iter_mut().zip(short(&mut rng)) {
                *c = (*c + e).rem_euclid(ring.q);
            }
        }
        let pk = Self {
            epoch,
            threshold_weight,
            seat_weights: seat_weights.to_vec(),
            matrix_seed,
            pk_poly,
        };
        let key_hash = pk.key_hash();
        let mut seats: Vec<_> = layout
            .ranges
            .iter()
            .enumerate()
            .map(|(seat, range)| L1EpochSeatShare {
                seat,
                epoch,
                key_hash,
                secret: Zeroizing::new(vec![[0; D]; range.len() * RANK]),
                next_hint: 0,
                unused: VecDeque::new(),
                finalized: BTreeMap::new(),
            })
            .collect();
        for (j, p) in s.iter().enumerate() {
            let values = share_poly(&field, &layout, &mut rng, p);
            for (seat, range) in seats.iter_mut().zip(&layout.ranges) {
                for (point, &value) in seat
                    .secret
                    .chunks_exact_mut(RANK)
                    .zip(&values[range.clone()])
                {
                    point[j] = value;
                }
            }
        }
        // Bound preprocessing work for large committees. A packet for
        // small rosters covers 256 records. It is independent of inbox_seq.
        let count = (262144 / (layout.total * layout.threshold)).clamp(1, 256);
        for (s, masks) in seats.iter_mut().zip(pk.preprocess_hints(0, count, seed)?) {
            s.replenish(masks)?;
        }
        Ok((pk, seats))
    }

    /// Offline correlation for the next records, before their contents or
    /// positions are known. A fresh secret seed and the public roster suffice.
    /// Sharing the noise prevents interpolation amplifying independent errors.
    pub fn preprocess_hints(
        &self,
        first: u64,
        count: usize,
        seed: &Hash,
    ) -> Result<Vec<L1EpochHints>, L1EnvelopeError> {
        if !(1..=256).contains(&count) || first.checked_add(count as u64).is_none() {
            return Err(L1EnvelopeError::InvalidShare);
        }
        let ring = Ring::new(BITS);
        let layout = self.validate(&ring)?;
        let field = Field::new(ring.q as u32, BITS);
        let key_hash = self.key_hash();
        let mut packets: Vec<_> = (0..layout.ranges.len())
            .map(|seat| L1EpochHints {
                seat,
                key_hash,
                first,
                masks: Vec::with_capacity(count),
            })
            .collect();
        for index in first..first + count as u64 {
            let mut rng = xof(&[b"SSQEHNT1", seed, &key_hash, &index.to_le_bytes()]);
            let joint = read(&mut rng);
            let noise = Zeroizing::new(core::array::from_fn(|_| {
                (u32::from_le_bytes(read(&mut rng)) >> 12) as i32 - (1 << 19)
            }));
            let masks = share_poly(&field, &layout, &mut rng, &noise);
            for (packet, range) in packets.iter_mut().zip(&layout.ranges) {
                packet.masks.push(Hint {
                    joint,
                    mask: Zeroizing::new(masks[range.clone()].to_vec()),
                });
            }
        }
        Ok(packets)
    }
}

// One full negacyclic dot product. Even with two dense operands,
// RANK * D * (q-1)^2 fits in i64 at the 25-bit modulus.
fn dot(a: &[Poly], b: &[Poly], q: i32) -> Zeroizing<Poly> {
    let mut sum = Zeroizing::new([0i64; D]);
    for (p, r) in a.iter().zip(b) {
        for (i, &x) in p.iter().enumerate() {
            for (j, &y) in r.iter().enumerate() {
                let product = i64::from(x) * i64::from(y);
                sum[(i + j) % D] += if i + j < D { product } else { -product };
            }
        }
    }
    Zeroizing::new(core::array::from_fn(|i| {
        sum[i].rem_euclid(i64::from(q)) as i32
    }))
}

fn encapsulate(
    ring: &Ring,
    field: &Field,
    pk: &L1EpochPublicKey,
    vault: &Hash,
    key_hash: &Hash,
    m: &Hash,
) -> ([u8; U], [u8; V]) {
    let mut rng = xof(&[b"SSQEFO01", vault, key_hash, m]);
    let r = Zeroizing::new((0..RANK).map(|_| short(&mut rng)).collect::<Vector>());
    let mut u = Zeroizing::new(ring.apply(&matrix(ring, field, &pk.matrix_seed), &r, false));
    for p in u.iter_mut() {
        for (c, e) in p.iter_mut().zip(short(&mut rng)) {
            *c = compress(i64::from(*c + e), ring.q, DU);
        }
    }
    let v = dot(&pk.pk_poly, &r, ring.q);
    let v = pack(
        short(&mut rng).into_iter().enumerate().map(|(i, e)| {
            let bit = i32::from((m[i / 8] >> (i % 8)) & 1);
            compress(i64::from(v[i] + e + bit * (ring.q / 2)), ring.q, DV)
        }),
        DV,
    );
    (
        pack(u.iter().flatten().copied(), DU).try_into().unwrap(),
        v.try_into().unwrap(),
    )
}

// A separate KDF output commits to the encapsulated key alongside the
// detached Poly1305 tag. The one-time AEAD key covers the entire KEM header.
fn body_key(vault: &Hash, env: &L1EpochEnvelope, m: &Hash) -> (ChaCha20Poly1305, Hash, [u8; 16]) {
    let aad: Hash = read(&mut xof(&[
        b"SSQEAD01",
        vault,
        &env.epoch.to_le_bytes(),
        &env.key_hash,
        &env.u_ct,
        &env.v_ct,
    ]));
    let mut rng = xof(&[b"SSQEKDF1", m, &aad]);
    let key = Zeroizing::new(read::<32>(&mut rng));
    (ChaCha20Poly1305::new((&*key).into()), aad, read(&mut rng))
}

/// Use 32 fresh random bytes per submission. The vault reader pins
/// pk.key_hash() to epoch_enc_key_hash before calling this function.
pub fn seal_l1_epoch_envelope(
    pk: &L1EpochPublicKey,
    vault: &Hash,
    plaintext: &[u8],
    seed: &Hash,
) -> Result<L1EpochEnvelope, L1EnvelopeError> {
    if plaintext.len() > L1EpochEnvelope::MAX_PLAINTEXT {
        return Err(L1EnvelopeError::PayloadTooLarge);
    }
    let ring = Ring::new(BITS);
    pk.validate(&ring)?;
    let field = Field::new(ring.q as u32, BITS);
    let key_hash = pk.key_hash();
    let m = Zeroizing::new(read(&mut xof(&[
        b"SSQEMSG1",
        seed,
        vault,
        &key_hash,
        plaintext,
    ])));
    let (u_ct, v_ct) = encapsulate(&ring, &field, pk, vault, &key_hash, &m);
    let mut env = L1EpochEnvelope {
        epoch: pk.epoch,
        key_hash,
        u_ct,
        v_ct,
        ciphertext: plaintext.to_vec(),
        tag: [0; 32],
    };
    let (cipher, aad, commitment) = body_key(vault, &env, &m);
    let tag = cipher
        .encrypt_in_place_detached(&Nonce::default(), &aad, &mut env.ciphertext)
        .map_err(|_| L1EnvelopeError::PayloadTooLarge)?;
    env.tag[..16].copy_from_slice(&tag);
    env.tag[16..].copy_from_slice(&commitment);
    Ok(env)
}

/// Opaque to the caller. In particular this has no public wire decoder
/// admitting an unauthenticated ring element as a seat's contribution.
pub struct L1InboxDecryptionShare {
    seat: usize,
    binding: Hash,
    joint: Hash,
    values: Zeroizing<Vector>,
}

pub fn partial_decrypt_l1_inbox_entry(
    sk_share: &L1EpochSeatShare,
    vault: &Hash,
    finalized_inbox_seq: u64,
    env: &L1EpochEnvelope,
) -> Result<L1InboxDecryptionShare, L1EnvelopeError> {
    if sk_share.secret.is_empty() {
        return Err(L1EnvelopeError::Erased);
    }
    if !sk_share.matches_epoch(env) || env.ciphertext.len() > L1EpochEnvelope::MAX_PLAINTEXT {
        return Err(Void);
    }
    let binding = binding(vault, finalized_inbox_seq, &env.envelope_hash());
    let (_, hint) = sk_share
        .finalized
        .get(&(*vault, finalized_inbox_seq))
        .filter(|(prior, _)| *prior == binding)
        .ok_or(L1EnvelopeError::Unfinalized)?;
    let q = Ring::new(BITS).q;
    let mut packed = unpack(&env.u_ct, DU);
    let u: Vector = (0..RANK)
        .map(|_| core::array::from_fn(|_| decompress(packed.next().unwrap(), q, DU)))
        .collect();
    let mut values = Zeroizing::new(vec![[0; D]; hint.mask.len()]);
    for ((point, mask), out) in sk_share
        .secret
        .chunks_exact(RANK)
        .zip(hint.mask.iter())
        .zip(values.iter_mut())
    {
        let d = dot(&u, point, q);
        for i in 0..D {
            out[i] = (d[i] + mask[i]) % q;
        }
    }
    Ok(L1InboxDecryptionShare {
        seat: sk_share.seat,
        binding,
        joint: hint.joint,
        values,
    })
}

/// Only malformed payloads void. Insufficient, repeated, mixed or misplaced
/// partials are errors of the opening service and must never settle a void.
pub fn combine_l1_inbox_opening(
    pk: &L1EpochPublicKey,
    vault: &Hash,
    finalized_inbox_seq: u64,
    env: &L1EpochEnvelope,
    shares: &[L1InboxDecryptionShare],
) -> Result<Vec<u8>, L1EnvelopeError> {
    use L1EnvelopeError::InvalidShare;
    let ring = Ring::new(BITS);
    let layout = pk.validate(&ring)?;
    if env.epoch != pk.epoch
        || env.key_hash != pk.key_hash()
        || env.ciphertext.len() > L1EpochEnvelope::MAX_PLAINTEXT
    {
        return Err(Void);
    }
    let binding = binding(vault, finalized_inbox_seq, &env.envelope_hash());
    let mut seen = vec![false; layout.ranges.len()];
    let mut points = Vec::with_capacity(layout.total);
    for share in shares {
        let range = layout.ranges.get(share.seat).ok_or(InvalidShare)?;
        if share.binding != binding
            || share.joint != shares[0].joint
            || share.values.len() != range.len()
            || core::mem::replace(&mut seen[share.seat], true)
        {
            return Err(InvalidShare);
        }
        points.extend(
            range
                .clone()
                .zip(share.values.iter())
                .map(|(i, v)| (i as u32 + 1, v)),
        );
    }
    if points.len() < layout.threshold {
        return Err(L1EnvelopeError::InsufficientWeight);
    }
    let field = Field::new(ring.q as u32, BITS);
    points.truncate(layout.threshold);
    let mut product = Zeroizing::new([0u32; D]);
    for &(x, value) in &points {
        let (mut numerator, mut denominator) = (1, 1);
        for &(y, _) in &points {
            if x != y {
                numerator = field.mul(numerator, y);
                denominator = field.mul(denominator, field.sub(y, x));
            }
        }
        let lambda = field.mul(numerator, field.inv(denominator));
        for (sum, &v) in product.iter_mut().zip(value) {
            *sum = field.add(*sum, field.mul(lambda, v as u32));
        }
    }
    // The aggregate noise includes ||s||_1 <= 800 times u rounding,
    // v rounding, two short products, e2 and one shared hint. Even their
    // worst-case sum is below q/4 (see the parameter test).
    let mut m = Zeroizing::new([0u8; 32]);
    for (i, v) in unpack(&env.v_ct, DV).enumerate() {
        let diff = i64::from(decompress(v, ring.q, DV)) - i64::from(product[i]);
        m[i / 8] |= (compress(diff, ring.q, 1) as u8) << (i % 8);
    }
    let (u, v) = encapsulate(&ring, &field, pk, vault, &env.key_hash, &m);
    let (cipher, aad, commitment) = body_key(vault, env, &m);
    let mut plaintext = Zeroizing::new(env.ciphertext.clone());
    let auth = cipher.decrypt_in_place_detached(
        &Nonce::default(),
        &aad,
        &mut plaintext,
        (&env.tag[..16]).into(),
    );
    let diff = u
        .iter()
        .zip(&env.u_ct)
        .chain(v.iter().zip(&env.v_ct))
        .chain(commitment.iter().zip(&env.tag[16..]))
        .fold(0u8, |d, (&a, &b)| d | (a ^ b));
    if diff != 0 || auth.is_err() {
        return Err(Void);
    }
    Ok(core::mem::take(&mut *plaintext))
}

#[cfg(test)]
mod tests {
    use super::*;
    const VAULT: Hash = [0xab; 32];

    fn deal() -> (L1EpochPublicKey, Vec<L1EpochSeatShare>) {
        L1EpochPublicKey::deal(8, 5, &[3, 2, 2, 1], &[0x55; 32]).unwrap()
    }

    fn finalize(
        pk: &L1EpochPublicKey,
        seats: &mut [L1EpochSeatShare],
        seq: u64,
        env: &L1EpochEnvelope,
    ) -> Vec<L1InboxDecryptionShare> {
        let digest = env.envelope_hash();
        assert_eq!(pk.key_hash(), env.key_hash);
        seats
            .iter_mut()
            .map(|seat| {
                seat.record_finalized(&VAULT, seq, &digest).unwrap();
                partial_decrypt_l1_inbox_entry(seat, &VAULT, seq, env).unwrap()
            })
            .collect()
    }

    #[test]
    fn concurrent_submissions_open_at_permuted_positions_and_weighted_quorums() {
        let (pk, mut seats) = deal();
        let pending: Vec<_> = (0..4u8)
            .map(|i| {
                seal_l1_epoch_envelope(&pk, &VAULT, &[i; 32], &[i; 32])
                    .unwrap()
                    .to_bytes()
            })
            .collect();
        for (offset, i) in [2, 0, 3, 1].into_iter().enumerate() {
            let seq = (1u64 << 40) + offset as u64;
            let env = L1EpochEnvelope::from_bytes(&pending[i]).unwrap();
            assert_eq!(env.to_bytes(), pending[i]);
            let mut shares = finalize(&pk, &mut seats, seq, &env);
            let combine = |sh: &[_]| combine_l1_inbox_opening(&pk, &VAULT, seq, &env, sh);
            assert_eq!(combine(&shares[..2]).unwrap(), [i as u8; 32]);
            assert_eq!(combine(&shares[1..]).unwrap(), [i as u8; 32]);
            assert_eq!(
                combine(&shares[1..3]),
                Err(L1EnvelopeError::InsufficientWeight)
            );
            assert_eq!(combine(&[]), Err(L1EnvelopeError::InsufficientWeight));
            shares.reverse();
            assert_eq!(combine(&shares).unwrap(), [i as u8; 32]);
            shares.push(partial_decrypt_l1_inbox_entry(&seats[0], &VAULT, seq, &env).unwrap());
            assert_eq!(combine(&shares), Err(L1EnvelopeError::InvalidShare));
        }
    }

    #[test]
    fn only_exact_finalized_records_authorize_release_and_erasure_is_terminal() {
        let (pk, mut seats) = deal();
        let env = seal_l1_epoch_envelope(&pk, &VAULT, b"", &[8; 32]).unwrap();
        let partial =
            |s: &L1EpochSeatShare, a, seq, e| partial_decrypt_l1_inbox_entry(s, a, seq, e).err();
        assert_eq!(
            partial(&seats[0], &VAULT, 9, &env),
            Some(L1EnvelopeError::Unfinalized)
        );
        let shares = finalize(&pk, &mut seats, 9, &env);
        let mut other = env.clone();
        other.tag[31] ^= 1;
        for (a, seq, e) in [(&VAULT, 8, &env), (&[7; 32], 9, &env), (&VAULT, 9, &other)] {
            assert_eq!(
                partial(&seats[0], a, seq, e),
                Some(L1EnvelopeError::Unfinalized)
            );
            assert_eq!(
                combine_l1_inbox_opening(&pk, a, seq, e, &shares),
                Err(L1EnvelopeError::InvalidShare)
            );
        }
        let second = finalize(&pk, &mut seats, 10, &env);
        assert_eq!(
            combine_l1_inbox_opening(&pk, &VAULT, 10, &env, &second),
            Ok(vec![])
        );
        for seat in &mut seats {
            seat.erase_for_settled_epoch();
            assert!(seat.secret.is_empty() && seat.finalized.is_empty());
            assert_eq!(
                partial(seat, &VAULT, 10, &env),
                Some(L1EnvelopeError::Erased)
            );
        }
        let (next, mut next_seats) = L1EpochPublicKey::deal(9, 2, &[1, 1], &[12; 32]).unwrap();
        let later = seal_l1_epoch_envelope(&next, &VAULT, b"later", &[9; 32]).unwrap();
        let shares = finalize(&next, &mut next_seats, 11, &later);
        assert_eq!(
            combine_l1_inbox_opening(&next, &VAULT, 11, &later, &shares).unwrap(),
            b"later"
        );
    }

    #[test]
    fn malformed_payloads_void_including_authenticated_noncanonical_kem() {
        let (pk, mut seats) = deal();
        let original = seal_l1_epoch_envelope(&pk, &VAULT, b"order", &[9; 32]).unwrap();
        for i in 0..6 {
            let mut env = original.clone();
            match i {
                0 => env.u_ct[1] ^= 1,
                1 => env.v_ct[2] ^= 1,
                2 => env.ciphertext[0] ^= 1,
                3 => env.tag[0] ^= 1,
                4 => env.tag[31] ^= 1,
                _ => {
                    // Re-authenticate a one-step perturbation of v. The body
                    // opens with the same m, only FO re-encryption rejects it.
                    env.v_ct[0] ^= 1;
                    let m = read(&mut xof(&[
                        b"SSQEMSG1",
                        &[9; 32],
                        &VAULT,
                        &env.key_hash,
                        b"order",
                    ]));
                    let (cipher, aad, commitment) = body_key(&VAULT, &env, &m);
                    env.ciphertext = b"order".to_vec();
                    let tag = cipher
                        .encrypt_in_place_detached(&Nonce::default(), &aad, &mut env.ciphertext)
                        .unwrap();
                    env.tag[..16].copy_from_slice(&tag);
                    env.tag[16..].copy_from_slice(&commitment);
                }
            }
            let shares = finalize(&pk, &mut seats, i, &env);
            for subset in [&shares[..2], &shares[1..]] {
                assert_eq!(
                    combine_l1_inbox_opening(&pk, &VAULT, i, &env, subset),
                    Err(Void)
                );
            }
        }
        let foreign = seal_l1_epoch_envelope(&pk, &[0; 32], b"order", &[9; 32]).unwrap();
        let shares = finalize(&pk, &mut seats, 6, &foreign);
        assert_eq!(
            combine_l1_inbox_opening(&pk, &VAULT, 6, &foreign, &shares),
            Err(Void)
        );
        let mut wrong = original;
        wrong.epoch += 1;
        assert_eq!(
            combine_l1_inbox_opening(&pk, &VAULT, 7, &wrong, &[]),
            Err(Void)
        );
        wrong.epoch -= 1;
        wrong.key_hash[3] ^= 1;
        assert_eq!(
            combine_l1_inbox_opening(&pk, &VAULT, 7, &wrong, &[]),
            Err(Void)
        );
    }

    #[test]
    fn wire_bounds_key_commitment_and_rounding_margin() {
        let (pk, mut seats) = deal();
        let q = Ring::new(BITS).q as usize;
        let bound =
            800 * (q.div_ceil(2 << DU) + 1) + q.div_ceil(2 << DV) + 2 * RANK * D + 2 + (1 << 19);
        assert!(bound < q / 4);
        assert_eq!(L1EpochEnvelope::OVERHEAD, 1992);
        let msg = vec![0x77; L1EpochEnvelope::MAX_PLAINTEXT];
        let env = seal_l1_epoch_envelope(&pk, &VAULT, &msg, &[12; 32]).unwrap();
        let wire = env.to_bytes();
        assert_eq!(wire.len(), 2560);
        let digest: Hash = Keccak256::digest([&b"SSQPLD01"[..], &wire].concat()).into();
        assert_eq!(env.envelope_hash(), digest);
        let shares = finalize(&pk, &mut seats, u64::MAX, &env);
        assert_eq!(
            combine_l1_inbox_opening(&pk, &VAULT, u64::MAX, &env, &shares).unwrap(),
            msg
        );
        for len in [0, 1, 1991, 2561] {
            assert_eq!(L1EpochEnvelope::from_bytes(&vec![0; len]), Err(Void));
        }
        assert_eq!(
            seal_l1_epoch_envelope(&pk, &VAULT, &[0; 569], &[0; 32]),
            Err(L1EnvelopeError::PayloadTooLarge)
        );
        let mut changed = pk.clone();
        changed.seat_weights.swap(0, 1);
        assert_ne!(changed.key_hash(), pk.key_hash());
        changed.pk_poly[0][0] = q as i32;
        assert_eq!(
            seal_l1_epoch_envelope(&changed, &VAULT, &[], &[0; 32]),
            Err(L1EnvelopeError::InvalidKey)
        );
        for (t, w) in [(0, [1, 1]), (3, [1, 1]), (1, [0, 1])] {
            assert!(matches!(
                L1EpochPublicKey::deal(0, t, &w, &[0; 32]),
                Err(L1EnvelopeError::InvalidKey)
            ));
        }
        let layout = Layout::new(&[1000, 2000, 3000], 3001).unwrap();
        assert_eq!((layout.total, layout.threshold), (6, 4));
    }

    #[test]
    fn coprime_stakes_preserve_the_exact_threshold() {
        let weights = [
            310_000_001,
            210_000_003,
            190_000_007,
            160_000_009,
            130_000_011,
        ];
        let threshold = weights.iter().sum::<u64>() * 2 / 3 + 1;
        let (pk, mut seats) = L1EpochPublicKey::deal(1, threshold, &weights, &[18; 32]).unwrap();
        let env = seal_l1_epoch_envelope(&pk, &VAULT, b"stake", &[3; 32]).unwrap();
        for subset in 0..32 {
            let mut stake = 0;
            let shares: Vec<_> = finalize(&pk, &mut seats, subset, &env)
                .into_iter()
                .filter(|s| {
                    if subset & (1 << s.seat) == 0 {
                        return false;
                    }
                    stake += weights[s.seat];
                    true
                })
                .collect();
            let got = combine_l1_inbox_opening(&pk, &VAULT, subset, &env, &shares);
            if stake >= threshold {
                assert_eq!(got.unwrap(), b"stake");
            } else {
                assert_eq!(got, Err(L1EnvelopeError::InsufficientWeight));
            }
        }
        assert_eq!(Layout::exact_threshold(&[2, 3], &[1, 1], 2, 3), None);
    }

    #[test]
    fn private_hints_replenish_without_reusing_a_record() {
        let (pk, mut seats) = deal();
        let env = seal_l1_epoch_envelope(&pk, &VAULT, b"retry", &[3; 32]).unwrap();
        let hash = env.envelope_hash();
        for seq in 0..256 {
            for s in &mut seats {
                s.record_finalized(&VAULT, seq, &hash).unwrap();
            }
        }
        let first = seats[0].next_hint_offset();
        seats[0].record_finalized(&VAULT, 255, &hash).unwrap();
        assert_eq!(seats[0].remaining_hints(), 0);
        assert_eq!(
            seats[0].record_finalized(&VAULT, 255, &[0; 32]),
            Err(L1EnvelopeError::Unfinalized)
        );
        assert_eq!(
            seats[0].record_finalized(&VAULT, 300, &hash),
            Err(L1EnvelopeError::HintsExhausted)
        );
        let mut fresh = pk.preprocess_hints(first, 3, &[92; 32]).unwrap();
        let last = fresh.pop().unwrap();
        assert_eq!(seats[0].replenish(last), Err(L1EnvelopeError::InvalidShare));
        for (s, packet) in seats.iter_mut().zip(fresh) {
            s.replenish(packet).unwrap();
        }
        let shares = finalize(&pk, &mut seats[..3], 300, &env);
        assert_eq!(
            combine_l1_inbox_opening(&pk, &VAULT, 300, &env, &shares).unwrap(),
            b"retry"
        );
        let replay = pk.preprocess_hints(first, 3, &[92; 32]).unwrap().remove(0);
        assert_eq!(
            seats[0].replenish(replay),
            Err(L1EnvelopeError::InvalidShare)
        );
    }
}
