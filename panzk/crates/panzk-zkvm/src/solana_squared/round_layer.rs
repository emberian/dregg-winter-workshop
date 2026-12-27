// SPDX-License-Identifier: AGPL-3.0-or-later
//! A layer on a precommit: what a member gives for the batch it votes for, sealed under a key of the vote's round that the seeds of `n - f` precommits of that round make. Lean
//! `PanZk.Zkvm.RoundKeyLayer`. The construction is `pqtr-tske`'s `roundkey`, for a committee of any `n > 3f`.
//!
//! **Why a second key.** What a member gives for a batch (its share of the sum of the batch's orders, its keys of the batch's tickets) may not ride bare on its precommit. A member on the rules
//! can precommit different batches in different rounds of one number, and the precommits for a batch that loses, taken over all rounds, can be every such member's (Lean
//! `tooth_round_free_seed_opens_a_batch_that_lost`; here the test `a_seed_that_ignores_the_round_opens_a_batch_that_lost`). Within one round they cannot: the precommits of a round by members on
//! the rules are for the one batch that a quorum prevoted in it, and `n - 2f` of them leave no other batch a lock at that number (Lean `opened_layer_fixes_the_lock`).
//!
//! **The key of a round.** Each member commits, by one Merkle root an epoch ([`RoundSeeds::root`]), to a seed for each `(number, round)` that the epoch names, and puts that seed with its path in
//! its precommit of that round. Member `d` seals what it gives under a key of its own for the round, shared at the threshold `n - f` with seat `m`'s share made from seat `m`'s seed. So the key
//! is there exactly when `n - f` seats have sent the seed of this round, and whoever holds a lock that so many seats' layers came with opens every one of them without another message. Nothing
//! of it depends on the batch: the vote rule binds a round to one batch, and the seed binds a share to its round.
//!
//! **The shares.** A share is sixteen elements of GF(2^16), the 256 bits the sealing key is drawn from, at the point `seat + 1` ([`super::slot_encrypt`]'s interpolation, whose time depends on
//! the number of the shares alone). The shares of the first `n - f` seats are their pads, the sharing polynomial goes through them, and a layer carries for each later seat what its share
//! differs from its pad by ([`RoundLayer::corrections`]). Lean `DsigReal.RoundKeySharing`: the pads of any `n - f` seats with the corrections give the secret, and those of fewer are the pads
//! of every other secret too.
//!
//! **What is paid before.** Each member hands every other one, in private, the pad that its seeds yield for that dealer in every round the epoch names ([`RoundSeeds::grant`]): 32 bytes a round.
//! A dealer cannot check a pad it was handed, so its layer has a short tag for each seat's share, and an opener drops the shares whose tags fail: a false pad costs the seat that granted it its
//! own share of that dealer's keys, and a seat that granted nothing gets a pad that nobody can make again.
//!
//! **What is forgotten.** Making a layer destroys the member's seed of that round and every pad it held for it ([`RoundBook::layer`]). Whoever takes the member's memory after the vote opens the
//! layer when `n - f` seeds of the round are out, like anybody else, and not before.
//!
//! **What reads early.** `n - f` seeds of one round. With `f` members off the rules that takes `n - 2f` precommits of the round by members on them, and then no other batch locks. `2f` members
//! that only read, and one precommit of a round that fails, read that one member's layer (Lean `tooth_two_curious_seats_read_a_round_that_failed`): this is the price of an opening that needs no
//! message after the lock.
//!
//! A round that the epoch does not name has no seed, and its precommits carry no layer: the lock is then opened by what the members give when they are shown it.

use std::collections::BTreeMap;
use std::sync::Arc;

use pqtr_core::merkle::{Path, Tree};
use pqtr_core::{Hash, body, keccak, take};
use sha3::Shake256;
use sha3::digest::{ExtendableOutput, Update, XofReader};
use zeroize::{Zeroize, Zeroizing};

use super::Digest;
use super::slot_encrypt::gf16_interpolate;

/// Elements of GF(2^16) in a share of a sealing key, and in the secret the key is drawn from.
pub const WORDS: usize = 16;
/// A seat's share of one dealer's sealing key of one round.
pub type Share = [u16; WORDS];
pub const TAG_LEN: usize = 8;
/// The most seats: each has a point of GF(2^16) other than zero, where the secret is.
pub const MOST_SEATS: usize = u16::MAX as usize - 1;
/// The most siblings a seed's path can have: its index is 32 bits.
pub const MAX_SEED_DEPTH: usize = 32;
/// The longest sealed payload a layer may carry.
pub const MAX_INNER: usize = 1 << 24;
type Seed = [u8; 32];

const PAD: &[u8] = b"solana-squared/round-layer/v1/pad";

/// SHAKE256 of parts of fixed lengths. For a secret's stream one block more is read, so that the reader's buffer is left with bytes that nobody used.
fn stream(parts: &[&[u8]], secret: bool) -> [u8; 32] {
    let mut h = Shake256::default();
    for p in parts {
        h.update(p);
    }
    let mut reader = h.finalize_xof();
    let mut out = [0; 32];
    reader.read(&mut out);
    if secret {
        let mut waste = [0u8; 136];
        reader.read(&mut waste);
        waste.zeroize();
    }
    out
}

fn words(bytes: &[u8; 32]) -> Share {
    std::array::from_fn(|i| u16::from_le_bytes([bytes[2 * i], bytes[2 * i + 1]]))
}

fn bytes_of(share: &[u16]) -> [u8; 32] {
    let mut out = [0; 32];
    for (o, w) in out.chunks_exact_mut(2).zip(share) {
        o.copy_from_slice(&w.to_le_bytes());
    }
    out
}

/// The point of a seat's share.
fn point(seat: u32) -> u16 {
    seat as u16 + 1
}

/// The rounds of an epoch that have a round key, and whose committee they are of.
pub struct RoundSetup {
    pub instance: [u8; 32],
    pub epoch: u64,
    pub n: usize,
    pub f: usize,
    pub first_seq: u64,
    pub seqs: u32,
    /// The rounds of each number that have a round key. A later round has none, and its votes carry no layer.
    pub rounds: u32,
    pub id: Hash,
    /// One seed a number, sent with the precommit of any round: what the binding to the round is there to exclude.
    #[cfg(test)]
    per_seq: bool,
}

impl RoundSetup {
    /// `None` unless `3f < n`, the seats have points, and the epoch names a round.
    pub fn new(instance: [u8; 32], epoch: u64, n: usize, f: usize, first_seq: u64, seqs: u32, rounds: u32) -> Option<Self> {
        if n > MOST_SEATS || 3 * f >= n || seqs == 0 || rounds == 0 {
            return None;
        }
        seqs.checked_mul(rounds)?;
        let numbers = [&epoch.to_le_bytes()[..], &(n as u32).to_le_bytes(), &(f as u32).to_le_bytes(), &first_seq.to_le_bytes(), &seqs.to_le_bytes(), &rounds.to_le_bytes()].concat();
        let id = keccak(&[b"solana-squared/round-layer/v1/setup", &instance, &numbers]);
        Some(RoundSetup {
            instance,
            epoch,
            n,
            f,
            first_seq,
            seqs,
            rounds,
            id,
            #[cfg(test)]
            per_seq: false,
        })
    }

    /// Seeds of a round that make a sealing key of it: as many as a lock has votes where each member has one.
    pub fn threshold(&self) -> usize {
        self.n - self.f
    }

    pub fn count(&self) -> u32 {
        self.seqs * self.rounds
    }

    /// Where `(seq, round)` is in every member's commitment to its seeds.
    pub fn index(&self, seq: u64, round: u64) -> Option<u32> {
        let s = seq.checked_sub(self.first_seq)?;
        #[cfg(test)]
        let round = if self.per_seq { 0 } else { round };
        (s < u64::from(self.seqs) && round < u64::from(self.rounds)).then(|| s as u32 * self.rounds + round as u32)
    }

    fn leaf(&self, seat: u32, index: u32, seed: &Seed) -> Hash {
        keccak(&[b"solana-squared/round-layer/v1/seed", &self.id, &seat.to_le_bytes(), &index.to_le_bytes(), seed])
    }

    /// The share of `dealer`'s sealing key that `holder`'s seed stands for, before the dealer's correction. `released`: a layer has sent the seed.
    fn pad(&self, seed: &Seed, holder: u32, dealer: u32, index: u32, released: bool) -> Share {
        let mut bytes = stream(&[PAD, &self.id, seed, &holder.to_le_bytes(), &dealer.to_le_bytes(), &index.to_le_bytes()], !released);
        let share = words(&bytes);
        bytes.zeroize();
        share
    }

    fn tag(&self, salt: &Hash, index: u32, dealer: u32, holder: u32, share: &[u16]) -> [u8; TAG_LEN] {
        let mut packed = bytes_of(share);
        let h = keccak(&[b"solana-squared/round-layer/v1/tag", salt, &self.id, &index.to_le_bytes(), &dealer.to_le_bytes(), &holder.to_le_bytes(), &packed]);
        packed.zeroize();
        std::array::from_fn(|i| h[i])
    }

    fn sealing_key(&self, index: u32, dealer: u32, secret: &[u16]) -> [u8; 32] {
        let mut packed = bytes_of(secret);
        let key = stream(&[b"solana-squared/round-layer/v1/key", &self.id, &index.to_le_bytes(), &dealer.to_le_bytes(), &packed], true);
        packed.zeroize();
        key
    }
}

/// The tags of a layer are keyed by a value that nobody but the dealer knows before the layer is sent, so a holder cannot have made ready a wrong pad that passes.
fn tag_salt(seed: &Seed) -> Hash {
    keccak(&[b"solana-squared/round-layer/v1/tag-salt", seed])
}

/// The vote that a layer is of. The instance and the epoch are the setup's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Binding {
    pub seq: u64,
    pub round: u64,
    pub seat: u32,
    /// The root of the batch voted for.
    pub batch: Digest,
}

impl Binding {
    fn aad(&self, setup: &RoundSetup) -> Vec<u8> {
        [&b"solana-squared/round-layer/v1/layer"[..], &setup.id, &self.seq.to_le_bytes(), &self.round.to_le_bytes(), &self.seat.to_le_bytes(), &self.batch].concat()
    }
}

/// A seed with the path that opens its member's commitment at its round.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SeedOpening {
    pub seed: Seed,
    pub path: Path,
}

/// What a precommit carries: the voter's seed of the round, which is its share of everybody's sealing key of the round, and the voter's own payload under its own.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoundLayer {
    pub opening: SeedOpening,
    /// For each seat after the first `n - f`: its share of the voter's sealing key less its pad. The shares of the first `n - f` seats are their pads.
    pub corrections: Vec<Share>,
    /// One a seat, over that seat's share.
    pub tags: Vec<[u8; TAG_LEN]>,
    /// The payload under the voter's sealing key (`pqtr_core::body`).
    pub inner: Vec<u8>,
}

impl RoundLayer {
    /// The layer as bytes: whatever its sender put in it, each list after its length. Two layers that differ have different bytes.
    pub fn to_bytes(&self) -> Vec<u8> {
        let (seed, corrections, tags, inner) = self.wire_len();
        let mut out = Vec::with_capacity(seed + corrections + tags + inner);
        out.extend(self.opening.seed);
        out.extend(self.opening.path.index.to_le_bytes());
        out.push(self.opening.path.siblings.len() as u8);
        self.opening.path.siblings.iter().for_each(|h| out.extend(h));
        out.extend((self.corrections.len() as u16).to_le_bytes());
        self.corrections.iter().flatten().for_each(|w| out.extend(w.to_le_bytes()));
        out.extend((self.tags.len() as u16).to_le_bytes());
        self.tags.iter().for_each(|t| out.extend(t));
        out.extend((self.inner.len() as u32).to_le_bytes());
        out.extend(&self.inner);
        out
    }

    /// The inverse of [`Self::to_bytes`] on the layers that a roster of `n` seats can send, with nothing after them. A longer list is refused before it is made.
    pub fn from_bytes(mut input: &[u8], n: usize) -> Option<Self> {
        let seed = take(&mut input)?;
        let index = u32::from_le_bytes(take(&mut input)?);
        let depth = usize::from(take::<1>(&mut input)?[0]);
        if depth > MAX_SEED_DEPTH {
            return None;
        }
        let siblings = (0..depth).map(|_| take(&mut input)).collect::<Option<Vec<Hash>>>()?;
        let count = usize::from(u16::from_le_bytes(take(&mut input)?));
        if count > n {
            return None;
        }
        let mut corrections = Vec::with_capacity(count);
        for _ in 0..count {
            corrections.push(words(&take(&mut input)?));
        }
        let count = usize::from(u16::from_le_bytes(take(&mut input)?));
        if count > n {
            return None;
        }
        let tags = (0..count).map(|_| take(&mut input)).collect::<Option<Vec<_>>>()?;
        let inner = u32::from_le_bytes(take(&mut input)?) as usize;
        if inner > MAX_INNER || input.len() != inner {
            return None;
        }
        Some(RoundLayer { opening: SeedOpening { seed, path: Path { index, siblings } }, corrections, tags, inner: input.to_vec() })
    }

    /// Whether [`Self::to_bytes`] says all of it: no list is longer than its length's field holds. [`Self::from_bytes`] reads no other layer.
    pub fn well_formed(&self) -> bool {
        self.opening.path.siblings.len() <= MAX_SEED_DEPTH && self.corrections.len() <= MOST_SEATS && self.tags.len() <= MOST_SEATS && self.inner.len() <= MAX_INNER
    }

    pub fn digest(&self) -> Hash {
        keccak(&[b"solana-squared/round-layer/v1/digest", &self.to_bytes()])
    }

    /// The length of [`Self::to_bytes`] by part: the seed with its path, the corrections, the tags, the sealed payload.
    pub fn wire_len(&self) -> (usize, usize, usize, usize) {
        (32 + 4 + 1 + 32 * self.opening.path.siblings.len(), 2 + 2 * WORDS * self.corrections.len(), 2 + TAG_LEN * self.tags.len(), 4 + self.inner.len())
    }
}

/// One member's seeds of the epoch. A seed leaves in a layer alone, and is destroyed here when it does.
pub struct RoundSeeds {
    setup: Arc<RoundSetup>,
    pub seat: u32,
    seeds: Vec<Option<Seed>>,
    /// One a round, never sent. It stands in for the seed of a holder that granted no pad, and is destroyed with the round's seed.
    spares: Vec<Option<Seed>>,
    tree: Tree,
}

impl Drop for RoundSeeds {
    fn drop(&mut self) {
        self.seeds.iter_mut().flatten().for_each(|s| s.zeroize());
        self.spares.iter_mut().flatten().for_each(|s| s.zeroize());
    }
}

impl RoundSeeds {
    /// Every seed from `master`, which the caller then destroys.
    pub fn generate(setup: Arc<RoundSetup>, seat: u32, master: &[u8; 32]) -> Self {
        let derive = |what: &[u8], index: u32| Some(stream(&[what, master, &setup.id, &seat.to_le_bytes(), &index.to_le_bytes()], true));
        let seeds: Vec<Option<Seed>> = (0..setup.count()).map(|i| derive(b"solana-squared/round-layer/v1/seed-of", i)).collect();
        let spares = (0..setup.count()).map(|i| derive(b"solana-squared/round-layer/v1/spare-of", i)).collect();
        let leaves = seeds.iter().zip(0u32..).map(|(s, index)| setup.leaf(seat, index, s.as_ref().expect("made above"))).collect();
        let tree = Tree::new(leaves).expect("an epoch names a round");
        RoundSeeds { setup, seat, seeds, spares, tree }
    }

    /// What the roster has of this member's seeds.
    pub fn root(&self) -> Hash {
        self.tree.root()
    }

    /// The pads that this member's seeds yield for `dealer`, one for each round of the epoch. For that dealer alone, in private. A round whose seed is gone has zeros.
    pub fn grant(&self, dealer: u32) -> Vec<Share> {
        self.seeds.iter().zip(0u32..).map(|(s, index)| s.as_ref().map_or([0; WORDS], |s| self.setup.pad(s, self.seat, dealer, index, false))).collect()
    }

    /// The seed of one round with its path. [`RoundBook::layer`] alone sends one.
    fn open(&self, index: u32) -> Option<SeedOpening> {
        Some(SeedOpening { seed: (*self.seeds.get(index as usize)?)?, path: self.tree.path(index)? })
    }

    /// Destroy the seed of the round at `index` and the round's stand-in seed, each where it lies.
    fn spend(&mut self, index: u32) {
        self.seeds[index as usize].zeroize();
        self.spares[index as usize].zeroize();
    }

    /// The pad that stands in for `holder`'s in this member's sharing of the round at `index`, while the round's stand-in seed is there.
    fn stand_in(&self, holder: u32, index: u32) -> Option<Share> {
        let spare = self.spares.get(index as usize)?.as_ref()?;
        Some(self.setup.pad(spare, holder, self.seat, index, false))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LayerError {
    /// The round has no round key.
    NoRoundKey,
    /// The voter's own seed does not open its commitment.
    Seed,
    Shape,
    /// Fewer than `n - f` of the seeds at hand give a share that the voter's tag is of.
    TooFew { valid: usize, need: usize },
    /// The shares make a key that the payload was not sealed under: the voter shared its key in two ways.
    Key,
    Payload,
}

/// The commitments of every member: what anybody needs to check layers and open them.
pub struct RoundKeys {
    pub setup: Arc<RoundSetup>,
    pub roots: BTreeMap<u32, Hash>,
}

/// A layer's payload, and the sealing key as the proof of what it held.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opened {
    pub payload: Vec<u8>,
    pub key: [u8; 32],
}

impl RoundKeys {
    /// Whether the opening is the seat's seed of `(seq, round)`, by its commitment.
    pub fn seed_ok(&self, seat: u32, seq: u64, round: u64, o: &SeedOpening) -> bool {
        let (Some(index), Some(root)) = (self.setup.index(seq, round), self.roots.get(&seat)) else { return false };
        o.path.index == index && o.path.verify(root, self.setup.count(), self.setup.leaf(seat, index, &o.seed))
    }

    /// The seeds of `(seq, round)` that these layers send, by seat.
    pub fn seeds<'a>(&self, seq: u64, round: u64, layers: impl IntoIterator<Item = (u32, &'a RoundLayer)>) -> BTreeMap<u32, Seed> {
        layers.into_iter().filter(|(seat, l)| self.seed_ok(*seat, seq, round, &l.opening)).map(|(seat, l)| (seat, l.opening.seed)).collect()
    }

    /// Open the layer of the vote `bind` with the seeds of its round that are at hand. Which `n - f` of them are used does not change what comes out, unless the voter shared its key in two ways.
    pub fn open(&self, bind: &Binding, layer: &RoundLayer, seeds: &BTreeMap<u32, Seed>) -> Result<Opened, LayerError> {
        let index = self.setup.index(bind.seq, bind.round).ok_or(LayerError::NoRoundKey)?;
        self.open_with_pads(bind, layer, seeds.iter().map(|(&m, seed)| (m, self.setup.pad(seed, m, bind.seat, index, true))))
    }

    /// As [`Self::open`], from pads by holder. A seat counts once, with the first pad whose share the voter's tag is of.
    fn open_with_pads(&self, bind: &Binding, layer: &RoundLayer, pads: impl IntoIterator<Item = (u32, Share)>) -> Result<Opened, LayerError> {
        let setup = &self.setup;
        let (n, t) = (setup.n, setup.threshold());
        let index = setup.index(bind.seq, bind.round).ok_or(LayerError::NoRoundKey)?;
        if layer.corrections.len() != n - t || layer.tags.len() != n {
            return Err(LayerError::Shape);
        }
        if !self.seed_ok(bind.seat, bind.seq, bind.round, &layer.opening) {
            return Err(LayerError::Seed);
        }
        let salt = tag_salt(&layer.opening.seed);
        let mut valid: BTreeMap<u32, Share> = BTreeMap::new();
        for (m, mut share) in pads {
            if m as usize >= n || valid.contains_key(&m) || valid.len() == t {
                continue;
            }
            if let Some(c) = (m as usize).checked_sub(t) {
                share.iter_mut().zip(&layer.corrections[c]).for_each(|(s, c)| *s ^= c);
            }
            if setup.tag(&salt, index, bind.seat, m, &share) == layer.tags[m as usize] {
                valid.insert(m, share);
            }
        }
        if valid.len() < t {
            return Err(LayerError::TooFew { valid: valid.len(), need: t });
        }
        let xs: Vec<u16> = valid.keys().map(|m| point(*m)).collect();
        let values: Vec<u16> = valid.values().flatten().copied().collect();
        let secret = Zeroizing::new(gf16_interpolate(&xs, &values, &[0], WORDS));
        let key = setup.sealing_key(index, bind.seat, &secret);
        let payload = open_inner(setup, bind, layer, &key)?;
        Ok(Opened { payload, key })
    }
}

/// Open a layer's payload with its sealing key. The sealing commits to the key, so a layer has one payload whoever opens it.
pub fn open_inner(setup: &RoundSetup, bind: &Binding, layer: &RoundLayer, key: &[u8; 32]) -> Result<Vec<u8>, LayerError> {
    body::open(key, &bind.aad(setup), &layer.inner).map_err(|e| match e {
        body::Error::KeyCommitment => LayerError::Key,
        body::Error::Authentication => LayerError::Payload,
    })
}

/// What the layers of the precommits of one round for `batch` open, by seat: every one of them once `n - f` of them carry their seats' seeds, and none before. A layer that fails for its own
/// reason (a seed that is not its seat's, tags that are of no shares, another payload) leaves the others as they are, while `n - f` seeds are there.
pub fn open_round_layers(keys: &RoundKeys, seq: u64, round: u64, batch: &Digest, layers: &[(u32, &RoundLayer)]) -> BTreeMap<u32, Result<Opened, LayerError>> {
    let seeds = keys.seeds(seq, round, layers.iter().copied());
    layers.iter().map(|&(seat, layer)| (seat, keys.open(&Binding { seq, round, seat, batch: *batch }, layer, &seeds))).collect()
}

/// One member's round keys: its own seeds and the pads that the others granted it. The pads of a round are all the shares of this member's sealing key of that round: [`RoundBook::layer`]
/// destroys them with the round's seeds when it has made the round's layer, and [`RoundBook::erase_seq`] those of every round of a number that is locked.
pub struct RoundBook {
    pub keys: Arc<RoundKeys>,
    pub seeds: RoundSeeds,
    /// By holder, then by the round's index.
    pads: BTreeMap<u32, Vec<Share>>,
}

impl Drop for RoundBook {
    fn drop(&mut self) {
        self.pads.values_mut().for_each(|p| p.as_flattened_mut().zeroize());
    }
}

impl RoundBook {
    pub fn new(keys: Arc<RoundKeys>, seeds: RoundSeeds) -> Self {
        let own = seeds.grant(seeds.seat);
        let pads = BTreeMap::from([(seeds.seat, own)]);
        RoundBook { keys, seeds, pads }
    }

    /// Keep the pads that `holder` granted this member. The first grant counts. A grant cannot be checked against the holder's commitment: a false one costs the holder its own share of this
    /// member's keys.
    pub fn receive(&mut self, holder: u32, grant: Vec<Share>) {
        let setup = &self.keys.setup;
        if (holder as usize) < setup.n && grant.len() == setup.count() as usize {
            self.pads.entry(holder).or_insert(grant);
        }
    }

    /// Whether `holder` has granted this member its pads.
    pub fn granted_by(&self, holder: u32) -> bool {
        self.pads.contains_key(&holder)
    }

    /// Destroy what this member holds for the round at `index`: every pad it was granted for the round, its own among them, the round's stand-in seed and its seed of the round. The pads are
    /// every seat's share of this member's sealing key of the round, and the stand-in seed yields the shares of the seats that granted none, so while they are kept whoever takes this memory
    /// reads the layer that this member sent in the round.
    fn spend(&mut self, index: u32) {
        for grant in self.pads.values_mut() {
            grant[index as usize].zeroize();
        }
        self.seeds.spend(index);
    }

    /// Destroy what this member holds for one round, as [`Self::layer`] does when it makes its layer. For a member that starts again from its log: the other rounds of the number stay.
    pub fn erase_round(&mut self, seq: u64, round: u64) {
        if let Some(index) = self.keys.setup.index(seq, round) {
            self.spend(index);
        }
    }

    /// Destroy what this member still holds for a number that is locked: every round of it, also those in which it made no layer.
    pub fn erase_seq(&mut self, seq: u64) {
        let setup = self.keys.setup.clone();
        for round in 0..u64::from(setup.rounds) {
            if let Some(index) = setup.index(seq, round) {
                self.spend(index);
            }
        }
    }

    /// The layer of this member's precommit `bind`: its seed of the round, and `payload` under a key that any `n - f` seeds of the round give. `None` when the round has no round key or its
    /// seed is gone.
    ///
    /// Making the layer spends the round ([`Self::spend`]), so a second call for the round returns `None`: the key seals once (`pqtr_core::body` wants a new key for every seal), and a member on
    /// the rules sends one precommit a round. A caller that needs the layer again keeps the layer.
    pub fn layer(&mut self, bind: &Binding, payload: &[u8]) -> Option<RoundLayer> {
        let index = self.keys.setup.index(bind.seq, bind.round)?;
        let layer = self.make(index, bind, payload);
        self.spend(index);
        layer
    }

    /// The layer of the round at `index` from this memory as it is.
    fn make(&self, index: u32, bind: &Binding, payload: &[u8]) -> Option<RoundLayer> {
        let setup = &self.keys.setup;
        let (n, t) = (setup.n, setup.threshold());
        if payload.len() + body::OVERHEAD > MAX_INNER || bind.seat != self.seeds.seat {
            return None;
        }
        let opening = self.seeds.open(index)?;
        // A holder that granted nothing gets a pad that nobody can make, now or after this vote: its share's tag is of nothing that a seed gives, and the others still carry the key.
        let mut pads: Zeroizing<Vec<u16>> = Zeroizing::new(Vec::with_capacity(n * WORDS));
        for m in 0..n as u32 {
            let mut pad = match self.pads.get(&m) {
                Some(grant) => grant[index as usize],
                None => self.seeds.stand_in(m, index)?,
            };
            pads.extend(pad);
            pad.zeroize();
        }
        // The sharing polynomial, of degree below `t`, goes through the first `t` pads. Its value at zero is the secret, and at a later seat's point it is that seat's share.
        let xs: Vec<u16> = (0..t as u32).map(point).collect();
        let targets: Vec<u16> = std::iter::once(0).chain((t as u32..n as u32).map(point)).collect();
        let values = Zeroizing::new(gf16_interpolate(&xs, &pads[..t * WORDS], &targets, WORDS));
        let share_of = |m: usize| if m < t { &pads[m * WORDS..(m + 1) * WORDS] } else { &values[(1 + m - t) * WORDS..(2 + m - t) * WORDS] };
        let salt = tag_salt(&opening.seed);
        let corrections = (t..n).map(|m| std::array::from_fn(|l| share_of(m)[l] ^ pads[m * WORDS + l])).collect();
        let tags = (0..n).map(|m| setup.tag(&salt, index, bind.seat, m as u32, share_of(m))).collect();
        let mut key = setup.sealing_key(index, bind.seat, &values[..WORDS]);
        let inner = body::seal(&key, &bind.aad(setup), payload).ok();
        key.zeroize();
        Some(RoundLayer { opening, corrections, tags, inner: inner? })
    }
}

#[cfg(test)]
#[path = "round_layer_tests.rs"]
mod tests;
