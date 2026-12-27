// SPDX-License-Identifier: AGPL-3.0-or-later
//! A producer's key that forgets the slots behind it.
//!
//! A producer's key for a span of epochs is the root of a tree with a leaf for each slot, and a block shows the leaf of its
//! slot: the slot's secret, whose hash with the epoch's seed is the producer's output, and a one-time key that signs the block.
//! Every leaf comes from one seed by Lean's `PanZk.Zkvm.Samasika.KeySchedule`, function by function. The seeds are a tree over
//! the same places: the node of height `ht` at `lo` covers the places `[lo, lo + 2^ht)`, and its seed is its parent's hashed with
//! its own height and first place ([`Label::Ggm`]). The seed at height `0` is a place's own ([`SlotSeed`]).
//!
//! **What is kept.** [`Kept`] holds the seeds of the fewest nodes that cover the places not yet erased: at most one a level, and
//! one more (Lean `frontier`). [`Kept::take`] hands out a place's seed and erases that place and every place before it, whether
//! or not their slots were won. Lean `ForwardSecure.erased_slot_closed` and `signed_slot_closed` say what that is for: whoever
//! learns everything a producer keeps cannot, from then on, open an erased place the producer did not lead, nor sign another
//! block at one it did, except by a coincidence of the hash that can be written down.
//!
//! **When.** A producer takes a place's seed when its slot comes, sees whether the slot is won, makes the block's seal if it is, and
//! drops the seed before the block leaves the process. So whoever learns a producer's memory the moment its block is out finds
//! no seed of that slot: the corruption the protocol's model allows (ePrint 2020/352 section 7, after Praos) is of a producer
//! that has published and erased. A slot that is not won is erased the same way, at the same time.
//!
//! **What is not secret.** The digests of the key's tree are public ([`KeyTree`]). A producer keeps the digests at one height,
//! and every digest of the chunk the clock is in, made while that chunk's seeds were whole: the leaves of erased places cannot
//! be made again, and the places after them still need them as siblings.
//!
//! **The file.** [`Store`] keeps a [`Kept`] in two records. An erasure returns when neither record holds what was erased, and a
//! crash at any point leaves a whole record, of before or of after. A copy of the file made earlier is a copy of the erased
//! seeds: it is never backed up, and what a disk keeps of overwritten blocks is outside what a program can promise.

use std::io;
use std::marker::PhantomData;

use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

use super::step::{Root, h};

/// Chains of a one-time key (Lean `chains`).
pub const CHAINS: usize = 128;
/// Steps of a chain (Lean `top`).
pub const TOP: u64 = 3;
/// Levels of the largest key.
pub const MAX_DEPTH: u32 = 40;

/// What a call of the hash is for (Lean `Label`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Label {
    /// The seed of the node of height `ht` whose first place is `lo`, from its parent's.
    Ggm { ht: u32, lo: u64 },
    /// The secret of a place, from the place's seed.
    Rho { place: u64 },
    /// The secret of a chain of a place's one-time key, from the place's seed.
    Sec { place: u64, chain: u64 },
    /// A step of a chain.
    Step { chain: u64, step: u64 },
    /// What the ends of a one-time key's chains are gathered from.
    Zero,
}

impl Label {
    /// The block of the label (Lean `labelBlock`).
    pub fn block(self) -> Root {
        let tag = |t: &[u8; 8]| u64::from_le_bytes(*t);
        match self {
            Label::Ggm { ht, lo } => [tag(b"SSQ/KGGM"), ht as u64, lo, 0],
            Label::Rho { place } => [tag(b"SSQ/KRHO"), place, 0, 0],
            Label::Sec { place, chain } => [tag(b"SSQ/KSEC"), place, chain, 0],
            Label::Step { chain, step } => [tag(b"SSQ/WOTS"), chain, step, 0],
            Label::Zero => [0; 4],
        }
    }
}

/// A hash of two blocks (the `h` of Lean's `Alg`).
pub trait Compress {
    fn h(a: Root, b: Root) -> Root;
}

/// The hash of the books.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Turbo;

impl Compress for Turbo {
    fn h(a: Root, b: Root) -> Root {
        h(a, b)
    }
}

/// Lean `child`.
fn child<C: Compress>(seed: &Root, ht: u32, lo: u64) -> Root {
    C::h(*seed, Label::Ggm { ht, lo }.block())
}

// --- A slot's secrets ---

/// The seed of one place: all of its slot's secrets. Wiped when dropped, and never printed.
#[derive(Zeroize, ZeroizeOnDrop)]
pub struct SlotSeed<C: Compress = Turbo> {
    place: u64,
    seed: Root,
    #[zeroize(skip)]
    hash: PhantomData<C>,
}

impl<C: Compress> SlotSeed<C> {
    pub fn place(&self) -> u64 {
        self.place
    }

    /// The slot's secret (Lean `rho`).
    pub fn rho(&self) -> Root {
        C::h(self.seed, Label::Rho { place: self.place }.block())
    }

    /// The value of chain `chain` after `steps` steps (Lean `chainAt` of `chainSecret`). Chains are numbered as a reader counts
    /// them: from [`CHAINS`] down to `1`.
    pub fn chain_at(&self, chain: u64, steps: u64) -> Root {
        let secret = C::h(self.seed, Label::Sec { place: self.place, chain }.block());
        (1..=steps).fold(secret, |v, step| C::h(v, Label::Step { chain, step }.block()))
    }

    /// The slot's one-time key (Lean `oneTimeKey`).
    pub fn one_time_key(&self) -> Root {
        (0..CHAINS as u64).fold(Label::Zero.block(), |acc, i| C::h(acc, self.chain_at(CHAINS as u64 - i, TOP)))
    }

    /// The slot's leaf in the key's tree (Lean `leaf`).
    pub fn leaf(&self) -> Root {
        C::h(self.rho(), self.one_time_key())
    }

    /// What a signature shows for the digits `digits`, the first of them the digit of chain [`CHAINS`].
    pub fn sign(&self, digits: &[u64; CHAINS]) -> Vec<Root> {
        (0..CHAINS).map(|j| self.chain_at((CHAINS - j) as u64, digits[j].min(TOP))).collect()
    }
}

/// The one-time key a reader comes to from what a signature shows for `digits` (Lean `readEnds`, gathered).
pub fn read_key<C: Compress>(shown: &[Root], digits: &[u64; CHAINS]) -> Option<Root> {
    (shown.len() == CHAINS && digits.iter().all(|d| *d <= TOP)).then(|| {
        (0..CHAINS).fold(Label::Zero.block(), |acc, j| {
            let chain = (CHAINS - j) as u64;
            C::h(acc, (digits[j] + 1..=TOP).fold(shown[j], |v, step| C::h(v, Label::Step { chain, step }.block())))
        })
    })
}

/// The digest `siblings` take `leaf` to from `place` (Lean `climb`).
pub fn climb<C: Compress>(siblings: &[Root], place: u64, leaf: Root) -> Root {
    siblings.iter().enumerate().fold(leaf, |v, (l, s)| if place >> l & 1 == 1 { C::h(*s, v) } else { C::h(v, *s) })
}

// --- What is kept ---

/// A node of the tree of seeds (Lean `Node`).
#[derive(Clone, PartialEq, Eq, Zeroize, ZeroizeOnDrop)]
struct Node {
    ht: u32,
    lo: u64,
    seed: Root,
}

/// The heights and first places of the nodes Lean's `frontier` keeps of the node of height `ht` at `lo`, once the places below
/// `n` are erased.
fn shape(mut ht: u32, mut lo: u64, n: u64) -> Vec<(u32, u64)> {
    let mut rights = Vec::new();
    let mut out = Vec::new();
    loop {
        if n <= lo {
            out.push((ht, lo));
            break;
        }
        if ht == 0 {
            break;
        }
        ht -= 1;
        if n < lo + (1 << ht) {
            rights.push((ht, lo + (1 << ht)));
        } else {
            lo += 1 << ht;
        }
    }
    out.extend(rights.into_iter().rev());
    out
}

/// What a producer keeps of a key of `2^depth` places once the places below `next` are erased (Lean `frontier`).
#[derive(Clone, PartialEq, Eq)]
pub struct Kept<C: Compress = Turbo> {
    depth: u32,
    next: u64,
    nodes: Vec<Node>,
    hash: PhantomData<C>,
}

impl<C: Compress> Kept<C> {
    /// A key of `2^depth` places from a uniform seed, with nothing erased. `None` above [`MAX_DEPTH`].
    pub fn new(depth: u32, mut seed: Root) -> Option<Self> {
        let mut nodes = Vec::with_capacity(depth as usize + 1);
        nodes.push(Node { ht: depth, lo: 0, seed });
        seed.zeroize();
        (depth <= MAX_DEPTH).then_some(Kept { depth, next: 0, nodes, hash: PhantomData })
    }

    pub fn depth(&self) -> u32 {
        self.depth
    }

    /// The first place that is not erased.
    pub fn next(&self) -> u64 {
        self.next
    }

    /// How many seeds are held: at most `depth + 1`.
    pub fn seeds(&self) -> usize {
        self.nodes.len()
    }

    /// The seed of the node of height `ht` at `lo`, when no place under it is erased.
    fn seed_at(&self, ht: u32, lo: u64) -> Option<Zeroizing<Root>> {
        let x = self.nodes.iter().find(|x| x.ht >= ht && x.lo <= lo && lo - x.lo < 1 << x.ht)?;
        let (mut at, mut from) = (x.ht, x.lo);
        let mut seed = Zeroizing::new(x.seed);
        while at > ht {
            at -= 1;
            if lo >= from + (1 << at) {
                from += 1 << at;
            }
            *seed = child::<C>(&seed, at, from);
        }
        (from == lo).then_some(seed)
    }

    /// The seed of `place`, when it is not erased (Lean `frontier_covers`).
    pub fn seed_of(&self, place: u64) -> Option<SlotSeed<C>> {
        let seed = self.seed_at(0, place)?;
        Some(SlotSeed { place, seed: *seed, hash: PhantomData })
    }

    /// Erase every place below `n` (Lean `advance`). The seeds held before are wiped where they were.
    pub fn advance(&mut self, n: u64) {
        let n = n.min(1 << self.depth);
        if n <= self.next {
            return;
        }
        let mut nodes = Vec::with_capacity(self.depth as usize + 1);
        for x in &self.nodes {
            for (ht, lo) in shape(x.ht, x.lo, n) {
                let seed = self.seed_at(ht, lo).expect("a node under one that is kept");
                nodes.push(Node { ht, lo, seed: *seed });
            }
        }
        // The old nodes are wiped as they are dropped.
        self.nodes = nodes;
        self.next = n;
    }

    /// The seed of `place`, erased with every place before it from what is kept. `None` for a place already erased.
    pub fn take(&mut self, place: u64) -> Option<SlotSeed<C>> {
        let seed = self.seed_of(place)?;
        self.advance(place + 1);
        Some(seed)
    }

    /// `depth (4) | next (8) | seeds (4) | (ht (4) | lo (8) | seed (32))*`, little-endian.
    pub fn to_bytes(&self) -> Zeroizing<Vec<u8>> {
        let mut out = Zeroizing::new(Vec::with_capacity(16 + 44 * (self.depth as usize + 1)));
        out.extend(self.depth.to_le_bytes());
        out.extend(self.next.to_le_bytes());
        out.extend((self.nodes.len() as u32).to_le_bytes());
        for x in &self.nodes {
            out.extend(x.ht.to_le_bytes());
            out.extend(x.lo.to_le_bytes());
            out.extend(x.seed.iter().flat_map(|w| w.to_le_bytes()));
        }
        out
    }

    /// Strict: `None` unless the nodes are exactly the ones kept at `next`, so no record holds a seed over an erased place.
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let word = |at: usize| Some(u64::from_le_bytes(b.get(at..at + 8)?.try_into().ok()?));
        let half = |at: usize| Some(u32::from_le_bytes(b.get(at..at + 4)?.try_into().ok()?));
        let (depth, next, count) = (half(0)?, word(4)?, half(12)? as usize);
        if depth > MAX_DEPTH || next > 1 << depth || b.len() != 16 + 44 * count {
            return None;
        }
        let mut nodes = Vec::with_capacity(depth as usize + 1);
        for i in 0..count {
            let at = 16 + 44 * i;
            nodes.push(Node { ht: half(at)?, lo: word(at + 4)?, seed: [word(at + 12)?, word(at + 20)?, word(at + 28)?, word(at + 36)?] });
        }
        nodes.iter().map(|x| (x.ht, x.lo)).eq(shape(depth, 0, next)).then_some(Kept { depth, next, nodes, hash: PhantomData })
    }
}

// --- The key's tree ---

/// The digest of the leaves under the node of height `ht` at `lo` whose seed is `seed` (Lean `sub`).
fn sub<C: Compress>(ht: u32, seed: &Root, lo: u64) -> Root {
    if ht == 0 {
        return SlotSeed::<C> { place: lo, seed: *seed, hash: PhantomData }.leaf();
    }
    let (left, right) = (Zeroizing::new(child::<C>(seed, ht - 1, lo)), Zeroizing::new(child::<C>(seed, ht - 1, lo + (1 << (ht - 1)))));
    C::h(sub::<C>(ht - 1, &left, lo), sub::<C>(ht - 1, &right, lo + (1 << (ht - 1))))
}

/// Every digest of the tree over `leaves`, level by level from them to the root alone.
fn levels<C: Compress>(leaves: Vec<Root>) -> Vec<Vec<Root>> {
    let mut all = vec![leaves];
    while all.last().expect("a level").len() > 1 {
        let up = all.last().expect("a level").chunks(2).map(|p| C::h(p[0], p[1])).collect();
        all.push(up);
    }
    all
}

/// The public half of a key: the digests of its tree that a producer keeps. Nothing in it is secret.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeyTree<C: Compress = Turbo> {
    depth: u32,
    chunk: u32,
    /// From the digests of the nodes at height `chunk` up to the root.
    upper: Vec<Vec<Root>>,
    /// The chunk held, and its digests from the leaves up to its own.
    held: Option<(u64, Vec<Vec<Root>>)>,
    hash: PhantomData<C>,
}

impl<C: Compress> KeyTree<C> {
    /// The digest of chunk `index` of a key in chunks of `2^chunk` places, while none of its places is erased: one entry of what
    /// [`Self::from_chunks`] takes. Chunks are independent, so a key's are made on as many cores as there are.
    pub fn chunk_digest(kept: &Kept<C>, chunk: u32, index: u64) -> Option<Root> {
        (chunk <= kept.depth && index < 1 << (kept.depth - chunk)).then_some(())?;
        Some(sub::<C>(chunk, &*kept.seed_at(chunk, index << chunk)?, index << chunk))
    }

    /// The tree of a key of `2^depth` places from the digests of all its chunks.
    pub fn from_chunks(depth: u32, chunk: u32, digests: Vec<Root>) -> Option<Self> {
        (chunk <= depth && depth <= MAX_DEPTH && digests.len() == 1 << (depth - chunk)).then(|| KeyTree { depth, chunk, upper: levels::<C>(digests), held: None, hash: PhantomData })
    }

    /// The tree of a key nothing of which is erased, chunk after chunk.
    pub fn build(kept: &Kept<C>, chunk: u32) -> Option<Self> {
        let digests = (0..1u64 << kept.depth.checked_sub(chunk)?).map(|i| Self::chunk_digest(kept, chunk, i)).collect::<Option<_>>()?;
        Self::from_chunks(kept.depth, chunk, digests)
    }

    /// What the stake table commits of the key, under the tag of its span of epochs (Lean `keyRoot`).
    pub fn root(&self) -> Root {
        self.upper.last().expect("a level")[0]
    }

    pub fn depth(&self) -> u32 {
        self.depth
    }

    /// A chunk is `2^chunk` places.
    pub fn chunk(&self) -> u32 {
        self.chunk
    }

    /// Which chunk is held.
    pub fn held(&self) -> Option<u64> {
        self.held.as_ref().map(|c| c.0)
    }

    /// Hold the chunk `place` is in, made from seeds that are still whole. `false` when one of its places is erased and it is not
    /// the chunk held: call this before [`Kept::take`] of the first place taken in a chunk.
    pub fn hold(&mut self, kept: &Kept<C>, place: u64) -> bool {
        let index = place >> self.chunk;
        if kept.depth != self.depth || place >> self.depth != 0 {
            return false;
        }
        if self.held() == Some(index) {
            return true;
        }
        let Some(leaves) = (index << self.chunk..(index + 1) << self.chunk).map(|p| kept.seed_of(p).map(|s| s.leaf())).collect::<Option<Vec<Root>>>() else {
            return false;
        };
        self.put(index, leaves)
    }

    /// Hold chunk `index` from its leaves, as [`Self::held_leaves`] gave them. `false` when they are not that chunk's.
    pub fn put(&mut self, index: u64, leaves: Vec<Root>) -> bool {
        if leaves.len() != 1 << self.chunk || index >= 1 << (self.depth - self.chunk) {
            return false;
        }
        let all = levels::<C>(leaves);
        let ours = all.last().expect("a level")[0] == self.upper[0][index as usize];
        if ours {
            self.held = Some((index, all));
        }
        ours
    }

    /// The leaves of the chunk held: what a producer writes down before erasing in it.
    pub fn held_leaves(&self) -> Option<(u64, &[Root])> {
        self.held.as_ref().map(|(i, l)| (*i, &l[0][..]))
    }

    /// The digests of the chunks: what [`Self::from_chunks`] takes.
    pub fn chunks(&self) -> &[Root] {
        &self.upper[0]
    }

    /// The siblings of `place`, lowest first (Lean `siblings`), when its chunk is held.
    pub fn siblings(&self, place: u64) -> Option<Vec<Root>> {
        let (index, below) = self.held.as_ref()?;
        (place >> self.chunk == *index).then_some(())?;
        let within = place & ((1 << self.chunk) - 1);
        let low = (0..self.chunk as usize).map(|l| below[l][(within >> l ^ 1) as usize]);
        let high = (0..(self.depth - self.chunk) as usize).map(|l| self.upper[l][(index >> l ^ 1) as usize]);
        Some(low.chain(high).collect())
    }
}

// --- The file ---

/// Two records a [`Store`] writes whole, and a way to make what was written last.
pub trait Disk {
    /// The bytes of record `0` or `1`: [`RECORD`] of them, or none when it was never written.
    fn read(&mut self, record: usize) -> io::Result<Vec<u8>>;
    fn write(&mut self, record: usize, bytes: &[u8]) -> io::Result<()>;
    /// Returns when everything written is on the disk.
    fn sync(&mut self) -> io::Result<()>;
}

/// Bytes of a record: `"SSQKEY01" | generation (8) | length (4) | a Kept | zeros | digest (32)`.
pub const RECORD: usize = 2048;
const MAGIC: &[u8; 8] = b"SSQKEY01";

fn record_digest(body: &[u8]) -> [u8; 32] {
    let words = |c: &[u8]| -> Root { std::array::from_fn(|i| u64::from_le_bytes(c[8 * i..8 * i + 8].try_into().expect("8 bytes"))) };
    let d = body.chunks(32).fold([u64::from_le_bytes(*MAGIC), 0, 0, 0], |acc, c| h(acc, words(c)));
    std::array::from_fn(|i| d[i / 8].to_le_bytes()[i % 8])
}

fn encode(generation: u64, kept: &Kept) -> Zeroizing<Vec<u8>> {
    let state = kept.to_bytes();
    let mut out = Zeroizing::new(Vec::with_capacity(RECORD));
    out.extend(MAGIC);
    out.extend(generation.to_le_bytes());
    out.extend((state.len() as u32).to_le_bytes());
    out.extend(state.iter());
    out.resize(RECORD - 32, 0);
    let digest = record_digest(&out);
    out.extend(digest);
    out
}

fn decode(raw: &[u8]) -> Option<(u64, Kept)> {
    let raw = Zeroizing::new(raw.to_vec());
    let (body, digest) = (raw.len() == RECORD).then(|| raw.split_at(RECORD - 32))?;
    if body[..8] != MAGIC[..] || record_digest(body)[..] != *digest {
        return None;
    }
    let generation = u64::from_le_bytes(body[8..16].try_into().ok()?);
    let len = u32::from_le_bytes(body[16..20].try_into().ok()?) as usize;
    let (state, pad) = body[20..].split_at_checked(len)?;
    (generation > 0 && pad.iter().all(|b| *b == 0)).then_some(())?;
    Some((generation, Kept::from_bytes(state)?))
}

fn refused(why: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, why)
}

/// A producer's [`Kept`] on a disk. Both records hold the same state between calls. A change writes the first, makes it durable,
/// then the second; whichever record is whole and newest is the state, and [`Self::open`] writes it over the other. So after a
/// crash the state is the one before the call or the one after it, and once a call has returned neither record holds a seed it
/// erased. After any failure the store refuses every further use, since what reached the disk is unknown: open it again.
pub struct Store<D: Disk> {
    disk: D,
    kept: Kept,
    generation: u64,
    failed: bool,
}

impl<D: Disk> Store<D> {
    /// Put a new key on a disk that holds none.
    pub fn create(mut disk: D, kept: Kept) -> io::Result<Self> {
        if !disk.read(0)?.is_empty() || !disk.read(1)?.is_empty() {
            return Err(io::Error::new(io::ErrorKind::AlreadyExists, "a key is already there"));
        }
        let mut store = Store { disk, kept: kept.clone(), generation: 0, failed: false };
        store.commit(kept)?;
        Ok(store)
    }

    /// The key a disk holds. A disk with no whole record is an error and never a new key.
    pub fn open(mut disk: D) -> io::Result<Self> {
        let records = [decode(&disk.read(0)?), decode(&disk.read(1)?)];
        let newest = records.iter().flatten().map(|r| r.0).max().ok_or_else(|| refused("no whole record of the key"))?;
        let at = records.iter().position(|r| r.as_ref().is_some_and(|r| r.0 == newest)).expect("the newest");
        let other = &records[1 - at];
        let same = other.as_ref().is_some_and(|r| r.0 == newest);
        let (generation, kept) = records[at].clone().expect("the newest");
        if !same {
            // The other record is torn, or holds seeds this one has erased.
            disk.write(1 - at, &encode(generation, &kept))?;
            disk.sync()?;
        }
        Ok(Store { disk, kept, generation, failed: false })
    }

    fn commit(&mut self, after: Kept) -> io::Result<()> {
        let record = encode(self.generation + 1, &after);
        let written = (|| {
            self.disk.write(0, &record)?;
            self.disk.sync()?;
            self.disk.write(1, &record)?;
            self.disk.sync()
        })();
        self.failed = written.is_err();
        written?;
        self.generation += 1;
        self.kept = after;
        Ok(())
    }

    fn usable(&self) -> io::Result<()> {
        if self.failed { Err(io::Error::other("the key's store failed: open it again")) } else { Ok(()) }
    }

    /// What is kept: for the public digests ([`KeyTree::hold`]) and for looking ahead ([`Kept::seed_of`]).
    pub fn kept(&self) -> &Kept {
        &self.kept
    }

    pub fn disk(&self) -> &D {
        &self.disk
    }

    /// Erase every place below `n`, on the disk before in memory.
    pub fn advance(&mut self, n: u64) -> io::Result<()> {
        self.usable()?;
        if n <= self.kept.next() {
            return Ok(());
        }
        let mut after = self.kept.clone();
        after.advance(n);
        self.commit(after)
    }

    /// The seed of `place`, handed out once neither record can remake it or the seed of any place before it. `None` for a place
    /// already erased. A crash after this returns loses the slot and cannot lead it twice.
    pub fn take(&mut self, place: u64) -> io::Result<Option<SlotSeed>> {
        self.usable()?;
        let Some(seed) = self.kept.seed_of(place) else { return Ok(None) };
        self.advance(place + 1)?;
        Ok(Some(seed))
    }
}

#[cfg(test)]
#[path = "samasika_keys_tests.rs"]
mod tests;
