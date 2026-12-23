// SPDX-License-Identifier: AGPL-3.0-or-later
//! Who makes the next batch, in a network of many producers: [`samasika`] over the committee's locks.
//!
//! **A slot.** L1's clock counts the slots. In each, every producer draws in private against its stake. One slot in forty has a winner, and
//! nobody knows who it is before the block is out. A winner proposes a batch with a [`Block`]: a header that says the whole chain in 352 bytes, a
//! proof that it follows the one before and that the slot was won, and the producer's signature. A slot without a winner is a slot without a block.
//! Nobody owes one, so a producer that is away has done nothing wrong.
//!
//! **A fork.** Two winners make two blocks after one parent. The members of the committee wait a moment for the other, and vote for the one that
//! [`canonical_tip`] takes, which is the same for all that have seen both. A lock ends the fork: its keys open the orders of one batch, and only then does
//! anybody know the state that the next block starts from. So a fork among locked batches is one block deep, and the producers that lost take
//! their actions into the next batch.
//!
//! **Another history.** Whoever comes late, or was away, is told chains by others and has to choose ([`Chain::consider`]). Keys of an old committee
//! and of producers that have left can sign any history they like, and a longer one than ours. What they cannot do is fill the slots right after they left the honest chain,
//! where they had little stake. So two chains that parted long ago are compared there and nowhere else: a header holds a digest of its chain's blocks at
//! the sub-window boundaries, the headers on both sides of the fork open it ([`Chain::fork_cert`]), and the chain with more blocks in the window after
//! the fork is taken, however long the other is and whatever either was before (Lean `better_long_iff`). A stretch without blocks that both chains have
//! costs neither. A chain that loses is not checked further. One that would win has its proofs checked first. What a node itself saw locked it never
//! gives up.
//!
//! All of that is for the blocks after the last one that the stake certified ([`super::finals`]). A chain without a certified block is refused, whatever its
//! length or density, and a node that was away for long begins again at a certified block ([`Chain::anchor`]).

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use dsig_binfield::BinZkProfile;
use dsig_field::keccak::digest50_framed;
use dsig_solana_wire::samasika::{Block as SignedBlock, slot_at};
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::sem_vm::SemVmZkProof;
use panzk_zkvm::solana_squared::Digest;
use panzk_zkvm::solana_squared::blind_seq::BlindBatch;
use panzk_zkvm::solana_squared::operator::signed_by;
use panzk_zkvm::solana_squared::samasika::{
    self, ForkCert, Header, Record, SSQ, SlotProof, StakeTable, Summary, Tip, VrfPublicKey, VrfSecretKey, Win, better_chain, better_with, canonical_tip, draw, short_range,
};
use panzk_zkvm::solana_squared::step::{Root, short, wide};
use serde::{Deserialize, Serialize};

use super::finals::Weights;
use super::{KEPT, why};
use crate::config::decode_hex_exact;
use crate::l1::{EpochTable, L1VaultSnapshot, table_of};
use crate::wire::{BinReader, BinWriter};

/// Blocks that keep their proofs, for whoever comes late. L1 has settled what is before them, and a node that lacks those begins at one of these.
const PROVED: u64 = super::KEPT as u64;
/// The blocks that were won for one number, at most: there are no more rounds than that.
const MOST_WINS: usize = 256;
/// Slots by which a block may be ahead of this node's sight of L1's clock.
const AHEAD: u64 = 1;

// --- The network's producers ---

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProducerEntry {
    /// Signs its blocks, its promises and the data it serves.
    pub ed25519_pubkey_hex: String,
    /// What the stake table has of its secret.
    pub vrf_pubkey_hex: String,
    /// Its stake at genesis. Its place in the table is its place in this list.
    pub stake: u64,
    pub endpoint: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProducersConfig {
    /// The seed of the first two epochs' draws.
    pub seed_hex: String,
    pub list: Vec<ProducerEntry>,
}

fn root_of(b: &[u8; 32]) -> Root {
    std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

/// The secret by which a producer draws, from the one of its signatures.
pub fn vrf_secret(key: &SigningKey) -> VrfSecretKey {
    VrfSecretKey::new(blake3::derive_key("solana-squared-node producer draws v1", key.as_bytes()))
}

impl ProducersConfig {
    pub fn stakes(&self) -> Result<StakeTable, String> {
        let mut t = StakeTable::default();
        for (i, p) in self.list.iter().enumerate() {
            t.set(i as u32, VrfPublicKey(root_of(&decode_hex_exact("vrf_pubkey_hex", &p.vrf_pubkey_hex)?)), p.stake);
        }
        Ok(t)
    }

    pub fn keys(&self) -> Result<Vec<[u8; 32]>, String> {
        self.list.iter().map(|p| decode_hex_exact("ed25519_pubkey_hex", &p.ed25519_pubkey_hex)).collect()
    }
}

pub fn vrf_pubkey_hex(k: &VrfSecretKey) -> String {
    hex::encode(&wide(&k.public().0)[..32])
}

// --- Blocks ---

/// The block that a batch was proposed in.
#[derive(Clone, Debug)]
pub struct Block {
    /// The number of its batch.
    pub seq: u64,
    /// The root of its blind batch.
    pub batch: Digest,
    /// The digest of its public part.
    pub public: Digest,
    pub producer: [u8; 32],
    /// The chain after it. In place of the ledger's root, which nobody knows while the orders are sealed, it has [`body`]: the batch determines
    /// the ledger.
    pub header: Header,
    /// That the header follows the one before and its slot was won. `None` of a block that is long settled.
    pub proof: Option<SlotProof>,
    pub signature: [u8; 64],
}

/// What a block's header has of its batch and producer. The proof is of the header, so nobody can put a win under another batch or name.
fn body(instance: &[u8; 32], seq: u64, batch: &Digest, producer: &[u8; 32]) -> Root {
    short(&digest50_framed(b"solana-squared.block-body/v1", &[instance, &seq.to_le_bytes(), batch, producer]))
}

/// The `public` digest of a blind batch that `producer` makes in `slot`, whose public part has the digest `public`. So a locked batch has one block:
/// nobody proposes another's batch as their own.
pub fn made_by(public: &Digest, producer: &[u8; 32], slot: u64) -> Digest {
    digest50_framed(b"solana-squared.made-by/v1", &[public, producer, &slot.to_le_bytes()])
}

/// What a producer signs of a slot it won. Two of one slot are a fault that anybody can show L1.
pub fn signed_block(instance: &[u8; 32], header: &Header) -> SignedBlock {
    SignedBlock { instance: *instance, slot: header.summary.global_slot, digest: wide(&header.root())[..32].try_into().expect("32 bytes") }
}

impl Block {
    pub fn slot(&self) -> u64 {
        self.header.summary.global_slot
    }

    /// It without the proof.
    pub fn unproved(&self) -> Self {
        Block { proof: None, ..self.clone() }
    }

    /// Whether `b` is the batch of this block, and of no other.
    pub fn names(&self, b: &BlindBatch) -> bool {
        (b.lane.seq, b.root(), b.public) == (self.seq, self.batch, made_by(&self.public, &self.producer, self.slot()))
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        w.u64(self.seq);
        w.fixed(&self.batch);
        w.fixed(&self.public);
        w.fixed(&self.producer);
        w.fixed(&self.header.to_bytes());
        w.fixed(&self.signature);
        w.opt(self.proof.as_ref(), |w, p| {
            w.u64(p.ret0);
            w.u64(p.fuel_out);
            w.bytes(&p.proof.to_bytes());
        });
        w.finish()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = BinReader::new(b);
        let (seq, batch, public, producer) = (r.u64()?, r.fixed()?, r.fixed()?, r.fixed()?);
        let (header, signature) = (Header::from_bytes(&r.fixed()?)?, r.fixed()?);
        let proof = r.opt(|r| Some(SlotProof { ret0: r.u64()?, fuel_out: r.u64()?, proof: SemVmZkProof::from_bytes(r.slice(32 << 20)?)? }))?;
        r.is_empty().then_some(Block { seq, batch, public, producer, header, proof, signature })
    }
}

/// A slot that was won, with all that its block's proof is made of. It has the producer's secret, so it goes to a thread of this process and nowhere else.
#[derive(Clone)]
pub struct Making {
    pub seq: u64,
    batch: Digest,
    public: Digest,
    win: Win,
    parent: Header,
    ledger: Root,
    stakes: Root,
    header: Header,
    profile: BinZkProfile,
}

impl std::fmt::Debug for Making {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Making {{ seq: {}, slot: {} }}", self.seq, self.win.slot)
    }
}

impl Making {
    pub fn slot(&self) -> u64 {
        self.win.slot
    }

    pub fn prove(&self) -> Result<SlotProof, String> {
        let seed = panzk_zkvm::fresh_zk_seed(b"solana-squared/slot-proof/v1", [0; 32]).map_err(why)?;
        let (header, proof) = self.win.prove(&self.parent, self.ledger, self.stakes, self.profile, seed).map_err(why)?;
        if header != self.header {
            return Err("a proof of another block".into());
        }
        Ok(proof)
    }

    /// The block, signed. It is in the log before anybody sees it: a producer signs one block a slot.
    pub fn block(&self, instance: &[u8; 32], key: &SigningKey, proof: SlotProof) -> Block {
        let signature = key.sign(&signed_block(instance, &self.header).to_bytes()).to_bytes();
        let producer = key.verifying_key().to_bytes();
        Block { seq: self.seq, batch: self.batch, public: self.public, producer, header: self.header, proof: Some(proof), signature }
    }
}

// --- The chain ---

/// What [`Chain::consider`] made of another's chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// It has nothing after what this node has.
    Known,
    /// It went on from this node's tip, or was better than what this node had: now it is this node's.
    Taken,
    /// This node's is better.
    Worse,
}

pub struct Chain {
    pub producers: ProducersConfig,
    instance: [u8; 32],
    profile: BinZkProfile,
    keys: Vec<[u8; 32]>,
    genesis: Header,
    /// The number of the first block this node has: zero, but for one that was away for long ([`Chain::anchor`]).
    first: u64,
    /// By their batches' numbers, from the first.
    blocks: Vec<Block>,
    /// The blocks before this number are locked for this node: it checked the lock itself.
    seen: u64,
    /// L1's stake table at the start of an epoch, where it changed.
    tables: BTreeMap<u64, StakeTable>,
    /// The tables this node has seen on L1, each when it was the last.
    known: Vec<StakeTable>,
    /// Whose signatures count for how much, by the table of an epoch; and everybody that this node has seen on L1 with a stake.
    voters: BTreeMap<u64, Weights>,
    stakers: BTreeSet<[u8; 32]>,
    /// The blocks before this number are final, and what the last certificates name: by number, what the block's producer signed.
    done: u64,
    certified: BTreeMap<u64, [u8; 32]>,
    /// The first block that has its proof.
    proved: u64,
    /// L1's slot in which slot 0 began, and how many of L1's a slot has, once this node has looked at the vault.
    clock: Option<(u64, u64)>,
    dir: PathBuf,
}

/// The blocks for the next number that a node knows were won, by slot and producer. A proposal of a round needs as many before it: so rounds are used up by
/// slots that were won, and nobody can take the last one at once.
///
/// While less than a quorum is there every round comes to nothing, and a number has no more than its members have keys for. So after the first [`FREE`] a round begins only so many slots after the
/// last, twice as many each time ([`rest`]). In the meantime whoever is there goes on asking for votes for the last proposal, and the quorum that comes back locks that one.
///
/// They are on the disk too. When every node goes down while a number has no lock, its members know the rounds they have voted in, and nobody could show them a later one.
pub struct Wins {
    dir: PathBuf,
    of: BTreeMap<(u64, [u8; 32]), Block>,
}

/// Rounds of a number that follow each other as slots are won.
pub const FREE: usize = 8;

/// Slots from the block of the round before to that of round `round`, at least.
pub fn rest(round: usize) -> u64 {
    match round.checked_sub(FREE) {
        None => 0,
        Some(n) => 40u64.saturating_mul(1 << n.min(40)),
    }
}

/// How many times as long as a round to wait for round `round` before another is begun without a block that was won for it.
pub fn patience(round: u8) -> u64 {
    1 << usize::from(round).saturating_sub(FREE).min(16)
}

/// How many rounds the blocks of these slots, in ascending order, are of: those that come too early count for none.
fn rounds(slots: impl Iterator<Item = u64>) -> (usize, u64) {
    slots.fold((0, 0), |(n, last), slot| if n == 0 || slot >= last.saturating_add(rest(n)) { (n + 1, slot) } else { (n, last) })
}

impl Wins {
    /// Those in `dir` that are for the next number of `c`: they were checked before they were written.
    pub fn open(c: &Chain, dir: PathBuf) -> Result<Self, String> {
        let bad = |e: std::io::Error| format!("{}: {e}", dir.display());
        std::fs::create_dir_all(&dir).map_err(bad)?;
        let mut of = BTreeMap::new();
        for e in std::fs::read_dir(&dir).map_err(bad)? {
            let at = e.map_err(bad)?.path();
            match std::fs::read(&at).ok().and_then(|b| Block::from_bytes(&b)).filter(|b| c.fits(b).is_ok()) {
                Some(b) => drop(of.insert((b.slot(), b.producer), b)),
                // Of a number that is over, or half written: whoever has it sends it again.
                None => std::fs::remove_file(&at).map_err(bad)?,
            }
        }
        Ok(Wins { dir, of })
    }

    fn file(&self, at: &(u64, [u8; 32])) -> PathBuf {
        self.dir.join(format!("{}-{}", at.0, hex::encode(&at.1[..8])))
    }

    /// Take in `b`, once it is checked. The other block of its win, if this node has one: then its producer has signed two.
    pub fn add(&mut self, c: &Chain, b: &Block, l1_slot: u64) -> Result<Option<Block>, String> {
        if self.of.values().any(|b| b.seq != c.next_seq()) {
            self.clear();
        }
        let at = (b.slot(), b.producer);
        if let Some(was) = self.of.get(&at) {
            // One proof is enough for a win, so two blocks of it cost nobody more.
            c.fits(b)?;
            return Ok(Some(was).filter(|w| w.header != b.header).cloned());
        }
        c.check(b, l1_slot)?;
        if self.of.len() >= MOST_WINS {
            return Err("more blocks for one number than it has rounds".into());
        }
        std::fs::write(self.file(&at), b.to_bytes()).map_err(|e| format!("{}: {e}", self.file(&at).display()))?;
        self.of.insert(at, b.clone());
        Ok(None)
    }

    /// The rounds that they have used up: the next proposal is for this one.
    pub fn rounds(&self) -> usize {
        rounds(self.of.keys().map(|k| k.0)).0
    }

    /// The first slot whose winner may begin the next round.
    pub fn next_slot(&self) -> u64 {
        match rounds(self.of.keys().map(|k| k.0)) {
            (0, _) => 0,
            (n, last) => last.saturating_add(rest(n)),
        }
    }

    pub fn clear(&mut self) {
        for at in std::mem::take(&mut self.of).into_keys() {
            // One that stays is let go of when the node starts again.
            let _ = std::fs::remove_file(self.file(&at));
        }
    }

    /// The one that proposed `batch`.
    pub fn of_batch(&self, batch: &Digest) -> Option<&Block> {
        self.of.values().find(|b| b.batch == *batch)
    }

    /// Those beside `b`.
    pub fn beside(&self, b: &Block) -> Vec<String> {
        self.of.values().filter(|x| x.header != b.header).map(|x| hex::encode(x.to_bytes())).collect()
    }
}

/// A producer's own side.
pub struct Draws {
    secret: VrfSecretKey,
    key: VrfPublicKey,
    /// The last slot it drew in.
    drawn: Option<u64>,
}

impl Draws {
    pub fn new(key: &SigningKey) -> Self {
        let secret = vrf_secret(key);
        Draws { key: secret.public(), secret, drawn: None }
    }

    /// It made a block in `slot` before it was started.
    pub fn after(&mut self, slot: u64) {
        self.drawn = self.drawn.max(Some(slot));
    }
}

impl Chain {
    /// The chain as this node had it: its blocks are in `dir`, one a file.
    pub fn open(producers: &ProducersConfig, instance: [u8; 32], profile: BinZkProfile, dir: PathBuf) -> Result<Self, String> {
        let table = producers.stakes()?;
        let seed = root_of(&decode_hex_exact("producers.seed_hex", &producers.seed_hex)?);
        let hash = root_of(&instance);
        let genesis = Header { summary: Summary::genesis(&SSQ, seed, table.commitment(), hash), ledger: hash };
        std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let mut c = Chain {
            producers: producers.clone(), instance, profile, keys: producers.keys()?, voters: BTreeMap::new(), stakers: BTreeSet::new(), done: 0, certified: BTreeMap::new(), proved: 0, genesis, first: 0, blocks: vec![], seen: 0, tables: BTreeMap::from([(0, table.clone())]), known: vec![table], clock: None, dir,
        };
        if let Ok(b) = std::fs::read(c.stakes_file()) {
            c.tables.extend(Self::read_stakes(&b).ok_or_else(|| format!("{} does not read", c.stakes_file().display()))?);
        }
        if let Ok(b) = std::fs::read(c.voters_file()) {
            c.voters = Self::read_voters(&b).ok_or_else(|| format!("{} does not read", c.voters_file().display()))?;
        }
        if let Ok(b) = std::fs::read(c.dir.join("first")) {
            c.first = u64::from_le_bytes(b.try_into().map_err(|_| format!("{}: not a number", c.dir.join("first").display()))?);
        }
        while let Ok(b) = std::fs::read(c.file(c.next_seq())) {
            let Some((seen, b)) = b.split_first() else { break };
            // One that does not follow is of a fork that this node has left.
            let after = |b: &Block| b.seq == c.next_seq() && (c.first > 0 && c.blocks.is_empty() || c.fits(b).is_ok());
            let Some(b) = Block::from_bytes(b).filter(after) else { break };
            c.blocks.push(b);
            if *seen == 1 {
                c.seen = c.next_seq();
            }
        }
        if c.blocks.is_empty() {
            (c.first, c.seen) = (0, 0);
        }
        c.proved = c.blocks.iter().find(|b| b.proof.is_some()).map_or(c.next_seq(), |b| b.seq);
        Ok(c)
    }

    fn file(&self, seq: u64) -> PathBuf {
        self.dir.join(format!("{seq}"))
    }

    /// Write a block, with whether this node saw its lock.
    fn save(&self, b: &Block, seen: bool) -> Result<(), String> {
        let (tmp, to) = (self.dir.join("new"), self.file(b.seq));
        let write = || {
            std::fs::write(&tmp, [&[u8::from(seen)][..], &b.to_bytes()].concat())?;
            std::fs::File::open(&tmp)?.sync_all()?;
            std::fs::rename(&tmp, &to)
        };
        write().map_err(|e| format!("{}: {e}", to.display()))
    }

    pub fn set_clock(&mut self, genesis: u64, slot_len: u64) {
        self.clock = Some((genesis, slot_len));
    }

    /// The slot at L1's slot `l1`.
    pub fn slot(&self, l1: u64) -> Option<u64> {
        self.clock.and_then(|(genesis, len)| slot_at(genesis, len, l1))
    }

    /// What L1 says: its clock, and who has staked. It has the roots of the last epochs' tables, and a node that was not there while one stood cannot tell
    /// what was in it.
    /// `Some`: the root of one it lacks, which any other node may tell it ([`Self::told_stakes`]).
    pub fn observe(&mut self, l1: &L1VaultSnapshot) -> Result<Option<Root>, String> {
        self.clock = Some((l1.genesis, l1.slot_len));
        let now = table_of(&l1.stakers);
        self.stakers.extend(l1.voters.iter().map(|v| v.key));
        let mut changed = false;
        for t in &l1.tables {
            let of = l1.voters.iter().filter_map(|v| Some((v.key, v.weights.iter().find(|w| w.0 == t.epoch && w.1 > 0)?.1))).collect();
            let w = Weights { total: t.left, of };
            changed |= self.voters.get(&t.epoch) != Some(&w);
            self.voters.insert(t.epoch, w);
        }
        if changed {
            // Those that blocks and certificates may still be measured by.
            while self.voters.len() > 64 {
                self.voters.pop_first();
            }
            self.save_voters()?;
        }
        // Read a moment before or after a stake moved, it is not L1's, and the next look has it.
        if (wide(&now.root())[..32] == l1.table_root) && now.total() == l1.staked && self.known.last() != Some(&now) {
            self.known.push(now);
        }
        self.fill(&l1.tables)
    }

    /// Whose signatures count for how much by the table of `epoch`, as L1 has it: without those that were convicted since.
    pub fn weights(&self, epoch: u64) -> Option<Weights> {
        self.voters.get(&epoch).cloned()
    }

    /// Whether this node has seen a stake of `key` on L1.
    pub fn has_staked(&self, key: &[u8; 32]) -> bool {
        self.stakers.contains(key)
    }

    /// The table with the root `root`, for a node that lacks it.
    pub fn stakes_of(&self, root: &Root) -> Option<Vec<(u32, Root, u64)>> {
        let mut all = self.known.iter().chain(self.tables.values());
        all.find(|t| t.root() == *root).map(|t| t.iter().map(|(p, k, s)| (p, k.0, s)).collect())
    }

    /// Another node says what was in a table. It is the one that L1 has the root of, or none.
    pub fn told_stakes(&mut self, list: &[(u32, Root, u64)], l1: &L1VaultSnapshot) -> Result<(), String> {
        if list.len() > 1 << 16 || list.iter().any(|p| p.0 >> samasika::STAKE_DEPTH != 0) {
            return Err("not a table of stakes".into());
        }
        let mut t = StakeTable::default();
        list.iter().for_each(|(p, k, s)| t.set(*p, VrfPublicKey(*k), *s));
        if !l1.tables.iter().any(|x| (x.root, Some(x.total)) == (t.root(), list.iter().try_fold(0u64, |n, p| n.checked_add(p.2)))) {
            return Err("a table that L1 did not have".into());
        }
        self.known.insert(0, t);
        self.fill(&l1.tables).map(|_| ())
    }

    fn fill(&mut self, of: &[EpochTable]) -> Result<Option<Root>, String> {
        let (mut lacks, mut new) = (None, false);
        for t in of {
            if self.tables.get(&t.epoch).is_some_and(|k| (k.root(), k.total()) == (t.root, t.total)) {
                continue;
            }
            match self.known.iter().find(|k| (k.root(), k.total()) == (t.root, t.total)) {
                Some(k) => {
                    self.tables.insert(t.epoch, k.clone());
                    new = true;
                }
                None => lacks = lacks.or(Some(t.root)),
            }
        }
        // Those that no epoch L1 remembers began with are of no more use, but for the last, with which the next may begin.
        if self.known.len() > 8 {
            let last = self.known.pop();
            self.known.retain(|k| of.iter().any(|t| t.root == k.root()));
            self.known.extend(last);
        }
        if new {
            self.save_stakes()?;
        }
        Ok(lacks)
    }

    fn voters_file(&self) -> PathBuf {
        self.dir.join("voters")
    }

    /// Whose signatures count for how much, on the disk: L1 forgets it after a few epochs, and the last block may be older than that.
    fn save_voters(&self) -> Result<(), String> {
        let mut w = BinWriter::new();
        w.u32(self.voters.len() as u32);
        for (e, v) in &self.voters {
            w.u64(*e);
            w.u64(v.total);
            w.u32(v.of.len() as u32);
            v.of.iter().for_each(|(k, s)| {
                w.fixed(k);
                w.u64(*s);
            });
        }
        let new = self.dir.join("new-voters");
        std::fs::write(&new, w.finish()).and_then(|()| std::fs::rename(&new, self.voters_file())).map_err(|e| format!("{}: {e}", self.voters_file().display()))
    }

    fn read_voters(b: &[u8]) -> Option<BTreeMap<u64, Weights>> {
        let mut r = BinReader::new(b);
        let n = r.u32()?;
        let all = (0..n).map(|_| {
            let (e, total, n) = (r.u64()?, r.u64()?, r.u32()?);
            Some((e, Weights { total, of: (0..n).map(|_| Some((r.fixed()?, r.u64()?))).collect::<Option<_>>()? }))
        });
        all.collect::<Option<_>>().filter(|_| r.is_empty())
    }

    fn stakes_file(&self) -> PathBuf {
        self.dir.join("stakes")
    }

    /// The tables that epochs began with: the blocks on the disk are checked by them when the node starts again.
    fn save_stakes(&self) -> Result<(), String> {
        let mut w = BinWriter::new();
        w.u32(self.tables.len() as u32);
        for (e, t) in &self.tables {
            w.u64(*e);
            w.u32(t.iter().count() as u32);
            for (p, k, s) in t.iter() {
                w.u32(p);
                w.root(&k.0);
                w.u64(s);
            }
        }
        let new = self.dir.join("new-stakes");
        std::fs::write(&new, w.finish()).and_then(|()| std::fs::rename(&new, self.stakes_file())).map_err(|e| format!("{}: {e}", self.stakes_file().display()))
    }

    fn read_stakes(b: &[u8]) -> Option<BTreeMap<u64, StakeTable>> {
        let mut r = BinReader::new(b);
        let mut all = BTreeMap::new();
        for _ in 0..r.u32()? {
            let (e, mut t) = (r.u64()?, StakeTable::default());
            for _ in 0..r.u32()? {
                let (p, k, s) = (r.u32().filter(|p| p >> samasika::STAKE_DEPTH == 0)?, r.root()?, r.u64()?);
                t.set(p, VrfPublicKey(k), s);
            }
            all.insert(e, t);
        }
        r.is_empty().then_some(all)
    }

    /// What an epoch's first block takes in: L1's stakes when it began. For another block nothing is taken in, and nothing is asked for.
    fn taken_in(&self, parent: &Summary, slot: u64) -> Result<Root, String> {
        let epoch = SSQ.epoch_of(slot);
        if epoch == parent.epoch {
            return Ok([0; 4]);
        }
        self.tables.get(&epoch).map(StakeTable::commitment).ok_or_else(|| format!("this node does not know yet who had staked when epoch {epoch} began"))
    }

    /// Say what the stakes were when `epoch` began, where there is no L1 to ask: for tests.
    #[doc(hidden)]
    pub fn stakes_at(&mut self, epoch: u64, table: StakeTable) {
        self.tables.insert(epoch, table);
    }

    /// The number of the next block's batch.
    pub fn next_seq(&self) -> u64 {
        self.first + self.blocks.len() as u64
    }

    pub fn tip(&self) -> &Header {
        self.blocks.last().map_or(&self.genesis, |b| &b.header)
    }

    /// The header of the block before number `seq`, where this node has it.
    pub(super) fn header_before(&self, seq: u64) -> Result<&Header, String> {
        let of = match seq.checked_sub(1) {
            None => Some(&self.genesis).filter(|_| self.first == 0),
            Some(s) => self.block(s).map(|b| &b.header),
        };
        of.ok_or_else(|| format!("the block of batch {seq}, where this node has none before it"))
    }

    pub fn block(&self, seq: u64) -> Option<&Block> {
        self.blocks.get(seq.checked_sub(self.first)? as usize)
    }

    /// What the producer of `b` signed of it.
    pub fn signed_digest(&self, b: &Block) -> [u8; 32] {
        signed_block(&self.instance, &b.header).digest
    }

    /// A quorum of the stake certified the block of number `seq`, whose producer signed `digest`. From here on this node takes no chain without it (Lean
    /// `certified_stays`). It gives up a block that it was told of and that is not that one; one whose lock it saw is never another than the certified one, while
    /// at most a third of the stake is off the rules.
    pub fn certify(&mut self, seq: u64, digest: [u8; 32]) -> Result<(), String> {
        self.certified.insert(seq, digest);
        while self.certified.len() > KEPT {
            self.certified.pop_first();
        }
        self.done = self.done.max(seq + 1);
        if let Some(b) = self.block(seq).filter(|b| self.signed_digest(b) != digest) {
            if b.seq < self.seen {
                return Err(format!("a quorum of the stake certified another block at {seq} than the one this node saw locked"));
            }
            self.blocks.truncate((seq - self.first) as usize);
        }
        self.drop_proofs()
    }

    /// The number of blocks that are final.
    pub fn done(&self) -> u64 {
        self.done
    }

    pub fn is_certified(&self, b: &Block) -> bool {
        self.certified.get(&b.seq) == Some(&self.signed_digest(b))
    }

    /// Whether `b` is another block than the certified one of its number.
    fn against(&self, b: &Block) -> bool {
        self.certified.get(&b.seq).is_some_and(|d| *d != self.signed_digest(b))
    }

    /// The proofs of the last blocks are kept for whoever comes late, and those of the blocks that are not final, whose batches everybody still has to take one after another.
    fn drop_proofs(&mut self) -> Result<(), String> {
        while self.proved < self.done.min(self.next_seq().saturating_sub(PROVED)) {
            if let Some(i) = self.proved.checked_sub(self.first) {
                self.blocks[i as usize].proof = None;
                self.save(&self.blocks[i as usize], self.proved < self.seen)?;
            }
            self.proved += 1;
        }
        Ok(())
    }

    /// Begin again at `b`, which a quorum of the stake certified and this node has checked that: the blocks between its own last one and `b` have no proofs any more, and
    /// nobody can show them. The certificate names all of its header, so its history too.
    pub fn anchor(&mut self, b: Block) -> Result<(), String> {
        if b.seq <= self.next_seq() || b.proof.is_none() {
            return Err("not a later block with its proof".into());
        }
        if self.certified.get(&b.seq) != Some(&self.signed_digest(&b)) {
            return Err("a block that this node has no certificate of".into());
        }
        if !self.is_producer(&b.producer) || !signed_by(&b.producer, &signed_block(&self.instance, &b.header).to_bytes(), &b.signature) || b.header.ledger != body(&self.instance, b.seq, &b.batch, &b.producer) {
            return Err("no producer's signature".into());
        }
        self.save(&b, true)?;
        let at = self.dir.join("first");
        std::fs::write(&at, b.seq.to_le_bytes()).map_err(|e| format!("{}: {e}", at.display()))?;
        (self.first, self.seen, self.proved) = (b.seq, b.seq + 1, b.seq);
        self.blocks = vec![b];
        Ok(())
    }

    /// The number of the first block this node has.
    pub fn first(&self) -> u64 {
        self.first
    }

    pub fn blocks(&self) -> &[Block] {
        &self.blocks
    }

    pub fn is_producer(&self, key: &[u8; 32]) -> bool {
        self.keys.contains(key)
    }

    /// Whether `b` is a block after `parent`: all but its proof.
    fn follows(&self, parent: &Header, seq: u64, b: &Block) -> Result<(), String> {
        let s = &b.header.summary;
        if b.seq != seq || b.header.ledger != body(&self.instance, seq, &b.batch, &b.producer) {
            return Err("a block of another batch".into());
        }
        let of = samasika::Block { slot: s.global_slot, vrf_out: s.last_vrf_out, parent_hash: parent.root(), parent_stakes: self.taken_in(&parent.summary, s.global_slot)? };
        if parent.summary.step(&SSQ, &of) != Some(*s) {
            return Err("a header that does not follow from the one before".into());
        }
        if !self.is_producer(&b.producer) || !signed_by(&b.producer, &signed_block(&self.instance, &b.header).to_bytes(), &b.signature) {
            return Err("no producer's signature".into());
        }
        Ok(())
    }

    fn proved(&self, parent: &Header, b: &Block) -> Result<(), String> {
        let p = b.proof.as_ref().ok_or("a block without its proof")?;
        // What the proof leaves to its reader, `follows` has checked: the batch in the ledger's place, and the stakes an epoch takes in.
        p.verify(parent, &b.header, self.profile).map(|_| ()).map_err(|e| format!("the proof of a slot that was won: {e:?}"))
    }

    /// Whether `b` may be the next block, where L1's clock is at `l1_slot`.
    pub fn check(&self, b: &Block, l1_slot: u64) -> Result<(), String> {
        if b.slot() > self.slot(l1_slot).ok_or("this node has not seen L1's clock")? + AHEAD {
            return Err("a block of a slot to come".into());
        }
        self.fits(b)?;
        self.proved(self.tip(), b)
    }

    /// Whether `b` is a block after the last one, signed by a producer: all but the proof that its slot was won.
    pub fn fits(&self, b: &Block) -> Result<(), String> {
        self.follows(self.tip(), self.next_seq(), b)
    }

    /// The one of `blocks`, all of which may be next, that everybody takes.
    pub fn choose<'a>(&self, blocks: impl IntoIterator<Item = &'a Block>) -> Option<&'a Block> {
        let all: Vec<&Block> = blocks.into_iter().collect();
        let tips: Vec<Tip> = all.iter().map(|b| Tip::from(&b.header)).collect();
        // They are all there now, whatever this node's sight of the clock.
        let now = tips.iter().map(|t| t.summary.global_slot).max()?;
        let best = canonical_tip(&SSQ, now, &tips)?;
        all.into_iter().find(|b| b.header.root() == best.hash)
    }

    /// The committee locked the batch of `b`, and this node has checked that and `b`.
    pub fn lock(&mut self, b: Block) -> Result<(), String> {
        if b.seq < self.first {
            // It began after that one.
            return Ok(());
        }
        if let Some(was) = self.block(b.seq).filter(|_| b.seq < self.seen) {
            return if was.batch == b.batch { Ok(()) } else { Err(format!("another batch is locked at {}", b.seq)) };
        }
        let seq = b.seq;
        self.follows(self.header_before(seq)?, seq, &b)?;
        if self.against(&b) {
            return Err(format!("a lock at {seq}, where the stake certified another block"));
        }
        self.save(&b, true)?;
        // What another node told of the numbers from here on goes, unless it began with this very block.
        if self.block(seq).is_none_or(|o| o.header != b.header) {
            self.blocks.truncate((seq - self.first) as usize);
            self.blocks.push(b);
        }
        self.seen = seq + 1;
        self.drop_proofs()
    }

    /// What another node says the chain is from its first block's number on. It is taken where it is better than this node's from there, after its
    /// proofs were checked, never against a lock that this node saw, and never without a block that this node has the certificate of, however much better it is.
    pub fn consider(&mut self, other: &[Block], l1_slot: u64) -> Result<Verdict, String> {
        let now = self.slot(l1_slot).ok_or("this node has not seen L1's clock")? + AHEAD;
        let other = &other[other.iter().take_while(|b| b.seq < self.first).count()..];
        let ours = |b: &&Block| self.block(b.seq).is_some_and(|o| o.header == b.header);
        let known = other.iter().take_while(ours).count();
        let new = &other[known..];
        let Some(first) = new.first() else { return Ok(Verdict::Known) };
        if first.seq < self.done && self.block(first.seq).is_some() || new.iter().any(|b| self.against(b)) {
            return Err("a chain without a block that the stake certified".into());
        }
        // By their headers first: whoever has a worse chain is not worth the proofs.
        let mut parent = self.header_before(first.seq)?;
        for (i, b) in new.iter().enumerate() {
            self.follows(parent, first.seq + i as u64, b)?;
            parent = &b.header;
        }
        if parent.summary.global_slot > now {
            return Err("a chain from the future".into());
        }
        if first.seq < self.next_seq() {
            let (theirs, ours) = (Tip::from(parent), Tip::from(self.tip()));
            // Two that parted lately by length. Two that parted long ago by their blocks in the window after the fork, which the headers of both show.
            let better = if short_range(&SSQ, now, &theirs, &ours) {
                better_chain(&SSQ, now, &theirs, &ours)
            } else {
                better_with(&SSQ, now, &theirs, &ours, &self.fork_cert(first.seq, new)?.swap())
            };
            if !better {
                return Ok(Verdict::Worse);
            }
        }
        if first.seq < self.seen {
            return Err(format!("another chain, against the lock this node saw at {}", first.seq));
        }
        let mut parent = self.header_before(first.seq)?;
        for b in new {
            self.proved(parent, b)?;
            parent = &b.header;
        }
        self.blocks.truncate((first.seq - self.first) as usize);
        for b in new {
            self.save(b, false)?;
            self.blocks.push(b.clone());
        }
        Ok(Verdict::Taken)
    }

    /// The records the blocks add after the header `parent` (Lean `recordsFrom`): the header before each block that is in a later sub-window.
    fn records<'a>(parent: &'a Header, blocks: impl IntoIterator<Item = &'a Block>) -> Vec<Record> {
        let (mut at, mut out) = (parent, vec![]);
        for b in blocks {
            if at.summary.passes(&SSQ, b.slot()) {
                out.push(at.summary.record(at.root()));
            }
            at = &b.header;
        }
        out
    }

    /// What shows where this chain and `new` part, `new` going on from this chain's block before number `seq` (Lean `ForkCert`, this chain's records on
    /// the left): the last records both have, with the digest of the ones before them, and each chain's records after those. A node has them in the
    /// headers it kept, 48 bytes of each that begins a sub-window. One that began at a later block ([`Self::anchor`]) and has no such header before the
    /// fork cannot show a shared record: it is told it by a node that kept its headers.
    pub fn fork_cert(&self, seq: u64, new: &[Block]) -> Result<ForkCert, String> {
        let parent = self.header_before(seq)?;
        let own = self.blocks.get((seq - self.first) as usize..).unwrap_or_default();
        let (left, right) = (Self::records(parent, own), Self::records(parent, new));
        // The block before `seq` is recorded by both chains when the next block of each begins a sub-window: what they share goes first.
        let same = left.iter().zip(&right).take_while(|(x, y)| x == y).count();
        let (mut before, mut shared) = (parent.summary.boundaries, left[..same].to_vec());
        // The last block before `seq` that is in a later sub-window than its parent: that parent's record is the last one before those.
        for k in (self.first..seq).rev() {
            let (Some(b), Ok(p)) = (self.block(k), self.header_before(k)) else { break };
            if p.summary.passes(&SSQ, b.slot()) {
                (before, shared) = (p.summary.boundaries, [vec![p.summary.record(p.root())], shared].concat());
                break;
            }
        }
        if shared.is_empty() && before != [0; 4] {
            return Err("no boundary record of this node's before the fork".into());
        }
        Ok(ForkCert { before, shared, left: left[same..].to_vec(), right: right[same..].to_vec() })
    }

    /// A block after this chain's tip whose slot nobody has shown to be won: what a test makes a history of.
    #[doc(hidden)]
    pub fn unproved(&self, key: &SigningKey, slot: u64, vrf_out: Root, batch: Digest) -> Option<Block> {
        let (parent, producer) = (self.tip(), key.verifying_key().to_bytes());
        let stakes = self.taken_in(&parent.summary, slot).ok()?;
        let summary = parent.summary.step(&SSQ, &samasika::Block { slot, vrf_out, parent_hash: parent.root(), parent_stakes: stakes })?;
        let seq = self.next_seq();
        let header = Header { summary, ledger: body(&self.instance, seq, &batch, &producer) };
        let signature = key.sign(&signed_block(&self.instance, &header).to_bytes()).to_bytes();
        Some(Block { seq, batch, public: [0; 50], producer, header, proof: None, signature })
    }

    /// Put a block at the tip as one that this node was told of and has not seen locked.
    #[doc(hidden)]
    pub fn told(&mut self, b: Block) -> Result<(), String> {
        self.follows(self.tip(), self.next_seq(), &b)?;
        self.blocks.push(b);
        Ok(())
    }

    /// Begin at `b` without its proof: [`Self::anchor`] for tests.
    #[doc(hidden)]
    pub fn told_from(&mut self, b: Block) {
        (self.first, self.seen, self.proved) = (b.seq, b.seq + 1, b.seq);
        self.blocks = vec![b];
    }

    fn signed_file(&self) -> PathBuf {
        self.dir.join("signed")
    }

    /// This producer is about to sign a block of `slot`. It is on the disk by itself, whatever the log lets go of: also with an L1 that is behind after a
    /// restart, it draws in no slot up to this one again.
    pub fn signs(&self, slot: u64) -> Result<(), String> {
        let (new, to) = (self.dir.join("new-signed"), self.signed_file());
        let write = || {
            std::fs::write(&new, slot.to_le_bytes())?;
            std::fs::File::open(&new)?.sync_all()?;
            std::fs::rename(&new, &to)
        };
        write().map_err(|e| format!("{}: {e}", to.display()))
    }

    /// The last slot this producer signed a block of.
    pub fn signed(&self) -> Result<Option<u64>, String> {
        match std::fs::read(self.signed_file()) {
            Ok(b) => Ok(Some(u64::from_le_bytes(b.try_into().map_err(|_| format!("{}: not a slot", self.signed_file().display()))?))),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(format!("{}: {e}", self.signed_file().display())),
        }
    }

    /// Draw in the slots since the last draw, up to the one that L1's clock is in: the first that is won. Each is drawn once.
    pub fn draw(&self, by: &mut Draws, l1_slot: u64) -> Option<Win> {
        /// So far back a node draws that did not look for a while: an older block would come after everybody else's.
        const BACK: u64 = 32;
        let now = self.slot(l1_slot)?;
        let tip = &self.tip().summary;
        let from = by.drawn.map_or(0, |d| d + 1).max(tip.global_slot + 1).max(now.saturating_sub(BACK));
        for slot in from..=now {
            // A block of an epoch whose beginning on L1 this node has not read would have the wrong stakes in it.
            self.taken_in(tip, slot).ok()?;
            let (_, stakes) = tip.drawn_with(&SSQ, slot);
            let table = self.tables.values().find(|t| t.commitment() == stakes)?;
            by.drawn = Some(slot);
            let place = table.iter().find(|(_, k, _)| *k == by.key).map(|p| p.0);
            if let Some(win) = place.and_then(|p| draw(&SSQ, &by.secret, table, p, tip, slot)) {
                return Some(win);
            }
        }
        None
    }

    /// The block of `win` for the blind batch with root `batch`, whose public part has the digest `public`; still to be proved.
    pub fn make(&self, win: Win, batch: Digest, public: Digest, producer: &[u8; 32]) -> Result<Making, String> {
        let (seq, parent) = (self.next_seq(), *self.tip());
        let ledger = body(&self.instance, seq, &batch, producer);
        let stakes = self.taken_in(&parent.summary, win.slot)?;
        let header = win.header(&SSQ, &parent, ledger, stakes).ok_or("a slot that is not after the last block's")?;
        Ok(Making { seq, batch, public, win, parent, ledger, stakes, header, profile: self.profile })
    }
}
