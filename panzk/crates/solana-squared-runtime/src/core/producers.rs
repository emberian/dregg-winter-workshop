// SPDX-License-Identifier: AGPL-3.0-or-later
//! Who makes the next batch, in a network of many producers: [`samasika`] and the stake's locks on it.
//!
//! **Two gears.** On a network with `two_gear`, a scheduled proposal waits beside the
//! chain for a lock. It never competes on density, nor can it be the parent of
//! unconfirmed growth. Only the private lottery can grow an unlocked suffix.
//! Either kind uses the same absolute slot as its first ballot round.
//!
//! **A lottery slot.** L1's clock counts the slots. In each, every producer draws in private against its stake. One slot in forty has a winner, and
//! nobody knows who it is before the block is out. A winner proposes a batch with a [`Block`]: a header that says the whole chain in 352 bytes, a
//! proof that it follows the one before and that the slot was won, and the producer's signature. A slot without a winner is a slot without a block.
//! Nobody owes one, so a producer that is away has done nothing wrong.
//!
//! **The chain does not wait.** A producer builds in every slot it wins, on the tip it holds. While more than two thirds of the stake are there a lock follows each block at once.
//! With less the chain goes on under Samasika alone and nothing is final, until a lock of the quorum that is back takes in all that grew (Lean `Samasika.CertifiedGrowth`).
//! What a batch does depends on the state before it, and nobody knows that while the batches before are sealed. So only a block right after a locked one has orders or actions. All
//! others are empty, and [`empty`] says what that is: whoever has the chain sees it, and needs nothing but the blocks.
//!
//! **A fork.** Among the chains that have the last locked or certified block a node holds the one that [`samasika`] takes, which is the same for all that have seen them. If a quorum
//! has prevoted a block after that, it holds one with that block: somebody may be locked on it. A lock ends the fork: its keys open the orders of one batch, and
//! the producers that lost take their actions into another.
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
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

use dsig_binfield::BinZkProfile;
use dsig_field::keccak::digest50_framed;
use dsig_solana_wire::samasika::{Block as SignedBlock, drawn_with, epoch_of, slot_at};
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::sem_vm::SemVmZkProof;
use panzk_zkvm::solana_squared::Digest;
use panzk_zkvm::solana_squared::blind_seq::{self, BlindBatch, Certificate as BlindCert, Committee, Lane, Phase};
use panzk_zkvm::solana_squared::operator::signed_by;
use panzk_zkvm::solana_squared::samasika::{
    self, ForkCert, Header, Record, SSQ, SlotProof, StakeTable, Summary, Tip, VrfPublicKey, VrfSecretKey, Win, better_chain, better_with, draw, short_range,
};
use panzk_zkvm::solana_squared::step::{Root, short, wide};
use serde::{Deserialize, Serialize};

use super::finals::Weights;
use super::{KEPT, why};
use crate::book::PublicPart;
use crate::config::decode_hex_exact;
use crate::durable::replace;
use crate::l1::{EpochTable, L1VaultSnapshot, table_of};
use crate::wire::{BinReader, BinWriter, decode_blind_cert, encode_blind_cert};

/// Blocks that keep their proofs, for whoever comes late. L1 has settled what is before them, and a node that lacks those begins at one of these.
const PROVED: u64 = super::KEPT as u64;
/// Bytes of blocks that whoever asks for the chain may be sent before it can take them ([`Chain::show`]): many that have no proof, and none that has one.
const ANSWER: usize = 1 << 16;
/// Slots of L1's by which this node's sight of its clock may be behind that of the producer who won a slot: a node looks every [`crate::net::REMOTE_L1`], and an answer may take as long again. On a validator
/// the sights of two nodes were up to seven apart. It is in L1's slots and not in the ledger's, of which one may be shorter than the time between two looks.
const BEHIND: u64 = 2 * crate::net::REMOTE_L1.as_millis() as u64 / 400;
/// So many slots back a node still draws. A block has to reach every producer before its slot is four slots old (Lean `designDelay`, `Seen.told`), and its proof, the way and the
/// others' check take two of those. A later block counts with those off the rules, and a slot that nobody drew counts for nobody.
const BACK: u64 = 2;

mod fast;
use fast::{MAX_VIEWS, fast_summary};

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
    /// The root of the header before.
    pub parent: Root,
    /// Which of the members' pairs of keys the next batch's orders are sealed to ([`BlindBatch::next_pair`]).
    pub pair: u32,
    /// The chain after it. In place of the ledger's root, which nobody knows while the orders are sealed, it has [`body`]: the batch determines
    /// the ledger.
    pub header: Header,
    /// That the header follows the one before and its slot was won. `None` of a block that is long settled.
    pub proof: Option<SlotProof>,
    /// A scheduled proposal, including the timeout view. Distinct from a pruned lottery proof.
    pub fast_view: Option<u32>,
    pub signature: [u8; 64],
}

/// What a block's header has of its batch, its producer and the block before. The proof is of the header, so nobody can put a win under another batch or name.
fn body(instance: &[u8; 32], seq: u64, batch: &Digest, producer: &[u8; 32], parent: &Root, pair: u32) -> Root {
    short(&digest50_framed(b"solana-squared.block-body/v2", &[instance, &seq.to_le_bytes(), batch, producer, &wide(parent)[..32], &pair.to_le_bytes()]))
}

/// The batch of a block with nothing in it that `producer` makes in `slot`, in `lane` after the batch with root `prev`, and its public part. They are a function of the chain, so nobody
/// has to send them.
pub fn empty(lane: Lane, prev: Digest, pair: u32, producer: &[u8; 32], slot: u64) -> (BlindBatch, Vec<u8>) {
    static NOTHING: OnceLock<[u8; 144]> = OnceLock::new();
    let zoda = *NOTHING.get_or_init(|| panzk_zkvm::solana_squared::batch::publish(&[]).expect("nothing has a commitment").0);
    let public = PublicPart { slot, ..PublicPart::default() }.to_bytes();
    (BlindBatch { lane, prev, orders: vec![], pair, next: vec![], public: made_by(&PublicPart::digest(&public), producer, slot), zoda }, public)
}

/// The `public` digest of a blind batch that `producer` makes in `slot`, whose public part has the digest `public`. So a locked batch has one block:
/// nobody proposes another's batch as their own.
pub fn made_by(public: &Digest, producer: &[u8; 32], slot: u64) -> Digest {
    digest50_framed(b"solana-squared.made-by/v1", &[public, producer, &slot.to_le_bytes()])
}

/// Bind the view into what the committee votes for. Even a producer that
/// signs twice cannot put a lottery header or a different view under this lock.
pub(super) fn proposed_by(public: &Digest, producer: &[u8; 32], slot: u64, view: Option<u32>) -> Digest {
    match view {
        None => made_by(public, producer, slot),
        Some(v) => digest50_framed(b"solana-squared.fast-batch/v1", &[public, producer, &slot.to_le_bytes(), &v.to_le_bytes()]),
    }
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
        Block {
            seq: self.seq, batch: self.batch, public: self.public, producer: self.producer, parent: self.parent,
            pair: self.pair, header: self.header, proof: None, fast_view: self.fast_view, signature: self.signature,
        }
    }

    /// Whether `b` is the batch of this block, and of no other.
    pub fn names(&self, b: &BlindBatch) -> bool {
        (b.lane.seq, b.root(), b.public, b.next_pair()) == (self.seq, self.batch, proposed_by(&self.public, &self.producer, self.slot(), self.fast_view), self.pair)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        w.u64(self.seq);
        w.fixed(&self.batch);
        w.fixed(&self.public);
        w.fixed(&self.producer);
        w.root(&self.parent);
        w.u32(self.pair);
        w.fixed(&self.header.to_bytes());
        w.fixed(&self.signature);
        w.opt(self.proof.as_ref(), |w, p| {
            w.u64(p.ret0);
            w.u64(p.fuel_out);
            w.bytes(&p.proof.to_bytes());
        });
        // The legacy encoding, including a pruned proof, ends before this tag.
        if let Some(view) = self.fast_view {
            w.fixed(b"BFT1");
            w.u32(view);
        }
        w.finish()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = BinReader::new(b);
        let (seq, batch, public, producer) = (r.u64()?, r.fixed()?, r.fixed()?, r.fixed()?);
        let (parent, pair) = (r.root()?, r.u32()?);
        let (header, signature) = (Header::from_bytes(&r.fixed()?)?, r.fixed()?);
        let proof = r.opt(|r| Some(SlotProof { ret0: r.u64()?, fuel_out: r.u64()?, proof: SemVmZkProof::from_bytes(r.slice(32 << 20)?)? }))?;
        let fast_view = if r.is_empty() { None } else {
            if proof.is_some() || r.fixed::<4>()? != *b"BFT1" { return None; }
            Some(r.u32()?)
        };
        r.is_empty().then_some(Block { seq, batch, public, producer, parent, pair, header, proof, fast_view, signature })
    }

    fn available(&self) -> bool {
        self.proof.is_some() || self.fast_view.is_some()
    }
}

/// A slot that was won, with all that its block's proof is made of. It has the producer's secret, so it goes to a thread of this process and nowhere else.
#[derive(Clone)]
pub struct Making {
    pub seq: u64,
    batch: Digest,
    public: Digest,
    pair: u32,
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
        Block { seq: self.seq, batch: self.batch, public: self.public, producer, parent: self.parent.root(), pair: self.pair, header: self.header, proof: Some(proof), fast_view: None, signature }
    }

    /// The same without its signature. It is no block, and shows alone that `producer` won the slot, for what stands in the batch's place ([`crate::inputs::won_for`]).
    pub fn won(&self, producer: &[u8; 32], proof: SlotProof) -> Block {
        Block { seq: self.seq, batch: self.batch, public: self.public, producer: *producer, parent: self.parent.root(), pair: self.pair, header: self.header, proof: Some(proof), fast_view: None, signature: [0; 64] }
    }
}

// --- The chain ---

/// What [`Chain::consider`] made of a block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// This node has it.
    Known,
    /// It is on the chain that this node holds now, or that chain goes on from another block than before.
    Taken,
    /// It is kept, and this node's chain is better.
    Worse,
    /// This node has not the block before it.
    Apart,
    /// It has orders or actions, and the block before it has no lock that this node has seen.
    Early,
}

/// A table of stakes with what names it, which takes twenty levels of hashes to make.
#[derive(Clone)]
struct Table {
    of: Arc<StakeTable>,
    root: Root,
    total: u64,
    commitment: Root,
}

impl Table {
    fn new(of: StakeTable) -> Self {
        Table { root: of.root(), total: of.total(), commitment: of.commitment(), of: Arc::new(of) }
    }

    /// Whether it is the one that L1 had when the epoch of `t` began.
    fn is(&self, t: &EpochTable) -> bool {
        (self.root, self.total) == (t.root, t.total)
    }
}

/// A lock that this node has checked: a quorum's precommits of number `from` for the batch of number `to`, so all batches from the one to the other are locked.
struct Lock {
    from: u64,
    cert: Vec<u8>,
}

/// A block as the next one is checked by it.
#[derive(Clone, Copy)]
struct Place {
    header: Header,
    /// The number of the next.
    seq: u64,
    batch: Digest,
    pair: u32,
}

/// For a side block, the first height off the held chain, the last block
/// before any unverified batch, and the most recent sub-window crossing.
#[derive(Clone, Copy)]
struct Branch {
    fork: u64,
    good: Option<Root>,
    crossing: Option<Root>,
}

#[derive(Default)]
struct Branches {
    tips: BTreeSet<Root>,
    paths: BTreeMap<Root, Branch>,
    // Preserve the order of the former side-map scan for equivocations.
    signed: BTreeSet<(u64, [u8; 32], Root)>,
    counts: BTreeMap<u64, usize>,
}

/// What a node knows of the blocks: the chain it holds, and beside it the others that go on from its last locked block.
///
/// Their proofs are on the disk alone. An epoch without a quorum makes some 20,000 blocks, and a proof has 146 kB.
pub struct Chain {
    pub producers: ProducersConfig,
    two_gear: bool,
    instance: [u8; 32],
    /// The committee's, for the lanes of empty batches.
    epoch: u64,
    profile: BinZkProfile,
    keys: Vec<[u8; 32]>,
    positions: BTreeMap<[u8; 32], usize>,
    genesis: Header,
    origin: Root,
    /// The number of the first block this node has: zero, but for one that was away for long ([`Chain::anchor`]).
    first: u64,
    /// The chain it holds, by their batches' numbers from the first.
    blocks: Vec<Block>,
    /// The number of each block of that chain, by its header's root.
    at: BTreeMap<Root, u64>,
    /// The blocks beside it, each after another one here or after one of the chain.
    side: BTreeMap<Root, Block>,
    branches: Branches,
    /// At the height that adds a boundary record, the record it adds.
    crossings: BTreeMap<u64, Record>,
    /// Whether this node checks the batches of blocks, and the blocks whose batch it has not checked yet: it holds no chain with one, but by a lock.
    pub checks: bool,
    doubt: BTreeSet<Root>,
    /// The blocks with orders or actions whose batch this node has not been shown since it started. A batch names its block ([`Block::names`]) and nothing else says whose it is: any producer
    /// can put another's batch root into a block of its own. So the votes for a batch are taken for none of these ([`Self::of_batch`]). It is what this node knows, as `doubt` is, and no
    /// part of the index of the blocks beside the chain: such a block may be on the chain that a node holds which checks no batches.
    unnamed: BTreeSet<Root>,
    /// The blocks before this number are locked for this node: it checked the lock itself. And whether a lock ends there, so that the members vote on this number next. A node that began at a
    /// certified block does not know that, since a block may be certified in the middle of what one lock has.
    seen: u64,
    ends: bool,
    /// By the number of the last batch of each.
    locks: BTreeMap<u64, Lock>,
    /// The last prevotes of a quorum for the number [`Self::voting`], and their block.
    polka: Option<(BlindCert, Root)>,
    /// Something changed since this node chose its chain.
    stirred: bool,
    /// L1's stake table at the start of an epoch, where it changed.
    tables: BTreeMap<u64, Table>,
    /// The tables this node has seen on L1, each when it was the last.
    known: Vec<Table>,
    /// Whose signatures count for how much, by the table of an epoch; and everybody that this node has seen on L1 with a stake.
    voters: BTreeMap<u64, Weights>,
    /// The same as it stood before each conviction that this node saw, the last first to go.
    were: BTreeMap<u64, Vec<Weights>>,
    /// How often one of these changed since this node started.
    sights: u64,
    stakers: BTreeSet<[u8; 32]>,
    /// The blocks before this number are final, and what the last certificates name: by number, what the block's producer signed.
    done: u64,
    certified: BTreeMap<u64, [u8; 32]>,
    /// The blocks before this number are on the chain this node holds, and it has seen a certificate of the last of them. It only grows, whatever becomes of the certificates.
    sure: u64,
    /// The first block that has its proof.
    proved: u64,
    /// L1's slot in which slot 0 began, and how many of L1's a slot has, once this node has looked at the vault.
    clock: Option<(u64, u64)>,
    dir: PathBuf,
    /// Why the last slot that this producer won is not on the disk, so that it signed no block of it.
    pub(super) trouble: Option<String>,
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

    pub(super) fn past(&self, slot: u64) -> bool {
        self.drawn.is_some_and(|was| slot <= was)
    }

    /// It made a block in `slot` before it was started.
    pub fn after(&mut self, slot: u64) {
        self.drawn = self.drawn.max(Some(slot));
    }
}

// First positive weight for each epoch within a voter, last voter for
// repeated keys, as in the table-by-table lookup.
fn voter_weights(voters: &[crate::l1::Voter]) -> BTreeMap<u64, BTreeMap<[u8; 32], u64>> {
    let mut epochs = BTreeMap::<_, BTreeMap<_, _>>::new();
    for voter in voters {
        for &(epoch, stake) in voter.weights.iter().rev() {
            if stake > 0 {
                epochs.entry(epoch).or_default().insert(voter.key, stake);
            }
        }
    }
    epochs
}

impl Chain {
    /// The chain as this node had it: its blocks are in `dir`, one a file, and those beside it in `side`.
    pub fn open(producers: &ProducersConfig, (instance, epoch): ([u8; 32], u64), profile: BinZkProfile, dir: PathBuf) -> Result<Self, String> {
        Self::open_for(producers, (instance, epoch), profile, dir, false)
    }

    pub(super) fn open_for(producers: &ProducersConfig, (instance, epoch): ([u8; 32], u64), profile: BinZkProfile, dir: PathBuf, two_gear: bool) -> Result<Self, String> {
        let table = Table::new(producers.stakes()?);
        let seed = root_of(&decode_hex_exact("producers.seed_hex", &producers.seed_hex)?);
        let hash = root_of(&instance);
        let genesis = Header { summary: Summary::genesis(&SSQ, seed, table.commitment, hash), ledger: hash };
        std::fs::create_dir_all(dir.join("side")).map_err(|e| format!("{}: {e}", dir.display()))?;
        let keys = producers.keys()?;
        // The first position was the one returned by a linear search.
        let positions = keys.iter().copied().enumerate().rev().map(|(i, k)| (k, i)).collect();
        let mut c = Chain {
            producers: producers.clone(), two_gear, instance, epoch, profile, keys, positions, voters: BTreeMap::new(), were: BTreeMap::new(), sights: 0, stakers: BTreeSet::new(), done: 0, certified: BTreeMap::new(), sure: 0, proved: 0,
            origin: genesis.root(), genesis, first: 0, blocks: vec![], at: BTreeMap::new(), side: BTreeMap::new(), branches: Branches::default(), crossings: BTreeMap::new(), checks: false, doubt: BTreeSet::new(), unnamed: BTreeSet::new(), seen: 0, ends: true, locks: BTreeMap::new(),
            polka: None, stirred: true, tables: BTreeMap::from([(0, table.clone())]), known: vec![table], clock: None, dir, trouble: None,
        };
        if let Ok(b) = std::fs::read(c.stakes_file()) {
            c.tables.extend(Self::read_stakes(&b).ok_or_else(|| format!("{} does not read", c.stakes_file().display()))?);
        }
        if let Ok(b) = std::fs::read(c.voters_file()) {
            (c.voters, c.were) = Self::read_voters(&b).ok_or_else(|| format!("{} does not read", c.voters_file().display()))?;
        }
        if let Ok(b) = std::fs::read(c.dir.join("first")) {
            c.first = u64::from_le_bytes(b.try_into().map_err(|_| format!("{}: not a number", c.dir.join("first").display()))?);
        }
        let read = |at: &Path| std::fs::read(at).ok().and_then(|b| Block::from_bytes(&b));
        let mut proofs = vec![];
        while let Some(b) = read(&c.file(c.next_seq())) {
            let begins = c.first > 0 && c.blocks.is_empty();
            if !begins && c.place(&b.parent).is_none_or(|p| c.follows(&p, &b).is_err()) || b.seq != c.next_seq() {
                break;
            }
            proofs.push(b.available());
            c.push(b);
        }
        if c.blocks.is_empty() {
            c.first = 0;
        }
        c.proved = c.first + proofs.iter().position(|p| *p).unwrap_or(proofs.len()) as u64;
        // A node that went down while it changed chains has some blocks of each in the other's place.
        let mut rest = vec![];
        for (dir, side) in [(c.dir.clone(), false), (c.dir.join("side"), true)] {
            for e in std::fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))? {
                let at = e.map_err(|e| e.to_string())?.path();
                let seq = at.file_name().and_then(|n| n.to_str()?.parse::<u64>().ok());
                if side || seq.is_some_and(|n| n >= c.next_seq()) {
                    rest.push((read(&at), at));
                }
            }
        }
        rest.sort_by_key(|r| r.0.as_ref().map(|b| b.seq));
        for (b, at) in rest {
            let Some(b) = b.filter(|b| b.available() && c.place(&b.parent).is_some_and(|p| c.follows(&p, b).is_ok()) && !c.has(&b.header.root())) else {
                let _ = std::fs::remove_file(&at);
                continue;
            };
            let root = b.header.root();
            std::fs::rename(&at, c.side_file(&root)).map_err(|e| format!("{}: {e}", at.display()))?;
            c.side.insert(root, b.unproved());
            c.index_side(root);
        }
        // Whose batch a block with orders or actions has, this node has not seen since it started. Those that a lock or a quorum's prevotes are of it saw before (`read_locks`).
        let unnamed: BTreeSet<Root> = c.blocks.iter().chain(c.side.values()).filter(|b| c.place(&b.parent).is_some_and(|p| !c.is_empty(&p, b))).map(|b| b.header.root()).collect();
        c.unnamed = unnamed;
        c.read_locks()?;
        // A stop between moving a candidate into place and writing its
        // lock must never turn it into an unlocked Samasika parent.
        if c.block(c.seen).is_some_and(|b| b.fast_view.is_some()) {
            c.unhold_fast()?;
        }
        Ok(c)
    }

    /// This node checks the batches of blocks, and holds no chain with one that it has not checked. What it checked before it started it has to check again: that is nowhere on the disk, and a
    /// member votes for what it holds. So the blocks it held of those are beside the chain until then; their batches are on the disk.
    pub fn checking(&mut self) -> Result<(), String> {
        if let Some(seq) = self.blocks.iter().find(|b| self.unnamed.contains(&b.header.root())).map(|b| b.seq) {
            for b in &self.blocks[(seq - self.first) as usize..] {
                self.moved(self.file(b.seq), self.side_file(&b.header.root()))?;
            }
            self.beside_from(seq);
        }
        (self.checks, self.doubt) = (true, self.unnamed.clone());
        // What is in doubt is another set now, and so may be what is beside the chain.
        self.reindex_side();
        self.stirred = true;
        Ok(())
    }

    fn file(&self, seq: u64) -> PathBuf {
        self.dir.join(format!("{seq}"))
    }

    fn side_file(&self, root: &Root) -> PathBuf {
        self.dir.join("side").join(hex::encode(&wide(root)[..32]))
    }

    fn write(&self, to: &Path, bytes: &[u8]) -> Result<(), String> {
        replace(to, &self.dir.join("new"), bytes).map_err(|e| format!("{}: {e}", to.display()))
    }

    fn push(&mut self, b: Block) {
        if let Ok(parent) = self.header_before(b.seq) {
            if parent.summary.passes(&SSQ, b.slot()) {
                let record = parent.summary.record(parent.root());
                self.crossings.insert(b.seq, record);
            }
        }
        self.at.insert(b.header.root(), b.seq);
        if self.is_certified(&b) {
            self.sure = self.sure.max(b.seq + 1);
        }
        self.blocks.push(b.unproved());
    }

    // --- Locks on the disk ---

    fn lock_file(&self, to: u64) -> PathBuf {
        self.dir.join(format!("lock-{to}"))
    }

    fn read_locks(&mut self) -> Result<(), String> {
        for e in std::fs::read_dir(&self.dir).map_err(|e| format!("{}: {e}", self.dir.display()))? {
            let at = e.map_err(|e| e.to_string())?.path();
            let Some(to) = at.file_name().and_then(|n| n.to_str()?.strip_prefix("lock-")?.parse::<u64>().ok()) else { continue };
            let cert = std::fs::read(&at).map_err(|e| format!("{}: {e}", at.display()))?;
            let c = decode_blind_cert(&cert).ok_or_else(|| format!("{} does not read", at.display()))?;
            // It was checked before it was written. One whose block is not here is of what this node began after.
            if self.block(to).is_some_and(|b| b.batch == c.ballot.batch) {
                self.locks.insert(to, Lock { from: c.ballot.lane.seq, cert });
            }
        }
        let last = self.locks.last_key_value().map(|l| l.0 + 1);
        (self.seen, self.ends) = (last.unwrap_or(if self.first == 0 { 0 } else { self.first + 1 }), last.is_some() || self.first == 0);
        let locked: Vec<Root> = self.blocks.iter().take_while(|b| b.seq < self.seen).map(|b| b.header.root()).collect();
        locked.iter().for_each(|r| drop(self.unnamed.remove(r)));
        if let Some(c) = std::fs::read(self.dir.join("polka")).ok().and_then(|b| decode_blind_cert(&b)) {
            // It was written for the block that its batch names, and since then this node has taken no other block with that batch (`add`).
            let of = self.claiming(&c.ballot.batch).next();
            if let Some(root) = of.filter(|_| self.ends && c.ballot.lane.seq == self.seen) {
                self.unnamed.remove(&root);
                self.polka = Some((c, root));
                if self.any(&root).is_some_and(|b| b.fast_view.is_none()) {
                    self.hold(&root)?;
                }
            }
        }
        Ok(())
    }

    pub fn set_clock(&mut self, genesis: u64, slot_len: u64) {
        self.clock = Some((genesis, slot_len));
    }

    /// The slot at L1's slot `l1`.
    pub fn slot(&self, l1: u64) -> Option<u64> {
        self.clock.and_then(|(genesis, len)| slot_at(genesis, len, l1))
    }

    /// What L1 says: its clock, and who has staked. It has the roots of the last epochs' tables, and the stakers' accounts say what each had in them. Where
    /// that makes another table, since somebody who was in it has left for good, a node that was not there while it stood cannot tell what was in it.
    /// `Some`: the root of one it lacks, which any other node may tell it ([`Self::told_stakes`]).
    pub fn observe(&mut self, l1: &L1VaultSnapshot) -> Result<Option<Root>, String> {
        self.clock = Some((l1.genesis, l1.slot_len));
        let now = table_of(&l1.stakers);
        self.stakers.extend(l1.voters.iter().map(|v| v.key));
        let mut changed = false;
        let mut weights = voter_weights(&l1.voters);
        let mut seen = BTreeSet::new();
        for t in &l1.tables {
            let of = if seen.insert(t.epoch) {
                weights.remove(&t.epoch).unwrap_or_default()
            } else {
                self.voters[&t.epoch].of.clone()
            };
            let w = Weights { total: t.left, of };
            changed |= !self.were.contains_key(&t.epoch);
            let history = self.were.entry(t.epoch).or_default();
            if self.voters.get(&t.epoch) != Some(&w) {
                changed = true;
                let was = self.voters.insert(t.epoch, w);
                // What is left of a table only goes down, by convictions.
                history.extend(was.filter(|was| was.total > t.left));
            }
        }
        if changed {
            self.sights += 1;
            // Those that blocks and certificates may still be measured by.
            while self.voters.len() > 64 {
                self.voters.pop_first();
                self.were.pop_first();
            }
            self.save_voters()?;
        }
        // Read a moment before or after a stake moved, it is not L1's, and the next look has it.
        if self.known.last().is_none_or(|k| *k.of != now) {
            let now = Table::new(now);
            if wide(&now.root)[..32] == l1.table_root && now.total == l1.staked {
                self.known.push(now);
            }
        }
        for t in &l1.tables {
            if self.tables.get(&t.epoch).is_some_and(|k| k.is(t)) || self.known.iter().any(|k| k.is(t)) {
                continue;
            }
            let was = l1.stood.iter().find(|s| s.0 == t.epoch).map(|s| Table::new(table_of(&s.1)));
            // Before the last, which is the table of now.
            was.filter(|k| k.is(t)).into_iter().for_each(|k| self.known.insert(0, k));
        }
        self.fill(&l1.tables)
    }

    /// Whose signatures count for how much by the table of `epoch`, as L1 has it: without those that were convicted since.
    pub fn weights(&self, epoch: u64) -> Option<Weights> {
        self.voters.get(&epoch).cloned()
    }

    /// The same of every epoch that L1 remembers.
    pub fn all_weights(&self) -> &BTreeMap<u64, Weights> {
        &self.voters
    }

    /// Another number whenever [`Self::all_weights`] or what they were changed.
    pub(super) fn sights(&self) -> u64 {
        self.sights
    }

    /// What the votes of `roster` weigh by the table of `epoch`, and what they weighed before each conviction since.
    pub fn votes_of(&self, epoch: u64, roster: &[[u8; 32]]) -> Option<blind_seq::Weights> {
        let of = |w: &Weights| roster.iter().map(|m| w.of.get(m).copied().unwrap_or(0)).collect::<Vec<_>>();
        let now = self.voters.get(&epoch)?;
        let before = self.were.get(&epoch).into_iter().flatten().map(|w| (w.total, of(w))).collect();
        Some(blind_seq::Weights { total: now.total, of: of(now), before })
    }

    /// Whether this node has seen a stake of `key` on L1.
    pub fn has_staked(&self, key: &[u8; 32]) -> bool {
        self.stakers.contains(key)
    }

    /// The table with the root `root`, for a node that lacks it.
    pub fn stakes_of(&self, root: &Root) -> Option<Vec<(u32, Root, u64)>> {
        let mut all = self.known.iter().chain(self.tables.values());
        all.find(|t| t.root == *root).map(|t| t.of.iter().map(|(p, k, s)| (p, k.0, s)).collect())
    }

    /// Another node says what was in a table. It is the one that L1 has the root of, or none.
    pub fn told_stakes(&mut self, list: &[(u32, Root, u64)], l1: &L1VaultSnapshot) -> Result<(), String> {
        if list.len() > 1 << 16 || list.iter().any(|p| p.0 >> samasika::STAKE_DEPTH != 0) {
            return Err("not a table of stakes".into());
        }
        let mut t = StakeTable::default();
        list.iter().for_each(|(p, k, s)| t.set(*p, VrfPublicKey(*k), *s));
        let not = || "a table that L1 did not have".to_string();
        // A sum that does not fit is of no table, and has to be found before anybody adds it up.
        list.iter().try_fold(0u64, |n, p| n.checked_add(p.2)).ok_or_else(not)?;
        let t = Table::new(t);
        if !l1.tables.iter().any(|x| t.is(x)) {
            return Err(not());
        }
        self.known.insert(0, t);
        self.fill(&l1.tables).map(|_| ())
    }

    fn fill(&mut self, of: &[EpochTable]) -> Result<Option<Root>, String> {
        let (mut lacks, mut new) = (None, false);
        for t in of {
            if self.tables.get(&t.epoch).is_some_and(|k| k.is(t)) {
                continue;
            }
            match self.known.iter().find(|k| k.is(t)) {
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
            self.known.retain(|k| of.iter().any(|t| t.root == k.root));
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
        let put = |w: &mut BinWriter, v: &Weights| {
            w.u64(v.total);
            w.u32(v.of.len() as u32);
            v.of.iter().for_each(|(k, s)| {
                w.fixed(k);
                w.u64(*s);
            });
        };
        w.u32(self.voters.len() as u32);
        for (e, v) in &self.voters {
            w.u64(*e);
            put(&mut w, v);
            let were = self.were.get(e).map_or(&[][..], |l| l);
            w.u32(were.len() as u32);
            were.iter().for_each(|v| put(&mut w, v));
        }
        replace(&self.voters_file(), &self.dir.join("new-voters"), &w.finish()).map_err(|e| format!("{}: {e}", self.voters_file().display()))
    }

    fn read_voters(b: &[u8]) -> Option<(BTreeMap<u64, Weights>, BTreeMap<u64, Vec<Weights>>)> {
        fn one(r: &mut BinReader<'_>) -> Option<Weights> {
            let (total, n) = (r.u64()?, r.u32()?);
            Some(Weights { total, of: (0..n).map(|_| Some((r.fixed()?, r.u64()?))).collect::<Option<_>>()? })
        }
        let (mut r, mut now, mut were) = (BinReader::new(b), BTreeMap::new(), BTreeMap::new());
        for _ in 0..r.u32()? {
            let e = r.u64()?;
            now.insert(e, one(&mut r)?);
            were.insert(e, (0..r.u32()?).map(|_| one(&mut r)).collect::<Option<_>>()?);
        }
        r.is_empty().then_some((now, were))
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
            w.u32(t.of.iter().count() as u32);
            for (p, k, s) in t.of.iter() {
                w.u32(p);
                w.root(&k.0);
                w.u64(s);
            }
        }
        replace(&self.stakes_file(), &self.dir.join("new-stakes"), &w.finish()).map_err(|e| format!("{}: {e}", self.stakes_file().display()))
    }

    fn read_stakes(b: &[u8]) -> Option<BTreeMap<u64, Table>> {
        let mut r = BinReader::new(b);
        let mut all = BTreeMap::<u64, Table>::new();
        for _ in 0..r.u32()? {
            let (e, mut t) = (r.u64()?, StakeTable::default());
            for _ in 0..r.u32()? {
                let (p, k, s) = (r.u32().filter(|p| p >> samasika::STAKE_DEPTH == 0)?, r.root()?, r.u64()?);
                t.set(p, VrfPublicKey(k), s);
            }
            // Most epochs begin with the stakes of the one before.
            let same = all.last_key_value().map(|l| l.1).filter(|l| *l.of == t).cloned();
            all.insert(e, same.unwrap_or_else(|| Table::new(t)));
        }
        r.is_empty().then_some(all)
    }

    /// What an epoch's first block takes in: L1's stakes when it began. For another block nothing is taken in, and nothing is asked for.
    fn taken_in(&self, parent: &Summary, slot: u64) -> Result<Root, String> {
        let epoch = SSQ.epoch_of(slot);
        if epoch == parent.epoch {
            return Ok([0; 4]);
        }
        self.tables.get(&epoch).map(|t| t.commitment).ok_or_else(|| format!("this node does not know yet who had staked when epoch {epoch} began"))
    }

    /// Say what the stakes were when `epoch` began, where there is no L1 to ask: for tests.
    #[doc(hidden)]
    pub fn stakes_at(&mut self, epoch: u64, table: StakeTable) {
        self.tables.insert(epoch, Table::new(table));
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

    /// The block of number `seq`, without its proof.
    pub fn block(&self, seq: u64) -> Option<&Block> {
        self.blocks.get(seq.checked_sub(self.first)? as usize)
    }

    /// What the next block goes on from: the root of the last batch, and the pair of keys that the next one's orders are sealed to.
    pub fn before(&self, seq: u64) -> Option<(Digest, u32)> {
        match seq.checked_sub(1) {
            None => Some(([0; 50], 0)),
            Some(s) => self.block(s).map(|b| (b.batch, b.pair)),
        }
    }

    fn read(&self, at: &Path) -> Option<Block> {
        std::fs::read(at).ok().and_then(|b| Block::from_bytes(&b))
    }

    /// The block with the header's root `root`, with its proof where it still has it.
    pub fn whole(&self, root: &Root) -> Option<Block> {
        match self.at.get(root) {
            Some(seq) => self.read(&self.file(*seq)),
            None => self.side.get(root).and_then(|_| self.read(&self.side_file(root))),
        }
    }

    pub fn has(&self, root: &Root) -> bool {
        self.at.contains_key(root) || self.side.contains_key(root)
    }

    /// The block with the root `root`, on the chain this node holds or beside it, without its proof.
    pub fn any(&self, root: &Root) -> Option<&Block> {
        self.at.get(root).and_then(|s| self.block(*s)).or_else(|| self.side.get(root))
    }

    /// The header's root of the block of the batch `batch`, among those that are not final: the one that the batch names, where this node has seen that it does.
    pub fn of_batch(&self, batch: &Digest) -> Option<Root> {
        self.claiming(batch).find(|r| !self.unnamed.contains(r))
    }

    /// The blocks that are not final and say that `batch` is theirs, the one on the chain this node holds first. Those before the first lock that is here are among them, as long as this node lacks
    /// their locks: a later lock may come first, and the batch and the lock of a block before it are taken all the same.
    fn claiming<'a>(&'a self, batch: &'a Digest) -> impl Iterator<Item = Root> + 'a {
        let from = self.locks.first_key_value().map_or(self.first, |l| l.1.from.min(self.lacks_from()));
        let held = self.blocks.iter().rev().take_while(move |b| b.seq >= from).filter(move |b| b.batch == *batch);
        held.chain(self.side.values().filter(move |b| b.batch == *batch)).map(|b| b.header.root())
    }

    /// Whether a block here says that `batch` is its own, and this node has not seen whether it is: it asks for the batch.
    pub fn lacks_batch(&self, batch: &Digest) -> bool {
        self.of_batch(batch).is_none() && self.claiming(batch).next().is_some()
    }

    /// This node is shown the batch `batch`: the block that it names, if that is here. A block that says the batch is its own and is not the one it names has no batch at all, and is let go
    /// of with what goes on from it.
    pub fn shown(&mut self, batch: &BlindBatch) -> Option<Root> {
        let root = batch.root();
        let all: Vec<Root> = self.claiming(&root).collect();
        let (mut named, mut gone) = (None, false);
        for r in all {
            let Some((names, seq)) = self.any(&r).map(|b| (b.names(batch), b.seq)) else { continue };
            if names {
                self.stirred |= self.unnamed.remove(&r);
                named = Some(r);
            } else if self.side.remove(&r).is_some() {
                let _ = std::fs::remove_file(self.side_file(&r));
                gone = true;
            } else if seq >= self.floor() {
                self.give_up(seq);
                gone = true;
            }
        }
        // It lets go of what went on from them, and makes the index of what is left beside the chain.
        if gone {
            self.prune();
        }
        named
    }

    /// Whether the chain this node holds has the batch `batch` at number `seq`.
    pub fn holds(&self, seq: u64, batch: &Digest) -> bool {
        self.block(seq).is_some_and(|b| b.batch == *batch)
    }

    /// What the producer of `b` signed of it.
    pub fn signed_digest(&self, b: &Block) -> [u8; 32] {
        signed_block(&self.instance, &b.header).digest
    }

    fn place(&self, root: &Root) -> Option<Place> {
        if self.first == 0 && *root == self.origin {
            return Some(Place { header: self.genesis, seq: 0, batch: [0; 50], pair: 0 });
        }
        self.any(root).map(|b| Place { header: b.header, seq: b.seq + 1, batch: b.batch, pair: b.pair })
    }

    // --- What is final, and what is locked ---

    /// A complete path from the voting boundary, including a branch this
    /// node does not currently hold. No unseen body or unchecked block can
    /// enter a report proof. Only the first block can carry a payload.
    pub(super) fn view_path(&self, number: u64, root: Root) -> Option<Vec<Root>> {
        self.view_path_inner(number, root, false)
    }

    /// Like [`Self::view_path`], but permits blocks still in `doubt` when the
    /// caller has verified a certified prevote quorum (`BlindCert`) for `root`
    /// (for example, an older or newly learned `report.prior` polka whose
    /// envelope predates an L1 conviction). Still requires every block on the
    /// path to be present, named (`!unnamed`), and empty above `number`.
    pub(super) fn view_path_certified(&self, number: u64, root: Root) -> Option<Vec<Root>> {
        self.view_path_inner(number, root, true)
    }

    fn view_path_inner(&self, number: u64, mut root: Root, certified: bool) -> Option<Vec<Root>> {
        let base = self.header_before(number).ok()?.root();
        let mut path = vec![];
        while root != base {
            let b = self.any(&root)?;
            if b.seq < number || (!certified && self.doubt.contains(&root)) || self.unnamed.contains(&root)
                || b.seq > number && !self.is_empty(&self.place(&b.parent)?, b) { return None; }
            path.push(root);
            root = b.parent;
        }
        path.reverse();
        Some(path)
    }

    /// Whether `root` is the current polka block or an ancestor of it down to
    /// `floor()`.
    pub(super) fn on_polka_path(&self, root: &Root) -> bool {
        let Some((_, mut at)) = self.polka else { return false };
        let floor = self.floor();
        loop {
            if at == *root {
                return true;
            }
            let Some(b) = self.any(&at).filter(|b| b.seq >= floor) else { return false };
            at = b.parent;
        }
    }

    pub(super) fn empty_on(&self, root: &Root) -> Option<Vec<u8>> {
        let b = self.any(root)?;
        let p = self.place(&b.parent)?;
        self.is_empty(&p, b).then(|| self.nothing(b.seq, p.batch, p.pair, &b.producer, b.slot()).1)
    }

    /// The blocks before this number stay: they are locked, or the stake certified them. Only a block of this number may have orders or actions.
    pub fn floor(&self) -> u64 {
        self.sure.max(self.seen)
    }

    /// The blocks before this number are locked for this node.
    pub fn locked(&self) -> u64 {
        self.seen
    }

    /// The number that the members vote on, as far as this node knows. It comes from locks alone: a block may be certified in the middle of what one lock has, and a member that
    /// went on from there might lock another batch than the one it precommitted (Lean `CertifiedGrowth.VotesAtLocks`).
    pub fn voting(&self) -> Option<u64> {
        Some(self.seen).filter(|_| self.ends)
    }

    /// The lock of number `seq`, and the batches after that one up to the one it was voted on.
    pub fn lock_of(&self, seq: u64) -> Option<(BlindCert, Vec<BlindBatch>)> {
        let (to, l) = self.locks.range(seq..).next().filter(|l| l.1.from <= seq)?;
        // All but the first of a lock are empty.
        let above = (seq + 1..=*to).map(|n| Some(self.empty_at(n)?.0)).collect::<Option<_>>()?;
        Some((decode_blind_cert(&l.cert)?, above))
    }

    /// The first number of a block that this node could still be asked about and whose lock it has not seen. A later lock says that there was one (Lean `CertifiedGrowth.lock_is_at_a_lock`), but
    /// the members give their keys for the lock itself.
    pub fn lacks_from(&self) -> u64 {
        let mut next = self.proved.max(if self.first > 0 { self.first + 1 } else { 0 });
        for (to, l) in self.locks.range(next..) {
            if l.from > next {
                break;
            }
            next = to + 1;
        }
        next
    }

    /// The empty batch of number `seq` on the chain this node holds, and its public part: `None` where the block is not empty.
    pub fn empty_at(&self, seq: u64) -> Option<(BlindBatch, Vec<u8>)> {
        let (b, (prev, pair)) = (self.block(seq)?, self.before(seq)?);
        Some(self.nothing(seq, prev, pair, &b.producer, b.slot())).filter(|e| b.batch == e.0.root())
    }

    fn nothing(&self, seq: u64, prev: Digest, pair: u32, producer: &[u8; 32], slot: u64) -> (BlindBatch, Vec<u8>) {
        empty(Lane { instance: self.instance, epoch: self.epoch, seq, round: 0 }, prev, pair, producer, slot)
    }

    /// The batch of an empty block that `producer` makes in `slot` after the last one.
    pub fn next_empty(&self, producer: &[u8; 32], slot: u64) -> Option<(BlindBatch, Vec<u8>)> {
        let (prev, pair) = self.before(self.next_seq())?;
        Some(self.nothing(self.next_seq(), prev, pair, producer, slot))
    }

    /// Take a lock: the votes of a quorum by the stakes that the block before its number leaves, for a block this node has. From here on it takes no chain without that block.
    /// Whether it was new; [`Verdict::Apart`] where the block is not here.
    pub fn lock_by(&mut self, cert: &BlindCert, com: &Committee, roster: &[[u8; 32]]) -> Result<Verdict, String> {
        let (from, batch) = (cert.ballot.lane.seq, cert.ballot.batch);
        if cert.ballot.phase != Phase::Precommit {
            return Err("not a lock".into());
        }
        let Some(root) = self.of_batch(&batch) else { return Ok(Verdict::Apart) };
        let to = self.any(&root).expect("it is here").seq;
        if self.locks.range(to..).next().is_some_and(|l| l.1.from <= to) && self.holds(to, &batch) {
            return Ok(Verdict::Known);
        }
        // One that this node missed before a later one.
        let missed = to < self.seen && self.holds(to, &batch);
        if from != to && self.any(&root).is_some_and(|b| b.fast_view.is_some()) {
            return Err("a scheduled lock must be for exactly its own number".into());
        }
        if from > to {
            return Err("a lock of a batch before its number".into());
        }
        // By what the votes weigh.
        let (fork, path) = self.branch(&root).ok_or("a block apart")?;
        let before = match from.checked_sub(fork) {
            Some(i) if i > 0 => self.side[&path[i as usize - 1]].header,
            _ => match self.header_before(from) {
                Ok(h) => *h,
                Err(_) => return Ok(Verdict::Apart),
            },
        };
        let w = self.votes_of(drawn_with(epoch_of(before.summary.global_slot)), roster).ok_or("this node does not know yet whose stake locks this number")?;
        com.certified_by(cert, &|m| w.was_reached(m)).map_err(why)?;
        if !missed && self.ends && from < self.seen || !path.is_empty() && fork < self.floor() {
            return Err(format!("two locks at {from}: a quorum of the stake has locked another batch than the one this node saw locked"));
        }
        let bytes = encode_blind_cert(cert)?;
        // The lock is on the disk before anybody is asked for the keys: a member that gave them votes no more.
        self.hold(&root)?;
        if let Err(e) = self.write(&self.lock_file(to), &bytes) {
            if self.block(to).is_some_and(|b| b.fast_view.is_some()) && !missed {
                self.unhold_fast()?;
            }
            return Err(e);
        }
        self.locks.insert(to, Lock { from, cert: bytes });
        if !missed {
            self.locked_to(to)?;
        }
        Ok(Verdict::Taken)
    }

    fn locked_to(&mut self, to: u64) -> Result<(), String> {
        (self.seen, self.ends, self.polka) = (to + 1, true, None);
        let _ = std::fs::remove_file(self.dir.join("polka"));
        self.prune();
        self.drop_proofs()
    }

    /// A quorum prevoted a block for the number that the members vote on; the caller has checked the votes. This node holds a chain with that block from here on, until there is a lock or a
    /// later quorum. `false`: the block is not here.
    pub fn prefer(&mut self, polka: &BlindCert) -> Result<bool, String> {
        let b = &polka.ballot;
        if self.voting() != Some(b.lane.seq) || self.polka.as_ref().is_some_and(|p| p.0.ballot.lane.round >= b.lane.round) {
            return Ok(true);
        }
        let Some(root) = self.of_batch(&b.batch) else { return Ok(false) };
        self.write(&self.dir.join("polka"), &encode_blind_cert(polka)?)?;
        self.polka = Some((polka.clone(), root));
        if self.any(&root).is_some_and(|b| b.fast_view.is_some()) {
            // The quorum checked the batch. As with a lottery polka, a
            // member still missing local inputs can precommit this root.
            self.doubt.remove(&root);
            // A quorum can repropose it. A prevote quorum alone cannot
            // give it density or turn it into a lottery parent.
            return Ok(true);
        }
        self.hold(&root)?;
        // What it held for the sake of an earlier one it may leave now, and what goes on from this one it may take.
        self.stirred = true;
        // A quorum has checked its batches.
        self.doubt.retain(|r| !self.at.contains_key(r));
        Ok(true)
    }

    /// The last prevotes of a quorum that this node knows for the number the members vote on, and their block.
    pub fn polka(&self) -> Option<(&BlindCert, &Block)> {
        self.polka.as_ref().and_then(|(c, r)| Some((c, self.any(r)?)))
    }

    /// A quorum of the stake certified the block of number `seq`, whose producer signed `digest`. From here on this node takes no chain without it (Lean
    /// `certified_stays`). It gives up a block that is not that one; one whose lock it saw is never another than the certified one, while
    /// at most a third of the stake is off the rules.
    pub fn certify(&mut self, seq: u64, digest: [u8; 32]) -> Result<(), String> {
        self.certified.insert(seq, digest);
        while self.certified.len() > KEPT {
            self.certified.pop_first();
        }
        self.done = self.done.max(seq + 1);
        // One from before the block this node began at says nothing of its chain.
        if seq >= self.first && self.block(seq).is_none_or(|b| self.signed_digest(b) != digest) {
            if seq < self.seen && self.block(seq).is_some() {
                return Err(format!("a quorum of the stake certified another block at {seq} than the one this node saw locked"));
            }
            let beside = self.side.iter().find(|(_, b)| b.seq == seq && self.signed_digest(b) == digest).map(|b| *b.0);
            match beside {
                Some(root) => self.hold(&root)?,
                None => self.give_up(seq),
            }
        }
        if self.block(seq).is_some() {
            self.sure = self.sure.max(seq + 1);
        }
        self.prune();
        self.drop_proofs()
    }

    /// The number of blocks that are final.
    pub fn done(&self) -> u64 {
        self.done
    }

    /// Whether it has the certificate of the block of number `seq`, which may not be here.
    pub fn has_certificate(&self, seq: u64) -> bool {
        self.certified.contains_key(&seq)
    }

    pub fn is_certified(&self, b: &Block) -> bool {
        self.certified.get(&b.seq) == Some(&self.signed_digest(b))
    }

    /// Whether `b` is another block than the certified one of its number.
    fn against(&self, b: &Block) -> bool {
        self.certified.get(&b.seq).is_some_and(|d| *d != self.signed_digest(b))
    }

    /// Drop the chain from number `seq` on.
    fn give_up(&mut self, seq: u64) {
        while self.next_seq() > seq.max(self.first) {
            let b = self.blocks.pop().expect("a block");
            self.at.remove(&b.header.root());
            self.crossings.remove(&b.seq);
            let _ = std::fs::remove_file(self.file(b.seq));
        }
        self.proved = self.proved.min(self.next_seq());
    }

    /// Let go of the blocks beside the chain that do not go on from its last locked or certified block, and of those of a number whose certified block is another one, with
    /// what goes on from them: the certified block itself may not be here yet, and until it is this node holds none in its place.
    fn prune(&mut self) {
        let floor = self.floor();
        let mut order: Vec<(u64, Root)> = self.side.iter().map(|(r, b)| (b.seq, *r)).collect();
        order.sort_unstable();
        self.branches = Branches::default();
        for (seq, root) in order {
            let b = &self.side[&root];
            let parent = b.parent;
            let goes_on = seq >= floor && !self.against(b) && (self.side.contains_key(&parent) || self.at.get(&parent).is_some_and(|s| *s + 1 >= floor) || floor == 0 && parent == self.origin);
            if goes_on {
                self.index_side(root);
            } else {
                self.side.remove(&root);
                let _ = std::fs::remove_file(self.side_file(&root));
            }
        }
        let doubt = std::mem::take(&mut self.doubt);
        self.doubt = doubt.into_iter().filter(|r| self.any(r).is_some_and(|b| b.seq >= floor)).collect();
        // A block that is locked or certified is its batch's.
        let unnamed = std::mem::take(&mut self.unnamed);
        self.unnamed = unnamed.into_iter().filter(|r| self.any(r).is_some_and(|b| b.seq >= floor)).collect();
        if self.polka.as_ref().is_some_and(|p| !self.has(&p.1)) {
            self.polka = None;
        }
        self.stirred = true;
    }

    /// The proofs of the last blocks are kept for whoever comes late, and those of the blocks that are not final, whose batches everybody still has to take one after another. So are those from
    /// the block before the last lock that begins with a final one: who begins there sees which number is voted on.
    fn drop_proofs(&mut self) -> Result<(), String> {
        let begin = self.begin().unwrap_or(0);
        while self.proved < self.done.min(self.next_seq().saturating_sub(PROVED)).min(begin) {
            if let Some(b) = self.block(self.proved) {
                self.write(&self.file(self.proved), &b.to_bytes())?;
            }
            self.proved += 1;
        }
        while self.locks.len() > KEPT && self.locks.first_key_value().is_some_and(|l| *l.0 < self.proved) {
            let (to, _) = self.locks.pop_first().expect("a lock");
            let _ = std::fs::remove_file(self.lock_file(to));
        }
        Ok(())
    }

    /// The last certified block after which a lock begins.
    fn begin(&self) -> Option<u64> {
        self.locks.values().rev().filter_map(|l| l.from.checked_sub(1)).find(|s| self.block(*s).is_some_and(|b| self.is_certified(b)))
    }

    /// Begin again at `b`, which a quorum of the stake certified and this node has checked that: the blocks between its own last one and `b` have no proofs any more, and
    /// nobody can show them. The certificate names all of its header, so its history too.
    pub fn anchor(&mut self, b: Block) -> Result<(), String> {
        if b.seq <= self.next_seq() || !b.available() || b.fast_view.is_some() && !self.two_gear {
            return Err("not a later block with its proof".into());
        }
        if self.certified.get(&b.seq) != Some(&self.signed_digest(&b)) {
            return Err("a block that this node has no certificate of".into());
        }
        if !self.is_signed(&b) || b.header.ledger != self.body_of(&b) {
            return Err("no producer's signature".into());
        }
        self.write(&self.file(b.seq), &b.to_bytes())?;
        self.write(&self.dir.join("first"), &b.seq.to_le_bytes())?;
        self.told_from(b);
        Ok(())
    }

    /// Begin at `b` without its proof: [`Self::anchor`] for tests.
    #[doc(hidden)]
    pub fn told_from(&mut self, b: Block) {
        (self.first, self.seen, self.ends, self.sure, self.proved, self.polka) = (b.seq, b.seq + 1, false, b.seq + 1, b.seq, None);
        self.blocks.clear();
        self.at.clear();
        self.crossings.clear();
        self.locks.clear();
        self.push(b);
        self.prune();
    }

    /// The number of the first block this node has.
    pub fn first(&self) -> u64 {
        self.first
    }

    /// Whether this node checked the proof that the slot of `b`, a block it holds, was won. It takes no block without that but the one it began at ([`Self::anchor`]), which it took on
    /// the certificate of the stake.
    pub fn has_checked(&self, b: &Block) -> bool {
        b.fast_view.is_none() && (self.first == 0 || b.seq > self.first)
    }

    /// The first block whose proof this node still has.
    pub fn proved_from(&self) -> u64 {
        self.proved
    }

    /// The chain this node holds, without the proofs.
    pub fn blocks(&self) -> &[Block] {
        &self.blocks
    }

    pub(super) fn producer_keys(&self) -> &[[u8; 32]] {
        &self.keys
    }

    pub(super) fn position(&self, key: &[u8; 32]) -> Option<usize> {
        self.positions.get(key).copied()
    }

    pub fn is_producer(&self, key: &[u8; 32]) -> bool {
        self.positions.contains_key(key)
    }

    fn body_of(&self, b: &Block) -> Root {
        body(&self.instance, b.seq, &b.batch, &b.producer, &b.parent, b.pair)
    }

    /// Whether `b` is a block after `p`: all but its proof, and what its batch may have.
    fn follows(&self, p: &Place, b: &Block) -> Result<(), String> {
        self.goes_after(p, b)?;
        if !self.is_signed(b) {
            return Err("no producer's signature".into());
        }
        Ok(())
    }

    fn unhold_fast(&mut self) -> Result<(), String> {
        let seq = self.seen;
        for b in &self.blocks[(seq - self.first) as usize..] {
            self.moved(self.file(b.seq), self.side_file(&b.header.root()))?;
        }
        self.beside_from(seq);
        self.reindex_side();
        Ok(())
    }

    /// The same of a block that nobody signed.
    fn goes_after(&self, p: &Place, b: &Block) -> Result<(), String> {
        let s = &b.header.summary;
        let parent = p.header.root();
        if b.seq != p.seq || b.parent != parent || b.header.ledger != self.body_of(b) {
            return Err("a block of another batch".into());
        }
        let of = samasika::Block { slot: s.global_slot, vrf_out: s.last_vrf_out, parent_hash: parent, parent_stakes: self.taken_in(&p.header.summary, s.global_slot)? };
        let expected = match b.fast_view {
            Some(view) => {
                if !self.two_gear || b.proof.is_some() || view >= MAX_VIEWS {
                    return Err("unexpected scheduled proposal".into());
                }
                fast_summary(&self.instance, &p.header, b.seq, of.slot, view, of.parent_stakes)
            }
            None => p.header.summary.step(&SSQ, &of),
        };
        if expected != Some(*s) {
            return Err("a header that does not follow from the one before".into());
        }
        Ok(())
    }

    /// Whether `b`, which nobody signed ([`Making::won`]), shows that its producer won a slot of these days for the block that comes next on the chain this node holds.
    pub fn is_won(&self, b: &Block, l1_slot: u64) -> Result<(), String> {
        /// Slots after which nobody begins a block any more.
        const LATE: u64 = 32;
        let (now, latest) = (self.slot(l1_slot).unwrap_or(0), self.latest(l1_slot)?);
        if b.fast_view.is_some() || b.seq != self.next_seq() || b.parent != self.tip().root() || !self.is_producer(&b.producer) {
            return Err("a slot for another block than the next".into());
        }
        if b.slot() > latest || b.slot() + LATE < now {
            return Err("a slot that is over, or still to come".into());
        }
        self.goes_after(&self.place(&b.parent).ok_or("a block apart")?, b)?;
        self.proved(self.tip(), b)
    }

    fn proved(&self, parent: &Header, b: &Block) -> Result<(), String> {
        if let Some(view) = b.fast_view {
            let epoch = drawn_with(epoch_of(parent.summary.global_slot));
            let scheduled = |w: &Weights| self.leader(w, b.seq, view) == Some(b.producer);
            // A lock may predate a conviction. Recheck today's table for
            // a new vote, just as lock_by checks the historical quorum.
            return self.voters.get(&epoch).into_iter().chain(self.were.get(&epoch).into_iter().flatten())
                .any(scheduled).then_some(()).ok_or_else(|| "not the scheduled producer".into());
        }
        let p = b.proof.as_ref().ok_or("a block without its proof")?;
        // What the proof leaves to its reader, `follows` has checked: the batch in the ledger's place, and the stakes an epoch takes in.
        p.verify(parent, &b.header, self.profile).map(|_| ()).map_err(|e| format!("the proof of a slot that was won: {e:?}"))
    }

    /// The last slot that somebody may have seen begin, by what this node saw of L1.
    fn latest(&self, l1_slot: u64) -> Result<u64, String> {
        Ok(self.slot(l1_slot + BEHIND).ok_or("this node has not seen L1's clock")?)
    }

    /// Another node shows a block. It is kept with its proof if it goes on from the last locked block or from one that does, and the chain this node holds is chosen again. Never one
    /// against a lock that this node saw, and never one beside a block that this node has the certificate of, however much better that chain is.
    pub fn consider(&mut self, b: &Block, l1_slot: u64) -> Result<Verdict, String> {
        self.add(b, l1_slot, true)
    }

    fn add(&mut self, b: &Block, l1_slot: u64, proved: bool) -> Result<Verdict, String> {
        let (latest, root) = (self.latest(l1_slot)?, b.header.root());
        if self.has(&root) || b.seq < self.first {
            return Ok(Verdict::Known);
        }
        if b.slot() > latest {
            return Err("a block of a slot to come".into());
        }
        let floor = self.floor();
        if self.against(b) || b.seq < self.sure {
            return Err("a chain without a block that the stake certified".into());
        }
        if b.seq < floor {
            return Err(format!("another chain, against the lock this node saw at {}", b.seq));
        }
        let Some(p) = self.place(&b.parent) else { return Ok(Verdict::Apart) };
        self.follows(&p, b)?;
        let empty = self.is_empty(&p, b);
        if b.fast_view.is_some() && empty {
            return Err("empty scheduled block".into());
        }
        if self.any(&b.parent).is_some_and(|prev| prev.fast_view.is_some() && prev.seq >= floor) {
            return Ok(Verdict::Early);
        }
        if !empty && b.seq > floor {
            return Ok(Verdict::Early);
        }
        // A batch names one block, and this node has seen which.
        if !empty && self.of_batch(&b.batch).is_some() {
            return Err("a block with the batch of another block".into());
        }
        if proved {
            self.proved(&p.header, b)?;
            self.write(&self.side_file(&root), &b.to_bytes())?;
        }
        self.side.insert(root, b.unproved());
        if !empty {
            self.unnamed.insert(root);
            if self.checks {
                self.doubt.insert(root);
            }
        }
        self.index_side(root);
        self.stirred = true;
        self.choose(l1_slot)?;
        Ok(if self.at.contains_key(&root) { Verdict::Taken } else { Verdict::Worse })
    }

    fn is_signed(&self, b: &Block) -> bool {
        self.is_producer(&b.producer) && signed_by(&b.producer, &signed_block(&self.instance, &b.header).to_bytes(), &b.signature)
    }

    /// Another block of the slot and producer of `b`: then that one has signed two.
    pub fn twice(&self, b: &Block) -> Option<&Block> {
        if !self.is_signed(b) {
            return None;
        }
        let same = |x: &&Block| (x.slot(), x.producer) == (b.slot(), b.producer) && x.header != b.header;
        // The slots of a chain ascend.
        let i = self.blocks.partition_point(|x| x.slot() < b.slot());
        self.branches.signed.range((b.slot(), b.producer, [0; 4])..)
            .take_while(|(s, k, _)| (*s, *k) == (b.slot(), b.producer))
            .map(|(_, _, r)| &self.side[r])
            .find(same)
            .or_else(|| self.blocks.get(i).filter(same))
    }

    /// The blocks whose batch this node has not checked. Before that it holds no chain with one.
    pub fn doubts(&self) -> Vec<Block> {
        self.doubt.iter().filter_map(|r| self.any(r).cloned()).collect()
    }

    /// Re-doubt unlocked non-empty blocks that have not earned a polka when L1
    /// convictions change the voting stake table (`sights`), moving unlocked
    /// blocks above the locked/polka prefix back to `side` (preserving their
    /// on-disk lottery proof files via `moved` + `beside_from`) so
    /// `check_bodies` re-validates them under the new stake weights.
    pub(super) fn redoubt_unlocked(&mut self) -> Result<(), String> {
        if !self.checks {
            return Ok(());
        }
        let floor = self.floor();
        let keep_polka = self.polka.as_ref().map(|(_, r)| *r);
        let keep_main = keep_polka.and_then(|r| self.at.get(&r).copied()).map(|s| s + 1).unwrap_or(floor);
        let mut moved = false;
        let from = keep_main.max(self.first);
        if self.next_seq() > from {
            for b in &self.blocks[(from - self.first) as usize..] {
                self.moved(self.file(b.seq), self.side_file(&b.header.root()))?;
            }
            self.beside_from(from);
            self.proved = self.proved.min(self.next_seq());
            moved = true;
        }
        let mut to_doubt = vec![];
        for (&root, b) in &self.side {
            if b.seq >= floor && !self.on_polka_path(&root) {
                let empty = self.place(&b.parent).is_some_and(|p| self.is_empty(&p, b));
                if !empty {
                    to_doubt.push(root);
                }
            }
        }
        if !to_doubt.is_empty() {
            self.doubt.extend(to_doubt);
            moved = true;
        }
        if moved {
            self.reindex_side();
            self.stirred = true;
        }
        Ok(())
    }

    /// This node has read the batch of the block with the root `root`, and it names that block: a lock or a quorum's prevotes for the batch are of this block. Whether that is new. The block may be in doubt still.
    pub fn name(&mut self, root: &Root) -> bool {
        let new = self.unnamed.remove(root);
        self.stirred |= new;
        new
    }

    /// The batch of the block with the root `root` is one that the members may vote for, and so it is that block's.
    pub fn vouch(&mut self, root: &Root) {
        self.stirred |= self.unnamed.remove(root);
        if self.doubt.remove(root) {
            self.stirred = true;
            if self.branches.tips.contains(root) {
                self.index_path(*root);
            } else if self.side.contains_key(root) {
                self.reindex_side();
            }
        }
    }

    /// How many blocks this node knows for number `seq`.
    pub fn of_number(&self, seq: u64) -> usize {
        self.branches.counts.get(&seq).copied().unwrap_or(0) + usize::from(self.block(seq).is_some())
    }

    // Parent summaries precede children, both at insertion and after a reorg.
    fn index_path(&mut self, root: Root) {
        let b = &self.side[&root];
        let parent = self.branches.paths.get(&b.parent);
        let fork = parent.map_or(b.seq, |p| p.fork);
        let good = match parent {
            Some(p) if p.good != Some(b.parent) => p.good,
            _ if self.doubt.contains(&root) => parent.map(|_| b.parent),
            _ => Some(root),
        };
        let previous = self.place(&b.parent).expect("a side block follows a known header");
        let crossing = if previous.header.summary.passes(&SSQ, b.slot()) {
            Some(root)
        } else {
            parent.and_then(|p| p.crossing)
        };
        self.branches.paths.insert(root, Branch { fork, good, crossing });
    }

    fn index_side(&mut self, root: Root) {
        self.index_path(root);
        let b = &self.side[&root];
        self.branches.tips.remove(&b.parent);
        self.branches.tips.insert(root);
        self.branches.signed.insert((b.slot(), b.producer, root));
        *self.branches.counts.entry(b.seq).or_default() += 1;
    }

    fn reindex_side(&mut self) {
        self.branches = Branches::default();
        let mut order: Vec<_> = self.side.iter().map(|(r, b)| (b.seq, *r)).collect();
        order.sort_unstable();
        for (_, root) in order {
            self.index_side(root);
        }
    }

    // An earlier clock can exclude a suffix. Restart at the last vouched
    // block and skip only the future suffix, never the eligible prefix.
    fn candidate(&self, end: &Root, latest: u64) -> Option<Root> {
        let mut root = self.branches.paths.get(end)?.good?;
        while self.side.get(&root)?.slot() > latest {
            root = self.side[&root].parent;
        }
        Some(root)
    }

    /// From the chain this node holds to the block `root`: the number of the first block that is not on it, and the blocks from there on.
    fn branch(&self, root: &Root) -> Option<(u64, Vec<Root>)> {
        let (mut at, mut path) = (*root, vec![]);
        while let Some(b) = self.side.get(&at) {
            path.push(at);
            at = b.parent;
        }
        path.reverse();
        let fork = match self.at.get(&at) {
            Some(s) => s + 1,
            None if self.first == 0 && at == self.origin => 0,
            None => return None,
        };
        Some((fork, path))
    }

    /// Hold the best of the chains this node has seen. Whether it holds another tip now.
    pub fn choose(&mut self, l1_slot: u64) -> Result<bool, String> {
        if !std::mem::take(&mut self.stirred) {
            return Ok(false);
        }
        let (latest, was) = (self.latest(l1_slot).inspect_err(|_| self.stirred = true)?, self.tip().root());
        let now = self.slot(l1_slot).unwrap_or(0) + 1;
        // Snapshot the same ordered tips even if holding one changes the
        // fork point (or removes the side path) of a later candidate.
        let ends: Vec<_> = self.branches.tips.iter().copied().collect();
        for end in ends {
            let Some(root) = self.candidate(&end, latest) else { continue };
            if self.beats(root, now) {
                self.hold(&root)?;
            }
        }
        Ok(self.tip().root() != was)
    }

    fn beats(&self, root: Root, now: u64) -> bool {
        // Only a checked precommit lock (lock_by) or final statement
        // (certify, or a statement received before this block) promotes it.
        if self.side[&root].fast_view.is_some() {
            return self.is_certified(&self.side[&root]);
        }
        let Branch { fork, mut crossing, .. } = self.branches.paths[&root];
        if fork == self.next_seq() {
            return true;
        }
        if let Some((_, preferred)) = self.polka.as_ref().filter(|(_, r)| self.any(r).is_some_and(|b| b.fast_view.is_none())) {
            // A successful prefer() puts the prevoted block on our chain.
            // After an interrupted switch it may still be on a side path.
            let included = match self.at.get(preferred) {
                Some(seq) => *seq < fork,
                None => self.branch(&root).is_some_and(|(_, path)| path.contains(preferred)),
            };
            if !included {
                return false;
            }
        }
        let theirs = Tip { summary: self.side[&root].header.summary, hash: root };
        let ours = Tip::from(self.tip());
        if short_range(&SSQ, now, &theirs, &ours) {
            return better_chain(&SSQ, now, &theirs, &ours);
        }
        // Jump between crossings. A long fork must still open the full
        // suffix of both record digests and pass better_with's checks.
        let mut right = vec![];
        while let Some(r) = crossing {
            let parent = self.side[&r].parent;
            let header = self.place(&parent).expect("a known predecessor").header;
            right.push(header.summary.record(parent));
            crossing = self.branches.paths.get(&parent).and_then(|p| p.crossing);
        }
        right.reverse();
        self.cert_from_records(fork, right).is_ok_and(|c| better_with(&SSQ, now, &theirs, &ours, &c.swap()))
    }

    /// Hold the chain that ends with the block `root` beside the one this node holds. What it held from the fork on is beside it then, but where that chain has a block
    /// that this node had the certificate of before the block: then nothing is kept that does not go on from it.
    fn hold(&mut self, root: &Root) -> Result<(), String> {
        if self.at.contains_key(root) {
            return Ok(());
        }
        let floor = self.floor();
        let (fork, path) = self.branch(root).ok_or("a block apart")?;
        for b in &self.blocks[(fork - self.first) as usize..] {
            self.moved(self.file(b.seq), self.side_file(&b.header.root()))?;
        }
        for r in &path {
            self.moved(self.side_file(r), self.file(self.side[r].seq))?;
        }
        let extends = fork == self.next_seq() && path.len() == 1 && self.branches.tips.contains(root);
        self.beside_from(fork);
        for r in &path {
            let b = self.side.remove(r).expect("a block of the path");
            self.push(b);
        }
        if extends {
            // The new leaf used to point straight at the held tip. No
            // other side ancestry changed, even if many forks remain.
            let b = self.blocks.last().expect("a new tip");
            self.branches.tips.remove(root);
            self.branches.paths.remove(root);
            self.branches.signed.remove(&(b.slot(), b.producer, *root));
            let count = self.branches.counts.get_mut(&b.seq).expect("indexed side block");
            *count -= 1;
            if *count == 0 {
                self.branches.counts.remove(&b.seq);
            }
        } else {
            self.reindex_side();
        }
        if self.floor() > floor {
            self.prune();
        }
        Ok(())
    }

    fn moved(&self, from: PathBuf, to: PathBuf) -> Result<(), String> {
        match std::fs::rename(&from, &to) {
            // One without a proof, of a test.
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
            r => r.map_err(|e| format!("{}: {e}", self.dir.display())),
        }
    }

    /// The blocks of the chain this node holds from number `seq` on are beside it. Whoever calls this has moved their files, and makes the index of the blocks beside the chain after it.
    fn beside_from(&mut self, seq: u64) {
        for b in self.blocks.split_off((seq - self.first) as usize) {
            let r = b.header.root();
            self.at.remove(&r);
            self.crossings.remove(&b.seq);
            self.side.insert(r, b);
        }
    }

    /// Whether `b`, which goes on from `p`, has nothing in it. Its batch is a function of its header then ([`empty`]): it is that batch's block, and no other is.
    fn is_empty(&self, p: &Place, b: &Block) -> bool {
        let (batch, public) = self.nothing(b.seq, p.batch, p.pair, &b.producer, b.slot());
        (b.batch, b.public, b.pair) == (batch.root(), PublicPart::digest(&public), p.pair)
    }

    // --- For the others ---

    /// Some blocks of the chain that ends with `root`, the last ones closer together: who gets them finds the last that it has too.
    pub fn have(&self, root: &Root) -> Vec<Root> {
        let (fork, path) = self.branch(root).unwrap_or((self.next_seq(), vec![]));
        let from = self.floor().saturating_sub(1).max(self.first);
        let all = path.iter().rev().copied().chain((from..fork).rev().filter_map(|s| self.block(s)).map(|b| b.header.root()));
        // Where they are is counted from the end: 0, 1, 2, 4, 8 and so on.
        let (mut out, mut last) = (vec![], None);
        for (i, r) in all.enumerate() {
            if i.is_power_of_two() || i == 0 {
                out.push(r);
            }
            last = Some(r);
        }
        out.extend(last.filter(|l| out.last() != Some(l)));
        out
    }

    /// What a node lacks that is voting on number `from` and has the blocks `have`: the next blocks of this node's chain, `most` of them, and the locks up to the last one. `true`:
    /// nobody can show it the blocks before these any more, so it has to begin at the first.
    pub fn show(&self, from: u64, have: &[Root], most: usize) -> (Vec<Block>, Vec<Vec<u8>>, bool) {
        let shared = have.iter().filter_map(|r| self.at.get(r)).max().map(|s| s + 1);
        let mut first = shared.unwrap_or(from.min(self.next_seq()));
        let gone = first < self.proved || first < self.first;
        if gone {
            // It could not say which number is voted on if it began at another.
            let Some(b) = self.begin().filter(|b| *b >= self.proved && *b > first) else { return (vec![], vec![], false) };
            first = b;
        }
        // The byte limit keeps large lottery proofs out of repeated replies. Scheduled
        // blocks are small, but each lock below carries a quorum of signatures. The
        // first lock can promote a block whose batch the reader already has, so send
        // the next candidate too. Its successors must wait for its batch (Chain::add).
        let (mut blocks, mut bytes, mut full) = (vec![], 0, false);
        for s in (first..self.next_seq()).take(most) {
            let Some((b, n)) = std::fs::read(self.file(s)).ok().and_then(|x| Some((Block::from_bytes(&x)?, x.len()))).filter(|x| x.0.available()) else { break };
            let empty = self.empty_at(s).is_some();
            if !empty && full && bytes + n > ANSWER {
                break;
            }
            let stop = full && b.fast_view.is_some();
            (bytes, full) = (bytes + n, full || !empty);
            blocks.push(b);
            if stop {
                break;
            }
        }
        let to = blocks.last().map_or(first, |b| b.seq + 1);
        let since = if gone { first + 1 } else { from };
        let locks = self.locks.range(since..to.max(since)).map(|l| l.1.cert.clone()).take(most).collect();
        (blocks, locks, gone)
    }

    // --- Where two chains parted ---

    /// The records the blocks add after the header `parent` (Lean `recordsFrom`): the header before each block that is in a later sub-window.
    fn records<'a>(parent: &Header, blocks: impl IntoIterator<Item = &'a Block>) -> Vec<Record> {
        let (mut at, mut out) = (*parent, vec![]);
        for b in blocks {
            if at.summary.passes(&SSQ, b.slot()) {
                out.push(at.summary.record(at.root()));
            }
            at = b.header;
        }
        out
    }

    /// What shows where this chain and `new` part, `new` going on from this chain's block before number `seq` (Lean `ForkCert`, this chain's records on
    /// the left): the last records both have, with the digest of the ones before them, and each chain's records after those. A node has them in the
    /// headers it kept, 48 bytes of each that begins a sub-window. One that began at a later block ([`Self::anchor`]) and has no such header before the
    /// fork cannot show a shared record: it is told it by a node that kept its headers.
    pub fn fork_cert<'a>(&self, seq: u64, new: impl IntoIterator<Item = &'a Block>) -> Result<ForkCert, String> {
        let parent = self.header_before(seq)?;
        self.cert_from_records(seq, Self::records(parent, new))
    }

    fn cert_from_records(&self, seq: u64, right: Vec<Record>) -> Result<ForkCert, String> {
        let parent = self.header_before(seq)?;
        let left: Vec<_> = self.crossings.range(seq..).map(|(_, r)| *r).collect();
        // The block before `seq` is recorded by both chains when the next block of each begins a sub-window: what they share goes first.
        let same = left.iter().zip(&right).take_while(|(x, y)| x == y).count();
        let (mut before, mut shared) = (parent.summary.boundaries, left[..same].to_vec());
        // The last block before `seq` that is in a later sub-window than its parent: that parent's record is the last one before those.
        if let Some((&k, &record)) = self.crossings.range(..seq).next_back() {
            before = self.header_before(k)?.summary.boundaries;
            shared.insert(0, record);
        }
        if shared.is_empty() && before != [0; 4] {
            return Err("no boundary record of this node's before the fork".into());
        }
        Ok(ForkCert { before, shared, left: left[same..].to_vec(), right: right[same..].to_vec() })
    }

    /// A block after this chain's tip whose slot nobody has shown to be won: what a test makes a history of. `batch`: the root of its batch and its next pair, where it is not empty.
    #[doc(hidden)]
    pub fn unproved(&self, key: &SigningKey, slot: u64, vrf_out: Root, batch: Option<(Digest, u32)>) -> Option<Block> {
        let (at, producer) = (self.tip(), key.verifying_key().to_bytes());
        let stakes = self.taken_in(&at.summary, slot).ok()?;
        let parent = at.root();
        let summary = at.summary.step(&SSQ, &samasika::Block { slot, vrf_out, parent_hash: parent, parent_stakes: stakes })?;
        let (seq, (nothing, public)) = (self.next_seq(), self.next_empty(&producer, slot)?);
        let (batch, pair) = batch.unwrap_or((nothing.root(), nothing.pair));
        let header = Header { summary, ledger: body(&self.instance, seq, &batch, &producer, &parent, pair) };
        let signature = key.sign(&signed_block(&self.instance, &header).to_bytes()).to_bytes();
        Some(Block { seq, batch, public: PublicPart::digest(&public), producer, parent, pair, header, proof: None, fast_view: None, signature })
    }

    /// Another block for the slot of `b`, after the same block, with the batch `batch`, its next pair and its public part's digest. Its proof is that of `b`, and of nothing here.
    #[doc(hidden)]
    pub fn rival(&self, key: &SigningKey, b: &Block, (batch, pair, public): (Digest, u32, Digest)) -> Block {
        let header = Header { ledger: body(&self.instance, b.seq, &batch, &b.producer, &b.parent, pair), ..b.header };
        Block { batch, pair, public, signature: key.sign(&signed_block(&self.instance, &header).to_bytes()).to_bytes(), header, ..b.clone() }
    }

    /// Hear of a block as [`Self::consider`] does, without its proof.
    #[doc(hidden)]
    pub fn told(&mut self, b: &Block, l1_slot: u64) -> Result<Verdict, String> {
        self.add(b, l1_slot, false)
    }

    #[cfg(test)]
    pub(super) fn keep_side(&self, b: &Block) -> Result<(), String> {
        self.write(&self.side_file(&b.header.root()), &b.to_bytes())
    }

    /// The chain up to its tip is locked, by votes that nobody shows.
    #[doc(hidden)]
    pub fn lock_all(&mut self) {
        self.locked_to(self.next_seq() - 1).expect("nothing is written");
    }

    fn signed_file(&self) -> PathBuf {
        self.dir.join("signed")
    }

    /// This producer is about to sign a block of `slot`. It is on the disk by itself, whatever the log lets go of: also with an L1 that is behind after a
    /// restart, it draws in no slot up to this one again.
    pub fn signs(&mut self, slot: u64) -> Result<(), String> {
        self.reserve_proposal(slot, None)
    }

    // Keep the last fast turn through intervening lottery signatures. The
    // proposal and the slot share a single durable replace, before signing.
    fn reserve_proposal(&mut self, slot: u64, turn: Option<(u64, u32)>) -> Result<(), String> {
        let (last, prior) = self.signed_position()?;
        if last.is_some_and(|was| slot <= was) {
            return Err("already signed this or a later slot".into());
        }
        if turn.is_some_and(|at| prior.is_some_and(|was| at <= was)) {
            return Err("already proposed in this or a later view".into());
        }
        let mut w = BinWriter::new();
        w.u64(slot);
        if let Some((seq, view)) = turn.or(prior) {
            w.fixed(b"BFT1");
            w.u64(seq);
            w.u32(view);
        }
        let (new, to) = (self.dir.join("new-signed"), self.signed_file());
        let r = replace(&to, &new, &w.finish()).map_err(|e| format!("{}: {e}", to.display()));
        self.trouble = r.as_ref().err().cloned();
        r
    }

    /// The last slot this producer signed a block of.
    pub fn signed(&self) -> Result<Option<u64>, String> {
        Ok(self.signed_position()?.0)
    }

    pub(super) fn signed_position(&self) -> Result<(Option<u64>, Option<(u64, u32)>), String> {
        let bytes = match std::fs::read(self.signed_file()) {
            Ok(b) => b,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok((None, None)),
            Err(e) => return Err(format!("{}: {e}", self.signed_file().display())),
        };
        let mut r = BinReader::new(&bytes);
        (|| {
            let slot = r.u64()?;
            // A lottery-only producer has always stored just the slot.
            let turn = if r.is_empty() {
                None
            } else {
                if r.fixed::<4>()? != *b"BFT1" { return None; }
                Some((r.u64()?, r.u32()?))
            };
            r.is_empty().then_some((Some(slot), turn))
        })().ok_or_else(|| format!("{}: invalid signed slot record", self.signed_file().display()))
    }

    /// Draw in the slots since the last draw, up to the one that L1's clock is in: the first that is won. Each is drawn once.
    pub fn draw(&self, by: &mut Draws, l1_slot: u64) -> Option<Win> {
        let now = self.slot(l1_slot)?;
        if self.blocks.last().is_some_and(|b| b.fast_view.is_some() && b.seq >= self.floor()) {
            return None;
        }
        let tip = &self.tip().summary;
        let from = by.drawn.map_or(0, |d| d + 1).max(tip.global_slot + 1).max(now.saturating_sub(BACK));
        for slot in from..=now {
            // A block of an epoch whose beginning on L1 this node has not read would have the wrong stakes in it.
            self.taken_in(tip, slot).ok()?;
            let (_, stakes) = tip.drawn_with(&SSQ, slot);
            let table = &self.tables.values().rev().find(|t| t.commitment == stakes)?.of;
            by.drawn = Some(slot);
            // Anybody may stake under this key as well. The output is the key's, so the place with the most stake wins wherever another does (Lean `threshold_mono`).
            let place = table.iter().filter(|p| p.1 == by.key).max_by_key(|p| p.2).map(|p| p.0);
            if let Some(win) = place.and_then(|p| draw(&SSQ, &by.secret, table, p, tip, slot)) {
                return Some(win);
            }
        }
        None
    }

    /// The block of `win` for the blind batch with root `batch`, whose public part has the digest `public`; still to be proved. `pair` is for the orders of the next.
    pub fn make(&self, win: Win, (batch, public, pair): (Digest, Digest, u32), producer: &[u8; 32]) -> Result<Making, String> {
        let (seq, parent) = (self.next_seq(), *self.tip());
        let ledger = body(&self.instance, seq, &batch, producer, &parent.root(), pair);
        let stakes = self.taken_in(&parent.summary, win.slot)?;
        let header = win.header(&SSQ, &parent, ledger, stakes).ok_or("a slot that is not after the last block's")?;
        Ok(Making { seq, batch, public, pair, win, parent, ledger, stakes, header, profile: self.profile })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    mod samasika_properties;

    const HERE: [u8; 32] = [7; 32];

    fn key(n: u8) -> SigningKey {
        SigningKey::from_bytes(&[n; 32])
    }

    /// A network of producers, each with the key of its blocks, the one of its draws, and its stake.
    fn chain(dir: &Path, of: &[(u8, u8, u64)]) -> Chain {
        let entry = |(signs, draws, stake): &(u8, u8, u64)| ProducerEntry {
            ed25519_pubkey_hex: hex::encode(key(*signs).verifying_key().to_bytes()), vrf_pubkey_hex: vrf_pubkey_hex(&vrf_secret(&key(*draws))), stake: *stake, endpoint: String::new(),
        };
        let of = ProducersConfig { seed_hex: "05".repeat(32), list: of.iter().map(entry).collect() };
        let mut c = Chain::open(&of, (HERE, 0), BinZkProfile::Everyday80, dir.into()).unwrap();
        c.set_clock(0, 1);
        c
    }

    #[test]
    fn indexed_weights_match_table_scans_and_first_producer_positions() {
        use crate::l1::Voter;
        let voters = vec![
            Voter { key: [1; 32], weights: vec![(2, 0), (1, 2), (2, 5), (2, 8)] },
            Voter { key: [2; 32], weights: vec![(1, 3), (2, 0)] },
            Voter { key: [1; 32], weights: vec![(1, 7)] },
        ];
        let indexed = voter_weights(&voters);
        for epoch in 0..4 {
            let old: BTreeMap<_, _> = voters.iter().filter_map(|v| Some((v.key, v.weights.iter().find(|w| w.0 == epoch && w.1 > 0)?.1))).collect();
            assert_eq!(indexed.get(&epoch).cloned().unwrap_or_default(), old);
        }
        let dir = tempfile::tempdir().unwrap();
        let c = chain(dir.path(), &[(1, 2, 3), (2, 3, 4), (1, 4, 5)]);
        assert_eq!(c.producers.keys().unwrap(), c.producer_keys());
        assert_eq!(c.position(&c.producer_keys()[2]), Some(0));
        assert!(!c.is_producer(&[0; 32]));
        let b = c.unproved(&key(1), 1, [1; 4], None).unwrap();
        assert_eq!(b.unproved().to_bytes(), b.to_bytes());
    }

    fn grow(c: &mut Chain, by: u8, slots: impl IntoIterator<Item = u64>) {
        for slot in slots {
            let b = c.unproved(&key(by), slot, [slot, 9, 9, 9], None).unwrap();
            c.told(&b, slot).unwrap();
        }
    }

    // Compare the index with the original ordered tip scan, ancestry walk
    // and record construction, including the prefix kept at an older clock.
    fn check_branches(c: &Chain) {
        let parents: BTreeSet<_> = c.side.values().map(|b| b.parent).collect();
        let ends: BTreeSet<_> = c.side.keys().filter(|r| !parents.contains(*r)).copied().collect();
        assert_eq!(c.branches.tips, ends);
        assert_eq!(c.branches.paths.len(), c.side.len());
        assert_eq!(c.branches.signed.len(), c.side.len());
        let records = Chain::records(&c.genesis, c.blocks());
        assert_eq!(c.crossings.values().copied().collect::<Vec<_>>(), records);
        for (r, b) in &c.side {
            assert!(c.branches.signed.contains(&(b.slot(), b.producer, *r)));
            assert_eq!(c.of_number(b.seq), c.side.values().filter(|x| x.seq == b.seq).count() + usize::from(c.block(b.seq).is_some()));
        }
        for end in ends {
            let (fork, path) = c.branch(&end).unwrap();
            for latest in [0, 3 * SSQ.sub_window_slots + 10, u64::MAX] {
                let good: Vec<_> = path.iter().take_while(|r| !c.doubt.contains(*r) && c.side[*r].slot() <= latest).copied().collect();
                assert_eq!(c.candidate(&end, latest), good.last().copied());
                let Some(&root) = good.last() else { continue };
                assert_eq!(c.branches.paths[&root].fork, fork);
                let (theirs, ours) = (Tip::from(&c.side[&root].header), Tip::from(c.tip()));
                for now in [12 * SSQ.sub_window_slots, 2 * SSQ.slots_per_epoch] {
                    let excludes = c.polka.as_ref().is_some_and(|p| !good.contains(&p.1) && c.at.get(&p.1).is_none_or(|s| *s >= fork));
                    let wins = if short_range(&SSQ, now, &theirs, &ours) {
                        better_chain(&SSQ, now, &theirs, &ours)
                    } else {
                        c.fork_cert(fork, good.iter().map(|r| &c.side[r])).is_ok_and(|cert| better_with(&SSQ, now, &theirs, &ours, &cert.swap()))
                    };
                    assert_eq!(c.beats(root, now), fork == c.next_seq() || (!excludes && wins));
                }
            }
        }
    }

    #[test]
    fn side_tips_follow_the_walk_through_doubt_polka_reorg_and_pruning() {
        use blind_seq::{Ballot, Round, Seal};
        let dir = tempfile::tempdir().unwrap();
        let open = |name: &str| chain(&dir.path().join(name), &[(1, 1, 80), (2, 2, 20)]);
        let (mut c, mut other) = (open("held"), open("other"));
        let step = SSQ.sub_window_slots;
        grow(&mut c, 1, (1..=4).map(|i| step * i + 1));
        let first = other.unproved(&key(2), step + 2, [3; 4], Some(([3; 50], 0))).unwrap();
        other.told(&first, step + 2).unwrap();
        grow(&mut other, 2, (2..=8).map(|i| step * i + 2));
        c.checks = true;
        for b in other.blocks() {
            assert_eq!(c.told(b, 12 * step), Ok(Verdict::Worse));
            check_branches(&c);
        }
        let duplicate = c.rival(&key(2), &first, ([4; 50], 0, [5; 50]));
        assert_eq!(c.twice(&duplicate).unwrap().header, first.header);
        c.vouch(&first.header.root());
        check_branches(&c);
        let long = 2 * SSQ.slots_per_epoch;
        let end = other.tip().root();
        assert!(c.beats(end, long));
        // A stronger candidate still needs a certificate that opens both
        // histories. A damaged record on the held side must prevent a win.
        let k = *c.crossings.last_key_value().unwrap().0;
        c.crossings.get_mut(&k).unwrap().length ^= 1;
        assert!(!c.beats(end, long));
        c.crossings.get_mut(&k).unwrap().length ^= 1;
        let polka = |round, batch| BlindCert {
            ballot: Ballot { lane: Round { instance: HERE, epoch: 0, seq: 0, round }, phase: Phase::Prevote, batch },
            votes: vec![], seal: Seal::Signed(vec![]),
        };
        assert!(c.prefer(&polka(1, c.blocks()[0].batch)).unwrap());
        assert!(!c.choose(12 * step).unwrap());
        check_branches(&c);
        assert!(c.prefer(&polka(2, first.batch)).unwrap());
        check_branches(&c);
        assert!(c.choose(12 * step).unwrap());
        assert_eq!(c.tip().root(), end);
        check_branches(&c);
        grow(&mut c, 2, [10 * step]);
        check_branches(&c);
        c.lock_all();
        assert!(c.side.is_empty());
        check_branches(&c);
    }

    /// Somebody stakes the least at the first place, under the draw's key of a producer with nearly all the stake. That one wins as often as before.
    #[test]
    fn a_copied_draw_key_takes_nobodys_wins() {
        let wins = |of: &[(u8, u8, u64)]| {
            let dir = tempfile::tempdir().unwrap();
            let (c, mut by) = (chain(dir.path(), of), Draws::new(&key(1)));
            (1..4_000).filter_map(|now| c.draw(&mut by, now)).map(|w| w.slot).collect::<Vec<_>>()
        };
        let (alone, copied) = (wins(&[(2, 2, 1), (1, 1, 999)]), wins(&[(2, 1, 1), (1, 1, 999)]));
        assert!(alone.len() > 50, "one slot in forty: {}", alone.len());
        // The copier's place alone wins one slot in 40,000.
        assert_eq!(alone, copied);
    }

    /// After a stall a producer makes no block that would reach the others when its slot is four slots old.
    #[test]
    fn no_block_is_made_of_a_slot_long_past() {
        let dir = tempfile::tempdir().unwrap();
        let (c, mut late) = (chain(dir.path(), &[(1, 1, 1_000)]), Draws::new(&key(1)));
        let won: Vec<(u64, u64)> = (1..2_000).map(|i| 20 * i).filter_map(|now| Some((c.draw(&mut late, now)?.slot, now))).collect();
        assert!(won.len() > 50 && won.iter().all(|(slot, now)| slot + 2 >= *now), "{won:?}");
    }

    /// The producer has just looked at L1, and another node looked two seconds before and waited for the answer. It takes the block, however long the ledger's slots are, and none of a slot that nobody can have seen.
    #[test]
    fn a_block_is_taken_by_who_saw_l1_before_its_producer() {
        for len in [1, 5, 20] {
            let dir = tempfile::tempdir().unwrap();
            let mut c = chain(dir.path(), &[(1, 1, 1_000)]);
            c.set_clock(0, len);
            let (slot, seen) = (100, 100 * len);
            let b = c.unproved(&key(1), slot, [slot, 9, 9, 9], None).unwrap();
            assert_eq!(c.told(&b, seen - BEHIND - 1), Err("a block of a slot to come".into()), "slots of {len}");
            assert_eq!(c.told(&b, seen - BEHIND), Ok(Verdict::Taken), "slots of {len}");
        }
    }

    /// A node that began at a later block has no record of the chain before it. Of two short branches after that block it takes the longer one all the same.
    #[test]
    fn a_node_that_began_later_changes_between_short_branches() {
        let dir = tempfile::tempdir().unwrap();
        let all = [(1, 1, 80), (2, 2, 20)];
        let mut a = chain(&dir.path().join("a"), &all);
        grow(&mut a, 1, (1..=20).map(|i| 2_000 * i));
        let last = a.blocks().last().unwrap().clone();
        assert!(last.header.summary.boundaries != [0; 4], "there are records before it");
        let mut b = chain(&dir.path().join("b"), &all);
        a.blocks().iter().for_each(|x| assert_eq!(b.told(x, 50_000), Ok(Verdict::Taken)));
        grow(&mut a, 1, [40_040]);
        grow(&mut b, 2, [40_050, 40_090]);
        let mut late = chain(&dir.path().join("late"), &all);
        late.told_from(last);
        assert_eq!(late.told(&a.blocks()[20], 50_000), Ok(Verdict::Taken));
        let rival: Vec<Verdict> = b.blocks()[20..].iter().map(|x| late.told(x, 50_000).unwrap()).collect();
        assert_eq!((rival[1], late.tip().root()), (Verdict::Taken, b.tip().root()));
    }


    /// The stake certifies a block of a number at which this node has two others, one on its chain and one beside it, and the certified one has not reached it. It gives up
    /// its own, and holds neither the other nor what goes on from either in its place, however good that chain is; the certified block is held when it comes (Lean
    /// `certified_stays`).
    #[test]
    fn no_block_beside_the_chain_is_held_in_the_place_of_a_certified_one() {
        let dir = tempfile::tempdir().unwrap();
        let all = [(1, 1, 40), (2, 2, 30), (3, 3, 30)];
        let open = |name: &str| chain(&dir.path().join(name), &all);
        let (mut node, mut a, mut b, mut x) = (open("node"), open("a"), open("b"), open("x"));
        let now = 50_000;
        grow(&mut a, 1, [2_000]);
        let zero = a.blocks()[0].clone();
        for c in [&mut node, &mut b, &mut x] {
            assert_eq!(c.told(&zero, now), Ok(Verdict::Taken));
        }
        // Three blocks of number 1, of three producers, and one more after each of the first two.
        grow(&mut a, 1, [4_000, 6_000]);
        grow(&mut b, 2, [4_010, 6_010]);
        grow(&mut x, 3, [4_020]);
        let certified = x.blocks()[1].clone();
        for other in [&a, &b] {
            assert!(matches!(node.told(&other.blocks()[1], now), Ok(Verdict::Taken | Verdict::Worse)));
        }
        assert_eq!((node.next_seq(), node.side.len()), (2, 1));
        node.certify(1, node.signed_digest(&certified)).unwrap();
        node.choose(now).unwrap();
        assert_eq!((node.next_seq(), node.side.len()), (1, 0), "no block of number 1 is held or kept but the certified one");
        for other in [&a, &b] {
            assert!(node.told(&other.blocks()[1], now).is_err());
            assert_eq!(node.told(&other.blocks()[2], now), Ok(Verdict::Apart));
        }
        assert_eq!(node.next_seq(), 1);
        assert_eq!(node.told(&certified, now), Ok(Verdict::Taken));
        assert!(node.is_certified(node.block(1).unwrap()) && node.floor() == 2);
        check_branches(&node);

        // The certificate of the block after the certified one comes before either block, to a node that holds another branch. When the blocks come it holds them, and
        // what it held does not stay beside the chain: nothing goes on from there any more.
        grow(&mut x, 3, [6_020]);
        let mut node = open("another");
        for held in [&zero, &a.blocks()[1]] {
            assert_eq!(node.told(held, now), Ok(Verdict::Taken));
        }
        node.certify(2, node.signed_digest(&x.blocks()[2])).unwrap();
        assert!(matches!(node.told(&x.blocks()[1], now), Ok(Verdict::Taken | Verdict::Worse)));
        assert_eq!(node.side.len(), 1);
        assert_eq!(node.told(&x.blocks()[2], now), Ok(Verdict::Taken));
        assert_eq!((node.tip().root(), node.floor(), node.side.len()), (x.tip().root(), 3, 0));
        check_branches(&node);
    }

    /// The tables of the epochs come back from the disk as they were, and so do the names that blocks have them by.
    #[test]
    fn tables_are_the_same_after_a_restart() {
        let dir = tempfile::tempdir().unwrap();
        let of = [(1, 1, 80), (2, 2, 20)];
        let mut c = chain(dir.path(), &of);
        let (same, mut other) = (c.producers.stakes().unwrap(), StakeTable::default());
        other.set(3, vrf_secret(&key(3)).public(), 7);
        [(1, same.clone()), (2, same), (3, other)].into_iter().for_each(|(e, t)| c.stakes_at(e, t));
        c.save_stakes().unwrap();
        let again = chain(dir.path(), &of);
        let all = |c: &Chain| c.tables.iter().map(|(e, t)| (*e, (*t.of).clone(), t.root, t.total, t.commitment)).collect::<Vec<_>>();
        assert_eq!(all(&again), all(&c));
        assert!(all(&c).iter().all(|(_, t, root, total, name)| (t.root(), t.total(), t.commitment()) == (*root, *total, *name)));
    }

    use dsig_solana_wire::bridge_vault::{Handoff, members_root, two_thirds_rule};
    use dsig_solana_wire::keccak::HostKeccak256;
    use ed25519_dalek::Signer as _;
    use panzk_zkvm::solana_squared::blind_seq::{Ballot, Member, Round};

    /// Four members with a vote each, of whom three precommit `batch` for number `seq` in `round`: the lock, the committee and its roster. `c` is told what L1 says of their stake.
    fn lock_of(c: &mut Chain, seq: u64, round: u64, batch: Digest) -> (BlindCert, Committee, Vec<[u8; 32]>) {
        cert_of(c, seq, round, batch, Phase::Precommit)
    }

    fn cert_of(c: &mut Chain, seq: u64, round: u64, batch: Digest, phase: Phase) -> (BlindCert, Committee, Vec<[u8; 32]>) {
        let keys: Vec<SigningKey> = (11..15).map(key).collect();
        let roster: Vec<[u8; 32]> = keys.iter().map(|k| k.verifying_key().to_bytes()).collect();
        let entry = Handoff {
            instance: HERE,
            epoch: 0,
            prev_entry: [0; 32],
            prev_closing_batch: [0; 32],
            members_root: members_root(&HostKeccak256, roster.as_flattened()),
            committee_size: 4,
            fault_bound: 1,
            quorum: two_thirds_rule(4, 1),
        };
        let members: Vec<Member> = (0..4u32).map(|i| Member::new(&entry, i, &[i as u8 + 9; 32], 0..1, 1, 0).unwrap()).collect();
        let registrations: Vec<_> = members.iter().zip(&keys).map(|(m, k)| m.register(&entry, |b| k.sign(b).to_bytes())).collect();
        let com = Committee::new(entry, &roster, 0, &registrations).unwrap();
        let ballot = Ballot { lane: Round { instance: HERE, epoch: 0, seq, round }, phase, batch };
        let votes: Vec<_> = members[..3].iter().map(|m| m.sign(&[ballot]).pop().unwrap()).collect();
        c.voters.insert(0, Weights { total: 4, of: roster.iter().map(|k| (*k, 1)).collect() });
        (BlindCert::gather(&com, ballot, &votes).unwrap(), com, roster)
    }

    #[test]
    fn scheduled_recovery_sends_the_lock_and_next_candidate() {
        let dir = tempfile::tempdir().unwrap();
        let mut c = chain(dir.path(), &[(11, 11, 1), (12, 12, 1), (13, 13, 1), (14, 14, 1)]);
        c.two_gear = true;
        c.voters.insert(0, Weights { total: 4, of: c.keys.iter().map(|k| (*k, 1)).collect() });
        for seq in 0..4 {
            let (slot, signer) = (10 + seq, key(11 + seq as u8));
            let public = PublicPart::digest(&PublicPart { slot, ..PublicPart::default() }.to_bytes());
            let by = proposed_by(&public, &signer.verifying_key().to_bytes(), slot, Some(0));
            let lane = Lane { instance: HERE, epoch: 0, seq, round: 0 };
            let (prev, pair) = c.before(seq).unwrap();
            let batch = BlindBatch::new(lane, prev, pair, vec![], vec![], by).unwrap().0;
            let b = c.fast_block(&signer, slot, 0, &batch, public).unwrap();
            c.consider(&b, slot).unwrap();
            assert_eq!(c.shown(&batch), Some(b.header.root()));
            let (lock, com, roster) = lock_of(&mut c, seq, 1, b.batch);
            assert_eq!(c.lock_by(&lock, &com, &roster), Ok(Verdict::Taken));
        }
        let page = |c: &Chain, from, have: &[Root]| {
            let (blocks, locks, begins) = c.show(from, have, KEPT);
            let seqs: Vec<_> = blocks.iter().map(|b| b.seq).collect();
            let votes: Vec<_> = locks.iter().map(|l| decode_blind_cert(l).unwrap().ballot.lane.seq).collect();
            (seqs, votes, begins)
        };
        // All four headers fit. Do not copy the locks of the entire suffix.
        assert_eq!(page(&c, 0, &[]), (vec![0, 1], vec![0, 1], false));
        assert_eq!(page(&c, 2, &[c.block(1).unwrap().header.root()]), (vec![2, 3], vec![2, 3], false));
        // A reader with the tip can still lack an earlier lock.
        assert_eq!(page(&c, 2, &[c.tip().root()]), (vec![], vec![2, 3], false));
        // Once the prefix is gone, a restart needs a certified anchor.
        c.proved = 1;
        assert_eq!(page(&c, 0, &[]), (vec![], vec![], false));
        c.certify(1, c.signed_digest(c.block(1).unwrap())).unwrap();
        assert_eq!(page(&c, 0, &[]), (vec![1, 2], vec![2], true));
    }

    #[test]
    fn fast_candidate_needs_its_schedule_body_and_lock() {
        let dir = tempfile::tempdir().unwrap();
        let mut c = chain(dir.path(), &[(1, 1, 70), (2, 2, 30)]);
        c.two_gear = true;
        let producer = key(1).verifying_key().to_bytes();
        let other = key(2).verifying_key().to_bytes();
        c.voters.insert(0, Weights { total: 100, of: BTreeMap::from([(producer, 70), (other, 30)]) });
        c.save_voters().unwrap();
        c.checking().unwrap();
        let (slot, public) = (10, [12; 50]);
        let lane = Lane { instance: HERE, epoch: 0, seq: 0, round: 0 };
        let batch = |view| BlindBatch::new(lane, [0; 50], 0, vec![], vec![], proposed_by(&public, &producer, slot, view)).unwrap().0;
        let blind = batch(Some(0));
        assert!(c.fast_block(&key(2), slot, 0, &blind, public).is_err());
        let fast = c.fast_block(&key(1), slot, 0, &blind, public).unwrap();
        assert!(c.signs(slot).is_err());
        assert!(c.signs(slot - 1).is_err());
        assert_eq!(fast.header.summary.next_seed_eta, c.tip().summary.next_seed_eta);
        assert!(fast.names(&blind) && !fast.names(&batch(None)) && !fast.names(&batch(Some(1))));
        let fast = Block::from_bytes(&fast.to_bytes()).unwrap();
        assert_eq!(fast.fast_view, Some(0));
        let stripped = Block { fast_view: None, ..fast.clone() };
        assert!(c.consider(&stripped, slot).is_err());
        assert!(c.consider(&Block { fast_view: Some(1), ..fast.clone() }, slot).is_err());
        let mut wrong = fast.clone();
        wrong.producer = other;
        wrong.header.ledger = c.body_of(&wrong);
        wrong.signature = key(2).sign(&signed_block(&HERE, &wrong.header).to_bytes()).to_bytes();
        assert_eq!(c.consider(&wrong, slot), Err("not the scheduled producer".into()));
        assert_eq!(c.consider(&fast, slot), Ok(Verdict::Worse));
        let root = fast.header.root();
        assert_eq!(c.shown(&blind), Some(root));
        assert!(!c.fast_ready(&fast));
        c.vouch(&root);
        assert!(c.fast_ready(&fast));
        assert!(!c.choose(slot).unwrap());
        assert_eq!(c.next_seq(), 0, "no density from a proposal");
        // Simulate a stop after a rename and before the lock reaches disk.
        c.hold(&root).unwrap();
        let mut again = Chain::open_for(&c.producers, (HERE, 0), c.profile, dir.path().into(), true).unwrap();
        again.set_clock(0, 1);
        assert_eq!(again.next_seq(), 0);
        assert!(again.has(&root));
        assert!(again.signs(slot).is_err());
        assert!(again.fast_block(&key(1), slot + 1, 0, &blind, public).is_err());
        again.signs(slot + 1).unwrap();
        assert_eq!(again.signed_position().unwrap(), (Some(slot + 1), Some((0, 0))));
        assert_eq!(again.shown(&blind), Some(root));

        // A quorum's prevotes still protect this proposal and the
        // maker's waiting orders while the lottery has another tip.
        let (polka, _, _) = cert_of(&mut again, 0, slot, blind.root(), Phase::Prevote);
        assert!(again.prefer(&polka).unwrap());
        let other = again.unproved(&key(2), slot + 2, [42; 4], None).unwrap();
        assert_eq!(again.told(&other, slot + 2), Ok(Verdict::Taken));
        assert_eq!(again.pending_fast().unwrap().batch, blind.root());
        assert_eq!(again.locked(), 0);
        let (lock, com, roster) = lock_of(&mut again, 0, slot, blind.root());
        assert_eq!(again.lock_by(&lock, &com, &roster), Ok(Verdict::Taken));
        assert_eq!((again.next_seq(), again.locked()), (1, 1));
        let (blocks, locks, _) = again.show(0, &[], 1);
        assert_eq!((blocks.len(), locks.len()), (1, 1));
        assert_eq!(blocks[0].to_bytes(), fast.to_bytes());
    }

    /// A lock names a batch, and the batch names its block: who made it and in which slot ([`made_by`]). Another producer's block with the batch's root in it is not the locked one, whichever
    /// of the two a node hears of first, and whether or not it checks batches.
    #[test]
    fn a_lock_is_of_the_block_that_its_batch_names() {
        let dir = tempfile::tempdir().unwrap();
        let all = [(1, 1, 80), (2, 2, 20)];
        let maker = chain(&dir.path().join("maker"), &all);
        // The block of producer 1 in slot 10, with a batch that is not the empty one of that slot.
        let public = PublicPart::digest(&PublicPart { slot: 10, ..PublicPart::default() }.to_bytes());
        let lane = Lane { instance: HERE, epoch: 0, seq: 0, round: 1 };
        let (batch, _) = BlindBatch::new(lane, [0; 50], 0, vec![], vec![], made_by(&public, &key(1).verifying_key().to_bytes(), 10)).unwrap();
        let of = Some((batch.root(), batch.next_pair()));
        let honest = maker.unproved(&key(1), 10, [10, 9, 9, 9], of).unwrap();
        // Producer 2 puts the same root into a block of a slot of its own.
        let other = maker.unproved(&key(2), 11, [11, 9, 9, 9], of).unwrap();
        assert!(honest.names(&batch) && !other.names(&batch) && honest.batch == other.batch);

        for checks in [false, true] {
            let mut late = chain(&dir.path().join(format!("late-{checks}")), &all);
            late.checks = checks;
            let (lock, com, roster) = lock_of(&mut late, 0, 10, batch.root());
            // It hears of the other block first, and of the lock.
            late.told(&other, 100).unwrap();
            check_branches(&late);
            assert_eq!(late.lock_by(&lock, &com, &roster), Ok(Verdict::Apart), "the votes are not for this block");
            assert_eq!(late.locked(), 0);
            // Then of the block that the members voted for. Whose the batch is, the batch says.
            late.told(&honest, 100).unwrap();
            assert_eq!(late.lock_by(&lock, &com, &roster), Ok(Verdict::Apart), "nobody has shown the batch");
            assert!(late.lacks_batch(&batch.root()));
            check_branches(&late);
            assert_eq!(late.shown(&batch), Some(honest.header.root()));
            assert!(!late.has(&other.header.root()), "a block that has no batch");
            check_branches(&late);
            assert_eq!(late.lock_by(&lock, &com, &roster), Ok(Verdict::Taken));
            check_branches(&late);
            assert_eq!((late.locked(), late.blocks()[0].header.root()), (1, honest.header.root()));
            // And the other is of no use to anybody any more.
            assert!(late.told(&other, 100).is_err());
        }
    }

    /// The locks of a chain come in any order. A node whose first lock is that of a later block still takes the batch and the lock of the block before: without them it opens nothing from there on.
    #[test]
    fn a_batch_and_its_lock_are_taken_after_the_lock_of_a_later_block() {
        let dir = tempfile::tempdir().unwrap();
        let all = [(1, 1, 80), (2, 2, 20)];
        let mut maker = chain(&dir.path().join("maker"), &all);
        let public = PublicPart::digest(&PublicPart { slot: 10, ..PublicPart::default() }.to_bytes());
        let lane = Lane { instance: HERE, epoch: 0, seq: 0, round: 1 };
        let (batch, _) = BlindBatch::new(lane, [0; 50], 0, vec![], vec![], made_by(&public, &key(1).verifying_key().to_bytes(), 10)).unwrap();
        let full = maker.unproved(&key(1), 10, [10, 9, 9, 9], Some((batch.root(), batch.next_pair()))).unwrap();
        maker.told(&full, 100).unwrap();
        let empty = maker.unproved(&key(2), 12, [12, 9, 9, 9], None).unwrap();
        for checks in [false, true] {
            let mut late = chain(&dir.path().join(format!("late-{checks}")), &all);
            late.checks = checks;
            late.told(&full, 100).unwrap();
            late.told(&empty, 100).unwrap();
            let (later, com, roster) = lock_of(&mut late, 1, 12, empty.batch);
            assert_eq!(late.lock_by(&later, &com, &roster), Ok(Verdict::Taken));
            assert_eq!((late.locked(), late.lacks_from()), (2, 0));
            // The batch of the block before, and then its lock.
            assert_eq!(late.shown(&batch), Some(full.header.root()), "the batch of a block that this node holds");
            let (lock, com, roster) = lock_of(&mut late, 0, 10, batch.root());
            assert_eq!(late.lock_by(&lock, &com, &roster), Ok(Verdict::Taken));
            assert!(late.lock_of(0).is_some());
            assert_eq!((late.locked(), late.lacks_from()), (2, 2));
            assert_eq!(late.lock_by(&lock, &com, &roster), Ok(Verdict::Known));
            check_branches(&late);
        }
    }

    /// A batch of another number than a block's is not that block's, whatever root the block has in it. `Common::keep_body` goes by this, so nobody keeps a batch for such a block
    /// (it would stay for good: `Bodies::retain` lets go of a batch by the number in it).
    #[test]
    fn a_batch_of_another_number_is_no_blocks() {
        let dir = tempfile::tempdir().unwrap();
        let mut c = chain(dir.path(), &[(1, 1, 80), (2, 2, 20)]);
        let public = PublicPart::digest(&PublicPart { slot: 10, ..PublicPart::default() }.to_bytes());
        let far = Lane { instance: HERE, epoch: 0, seq: u64::MAX, round: 0 };
        let (batch, _) = BlindBatch::new(far, [0; 50], 0, vec![], vec![], made_by(&public, &key(2).verifying_key().to_bytes(), 10)).unwrap();
        let b = c.unproved(&key(2), 10, [10, 9, 9, 9], Some((batch.root(), 0))).unwrap();
        c.told(&b, 100).unwrap();
        assert!(c.lacks_batch(&batch.root()));
        assert_eq!(c.shown(&batch), None);
        assert!(!c.has(&b.header.root()) && !c.lacks_batch(&batch.root()));
        check_branches(&c);
    }

    /// A node that begins to check batches sets what it held unchecked beside its chain, with what went on from that, and holds it again when it has checked it. The index of the blocks
    /// beside the chain and the records of the chain's sub-windows follow both ways.
    #[test]
    fn what_was_held_unchecked_is_set_beside_the_chain() {
        let dir = tempfile::tempdir().unwrap();
        let mut c = chain(dir.path(), &[(1, 1, 80), (2, 2, 20)]);
        let step = SSQ.sub_window_slots;
        let full = c.unproved(&key(2), step + 2, [3; 4], Some(([3; 50], 0))).unwrap();
        c.told(&full, step + 2).unwrap();
        grow(&mut c, 2, (2..=4).map(|i| step * i + 2));
        assert_eq!(c.blocks().len(), 4);
        check_branches(&c);
        c.checking().unwrap();
        assert!(c.blocks().is_empty() && c.side.len() == 4 && c.doubts().len() == 1);
        check_branches(&c);
        assert!(!c.choose(12 * step).unwrap());
        c.vouch(&full.header.root());
        check_branches(&c);
        assert!(c.choose(12 * step).unwrap());
        assert_eq!(c.blocks().len(), 4);
        check_branches(&c);
    }

    /// A node that checks batches holds no chain with a block whose batch it has not checked, also after it started again: what it had checked is not on the disk, and a member votes for
    /// what it holds. This makes one proof of a slot, as `tests/samasika_consensus.rs` does.
    #[test]
    fn what_was_not_checked_is_not_held_after_a_restart() {
        let dir = tempfile::tempdir().unwrap();
        let of = [(1, 1, 1_000)];
        let (mut c, mut by) = (chain(dir.path(), &of), Draws::new(&key(1)));
        c.checks = true;
        let (now, win) = (1..4_000).find_map(|now| Some((now, c.draw(&mut by, now)?))).expect("a slot is won");
        // A block with something in it, whose batch nobody shows.
        let me = key(1).verifying_key().to_bytes();
        let making = c.make(win, ([0x77; 50], [9; 50], 0), &me).unwrap();
        let b = making.block(&HERE, &key(1), making.prove().unwrap());
        assert_eq!(c.consider(&b, now), Ok(Verdict::Worse));
        assert!(c.blocks().is_empty() && c.doubts().len() == 1);
        drop(c);

        let mut again = chain(dir.path(), &of);
        again.checking().unwrap();
        again.choose(now).unwrap();
        check_branches(&again);
        assert!(again.has(&b.header.root()), "the block is on the disk");
        assert!(again.blocks().is_empty(), "it holds a block whose batch it never checked");
        assert_eq!(again.doubts().len(), 1);
    }

    /// G2 / B4 regression: `redoubt_unlocked` (triggered when L1 `sights` changes)
    /// moves unlocked lottery blocks back to `side` without destroying their on-disk
    /// slot proofs, so `whole(root)` stays `available()` across restarts and a late
    /// peer can still verify and adopt the suffix.
    #[test]
    fn redoubt_unlocked_preserves_lottery_proofs_for_late_peers() {
        let dir = tempfile::tempdir().unwrap();
        let of = [(1, 1, 1_000)];
        let (mut c, mut by) = (chain(&dir.path().join("node1"), &of), Draws::new(&key(1)));
        c.checks = true;
        let (now, win) = (1..4_000).find_map(|now| Some((now, c.draw(&mut by, now)?))).expect("a slot is won");
        let me = key(1).verifying_key().to_bytes();
        let making = c.make(win, ([0x77; 50], [9; 50], 0), &me).unwrap();
        let b = making.block(&HERE, &key(1), making.prove().unwrap());
        let root = b.header.root();
        assert!(b.available() && b.proof.is_some());
        assert_eq!(c.consider(&b, now), Ok(Verdict::Worse));
        c.vouch(&root);
        assert!(c.choose(now).unwrap());
        assert_eq!(c.blocks().len(), 1);
        assert!(c.whole(&root).unwrap().available());

        // Sights change re-doubts the unlocked lottery block while preserving its proof file.
        c.redoubt_unlocked().unwrap();
        check_branches(&c);
        assert!(c.blocks().is_empty() && c.doubts().len() == 1);
        let served = c.whole(&root).expect("side block still present");
        assert!(served.available() && served.proof.is_some(), "redoubt_unlocked must preserve slot proof");

        // A late peer that never had the block still accepts the served block with its proof.
        let mut late = chain(&dir.path().join("late"), &of);
        late.checks = true;
        assert_eq!(late.consider(&served, now), Ok(Verdict::Worse));
        late.vouch(&root);
        assert!(late.choose(now).unwrap());
        assert_eq!(late.blocks().len(), 1);

        // And restarting node1 still finds the proved side block intact on disk.
        drop(c);
        let mut reopened = chain(&dir.path().join("node1"), &of);
        reopened.checking().unwrap();
        assert!(reopened.has(&root) && reopened.whole(&root).unwrap().available());
    }
}
