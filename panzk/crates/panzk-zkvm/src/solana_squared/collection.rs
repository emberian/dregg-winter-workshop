// SPDX-License-Identifier: AGPL-3.0-or-later
//! A collection of generative pieces whose process is a secret of the artist's.
//!
//! The account's key ([`CollectionKey`]) names two RISC-V programs by the digests of their keys
//! (`rvlift/guests`: `gen_art_nft`, `gen_art_move`), and its commitment is the collection's [`State`]. A leg is
//! one of two moves, and moves no lamports:
//!
//! * **Mint.** A hiding proof that the piece's program, on some private seed and rule table, halted having written
//!   five digests: of the picture, of the process, of its traits, of the picture under a content key, and of that
//!   key (Lean `RvLift.Arx.registered_received`). The process's digest goes into a sorted-gap tree, which takes a
//!   key once, so one seed and rule table is one piece. The leg carries the canvas, in the clear or encrypted, and a
//!   receiver hashes it.
//! * **Move.** A hiding proof that the prover knows the spend key behind the holder's tag. It is bound to the
//!   transaction, the piece as it was and the piece as it is after, so a payment in the same transaction and the piece
//!   change hands together or not at all.
//!
//! **Who holds a piece** is a tag: the owner root of a payment address of the pool under a blind that is new at each
//! move, so nobody but the two parties can tell whose address it is or that two pieces have one holder. That a piece
//! moved, and when, is public.
//!
//! **What the holder is given** ([`Envelope`]) is an encapsulation to that address: the content key, the traits and their
//! salt. No proof is made of it. Whoever opens it checks each against the piece's record ([`Envelope::open`]), and what
//! passes is what the program made; an envelope that does not open is seen by its receiver alone, who should look before
//! paying. A former holder keeps what they were given: the content key does not change.

use std::sync::OnceLock;

use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::keccak::shake256_parts;
use dsig_field::rng::XofRng;
use dsig_realcrypto::mlkem_diversified::{Address as Payee, CT_BYTES, Wallet, encapsulate};
use dsig_sheetpan::sorted_gap_nft::{
    BatchInsertStatement, BatchInsertWitness, GapLeaf, GapRun, SlotUpdateWitness, SortedGapTree, hash_merkle_node, merkle_root_from_path, nft_state_digest,
};
use dsig_sheetpan::stateless_gap::verify_batch_witness_stateless;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};
use dreggference_wire::pool5::pool5_owner_root;

use super::{Digest, Key, LegStatement};
use crate::bushel_host::digest50;

/// The guests' own picture and hashes.
#[path = "../../../../../rvlift/guests/src/art.rs"]
#[allow(dead_code)]
pub mod art;

pub use art::{CANVAS_WORDS, Secret};

type Hash = [u8; 32];
type Words4 = [u64; 4];
/// Bytes a piece's program writes: five digests.
const WRITTEN: usize = 5 * art::DIGEST_BYTES;
/// Levels of a collection's two trees: a million pieces.
pub const DEPTH: usize = 20;

fn words4(b: &Hash) -> Words4 {
    std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

fn bytes4(w: &Words4) -> Hash {
    std::array::from_fn(|i| w[i / 8].to_le_bytes()[i % 8])
}

fn digest(d: &art::Digest) -> Digest {
    std::array::from_fn(|i| d[i / 8].to_le_bytes()[i % 8])
}

// --- The programs ---

/// A RISC-V program's key, and what its witness is computed from. Its only free words are the private input.
pub struct Guest {
    key: LoadedSlabCircuit,
    run: &'static [u8],
}

impl Guest {
    fn load(slcl: &'static [u8], run: &'static [u8]) -> Self {
        Guest { key: LoadedSlabCircuit::from_slcl_bytes(slcl).expect("an emitted key loads"), run }
    }

    pub fn digest(&self) -> Digest {
        *self.key.digest50()
    }

    fn prove(&self, input: &[u64], written: &[u8], binding: &Digest, profile: BinZkProfile, seed: Hash) -> Result<SlabCircuitProof, String> {
        let io: Vec<u64> = written.iter().map(|&b| b.into()).collect();
        let w = self.key.run(self.run, input).map_err(|e| format!("the program's run: {e:?}"))?;
        let mut rng = XofRng::bound(seed, b"solana-squared/collection/v1", &[binding], &[&w]);
        prove_slab_circuit(&self.key, &io, &w, binding, profile, Destination::Offchain, &mut rng).map_err(|e| format!("{e:?}"))
    }

    fn check(&self, written: &[u8], binding: &Digest, profile: BinZkProfile, proof: &SlabCircuitProof) -> Result<(), String> {
        let io: Vec<u64> = written.iter().map(|&b| b.into()).collect();
        verify_slab_circuit(&self.key, &io, binding, profile, Destination::Offchain, proof).map_err(|e| format!("the program's proof: {e:?}"))
    }
}

macro_rules! guest {
    ($name:literal) => {
        Guest::load(
            include_bytes!(concat!("../../artifacts/rvlift_art/", $name, "/guest.slcl")),
            include_bytes!(concat!("../../artifacts/rvlift_art/", $name, "/guest.slrn")),
        )
    };
}

pub fn piece_program() -> &'static Guest {
    static G: OnceLock<Guest> = OnceLock::new();
    G.get_or_init(|| guest!("gen_art_nft"))
}

pub fn move_program() -> &'static Guest {
    static G: OnceLock<Guest> = OnceLock::new();
    G.get_or_init(|| guest!("gen_art_move"))
}

pub fn trait_program() -> &'static Guest {
    static G: OnceLock<Guest> = OnceLock::new();
    G.get_or_init(|| guest!("gen_art_trait"))
}

// --- The collection ---

/// What a collection's account is under.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CollectionKey {
    /// The artist's name for it, at most 64 bytes.
    pub name: String,
    /// The digests of the two programs' keys.
    pub piece: Digest,
    pub moving: Digest,
}

impl CollectionKey {
    /// A collection of the pieces of the program this crate has.
    pub fn new(name: &str) -> Self {
        CollectionKey { name: name.into(), piece: piece_program().digest(), moving: move_program().digest() }
    }

    pub fn digest(&self) -> Digest {
        digest50(b"solana-squared.vk.collection/v1", &[self.name.as_bytes(), &self.piece, &self.moving])
    }

    /// The programs, when they are those this receiver has.
    fn programs(&self) -> Result<[&'static Guest; 2], String> {
        let have = [piece_program(), move_program()];
        if [self.piece, self.moving] != have.map(Guest::digest) {
            return Err("a collection of programs this receiver does not have".into());
        }
        Ok(have)
    }
}

/// What a collection's commitment is of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct State {
    /// The sorted-gap tree of the processes, of `count + 1` leaves.
    pub processes: Digest,
    /// The tree of the pieces' records, by their numbers.
    pub pieces: Digest,
    pub count: u64,
}

impl State {
    pub fn commitment(&self) -> Digest {
        digest50(b"solana-squared.collection/v1", &[&self.processes, &self.pieces, &self.count.to_le_bytes()])
    }
}

/// A piece, as its collection has it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Record {
    /// Of the picture in the clear.
    pub art: Digest,
    pub traits: Digest,
    /// Of the encrypted picture.
    pub cipher: Digest,
    /// Of the key it is encrypted under.
    pub content: Digest,
    /// The picture was shown at the mint; otherwise its encryption was.
    pub shown: bool,
    pub holder: Digest,
    pub moves: u64,
}

impl Record {
    fn write(&self, b: &mut Vec<u8>) {
        [&self.art, &self.traits, &self.cipher, &self.content].into_iter().for_each(|d| b.extend(d));
        b.push(self.shown as u8);
        b.extend(self.holder);
        b.extend(self.moves.to_le_bytes());
    }

    pub fn leaf(&self) -> Digest {
        let tail = [&[self.shown as u8][..], &self.holder, &self.moves.to_le_bytes()].concat();
        digest50(b"solana-squared.collection.piece/v1", &[&self.art, &self.traits, &self.cipher, &self.content, &tail])
    }
}

/// The leaf of a number that no piece has.
const NO_PIECE: Digest = [0; 50];

/// What a piece's holder is given: the encapsulation to their address, and under its key the content key, the trait word and
/// the traits' salt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Envelope {
    pub kem: Box<[u8; CT_BYTES]>,
    pub body: [u8; 72],
}

/// An opened envelope: all that its holder needs to see the piece, to prove a trait of it and to move it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Held {
    pub content_key: Words4,
    pub trait_word: u64,
    pub trait_salt: Words4,
    pub guard: Hash,
    pub blind: Words4,
}

/// The blind and the pad of the body, from the encapsulated key.
fn envelope_keys(k: &Hash) -> (Words4, [u8; 72]) {
    let mut out = [0u8; 104];
    shake256_parts(&[b"solana-squared.collection.envelope/v1", k], &mut out);
    (words4(out[..32].try_into().expect("32 bytes")), out[32..].try_into().expect("72 bytes"))
}

impl Envelope {
    /// For the address `to`, from the fresh randomness `m`: the envelope and the holder's tag.
    fn seal(to: &Payee, content_key: &Words4, trait_word: u64, trait_salt: &Words4, m: &Hash) -> Result<(Self, Digest), String> {
        let (k, kem) = encapsulate(to, m).map_err(|e| format!("an address: {e:?}"))?;
        let (blind, pad) = envelope_keys(&k);
        let mut body = [0u8; 72];
        body[..32].copy_from_slice(&bytes4(content_key));
        body[32..40].copy_from_slice(&trait_word.to_le_bytes());
        body[40..].copy_from_slice(&bytes4(trait_salt));
        body.iter_mut().zip(pad).for_each(|(b, p)| *b ^= p);
        Ok((Envelope { kem: Box::new(kem), body }, digest(&art::holder(&words4(&to.owner_root()), &blind))))
    }

    fn digest(&self) -> Digest {
        digest50(b"solana-squared.collection.envelope/v1", &[&self.kem[..], &self.body])
    }

    /// What `wallet`, made with `pk_prf`, was given with the piece `of`. `None` when the envelope is not to an address of the wallet, or
    /// holds anything but what the piece's program committed to.
    pub fn open(&self, wallet: &Wallet, pk_prf: &Hash, of: &Record) -> Option<Held> {
        let (d, k) = wallet.decapsulate(&self.kem)?;
        let (blind, pad) = envelope_keys(&k);
        let body: [u8; 72] = std::array::from_fn(|i| self.body[i] ^ pad[i]);
        let part = |at: usize| words4(body[at..at + 32].try_into().expect("32 bytes"));
        let guard = wallet.guardian_root(&d);
        let held = Held {
            content_key: part(0),
            trait_word: u64::from_le_bytes(body[32..40].try_into().expect("8 bytes")),
            trait_salt: part(40),
            guard,
            blind,
        };
        let owner = words4(&pool5_owner_root(pk_prf, &guard));
        let ok = digest(&art::key_commit(&held.content_key)) == of.content
            && digest(&art::trait_commit(held.trait_word, &held.trait_salt)) == of.traits
            && digest(&art::holder(&owner, &blind)) == of.holder;
        ok.then_some(held)
    }
}

impl Held {
    /// The picture, from the encrypted canvas of the piece `of`.
    pub fn picture(&self, cipher: &[u64; CANVAS_WORDS], of: &Record) -> Option<Box<[u64; CANVAS_WORDS]>> {
        if digest(&art::cipher_commit(cipher)) != of.cipher {
            return None;
        }
        let mut canvas = Box::new(*cipher);
        art::cipher(&self.content_key, &mut canvas);
        (digest(&art::art_commit(&canvas)) == of.art).then_some(canvas)
    }
}

/// A canvas as 64 rows of 64 pixels, `[red, green, blue, 255]` each.
pub fn pixels(canvas: &[u64; CANVAS_WORDS]) -> Vec<[u8; 4]> {
    let colour = |i: usize| ((canvas[i / 2] >> (32 * (i % 2))) as u32).to_le_bytes();
    let plane = |p: usize, y: usize| canvas[art::PALETTE_WORDS + 64 * p + y];
    (0..64 * 64).map(|at| colour((0..5).map(|p| ((plane(p, at / 64) >> (at % 64)) as usize & 1) << p).sum())).collect()
}

// --- Legs ---

#[derive(Clone, Debug)]
pub struct Mint {
    /// What the piece's program wrote.
    pub written: Box<[u8; WRITTEN]>,
    pub shown: bool,
    pub canvas: Box<[u64; CANVAS_WORDS]>,
    pub holder: Digest,
    pub envelope: Envelope,
    /// The process goes into the tree of processes.
    pub process: BatchInsertWitness,
    /// The siblings of the piece's number in the tree of pieces.
    pub path: Vec<Digest>,
    pub proof: SlabCircuitProof,
}

#[derive(Clone, Debug)]
pub struct Transfer {
    pub number: u64,
    pub before: Record,
    pub holder: Digest,
    pub envelope: Envelope,
    pub path: Vec<Digest>,
    pub proof: SlabCircuitProof,
}

#[derive(Clone, Debug)]
pub enum CollectionMove {
    Mint(Box<Mint>),
    Transfer(Box<Transfer>),
}

/// A leg of a collection.
#[derive(Clone, Debug)]
pub struct CollectionLeg {
    pub key: CollectionKey,
    pub before: State,
    pub action: CollectionMove,
}

/// What the proof of a mint is bound to: whoever takes the proof takes the piece to the same holder.
fn mint_binding(key: &CollectionKey, account: &Key, record: &Record, envelope: &Envelope) -> Digest {
    digest50(b"solana-squared.collection.mint/v1", &[&key.digest(), account, &record.leaf(), &envelope.digest()])
}

fn move_binding(key: &CollectionKey, account: &Key, tx: &Digest, number: u64, records: [&Record; 2], envelope: &Envelope) -> Digest {
    let [a, b] = records.map(Record::leaf);
    digest50(b"solana-squared.collection.move/v1", &[&key.digest(), account, tx, &number.to_le_bytes(), &a, &b, &envelope.digest()])
}

/// The record of the piece whose program wrote `written`, and its process.
fn minted(written: &[u8; WRITTEN], shown: bool, holder: Digest) -> (Record, Digest) {
    let d = |k: usize| -> Digest { written[50 * k..50 * (k + 1)].try_into().expect("50 bytes") };
    (Record { art: d(0), traits: d(2), cipher: d(3), content: d(4), shown, holder, moves: 0 }, d(1))
}

/// The root after leaf `number` of the tree of pieces goes from `old` to `new`; an error when it was not `old`.
fn replaced(root: &Digest, number: u64, path: &[Digest], old: Digest, new: Digest) -> Result<Digest, String> {
    if number >> DEPTH != 0 || path.len() != DEPTH || merkle_root_from_path(old, number, path) != *root {
        return Err("not the collection's piece of that number".into());
    }
    Ok(merkle_root_from_path(new, number, path))
}

impl CollectionLeg {
    /// The state the leg leaves, once everything it says is checked. `account` is the collection's, `tx` the transaction's digest.
    pub fn check(&self, account: &Key, tx: &Digest, profile: BinZkProfile) -> Result<State, String> {
        let [piece, moving] = self.key.programs()?;
        let s = &self.before;
        match &self.action {
            CollectionMove::Mint(m) => {
                let (record, process) = minted(&m.written, m.shown, m.holder);
                let of_canvas = if m.shown { digest(&art::art_commit(&m.canvas)) } else { digest(&art::cipher_commit(&m.canvas)) };
                if of_canvas != if m.shown { record.art } else { record.cipher } {
                    return Err("not the canvas the piece's program made".into());
                }
                if m.process.statement.nullifiers != [process] {
                    return Err("another process goes into the tree".into());
                }
                verify_batch_witness_stateless(DEPTH, &s.processes, s.count + 1, &m.process).map_err(|e| format!("the process is not new: {e:?}"))?;
                let pieces = replaced(&s.pieces, s.count, &m.path, NO_PIECE, record.leaf())?;
                piece.check(&m.written[..], &mint_binding(&self.key, account, &record, &m.envelope), profile, &m.proof)?;
                Ok(State { processes: m.process.post_root, pieces, count: s.count + 1 })
            }
            CollectionMove::Transfer(t) => {
                let after = Record { holder: t.holder, moves: t.before.moves.checked_add(1).ok_or("a piece that moved too often")?, ..t.before };
                let pieces = replaced(&s.pieces, t.number, &t.path, t.before.leaf(), after.leaf())?;
                let binding = move_binding(&self.key, account, tx, t.number, [&t.before, &after], &t.envelope);
                moving.check(&t.before.holder, &binding, profile, &t.proof)?;
                Ok(State { pieces, ..*s })
            }
        }
    }

    /// Check a leg of an account under [`CollectionKey::digest`], whose ledger goes by `name` of a commitment.
    pub fn verify(&self, name: &dyn Fn(&Digest) -> Digest, st: &LegStatement, profile: BinZkProfile) -> Result<(), String> {
        if st.deltas.iter().any(|d| d.delta != 0) {
            return Err("a collection moves no lamports".into());
        }
        if name(&self.before.commitment()) != st.before {
            return Err("not the collection's state".into());
        }
        if name(&self.check(&st.key, &st.tx, profile)?.commitment()) != st.after {
            return Err("the collection's state after".into());
        }
        Ok(())
    }
}

// --- Legs as bytes ---

const LEG_TAG: &[u8; 8] = b"SSQCOLL1";

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take<const N: usize>(&mut self) -> Option<[u8; N]> {
        let (a, rest) = self.0.split_first_chunk::<N>()?;
        self.0 = rest;
        Some(*a)
    }
    fn u64(&mut self) -> Option<u64> {
        self.take().map(u64::from_le_bytes)
    }
    fn rest(&mut self, n: usize) -> Option<&'a [u8]> {
        let (a, rest) = self.0.split_at_checked(n)?;
        self.0 = rest;
        Some(a)
    }
    fn path(&mut self) -> Option<Vec<Digest>> {
        (0..DEPTH).map(|_| self.take()).collect()
    }
    fn envelope(&mut self) -> Option<Envelope> {
        Some(Envelope { kem: Box::new(self.take()?), body: self.take()? })
    }
    fn key(&mut self) -> Option<CollectionKey> {
        let [n] = self.take()?;
        let name = String::from_utf8(self.rest(n.into())?.to_vec()).ok().filter(|s| s.len() <= 64)?;
        Some(CollectionKey { name, piece: self.take()?, moving: self.take()? })
    }
    fn record(&mut self) -> Option<Record> {
        let [art, traits, cipher, content] = [self.take()?, self.take()?, self.take()?, self.take()?];
        Some(Record { art, traits, cipher, content, shown: self.flag()?, holder: self.take()?, moves: self.u64()? })
    }
    fn canvas(&mut self) -> Option<Box<[u64; CANVAS_WORDS]>> {
        let mut canvas = Box::new([0u64; CANVAS_WORDS]);
        for w in canvas.iter_mut() {
            *w = self.u64()?;
        }
        Some(canvas)
    }
    fn flag(&mut self) -> Option<bool> {
        match self.take()? {
            [0] => Some(false),
            [1] => Some(true),
            _ => None,
        }
    }
}

/// The insertion of `process` between the neighbours `leaf` at `slot`: all that is not in it follows from it and the state before.
fn insertion(s: &State, process: Digest, slot: u64, leaf: GapLeaf, head: Vec<Digest>, tail: Vec<Digest>) -> BatchInsertWitness {
    let (free, new) = (s.count + 1, GapLeaf { lo: leaf.lo, hi: process });
    let last = GapLeaf { lo: process, hi: leaf.hi };
    let middle = merkle_root_from_path(new.hash(), slot, &head);
    let post = merkle_root_from_path(last.hash(), free, &tail);
    BatchInsertWitness {
        statement: BatchInsertStatement {
            depth: DEPTH,
            pre_state_digest: nft_state_digest(&s.processes, free),
            post_state_digest: nft_state_digest(&post, free + 1),
            nullifiers: vec![process],
        },
        pre_root: s.processes,
        post_root: post,
        pre_next_free_idx: free,
        post_next_free_idx: free + 1,
        runs: vec![GapRun { slot, pre_leaf: leaf, nullifiers: vec![process] }],
        updates: vec![
            SlotUpdateWitness { idx: slot, old_leaf: leaf, new_leaf: new, siblings: head, old_root: s.processes, new_root: middle },
            SlotUpdateWitness { idx: free, old_leaf: GapLeaf::EMPTY, new_leaf: last, siblings: tail, old_root: middle, new_root: post },
        ],
    }
}

impl CollectionLeg {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = LEG_TAG.to_vec();
        b.push(self.key.name.len() as u8);
        b.extend(self.key.name.as_bytes());
        [&self.key.piece, &self.key.moving, &self.before.processes, &self.before.pieces].into_iter().for_each(|d| b.extend(d));
        b.extend(self.before.count.to_le_bytes());
        let envelope = |b: &mut Vec<u8>, e: &Envelope| {
            b.extend(&e.kem[..]);
            b.extend(e.body);
        };
        match &self.action {
            CollectionMove::Mint(m) => {
                b.push(0);
                b.extend(&m.written[..]);
                b.push(m.shown as u8);
                m.canvas.iter().for_each(|w| b.extend(w.to_le_bytes()));
                b.extend(m.holder);
                envelope(&mut b, &m.envelope);
                let run = &m.process.runs[0];
                b.extend(run.slot.to_le_bytes());
                b.extend(run.pre_leaf.to_bytes());
                m.process.updates.iter().flat_map(|u| &u.siblings).chain(&m.path).for_each(|d| b.extend(d));
                b.extend(m.proof.to_wire_bytes());
            }
            CollectionMove::Transfer(t) => {
                b.push(1);
                b.extend(t.number.to_le_bytes());
                t.before.write(&mut b);
                b.extend(t.holder);
                envelope(&mut b, &t.envelope);
                t.path.iter().for_each(|d| b.extend(d));
                b.extend(t.proof.to_wire_bytes());
            }
        }
        b
    }

    /// `None` unless the bytes are one leg's.
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = Reader(b.strip_prefix(LEG_TAG)?);
        let key = r.key()?;
        let before = State { processes: r.take()?, pieces: r.take()?, count: r.u64()? };
        if before.count >> DEPTH != 0 {
            return None;
        }
        let action = match r.take()? {
            [0] => {
                let written: Box<[u8; WRITTEN]> = Box::new(r.take()?);
                let shown = r.flag()?;
                let canvas = r.canvas()?;
                let (holder, envelope) = (r.take()?, r.envelope()?);
                let (_, process) = minted(&written, shown, holder);
                let (slot, leaf) = (r.u64()?, GapLeaf { lo: r.take()?, hi: r.take()? });
                let process = insertion(&before, process, slot, leaf, r.path()?, r.path()?);
                let path = r.path()?;
                let proof = SlabCircuitProof::from_wire_bytes(r.0).ok()?;
                CollectionMove::Mint(Box::new(Mint { written, shown, canvas, holder, envelope, process, path, proof }))
            }
            [1] => {
                let number = r.u64()?;
                let was = r.record()?;
                let (holder, envelope, path) = (r.take()?, r.envelope()?, r.path()?);
                let proof = SlabCircuitProof::from_wire_bytes(r.0).ok()?;
                CollectionMove::Transfer(Box::new(Transfer { number, before: was, holder, envelope, path, proof }))
            }
            _ => return None,
        };
        Some(CollectionLeg { key, before, action })
    }
}

// --- The collection as its legs tell it ---

/// A collection as anybody rebuilds it from its legs, which is all that a mint or a move is made from besides secrets.
#[derive(Clone, Debug)]
pub struct Book {
    pub key: CollectionKey,
    /// The pieces' processes in the order they were minted, and the tree of them.
    order: Vec<Digest>,
    processes: SortedGapTree,
    pub records: Vec<Record>,
    pub canvases: Vec<Box<[u64; CANVAS_WORDS]>>,
    /// The envelope of each piece's present holder.
    pub envelopes: Vec<Envelope>,
    empty: Vec<Digest>,
}

impl Book {
    pub fn new(key: CollectionKey) -> Self {
        let empty = (0..DEPTH).scan(NO_PIECE, |h, _| Some(std::mem::replace(h, hash_merkle_node(h, h)))).collect();
        let processes = SortedGapTree::new(DEPTH).expect("a depth the tree has");
        Book { key, order: Vec::new(), processes, records: Vec::new(), canvases: Vec::new(), envelopes: Vec::new(), empty }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = vec![self.key.name.len() as u8];
        b.extend(self.key.name.as_bytes());
        b.extend(self.key.piece);
        b.extend(self.key.moving);
        b.extend((self.records.len() as u64).to_le_bytes());
        for (((process, r), canvas), e) in self.order.iter().zip(&self.records).zip(&self.canvases).zip(&self.envelopes) {
            b.extend(process);
            r.write(&mut b);
            canvas.iter().for_each(|w| b.extend(w.to_le_bytes()));
            b.extend(&e.kem[..]);
            b.extend(e.body);
        }
        b
    }

    /// Read [`Self::to_bytes`]; whether it is the ledger's collection is for [`Self::state`] to say.
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = Reader(b);
        let key = r.key()?;
        let mut book = Book::new(key);
        for _ in 0..r.u64().filter(|n| n >> DEPTH == 0)? {
            let process = r.take()?;
            book.processes.apply_batch(&[process]).ok()?;
            book.order.push(process);
            book.records.push(r.record()?);
            book.canvases.push(r.canvas()?);
            book.envelopes.push(r.envelope()?);
        }
        r.0.is_empty().then_some(book)
    }

    /// The siblings of `number`, and the root.
    fn path(&self, number: u64) -> (Vec<Digest>, Digest) {
        let mut row: Vec<Digest> = self.records.iter().map(Record::leaf).collect();
        let (mut at, mut path) = (number as usize, Vec::with_capacity(DEPTH));
        for e in &self.empty {
            path.push(row.get(at ^ 1).copied().unwrap_or(*e));
            row = row.chunks(2).map(|p| hash_merkle_node(&p[0], p.get(1).unwrap_or(e))).collect();
            at /= 2;
        }
        let top = self.empty.last().map(|e| hash_merkle_node(e, e)).expect("a level");
        (path, row.first().copied().unwrap_or(top))
    }

    pub fn state(&self) -> State {
        State { processes: self.processes.root(), pieces: self.path(0).1, count: self.records.len() as u64 }
    }

    /// Take a leg in, which must be of this state and check.
    pub fn take(&mut self, account: &Key, tx: &Digest, leg: &CollectionLeg, profile: BinZkProfile) -> Result<(), String> {
        if leg.key != self.key || leg.before != self.state() {
            return Err("a leg of another collection or state".into());
        }
        leg.check(account, tx, profile)?;
        match &leg.action {
            CollectionMove::Mint(m) => {
                let (record, process) = minted(&m.written, m.shown, m.holder);
                self.processes.apply_batch(&[process]).map_err(|e| format!("{e:?}"))?;
                self.order.push(process);
                self.records.push(record);
                self.canvases.push(m.canvas.clone());
                self.envelopes.push(m.envelope.clone());
            }
            CollectionMove::Transfer(t) => {
                let r = &mut self.records[t.number as usize];
                (r.holder, r.moves) = (t.holder, r.moves + 1);
                self.envelopes[t.number as usize] = t.envelope.clone();
            }
        }
        Ok(())
    }

    /// Mint the piece of `secret` to the address `to`, its picture `shown` or encrypted. `m` and `seed` are fresh randomness, for the
    /// envelope and the proof.
    pub fn mint(&self, account: &Key, secret: &Secret, shown: bool, to: &Payee, profile: BinZkProfile, m: &Hash, seed: Hash) -> Result<CollectionLeg, String> {
        let [program, _] = self.key.programs()?;
        if secret.rule & art::RULE_ZERO != 0 {
            return Err("bits of the rule word that no cell reads are set".into());
        }
        let p = art::piece(secret);
        let mut cipher = Box::new(p.canvas);
        art::cipher(&p.content_key, &mut cipher);
        let digests = [
            art::art_commit(&p.canvas),
            p.unique,
            art::trait_commit(p.traits, &p.trait_salt),
            art::cipher_commit(&cipher),
            art::key_commit(&p.content_key),
        ];
        let written: Box<[u8; WRITTEN]> = Box::new(std::array::from_fn(|i| digest(&digests[i / 50])[i % 50]));
        let process = self.processes.clone().apply_batch(&[digest(&p.unique)]).map_err(|e| format!("the process has a piece: {e:?}"))?;
        let (envelope, holder) = Envelope::seal(to, &p.content_key, p.traits, &p.trait_salt, m)?;
        let (record, _) = minted(&written, shown, holder);
        let binding = mint_binding(&self.key, account, &record, &envelope);
        let [a, b, c, d] = secret.seed;
        let proof = program.prove(&[a, b, c, d, secret.rule], &written[..], &binding, profile, seed)?;
        let canvas = if shown { Box::new(p.canvas) } else { cipher };
        let path = self.path(self.records.len() as u64).0;
        let action = CollectionMove::Mint(Box::new(Mint { written, shown, canvas, holder, envelope, process, path, proof }));
        Ok(CollectionLeg { key: self.key.clone(), before: self.state(), action })
    }

    /// Give piece `number`, `held` under the spend key `sk`, to the address `to` in the transaction `tx`.
    #[allow(clippy::too_many_arguments)]
    pub fn transfer(&self, account: &Key, tx: &Digest, number: u64, held: &Held, sk: &Hash, to: &Payee, profile: BinZkProfile, m: &Hash, seed: Hash) -> Result<CollectionLeg, String> {
        let [_, program] = self.key.programs()?;
        let before = *self.records.get(number as usize).ok_or("no piece of that number")?;
        let (envelope, holder) = Envelope::seal(to, &held.content_key, held.trait_word, &held.trait_salt, m)?;
        let after = Record { holder, moves: before.moves + 1, ..before };
        let binding = move_binding(&self.key, account, tx, number, [&before, &after], &envelope);
        let input = [words4(sk), words4(&held.guard), held.blind].concat();
        let proof = program.prove(&input, &before.holder, &binding, profile, seed)?;
        let action = CollectionMove::Transfer(Box::new(Transfer { number, before, holder, envelope, path: self.path(number).0, proof }));
        Ok(CollectionLeg { key: self.key.clone(), before: self.state(), action })
    }
}

// --- One trait ---

/// The traits of a piece, by their numbers in a [`TraitProof`].
pub const TRAITS: [&str; 4] = ["rarity", "live cells", "regions", "palette"];

/// That trait number `which` of a piece is at least `bound`.
#[derive(Clone, Debug)]
pub struct TraitProof {
    pub which: u8,
    pub bound: u8,
    pub proof: SlabCircuitProof,
}

impl TraitProof {
    fn written(of: &Record, which: u8, bound: u8) -> Vec<u8> {
        [&of.traits[..], &[which, bound]].concat()
    }

    /// `asked` is what the proof is for: a verifier's challenge, so that it is of no use to anybody else.
    pub fn prove(of: &Record, held: &Held, which: u8, bound: u8, asked: &[u8], profile: BinZkProfile, seed: Hash) -> Result<Self, String> {
        if which > 3 || (held.trait_word >> (8 * which)) & 0xff < u64::from(bound) {
            return Err("the piece's trait is below the bound".into());
        }
        let [a, b, c, d] = held.trait_salt;
        let input = [held.trait_word, a, b, c, d, which.into(), bound.into()];
        let binding = digest50(b"solana-squared.collection.trait/v1", &[asked]);
        let proof = trait_program().prove(&input, &Self::written(of, which, bound), &binding, profile, seed)?;
        Ok(TraitProof { which, bound, proof })
    }

    pub fn check(&self, of: &Record, asked: &[u8], profile: BinZkProfile) -> Result<(), String> {
        let binding = digest50(b"solana-squared.collection.trait/v1", &[asked]);
        trait_program().check(&Self::written(of, self.which, self.bound), &binding, profile, &self.proof)
    }
}
