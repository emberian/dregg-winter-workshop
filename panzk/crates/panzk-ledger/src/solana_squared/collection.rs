// SPDX-License-Identifier: AGPL-3.0-or-later
//! A collection of generative pieces whose process is a secret of the artist's.
//!
//! The Studio account names three RISC-V drawing programs (Agate, Bloom
//! and Weave) and the word circuit for delivery. Its commitment is the
//! collection state. Neither operation moves lamports.
//!
//! * **Mint.** A hiding proof that one of the three programs, on some private seed and settings, halted having written
//!   five digests: of the picture, of the process, of its traits, of the picture under a content key, and of that
//!   key (Lean `RvLift.Arx.registered_received`). The process's digest goes into a sorted-gap tree, which takes a
//!   key once, so one seed with its settings is one piece of a program's. The leg carries the canvas, in the clear or encrypted, and a
//!   receiver hashes it.
//! * **Move.** The prover knows the spend key behind the old holder tag.
//!   The binding commits to the transaction, both records and the envelope.
//!   The registered Studio handover uses the zero payment context.
//!
//! Every move creates a fresh blinded holder tag. The recipient address
//! digest is public, so repeated use of one address links those moves.
//!
//! **Delivery.** Handovers prove that the new envelope contains the
//! committed content key and traits under the recipient address hash.
//! A recipient should check this hash against the intended address.
//! Mint envelopes are checked when opened. A former holder retains the
//! content key, which stays the same across a transfer.

use std::sync::OnceLock;

use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::rng::XofRng;
use dsig_field::keccak::sha3_256;
use dsig_realcrypto::mlkem_diversified::Address as Payee;
use dsig_sheetpan::sorted_gap_nft::{
    BatchInsertStatement, BatchInsertWitness, GapLeaf, GapRun, SlotUpdateWitness, merkle_root_from_path, nft_state_digest,
};
use dsig_sheetpan::stateless_gap::verify_batch_witness_stateless;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};

use super::{Digest, Key, LegStatement};
use crate::bushel_host::digest50;

#[path = "collection/held.rs"]
mod held;
#[path = "collection/store.rs"]
mod store;
#[path = "collection/word_guest.rs"]
pub mod word_guest;
pub use store::{Column, Pieces};
use store::{Processes, Tree};
pub use held::art::{CANVAS_WORDS, Secret};
pub use held::KINDS;
pub use held::{ENVELOPE_BYTES, Envelope, Held, MOVE_JOB, MoveJob, RECORD_BYTES, Record, art, bytes4, digest, pixels, uncovered, words4};

type Hash = [u8; 32];
/// Bytes a piece's program writes: five digests.
const WRITTEN: usize = 5 * art::DIGEST_BYTES;
/// Levels of a collection's two trees: a million pieces.
pub const DEPTH: usize = 20;

// --- The programs ---

/// A RISC-V program's key, and what its witness is computed from. Its only free words are the private input.
pub struct Guest {
    key: LoadedSlabCircuit,
    run: std::borrow::Cow<'static, [u8]>,
}

impl Guest {
    fn load(slcl: &'static [u8], run: &'static [u8]) -> Self {
        Guest { key: LoadedSlabCircuit::from_slcl_bytes(slcl).expect("an emitted key loads"), run: run.into() }
    }

    /// Load the source key from a creator's RV64 build. The order is part
    /// of the deployment pin, alongside the word translation and its order.
    pub fn from_drawing(slcl: &[u8], run: Vec<u8>) -> Result<Self, String> {
        let key = LoadedSlabCircuit::from_slcl_bytes(slcl).map_err(|e| format!("drawing: {e:?}"))?;
        if key.pub_io_words().len() != WRITTEN {
            return Err("a Studio drawing must write five digests".into());
        }
        Ok(Self { key, run: run.into() })
    }

    pub fn digest(&self) -> Digest {
        *self.key.digest50()
    }

    /// Words of the circuit's own, beside its calls'.
    pub fn words(&self) -> usize {
        self.key.num_words()
    }

    pub fn circuit(&self) -> &LoadedSlabCircuit {
        &self.key
    }

    pub fn run_witness(&self, input: &[u64]) -> Result<Vec<u64>, String> {
        self.key.run(&self.run, input).map_err(|e| format!("the program's run: {e:?}"))
    }

    fn prove(&self, input: &[u64], written: &[u8], binding: &Digest, profile: BinZkProfile, seed: Hash) -> Result<SlabCircuitProof, String> {
        let io: Vec<u64> = written.iter().map(|&b| b.into()).collect();
        self.prove_words(input, &io, binding, profile, seed)
    }

    fn check(&self, written: &[u8], binding: &Digest, profile: BinZkProfile, proof: &SlabCircuitProof) -> Result<(), String> {
        let io: Vec<u64> = written.iter().map(|&b| b.into()).collect();
        self.check_words(&io, binding, profile, proof)
    }

    pub fn prove_words(&self, input: &[u64], io: &[u64], binding: &Digest, profile: BinZkProfile, seed: Hash) -> Result<SlabCircuitProof, String> {
        let w = self.run_witness(input)?;
        let mut rng = XofRng::bound(seed, b"solana-squared/collection/v1", &[binding], &[&w]);
        prove_slab_circuit(&self.key, io, &w, binding, profile, Destination::Offchain, &mut rng).map_err(|e| format!("{e:?}"))
    }

    pub fn check_words(&self, io: &[u64], binding: &Digest, profile: BinZkProfile, proof: &SlabCircuitProof) -> Result<(), String> {
        verify_slab_circuit(&self.key, io, binding, profile, Destination::Offchain, proof).map_err(|e| format!("the program's proof: {e:?}"))
    }
}

macro_rules! guest {
    ($name:literal) => {
        Guest::load(
            include_bytes!(concat!("../../../panzk-zkvm/artifacts/rvlift_art/", $name, "/guest.slcl")),
            include_bytes!(concat!("../../../panzk-zkvm/artifacts/rvlift_art/", $name, "/guest.slrn")),
        )
    };
}

/// The program that draws pieces of `kind`, by its place in [`KINDS`].
pub fn piece_program(kind: u8) -> Option<&'static Guest> {
    static G: [OnceLock<Guest>; 3] = [const { OnceLock::new() }; 3];
    let load = [|| guest!("gen_art_agate"), || guest!("gen_art_bloom"), || guest!("gen_art_weave")];
    Some(G.get(usize::from(kind))?.get_or_init(load[usize::from(kind)]))
}

#[path = "collection/delivery.rs"]
pub mod delivery;
use delivery::{MOVE_ENVELOPE_PUB_WORDS, move_envelope_input, move_envelope_public_io};

static DELIVERY: OnceLock<Guest> = OnceLock::new();

/// The native and browser proofs share the exact circuit and witness order.
/// In a browser the pair is authenticated by the caller before installation.
pub fn delivery_guest() -> Result<&'static Guest, String> {
    if let Some(g) = DELIVERY.get() { return Ok(g); }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let key = include_bytes!("../../../panzk-zkvm/artifacts/studio_move/move_envelope.slbc");
        let run = include_bytes!("../../../panzk-zkvm/artifacts/studio_move/move_envelope.slrn");
        install_delivery(key, (&run[..]).into())?;
    }
    DELIVERY.get().ok_or_else(|| "missing Studio delivery program".into())
}

pub(super) fn install_delivery(bytes: &[u8], run: std::borrow::Cow<'static, [u8]>) -> Result<(), String> {
    let key = LoadedSlabCircuit::from_slbc_bytes(bytes).map_err(|e| format!("delivery circuit: {e:?}"))?;
    if key.pub_io_words().len() != MOVE_ENVELOPE_PUB_WORDS {
        return Err("wrong Studio delivery layout".into());
    }
    #[cfg(target_arch = "wasm32")]
    if *key.digest50() != crate::delivery_digest() {
        return Err("unregistered Studio delivery circuit".into());
    }
    let _ = DELIVERY.set(Guest { key, run });
    Ok(())
}

fn move_envelope_digest() -> Digest {
    #[cfg(target_arch = "wasm32")]
    { crate::delivery_digest() }
    #[cfg(not(target_arch = "wasm32"))]
    { delivery_guest().expect("registered Studio delivery").digest() }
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
    /// The digests of the programs' keys: those that draw, in the order of [`KINDS`], and the one that moves.
    pub pieces: [Digest; 3],
    pub moving: Digest,
}

impl CollectionKey {
    /// A collection of the pieces of the program this crate has.
    pub fn new(name: &str) -> Self {
        CollectionKey { name: name.into(), pieces: drawing(), moving: move_envelope_digest() }
    }

    pub fn digest(&self) -> Digest {
        digest50(b"solana-squared.vk.collection/v2", &[self.name.as_bytes(), self.pieces.as_flattened(), &self.moving])
    }

    /// Whether its programs are those this receiver has.
    fn known(&self) -> Result<(), String> {
        if self.pieces != drawing() || self.moving != move_envelope_digest() {
            return Err("a collection of programs this receiver does not have".into());
        }
        Ok(())
    }

    fn draws(&self, kind: u8) -> Result<&'static Guest, String> {
        self.known()?;
        piece_program(kind).ok_or_else(|| "there is no such program".into())
    }

    fn moves(&self) -> Result<&'static Guest, String> {
        self.known()?;
        delivery_guest()
    }
}

fn drawing() -> [Digest; 3] {
    static D: OnceLock<[Digest; 3]> = OnceLock::new();
    *D.get_or_init(|| [0, 1, 2].map(|k| piece_program(k).expect("a kind").digest()))
}

/// The name of the collection that every ledger's committee keeps (`solana_squared_node::names`), where anybody mints.
pub const STUDIO: &str = "Solana² studio";

/// The leaf of a number that no piece has.
const NO_PIECE: Digest = [0; 50];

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

// --- Legs ---

/// A piece as its artist hands it in.
#[derive(Clone, Debug)]
pub struct NewPiece {
    /// Which program drew it: the place in [`KINDS`].
    pub kind: u8,
    /// What the piece's program wrote.
    pub written: Box<[u8; WRITTEN]>,
    pub shown: bool,
    pub canvas: Box<[u64; CANVAS_WORDS]>,
    pub holder: Digest,
    pub envelope: Envelope,
    pub proof: SlabCircuitProof,
}

/// A piece as its holder hands it on.
#[derive(Clone, Debug)]
pub struct Handover {
    pub recipient: Hash,
    pub number: u64,
    pub before: Record,
    pub holder: Digest,
    pub envelope: Envelope,
    pub proof: SlabCircuitProof,
}

/// A mint or a move as its maker hands it in. Nothing in it is of the state it meets, so two people can mint at once: whoever keeps the collection
/// finds its place ([`Book::place`]).
#[derive(Clone, Debug)]
pub enum Given {
    New(Box<NewPiece>),
    On(Box<Handover>),
}

#[derive(Clone, Debug)]
pub struct Mint {
    pub piece: NewPiece,
    /// The process goes into the tree of processes.
    pub process: BatchInsertWitness,
    /// The siblings of the piece's number in the tree of pieces.
    pub path: Vec<Digest>,
}

#[derive(Clone, Debug)]
pub struct Transfer {
    pub piece: Handover,
    pub path: Vec<Digest>,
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
pub(super) fn mint_binding(key: &CollectionKey, account: &Key, record: &Record, envelope: &Envelope) -> Digest {
    digest50(b"solana-squared.collection.mint/v1", &[&key.digest(), account, &record.leaf(), &envelope.digest()])
}

pub(super) fn move_binding(key: &CollectionKey, account: &Key, tx: &Digest, number: u64, records: [&Record; 2], envelope: &Envelope) -> Digest {
    let [a, b] = records.map(Record::leaf);
    digest50(b"solana-squared.collection.move/v1", &[&key.digest(), account, tx, &number.to_le_bytes(), &a, &b, &envelope.digest()])
}

/// The record of the piece whose program wrote `written`, and its process.
pub(super) fn minted(kind: u8, written: &[u8; WRITTEN], shown: bool, holder: Digest) -> (Record, Digest) {
    let d = |k: usize| -> Digest { written[50 * k..50 * (k + 1)].try_into().expect("50 bytes") };
    (Record { kind, art: d(0), traits: d(2), cipher: d(3), content: d(4), shown, holder, moves: 0 }, d(1))
}

/// The root after leaf `number` of the tree of pieces goes from `old` to `new`; an error when it was not `old`.
fn replaced(root: &Digest, number: u64, path: &[Digest], old: Digest, new: Digest) -> Result<Digest, String> {
    if number >> DEPTH != 0 || path.len() != DEPTH || merkle_root_from_path(old, number, path) != *root {
        return Err("not the collection's piece of that number".into());
    }
    Ok(merkle_root_from_path(new, number, path))
}

fn canvas_matches(record: &Record, canvas: &[u64; CANVAS_WORDS]) -> bool {
    if record.shown {
        digest(&art::art_commit(canvas)) == record.art
    } else {
        digest(&art::cipher_commit(canvas)) == record.cipher
    }
}

impl NewPiece {
    /// The digest of the seed and settings, which a collection takes once.
    pub fn process(&self) -> Digest {
        minted(self.kind, &self.written, self.shown, self.holder).1
    }

    /// Make the piece that program `kind` draws from `secret`, for the address `to`, its picture `shown` or encrypted. `m` and `seed` are fresh randomness, for the envelope and the
    /// proof. `account` is the collection's.
    #[allow(clippy::too_many_arguments)]
    pub fn make(key: &CollectionKey, account: &Key, kind: u8, secret: &Secret, shown: bool, to: &Payee, profile: BinZkProfile, m: &Hash, seed: Hash) -> Result<Self, String> {
        let program = key.draws(kind)?;
        if secret.settings & art::SETTINGS_ZERO != 0 {
            return Err("bits of the settings that nothing reads are set".into());
        }
        let p = art::piece(KINDS[usize::from(kind)], secret);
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
        let (envelope, holder) = Envelope::seal(to, &p.content_key, p.traits, &p.trait_salt, m)?;
        let (record, _) = minted(kind, &written, shown, holder);
        let binding = mint_binding(key, account, &record, &envelope);
        let [a, b, c, d] = secret.seed;
        let proof = program.prove(&[a, b, c, d, secret.settings], &written[..], &binding, profile, seed)?;
        let canvas = if shown { Box::new(p.canvas) } else { cipher };
        Ok(NewPiece { kind, written, shown, canvas, holder, envelope, proof })
    }

    /// The piece's record and its process, once the canvas and the proof are checked: that the piece's program, on some private seed and settings, made it.
    pub fn check(&self, key: &CollectionKey, account: &Key, profile: BinZkProfile) -> Result<(Record, Digest), String> {
        let program = key.draws(self.kind)?;
        let (record, process) = minted(self.kind, &self.written, self.shown, self.holder);
        if !canvas_matches(&record, &self.canvas) {
            return Err("not the canvas the piece's program made".into());
        }
        program.check(&self.written[..], &mint_binding(key, account, &record, &self.envelope), profile, &self.proof)?;
        Ok((record, process))
    }
}

impl Handover {
    pub fn public_words(&self) -> [u64; MOVE_ENVELOPE_PUB_WORDS] {
        move_envelope_public_io(&self.before, &self.holder, &self.envelope, &self.recipient)
    }

    /// Give piece `number`, whose record is `before` and which is `held` under the spend key `sk`, to the address `to` in the transaction `tx`.
    #[allow(clippy::too_many_arguments)]
    pub fn make(
        key: &CollectionKey, account: &Key, tx: &Digest, number: u64, before: &Record, held: &Held, sk: &Hash, to: &Payee, profile: BinZkProfile, m: &Hash, seed: Hash,
    ) -> Result<Self, String> {
        let program = key.moves()?;
        let (envelope, holder) = Envelope::seal(to, &held.content_key, held.trait_word, &held.trait_salt, m)?;
        let after = moved(before, holder)?;
        let binding = move_binding(key, account, tx, number, [before, &after], &envelope);
        let recipient = sha3_256(&to.0);
        let input = move_envelope_input(sk, held, to, m);
        let io = move_envelope_public_io(before, &holder, &envelope, &recipient);
        let proof = program.prove_words(&input, &io, &binding, profile, seed)?;
        Ok(Handover { number, before: *before, holder, envelope, recipient, proof })
    }

    /// The move of `job`, in the transaction `tx`.
    pub fn of_job(key: &CollectionKey, tx: &Digest, job: &MoveJob) -> Result<Self, String> {
        let profile = level(job.level)?;
        Self::make(key, &job.account, tx, job.number, &job.before, &job.held, &job.sk, &job.to, profile, &job.m, job.seed)
    }

    /// The record after it, once the proof is checked: that whoever made it has the spend key behind the holder's tag.
    pub fn check(&self, key: &CollectionKey, account: &Key, tx: &Digest, profile: BinZkProfile) -> Result<Record, String> {
        let program = key.moves()?;
        let after = moved(&self.before, self.holder)?;
        program.check_words(&self.public_words(), &move_binding(key, account, tx, self.number, [&self.before, &after], &self.envelope), profile, &self.proof)?;
        Ok(after)
    }
}

/// The profile of proofs by its number in a [`MoveJob`].
pub fn level(n: u8) -> Result<BinZkProfile, String> {
    match n {
        0 => Ok(BinZkProfile::Everyday80),
        1 => Ok(BinZkProfile::Standard128),
        _ => Err("no such level of proofs".into()),
    }
}

pub(super) fn moved(before: &Record, holder: Digest) -> Result<Record, String> {
    Ok(Record { holder, moves: before.moves.checked_add(1).ok_or("a piece that moved too often")?, ..*before })
}

impl CollectionLeg {
    /// The state the leg leaves, once everything it says is checked. `account` is the collection's, `tx` the transaction's digest.
    pub fn check(&self, account: &Key, tx: &Digest, profile: BinZkProfile) -> Result<State, String> {
        let s = &self.before;
        match &self.action {
            CollectionMove::Mint(m) => {
                let (record, process) = m.piece.check(&self.key, account, profile)?;
                if m.process.statement.nullifiers != [process] {
                    return Err("another process goes into the tree".into());
                }
                verify_batch_witness_stateless(DEPTH, &s.processes, s.count + 1, &m.process).map_err(|e| format!("the process is not new: {e:?}"))?;
                let pieces = replaced(&s.pieces, s.count, &m.path, NO_PIECE, record.leaf())?;
                Ok(State { processes: m.process.post_root, pieces, count: s.count + 1 })
            }
            CollectionMove::Transfer(t) => {
                let after = t.piece.check(&self.key, account, tx, profile)?;
                let pieces = replaced(&s.pieces, t.piece.number, &t.path, t.piece.before.leaf(), after.leaf())?;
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
        self.take().map(|b| Envelope::from_bytes(&b))
    }
    fn key(&mut self) -> Option<CollectionKey> {
        let [n] = self.take()?;
        let name = String::from_utf8(self.rest(n.into())?.to_vec()).ok().filter(|s| s.len() <= 64)?;
        Some(CollectionKey { name, pieces: [self.take()?, self.take()?, self.take()?], moving: self.take()? })
    }
    fn record(&mut self) -> Option<Record> {
        Record::from_bytes(&self.take()?)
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

impl NewPiece {
    fn body(&self, b: &mut Vec<u8>) {
        b.push(self.kind);
        b.extend(&self.written[..]);
        b.push(self.shown as u8);
        self.canvas.iter().for_each(|w| b.extend(w.to_le_bytes()));
        b.extend(self.holder);
        self.envelope.write(b);
    }
}

impl Handover {
    fn body(&self, b: &mut Vec<u8>) {
        b.extend(self.number.to_le_bytes());
        self.before.write(b);
        b.extend(self.holder);
        b.extend(self.recipient);
        self.envelope.write(b);
    }
}

impl Given {
    /// All of it but the proof: whoever has the collection as it was has it as it is with this.
    pub fn body(&self) -> Vec<u8> {
        let mut b = Vec::new();
        match self {
            Given::New(p) => {
                b.push(0);
                p.body(&mut b);
            }
            Given::On(h) => {
                b.push(1);
                h.body(&mut b);
            }
        }
        b
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let proof = match self {
            Given::New(p) => &p.proof,
            Given::On(h) => &h.proof,
        };
        [self.body(), proof.to_wire_bytes()].concat()
    }

    /// `None` unless the bytes are one mint's or move's.
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = Reader(b);
        let proof = |b: &[u8]| SlabCircuitProof::from_wire_bytes(b).ok();
        Some(match r.take()? {
            [0] => {
                let [kind] = r.take()?;
                let (written, shown, canvas, holder, envelope) = (Box::new(r.take()?), r.flag()?, r.canvas()?, r.take()?, r.envelope()?);
                Given::New(Box::new(NewPiece { kind, written, shown, canvas, holder, envelope, proof: proof(r.0)? }))
            }
            [1] => {
                let (number, before, holder, recipient, envelope) = (r.u64()?, r.record()?, r.take()?, r.take()?, r.envelope()?);
                Given::On(Box::new(Handover { number, before, holder, recipient, envelope, proof: proof(r.0)? }))
            }
            _ => return None,
        })
    }
}

impl CollectionLeg {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = LEG_TAG.to_vec();
        b.push(self.key.name.len() as u8);
        b.extend(self.key.name.as_bytes());
        self.key.pieces.iter().chain([&self.key.moving, &self.before.processes, &self.before.pieces]).for_each(|d| b.extend(d));
        b.extend(self.before.count.to_le_bytes());
        let given = match &self.action {
            CollectionMove::Mint(m) => {
                let run = &m.process.runs[0];
                b.push(0);
                b.extend(run.slot.to_le_bytes());
                b.extend(run.pre_leaf.to_bytes());
                m.process.updates.iter().flat_map(|u| &u.siblings).chain(&m.path).for_each(|d| b.extend(d));
                Given::New(Box::new(m.piece.clone()))
            }
            CollectionMove::Transfer(t) => {
                b.push(1);
                t.path.iter().for_each(|d| b.extend(d));
                Given::On(Box::new(t.piece.clone()))
            }
        };
        b.extend(given.to_bytes());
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
                let (slot, leaf, head, tail, path) = (r.u64()?, GapLeaf { lo: r.take()?, hi: r.take()? }, r.path()?, r.path()?, r.path()?);
                let Given::New(piece) = Given::from_bytes(r.0)? else { return None };
                let (_, process) = minted(piece.kind, &piece.written, piece.shown, piece.holder);
                CollectionMove::Mint(Box::new(Mint { piece: *piece, process: insertion(&before, process, slot, leaf, head, tail), path }))
            }
            [1] => {
                let path = r.path()?;
                let Given::On(piece) = Given::from_bytes(r.0)? else { return None };
                CollectionMove::Transfer(Box::new(Transfer { piece: *piece, path }))
            }
            _ => return None,
        };
        Some(CollectionLeg { key, before, action })
    }
}

// --- The collection as its legs tell it ---

/// A collection as anybody rebuilds it from its legs, which is all that a mint or a move is made from besides secrets.
#[derive(Clone, Debug)]
pub struct Book<K = CollectionKey> {
    pub key: K,
    contents: Pieces,
    processes: Processes,
    pieces: Tree,
}

// Keep the read-only indexing API of the node and wallet. No mutable access to
// the columns can bypass the update of a cached root.
impl<K> std::ops::Deref for Book<K> {
    type Target = Pieces;

    fn deref(&self) -> &Pieces {
        &self.contents
    }
}

impl<K> Book<K> {
    pub fn new(key: K) -> Self {
        Book { key, contents: Pieces::default(), processes: Processes::new(), pieces: Tree::pieces() }
    }
}

impl Book {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = vec![self.key.name.len() as u8];
        b.extend(self.key.name.as_bytes());
        b.extend(self.key.pieces.as_flattened());
        b.extend(self.key.moving);
        b.extend((self.records.len() as u64).to_le_bytes());
        for (((process, r), canvas), e) in self.order.iter().zip(&self.records).zip(&self.canvases).zip(&self.envelopes) {
            b.extend(process);
            r.write(&mut b);
            canvas.iter().for_each(|w| b.extend(w.to_le_bytes()));
            e.write(&mut b);
        }
        b
    }

    /// Reconstruct the two roots and check each canvas against its record.
    /// The caller must compare [`Self::state`] with the ledger. Envelopes are
    /// outside that commitment and are checked by their holders in [`Envelope::open`].
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = Reader(b);
        let key = r.key()?;
        let mut book = Book::new(key);
        for _ in 0..r.u64().filter(|n| n >> DEPTH == 0)? {
            let (process, record, canvas) = (r.take()?, r.record()?, r.canvas()?);
            if !canvas_matches(&record, &canvas) {
                return None;
            }
            book.append(process, record, canvas, r.envelope()?).ok()?;
        }
        r.0.is_empty().then_some(book)
    }
}

impl<K> Book<K> {
    pub(super) fn mint_paths(&self, process: Digest) -> Result<(BatchInsertWitness, Vec<Digest>), String> {
        let before = self.state();
        let split = self.processes.witness(&before, process).map_err(|e| format!("the process has a piece: {e:?}"))?;
        Ok((split, self.pieces.path(before.count)))
    }

    pub(super) fn append(&mut self, process: Digest, record: Record, canvas: Box<[u64; CANVAS_WORDS]>, envelope: Envelope) -> Result<(), String> {
        let at = self.records.len();
        self.processes.insert(process, at as u64 + 1).map_err(|e| format!("{e:?}"))?;
        self.contents.order.set(at, process);
        self.contents.canvases.set(at, canvas);
        self.set_holder(at, record, envelope);
        Ok(())
    }

    fn set_holder(&mut self, at: usize, record: Record, envelope: Envelope) {
        self.pieces.set(at as u64, record.leaf());
        self.contents.records.set(at, record);
        self.contents.envelopes.set(at, envelope);
    }

    pub fn state(&self) -> State {
        State { processes: self.processes.tree.root, pieces: self.pieces.root, count: self.records.len() as u64 }
    }
}

impl Book {
    /// Take a leg in, which must be of this state and check.
    pub fn take(&mut self, account: &Key, tx: &Digest, leg: &CollectionLeg, profile: BinZkProfile) -> Result<(), String> {
        if leg.key != self.key || leg.before != self.state() {
            return Err("a leg of another collection or state".into());
        }
        let after = leg.check(account, tx, profile)?;
        let mut draft = self.clone();
        match &leg.action {
            CollectionMove::Mint(m) => {
                let (record, process) = minted(m.piece.kind, &m.piece.written, m.piece.shown, m.piece.holder);
                draft.append(process, record, m.piece.canvas.clone(), m.piece.envelope.clone())?;
            }
            CollectionMove::Transfer(t) => {
                let t = &t.piece;
                if self.records.get(t.number as usize) != Some(&t.before) {
                    return Err("the piece has moved since".into());
                }
                draft.set_holder(t.number as usize, moved(&t.before, t.holder)?, t.envelope.clone());
            }
        }
        self.publish(draft, after)
    }

    fn publish(&mut self, draft: Self, after: State) -> Result<(), String> {
        if draft.state() != after {
            return Err("the collection's state after".into());
        }
        *self = draft;
        Ok(())
    }

    /// The process of piece `number`.
    pub fn process(&self, number: u64) -> Option<&Digest> {
        self.order.get(number as usize)
    }

    /// Whether a piece of that process is here.
    pub fn has(&self, process: &Digest) -> bool {
        self.processes.has(process)
    }

    /// `given` as a leg of this state.
    pub fn place(&self, given: Given) -> Result<CollectionLeg, String> {
        let before = self.state();
        let action = match given {
            Given::New(piece) => {
                let (_, process) = minted(piece.kind, &piece.written, piece.shown, piece.holder);
                let (process, path) = self.mint_paths(process)?;
                CollectionMove::Mint(Box::new(Mint { piece: *piece, process, path }))
            }
            Given::On(piece) => {
                if self.records.get(piece.number as usize) != Some(&piece.before) {
                    return Err("the piece has moved since".into());
                }
                CollectionMove::Transfer(Box::new(Transfer { path: self.pieces.path(piece.number), piece: *piece }))
            }
        };
        Ok(CollectionLeg { key: self.key.clone(), before, action })
    }

    /// Mint the piece of `secret` ([`NewPiece::make`]).
    #[allow(clippy::too_many_arguments)]
    pub fn mint(&self, account: &Key, kind: u8, secret: &Secret, shown: bool, to: &Payee, profile: BinZkProfile, m: &Hash, seed: Hash) -> Result<CollectionLeg, String> {
        if self.has(&digest(&art::piece(*KINDS.get(usize::from(kind)).ok_or("there is no such program")?, secret).unique)) {
            return Err("the process has a piece".into());
        }
        self.place(Given::New(Box::new(NewPiece::make(&self.key, account, kind, secret, shown, to, profile, m, seed)?)))
    }

    /// Give piece `number` on ([`Handover::make`]).
    #[allow(clippy::too_many_arguments)]
    pub fn transfer(&self, account: &Key, tx: &Digest, number: u64, held: &Held, sk: &Hash, to: &Payee, profile: BinZkProfile, m: &Hash, seed: Hash) -> Result<CollectionLeg, String> {
        let before = self.records.get(number as usize).ok_or("no piece of that number")?;
        self.place(Given::On(Box::new(Handover::make(&self.key, account, tx, number, before, held, sk, to, profile, m, seed)?)))
    }
}

// --- One trait ---

/// The traits of a piece, by their numbers in a [`TraitProof`].
pub const TRAITS: [&str; 4] = ["rarity", "light", "detail", "palette"];

/// That trait number `which` of a piece is from `least` to `most`, both included.
#[derive(Clone, Debug)]
pub struct TraitProof {
    pub which: u8,
    pub least: u8,
    pub most: u8,
    pub proof: SlabCircuitProof,
}

impl TraitProof {
    fn written(of: &Record, which: u8, least: u8, most: u8) -> Vec<u8> {
        [&of.traits[..], &[which, least, most]].concat()
    }

    /// `asked` is what the proof is for: a verifier's challenge, so that it is of no use to anybody else.
    /// `traits` are the trait word and the salt of whoever holds the piece.
    #[allow(clippy::too_many_arguments)]
    pub fn prove(of: &Record, traits: (u64, [u64; 4]), which: u8, [least, most]: [u8; 2], asked: &[u8], profile: BinZkProfile, seed: Hash) -> Result<Self, String> {
        let (word, [a, b, c, d]) = traits;
        if which > 3 || !(least..=most).contains(&((word >> (8 * which)) as u8)) {
            return Err("the piece's trait is not between the bounds".into());
        }
        let input = [word, a, b, c, d, which.into(), least.into(), most.into()];
        let binding = digest50(b"solana-squared.collection.trait/v1", &[asked]);
        let proof = trait_program().prove(&input, &Self::written(of, which, least, most), &binding, profile, seed)?;
        Ok(TraitProof { which, least, most, proof })
    }

    pub fn check(&self, of: &Record, asked: &[u8], profile: BinZkProfile) -> Result<(), String> {
        let binding = digest50(b"solana-squared.collection.trait/v1", &[asked]);
        trait_program().check(&Self::written(of, self.which, self.least, self.most), &binding, profile, &self.proof)
    }
}
