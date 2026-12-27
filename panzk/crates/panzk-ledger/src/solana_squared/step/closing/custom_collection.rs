// SPDX-License-Identifier: AGPL-3.0-or-later
//! A creator's RV64 drawings under a single bound program account. The creator
//! registers the ordered program list once. Each public mint opens the selected
//! descriptor and checks its entire hiding transcript in the account program.
//! The node receives an ordinary bound ProgramCall.
//!
//! For each guest build a plan with `rv-arx whole ELF PLAN --input INPUT --no-port`
//! and run `rv-key words ELF PLAN OUT`. The five output digests are the canvas,
//! process ID, traits, encrypted canvas and content key, in that order.
//! Load the SLCL and its SLRN with `Guest::from_drawing`. Pin and load the
//! word SLBC and its SLRN with `WordGuest::registration` and `WordGuest::load`.
//! [Drawing::register] and [Mint::registration] pass complete inputs to
//! the trusted verifier emitter. Run `panzk-verifier-emit --hiding DIR`
//! for the drawing and `panzk-verifier-emit --descriptor DIR` for the mint.
//! The outer shape is independent of the account address, so a sample
//! mint supplies it before [Deployment::deploy] derives the address.
//! For an actual account, prepare against [Binding::for_batch], prove and
//! append. Publish the new book only after the transaction is accepted.
//! The `creator_mint_closes` test exercises the sequence on a batch.
//!
//! On the network, use the same bound program actions as other creators.
//! Send `CreateAccount` with `deployment.key().bound_vk()`, the short
//! commitment of the empty book, the account number and no signer.
//! For a mint, build the binding from the latest account and slot. Send
//! `AcrossInstances` with the same salt, zero fee and one leg containing
//! the account, the short commitment of the new book, zero lamports,
//! asset and amount, and `AcrossProof::Proven` holding the hex encoding
//! of `ProvenLeg::node_bytes()`. Share the drawing pins and public piece
//! data separately. The ledger stores the commitment.

use std::sync::OnceLock;

use dsig_field::keccak::digest50_to_words;
use dsig_realcrypto::mlkem_diversified::Address as Payee;

use super::directory::Binding;
use super::{Claim, Place, ProvenKey, ProvenLeg};
use crate::bushel_host::digest50;
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::solana_squared::collection::{
    Book, Envelope, art, digest, minted, word_guest::WordGuest,
};
use crate::solana_squared::Digest;
use crate::solana_squared::step::{
    Auth, Batch, FUEL, Moves, Root, StepError, StepLeg, Transaction, ZERO, chain, h,
    last_wire::{LastWireProof, hiding}, narrow, short, tx_of, wide,
};
use crate::verifier_machine::Descriptor;

pub const MAX_PROGRAMS: usize = 64;
const PROGRAM_TREE_DEPTH: usize = 6;

/// Depth-6 LSB-first binary Merkle root over `1..=64` RV64 program verifier descriptors,
/// matching Lean `PanZk.Zkvm.SolanaSquared.CustomCollection.climbProgTree` bit-for-bit.
fn program_tree_root(shapes: &[Root]) -> Root {
    let mut level = [ZERO; MAX_PROGRAMS];
    for (dst, &src) in level.iter_mut().zip(shapes.iter()) {
        *dst = src;
    }
    let mut len = MAX_PROGRAMS;
    for _ in 0..PROGRAM_TREE_DEPTH {
        let half = len / 2;
        for i in 0..half {
            level[i] = h(level[2 * i], level[2 * i + 1]);
        }
        len = half;
    }
    level[0]
}

/// Depth-6 LSB-first Merkle siblings opening leaf `kind < 64` to [`program_tree_root`].
fn program_tree_siblings(shapes: &[Root], kind: usize) -> Result<[Root; PROGRAM_TREE_DEPTH], StepError> {
    if kind >= shapes.len() || shapes.len() > MAX_PROGRAMS {
        return Err(StepError::Refused);
    }
    let mut level = [ZERO; MAX_PROGRAMS];
    for (dst, &src) in level.iter_mut().zip(shapes.iter()) {
        *dst = src;
    }
    let mut sibs = [ZERO; PROGRAM_TREE_DEPTH];
    let mut idx = kind;
    let mut len = MAX_PROGRAMS;
    for slot in &mut sibs {
        *slot = level[idx ^ 1];
        let half = len / 2;
        for i in 0..half {
            level[i] = h(level[2 * i], level[2 * i + 1]);
        }
        idx >>= 1;
        len = half;
    }
    Ok(sibs)
}

/// Files for the trusted Lean verifier emitter.
pub type Inputs = Vec<(&'static str, String)>;

/// Derive these pins from a trusted lift of the chosen executable. Arity
/// alone cannot establish that a circuit implements the creator's ELF.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Drawing {
    pin: Digest,
    shape: Root,
}

impl Drawing {
    pub fn register(
        guest: &WordGuest<'_>,
        emit_hiding: impl FnOnce(Inputs) -> Result<Descriptor, StepError>,
    ) -> Result<(Self, Descriptor), StepError> {
        if guest.circuit().pub_io_words().len() != 250 {
            return Err(StepError::Shape("drawing registration"));
        }
        let receiver = emit_hiding(hiding::files(guest.circuit(), 50)?)?;
        let drawing = Self { pin: guest.drawing_pin(), shape: receiver.digest() };
        Ok((drawing, receiver))
    }
}

/// Immutable program order and domain of a creator's mint account.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Collection {
    drawings: Vec<Drawing>,
    digest: Digest,
}

impl Collection {
    pub fn new(name: &str, drawings: Vec<Drawing>) -> Result<Self, StepError> {
        if name.is_empty() || name.len() > 64 || !(1..=MAX_PROGRAMS).contains(&drawings.len())
            || drawings.iter().enumerate().any(|(i, d)| {
                d.shape == ZERO || drawings[..i].iter().any(|prev| prev.pin == d.pin)
            })
        {
            return Err(StepError::Shape("collection registration"));
        }
        let pins: Vec<_> = drawings.iter().flat_map(|d| d.pin).collect();
        let digest = digest50(b"solana-squared.studio.creator/v1", &[name.as_bytes(), &pins]);
        Ok(Self { drawings, digest })
    }

    fn shapes(&self) -> Vec<Root> {
        self.drawings.iter().map(|d| d.shape).collect()
    }

    fn terms(&self) -> Root {
        chain(&[short(&self.digest), program_tree_root(&self.shapes()), ZERO,
            [self.drawings.len() as u64, 0, 0, 0]])
    }
}

/// A mint-only account. A zero handover shape cannot authorize a leg.
pub struct Deployment {
    collection: Collection,
    key: ProvenKey,
    shape: Descriptor,
}

impl Deployment {
    pub fn key(&self) -> &ProvenKey {
        &self.key
    }

    pub fn deploy(&self, batch: &mut Batch, number: u64) -> Result<Root, StepError> {
        let vk = self.key.bound_vk();
        let mut draft = batch.clone();
        if !draft.ledger().is_registered(&vk) {
            draft.register(vk)?;
        }
        let empty = Book::new(self.collection.clone()).state();
        let account = draft.create(vk, None, short(&empty.commitment()), number)?;
        *batch = draft;
        Ok(account)
    }
}

fn program() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let bytes = include_bytes!("../../../../../panzk-zkvm/artifacts/studio_move/custom_collection_mint_bound.semstate");
        let book = SemVmProgram::from_lean_state_book_bytes(bytes).expect("creator mint book");
        assert_eq!(book.state_abi(), Some(StateAbi { nargs: 4, nouts: 17 }));
        book
    })
}

/// Prepared against one ledger position. Keep the draft private until the
/// receiver checks the proof and the matching transaction has been appended.
pub struct Mint {
    terms: Root,
    before: Root,
    after: Root,
    binding: Binding,
    child_shape: Root,
    arena: Vec<u64>,
    streams: [Vec<u64>; 4],
    draft: Book<Collection>,
}

impl Mint {
    /// The five expected digests come from the supplied drawing, including
    /// the process ID. The RV64 proof enforces all five against the private input.
    #[allow(clippy::too_many_arguments)]
    pub fn prepare(book: &Book<Collection>, binding: Binding, salt: Root, kind: u8,
        guest: &WordGuest<'_>, input: &[u64], piece: &art::Piece, to: &Payee,
        randomness: &[u8; 32], seed: [u8; 32]) -> Result<Self, StepError>
    {
        let key = &book.key;
        let which = usize::from(kind);
        let registration = key.drawings.get(which).ok_or(StepError::Refused)?;
        if registration.pin != guest.drawing_pin() || binding.tx != tx_of(&salt, &[], [binding.account].into_iter()) {
            return Err(StepError::Refused);
        }
        let mut cipher = piece.canvas;
        art::cipher(&piece.content_key, &mut cipher);
        let fields = [art::art_commit(&piece.canvas), piece.unique, art::trait_commit(piece.traits, &piece.trait_salt),
            art::cipher_commit(&cipher), art::key_commit(&piece.content_key)].map(|d| digest(&d));
        let written: &[u8; 250] = fields.as_flattened().try_into().expect("five digests");
        let (envelope, holder) = Envelope::seal(to, &piece.content_key, piece.traits, &piece.trait_salt, randomness)
            .map_err(|_| StepError::Refused)?;
        let (record, process) = minted(kind, written, true, holder);
        let (split, path) = book.mint_paths(process).map_err(|_| StepError::Refused)?;
        let [head, tail] = split.updates.as_slice() else { return Err(StepError::Refused) };
        if path.len() != 20 || head.siblings.len() != 20 || tail.siblings.len() != 20 {
            return Err(StepError::Shape("mint paths"));
        }
        let mut draft = book.clone();
        draft.append(process, record.clone(), Box::new(piece.canvas), envelope.clone()).map_err(|_| StepError::Refused)?;
        let account = wide(&binding.account);
        let context = digest50(b"solana-squared.collection.mint/v1",
            &[&key.digest, &account, &record.leaf(), &envelope.digest()]);
        let proof = guest.prove(input, written, &context, seed).map_err(|_| StepError::Refused)?;
        let public = written.map(u64::from);
        let streams = hiding::streams(guest.circuit(), &public, &context, &proof)?;
        let shapes = key.shapes();
        let before = book.state();
        let after = draft.state();
        let mut arena = Vec::with_capacity(1130);
        arena.extend(binding.tx);
        arena.extend(binding.account);
        arena.extend([binding.nonce, binding.slot, 0, shapes.len() as u64]);
        arena.extend(binding.instance);
        arena.extend(program_tree_root(&shapes));
        arena.extend(ZERO);
        arena.extend(registration.shape);
        for sibling in program_tree_siblings(&shapes, which)? {
            arena.extend(sibling);
        }
        arena.extend(ZERO);
        for d in [&key.digest, &before.processes, &before.pieces] {
            arena.extend(digest50_to_words(d));
        }
        arena.extend([before.count, u64::from(kind), 1]);
        for d in [&record.art, &record.traits, &record.cipher, &record.content, &holder] {
            arena.extend(digest50_to_words(d));
        }
        let mut bytes = Vec::new();
        envelope.write(&mut bytes);
        if bytes.len() != 1656 {
            return Err(StepError::Shape("mint envelope"));
        }
        arena.extend(bytes.as_chunks::<8>().0.iter().map(|b| u64::from_le_bytes(*b)));
        arena.push(0); // each paired traversal starts on the second word of a cell
        if arena.len() != 323 {
            return Err(StepError::Shape("mint arena"));
        }
        arena.extend(path.iter().flat_map(digest50_to_words));
        arena.extend(digest50_to_words(&process));
        arena.push(head.idx);
        for d in [&head.old_leaf.lo, &head.old_leaf.hi].into_iter().chain(&head.siblings).chain(&tail.siblings) {
            arena.extend(digest50_to_words(d));
        }
        if arena.len() != 765 {
            return Err(StepError::Shape("mint arena"));
        }
        arena.extend(piece.canvas);
        arena.extend(salt);
        arena.extend(ZERO); // no crossings
        for d in [&head.new_root, &tail.new_root, &after.pieces] {
            arena.extend(digest50_to_words(d));
        }
        if arena.len() != 1130 {
            return Err(StepError::Shape("mint arena"));
        }
        Ok(Self { terms: key.terms(), before: short(&before.commitment()), after: short(&after.commitment()),
            binding, child_shape: registration.shape, arena, streams, draft })
    }

    pub fn into_book(self) -> Book<Collection> {
        self.draft
    }

    fn with_child(&self, desc: &Descriptor) -> Result<Vec<u64>, StepError> {
        if desc.digest() != self.child_shape {
            return Err(StepError::Shape("wrong drawing verifier"));
        }
        let mut arena = self.arena.clone();
        arena[10] = desc.append_main_block(&mut arena, &self.streams)?;
        Ok(arena)
    }

    fn execute(&self, arena: Vec<u64>) -> Result<SemExecution, StepError> {
        let run = program().execute_with_args(9, 0, 0, &self.terms, FUEL, self.before, arena)?;
        let s = &run.statement;
        if s.outcome != SemOutcome::Ok || s.settled_root != self.after || s.outs != self.binding.outputs() {
            return Err(StepError::Refused);
        }
        Ok(run)
    }

    /// Run the actual registered hiding verifier and prove the resulting book.
    pub fn prove(&self, desc: &Descriptor, seed: [u8; 32]) -> Result<LastWireProof, StepError> {
        let exec = self.execute(self.with_child(desc)?)?;
        let mut room = crate::solana_squared::step::fold::root_room();
        room.activations.truncate(10);
        room.activations[1] = 27_136;
        room.activations[6] = 196_608;
        room.arena_words = 2_228_224;
        room.activations.push(60);
        if !SemTileCounts::of(&exec).fits(&room) {
            return Err(StepError::Shape("drawing exceeds the registered Studio room"));
        }
        let mut opening = crate::solana_squared::step::fold::FOLD_OPENING;
        opening.shape.log_inv_rate = 7;
        Ok(LastWireProof::of(program(), exec, opening, &room, seed)?)
    }

    /// Produce the outer descriptor from an execution of this mint book.
    pub fn registration(
        &self, child: &Descriptor, seed: [u8; 32],
        emit_descriptor: impl FnOnce(Inputs) -> Result<Descriptor, StepError>,
    ) -> Result<Deployment, StepError> {
        let sample = self.prove(child, seed)?;
        let shape = emit_descriptor(sample.files()?)?;
        shape.append_main_block(&mut Vec::new(), &sample.streams()?)?;
        let key = ProvenKey { terms: self.terms, shapes: vec![shape.digest()], asset: 0 };
        Ok(Deployment { collection: self.draft.key.clone(), key, shape })
    }

    /// Append the bound leg claim to `batch` under `ProvenKey::bound_vk` for `ClosingBook` lane-18 discharge.
    pub fn append_bound(
        &self,
        batch: &mut Batch,
        salt: Root,
        deployment: &Deployment,
        proof: LastWireProof,
    ) -> Result<ProvenLeg, StepError> {
        let key = &deployment.key;
        let shape = &deployment.shape;
        if key.shapes != [shape.digest()]
            || !std::ptr::eq(proof.program, program())
            || proof.statement.outcome != SemOutcome::Ok
            || proof.statement.args != key.terms
            || proof.statement.pre_root != self.before
            || proof.statement.settled_root != self.after
            || proof.statement.outs != self.binding.outputs()
        {
            return Err(StepError::Refused);
        }
        proof.verify()?;
        shape.append_main_block(&mut Vec::new(), &proof.streams()?)?;
        let account = self.binding.account;
        let held = batch.ledger().get(&account).and_then(|a| a.as_vk()).ok_or(StepError::Refused)?;
        if key.asset != 0
            || key.shapes.is_empty()
            || key.terms != self.terms
            || narrow(&held.vk) != Some(key.bound_vk())
            || narrow(&held.commitment) != Some(self.before)
            || self.binding.place() != Binding::for_batch(batch, account, salt)?.place()
        {
            return Err(StepError::Refused);
        }
        let mut next = batch.clone();
        let moves = Moves::lamports(0);
        let leg = StepLeg { key: account, commitment: self.after, moves, auth: Auth::Claimed };
        next.transaction(&Transaction { salt, legs: vec![leg], ..Transaction::default() })?;
        let [claim @ Claim::Leg { vk, before, commitment: post, moves: change, .. }] = &next.claims()[batch.claims().len()..]
        else {
            return Err(StepError::Refused);
        };
        if Place::of(batch.instance(), claim) != Some(self.binding.place())
            || *vk != key.bound_vk()
            || *before != self.before
            || *post != self.after
            || *change != moves
        {
            return Err(StepError::Refused);
        }
        let result = ProvenLeg { key: key.clone(), shape: shape.clone(), proof };
        let call = super::ProgramCall::from_node_bytes(&result.node_bytes()?).map_err(|_| StepError::Refused)?;
        call.check_node(batch.instance(), claim).map_err(|_| StepError::Refused)?;
        *batch = next;
        Ok(result)
    }
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn drawing_registration_and_paths() {
        let slots: Vec<_> = (1..=64).map(|n| [n, 2, 3, 4]).collect();
        let root = program_tree_root(&slots);
        for (i, &leaf) in slots.iter().enumerate() {
            let mut x = leaf;
            for (level, sib) in program_tree_siblings(&slots, i).unwrap().into_iter().enumerate() {
                x = if (i >> level) & 1 == 0 { h(x, sib) } else { h(sib, x) };
            }
            assert_eq!(x, root);
        }
        let pin = Drawing { pin: [1; 50], shape: slots[0] };
        assert!(Collection::new("empty", vec![]).is_err());
        assert!(Collection::new("zero", vec![Drawing { shape: ZERO, ..pin }]).is_err());
        assert!(Collection::new("large", vec![pin; 65]).is_err());
        assert!(Collection::new("duplicate", vec![pin, pin]).is_err());
        let drawings: Vec<_> = slots.iter().map(|&shape| Drawing { pin: [shape[0] as u8; 50], shape }).collect();
        let a = Collection::new("set", drawings.clone()).unwrap();
        let b = Collection::new("other", drawings).unwrap();
        assert_ne!(a.terms(), b.terms());
        assert!(program_tree_siblings(&slots, 64).is_err());
    }

    fn emit(label: &str, flag: &str, files: Vec<(&str, String)>) -> Descriptor {
        let emitter = std::env::var_os("SSQ_PROGRAM_EMITTER").map(std::path::PathBuf::from)
            .unwrap_or_else(|| std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../lean/.lake/build/bin/panzk-verifier-emit"));
        let dir = std::env::temp_dir().join(format!("studio-{label}-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        for (name, data) in files {
            std::fs::write(dir.join(name), data).unwrap();
        }
        assert!(std::process::Command::new(emitter).arg(flag).arg(&dir).status().unwrap().success());
        let desc = Descriptor::from_bytes(&std::fs::read(dir.join("verifier.desc")).unwrap()).unwrap();
        std::fs::remove_dir_all(dir).unwrap();
        desc
    }

    #[test]
    #[ignore = "build panzk-verifier-emit first, proves an RV64 mint and closes a batch"]
    fn creator_mint_closes() {
        use super::super::{Keys, ORDERS, ProgramCall, RIGHTS, SHAPE, Shown, closing_book};
        use crate::solana_squared::collection::{Guest, KINDS, Secret};
        use crate::solana_squared::step::{Ledger, fold::ROOMS, last_wire::tests::descriptor};
        use dreggference_wire::pool5::pool5_pk_prf;
        use dsig_realcrypto::mlkem_diversified::Wallet;

        // Register the actual lift of Weave in the creator's first slot.
        // The built-in collection assigns that slot to Agate.
        let src = Guest::from_drawing(
            include_bytes!("../../../../../panzk-zkvm/artifacts/rvlift_art/gen_art_weave/guest.slcl"),
            include_bytes!("../../../../../panzk-zkvm/artifacts/rvlift_art/gen_art_weave/guest.slrn").to_vec(),
        ).unwrap();
        let words = include_bytes!("../../../../../panzk-zkvm/artifacts/rvlift_art/gen_art_weave/guest.words.slbc");
        let order = include_bytes!("../../../../../panzk-zkvm/artifacts/rvlift_art/gen_art_weave/guest.words.slrn");
        let guest = WordGuest::load(&src, words, order, &WordGuest::registration(&src, words, order)).unwrap();
        let (pin, child) = Drawing::register(&guest, |files| Ok(emit("drawing", "--hiding", files))).unwrap();
        let collection = Collection::new("Weave only", vec![pin]).unwrap();
        let empty = Book::new(collection.clone());
        let pk = pool5_pk_prf(&[1; 32]);
        let wallet = Wallet::from_seed(&[2; 32], &pk);
        let to = wallet.address(&wallet.index(&[3; 8]));
        let piece = art::piece(KINDS[2], &Secret { seed: [1, 2, 3, 4], settings: 6 });
        let salt = [7; 4];
        let inst = [8; 4];
        let prepare = |at, fresh| Mint::prepare(&empty, at, salt, 0, &guest, &[1,2,3,4,6], &piece, &to, &[fresh; 32], [fresh+1; 32]).unwrap();
        // Determine the fixed outer shape before deriving the account address.
        let sample = prepare(Binding { account: ZERO, instance: inst, slot: 1, nonce: 0,
            tx: tx_of(&salt, &[], [ZERO].into_iter()) }, 11);
        let deployment = sample.registration(&child, [13; 32], |files| Ok(emit("mint", "--descriptor", files))).unwrap();
        let mut batch = Batch::new(inst, &Ledger::genesis(vec![], &[]).unwrap());
        batch.tick();
        let address = deployment.deploy(&mut batch, 0).unwrap();
        let mint = prepare(Binding::for_batch(&batch, address, salt).unwrap(), 16);
        let arena = mint.with_child(&child).unwrap();
        mint.execute(arena.clone()).unwrap();
        for i in [0, 4, 11, 24, 28, 78, 79, 115, 323, 485, 625, 765, 1101, 1109, 1116, 1123] {
            let mut bad = arena.clone();
            bad[i] ^= 1;
            assert!(mint.execute(bad).is_err(), "accepted tamper at word {i}");
        }
        let proof = mint.prove(&child, [18; 32]).unwrap();
        let leg = mint.append_bound(&mut batch, salt, &deployment, proof).unwrap();
        let book = mint.into_book();
        let open = book.envelopes[0].open(&wallet, &pk, &book.records[0]).unwrap();
        assert_eq!(open.content_key, piece.content_key);
        assert_eq!(book.state().count, 1);
        let replay = Binding::for_batch(&batch, address, salt).unwrap();
        assert!(Mint::prepare(&book, replay, salt, 0, &guest, &[1, 2, 3, 4, 6],
            &piece, &to, &[20; 32], [21; 32]).is_err());
        let bytes = leg.node_bytes().unwrap();
        println!("creator mint proof {} bytes", bytes.len());
        let call = ProgramCall::from_node_bytes(&bytes).unwrap();
        let [claim] = batch.claims() else { panic!("expected one mint") };
        call.check_node(&inst, claim).unwrap();
        let keys = Keys::new(descriptor("fold"), descriptor(SHAPE), descriptor(ORDERS), descriptor(RIGHTS), ROOMS.map(descriptor));
        // Registration and account creation both require the open room.
        let step = batch.proving_tape().prove_child("open", [19; 32]).unwrap();
        let run = closing_book().run(&inst, &keys, &step, &[Shown::Transmitted(claim, &call)]).unwrap();
        assert_eq!(run.statement.outcome, SemOutcome::Ok);
        assert_eq!(run.statement.outs[1..5], ZERO);
    }
}
