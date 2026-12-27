// SPDX-License-Identifier: AGPL-3.0-or-later
//! The directory, studio and door account. See Lean `SolanaSquaredDirectoryLeg`.
//!
//! The edit and gate programs verify an additional child. The edit receiver
//! must establish the table openings, authorizations and metadata transition.
//! The gate receiver must check the hiding presentation, issuer, subject and
//! policy (and, for trades, the spend and port). Their descriptors must come
//! from the deployment. Never source these pins from the proof or register
//! the programs against an unchecked receiver.

mod tags;
pub use tags::{Scoped, TagSet};

use std::sync::OnceLock;

use super::{Claim, Place, ProvenKey, ProvenLeg};
use crate::solana_squared::step::{Auth, Batch, Moves, StepLeg, Transaction, narrow, tx_of};

use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::solana_squared::step::{
    FUEL, Root, StepError, ZERO, chain, chain_from,
    closed::{directory::Replay, mosaic::Venue},
    h,
    last_wire::{LastOpening, LastWireProof},
};
use crate::uniform_blind_vc::{UniformBlindVcCircuit, UniformBlindVcStatement};
use crate::verifier_machine::Descriptor;
use dsig_slab::mosaic_vk::MosaicVkArtifact;
use dsig_binfield::BinTarget;
use dsig_sheetpan::sorted_gap_nft::{
    BatchInsertProof, BatchInsertWitness, SortedGapTree, prove_batch_nullifier_insert, verify_batch_nullifier_insert,
};
use crate::solana_squared::oblivious_directory_account::Directory;
use oblivious_naming::vpir::{DirectoryPreimage, account_shape};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Frame {
    pub directory: Root,
    pub studio: Root,
    pub doors: Root,
    pub config: Root,
}

impl Frame {
    pub fn directory_leaf(state: &Directory, metadata: Root) -> Root {
        h(crate::solana_squared::step::short(&state.commitment()), metadata)
    }

    pub fn commitment(&self) -> Root {
        chain(&[self.directory, self.studio, self.doors, self.config])
    }
}

/// The terms of the bound key. The authority root commits to the network's
/// policy and setup. The remaining roots are verifier descriptor names.
#[derive(Clone, Copy, Debug)]
pub struct Pins {
    pub authority: Root,
    pub edit: Root,
    pub gate: Root,
    /// The four hiding guest descriptors under the collection key.
    pub studio: Root,
}

impl Pins {
    pub fn config(self) -> Root {
        chain(&[self.authority, self.edit, self.gate, self.studio])
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Binding {
    pub instance: Root,
    pub tx: Root,
    pub account: Root,
    pub nonce: u64,
    pub slot: u64,
}

impl Binding {
    /// Build from the ledger before proving. No part of the place is
    /// taken from a receipt supplied by a client.
    pub fn for_batch(batch: &Batch, account: Root, salt: Root) -> Result<Self, StepError> {
        let held = batch.ledger().get(&account).and_then(|a| a.as_vk()).ok_or(StepError::Refused)?;
        Ok(Self {
            instance: *batch.instance(),
            account,
            tx: tx_of(&salt, &[], std::iter::once(account)),
            nonce: held.nonce,
            slot: batch.ledger().slot,
        })
    }

    fn place(self) -> Place {
        Place { tx: self.tx, key: self.account, nonce: self.nonce, slot: self.slot, inst: self.instance }
    }

    fn outputs(self) -> [u64; 17] {
        let mut out = [0; 17];
        out[3..].copy_from_slice(&self.place().outs());
        out
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u64)]
enum Kind {
    Seal,
    Edit,
    Scoped,
    Trade,
    Mint,
    Move,
}

impl Kind {
    fn program(self) -> &'static SemVmProgram {
        static BOOKS: [OnceLock<SemVmProgram>; 6] = [const { OnceLock::new() }; 6];
        BOOKS[self as usize].get_or_init(|| {
            macro_rules! book {
                ($name:literal) => {
                    include_bytes!(concat!("../../../../../panzk-zkvm/artifacts/polytope_margin/", $name, ".semstate")).as_slice()
                };
            }
            let bytes = match self {
                Self::Seal => book!("directory_seal"),
                Self::Edit => book!("directory_edit"),
                Self::Scoped => book!("credential_scoped"),
                Self::Trade => book!("credential_trade"),
                Self::Mint => include_bytes!("../../../../../panzk-zkvm/artifacts/sem_vm/studio_mint_bound.semstate").as_slice(),
                Self::Move => include_bytes!("../../../../../panzk-zkvm/artifacts/sem_vm/studio_move_bound.semstate").as_slice(),
            };
            let b = SemVmProgram::from_lean_state_book_bytes(bytes).expect("composite state book");
            assert_eq!(b.state_abi(), Some(StateAbi { nargs: 4, nouts: 17 }));
            b
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Request {
    pub descriptor: Root,
    pub config: Root,
    pub pre: Root,
    pub post: Root,
}

#[derive(Clone, Copy, Debug)]
pub struct Doors {
    pub standing: Root,
    pub history: Root,
    pub tags: Root,
}

impl Doors {
    pub fn commitment(self) -> Root {
        h(self.standing, h(self.history, self.tags))
    }
}

/// The same 256 siblings, least significant bit first, must open the
/// empty leaf before and the consumed leaf after. No tag can be cleared.
pub fn enter(tags: Root, scope: Root, tag: Root, path: &[Root; 256]) -> Result<Root, StepError> {
    let index = h(scope, tag);
    if scope == ZERO || tag == ZERO || index == ZERO {
        return Err(StepError::Refused);
    }
    let mut old = ZERO;
    let mut new = index;
    for (i, &s) in path.iter().enumerate() {
        let up = |v| if (index[i / 64] >> (i % 64)) & 1 == 0 { h(v, s) } else { h(s, v) };
        old = up(old);
        new = up(new);
    }
    if old != tags {
        return Err(StepError::Refused);
    }
    Ok(new)
}

fn credential_key() -> Root {
    static KEY: OnceLock<Root> = OnceLock::new();
    *KEY.get_or_init(|| {
        let circuit = UniformBlindVcCircuit::load().expect("pinned UniformBlindVC circuit");
        let digest = MosaicVkArtifact::from_circuit(circuit.circuit()).vk;
        std::array::from_fn(|i| u64::from_le_bytes(digest[8 * i..8 * i + 8].try_into().unwrap()))
    })
}

/// The hiding proof descriptors, in Studio program order. A receiver
/// derives these from the registered word circuits. Zero disables a guest.
#[derive(Clone, Copy, Debug)]
pub struct StudioKeys(pub [Root; 4]);

impl StudioKeys {
    pub fn pin(self) -> Root {
        use crate::solana_squared::collection::{CollectionKey, STUDIO};
        let d = dsig_field::keccak::digest50_to_words(&CollectionKey::new(STUDIO).digest());
        chain_from(chain(&[[d[0],d[1],d[2],d[3]], [d[4],d[5],d[6],0]]), &self.0)
    }
}

/// One non-membership and insertion proof over the living directory's
/// compact index. Rebuild in record order, exactly as vpir::Index does.
/// Merkle slots are dense even when the encrypted rows retain holes.
/// A lease expiration is a separate transition before the insertion.
pub struct GapInsert {
    witness: BatchInsertWitness,
    prior: DirectoryPreimage,
    next: DirectoryPreimage,
}

impl GapInsert {
    fn from_replay(prior: DirectoryPreimage, next: &Directory) -> Result<Self, StepError> {
        let (added, entries) = next.live_entries().split_last().ok_or(StepError::Refused)?;
        let mut tree = SortedGapTree::new(32).map_err(|_| StepError::Refused)?;
        for entry in entries {
            tree.apply_batch(&[entry.name_key]).map_err(|_| StepError::Refused)?;
        }
        let witness = tree.apply_batch(&[added.name_key]).map_err(|_| StepError::Refused)?;
        Ok(Self { witness, prior, next: next.preimage() })
    }

    pub fn prove(&self, seed: [u8; 32]) -> Result<BatchInsertProof, StepError> {
        prove_batch_nullifier_insert(&self.witness, BinTarget::Qrom128, seed).map_err(|_| StepError::Refused)
    }

    /// Check both exact account preimages. Record order and all existing
    /// records must agree. A proof cannot supply its own public statement.
    fn verify(&self, scope: [u8; 32], rows: &[Vec<u8>], proof: &BatchInsertProof) -> Result<(), StepError> {
        let (_, prefix) = rows.split_last().ok_or(StepError::Refused)?;
        let prior = account_shape(scope, &self.prior, prefix).map_err(|_| StepError::Refused)?.root;
        let next = account_shape(scope, &self.next, rows).map_err(|_| StepError::Refused)?.root;
        let w = &self.witness;
        if prior.directory_scope != next.directory_scope || prior.depth != w.statement.depth || next.depth != prior.depth
            || prior.gap_root != w.pre_root || next.gap_root != w.post_root
            || prior.next_free_idx != w.pre_next_free_idx || next.next_free_idx != w.post_next_free_idx
            || prior.gap_state_digest != w.statement.pre_state_digest || next.gap_state_digest != w.statement.post_state_digest
            || proof.run_lengths != [1]
        {
            return Err(StepError::Refused);
        }
        verify_batch_nullifier_insert(&w.statement, proof, BinTarget::Qrom128).map_err(|_| StepError::Refused)
    }
}

/// Only a candidate. The checked receiver's proof is needed to execute it.
pub struct Candidate {
    kind: Kind,
    before: Frame,
    after: Frame,
    binding: Binding,
    request: Option<Request>,
    gap: Option<Box<GapInsert>>,
    guest: Option<Root>,
    arena: Vec<u64>,
}

impl Candidate {
    fn prepare(kind: Kind, pins: Pins, binding: Binding, before: Frame, after: Frame, extra: [Root; 2], fact: Root) -> Result<Self, StepError> {
        let config = pins.config();
        if config != before.config {
            return Err(StepError::Refused);
        }
        let Binding { instance, tx, account, nonce, slot } = binding;
        let request = if matches!(kind, Kind::Seal | Kind::Mint | Kind::Move) {
            None
        } else {
            let descriptor = match kind {
                Kind::Edit => pins.edit,
                Kind::Scoped | Kind::Trade => pins.gate,
                Kind::Seal | Kind::Mint | Kind::Move => unreachable!(),
            };
            if descriptor == ZERO {
                return Err(StepError::Shape("no receiver for this action"));
            }
            Some(Request {
                descriptor,
                config,
                pre: chain_from(before.commitment(), &[instance, tx, account, [nonce, slot, kind as u64, 0]]),
                post: h(after.commitment(), fact),
            })
        };
        let arena = [
            tx,
            account,
            [nonce, slot, 0, 0],
            pins.authority,
            pins.edit,
            pins.gate,
            pins.studio,
            before.directory,
            before.studio,
            before.doors,
            extra[0],
            extra[1],
            instance,
        ]
        .as_flattened()
        .to_vec();
        Ok(Self { kind, before, after, binding, request, gap: None, guest: None, arena })
    }

    pub fn directory(pins: Pins, binding: Binding, before: Frame, metadata: [Root; 2], replay: &Replay) -> Result<Self, StepError> {
        let (venue, words) = replay.opening().map_err(|_| StepError::Refused)?;
        // opening() returns the checked public projection, not the
        // entire witness that the VM receives below.
        let (kind, start) = match venue {
            Venue::DirectorySeal if words.len() == 9 && metadata[0] == metadata[1] && words[0] == binding.slot => (Kind::Seal, 1),
            Venue::DirectoryEdit if words.len() == 28 && words[2] == binding.slot => (Kind::Edit, 20),
            _ => return Err(StepError::Refused),
        };
        let a = words[start..start + 4].try_into().unwrap();
        let b = words[start + 4..].try_into().unwrap();
        if h(a, metadata[0]) != before.directory {
            return Err(StepError::Refused);
        }
        let after = Frame { directory: h(b, metadata[1]), ..before };
        let fact = if kind == Kind::Edit {
            chain_from(chain(&[venue.registration().step_key(), a, b, metadata[0], metadata[1]]), words[..20].as_chunks::<4>().0)
        } else {
            ZERO
        };
        let mut candidate = Self::prepare(kind, pins, binding, before, after, metadata, fact)?;
        if let Some((prior, next)) = replay.insertion() {
            candidate.gap = Some(Box::new(GapInsert::from_replay(*prior, next)?));
        }
        candidate.arena.extend_from_slice(&replay.witness);
        candidate.arena.resize(candidate.arena.len().next_multiple_of(4), 0);
        Ok(candidate)
    }

    /// A zero-scope trade has no path and must carry a port. A scoped act
    /// always opens the tag set. Neither form accepts a native verdict.
    pub fn door(
        pins: Pins,
        binding: Binding,
        before: Frame,
        doors: Doors,
        statement: &UniformBlindVcStatement,
        subject: Root,
        path: Option<&[Root; 256]>,
    ) -> Result<(Self, Doors), StepError> {
        if doors.commitment() != before.doors || statement.eff_expiry < binding.slot {
            return Err(StepError::Refused);
        }
        let mut words = statement.pub_io();
        let scope = words[19..23].try_into().unwrap();
        let tag = words[23..27].try_into().unwrap();
        let (kind, tags) = match path {
            Some(p) => (Kind::Scoped, enter(doors.tags, scope, tag, p)?),
            None if scope == ZERO && tag == ZERO && statement.bus_port_commit != [0; 32] => (Kind::Trade, doors.tags),
            None => return Err(StepError::Refused),
        };
        words.push(0);
        words.extend(subject);
        let fact = chain_from(chain(&[credential_key(), doors.standing]), words.as_chunks::<4>().0);
        let next = Doors { tags, history: h(doors.history, fact), ..doors };
        let after = Frame { doors: next.commitment(), ..before };
        let mut candidate = Self::prepare(kind, pins, binding, before, after, [doors.standing, doors.history], fact)?;
        candidate.arena.extend(words);
        candidate.arena.extend(doors.tags);
        if let Some(p) = path {
            candidate.arena.extend_from_slice(p.as_flattened());
        }
        Ok((candidate, next))
    }

    /// The same leaf and two tree witnesses used by the browser-facing
    /// collection. Guest verification by the host is a preflight. As for
    /// an edit, the bound program additionally requires the receiver child.
    pub fn studio(pins: Pins, keys: StudioKeys, binding: Binding, before: Frame,
                  leg: &crate::solana_squared::collection::CollectionLeg,
                  profile: dsig_binfield::BinZkProfile) -> Result<Self, StepError> {
        use super::studio::{Beside, Update};
        use crate::solana_squared::collection::CollectionMove;
        let which = match &leg.action {
            CollectionMove::Mint(m) => usize::from(m.piece.kind),
            CollectionMove::Transfer(_) => 3,
        };
        let guest = keys.0.get(which).copied().filter(|d| *d != ZERO).ok_or(StepError::Shape("unregistered Studio guest"))?;
        if pins.studio != keys.pin() || before.config != pins.config() || before.studio != super::super::short(&leg.before.commitment()) {
            return Err(StepError::Refused);
        }
        let beside = Beside { directory: before.directory, doors: before.doors, config: before.config };
        let update = Update::checked(&binding.instance, beside, leg, profile).map_err(|_| StepError::Refused)?;
        let (mint, studio, _, tape) = update.into_parts();
        let kind = if mint { Kind::Mint } else { Kind::Move };
        let mut candidate = Self::prepare(kind, pins, binding, before, Frame { studio, ..before }, [ZERO; 2], ZERO)?;
        candidate.guest = Some(guest);
        candidate.arena.extend_from_slice(keys.0.as_flattened());
        candidate.arena.extend(tape);
        Ok(candidate)
    }

    pub fn insertion(&self) -> Option<&GapInsert> { self.gap.as_deref() }

    /// Native preflight for a direct registration or successful forced
    /// drain. The bound edit receiver must still authenticate the tables,
    /// metadata and authority under its independently pinned descriptor.
    pub fn check_insertion(&mut self, scope: [u8; 32], rows: &[Vec<u8>], proof: &BatchInsertProof) -> Result<(), StepError> {
        let instance = crate::solana_squared::step::wide(&self.binding.instance);
        if scope != oblivious_naming::ledger::scope(instance[..32].try_into().unwrap()) {
            return Err(StepError::Refused);
        }
        self.insertion().ok_or(StepError::Refused)?.verify(scope, rows, proof)?;
        self.gap = None;
        Ok(())
    }

    pub fn after(&self) -> Frame {
        self.after
    }
    pub fn request(&self) -> Option<Request> {
        self.request
    }

    fn execute(&self, arena: Vec<u64>) -> Result<SemExecution, StepError> {
        let entry = if self.kind == Kind::Seal { 0 } else { 9 };
        let run = self.kind.program().execute_with_args(entry, 0, 0, &self.before.config, FUEL, self.before.commitment(), arena)?;
        let s = &run.statement;
        if s.outcome != SemOutcome::Ok || s.settled_root != self.after.commitment() || s.outs != self.binding.outputs() {
            return Err(StepError::Refused);
        }
        Ok(run)
    }

    /// A descriptor is recorded once for a room. An invocation cannot
    /// choose a new proof shape by changing the size of its evidence.
    pub fn room(&self) -> SemTileCounts {
        if self.kind == Kind::Seal {
            return SemTileCounts { activations: vec![1], arena_words: 4096, hash_ops: 16 };
        }
        let mut room = crate::solana_squared::step::fold::root_room();
        room.activations.truncate(10);
        room
    }

    pub fn prove(&self, receiver: Option<(&Descriptor, &LastWireProof)>, seed: [u8; 32]) -> Result<LastWireProof, StepError> {
        if self.gap.is_some() {
            return Err(StepError::Shape("missing directory insertion proof"));
        }
        if self.guest.is_some() {
            return Err(StepError::Shape("a Studio leg requires a hiding guest proof"));
        }
        let mut arena = self.arena.clone();
        match (self.request, receiver) {
            (None, None) => (),
            (Some(r), Some((desc, proof)))
                if desc.digest() == r.descriptor
                    && proof.statement.args == r.config
                    && proof.statement.pre_root == r.pre
                    && proof.statement.settled_root == r.post =>
            {
                arena[10] = desc.append_main_block(&mut arena, &proof.streams()?)?;
            }
            _ => return Err(StepError::Shape("missing or mismatched directory receiver")),
        }
        self.prove_arena(arena, seed)
    }

    /// Check the four transcript streams of a hiding child under the
    /// selected descriptor. The bound book compares the child's entire
    /// public output and the seven context words with the update.
    pub fn prove_studio(&self, desc: &Descriptor, streams: &[Vec<u64>; 4], seed: [u8; 32]) -> Result<LastWireProof, StepError> {
        if self.guest != Some(desc.digest()) {
            return Err(StepError::Shape("wrong Studio guest"));
        }
        let mut arena = self.arena.clone();
        arena[10] = desc.append_main_block(&mut arena, streams)?;
        self.prove_arena(arena, seed)
    }

    /// Append one no-port leg under the deployment's bound key. The
    /// resulting claim must be consumed with Discharge::Bound. Full
    /// descriptor verification happens in the closing book.
    pub fn append_bound(&self, batch: &mut Batch, salt: Root, key: &ProvenKey,
        shape: &Descriptor, proof: LastWireProof) -> Result<ProvenLeg, StepError>
    {
        if self.gap.is_some() || !key.shapes.contains(&shape.digest()) || !std::ptr::eq(proof.program, self.kind.program())
            || proof.statement.outcome != SemOutcome::Ok
            || proof.statement.args != key.terms || proof.statement.pre_root != self.before.commitment()
            || proof.statement.settled_root != self.after.commitment() || proof.statement.outs != self.binding.outputs()
        {
            return Err(StepError::Refused);
        }
        proof.verify()?;
        // Make sure this descriptor can actually consume the wire streams.
        shape.append_main_block(&mut Vec::new(), &proof.streams()?)?;
        *batch = self.claimed(batch, salt, key)?;
        Ok(ProvenLeg { key: key.clone(), shape: shape.clone(), proof })
    }

    fn claimed(&self, batch: &Batch, salt: Root, key: &ProvenKey) -> Result<Batch, StepError> {
        let account = self.binding.account;
        let held = batch.ledger().get(&account).and_then(|a| a.as_vk()).ok_or(StepError::Refused)?;
        if key.asset != 0 || key.shapes.is_empty() || key.terms != self.before.config
            || narrow(&held.vk) != Some(key.bound_vk()) || narrow(&held.commitment) != Some(self.before.commitment())
            || self.binding.place() != Binding::for_batch(batch, account, salt)?.place()
        {
            return Err(StepError::Refused);
        }
        let mut next = batch.clone();
        let moves = Moves::lamports(0);
        let commitment = self.after.commitment();
        let leg = StepLeg { key: account, commitment, moves, auth: Auth::Claimed };
        next.transaction(&Transaction { salt, legs: vec![leg], ..Transaction::default() })?;
        let [claim @ Claim::Leg { vk, before, commitment: post, moves: change, .. }] = &next.claims()[batch.claims().len()..]
            else { return Err(StepError::Refused) };
        if Place::of(batch.instance(), claim) != Some(self.binding.place()) || *vk != key.bound_vk()
            || *before != self.before.commitment() || *post != commitment || *change != moves {
            return Err(StepError::Refused);
        }
        Ok(next)
    }

    fn prove_arena(&self, arena: Vec<u64>, seed: [u8; 32]) -> Result<LastWireProof, StepError> {
        let exec = self.execute(arena)?;
        let room = self.room();
        if !SemTileCounts::of(&exec).fits(&room) {
            return Err(StepError::Shape("composite proof exceeds its room"));
        }
        Ok(LastWireProof::of(self.kind.program(), exec, LastOpening::ROOM, &room, seed)?)
    }
}

/// The transcript of a Studio handover's proof, as the account's bound program reads it.
pub fn handover_streams(guest: &crate::solana_squared::collection::word_guest::WordGuest, h: &crate::solana_squared::collection::word_guest::HandoverProof) -> Result<[Vec<u64>; 4], String> {
    crate::solana_squared::step::last_wire::hiding::streams(guest.circuit(), &h.public, &h.context, &h.proof).map_err(|e| format!("Move transcript: {e:?}"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solana_squared::credentials::{
        Admission, CredentialPolicy, Issuer, Presentation, ScopedActionBook, Standing, Venue as Door, claim, present, scope_id,
    };
    use crate::solana_squared::oblivious_directory_account::{Action, Directory, Judge, Mode};
    use crate::solana_squared::step::short;
    use crate::uniform_blind_vc::vc_hold;

    const PINS: Pins = Pins { authority: [3; 4], edit: [4; 4], gate: [5; 4], studio: [6; 4] };
    const AT: Binding = Binding { instance: [1, 2, 3, 4], tx: [5, 6, 7, 8], nonce: 8, slot: 17, account: [9, 10, 11, 12] };
    const META: Root = [86; 4];
    struct Clock;
    impl Judge for Clock {
        fn home(&self) -> [u8; 50] {
            [0; 50]
        }
        fn certified_key(&self, _: &[u8; 50], _: &[u8; 50], _: &[u8]) -> Option<(Mode, [u8; 50])> {
            None
        }
    }

    fn frame(d: &Directory) -> Frame {
        Frame { directory: h(short(&d.commitment()), META), studio: [8; 4], doors: [9; 4], config: PINS.config() }
    }

    fn run(c: &Candidate, arena: Vec<u64>) -> SemExecution {
        let entry = if c.kind == Kind::Seal { 0 } else { 9 };
        c.kind.program().execute_with_args(entry, 0, 0, &c.before.config, FUEL, c.before.commitment(), arena).unwrap()
    }

    // Exercise the actual VM with no child, bypassing Candidate::prove's
    // early refusal. Also make sure it reached the *right* request.
    fn refuses_omission(c: &Candidate) {
        let request = c.request().unwrap();
        assert!(c.prove(None, [0; 32]).is_err());
        assert_ne!(run(c, c.arena.clone()).statement.outcome, SemOutcome::Ok);
        let mut arena = c.arena.clone();
        arena[10] = 1; // odd base, refused inside Fold.childM
        let exec = run(c, arena);
        assert_ne!(exec.statement.outcome, SemOutcome::Ok);
        let computed = |r| exec.hash_ops.iter().any(|(_, output)| *output == r);
        assert!(computed(request.pre), "incorrect leg binding");
        assert!(computed(request.post), "incorrect fact or successor");
    }

    #[test]
    fn studio_binds_a_mint_and_a_transfer_to_their_receiver() {
        use crate::solana_squared::collection::{Book, CollectionKey, Secret, STUDIO};
        use dreggference_wire::pool5::pool5_pk_prf;
        use dsig_realcrypto::mlkem_diversified::Wallet;
        let account = oblivious_naming::kept::studio(&super::super::super::wide(&AT.instance)[..32].try_into().unwrap());
        let profile = dsig_binfield::BinZkProfile::Everyday80;
        let sk = [29; 32];
        let pk = pool5_pk_prf(&sk);
        let wallet = Wallet::from_seed(&[42; 32], &pk);
        let to = wallet.address(&wallet.index(&[43; 8]));
        let mut studio = Book::new(CollectionKey::new(STUDIO));
        let descriptor = crate::solana_squared::step::last_wire::tests::descriptor("move");
        let keys = StudioKeys([[11;4],[12;4],[13;4],descriptor.digest()]);
        let pins = Pins { studio: keys.pin(), ..PINS };
        let refuses_guest_omission = |c: &Candidate, expected| {
            assert_eq!(c.guest, Some(expected));
            assert!(c.prove(None, [0; 32]).is_err());
            for base in [0, 1] {
                let mut arena = c.arena.clone();
                arena[10] = base;
                let exec = run(c, arena);
                assert_ne!(exec.statement.outcome, SemOutcome::Ok);
                // Check that the program computed the right update and
                // reached the child, rather than failing on a stale root.
                for wanted in [pins.studio, c.before.commitment(), c.after.commitment()] {
                    assert!(exec.hash_ops.iter().any(|(_, h)| *h == wanted));
                }
            }
        };
        let before = Frame { directory: [8; 4], studio: short(&studio.state().commitment()), doors: [9; 4], config: pins.config() };
        let secret = Secret { seed: [3,4,5,6], settings: 91 };
        let mint = studio.mint(&account, 0, &secret, false, &to, profile, &[7; 32], [8; 32]).unwrap();
        let c = Candidate::studio(pins, keys, AT, before, &mint, profile).unwrap();
        refuses_guest_omission(&c, keys.0[0]);
        let mut swapped = keys;
        swapped.0.swap(0, 3);
        assert!(Candidate::studio(pins, swapped, AT, before, &mint, profile).is_err());
        let missing = Pins { studio: ZERO, ..PINS };
        assert!(Candidate::studio(missing, keys, AT, Frame { config: missing.config(), ..before }, &mint, profile).is_err());
        studio.take(&account, &[0; 50], &mint, profile).unwrap();
        assert_eq!(c.after(), Frame { studio: short(&studio.state().commitment()), ..before });
        let held = studio.envelopes[0].open(&wallet, &pk, &studio.records[0]).unwrap();
        let moved = studio.transfer(&account, &[0; 50], 0, &held, &sk, &to, profile, &[9; 32], [10; 32]).unwrap();
        assert!(Candidate::studio(pins, keys, AT, before, &moved, profile).is_err());
        let (mut batch, registry, shapes) = bound_batch(c.after());
        let salt = [9;4];
        let binding = Binding::for_batch(&batch, AT.account, salt).unwrap();
        let transfer = Candidate::studio(pins, keys, binding, c.after(), &moved, profile).unwrap();
        refuses_guest_omission(&transfer, keys.0[3]);
        use crate::solana_squared::collection::{CollectionMove, move_program, word_guest::WordGuest};
        let CollectionMove::Transfer(t) = &moved.action else { unreachable!() };
        let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm")).join("artifacts/rvlift_art/gen_art_move");
        let key = std::fs::read(path.join("guest.words.slbc")).unwrap();
        let order = std::fs::read(path.join("guest.words.slrn")).unwrap();
        let pin = WordGuest::registration(move_program(), &key, &order);
        let guest = WordGuest::load(move_program(), &key, &order, &pin).unwrap();
        let ss = handover_streams(&guest, &guest.handover(&moved.key, &account, &t.piece, &held, &sk, [37;32]).unwrap()).unwrap();
        let mut arena = transfer.arena.clone();
        arena[10] = descriptor.append_main_block(&mut arena, &ss).unwrap();
        let run = transfer.execute(arena).unwrap();
        println!("bound handover {:?} in {:?}", SemTileCounts::of(&run), transfer.room());
        drop(run);
        let mut changed = ss.clone();
        changed[0][0] ^= 1;
        assert!(transfer.prove_studio(&descriptor, &changed, [42;32]).is_err());
        let close = transfer.prove_studio(&descriptor, &ss, [42;32]).unwrap();
        close.verify().unwrap();
        assert_eq!(close.statement.outs, binding.outputs());
        let leg = transfer.append_bound(&mut batch, salt, &registry, &shapes[1], close).unwrap();
        checked_wire(&batch, &leg, 1);
        studio.take(&account, &[0; 50], &moved, profile).unwrap();
        assert_eq!(transfer.after(), Frame { studio: short(&studio.state().commitment()), ..before });
    }

    #[test]
    fn directory_claim_takes_its_place_from_the_batch() {
        use crate::solana_squared::step::{Ledger, account};
        let d = Directory::genesis([42; 50], 16);
        let pre = frame(&d);
        let key = ProvenKey { terms: pre.config, shapes: vec![[88; 4]], asset: 0 };
        let make = |vk| {
            let l = Ledger::genesis(vec![(AT.account, account(&vk, &pre.commitment()))], &[]).unwrap();
            let mut b = Batch::new(AT.instance, &l);
            b.tick();
            b
        };
        let batch = make(key.bound_vk());
        let salt = [17; 4];
        let at = Binding::for_batch(&batch, AT.account, salt).unwrap();
        let r = Replay::new(&d, &Clock, &Action::SealBatch(at.slot)).unwrap();
        let mut c = Candidate::directory(PINS, at, pre, [META; 2], &r).unwrap();
        let next = c.claimed(&batch, salt, &key).unwrap();
        assert_eq!(next.claims().len(), 1);
        let place = Place::of(batch.instance(), &next.claims()[0]).unwrap();
        assert_eq!(place.outs(), c.binding.outputs()[3..]);
        assert!(c.claimed(&next, salt, &key).is_err());
        assert!(c.claimed(&batch, [18; 4], &key).is_err());
        assert!(c.claimed(&make(key.vk()), salt, &key).is_err());
        for bad in [Binding { slot: at.slot + 1, ..at }, Binding { nonce: at.nonce + 1, ..at },
            Binding { instance: ZERO, ..at }, Binding { account: ZERO, ..at }, Binding { tx: ZERO, ..at }] {
            c.binding = bad;
            assert!(c.claimed(&batch, salt, &key).is_err());
        }
        assert!(batch.claims().is_empty());
    }

    fn bound_batch(pre: Frame) -> (Batch, ProvenKey, [Descriptor; 2]) {
        use crate::solana_squared::step::{Ledger, account, last_wire::tests::descriptor};
        let shapes = [descriptor("directory_seal"), descriptor("studio_move_bound")];
        let key = ProvenKey { terms: pre.config, shapes: shapes.iter().map(Descriptor::digest).collect(), asset: 0 };
        let l = Ledger::genesis(vec![(AT.account, account(&key.bound_vk(), &pre.commitment()))], &[]).unwrap();
        let mut b = Batch::new(AT.instance, &l);
        b.tick();
        (b, key, shapes)
    }

    // Exercise the same relative verifier block that the remote prover
    // receives. Slot one must survive transport, not default to zero.
    fn checked_wire(batch: &Batch, leg: &ProvenLeg, which: u64) {
        use super::super::{Keys, ORDERS, ProgramCall, RIGHTS, SHAPE, Shown, closing_book};
        use crate::solana_squared::step::{fold::ROOMS, last_wire::tests::descriptor};
        let claim = &batch.claims()[0];
        let bytes = leg.node_bytes().unwrap();
        assert_eq!(&bytes[..8], b"SSQREG01");
        let call = ProgramCall::from_node_bytes(&bytes).unwrap();
        // Verify exact 40-word bound statement extent (FILE - OUT in cells == 20).
        let start = 88; // 16-byte SSQREG01 header + 2*32-byte registry + 8-byte block magic
        let file = u64::from_le_bytes(bytes[start + 64..start + 72].try_into().unwrap());
        let out = u64::from_le_bytes(bytes[start + 72..start + 80].try_into().unwrap());
        assert_eq!(2 * (file - out), 40);
        call.check_node(batch.instance(), claim).unwrap();
        let (lane, words) = call.append(batch.instance(), &mut vec![], claim).unwrap();
        assert_eq!((lane, words[8][1], words[8][3]), (18, which, 2));
        assert!(call.check_node(&[99;4], claim).is_err());
        let mut other = bytes.clone();
        other[16..80].rotate_left(32); // same names in a different order
        // Framing stays valid, but binding against the ledger key fails.
        let reordered = ProgramCall::from_node_bytes(&other).unwrap();
        assert!(reordered.check_node(batch.instance(), claim).is_err());
        assert!(ProgramCall::from_node_bytes(&bytes[80..]).unwrap().check_node(batch.instance(), claim).is_err());
        assert!(ProgramCall::from_node_bytes(&bytes[..80]).is_err());
        // Close the multi-shape bound leg in ClosingBook lane 18 and reject the reversed registry.
        let keys = Keys::new(descriptor("fold"), descriptor(SHAPE), descriptor(ORDERS), descriptor(RIGHTS), ROOMS.map(descriptor));
        let child = batch.proving_tape().prove_child("small", [5; 32]).unwrap();
        let closed = closing_book().run(batch.instance(), &keys, &child, &[Shown::Transmitted(claim, &call)]).unwrap();
        assert_eq!(closed.statement.outs[1..5], ZERO);
        assert!(closing_book().run(batch.instance(), &keys, &child, &[Shown::Transmitted(claim, &reordered)]).is_err());
        let mut corrupt = bytes;
        // Change the first absorbed word after the descriptor.
        let offset = 8 * u64::from_le_bytes(corrupt[start+32..start+40].try_into().unwrap()) as usize;
        corrupt[start+offset] ^= 1;
        assert!(ProgramCall::from_node_bytes(&corrupt).and_then(|c| c.check_node(batch.instance(), claim)).is_err());
    }

    #[test]
    fn composite_seal_has_a_real_bound_proof() {
        let d = Directory::genesis([42; 50], 16);
        let (mut batch, registry, shapes) = bound_batch(frame(&d));
        let salt = [7;4];
        let here = Binding::for_batch(&batch, AT.account, salt).unwrap();
        let r = Replay::new(&d, &Clock, &Action::SealBatch(here.slot)).unwrap();
        let c = Candidate::directory(PINS, here, frame(&d), [META; 2], &r).unwrap();
        let (_, public) = r.opening().unwrap();
        assert_eq!(public[0], r.witness[1]);
        assert_eq!(public[1..5], r.witness[1006..1010]);
        assert_eq!(public[5..9], r.witness[1331..1335]);
        let after = r.verify().unwrap().0;
        assert_eq!(c.after(), frame(&after));
        let proof = c.prove(None, [7; 32]).unwrap();
        proof.verify().unwrap();
        assert_eq!(proof.statement.outs, here.outputs());
        assert_eq!(proof.statement.settled_root, frame(&after).commitment());
        for i in [9, 12, 16, 20, 24, 28, 32, 36, 40, 52 + 1, 52 + 2, 52 + 4 + 21, 52 + 1006, 52 + 1331] {
            let mut arena = c.arena.clone();
            arena[i] ^= 1;
            assert_ne!(run(&c, arena).statement.outcome, SemOutcome::Ok, "accepted word {i}");
        }
        let leg = c.append_bound(&mut batch, salt, &registry, &shapes[0], proof).unwrap();
        checked_wire(&batch, &leg, 0);
        let mut wrong = leg.proof;
        wrong.statement.outs[8] += 1;
        assert!(wrong.verify().is_err());
    }

    #[test]
    fn edit_rows_cannot_replace_authentication() {
        let d = Directory::genesis([42; 50], 16);
        let r = Replay::new(&d, &Clock, &Action::AdvanceClock(AT.slot)).unwrap();
        let c = Candidate::directory(PINS, AT, frame(&d), [META; 2], &r).unwrap();
        assert_eq!(c.after(), frame(&r.verify().unwrap().0));
        refuses_omission(&c);
        let mut bad = c.arena.clone();
        bad[52 + 11] ^= 1;
        bad[10] = 1;
        let exec = run(&c, bad);
        assert_ne!(exec.statement.outcome, SemOutcome::Ok);
        assert!(!exec.hash_ops.iter().any(|(_, digest)| *digest == c.request().unwrap().pre));
    }

    #[test]
    fn successive_paths_preserve_spent_tags() {
        let mut tags = TagSet::default();
        let items = (1..=28).map(|i| ([i % 3 + 1; 4], [i; 4])).collect::<Vec<_>>();
        for &(s,t) in &items {
            let (next, mut path) = tags.insert(s,t).unwrap();
            assert_eq!(enter(tags.root(), s, t, &path).unwrap(), next.root());
            assert!(enter(next.root(), s, t, &path).is_err());
            for i in [0, 63, 64, 127, 128, 191, 192, 255] {
                path[i][0] ^= 1;
                assert!(enter(tags.root(), s, t, &path).is_err());
                path[i][0] ^= 1;
            }
            tags = next;
        }
        let mut reversed = TagSet::default();
        for &(s,t) in items.iter().rev() {
            assert!(tags.insert(s,t).is_err());
            reversed = reversed.insert(s,t).unwrap().0;
        }
        assert_eq!(tags.root(), reversed.root());
    }

    #[test]
    fn scoped_act_requires_the_receiver_and_consumes_its_leaf() {
        let mut issuer = Issuer::new([3; 32], 7, 40).unwrap();
        let p = CredentialPolicy {
            venue: [90; 32],
            issuer: issuer.key(),
            schema_id: 7,
            must_show: 6,
            shown: [0, 756, 1, 0, 0, 0],
            range: (18, 150),
            association: None,
            profile: dsig_binfield::BinZkProfile::Everyday80,
        };
        let blind = [130, 31, 123];
        let i = issuer.enroll([34, 756, 1, 0, 999, 1024], vc_hold(&blind)).unwrap();
        let cred = issuer.credential(i, blind).unwrap().unwrap();
        let hb = [issuer.word().unwrap().1];
        let subject = [33; 32];
        let scope = scope_id(&p.venue, b"poll", 1);
        let shown = present(&p, &cred, &scope, &subject, None, [23; 32]).unwrap();
        let st = shown.statement;
        let admission = Admission { presentation: Presentation::UniformBlind(shown), innocence: None };
        let standing = Standing { heartbeats: &hb, wheel: None, era: 40, slot: AT.slot, sets: None };
        let venue = Door::from(p.clone());
        let check = |a: &Admission| claim(&venue, &standing, &mut ScopedActionBook::default(), b"poll", 1, &subject, a);
        check(&admission).unwrap();
        let mut corrupt = admission.clone();
        let Presentation::UniformBlind(shown) = &mut corrupt.presentation else { unreachable!() };
        let dsig_slab::zk::ZkSlabOpening::Uniform(opening) = &mut shown.proof.opening;
        opening.commitment.root[0] ^= 1;
        assert!(check(&corrupt).is_err());

        let mut empty = ZERO;
        let path = std::array::from_fn(|_| {
            let sib = empty;
            empty = h(sib, sib);
            sib
        });
        let doors = Doors { standing: short(&venue.digest()), history: ZERO, tags: empty };
        let before = Frame { directory: [1; 4], studio: [2; 4], doors: doors.commitment(), config: PINS.config() };
        let scoped = Scoped { venue: &venue, standing: &standing, kind: b"poll", window: 1, subject: &subject, admission: &admission };
        let tags = TagSet::default();
        assert!(Scoped { admission: &corrupt, ..scoped }.prepare(PINS, AT, before, doors, &tags).is_err());
        assert!(Scoped { subject: &[31; 32], ..scoped }.prepare(PINS, AT, before, doors, &tags).is_err());
        let (c, next, updated) = scoped.prepare(PINS, AT, before, doors, &tags).unwrap();
        assert!(scoped.prepare(PINS, AT, c.after(), next, &updated).is_err());
        assert!(scoped.prepare(PINS, AT, c.after(), next, &tags).is_err());
        let second = present(&p, &cred, &scope_id(&p.venue, b"poll", 2), &subject, None, [25; 32]).unwrap();
        let second = Admission { presentation: Presentation::UniformBlind(second), innocence: None };
        let (later, _, _) = Scoped { admission: &second, window: 2, ..scoped }
            .prepare(PINS, Binding { nonce: AT.nonce + 1, ..AT }, c.after(), next, &updated).unwrap();
        refuses_omission(&later);
        refuses_omission(&c);
        assert!(Candidate::door(PINS, AT, c.after(), next, &st, ZERO, Some(&path)).is_err());
        assert!(Candidate::door(PINS, AT, before, doors, &st, ZERO, None).is_err());
        let mut reused = c.arena.clone();
        reused[36..40].copy_from_slice(&next.commitment());
        reused[44..48].copy_from_slice(&next.history);
        reused[104..108].copy_from_slice(&next.tags);
        reused[10] = 1;
        let mut retry = c;
        retry.before = retry.after;
        let exec = run(&retry, reused);
        assert_ne!(exec.statement.outcome, SemOutcome::Ok);
        let retry_pre = chain_from(retry.before.commitment(), &[AT.instance, AT.tx, AT.account, [AT.nonce, AT.slot, Kind::Scoped as u64, 0]]);
        assert!(!exec.hash_ops.iter().any(|(_, root)| *root == retry_pre), "second use reached the receiver");

        let mut trade = present(&p, &cred, &[0; 32], &subject, Some([9; 32]), [24; 32]).unwrap().statement;
        let (c, next) = Candidate::door(PINS, AT, before, doors, &trade, [u64::from_le_bytes([33; 8]); 4], None).unwrap();
        assert_eq!(next.tags, doors.tags);
        refuses_omission(&c);
        assert!(Candidate::door(PINS, AT, before, doors, &trade, ZERO, Some(&path)).is_err());
        trade.bus_port_commit = [0; 32];
        assert!(Candidate::door(PINS, AT, before, doors, &trade, ZERO, None).is_err());
    }
}
