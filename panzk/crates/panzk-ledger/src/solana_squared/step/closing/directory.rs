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
pub mod clock;
use clock::Profile;
// These books can be proved independently. They are not in the installed directory key.
pub mod gifts;
pub mod web;
pub use web::{WebOpening, web_due};
pub mod receivers;
pub use tags::{Scoped, TagSet};
pub use receivers::{
    DIR_DEPTH, DirectoryMeta, EditWitness, GateStanding, authority_root, build_edit_child_arena,
    commit_d50, dir_authority, dir_authority_with_roster_digest, edit_child_room,
    execute_edit_child, gate_child_room, lease_exit_owed, lease_paid_tx, lease_pay_salt,
    prove_edit_child,
};

use std::sync::{Arc, Mutex, OnceLock};

use super::{Claim, Place, ProgramCall, ProvenKey, ProvenLeg};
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

    pub(super) fn place(self) -> Place {
        Place { tx: self.tx, key: self.account, nonce: self.nonce, slot: self.slot, inst: self.instance }
    }

    pub(super) fn outputs(self) -> [u64; 17] {
        let mut out = [0; 17];
        out[3..].copy_from_slice(&self.place().outs());
        out
    }
}

/// The six ordered outer bound-key verifier shapes for the shared directory/credentials/studio
/// account (`[directory_seal, directory_edit, credential_scoped, credential_trade,
/// studio_move_bound, studio_mint_bound]`).
pub const BOUND_SHAPE_NAMES: [&str; 6] = [
    "directory_seal",
    "directory_edit",
    "credential_scoped",
    "credential_trade",
    "studio_move_bound",
    "studio_mint_bound",
];

/// Load the six ordered outer bound-key verifier descriptors and derive the account's
/// `ProvenKey` (`asset = 0`, `terms = pins.config()`).
pub fn directory_bound_key(
    verifier_dir: &std::path::Path,
    pins: Pins,
) -> Result<(ProvenKey, [Descriptor; 6]), StepError> {
    let mut loaded = Vec::with_capacity(BOUND_SHAPE_NAMES.len());
    for name in BOUND_SHAPE_NAMES {
        loaded.push(super::descriptor(verifier_dir, name).map_err(|_| StepError::Shape("missing bound directory descriptor"))?);
    }
    let shapes: [Descriptor; 6] = loaded.try_into().map_err(|_| StepError::Refused)?;
    let key = ProvenKey {
        terms: pins.config(),
        shapes: shapes.iter().map(Descriptor::digest).collect(),
        asset: 0,
    };
    Ok((key, shapes))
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
    SealClock,
    Name,
    NameWide,
}

impl Kind {
    fn program(self) -> &'static SemVmProgram {
        static BOOKS: [OnceLock<SemVmProgram>; 9] = [const { OnceLock::new() }; 9];
        BOOKS[self as usize].get_or_init(|| {
            macro_rules! book {
                ($name:literal) => {
                    include_bytes!(concat!("../../../../../panzk-zkvm/artifacts/polytope_margin/", $name, ".semstate")).as_slice()
                };
            }
            let bytes = match self {
                Self::SealClock => book!("directory_seal_clock"),
                Self::Name | Self::NameWide => book!("directory_name"),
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

    fn entry(self) -> u64 {
        match self {
            Self::Seal | Self::SealClock => 0,
            Self::Name | Self::NameWide => receivers::NAME_ENTRY,
            _ => 9,
        }
    }

    fn room(self) -> SemTileCounts {
        if self == Self::SealClock {
            return SemTileCounts { activations: vec![1, 1, 1], arena_words: 4096, hash_ops: 64 };
        }
        if self == Self::Name {
            return receivers::name_room(Profile::Direct.signatures());
        }
        if self == Self::NameWide {
            return receivers::name_room(Profile::DirectWide.signatures());
        }
        if self == Self::Seal {
            return SemTileCounts { activations: vec![1], arena_words: 4096, hash_ops: 16 };
        }
        if self == Self::Edit {
            // Sized for verifying the 20-region `DirectoryEditChild` (`t = N = 10` ML-DSA-44
            // `DRGCER04` receiver, `EDIT_OPENING`): fits all descriptor blocks, duplex calls,
            // loads, gates, and arena words cleanly while keeping the outer `directory_edit`
            // verifier descriptor well inside `root_room()` and `ProgramCall::MAX_BYTES`.
            // Each is a power of two, which is what the table pads it to in any case.
            return SemTileCounts {
                activations: vec![1, 1 << 16, 1 << 12, 1 << 13, 32, 1 << 15, 1 << 19, 2_048, 4, 1],
                arena_words: 4 << 20,
                hash_ops: 2_048,
            };
        }
        // One complete hiding receiver in the recursive mint step.
        // Its parent still uses the ordinary lane-18 verifier and room.
        let mut room = crate::solana_squared::step::fold::root_room();
        if self == Self::Mint {
            // Maxima across the three registered programs: 26,276
            // digest blocks, 189,693 gate pairs and 2,115,004 words.
            room.activations[1] = 27_136;
            room.activations[6] = 196_608;
            room.arena_words = 2_228_224;
        }
        if self == Self::Move {
            // The delivery receiver has 21,688 descriptor blocks, 159,213
            // gate pairs and a 1,752,584-word block before the Studio tape.
            room.activations[1] = 22_528;
            room.activations[6] = 163_840;
            room.arena_words = 1_835_008;
        }
        room.activations.truncate(10);
        if self == Self::Scoped {
            // Region 10 (`dir_limb_step`): 4 limbs × 64 levels = 256 dual-tree Merkle steps.
            room.activations.push(256);
        }
        if self == Self::Mint {
            room.activations.push(60); // three writes, two paths, ten pairs of siblings
        }
        room
    }

    fn opening(self) -> LastOpening {
        if matches!(self, Self::Mint | Self::Move) {
            let mut mint = crate::solana_squared::step::fold::FOLD_OPENING;
            // Same Common128 policy and fold schedule. At rate 2^-7
            // the verifier opens 31 queries under a depth-five canopy.
            mint.shape.log_inv_rate = 7;
            mint
        } else if self == Self::Edit {
            receivers::EDIT_OPENING
        } else if matches!(self, Self::Name | Self::NameWide) {
            // The closing reads this proof beside a batch's, which is opened the same way.
            crate::solana_squared::step::fold::FOLD_OPENING
        } else {
            LastOpening::ROOM
        }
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

pub(super) fn credential_key() -> Root {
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
        let request = if matches!(kind, Kind::Seal | Kind::SealClock | Kind::Name | Kind::NameWide | Kind::Mint | Kind::Move) {
            None
        } else {
            let descriptor = match kind {
                Kind::Edit => pins.edit,
                Kind::Scoped | Kind::Trade => pins.gate,
                Kind::Seal | Kind::SealClock | Kind::Name | Kind::NameWide | Kind::Mint | Kind::Move => unreachable!(),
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

    /// Clear the native gap insertion preflight once a verified pinned
    /// `DirectoryEditChild` proof covers the depth-32 gap, record and nullifier transition.
    pub fn check_edit_child(&mut self, desc: &Descriptor, proof: &LastWireProof) -> Result<(), StepError> {
        let Some(req) = self.request else { return Err(StepError::Refused); };
        if self.kind != Kind::Edit
            || !receivers::is_edit_child_proof(proof)
            || desc.digest() != req.descriptor
            || proof.statement.args != req.config
            || proof.statement.pre_root != req.pre
            || proof.statement.settled_root != req.post
        {
            return Err(StepError::Shape("missing or mismatched directory edit receiver"));
        }
        proof.verify()?;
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
        let run = self.kind.program().execute_with_args(
            self.kind.entry(), 0, 0, &self.before.config, FUEL, self.before.commitment(), arena,
        )?;
        let s = &run.statement;
        if s.outcome != SemOutcome::Ok || s.settled_root != self.after.commitment() || s.outs != self.binding.outputs() {
            return Err(StepError::Refused);
        }
        Ok(run)
    }

    /// A descriptor is recorded once for a room. An invocation cannot
    /// choose a new proof shape by changing the size of its evidence.
    pub fn room(&self) -> SemTileCounts {
        self.kind.room()
    }

    pub fn opening(&self) -> LastOpening {
        self.kind.opening()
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
        Ok(LastWireProof::of(self.kind.program(), exec, self.opening(), &room, seed)?)
    }

    /// Build a VM-verified deferred [`DirectoryWork`] for `DirectorySeal` (shape 0) so the
    /// batch maker does not block on proving while assembling a batch.
    pub fn seal_work(&self, shapes: [Root; 6]) -> Result<DirectoryWork, StepError> {
        if self.kind != Kind::Seal || self.gap.is_some() {
            return Err(StepError::Refused);
        }
        let work = DirectoryWork {
            kind: DirectoryWorkKind::Seal,
            shapes,
            terms: self.before.config,
            before: self.before.commitment(),
            after: self.after.commitment(),
            place: self.binding.place(),
            arena: self.arena.clone(),
            streams: None,
            edit_child: None,
            ran: Arc::default(),
        };
        work.verify_with(Profile::Ordinary, None, None).map_err(|_| StepError::Refused)?;
        Ok(work)
    }

    /// Build a VM-verified deferred [`DirectoryWork`] for `DirectoryEdit` (shape 1) carrying
    /// the verified `DirectoryEditChild` arena so `prove_span` proves both child and outer legs.
    pub fn edit_work(
        &self,
        shapes: [Root; 6],
        edit_desc: &Descriptor,
        child_pre: Root,
        child_post: Root,
        child_arena: Vec<u64>,
    ) -> Result<DirectoryWork, StepError> {
        let Some(req) = self.request else { return Err(StepError::Refused) };
        if self.kind != Kind::Edit
            || req.descriptor != edit_desc.digest()
            || req.pre != child_pre
            || req.post != child_post
        {
            return Err(StepError::Refused);
        }
        let work = DirectoryWork {
            kind: DirectoryWorkKind::Edit,
            shapes,
            terms: self.before.config,
            before: self.before.commitment(),
            after: self.after.commitment(),
            place: self.binding.place(),
            arena: self.arena.clone(),
            streams: None,
            edit_child: Some((child_pre, child_post, child_arena)),
            ran: Arc::default(),
        };
        work.verify_with(Profile::Ordinary, Some(edit_desc), None).map_err(|_| StepError::Refused)?;
        Ok(work)
    }

    /// Build a VM-verified deferred [`DirectoryWork`] for `studio_move_bound` (shape 4) or
    /// `studio_mint_bound` (shape 5) carrying the four hiding guest verifier streams so
    /// `prove_span` makes the lane-18 `ProgramCall` off the sequencer actor thread.
    pub fn studio_work(
        &self,
        shapes: [Root; 6],
        guest_idx: u8,
        guest_desc: &Descriptor,
        streams: [Vec<u64>; 4],
    ) -> Result<DirectoryWork, StepError> {
        let work_kind = match (self.kind, guest_idx) {
            (Kind::Mint, 0..=2) => DirectoryWorkKind::StudioMint(guest_idx),
            (Kind::Move, 3) => DirectoryWorkKind::StudioMove,
            _ => return Err(StepError::Refused),
        };
        if self.guest != Some(guest_desc.digest()) {
            return Err(StepError::Shape("wrong Studio guest"));
        }
        let work = DirectoryWork {
            kind: work_kind,
            shapes,
            terms: self.before.config,
            before: self.before.commitment(),
            after: self.after.commitment(),
            place: self.binding.place(),
            arena: self.arena.clone(),
            streams: Some(streams),
            edit_child: None,
            ran: Arc::default(),
        };
        work.verify_with(Profile::Ordinary, None, Some(guest_desc)).map_err(|_| StepError::Refused)?;
        Ok(work)
    }
}

/// Which transition of the shared 6-shape bound directory/studio account a [`DirectoryWork`] carries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DirectoryWorkKind {
    Seal,
    Clock,
    Edit,
    /// An edit whose one proof the closing takes in ([`DirectoryWork::direct`]).
    Name,
    StudioMove,
    StudioMint(u8),
}

impl DirectoryWorkKind {
    fn kind(self, profile: Profile) -> Kind {
        match self {
            Self::Seal if profile != Profile::Ordinary => Kind::SealClock,
            Self::Seal => Kind::Seal,
            Self::Clock => Kind::SealClock,
            Self::Name if profile == Profile::DirectWide => Kind::NameWide,
            Self::Name => Kind::Name,
            Self::Edit => Kind::Edit,
            Self::StudioMove => Kind::Move,
            Self::StudioMint(_) => Kind::Mint,
        }
    }

    pub fn shape_index(self) -> usize {
        match self {
            Self::Seal | Self::Clock => 0,
            Self::Edit | Self::Name => 1,
            Self::StudioMove => 4,
            Self::StudioMint(_) => 5,
        }
    }

    pub fn guest_index(self) -> Option<usize> {
        match self {
            Self::StudioMint(k) if k < 3 => Some(usize::from(k)),
            Self::StudioMove => Some(3),
            _ => None,
        }
    }

    fn wire_tag(self) -> Option<u64> {
        match self {
            Self::Seal => Some(0),
            Self::Clock => Some(6),
            Self::Edit => Some(1),
            Self::Name => Some(7),
            Self::StudioMove => Some(2),
            Self::StudioMint(0) => Some(3),
            Self::StudioMint(1) => Some(4),
            Self::StudioMint(2) => Some(5),
            Self::StudioMint(_) => None,
        }
    }

    fn from_wire_tag(tag: u64) -> Option<Self> {
        match tag {
            0 => Some(Self::Seal),
            1 => Some(Self::Edit),
            2 => Some(Self::StudioMove),
            3 => Some(Self::StudioMint(0)),
            4 => Some(Self::StudioMint(1)),
            5 => Some(Self::StudioMint(2)),
            6 => Some(Self::Clock),
            7 => Some(Self::Name),
            _ => None,
        }
    }
}

struct InstalledDirectoryDescriptors {
    profile: Profile,
    shape_digests: [Root; 6],
    shapes: [Descriptor; 6],
    edit_child: Descriptor,
    studio_guests: [Descriptor; 4],
}

/// A leg of the shared 6-shape bound directory/studio account as the batch maker has it:
/// the verified VM inputs and streams, without the heavy lane-18 proof. Every field is
/// private and immutable so cached VM validation can never be reused across mutated fields.
/// Committee members check it by running the VM in milliseconds, and the prover makes the
/// `ProgramCall` inside `prove_span` before closing the batch.
#[derive(Clone, Debug)]
pub struct DirectoryWork {
    kind: DirectoryWorkKind,
    shapes: [Root; 6],
    terms: Root,
    before: Root,
    after: Root,
    place: Place,
    arena: Vec<u64>,
    streams: Option<[Vec<u64>; 4]>,
    edit_child: Option<(Root, Root, Vec<u64>)>,
    ran: Arc<OnceLock<Result<(), String>>>,
}

impl DirectoryWork {
    pub fn kind(&self) -> DirectoryWorkKind {
        self.kind
    }

    pub fn shapes(&self) -> &[Root; 6] {
        &self.shapes
    }

    pub fn place(&self) -> Place {
        self.place
    }

    fn key(&self) -> ProvenKey {
        ProvenKey { terms: self.terms, shapes: self.shapes.to_vec(), asset: 0 }
    }

    /// The program that this leg's proof is of as it is installed, and its account's key: how large the proof is before there is one.
    pub fn bound(&self) -> Result<(Descriptor, ProvenKey), String> {
        Ok((self.installed()?.shapes[self.kind.shape_index()].clone(), self.key()))
    }

    fn place_outs(&self) -> [u64; 17] {
        let mut out = [0u64; 17];
        out[3..].copy_from_slice(&self.place.outs());
        out
    }

    fn installed(&self) -> Result<Arc<InstalledDirectoryDescriptors>, String> {
        // The exact six names also enter bound_vk, checked against the claim before execution.
        for profile in Profile::ALL {
            let Ok(installed) = Self::load_profile(profile) else { continue };
            if self.shapes == installed.shape_digests {
                if !profile.proves(self.kind) {
                    return Err(format!("this directory's key has no proof of {:?}", self.kind));
                }
                return Ok(installed);
            }
        }
        Err("unregistered bound directory shapes".into())
    }

    fn load_profile(profile: Profile) -> Result<Arc<InstalledDirectoryDescriptors>, String> {
        type Cached = Option<(std::path::PathBuf, Arc<InstalledDirectoryDescriptors>)>;
        static CACHE: [Mutex<Cached>; 4] = [const { Mutex::new(None) }; 4];
        let cache = &CACHE[profile as usize];
        let rooms = std::env::var_os("SSQ_L1_DIR")
            .map(std::path::PathBuf::from)
            .unwrap_or_else(|| {
                std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm"))
                    .join("artifacts/sem_vm/solana_squared_l1")
            });
        let dir = rooms.parent().ok_or("missing verifier directory")?.join("verifier");
        let descs = {
            let guard = cache.lock().unwrap_or_else(|e| e.into_inner());
            guard.as_ref().and_then(|(p, d)| (p == &dir).then(|| d.clone()))
        };
        let descs = match descs {
            Some(cached) => cached,
            None => {
                let mut loaded = Vec::with_capacity(BOUND_SHAPE_NAMES.len());
                for name in profile.shape_names() {
                    loaded.push(super::descriptor(&dir, name)?);
                }
                let loaded_shapes: [Descriptor; 6] =
                    loaded.try_into().map_err(|_| "bound directory shape count")?;
                let shape_digests = std::array::from_fn(|i| loaded_shapes[i].digest());
                let edit_child = super::descriptor(&dir, "directory_edit_child")?;
                let mut guests = Vec::with_capacity(4);
                for name in ["agate", "bloom", "weave", "move"] {
                    guests.push(super::descriptor(&dir, name)?);
                }
                let studio_guests: [Descriptor; 4] =
                    guests.try_into().map_err(|_| "studio guest count")?;
                let fresh = Arc::new(InstalledDirectoryDescriptors {
                    profile,
                    shape_digests,
                    shapes: loaded_shapes,
                    edit_child,
                    studio_guests,
                });
                let mut guard = cache.lock().unwrap_or_else(|e| e.into_inner());
                *guard = Some((dir, fresh.clone()));
                fresh
            }
        };
        Ok(descs)
    }

    fn check_claim_binding(&self, inst: &Root, claim: &Claim) -> Result<(), String> {
        let Claim::Leg { commitment, moves, before, vk, .. } = claim else {
            return Err("bound directory work requires a leg claim".into());
        };
        if Place::of(inst, claim) != Some(self.place)
            || *before != self.before
            || *commitment != self.after
            || *moves != Moves::lamports(0)
            || *vk != self.key().bound_vk()
        {
            return Err("bound directory work disagrees with its claim".into());
        }
        Ok(())
    }

    fn execute_outer_with(&self, kind: Kind, studio_guest: Option<&Descriptor>) -> Result<SemExecution, String> {
        let mut arena = self.arena.clone();
        match self.kind {
            DirectoryWorkKind::Name => {
                if self.streams.is_some() || self.edit_child.is_some() {
                    return Err("a direct edit has no proof below it".into());
                }
            }
            DirectoryWorkKind::Seal | DirectoryWorkKind::Clock => {
                self.check_dispatch()?;
                if self.streams.is_some() || self.edit_child.is_some() {
                    return Err("directory seal work must not carry child streams or edit arena".into());
                }
            }
            DirectoryWorkKind::StudioMove | DirectoryWorkKind::StudioMint(_) => {
                if self.edit_child.is_some() {
                    return Err("studio work must not carry edit child arena".into());
                }
                let guest_idx = self.kind.guest_index().ok_or("unknown studio guest index")?;
                let guest_desc = studio_guest.ok_or("missing studio guest descriptor")?;
                let streams = self.streams.as_ref().ok_or("missing studio hiding streams")?;
                if arena.len() < 52 + 16 {
                    return Err("truncated studio arena header".into());
                }
                let pinned: Root = arena[52 + 4 * guest_idx..52 + 4 * guest_idx + 4].try_into().unwrap();
                if pinned != guest_desc.digest() {
                    return Err("studio work guest digest disagrees with arena keys".into());
                }
                arena[10] = guest_desc
                    .append_main_block(&mut arena, streams)
                    .map_err(|e| format!("studio guest main block: {e:?}"))?;
            }
            DirectoryWorkKind::Edit => {
                return Err("directory edit outer execution requires its child proof".into());
            }
        }
        let exec = kind
            .program()
            .execute_with_args(kind.entry(), 0, 0, &self.terms, FUEL, self.before, arena)
            .map_err(|e| format!("bound directory VM refused leg: {e:?}"))?;
        let s = &exec.statement;
        if s.outcome != SemOutcome::Ok
            || s.settled_root != self.after
            || s.outs != self.place_outs()
            || !SemTileCounts::of(&exec).fits(&kind.room())
        {
            return Err("bound directory program did not accept this leg".into());
        }
        Ok(exec)
    }

    /// The digest that an edit's child settles beside the commitment after: its two states, their metadata and the twenty words it shows.
    fn edit_fact(&self) -> Result<Root, String> {
        let reg = Venue::DirectoryEdit.registration();
        let blk = |i: usize| -> Option<Root> { self.arena.get(4 * i..4 * i + 4)?.try_into().ok() };
        let (m0, m1) = blk(10).zip(blk(11)).ok_or("truncated directory edit arena")?;
        let public = reg.checked_public(self.arena.get(52..52 + reg.witness_words()).ok_or("truncated directory edit arena")?)?;
        let a: Root = public.get(20..24).and_then(|w| w.try_into().ok()).ok_or("truncated directory edit words")?;
        let b: Root = public.get(24..28).and_then(|w| w.try_into().ok()).ok_or("truncated directory edit words")?;
        Ok(chain_from(chain(&[reg.step_key(), a, b, m0, m1]), public[..20].as_chunks::<4>().0))
    }

    fn verify_edit_with(&self, edit_child_desc: Option<&Descriptor>) -> Result<SemExecution, String> {
        if self.streams.is_some() {
            return Err("directory edit work must not carry studio streams".into());
        }
        let edit_desc = edit_child_desc.ok_or("missing directory edit child descriptor")?;
        let (child_pre, child_post, child_arena) = self
            .edit_child
            .as_ref()
            .ok_or("missing directory edit child arena")?;
        let reg = Venue::DirectoryEdit.registration();
        let wlen = reg.witness_words();
        let expected_len = (52 + wlen).next_multiple_of(4);
        if self.arena.len() != expected_len || wlen < 120 || self.arena[52 + wlen..].iter().any(|&w| w != 0) {
            return Err("malformed directory edit arena length or padding".into());
        }
        let blk = |i: usize| -> Root { self.arena[4 * i..4 * i + 4].try_into().unwrap() };
        if blk(0) != self.place.tx
            || blk(1) != self.place.key
            || self.arena[8] != self.place.nonce
            || self.arena[9] != self.place.slot
            || self.arena[10] != 0
            || self.arena[11] != 0
            || blk(12) != self.place.inst
        {
            return Err("directory edit arena header disagrees with claim place".into());
        }
        let pins = Pins { authority: blk(3), edit: blk(4), gate: blk(5), studio: blk(6) };
        if pins.config() != self.terms || pins.edit != edit_desc.digest() {
            return Err("directory edit arena pins disagree with terms or edit descriptor".into());
        }
        let before_frame = Frame { directory: blk(7), studio: blk(8), doors: blk(9), config: self.terms };
        if before_frame.commitment() != self.before {
            return Err("directory edit arena pre-frame disagrees with claim".into());
        }
        let (m0, m1) = (blk(10), blk(11));
        let public = reg.checked_public(&self.arena[52..52 + wlen])?;
        if public.len() != 28 || public[2] != self.place.slot {
            return Err("directory edit Mosaic witness slot or public length mismatch".into());
        }
        let a: Root = public[20..24].try_into().unwrap();
        let b: Root = public[24..28].try_into().unwrap();
        if h(a, m0) != before_frame.directory {
            return Err("directory edit pre-directory digest mismatch".into());
        }
        let after_frame = Frame { directory: h(b, m1), ..before_frame };
        if after_frame.commitment() != self.after {
            return Err("directory edit post-frame disagrees with claim".into());
        }
        let fact = self.edit_fact()?;
        let expected_pre = chain_from(
            self.before,
            &[self.place.inst, self.place.tx, self.place.key, [self.place.nonce, self.place.slot, Kind::Edit as u64, 0]],
        );
        let expected_post = h(self.after, fact);
        if *child_pre != expected_pre || *child_post != expected_post {
            return Err("directory edit child pre/post disagrees with outer request".into());
        }
        if child_arena.len() < 2 * receivers::EDIT_BASE_ARENA_CELLS
            || child_arena[..11] != self.arena[..11]
            || child_arena[11] != self.arena[53]
            || child_arena[12..52] != self.arena[12..52]
            || child_arena[60..64] != self.after
            || child_arena[64..184] != self.arena[52..172]
            || child_arena[381..384] != [0, 0, 0]
        {
            return Err("directory edit child arena disagrees with outer witness".into());
        }
        let total_seats = child_arena[425];
        let rcpt_q = child_arena[426];
        if total_seats > crate::solana_squared::oblivious_directory_account::MAX_RECEIPT_SEATS as u64
            || rcpt_q > u16::MAX as u64
            || (rcpt_q >> total_seats) != 0
        {
            return Err("malformed directory edit child receipt seat mask".into());
        }
        let expected_child_len = 2 * (receivers::EDIT_BASE_ARENA_CELLS
            + (rcpt_q.count_ones() as usize) * receivers::RCPT_STRIDE);
        if child_arena.len() != expected_child_len {
            return Err("non-canonical directory edit child arena length".into());
        }
        let exec = receivers::edit_child_program()
            .execute_with_args(0, 0, 0, &self.terms, FUEL, *child_pre, child_arena.clone())
            .map_err(|e| format!("directory_edit_child VM refused leg: {e:?}"))?;
        if exec.statement.outcome != SemOutcome::Ok
            || exec.statement.settled_root != *child_post
            || !SemTileCounts::of(&exec).fits(&edit_child_room())
        {
            return Err("directory_edit_child did not accept this leg".into());
        }
        Ok(exec)
    }

    fn verify_with(
        &self,
        profile: Profile,
        edit_child_desc: Option<&Descriptor>,
        studio_guest: Option<&Descriptor>,
    ) -> Result<(), String> {
        match self.kind {
            DirectoryWorkKind::Edit => self.verify_edit_with(edit_child_desc).map(|_| ()),
            DirectoryWorkKind::Seal | DirectoryWorkKind::Clock | DirectoryWorkKind::Name | DirectoryWorkKind::StudioMove | DirectoryWorkKind::StudioMint(_) => {
                self.execute_outer_with(self.kind.kind(profile), studio_guest).map(|_| ())
            }
        }
    }

    /// Check that this work shows `claim` against explicit descriptors (test-only; production
    /// callers must use [`Self::check`], which binds strictly to installed descriptors).
    #[cfg(test)]
    pub(crate) fn check_with(
        &self,
        inst: &Root,
        claim: &Claim,
        edit_child_desc: Option<&Descriptor>,
        studio_guest: Option<&Descriptor>,
    ) -> Result<(), String> {
        self.check_claim_binding(inst, claim)?;
        self.verify_with(Profile::Ordinary, edit_child_desc, studio_guest)
    }

    /// Check that this work shows `claim`: it matches the exact claim, its shapes match the
    /// locally installed registry, and the VM accepts it. Committee members check batches
    /// this way in milliseconds; L1 checks the proof.
    pub fn check(&self, inst: &Root, claim: &Claim) -> Result<(), String> {
        self.check_claim_binding(inst, claim)?;
        let descs = self.installed()?;
        self.ran
            .get_or_init(|| {
                self.verify_with(
                    descs.profile,
                    Some(&descs.edit_child),
                    self.kind.guest_index().map(|i| &descs.studio_guests[i]),
                )
            })
            .clone()
    }

    /// Produce the lane-18 [`ProgramCall`] (`SSQREG01`) for `claim` using explicit descriptors.
    /// `LastWireProof::of` is a transparent non-hiding proof whose Fiat-Shamir challenges bind
    /// statement and polynomial commitments; `seed_for` provides deterministic prover domain
    /// separation matching `core::child_seeds` and `DoorWork::prove`.
    fn prove_with(
        &self,
        profile: Profile,
        claim: &Claim,
        shape: &Descriptor,
        edit_child_desc: Option<&Descriptor>,
        studio_guest: Option<&Descriptor>,
    ) -> Result<ProgramCall, String> {
        let inst = self.place.inst;
        self.check_claim_binding(&inst, claim)?;
        if shape.digest() != self.shapes[self.kind.shape_index()] {
            return Err("bound directory shape descriptor digest mismatch".into());
        }
        let claim_digest = claim.digest(&inst).ok_or("bound directory claim without a digest")?;
        let seed_for = |tag: u64| -> [u8; 32] {
            crate::solana_squared::step::wide(&h(claim_digest, [tag, 0, 0, 0]))[..32]
                .try_into()
                .unwrap()
        };
        let kind = self.kind.kind(profile);
        let proof = match self.kind {
            DirectoryWorkKind::Edit => {
                let child_exec = self.verify_edit_with(edit_child_desc)?;
                let edit_desc = edit_child_desc.ok_or("missing directory edit child descriptor")?;
                let child = LastWireProof::of(
                    receivers::edit_child_program(),
                    child_exec,
                    receivers::EDIT_OPENING,
                    &edit_child_room(),
                    seed_for(1),
                )
                .map_err(|e| format!("prove directory_edit_child: {e:?}"))?;
                let mut outer_arena = self.arena.clone();
                outer_arena[10] = edit_desc
                    .append_main_block(&mut outer_arena, &child.streams().map_err(|e| format!("{e:?}"))?)
                    .map_err(|e| format!("directory_edit main block: {e:?}"))?;
                let outer_exec = kind
                    .program()
                    .execute_with_args(kind.entry(), 0, 0, &self.terms, FUEL, self.before, outer_arena)
                    .map_err(|e| format!("directory_edit outer VM: {e:?}"))?;
                let s = &outer_exec.statement;
                let room = kind.room();
                if s.outcome != SemOutcome::Ok
                    || s.settled_root != self.after
                    || s.outs != self.place_outs()
                    || !SemTileCounts::of(&outer_exec).fits(&room)
                {
                    return Err("directory_edit outer execution failed".into());
                }
                LastWireProof::of(kind.program(), outer_exec, kind.opening(), &room, seed_for(2))
                    .map_err(|e| format!("prove directory_edit: {e:?}"))?
            }
            DirectoryWorkKind::Seal | DirectoryWorkKind::Clock | DirectoryWorkKind::Name | DirectoryWorkKind::StudioMove | DirectoryWorkKind::StudioMint(_) => {
                let exec = self.execute_outer_with(kind, studio_guest)?;
                LastWireProof::of(kind.program(), exec, kind.opening(), &kind.room(), seed_for(1))
                    .map_err(|e| format!("prove bound directory leg: {e:?}"))?
            }
        };
        let leg = ProvenLeg { key: self.key(), shape: shape.clone(), proof };
        let call = ProgramCall::here(&leg).map_err(|e| format!("bound directory proof: {e}"))?;
        call.check_node(&inst, claim)
            .map_err(|e| format!("bound directory check_node: {e:?}"))?;
        Ok(call)
    }

    /// Produce the lane-18 [`ProgramCall`] (`SSQREG01`) for `claim` from installed descriptors.
    pub fn prove(&self, claim: &Claim) -> Result<ProgramCall, String> {
        let descs = self.installed()?;
        self.prove_with(
            descs.profile,
            claim,
            &descs.shapes[self.kind.shape_index()],
            Some(&descs.edit_child),
            self.kind.guest_index().map(|i| &descs.studio_guests[i]),
        )
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let p = &self.place;
        let tag = self.kind.wire_tag().expect("valid DirectoryWorkKind");
        let mut w: Vec<u64> = vec![tag, p.nonce, p.slot];
        for r in self
            .shapes
            .iter()
            .chain([&self.terms, &self.before, &self.after, &p.tx, &p.key, &p.inst])
        {
            w.extend(r);
        }
        w.push(self.arena.len() as u64);
        w.extend(&self.arena);
        if let Some(streams) = &self.streams {
            for s in streams {
                w.push(s.len() as u64);
                w.extend(s);
            }
        }
        if let Some((pre, post, child_arena)) = &self.edit_child {
            w.extend(pre);
            w.extend(post);
            w.push(child_arena.len() as u64);
            w.extend(child_arena);
        }
        w.into_iter().flat_map(u64::to_le_bytes).collect()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        struct WordCursor<'a>(&'a [[u8; 8]]);
        impl WordCursor<'_> {
            fn next_u64(&mut self) -> Option<u64> {
                let (first, rest) = self.0.split_first()?;
                self.0 = rest;
                Some(u64::from_le_bytes(*first))
            }
            fn root(&mut self) -> Option<Root> {
                Some([self.next_u64()?, self.next_u64()?, self.next_u64()?, self.next_u64()?])
            }
            fn part(&mut self) -> Option<Vec<u64>> {
                let n = usize::try_from(self.next_u64()?).ok().filter(|&n| n <= self.0.len())?;
                let (head, rest) = self.0.split_at(n);
                self.0 = rest;
                Some(head.iter().map(|x| u64::from_le_bytes(*x)).collect())
            }
            fn is_empty(&self) -> bool {
                self.0.is_empty()
            }
        }
        let (words, []) = b.as_chunks::<8>() else { return None };
        let mut cur = WordCursor(words);
        let kind = DirectoryWorkKind::from_wire_tag(cur.next_u64()?)?;
        let (nonce, slot) = (cur.next_u64()?, cur.next_u64()?);
        let shapes = [cur.root()?, cur.root()?, cur.root()?, cur.root()?, cur.root()?, cur.root()?];
        let [terms, before, after, tx, key, inst] =
            [cur.root()?, cur.root()?, cur.root()?, cur.root()?, cur.root()?, cur.root()?];
        let arena = cur.part()?;
        let (streams, edit_child) = match kind {
            DirectoryWorkKind::Seal | DirectoryWorkKind::Clock | DirectoryWorkKind::Name => (None, None),
            DirectoryWorkKind::Edit => {
                let pre = cur.root()?;
                let post = cur.root()?;
                let child_arena = cur.part()?;
                (None, Some((pre, post, child_arena)))
            }
            DirectoryWorkKind::StudioMove | DirectoryWorkKind::StudioMint(_) => {
                (Some([cur.part()?, cur.part()?, cur.part()?, cur.part()?]), None)
            }
        };
        cur.is_empty().then_some(DirectoryWork {
            kind,
            shapes,
            terms,
            before,
            after,
            place: Place { tx, nonce, slot, key, inst },
            arena,
            streams,
            edit_child,
            ran: Arc::default(),
        })
    }
}

pub fn mint_streams(
    guest: &crate::solana_squared::collection::word_guest::WordGuest,
    key: &crate::solana_squared::collection::CollectionKey,
    account: &crate::solana_squared::Digest,
    piece: &crate::solana_squared::collection::NewPiece,
    proof: &crate::solana_squared::collection::word_guest::Proof,
) -> Result<[Vec<u64>; 4], String> {
    let context = guest.mint_statement(key, account, piece)?;
    let public: Vec<_> = piece.written.iter().copied().map(u64::from).collect();
    crate::solana_squared::step::last_wire::hiding::streams(guest.circuit(), &public, &context, proof)
        .map_err(|e| format!("Mint transcript: {e:?}"))
}

/// The transcript of a Studio guest proof (`mint` or `handover`), as the account's bound program reads it.
pub fn handover_streams(
    guest: &crate::solana_squared::collection::word_guest::WordGuest,
    h: &crate::solana_squared::collection::word_guest::HandoverProof,
) -> Result<[Vec<u64>; 4], String> {
    crate::solana_squared::step::last_wire::hiding::streams(guest.circuit(), &h.public, &h.context, &h.proof)
        .map_err(|e| format!("Studio guest transcript: {e:?}"))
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

    fn mint_batch(pre: Frame) -> (Batch, ProvenKey, [Descriptor; 6]) {
        use crate::solana_squared::step::{Ledger, account, last_wire::tests::descriptor};
        let shapes = BOUND_SHAPE_NAMES.map(descriptor);
        let key = ProvenKey { terms: pre.config, shapes: shapes.iter().map(Descriptor::digest).collect(), asset: 0 };
        let l = Ledger::genesis(vec![(AT.account, account(&key.bound_vk(), &pre.commitment()))], &[]).unwrap();
        let mut b = Batch::new(AT.instance, &l);
        b.tick();
        (b, key, shapes)
    }

    /// A valid statement begins at the Studio entry. In particular the
    /// recursive region cannot present its own successful return as a mint.
    fn check_mint_entry(leg: &ProvenLeg) {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm/verifier");
        let shape = std::fs::read_to_string(dir.join("studio_mint_bound/shape.txt")).unwrap();
        let first = |prefix: &str| -> usize {
            shape.lines().find_map(|line| line.strip_prefix(prefix)).unwrap()
                .split_whitespace().next().unwrap().parse().unwrap()
        };
        // The statement header starts with length, six book words and two hash words.
        let entry = first("header statement ") + 9;
        assert!(!dsig_solana_wire::semvm::machine::varies(0, first("statement_words ")));
        let vm = SemVmProgram::from_lean_book_bytes(&std::fs::read(dir.join("verifier.sembook")).unwrap()).unwrap();
        let mut streams = leg.proof.streams().unwrap();
        assert_eq!(streams[0][entry], 9);
        for region in 0..=10 {
            streams[0][entry] = region;
            let block = leg.shape.main_block(&streams).unwrap();
            let run = vm.execute(0, 0, 0, 1 << 24, ZERO, block).unwrap();
            assert_eq!(run.statement.outcome == SemOutcome::Ok, region == 9, "mint entry {region}");
        }
    }

    #[test]
    fn private_studio_mints_use_the_registered_receivers() {
        use crate::solana_squared::collection::{Book, CollectionKey, CollectionMove, Secret, STUDIO, piece_program, word_guest::WordGuest};
        use crate::solana_squared::step::last_wire::tests::descriptor;
        use dreggference_wire::pool5::pool5_pk_prf;
        use dsig_realcrypto::mlkem_diversified::Wallet;
        let names = ["agate", "bloom", "weave"];
        let drawings = names.map(descriptor);
        let keys = StudioKeys([drawings[0].digest(), drawings[1].digest(), drawings[2].digest(), descriptor("move").digest()]);
        let pins = Pins { studio: keys.pin(), ..PINS };
        let account = oblivious_naming::kept::studio(&super::super::super::wide(&AT.instance)[..32].try_into().unwrap());
        let profile = dsig_binfield::BinZkProfile::Standard128;
        let wallet = Wallet::from_seed(&[42; 32], &pool5_pk_prf(&[29; 32]));
        let to = wallet.address(&wallet.index(&[43; 8]));
        let studio = Book::new(CollectionKey::new(STUDIO));
        let before = Frame { directory: [8; 4], studio: short(&studio.state().commitment()), doors: [9; 4], config: pins.config() };
        for (i, name) in names.into_iter().enumerate() {
            let secret = Secret { seed: [3,4,5,6], settings: 91 };
            let mint = studio.mint(&account, i as u8, &secret, false, &to, profile, &[7; 32], [8; 32]).unwrap();
            let CollectionMove::Mint(m) = &mint.action else { unreachable!() };
            let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/rvlift_art").join(format!("gen_art_{name}"));
            let key = std::fs::read(path.join("guest.words.slbc")).unwrap();
            let order = std::fs::read(path.join("guest.words.slrn")).unwrap();
            let source = piece_program(m.piece.kind).unwrap();
            let pin = WordGuest::registration(source, &key, &order);
            let guest = WordGuest::load(source, &key, &order, &pin).unwrap();
            let proof = guest.mint(&mint.key, &account, &m.piece, &secret, [29;32]).unwrap();
            let streams = mint_streams(&guest, &mint.key, &account, &m.piece, &proof).unwrap();
            let mut other = account;
            other[49] ^= 1;
            assert!(mint_streams(&guest, &mint.key, &other, &m.piece, &proof).is_err());
            let mut changed_piece = m.piece.clone();
            changed_piece.written[249] ^= 1;
            assert!(mint_streams(&guest, &mint.key, &account, &changed_piece, &proof).is_err());
            let alt = studio.mint(&account, i as u8, &secret, false, &to, profile, &[17; 32], [18; 32]).unwrap();
            let CollectionMove::Mint(other_mint) = alt.action else { unreachable!() };
            assert!(mint_streams(&guest, &mint.key, &account, &other_mint.piece, &proof).is_err());
            let mut used = studio.clone();
            used.take(&account, &[0; 50], &mint, profile).unwrap();
            assert!(used.mint(&account, i as u8, &secret, false, &to, profile, &[19; 32], [20; 32]).is_err());
            let (mut batch, registry, shapes) = mint_batch(before);
            let salt = [9;4];
            let binding = Binding::for_batch(&batch, AT.account, salt).unwrap();
            let candidate = Candidate::studio(pins, keys, binding, before, &mint, profile).unwrap();
            assert!(candidate.prove_studio(&drawings[(i+1)%3], &streams, [41;32]).is_err());
            // Rebuild the registry and its commitments after permuting the
            // keys. Enter the actual program with a valid proof of the old
            // guest. The descriptor comparison inside receiveM must fail.
            let mut swapped = keys;
            swapped.0.swap(i, (i+1)%3);
            let new_pins = Pins { studio: swapped.pin(), ..pins };
            let wrong = Candidate::studio(new_pins, swapped, binding, Frame { config: new_pins.config(), ..before }, &mint, profile).unwrap();
            let mut arena = wrong.arena.clone();
            arena[10] = drawings[i].append_main_block(&mut arena, &streams).unwrap();
            assert!(wrong.execute(arena).is_err());
            let check = |streams: &[Vec<u64>; 4]| {
                let mut arena = candidate.arena.clone();
                arena[10] = drawings[i].append_main_block(&mut arena, streams).unwrap();
                candidate.execute(arena)
            };
            let counts = SemTileCounts::of(&check(&streams).unwrap());
            println!("bound {name} {counts:?}");
            assert_eq!(counts.activations[10], 60);
            if i == 0 {
                assert!(candidate.kind.program().execute_with_args(
                    10, 0, 0, &before.config, FUEL, before.commitment(), candidate.arena.clone()
                ).is_err());
                // Bypass Candidate::execute's independent post-state comparison.
                // Each false new root must be refused inside the book itself.
                for slot in [
                    1064, 1070, 1071, 1077, 1078, 1084, // Both ends of all three new roots.
                    285, 292, 447, 587, 424, 586, 726, 432, 40, 439, 446,
                ] {
                    let mut bad = candidate.arena.clone();
                    // Noncanonical high bits in the final sibling of each path.
                    match slot {
                        424 | 586 | 726 => bad[68 + slot] ^= 1 << 63,
                        439 => bad[68 + slot] = 65535, // lo above process
                        446 => bad[68 + slot] = 0,     // hi below process
                        _ => bad[68 + slot] ^= 1,
                    }
                    bad[10] = drawings[i].append_main_block(&mut bad, &streams).unwrap();
                    assert_ne!(run(&candidate, bad).statement.outcome, SemOutcome::Ok, "unchecked tape word {slot}");
                }
                // As in MachineDescriptor::lay_out, OUT is a cell relative to the
                // appended block. Its first four words are the descriptor name,
                // followed by 250 public bytes and seven complete context words.
                let mut bad = candidate.arena.clone();
                bad[10] = drawings[i].append_main_block(&mut bad, &streams).unwrap();
                let out = (bad[10] + drawings[i].words()[9]) as usize * 2;
                assert_eq!(bad[out..out + 4], drawings[i].digest());
                let last = out + 4 + 250 + 6;
                assert_eq!(bad[last] >> 16, 0);
                bad[last] ^= 1 << 63;
                assert_ne!(run(&candidate, bad).statement.outcome, SemOutcome::Ok);
                // Recommit an altered old pieces root so that the pre-state
                // check succeeds. The old path must still refuse the leaf.
                let mut other = mint.before;
                other.pieces[0] ^= 1;
                let mut forged = Candidate::studio(pins, keys, binding, before, &mint, profile).unwrap();
                forged.before.studio = short(&other.commitment());
                let mut bad = forged.arena.clone();
                bad[32..36].copy_from_slice(&forged.before.studio);
                bad[68 + 33] ^= 1;
                bad[10] = drawings[i].append_main_block(&mut bad, &streams).unwrap();
                assert_ne!(run(&forged, bad).statement.outcome, SemOutcome::Ok);
            }
            assert!(counts.fits(&candidate.room()));
            let mut changed = streams.clone();
            changed[0][0] ^= 1;
            assert!(check(&changed).is_err());
            let close = candidate.prove_studio(&drawings[i], &streams, [41;32]).unwrap();
            let leg = candidate.append_bound(&mut batch, salt, &registry, &shapes[5], close).unwrap();
            if i == 0 {
                check_mint_entry(&leg);
            }
            checked_wire_n(&batch, &leg, 5, 6);
        }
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
        use crate::solana_squared::collection::{CollectionMove, word_guest::WordGuest};
        let CollectionMove::Transfer(t) = &moved.action else { unreachable!() };
        let guest = WordGuest::delivery().unwrap();
        let ss = handover_streams(&guest, &guest.handover(&moved.key, &account, &t.piece, &held, &sk, &to, &[9; 32], [37;32]).unwrap()).unwrap();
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
    // receives. Any slot index `0..n_shapes` must survive transport, not default to zero.
    fn checked_wire_n(batch: &Batch, leg: &ProvenLeg, which: u64, n_shapes: usize) {
        use super::super::{Keys, ORDERS, ProgramCall, RIGHTS, SHAPE, Shown, closing_book};
        use crate::solana_squared::step::{fold::ROOMS, last_wire::tests::descriptor};
        let claim = &batch.claims()[0];
        let bytes = leg.node_bytes().unwrap();
        assert_eq!(&bytes[..8], b"SSQREG01");
        let call = ProgramCall::from_node_bytes(&bytes).unwrap();
        // Verify exact 40-word bound statement extent (FILE - OUT in cells == 20).
        println!("bound slot {which}: {} expanded words, {} transmitted bytes", leg.shape.block_words(), bytes.len());
        let reg_end = 16 + 32 * n_shapes;
        let start = reg_end + 8; // 16-byte SSQREG01 header + n_shapes*32-byte registry + 8-byte block magic
        let file = u64::from_le_bytes(bytes[start + 64..start + 72].try_into().unwrap());
        let out = u64::from_le_bytes(bytes[start + 72..start + 80].try_into().unwrap());
        assert_eq!(2 * (file - out), 40);
        call.check_node(batch.instance(), claim).unwrap();
        let (lane, words) = call.append(batch.instance(), &mut vec![], claim).unwrap();
        assert_eq!((lane, words[8][1], words[8][3]), (18, which, n_shapes as u64));
        assert!(call.check_node(&[99;4], claim).is_err());
        let mut other = bytes.clone();
        other[16..reg_end].rotate_left(32); // same names in a different order
        // Framing stays valid, but binding against the ledger key fails.
        let reordered = ProgramCall::from_node_bytes(&other).unwrap();
        assert!(reordered.check_node(batch.instance(), claim).is_err());
        assert!(ProgramCall::from_node_bytes(&bytes[reg_end..]).unwrap().check_node(batch.instance(), claim).is_err());
        assert!(ProgramCall::from_node_bytes(&bytes[..reg_end]).is_err());
        // Close the multi-shape bound leg in ClosingBook lane 18 and reject the reversed registry.
        let keys = Keys::new(descriptor("fold"), descriptor(SHAPE), descriptor(ORDERS), descriptor(RIGHTS), ROOMS.map(descriptor));
        let plan = super::super::ProgramPlan::new(&keys, "small", 0).unwrap();
        let raw = super::super::Companion::Raw;
        let estimate = plan.bound(&leg.shape, &leg.key, raw).unwrap();
        let actual = plan.program(&call, raw).unwrap();
        assert_eq!(actual.wire.min, bytes.len());
        assert_eq!(actual.wire.max, bytes.len());
        assert!((estimate.wire.min..=estimate.wire.max).contains(&bytes.len()));
        assert_eq!(estimate.program, actual.program);
        let child = batch.proving_tape().prove_child("small", [5; 32]).unwrap();
        let closed = closing_book().run(batch.instance(), &keys, &child, &[Shown::Transmitted(claim, &call)]).unwrap();
        assert_eq!(closed.activation_counts[..9], estimate.pair.lanes);
        assert!(closed.arena_words.len() <= estimate.pair.arena_words);
        assert_eq!(closed.statement.outs[1..5], ZERO);
        println!("closed slot {which}: {:?}", SemTileCounts::of(&closed));
        assert_eq!(closed.activation_counts[18], 1);
        assert!(SemTileCounts::of(&closed).fits(&super::super::room()));
        assert!(closing_book().run(batch.instance(), &keys, &child, &[Shown::Transmitted(claim, &reordered)]).is_err());
        assert_eq!(call.node_bytes(), bytes);
        assert!(call.with_changed_absorption().check_node(batch.instance(), claim).is_err());
    }

    fn checked_wire(batch: &Batch, leg: &ProvenLeg, which: u64) {
        checked_wire_n(batch, leg, which, 2);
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

    /// The ledger after a batch in which each of these accounts was sent 100,000 lamports from Solana.
    fn funded(l: &crate::solana_squared::step::Ledger, keys: &[Root]) -> crate::solana_squared::step::Ledger {
        let mut b = Batch::new(AT.instance, l);
        keys.iter().for_each(|k| b.deposit(*k, 100_000).unwrap());
        b.ledger().clone()
    }

    #[test]
    fn credential_gate_child_proves_hiding_scoped_and_trade_under_closing_book() {
        use crate::solana_squared::credentials::{door, no_grants};
        use crate::solana_squared::step::{Ledger, account, last_wire::tests::descriptor};
        let cred_desc = descriptor("credential");
        let gate_desc = descriptor("credential_gate_child");
        let scoped_shape = descriptor("credential_scoped");
        let trade_shape = descriptor("credential_trade");
        let dir_auth = dir_authority(
            &[42; 50],
            &[7; 50],
            crate::solana_squared::oblivious_directory_account::LeasePolicy::DISABLED,
            &crate::solana_squared::oblivious_directory_account::ReceiptRoster::EMPTY,
        );
        let pins = Pins {
            authority: authority_root(dir_auth, cred_desc.digest()),
            edit: ZERO,
            gate: gate_desc.digest(),
            studio: ZERO,
        };
        let mut issuer = Issuer::new([3; 32], 7, 40).unwrap();
        let policy = CredentialPolicy {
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
        let idx = issuer.enroll([34, 756, 1, 0, 999, 1024], vc_hold(&blind)).unwrap();
        let cred = issuer.credential(idx, blind).unwrap().unwrap();
        let door_ctx = door(&policy.venue);
        let revoked = TagSet::default();
        let standing = GateStanding::from_policy(
            &policy,
            door_ctx.cap.cap_id(),
            cred.attestation.cred_root,
            no_grants(),
            revoked.root(),
            cred.attestation.issuer_epoch,
        );
        let tags0 = TagSet::default();
        let doors0 = Doors { standing: standing.commitment(), history: ZERO, tags: tags0.root() };
        let frame0 = Frame { directory: [1; 4], studio: [2; 4], doors: doors0.commitment(), config: pins.config() };

        let shapes = [scoped_shape.clone(), trade_shape.clone()];
        let registry = ProvenKey {
            terms: pins.config(),
            shapes: shapes.iter().map(Descriptor::digest).collect(),
            asset: 0,
        };
        let make_batch = |pre: Frame| {
            let l = Ledger::genesis(vec![(AT.account, account(&registry.bound_vk(), &pre.commitment()))], &[]).unwrap();
            let mut b = Batch::new(AT.instance, &l);
            b.tick();
            b
        };
        let words32 = |b: &[u8; 32]| -> Root {
            std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
        };

        // 1. Scoped door proof (slot 0) through real hiding UniformBlindVc + CredentialGateChild + ClosingBook lane 18
        let mut batch = make_batch(frame0);
        let salt = [77; 4];
        let bind = Binding::for_batch(&batch, AT.account, salt).unwrap();
        let scope = scope_id(&policy.venue, b"poll", 1);
        let subject = [33u8; 32];
        let (st, mut hiding_streams) = standing.prove_hiding(&policy, &cred, &scope, &subject, None, [23; 32]).unwrap();
        let (_, tag_path) = tags0.insert(words32(&st.scope), words32(&st.scope_tag)).unwrap();
        let (cand, doors1) = Candidate::door(pins, bind, frame0, doors0, &st, words32(&subject), Some(&tag_path)).unwrap();
        let (_, rev_path) = revoked.path_of(words32(&st.scope_tag));
        // Negative controls: mutated hiding stream, revoked tag, and wrong subject binding must all fail.
        hiding_streams[0][0] ^= 1;
        assert!(standing.prove_child(pins, dir_auth, &cred_desc, bind, frame0, cand.after(), doors0, true, &st, words32(&subject), &rev_path, &hiding_streams, [29; 32]).is_err());
        hiding_streams[0][0] ^= 1;
        let (revoked_with_tag, _) = revoked.insert_key(words32(&st.scope_tag)).unwrap();
        let mut revoked_standing = standing;
        revoked_standing.revoked_root = revoked_with_tag.root();
        let revoked_doors = Doors { standing: revoked_standing.commitment(), ..doors0 };
        let revoked_frame = Frame { doors: revoked_doors.commitment(), ..frame0 };
        let (_, bad_rev_path) = revoked_with_tag.path_of(words32(&st.scope_tag));
        assert!(revoked_standing.prove_child(pins, dir_auth, &cred_desc, bind, revoked_frame, cand.after(), revoked_doors, true, &st, words32(&subject), &bad_rev_path, &hiding_streams, [29; 32]).is_err());
        let wrong_subject = [34u8; 32];
        assert!(standing.prove_child(pins, dir_auth, &cred_desc, bind, frame0, cand.after(), doors0, true, &st, words32(&wrong_subject), &rev_path, &hiding_streams, [29; 32]).is_err());
        // Additional policy-clause planted controls (schema_id, shown attribute, range, expiry):
        let mut bad_schema = standing;
        bad_schema.schema_id += 1;
        let bad_schema_doors = Doors { standing: bad_schema.commitment(), ..doors0 };
        let bad_schema_frame = Frame { doors: bad_schema_doors.commitment(), ..frame0 };
        assert!(bad_schema.prove_child(pins, dir_auth, &cred_desc, bind, bad_schema_frame, cand.after(), bad_schema_doors, true, &st, words32(&subject), &rev_path, &hiding_streams, [29; 32]).is_err());
        let mut bad_shown = standing;
        bad_shown.shown[1] ^= 1;
        let bad_shown_doors = Doors { standing: bad_shown.commitment(), ..doors0 };
        let bad_shown_frame = Frame { doors: bad_shown_doors.commitment(), ..frame0 };
        assert!(bad_shown.prove_child(pins, dir_auth, &cred_desc, bind, bad_shown_frame, cand.after(), bad_shown_doors, true, &st, words32(&subject), &rev_path, &hiding_streams, [29; 32]).is_err());
        let mut bad_range = standing;
        bad_range.range_lo = 100;
        let bad_range_doors = Doors { standing: bad_range.commitment(), ..doors0 };
        let bad_range_frame = Frame { doors: bad_range_doors.commitment(), ..frame0 };
        assert!(bad_range.prove_child(pins, dir_auth, &cred_desc, bind, bad_range_frame, cand.after(), bad_range_doors, true, &st, words32(&subject), &rev_path, &hiding_streams, [29; 32]).is_err());
        // Expiry: admitted in its last slot and refused in the one after, with nothing else changed.
        let mut ends = st.clone();
        ends.eff_expiry = bind.slot;
        assert!(Candidate::door(pins, bind, frame0, doors0, &ends, words32(&subject), Some(&tag_path)).is_ok());
        let after_end = Binding { slot: bind.slot + 1, ..bind };
        assert!(Candidate::door(pins, after_end, frame0, doors0, &ends, words32(&subject), Some(&tag_path)).is_err());

        let gate_child = standing
            .prove_child(pins, dir_auth, &cred_desc, bind, frame0, cand.after(), doors0, true, &st, words32(&subject), &rev_path, &hiding_streams, [29; 32])
            .unwrap();
        gate_child.verify().unwrap();
        let outer = cand.prove(Some((&gate_desc, &gate_child)), [30; 32]).unwrap();
        let leg = cand.append_bound(&mut batch, salt, &registry, &shapes[0], outer).unwrap();
        checked_wire(&batch, &leg, 0);

        // 2. Trade door proof (slot 1) with zero scope and non-zero port
        let frame1 = cand.after();
        assert_eq!(frame1.doors, doors1.commitment());
        let mut batch2 = make_batch(frame1);
        let salt2 = [78; 4];
        let bind2 = Binding::for_batch(&batch2, AT.account, salt2).unwrap();
        let (st_t, hiding_t) = standing.prove_hiding(&policy, &cred, &[0; 32], &subject, Some([9; 32]), [24; 32]).unwrap();
        let (cand_t, _) = Candidate::door(pins, bind2, frame1, doors1, &st_t, words32(&subject), None).unwrap();
        let (_, rev_path_t) = revoked.path_of(words32(&st_t.scope_tag));
        let gate_child_t = standing
            .prove_child(pins, dir_auth, &cred_desc, bind2, frame1, cand_t.after(), doors1, false, &st_t, words32(&subject), &rev_path_t, &hiding_t, [31; 32])
            .unwrap();
        let outer_t = cand_t.prove(Some((&gate_desc, &gate_child_t)), [32; 32]).unwrap();
        let leg_t = cand_t.append_bound(&mut batch2, salt2, &registry, &shapes[1], outer_t).unwrap();
        checked_wire(&batch2, &leg_t, 1);
    }

    #[test]
    fn lease_paid_tx_matches_stepbook_tx_of() {
        use crate::solana_squared::oblivious_directory_account::LeasePolicy;
        use crate::solana_squared::step::{Crossing, tx_of};
        let stmt = [0x2au8; 50];
        let lease = LeasePolicy { treasury: [11, 22, 33, 44], price: 250_000, max_term: 500, grace_slots: 10 };
        let payer_key = [1, 2, 3, 4];
        let dir_key = [5, 6, 7, 8];
        let salt_seed = [9, 10, 11, 12];
        let salt = lease_pay_salt(&stmt, salt_seed);
        let expected = tx_of(&salt, &[Crossing::value(lease.treasury, lease.price)], [payer_key, dir_key].into_iter());
        assert_eq!(lease_paid_tx(&stmt, lease, payer_key, dir_key, salt_seed), expected);
    }

    // A directory action happens in its own slot. The small Step child
    // includes only this block's tick. Execute earlier blocks separately.
    fn at_slot(ledger: &crate::solana_squared::step::Ledger, slot: u64) -> Batch {
        let mut b = Batch::new(AT.instance, ledger);
        while b.ledger().slot < slot {
            b.tick();
            if b.ledger().slot < slot {
                b.run().unwrap();
                b = Batch::new(AT.instance, b.ledger());
            }
        }
        assert_eq!(b.ledger().slot, slot);
        b
    }

    fn lease_transaction(
        batch: &Batch, payer_keys: &crate::solana_squared::step::Keys, payer_key: Root,
        lease: &crate::solana_squared::oblivious_directory_account::LeasePolicy, salt: Root, post: Root,
    ) -> Transaction {
        use crate::solana_squared::step::Crossing;
        let exits = vec![Crossing::value(lease.treasury, lease.price)];
        let tx_root = tx_of(&salt, &exits, [payer_key, AT.account].into_iter());
        let payer_moves = Moves::lamports(-(lease.price as i64));
        let payer_sig = payer_keys
            .sign(0, &batch.leg_digest(&tx_root, &payer_key, &ZERO, &payer_moves).unwrap())
            .unwrap();
        Transaction {
            salt,
            exits,
            legs: vec![
                StepLeg {
                    key: payer_key,
                    commitment: ZERO,
                    moves: payer_moves,
                    auth: Auth::Signed(payer_sig),
                },
                StepLeg {
                    key: AT.account,
                    commitment: post,
                    moves: Moves::default(),
                    auth: Auth::Claimed,
                },
            ],
            ..Transaction::default()
        }
    }

    #[test]
    fn paid_replacement_proves_only_the_current_tick() {
        use crate::solana_squared::oblivious_directory_account::LeasePolicy;
        use crate::solana_squared::step::{Keys, Ledger, account, fold};
        let lease = LeasePolicy { treasury: [55, 56, 57, 58], price: 1_000, max_term: 50, grace_slots: 3 };
        let payer = [191, 192, 193, 194];
        let signer = Keys::new([92; 32]);
        let dir = account(&[77; 4], &META);
        let before = funded(&Ledger::genesis(vec![(payer, account(&signer.vk(), &ZERO)), (AT.account, dir)], &[]).unwrap(), &[payer]);
        let mut current = at_slot(&before, 9);
        let mut accumulated = Batch::new(AT.instance, &before);
        for _ in 0..9 { accumulated.tick(); }
        let tx = lease_transaction(&current, &signer, payer, &lease, [18; 4], [21; 4]);
        for b in [&mut current, &mut accumulated] {
            b.transaction(&tx).unwrap();
        }
        assert_eq!(current.ledger().root(), accumulated.ledger().root());
        assert_eq!(current.claims(), accumulated.claims());
        let [claim] = current.claims() else { panic!("one directory claim") };
        assert_eq!(Place::of(current.instance(), claim).unwrap().slot, 9);
        let room = fold::room("small").unwrap().counts().unwrap();
        assert!(!accumulated.tile_counts().unwrap().fits(&room));
        assert!(current.tile_counts().unwrap().fits(&room));
        let child = current.proving_tape().prove_child("small", [5; 32]).unwrap();
        child.holds().unwrap();
        assert_eq!(child.statement().settled_root, accumulated.ledger().root());
    }

    #[test]
    fn directory_edit_child_proves_register_update_and_refusal_under_closing_book() {
        use crate::solana_squared::oblivious_directory_account::{
            Forced, GLOBAL_REGISTER_CONTEXT, LeasePolicy, NotarylessJudge, RECEIPT_CERT_MAGIC,
            RECEIPT_SIGN_CONTEXT, ReceiptRoster, Refusal, Registration, SPUB_REGISTER_CONTEXT,
            SSEC_REGISTER_CONTEXT, UPDATE_CONTEXT, Update,
        };
        use crate::solana_squared::step::{
            Auth, Crossing, Ledger, Moves, StepLeg, Transaction, account, last_wire::tests::descriptor,
            tx_of,
        };
        use dsig_mldsa::{MlDsaLevel, ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic};

        let cred_desc = descriptor("credential");
        let edit_desc = descriptor("directory_edit_child");
        let seal_shape = descriptor("directory_seal");
        let edit_shape = descriptor("directory_edit");
        let toprf = [42u8; 50];
        let home = [7u8; 50];
        let lease = LeasePolicy { treasury: [55, 56, 57, 58], price: 1_000, max_term: 50, grace_slots: 3 };
        let seats: Vec<(Vec<u8>, _)> = (0u8..3)
            .map(|i| ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[120 + i; 32]))
            .collect();
        let roster = ReceiptRoster::new(2, seats.iter().map(|(pk, _)| pk.clone()).collect()).unwrap();
        let dir_auth = dir_authority(&toprf, &home, lease, &roster);
        let pins = Pins {
            authority: authority_root(dir_auth, cred_desc.digest()),
            edit: edit_desc.digest(),
            gate: ZERO,
            studio: ZERO,
        };
        let shapes = [seal_shape, edit_shape];
        let registry = ProvenKey {
            terms: pins.config(),
            shapes: shapes.iter().map(Descriptor::digest).collect(),
            asset: 0,
        };
        let judge = NotarylessJudge::with_lease_and_roster(home, lease, roster.clone());
        let mut dir = Directory::genesis(toprf, 16);
        let mut meta = DirectoryMeta::of_directory(&dir, 0, ZERO, ZERO);
        let payer_key = [191, 192, 193, 194];
        let pay_seed = [201, 202, 203, 204];

        let make_drcer = |name_key: &[u8; 50], pk: &[u8], q: u16, digest: [u8; 32]| -> Vec<u8> {
            let msg = ReceiptRoster::receipt_message(&toprf, q, name_key, pk, &digest);
            let mut cert = RECEIPT_CERT_MAGIC.to_vec();
            cert.extend_from_slice(&q.to_le_bytes());
            cert.extend_from_slice(&digest);
            for (i, (_, sk)) in seats.iter().enumerate() {
                if q & (1 << i) != 0 {
                    cert.extend_from_slice(&ml_dsa_sign_deterministic(sk, &msg, RECEIPT_SIGN_CONTEXT).unwrap());
                }
            }
            cert
        };

        let payer_keys = crate::solana_squared::step::Keys::new([91; 32]);
        let payer_acc = || account(&payer_keys.vk(), &ZERO);
        let make_batch = |pre: Frame, slot: u64| {
            let l = Ledger::genesis(
                vec![
                    (payer_key, payer_acc()),
                    (AT.account, account(&registry.bound_vk(), &pre.commitment())),
                ],
                &[],
            )
            .unwrap();
            at_slot(&funded(&l, &[payer_key]), slot)
        };
        let frame_of = |d: &Directory, m: &DirectoryMeta| Frame {
            directory: Frame::directory_leaf(d, m.commitment()),
            studio: [8; 4],
            doors: [9; 4],
            config: pins.config(),
        };
        let paid_binding = |batch: &Batch, stmt: &[u8; 50], seed: Root| -> Binding {
            let salt = lease_pay_salt(stmt, seed);
            let tx = tx_of(&salt, &[Crossing::value(lease.treasury, lease.price)], [payer_key, AT.account].into_iter());
            let held = batch.ledger().get(&AT.account).and_then(crate::solana_squared::Account::as_vk).unwrap();
            Binding {
                instance: *batch.instance(),
                tx,
                account: AT.account,
                nonce: held.nonce,
                slot: batch.ledger().slot,
            }
        };
        let append_paid_bound = |batch: &mut Batch, cand: &Candidate, stmt: &[u8; 50], seed: Root, proof: LastWireProof| {
            let tx = lease_transaction(batch, &payer_keys, payer_key, &lease, lease_pay_salt(stmt, seed), cand.after().commitment());
            batch.transaction(&tx).unwrap();
            let claim = batch.claims().last().unwrap();
            let leg = crate::solana_squared::step::closing::ProvenLeg {
                key: registry.clone(),
                shape: shapes[1].clone(),
                proof,
            };
            let bytes = leg.node_bytes().unwrap();
            let call = super::super::ProgramCall::from_node_bytes(&bytes).unwrap();
            call.check_node(batch.instance(), claim).unwrap();
            use super::super::{Keys, ORDERS, RIGHTS, SHAPE, Shown, closing_book};
            use crate::solana_squared::step::fold::ROOMS;
            let keys = Keys::new(descriptor("fold"), descriptor(SHAPE), descriptor(ORDERS), descriptor(RIGHTS), ROOMS.map(descriptor));
            let child = batch.proving_tape().prove_child("small", [5; 32]).unwrap();
            let closed = closing_book().run(batch.instance(), &keys, &child, &[Shown::Transmitted(claim, &call)]).unwrap();
            assert_eq!(closed.statement.outs[1..5], ZERO);
        };

        // 1. Paid GlobalHandle registration (mode 2, DRGCER04 2-of-3 quorum, lease_expiry = 5) with atomic 2-leg + 1-exit StepBook tx.
        let (pk_g, sk_g) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[5; 32]);
        let key_g = NotarylessJudge::global_handle_key_v2(&toprf, &[0x5a; 32]);
        let owner_pin_g = oblivious_naming::principal_pin(&pk_g);
        let reg_g = Registration {
            name_key: key_g,
            mode: Mode::GlobalHandle,
            owner_pin: owner_pin_g,
            ciphertext_digest: [12; 32],
            blob_digest: [13; 32],
            lease_expiry: 5,
            fee_nullifier: [14; 32],
        };
        let stmt_g = reg_g.statement(&home, &toprf);
        let sig_g = ml_dsa_sign_deterministic(&sk_g, &stmt_g, GLOBAL_REGISTER_CONTEXT).unwrap();
        let drcer_g = make_drcer(&key_g, &pk_g, 0b101, [0x66; 32]);
        let payload_g = NotarylessJudge::encode_global_handle_parts(&pk_g, &sig_g, &drcer_g);
        let action1 = Action::Register(reg_g.clone(), payload_g.clone(), true);

        let step_replay = |before: &Directory, act: &Action| {
            let rep = Replay::new(before, &judge, act).unwrap();
            let edit_dg: Root = rep.opening().unwrap().1[16..20].try_into().unwrap();
            let mut after = before.clone();
            let rec = after.step(&judge, act).unwrap();
            (rep, after, rec, edit_dg)
        };

        let frame0 = frame_of(&dir, &meta);
        let mut batch1 = make_batch(frame0, 0);
        let bind1 = paid_binding(&batch1, &stmt_g, pay_seed);
        let (replay1, dir1, _, edit_dg1) = step_replay(&dir, &action1);
        let mut wit1 = EditWitness::from_action(&dir, &dir1, &action1, home, lease, roster.clone(), payer_key, pay_seed).unwrap();
        let meta1 = DirectoryMeta::of_directory(&dir1, 0, ZERO, h(meta.v2_chain, edit_dg1));
        let mut cand1 = Candidate::directory(pins, bind1, frame0, [meta.commitment(), meta1.commitment()], &replay1).unwrap();

        // Planted controls (E1, E2, E3, F3, P3, DRGCER04):
        // (a) Wrong dir_authority
        assert!(execute_edit_child(pins, [99; 4], cred_desc.digest(), bind1, frame0, cand1.after(), &meta, &meta1, &replay1, &wit1).is_err());
        // (b) F3/P3 wrong treasury / wrong price / unpaid single-leg tx / payerKey == dirKey
        let wrong_tx_bind = Binding::for_batch(&batch1, AT.account, [61; 4]).unwrap();
        assert!(execute_edit_child(pins, dir_auth, cred_desc.digest(), wrong_tx_bind, frame0, cand1.after(), &meta, &meta1, &replay1, &wit1).is_err());
        let mut bad_treasury_lease = lease;
        bad_treasury_lease.treasury[0] ^= 1;
        let bad_tx_treasury = Binding { tx: lease_paid_tx(&stmt_g, bad_treasury_lease, payer_key, AT.account, pay_seed), ..bind1 };
        assert!(execute_edit_child(pins, dir_auth, cred_desc.digest(), bad_tx_treasury, frame0, cand1.after(), &meta, &meta1, &replay1, &wit1).is_err());
        let mut bad_price_lease = lease;
        bad_price_lease.price -= 1;
        let bad_tx_price = Binding { tx: lease_paid_tx(&stmt_g, bad_price_lease, payer_key, AT.account, pay_seed), ..bind1 };
        assert!(execute_edit_child(pins, dir_auth, cred_desc.digest(), bad_tx_price, frame0, cand1.after(), &meta, &meta1, &replay1, &wit1).is_err());
        wit1.payer_key = AT.account;
        let self_pay_bind = Binding { tx: lease_paid_tx(&stmt_g, lease, AT.account, AT.account, pay_seed), ..bind1 };
        assert!(execute_edit_child(pins, dir_auth, cred_desc.digest(), self_pay_bind, frame0, cand1.after(), &meta, &meta1, &replay1, &wit1).is_err());
        wit1.payer_key = payer_key;
        // (c) Mutated v2_chain & mutated gap sibling
        let mut bad_meta1 = meta1;
        bad_meta1.v2_chain[0] ^= 1;
        assert!(execute_edit_child(pins, dir_auth, cred_desc.digest(), bind1, frame0, cand1.after(), &meta, &bad_meta1, &replay1, &wit1).is_err());
        wit1.gap_path[0][0] ^= 1;
        assert!(execute_edit_child(pins, dir_auth, cred_desc.digest(), bind1, frame0, cand1.after(), &meta, &meta1, &replay1, &wit1).is_err());
        wit1.gap_path[0][0] ^= 1;
        // (d) E1 forged primary ML-DSA-44 signature
        wit1.mldsa_arena[2 * crate::mldsa44_book::A_HASH] ^= 1;
        assert!(execute_edit_child(pins, dir_auth, cred_desc.digest(), bind1, frame0, cand1.after(), &meta, &meta1, &replay1, &wit1).is_err());
        wit1.mldsa_arena[2 * crate::mldsa44_book::A_HASH] ^= 1;
        // (e) DRGCER04 in-circuit controls directly hitting DirectoryEditChild VM:
        //   (e1) Corrupted seat receipt signature inside rcpt_arenas[0]
        wit1.rcpt_arenas[0][2 * crate::mldsa44_book::A_HASH] ^= 1;
        assert!(execute_edit_child(pins, dir_auth, cred_desc.digest(), bind1, frame0, cand1.after(), &meta, &meta1, &replay1, &wit1).is_err());
        wit1.rcpt_arenas[0][2 * crate::mldsa44_book::A_HASH] ^= 1;
        //   (e2) Below-threshold q (1 signer when threshold = 2)
        let mut under_wit = wit1.clone();
        under_wit.rcpt_q = 0b001;
        under_wit.rcpt_arenas.truncate(1);
        assert!(execute_edit_child(pins, dir_auth, cred_desc.digest(), bind1, frame0, cand1.after(), &meta, &meta1, &replay1, &under_wit).is_err());
        //   (e3) Bit set >= totalSeats (bit 3 when totalSeats = 3)
        let mut oob_wit = wit1.clone();
        oob_wit.rcpt_q = 0b1001;
        assert!(execute_edit_child(pins, dir_auth, cred_desc.digest(), bind1, frame0, cand1.after(), &meta, &meta1, &replay1, &oob_wit).is_err());
        //   (e4) Duplicate seat key in roster (even with dir_auth matching the duplicate roster!)
        let dup_roster = ReceiptRoster { threshold: 2, keys: vec![seats[0].0.clone(), seats[0].0.clone()] };
        let dup_auth = dir_authority(&toprf, &home, lease, &dup_roster);
        let dup_pins = Pins { authority: authority_root(dup_auth, cred_desc.digest()), ..pins };
        let dup_frame0 = Frame { config: dup_pins.config(), ..frame0 };
        let dup_after = Frame { config: dup_pins.config(), ..cand1.after() };
        let mut dup_wit = wit1.clone();
        dup_wit.roster = dup_roster;
        dup_wit.rcpt_q = 0b11;
        assert!(execute_edit_child(dup_pins, dup_auth, cred_desc.digest(), bind1, dup_frame0, dup_after, &meta, &meta1, &replay1, &dup_wit).is_err());
        //   (e5) Seat key from another roster signing a valid DRGCER04 cert -> fails rk[i] hash check!
        let (rogue_pk, rogue_sk) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[250; 32]);
        let rogue_msg = ReceiptRoster::receipt_message(&toprf, 0b101, &key_g, &pk_g, &[0x66; 32]);
        let rogue_sig = ml_dsa_sign_deterministic(&rogue_sk, &rogue_msg, RECEIPT_SIGN_CONTEXT).unwrap();
        let mut rogue_arena = crate::mldsa44_book::lay44(&rogue_pk, &rogue_msg, RECEIPT_SIGN_CONTEXT, &rogue_sig, &wit1.roots).unwrap().0;
        let mut rogue_out = vec![0u64; 110 * 2];
        let mut st = [0u64; 25];
        for blk in 0..10 {
            for j in 0..17 { st[j] ^= rogue_arena[17 * blk + j]; }
            dsig_field::keccak::keccak_p12(&mut st);
            rogue_out[22 * blk..22 * blk + 21].copy_from_slice(&st[..21]);
        }
        rogue_arena.extend_from_slice(&rogue_out);
        let mut rogue_wit = wit1.clone();
        rogue_wit.rcpt_arenas[0] = rogue_arena;
        assert!(execute_edit_child(pins, dir_auth, cred_desc.digest(), bind1, frame0, cand1.after(), &meta, &meta1, &replay1, &rogue_wit).is_err());
        //   (e6) Wrong owner pk (DRGCER04 certified pk_other, while pk_g signed stmt) -> refused at Judge & VM!
        let (pk_other, _) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[251; 32]);
        let wrong_pk_drcer = make_drcer(&key_g, &pk_other, 0b101, [0x66; 32]);
        let wrong_pk_payload = NotarylessJudge::encode_global_handle_parts(&pk_g, &sig_g, &wrong_pk_drcer);
        assert!(Replay::new(&dir, &judge, &Action::Register(reg_g.clone(), wrong_pk_payload, true)).is_err());
        // (f) E2 name-A vs name-B witness substitution
        let (pk_b, sk_b) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[99; 32]);
        let key_b = NotarylessJudge::scoped_secret_key(&pk_b);
        let reg_b = Registration {
            name_key: key_b,
            mode: Mode::ScopedSecret,
            owner_pin: oblivious_naming::principal_pin(&pk_b),
            ciphertext_digest: [52; 32],
            blob_digest: [53; 32],
            lease_expiry: 0,
            fee_nullifier: [54; 32],
        };
        let sig_b = ml_dsa_sign_deterministic(&sk_b, &reg_b.statement(&home, &toprf), SSEC_REGISTER_CONTEXT).unwrap();
        let action_b = Action::Register(reg_b, NotarylessJudge::encode_scoped_secret(&pk_b, &sig_b), false);
        let mut dir_b = dir.clone();
        dir_b.step(&judge, &action_b).unwrap();
        let wit_b = EditWitness::from_action(&dir, &dir_b, &action_b, home, lease, roster.clone(), ZERO, ZERO).unwrap();
        let meta_b = DirectoryMeta::of_directory(&dir_b, 0, ZERO, meta1.v2_chain);
        let after_b = Frame { directory: Frame::directory_leaf(&dir1, meta_b.commitment()), ..frame0 };
        assert!(execute_edit_child(pins, dir_auth, cred_desc.digest(), bind1, frame0, after_b, &meta, &meta_b, &replay1, &wit_b).is_err());

        // Settle the real paid 2-leg + 1-exit GlobalHandle registration through ClosingBook lane 18!
        let child1 = prove_edit_child(pins, dir_auth, cred_desc.digest(), bind1, frame0, cand1.after(), &meta, &meta1, &replay1, &wit1, [41; 32]).unwrap();
        child1.verify().unwrap();
        cand1.check_edit_child(&edit_desc, &child1).unwrap();
        let outer1 = cand1.prove(Some((&edit_desc, &child1)), [42; 32]).unwrap();

        // P2 planted control: debiting `dirKey` (-lease.price) instead of `payerKey` (0) produces
        // the exact same `tx_of`, passes `StepBook` conservation, and MUST FAIL RED in both
        // `ProgramCall::check_node` and `ClosingBook::run` (lane 18 enforces Moves::lamports(0) on dirKey)!
        {
            let dir_acc = account(&registry.bound_vk(), &frame0.commitment());
            let l_p2 = Ledger::genesis(
                vec![
                    (payer_key, payer_acc()),
                    (AT.account, dir_acc),
                ],
                &[],
            )
            .unwrap();
            let mut batch_p2 = Batch::new(AT.instance, &funded(&l_p2, &[payer_key, AT.account]));
            let salt_p2 = lease_pay_salt(&stmt_g, pay_seed);
            let exits_p2 = vec![Crossing::value(lease.treasury, lease.price)];
            let tx_root_p2 = tx_of(&salt_p2, &exits_p2, [payer_key, AT.account].into_iter());
            let payer_sig_p2 = payer_keys
                .sign(0, &batch_p2.leg_digest(&tx_root_p2, &payer_key, &ZERO, &Moves::default()).unwrap())
                .unwrap();
            let tx_p2 = Transaction {
                salt: salt_p2,
                exits: exits_p2,
                legs: vec![
                    StepLeg {
                        key: payer_key,
                        commitment: ZERO,
                        moves: Moves::default(),
                        auth: Auth::Signed(payer_sig_p2),
                    },
                    StepLeg {
                        key: AT.account,
                        commitment: cand1.after().commitment(),
                        moves: Moves::lamports(-(lease.price as i64)),
                        auth: Auth::Claimed,
                    },
                ],
                ..Transaction::default()
            };
            batch_p2.transaction(&tx_p2).unwrap();
            let bad_claim = batch_p2.claims().last().unwrap();
            let leg_p2 = crate::solana_squared::step::closing::ProvenLeg {
                key: registry.clone(),
                shape: shapes[1].clone(),
                proof: outer1.clone(),
            };
            let call_p2 = super::super::ProgramCall::from_node_bytes(&leg_p2.node_bytes().unwrap()).unwrap();
            assert!(call_p2.check_node(batch_p2.instance(), bad_claim).is_err());
            use super::super::{Keys, ORDERS, RIGHTS, SHAPE, Shown, closing_book};
            use crate::solana_squared::step::fold::ROOMS;
            let keys = Keys::new(descriptor("fold"), descriptor(SHAPE), descriptor(ORDERS), descriptor(RIGHTS), ROOMS.map(descriptor));
            let child_p2 = batch_p2.proving_tape().prove_child("small", [5; 32]).unwrap();
            assert!(closing_book().run(batch_p2.instance(), &keys, &child_p2, &[Shown::Transmitted(bad_claim, &call_p2)]).is_err());
        }

        append_paid_bound(&mut batch1, &cand1, &stmt_g, pay_seed, outer1);

        // 2. ScopedPublic registration (mode 1, unpaid single-leg)
        dir = dir1;
        meta = meta1;
        let (pk_p, sk_p) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[6; 32]);
        let pin_p = oblivious_naming::principal_pin(&pk_p);
        let spub_path = [0x33u8; 50];
        let key_p = NotarylessJudge::scoped_public_key(&pin_p, &spub_path);
        let reg_p = Registration {
            name_key: key_p,
            mode: Mode::ScopedPublic,
            owner_pin: pin_p,
            ciphertext_digest: [32; 32],
            blob_digest: [33; 32],
            lease_expiry: 0,
            fee_nullifier: [34; 32],
        };
        let sig_p = ml_dsa_sign_deterministic(&sk_p, &reg_p.statement(&home, &toprf), SPUB_REGISTER_CONTEXT).unwrap();
        let action_p = Action::Register(reg_p, NotarylessJudge::encode_scoped_public(&pk_p, &sig_p, &spub_path), false);
        let frame_p = frame_of(&dir, &meta);
        let batch_p = make_batch(frame_p, 0);
        let bind_p = Binding::for_batch(&batch_p, AT.account, [65; 4]).unwrap();
        let (replay_p, dir_p, _, edit_dg_p) = step_replay(&dir, &action_p);
        let wit_p = EditWitness::from_action(&dir, &dir_p, &action_p, home, lease, roster.clone(), ZERO, ZERO).unwrap();
        let meta_p = DirectoryMeta::of_directory(&dir_p, 0, ZERO, h(meta.v2_chain, edit_dg_p));
        let cand_p = Candidate::directory(pins, bind_p, frame_p, [meta.commitment(), meta_p.commitment()], &replay_p).unwrap();
        prove_edit_child(pins, dir_auth, cred_desc.digest(), bind_p, frame_p, cand_p.after(), &meta, &meta_p, &replay_p, &wit_p, [48; 32]).unwrap().verify().unwrap();

        // 3. Unpaid active Update of GlobalHandle (same lease_expiry = 5) + planted control trying to lengthen lease unpaid!
        dir = dir_p;
        meta = meta_p;
        let bad_extend = Update {
            name_key: key_g, seq: 2, owner_pin: owner_pin_g,
            ciphertext_digest: [22; 32], blob_digest: [23; 32], lease_expiry: 10,
        };
        let mut shown_ext = pk_g.clone();
        shown_ext.extend_from_slice(&ml_dsa_sign_deterministic(&sk_g, &bad_extend.digest(&home), UPDATE_CONTEXT).unwrap());
        assert!(Replay::new(&dir, &judge, &Action::Update(bad_extend.clone(), shown_ext.clone(), false)).is_err());

        let upd_keep = Update { lease_expiry: 5, ..bad_extend };
        let mut shown_keep = pk_g.clone();
        shown_keep.extend_from_slice(&ml_dsa_sign_deterministic(&sk_g, &upd_keep.digest(&home), UPDATE_CONTEXT).unwrap());
        let action_u1 = Action::Update(upd_keep, shown_keep, false);
        let frame_u1 = frame_of(&dir, &meta);
        let mut batch_u1 = make_batch(frame_u1, 0);
        let salt_u1 = [62; 4];
        let bind_u1 = Binding::for_batch(&batch_u1, AT.account, salt_u1).unwrap();
        let (replay_u1, dir_u1, _, edit_dg_u1) = step_replay(&dir, &action_u1);
        let mut wit_u1 = EditWitness::from_action(&dir, &dir_u1, &action_u1, home, lease, roster.clone(), ZERO, ZERO).unwrap();
        let meta_u1 = DirectoryMeta::of_directory(&dir_u1, 0, ZERO, h(meta.v2_chain, edit_dg_u1));
        let mut cand_u1 = Candidate::directory(pins, bind_u1, frame_u1, [meta.commitment(), meta_u1.commitment()], &replay_u1).unwrap();
        // E1 Update planted control: flip 1 bit in ML-DSA-44 pk -> fails!
        wit_u1.mldsa_arena[0] ^= 1;
        assert!(execute_edit_child(pins, dir_auth, cred_desc.digest(), bind_u1, frame_u1, cand_u1.after(), &meta, &meta_u1, &replay_u1, &wit_u1).is_err());
        wit_u1.mldsa_arena[0] ^= 1;
        let child_u1 = prove_edit_child(pins, dir_auth, cred_desc.digest(), bind_u1, frame_u1, cand_u1.after(), &meta, &meta_u1, &replay_u1, &wit_u1, [43; 32]).unwrap();
        cand_u1.check_edit_child(&edit_desc, &child_u1).unwrap();
        let outer_u1 = cand_u1.prove(Some((&edit_desc, &child_u1)), [44; 32]).unwrap();
        let leg_u1 = cand_u1.append_bound(&mut batch_u1, salt_u1, &registry, &shapes[1], outer_u1).unwrap();
        checked_wire(&batch_u1, &leg_u1, 1);

        // 4. F1 planted control: EnqueueForced with 1 flipped signature byte refused at enqueue & witness build!
        dir = dir_u1;
        meta = meta_u1;
        let mut bad_payload_g = payload_g.clone();
        bad_payload_g[1350] ^= 1;
        let bad_forced = Forced { enqueued_slot: 0, of: reg_g.clone(), payload_digest: Forced::digest(&bad_payload_g) };
        let bad_enq = Action::EnqueueForced(bad_forced, bad_payload_g, true);
        assert!(Replay::new(&dir, &judge, &bad_enq).is_err());
        assert!(EditWitness::from_action(&dir, &dir, &bad_enq, home, lease, roster.clone(), payer_key, pay_seed).is_err());

        // 5. E4 AdvanceClock to last slot of grace (lease_expiry = 5, grace = 3 -> slot 8):
        let action_clk8 = Action::AdvanceClock(8);
        let frame_c8 = frame_of(&dir, &meta);
        let batch_c8 = make_batch(frame_c8, 8);
        let bind_c8 = Binding::for_batch(&batch_c8, AT.account, [66; 4]).unwrap();
        let (replay_c8, dir_c8, _, edit_dg_c8) = step_replay(&dir, &action_clk8);
        assert!(dir_c8.entry(&key_g).is_none() && dir_c8.has_key(&key_g));
        let wit_c8 = EditWitness::from_action(&dir, &dir_c8, &action_clk8, home, lease, roster.clone(), ZERO, ZERO).unwrap();
        let meta_c8 = DirectoryMeta::of_directory(&dir_c8, 0, ZERO, h(meta.v2_chain, edit_dg_c8));
        let cand_c8 = Candidate::directory(pins, bind_c8, frame_c8, [meta.commitment(), meta_c8.commitment()], &replay_c8).unwrap();
        prove_edit_child(pins, dir_auth, cred_desc.digest(), bind_c8, frame_c8, cand_c8.after(), &meta, &meta_c8, &replay_c8, &wit_c8, [49; 32]).unwrap().verify().unwrap();

        // 6. F6(a) Paid renewal in LAST slot of grace (slot 8 == 5 + 3): proves GREEN with paid tx,
        //    and fails RED without paid tx! Meanwhile replacement at slot 8 (1 slot too early) fails KeyTaken!
        dir = dir_c8;
        meta = meta_c8;
        let upd_renew = Update {
            name_key: key_g, seq: 3, owner_pin: owner_pin_g,
            ciphertext_digest: [24; 32], blob_digest: [25; 32], lease_expiry: 20,
        };
        let stmt_renew = upd_renew.digest(&home);
        let mut shown_renew = pk_g.clone();
        shown_renew.extend_from_slice(&ml_dsa_sign_deterministic(&sk_g, &stmt_renew, UPDATE_CONTEXT).unwrap());
        let action_renew = Action::Update(upd_renew.clone(), shown_renew.clone(), true);
        let frame_rn = frame_of(&dir, &meta);
        let batch_rn = make_batch(frame_rn, 8);
        let bind_rn = paid_binding(&batch_rn, &stmt_renew, pay_seed);
        let (replay_rn, dir_rn, _, edit_dg_rn) = step_replay(&dir, &action_renew);
        let wit_rn = EditWitness::from_action(&dir, &dir_rn, &action_renew, home, lease, roster.clone(), payer_key, pay_seed).unwrap();
        let meta_rn = DirectoryMeta::of_directory(&dir_rn, 0, ZERO, h(meta.v2_chain, edit_dg_rn));
        let cand_rn = Candidate::directory(pins, bind_rn, frame_rn, [meta.commitment(), meta_rn.commitment()], &replay_rn).unwrap();
        let unpaid_rn_bind = Binding::for_batch(&batch_rn, AT.account, [67; 4]).unwrap();
        assert!(execute_edit_child(pins, dir_auth, cred_desc.digest(), unpaid_rn_bind, frame_rn, cand_rn.after(), &meta, &meta_rn, &replay_rn, &wit_rn).is_err());
        prove_edit_child(pins, dir_auth, cred_desc.digest(), bind_rn, frame_rn, cand_rn.after(), &meta, &meta_rn, &replay_rn, &wit_rn, [50; 32]).unwrap().verify().unwrap();

        // Replacement at slot 8 (1 slot too early) fails!
        let reg_take = Registration {
            name_key: key_g, mode: Mode::GlobalHandle, owner_pin: pin_p,
            ciphertext_digest: [62; 32], blob_digest: [63; 32], lease_expiry: 30, fee_nullifier: [64; 32],
        };
        let stmt_take = reg_take.statement(&home, &toprf);
        let sig_take = ml_dsa_sign_deterministic(&sk_g, &stmt_take, GLOBAL_REGISTER_CONTEXT).unwrap();
        let payload_take = NotarylessJudge::encode_global_handle_parts(&pk_g, &sig_take, &drcer_g);
        assert!(Replay::new(&dir, &judge, &Action::Register(reg_take.clone(), payload_take.clone(), true)).is_err());

        // 7. Advance 1 slot past grace (slot 9 > 5 + 3):
        let (_replay_c9, dir_c9, _, edit_dg_c9) = step_replay(&dir, &Action::AdvanceClock(9));
        let meta_c9 = DirectoryMeta::of_directory(&dir_c9, 0, ZERO, h(meta.v2_chain, edit_dg_c9));
        assert!(Replay::new(&dir_c9, &judge, &action_renew).is_err());
        assert!(Replay::new(&dir_c9, &judge, &Action::Register(reg_take.clone(), payload_take.clone(), false)).is_err());

        let action_repl = Action::Register(reg_take.clone(), payload_take.clone(), true);
        let frame_rp = frame_of(&dir_c9, &meta_c9);
        let mut batch_rp = make_batch(frame_rp, 9);
        let bind_rp = paid_binding(&batch_rp, &stmt_take, pay_seed);
        let (replay_rp, dir_rp, _, edit_dg_rp) = step_replay(&dir_c9, &action_repl);
        assert_eq!((dir_rp.gap_root(), dir_rp.len(), dir_rp.entry(&key_g).unwrap().seq), (dir_c9.gap_root(), dir_c9.len(), 3));
        let wit_rp = EditWitness::from_action(&dir_c9, &dir_rp, &action_repl, home, lease, roster.clone(), payer_key, pay_seed).unwrap();
        let meta_rp = DirectoryMeta::of_directory(&dir_rp, 0, ZERO, h(meta_c9.v2_chain, edit_dg_rp));
        let mut cand_rp = Candidate::directory(pins, bind_rp, frame_rp, [meta_c9.commitment(), meta_rp.commitment()], &replay_rp).unwrap();
        let child_rp = prove_edit_child(pins, dir_auth, cred_desc.digest(), bind_rp, frame_rp, cand_rp.after(), &meta_c9, &meta_rp, &replay_rp, &wit_rp, [51; 32]).unwrap();
        cand_rp.check_edit_child(&edit_desc, &child_rp).unwrap();
        let outer_rp = cand_rp.prove(Some((&edit_desc, &child_rp)), [52; 32]).unwrap();
        append_paid_bound(&mut batch_rp, &cand_rp, &stmt_take, pay_seed, outer_rp);
        assert!(Replay::new(&dir_rp, &judge, &action_renew).is_err());

        // 8. Forced enqueue during grace (slot 8) -> test BOTH branches at drain (slot 9):
        let f_take = Forced { enqueued_slot: 8, of: reg_take.clone(), payload_digest: Forced::digest(&payload_take) };
        let action_enq = Action::EnqueueForced(f_take, payload_take.clone(), true);
        let frame_enq = frame_of(&dir, &meta);
        let batch_enq = make_batch(frame_enq, 8);
        let bind_enq = paid_binding(&batch_enq, &stmt_take, pay_seed);
        let (replay_enq, dir_enq, _, edit_dg_enq) = step_replay(&dir, &action_enq);
        let wit_enq = EditWitness::from_action(&dir, &dir_enq, &action_enq, home, lease, roster.clone(), payer_key, pay_seed).unwrap();
        let meta_enq = DirectoryMeta::of_directory(&dir_enq, 0, ZERO, h(meta.v2_chain, edit_dg_enq));
        let cand_enq = Candidate::directory(pins, bind_enq, frame_enq, [meta.commitment(), meta_enq.commitment()], &replay_enq).unwrap();
        prove_edit_child(pins, dir_auth, cred_desc.digest(), bind_enq, frame_enq, cand_enq.after(), &meta, &meta_enq, &replay_enq, &wit_enq, [53; 32]).unwrap().verify().unwrap();

        // Branch A: owner renews at slot 8, then drain at slot 9 hits Refusal::KeyTaken (3).
        let (_, dir_a1, _, dg_rn_a) = step_replay(&dir_enq, &action_renew);
        let meta_a1 = DirectoryMeta::of_directory(&dir_a1, 0, ZERO, h(meta_enq.v2_chain, dg_rn_a));
        let (_, dir_a2, _, dg_c9_a) = step_replay(&dir_a1, &Action::AdvanceClock(9));
        let meta_a2 = DirectoryMeta::of_directory(&dir_a2, 0, ZERO, h(meta_a1.v2_chain, dg_c9_a));
        let action_dr_a = Action::DrainForced(payload_take.clone());
        let frame_da = frame_of(&dir_a2, &meta_a2);
        let batch_da = make_batch(frame_da, 9);
        let bind_da = Binding::for_batch(&batch_da, AT.account, [68; 4]).unwrap();
        let (replay_da, dir_da, rec_da, dg_da) = step_replay(&dir_a2, &action_dr_a);
        assert_eq!(rec_da.unwrap().reason, Refusal::KeyTaken);
        let wit_da = EditWitness::from_action(&dir_a2, &dir_da, &action_dr_a, home, lease, roster.clone(), ZERO, ZERO).unwrap();
        let meta_da = DirectoryMeta::of_directory(&dir_da, 0, ZERO, h(meta_a2.v2_chain, dg_da));
        let cand_da = Candidate::directory(pins, bind_da, frame_da, [meta_a2.commitment(), meta_da.commitment()], &replay_da).unwrap();
        prove_edit_child(pins, dir_auth, cred_desc.digest(), bind_da, frame_da, cand_da.after(), &meta_a2, &meta_da, &replay_da, &wit_da, [54; 32]).unwrap().verify().unwrap();

        // Branch B: owner does NOT renew -> advance to slot 9 and drain -> replaces in place (branch 14)!
        let (_, dir_b1, _, dg_c9_b) = step_replay(&dir_enq, &Action::AdvanceClock(9));
        let meta_b1 = DirectoryMeta::of_directory(&dir_b1, 0, ZERO, h(meta_enq.v2_chain, dg_c9_b));
        let action_dr_b = Action::DrainForced(payload_take);
        let frame_db = frame_of(&dir_b1, &meta_b1);
        let batch_db = make_batch(frame_db, 9);
        let bind_db = Binding::for_batch(&batch_db, AT.account, [69; 4]).unwrap();
        let (replay_db, dir_db, rec_db, dg_db) = step_replay(&dir_b1, &action_dr_b);
        assert!(rec_db.is_none());
        assert_eq!((dir_db.gap_root(), dir_db.entry(&key_g).unwrap().seq), (dir_b1.gap_root(), 3));
        let wit_db = EditWitness::from_action(&dir_b1, &dir_db, &action_dr_b, home, lease, roster.clone(), ZERO, ZERO).unwrap();
        let meta_db = DirectoryMeta::of_directory(&dir_db, 0, ZERO, h(meta_b1.v2_chain, dg_db));
        let cand_db = Candidate::directory(pins, bind_db, frame_db, [meta_b1.commitment(), meta_db.commitment()], &replay_db).unwrap();
        prove_edit_child(pins, dir_auth, cred_desc.digest(), bind_db, frame_db, cand_db.after(), &meta_b1, &meta_db, &replay_db, &wit_db, [55; 32]).unwrap().verify().unwrap();

        // 9. Lapsed-key DrainForced Refusal 4 (FeeSpent, w[9]=old.seq) and Refusal 5 (LeaseOver, w[9]=old.seq) -> PROVED GREEN!
        let reg_fee = Registration { fee_nullifier: reg_g.fee_nullifier, lease_expiry: 30, ..reg_take.clone() };
        let sig_fee = ml_dsa_sign_deterministic(&sk_g, &reg_fee.statement(&home, &toprf), GLOBAL_REGISTER_CONTEXT).unwrap();
        let pay_fee = NotarylessJudge::encode_global_handle_parts(&pk_g, &sig_fee, &drcer_g);
        let mut dir_lapsed = dir_c9.clone();
        let mut meta_lapsed = meta_c9;
        let enq_fee = Action::EnqueueForced(Forced { enqueued_slot: 9, of: reg_fee, payload_digest: Forced::digest(&pay_fee) }, pay_fee.clone(), true);
        let (_, d_ef, _, dg_ef) = step_replay(&dir_lapsed, &enq_fee);
        meta_lapsed = DirectoryMeta::of_directory(&d_ef, 0, ZERO, h(meta_lapsed.v2_chain, dg_ef));
        dir_lapsed = d_ef;
        let dr_fee = Action::DrainForced(pay_fee);
        let frame_df = frame_of(&dir_lapsed, &meta_lapsed);
        let batch_df = make_batch(frame_df, 9);
        let bind_df = Binding::for_batch(&batch_df, AT.account, [70; 4]).unwrap();
        let (rep_df, d_df, rec_df, dg_df) = step_replay(&dir_lapsed, &dr_fee);
        assert_eq!(rec_df.unwrap().reason, Refusal::FeeSpent);
        let wit_df = EditWitness::from_action(&dir_lapsed, &d_df, &dr_fee, home, lease, roster.clone(), ZERO, ZERO).unwrap();
        let meta_df = DirectoryMeta::of_directory(&d_df, 0, ZERO, h(meta_lapsed.v2_chain, dg_df));
        let cand_df = Candidate::directory(pins, bind_df, frame_df, [meta_lapsed.commitment(), meta_df.commitment()], &rep_df).unwrap();
        prove_edit_child(pins, dir_auth, cred_desc.digest(), bind_df, frame_df, cand_df.after(), &meta_lapsed, &meta_df, &rep_df, &wit_df, [56; 32]).unwrap().verify().unwrap();

        // Refusal 5 (LeaseOver) on lapsed key: enqueue at slot 9 with lease_expiry = 10, tick to slot 10, drain!
        let reg_lo = Registration { fee_nullifier: [89; 32], lease_expiry: 10, ..reg_take };
        let sig_lo = ml_dsa_sign_deterministic(&sk_g, &reg_lo.statement(&home, &toprf), GLOBAL_REGISTER_CONTEXT).unwrap();
        let pay_lo = NotarylessJudge::encode_global_handle_parts(&pk_g, &sig_lo, &drcer_g);
        let enq_lo = Action::EnqueueForced(Forced { enqueued_slot: 9, of: reg_lo, payload_digest: Forced::digest(&pay_lo) }, pay_lo.clone(), true);
        let (_, d_elo, _, dg_elo) = step_replay(&d_df, &enq_lo);
        let meta_elo = DirectoryMeta::of_directory(&d_elo, 0, ZERO, h(meta_df.v2_chain, dg_elo));
        let (_, d_c10, _, dg_c10) = step_replay(&d_elo, &Action::AdvanceClock(10));
        let meta_c10 = DirectoryMeta::of_directory(&d_c10, 0, ZERO, h(meta_elo.v2_chain, dg_c10));
        let dr_lo = Action::DrainForced(pay_lo);
        let frame_dl = frame_of(&d_c10, &meta_c10);
        let batch_dl = make_batch(frame_dl, 10);
        let bind_dl = Binding::for_batch(&batch_dl, AT.account, [71; 4]).unwrap();
        let (rep_dl, d_dl, rec_dl, dg_dl) = step_replay(&d_c10, &dr_lo);
        assert_eq!(rec_dl.unwrap().reason, Refusal::LeaseOver);
        let wit_dl = EditWitness::from_action(&d_c10, &d_dl, &dr_lo, home, lease, roster, ZERO, ZERO).unwrap();
        let meta_dl = DirectoryMeta::of_directory(&d_dl, 0, ZERO, h(meta_c10.v2_chain, dg_dl));
        let cand_dl = Candidate::directory(pins, bind_dl, frame_dl, [meta_c10.commitment(), meta_dl.commitment()], &rep_dl).unwrap();
        prove_edit_child(pins, dir_auth, cred_desc.digest(), bind_dl, frame_dl, cand_dl.after(), &meta_c10, &meta_dl, &rep_dl, &wit_dl, [57; 32]).unwrap().verify().unwrap();
    }

    #[test]
    fn directory_edit_child_measures_and_proves_max_10_of_10_seats() {
        use crate::solana_squared::oblivious_directory_account::{
            GLOBAL_REGISTER_CONTEXT, LeasePolicy, NotarylessJudge, RECEIPT_CERT_MAGIC,
            RECEIPT_SIGN_CONTEXT, ReceiptRoster, Registration,
        };
        use crate::solana_squared::step::{
            Auth, Crossing, Ledger, Moves, StepLeg, Transaction, account, last_wire::tests::descriptor,
            tx_of,
        };
        use dsig_mldsa::{MlDsaLevel, ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic};

        let cred_desc = descriptor("credential");
        let edit_desc = descriptor("directory_edit_child");
        let edit_shape = descriptor("directory_edit");
        let toprf = [42u8; 50];
        let home = [7u8; 50];
        let lease = LeasePolicy { treasury: [55, 56, 57, 58], price: 1_000, max_term: 50, grace_slots: 3 };
        let seats: Vec<(Vec<u8>, _)> = (0u8..10)
            .map(|i| ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[140 + i; 32]))
            .collect();
        let roster = ReceiptRoster::new(10, seats.iter().map(|(pk, _)| pk.clone()).collect()).unwrap();
        let dir_auth = dir_authority(&toprf, &home, lease, &roster);
        let pins = Pins {
            authority: authority_root(dir_auth, cred_desc.digest()),
            edit: edit_desc.digest(),
            gate: ZERO,
            studio: ZERO,
        };
        let registry = ProvenKey { terms: pins.config(), shapes: vec![edit_shape.digest()], asset: 0 };
        let judge = NotarylessJudge::with_lease_and_roster(home, lease, roster.clone());
        let dir = Directory::genesis(toprf, 16);
        let meta = DirectoryMeta::of_directory(&dir, 0, ZERO, ZERO);
        let payer_key = [191, 192, 193, 194];
        let pay_seed = [201, 202, 203, 204];

        let (pk_g, sk_g) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[15; 32]);
        let key_g = NotarylessJudge::global_handle_key_v2(&toprf, &[0xa5; 32]);
        let reg_g = Registration {
            name_key: key_g,
            mode: Mode::GlobalHandle,
            owner_pin: oblivious_naming::principal_pin(&pk_g),
            ciphertext_digest: [12; 32],
            blob_digest: [13; 32],
            lease_expiry: 25,
            fee_nullifier: [14; 32],
        };
        let stmt_g = reg_g.statement(&home, &toprf);
        let sig_g = ml_dsa_sign_deterministic(&sk_g, &stmt_g, GLOBAL_REGISTER_CONTEXT).unwrap();
        let q: u16 = 0x03FF; // all 10 seats
        let digest = [0x88; 32];
        let msg = ReceiptRoster::receipt_message(&toprf, q, &key_g, &pk_g, &digest);
        let mut cert = RECEIPT_CERT_MAGIC.to_vec();
        cert.extend_from_slice(&q.to_le_bytes());
        cert.extend_from_slice(&digest);
        for (_, sk) in &seats {
            cert.extend_from_slice(&ml_dsa_sign_deterministic(sk, &msg, RECEIPT_SIGN_CONTEXT).unwrap());
        }
        let action = Action::Register(
            reg_g,
            NotarylessJudge::encode_global_handle_parts(&pk_g, &sig_g, &cert),
            true,
        );
        let frame0 = Frame {
            directory: Frame::directory_leaf(&dir, meta.commitment()),
            studio: [8; 4],
            doors: [9; 4],
            config: pins.config(),
        };
        let payer_keys = crate::solana_squared::step::Keys::new([92; 32]);
        let payer_acc = account(&payer_keys.vk(), &ZERO);
        let l = Ledger::genesis(
            vec![
                (payer_key, payer_acc),
                (AT.account, account(&registry.bound_vk(), &frame0.commitment())),
            ],
            &[],
        )
        .unwrap();
        let mut batch = Batch::new(AT.instance, &funded(&l, &[payer_key]));
        let salt = lease_pay_salt(&stmt_g, pay_seed);
        let exits = vec![Crossing::value(lease.treasury, lease.price)];
        let tx = tx_of(&salt, &exits, [payer_key, AT.account].into_iter());
        let bind = Binding { instance: *batch.instance(), tx, account: AT.account, nonce: 0, slot: 0 };
        let replay = Replay::new(&dir, &judge, &action).unwrap();
        let mut dir1 = dir.clone();
        dir1.step(&judge, &action).unwrap();
        let wit = EditWitness::from_action(&dir, &dir1, &action, home, lease, roster, payer_key, pay_seed).unwrap();
        let edit_dg: Root = replay.opening().unwrap().1[16..20].try_into().unwrap();
        let meta1 = DirectoryMeta::of_directory(&dir1, 0, ZERO, h(meta.v2_chain, edit_dg));
        let mut cand = Candidate::directory(pins, bind, frame0, [meta.commitment(), meta1.commitment()], &replay).unwrap();
        let exec = execute_edit_child(pins, dir_auth, cred_desc.digest(), bind, frame0, cand.after(), &meta, &meta1, &replay, &wit).unwrap();
        let counts = SemTileCounts::of(&exec);
        let room = edit_child_room();
        println!("DirectoryEditChild t=N=10 counts={counts:?} room={room:?}");
        assert!(counts.fits(&room), "t=N=10 counts {counts:?} exceed room {room:?}");
        let child = prove_edit_child(pins, dir_auth, cred_desc.digest(), bind, frame0, cand.after(), &meta, &meta1, &replay, &wit, [77; 32]).unwrap();
        child.verify().unwrap();
        cand.check_edit_child(&edit_desc, &child).unwrap();
        let outer = cand.prove(Some((&edit_desc, &child)), [78; 32]).unwrap();
        let payer_moves = Moves::lamports(-(lease.price as i64));
        let payer_sig = payer_keys
            .sign(0, &batch.leg_digest(&tx, &payer_key, &ZERO, &payer_moves).unwrap())
            .unwrap();
        batch.transaction(&Transaction {
            salt,
            exits,
            legs: vec![
                StepLeg {
                    key: payer_key,
                    commitment: ZERO,
                    moves: payer_moves,
                    auth: Auth::Signed(payer_sig),
                },
                StepLeg {
                    key: AT.account,
                    commitment: cand.after().commitment(),
                    moves: Moves::default(),
                    auth: Auth::Claimed,
                },
            ],
            ..Transaction::default()
        }).unwrap();
        let claim = batch.claims().last().unwrap();
        let leg = crate::solana_squared::step::closing::ProvenLeg { key: registry, shape: edit_shape, proof: outer };
        let call = super::super::ProgramCall::from_node_bytes(&leg.node_bytes().unwrap()).unwrap();
        call.check_node(batch.instance(), claim).unwrap();
        use super::super::{Keys, ORDERS, RIGHTS, SHAPE, Shown, closing_book};
        use crate::solana_squared::step::fold::ROOMS;
        let keys = Keys::new(descriptor("fold"), descriptor(SHAPE), descriptor(ORDERS), descriptor(RIGHTS), ROOMS.map(descriptor));
        let tape = batch.proving_tape().prove_child("small", [5; 32]).unwrap();
        let closed = closing_book().run(batch.instance(), &keys, &tape, &[Shown::Transmitted(claim, &call)]).unwrap();
        assert_eq!(closed.statement.outs[1..5], ZERO);
        assert!(
            SemTileCounts::of(&closed).fits(&super::super::room()),
            "ClosingBook with directory_edit must fit closing::room(): counts={:?}",
            SemTileCounts::of(&closed)
        );
    }

    #[test]
    fn studio_move_bound_settles_under_6_shape_closing_book() {
        use crate::solana_squared::collection::{Book, CollectionKey, CollectionMove, STUDIO, Secret, word_guest::WordGuest};
        use crate::solana_squared::step::{Ledger, account, last_wire::tests::descriptor};
        use dreggference_wire::pool5::pool5_pk_prf;
        use dsig_realcrypto::mlkem_diversified::Wallet;

        let verifier_dir = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm")).join("artifacts/sem_vm/verifier");
        let cred_desc = descriptor("credential");
        let edit_desc = descriptor("directory_edit_child");
        let gate_desc = descriptor("credential_gate_child");
        let move_desc = descriptor("move");
        let keys = StudioKeys([ZERO, ZERO, ZERO, move_desc.digest()]);
        let pins = Pins {
            authority: authority_root(
                dir_authority(
                    &[42; 50],
                    &[7; 50],
                    crate::solana_squared::oblivious_directory_account::LeasePolicy::DISABLED,
                    &crate::solana_squared::oblivious_directory_account::ReceiptRoster::EMPTY,
                ),
                cred_desc.digest(),
            ),
            edit: edit_desc.digest(),
            gate: gate_desc.digest(),
            studio: keys.pin(),
        };
        let (registry, shapes) = directory_bound_key(&verifier_dir, pins).unwrap();
        assert_eq!(registry.shapes.len(), 6);

        let account_50 = oblivious_naming::kept::studio(&super::super::super::wide(&AT.instance)[..32].try_into().unwrap());
        let profile = dsig_binfield::BinZkProfile::Everyday80;
        let sk = [29; 32];
        let pk = pool5_pk_prf(&sk);
        let wallet = Wallet::from_seed(&[42; 32], &pk);
        let to = wallet.address(&wallet.index(&[43; 8]));
        let mut studio = Book::new(CollectionKey::new(STUDIO));
        let secret = Secret { seed: [3, 4, 5, 6], settings: 91 };
        let mint = studio.mint(&account_50, 0, &secret, false, &to, profile, &[7; 32], [8; 32]).unwrap();
        studio.take(&account_50, &[0; 50], &mint, profile).unwrap();

        // Hand over the minted piece (slot 4 = `studio_move_bound`) under the 6-shape bound key
        let frame1 = Frame {
            directory: [8; 4],
            studio: short(&studio.state().commitment()),
            doors: [9; 4],
            config: pins.config(),
        };
        let l1 = Ledger::genesis(vec![(AT.account, account(&registry.bound_vk(), &frame1.commitment()))], &[]).unwrap();
        let mut batch1 = Batch::new(AT.instance, &l1);
        batch1.tick();
        let salt1 = [82; 4];
        let bind1 = Binding::for_batch(&batch1, AT.account, salt1).unwrap();
        let held = studio.envelopes[0].open(&wallet, &pk, &studio.records[0]).unwrap();
        let moved = studio.transfer(&account_50, &[0; 50], 0, &held, &sk, &to, profile, &[9; 32], [10; 32]).unwrap();
        let cand_move = Candidate::studio(pins, keys, bind1, frame1, &moved, profile).unwrap();
        let move_guest = WordGuest::delivery().unwrap();
        let CollectionMove::Transfer(t_leg) = &moved.action else { unreachable!() };
        let mut move_streams = handover_streams(&move_guest, &move_guest.handover(&moved.key, &account_50, &t_leg.piece, &held, &sk, &to, &[9; 32], [37; 32]).unwrap()).unwrap();
        // Negative control: 1-bit stream flip must fail.
        move_streams[0][0] ^= 1;
        assert!(cand_move.prove_studio(&move_desc, &move_streams, [42; 32]).is_err());
        move_streams[0][0] ^= 1;
        let move_proof = cand_move.prove_studio(&move_desc, &move_streams, [42; 32]).unwrap();
        let move_leg = cand_move.append_bound(&mut batch1, salt1, &registry, &shapes[4], move_proof).unwrap();
        checked_wire_n(&batch1, &move_leg, 4, 6);
    }

    #[test]
    fn directory_edit_child_covers_seal_then_mode0_multi_enqueue_drain_and_f1_tamper() {
        use crate::solana_squared::oblivious_directory_account::{
            Forced, LeasePolicy, NotarylessJudge, ReceiptRoster, Registration,
            SSEC_REGISTER_CONTEXT,
        };
        use crate::solana_squared::step::{Ledger, account, last_wire::tests::descriptor};
        use dsig_mldsa::{MlDsaLevel, ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic};

        let cred_desc = descriptor("credential");
        let edit_desc = descriptor("directory_edit_child");
        let seal_shape = descriptor("directory_seal");
        let edit_shape = descriptor("directory_edit");
        let toprf = [43u8; 50];
        let home = [8u8; 50];
        let lease = LeasePolicy { treasury: [61, 62, 63, 64], price: 1_000, max_term: 50, grace_slots: 3 };
        let seats: Vec<(Vec<u8>, _)> = (0u8..2)
            .map(|i| ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[170 + i; 32]))
            .collect();
        let roster = ReceiptRoster::new(2, seats.iter().map(|(pk, _)| pk.clone()).collect()).unwrap();
        let dir_auth = dir_authority(&toprf, &home, lease, &roster);
        let pins = Pins {
            authority: authority_root(dir_auth, cred_desc.digest()),
            edit: edit_desc.digest(),
            gate: ZERO,
            studio: ZERO,
        };
        let registry = ProvenKey {
            terms: pins.config(),
            shapes: vec![seal_shape.digest(), edit_shape.digest()],
            asset: 0,
        };
        let judge = NotarylessJudge::with_lease_and_roster(home, lease, roster.clone());
        let frame_of = |d: &Directory, m: &DirectoryMeta| Frame {
            directory: Frame::directory_leaf(d, m.commitment()),
            studio: [8; 4],
            doors: [9; 4],
            config: pins.config(),
        };
        let make_batch = |f: Frame, slot: u64| {
            let l = Ledger::genesis(vec![(AT.account, account(&registry.bound_vk(), &f.commitment()))], &[]).unwrap();
            at_slot(&l, slot)
        };
        let mk_ssec = |seed: u8, fee: u8, lease_expiry: u64| {
            let (pk, sk) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[seed; 32]);
            let reg = Registration {
                name_key: NotarylessJudge::scoped_secret_key(&pk),
                mode: Mode::ScopedSecret,
                owner_pin: oblivious_naming::principal_pin(&pk),
                ciphertext_digest: [seed; 32],
                blob_digest: [seed.wrapping_add(1); 32],
                lease_expiry,
                fee_nullifier: [fee; 32],
            };
            let sig = ml_dsa_sign_deterministic(&sk, &reg.statement(&home, &toprf), SSEC_REGISTER_CONTEXT).unwrap();
            let cert = NotarylessJudge::encode_scoped_secret(&pk, &sig);
            (reg, cert)
        };

        // B1 control: directory at slot 0, SealBatch advances clock to slot 5 while leaving meta0.meta_slot = 0.
        let dir0 = Directory::genesis(toprf, 16);
        let meta0 = DirectoryMeta::of_directory(&dir0, 0, ZERO, ZERO);
        assert_eq!(meta0.meta_slot, 0);
        let frame0 = frame_of(&dir0, &meta0);
        let batch_seal = make_batch(frame0, 5);
        let bind_seal = Binding::for_batch(&batch_seal, AT.account, [101; 4]).unwrap();
        let replay_seal = Replay::new(&dir0, &Clock, &Action::SealBatch(5)).unwrap();
        let mut dir_s5 = dir0.clone();
        dir_s5.step(&Clock, &Action::SealBatch(5)).unwrap();
        assert_eq!(dir_s5.slot(), 5);
        let cand_seal = Candidate::directory(pins, bind_seal, frame0, [meta0.commitment(); 2], &replay_seal).unwrap();
        cand_seal.prove(None, [102; 32]).unwrap().verify().unwrap();

        // Direct Mode 0 (ScopedSecret) registration at slot 5 when meta0.meta_slot == 0 != dir_s5.slot() == 5!
        let (reg0, cert0) = mk_ssec(20, 30, 0);
        let act0 = Action::Register(reg0, cert0, false);
        let frame_s5 = frame_of(&dir_s5, &meta0);
        assert_eq!(frame_s5, cand_seal.after());
        let batch0 = make_batch(frame_s5, 5);
        let bind0 = Binding::for_batch(&batch0, AT.account, [103; 4]).unwrap();
        let rep0 = Replay::new(&dir_s5, &judge, &act0).unwrap();
        let mut dir1 = dir_s5.clone();
        dir1.step(&judge, &act0).unwrap();
        let wit0 = EditWitness::from_action(&dir_s5, &dir1, &act0, home, lease, roster.clone(), ZERO, ZERO).unwrap();
        let meta1 = DirectoryMeta::of_directory(&dir1, 0, ZERO, h(meta0.v2_chain, rep0.opening().unwrap().1[16..20].try_into().unwrap()));
        assert_eq!(meta1.meta_slot, 5);
        let mut cand0 = Candidate::directory(pins, bind0, frame_s5, [meta0.commitment(), meta1.commitment()], &rep0).unwrap();
        let child0 = prove_edit_child(pins, dir_auth, cred_desc.digest(), bind0, frame_s5, cand0.after(), &meta0, &meta1, &rep0, &wit0, [104; 32]).unwrap();
        child0.verify().unwrap();
        cand0.check_edit_child(&edit_desc, &child0).unwrap();
        cand0.prove(Some((&edit_desc, &child0)), [105; 32]).unwrap().verify().unwrap();

        // T1: Enqueue TWO Mode 0 registrations (empty queue -> non-empty queue) + F1 child-level arena tamper control.
        let (reg1, cert1) = mk_ssec(21, 31, 0);
        let (reg2, cert2) = mk_ssec(22, 32, 0);
        let f1 = Forced { enqueued_slot: 5, of: reg1, payload_digest: Forced::digest(&cert1) };
        let f2 = Forced { enqueued_slot: 5, of: reg2, payload_digest: Forced::digest(&cert2) };

        let act_e1 = Action::EnqueueForced(f1, cert1.clone(), false);
        let frame1 = frame_of(&dir1, &meta1);
        let batch_e1 = make_batch(frame1, 5);
        let bind_e1 = Binding::for_batch(&batch_e1, AT.account, [106; 4]).unwrap();
        let rep_e1 = Replay::new(&dir1, &judge, &act_e1).unwrap();
        let mut dir2 = dir1.clone();
        dir2.step(&judge, &act_e1).unwrap();
        assert_eq!(dir2.queue_indices(), (0, 1));
        let mut wit_e1 = EditWitness::from_action(&dir1, &dir2, &act_e1, home, lease, roster.clone(), ZERO, ZERO).unwrap();
        let meta2 = DirectoryMeta::of_directory(&dir2, 0, ZERO, h(meta1.v2_chain, rep_e1.opening().unwrap().1[16..20].try_into().unwrap()));
        let cand_e1 = Candidate::directory(pins, bind_e1, frame1, [meta1.commitment(), meta2.commitment()], &rep_e1).unwrap();
        // F1 child-level negative control: flipping a word of wit_e1.mldsa_arena must fail inside execute_edit_child.
        wit_e1.mldsa_arena[0] ^= 1;
        assert!(execute_edit_child(pins, dir_auth, cred_desc.digest(), bind_e1, frame1, cand_e1.after(), &meta1, &meta2, &rep_e1, &wit_e1).is_err());
        wit_e1.mldsa_arena[0] ^= 1;
        prove_edit_child(pins, dir_auth, cred_desc.digest(), bind_e1, frame1, cand_e1.after(), &meta1, &meta2, &rep_e1, &wit_e1, [107; 32]).unwrap().verify().unwrap();

        // Enqueue 2nd Mode 0 registration onto a NON-EMPTY queue.
        let act_e2 = Action::EnqueueForced(f2, cert2.clone(), false);
        let frame2 = frame_of(&dir2, &meta2);
        let batch_e2 = make_batch(frame2, 5);
        let bind_e2 = Binding::for_batch(&batch_e2, AT.account, [108; 4]).unwrap();
        let rep_e2 = Replay::new(&dir2, &judge, &act_e2).unwrap();
        let mut dir3 = dir2.clone();
        dir3.step(&judge, &act_e2).unwrap();
        assert_eq!(dir3.queue_indices(), (0, 2));
        let wit_e2 = EditWitness::from_action(&dir2, &dir3, &act_e2, home, lease, roster.clone(), ZERO, ZERO).unwrap();
        let meta3 = DirectoryMeta::of_directory(&dir3, 0, ZERO, h(meta2.v2_chain, rep_e2.opening().unwrap().1[16..20].try_into().unwrap()));
        let cand_e2 = Candidate::directory(pins, bind_e2, frame2, [meta2.commitment(), meta3.commitment()], &rep_e2).unwrap();
        prove_edit_child(pins, dir_auth, cred_desc.digest(), bind_e2, frame2, cand_e2.after(), &meta2, &meta3, &rep_e2, &wit_e2, [109; 32]).unwrap().verify().unwrap();

        // Drain 1st queued entry: leaves f2 queued (exercises q_next_path) AND inserts a fresh key!
        let act_d1 = Action::DrainForced(cert1);
        let frame3 = frame_of(&dir3, &meta3);
        let batch_d1 = make_batch(frame3, 5);
        let bind_d1 = Binding::for_batch(&batch_d1, AT.account, [110; 4]).unwrap();
        let rep_d1 = Replay::new(&dir3, &judge, &act_d1).unwrap();
        let mut dir4 = dir3.clone();
        let rec_d1 = dir4.step(&judge, &act_d1).unwrap();
        assert!(rec_d1.is_none());
        assert_eq!(dir4.queue_indices(), (1, 2));
        assert_eq!(dir4.len(), 2);
        let wit_d1 = EditWitness::from_action(&dir3, &dir4, &act_d1, home, lease, roster.clone(), ZERO, ZERO).unwrap();
        let meta4 = DirectoryMeta::of_directory(&dir4, 0, ZERO, h(meta3.v2_chain, rep_d1.opening().unwrap().1[16..20].try_into().unwrap()));
        let cand_d1 = Candidate::directory(pins, bind_d1, frame3, [meta3.commitment(), meta4.commitment()], &rep_d1).unwrap();
        prove_edit_child(pins, dir_auth, cred_desc.digest(), bind_d1, frame3, cand_d1.after(), &meta3, &meta4, &rep_d1, &wit_d1, [111; 32]).unwrap().verify().unwrap();

        // Drain 2nd queued entry: empties the queue AND inserts the second fresh key!
        let act_d2 = Action::DrainForced(cert2);
        let frame4 = frame_of(&dir4, &meta4);
        let batch_d2 = make_batch(frame4, 5);
        let bind_d2 = Binding::for_batch(&batch_d2, AT.account, [112; 4]).unwrap();
        let rep_d2 = Replay::new(&dir4, &judge, &act_d2).unwrap();
        let mut dir5 = dir4.clone();
        let rec_d2 = dir5.step(&judge, &act_d2).unwrap();
        assert!(rec_d2.is_none());
        assert_eq!(dir5.queue_indices(), (0, 0));
        assert_eq!(dir5.len(), 3);
        let wit_d2 = EditWitness::from_action(&dir4, &dir5, &act_d2, home, lease, roster, ZERO, ZERO).unwrap();
        let meta5 = DirectoryMeta::of_directory(&dir5, 0, ZERO, h(meta4.v2_chain, rep_d2.opening().unwrap().1[16..20].try_into().unwrap()));
        let cand_d2 = Candidate::directory(pins, bind_d2, frame4, [meta4.commitment(), meta5.commitment()], &rep_d2).unwrap();
        prove_edit_child(pins, dir_auth, cred_desc.digest(), bind_d2, frame4, cand_d2.after(), &meta4, &meta5, &rep_d2, &wit_d2, [113; 32]).unwrap().verify().unwrap();
    }

    #[test]
    fn directory_work_wire_roundtrip_and_tamper_controls() {
        let dir = Directory::genesis([7; 50], 10);
        let replay = Replay::new(&dir, &Clock, &Action::SealBatch(AT.slot)).unwrap();
        let before = Frame { directory: Frame::directory_leaf(&dir, META), studio: [11; 4], doors: [12; 4], config: PINS.config() };
        let cand = Candidate::directory(PINS, AT, before, [META, META], &replay).unwrap();
        let shapes: [Root; 6] = [[1; 4], [2; 4], [3; 4], [4; 4], [5; 4], [6; 4]];
        let work = cand.seal_work(shapes).unwrap();
        let key = ProvenKey { terms: PINS.config(), shapes: shapes.to_vec(), asset: 0 };
        let claim = Claim::Leg {
            tx: AT.tx,
            key: AT.account,
            vk: key.bound_vk(),
            before: before.commitment(),
            commitment: cand.after().commitment(),
            moves: Moves::lamports(0),
            nonce: AT.nonce,
            slot: AT.slot,
        };
        let raw = work.to_bytes();
        let restored = DirectoryWork::from_bytes(&raw).expect("seal work decodes");
        restored.check_with(&AT.instance, &claim, None, None).unwrap();

        // Constructor-produced work with unregistered shapes must NEVER pass production `check()`.
        assert!(
            work.check(&AT.instance, &claim).is_err(),
            "constructor-produced work with unregistered shapes must fail installed-registry check"
        );

        // Refuses wrong claim, 1-byte and whole-word truncation, trailing words, unknown kind tag, OOM length, and tampered arena.
        let mut wrong_claim = claim.clone();
        if let Claim::Leg { slot, .. } = &mut wrong_claim { *slot += 1; }
        assert!(restored.check_with(&AT.instance, &wrong_claim, None, None).is_err());
        assert!(DirectoryWork::from_bytes(&raw[..raw.len() - 1]).is_none());
        assert!(DirectoryWork::from_bytes(&raw[..raw.len() - 8]).is_none());
        let mut trailing = raw.clone();
        trailing.extend_from_slice(&0u64.to_le_bytes());
        assert!(DirectoryWork::from_bytes(&trailing).is_none());
        let mut bad_kind = raw.clone();
        bad_kind[0..8].copy_from_slice(&99u64.to_le_bytes());
        assert!(DirectoryWork::from_bytes(&bad_kind).is_none());
        let mut oom = raw.clone();
        let arena_len_off = (3 + 12 * 4) * 8;
        oom[arena_len_off..arena_len_off + 8].copy_from_slice(&(u64::MAX / 2).to_le_bytes());
        assert!(DirectoryWork::from_bytes(&oom).is_none());
        let mut tampered = raw.clone();
        let mid = arena_len_off + 8 + 64;
        tampered[mid] ^= 1;
        let bad_work = DirectoryWork::from_bytes(&tampered).expect("tampered seal still parses");
        assert!(bad_work.check_with(&AT.instance, &claim, None, None).is_err());

        // Edit work canonical child-arena length, header binding, and tamper rejection.
        let edit_dir = Directory::genesis([7; 50], 10);
        let edit_act = Action::AdvanceClock(AT.slot);
        let edit_rep = Replay::new(&edit_dir, &Clock, &edit_act).unwrap();
        let mut edit_after = edit_dir.clone();
        edit_after.step(&Clock, &edit_act).unwrap();
        let meta0 = DirectoryMeta::of_directory(&edit_dir, 0, ZERO, ZERO);
        let meta1 = DirectoryMeta::of_directory(
            &edit_after,
            0,
            ZERO,
            h(meta0.v2_chain, edit_rep.opening().unwrap().1[16..20].try_into().unwrap()),
        );
        let dir_auth = dir_authority_with_roster_digest(
            &[7; 50],
            &Clock.home(),
            crate::solana_squared::oblivious_directory_account::LeasePolicy::DISABLED,
            crate::solana_squared::oblivious_directory_account::ReceiptRoster::EMPTY.commitment(),
        );
        let cred_shape = [88; 4];
        let edit_desc = crate::solana_squared::step::last_wire::tests::descriptor("directory_edit_child");
        let edit_pins = Pins {
            authority: authority_root(dir_auth, cred_shape),
            edit: edit_desc.digest(),
            gate: [5; 4],
            studio: [6; 4],
        };
        let edit_before = Frame {
            directory: Frame::directory_leaf(&edit_dir, meta0.commitment()),
            studio: [11; 4],
            doors: [12; 4],
            config: edit_pins.config(),
        };
        let edit_cand = Candidate::directory(
            edit_pins,
            AT,
            edit_before,
            [meta0.commitment(), meta1.commitment()],
            &edit_rep,
        ).unwrap();
        let edit_wit = EditWitness::from_action(
            &edit_dir,
            &edit_after,
            &edit_act,
            Clock.home(),
            crate::solana_squared::oblivious_directory_account::LeasePolicy::DISABLED,
            crate::solana_squared::oblivious_directory_account::ReceiptRoster::EMPTY,
            ZERO,
            ZERO,
        ).unwrap();
        let (cpre, cpost, carena) = build_edit_child_arena(
            edit_pins,
            dir_auth,
            cred_shape,
            AT,
            edit_before,
            edit_cand.after(),
            &meta0,
            &meta1,
            &edit_rep,
            &edit_wit,
        ).unwrap();
        let edit_work = edit_cand.edit_work(shapes, &edit_desc, cpre, cpost, carena.clone()).unwrap();
        let edit_key = ProvenKey { terms: edit_pins.config(), shapes: shapes.to_vec(), asset: 0 };
        let edit_claim = Claim::Leg {
            tx: AT.tx,
            key: AT.account,
            vk: edit_key.bound_vk(),
            before: edit_before.commitment(),
            commitment: edit_cand.after().commitment(),
            moves: Moves::lamports(0),
            nonce: AT.nonce,
            slot: AT.slot,
        };
        let edit_raw = edit_work.to_bytes();
        assert!(edit_raw.len() < (4 << 20), "edit work bytes {}", edit_raw.len());
        let edit_restored = DirectoryWork::from_bytes(&edit_raw).expect("edit work decodes");
        edit_restored.check_with(&AT.instance, &edit_claim, Some(&edit_desc), None).unwrap();
        assert!(DirectoryWork::from_bytes(&edit_raw[..edit_raw.len() - 8]).is_none());
        // Extra trailing words inside child_arena must be refused by canonical length check.
        let mut extra_child = carena.clone();
        extra_child.push(0);
        assert!(edit_cand.edit_work(shapes, &edit_desc, cpre, cpost, extra_child).is_err());
        // Tampered child padding word must be refused.
        let mut bad_pad = carena;
        bad_pad[381] = 1;
        assert!(edit_cand.edit_work(shapes, &edit_desc, cpre, cpost, bad_pad).is_err());
        // Wrong child_post must be refused.
        assert!(edit_cand.edit_work(shapes, &edit_desc, cpre, [cpost[0] ^ 1, cpost[1], cpost[2], cpost[3]], edit_work.edit_child.as_ref().unwrap().2.clone()).is_err());

        // Studio wire codec boundary controls across all four tags (2..=5: StudioMove, StudioMint(0..3)):
        // roundtrip, truncation, OOM corruption on each of the four stream lengths, and trailing words.
        for studio_kind in [
            DirectoryWorkKind::StudioMove,
            DirectoryWorkKind::StudioMint(0),
            DirectoryWorkKind::StudioMint(1),
            DirectoryWorkKind::StudioMint(2),
        ] {
            let swork = DirectoryWork {
                kind: studio_kind,
                shapes,
                terms: PINS.config(),
                before: [1; 4],
                after: [2; 4],
                place: AT.place(),
                arena: vec![10, 20, 30, 40],
                streams: Some([vec![1, 2], vec![3, 4, 5], vec![6], vec![7, 8, 9, 10]]),
                edit_child: None,
                ran: Arc::default(),
            };
            let sraw = swork.to_bytes();
            let sback = DirectoryWork::from_bytes(&sraw).expect("studio work decodes");
            assert_eq!(sback.kind(), studio_kind);
            assert_eq!(sback.to_bytes(), sraw);
            // Unaligned and truncated frames rejected.
            assert!(DirectoryWork::from_bytes(&sraw[..sraw.len() - 1]).is_none());
            assert!(DirectoryWork::from_bytes(&sraw[..sraw.len() - 8]).is_none());
            // Trailing word after the fourth stream rejected.
            let mut strail = sraw.clone();
            strail.extend_from_slice(&0u64.to_le_bytes());
            assert!(DirectoryWork::from_bytes(&strail).is_none());
            // Corrupting each of the four stream lengths to an OOM count must be rejected.
            let mut off = (3 + 12 * 4 + 1 + swork.arena.len()) * 8;
            for s in swork.streams.as_ref().unwrap() {
                let mut bad = sraw.clone();
                bad[off..off + 8].copy_from_slice(&(u64::MAX / 2).to_le_bytes());
                assert!(DirectoryWork::from_bytes(&bad).is_none());
                // Also test truncating inside each stream.
                assert!(DirectoryWork::from_bytes(&sraw[..off + 8]).is_none());
                off += (1 + s.len()) * 8;
            }
            assert_eq!(off, sraw.len());
        }
    }
}
