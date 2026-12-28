// SPDX-License-Identifier: AGPL-3.0-or-later
//! One unmarked lane-18 account for an ordered set of bound programs.
//! The receiver supplies the approved names of the recorded verifiers
//! independently of the proof. Only the outer name, the commitment of the
//! entire list and the asset enter the account key. Descriptor provenance
//! must be checked at installation, as in the Lean bound-set-check test.

use std::sync::OnceLock;

use sha2::{Digest, Sha256};

use super::Result;
use super::proof::{WRAP_ABI, execute_wrapper, prove_wrapper};
use crate::sem_vm::{SemExecution, SemTileCounts, SemVmProgram};
use crate::solana_squared::{
    shielded_amm::{ShieldedKey, flow_clear::OrderKey},
    step::{
        Root, StepError,
        claims::Claim,
        closing::{FixedDemand, ProgramCall, ProvenKey, ProvenLeg},
        h,
        last_wire::{LastOpening, LastWireProof},
        short,
    },
};
use crate::verifier_machine::Descriptor;

const TAG: u64 = 0x5353_5142_5345_5431; // SSQBSET1
const CAPACITY: usize = 8;
const BLOCKS: usize = 3 * CAPACITY;
const PREFIX: usize = 4 + 4 * BLOCKS;
const BOOK_SHA256: [u8; 32] = [
    0x4e, 0x1c, 0x16, 0x0e, 0xa4, 0x3f, 0x3e, 0x8c, 0xb8, 0x47, 0x6a, 0x93, 0xa6, 0x82, 0xd4, 0x33, 0x3b, 0xb0, 0x2a, 0xed, 0x1e,
    0x50, 0xb2, 0xbc, 0x8b, 0x72, 0x0e, 0xe0, 0x16, 0xaf, 0x7a, 0x8b,
];

fn book(bytes: &[u8]) -> Result<&'static SemVmProgram> {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    if <[u8; 32]>::from(Sha256::digest(bytes)) != BOOK_SHA256 {
        return Err(StepError::Shape("different bound set book"));
    }
    if let Some(b) = BOOK.get() {
        return Ok(b);
    }
    let b = SemVmProgram::from_lean_state_book_bytes(bytes)?;
    if b.name() != "ssq_bound_set_v1" || b.state_abi() != Some(WRAP_ABI) {
        return Err(StepError::Shape("expected a bound set 4/17 book"));
    }
    Ok(BOOK.get_or_init(|| b))
}

/// One local verifier with the exact entry and four input words that it may authorize.
#[derive(Clone, Copy)]
pub struct BoundProgram<'a> {
    pub descriptor: &'a Descriptor,
    /// Expected digest from the receiver's registration.
    pub name: Root,
    pub entry: u64,
    pub args: Root,
}

/// The same canonical blocks feed both the heap and the account commitment.
/// In particular an unused slot cannot turn into a live slot of zero words.
#[derive(Clone)]
struct Table {
    count: u64,
    blocks: [Root; BLOCKS],
}

impl Table {
    fn new(rows: impl ExactSizeIterator<Item = (Root, u64, Root)>) -> Result<Self> {
        if !(1..=CAPACITY).contains(&rows.len()) {
            return Err(StepError::Shape("bound set length"));
        }
        let mut table = Self { count: rows.len() as u64, blocks: [[0; 4]; BLOCKS] };
        for (i, (name, entry, args)) in rows.enumerate() {
            let slot = [name, args, [entry, 0, 0, 0]];
            if table.blocks[..3 * i].chunks_exact(3).any(|row| row == slot) {
                return Err(StepError::Shape("duplicate bound program"));
            }
            table.blocks[3 * i..3 * i + 3].copy_from_slice(&slot);
        }
        Ok(table)
    }

    fn terms(&self) -> Root {
        self.blocks.into_iter().fold([TAG, self.count, 0, 0], h)
    }

    fn arena(&self) -> Vec<u64> {
        let mut arena = Vec::with_capacity(PREFIX);
        arena.extend([PREFIX as u64 / 2, self.count, 0, 0]);
        arena.extend_from_slice(self.blocks.as_flattened());
        arena
    }
}

/// A local proving configuration. The member index only selects a local
/// descriptor. The wrapper checks membership on the verified child record.
pub struct BoundSet<'a> {
    book: &'static SemVmProgram,
    members: Vec<BoundProgram<'a>>,
    table: Table,
    asset: u64,
    room: SemTileCounts,
}

impl<'a> BoundSet<'a> {
    /// Supply the emitted bound_set.semstate and independently recorded
    /// descriptors, in registration order. No proof chooses the room.
    pub fn new(bytes: &[u8], asset: u64, members: &[BoundProgram<'a>]) -> Result<Self> {
        let book = book(bytes)?;
        let table = Table::new(members.iter().map(|p| (p.name, p.entry, p.args)))?;
        let mut room = SemTileCounts { activations: vec![0; 9], arena_words: 0, hash_ops: BLOCKS };
        for p in members {
            if p.descriptor.digest() != p.name {
                return Err(StepError::Shape("different bound member verifier"));
            }
            let d = FixedDemand::of(p.descriptor).ok_or(StepError::Shape("bound member descriptor"))?;
            for (cap, n) in room.activations.iter_mut().zip(d.lanes) {
                *cap = (*cap).max(n);
            }
            room.arena_words = room.arena_words.max(d.arena_words);
        }
        room.activations.push(1);
        // One child, the set prefix, and the root, output spine and return cell.
        room.arena_words = room.arena_words.checked_add(PREFIX + 40).ok_or(StepError::Shape("bound set arena overflow"))?;
        Ok(Self { book, members: members.to_vec(), table, asset, room })
    }

    /// V5 Shield at entry 0 uses the raw digest. Each supplied D12 spend
    /// or collection program at entry 9 uses the six blocks of OrderKey.
    /// The two circuit descriptors inside OrderKey are distinct from the
    /// outer state programs that verify those circuits.
    pub fn pool5(
        bytes: &[u8],
        key: &ShieldedKey,
        (shield, shield_name): (&'a Descriptor, Root),
        orders: &OrderKey,
        programs: &[(&'a Descriptor, Root)],
    ) -> Result<Self> {
        let raw = short(&key.digest());
        if orders.fields()[0] != raw || key.out.is_none() || !(1..CAPACITY).contains(&programs.len()) {
            return Err(StepError::Shape("expected matching Shield and order programs"));
        }
        let args = orders.terms();
        let mut members = vec![BoundProgram { descriptor: shield, name: shield_name, entry: 0, args: raw }];
        members.extend(programs.iter().map(|&(descriptor, name)| BoundProgram { descriptor, name, entry: 9, args }));
        Self::new(bytes, key.asset, &members)
    }

    pub fn terms(&self) -> Root {
        self.table.terms()
    }
    pub fn room(&self) -> &SemTileCounts {
        &self.room
    }

    pub fn execute(&self, at: usize, inner: &LastWireProof) -> Result<SemExecution> {
        let p = self.members.get(at).ok_or(StepError::Shape("bound set index"))?;
        execute_wrapper(self.book, p.descriptor, p.entry, p.args, self.terms(), self.table.arena(), inner)
    }

    /// Produce the common wrapper shape before the account is registered.
    pub fn prove(&self, at: usize, inner: &LastWireProof, opening: LastOpening, seed: [u8; 32]) -> Result<LastWireProof> {
        prove_wrapper(self.book, self.execute(at, inner)?, &self.room, opening, seed)
    }

    /// Bind the exact outer verifier approved for this book, opening and room.
    /// Passing a descriptor which merely fits the room is insufficient.
    pub fn register(self, outer: Descriptor, expected: Root, opening: LastOpening) -> Result<BoundSetRegistration<'a>> {
        if outer.digest() != expected {
            return Err(StepError::Shape("different bound set verifier"));
        }
        FixedDemand::ordinary_single_shape(&outer).map_err(|_| StepError::Shape("bound set exceeds program room"))?;
        let key = ProvenKey { shapes: vec![expected], terms: self.terms(), asset: self.asset };
        Ok(BoundSetRegistration { set: self, key, outer, opening })
    }
}

pub struct BoundSetRegistration<'a> {
    set: BoundSet<'a>,
    key: ProvenKey,
    outer: Descriptor,
    opening: LastOpening,
}

impl BoundSetRegistration<'_> {
    pub fn key(&self) -> &ProvenKey {
        &self.key
    }
    pub fn vk(&self) -> Root {
        self.key.bound_vk()
    }
    pub fn room(&self) -> &SemTileCounts {
        self.set.room()
    }

    /// Inspect the registered tuple and its local descriptor before signing.
    pub fn member(&self, at: usize) -> Option<BoundProgram<'_>> {
        self.set.members.get(at).copied()
    }

    /// Check the actual wire with the node receiver, including the account,
    /// public gains and all fourteen placement words. Require this exact key.
    pub fn check(&self, inst: &Root, claim: &Claim, call: &ProgramCall) -> Result<()> {
        let (key, bound) = call.registration(inst, claim).map_err(|_| StepError::Refused)?;
        if !bound || key != self.key {
            return Err(StepError::Refused);
        }
        Ok(())
    }

    /// Check a recorded wrapper proof before using it as a bound leg.
    pub fn leg(&self, inst: &Root, claim: &Claim, proof: LastWireProof) -> Result<ProvenLeg> {
        let s = &proof.statement;
        if !std::ptr::eq(proof.program, self.set.book)
            || s.entry_region != super::proof::WRAP_ENTRY
            || s.arg0 != 0
            || s.arg1 != 0
            || s.fuel_limit != crate::solana_squared::step::FUEL
            || s.outcome != crate::sem_vm::SemOutcome::Ok
            || s.outs.len() != 17
            || proof.opening != self.opening
            || proof.proof.trace_shape != self.set.book.shape_in_room(self.room())
            || s.args != self.key.terms
        {
            return Err(StepError::Refused);
        }
        let leg = ProvenLeg { key: self.key.clone(), shape: self.outer.clone(), proof };
        let call = ProgramCall::from_node_bytes(&leg.node_bytes()?).map_err(|_| StepError::Refused)?;
        self.check(inst, claim, &call)?;
        Ok(leg)
    }

    pub fn wrap_leg(&self, inst: &Root, claim: &Claim, at: usize, inner: &LastWireProof, seed: [u8; 32]) -> Result<ProvenLeg> {
        if !matches!(claim, Claim::Leg { vk, .. } if *vk == self.vk()) {
            return Err(StepError::Shape("different bound set key"));
        }
        self.leg(inst, claim, self.set.prove(at, inner, self.opening, seed)?)
    }
}

#[cfg(test)]
#[path = "bound_set_tests.rs"]
mod tests;
