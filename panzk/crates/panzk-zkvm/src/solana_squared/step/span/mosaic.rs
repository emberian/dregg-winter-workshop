// SPDX-License-Identifier: AGPL-3.0-or-later
//! Surface state transitions under a registered closing descriptor.
//!
//! The receiver derives the book from the SLBC (panzk-verifier-emit
//! --mosaic-leg) and the descriptor from that book, then pins the composite
//! account key. Neither file is chosen by a caller at invocation time.
//! The SLBC public layout is arguments, old state, new state. The call
//! proves existence of arguments and moves no custody assets. Like other
//! transparent children, the call is visible to the maker of the span.

use crate::sem_vm::{SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::solana_squared::step::{
    FUEL, Root, StepError, chain_from,
    closing::{ProvenKey, ProvenLeg},
    last_wire::{LastOpening, LastWireProof},
};
use crate::verifier_machine::Descriptor;
use dsig_slab::{LoadedSlabCircuit, mosaic_vk::MosaicVkArtifact};

/// Same length prefix and final padding as SolanaSquared.MosaicLeg.commit.
pub fn commitment(state: &[u64]) -> Root {
    let mut head = [state.len() as u64, 0, 0, 0];
    for chunk in state.chunks(4) {
        let mut block = [0; 4];
        block[..chunk.len()].copy_from_slice(chunk);
        head = chain_from(head, &[block]);
    }
    head
}

/// A locally compiled state book, not a network-supplied verifier.
pub struct Program {
    circuit: LoadedSlabCircuit,
    terms: Root,
    states: usize,
    book: &'static SemVmProgram,
}

impl Program {
    /// Match the canonical MOSVK bytes, including both the layout and the
    /// structure root. All 32 key bytes become terms, with no tag truncation.
    pub fn new(slbc: &[u8], mosvk: &[u8], states: usize, book: &'static SemVmProgram) -> Result<Self, StepError> {
        let circuit = LoadedSlabCircuit::from_slbc_bytes(slbc).map_err(|_| StepError::Shape("invalid SLBC"))?;
        if states == 0 || states > circuit.pub_io_words().len() / 2
            || book.state_abi() != Some(StateAbi { nargs: 4, nouts: 3 })
        {
            return Err(StepError::Shape("Mosaic state layout"));
        }
        let artifact = MosaicVkArtifact::from_circuit(&circuit);
        if artifact.to_mosvk_bytes() != mosvk {
            return Err(StepError::Shape("SLBC does not match SSQMOSVK1"));
        }
        let terms = std::array::from_fn(|j| u64::from_le_bytes(artifact.vk[8 * j..8 * j + 8].try_into().unwrap()));
        Ok(Self { circuit, terms, states, book })
    }

    /// The receiver takes this step with the descriptor it derived from the
    /// locally emitted book. Retain the resulting account key independently
    /// of the prover. A MOSVK by itself does not authenticate the compiler.
    pub fn register(self, descriptor: Descriptor) -> Registration {
        let key = ProvenKey { shapes: vec![descriptor.digest()], terms: self.terms, asset: 0 };
        Registration { program: self, descriptor, key }
    }

    /// Generate the transparent child. The order computes the witness.
    /// The emitted book rechecks the rows, key and both state commitments.
    pub fn prove(&self, slrn: &[u8], public: &[u64], seed: [u8; 32]) -> Result<LastWireProof, StepError> {
        if public.len() != self.circuit.pub_io_words().len() {
            return Err(StepError::Shape("wrong public input count"));
        }
        let mid = public.len() - self.states;
        let mut witness = self.circuit.run(slrn, &public[..mid]).map_err(|_| StepError::Shape("Mosaic run order"))?;
        self.circuit.check_witness(public, &witness).map_err(|_| StepError::Refused)?;
        let before = commitment(&public[mid - self.states..mid]);
        let after = commitment(&public[mid..]);
        witness.resize(witness.len().next_multiple_of(4), 0);
        let exec = self.book.execute_with_args(0, 0, 0, &self.terms, FUEL, before, witness)?;
        if exec.statement.outcome != SemOutcome::Ok || exec.statement.settled_root != after || exec.statement.outs != [0; 3] {
            return Err(StepError::Refused);
        }
        let mut counts = SemTileCounts::of(&exec);
        // LastOpening::ROOM folds 6 + 6 + 6 = 18 bit-variables minimum; pad small
        // circuits deterministically in the arena so every registered book opens.
        counts.arena_words = counts.arena_words.max(4_096);
        Ok(LastWireProof::of(self.book, exec, LastOpening::ROOM, &counts, seed)?)
    }
}

/// The descriptor is fixed once, separately from invocation advice.
pub struct Registration {
    program: Program,
    descriptor: Descriptor,
    key: ProvenKey,
}

impl Registration {
    pub fn key(&self) -> &ProvenKey {
        &self.key
    }

    /// Refuse an unrelated account before proving. The closing book checks
    /// the descriptor, public statement and proof again inside the VM.
    pub fn leg(&self, account_vk: Root, slrn: &[u8], public: &[u64], seed: [u8; 32]) -> Result<ProvenLeg, StepError> {
        if self.key.vk() != account_vk {
            return Err(StepError::Shape("another registered program"));
        }
        let proof = self.program.prove(slrn, public, seed)?;
        Ok(ProvenLeg { key: self.key.clone(), shape: self.descriptor.clone(), proof })
    }
}
