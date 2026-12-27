// SPDX-License-Identifier: AGPL-3.0-or-later
//! Surface state transitions under a registered closing descriptor.
//!
//! The receiver derives the book from the SLBC (`panzk-verifier-emit --mosaic-leg`
//! for state-only or `--mosaic-port-leg` for bound custody ports) and the descriptor
//! from that book, then pins the composite account key. Neither file is chosen by a
//! caller at invocation time.
//!
//! Layouts:
//! - State-only (`Program::new`, `StateAbi { nargs: 4, nouts: 3 }`, `ProvenKey::vk()`):
//!   `args ++ pre ++ post`, moves no custody assets.
//! - Bound custody-port (`Program::with_ports`, `StateAbi { nargs: 4, nouts: 17 }`,
//!   `ProvenKey::bound_vk()`, Closing lane 18):
//!   `args ++ tx[4] ++ [nonce, slot] ++ account[4] ++ instance[4] ++ [lamports, amount] ++ pre ++ post`.
//!   Closing checks all 14 context words (`Place::outs`) and both signed gains against the leg.
//!
//! Like other transparent children, the call is visible to the maker of the span.

#[path = "rv_cfg.rs"]
pub mod rv_cfg;
#[cfg(not(target_arch = "wasm32"))]
#[path = "../kv.rs"]
pub mod kv;
#[cfg(not(target_arch = "wasm32"))]
#[path = "../portfolio_kv.rs"]
pub mod portfolio_kv;

use crate::sem_vm::{SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::solana_squared::step::{
    FUEL, LIMIT, Moves, Root, StepError, chain_from,
    closing::{ProvenKey, ProvenLeg},
    last_wire::{LastOpening, LastWireProof},
};
use crate::verifier_machine::Descriptor;
use dsig_slab::{LoadedSlabCircuit, mosaic_vk::MosaicVkArtifact};

/// Number of bound context and gain words immediately before `pre ++ post` in `--mosaic-port-leg`:
/// `tx[4] ++ [nonce, slot] ++ account[4] ++ instance[4] ++ [lamports, amount]`.
pub const BOUND_CONTEXT_WORDS: usize = 16;

/// What a payer commits to in the salt of a program transaction. The
/// ledger transaction digest otherwise names the accounts without their
/// new commitments. The composite key already binds shape, terms and asset.
pub fn program_salt(account: Root, vk: Root, before: Root, after: Root, nonce: u64, moves: Moves) -> Root {
    crate::solana_squared::step::chain(&[
        [u64::from_le_bytes(*b"SSQPORT1"), 0, 0, 0], account, vk, before, after,
        [nonce, moves.lamports as u64, moves.asset, moves.amount as u64],
    ])
}

/// Same length prefix and final padding as `SolanaSquared.MosaicLeg.commit`.
pub fn commitment(state: &[u64]) -> Root {
    let mut head = [state.len() as u64, 0, 0, 0];
    for chunk in state.chunks(4) {
        let mut block = [0; 4];
        block[..chunk.len()].copy_from_slice(chunk);
        head = chain_from(head, &[block]);
    }
    head
}

/// Mirrors `Book.smallM`, including its asymmetric two's-complement endpoints,
/// and requires the second port gain to be zero when `asset == 0` (native-only).
pub(crate) fn check_gains(asset: u64, cash: u64, amount: u64) -> Result<(), StepError> {
    if (asset == 0 && amount != 0) || [cash, amount].iter().any(|x| x.wrapping_add(LIMIT) >= 2 * LIMIT) {
        return Err(StepError::Shape("invalid custody gains"));
    }
    Ok(())
}

/// Expected 17-word output vector for a bound custody-port call given the 16-word
/// trailing context slice `tx[4] ++ [nonce, slot] ++ account[4] ++ instance[4] ++ [cash, amount]`.
pub(crate) fn bound_expected_outs(ctx: &[u64]) -> [u64; 17] {
    debug_assert_eq!(ctx.len(), BOUND_CONTEXT_WORDS);
    [
        0,
        ctx[14], ctx[15],
        ctx[0], ctx[1], ctx[2], ctx[3],
        ctx[4], ctx[5],
        ctx[6], ctx[7], ctx[8], ctx[9],
        ctx[10], ctx[11], ctx[12], ctx[13],
    ]
}

/// A locally compiled state book, not a network-supplied verifier.
pub struct Program {
    circuit: LoadedSlabCircuit,
    terms: Root,
    states: usize,
    ports: Option<u64>,
    book: &'static SemVmProgram,
}

impl Program {
    /// Match the canonical MOSVK bytes, including both the layout and the
    /// structure root. All 32 key bytes become terms, with no tag truncation.
    pub fn new(slbc: &[u8], mosvk: &[u8], states: usize, book: &'static SemVmProgram) -> Result<Self, StepError> {
        Self::load(slbc, mosvk, states, None, book)
    }

    /// Load a bound custody-port Surface program (`--mosaic-port-leg`, `StateAbi { nargs: 4, nouts: 17 }`,
    /// registered under `ProvenKey::bound_vk()`). Even for a native-only account (`asset == 0`) the
    /// layout is selected explicitly and its second gain must be zero.
    pub fn with_ports(slbc: &[u8], mosvk: &[u8], states: usize, asset: u64, book: &'static SemVmProgram) -> Result<Self, StepError> {
        Self::load(slbc, mosvk, states, Some(asset), book)
    }

    fn load(slbc: &[u8], mosvk: &[u8], states: usize, ports: Option<u64>, book: &'static SemVmProgram) -> Result<Self, StepError> {
        // Match SolanaSquaredMosaicLeg.emit: SLBC v1 or v2 only, no shout tables/reads/calls/sums.
        if !(slbc.starts_with(b"SLBC\x01\0\0\0") || slbc.starts_with(b"SLBC\x02\0\0\0")) {
            return Err(StepError::Shape("expected SLBC v1 or v2"));
        }
        let circuit = LoadedSlabCircuit::from_slbc_bytes(slbc).map_err(|_| StepError::Shape("invalid SLBC"))?;
        if circuit.word_and_mul_rows().is_none() {
            return Err(StepError::Shape("expected bounded SLBC without table lookups or calls"));
        }
        let (extra, expected_abi) = match ports {
            None => (0, StateAbi { nargs: 4, nouts: 3 }),
            Some(_) => (BOUND_CONTEXT_WORDS, StateAbi { nargs: 4, nouts: 17 }),
        };
        if states == 0
            || states > circuit.pub_io_words().len().saturating_sub(extra) / 2
            || book.state_abi() != Some(expected_abi)
        {
            return Err(StepError::Shape("Mosaic state layout"));
        }
        let artifact = MosaicVkArtifact::from_circuit(&circuit);
        if artifact.to_mosvk_bytes() != mosvk {
            return Err(StepError::Shape("SLBC does not match SSQMOSVK1"));
        }
        let terms = std::array::from_fn(|j| u64::from_le_bytes(artifact.vk[8 * j..8 * j + 8].try_into().unwrap()));
        Ok(Self { circuit, terms, states, ports, book })
    }

    /// The receiver takes this step with the descriptor it derived from the
    /// locally emitted book. Retain the resulting account key independently
    /// of the prover. A MOSVK by itself does not authenticate the compiler.
    pub fn register(self, descriptor: Descriptor) -> Registration {
        let key = ProvenKey { shapes: vec![descriptor.digest()], terms: self.terms, asset: self.ports.unwrap_or(0) };
        Registration { program: self, descriptor, key }
    }

    /// Generate the transparent child. The order computes the witness.
    /// The emitted book rechecks the rows, key, bound place/gains (when enabled),
    /// and both state commitments.
    pub fn prove(&self, slrn: &[u8], public: &[u64], seed: [u8; 32]) -> Result<LastWireProof, StepError> {
        if self.book.name() == "ssq_mosaic_payment_v1" {
            return Err(StepError::Shape("payment book needs a transaction opening"));
        }
        self.prove_with(slrn, public, seed, None)
    }

    /// The payment book derives `vk = boundKey(names, terms, asset)` inside the VM
    /// from the supplied shape-names digest (`chain(&shapes)`), this circuit's pinned
    /// `SSQMOSVK1` terms, and the port asset, then checks that `tx` opens to the two
    /// states, signed amounts, nonce, derived key and optional counterparty.
    pub fn prove_payment(&self, slrn: &[u8], public: &[u64], seed: [u8; 32], names: Root, peer: Option<Root>) -> Result<LastWireProof, StepError> {
        if self.ports.is_none() || self.book.name() != "ssq_mosaic_payment_v1" {
            return Err(StepError::Shape("expected --mosaic-payment-leg"));
        }
        self.prove_with(slrn, public, seed, Some([names, peer.unwrap_or_default()]))
    }

    pub fn terms(&self) -> Root {
        self.terms
    }

    fn prove_with(&self, slrn: &[u8], public: &[u64], seed: [u8; 32], opening: Option<[Root; 2]>) -> Result<LastWireProof, StepError> {
        if public.len() != self.circuit.pub_io_words().len() {
            return Err(StepError::Shape("wrong public input count"));
        }
        let mid = public.len() - self.states;
        let expected: Vec<u64> = match self.ports {
            None => vec![0; 3],
            Some(asset) => {
                let start = mid - self.states;
                let ctx = &public[start - BOUND_CONTEXT_WORDS..start];
                check_gains(asset, ctx[14], ctx[15])?;
                bound_expected_outs(ctx).to_vec()
            }
        };
        let mut witness = self.circuit.run(slrn, &public[..mid]).map_err(|_| StepError::Shape("Mosaic run order"))?;
        self.circuit.check_witness(public, &witness).map_err(|_| StepError::Refused)?;
        let before = commitment(&public[mid - self.states..mid]);
        let after = commitment(&public[mid..]);
        witness.resize(self.circuit.num_words().next_multiple_of(4), 0);
        if let Some(advice) = opening {
            witness.extend_from_slice(advice.as_flattened());
        }
        let exec = self.book.execute_with_args(0, 0, 0, &self.terms, FUEL, before, witness)?;
        if exec.statement.outcome != SemOutcome::Ok
            || exec.statement.settled_root != after
            || exec.statement.outs != expected
        {
            return Err(StepError::Refused);
        }
        let mut counts = SemTileCounts::of(&exec);
        // A fixed arena floor of 2^12 words gives at least 2^18 bits.
        // Larger heaps keep their measured size. The registered descriptor
        // is for this padded shape, including the opening schedule.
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

    /// Account verification key: `bound_vk()` (head 23) for bound custody-port programs,
    /// `vk()` (head 18) for state-only programs.
    pub fn vk(&self) -> Root {
        if self.program.ports.is_some() { self.key.bound_vk() } else { self.key.vk() }
    }

    /// Whether this registration uses Closing lane 18 (`boundKey`, `StateAbi { nargs: 4, nouts: 17 }`).
    pub fn is_bound(&self) -> bool {
        self.program.ports.is_some()
    }

    /// A payment made in a child ledger has the same transaction binding
    /// as a top-level payment. Use this for `--mosaic-payment-leg` books.
    pub fn payment_leg(&self, peer: Option<Root>, slrn: &[u8], public: &[u64], seed: [u8; 32]) -> Result<ProvenLeg, StepError> {
        let names = crate::solana_squared::step::chain(&self.key.shapes);
        let proof = self.program.prove_payment(slrn, public, seed, names, peer)?;
        Ok(ProvenLeg { key: self.key.clone(), shape: self.descriptor.clone(), proof })
    }

    /// Refuse an unrelated account before proving. The closing book checks
    /// the descriptor, public statement and proof again inside the VM.
    pub fn leg(&self, account_vk: Root, slrn: &[u8], public: &[u64], seed: [u8; 32]) -> Result<ProvenLeg, StepError> {
        if self.vk() != account_vk {
            return Err(StepError::Shape("another registered program"));
        }
        let proof = self.program.prove(slrn, public, seed)?;
        Ok(ProvenLeg { key: self.key.clone(), shape: self.descriptor.clone(), proof })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn custody_words_and_state_framing() {
        for x in [0, 1, u64::MAX, LIMIT - 1, LIMIT.wrapping_neg()] {
            assert!(check_gains(17, x, x).is_ok());
            assert!(check_gains(0, x, 0).is_ok());
        }
        for x in [LIMIT, LIMIT.wrapping_neg() - 1, i64::MIN as u64] {
            assert!(check_gains(17, x, 0).is_err());
            assert!(check_gains(17, 0, x).is_err());
        }
        assert!(check_gains(0, 0, 1).is_err());
        let ctx: [u64; BOUND_CONTEXT_WORDS] = [
            10, 11, 12, 13,       // tx[4]
            14, 15,               // nonce, slot
            16, 17, 18, 19,       // account[4]
            20, 21, 22, 23,       // instance[4]
            100, (-5i64) as u64,  // lamports, amount
        ];
        let outs = bound_expected_outs(&ctx);
        assert_eq!(outs[0], 0);
        assert_eq!((outs[1], outs[2]), (100, (-5i64) as u64));
        assert_eq!(&outs[3..7], &[10, 11, 12, 13]);
        assert_eq!((outs[7], outs[8]), (14, 15));
        assert_eq!(&outs[9..13], &[16, 17, 18, 19]);
        assert_eq!(&outs[13..17], &[20, 21, 22, 23]);
        let words = [11, 12, 13, 14, 0];
        assert_eq!(commitment(&words), chain_from([5, 0, 0, 0], &[[11, 12, 13, 14], [0; 4]]));
        assert_ne!(commitment(&words), commitment(&words[..4]));
        assert_ne!(commitment(&[11]), commitment(&[11, 0]));
        assert_ne!(commitment(&[11, 0, 0, 0]), commitment(&[0, 0, 0, 11]));
    }
}
