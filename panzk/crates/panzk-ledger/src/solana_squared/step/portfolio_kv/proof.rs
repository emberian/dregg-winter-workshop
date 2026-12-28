// SPDX-License-Identifier: AGPL-3.0-or-later
//! Prover, arena assembly, and 1-hop `RvCfgWrap` recursive compression for `PortfolioKvLeg`
//! (`ssq_rvcfg_portfolio_kv_leg_v1` + `ssq_rvcfg_wrap_v1`).

use std::{fs, path::Path, process::Command};

use super::sdk::{KV_DEPTH, MAX_DELTAS_LIMIT, MAX_SLOTS_LIMIT, ROW_WORDS, TxMode, hash::wrap_terms};
use super::{PreparedCall, Result};
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::solana_squared::step::{
    FUEL, Root, StepError,
    closing::{ProvenKey, ProvenLeg},
    fold::{FOLD_OPENING, root_room},
    last_wire::{LastOpening, LastWireProof},
    rights_proof::MARK as RIGHTS_MARK,
    span::recursive::mosaic::rv_cfg::RvCfgProgram,
};
use crate::verifier_machine::Descriptor;

pub(super) const WRAP_ENTRY: u64 = 9;
pub(super) const WRAP_ABI: StateAbi = StateAbi { nargs: 4, nouts: 17 };
const WRAP_NAME: &str = "ssq_rvcfg_wrap_v1";
const PORTFOLIO_BOOK_NAME: &str = "ssq_rvcfg_portfolio_kv_leg_v1";

pub struct PortfolioGuest<'a> {
    pub runner: &'a Path,
    pub elf: &'a Path,
    pub key_dir: &'a Path,
}

impl PortfolioGuest<'_> {
    /// Run `rv-cfg-wit --steps` on the prepared witness in a fresh private directory.
    pub fn record(&self, prepared: PreparedCall, dir: &Path) -> std::io::Result<PortfolioWitness> {
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        builder.create(dir)?;
        let input = dir.join("input.bin");
        fs::write(&input, prepared.input_bytes())?;
        let status = Command::new(self.runner)
            .arg("--steps")
            .arg(self.elf)
            .arg(self.key_dir)
            .arg(&input)
            .arg(dir)
            .status()?;
        if !status.success() {
            return Err(std::io::Error::other(format!("rv-cfg-wit --steps failed ({status})")));
        }
        PortfolioWitness::from_trace(prepared, fs::read(dir.join("witness.bin"))?)
            .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, format!("{e:?}")))
    }
}

pub struct PortfolioWitness {
    prepared: PreparedCall,
    trace: Vec<u8>,
}

impl PortfolioWitness {
    pub fn from_trace(prepared: PreparedCall, trace: Vec<u8>) -> Result<Self> {
        let mut bytes = trace
            .strip_prefix(b"RVCFGW01")
            .and_then(|b| b.get(48..))
            .ok_or(StepError::Shape("RVCFGW01 header"))?;
        for expected in [&prepared.input, &prepared.output] {
            bytes = bytes
                .strip_prefix(&(8 * expected.len() as u64).to_le_bytes())
                .ok_or(StepError::Shape("guest I/O length"))?;
            for word in expected {
                bytes = bytes
                    .strip_prefix(&word.to_le_bytes())
                    .ok_or(StepError::Shape("guest I/O differs"))?;
            }
        }
        Ok(Self { prepared, trace })
    }

    pub fn after(&self) -> &super::KvStateStore {
        self.prepared.after()
    }
    pub fn trace(&self) -> &[u8] {
        &self.trace
    }
    pub fn prepared(&self) -> &PreparedCall {
        &self.prepared
    }
}

/// Locally registered `--rvcfg-portfolio-kv-leg` program (`ssq_rvcfg_portfolio_kv_leg_v1`).
pub struct PortfolioProgram {
    rv: RvCfgProgram,
    book: &'static SemVmProgram,
    asset: u64,
    max_slots: usize,
    max_deltas: usize,
}

impl PortfolioProgram {
    pub fn new(
        key: &[u8],
        mosvk: &[u8],
        max_slots: usize,
        max_deltas: usize,
        asset: u64,
        book: &'static SemVmProgram,
    ) -> Result<Self> {
        if !(1..=MAX_SLOTS_LIMIT).contains(&max_slots)
            || !(1..=MAX_DELTAS_LIMIT).contains(&max_deltas)
            || book.name() != PORTFOLIO_BOOK_NAME
        {
            return Err(StepError::Shape("expected an RV-CFG Portfolio-KV book"));
        }
        let rv = RvCfgProgram::with_ports(key, mosvk, ROW_WORDS * max_slots, asset, book)?;
        Ok(Self { rv, book, asset, max_slots, max_deltas })
    }

    pub fn asset(&self) -> u64 {
        self.asset
    }
    pub fn terms(&self) -> Root {
        self.rv.terms()
    }
    pub fn book(&self) -> &'static SemVmProgram {
        self.book
    }

    /// Build the exact cell-addressed SemVM arena for `witness`, placing `paths`, optional
    /// `rights_cells`, and `manifest` at even-cell boundaries and wiring header cell 6.
    pub fn build_arena(&self, witness: &PortfolioWitness) -> Result<(Root, Root, Vec<u64>, Vec<u64>)> {
        let p = &witness.prepared;
        if p.asset != self.asset
            || p.max_slots != self.max_slots
            || p.max_deltas != self.max_deltas
            || p.paths.len() != self.max_slots * (KV_DEPTH + 1)
        {
            return Err(StepError::Shape("another portfolio KV layout"));
        }
        let (_, _, expected, mut arena) = self.rv.build_arena(&witness.trace)?;
        // Align paths_ptr to an even cell (4-word multiple) for readD.
        arena.resize(arena.len().next_multiple_of(4), 0);
        let paths_cell = arena.len() as u64 / 2;
        arena.extend_from_slice(p.paths.as_flattened());

        // For Mode 1 (RightsTx), place the 32 cell-key digests at an even cell first,
        // then patch cells_ptr into word 5 (cell 2 hi) of the manifest!
        let mut manifest = p.manifest.clone();
        if p.mode == TxMode::Portfolio {
            let cells = p.rights_cells.as_ref().ok_or(StepError::Shape("missing RightsTx cell keys"))?;
            arena.resize(arena.len().next_multiple_of(4), 0);
            let cells_cell = arena.len() as u64 / 2;
            arena.extend_from_slice(cells.as_flattened());
            if manifest.len() < 6 {
                return Err(StepError::Shape("truncated RightsTx manifest"));
            }
            manifest[5] = cells_cell;
        }
        arena.resize(arena.len().next_multiple_of(4), 0);
        let manifest_cell = arena.len() as u64 / 2;
        arena.extend_from_slice(&manifest);
        arena.resize(arena.len().next_multiple_of(4), 0);
        arena[12] = paths_cell;
        arena[13] = manifest_cell;
        Ok((p.before, p.after.root(), expected, arena))
    }

    /// Execute the emitted 6-region `ssq_rvcfg_portfolio_kv_leg_v1` book natively on `witness`.
    pub fn execute(&self, witness: &PortfolioWitness) -> Result<SemExecution> {
        let (before, after_root, expected, arena) = self.build_arena(witness)?;
        let exec = self.rv.execute_arena(before, arena)?;
        if exec.statement.outcome != SemOutcome::Ok
            || exec.statement.settled_root != after_root
            || exec.statement.outs != expected
        {
            return Err(StepError::Refused);
        }
        Ok(exec)
    }

    /// Prove `witness` in a fixed padded `room`.
    pub fn prove(
        &self,
        witness: &PortfolioWitness,
        room: &SemTileCounts,
        seed: [u8; 32],
    ) -> Result<LastWireProof> {
        let exec = self.execute(witness)?;
        if !SemTileCounts::of(&exec).fits(room) {
            return Err(StepError::Shape("portfolio KV proof room exceeded"));
        }
        Ok(LastWireProof::of(self.book, exec, LastOpening::ROOM, room, seed)?)
    }

    pub fn register(self, shape: Descriptor, room: SemTileCounts) -> PortfolioRegistration {
        let key = ProvenKey {
            shapes: vec![shape.digest(), RIGHTS_MARK],
            terms: self.terms(),
            asset: self.asset,
        };
        PortfolioRegistration { program: self, key, shape, room }
    }
}

/// Direct (unwrapped) registration for a `PortfolioProgram` (with `RIGHTS_MARK` so it can act as
/// a `RightsTx` program owner; for `ClosingBook::prove_child` and live L1 settlement, wrap via
/// `RvCfgWrapper`).
pub struct PortfolioRegistration {
    program: PortfolioProgram,
    key: ProvenKey,
    shape: Descriptor,
    room: SemTileCounts,
}

impl PortfolioRegistration {
    pub fn program(&self) -> &PortfolioProgram {
        &self.program
    }
    pub fn descriptor(&self) -> &Descriptor {
        &self.shape
    }
    pub fn room(&self) -> &SemTileCounts {
        &self.room
    }
    pub fn key(&self) -> &ProvenKey {
        &self.key
    }
    pub fn vk(&self) -> Root {
        self.key.bound_vk()
    }
    pub fn prove_inner(&self, witness: &PortfolioWitness, seed: [u8; 32]) -> Result<LastWireProof> {
        self.program.prove(witness, &self.room, seed)
    }
    pub fn leg(&self, vk: Root, witness: &PortfolioWitness, seed: [u8; 32]) -> Result<ProvenLeg> {
        if vk != self.vk() {
            return Err(StepError::Shape("different bound account key"));
        }
        let proof = self.prove_inner(witness, seed)?;
        Ok(ProvenLeg { key: self.key.clone(), shape: self.shape.clone(), proof })
    }
}

/// Verify one inner `<4, 17>` proof and state the same roots and outputs.
/// The MASP wrapper pins inner entry 9. The RV64 wrapper pins entry 0.
/// The lending guest producer and its capacity checks are in
/// `tests/rv_lending_wrap.rs`. Each guest and opening needs its own measurement.
pub struct RvCfgWrapper {
    wrap_book: &'static SemVmProgram,
    inner_desc: Descriptor,
    inner_entry: u64,
    inner_args: Root,
    asset: u64,
}

impl RvCfgWrapper {
    pub fn new(
        wrap_book: &'static SemVmProgram,
        inner_desc: Descriptor,
        inner_args: Root,
        asset: u64,
    ) -> Result<Self> {
        if wrap_book.name() != WRAP_NAME || wrap_book.state_abi() != Some(WRAP_ABI) {
            return Err(StepError::Shape("expected ssq_rvcfg_wrap_v1 book"));
        }
        Ok(Self { wrap_book, inner_desc, inner_entry: 0, inner_args, asset })
    }

    /// A bound child whose first nine regions verify its own child. Both
    /// books use the same statement layout, but pin different entry ids.
    pub fn bound(
        wrap_book: &'static SemVmProgram,
        inner_desc: Descriptor,
        inner_args: Root,
        asset: u64,
    ) -> Result<Self> {
        if wrap_book.name() != "ssq_bound_wrap_v1" || wrap_book.state_abi() != Some(WRAP_ABI) {
            return Err(StepError::Shape("expected ssq_bound_wrap_v1 book"));
        }
        Ok(Self { wrap_book, inner_desc, inner_entry: 9, inner_args, asset })
    }

    /// Pinned outer terms `H(H(["SSQWRAP1", 0, 0, 0], inner_desc.digest()), inner_args)`.
    pub fn terms(&self) -> Root {
        wrap_terms(self.inner_desc.digest(), self.inner_args)
    }

    pub fn book(&self) -> &'static SemVmProgram {
        self.wrap_book
    }

    /// The opening `prove` is meant for. `prove` refuses a proof whose tree lanes exceed `root_room`.
    pub fn default_opening() -> LastOpening {
        let mut opening = FOLD_OPENING;
        opening.shape.final_vars = 8;
        opening
    }

    /// Execute the wrapper over an inner `<4, 17>` `LastWireProof`, checking all fixed
    /// statement header words (the pinned entry region, `arg0 = 0`, `arg1 = 0`, `fuel_limit = FUEL`,
    /// `outcome = Ok`, `args == inner_args`).
    pub fn execute(&self, inner: &LastWireProof) -> Result<SemExecution> {
        execute_wrapper(self.wrap_book, &self.inner_desc, self.inner_entry, self.inner_args,
            self.terms(), vec![0; 4], inner)
    }

    /// Prove the 1-hop wrapped child in `room` under `opening`, verifying tree-lane fit against `root_room`.
    pub fn prove(
        &self,
        inner: &LastWireProof,
        room: &SemTileCounts,
        opening: LastOpening,
        seed: [u8; 32],
    ) -> Result<LastWireProof> {
        let exec = self.execute(inner)?;
        prove_wrapper(self.wrap_book, exec, room, opening, seed)
    }

    /// Pin the wrapper descriptor and `RIGHTS_MARK`. Lane 18 checks the
    /// bound leg. A separate proof on lane 19 covers the remaining claims.
    pub fn register(
        self,
        wrap_shape: Descriptor,
        wrap_room: SemTileCounts,
        opening: LastOpening,
    ) -> WrappedRegistration {
        let key = ProvenKey {
            shapes: vec![wrap_shape.digest(), RIGHTS_MARK],
            terms: self.terms(),
            asset: self.asset,
        };
        WrappedRegistration { wrapper: self, key, shape: wrap_shape, room: wrap_room, opening }
    }
}

// Both single-program and set registrations run the same transparent child,
// check the fixed call frame, and forward every output of that execution.
pub(super) fn execute_wrapper(
    book: &'static SemVmProgram, desc: &Descriptor, entry: u64, args: Root,
    terms: Root, mut arena: Vec<u64>, inner: &LastWireProof,
) -> Result<SemExecution> {
    let s = &inner.statement;
    if s.entry_region != entry
        || s.arg0 != 0
        || s.arg1 != 0
        || s.fuel_limit != FUEL
        || s.outcome != SemOutcome::Ok
        || s.args != args
        || s.outs.len() != 17
    {
        return Err(StepError::Refused);
    }
    let base = desc.append_main_block(&mut arena, &inner.streams()?)?;
    arena[0] = base;
    let exec = book
        .execute_with_args(WRAP_ENTRY, 0, 0, &terms, FUEL, s.pre_root, arena)?;
    if exec.statement.outcome != SemOutcome::Ok
        || exec.statement.pre_root != s.pre_root
        || exec.statement.settled_root != s.settled_root
        || exec.statement.outs != s.outs
    {
        return Err(StepError::Refused);
    }
    Ok(exec)
}

pub(super) fn prove_wrapper(
    book: &'static SemVmProgram, exec: SemExecution, room: &SemTileCounts, opening: LastOpening, seed: [u8; 32],
) -> Result<LastWireProof> {
    if !SemTileCounts::of(&exec).fits(room) {
        return Err(StepError::Shape("RvCfgWrap room exceeded"));
    }
    let proof = LastWireProof::of(book, exec, opening, room, seed)?;
    let trees = proof.permutations()?.trees();
    if trees > root_room().activations[3] {
        return Err(StepError::Shape("wrapped proof exceeds root_room tree lanes"));
    }
    Ok(proof)
}

/// Registration for a wrapped account. Check the resulting leg with
/// `ProvenLeg::node_bytes` and the receiver, then prove the full closing
/// with the batch and its other claims in the deployed closing room.
pub struct WrappedRegistration {
    wrapper: RvCfgWrapper,
    key: ProvenKey,
    shape: Descriptor,
    room: SemTileCounts,
    opening: LastOpening,
}

impl WrappedRegistration {
    pub fn key(&self) -> &ProvenKey {
        &self.key
    }
    pub fn vk(&self) -> Root {
        self.key.bound_vk()
    }
    pub fn shape(&self) -> &Descriptor {
        &self.shape
    }
    pub fn room(&self) -> &SemTileCounts {
        &self.room
    }

    /// Prove the registered wrapper over this inner proof for the named account key.
    pub fn wrap_leg(&self, vk: Root, inner: &LastWireProof, seed: [u8; 32]) -> Result<ProvenLeg> {
        if vk != self.vk() {
            return Err(StepError::Shape("different wrapped account key"));
        }
        let proof = self.wrapper.prove(inner, &self.room, self.opening, seed)?;
        Ok(ProvenLeg { key: self.key.clone(), shape: self.shape.clone(), proof })
    }
}
