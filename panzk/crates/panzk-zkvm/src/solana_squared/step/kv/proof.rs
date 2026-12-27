// SPDX-License-Identifier: AGPL-3.0-or-later
//! The RV execution and the KV opening checks are part of one child proof.

use super::{MAX_SLOTS, Prepared, ROW, Result, Root, StepError, Store};
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram};
use crate::solana_squared::step::{
    closing::{ProvenKey, ProvenLeg},
    last_wire::{LastOpening, LastWireProof},
    span::recursive::mosaic::rv_cfg::RvCfgProgram,
};
use crate::verifier_machine::Descriptor;
use std::{fs, path::Path, process::Command};

pub struct Guest<'a> {
    pub runner: &'a Path,
    pub elf: &'a Path,
    pub key_dir: &'a Path,
}

impl Guest<'_> {
    /// Run the trusted witness generator. The directory must be new and
    /// private to the prover. It retains input.bin, output.bin and witness.bin.
    pub fn record(&self, prepared: Prepared, dir: &Path) -> std::io::Result<Witness> {
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        builder.create(dir)?;
        let input = dir.join("input.bin");
        fs::write(&input, prepared.input())?;
        let status =
            Command::new(self.runner).arg("--steps").arg(self.elf).arg(self.key_dir).arg(input).arg(dir).status()?;
        if !status.success() {
            return Err(std::io::Error::other(format!("rv-cfg-wit --steps failed ({status})")));
        }
        Witness::from_trace(prepared, fs::read(dir.join("witness.bin"))?)
            .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, format!("{e:?}")))
    }
}

pub struct Witness {
    prepared: Prepared,
    trace: Vec<u8>,
}

impl Witness {
    /// Import a separately generated trace. Only the input and output are
    /// compared here. Program::execute checks the machine and both roots.
    pub fn from_trace(prepared: Prepared, trace: Vec<u8>) -> Result<Self> {
        let mut bytes =
            trace.strip_prefix(b"RVCFGW01").and_then(|b| b.get(48..)).ok_or(StepError::Shape("RVCFGW01 header"))?;
        for expected in [&prepared.input, &prepared.output] {
            bytes = bytes
                .strip_prefix(&(8 * expected.len() as u64).to_le_bytes())
                .ok_or(StepError::Shape("guest I/O length"))?;
            for word in expected {
                bytes = bytes.strip_prefix(&word.to_le_bytes()).ok_or(StepError::Shape("guest I/O differs"))?;
            }
        }
        Ok(Self { prepared, trace })
    }

    pub fn after(&self) -> &Store {
        self.prepared.after()
    }
    pub fn trace(&self) -> &[u8] {
        &self.trace
    }
}

/// Trusted registration inputs. Derive the book from this key, slot count
/// and asset with panzk-verifier-emit. The verifier pins the resulting
/// descriptor independently of proofs submitted for the account.
pub struct Program {
    rv: RvCfgProgram,
    book: &'static SemVmProgram,
    asset: u64,
    slots: usize,
}

impl Program {
    pub fn new(key: &[u8], mosvk: &[u8], slots: usize, asset: u64, book: &'static SemVmProgram) -> Result<Self> {
        if !(1..=MAX_SLOTS).contains(&slots) || book.name() != "ssq_rvcfg_kv_leg_v1" {
            return Err(StepError::Shape("expected an RV-CFG KV book"));
        }
        let rv = RvCfgProgram::with_ports(key, mosvk, ROW * slots, asset, book)?;
        Ok(Self { rv, book, asset, slots })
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

    /// Reuse the canonical RV-CFG memory permutation and image openings.
    /// Header cell 6 points to the KV paths and transaction manifest.
    pub fn execute(&self, witness: &Witness) -> Result<SemExecution> {
        let p = &witness.prepared;
        if p.asset != self.asset || p.paths.len() != self.slots * (super::DEPTH + 1) {
            return Err(StepError::Shape("another KV layout"));
        }
        let (_, _, expected, mut arena) = self.rv.build_arena(&witness.trace)?;
        arena.resize(arena.len().next_multiple_of(4), 0);
        arena[12] = arena.len() as u64 / 2;
        arena.extend_from_slice(p.paths.as_flattened());
        arena[13] = arena.len() as u64 / 2;
        arena.extend_from_slice(&p.manifest);
        let exec = self.rv.execute_arena(p.before, arena)?;
        if exec.statement.outcome != SemOutcome::Ok
            || exec.statement.settled_root != p.after.root()
            || exec.statement.outs != expected
        {
            return Err(StepError::Refused);
        }
        Ok(exec)
    }

    /// For recording the descriptor and for subsequent calls in that same room.
    pub fn prove(&self, witness: &Witness, room: &SemTileCounts, seed: [u8; 32]) -> Result<LastWireProof> {
        let exec = self.execute(witness)?;
        if !SemTileCounts::of(&exec).fits(room) {
            return Err(StepError::Shape("KV proof room exceeded"));
        }
        Ok(LastWireProof::of(self.book, exec, LastOpening::ROOM, room, seed)?)
    }

    pub fn register(self, shape: Descriptor, room: SemTileCounts) -> Registration {
        let key = ProvenKey { shapes: vec![shape.digest()], terms: self.terms(), asset: self.asset };
        Registration { program: self, key, shape, room }
    }
}

pub struct Registration {
    program: Program,
    key: ProvenKey,
    shape: Descriptor,
    room: SemTileCounts,
}

impl Registration {
    pub fn vk(&self) -> Root {
        self.key.bound_vk()
    }

    pub fn leg(&self, vk: Root, witness: &Witness, seed: [u8; 32]) -> Result<ProvenLeg> {
        if vk != self.vk() {
            return Err(StepError::Shape("different bound account key"));
        }
        let proof = self.program.prove(witness, &self.room, seed)?;
        Ok(ProvenLeg { key: self.key.clone(), shape: self.shape.clone(), proof })
    }
}
