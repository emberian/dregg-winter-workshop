// SPDX-License-Identifier: AGPL-3.0-or-later
//! The sizes that a private child's batches are padded to.
//!
//! A proof under an envelope ([`CondSClkEnvelope`]) has a lane count for every region of its book, an arena and a number of hashes, whatever its run used, and its
//! statement has the envelope's fuel and the arena's last cell. So of a run whoever reads it learns that it fits. Lean `PrivateTier.padding_is_inert`: the lanes that are
//! added say nothing, and a padded trace is accepted exactly when the trace is.

use std::sync::OnceLock;

use crate::sbpf_zk_exec::cpi::Program;
use crate::sbpf_zk_exec::{SbpfLayout, SbpfShardInput, SbpfSysCfg, SbpfVersion, insn};
use crate::sem_vm::{ArenaShape, CondSClkEnvelope, EnvelopeBucket};

/// A size of batches.
#[derive(Clone, Debug)]
pub struct Tier {
    pub name: &'static str,
    /// Actions of the ledger, ticks among them.
    pub actions: u64,
    /// Runs of programs, at most five deep each.
    pub runs: usize,
    /// Bytes of the runtime's transcript.
    pub transcript: u64,
    /// The room of the batch's proof, of each run's, of the runtime's and of its host's.
    pub batch: CondSClkEnvelope,
    pub run: CondSClkEnvelope,
    pub runtime: CondSClkEnvelope,
    pub host: CondSClkEnvelope,
}

/// The cell of the record that a run in `room` returns: the last there is.
pub fn last_cell(room: &CondSClkEnvelope) -> u64 {
    room.arena.map_or(0, |a| (1 << a.log_k) / 2 - 2)
}

/// Every step of a run is a lane of one of the book's regions, so the fuel is what the arena could ever hold and is no bound of its own.
fn room(lanes: &[usize], arena: usize, hashes: usize) -> CondSClkEnvelope {
    CondSClkEnvelope::new(lanes.to_vec(), Some(ArenaShape { log_k: arena }), Some(hashes)).with_fuel_bucket(EnvelopeBucket::new(FUEL))
}
const FUEL: u64 = 1 << 30;

/// The tiers, the smallest first; each next one has four times the lanes of each kind. A run fits when each region's lanes do: the instructions by their kind, a lane
/// each, and one or two for each word that a syscall or an invocation copies.
pub static TIERS: std::sync::LazyLock<Vec<Tier>> = std::sync::LazyLock::new(|| {
    [("small", 0), ("medium", 2), ("large", 4)]
        .into_iter()
        .map(|(name, by)| {
            // The entry and the end have one lane, and the table of opcodes the same in every run.
            let grow = |base: &[usize], fixed: &[usize]| base.iter().enumerate().map(|(k, l)| if fixed.contains(&k) { *l } else { l + by }).collect::<Vec<_>>();
            Tier {
                name,
                actions: 16 << by,
                runs: 4 << (by / 2),
                transcript: (1 << 16) << by,
                batch: room(&grow(&BATCH, &[0, HALT]), 14 + by, 12 + by),
                run: room(&grow(&RUN, &[0, OP_TABLE]), 16 + by, 12 + by),
                runtime: room(&grow(&RUNTIME, &[0, OP_TABLE]), 20 + by, 14 + by),
                host: room(&grow(&HOST, &[0]), 14 + by, 12 + by),
            }
        })
        .collect()
});

/// The region of the sparse book that is a table of 256 opcodes.
const OP_TABLE: usize = 10;
/// The step book's region that ends a batch.
const HALT: usize = 3;

// In solanaSquaredStepBook v8, each tree (21) calls climb (1) for 32 levels
// and its base case. A nested digit (22) adds another tree and, on a split,
// one lone path (23) of the same length. Budget from the tier, never the keys.
const CLIMB: usize = 11;
const TREES: usize = CLIMB - 5;

/// The `log2` of the lanes of each region in the smallest tier: of the step book, of the sparse sBPF book for a run and for the runtime, and of the host's.
///
/// What a transaction of two programs takes is what `tests/solana_squared_private_l3.rs` prints. The runtime's run is by far the largest, and grows with the accounts that are opened whole, those of an
/// invocation. So the small tier holds two such transactions on accounts of 512 bytes, the medium one two on 4 KiB, and the large one holds one on 64 KiB.
const BATCH: [usize; 24] = [0, CLIMB, 9, 0, 4, 4, 4, 6, 6, 4, 4, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, TREES, TREES, CLIMB];
const RUN: [usize; 24] = [0, 12, 10, 5, 8, 11, 11, 10, 11, 10, 8, 5, 5, 6, 8, 7, 6, 5, 5, 6, 8, 12, 5, 10];
const RUNTIME: [usize; 24] = [0, 17, 15, 12, 13, 16, 13, 11, 15, 15, 8, 9, 9, 10, 6, 9, 12, 11, 9, 7, 10, 13, 8, 13];
const HOST: [usize; 5] = [0, 11, 8, 11, 8];

/// A run of a program that ends at once, which fills the place of a run in a tier.
pub fn nothing() -> &'static (SbpfShardInput, Program) {
    static N: OnceLock<(SbpfShardInput, Program)> = OnceLock::new();
    N.get_or_init(|| {
        let program = Program::new(SbpfVersion::V3, vec![insn::mov64_imm(0, 0), insn::exit()], 0, vec![]);
        let input = SbpfShardInput {
            shard_index: 0,
            version: SbpfVersion::V3,
            code_slots: program.code().to_vec(),
            entry_pc: 0,
            rodata: vec![],
            initial_regs: [0; 10],
            initial_ram: Default::default(),
            layout: SbpfLayout::for_version(SbpfVersion::V3, 0),
            sys: SbpfSysCfg::default(),
            fuel_budget: 16,
        };
        (input, program)
    })
}
