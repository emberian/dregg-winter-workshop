// SPDX-License-Identifier: AGPL-3.0-or-later
//! Runs whose invocations ask for hashes: Lean `PanZk.Zkvm.SbpfHost`.
//!
//! `sol_invoke_signed_c(state, blocks, n, out, 0)` is answered by the chain over `n` blocks of 32 bytes from the state of 32; the last,
//! `(digest, 0, 0, 0, 1)`, publishes a digest. The run is one of the sparse book like any other. That its records are such answers is a second
//! proof, of `hostBook`, whose root ([`root`]) names the program, its entry state, the run's root and what was published.

use std::sync::OnceLock;

use super::cpi::{SbpfCallRecord, tape_cells};
use super::{SbpfZkError, SparsePublicIo};
use crate::sem_vm::{CondSClkEnvelope, SemExecution, SemOutcome, SemVmProgram};
use crate::ts12;

/// The book of `PanZk.Zkvm.SbpfHost.hostBook`.
pub const SBPF_HOST_SEMBOOK: &[u8] = include_bytes!("../../../panzk-zkvm/artifacts/sbpf/sbpf_host.sembook");

type Digest = [u64; 4];

pub(crate) fn h(a: &Digest, b: &Digest) -> Digest {
    ts12([a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]])
}

pub fn chain(state: &Digest, blocks: &[Digest]) -> Digest {
    blocks.iter().fold(*state, |x, b| h(&x, b))
}

fn blocks(b: &[u8]) -> Vec<Digest> {
    b.chunks_exact(32).map(|c| std::array::from_fn(|i| u64::from_le_bytes(c[8 * i..8 * i + 8].try_into().expect("8 bytes")))).collect()
}

type Slices = Vec<(u64, Vec<u8>)>;

/// What an invocation of `r1..r5` reads and writes. `None` for one that asks for nothing known.
pub(super) fn answer(args: &[u64; 5], read: &dyn Fn(u64, u64) -> Option<Vec<u8>>) -> Option<(Slices, Slices)> {
    let [state, from, n, out, last] = *args;
    let s = read(state, 32)?;
    if last == 1 {
        return Some((vec![(state, s)], vec![]));
    }
    if last != 0 || n == 0 || n >= 1 << 27 {
        return None;
    }
    let b = read(from, 32 * n)?;
    let d = chain(&blocks(&s)[0], &blocks(&b));
    Some((vec![(state, s), (from, b)], vec![(out, d.iter().flat_map(|w| w.to_le_bytes()).collect())]))
}

/// What the last of a run's records publishes.
pub fn published(tape: &[SbpfCallRecord]) -> Option<Digest> {
    let last = tape.last().filter(|r| r.args[4] == 1)?;
    blocks(&last.reads.first()?.1).first().copied()
}

/// The root of a proof of the host's book (Lean `hostRoot`).
pub fn root(program: &Digest, start: &Digest, run: &Digest, published: &Digest) -> Digest {
    chain(program, &[*start, *run, *published])
}

pub fn pinned_sbpf_host_program() -> Result<&'static SemVmProgram, SbpfZkError> {
    static PROG: OnceLock<SemVmProgram> = OnceLock::new();
    if let Some(p) = PROG.get() {
        return Ok(p);
    }
    let parsed = SemVmProgram::from_lean_book_bytes(SBPF_HOST_SEMBOOK)?;
    Ok(PROG.get_or_init(|| parsed))
}

/// Execute the host's book on a run that `io` is of, whose records are `tape`.
pub fn execute(io: &SparsePublicIo, tape: &[SbpfCallRecord], room: &CondSClkEnvelope) -> Result<SemExecution, SbpfZkError> {
    let out = published(tape).ok_or(SbpfZkError::PublicIoMismatch("a run that publishes nothing"))?;
    let cells = tape_cells(tape);
    let mut arena = [io.prog_digest, io.init_regs_digest, io.words_digest, [io.cu_used, io.words, 24, cells.len() as u64], io.salt, out].concat();
    arena.resize(48, 0);
    arena.extend(cells.as_flattened());
    let exec = pinned_sbpf_host_program()?.execute_in(room, &[], [0; 4], arena)?;
    if exec.statement.outcome != SemOutcome::Ok {
        return Err(SbpfZkError::CircuitTrapped(exec.statement.outcome));
    }
    if exec.statement.settled_root != root(&io.prog_digest, &io.init_regs_digest, &io.settled_root(), &out) {
        return Err(SbpfZkError::PublicIoMismatch("the host's root is not the specification's"));
    }
    Ok(exec)
}
