// SPDX-License-Identifier: AGPL-3.0-or-later
//! Runs proved over the part of a program they touch: Lean `PanZk.Zkvm.SbpfSparse`.
//!
//! [`SparseProgramImage`] is a program under a binary Merkle tree over its code and its read-only data. A run
//! opens the leaves of the slots it executes and one window of read-only data ([`SparseTables`]), and its
//! decoded table holds the executed slots in the order of basic blocks. The tree is a function of the program
//! alone, so a program keeps it for every run it proves or checks.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, OnceLock};

use dsig_binfield::{BinZkProfile, Destination};

use super::cpi::{DOM_SBPF_CALLS, SbpfCallRecord, tape_cells};
use super::{
    SBPF_MAX_SEM_FUEL, SbpfExecutionTrace, SbpfLayout, SbpfShardInput, SbpfVersion, SbpfZkError, SparseBoundarySlot, all_ram_ops,
    build_shard_rmw_records, decode_slot, derive_sbpf_seed, opcode_controls, pad_even_cell, recorded_calls, rodata_words, trace_run,
};
use crate::sem_vm::{CondSClkEnvelope, SemExecution, SemHidingPolicy, SemOutcome, SemProveOptions, SemVmError, SemVmProgram, SemVmStatement, SemVmZkProof};
use crate::ts12;

/// The book of `PanZk.Zkvm.SbpfSparse.sparseCallBook`, `sbpf_zk_exec_sparse.sembook`.
pub const SBPF_ZK_EXEC_SPARSE_SEMBOOK: &[u8] = include_bytes!("../../../panzk-zkvm/artifacts/sbpf/sbpf_zk_exec_sparse.sembook");

/// `"SBPFSPRS"`, Lean `domSparse`.
const DOM_SPARSE: u64 = 0x5342_5046_5350_5253;

/// The decoded cell of no slot, `(62, 0)` (Lean `trapCell`).
const TRAP_CELL: u64 = 24;
const TRAP_D: u64 = 62;

type Digest = [u64; 4];
type Payload = [u64; 8];

fn hash(p: &Payload) -> Digest {
    ts12(*p)
}

fn join(l: Digest, r: Digest) -> Payload {
    core::array::from_fn(|i| if i < 4 { l[i] } else { r[i - 4] })
}

/// A complete tree over eight-word leaves (Lean `nodeAt`): `levels[l][i]` is the digest of node `i` of level `l`, the
/// leaves at level `0`.
#[derive(Clone, Debug)]
struct Tree {
    leaves: Vec<Payload>,
    levels: Vec<Vec<Digest>>,
}

impl Tree {
    /// Leaves past the words are zero.
    fn new(words: &[u64]) -> Self {
        let n = words.len().div_ceil(8).max(1).next_power_of_two();
        let mut leaves: Vec<Payload> =
            words.chunks(8).map(|c| core::array::from_fn(|i| c.get(i).copied().unwrap_or(0))).collect();
        let used = leaves.len();
        leaves.resize(n, [0; 8]);
        // The empty subtrees are hashed once a level.
        let mut empty = hash(&[0; 8]);
        let mut levels = vec![leaves[..used].iter().map(hash).chain(std::iter::repeat_n(empty, n - used)).collect::<Vec<_>>()];
        let mut full = used;
        while levels.last().is_some_and(|l| l.len() > 1) {
            let below = levels.last().expect("a level");
            full = full.div_ceil(2);
            let mut up: Vec<Digest> = below[..2 * full].chunks(2).map(|c| hash(&join(c[0], c[1]))).collect();
            empty = hash(&join(empty, empty));
            up.resize(below.len() / 2, empty);
            levels.push(up);
        }
        Self { leaves, levels }
    }

    fn depth(&self) -> u32 {
        self.levels.len() as u32 - 1
    }

    fn root(&self) -> Digest {
        self.levels[self.depth() as usize][0]
    }

    /// The payload of the node at `level` above the leaves.
    fn payload(&self, level: u32, i: usize) -> Payload {
        match level {
            0 => self.leaves[i],
            l => join(self.levels[l as usize - 1][2 * i], self.levels[l as usize - 1][2 * i + 1]),
        }
    }
}

/// A program and its tree.
#[derive(Clone, Debug)]
pub struct SparseProgramImage {
    version: SbpfVersion,
    slots: usize,
    entry: usize,
    ro_len: usize,
    code: Arc<Tree>,
    ro: Arc<Tree>,
}

impl SparseProgramImage {
    pub fn new(version: SbpfVersion, code: &[u64], entry: usize, rodata: &[u8]) -> Self {
        Self { version, slots: code.len(), entry, ro_len: rodata.len(), code: Arc::new(Tree::new(code)), ro: Arc::new(Tree::new(&rodata_words(rodata))) }
    }

    /// Whether this is the image of a program of that shape; the words themselves are the caller's to vouch for.
    pub fn fits(&self, input: &SbpfShardInput) -> bool {
        (self.version, self.slots, self.entry, self.ro_len)
            == (input.version, input.code_slots.len(), input.entry_pc, input.rodata.len())
    }

    /// The heap number of the code's first leaf (Lean `codeTag`).
    fn code_tag(&self) -> u64 {
        2 << self.code.depth()
    }

    /// The heap number of the read-only data's first leaf (Lean `roTag`).
    fn ro_tag(&self) -> u64 {
        3 << self.ro.depth()
    }

    /// The payload of the node of heap number `h`.
    fn payload(&self, h: u64) -> Payload {
        if h == 1 {
            return join(self.code.root(), self.ro.root());
        }
        let bits = h.ilog2();
        let (tree, top) = if h >> (bits - 1) == 2 { (&self.code, 2) } else { (&self.ro, 3) };
        tree.payload(tree.depth() - (bits - 1), (h - (top << (bits - 1))) as usize)
    }

    /// A new entry into exactly the same immutable image. Neither tree is
    /// rebuilt when a register-only prefix resumes under the sparse book.
    /// Ledger calls can share the program image at a different entry.
    pub fn at_entry(&self, entry: usize) -> Option<Self> {
        (entry < self.slots).then(|| Self { entry, ..self.clone() })
    }

    pub fn roots(&self) -> [Digest; 2] {
        [self.code.root(), self.ro.root()]
    }

    /// The ledger supplies code pages and their proofs to the VM.
    pub fn code_page(&self, page: usize) -> Option<(Payload, Vec<Digest>)> {
        let leaf = *self.code.leaves.get(page)?;
        let path = (0..self.code.depth()).map(|l| self.code.levels[l as usize][(page >> l) ^ 1]).collect();
        Some((leaf, path))
    }

    /// Lean `Stmt.sparseProgDigest`. Tree depths are forced by the two byte
    /// lengths, including the single padded leaf of an empty data section.
    pub fn digest_from_roots(
        version: SbpfVersion, slots: usize, entry: usize, ro_len: usize, layout: &SbpfLayout, roots: [Digest; 2],
    ) -> Digest {
        let text = slots.div_ceil(8).max(1).next_power_of_two() as u64;
        let ro = ro_len.div_ceil(64).max(1).next_power_of_two() as u64;
        let seed = ts12([
            2 * text, version.as_u64(), slots as u64, entry as u64, ro_len as u64,
            layout.text_vaddr, layout.ro_vaddr, 6 * ro + layout.gaps as u64,
        ]);
        hash(&join(seed, hash(&join(roots[0], roots[1]))))
    }

    pub fn digest(&self, layout: &SbpfLayout) -> Digest {
        Self::digest_from_roots(self.version, self.slots, self.entry, self.ro_len, layout, self.roots())
    }
}

/// What a run opens of its program.
#[derive(Clone, Debug)]
struct SparseTables {
    /// `(heap number, parent row)` of each opened node.
    pub heads: Vec<[u64; 2]>,
    pub payloads: Vec<Payload>,
    /// `(slot, row of its leaf)` of each entry of the decoded table.
    pub entries: Vec<[u64; 2]>,
    /// The decoded cells, from the cell `dec`.
    pub cells: Vec<[u64; 2]>,
    pub start: u64,
    /// The window of read-only data: the first row, the first leaf and the bytes.
    pub ro_row: u64,
    pub first_leaf: u64,
    pub win_len: u64,
    rank: BTreeMap<usize, u64>,
}

impl SparseTables {
    /// The tables of `trace` for a decoded table that starts at `dec`, under the opcode control words `ctl`.
    pub fn new(
        image: &SparseProgramImage, input: &SbpfShardInput, trace: &SbpfExecutionTrace, ctl: &[u64], dec: u64,
    ) -> Result<Self, SbpfZkError> {
        let executed: BTreeSet<usize> = trace.pcs.iter().map(|&p| p as usize).collect();
        // An entry follows the one of the slot before; else an empty cell ends the block.
        let mut entries: Vec<Option<usize>> = Vec::with_capacity(executed.len() * 5 / 4 + 1);
        let mut rank = BTreeMap::new();
        for &pc in &executed {
            if entries.last().is_some_and(|last| *last != Some(pc.wrapping_sub(1))) {
                entries.push(None);
            }
            rank.insert(pc, entries.len() as u64);
            entries.push(Some(pc));
        }
        entries.push(None);

        let code = &input.code_slots;
        let mut leaves = BTreeSet::new();
        for &pc in &executed {
            leaves.insert(pc / 8);
            if code[pc] & 0xFF == 0x18 {
                leaves.insert((pc + 1) / 8);
            }
        }
        let window = ro_window(input, trace);
        let win: Vec<usize> = window.map_or(Vec::new(), |(lo, hi)| (lo / 64..=(hi - 1) / 64).collect());
        let mut inner = BTreeSet::from([1u64]);
        let code_leaves: Vec<u64> = leaves.iter().map(|&l| image.code_tag() + l as u64).collect();
        let ro_leaves: Vec<u64> = win.iter().map(|&l| image.ro_tag() + l as u64).collect();
        for &h in code_leaves.iter().chain(&ro_leaves) {
            let mut up = h >> 1;
            while up > 0 && inner.insert(up) {
                up >>= 1;
            }
        }
        // Parents come first, then the leaves of the code, then the window's.
        let heaps: Vec<u64> = inner.into_iter().chain(code_leaves).chain(ro_leaves).collect();
        let row: BTreeMap<u64, u64> = heaps.iter().enumerate().map(|(i, &h)| (h, i as u64)).collect();
        let heads = heaps.iter().map(|&h| [h, if h == 1 { 0 } else { row[&(h >> 1)] }]).collect::<Vec<_>>();
        let payloads = heaps.iter().map(|&h| image.payload(h)).collect();

        let mut cells = Vec::with_capacity(entries.len());
        for e in &entries {
            let Some(pc) = *e else {
                cells.push([TRAP_D, 0]);
                continue;
            };
            let raw2 = code.get(pc + 1).copied().unwrap_or(0);
            let (off, [d, imm]) = decode_slot(ctl, code[pc], raw2, pc as u64, code.len() as u64, 0);
            let to = (d >> 32) as usize;
            let next = match rank.get(&to) {
                _ if off || d == TRAP_D => d >> 32,
                Some(r) => dec + r,
                None => TRAP_CELL,
            };
            cells.push([d & 0xFFFF_FFFF | next << 32, imm]);
        }
        let win_leaf = win.first().copied().unwrap_or(0);
        Ok(Self {
            ro_row: (heads.len() - win.len()) as u64,
            first_leaf: win_leaf as u64,
            win_len: if win.is_empty() { 0 } else { (64 * win.len()).min(image.ro_len - 64 * win_leaf) as u64 },
            start: rank[&input.entry_pc],
            entries: entries
                .iter()
                .map(|e| e.map_or([0, 0], |pc| [pc as u64, row[&(image.code_tag() + pc as u64 / 8)]]))
                .collect(),
            heads,
            payloads,
            cells,
            rank,
        })
    }

    /// The advice tape: a CALLX step names the entry of its target.
    pub fn advice(&self, input: &SbpfShardInput, trace: &SbpfExecutionTrace) -> Vec<[u64; 2]> {
        let mut tape = trace.div_hints.clone();
        for (i, w) in trace.pcs.windows(2).enumerate() {
            if input.code_slots[w[0] as usize] & 0xFF == 0x8D {
                tape[i] = [self.rank[&(w[1] as usize)], 0];
            }
        }
        tape
    }

    /// The lanes the run spends on its program.
    pub fn lanes(&self) -> u64 {
        (self.heads.len() + self.entries.len()) as u64
    }
}

/// The least interval of read-only bytes that holds every one the run read, as offsets.
fn ro_window(input: &SbpfShardInput, trace: &SbpfExecutionTrace) -> Option<(usize, usize)> {
    let slices = trace.syscalls.iter().flat_map(|s| &s.accesses).filter(|a| !a.bytes.is_empty());
    let in_ro = slices.filter_map(|a| {
        let at = input.layout.ro_offset(a.vaddr, a.bytes.len() as u64, input.rodata.len())?;
        (!input.layout.in_ram(a.vaddr, a.bytes.len() as u64)).then_some((at, at + a.bytes.len()))
    });
    in_ro.chain(trace.ro_loads).reduce(|(a, b), (c, d)| (a.min(c), b.max(d)))
}

// =================================================================================================
// The statement, the arena and the proof
// =================================================================================================

/// The statement of a run (Lean `sparseRoot`). `prog_digest` is [`SparseProgramImage::digest`]; `words_digest` covers the
/// address of each touched word and its values before and after the run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SparsePublicIo {
    pub version: SbpfVersion,
    pub prog_digest: [u64; 4],
    pub init_regs_digest: [u64; 4],
    pub words_digest: [u64; 4],
    pub words: u64,
    pub exit_code: u64,
    pub cu_used: u64,
    /// [`tape_digest`] of the run's call records.
    pub calls_digest: [u64; 4],
    /// What the root is under. Zeros where the run is shown; 256 random bits where only its root is.
    pub salt: [u64; 4],
}

impl SparsePublicIo {
    pub fn settled_root(&self) -> [u64; 4] {
        let run = hash(&join(self.prog_digest, self.init_regs_digest));
        let world = hash(&join(self.words_digest, self.calls_digest));
        let open = hash(&join(hash(&join(run, world)), [DOM_SPARSE, self.exit_code, self.cu_used, self.words]));
        hash(&join(open, self.salt))
    }
}

/// Lean `touchedDigest`: the chain over `(address, before, after)`.
pub fn touched_digest(words: &[SparseBoundarySlot]) -> [u64; 4] {
    words.iter().enumerate().fold([0; 4], |d, (i, s)| hash(&join(d, [s.addr, s.pre_val, s.post_val, i as u64])))
}

/// Lean `tapeDigest`: the call records' cells, two to a block, and then their number.
pub fn tape_digest(tape: &[SbpfCallRecord]) -> [u64; 4] {
    let cells = tape_cells(tape);
    let chain = cells.chunks(2).fold([DOM_SBPF_CALLS, 0, 0, 0], |d, c| {
        let [a, b] = [c[0], c.get(1).copied().unwrap_or([0; 2])];
        hash(&join(d, [a[0], a[1], b[0], b[1]]))
    });
    hash(&join(chain, [cells.len() as u64, DOM_SBPF_CALLS, 0, 0]))
}

/// A proof of a run over the part of its program that it touches. Its shape shows how many slots, leaves and words that is.
#[derive(Clone, Debug)]
pub struct SparseRunProof {
    pub profile: BinZkProfile,
    pub public_io: SparsePublicIo,
    pub statement: SemVmStatement,
    pub zk_proof: SemVmZkProof,
}

impl SparseRunProof {
    pub fn proof_byte_len(&self) -> usize {
        self.zk_proof.to_bytes().len()
    }
}

/// Load `sbpf_zk_exec_sparse.sembook` once.
pub fn pinned_sbpf_zk_exec_sparse_program() -> Result<&'static SemVmProgram, SbpfZkError> {
    static PROG: OnceLock<SemVmProgram> = OnceLock::new();
    if let Some(p) = PROG.get() {
        return Ok(p);
    }
    let parsed = SemVmProgram::from_lean_book_bytes(SBPF_ZK_EXEC_SPARSE_SEMBOOK)?;
    Ok(PROG.get_or_init(|| parsed))
}

/// The arena of a run (Lean `sparseEntrySrc` reads its header, cells `0..=30`), and a bound of the lanes it takes.
pub(super) fn arena(
    input: &SbpfShardInput, trace: &SbpfExecutionTrace, records: &[[u64; 4]], image: &SparseProgramImage, salt: &[u64; 4],
) -> Result<(Vec<u64>, u64), SbpfZkError> {
    let mut arena = vec![0u64; 62];
    let mut table = |cells: &mut dyn Iterator<Item = u64>| {
        let at = pad_even_cell(&mut arena);
        arena.extend(cells);
        at as u64
    };
    let ctl = opcode_controls(input.version)?;
    let tab = table(&mut ctl.iter().flat_map(|&c| [c, 0]));
    let dec = table(&mut std::iter::empty());
    let open = SparseTables::new(image, input, trace, &ctl, dec)?;
    table(&mut open.cells.iter().flatten().copied());
    let pcs = table(&mut open.entries.iter().flatten().copied());
    let heads = table(&mut open.heads.iter().flatten().copied());
    // A load of the window's last bytes reads the cell after them.
    let payloads = table(&mut open.payloads.iter().flatten().copied().chain([0; 4]));
    let tape = table(&mut open.advice(input, trace).into_iter().flatten());
    let rec_base = table(&mut std::iter::empty());
    table(&mut records.iter().flat_map(|&[addr, after, prev, next]| {
        [addr, after, prev, if next == 0 { 0 } else { rec_base + 2 * next }]
    }));
    let call_cells = tape_cells(&recorded_calls(trace));
    let calls = table(&mut call_cells.iter().flatten().copied());

    let l = &input.layout;
    arena[..8].copy_from_slice(&[
        0, input.version.as_u64(), input.entry_pc as u64, input.code_slots.len() as u64, payloads, 0, input.rodata.len() as u64, tape,
    ]);
    arena[8..18].copy_from_slice(&input.initial_regs);
    let words = trace.slots.len();
    arena[18..26].copy_from_slice(&[words as u64, rec_base, (records.len() - words) as u64, dec, 0, 0, input.fuel_budget, tab]);
    arena[36..46].copy_from_slice(&[
        l.text_vaddr, l.ro_vaddr, l.gaps as u64, l.stack_len, l.heap_len, l.input_len, input.sys.stack_height, 0, calls, call_cells.len() as u64,
    ]);
    arena[46..58].copy_from_slice(&[
        pcs, open.entries.len() as u64, TRAP_D, 0, heads, open.heads.len() as u64, image.code_tag(), image.ro_tag(), open.ro_row,
        open.first_leaf, open.win_len, open.start,
    ]);
    arena[58..62].copy_from_slice(salt);
    arena.resize(arena.len() + 32, 0);

    // The entry's lanes, the opcode table's, the program's, two for each instruction, one for each record, and what the
    // syscalls and the call records need.
    let syscalls: u64 = trace.syscalls.iter().map(|s| 32 + s.accesses.iter().map(|a| a.bytes.len() as u64 / 4 + 8).sum::<u64>()).sum();
    let lanes = 3 + 256 + open.lanes() + 2 * trace.pcs.len() as u64 + (records.len() + call_cells.len()) as u64 + syscalls + 64;
    Ok((arena, lanes))
}

/// Execute the book on `input`, whose program `image` is.
pub fn execute_sparse_run(
    input: &SbpfShardInput, image: &SparseProgramImage,
) -> Result<(SbpfExecutionTrace, SparsePublicIo, SemExecution), SbpfZkError> {
    execute_under(input, image, [0; 4], |book, fuel, arena| book.execute(0, 0, 0, fuel, [0; 4], arena))
}

/// The same for a proof that says no more of the run than that it fits `room`: the root is under `salt`, and is all of the
/// statement that is not a function of `room`.
pub fn execute_padded_run(
    input: &SbpfShardInput, image: &SparseProgramImage, room: &CondSClkEnvelope, salt: [u64; 4],
) -> Result<(SbpfExecutionTrace, SparsePublicIo, SemExecution), SbpfZkError> {
    execute_under(input, image, salt, |book, _, arena| book.execute_in(room, &[], [0; 4], arena))
}

fn execute_under(
    input: &SbpfShardInput, image: &SparseProgramImage, salt: [u64; 4],
    execute: impl FnOnce(&SemVmProgram, u64, Vec<u64>) -> Result<SemExecution, SemVmError>,
) -> Result<(SbpfExecutionTrace, SparsePublicIo, SemExecution), SbpfZkError> {
    if !image.fits(input) {
        return Err(SbpfZkError::PublicIoMismatch("the image is of another program"));
    }
    let mut trace = trace_run(input)?;
    trace.prog_digest = image.digest(&input.layout);
    let records = build_shard_rmw_records(&trace.slots, &all_ram_ops(input, &trace)?, &input.layout)?;
    let (arena, fuel) = arena(input, &trace, &records, image, &salt)?;
    let io = SparsePublicIo {
        version: input.version,
        prog_digest: trace.prog_digest,
        init_regs_digest: trace.init_regs_digest,
        words_digest: touched_digest(&trace.slots),
        words: trace.slots.len() as u64,
        exit_code: trace.exit_code,
        cu_used: trace.cu_used,
        calls_digest: tape_digest(&recorded_calls(&trace)),
        salt,
    };
    let exec = execute(pinned_sbpf_zk_exec_sparse_program()?, fuel, arena)?;
    if exec.statement.outcome != SemOutcome::Ok {
        return Err(SbpfZkError::CircuitTrapped(exec.statement.outcome));
    }
    if exec.statement.settled_root != io.settled_root() {
        return Err(SbpfZkError::PublicIoMismatch("settled_root diverged from Lean specification"));
    }
    Ok((trace, io, exec))
}

/// Prove a run over the part of its program that it touches.
pub fn prove_sparse_run(
    input: &SbpfShardInput, image: &SparseProgramImage, profile: BinZkProfile, caller_entropy: [u8; 32],
) -> Result<(SparseRunProof, SbpfExecutionTrace), SbpfZkError> {
    let (trace, public_io, exec) = execute_sparse_run(input, image)?;
    let seed = derive_sbpf_seed(b"panzk-zkvm/sbpf-zk-exec-sparse/semvm/v1", input.shard_index as u64, caller_entropy)?;
    let opts = SemProveOptions::new(SemHidingPolicy::new(profile, Destination::Offchain), seed);
    let zk_proof = pinned_sbpf_zk_exec_sparse_program()?.prove(&exec, &opts)?;
    Ok((SparseRunProof { profile, public_io, statement: exec.statement, zk_proof }, trace))
}

/// Verify a proof of a run (Lean `sparseCallBook_trace_sound`). What the digests of `expected_io` cover is the caller's to check.
pub fn verify_sparse_run(expected_io: &SparsePublicIo, proof: &SparseRunProof, expected_profile: BinZkProfile) -> Result<(), SbpfZkError> {
    if proof.profile != expected_profile {
        return Err(SbpfZkError::PublicIoMismatch("security profile mismatch"));
    }
    if &proof.public_io != expected_io {
        return Err(SbpfZkError::PublicIoMismatch("public IO struct mismatch"));
    }
    let st = &proof.statement;
    if st.outcome != SemOutcome::Ok
        || (st.entry_region, st.arg0, st.arg1) != (0, 0, 0)
        || !st.args.is_empty()
        || !st.outs.is_empty()
        || st.settled_root != expected_io.settled_root()
    {
        return Err(SbpfZkError::PublicIoMismatch("SemVmStatement pins or settled_root mismatch"));
    }
    if st.fuel_limit >= SBPF_MAX_SEM_FUEL {
        return Err(SbpfZkError::PublicIoMismatch("fuel limit at or above 2^31 lanes"));
    }
    pinned_sbpf_zk_exec_sparse_program()?.verify(st, &proof.zk_proof, &SemHidingPolicy::new(expected_profile, Destination::Offchain))?;
    Ok(())
}
