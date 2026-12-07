//! Universal interpreter for Lean-emitted `SLBC` v1/v2 circuits on [`ZkSlabProver`] / [`ZkSlabVerifier`].
//!
//! A circuit is authored and proved about in Lean (`Dsig.Compiler.SlabCircuit`), serialized by
//! `encodeSlabCircuitSlbc`, and pinned as bytes. This module is the only Rust that turns those
//! bytes into coprocessor constraints:
//!
//! * `andRows` become one [`WordSystem`] run by [`WordAndZkCo`];
//! * `mulRows` become one [`IntMulZkCo`] batch whose `(lhs, rhs, lo, hi)` slots are pinned to
//!   witness words by [`WiringZk`], with the unused upper bits of each 130-bit operand fixed to 0;
//! * every `shoutTables` entry that is read becomes `tupleWords` [`SelfShoutZkCo`] columns (one
//!   64-bit component each) sharing the read's address bits; a `.publicTable` arena is fixed to
//!   its constants and a `.witnessSlice` arena is equated to `w (off + idx * tupleWords + j)`;
//! * `pubIoWords` are fixed to the caller's `pub_io`.
//!
//! `SLBC` v2 adds `blocks` (Lean `UniformRowBlock`): `count` instances of a template of AND rows
//! and reads whose term indices are *codes*. Code `k` names `refs[k]`, which in instance `r` is
//! witness word `off + r * stride` (`.affine off stride`) or the constant `idxBase + r`
//! (`.index`, folded into the linear form's constant through the term's shift). The descriptor
//! stores each template once; the loader expands it into the instances' rows, in the order of
//! Lean `allAndRows` / `allShoutReads` (every block's instances, instance by instance, then the
//! flat rows), so row numbers in errors are positions in those lists. A v1 circuit is exactly a
//! circuit without blocks, with the same bytes, digest and lowering as before v2 existed.
//!
//! An operand that is not a bare witness word (a multiplication operand, a read address or a
//! read value) is materialized as one extra word defined by a linear row, so the Lean witness
//! stays `numWords` long and callers never see the extra words.
//!
//! The statement absorbed before the first challenge is the 50-byte digest of the `SLBC` bytes,
//! `pub_io` and the caller's `context`.
//!
//! Limits beyond `SlabCircuit.WF`: a table has `1 <= addrBits <= 32`; every template code is
//! below `refs.length` and every `.affine` reference names a word below `numWords` in every
//! instance (Lean reads an unknown code as `0`); the unrolled circuit has fewer than `2^32`
//! linear-form terms (each linear form counted with one extra term for a possible projection row).

use dsig_binfield::BinTranscript;
use dsig_binfield::zk_ligero::BinZkProfile;
use dsig_field::keccak::{DIGEST_BYTES, DOMAIN_GATE_TABLE, turboshake256};
use dsig_field::rng::XofRng;

use crate::intmul::{IntMulError, IntMulInstance, IntMulMode, IntMulZkCo, IntMulZkProof};
use crate::layout::{Layout, LayoutError};
use crate::self_shout::{SelfShoutError, SelfShoutZkCo, SelfShoutZkProof, ShoutDigitBase};
use crate::wiring::{Wiring, WiringError, WiringZk, WiringZkProof};
use crate::word_ops::{ShiftOp, WordAndZkCo, WordAndZkProof, WordLin, WordOpsError, WordSystem};
use crate::zk::{ZkCoProver, ZkPcsMode, ZkSlabError, ZkSlabOpening, ZkSlabProver, ZkSlabVerifier};

const SLBC_MAGIC: &[u8; 4] = b"SLBC";
const SLBC_V1: usize = 1;
const SLBC_V2: usize = 2;
const WORD_OUT_OF_RANGE: &str = "term word index out of range";
const CODE_OUT_OF_RANGE: &str = "template code out of range";
const STATEMENT_TAG: &[u8] = b"dsig-slab/slab-circuit/statement/v1";
const TRANSCRIPT_TAG: &[u8] = b"dsig-slab/slab-circuit/transcript/v1";
const MAX_ADDR_BITS: usize = 32;
/// Bit offsets of `a`, `b` and `c` inside one [`IntMulZkCo`] instance slot, and their widths.
const MUL_OFF: [usize; 3] = [0, 130, 260];
const MUL_BITS: [usize; 3] = [130, 130, 260];

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SlabCircuitError {
    /// The bytes are not a well-formed `SLBC` v1/v2 circuit (`SlabCircuit.WF` included).
    Malformed(&'static str),
    /// Well-formed, but outside what this interpreter runs.
    Unsupported(&'static str),
    PubIoLength,
    WitnessLength,
    /// `witness[pubIoWords[k]] != pub_io[k]`.
    PubIoMismatch(usize),
    AndRowUnsatisfied(usize),
    MulRowUnsatisfied(usize),
    ShoutReadUnsatisfied(usize),
    /// The proof does not have this circuit's coprocessors.
    ProofShape,
    Layout(LayoutError),
    WordOps(WordOpsError),
    IntMul(IntMulError),
    Shout(SelfShoutError),
    Wiring(WiringError),
    Slab(ZkSlabError<core::convert::Infallible>),
}

fn slab_err<E>(e: ZkSlabError<E>, co: impl FnOnce(E) -> SlabCircuitError) -> SlabCircuitError {
    SlabCircuitError::Slab(match e {
        ZkSlabError::Coprocessor(inner) => return co(inner),
        ZkSlabError::TableSize => ZkSlabError::TableSize,
        ZkSlabError::ClaimShape => ZkSlabError::ClaimShape,
        ZkSlabError::Commitment => ZkSlabError::Commitment,
        ZkSlabError::ProfileMismatch => ZkSlabError::ProfileMismatch,
        ZkSlabError::PcsModeMismatch => ZkSlabError::PcsModeMismatch,
        ZkSlabError::BlindingReused => ZkSlabError::BlindingReused,
        ZkSlabError::Blinding => ZkSlabError::Blinding,
        ZkSlabError::Masks => ZkSlabError::Masks,
        ZkSlabError::Batch => ZkSlabError::Batch,
        ZkSlabError::Bit(x) => ZkSlabError::Bit(x),
        ZkSlabError::Pcs(x) => ZkSlabError::Pcs(x),
        ZkSlabError::Ligero(x) => ZkSlabError::Ligero(x),
        ZkSlabError::BaseFold(x) => ZkSlabError::BaseFold(x),
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum TableSource {
    /// Row-major `2^addr_bits * tuple_words` constants.
    Public(Vec<u64>),
    WitnessSlice(usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ShoutTable {
    addr_bits: usize,
    tuple_words: usize,
    source: TableSource,
}

impl ShoutTable {
    fn entry(&self, words: &[u64], idx: usize, j: usize) -> u64 {
        match &self.source {
            TableSource::Public(rows) => rows[idx * self.tuple_words + j],
            TableSource::WitnessSlice(off) => words[off + idx * self.tuple_words + j],
        }
    }
}

/// One read, with its operands as word indices of the extended system.
#[derive(Clone, Debug, PartialEq, Eq)]
struct ShoutRead {
    table: usize,
    addr: usize,
    vals: Vec<usize>,
}

/// A decoded read whose linear forms use witness word indices (flat) or codes (template).
#[derive(Clone, Debug, PartialEq, Eq)]
struct ReadRow {
    table: usize,
    addr: WordLin,
    vals: Vec<WordLin>,
}

impl ReadRow {
    fn cost(&self) -> usize {
        lin_cost(&self.addr) + self.vals.iter().map(lin_cost).sum::<usize>()
    }
}

/// Upper bound on the terms one linear form adds to the lowered system, projection row included.
fn lin_cost(lin: &WordLin) -> usize {
    lin.terms.len() + 1
}

/// Lean `BlockRef`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BlockRef {
    /// Witness word `off + r * stride` in instance `r`.
    Affine { off: usize, stride: usize },
    /// The constant `idx_base + r` in instance `r`.
    Index,
}

/// Lean `UniformRowBlock`, with every code below `refs.len()` and every affine instance word
/// below `numWords`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct RowBlock {
    count: usize,
    idx_base: usize,
    refs: Vec<BlockRef>,
    and_rows: Vec<[WordLin; 3]>,
    reads: Vec<ReadRow>,
}

impl RowBlock {
    /// Lean `UniformRowBlock.instLin`: instance `r` of a template linear form.
    fn inst_lin(&self, r: usize, lin: &WordLin) -> WordLin {
        let mut out = WordLin::from_const(lin.constant);
        for &(code, op) in &lin.terms {
            match self.refs[code] {
                BlockRef::Affine { off, stride } => out.terms.push((off + r * stride, op)),
                BlockRef::Index => out.constant ^= op.apply((self.idx_base + r) as u64),
            }
        }
        out
    }

    fn inst_read(&self, r: usize, rd: &ReadRow) -> ReadRow {
        ReadRow {
            table: rd.table,
            addr: self.inst_lin(r, &rd.addr),
            vals: rd.vals.iter().map(|lin| self.inst_lin(r, lin)).collect(),
        }
    }

    /// Upper bound on the terms the unrolled block adds; `None` on overflow.
    fn cost(&self) -> Option<usize> {
        let per_instance = self.and_rows.iter().flatten().map(lin_cost).sum::<usize>()
            + self.reads.iter().map(ReadRow::cost).sum::<usize>();
        self.count.checked_mul(per_instance)
    }
}

/// One [`SelfShoutZkCo`]: component `comp` of `table`, queried by `reads` (indices into
/// [`LoadedSlabCircuit::reads`]).
#[derive(Clone, Debug, PartialEq, Eq)]
struct ShoutColumn {
    table: usize,
    comp: usize,
    reads: Vec<usize>,
    log_n: usize,
}

/// A decoded, validated and lowered `SLBC` v1/v2 circuit. The only constructor is
/// [`LoadedSlabCircuit::from_slbc_bytes`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoadedSlabCircuit {
    num_words: usize,
    pub_io_words: Vec<usize>,
    /// `allAndRows.length`.
    and_rows: usize,
    /// `allAndRows` (block instances, then `andRows`), then one defining row per projection word.
    system: WordSystem,
    /// Word `num_words + k` of the extended witness is `projections[k]` of the Lean witness.
    projections: Vec<WordLin>,
    /// `[lhs, rhs, lo, hi]` word indices per `mulRows` entry.
    mul_slots: Vec<[usize; 4]>,
    tables: Vec<ShoutTable>,
    /// `allShoutReads`, lowered.
    reads: Vec<ShoutRead>,
    columns: Vec<ShoutColumn>,
    /// The v2 blocks as written (templates, not instances).
    blocks: Vec<RowBlock>,
    digest50: [u8; DIGEST_BYTES],
}

struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl Reader<'_> {
    fn take<const N: usize>(&mut self) -> Result<[u8; N], SlabCircuitError> {
        let end = self.pos.checked_add(N).filter(|&e| e <= self.bytes.len());
        let end = end.ok_or(SlabCircuitError::Malformed("truncated"))?;
        let out = self.bytes[self.pos..end].try_into().expect("slice has length N");
        self.pos = end;
        Ok(out)
    }

    fn u8(&mut self) -> Result<u8, SlabCircuitError> {
        Ok(self.take::<1>()?[0])
    }

    fn u32(&mut self) -> Result<usize, SlabCircuitError> {
        Ok(u32::from_le_bytes(self.take()?) as usize)
    }

    fn u64(&mut self) -> Result<u64, SlabCircuitError> {
        Ok(u64::from_le_bytes(self.take()?))
    }

    /// A linear form whose term indices are below `bound`, else `Malformed(out_of_range)`.
    fn lin(&mut self, bound: usize, out_of_range: &'static str) -> Result<WordLin, SlabCircuitError> {
        let constant = self.u64()?;
        let count = self.u32()?;
        let mut terms = Vec::new();
        for _ in 0..count {
            let idx = self.u32()?;
            let (tag, amt) = (self.u8()?, self.u8()?);
            if idx >= bound {
                return Err(SlabCircuitError::Malformed(out_of_range));
            }
            let op = match (tag, amt) {
                (0, 0) => ShiftOp::Id,
                (1, s) => ShiftOp::Sll(s),
                (2, s) => ShiftOp::Srl(s),
                (3, s) => ShiftOp::Sar(s),
                (4, s) => ShiftOp::Rotr32(s),
                (5, s) => ShiftOp::Rotr64(s),
                (6, s) => ShiftOp::Sll32(s),
                (7, s) => ShiftOp::Srl32(s),
                _ => return Err(SlabCircuitError::Malformed("unknown shift op")),
            };
            terms.push((idx, op));
        }
        Ok(WordLin { terms, constant })
    }

    fn and_row(&mut self, bound: usize, out_of_range: &'static str) -> Result<[WordLin; 3], SlabCircuitError> {
        Ok([self.lin(bound, out_of_range)?, self.lin(bound, out_of_range)?, self.lin(bound, out_of_range)?])
    }

    /// One read (section 5 layout) of a declared table, with `vals.length = tupleWords`.
    fn read(
        &mut self,
        tables: &[ShoutTable],
        bound: usize,
        out_of_range: &'static str,
    ) -> Result<ReadRow, SlabCircuitError> {
        let (table, n_vals) = (self.u32()?, self.u32()?);
        if tables.get(table).is_none_or(|t| t.tuple_words != n_vals) {
            return Err(SlabCircuitError::Malformed("read of unknown table or wrong arity"));
        }
        let addr = self.lin(bound, out_of_range)?;
        let vals = (0..n_vals).map(|_| self.lin(bound, out_of_range)).collect::<Result<_, _>>()?;
        Ok(ReadRow { table, addr, vals })
    }

    /// One v2 block (section 6 layout).
    fn block(&mut self, num_words: usize, tables: &[ShoutTable]) -> Result<RowBlock, SlabCircuitError> {
        let [count, idx_base, n_refs, n_and, n_reads] = [self.u32()?, self.u32()?, self.u32()?, self.u32()?, self.u32()?];
        let mut refs = Vec::new();
        for _ in 0..n_refs {
            let reference = match self.u8()? {
                0 => {
                    let (off, stride) = (self.u32()?, self.u32()?);
                    let last_word = count.checked_sub(1).map(|r| r.checked_mul(stride).and_then(|s| s.checked_add(off)));
                    if last_word.is_some_and(|word| word.is_none_or(|word| word >= num_words)) {
                        return Err(SlabCircuitError::Malformed("block reference out of range"));
                    }
                    BlockRef::Affine { off, stride }
                }
                1 => BlockRef::Index,
                _ => return Err(SlabCircuitError::Malformed("unknown block reference tag")),
            };
            refs.push(reference);
        }
        let codes = refs.len();
        let and_rows = (0..n_and).map(|_| self.and_row(codes, CODE_OUT_OF_RANGE)).collect::<Result<_, _>>()?;
        let reads = (0..n_reads).map(|_| self.read(tables, codes, CODE_OUT_OF_RANGE)).collect::<Result<_, _>>()?;
        Ok(RowBlock { count, idx_base, refs, and_rows, reads })
    }
}

impl LoadedSlabCircuit {
    /// Decode, validate (`SlabCircuit.WF`) and lower Lean `encodeSlabCircuitSlbc` output.
    pub fn from_slbc_bytes(bytes: &[u8]) -> Result<Self, SlabCircuitError> {
        let mut r = Reader { bytes, pos: 0 };
        if &r.take::<4>()? != SLBC_MAGIC {
            return Err(SlabCircuitError::Malformed("magic or version"));
        }
        let version = r.u32()?;
        if version != SLBC_V1 && version != SLBC_V2 {
            return Err(SlabCircuitError::Malformed("magic or version"));
        }
        let num_words = r.u32()?;
        let [n_pub, n_and, n_mul, n_tables, n_reads] =
            [r.u32()?, r.u32()?, r.u32()?, r.u32()?, r.u32()?];
        let n_blocks = if version == SLBC_V2 { r.u32()? } else { 0 };
        if version == SLBC_V2 && n_blocks == 0 {
            return Err(SlabCircuitError::Malformed("v2 circuit without blocks"));
        }

        let mut pub_io_words = Vec::new();
        for _ in 0..n_pub {
            let idx = r.u32()?;
            if idx >= num_words {
                return Err(SlabCircuitError::Malformed("public word index out of range"));
            }
            pub_io_words.push(idx);
        }
        let and_rows: Vec<[WordLin; 3]> =
            (0..n_and).map(|_| r.and_row(num_words, WORD_OUT_OF_RANGE)).collect::<Result<_, _>>()?;
        let mut mul_rows = Vec::new();
        for _ in 0..n_mul {
            let (bound, oob) = (num_words, WORD_OUT_OF_RANGE);
            mul_rows.push([r.lin(bound, oob)?, r.lin(bound, oob)?, r.lin(bound, oob)?, r.lin(bound, oob)?]);
        }
        let mut tables = Vec::new();
        for _ in 0..n_tables {
            let (addr_bits, tuple_words, kind) = (r.u32()?, r.u32()?, r.u8()?);
            if tuple_words == 0 {
                return Err(SlabCircuitError::Malformed("table with zero tuple words"));
            }
            if !(1..=MAX_ADDR_BITS).contains(&addr_bits) {
                return Err(SlabCircuitError::Unsupported("table address bits outside 1..=32"));
            }
            let cells = (1usize << addr_bits)
                .checked_mul(tuple_words)
                .ok_or(SlabCircuitError::Malformed("table size overflow"))?;
            let source = match kind {
                0 => {
                    if cells.checked_mul(8).is_none_or(|need| need > bytes.len() - r.pos) {
                        return Err(SlabCircuitError::Malformed("truncated"));
                    }
                    TableSource::Public((0..cells).map(|_| r.u64()).collect::<Result<_, _>>()?)
                }
                1 => {
                    let off = r.u32()?;
                    if off.checked_add(cells).is_none_or(|end| end > num_words) {
                        return Err(SlabCircuitError::Malformed("witness slice out of range"));
                    }
                    TableSource::WitnessSlice(off)
                }
                _ => return Err(SlabCircuitError::Malformed("unknown table kind")),
            };
            tables.push(ShoutTable { addr_bits, tuple_words, source });
        }
        let reads: Vec<ReadRow> =
            (0..n_reads).map(|_| r.read(&tables, num_words, WORD_OUT_OF_RANGE)).collect::<Result<_, _>>()?;
        let blocks: Vec<RowBlock> = (0..n_blocks).map(|_| r.block(num_words, &tables)).collect::<Result<_, _>>()?;
        if r.pos != bytes.len() {
            return Err(SlabCircuitError::Malformed("trailing bytes"));
        }

        // Flat sections are bounded by the input length; blocks multiply by `count`.
        let flat_cost = and_rows.iter().flatten().chain(mul_rows.iter().flatten()).map(lin_cost).sum::<usize>()
            + reads.iter().map(ReadRow::cost).sum::<usize>();
        let total_cost = blocks.iter().try_fold(flat_cost, |acc, b| b.cost().and_then(|cost| acc.checked_add(cost)));
        if total_cost.is_none_or(|cost| cost > u32::MAX as usize) {
            return Err(SlabCircuitError::Unsupported("unrolled circuit has 2^32 or more terms"));
        }

        let mut c = Self {
            num_words,
            pub_io_words,
            and_rows: 0,
            system: WordSystem::new(num_words),
            projections: Vec::new(),
            mul_slots: Vec::new(),
            tables,
            reads: Vec::new(),
            columns: Vec::new(),
            blocks: Vec::new(),
            digest50: [0; DIGEST_BYTES],
        };
        // Lean `allAndRows`: every block's instances, then `andRows`.
        for b in &blocks {
            for inst in 0..b.count {
                for [a, lin_b, lin_c] in &b.and_rows {
                    c.system.push_lin(&b.inst_lin(inst, a), &b.inst_lin(inst, lin_b), &b.inst_lin(inst, lin_c));
                }
            }
        }
        for [a, b, lin_c] in &and_rows {
            c.system.push_lin(a, b, lin_c);
        }
        c.and_rows = c.system.num_rows();
        for lins in mul_rows {
            let slots = lins.map(|lin| c.slot(lin));
            c.mul_slots.push(slots);
        }
        // Lean `allShoutReads`: every block's instances, then `shoutReads`.
        let instance_reads =
            blocks.iter().flat_map(|b| (0..b.count).flat_map(move |inst| b.reads.iter().map(move |rd| b.inst_read(inst, rd))));
        for (i, rd) in instance_reads.chain(reads).enumerate() {
            c.lower_read(i, rd);
        }
        c.blocks = blocks;
        for col in &mut c.columns {
            col.log_n = (col.reads.len().next_power_of_two().trailing_zeros() as usize).max(1);
        }
        c.system.validate().map_err(SlabCircuitError::WordOps)?;
        turboshake256(bytes, DOMAIN_GATE_TABLE, &mut c.digest50);
        Ok(c)
    }

    /// Lower read `i` of `allShoutReads` and register it with one column per tuple component.
    fn lower_read(&mut self, i: usize, rd: ReadRow) {
        let n_vals = rd.vals.len();
        let addr = self.slot(rd.addr);
        let vals = rd.vals.into_iter().map(|lin| self.slot(lin)).collect();
        self.reads.push(ShoutRead { table: rd.table, addr, vals });
        for comp in 0..n_vals {
            match self.columns.iter_mut().find(|col| col.table == rd.table && col.comp == comp) {
                Some(col) => col.reads.push(i),
                None => self.columns.push(ShoutColumn { table: rd.table, comp, reads: vec![i], log_n: 1 }),
            }
        }
    }

    /// The number of v2 blocks (`0` for a v1 circuit).
    pub fn block_count(&self) -> usize {
        self.blocks.len()
    }

    /// The word of the extended system holding `lin`: the witness word itself when `lin` is one
    /// bare word, otherwise a new projection word defined by one linear row.
    fn slot(&mut self, lin: WordLin) -> usize {
        if let (0, [(idx, ShiftOp::Id)]) = (lin.constant, lin.terms.as_slice()) {
            return *idx;
        }
        let idx = self.system.word_count;
        self.system.word_count += 1;
        let mut row_c = lin.clone();
        row_c.terms.push((idx, ShiftOp::Id));
        self.system.push_lin(&WordLin::zero(), &WordLin::zero(), &row_c);
        self.projections.push(lin);
        idx
    }

    /// `numWords`: the length of the witness the Lean circuit speaks about.
    pub fn num_words(&self) -> usize {
        self.num_words
    }

    /// `pubIoWords.length`.
    pub fn pub_io_len(&self) -> usize {
        self.pub_io_words.len()
    }

    /// `TurboSHAKE256` digest of the `SLBC` bytes, bound into every proof's statement.
    pub fn digest50(&self) -> &[u8; DIGEST_BYTES] {
        &self.digest50
    }

    /// The circuit as one bare [`WordSystem`] over its own `numWords` words, for a caller that
    /// runs it with its own word coprocessor (for example once per instance of a SIMD segment)
    /// and does the linking itself. `None` unless the circuit is only AND rows: no public words,
    /// multiplications, tables, reads or projection words, since none of those would be enforced.
    pub fn pure_and_system(&self) -> Option<&WordSystem> {
        let pure = self.pub_io_words.is_empty()
            && self.projections.is_empty()
            && self.mul_slots.is_empty()
            && self.tables.is_empty()
            && self.reads.is_empty()
            && self.system.word_count == self.num_words;
        pure.then_some(&self.system)
    }

    fn extend(&self, witness: &[u64]) -> Vec<u64> {
        let mut ext = witness.to_vec();
        ext.extend(self.projections.iter().map(|lin| lin.eval(witness)));
        ext
    }

    /// Check `SlabCircuit.Sat pub_io witness` directly, naming the first failing constraint
    /// (AND rows and reads by their position in `allAndRows` / `allShoutReads`).
    pub fn check_witness(&self, pub_io: &[u64], witness: &[u64]) -> Result<(), SlabCircuitError> {
        if pub_io.len() != self.pub_io_words.len() {
            return Err(SlabCircuitError::PubIoLength);
        }
        if witness.len() != self.num_words {
            return Err(SlabCircuitError::WitnessLength);
        }
        if let Some(k) = (0..pub_io.len()).find(|&k| witness[self.pub_io_words[k]] != pub_io[k]) {
            return Err(SlabCircuitError::PubIoMismatch(k));
        }
        let ext = self.extend(witness);
        for row in 0..self.and_rows {
            let [a, b, c] = self.system.eval_row(row, &ext);
            if (a & b) ^ c != 0 {
                return Err(SlabCircuitError::AndRowUnsatisfied(row));
            }
        }
        for (i, &[lhs, rhs, lo, hi]) in self.mul_slots.iter().enumerate() {
            let prod = u128::from(ext[lo]) | (u128::from(ext[hi]) << 64);
            if u128::from(ext[lhs]) * u128::from(ext[rhs]) != prod {
                return Err(SlabCircuitError::MulRowUnsatisfied(i));
            }
        }
        for (i, rd) in self.reads.iter().enumerate() {
            let table = &self.tables[rd.table];
            let ok = ext[rd.addr] >> table.addr_bits == 0
                && (0..rd.vals.len()).all(|j| ext[rd.vals[j]] == table.entry(witness, ext[rd.addr] as usize, j));
            if !ok {
                return Err(SlabCircuitError::ShoutReadUnsatisfied(i));
            }
        }
        Ok(())
    }

    fn mul_mode(&self) -> Option<IntMulMode> {
        let log_n = (self.mul_slots.len().next_power_of_two().trailing_zeros() as usize).max(2);
        (!self.mul_slots.is_empty()).then_some(IntMulMode::General { log_n })
    }

    fn shout_base(&self, col: &ShoutColumn) -> ShoutDigitBase {
        if self.tables[col.table].addr_bits.is_multiple_of(2) { ShoutDigitBase::Base4 } else { ShoutDigitBase::Base2 }
    }

    /// The layout, coprocessors and public wiring shared by prover and verifier.
    fn plan(&self, pub_io: &[u64]) -> Result<Plan<'_>, SlabCircuitError> {
        if pub_io.len() != self.pub_io_words.len() {
            return Err(SlabCircuitError::PubIoLength);
        }
        let names: Vec<(String, String)> =
            (0..self.columns.len()).map(|k| (format!("shout_arena_{k}"), format!("shout_queries_{k}"))).collect();
        let mut segments = vec![("words", self.system.segment_vars())];
        if let Some(mode) = self.mul_mode() {
            segments.push(("mul", mode.segment_vars()));
        }
        for (col, (arena, queries)) in self.columns.iter().zip(&names) {
            let log_k = self.tables[col.table].addr_bits;
            segments.push((arena.as_str(), SelfShoutZkCo::arena_vars(log_k, 6)));
            segments.push((queries.as_str(), SelfShoutZkCo::query_vars(log_k, col.log_n, 6, self.shout_base(col))));
        }
        let layout = Layout::new(&segments).map_err(SlabCircuitError::Layout)?;
        let word_co = WordAndZkCo::new(&layout, "words", &self.system).map_err(SlabCircuitError::WordOps)?;
        let mul_co = match self.mul_mode() {
            Some(mode) => Some(IntMulZkCo::new(&layout, "mul", mode).map_err(SlabCircuitError::IntMul)?),
            None => None,
        };
        let mut shout_cos = Vec::new();
        for (col, (arena, queries)) in self.columns.iter().zip(&names) {
            let log_k = self.tables[col.table].addr_bits;
            let co = SelfShoutZkCo::new(&layout, arena, queries, log_k, col.log_n, 6, self.shout_base(col));
            shout_cos.push(co.map_err(SlabCircuitError::Shout)?);
        }

        let word = |idx: usize, bit: usize| word_co.bit_position(&layout, idx, bit);
        let mut wiring = Wiring::default();
        for (&idx, &value) in self.pub_io_words.iter().zip(pub_io) {
            wiring.fix_word(word(idx, 0), value, 64);
        }
        if let Some(mul) = &mul_co {
            for (k, &[lhs, rhs, lo, hi]) in self.mul_slots.iter().enumerate() {
                let at = |field: usize, bit: usize| mul.bit_position(&layout, k, MUL_OFF[field], bit);
                wiring.equal_run(word(lhs, 0), at(0, 0), 64);
                wiring.equal_run(word(rhs, 0), at(1, 0), 64);
                wiring.equal_run(word(lo, 0), at(2, 0), 64);
                wiring.equal_run(word(hi, 0), at(2, 64), 64);
                for (field, used) in [(0, 64), (1, 64), (2, 128)] {
                    for bit in used..MUL_BITS[field] {
                        wiring.fix(at(field, bit), false);
                    }
                }
            }
        }
        for rd in &self.reads {
            let addr_bits = self.tables[rd.table].addr_bits;
            wiring.fix_word(word(rd.addr, addr_bits), 0, 64 - addr_bits);
        }
        for (col, co) in self.columns.iter().zip(&shout_cos) {
            let table = &self.tables[col.table];
            for k in 0..1usize << table.addr_bits {
                let arena = co.arena_bit_position(&layout, k, 0);
                match &table.source {
                    TableSource::Public(rows) => wiring.fix_word(arena, rows[k * table.tuple_words + col.comp], 64),
                    TableSource::WitnessSlice(off) => {
                        wiring.equal_run(word(off + k * table.tuple_words + col.comp, 0), arena, 64);
                    }
                }
            }
            for (i, &read) in col.reads.iter().enumerate() {
                let rd = &self.reads[read];
                for bit in 0..table.addr_bits {
                    wiring.equal(word(rd.addr, bit), co.addr_bit_position(&layout, i, bit));
                }
                wiring.equal_run(word(rd.vals[col.comp], 0), co.val_bit_position(&layout, i, 0), 64);
            }
        }
        Ok(Plan { layout, word_co, mul_co, shout_cos, wiring })
    }

    fn statement(&self, pub_io: &[u64], context: &[u8]) -> Vec<u8> {
        let mut stmt = Vec::with_capacity(STATEMENT_TAG.len() + DIGEST_BYTES + 8 + 8 * pub_io.len() + context.len());
        stmt.extend_from_slice(STATEMENT_TAG);
        stmt.extend_from_slice(&self.digest50);
        stmt.extend_from_slice(&(pub_io.len() as u32).to_le_bytes());
        for word in pub_io {
            stmt.extend_from_slice(&word.to_le_bytes());
        }
        stmt.extend_from_slice(&(context.len() as u32).to_le_bytes());
        stmt.extend_from_slice(context);
        stmt
    }
}

struct Plan<'a> {
    layout: Layout,
    word_co: WordAndZkCo<'a>,
    mul_co: Option<IntMulZkCo>,
    shout_cos: Vec<SelfShoutZkCo>,
    wiring: Wiring,
}

impl Plan<'_> {
    fn shapes(&self) -> Vec<Vec<Vec<usize>>> {
        let mut shapes = vec![ZkCoProver::mask_degrees(&self.word_co, &self.layout)];
        shapes.extend(self.mul_co.iter().map(|co| ZkCoProver::mask_degrees(co, &self.layout)));
        shapes.extend(self.shout_cos.iter().map(|co| ZkCoProver::mask_degrees(co, &self.layout)));
        shapes.push(ZkCoProver::mask_degrees(&WiringZk(&self.wiring), &self.layout));
        shapes
    }
}

/// Hiding proof that some witness satisfies a [`LoadedSlabCircuit`] for a public `pub_io`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlabCircuitProof {
    pub and_proof: WordAndZkProof,
    pub mul_proof: Option<IntMulZkProof>,
    pub shout_proofs: Vec<SelfShoutZkProof>,
    pub wiring_proof: WiringZkProof,
    pub opening: ZkSlabOpening,
}

impl SlabCircuitProof {
    pub fn byte_len(&self) -> usize {
        self.and_proof.byte_len()
            + self.mul_proof.as_ref().map_or(0, IntMulZkProof::byte_len)
            + self.shout_proofs.iter().map(SelfShoutZkProof::byte_len).sum::<usize>()
            + self.wiring_proof.byte_len()
            + self.opening.byte_len()
    }
}

/// Prove `SlabCircuit.Sat pub_io witness` for the `numWords`-word Lean witness, binding
/// `(digest50, pub_io, context)` before the first challenge. Refuses an unsatisfying witness.
pub fn prove_slab_circuit(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    witness: &[u64],
    context: &[u8],
    profile: BinZkProfile,
    mode: ZkPcsMode,
    rng: &mut XofRng,
) -> Result<SlabCircuitProof, SlabCircuitError> {
    circuit.check_witness(pub_io, witness)?;
    let plan = circuit.plan(pub_io)?;
    let layout = &plan.layout;
    let ext = circuit.extend(witness);

    let mut data = vec![0u64; layout.words()];
    plan.word_co.fill(layout, &ext, &mut data, rng);
    if let Some(mul) = &plan.mul_co {
        let mut instances: Vec<IntMulInstance> = circuit
            .mul_slots
            .iter()
            .map(|&[lhs, rhs, lo, hi]| {
                IntMulInstance::from_u64_parts(ext[lhs], ext[rhs], u128::from(ext[lo]) | (u128::from(ext[hi]) << 64))
            })
            .collect();
        instances.resize(mul.mode.count(), IntMulInstance::from_u64(0, 0));
        mul.fill(layout, &instances, &mut data, rng);
    }
    for (col, co) in circuit.columns.iter().zip(&plan.shout_cos) {
        let table = &circuit.tables[col.table];
        let entries: Vec<u64> = (0..1usize << table.addr_bits).map(|k| table.entry(witness, k, col.comp)).collect();
        let mut queries: Vec<(usize, u64)> =
            col.reads.iter().map(|&i| (ext[circuit.reads[i].addr] as usize, ext[circuit.reads[i].vals[col.comp]])).collect();
        queries.resize(1 << col.log_n, (0, entries[0]));
        co.fill_arena(layout, &entries, &mut data, rng);
        co.fill_queries(layout, &queries, &mut data, rng);
    }

    let mut t = BinTranscript::new(TRANSCRIPT_TAG);
    let statement = circuit.statement(pub_io, context);
    let mut prover =
        ZkSlabProver::commit_with_mode(layout.clone(), &data, &plan.shapes(), &statement, profile, mode, rng, &mut t)
            .map_err(SlabCircuitError::Slab)?;
    let and_proof = prover.run(&plan.word_co, rng, &mut t).map_err(|e| slab_err(e, SlabCircuitError::WordOps))?;
    let mul_proof = match &plan.mul_co {
        Some(mul) => Some(prover.run(mul, rng, &mut t).map_err(|e| slab_err(e, SlabCircuitError::IntMul))?),
        None => None,
    };
    let mut shout_proofs = Vec::with_capacity(plan.shout_cos.len());
    for co in &plan.shout_cos {
        shout_proofs.push(prover.run(co, rng, &mut t).map_err(|e| slab_err(e, SlabCircuitError::Shout))?);
    }
    let wiring_proof =
        prover.run(&WiringZk(&plan.wiring), rng, &mut t).map_err(|e| slab_err(e, SlabCircuitError::Wiring))?;
    let opening = prover.open_slab(&mut t).map_err(SlabCircuitError::Slab)?;
    Ok(SlabCircuitProof { and_proof, mul_proof, shout_proofs, wiring_proof, opening })
}

/// Verify a [`SlabCircuitProof`] against the pinned circuit, the public `pub_io` and `context`.
pub fn verify_slab_circuit(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    context: &[u8],
    profile: BinZkProfile,
    mode: ZkPcsMode,
    proof: &SlabCircuitProof,
) -> Result<(), SlabCircuitError> {
    let plan = circuit.plan(pub_io)?;
    if proof.mul_proof.is_some() != plan.mul_co.is_some() || proof.shout_proofs.len() != plan.shout_cos.len() {
        return Err(SlabCircuitError::ProofShape);
    }
    let mut t = BinTranscript::new(TRANSCRIPT_TAG);
    let statement = circuit.statement(pub_io, context);
    let mut verifier =
        ZkSlabVerifier::new_with_mode(plan.layout.clone(), &plan.shapes(), &proof.opening, &statement, profile, mode, &mut t)
            .map_err(SlabCircuitError::Slab)?;
    verifier.run(&plan.word_co, &proof.and_proof, &mut t).map_err(|e| slab_err(e, SlabCircuitError::WordOps))?;
    if let (Some(mul), Some(mul_proof)) = (&plan.mul_co, &proof.mul_proof) {
        verifier.run(mul, mul_proof, &mut t).map_err(|e| slab_err(e, SlabCircuitError::IntMul))?;
    }
    for (co, shout_proof) in plan.shout_cos.iter().zip(&proof.shout_proofs) {
        verifier.run(co, shout_proof, &mut t).map_err(|e| slab_err(e, SlabCircuitError::Shout))?;
    }
    verifier
        .run(&WiringZk(&plan.wiring), &proof.wiring_proof, &mut t)
        .map_err(|e| slab_err(e, SlabCircuitError::Wiring))?;
    verifier.finish_slab(&proof.opening, &mut t).map_err(SlabCircuitError::Slab)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lin(constant: u64, terms: &[(u32, u8, u8)]) -> Vec<u8> {
        let mut out = constant.to_le_bytes().to_vec();
        out.extend_from_slice(&(terms.len() as u32).to_le_bytes());
        for &(idx, tag, amt) in terms {
            out.extend_from_slice(&idx.to_le_bytes());
            out.extend_from_slice(&[tag, amt]);
        }
        out
    }

    fn word(idx: u32) -> Vec<u8> {
        lin(0, &[(idx, 0, 0)])
    }

    const PUBLIC_TABLE: [[u64; 2]; 4] = [[10, 11], [20, 21], [30, 31], [40, 41]];

    /// Bytes in the layout of Lean `encodeSlabCircuitSlbc` for a 13-word circuit using every
    /// coprocessor:
    /// * and row `(w0 & w1) ^ w12 = 0`;
    /// * mul row `w0 * (w1 ^ 1) = w2 + 2^64 * w3` (the right operand is a projection);
    /// * table 0: public, 2 address bits, 2-word tuples; read at `w4` giving `(w5, w6)`;
    /// * table 1: witness slice `w8..w12`, 2 address bits; read at `w4 ^ 1` giving `w7`;
    /// * public words `[w2, w5]`.
    fn kat_bytes() -> Vec<u8> {
        let mut b = b"SLBC".to_vec();
        for v in [1u32, 13, 2, 1, 1, 2, 2] {
            b.extend_from_slice(&v.to_le_bytes());
        }
        for idx in [2u32, 5] {
            b.extend_from_slice(&idx.to_le_bytes());
        }
        b.extend([word(0), word(1), word(12)].concat());
        b.extend([word(0), lin(1, &[(1, 0, 0)]), word(2), word(3)].concat());
        b.extend([2u32.to_le_bytes().as_slice(), &2u32.to_le_bytes(), &[0]].concat());
        for row in PUBLIC_TABLE {
            b.extend(row.iter().flat_map(|w| w.to_le_bytes()));
        }
        b.extend([2u32.to_le_bytes().as_slice(), &1u32.to_le_bytes(), &[1], &8u32.to_le_bytes()].concat());
        b.extend([0u32.to_le_bytes().to_vec(), 2u32.to_le_bytes().to_vec(), word(4), word(5), word(6)].concat());
        b.extend([1u32.to_le_bytes().to_vec(), 1u32.to_le_bytes().to_vec(), lin(1, &[(4, 0, 0)]), word(7)].concat());
        b
    }

    fn kat_witness() -> (Vec<u64>, Vec<u64>) {
        let (x, y) = (0xDEAD_BEEF_0123_4567u64, 0xFEED_FACE_89AB_CDEEu64);
        let prod = u128::from(x) * u128::from(y ^ 1);
        let slice = [7u64, 8, 9, 10];
        let addr = 2u64;
        let mut w = vec![x, y, prod as u64, (prod >> 64) as u64, addr, 30, 31, slice[3]];
        w.extend_from_slice(&slice);
        w.push(x & y);
        (vec![prod as u64, 30], w)
    }

    #[test]
    fn slab_circuit_loader_rejects_malformed_bytes() {
        let bytes = kat_bytes();
        let c = LoadedSlabCircuit::from_slbc_bytes(&bytes).unwrap();
        assert_eq!((c.num_words(), c.pub_io_len()), (13, 2));
        assert_eq!((c.projections.len(), c.columns.len()), (2, 3));

        let mut trailing = bytes.clone();
        trailing.push(0);
        assert_eq!(LoadedSlabCircuit::from_slbc_bytes(&trailing), Err(SlabCircuitError::Malformed("trailing bytes")));
        for cut in [0, 3, 31, 40, bytes.len() - 1] {
            assert!(LoadedSlabCircuit::from_slbc_bytes(&bytes[..cut]).is_err(), "cut at {cut}");
        }
        let mut bad_version = bytes.clone();
        bad_version[4] = 2;
        assert!(LoadedSlabCircuit::from_slbc_bytes(&bad_version).is_err());
        // The first and-row term is at byte 40 + 12: word index, then (tag, amount).
        let mut bad_index = bytes.clone();
        bad_index[52] = 13;
        assert!(LoadedSlabCircuit::from_slbc_bytes(&bad_index).is_err());
        let mut bad_op = bytes.clone();
        bad_op[56] = 9;
        assert!(LoadedSlabCircuit::from_slbc_bytes(&bad_op).is_err());
        let mut id_with_amount = bytes;
        id_with_amount[57] = 1;
        assert!(LoadedSlabCircuit::from_slbc_bytes(&id_with_amount).is_err());
    }

    #[test]
    fn slab_circuit_check_witness_names_the_failing_constraint() {
        let c = LoadedSlabCircuit::from_slbc_bytes(&kat_bytes()).unwrap();
        let (pub_io, w) = kat_witness();
        assert_eq!(c.check_witness(&pub_io, &w), Ok(()));
        let bad = |idx: usize, v: u64| {
            let mut w = w.clone();
            w[idx] = v;
            c.check_witness(&pub_io, &w)
        };
        assert_eq!(bad(12, 0), Err(SlabCircuitError::AndRowUnsatisfied(0)));
        assert_eq!(bad(3, w[3] ^ 1), Err(SlabCircuitError::MulRowUnsatisfied(0)));
        assert_eq!(bad(6, 41), Err(SlabCircuitError::ShoutReadUnsatisfied(0)));
        assert_eq!(bad(7, 9), Err(SlabCircuitError::ShoutReadUnsatisfied(1)));
        assert_eq!(bad(4, 6), Err(SlabCircuitError::ShoutReadUnsatisfied(0)));
        assert_eq!(c.check_witness(&[pub_io[0], 31], &w), Err(SlabCircuitError::PubIoMismatch(1)));
        assert_eq!(c.check_witness(&pub_io[..1], &w), Err(SlabCircuitError::PubIoLength));
    }

    #[test]
    fn slab_circuit_all_coprocessors_prove_and_verify_in_every_mode() {
        let c = LoadedSlabCircuit::from_slbc_bytes(&kat_bytes()).unwrap();
        let (pub_io, w) = kat_witness();
        for (profile, mode) in [
            (BinZkProfile::Everyday80, ZkPcsMode::Ligero),
            (BinZkProfile::Everyday80, ZkPcsMode::CosetBaseFold),
            (BinZkProfile::Standard128, ZkPcsMode::CosetBaseFold),
        ] {
            let mut rng = XofRng::from_seed([0x5C ^ profile.id(); 32]);
            let proof = prove_slab_circuit(&c, &pub_io, &w, b"ctx", profile, mode, &mut rng).unwrap();
            assert_eq!(verify_slab_circuit(&c, &pub_io, b"ctx", profile, mode, &proof), Ok(()));

            assert!(verify_slab_circuit(&c, &[pub_io[0] ^ 1, pub_io[1]], b"ctx", profile, mode, &proof).is_err());
            assert!(verify_slab_circuit(&c, &pub_io, b"other", profile, mode, &proof).is_err());
            let mut no_mul = proof.clone();
            no_mul.mul_proof = None;
            assert_eq!(
                verify_slab_circuit(&c, &pub_io, b"ctx", profile, mode, &no_mul),
                Err(SlabCircuitError::ProofShape)
            );
            let mut tampered = proof.clone();
            tampered.wiring_proof.value ^= dsig_binfield::BinExt::ONE;
            assert!(verify_slab_circuit(&c, &pub_io, b"ctx", profile, mode, &tampered).is_err());
        }
    }

    /// A proof made for a circuit that differs in one constant does not verify against the
    /// pinned circuit, and each coprocessor rejects a witness that breaks only its relation.
    #[test]
    fn slab_circuit_binds_the_circuit_and_every_relation() {
        let bytes = kat_bytes();
        let c = LoadedSlabCircuit::from_slbc_bytes(&bytes).unwrap();
        let (pub_io, w) = kat_witness();
        let (profile, mode) = (BinZkProfile::Everyday80, ZkPcsMode::CosetBaseFold);
        let mut rng = XofRng::from_seed([0x7E; 32]);

        // Relaxed circuit: the mul row's right operand constant 1 becomes 0 (byte offset of the
        // constant of the second mul operand lin).
        let mul_rhs_const = 40 + 3 * 18 + 18;
        assert_eq!(bytes[mul_rhs_const], 1);
        let mut relaxed_bytes = bytes.clone();
        relaxed_bytes[mul_rhs_const] = 0;
        let relaxed = LoadedSlabCircuit::from_slbc_bytes(&relaxed_bytes).unwrap();
        let mut w_relaxed = w.clone();
        let prod = u128::from(w[0]) * u128::from(w[1]);
        (w_relaxed[2], w_relaxed[3]) = (prod as u64, (prod >> 64) as u64);
        let forged_pub = [w_relaxed[2], pub_io[1]];
        let forged = prove_slab_circuit(&relaxed, &forged_pub, &w_relaxed, b"ctx", profile, mode, &mut rng).unwrap();
        assert!(verify_slab_circuit(&c, &forged_pub, b"ctx", profile, mode, &forged).is_err());
        assert_eq!(
            prove_slab_circuit(&c, &forged_pub, &w_relaxed, b"ctx", profile, mode, &mut rng),
            Err(SlabCircuitError::MulRowUnsatisfied(0))
        );
    }

    fn u32s(vals: &[u32]) -> Vec<u8> {
        vals.iter().flat_map(|v| v.to_le_bytes()).collect()
    }

    fn read_bytes(table: u32, addr: Vec<u8>, vals: &[Vec<u8>]) -> Vec<u8> {
        [u32s(&[table, vals.len() as u32]), addr, vals.concat()].concat()
    }

    fn affine(off: u32, stride: u32) -> Vec<u8> {
        [vec![0], u32s(&[off, stride])].concat()
    }

    fn index() -> Vec<u8> {
        vec![1]
    }

    fn block_bytes(count: u32, idx_base: u32, refs: &[Vec<u8>], ands: &[Vec<u8>], reads: &[Vec<u8>]) -> Vec<u8> {
        let lens = [count, idx_base, refs.len() as u32, ands.len() as u32, reads.len() as u32];
        [u32s(&lens), refs.concat(), ands.concat(), reads.concat()].concat()
    }

    /// An 18-word circuit with public word `w16` and one 2-bit witness-slice table over
    /// `w12..w16`, written as v1 when `blocks` is empty and as v2 otherwise.
    fn slbc(blocks: &[Vec<u8>], ands: &[Vec<u8>], reads: &[Vec<u8>]) -> Vec<u8> {
        let version = if blocks.is_empty() { 1 } else { 2 };
        let mut b = b"SLBC".to_vec();
        b.extend(u32s(&[version, 18, 1, ands.len() as u32, 0, 1, reads.len() as u32]));
        if !blocks.is_empty() {
            b.extend(u32s(&[blocks.len() as u32]));
        }
        b.extend(u32s(&[16]));
        b.extend(ands.concat());
        b.extend([u32s(&[2, 1]), vec![1], u32s(&[12])].concat());
        b.extend(reads.concat());
        b.extend(blocks.concat());
        b
    }

    /// Flat AND row `(w0 & w1) ^ w16 = 0`.
    fn flat_and() -> Vec<u8> {
        [word(0), word(1), word(16)].concat()
    }

    /// Flat read: entry `w9` of the table is `w17`.
    fn flat_read() -> Vec<u8> {
        read_bytes(0, word(9), &[word(17)])
    }

    /// Codes: `0 = w(2r)`, `1 = w(2r + 1)`, `2 = idxBase + r`, `3 = w(8 + r)`.
    fn block_refs() -> Vec<Vec<u8>> {
        vec![affine(0, 2), affine(1, 2), index(), affine(8, 1)]
    }

    /// `(w(2r) & ((4 + r) >> 1)) ^ w(2r + 1) = 0`.
    fn template_and() -> Vec<u8> {
        [word(0), lin(0, &[(2, 2, 1)]), word(1)].concat()
    }

    /// Entry `w(8 + r)` of the table is `w(2r) ^ rotr64(4 + r, 60)`.
    fn template_read() -> Vec<u8> {
        read_bytes(0, word(3), &[lin(0, &[(0, 0, 0), (2, 5, 60)])])
    }

    fn blocked_bytes() -> Vec<u8> {
        slbc(&[block_bytes(4, 4, &block_refs(), &[template_and()], &[template_read()])], &[flat_and()], &[flat_read()])
    }

    /// [`blocked_bytes`] with the four instances written out by hand as flat v1 rows.
    fn unrolled_bytes() -> Vec<u8> {
        let ands: Vec<Vec<u8>> = (0..4u32)
            .map(|r| [word(2 * r), lin(u64::from(4 + r) >> 1, &[]), word(2 * r + 1)].concat())
            .chain([flat_and()])
            .collect();
        let reads: Vec<Vec<u8>> = (0..4u32)
            .map(|r| read_bytes(0, word(8 + r), &[lin(u64::from(4 + r).rotate_right(60), &[(2 * r, 0, 0)])]))
            .chain([flat_read()])
            .collect();
        slbc(&[], &ands, &reads)
    }

    fn blocked_witness() -> (Vec<u64>, Vec<u64>) {
        let mut w = vec![0u64; 18];
        for r in 0..4 {
            let x = 0x0123_4567_89AB_CDEFu64.rotate_left(8 * r as u32) ^ r as u64;
            w[2 * r] = x;
            w[2 * r + 1] = x & ((4 + r as u64) >> 1);
            w[8 + r] = r as u64;
            w[12 + r] = x ^ (4 + r as u64).rotate_right(60);
        }
        w[16] = w[0] & w[1];
        w[17] = w[13];
        (vec![w[16]], w)
    }

    #[test]
    fn slab_circuit_v2_blocks_mean_their_unrolled_rows() {
        let blocked = LoadedSlabCircuit::from_slbc_bytes(&blocked_bytes()).unwrap();
        let unrolled = LoadedSlabCircuit::from_slbc_bytes(&unrolled_bytes()).unwrap();
        assert_eq!((blocked.block_count(), unrolled.block_count()), (1, 0));
        assert_eq!((blocked.and_rows, blocked.reads.len()), (5, 5));
        assert_eq!(blocked.system, unrolled.system);
        assert_eq!(blocked.projections, unrolled.projections);
        assert_eq!(blocked.reads, unrolled.reads);
        assert_eq!(blocked.columns, unrolled.columns);
        assert_eq!(blocked.mul_slots, unrolled.mul_slots);
        assert_eq!((&blocked.tables, &blocked.pub_io_words), (&unrolled.tables, &unrolled.pub_io_words));
        assert_ne!(blocked.digest50(), unrolled.digest50());

        let (pub_io, w) = blocked_witness();
        let tampered = |idx: usize, v: u64| {
            let mut w = w.clone();
            w[idx] = v;
            w
        };
        let w16 = w[16] ^ 4;
        let cases = [
            (pub_io.clone(), w.clone(), Ok(())),
            (pub_io.clone(), tampered(5, w[5] ^ 1), Err(SlabCircuitError::AndRowUnsatisfied(2))),
            (pub_io.clone(), tampered(7, w[7] ^ 2), Err(SlabCircuitError::AndRowUnsatisfied(3))),
            (vec![w16], tampered(16, w16), Err(SlabCircuitError::AndRowUnsatisfied(4))),
            (pub_io.clone(), tampered(14, w[14] ^ 1), Err(SlabCircuitError::ShoutReadUnsatisfied(2))),
            (pub_io.clone(), tampered(11, 2), Err(SlabCircuitError::ShoutReadUnsatisfied(3))),
            (pub_io.clone(), tampered(11, 4), Err(SlabCircuitError::ShoutReadUnsatisfied(3))),
            (pub_io.clone(), tampered(17, w[17] ^ 1), Err(SlabCircuitError::ShoutReadUnsatisfied(4))),
        ];
        for (k, (pub_io, w, expected)) in cases.into_iter().enumerate() {
            assert_eq!(blocked.check_witness(&pub_io, &w), expected, "case {k}");
            assert_eq!(unrolled.check_witness(&pub_io, &w), expected, "case {k}");
        }
    }

    #[test]
    fn slab_circuit_v2_blocks_prove_and_verify() {
        let c = LoadedSlabCircuit::from_slbc_bytes(&blocked_bytes()).unwrap();
        let unrolled = LoadedSlabCircuit::from_slbc_bytes(&unrolled_bytes()).unwrap();
        let (pub_io, w) = blocked_witness();
        let (profile, mode) = (BinZkProfile::Everyday80, ZkPcsMode::CosetBaseFold);
        let mut rng = XofRng::from_seed([0xB2; 32]);
        let proof = prove_slab_circuit(&c, &pub_io, &w, b"ctx", profile, mode, &mut rng).unwrap();
        assert_eq!(verify_slab_circuit(&c, &pub_io, b"ctx", profile, mode, &proof), Ok(()));
        assert!(verify_slab_circuit(&c, &[pub_io[0] ^ 1], b"ctx", profile, mode, &proof).is_err());
        assert!(verify_slab_circuit(&c, &pub_io, b"other", profile, mode, &proof).is_err());

        // Same constraints, different pinned bytes: the digest keeps the two statements apart.
        let flat_proof = prove_slab_circuit(&unrolled, &pub_io, &w, b"ctx", profile, mode, &mut rng).unwrap();
        assert_eq!(verify_slab_circuit(&unrolled, &pub_io, b"ctx", profile, mode, &flat_proof), Ok(()));
        assert!(verify_slab_circuit(&c, &pub_io, b"ctx", profile, mode, &flat_proof).is_err());

        let mut broken = w.clone();
        broken[14] ^= 1;
        assert_eq!(
            prove_slab_circuit(&c, &pub_io, &broken, b"ctx", profile, mode, &mut rng),
            Err(SlabCircuitError::ShoutReadUnsatisfied(2))
        );
    }

    #[test]
    fn slab_circuit_v2_loader_rejects_malformed_blocks() {
        let load = |bytes: &[u8]| LoadedSlabCircuit::from_slbc_bytes(bytes);
        let with_block = |count: u32, refs: &[Vec<u8>], and: Vec<u8>| {
            slbc(&[block_bytes(count, 4, refs, &[and], &[template_read()])], &[flat_and()], &[flat_read()])
        };
        let malformed = |m: &'static str| Err(SlabCircuitError::Malformed(m));

        let bytes = blocked_bytes();
        assert!(load(&bytes).is_ok());
        assert_eq!(load(&with_block(4, &block_refs(), template_and())), load(&bytes));

        let mut no_blocks = unrolled_bytes();
        no_blocks[4] = 2;
        no_blocks.splice(32..32, 0u32.to_le_bytes());
        assert_eq!(load(&no_blocks), malformed("v2 circuit without blocks"));
        let mut v3 = bytes.clone();
        v3[4] = 3;
        assert_eq!(load(&v3), malformed("magic or version"));
        let mut trailing = bytes.clone();
        trailing.push(0);
        assert_eq!(load(&trailing), malformed("trailing bytes"));
        let block_len = block_bytes(4, 4, &block_refs(), &[template_and()], &[template_read()]).len();
        for cut in bytes.len() - block_len..bytes.len() {
            assert_eq!(load(&bytes[..cut]), malformed("truncated"), "cut at {cut}");
        }

        let mut bad_tag = block_refs();
        bad_tag[2] = vec![2];
        assert_eq!(load(&with_block(4, &bad_tag, template_and())), malformed("unknown block reference tag"));
        let code_four = [word(0), lin(0, &[(4, 2, 1)]), word(1)].concat();
        assert_eq!(load(&with_block(4, &block_refs(), code_four)), malformed(CODE_OUT_OF_RANGE));

        for (off, stride, ok) in [(14, 1, true), (15, 1, false), (0, 5, true), (0, 6, false), (u32::MAX, u32::MAX, false)] {
            let mut refs = block_refs();
            refs[3] = affine(off, stride);
            let loaded = load(&with_block(4, &refs, template_and()));
            if ok {
                assert!(loaded.is_ok(), "affine {off} {stride}");
            } else {
                assert_eq!(loaded, malformed("block reference out of range"), "affine {off} {stride}");
            }
        }
        // No instance names any word, so no reference is out of range.
        let mut far = block_refs();
        far[0] = affine(u32::MAX, u32::MAX);
        assert_eq!(load(&with_block(0, &far, template_and())).map(|c| (c.and_rows, c.reads.len())), Ok((1, 1)));

        let fixed = vec![affine(0, 0), affine(1, 0), index(), affine(8, 0)];
        assert_eq!(
            load(&with_block(u32::MAX, &fixed, template_and())),
            Err(SlabCircuitError::Unsupported("unrolled circuit has 2^32 or more terms"))
        );
    }
}
