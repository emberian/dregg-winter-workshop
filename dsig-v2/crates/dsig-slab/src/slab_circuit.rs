//! Universal interpreter for Lean-emitted `SLBC` v1 circuits on [`ZkSlabProver`] / [`ZkSlabVerifier`].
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
//! An operand that is not a bare witness word (a multiplication operand, a read address or a
//! read value) is materialized as one extra word defined by a linear row, so the Lean witness
//! stays `numWords` long and callers never see the extra words.
//!
//! The statement absorbed before the first challenge is the 50-byte digest of the `SLBC` bytes,
//! `pub_io` and the caller's `context`.
//!
//! Limits beyond `SlabCircuit.WF`: a table has `1 <= addrBits <= 32`.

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
const SLBC_VERSION: u32 = 1;
const STATEMENT_TAG: &[u8] = b"dsig-slab/slab-circuit/statement/v1";
const TRANSCRIPT_TAG: &[u8] = b"dsig-slab/slab-circuit/transcript/v1";
const MAX_ADDR_BITS: usize = 32;
/// Bit offsets of `a`, `b` and `c` inside one [`IntMulZkCo`] instance slot, and their widths.
const MUL_OFF: [usize; 3] = [0, 130, 260];
const MUL_BITS: [usize; 3] = [130, 130, 260];

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SlabCircuitError {
    /// The bytes are not a well-formed `SLBC` v1 circuit (`SlabCircuit.WF` included).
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

/// One [`SelfShoutZkCo`]: component `comp` of `table`, queried by `reads` (indices into
/// [`LoadedSlabCircuit::reads`]).
#[derive(Clone, Debug, PartialEq, Eq)]
struct ShoutColumn {
    table: usize,
    comp: usize,
    reads: Vec<usize>,
    log_n: usize,
}

/// A decoded, validated and lowered `SLBC` v1 circuit. The only constructor is
/// [`LoadedSlabCircuit::from_slbc_bytes`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoadedSlabCircuit {
    num_words: usize,
    pub_io_words: Vec<usize>,
    and_rows: usize,
    /// `andRows`, then one defining row per projection word.
    system: WordSystem,
    /// Word `num_words + k` of the extended witness is `projections[k]` of the Lean witness.
    projections: Vec<WordLin>,
    /// `[lhs, rhs, lo, hi]` word indices per `mulRows` entry.
    mul_slots: Vec<[usize; 4]>,
    tables: Vec<ShoutTable>,
    reads: Vec<ShoutRead>,
    columns: Vec<ShoutColumn>,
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

    fn lin(&mut self, num_words: usize) -> Result<WordLin, SlabCircuitError> {
        let constant = self.u64()?;
        let count = self.u32()?;
        let mut terms = Vec::new();
        for _ in 0..count {
            let idx = self.u32()?;
            let (tag, amt) = (self.u8()?, self.u8()?);
            if idx >= num_words {
                return Err(SlabCircuitError::Malformed("term word index out of range"));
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
}

impl LoadedSlabCircuit {
    /// Decode, validate (`SlabCircuit.WF`) and lower Lean `encodeSlabCircuitSlbc` output.
    pub fn from_slbc_bytes(bytes: &[u8]) -> Result<Self, SlabCircuitError> {
        let mut r = Reader { bytes, pos: 0 };
        if &r.take::<4>()? != SLBC_MAGIC || r.u32()? != SLBC_VERSION as usize {
            return Err(SlabCircuitError::Malformed("magic or version"));
        }
        let num_words = r.u32()?;
        let [n_pub, n_and, n_mul, n_tables, n_reads] =
            [r.u32()?, r.u32()?, r.u32()?, r.u32()?, r.u32()?];

        let mut pub_io_words = Vec::new();
        for _ in 0..n_pub {
            let idx = r.u32()?;
            if idx >= num_words {
                return Err(SlabCircuitError::Malformed("public word index out of range"));
            }
            pub_io_words.push(idx);
        }

        let mut c = Self {
            num_words,
            pub_io_words,
            and_rows: n_and,
            system: WordSystem::new(num_words),
            projections: Vec::new(),
            mul_slots: Vec::new(),
            tables: Vec::new(),
            reads: Vec::new(),
            columns: Vec::new(),
            digest50: [0; DIGEST_BYTES],
        };
        for _ in 0..n_and {
            let [a, b, lin_c] = [r.lin(num_words)?, r.lin(num_words)?, r.lin(num_words)?];
            c.system.push_lin(&a, &b, &lin_c);
        }
        for _ in 0..n_mul {
            let lins = [r.lin(num_words)?, r.lin(num_words)?, r.lin(num_words)?, r.lin(num_words)?];
            let slots = lins.map(|lin| c.slot(lin));
            c.mul_slots.push(slots);
        }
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
            c.tables.push(ShoutTable { addr_bits, tuple_words, source });
        }
        for i in 0..n_reads {
            let (table, n_vals) = (r.u32()?, r.u32()?);
            if c.tables.get(table).is_none_or(|t| t.tuple_words != n_vals) {
                return Err(SlabCircuitError::Malformed("read of unknown table or wrong arity"));
            }
            let addr_lin = r.lin(num_words)?;
            let addr = c.slot(addr_lin);
            let mut vals = Vec::new();
            for _ in 0..n_vals {
                let lin = r.lin(num_words)?;
                vals.push(c.slot(lin));
            }
            c.reads.push(ShoutRead { table, addr, vals });
            for comp in 0..n_vals {
                match c.columns.iter_mut().find(|col| col.table == table && col.comp == comp) {
                    Some(col) => col.reads.push(i),
                    None => c.columns.push(ShoutColumn { table, comp, reads: vec![i], log_n: 1 }),
                }
            }
        }
        if r.pos != bytes.len() {
            return Err(SlabCircuitError::Malformed("trailing bytes"));
        }
        for col in &mut c.columns {
            col.log_n = (col.reads.len().next_power_of_two().trailing_zeros() as usize).max(1);
        }
        c.system.validate().map_err(SlabCircuitError::WordOps)?;
        turboshake256(bytes, DOMAIN_GATE_TABLE, &mut c.digest50);
        Ok(c)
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

    fn extend(&self, witness: &[u64]) -> Vec<u64> {
        let mut ext = witness.to_vec();
        ext.extend(self.projections.iter().map(|lin| lin.eval(witness)));
        ext
    }

    /// Check `SlabCircuit.Sat pub_io witness` directly, naming the first failing constraint.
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
}
