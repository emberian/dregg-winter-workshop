//! Universal interpreter for Lean-emitted `SLBC` v1/v2/v4 circuits on [`ZkSlabProver`] / [`ZkSlabVerifier`].
//!
//! A circuit is authored and proved about in Lean (`Dsig.Compiler.SlabCircuit`), serialized by
//! `encodeSlabCircuitSlbc`, and pinned as bytes. This module is the only Rust that turns those
//! bytes into coprocessor constraints:
//!
//! * `andRows` and v2 `UniformRowBlock` AND templates become one compact [`WordSystem`] run by
//!   [`WordAndCo`] through [`ZkSlabProver::run_hidden`] (verifier weights fold over each block
//!   template in closed form, sublinear in block `count`, with zero segment blinding rows);
//! * `mulRows` become the rows of one [`IntMulCo`] of shape [`MulShape::WORD`], which reads the
//!   words `(lhs, rhs, lo, hi)` in place in the word segment;
//! * every `shoutTables` entry that is read becomes ONE indexed [`PointerLinkCo`] whose target is
//!   an arena segment of `2^addrBits` records of `tupleWords` words (a `.publicTable` arena fixed
//!   to its constants, a `.witnessSlice` arena equated to `w (off + idx * tupleWords + j)`) and
//!   whose one host is the word segment itself: each read is a port reading its address and value
//!   words in place (enabled by a projection word fixed to `1`), through one committed one-hot
//!   pointer word per read. The address word must be below `2^addrBits` as a whole word (Lean
//!   `ShoutReadRow.Sat`), which the indexed match enforces;
//! * `pubIoWords` are fixed to the caller's `pub_io`.
//!
//! `SLBC` v4 (Lean `Dsig.Compiler.SlabSum.encodeSlbc4`) is a v2 layout whose header also counts
//! *sum rows*, written after the blocks. A sum row means
//! `(sum_k weight_k a_k b_k) mod (2^320 - 1) = (sum_j weight_j c_j) mod (2^320 - 1)`, each `a_k`,
//! `b_k`, `c_j` the low `bits` bits of the little-endian value of whole witness words (Lean
//! `SumRow.Sat`). Rows of one shape (every weight and bit count, in order: Lean `SumRow.shape`)
//! are the rows of one [`IntMulCo`] on the word segment, after the one for the 64-bit `mulRows`.
//! A v4 circuit may have no blocks and has at least one sum row; a circuit without sum rows is
//! written as v1 or v2.
//!
//! `SLBC` v2 adds `blocks` (Lean `UniformRowBlock`): `count` instances of a template of AND rows
//! and reads whose term indices are *codes*. Code `k` names `refs[k]`, which in instance `r` is
//! witness word `off + r * stride` (`.affine off stride`) or the constant `idxBase + r`
//! (`.index`, folded into the linear form's constant through the term's shift). The descriptor
//! stores each template once; the loader keeps each block's AND template compact inside
//! [`WordSystem`] (never unrolling block AND rows into flat CSR) while ordering error indices in
//! Lean `allAndRows` / `allShoutReads` order (every block's instances, instance by instance, then
//! the flat rows). A v1 circuit is exactly a circuit without blocks, with the same bytes and digest.
//!
//! An operand that is not a bare witness word (a multiplication operand, a read address or a
//! read value) is materialized as one extra word defined by a linear row, so the Lean witness
//! stays `numWords` long and callers never see the extra words.
//!
//! The statement absorbed before the first challenge is the 50-byte digest of the `SLBC` bytes,
//! `pub_io` and the caller's `context`.
//!
//! `SLCL` v1 (Lean `Dsig.Compiler.SlabCall.encode`, read by [`LoadedSlabCircuit::from_slcl_bytes`])
//! is an `SLBC` circuit followed by *call blocks*: a coprocessor tag, its parameter bytes, and
//! families of instances whose ports are affine in the instance index (instance `r` of a family
//! reads port `(off, stride)` at word `off + r * stride`). Little-endian `u32`s: `"SLCL" 1 n
//! <n SLBC bytes> blocks`, then per block `t <t tag bytes> p <p param bytes> ins outs families`
//! and per family `count` and one `(off, stride)` per input port, then per output port. The Lean
//! meaning is `Circuit.Sat`: the base circuit's `Sat` and every instance in its coprocessor's
//! `Rel`. The tags this interpreter runs ([`CallCo`]):
//!
//! * `keccak-f1600` (Lean `PanZk.Keccak.KeccakCall.keccakFCo`): 25 input and 25 output words,
//!   `out = Keccak-f[1600](in)`. All instances are the ports of one [`KeccakInPlaceCo`]
//!   ([`Variant::Keccak24`]) on the word segment: the Keccak-GKR reads the words in place and
//!   commits nothing between them.
//! * `arx` with an `ARXP` program ([`crate::arx`]) as parameters (Lean `SlabCall.arxCo`): the
//!   output words' low `w` bits are the program's value on the input words' low `w` bits, a
//!   `w`-bit register being the low `w` bits of its word. The blocks of one program (`arx` and
//!   `arx2` alike) are one [`ArxCo`], `g` the program's rank by first block (segments `arx_{g}`
//!   and, when its slot is split, `arx_{g}_b`, then the same under `arx_{g}_p{p}` for its further
//!   parts: [`ArxCo::segments`]), holding the blocks' instances in block order, of
//!   [`ArxCo::capacity`] instances, at most four power-of-two parts (padding instances are honest
//!   runs on zero inputs and are not wired), and the circuit's [`Wiring`] equates every instance's
//!   input and output slot words with the low `w` bits of their witness words. Lean
//!   `ArxBlock.sat_of_rel` turns the per-instance `Arx.Rel` these enforce into `ArxBlock.Sat`,
//!   which `SlabCall.ofArxBlock_sat` says is the call block's meaning.
//!   A program with products (`mul`, `mulhi`) also has one [`IntMulCo`] per part on the part's own
//!   segment, among the circuit's multipliers after those of its rows ([`arx_multipliers`]).
//! * `arx2` with a 32-bit `ARXP` program of an even number of inputs and outputs (Lean
//!   `SlabCall.arxCoPacked`): ports hold two values a word, value `2 k` in bits `0 .. 31` of port
//!   `k` and value `2 k + 1` in bits `32 .. 63`, so the program has `inputs / 2` input and
//!   `outputs / 2` output ports and every bit of a port word is pinned (Lean `packed_eval`: the
//!   output words' values are the program at the input words' values). Lowered as `arx`, each
//!   port wired by one 64-bit copy to its two adjacent slot words. Proved inline only: the
//!   deferred table's link ([`crate::deferred`]) is stated for `arx` ports.
//!
//! * `rvmem` with a program image as parameters (Lean `RvLift.Arx.memParams`): one instance whose input
//!   words are a run's accesses to one memory in order, three words each (address, word read, word
//!   written), and no outputs; the accesses are consistent memory from the image, at aligned cells
//!   with no byte in a segment that is not writable (Lean `RvLift.Arx.PortValid`). One
//!   [`MemPortCo`] on the word segment, with one committed word an access in the segment
//!   `rvmem_digits`. The memory's page table is the prover's and travels in the proof
//!   ([`MemPortProof::map`]), so a plan of such a circuit is made with it. Lean
//!   `RvLift.Arx.portValid_of_accepted`.
//!
//! A coprocessor new to the format is an arm of [`CallCo`], of [`CallProof`] and of the loader.
//! The digest is of the whole `SLCL` bytes. Proofs of a circuit with call proofs are `SLPC`
//! (an `SLP1` with the call proofs after the arx proofs).
//!
//! `SLRN` v1 (Lean `Dsig.Compiler.SlabCall.encodeRun`, run by [`LoadedSlabCircuit::run`]) is a
//! circuit's definitions in order, from which the prover computes the witness: `"SLRN" 1 inputs`,
//! per input its word and the index of its value among the values the prover is given, then
//! `defs` and per definition a kind word: `0 dst idx` (flat AND row `idx` gives word `dst` the
//! value `(a & b) ^ c` with `dst` read as zero), `2 dst idx` (flat AND row `idx` is the carry row
//! of `dst`: with `dst` read as zero, `dst` is the carries of `(a ^ c) + (b ^ c) + (c & 1)`, bit
//! `i` the carry out of bit `i`), `1 block instance` (the instance of that call block of the
//! `SLCL` bytes, its families and their instances counted in order, writes its output words),
//! `3 dst block instance row` and `4 dst block instance row` (as kinds `0` and `2` for template
//! row `row` of instance `instance` of uniform block `block`), `5 lo hi idx` (multiplication row
//! `idx`, on bare words `a * b = lo + 2^64 hi`, gives `lo` and `hi` the halves of the product of its
//! operand words) and `6 q r n d` (`q = n / d`, `r = n % d`, both `0` when `d = 0`: the advice
//! of Lean `Dsig.Compiler.SlabDiv.divW`, whose rows the circuit carries), `7 dst m idx midx` (flat
//! AND row `idx` is the carry row of `dst` whose carry in is `(m << 1) ^ K`, `K` its constant, and
//! flat row `midx` the mask row `m = dst & M`: bit `i` of `dst` is the majority of the operands' bit
//! `i` and the carry in, bit `i + 1` of the carry in is bit `i` of `dst & M` xor bit `i + 1` of `K`;
//! Lean `mcarry_unique`) and `8 dst m block instance row mrow` (the same for template rows `row`,
//! `mrow` of one instance of a uniform block), `9 dst idx` (flat AND row `idx` is the one-row lane
//! adder of `dst = A + B + cin` in 16-bit lanes, Lean `laddRow` / `ladd_unique`) and
//! `10 dst block instance row` (the same for a template row), `11 dst idx` (flat read `idx`, of a
//! public table, gives `dst` the first word of the entry at its address; Lean `readStep`), `12 dst idx`
//! and `13 dst block instance row` (a flat or template row with `dst` under `<< 1` on both sides, the one-row
//! adder of `dst`; Lean `sumDefines` / `sum_unique`), `14 q r hi lo d` (`q` and `r` are quotient and remainder of
//! `2^64 hi + lo` by `d`, both `0` unless `hi < d`: the advice of Lean `Dsig.Compiler.SlabDivWide.rows`).
//! Kind `15 block first count stride steps (op dst row)*` runs the given template steps
//! in order for each instance `first + k`, with destination `dst + k * stride`. Each step
//! is a block definition (3, 4, 10 or 13). A loop counts as one definition on the wire.
//! Lean `Circuit.run_eq` says the result is the witness whenever the circuit has one with those
//! input words; [`LoadedSlabCircuit::check_witness`] still decides whether it has.
//!
//! [`LoadedSlabCircuit::check_witness`] returns a verdict: the compiled Lean check of `Sat` on
//! the circuit's own bytes (`Dsig.Verifier.SlbcCheckC`, `checkSlcl_iff` / `check_iff_sat4`), after
//! the lengths and public words are compared. A refusal is [`SlabCircuitError::Unsatisfied`] with
//! the first failing constraint as Lean's locator (`locateAt` / `locateSlcl`) names it, run only
//! after the check has refused and carrying no theorem. A prover built with debug assertions runs
//! the same check before it proves, so its `prove()` returns the same location; every prover's arx
//! slot fill names an arx instance whose outputs are not its program's.
//!
//! Limits beyond `SlabCircuit.WF`: a table has `1 <= addrBits <= 32`; every template code is
//! below `refs.length` and every `.affine` reference names a word below `numWords` in every
//! instance (Lean reads an unknown code as `0`); the unrolled circuit has fewer than `2^32`
//! linear-form terms (each linear form counted with one extra term for a possible projection row).

use std::sync::{Arc, OnceLock};

use dsig_binfield::wire::{COUNT_BYTES, Reader as WireReader, Writer};
use dsig_binfield::pcs::{BinPcsParams, FiberWire};
use dsig_binfield::pcs_plan::Destination;
use dsig_binfield::{BinExt, BinTarget, BinTranscript, BinZkProfile};
use dsig_field::keccak::{DIGEST_BYTES, DOMAIN_GATE_TABLE, turboshake256};
use dsig_field::par;
use dsig_field::rng::XofRng;

use crate::arx::{ArxCo, ArxError, ArxProgram, ArxProof};
use crate::flat_lean::FlatRun;
use crate::native::wiring::WiringKey;
use crate::word_ops::SplitRows;
use crate::hidden::{Coprocessor, HiddenProof, Recorder};
use crate::intmul::{IntMulCo, IntMulError, IntMulPart, IntMulProof, LinShape, MulField, MulShape, ProdShape, SumShape, Weight, mask_vars_in};
use crate::keccak_in_place::{KeccakInPlaceCo, KeccakInPlaceError, KeccakInPlaceProof, PermHost, PermPort};
use crate::twist::mem_port::{self, MemAccess, MemImage, MemPortCo, MemPortProof, PageMap};
use dsig_keccak_gkr::Variant;
use dsig_twist::TwistError;
use crate::layout::{Axis, Layout, LayoutError, SegId};
use crate::linear_bits::{LinearBitsCo, LinearCoError};
use crate::pointer_link::{LinkHost, LinkPort, LinkTarget, PointerLinkCo, PointerLinkError, PointerLinkProof, TargetPart};
use crate::wiring::{CopyFamily, Wiring, WiringError, WiringProof};
use crate::word_ops::{
    MaskCode, ShiftOp, UniformWordBlock, WordAndCo, WordAndProof, WordBlockRef, WordLin, WordOpsError, WordSystem,
};
use crate::slab::{OpeningError, SlabError, SlabOpening, SlabProver, SlabVerifier};
use crate::zk::{ZkSlabError, ZkSlabOpening, ZkSlabProver, ZkSlabVerifier, replay_table};

pub mod machine;
pub mod recording;

const SLBC_MAGIC: &[u8; 4] = b"SLBC";
const SLBC_V1: usize = 1;
const SLBC_V2: usize = 2;
const SLBC_V4: usize = 4;
const SLCL_MAGIC: &[u8; 4] = b"SLCL";
const SLCL_V1: usize = 1;
const SLRN_MAGIC: &[u8; 4] = b"SLRN";
const SLRN_V1: usize = 1;
/// Bits `0 .. 14` of every 16-bit lane (Lean `lane16Mask`).
const LANE16_MASK: u64 = 0x7FFF_7FFF_7FFF_7FFF;
/// Bit `0` of every 16-bit lane.
const LANE16_ONES: u64 = 0x0001_0001_0001_0001;
/// The most port words (instances times ports) the call blocks of one circuit may name.
const MAX_CALL_PORT_WORDS: usize = 1 << 26;
const WORD_OUT_OF_RANGE: &str = "term word index out of range";
const CODE_OUT_OF_RANGE: &str = "template code out of range";
const STATEMENT_TAG: &[u8] = b"dsig-slab/slab-circuit/statement/v2";
/// [`STATEMENT_TAG`] padded to whole words.
const STATEMENT_TAG_WORDS: usize = STATEMENT_TAG.len().div_ceil(8);
const TRANSCRIPT_TAG: &[u8] = b"dsig-slab/slab-circuit/transcript/v1";
/// The transcript of a proof whose witness bits are tied to another proof's.
const LINKED_TRANSCRIPT_TAG: &[u8] = b"dsig-slab/slab-circuit/linked/v1";
/// The label under which a slab-circuit prover binds its generator to what it proves.
const PROVER_RNG_TAG: &[u8] = b"dsig-slab/slab-circuit/prover-rng/v1";
/// Canonical Fiat-Shamir transcript domain tag for [`LoadedSlabCircuit`] proofs.
pub const SLAB_CIRCUIT_TRANSCRIPT_TAG: &[u8] = TRANSCRIPT_TAG;
/// Maximum header-restart attempts when `ZKU1` general-position coin check aborts.
const MAX_GP_RETRIES: usize = 16;
const MAX_ADDR_BITS: usize = 32;

/// Where a witness fails ([`SlabCircuitError::Unsatisfied`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Location {
    /// AND row `i` of `allAndRows`: every block's instances (instance by instance, its template
    /// rows in order), then the flat rows.
    AndRow(usize),
    /// Multiplication row `i`, then (from the number of multiplication rows on) sum row `i - n`.
    MulRow(usize),
    /// Read `i` of `allShoutReads`: every block's instances, then the flat reads.
    ShoutRead(usize),
    /// Instance `.1` of arx block `.0`.
    Arx(usize, usize),
    /// Instance `.1` of call block `.0` (`Keccak-f` instances: block `0`, counted across every
    /// `keccak-f1600` block of the bytes).
    Call(usize, usize),
}

impl Location {
    /// The location a code of `SlbcCheckC.locateAt` / `locateSlcl` names (`0`: none).
    fn of_code(code: u64) -> Option<Self> {
        let at = code & ((1 << 56) - 1);
        let i = at as usize;
        match code >> 56 {
            1 => Some(Self::AndRow(i)),
            2 => Some(Self::MulRow(i)),
            3 => Some(Self::ShoutRead(i)),
            4 => Some(Self::Arx((at >> 32) as usize, (at & 0xffff_ffff) as usize)),
            5 => Some(Self::Call(0, i)),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SlabCircuitError {
    /// The bytes are not a well-formed `SLBC` v1/v2/v4 circuit (`SlabCircuit.WF` and `SumRow.WF`
    /// included).
    Malformed(&'static str),
    /// Well-formed, but outside what this interpreter runs.
    Unsupported(&'static str),
    PubIoLength,
    WitnessLength,
    /// `witness[pubIoWords[k]] != pub_io[k]`.
    PubIoMismatch(usize),
    /// The witness does not satisfy the circuit: the compiled Lean check refused it
    /// ([`LoadedSlabCircuit::check_witness`]), or a prover's slot fill found an arx instance whose
    /// outputs are not its program's. `at` is where: the first failing constraint as Lean's
    /// `SlbcCheckC.locateAt` / `locateSlcl` name it, or the fill's instance. It is output for a
    /// developer and never part of the verdict.
    Unsatisfied { at: Option<Location> },
    Keccak(KeccakInPlaceError),
    /// The memory call's coprocessor ([`MemPortCo`]).
    Memory(TwistError),
    /// The proof does not have this circuit's coprocessors.
    ProofShape,
    Layout(LayoutError),
    WordOps(WordOpsError),
    IntMul(IntMulError),
    Shout(PointerLinkError),
    Arx(ArxError),
    Wiring(WiringError),
    /// The equations of a linked proof ([`prove_slab_circuit_linked`]).
    Linear(LinearCoError),
    Slab(ZkSlabError<core::convert::Infallible>),
    /// The transparent prover's commitment, claims or plan ([`prove_slab_circuit_transparent`]).
    Transparent(SlabError<core::convert::Infallible>),
    /// The transparent opening ([`verify_slab_circuit_transparent`]).
    Opening(OpeningError),
    /// The transparent verifier's sequence (`Dsig.Verifier.FlatC.verify`) refused the
    /// proof: a receiver's check, a claim read or the claim batch.
    Refused,
}

/// A transparent coprocessor's error, or its slab error.
fn tr_err<E>(e: SlabError<E>, co: impl FnOnce(E) -> SlabCircuitError) -> SlabCircuitError {
    SlabCircuitError::Transparent(match e {
        SlabError::Coprocessor(inner) => return co(inner),
        SlabError::TableSize => SlabError::TableSize,
        SlabError::Padding(x) => SlabError::Padding(x),
        SlabError::ClaimShape => SlabError::ClaimShape,
        SlabError::Pcs(x) => SlabError::Pcs(x),
        SlabError::Batch(x) => SlabError::Batch(x),
        SlabError::Commitment => SlabError::Commitment,
    })
}

fn slab_err<E>(e: ZkSlabError<E>, co: impl FnOnce(E) -> SlabCircuitError) -> SlabCircuitError {
    SlabCircuitError::Slab(match e {
        ZkSlabError::Coprocessor(inner) => return co(inner),
        ZkSlabError::TableSize => ZkSlabError::TableSize,
        ZkSlabError::ClaimShape => ZkSlabError::ClaimShape,
        ZkSlabError::Commitment => ZkSlabError::Commitment,
        ZkSlabError::ProfileMismatch => ZkSlabError::ProfileMismatch,
        ZkSlabError::Masks => ZkSlabError::Masks,
        ZkSlabError::Batch => ZkSlabError::Batch,
        ZkSlabError::Padding(x) => ZkSlabError::Padding(x),
        ZkSlabError::GeneralPosition => ZkSlabError::GeneralPosition,
        ZkSlabError::Pcs(x) => ZkSlabError::Pcs(x),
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
                BlockRef::Index => out.constant ^= op.apply((self.idx_base as u64).wrapping_add(r as u64)),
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

    /// Convert this block's AND-row template into a compact [`UniformWordBlock`] without unrolling.
    fn to_word_block(&self) -> UniformWordBlock {
        let refs = self
            .refs
            .iter()
            .map(|&rf| match rf {
                BlockRef::Affine { off, stride } => WordBlockRef::Affine { off, stride },
                BlockRef::Index => WordBlockRef::Index,
            })
            .collect();
        let mut blk = UniformWordBlock::new(self.count, self.idx_base, refs);
        for [a, b, c] in &self.and_rows {
            blk.push_lin(a, b, c);
        }
        blk
    }

    /// Upper bound on the terms the unrolled block adds; `None` on overflow.
    fn cost(&self) -> Option<usize> {
        let per_instance = self.and_rows.iter().flatten().map(lin_cost).sum::<usize>()
            + self.reads.iter().map(ReadRow::cost).sum::<usize>();
        self.count.checked_mul(per_instance)
    }
}

/// One indexed [`PointerLinkCo`] serving `table`, read by `reads` (indices into
/// [`LoadedSlabCircuit::reads`]): one port per read on the word segment.
#[derive(Clone, Debug, PartialEq, Eq)]
struct ShoutTableBatch {
    table: usize,
    reads: Vec<usize>,
}

impl ShoutTableBatch {
    /// Word variables of the pointer segment's one lane: one pointer word per read.
    fn port_vars(&self) -> usize {
        self.reads.len().max(1).next_power_of_two().trailing_zeros() as usize
    }
}

impl ShoutTable {
    /// Word variables of an arena record: `tuple_words` words rounded up to a power of two.
    fn record_word_vars(&self) -> usize {
        self.tuple_words.next_power_of_two().trailing_zeros() as usize
    }

    /// Variables of the arena segment: `2^addr_bits` records.
    fn arena_vars(&self) -> usize {
        self.addr_bits + self.record_word_vars() + 6
    }

    /// Bit position of component `comp` of entry `k` of the arena segment `seg`.
    fn arena_bit(&self, layout: &Layout, seg: SegId, k: usize, comp: usize) -> usize {
        layout.position(seg, ((k << self.record_word_vars()) | comp) << 6)
    }
}

/// The fewest instances of an arx family (inside one part of its coprocessor) whose ports are
/// wired as [`CopyFamily`] descriptors, which the wiring receiver sums in closed form; a smaller
/// family is one copy record per instance and port piece, summed in stretches. Counted on slot
/// 482,658,308's bank step (`tests/wiring_census.rs`, base): with descriptors from four instances
/// the receiver's products per evaluation fall from 4.05 M to 1.11 M and its record visits from
/// 6.20 M to 1.06 M.
const ARX_FAMILY_MIN: usize = 4;

/// The port copies of `n` instances of one family, each piece of every port given by its ends
/// `[src, src_step, dst, dst_step, len]` (instance `k` copies `len` bits from `src + k src_step`
/// to `dst + k dst_step`), as [`CopyFamily`] descriptors: each piece in units of 32 bits (up to 32 bits a piece) or 64
/// on either side, its slot side stepping by a power of two of units, consecutive pieces in one
/// descriptor while they land in consecutive slot units. `None` when a piece is not of that shape
/// (the caller wires the family copy by copy).
fn port_families(n: usize, ends: &[[usize; 5]]) -> Option<Vec<CopyFamily>> {
    // The unit a run of `len` bits fills: 32 bits up to 32, else 64; both sides of a slot's ports
    // then count in the slot's units, so consecutive ports are consecutive units.
    let unit = |pos: usize, len: usize| {
        let g = if len <= 32 { 5 } else { 6 };
        (pos & ((1 << g) - 1) == 0 && len <= 1 << g).then_some(g)
    };
    let mut out: Vec<CopyFamily> = Vec::new();
    for &[src, src_step, dst, dst_step, len] in ends {
        let (gs, gd) = (unit(src, len)?, unit(dst, len)?);
        let dst_step = if n > 1 { dst_step } else { 1 << gd };
        if src_step & ((1 << gs) - 1) != 0 || !dst_step.is_power_of_two() || dst_step < 1 << gd {
            return None;
        }
        let pq = (dst_step >> gd).trailing_zeros() as usize;
        let (port, du) = ((src >> gs, src_step >> gs), dst >> gd);
        match out.last_mut() {
            Some(f) if (f.w, f.gs, f.gd, f.pq) == (len, gs, gd, pq) && f.d0 + f.ports.len() == du => f.ports.push(port),
            _ => out.push(CopyFamily { n, w: len, gs, gd, ports: vec![port], d0: du, pq }),
        }
    }
    Some(out)
}

/// One arx call block (Lean `Dsig.Compiler.SlabArx.ArxBlock`): a program and, per instance, the
/// witness words of its inputs and of its outputs.

#[derive(Clone, Debug, PartialEq, Eq)]
struct SlabArxBlock {
    program: ArxProgram,
    /// Per instance its input and output port words.
    instances: Vec<(Vec<usize>, Vec<usize>)>,
    /// The block's families as written: the instance count and, per port (inputs, then
    /// outputs), `(off, stride)`: instance `r` of the family reads word `off + r stride`.
    /// `instances` is their expansion in order.
    families: Vec<(usize, Vec<(usize, usize)>)>,
    /// Tag `arx2` (Lean `SlabCall.arxCoPacked`, `w = 32`): port `k` holds the program's values
    /// `2 k` (bits `0 .. 31`) and `2 k + 1` (bits `32 .. 63`), every bit pinned. Tag `arx`: port
    /// `k` is value `k` in the low `w` bits of its word, the bits above free.
    packed: bool,
}

/// The arx blocks of one program among the circuits proved under one commitment (one circuit,
/// or every member of a batch): one [`ArxCo`] proves all their instances, the blocks' in order
/// (circuits in order, blocks in order), so a proof pays the coprocessor's per-program cost (slot
/// weights, the positions sum-check, its claims) once per program, not once per block.
struct ArxGroup<'c> {
    program: &'c ArxProgram,
    /// `(circuit, block)`: block `block` of `circuits[circuit]`, in order.
    blocks: Vec<(usize, usize)>,
    instances: usize,
}

/// The arx blocks of `circuits` grouped by program (equal `ARXP` bytes), groups in order of
/// first block.
fn arx_groups<'c>(circuits: &[&'c LoadedSlabCircuit]) -> Vec<ArxGroup<'c>> {
    let mut groups: Vec<ArxGroup<'c>> = Vec::new();
    // Keep wire order in the vector. A batch of one program needs no index.
    let mut ids = std::collections::HashMap::new();
    for (c, circuit) in circuits.iter().enumerate() {
        for (k, b) in circuit.arx.iter().enumerate() {
            let bytes = b.program.bytes();
            let id = if groups.first().is_none_or(|g| g.program.bytes() == bytes) {
                0
            } else {
                *ids.entry(bytes).or_insert(groups.len())
            };
            if id == groups.len() {
                groups.push(ArxGroup { program: &b.program, blocks: Vec::new(), instances: 0 });
            }
            groups[id].blocks.push((c, k));
            groups[id].instances += b.instances.len();
        }
    }
    groups
}

/// The segments of `groups`' coprocessors, `{prefix}arx_{g}` for group `g`.
fn arx_segments(groups: &[ArxGroup<'_>], prefix: &str) -> Vec<(String, usize)> {
    groups
        .iter()
        .enumerate()
        .flat_map(|(g, group)| ArxCo::segments(group.program, &format!("{prefix}arx_{g}"), group.capacity()))
        .collect()
}

/// The mask segments of the multipliers of `groups`' programs with products: per part of the
/// group's coprocessor one [`IntMulCo`] on the part's own segment ([`arx_multipliers`]), masked in
/// `{prefix}arxmul_{g}_{p}`.
fn arx_mul_segments<E: MulField>(groups: &[ArxGroup<'_>], prefix: &str) -> Vec<(String, usize)> {
    let word = SumShape::from(MulShape::WORD);
    groups
        .iter()
        .enumerate()
        .filter(|(_, group)| !group.program.mul_pairs().is_empty())
        .flat_map(|(g, group)| {
            let parts = ArxCo::segments(group.program, "", group.capacity()).len();
            let vars = mask_vars_in::<E>([&word]);
            (0..parts).map(move |p| (format!("{prefix}arxmul_{g}_{p}"), vars))
        })
        .collect()
}

/// The multipliers of `arx_cos`' programs with products, in group and part order. An [`ArxCo`]
/// leaves the registers of `mul` and `mulhi` free; these prove `x * y = lo + 2^64 hi` for every
/// product pair of every instance, in place on the part's segment ([`ArxCo::mul_templates`]).
fn arx_multipliers<E: MulField>(arx_cos: &[ArxCo<'_>], layout: &Layout, prefix: &str) -> Result<Vec<IntMulCo<E>>, SlabCircuitError> {
    let mut out = Vec::new();
    for (g, co) in arx_cos.iter().enumerate() {
        for (p, (seg, template, stride, count)) in co.mul_templates().into_iter().enumerate() {
            let mask = format!("{prefix}arxmul_{g}_{p}");
            let mul = IntMulCo::strided(layout, &layout.segment(seg).name, &mask, MulShape::WORD.into(), template, 0, stride, count);
            out.push(mul.map_err(SlabCircuitError::IntMul)?);
        }
    }
    Ok(out)
}

/// Whether an arx program of `circuits` has products, which only the circuit's own proof
/// ([`LoadedSlabCircuit::build_plan`]) carries multipliers for.
fn has_arx_products(circuits: &[&LoadedSlabCircuit]) -> bool {
    circuits.iter().flat_map(|c| &c.arx).any(|b| !b.program.mul_pairs().is_empty())
}

/// One [`ArxCo`] per group of `circuits`' arx blocks on `layout`'s `{prefix}arx_{g}` segments,
/// with every port of every instance equated in `wiring` with its witness word of the circuit's
/// word segment (`word_cos[c]`), when there is one.
fn lower_arx<'c, E: MulField>(
    circuits: &[&'c LoadedSlabCircuit],
    word_cos: &[&WordAndCo<'_, E>],
    layout: &Layout,
    prefix: &str,
    mut wiring: Option<&mut Wiring>,
) -> Result<Vec<ArxCo<'c>>, SlabCircuitError> {
    let groups = arx_groups(circuits);
    let mut arx_cos = Vec::with_capacity(groups.len());
    let (mut copies, mut families) = (0usize, 0usize);
    for (g, group) in groups.iter().enumerate() {
        let co = ArxCo::in_layout(group.program, layout, &format!("{prefix}arx_{g}"), group.capacity())
            .map_err(SlabCircuitError::Arx)?;
        let Some(wiring) = wiring.as_deref_mut() else {
            arx_cos.push(co);
            continue;
        };
        // The group's blocks hold its instances in order: a block's instance `i` is instance
        // `first + i` of the coprocessor, `first` the instances of the blocks before.
        let mut first = 0;
        for &(c, k) in &group.blocks {
            let (b, word_co) = (&circuits[c].arx[k], word_cos[c]);
            // Every port of every instance equals its values in the slot: an `arx` port's low
            // `width` bits are one slot word; an `arx2` port's two halves are two slot words, one
            // 64-bit run when the two are adjacent in the slot (they are in a split slot, whose
            // ports are committed in order). A family's instances inside one part of the
            // coprocessor are [`CopyFamily`] descriptors (the witness words step by each port's
            // stride and the slot words by the instance's slot), which the wiring receiver sums in
            // closed form; a family of fewer than ARX_FAMILY_MIN is one copy per instance and run.
            let pieces = port_pieces(b, &co, layout);
            for (count, ports) in &b.families {
                for part in &co.parts {
                    let (lo, hi) = (first.max(part.first), (first + count).min(part.first + part.instances));
                    if lo >= hi {
                        continue;
                    }
                    // Inside one part both ends of a run step with the instance: the port's
                    // words by its stride, the slot's by its sub-slot. Each run's ends are found
                    // once; a family of at least ARX_FAMILY_MIN instances is wired as descriptors,
                    // a smaller one copy by copy.
                    let co = &co;
                    let ends: Vec<[usize; 5]> = ports
                        .iter()
                        .zip(&pieces)
                        .flat_map(|(&(off, stride), runs)| {
                            runs.iter().map(move |&(bit, slot, len)| {
                                let src = word_co.bit_position(layout, off + (lo - first) * stride, bit);
                                let dst = co.word_position(layout, lo, slot, 0);
                                let dst_step = if hi - lo > 1 { co.word_position(layout, lo + 1, slot, 0) - dst } else { 0 };
                                [src, stride << 6, dst, dst_step, len]
                            })
                        })
                        .collect();
                    if hi - lo >= ARX_FAMILY_MIN
                        && let Some(fams) = port_families(hi - lo, &ends)
                    {
                        families += fams.len();
                        wiring.families.extend(fams);
                        continue;
                    }
                    for k in 0..hi - lo {
                        for &[src, src_step, dst, dst_step, len] in &ends {
                            wiring.equal_run(src + k * src_step, dst + k * dst_step, len);
                        }
                    }
                    copies += (hi - lo) * ends.len();
                }
                first += count;
            }
        }
        arx_cos.push(co);
    }
    if wiring.is_some() && crate::slab::trace_enabled() {
        let written: usize = groups.iter().flat_map(|g| &g.blocks).map(|&(c, k)| circuits[c].arx[k].families.len()).sum();
        eprintln!("[slab] arx wiring: {} groups, {written} families, {copies} port copies, {families} copy families", groups.len());
    }
    Ok(arx_cos)
}

/// Write every group's slots in `arx_cos` from the circuits' witnesses (`witnesses[c]` of
/// `circuits[c]`); padding instances are runs on zero inputs. This is also the witness's check of
/// its arx instances in every prover, with or without its witness check: each
/// slot holds the program run on the instance's input words, and its outputs must be the
/// instance's output port words; the first block (circuit by circuit) with an instance that does
/// not hold, and its first such instance, is the location of [`SlabCircuitError::Unsatisfied`].
fn fill_arx_slots(
    circuits: &[&LoadedSlabCircuit],
    witnesses: &[&[u64]],
    arx_cos: &[ArxCo<'_>],
    layout: &Layout,
    data: &mut [u64],
) -> Result<(), SlabCircuitError> {
    let mut failing: Vec<Vec<Option<usize>>> = circuits.iter().map(|c| vec![None; c.arx.len()]).collect();
    for (group, co) in arx_groups(circuits).iter().zip(arx_cos) {
        // The group's instances in block order, read in parallel: `firsts[j]` the first instance
        // of block `j`.
        let firsts: Vec<usize> = group
            .blocks
            .iter()
            .scan(0usize, |n, &(c, k)| {
                let first = *n;
                *n += circuits[c].arx[k].instances.len();
                Some(first)
            })
            .collect();
        let inputs = par::map_range(group.capacity(), 1 << 10, |i| {
            if i >= group.instances {
                return vec![0; group.program.inputs];
            }
            let j = firsts.partition_point(|&f| f <= i) - 1;
            let (c, k) = group.blocks[j];
            circuits[c].arx[k].inputs_of(witnesses[c], i - firsts[j])
        });
        co.fill(layout, &inputs, data);
        let table: &[u64] = data;
        for (&(c, k), &first) in group.blocks.iter().zip(&firsts) {
            let b = &circuits[c].arx[k];
            failing[c][k] = first_failing(b.instances.len(), 1 << 8, |i| b.slot_holds(witnesses[c], co, layout, table, first + i, i));
        }
    }
    for f in &failing {
        if let Some((k, i)) = f.iter().enumerate().find_map(|(k, i)| i.map(|i| (k, i))) {
            return Err(SlabCircuitError::Unsatisfied { at: Some(Location::Arx(k, i)) });
        }
    }
    Ok(())
}

/// Every group's [`crate::gpu::ArxRun`] of `arx_cos` (the device's [`fill_arx_slots`]): each
/// instance's input values and output port values as codes `2 word + half` of the table words
/// from `witness_at`, where its circuit's witness lies (the start of the word segment,
/// [`WordAndCo::fill`]), so the device reads the witness from the resident table (`u32::MAX` for a
/// padding instance's zero inputs); `None` when a program does not fit the kernel or the table is
/// too long for the codes.
#[cfg(feature = "vulkan")]
fn arx_device_runs(
    circuits: &[&LoadedSlabCircuit],
    witnesses: &[&[u64]],
    arx_cos: &[ArxCo<'_>],
    layout: &Layout,
    witness_at: usize,
) -> Option<Vec<crate::gpu::ArxRun>> {
    if circuits.len() != 1 || witness_at + witnesses[0].len() >= 1 << 31 {
        return None;
    }
    let mut runs = Vec::with_capacity(arx_cos.len());
    for (group, co) in arx_groups(circuits).iter().zip(arx_cos) {
        let (program, parts) = co.device_run(layout)?;
        let firsts: Vec<usize> = group
            .blocks
            .iter()
            .scan(0usize, |n, &(c, k)| {
                let first = *n;
                *n += circuits[c].arx[k].instances.len();
                Some(first)
            })
            .collect();
        let (ni, no) = (group.program.inputs, group.program.outputs.len());
        let codes = |side: usize, n: usize| -> Vec<u32> {
            let per: Vec<Vec<u32>> = par::map_range(co.instances, 1 << 10, |i| {
                if i >= group.instances {
                    return vec![u32::MAX; n];
                }
                let j = firsts.partition_point(|&f| f <= i) - 1;
                let (c, k) = group.blocks[j];
                let b = &circuits[c].arx[k];
                let ports = if side == 0 { &b.instances[i - firsts[j]].0 } else { &b.instances[i - firsts[j]].1 };
                if b.packed {
                    (0..n).map(|v| (2 * (witness_at + ports[v / 2]) + v % 2) as u32).collect()
                } else {
                    (0..n).map(|v| (2 * (witness_at + ports[v])) as u32).collect()
                }
            });
            per.concat()
        };
        runs.push(crate::gpu::ArxRun {
            program,
            codes_in: codes(0, ni),
            codes_out: codes(1, no),
            parts,
            instances: co.instances,
            live: group.instances,
        });
    }
    Some(runs)
}

/// The table words of every ARX coprocessor's sub-slot segments, sorted: the device writes them
/// (`arx_run.comp`), so the resident table's upload leaves them out and zeroes them there.
#[cfg(feature = "vulkan")]
fn arx_slot_words(arx_cos: &[ArxCo<'_>], layout: &Layout) -> Vec<(usize, usize)> {
    let mut words: Vec<(usize, usize)> = arx_cos.iter().flat_map(|co| co.segment_words(layout)).collect();
    words.sort_unstable();
    words
}

/// The first block (circuit by circuit) with an instance the device marked failing in `fails`
/// (a bit an instance of each group, [`crate::gpu::arx_runs`]), and that instance.
#[cfg(feature = "vulkan")]
fn arx_failures(circuits: &[&LoadedSlabCircuit], fails: &[Vec<u32>]) -> Result<(), SlabCircuitError> {
    let mut failing: Vec<Vec<Option<usize>>> = circuits.iter().map(|c| vec![None; c.arx.len()]).collect();
    for (group, bits) in arx_groups(circuits).iter().zip(fails) {
        let mut first = 0usize;
        for &(c, k) in &group.blocks {
            let len = circuits[c].arx[k].instances.len();
            failing[c][k] = (first..first + len).find(|&i| bits[i / 32] >> (i % 32) & 1 == 1).map(|i| i - first);
            first += len;
        }
    }
    for f in &failing {
        if let Some((k, i)) = f.iter().enumerate().find_map(|(k, i)| i.map(|i| (k, i))) {
            return Err(SlabCircuitError::Unsatisfied { at: Some(Location::Arx(k, i)) });
        }
    }
    Ok(())
}

impl ArxGroup<'_> {
    /// Instances of the group's [`ArxCo`] in the circuit's own proof ([`ArxCo::capacity`]): at
    /// most four power-of-two parts, at most an eighth more than the group's instances.
    fn capacity(&self) -> usize {
        ArxCo::capacity(self.program, self.instances)
    }
}

impl SlabArxBlock {
    fn mask(&self) -> u64 {
        if self.program.width == 64 { u64::MAX } else { (1u64 << self.program.width) - 1 }
    }

    /// The program's input values of `instance`, read off its input port words.
    fn inputs_of(&self, words: &[u64], instance: usize) -> Vec<u64> {
        let ins = &self.instances[instance].0;
        if self.packed {
            ins.iter().flat_map(|&i| [words[i] & 0xffff_ffff, words[i] >> 32]).collect()
        } else {
            ins.iter().map(|&i| words[i] & self.mask()).collect()
        }
    }

    /// Read a port word directly from the program outputs, packing pairs for arx2.
    fn output_word(&self, port: usize, value: impl Fn(usize) -> u64) -> u64 {
        if self.packed { value(2 * port) | (value(2 * port + 1) << 32) } else { value(port) }
    }

    /// Whether the output ports carry the values written into the slot by `ArxCo::fill`.
    fn slot_holds(&self, words: &[u64], co: &ArxCo<'_>, layout: &Layout, table: &[u64], at: usize, instance: usize) -> bool {
        let value = |q| {
            let bit = co.word_position(layout, at, co.output_word(q), 0);
            (table[bit / 64] >> (bit % 64)) & self.mask()
        };
        let mask = if self.packed { u64::MAX } else { self.mask() };
        self.instances[instance].1.iter().enumerate().all(|(port, &o)| words[o] & mask == self.output_word(port, value))
    }

    /// Run `calls` on their input words. Keep one output vector per group and complete
    /// all reads before writing any port, including when the last group is short.
    fn run_all(&self, words: &mut [u64], calls: &[usize]) {
        const LANES: usize = 8;
        let input: &[u64] = words;
        let ports = self.program.outputs.len() >> usize::from(self.packed);
        let outs: Vec<Vec<u64>> = par::map_range(calls.len().div_ceil(LANES), 4, |g| {
            let part = &calls[g * LANES..((g + 1) * LANES).min(calls.len())];
            let mut out = Vec::with_capacity(part.len() * ports);
            if part.len() < LANES / 2 {
                for &i in part {
                    let regs = self.program.eval(&self.inputs_of(input, i));
                    out.extend((0..ports).map(|p| self.output_word(p, |q| regs[self.program.outputs[q]])));
                }
                return out;
            }
            let mut lanes = vec![[0u64; LANES]; self.program.inputs];
            for (l, &i) in part.iter().enumerate() {
                for (p, &word) in self.instances[i].0.iter().enumerate() {
                    if self.packed {
                        lanes[2 * p][l] = input[word] & 0xffff_ffff;
                        lanes[2 * p + 1][l] = input[word] >> 32;
                    } else {
                        lanes[p][l] = input[word] & self.mask();
                    }
                }
            }
            let values = self.program.outputs_of_lanes(&lanes);
            for l in 0..part.len() {
                out.extend((0..ports).map(|p| self.output_word(p, |q| values[q][l])));
            }
            out
        });
        let destinations = calls.iter().flat_map(|&i| &self.instances[i].1);
        for (&o, &v) in destinations.zip(outs.iter().flatten()) {
            words[o] = v;
        }
    }
}

/// A set of word indices.
struct WordSet(Vec<u64>);

impl WordSet {
    fn new(words: usize) -> Self {
        Self(vec![0; words.div_ceil(64)])
    }

    fn insert_all(&mut self, words: &[usize]) {
        words.iter().for_each(|&w| self.0[w / 64] |= 1 << (w % 64));
    }

    fn remove_all(&mut self, words: &[usize]) {
        words.iter().for_each(|&w| self.0[w / 64] &= !(1 << (w % 64)));
    }

    fn meets(&self, words: &[usize]) -> bool {
        words.iter().any(|&w| self.0[w / 64] >> (w % 64) & 1 == 1)
    }
}

/// Per port of `b` (inputs, then outputs), the runs `(bit, slot word, len)` that wire it: bits
/// `bit .. bit + len` of the port's witness word equal the first `len` bits of that slot word of
/// the instance in `co`. An `arx` port is one run of `width` bits; an `arx2` port is its two
/// 32-bit halves, one 64-bit run when the second half's slot word follows the first's in every
/// part of `co`.
fn port_pieces(b: &SlabArxBlock, co: &ArxCo<'_>, layout: &Layout) -> Vec<Vec<(usize, usize, usize)>> {
    let p = &b.program;
    let slot_word = |v: usize| if v < p.inputs { v } else { co.output_word(v - p.inputs) };
    let ports = if b.packed { (p.inputs + p.outputs.len()) / 2 } else { p.inputs + p.outputs.len() };
    (0..ports)
        .map(|j| {
            if !b.packed {
                return vec![(0, slot_word(j), p.width)];
            }
            // Port `j` holds values `2 j`, `2 j + 1` of its side (inputs, or outputs).
            let v = if 2 * j < p.inputs { 2 * j } else { p.inputs + 2 * (j - p.inputs / 2) };
            let (s0, s1) = (slot_word(v), slot_word(v + 1));
            let adjacent = co.parts.iter().all(|part| {
                co.word_position(layout, part.first, s1, 0) == co.word_position(layout, part.first, s0, 0) + 32
            });
            if adjacent { vec![(0, s0, 64)] } else { vec![(0, s0, 32), (32, s1, 32)] }
        })
        .collect()
}

/// The word `s` with `(a ^ s << 1) & (b ^ s << 1) = c ^ s << 1 ^ s`: bit `i + 1` of `s` is fixed by bit `i`
/// (Lean `sumWord`).
fn sum_from_row(a: u64, b: u64, c: u64) -> u64 {
    let (mut s, mut below) = (0, 0);
    for i in 0..64 {
        let bit = |x: u64| x >> i & 1;
        below ^= ((bit(a) ^ below) & (bit(b) ^ below)) ^ bit(c);
        s |= below << i;
    }
    s
}

/// `dst` of a one-row lane adder from its sides read with `dst` zero: `a = sll16(B, 1)`,
/// `b = sll16(A, 1)`, `c = sll16(A ^ B, 1) ^ A ^ B ^ cin`, `cin` at lanes' first bits. Bits 0..14
/// of each lane of `A` and `B` are the shifted sides; `c ^ a ^ b = A ^ B ^ cin` gives each lane's
/// top bits and its carry in; the lanes then add without crossing (each sum at most `0xFFFF`).
fn lane_add_from_row(a: u64, b: u64, c: u64) -> u64 {
    const TOP: u64 = !LANE16_MASK;
    let (a_low, b_low) = ((b >> 1) & LANE16_MASK, (a >> 1) & LANE16_MASK);
    let d = c ^ a ^ b;
    let cin = (d ^ a_low ^ b_low) & LANE16_ONES;
    (a_low + b_low + cin) ^ (d & TOP)
}

/// The carries of `x + y` whose carry into bit `i + 1` is bit `i` of the carries where `mask` is
/// set, xor bit `i + 1` of `k`, and into bit `0` bit `0` of `k` (Lean `SlabCall.mcWord`).
fn masked_carries(x: u64, y: u64, mask: u64, k: u64) -> u64 {
    let mut c = 0u64;
    let mut l = k & 1;
    for i in 0..64 {
        let (xi, yi) = ((x >> i) & 1, (y >> i) & 1);
        let ci = (xi & yi) | (xi & l) | (yi & l);
        c |= ci << i;
        if i < 63 {
            l = (ci & (mask >> i) & 1) ^ ((k >> (i + 1)) & 1);
        }
    }
    c
}

/// The instances of one called coprocessor of an `SLCL` circuit (Lean `SlabCall.CallBlock`),
/// lowered. Arx call blocks are [`SlabArxBlock`]s.
#[derive(Clone, Debug, PartialEq, Eq)]
enum CallBlock {
    /// `keccak-f1600`: per instance its 25 input and 25 output words.
    KeccakF(Vec<PermPort>),
    /// `rvmem`: the image and the accesses' words, in order. At most one a circuit.
    Mem(MemImage, Vec<MemAccess>),
}

/// Where the instances of one call block of the `SLCL` bytes went: `count` ports of the merged
/// Keccak block from `start`, arx block `.0`, or the memory call (which has no outputs to run).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CallIndex {
    KeccakF { start: usize, count: usize },
    Arx(usize),
    Mem,
}

/// A called coprocessor of a plan.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CallCo {
    KeccakF(KeccakInPlaceCo),
    Mem(MemPortCo),
}

impl CallCo {
    fn hidden_shape(&self, layout: &Layout) -> crate::hidden::HiddenShape {
        match self {
            CallCo::KeccakF(co) => co.hidden_shape(layout),
            CallCo::Mem(co) => co.hidden_shape(layout),
        }
    }
}

/// The hiding proof of one [`CallCo`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CallProof {
    KeccakF(HiddenProof<KeccakInPlaceProof>),
    Mem(HiddenProof<MemPortProof>),
}

/// The transparent proof of one [`CallCo`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CallTransparentProof {
    KeccakF(KeccakInPlaceProof),
    Mem(MemPortProof),
}

impl CallTransparentProof {
    pub fn byte_len(&self) -> usize {
        1 + match self {
            CallTransparentProof::KeccakF(p) => p.byte_len(),
            CallTransparentProof::Mem(p) => p.byte_len(),
        }
    }

    /// The proof in its own wire form, then a kind byte.
    fn to_bytes(&self) -> Vec<u8> {
        let (mut bytes, kind) = match self {
            CallTransparentProof::KeccakF(p) => (p.to_bytes(), 0),
            CallTransparentProof::Mem(p) => (p.to_bytes(), 1),
        };
        bytes.push(kind);
        bytes
    }

    fn from_bytes(bytes: &[u8]) -> Option<Self> {
        match bytes.split_last()? {
            (0, p) => KeccakInPlaceProof::from_bytes(p).map(Self::KeccakF),
            (1, p) => MemPortProof::from_bytes(p).map(Self::Mem),
            _ => None,
        }
    }

    fn page_map(&self) -> Option<&PageMap> {
        match self {
            CallTransparentProof::KeccakF(_) => None,
            CallTransparentProof::Mem(p) => Some(p.map()),
        }
    }
}

impl CallProof {
    pub fn byte_len(&self) -> usize {
        match self {
            CallProof::KeccakF(p) => p.inner().byte_len() + p.added_bytes(),
            CallProof::Mem(p) => p.inner().byte_len() + p.added_bytes(),
        }
    }

    fn page_map(&self) -> Option<&PageMap> {
        match self {
            CallProof::KeccakF(_) => None,
            CallProof::Mem(p) => Some(p.inner().map()),
        }
    }

    /// A kind byte, then the hidden proof.
    fn write(&self, w: &mut Writer) {
        match self {
            CallProof::KeccakF(p) => {
                w.flag(0);
                p.write_with(w, &p.inner().to_bytes());
            }
            CallProof::Mem(p) => {
                w.flag(1);
                p.write_with(w, &p.inner().to_bytes());
            }
        }
    }

    fn read(r: &mut WireReader<'_>) -> Option<Self> {
        match r.flag()? {
            0 => Some(CallProof::KeccakF(HiddenProof::read_with(r, KeccakInPlaceProof::from_bytes)?)),
            1 => Some(CallProof::Mem(HiddenProof::read_with(r, MemPortProof::from_bytes)?)),
            _ => None,
        }
    }
}

/// A decoded, validated and lowered `SLBC` circuit, with call blocks when read by
/// [`LoadedSlabCircuit::from_slcl_bytes`]. The constructors are that and
/// [`LoadedSlabCircuit::from_slbc_bytes`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoadedSlabCircuit {
    num_words: usize,
    pub_io_words: Vec<usize>,
    /// `allAndRows.length`.
    and_rows: usize,
    /// Compact v2 block AND templates + flat `andRows` + one defining flat row per projection word.
    system: WordSystem,
    /// Word `num_words + k` of the extended witness is `projections[k]` of the Lean witness.
    projections: Vec<WordLin>,
    /// `[lhs, rhs, lo, hi]` word indices per `mulRows` entry.
    mul_slots: Vec<[usize; 4]>,
    /// The v4 sum rows grouped by shape, in order of each shape's first row: per shape, the
    /// [`SumShape::row_words`] word indices of each of its rows, in the order of [`SumShape::runs`].
    sum_rows: Vec<(SumShape, Vec<u32>)>,
    /// For each sum row in file order, the index of its shape in `sum_rows`.
    sum_order: Vec<usize>,
    tables: Vec<ShoutTable>,
    /// `allShoutReads`, lowered.
    reads: Vec<ShoutRead>,
    /// One indexed pointer link per read table.
    shout_batches: Vec<ShoutTableBatch>,
    /// A projection word fixed to `1`, every read port's enable (when there are reads).
    one: Option<usize>,
    /// SLRN names blocks in file order. Only nonempty AND templates with instances enter the system.
    raw_to_system_block: Vec<Option<usize>>,
    /// Flat rows that SLRN can address, excluding projections, and the start of the flat reads.
    flat_rows: usize,
    block_reads: usize,
    /// The arx call blocks (none for an `SLBC` circuit).
    arx: Vec<SlabArxBlock>,
    /// The `SLCL` call blocks other than arx ones.
    calls: Vec<CallBlock>,
    /// Per call block of the `SLCL` bytes, in order, where its instances are.
    call_index: Vec<CallIndex>,
    digest50: [u8; DIGEST_BYTES],
    /// The `SLBC` or `SLCL` bytes the circuit was read from: what the compiled Lean check reads
    /// ([`Self::lean_check`]).
    source: Vec<u8>,
    keys: ReceiverKeys,
}

/// What a verifier computes of a circuit alone, kept with it: its split word rows with their
/// receiver's program, and per challenge field (`GF(2^320)`, or another) the wiring's key of its
/// transparent proofs, with the value each public word fixes there ([`WiringKey::program`]'s
/// numbering). All are functions of the circuit's other fields, so two circuits with those equal
/// are equal.
#[derive(Clone, Default)]
struct ReceiverKeys {
    rows: OnceLock<Arc<SplitRows>>,
    wiring: [OnceLock<Arc<(Arc<WiringKey>, Vec<usize>)>>; 2],
}

impl core::fmt::Debug for ReceiverKeys {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("ReceiverKeys")
    }
}

impl PartialEq for ReceiverKeys {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for ReceiverKeys {}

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
                // `rsm`: `[0x80, rot, ash, k, start, lenm1]` (Lean `SlabShiftOp.bytes`).
                (0x80, rot) => {
                    let (ash, k, start, lenm1) = (self.u8()?, self.u8()?, self.u8()?, self.u8()?);
                    if rot >= 64 || ash >= 64 || k >= 7 || start >= 64 || lenm1 >= 64 {
                        return Err(SlabCircuitError::Malformed("rsm field out of range"));
                    }
                    ShiftOp::Rsm { rot, ash, mask: MaskCode { k, start, lenm1 } }
                }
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

    /// A weight: five little-endian `u64` words.
    fn weight(&mut self) -> Result<Weight, SlabCircuitError> {
        Ok([self.u64()?, self.u64()?, self.u64()?, self.u64()?, self.u64()?])
    }

    /// A run (Lean `encodeRun`): `bits`, the word count, the word indices. Lean `BitRun.WF`: at
    /// least one bit, exactly `bits.div_ceil(64)` words, each below `num_words`.
    fn run(&mut self, num_words: usize, words: &mut Vec<u32>) -> Result<usize, SlabCircuitError> {
        let (bits, n) = (self.u32()?, self.u32()?);
        if bits == 0 || n != bits.div_ceil(64) {
            return Err(SlabCircuitError::Malformed("sum row run with a wrong word count"));
        }
        if n.checked_mul(4).is_none_or(|need| need > self.bytes.len() - self.pos) {
            return Err(SlabCircuitError::Malformed("truncated"));
        }
        for _ in 0..n {
            let idx = self.u32()?;
            if idx >= num_words {
                return Err(SlabCircuitError::Malformed(WORD_OUT_OF_RANGE));
            }
            words.push(idx as u32);
        }
        Ok(bits)
    }

    /// One sum row (Lean `encodeSumRow`): its shape and its word indices in the order of
    /// [`SumShape::runs`]. A row has at least one product and one linear term.
    fn sum_row(&mut self, num_words: usize) -> Result<(SumShape, Vec<u32>), SlabCircuitError> {
        let mut words = Vec::new();
        let n_prods = self.u32()?;
        let mut prods = Vec::new();
        for _ in 0..n_prods {
            let weight = self.weight()?;
            let a_bits = self.run(num_words, &mut words)?;
            let b_bits = self.run(num_words, &mut words)?;
            prods.push(ProdShape { weight, a_bits, b_bits });
        }
        let n_lins = self.u32()?;
        let mut lins = Vec::new();
        for _ in 0..n_lins {
            let weight = self.weight()?;
            let bits = self.run(num_words, &mut words)?;
            lins.push(LinShape { weight, bits });
        }
        if prods.is_empty() || lins.is_empty() {
            return Err(SlabCircuitError::Malformed("sum row without a product or a linear term"));
        }
        Ok((SumShape { prods, lins }, words))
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
        Self::from_slbc_vec(bytes.to_vec())
    }

    /// [`Self::from_slbc_bytes`] of bytes the circuit keeps ([`Self::source_bytes`]).
    pub fn from_slbc_vec(source: Vec<u8>) -> Result<Self, SlabCircuitError> {
        let bytes = &source[..];
        let mut r = Reader { bytes, pos: 0 };
        if &r.take::<4>()? != SLBC_MAGIC {
            return Err(SlabCircuitError::Malformed("magic or version"));
        }
        let version = r.u32()?;
        if ![SLBC_V1, SLBC_V2, SLBC_V4].contains(&version) {
            return Err(SlabCircuitError::Malformed("magic or version"));
        }
        let num_words = r.u32()?;
        let [n_pub, n_and, n_mul, n_tables, n_reads] =
            [r.u32()?, r.u32()?, r.u32()?, r.u32()?, r.u32()?];
        let n_blocks = if version >= SLBC_V2 { r.u32()? } else { 0 };
        let n_sums = if version == SLBC_V4 { r.u32()? } else { 0 };
        if version == SLBC_V4 && n_sums == 0 {
            return Err(SlabCircuitError::Malformed("v4 circuit without sum rows"));
        }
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
        // Each row reads at least its two counts; every count below is bounded by what it reads.
        let mut sum_rows: Vec<(SumShape, Vec<u32>)> = Vec::new();
        let mut sum_order = Vec::new();
        let mut shape_ids = std::collections::HashMap::new();
        for _ in 0..n_sums {
            let (shape, words) = r.sum_row(num_words)?;
            let k = if sum_rows.is_empty() {
                sum_rows.push((shape, words));
                sum_order.push(0);
                continue;
            } else if sum_rows[0].0 == shape {
                0
            } else {
                *shape_ids.entry(shape).or_insert_with_key(|s| {
                    sum_rows.push((s.clone(), Vec::new()));
                    sum_rows.len() - 1
                })
            };
            sum_rows[k].1.extend(words);
            sum_order.push(k);
        }
        drop(shape_ids);
        if r.pos != bytes.len() {
            return Err(SlabCircuitError::Malformed("trailing bytes"));
        }

        // Flat sections are bounded by the input length; blocks multiply by `count`.
        let flat_cost = and_rows.iter().flatten().chain(mul_rows.iter().flatten()).map(lin_cost).sum::<usize>()
            + reads.iter().map(ReadRow::cost).sum::<usize>()
            + sum_rows.iter().map(|(_, words)| words.len()).sum::<usize>();
        let total_cost = blocks.iter().try_fold(flat_cost, |acc, b| b.cost().and_then(|cost| acc.checked_add(cost)));
        if total_cost.is_none_or(|cost| cost > u32::MAX as usize) {
            return Err(SlabCircuitError::Unsupported("unrolled circuit has 2^32 or more terms"));
        }

        // The flat rows and the projections of the sides below ([`Self::slot`]) are most of a large circuit.
        let sides = || mul_rows.iter().flatten().chain(reads.iter().flat_map(|rd| core::iter::once(&rd.addr).chain(&rd.vals)));
        let and_terms: usize = and_rows.iter().flatten().map(|lin| lin.terms.len()).sum();
        let system = WordSystem::with_capacity(num_words, n_and + sides().count(), and_terms + sides().map(lin_cost).sum::<usize>());
        let mut c = Self {
            num_words,
            pub_io_words,
            and_rows: 0,
            system,
            projections: Vec::new(),
            mul_slots: Vec::new(),
            sum_rows,
            sum_order,
            tables,
            reads: Vec::new(),
            shout_batches: Vec::new(),
            one: None,
            raw_to_system_block: Vec::with_capacity(n_blocks),
            flat_rows: n_and,
            block_reads: 0,
            arx: Vec::new(),
            calls: Vec::new(),
            call_index: Vec::new(),
            digest50: [0; DIGEST_BYTES],
            source: Vec::new(),
            keys: ReceiverKeys::default(),
        };
        // Keep v2 block AND templates compact inside `WordSystem` (zero unrolling of block AND rows).
        for b in &blocks {
            let index = (!b.and_rows.is_empty() && b.count > 0).then(|| {
                let index = c.system.blocks.len();
                c.system.push_block(b.to_word_block());
                index
            });
            c.raw_to_system_block.push(index);
        }
        for [a, b, lin_c] in and_rows {
            c.system.push_lin(&a, &b, &lin_c);
        }
        c.and_rows = c.system.num_rows();
        for lins in mul_rows {
            let slots = lins.map(|lin| c.slot(lin));
            c.mul_slots.push(slots);
        }
        // Lean `allShoutReads`: every block's instances, then `shoutReads`.
        let instance_reads =
            blocks.iter().flat_map(|b| (0..b.count).flat_map(move |inst| b.reads.iter().map(move |rd| b.inst_read(inst, rd))));
        let mut batch_by_table = vec![None; c.tables.len()];
        for (i, rd) in instance_reads.chain(reads).enumerate() {
            c.lower_read(i, rd, &mut batch_by_table)?;
        }
        c.block_reads = c.reads.len() - n_reads;
        if !c.reads.is_empty() {
            c.one = Some(c.slot(WordLin::from_const(1)));
        }
        c.system.validate().map_err(SlabCircuitError::WordOps)?;
        turboshake256(bytes, DOMAIN_GATE_TABLE, &mut c.digest50);
        c.source = source;
        Ok(c)
    }

    /// Decode and validate `SLCL` v1 bytes (Lean `Dsig.Compiler.SlabCall.encode`): an `SLBC`
    /// circuit and its call blocks (module docs). Every instance names one word below `numWords`
    /// per port, the port counts are the coprocessor's, and an unknown tag is refused.
    pub fn from_slcl_bytes(bytes: &[u8]) -> Result<Self, SlabCircuitError> {
        let mut r = Reader { bytes, pos: 0 };
        if &r.take::<4>()? != SLCL_MAGIC || r.u32()? != SLCL_V1 {
            return Err(SlabCircuitError::Malformed("magic or version"));
        }
        let part = |r: &mut Reader<'_>| -> Result<std::ops::Range<usize>, SlabCircuitError> {
            let n = r.u32()?;
            let end = r.pos.checked_add(n).filter(|&e| e <= bytes.len()).ok_or(SlabCircuitError::Malformed("truncated"))?;
            let range = r.pos..end;
            r.pos = end;
            Ok(range)
        };
        let slbc = part(&mut r)?;
        let mut c = Self::from_slbc_bytes(&bytes[slbc])?;
        let n_blocks = r.u32()?;
        check_wire_count(n_blocks, "too many call blocks for wire format")?;
        let mut port_words = 0usize;
        for _ in 0..n_blocks {
            let tag = part(&mut r)?;
            let params = part(&mut r)?;
            let (ins, outs, n_families) = (r.u32()?, r.u32()?, r.u32()?);
            let per = ins + outs;
            let mut instances = Vec::new();
            let mut families = Vec::new();
            for _ in 0..n_families {
                let count = r.u32()?;
                if per.checked_mul(8).is_none_or(|need| need > bytes.len() - r.pos) {
                    return Err(SlabCircuitError::Malformed("truncated"));
                }
                let ports = (0..per).map(|_| Ok((r.u32()?, r.u32()?))).collect::<Result<Vec<_>, SlabCircuitError>>()?;
                if count == 0 {
                    continue;
                }
                port_words = count.checked_mul(per).and_then(|n| n.checked_add(port_words)).unwrap_or(usize::MAX);
                if port_words > MAX_CALL_PORT_WORDS {
                    return Err(SlabCircuitError::Unsupported("too many call port words"));
                }
                // Ports are affine and non-decreasing in the instance, so the last instance bounds all.
                let in_range = |&(off, stride): &(usize, usize)| {
                    stride.checked_mul(count - 1).and_then(|x| x.checked_add(off)).is_some_and(|w| w < c.num_words)
                };
                if !ports.iter().all(in_range) {
                    return Err(SlabCircuitError::Malformed("call word index out of range"));
                }
                for i in 0..count {
                    let mut words: Vec<usize> = ports.iter().map(|&(off, stride)| off + i * stride).collect();
                    let outputs = words.split_off(ins);
                    instances.push((words, outputs));
                }
                families.push((count, ports));
            }
            match &bytes[tag] {
                b"keccak-f1600" => {
                    if !params.is_empty() || ins != crate::keccak_in_place::STATE_WORDS || outs != ins {
                        return Err(SlabCircuitError::Malformed("keccak-f1600 takes 25 words to 25 words and no parameters"));
                    }
                    let count = instances.len();
                    let ports = instances.into_iter().map(|(in_words, out_words)| PermPort { in_words, out_words });
                    let merged = c.calls.iter_mut().find_map(|b| match b {
                        CallBlock::KeccakF(all) => Some(all),
                        CallBlock::Mem(..) => None,
                    });
                    match merged {
                        Some(all) => {
                            c.call_index.push(CallIndex::KeccakF { start: all.len(), count });
                            all.extend(ports);
                        }
                        None => {
                            c.call_index.push(CallIndex::KeccakF { start: 0, count });
                            c.calls.push(CallBlock::KeccakF(ports.collect()));
                        }
                    }
                }
                tag @ (b"arx" | b"arx2") => {
                    let program = ArxProgram::from_bytes(&bytes[params]).map_err(SlabCircuitError::Arx)?;
                    let packed = tag == b"arx2";
                    let (n_in, n_out) = (program.inputs, program.outputs.len());
                    let ports_ok = if packed {
                        program.width == 32 && n_in % 2 == 0 && n_out % 2 == 0 && ins == n_in / 2 && outs == n_out / 2
                    } else {
                        ins == n_in && outs == n_out
                    };
                    if !ports_ok {
                        return Err(SlabCircuitError::Malformed("arx port counts are not the program's"));
                    }
                    check_wire_count(c.arx.len() + 1, "too many arx blocks for wire format")?;
                    c.call_index.push(CallIndex::Arx(c.arx.len()));
                    c.arx.push(SlabArxBlock { program, instances, families, packed });
                }
                b"rvmem" => {
                    let image = MemImage::from_params(&bytes[params]).ok_or(SlabCircuitError::Malformed("rvmem takes an image"))?;
                    if ins == 0 || ins % 3 != 0 || outs != 0 || instances.len() != 1 {
                        return Err(SlabCircuitError::Malformed("rvmem is one instance of three words an access and no outputs"));
                    }
                    if c.memory_call().is_some() {
                        return Err(SlabCircuitError::Unsupported("a circuit has one rvmem call"));
                    }
                    let accesses = instances[0].0.chunks_exact(3).map(|w| MemAccess { key: w[0], read: w[1], written: w[2] });
                    c.call_index.push(CallIndex::Mem);
                    c.calls.push(CallBlock::Mem(image, accesses.collect()));
                }
                _ => return Err(SlabCircuitError::Unsupported("unknown coprocessor tag")),
            }
        }
        c.calls.retain(|b| match b {
            CallBlock::KeccakF(ports) => !ports.is_empty(),
            CallBlock::Mem(..) => true,
        });
        if r.pos != bytes.len() {
            return Err(SlabCircuitError::Malformed("trailing bytes"));
        }
        turboshake256(bytes, DOMAIN_GATE_TABLE, &mut c.digest50);
        c.source = bytes.to_vec();
        Ok(c)
    }

    /// Compute the witness from the input values by running the definitions of `slrn` (`SLRN` v1,
    /// module docs) in order. Input `k` of the file takes `values[source_k]`. The result is not
    /// checked here: [`Self::check_witness`] decides whether it satisfies the circuit.
    pub fn run(&self, slrn: &[u8], values: &[u64]) -> Result<Vec<u64>, SlabCircuitError> {
        let flat_rows = self.flat_rows;
        let run_block = |block: usize| {
            self.raw_to_system_block.get(block).copied().flatten()
                .and_then(|k| self.system.blocks.get(k))
                .ok_or(SlabCircuitError::Malformed("run block out of range"))
        };
        let mut r = Reader { bytes: slrn, pos: 0 };
        if &r.take::<4>()? != SLRN_MAGIC || r.u32()? != SLRN_V1 {
            return Err(SlabCircuitError::Malformed("magic or version"));
        }
        let mut w = vec![0u64; self.num_words];
        for _ in 0..r.u32()? {
            let (word, source) = (r.u32()?, r.u32()?);
            if word >= self.num_words || source >= values.len() {
                return Err(SlabCircuitError::Malformed("run input out of range"));
            }
            w[word] = values[source];
        }
        let mut left = r.u32()?;
        // The arx calls of a run of definitions that no other of the run reads or writes for.
        let (mut calls, mut written) = (Vec::new(), WordSet::new(self.num_words));
        while left > 0 {
            left -= 1;
            match r.u32()? {
                kind @ (0 | 2) => {
                    let (dst, idx) = (r.u32()?, r.u32()?);
                    if dst >= self.num_words || idx >= flat_rows {
                        return Err(SlabCircuitError::Malformed("run definition out of range"));
                    }
                    w[dst] = 0;
                    let [a, b, c] = self.system.eval_flat_row(idx, &w);
                    w[dst] = if kind == 0 {
                        (a & b) ^ c
                    } else {
                        let (x, y) = (a ^ c, b ^ c);
                        let sum = x.wrapping_add(y).wrapping_add(c & 1);
                        (x & y) | ((x ^ y) & !sum)
                    };
                }
                kind @ (3 | 4) => {
                    let (dst, block, instance, row) = (r.u32()?, r.u32()?, r.u32()?, r.u32()?);
                    let blk = run_block(block)?;
                    if dst >= self.num_words || instance >= blk.count || row >= blk.template_rows() {
                        return Err(SlabCircuitError::Malformed("run block definition out of range"));
                    }
                    w[dst] = 0;
                    let [a, b, c] = blk.eval_instance_row(instance, row, &w);
                    w[dst] = if kind == 3 {
                        (a & b) ^ c
                    } else {
                        let (x, y) = (a ^ c, b ^ c);
                        let sum = x.wrapping_add(y).wrapping_add(c & 1);
                        (x & y) | ((x ^ y) & !sum)
                    };
                }
                kind @ (12 | 13) => {
                    let dst = r.u32()?;
                    if dst >= self.num_words {
                        return Err(SlabCircuitError::Malformed("run definition out of range"));
                    }
                    w[dst] = 0;
                    let [a, b, c] = if kind == 12 {
                        let idx = r.u32()?;
                        if idx >= flat_rows {
                            return Err(SlabCircuitError::Malformed("run definition out of range"));
                        }
                        self.system.eval_flat_row(idx, &w)
                    } else {
                        let (block, instance, row) = (r.u32()?, r.u32()?, r.u32()?);
                        let blk = run_block(block)?;
                        if instance >= blk.count || row >= blk.template_rows() {
                            return Err(SlabCircuitError::Malformed("run block definition out of range"));
                        }
                        blk.eval_instance_row(instance, row, &w)
                    };
                    w[dst] = sum_from_row(a, b, c);
                }
                kind @ (9 | 10) => {
                    // The one-row lane adder of `dst = A + B + cin` (Lean `laddRow`, `ladd_unique`):
                    // with `dst` read as zero its sides are `sll16(B, 1)`, `sll16(A, 1)` and
                    // `sll16(A ^ B, 1) ^ A ^ B ^ cin`.
                    let dst = r.u32()?;
                    if dst >= self.num_words {
                        return Err(SlabCircuitError::Malformed("run definition out of range"));
                    }
                    w[dst] = 0;
                    let [a, b, c] = if kind == 9 {
                        let idx = r.u32()?;
                        if idx >= flat_rows {
                            return Err(SlabCircuitError::Malformed("run definition out of range"));
                        }
                        self.system.eval_flat_row(idx, &w)
                    } else {
                        let (block, instance, row) = (r.u32()?, r.u32()?, r.u32()?);
                        let blk = run_block(block)?;
                        if instance >= blk.count || row >= blk.template_rows() {
                            return Err(SlabCircuitError::Malformed("run block definition out of range"));
                        }
                        blk.eval_instance_row(instance, row, &w)
                    };
                    w[dst] = lane_add_from_row(a, b, c);
                }
                kind @ (7 | 8) => {
                    let (dst, m) = (r.u32()?, r.u32()?);
                    if dst >= self.num_words || m >= self.num_words {
                        return Err(SlabCircuitError::Malformed("run definition out of range"));
                    }
                    // With `dst` and `m` read as zero the carry row's sides are `A ^ K`, `B ^ K`
                    // and `K`, and the mask row's `b` side is the mask.
                    let saved = w[m];
                    w[dst] = 0;
                    w[m] = 0;
                    let ([a, b, c], [_, mask, _]) = if kind == 7 {
                        let (idx, midx) = (r.u32()?, r.u32()?);
                        if idx >= flat_rows || midx >= flat_rows {
                            return Err(SlabCircuitError::Malformed("run definition out of range"));
                        }
                        (self.system.eval_flat_row(idx, &w), self.system.eval_flat_row(midx, &w))
                    } else {
                        let (block, instance, row, mrow) = (r.u32()?, r.u32()?, r.u32()?, r.u32()?);
                        let blk = run_block(block)?;
                        if instance >= blk.count || row >= blk.template_rows() || mrow >= blk.template_rows() {
                            return Err(SlabCircuitError::Malformed("run block definition out of range"));
                        }
                        (blk.eval_instance_row(instance, row, &w), blk.eval_instance_row(instance, mrow, &w))
                    };
                    w[m] = saved;
                    w[dst] = masked_carries(a ^ c, b ^ c, mask, c);
                }
                5 => {
                    let (lo, hi, idx) = (r.u32()?, r.u32()?, r.u32()?);
                    let Some(&[a, b, l, h]) = self.mul_slots.get(idx) else {
                        return Err(SlabCircuitError::Malformed("run multiplication row out of range"));
                    };
                    if l != lo || h != hi || a >= self.num_words || b >= self.num_words || lo >= self.num_words || hi >= self.num_words {
                        return Err(SlabCircuitError::Malformed("run multiplication row is not on its words"));
                    }
                    let p = u128::from(w[a]) * u128::from(w[b]);
                    w[lo] = p as u64;
                    w[hi] = (p >> 64) as u64;
                }
                6 => {
                    let (q, rem, n, d) = (r.u32()?, r.u32()?, r.u32()?, r.u32()?);
                    if [q, rem, n, d].iter().any(|&k| k >= self.num_words) {
                        return Err(SlabCircuitError::Malformed("run division out of range"));
                    }
                    let (x, y) = (w[n], w[d]);
                    (w[q], w[rem]) = if y == 0 { (0, 0) } else { (x / y, x % y) };
                }
                14 => {
                    let (q, rem, hi, lo, d) = (r.u32()?, r.u32()?, r.u32()?, r.u32()?, r.u32()?);
                    if [q, rem, hi, lo, d].iter().any(|&k| k >= self.num_words) {
                        return Err(SlabCircuitError::Malformed("run division out of range"));
                    }
                    let (n, y) = ((u128::from(w[hi]) << 64) | u128::from(w[lo]), u128::from(w[d]));
                    (w[q], w[rem]) = if w[hi] < w[d] { ((n / y) as u64, (n % y) as u64) } else { (0, 0) };
                }
                11 => {
                    let (dst, idx) = (r.u32()?, r.u32()?);
                    let Some(rd) = self.reads.get(self.block_reads.saturating_add(idx)) else {
                        return Err(SlabCircuitError::Malformed("run read out of range"));
                    };
                    let table = &self.tables[rd.table];
                    if dst >= self.num_words || rd.vals.first() != Some(&dst) || !matches!(table.source, TableSource::Public(_)) {
                        return Err(SlabCircuitError::Malformed("run read is not on its word"));
                    }
                    let addr = match rd.addr.checked_sub(self.num_words) {
                        None => w[rd.addr],
                        Some(k) => self.projections[k].eval(&w),
                    };
                    // An address past the table has no satisfying witness; the check refuses it.
                    w[dst] = if addr >> table.addr_bits == 0 { table.entry(&w, addr as usize, 0) } else { 0 };
                }
                1 => {
                    let (block, instance) = (r.u32()?, r.u32()?);
                    let out_of_range = SlabCircuitError::Malformed("run call out of range");
                    match self.call_index.get(block) {
                        Some(&CallIndex::KeccakF { start, count }) if instance < count => {
                            let ports = self.calls.iter().find_map(|b| match b {
                                CallBlock::KeccakF(ports) => Some(ports),
                                CallBlock::Mem(..) => None,
                            });
                            let Some(ports) = ports else { return Err(out_of_range) };
                            let p = &ports[start + instance];
                            let state = keccak_f_of(&w, p);
                            for (&o, v) in p.out_words.iter().zip(state) {
                                w[o] = v;
                            }
                        }
                        Some(&CallIndex::Arx(k)) if instance < self.arx[k].instances.len() => {
                            let b = &self.arx[k];
                            calls.clear();
                            calls.push(instance);
                            written.insert_all(&b.instances[instance].1);
                            // The calls of the same block that follow, up to one that reads or
                            // writes a word written since the first: that one starts the next run.
                            while left > 0 {
                                let at = r.pos;
                                let next = match (r.u32(), r.u32(), r.u32()) {
                                    (Ok(1), Ok(b2), Ok(i)) if b2 == block => b.instances.get(i).map(|x| (i, x)),
                                    _ => None,
                                };
                                match next {
                                    Some((i, (ins, outs))) if !written.meets(ins) && !written.meets(outs) => {
                                        calls.push(i);
                                        written.insert_all(outs);
                                        left -= 1;
                                    }
                                    _ => {
                                        r.pos = at;
                                        break;
                                    }
                                }
                            }
                            b.run_all(&mut w, &calls);
                            calls.iter().for_each(|&i| written.remove_all(&b.instances[i].1));
                        }
                        _ => return Err(out_of_range),
                    }
                }
                15 => {
                    // Compact uniform-block loop: `15 block first_inst count stride n_steps (op_kind base_dst row)*`.
                    // Equivalent to running each `(op_kind, base_dst + k * stride, block, first_inst + k, row)`
                    // for `k in 0..count` in order, eliminating O(count) flat SLRN repetition.
                    let (block, first_inst, count, stride, n_steps) = (r.u32()?, r.u32()?, r.u32()?, r.u32()?, r.u32()?);
                    let blk = run_block(block)?;
                    if count == 0 || n_steps == 0 || n_steps > blk.template_rows()
                        || first_inst.checked_add(count).is_none_or(|end| end > blk.count)
                        || count.checked_mul(n_steps).is_none_or(|defs| defs > self.num_words)
                    {
                        return Err(SlabCircuitError::Malformed("run uniform loop out of range"));
                    }
                    let remaining = r.bytes.len().saturating_sub(r.pos);
                    if n_steps.checked_mul(12).is_none_or(|need| need > remaining) {
                        return Err(SlabCircuitError::Malformed("truncated"));
                    }
                    let max_off = (count - 1).checked_mul(stride).ok_or(SlabCircuitError::Malformed("run uniform loop stride overflow"))?;
                    let mut steps = Vec::with_capacity(n_steps);
                    for _ in 0..n_steps {
                        let (op, base_dst, row) = (r.u32()?, r.u32()?, r.u32()?);
                        if !matches!(op, 3 | 4 | 10 | 13)
                            || row >= blk.template_rows()
                            || base_dst.checked_add(max_off).is_none_or(|end| end >= self.num_words)
                        {
                            return Err(SlabCircuitError::Malformed("run uniform loop step out of range"));
                        }
                        steps.push((op, base_dst, row));
                    }
                    for k in 0..count {
                        let instance = first_inst + k;
                        let off = k * stride;
                        for &(op, base_dst, row) in &steps {
                            let dst = base_dst + off;
                            w[dst] = 0;
                            let [a, b, c] = blk.eval_instance_row(instance, row, &w);
                            w[dst] = match op {
                                3 => (a & b) ^ c,
                                4 => {
                                    let (x, y) = (a ^ c, b ^ c);
                                    let sum = x.wrapping_add(y).wrapping_add(c & 1);
                                    (x & y) | ((x ^ y) & !sum)
                                }
                                10 => lane_add_from_row(a, b, c),
                                13 => sum_from_row(a, b, c),
                                _ => unreachable!(),
                            };
                        }
                    }
                }
                _ => return Err(SlabCircuitError::Malformed("run definition kind")),
            }
        }
        if r.pos != slrn.len() {
            return Err(SlabCircuitError::Malformed("trailing bytes"));
        }
        Ok(w)
    }

    /// The number of call instances that are not arx instances (`0` for `SLBC`).
    pub fn call_instances(&self) -> usize {
        self.calls.iter().map(|b| match b {
            CallBlock::KeccakF(ports) => ports.len(),
            CallBlock::Mem(..) => 1,
        }).sum()
    }

    /// Every output word of the non-arx call blocks, in order. No row defines these words:
    /// [`Self::fill_calls`] computes them.
    pub fn call_output_words(&self) -> Vec<usize> {
        let ports = self.calls.iter().flat_map(|b| match b {
            CallBlock::KeccakF(ports) => ports.as_slice(),
            CallBlock::Mem(..) => &[],
        });
        ports.flat_map(|p| p.out_words.iter().copied()).collect()
    }

    /// Run every non-arx call instance in order on its input words and write its output words.
    pub fn fill_calls(&self, witness: &mut [u64]) {
        for b in &self.calls {
            match b {
                CallBlock::KeccakF(ports) => {
                    for p in ports {
                        let state = keccak_f_of(witness, p);
                        for (&o, v) in p.out_words.iter().zip(state) {
                            witness[o] = v;
                        }
                    }
                }
                CallBlock::Mem(..) => {}
            }
        }
    }

    /// The memory call's image and accesses, if the circuit has one.
    fn memory_call(&self) -> Option<(&MemImage, &[MemAccess])> {
        self.calls.iter().find_map(|b| match b {
            CallBlock::KeccakF(_) => None,
            CallBlock::Mem(image, accesses) => Some((image, accesses.as_slice())),
        })
    }

    /// The page table a prover of `witness` takes for the circuit's memory call
    /// ([`PageMap::covering`]); `None` for a circuit without one.
    pub fn page_map(&self, witness: &[u64]) -> Result<Option<PageMap>, SlabCircuitError> {
        let Some((image, accesses)) = self.memory_call() else { return Ok(None) };
        PageMap::covering(accesses.iter().map(|a| witness[a.key]), |at, len| image.free(at, len))
            .map(Some)
            .ok_or(SlabCircuitError::Unsupported("no page table holds the accesses' cells and no byte of a segment that is not writable"))
    }

    /// The called coprocessors of the instance whose word segment `layout` names under `prefix`, the
    /// memory call's on the page table `map`, which is checked here against the call's image.
    fn lower_calls(&self, layout: &Layout, prefix: &str, map: Option<&PageMap>) -> Result<Vec<CallCo>, SlabCircuitError> {
        let seg = layout.id(&format!("{prefix}words")).ok_or(SlabCircuitError::ProofShape)?;
        self.calls.iter().map(|b| match b {
            CallBlock::KeccakF(ports) => {
                let host = PermHost { seg, lane_vars: 0, stride_vars: layout.segment(seg).vars, ports: ports.clone() };
                // The statement's digest covers the `SLCL` bytes, so the ports need no second binding.
                KeccakInPlaceCo::new(layout, Variant::Keccak24, vec![host])
                    .map(|co| CallCo::KeccakF(co.bound()))
                    .map_err(SlabCircuitError::Keccak)
            }
            CallBlock::Mem(image, accesses) => {
                let map = map.ok_or(SlabCircuitError::Unsupported("a circuit with a memory call is planned with its page table"))?;
                if !map.ok(|at, len| image.free(at, len)) {
                    return Err(SlabCircuitError::ProofShape);
                }
                let digits = layout.id(&format!("{prefix}rvmem_digits")).ok_or(SlabCircuitError::ProofShape)?;
                MemPortCo::new(layout, seg, digits, map.clone(), |a| image.cell(a), accesses.clone())
                    .map(CallCo::Mem)
                    .map_err(SlabCircuitError::Memory)
            }
        }).collect()
    }

    /// The number of arx call blocks (`0` for an `SLBC` circuit).
    pub fn arx_block_count(&self) -> usize {
        self.arx.len()
    }

    /// Whether an arx call block has packed ports (tag `arx2`).
    pub(crate) fn has_packed_arx(&self) -> bool {
        self.arx.iter().any(|b| b.packed)
    }

    /// The instances of each arx call block, in block order: the circuit's compressions, before
    /// any padding of a proof's coprocessor.
    pub fn arx_instances(&self) -> Vec<usize> {
        self.arx.iter().map(|b| b.instances.len()).collect()
    }

    /// Every arx output word, block by block and instance by instance. No row defines these
    /// words: a witness solver takes them as inputs and [`Self::fill_arx`] computes them.
    pub fn arx_output_words(&self) -> Vec<usize> {
        self.arx.iter().flat_map(|b| b.instances.iter().flat_map(|x| x.1.iter().copied())).collect()
    }

    /// Run every arx block's instances in order (blocks in order, instances in order, so an
    /// instance may read an earlier one's outputs) on the values of their input words, and write
    /// each output word whole: an `arx` output in the low `w` bits, zero above; an `arx2` word
    /// two outputs.
    pub fn fill_arx(&self, witness: &mut [u64]) {
        for b in &self.arx {
            for i in 0..b.instances.len() {
                b.run_all(witness, &[i]);
            }
        }
    }

    /// Lower read `i` of `allShoutReads` and register it with its table's shared-address batch.
    fn lower_read(&mut self, i: usize, rd: ReadRow, batch_by_table: &mut [Option<usize>]) -> Result<(), SlabCircuitError> {
        let addr = self.slot(rd.addr);
        let vals = rd.vals.into_iter().map(|lin| self.slot(lin)).collect();
        self.reads.push(ShoutRead { table: rd.table, addr, vals });
        match batch_by_table[rd.table] {
            Some(k) => self.shout_batches[k].reads.push(i),
            None => {
                check_wire_count(self.shout_batches.len() + 1, "too many Shout batches for wire format")?;
                batch_by_table[rd.table] = Some(self.shout_batches.len());
                self.shout_batches.push(ShoutTableBatch { table: rd.table, reads: vec![i] });
            }
        }
        Ok(())
    }

    /// The number of v2 blocks (`0` for a v1 circuit).
    pub fn block_count(&self) -> usize {
        self.raw_to_system_block.len()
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

    /// The `SLBC` or `SLCL` bytes the circuit was read from.
    pub fn source_bytes(&self) -> &[u8] {
        &self.source
    }

    /// The registers every `arx` and `arx2` instance's ops write, in the order the compiled check
    /// reads them after the circuit's words (Lean `SlbcCheckCSound.AdvBlocks`): block by block,
    /// instance by instance in family order, one word an op. An instance's inputs are read off its
    /// input port words of `witness` (zero past its end): an `arx` port's low `width` bits, an
    /// `arx2` port's two halves, low half first. A wrong register only makes the check refuse.
    pub fn arx_registers(&self, witness: &[u64]) -> Vec<u64> {
        let word = |i: usize| witness.get(i).copied().unwrap_or(0);
        let mut out = Vec::with_capacity(self.arx.iter().map(|b| b.instances.len() * b.program.ops.len()).sum());
        for b in &self.arx {
            for (ins, _) in &b.instances {
                let inputs: Vec<u64> = if b.packed {
                    ins.iter().flat_map(|&i| [word(i) & 0xffff_ffff, word(i) >> 32]).collect()
                } else {
                    ins.iter().map(|&i| word(i) & b.mask()).collect()
                };
                out.extend_from_slice(&b.program.eval(&inputs)[b.program.inputs..]);
            }
        }
        out
    }

    /// The compiled Lean check of `SlabCircuit.Sat` / `SlabCall.Circuit.Sat` on the circuit's own
    /// bytes ([`crate::witness_proof::lean_check`], [`crate::witness_proof::lean_check_slcl`]),
    /// `false` unless `pub_io` and `witness` have the circuit's lengths. For an `SLCL` circuit the
    /// witness handed to the check is `witness` and then [`Self::arx_registers`].
    pub fn lean_check(&self, pub_io: &[u64], witness: &[u64]) -> bool {
        if pub_io.len() != self.pub_io_words.len() || witness.len() != self.num_words {
            return false;
        }
        if self.source.starts_with(SLCL_MAGIC) {
            let full = [witness, &self.arx_registers(witness)].concat();
            crate::witness_proof::lean_check_slcl(&self.source, pub_io, &full)
        } else {
            crate::witness_proof::lean_check(&self.source, pub_io, witness)
        }
    }

    /// `numWords`: the length of the witness the Lean circuit speaks about.
    pub fn num_words(&self) -> usize {
        self.num_words
    }

    /// Exact Lean `SlabCall.Circuit.cost` counts `(words, andRows, mulRows, reads, callInstances)`
    /// used by `Dsig.Compiler.MosaicVk.deriveCircuitMosaicDesc`.
    pub fn mosaic_cost_counts(&self) -> (usize, usize, usize, usize, usize) {
        let arx_insts: usize = self.arx_instances().into_iter().sum();
        (
            self.num_words,
            self.and_rows,
            self.mul_slots.len(),
            self.reads.len(),
            self.call_instances() + arx_insts,
        )
    }

    /// `pubIoWords.length`.
    pub fn pub_io_len(&self) -> usize {
        self.pub_io_words.len()
    }

    /// `TurboSHAKE256` digest of the `SLBC` bytes, bound into every proof's statement.
    pub fn digest50(&self) -> &[u8; DIGEST_BYTES] {
        &self.digest50
    }

    /// The circuit's compact [`WordSystem`] (including v2 [`UniformWordBlock`] templates and flat
    /// AND rows).
    pub fn word_system(&self) -> &WordSystem {
        &self.system
    }

    /// Indices of the public I/O witness words (`pubIoWords`).
    pub fn pub_io_words(&self) -> &[usize] {
        &self.pub_io_words
    }

    /// The multiplication rows by shape, in the order of the multipliers' groups (the 64-bit
    /// word rows first, then the sum rows' shapes in order of first appearance), with the number
    /// of rows of each.
    pub fn mul_shapes(&self) -> Vec<(SumShape, usize)> {
        self.mul_rows().into_iter().map(|(shape, words)| {
            let rows = words.len() / shape.row_words();
            (shape, rows)
        }).collect()
    }

    /// Whether every constraint of this circuit lives in `word_system()` plus `pub_io_words()`
    /// (no integer-multiplication coprocessor rows, lookup tables/reads, or projection words).
    /// The `[lhs, rhs, lo, hi]` words of each multiplication row (`mulRows`), when the circuit is AND
    /// rows and 64-bit multiplication rows on bare words only (no projection words, sum rows,
    /// tables or calls): what a lane proves with its word system and one strided [`IntMulCo`] of
    /// shape [`MulShape::WORD`]. `None` otherwise.
    pub fn word_and_mul_rows(&self) -> Option<&[[usize; 4]]> {
        (self.sum_rows.is_empty()
            && self.tables.is_empty()
            && self.reads.is_empty()
            && self.projections.is_empty()
            && self.arx.is_empty()
            && self.calls.is_empty()
            && self.system.word_count == self.num_words)
            .then_some(&self.mul_slots[..])
    }

    pub fn is_word_and_only(&self) -> bool {
        self.mul_slots.is_empty()
            && self.sum_rows.is_empty()
            && self.tables.is_empty()
            && self.reads.is_empty()
            && self.projections.is_empty()
            && self.arx.is_empty()
            && self.calls.is_empty()
            && self.system.word_count == self.num_words
    }

    /// The circuit as one bare flat [`WordSystem`] over its own `numWords` words (v2 block
    /// instances unrolled, in `allAndRows` order), for a caller that runs it with its own word
    /// coprocessor (for example once per instance of a SIMD segment) and does the linking itself.
    /// `None` unless the circuit is only AND rows: no public words, multiplications, tables, reads
    /// or projection words, since none of those would be enforced.
    pub fn pure_and_system(&self) -> Option<WordSystem> {
        let pure = self.pub_io_words.is_empty()
            && self.projections.is_empty()
            && self.mul_slots.is_empty()
            && self.sum_rows.is_empty()
            && self.tables.is_empty()
            && self.reads.is_empty()
            && self.arx.is_empty()
            && self.calls.is_empty()
            && self.system.word_count == self.num_words;
        pure.then(|| self.system.unrolled())
    }

    #[cfg(test)]
    fn extend(&self, witness: &[u64]) -> Vec<u64> {
        let mut ext = witness.to_vec();
        ext.extend(par::map_range(self.projections.len(), 1 << 10, |i| self.projections[i].eval(witness)));
        ext
    }

    /// Whether `witness` satisfies the circuit for `pub_io`: a verdict, the compiled Lean check's
    /// ([`Self::lean_check`]: `SlabCircuit.Sat`, or `SlabCall.Circuit.Sat` with every arx instance's
    /// registers). The lengths and the public words are compared first. A refusal is
    /// [`SlabCircuitError::Unsatisfied`], its location found by Lean's `locateAt` / `locateSlcl`
    /// only after the check has refused (diagnostic output; the verdict is the check's).
    pub fn check_witness(&self, pub_io: &[u64], witness: &[u64]) -> Result<(), SlabCircuitError> {
        self.check_framing(pub_io, witness)?;
        if self.lean_check(pub_io, witness) {
            Ok(())
        } else {
            Err(SlabCircuitError::Unsatisfied { at: self.locate(pub_io, witness) })
        }
    }

    /// The witness's and the public words' lengths, and the public words in place.
    fn check_framing(&self, pub_io: &[u64], witness: &[u64]) -> Result<(), SlabCircuitError> {
        if pub_io.len() != self.pub_io_words.len() {
            return Err(SlabCircuitError::PubIoLength);
        }
        if witness.len() != self.num_words {
            return Err(SlabCircuitError::WitnessLength);
        }
        if let Some(k) = (0..pub_io.len()).find(|&k| witness[self.pub_io_words[k]] != pub_io[k]) {
            return Err(SlabCircuitError::PubIoMismatch(k));
        }
        Ok(())
    }

    /// A prover's check of its witness before it proves: the lengths and public words always, and
    /// with debug assertions (test and dev builds) the whole of [`Self::check_witness`], the Lean
    /// check and the location of a refusal. That check is diagnostic in a prover (the receiver
    /// refuses a proof of a witness that does not satisfy the circuit) and costs about 9.6 s on one
    /// thread for the Solana bank step's 5.6 million words against 0.73 s for the Rust evaluation it
    /// replaced, so measure and release builds leave it out; the arx slot fill still names an arx
    /// instance whose outputs are not its program's.
    pub fn prover_check(&self, pub_io: &[u64], witness: &[u64]) -> Result<(), SlabCircuitError> {
        // The compiled check knows no `rvmem` relation: it refuses every circuit with that call.
        if cfg!(debug_assertions) && self.memory_call().is_none() { self.check_witness(pub_io, witness) } else { self.check_framing(pub_io, witness) }
    }

    /// The first failing constraint of a witness the check refused, as Lean's `locateAt` /
    /// `locateSlcl` name it ([`crate::witness_proof::lean_locate`]).
    fn locate(&self, pub_io: &[u64], witness: &[u64]) -> Option<Location> {
        let slcl = self.source.starts_with(SLCL_MAGIC);
        let full = if slcl { [witness, &self.arx_registers(witness)].concat() } else { witness.to_vec() };
        Location::of_code(crate::witness_proof::lean_locate(&self.source, slcl, pub_io, &full))
    }

    /// Of every family of every packed (`arx2`) call block, in block and family order: the word of
    /// its first instance's first input port, its instances, and how far the port moves from one to
    /// the next.
    pub fn packed_arx_family_runs(&self) -> impl Iterator<Item = (usize, usize, usize)> + '_ {
        let packed = self.arx.iter().filter(|b| b.packed);
        packed.flat_map(|b| b.families.iter().filter_map(|(n, ports)| ports.first().map(|&(off, stride)| (off, *n, stride))))
    }

    /// Canonical [`BinPcsParams`] and committed-table word offset of witness word `0` (`"words"`
    /// segment) for a transparent proof of this circuit at `(target, dest)`.
    pub fn transparent_words_placement(
        &self,
        target: BinTarget,
        dest: Destination,
    ) -> Result<(BinPcsParams, usize), SlabCircuitError> {
        let layout = layout_of(&self.plan_segments::<BinExt>(""))?;
        let params = transparent_params(&layout, target, dest)?;
        let seg = layout.id("words").ok_or(SlabCircuitError::Malformed("missing words segment"))?;
        Ok((params, layout.word_range(seg).start))
    }

    /// The committed table of a transparent proof of this circuit at `(target, dest)`, and where its
    /// witness words are.
    pub fn transparent_table(&self, target: BinTarget, dest: Destination) -> Result<TransparentTable, SlabCircuitError> {
        let layout = layout_of(&self.plan_segments::<BinExt>(""))?;
        let params = transparent_params(&layout, target, dest)?;
        let words = layout.id("words").ok_or(SlabCircuitError::Malformed("missing words segment"))?;
        Ok(TransparentTable { layout, params, words })
    }

    /// The circuit's multiplication rows by shape, as word indices of the word segment: the
    /// 64-bit rows, then the sum rows of each shape.
    fn mul_rows(&self) -> Vec<(SumShape, Vec<u32>)> {
        let mut out = Vec::new();
        if !self.mul_slots.is_empty() {
            out.push((MulShape::WORD.into(), self.mul_slots.iter().flatten().map(|&w| w as u32).collect()));
        }
        out.extend(self.sum_rows.iter().cloned());
        out
    }

    /// The multiplication rows of [`Self::mul_rows`] by coprocessor: shapes whose rows fill the
    /// same power of two share one [`IntMulCo`] (protocol v3 batches all of a coprocessor's
    /// groups), in order of first appearance.
    fn mul_groups(&self) -> Vec<Vec<(SumShape, Vec<u32>)>> {
        let mut groups = Vec::new();
        let mut ids = [None; usize::BITS as usize];
        for (shape, rows) in self.mul_rows() {
            let n = (rows.len() / shape.row_words()).next_power_of_two().trailing_zeros() as usize;
            let id = *ids[n].get_or_insert_with(|| {
                groups.push(Vec::new());
                groups.len() - 1
            });
            groups[id].push((shape, rows));
        }
        groups
    }

    /// The segments of one instance of the circuit for [`ZkSlabProver::run_hidden`] (no blinding
    /// halves), named under `prefix`.
    fn plan_segments<E: MulField>(&self, prefix: &str) -> Vec<(String, usize)> {
        let mut segments = self.base_segments::<E>(prefix);
        let groups = arx_groups(&[self]);
        segments.extend(arx_segments(&groups, prefix));
        segments.extend(arx_mul_segments::<E>(&groups, prefix));
        segments
    }

    /// [`Self::plan_segments`] without the arx blocks' segments. A multiplier's mask holds a field
    /// element of `E` a column ([`mask_vars_in`]).
    fn base_segments<E: MulField>(&self, prefix: &str) -> Vec<(String, usize)> {
        let mut segments = vec![(format!("{prefix}words"), WordAndCo::segment_vars(&self.system))];
        for (k, group) in self.mul_groups().iter().enumerate() {
            segments.push((format!("{prefix}mulmask{k}"), mask_vars_in::<E>(group.iter().map(|(shape, _)| shape))));
        }
        for (k, batch) in self.shout_batches.iter().enumerate() {
            segments.push((format!("{prefix}shout_arena_{k}"), self.tables[batch.table].arena_vars()));
            segments.push((format!("{prefix}shout_ptrs_{k}"), 6 + batch.port_vars()));
        }
        if let Some((_, accesses)) = self.memory_call() {
            segments.push((format!("{prefix}rvmem_digits"), mem_port::digits_vars(accesses.len())));
        }
        segments
    }

    /// The layout, coprocessors and public wiring shared by prover and verifier. A circuit with a
    /// memory call is refused: its plan needs the proof's page table, which the provers and the
    /// verifiers here pass themselves.
    pub fn build_plan(&self, pub_io: &[u64]) -> Result<SlabCircuitPlan<'_>, SlabCircuitError> {
        self.build_plan_in(pub_io, None)
    }

    /// [`Self::build_plan`] over the challenge field `E`: the multipliers' masks and the
    /// coprocessors are `E`'s, the rest of the layout and the wiring are the same.
    pub fn build_plan_at<E: MulField>(&self, pub_io: &[u64]) -> Result<SlabCircuitPlan<'_, E>, SlabCircuitError> {
        self.build_plan_in(pub_io, None)
    }

    /// As [`Self::build_plan`], omitting the zero tail of the word segment from the commitment.
    /// The logical word positions, including any appended projection words, stay the same.
    /// Both prover and verifier must select this layout.
    pub fn build_tiled_plan(&self, pub_io: &[u64]) -> Result<SlabCircuitPlan<'_>, SlabCircuitError> {
        let mut plan = self.build_plan(pub_io)?;
        if let Some(cut) = self.cut_words(&plan.layout)? {
            plan.layout = cut;
        }
        Ok(plan)
    }

    /// `layout` with the words cut to the circuit's own, every segment where it was; `None` when they fill theirs.
    fn cut_words(&self, layout: &Layout) -> Result<Option<Layout>, SlabCircuitError> {
        let live = self.system.word_count;
        if live <= 1 || live.is_power_of_two() {
            return Ok(None);
        }
        let words = [Axis::zero(self.system.transparent_word_vars(), live)];
        let segments: Vec<_> = layout.segments().iter().enumerate().map(|(i, seg)| {
            let axes = if seg.name == "words" { words.as_slice() } else { layout.axes(SegId(i)) };
            (seg.name.as_str(), axes)
        }).collect();
        let cut = Layout::tiled(&segments).map_err(SlabCircuitError::Layout)?;
        assert_eq!(cut.segments(), layout.segments(), "a cut moves no segment");
        Ok(Some(cut))
    }

    /// The plan of a hiding proof. A segment of a power of two leaves the table no room for the masks and the uniform rows,
    /// which then take the next size; the words cut to the circuit's own often do. The cut is taken exactly where it makes
    /// the committed table smaller, a function of the circuit, the profile and the destination that both sides compute.
    fn build_hiding_plan<E: MulField>(
        &self,
        pub_io: &[u64],
        profile: BinZkProfile,
        dest: Destination,
        map: Option<&PageMap>,
    ) -> Result<SlabCircuitPlan<'_, E>, SlabCircuitError> {
        let mut plan = self.build_plan_in::<E>(pub_io, map)?;
        if let Some(cut) = self.cut_words(&plan.layout)? {
            let slots = crate::zk::cop_mask_slots(&plan.shapes());
            let vars = |layout: &Layout| {
                let choice = crate::zk::PlanChoice::Table(dest);
                let opening = crate::zk::resolve_uniform_plan_at::<E>(layout, slots, crate::zk::uniform_target(profile), &choice);
                opening.map_or(usize::MAX, |(plan, _)| plan.params.bit_vars)
            };
            if vars(&cut) < vars(&plan.layout) {
                plan.layout = cut;
            }
        }
        Ok(plan)
    }

    /// [`Self::build_plan`] over the challenge field `E`, with a memory call's page table.
    fn build_plan_in<E: MulField>(&self, pub_io: &[u64], map: Option<&PageMap>) -> Result<SlabCircuitPlan<'_, E>, SlabCircuitError> {
        self.build_plan_wired(pub_io, true, map)
    }

    /// [`Self::build_plan_in`], its wiring without the arx ports' copies unless `ports`: what a
    /// verifier that has the wiring's key reads of a plan.
    fn build_plan_wired<E: MulField>(
        &self,
        pub_io: &[u64],
        ports: bool,
        map: Option<&PageMap>,
    ) -> Result<SlabCircuitPlan<'_, E>, SlabCircuitError> {
        if pub_io.len() != self.pub_io_words.len() {
            return Err(SlabCircuitError::PubIoLength);
        }
        let layout = layout_of(&self.plan_segments::<E>(""))?;
        let mut wiring = Wiring::default();
        let (word_co, mul_cos, shout_cos, arx_cos) = self.lower_instance(&layout, "", pub_io, &mut wiring, ports)?;
        let call_cos = self.lower_calls(&layout, "", map)?;
        Ok(SlabCircuitPlan { layout, word_co, mul_cos, shout_cos, arx_cos, call_cos, wiring })
    }

    /// The coprocessors of the instance whose segments `layout` names under `prefix`, with the
    /// instance's public words and cross-segment equalities appended to `wiring`.
    fn lower_instance<E: MulField>(
        &self,
        layout: &Layout,
        prefix: &str,
        pub_io: &[u64],
        wiring: &mut Wiring,
        ports: bool,
    ) -> Result<InstanceCos<'_, E>, SlabCircuitError> {
        let mut laps = crate::slab::PhaseTimer::start();
        let (word_co, mut mul_cos, shout_cos) = self.lower_base(layout, prefix, pub_io, wiring)?;
        laps.lap("plan: word system, multipliers and lookups");
        let arx_cos = lower_arx(&[self], &[&word_co], layout, prefix, ports.then_some(wiring))?;
        mul_cos.extend(arx_multipliers(&arx_cos, layout, prefix)?);
        laps.lap("plan: arx blocks");
        Ok((word_co, mul_cos, shout_cos, arx_cos))
    }

    /// The coprocessors of [`Self::lower_instance`] other than the arx blocks' (word system,
    /// multipliers, lookups), with the public words and lookup equalities appended to `wiring`.
    fn lower_base<E: MulField>(
        &self,
        layout: &Layout,
        prefix: &str,
        pub_io: &[u64],
        wiring: &mut Wiring,
    ) -> Result<BaseCos<'_, E>, SlabCircuitError> {
        if pub_io.len() != self.pub_io_words.len() {
            return Err(SlabCircuitError::PubIoLength);
        }
        // `LoadedSlabCircuit::digest50` binds the entire `SLBC` descriptor (and hence `self.system`)
        // into the statement before the first Fiat-Shamir challenge, so `WordAndCo::bound` avoids
        // hashing the CSR again on every prove/verify call.
        let word_co = WordAndCo::bound_split(layout, &format!("{prefix}words"), &self.system, self.split_rows()?)
            .map_err(SlabCircuitError::WordOps)?
            .over::<E>();
        let mut mul_cos: Vec<IntMulCo<E>> = Vec::new();
        for (k, group) in self.mul_groups().into_iter().enumerate() {
            // A row means its congruence modulo `2^320 - 1` (`SlabCircuit.Sat`); modulo another
            // field's order it means the same only when it is exact there.
            if !crate::hidden::is_320::<E>() && group.iter().any(|(shape, _)| !shape.exact_at(E::BITS)) {
                return Err(SlabCircuitError::Unsupported(INEXACT_ROWS));
            }
            let parts = group
                .into_iter()
                .map(|(shape, rows)| IntMulPart::listed(shape, rows))
                .collect::<Result<Vec<_>, _>>()
                .map_err(SlabCircuitError::IntMul)?;
            let co = IntMulCo::batch(layout, &format!("{prefix}words"), &format!("{prefix}mulmask{k}"), parts);
            mul_cos.push(co.map_err(SlabCircuitError::IntMul)?);
        }
        let mut shout_cos = Vec::new();
        for (k, batch) in self.shout_batches.iter().enumerate() {
            shout_cos.push(self.lookup_co(layout, prefix, word_co.seg, k, batch)?.over::<E>());
        }
        self.wire_instance(
            layout,
            pub_io,
            |idx, bit| word_co.bit_position(layout, idx, bit),
            &shout_cos,
            wiring,
        );
        Ok((word_co, mul_cos, shout_cos))
    }

    /// The word system validated and split, once ([`WordSystem::split_linear`]).
    fn split_rows(&self) -> Result<Arc<SplitRows>, SlabCircuitError> {
        if self.keys.rows.get().is_none() {
            self.system.validate().map_err(SlabCircuitError::WordOps)?;
        }
        Ok(self.keys.rows.get_or_init(|| Arc::new(SplitRows::new(&self.system))).clone())
    }

    /// The arx call blocks, in order: per block its program and, per instance (families in order,
    /// instances in order: Lean `CallBlock.ports`), the witness words of its inputs and outputs.
    pub(crate) fn arx_blocks(&self) -> impl Iterator<Item = (&ArxProgram, &[(Vec<usize>, Vec<usize>)])> {
        self.arx.iter().map(|b| (&b.program, b.instances.as_slice()))
    }

    /// The numbers of multiplier, lookup and Keccak-f call coprocessors of the circuit's plan
    /// ([`Self::build_plan`], [`Self::build_deferred_plan`]): one per entry of `mul_groups`, per
    /// shout batch and per call block.
    pub(crate) fn coprocessor_counts(&self) -> [usize; 3] {
        [self.mul_groups().len(), self.shout_batches.len(), self.calls.len()]
    }

    /// The plan of [`Self::build_plan`] with the arx blocks deferred ([`crate::deferred`]): no
    /// arx segment, [`ArxCo`] or arx wiring, and the segments `ports` placed beside the circuit's
    /// own. The caller wires the arx ports into them.
    pub(crate) fn build_deferred_plan(
        &self,
        pub_io: &[u64],
        ports: &[(String, usize)],
    ) -> Result<SlabCircuitPlan<'_>, SlabCircuitError> {
        if has_arx_products(&[self]) {
            return Err(SlabCircuitError::Unsupported("products in a deferred arx program"));
        }
        let mut segments = self.base_segments::<BinExt>("");
        segments.extend_from_slice(ports);
        let layout = layout_of(&segments)?;
        let mut wiring = Wiring::default();
        let (word_co, mul_cos, shout_cos) = self.lower_base(&layout, "", pub_io, &mut wiring)?;
        let call_cos = self.lower_calls(&layout, "", None)?;
        Ok(SlabCircuitPlan { layout, word_co, mul_cos, shout_cos, arx_cos: Vec::new(), call_cos, wiring })
    }

    /// Append one instance's public-IO fixings and lookup equalities to `wiring`. Shared by both [`Self::lower_instance`] and
    /// [`Self::build_slbz_plan`].
    fn wire_instance<W, E: MulField>(&self, layout: &Layout, pub_io: &[u64], word: W, shout_cos: &[PointerLinkCo<E>], wiring: &mut Wiring)
    where
        W: Fn(usize, usize) -> usize,
    {
        // Contiguous ascending `pub_io_words` are compact `FixedWordSlice`s.
        for (i, len) in self.pub_io_runs() {
            let at = word(self.pub_io_words[i], 0);
            if len >= 2 {
                wiring.fix_word_slice(at, 1, pub_io[i..i + len].to_vec());
            } else {
                wiring.fix_word(at, pub_io[i], 64);
            }
        }
        for (batch, co) in self.shout_batches.iter().zip(shout_cos) {
            let table = &self.tables[batch.table];
            let seg = co.target.parts[0].seg;
            let tw = table.tuple_words;
            let k_size = 1usize << table.addr_bits;
            let arena_entry_stride = table.arena_bit(layout, seg, 1, 0) - table.arena_bit(layout, seg, 0, 0);
            let arena_entry_word_stride = arena_entry_stride >> 6;
            match &table.source {
                TableSource::Public(rows) => {
                    if arena_entry_word_stride == tw {
                        wiring.fix_word_slice(table.arena_bit(layout, seg, 0, 0), 1, rows.clone());
                    } else {
                        for comp in 0..tw {
                            let col: Vec<u64> = (0..k_size).map(|k| rows[k * tw + comp]).collect();
                            wiring.fix_word_slice(table.arena_bit(layout, seg, 0, comp), arena_entry_word_stride, col);
                        }
                    }
                }
                TableSource::WitnessSlice(off) => {
                    if arena_entry_word_stride == tw {
                        wiring.equal_word_slice(word(*off, 0), table.arena_bit(layout, seg, 0, 0), k_size * tw);
                    } else {
                        for comp in 0..tw {
                            wiring.equal_strided(
                                word(off + comp, 0),
                                tw << 6,
                                table.arena_bit(layout, seg, 0, comp),
                                arena_entry_stride,
                                k_size,
                                64,
                            );
                        }
                    }
                }
            }
        }
    }

    /// The runs `(first, length)` of public words that lie in consecutive witness words.
    fn pub_io_runs(&self) -> Vec<(usize, usize)> {
        let words = &self.pub_io_words;
        let mut runs: Vec<(usize, usize)> = Vec::new();
        for i in 0..words.len() {
            match runs.last_mut() {
                Some((first, len)) if words[i] == words[*first] + *len => *len += 1,
                _ => runs.push((i, 1)),
            }
        }
        runs
    }

    /// The wiring's key of `plan`'s transparent proofs, and per public word the value it fixes
    /// there. `plan.wiring` begins with [`Self::wire_instance`]'s public words, each run a slice or
    /// one fixed word, in order.
    fn wiring_key<E: MulField>(&self, plan: &SlabCircuitPlan<'_, E>) -> Result<(Arc<WiringKey>, Vec<usize>), SlabCircuitError> {
        let (key, words) = plan.wiring.key(true, &plan.layout).map_err(SlabCircuitError::Wiring)?;
        let program = key.program().ok_or(SlabCircuitError::Wiring(WiringError::Shape))?;
        let (mut slices, mut single) = (0, 0);
        let mut public = Vec::with_capacity(self.pub_io_words.len());
        for (_, len) in self.pub_io_runs() {
            let at = if len >= 2 { plan.wiring.slice_value_word(&words, slices) } else { plan.wiring.fixed_word_value_word(single) };
            if len >= 2 { slices += 1 } else { single += 1 }
            for i in 0..len {
                public.push(program.value_at(at + i).ok_or(SlabCircuitError::Wiring(WiringError::Shape))?);
            }
        }
        Ok((Arc::new(key), public))
    }

    /// The indexed pointer link of shout batch `k`: its target the arena segment
    /// `{prefix}shout_arena_{k}` (`2^addr_bits` records, the components at words `0..tuple_words`
    /// of a record), its one host the word segment `words` (one lane), one port per read whose
    /// enable is the word fixed to `1`, address the read's address word and columns its value
    /// words, the pointers in `{prefix}shout_ptrs_{k}`.
    fn lookup_co(&self, layout: &Layout, prefix: &str, words: SegId, k: usize, batch: &ShoutTableBatch) -> Result<PointerLinkCo, SlabCircuitError> {
        let table = &self.tables[batch.table];
        let id = |name: String| layout.id(&name).ok_or(SlabCircuitError::Shout(PointerLinkError::Segment));
        let arena = id(format!("{prefix}shout_arena_{k}"))?;
        let ptr_seg = id(format!("{prefix}shout_ptrs_{k}"))?;
        let part = TargetPart {
            seg: arena,
            entry_vars: table.addr_bits,
            slot_vars: 6 + table.record_word_vars(),
            columns: (0..table.tuple_words).map(|c| c << 6).collect(),
        };
        let one = self.one.ok_or(SlabCircuitError::ProofShape)?;
        let ports = batch
            .reads
            .iter()
            .map(|&i| {
                let rd = &self.reads[i];
                LinkPort { en_word: one, addr_word: Some(rd.addr), val_words: rd.vals.clone() }
            })
            .collect();
        let host = LinkHost { seg: words, lane_vars: 0, stride_vars: layout.segment(words).vars, ptr_seg, ports };
        let target = LinkTarget { parts: vec![part], indexed: true };
        PointerLinkCo::new(layout, target, vec![host]).map(PointerLinkCo::bound).map_err(SlabCircuitError::Shout)
    }

    /// The statement both transcripts absorb before the first Fiat-Shamir challenge, as whole
    /// little-endian words (Lean `Dsig.Verifier.SlabStatement.statementWords`): [`STATEMENT_TAG`]
    /// zero-padded to five words, `digest50` as seven words, `pub_io.len()`, the public words
    /// (public word `i` is word `13 + i`), `context.len()` in bytes, the context zero-padded to
    /// whole words. Absorbed as a header byte string, so each public word is one absorbed word.
    pub fn statement_bytes(&self, pub_io: &[u64], context: &[u8]) -> Vec<u8> {
        let words = STATEMENT_TAG_WORDS + 7 + 1 + pub_io.len() + 1 + context.len().div_ceil(8);
        let mut stmt = Vec::with_capacity(8 * words);
        stmt.extend_from_slice(STATEMENT_TAG);
        stmt.resize(8 * STATEMENT_TAG_WORDS, 0);
        for word in dsig_field::keccak::digest50_to_words(&self.digest50) {
            stmt.extend_from_slice(&word.to_le_bytes());
        }
        stmt.extend_from_slice(&(pub_io.len() as u64).to_le_bytes());
        for word in pub_io {
            stmt.extend_from_slice(&word.to_le_bytes());
        }
        stmt.extend_from_slice(&(context.len() as u64).to_le_bytes());
        stmt.extend_from_slice(context);
        stmt.resize(8 * words, 0);
        stmt
    }

    /// Populate all segment data of `plan.layout` from a validated `num_words`-word witness.
    /// [`WordAndCo::fill`] zeroes the logical word tail, including when [`Self::build_tiled_plan`]
    /// omits it from the commitment.
    /// `rng` is rebound to `statement` (the [`Self::statement_bytes`] the proof binds) and the
    /// witness, so every coin drawn from `rng` afterwards (mask bank pads, uniform PCS padding
    /// words) is bound to the witness and a seed reused with another witness draws unrelated blinds.
    pub fn fill_table_words<E: MulField>(&self, plan: &SlabCircuitPlan<'_, E>, witness: &[u64], statement: &[u8], rng: &mut XofRng) -> Result<Vec<u64>, SlabCircuitError> {
        let mut data = self.fill_host_words(plan, witness, statement, rng)?;
        let mut laps = crate::slab::PhaseTimer::start();
        fill_arx_slots(&[self], &[witness], &plan.arx_cos, &plan.layout, &mut data)?;
        laps.lap("table words: arx slots");
        Ok(data)
    }

    /// The table's words other than its arx slots ([`Self::fill_table_words`]).
    fn fill_host_words<E: MulField>(&self, plan: &SlabCircuitPlan<'_, E>, witness: &[u64], statement: &[u8], rng: &mut XofRng) -> Result<Vec<u64>, SlabCircuitError> {
        let mut laps = crate::slab::PhaseTimer::start();
        rng.rebind(PROVER_RNG_TAG, &[&self.digest50, statement], &[witness]);
        laps.lap("table words: prover randomness bound to the witness");
        let mut data = vec![0u64; plan.layout.words()];
        self.fill_instance(&plan.layout, &plan.word_co, &plan.mul_cos, &plan.shout_cos, witness, rng, &mut data);
        laps.lap("table words: words, multipliers and lookups");
        for co in &plan.call_cos {
            match co {
                CallCo::KeccakF(_) => {}
                CallCo::Mem(m) => m.fill(&plan.layout, &mut data).map_err(SlabCircuitError::Memory)?,
            }
        }
        Ok(data)
    }

    /// [`Self::fill_table_words`] inside a GPU scope: once its other segments are written the
    /// table goes to the device, which writes the arx slots there from the witness and checks
    /// them (`arx_run.comp`, [`fill_arx_slots`] bit for bit); the resident table is returned for
    /// the commitment. The host copy gets back only the slots a host reader takes: all of them
    /// when the opening batches the claims over the whole table (`direct` false), else the
    /// segments of parts whose operand rows or folds stay on the host
    /// ([`ArxCo::host_segment_words`]) and those the wiring reads there
    /// ([`Wiring::blocks_on_device`]); the other slots stay zero on the host and every device job
    /// reads them from the resident table. Without a scope, under a tiled layout, or for a program
    /// the kernel does not fit, the host writes the slots and the guard is `None`.
    #[cfg(feature = "vulkan")]
    fn fill_table_words_resident<E: MulField>(
        &self,
        plan: &SlabCircuitPlan<'_, E>,
        witness: &[u64],
        statement: &[u8],
        rng: &mut XofRng,
        direct: bool,
    ) -> Result<(Vec<u64>, Option<crate::gpu::ResidentGuard>), SlabCircuitError> {
        let mut data = self.fill_host_words(plan, witness, statement, rng)?;
        let mut laps = crate::slab::PhaseTimer::start();
        if !plan.layout.is_tiled()
            && !plan.arx_cos.is_empty()
            && let Some(runs) = arx_device_runs(&[self], &[witness], &plan.arx_cos, &plan.layout, plan.layout.word_range(plan.word_co.seg).start)
            && let Some(guard) = crate::gpu::maybe_resident_table(&data, &arx_slot_words(&plan.arx_cos, &plan.layout))
        {
            laps.lap("table words: on the device");
            let fails = crate::gpu::arx_runs(&guard, &runs);
            laps.lap("table words: arx slots on the device");
            let wiring_device = plan.wiring.blocks_on_device(&plan.layout);
            let wiring_reads = |seg| !wiring_device || plan.layout.segment(seg).vars < crate::wiring::PACKED_MIN_VARS;
            for co in &plan.arx_cos {
                let host = if direct { co.host_segment_words(&plan.layout, wiring_reads) } else { co.segment_words(&plan.layout) };
                for (at, len) in host {
                    crate::gpu::download_resident(&guard, at, &mut data[at..at + len]);
                }
            }
            laps.lap("table words: arx slots the host reads copied back");
            arx_failures(&[self], &fails)?;
            return Ok((data, Some(guard)));
        }
        fill_arx_slots(&[self], &[witness], &plan.arx_cos, &plan.layout, &mut data)?;
        laps.lap("table words: arx slots");
        Ok((data, None))
    }

    /// Populate the segments of one instance other than its arx slots ([`fill_arx_slots`]) inside
    /// `data` (zero blinding halves) from a validated `num_words`-word witness; the multipliers'
    /// mask segments are drawn from `rng`.
    #[allow(clippy::too_many_arguments)]
    fn fill_instance<E: MulField>(
        &self,
        layout: &Layout,
        word_co: &WordAndCo<'_, E>,
        mul_cos: &[IntMulCo<E>],
        shout_cos: &[PointerLinkCo<E>],
        witness: &[u64],
        rng: &mut XofRng,
        data: &mut [u64],
    ) {
        word_co.fill_projected(layout, witness, &self.projections, data);
        for mul in mul_cos {
            mul.fill_mask(layout, data, rng);
        }
        for (batch, co) in self.shout_batches.iter().zip(shout_cos) {
            let table = &self.tables[batch.table];
            let seg = co.target.parts[0].seg;
            for row in 0..1usize << table.addr_bits {
                for col in 0..table.tuple_words {
                    let at = table.arena_bit(layout, seg, row, col) >> 6;
                    data[at] = table.entry(witness, row, col);
                }
            }
            co.fill_pointers(layout, data);
        }
    }
}

/// `Keccak-f[1600]` of the input words of `p`.
fn keccak_f_of(witness: &[u64], p: &PermPort) -> [u64; crate::keccak_in_place::STATE_WORDS] {
    let mut state = [0u64; crate::keccak_in_place::STATE_WORDS];
    for (s, &i) in state.iter_mut().zip(&p.in_words) {
        *s = witness[i];
    }
    dsig_field::keccak::keccak_f(&mut state);
    state
}

/// The coprocessors of one circuit instance: its word system, one multiplier per shape of
/// multiplication row it has, one shout per read table and one [`ArxCo`] per arx program.
type InstanceCos<'a, E = BinExt> = (WordAndCo<'a, E>, Vec<IntMulCo<E>>, Vec<PointerLinkCo<E>>, Vec<ArxCo<'a>>);

/// [`InstanceCos`] without the arx coprocessors: a batch member's own coprocessors.
type BaseCos<'a, E = BinExt> = (WordAndCo<'a, E>, Vec<IntMulCo<E>>, Vec<PointerLinkCo<E>>);

fn layout_of(segments: &[(String, usize)]) -> Result<Layout, SlabCircuitError> {
    let named: Vec<(&str, usize)> = segments.iter().map(|(name, vars)| (name.as_str(), *vars)).collect();
    Layout::new(&named).map_err(SlabCircuitError::Layout)
}

/// Public layout, coprocessors and wiring lowered from a [`LoadedSlabCircuit`] for one `pub_io`
/// (driven through [`ZkSlabProver::run_hidden`] / [`ZkSlabVerifier::run_hidden`]), the word rows
/// the multipliers and the lookups over the challenge field `E`. The arx programs and Keccak-f
/// calls run over `GF(2^320)` only so far: a plan at another field that has any is refused where
/// it runs ([`FIXED_COS`]).
pub struct SlabCircuitPlan<'a, E: MulField = BinExt> {
    pub layout: Layout,
    pub word_co: WordAndCo<'a, E>,
    pub mul_cos: Vec<IntMulCo<E>>,
    pub shout_cos: Vec<PointerLinkCo<E>>,
    pub arx_cos: Vec<ArxCo<'a>>,
    /// The called coprocessors other than arx ones.
    pub call_cos: Vec<CallCo>,
    pub wiring: Wiring,
}

impl<E: MulField> SlabCircuitPlan<'_, E> {
    pub fn shapes(&self) -> Vec<Vec<Vec<usize>>> {
        let mut shapes = vec![self.word_co.hidden_shape(&self.layout).mask_shape()];
        shapes.extend(self.mul_cos.iter().map(|co| co.hidden_shape(&self.layout).mask_shape()));
        shapes.extend(self.shout_cos.iter().map(|co| co.hidden_shape(&self.layout).mask_shape()));
        shapes.extend(self.arx_cos.iter().map(|co| co.hidden_shape(&self.layout).mask_shape()));
        shapes.extend(self.call_cos.iter().map(|co| co.hidden_shape(&self.layout).mask_shape()));
        shapes.push(self.wiring.hidden_shape(&self.layout).mask_shape());
        shapes
    }

    pub fn hidden_shapes(&self) -> Vec<crate::hidden::HiddenShape> {
        let mut shapes = vec![self.word_co.hidden_shape(&self.layout)];
        shapes.extend(self.mul_cos.iter().map(|co| co.hidden_shape(&self.layout)));
        shapes.extend(self.shout_cos.iter().map(|co| co.hidden_shape(&self.layout)));
        shapes.extend(self.arx_cos.iter().map(|co| co.hidden_shape(&self.layout)));
        shapes.extend(self.call_cos.iter().map(|co| co.hidden_shape(&self.layout)));
        shapes.push(self.wiring.hidden_shape(&self.layout));
        shapes
    }
}

fn hidden_word_bytes<E: MulField>(p: &HiddenProof<WordAndProof<E>, E>) -> usize {
    p.inner().byte_len() + p.added_bytes()
}

fn hidden_mul_bytes<E: MulField>(p: &HiddenProof<IntMulProof<E>, E>) -> usize {
    p.inner().byte_len() + p.added_bytes()
}

fn hidden_shout_bytes<E: MulField>(p: &HiddenProof<PointerLinkProof<E>, E>) -> usize {
    p.inner().byte_len() + p.added_bytes()
}

fn hidden_arx_bytes(p: &HiddenProof<ArxProof>) -> usize {
    p.inner().to_bytes().len() + p.added_bytes()
}

fn hidden_wiring_bytes<E: MulField>(p: &HiddenProof<WiringProof<E>, E>) -> usize {
    p.inner().byte_len() + p.added_bytes()
}

/// Hiding proof that some witness satisfies a [`LoadedSlabCircuit`] for a public `pub_io`, over
/// the challenge field `E`: the word rows, the multipliers, the lookups, the wiring, the masks, the
/// claim batch and the opening are `E`'s; arx programs and Keccak-f calls are `GF(2^320)`'s, so a
/// proof at another field has none ([`FIXED_COS`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlabCircuitProof<E: MulField = BinExt> {
    pub and_proof: HiddenProof<WordAndProof<E>, E>,
    pub mul_proofs: Vec<HiddenProof<IntMulProof<E>, E>>,
    pub shout_proofs: Vec<HiddenProof<PointerLinkProof<E>, E>>,
    /// One per arx program (the circuit's arx blocks grouped by program, in order of first block).
    pub arx_proofs: Vec<HiddenProof<ArxProof>>,
    /// One per called coprocessor other than arx.
    pub call_proofs: Vec<CallProof>,
    pub wiring_proof: HiddenProof<WiringProof<E>, E>,
    pub opening: ZkSlabOpening<E>,
}

impl<E: MulField> SlabCircuitProof<E> {
    pub fn byte_len(&self) -> usize {
        hidden_word_bytes(&self.and_proof)
            + self.mul_proofs.iter().map(hidden_mul_bytes).sum::<usize>()
            + self.shout_proofs.iter().map(hidden_shout_bytes).sum::<usize>()
            + self.arx_proofs.iter().map(hidden_arx_bytes).sum::<usize>()
            + self.call_proofs.iter().map(CallProof::byte_len).sum::<usize>()
            + hidden_wiring_bytes(&self.wiring_proof)
            + self.opening.byte_len()
    }
}

/// Prove `SlabCircuit.Sat pub_io witness` for the `numWords`-word Lean witness, binding
/// `(digest50, pub_io, context)` before the first challenge. Refuses an unsatisfying witness.
///
/// Under `ZKU1`, automatically retries from a fresh commitment with newly drawn
/// uniform words and mask pads if the opening's general-position coin check aborts.
pub fn prove_slab_circuit(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    witness: &[u64],
    context: &[u8],
    profile: BinZkProfile,
    dest: Destination,
    rng: &mut XofRng,
) -> Result<SlabCircuitProof, SlabCircuitError> {
    prove_slab_circuit_at(circuit, pub_io, witness, context, profile, dest, rng)
}

/// [`prove_slab_circuit`] over the challenge field `E` ([`SlabCircuitProof`]): a circuit with arx
/// programs or Keccak-f calls is refused at a field other than `GF(2^320)` ([`FIXED_COS`]).
pub fn prove_slab_circuit_at<E: MulField>(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    witness: &[u64],
    context: &[u8],
    profile: BinZkProfile,
    dest: Destination,
    rng: &mut XofRng,
) -> Result<SlabCircuitProof<E>, SlabCircuitError> {
    prove_slab_circuit_encoded(circuit, pub_io, witness, context, profile, dest, rng, FiberWire::Full)
}

/// Like [`prove_slab_circuit_at`], with an explicit fiber encoding agreed
/// out of band. `Reduced` requires one merged stage with 3–8 fold bits.
/// A schedule mismatch or insufficient rank returns a PCS shape error,
/// with no automatic switch to another encoding. Each fiber drops
/// E::WORDS base symbols recoverable from its authenticated fold. The
/// commitment, challenge sequence and pads are identical. Standard readers
/// still require `Full`; use [`verify_slab_circuit_encoded`] for this choice.
#[allow(clippy::too_many_arguments)]
pub fn prove_slab_circuit_encoded<E: MulField>(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    witness: &[u64],
    context: &[u8],
    profile: BinZkProfile,
    dest: Destination,
    rng: &mut XofRng,
    wire: FiberWire,
) -> Result<SlabCircuitProof<E>, SlabCircuitError> {
    circuit.prover_check(pub_io, witness)?;
    let map = circuit.page_map(witness)?;
    let plan = circuit.build_hiding_plan::<E>(pub_io, profile, dest, map.as_ref())?;
    prove_on_plan(circuit, pub_io, witness, context, profile, &crate::zk::PlanChoice::Table(dest), rng, plan, wire)
}

#[allow(clippy::too_many_arguments)]
fn prove_on_plan<E: MulField>(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    witness: &[u64],
    context: &[u8],
    profile: BinZkProfile,
    choice: &crate::zk::PlanChoice,
    rng: &mut XofRng,
    plan: SlabCircuitPlan<'_, E>,
    wire: FiberWire,
) -> Result<SlabCircuitProof<E>, SlabCircuitError> {
    let wiring = plan.wiring.explicit().over::<E>();
    let shapes = plan.shapes();
    let statement = circuit.statement_bytes(pub_io, context);
    let table = replay_table(rng, |r| circuit.fill_table_words(&plan, witness, &statement, r))?;
    #[cfg(feature = "vulkan")]
    let _reservation = crate::gpu::reserve_proof("slab proof");

    for _ in 0..MAX_GP_RETRIES {
        let mut t = BinTranscript::new(TRANSCRIPT_TAG);
        let mut prover = ZkSlabProver::<E>::commit_uniform_owned_at(
            plan.layout.clone(),
            table(),
            &table,
            &shapes,
            &statement,
            profile,
            choice,
            rng,
            &mut t,
        )
        .map_err(SlabCircuitError::Slab)?;
        let and_proof =
            prover.run_hidden(&plan.word_co, rng, &mut t).map_err(|e| slab_err(e, SlabCircuitError::WordOps))?;
        let mut mul_proofs = Vec::with_capacity(plan.mul_cos.len());
        for mul in &plan.mul_cos {
            mul_proofs.push(prover.run_hidden(mul, rng, &mut t).map_err(|e| slab_err(e, SlabCircuitError::IntMul))?);
        }
        let (shout_proofs, arx_proofs, call_proofs) = prove_fixed_hidden(&mut prover, &plan, rng, &mut t)?;
        let wiring_proof =
            prover.run_hidden(&wiring, rng, &mut t).map_err(|e| slab_err(e, SlabCircuitError::Wiring))?;
        let opening = match prover.open_uniform_encoded(wire, &mut t).map(ZkSlabOpening::Uniform) {
            Ok(opening) => opening,
            Err(ZkSlabError::GeneralPosition) => continue,
            Err(e) => return Err(SlabCircuitError::Slab(e)),
        };
        return Ok(SlabCircuitProof { and_proof, mul_proofs, shout_proofs, arx_proofs, call_proofs, wiring_proof, opening });
    }
    Err(SlabCircuitError::Slab(ZkSlabError::GeneralPosition))
}

/// The coprocessor of a link in a [`prove_slab_circuit_linked`] proof, and its proof.
pub type LinkProof = HiddenProof<crate::hidden::FieldPayload>;

impl SlabCircuitPlan<'_> {
    /// The table position of bit `bit` of witness word `word`.
    pub fn bit_position(&self, word: usize, bit: usize) -> usize {
        debug_assert!(bit < 64);
        64 * (self.layout.word_range(self.word_co.segment()).start + word) + bit
    }

    fn linked_shapes(&self) -> Vec<Vec<Vec<usize>>> {
        let mut shapes = self.shapes();
        shapes.push(LinearBitsCo::hidden_shape_for(&self.layout).mask_shape());
        shapes
    }
}

/// [`prove_slab_circuit`] with equations on the witness's bits that are known only after the
/// commitment: `link` gets the plan and the commitment's root, and returns them (the forms of MACs
/// under challenges another proof drew after that root). A commitment whose opening aborts on its
/// general-position check is made again, and `link` called again with the new root.
pub fn prove_slab_circuit_linked<Er>(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    witness: &[u64],
    context: &[u8],
    profile: BinZkProfile,
    dest: Destination,
    rng: &mut XofRng,
    mut link: impl FnMut(&SlabCircuitPlan<'_>, &[u8]) -> Result<LinearBitsCo, Er>,
) -> Result<Result<(SlabCircuitProof, LinkProof), Er>, SlabCircuitError> {
    circuit.prover_check(pub_io, witness)?;
    let map = circuit.page_map(witness)?;
    let plan = circuit.build_plan_in::<BinExt>(pub_io, map.as_ref())?;
    let wiring = plan.wiring.explicit();
    let shapes = plan.linked_shapes();
    let statement = circuit.statement_bytes(pub_io, context);
    let table = replay_table(rng, |r| circuit.fill_table_words(&plan, witness, &statement, r))?;
    for _ in 0..MAX_GP_RETRIES {
        let mut t = BinTranscript::new(LINKED_TRANSCRIPT_TAG);
        let mut prover = ZkSlabProver::commit_uniform_owned(
            plan.layout.clone(),
            table(),
            &table,
            &shapes,
            &statement,
            profile,
            &crate::zk::PlanChoice::Table(dest),
            rng,
            &mut t,
        )
        .map_err(SlabCircuitError::Slab)?;
        let linear = match link(&plan, &prover.commitment_root()) {
            Ok(linear) => linear,
            Err(e) => return Ok(Err(e)),
        };
        let and_proof =
            prover.run_hidden(&plan.word_co, rng, &mut t).map_err(|e| slab_err(e, SlabCircuitError::WordOps))?;
        let mut mul_proofs = Vec::with_capacity(plan.mul_cos.len());
        for mul in &plan.mul_cos {
            mul_proofs.push(prover.run_hidden(mul, rng, &mut t).map_err(|e| slab_err(e, SlabCircuitError::IntMul))?);
        }
        let (shout_proofs, arx_proofs, call_proofs) = prove_fixed_hidden(&mut prover, &plan, rng, &mut t)?;
        let wiring_proof =
            prover.run_hidden(&wiring, rng, &mut t).map_err(|e| slab_err(e, SlabCircuitError::Wiring))?;
        let link_proof =
            prover.run_hidden(&linear, rng, &mut t).map_err(|e| slab_err(e, SlabCircuitError::Linear))?;
        let opening = match prover.open_slab(&mut t) {
            Ok(opening) => opening,
            Err(ZkSlabError::GeneralPosition) => continue,
            Err(e) => return Err(SlabCircuitError::Slab(e)),
        };
        let proof = SlabCircuitProof { and_proof, mul_proofs, shout_proofs, arx_proofs, call_proofs, wiring_proof, opening };
        return Ok(Ok((proof, link_proof)));
    }
    Err(SlabCircuitError::Slab(ZkSlabError::GeneralPosition))
}

/// Verify a [`prove_slab_circuit_linked`] proof. `link` is given the plan and must return the same
/// equations, from challenges the caller has checked were drawn after
/// `proof.opening.commitment_root()`.
#[allow(clippy::too_many_arguments)]
pub fn verify_slab_circuit_linked<Er>(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    context: &[u8],
    profile: BinZkProfile,
    dest: Destination,
    proof: &SlabCircuitProof,
    link_proof: &LinkProof,
    link: impl FnOnce(&SlabCircuitPlan<'_>) -> Result<LinearBitsCo, Er>,
) -> Result<Result<(), Er>, SlabCircuitError> {
    let plan = circuit.build_plan_in::<BinExt>(pub_io, proof.call_proofs.iter().find_map(CallProof::page_map))?;
    if proof.mul_proofs.len() != plan.mul_cos.len()
        || proof.shout_proofs.len() != plan.shout_cos.len()
        || proof.arx_proofs.len() != plan.arx_cos.len()
        || proof.call_proofs.len() != plan.call_cos.len()
    {
        return Err(SlabCircuitError::ProofShape);
    }
    let linear = match link(&plan) {
        Ok(linear) => linear,
        Err(e) => return Ok(Err(e)),
    };
    let statement = circuit.statement_bytes(pub_io, context);
    verify_hiding_rust(&plan, &statement, profile, dest, proof, Some((&linear, link_proof)), FiberWire::Full)?;
    Ok(Ok(()))
}

/// The hiding runs of the lookups, arx programs and Keccak-f calls of `plan`, in the prover's
/// order: the lookups at `E`; the arx programs and calls at `GF(2^320)`, a plan at another field
/// with any of them refused ([`FIXED_COS`]).
#[allow(clippy::type_complexity)]
fn prove_fixed_hidden<E: MulField>(
    prover: &mut ZkSlabProver<E>,
    plan: &SlabCircuitPlan<'_, E>,
    rng: &mut XofRng,
    t: &mut BinTranscript,
) -> Result<(Vec<HiddenProof<PointerLinkProof<E>, E>>, Vec<HiddenProof<ArxProof>>, Vec<CallProof>), SlabCircuitError> {
    let mut shout_proofs = Vec::with_capacity(plan.shout_cos.len());
    for co in &plan.shout_cos {
        shout_proofs.push(prover.run_hidden(co, rng, t).map_err(|e| slab_err(e, SlabCircuitError::Shout))?);
    }
    if plan.arx_cos.is_empty() && plan.call_cos.is_empty() {
        return Ok((shout_proofs, Vec::new(), Vec::new()));
    }
    let prover = (prover as &mut dyn core::any::Any).downcast_mut::<ZkSlabProver>().ok_or(SlabCircuitError::Unsupported(FIXED_COS))?;
    let mut arx_proofs = Vec::with_capacity(plan.arx_cos.len());
    for co in &plan.arx_cos {
        arx_proofs.push(prover.run_hidden(co, rng, t).map_err(|e| slab_err(e, SlabCircuitError::Arx))?);
    }
    let mut call_proofs = Vec::with_capacity(plan.call_cos.len());
    for co in &plan.call_cos {
        call_proofs.push(match co {
            CallCo::KeccakF(k) => {
                CallProof::KeccakF(prover.run_hidden(k, rng, t).map_err(|e| slab_err(e, SlabCircuitError::Keccak))?)
            }
            CallCo::Mem(m) => CallProof::Mem(prover.run_hidden(m, rng, t).map_err(|e| slab_err(e, SlabCircuitError::Memory))?),
        });
    }
    Ok((shout_proofs, arx_proofs, call_proofs))
}

/// Verify a [`SlabCircuitProof`] against the pinned circuit, the public `pub_io` and `context`.
pub fn verify_slab_circuit(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    context: &[u8],
    profile: BinZkProfile,
    dest: Destination,
    proof: &SlabCircuitProof,
) -> Result<(), SlabCircuitError> {
    verify_slab_circuit_receivers(circuit, pub_io, context, profile, dest, proof, Receivers::Rust, FiberWire::Full, None)
}

/// [`verify_slab_circuit`] with its sequence, receivers, product checks, claim batch and bank fold
/// run by `receivers`. With [`Receivers::Lean`] what runs is `Dsig.Verifier.FlatC.verify` and what it
/// calls, compiled, which `Dsig.Verifier.FlatCHidEnd.accepts` is about; a plan with lookups or Keccak-f
/// calls, whose receivers are not compiled Lean, is then refused ([`COMPILED_RECEIVERS`]).
pub fn verify_slab_circuit_by(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    context: &[u8],
    profile: BinZkProfile,
    dest: Destination,
    proof: &SlabCircuitProof,
    receivers: Receivers,
) -> Result<(), SlabCircuitError> {
    verify_slab_circuit_receivers(circuit, pub_io, context, profile, dest, proof, receivers, FiberWire::Full, None)
}

/// [`verify_slab_circuit`] by the receivers compiled from Lean wherever they take the plan, and by the
/// Rust ones for a plan with lookups or Keccak-f calls ([`COMPILED_RECEIVERS`]); who ran. For a checker
/// that says what was checked: on one core a guest's proof takes 137 ms by the compiled receivers and
/// 38 by the Rust ones.
pub fn verify_slab_circuit_compiled(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    context: &[u8],
    profile: BinZkProfile,
    dest: Destination,
    proof: &SlabCircuitProof,
) -> Result<Receivers, SlabCircuitError> {
    let by = |r| verify_slab_circuit_by(circuit, pub_io, context, profile, dest, proof, r).map(|()| r);
    match by(Receivers::Lean) {
        Err(SlabCircuitError::Unsupported(COMPILED_RECEIVERS)) => by(Receivers::Rust),
        ran => ran,
    }
}

/// [`verify_slab_circuit`] over the challenge field `E` ([`prove_slab_circuit_at`]).
pub fn verify_slab_circuit_at<E: MulField>(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    context: &[u8],
    profile: BinZkProfile,
    dest: Destination,
    proof: &SlabCircuitProof<E>,
) -> Result<(), SlabCircuitError> {
    verify_slab_circuit_receivers(circuit, pub_io, context, profile, dest, proof, Receivers::Rust, FiberWire::Full, None)
}

/// Verify using the caller's configured fiber encoding. No negotiation
/// or fallback on proof contents. The reduced codec reconstructs the
/// omitted words before checking the Merkle paths and fold equations.
pub fn verify_slab_circuit_encoded<E: MulField>(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    context: &[u8],
    profile: BinZkProfile,
    dest: Destination,
    proof: &SlabCircuitProof<E>,
    wire: FiberWire,
) -> Result<(), SlabCircuitError> {
    verify_slab_circuit_receivers(circuit, pub_io, context, profile, dest, proof, Receivers::Rust, wire, None)
}

/// [`verify_slab_circuit`] over the field `E`, by `receivers`. The sequence up to the opening is
/// that of the Lean definition `Dsig.Verifier.FlatC.verify` in its hiding ending
/// ([`verify_hiding_flat`]), run by `receivers`; a plan with lookups or Keccak-f calls, whose receivers are not
/// compiled Lean, runs the Rust sequence [`verify_hiding_rust`].
#[allow(clippy::too_many_arguments)]
fn verify_slab_circuit_receivers<E: MulField>(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    context: &[u8],
    profile: BinZkProfile,
    dest: Destination,
    proof: &SlabCircuitProof<E>,
    receivers: Receivers,
    wire: FiberWire,
    recording: Option<&mut recording::Flat<E>>,
) -> Result<(), SlabCircuitError> {
    // `DSIG_SLAB_TRACE=1`: the wall time of each stage, by name `verify: <stage>`.
    let mut laps = crate::slab::PhaseTimer::start();
    let plan = circuit.build_hiding_plan::<E>(pub_io, profile, dest, proof.call_proofs.iter().find_map(CallProof::page_map))?;
    if proof.mul_proofs.len() != plan.mul_cos.len()
        || proof.shout_proofs.len() != plan.shout_cos.len()
        || proof.arx_proofs.len() != plan.arx_cos.len()
        || proof.call_proofs.len() != plan.call_cos.len()
    {
        return Err(SlabCircuitError::ProofShape);
    }
    let statement = circuit.statement_bytes(pub_io, context);
    if wire == FiberWire::Reduced || !plan.shout_cos.is_empty() || !plan.call_cos.is_empty() {
        if receivers == Receivers::Lean {
            return Err(SlabCircuitError::Unsupported(COMPILED_RECEIVERS));
        }
        return verify_hiding_rust(&plan, &statement, profile, dest, proof, None, wire);
    }
    let runs = hiding_runs(&plan, proof)?;
    laps.lap("verify: plan");
    verify_hiding_flat(&plan.layout, &plan.shapes(), &proof.opening, TRANSCRIPT_TAG, &statement, profile, dest, runs, receivers, recording)?;
    laps.lap("verify: sequence and opening");
    Ok(())
}

/// The flat verifier's runs of a hiding proof on `plan` (no lookups, no Keccak-f calls), in the
/// prover's order: the word rows, each multiplier, each arx program (at `GF(2^320)` only), the
/// wiring.
#[allow(clippy::type_complexity)]
fn hiding_runs<'p, E: MulField>(
    plan: &SlabCircuitPlan<'_, E>,
    proof: &'p SlabCircuitProof<E>,
) -> Result<Vec<FlatRun<'p, Recorder<'p, E>, E>>, SlabCircuitError> {
    let layout = &plan.layout;
    let mut runs = vec![hidden_run(&plan.word_co, layout, &proof.and_proof, |x| plan.word_co.flat_run(layout, x)).map_err(SlabCircuitError::WordOps)?];
    for (co, x) in plan.mul_cos.iter().zip(&proof.mul_proofs) {
        runs.push(hidden_run(co, layout, x, |x| co.flat_run(layout, x)).map_err(SlabCircuitError::IntMul)?);
    }
    if !plan.arx_cos.is_empty() {
        let runs = runs_at_320(&mut runs).ok_or(SlabCircuitError::Unsupported(FIXED_COS))?;
        for (co, x) in plan.arx_cos.iter().zip(&proof.arx_proofs) {
            runs.push(hidden_run(co, layout, x, |x| co.flat_run(layout, x)).map_err(SlabCircuitError::Arx)?);
        }
    }
    let wiring = plan.wiring.explicit().over::<E>();
    runs.push(hidden_run(&wiring, layout, &proof.wiring_proof, |x| plan.wiring.flat_run(false, layout, x)).map_err(SlabCircuitError::Wiring)?);
    Ok(runs)
}

/// `runs` as the flat verifier's runs at `GF(2^320)` when `E` is `BinExt`
/// ([`crate::hidden::is_320`]): where the arx programs' runs, which are `GF(2^320)`'s, join them.
#[allow(clippy::type_complexity)]
fn runs_at_320<'v, 'p, E: MulField>(
    runs: &'v mut Vec<FlatRun<'p, Recorder<'p, E>, E>>,
) -> Option<&'v mut Vec<FlatRun<'p, Recorder<'p>>>> {
    // SAFETY: `E` and `BinExt` are the same type, so the two vectors are one type.
    crate::hidden::is_320::<E>().then(|| unsafe { &mut *(runs as *mut Vec<FlatRun<'p, Recorder<'p, E>, E>>).cast::<Vec<FlatRun<'p, Recorder<'p>>>>() })
}

/// One coprocessor's hiding run of the flat verifier: its run on the proof's padded payload
/// (`run`, the coprocessor's `flat_run` in the hiding mode) with its bank block's shape and the
/// proof's products, cross terms and opened values.
#[allow(clippy::type_complexity)]
fn hidden_run<'p, E: MulField, C: Coprocessor<E>, Er>(
    co: &C,
    layout: &Layout,
    proof: &'p HiddenProof<C::Proof, E>,
    run: impl FnOnce(&C::Proof) -> Result<FlatRun<'p, Recorder<'p, E>, E>, Er>,
) -> Result<FlatRun<'p, Recorder<'p, E>, E>, Er> {
    let mut r = run(proof.inner())?;
    r.hid = crate::flat_lean::HidRun::new(co.hidden_shape(layout), proof.products(), proof.cross(), proof.opened());
    Ok(r)
}

/// The hiding verifier of a slab whose receivers `crate::flat_lean` has, as `FlatC.verify` in its
/// hiding ending (`crate::flat_lean::verify_hiding`): the binding words are what
/// `BinTranscript::new(tag)` and `zk::bind_uniform_statement` absorb, each run's bank block is laid
/// out from `shapes` as `ZkSlabVerifier` lays it (one block per coprocessor, the claim batch's
/// `2 bit_vars` slots after them), the runs in the prover's order with their product checks, then
/// the hiding claim batch on the reserved layout and the bank fold; the uniform opening is checked
/// on the reduced claim and the bank's word claim. A refusal of the sequence is
/// [`SlabCircuitError::Refused`].
#[allow(clippy::too_many_arguments)]
fn verify_hiding_flat<'p, E: MulField>(
    layout: &Layout,
    shapes: &[Vec<Vec<usize>>],
    opening: &ZkSlabOpening<E>,
    tag: &[u8],
    statement: &[u8],
    profile: BinZkProfile,
    dest: Destination,
    mut runs: Vec<FlatRun<'p, Recorder<'p, E>, E>>,
    receivers: Receivers,
    mut recording: Option<&mut recording::Flat<E>>,
) -> Result<(), SlabCircuitError> {
    use dsig_binfield::zk_masks::MaskLayout;
    let ZkSlabOpening::Uniform(o) = opening;
    if o.profile != profile {
        return Err(SlabCircuitError::Slab(ZkSlabError::ProfileMismatch));
    }
    if runs.len() != shapes.len() {
        return Err(SlabCircuitError::Slab(ZkSlabError::Masks));
    }
    let mut slot = 0usize;
    for (run, cop) in runs.iter_mut().zip(shapes) {
        if run.hid.mask_shape() != *cop {
            return Err(SlabCircuitError::Slab(ZkSlabError::Masks));
        }
        let mut base = None;
        for degrees in cop {
            let (l, next) = MaskLayout::at(slot, degrees);
            base.get_or_insert(l.offsets[0]);
            slot = next;
        }
        run.hid.base = base.ok_or(SlabCircuitError::Slab(ZkSlabError::Masks))?;
    }
    let (plan, reserved) =
        crate::zk::resolve_uniform_plan_at::<E>(layout, slot, crate::zk::uniform_target(profile), &crate::zk::PlanChoice::Table(dest))
            .map_err(SlabCircuitError::Slab)?;
    let (batch_layout, num_masks) = MaskLayout::at(slot, &[2 * plan.params.bit_vars - 1]);
    let mut binding = Vec::new();
    let mut h = crate::hidden::PublicHeader::recording(&mut binding);
    h.absorb_word(b"format", dsig_binfield::transcript::FORMAT_WORD);
    h.absorb_header(b"context", tag);
    binding.extend(crate::zk::uniform_statement_words(&plan, shapes, num_masks, statement, layout, profile, &o.commitment));
    let claims: usize = runs.iter().map(|r| r.claims.len()).sum();
    if claims == 0 {
        return Err(SlabCircuitError::Slab(ZkSlabError::Masks));
    }
    let (words, sent) = crate::claim_batch::flat_batch(&reserved, claims, &o.batch).map_err(|_| SlabCircuitError::Slab(ZkSlabError::Batch))?;
    let ending = crate::flat_lean::Ending::Hiding { words, sent, base: batch_layout.offsets[0], slots: num_masks };
    if let Some(flat) = recording.as_deref_mut() {
        flat.capture(&binding, &runs, &ending);
    }
    let (mut t, verdict) = crate::flat_lean::verify_hiding(&binding, runs, ending, receivers).ok_or(SlabCircuitError::Refused)?;
    if let Some(flat) = recording {
        flat.opening = dsig_field::duplex::duplex_tap_cursor();
    }
    let reduced = verdict.reduced.ok_or(SlabCircuitError::Refused)?;
    let word_claim = verdict.bank.map(|q| crate::zk::bank_word_claim(&reserved, q));
    // The opening's parameters and root are among the binding words the compiled sequence
    // absorbed; `bind_with` on a scratch transcript only makes the token that says so.
    // Keep this second duplex out of recordings of the verifier's transcript.
    let bound = dsig_field::duplex::without_duplex_tap(|| {
        dsig_binfield::pcs::BoundStatement::bind_with(&plan.params, &o.commitment, &mut BinTranscript::new(b""), b"", b"", |_| {}, |_| {})
    });
    plan.verify_bound_encoded(&bound, &o.commitment, &[reduced], word_claim.as_ref(), &o.pcs, dsig_binfield::pcs::FiberWire::Full, &mut t)
        .map_err(|e| SlabCircuitError::Slab(ZkSlabError::Pcs(e)))
}

/// The Rust sequence of a hiding proof whose plan has lookups or Keccak-f calls: the coprocessors'
/// verifiers in order on one transcript ([`ZkSlabVerifier`]), then the opening. The lookups run at
/// `E`; the arx programs and Keccak-f calls at `GF(2^320)` only ([`FIXED_COS`]). A linked proof
/// ([`prove_slab_circuit_linked`]) has its equations last, under its own transcript label.
fn verify_hiding_rust<E: MulField>(
    plan: &SlabCircuitPlan<'_, E>,
    statement: &[u8],
    profile: BinZkProfile,
    dest: Destination,
    proof: &SlabCircuitProof<E>,
    link: Option<(&LinearBitsCo, &LinkProof)>,
    wire: FiberWire,
) -> Result<(), SlabCircuitError> {
    let mut t = BinTranscript::new(if link.is_some() { LINKED_TRANSCRIPT_TAG } else { TRANSCRIPT_TAG });
    let mut shapes = plan.shapes();
    if link.is_some() {
        shapes.push(LinearBitsCo::hidden_shape_for(&plan.layout).mask_shape());
    }
    let mut verifier =
        ZkSlabVerifier::new_for_opening(plan.layout.clone(), &shapes, &proof.opening, statement, profile, &crate::zk::PlanChoice::Table(dest), &mut t)
            .map_err(SlabCircuitError::Slab)?;
    verifier
        .run_hidden(&plan.word_co, &proof.and_proof, &mut t)
        .map_err(|e| slab_err(e, SlabCircuitError::WordOps))?;
    for (mul, mul_proof) in plan.mul_cos.iter().zip(&proof.mul_proofs) {
        verifier.run_hidden(mul, mul_proof, &mut t).map_err(|e| slab_err(e, SlabCircuitError::IntMul))?;
    }
    for (co, shout_proof) in plan.shout_cos.iter().zip(&proof.shout_proofs) {
        verifier.run_hidden(co, shout_proof, &mut t).map_err(|e| slab_err(e, SlabCircuitError::Shout))?;
    }
    if !plan.arx_cos.is_empty() || !plan.call_cos.is_empty() {
        let fixed = (&mut verifier as &mut dyn core::any::Any)
            .downcast_mut::<ZkSlabVerifier>()
            .ok_or(SlabCircuitError::Unsupported(FIXED_COS))?;
        for (co, arx_proof) in plan.arx_cos.iter().zip(&proof.arx_proofs) {
            fixed.run_hidden(co, arx_proof, &mut t).map_err(|e| slab_err(e, SlabCircuitError::Arx))?;
        }
        for (co, call_proof) in plan.call_cos.iter().zip(&proof.call_proofs) {
            match (co, call_proof) {
                (CallCo::KeccakF(k), CallProof::KeccakF(p)) => {
                    fixed.run_hidden(k, p, &mut t).map_err(|e| slab_err(e, SlabCircuitError::Keccak))?;
                }
                (CallCo::Mem(m), CallProof::Mem(p)) => {
                    fixed.run_hidden(m, p, &mut t).map_err(|e| slab_err(e, SlabCircuitError::Memory))?;
                }
                _ => return Err(SlabCircuitError::ProofShape),
            }
        }
    }
    verifier
        .run_hidden(&plan.wiring.explicit().over::<E>(), &proof.wiring_proof, &mut t)
        .map_err(|e| slab_err(e, SlabCircuitError::Wiring))?;
    if let Some((linear, link_proof)) = link {
        (&mut verifier as &mut dyn core::any::Any)
            .downcast_mut::<ZkSlabVerifier>()
            .ok_or(SlabCircuitError::Unsupported(FIXED_COS))?
            .run_hidden(linear, link_proof, &mut t)
            .map_err(|e| slab_err(e, SlabCircuitError::Linear))?;
    }
    let ZkSlabOpening::Uniform(o) = &proof.opening;
    verifier.finish_uniform_encoded(o, wire, &mut t).map_err(SlabCircuitError::Slab)
}

// ------------------------------------------------------------------------------------------------
// Transparent proofs: public data (chain data), proved in the clear
// ------------------------------------------------------------------------------------------------

const TRANSPARENT_TRANSCRIPT_TAG: &[u8] = b"dsig-slab/slab-circuit/transparent/v1";

/// Transparent proof of a slab circuit, for data that is public anyway (a Solana bank's images
/// and hashes are chain data): every coprocessor of [`LoadedSlabCircuit::build_plan`] proved in
/// the clear by a [`SlabProver`], and the claims opened directly by the commitment's opening (its
/// ring-switching step batches them by powers of one challenge; no claim batch, so the table is
/// summed over once). The opening uses the rows of the proof's destination
/// ([`BinPcsParams::for_destination`]): [`Destination::Offchain`] for a proof that a receiver
/// checks natively or that is only folded (rate 1/2 at `Everyday80`), [`Destination::Chain`] for
/// one posted or recursed over. Soundness is the circuit's, as for [`SlabCircuitProof`]; it hides
/// nothing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlabCircuitTransparentProof<E: MulField = BinExt> {
    pub word_proof: WordAndProof<E>,
    pub mul_proofs: Vec<IntMulProof<E>>,
    pub shout_proofs: Vec<PointerLinkProof<E>>,
    /// One per arx program.
    pub arx_proofs: Vec<ArxProof>,
    /// One per called coprocessor other than arx.
    pub call_proofs: Vec<CallTransparentProof>,
    pub wiring_proof: WiringProof<E>,
    pub opening: SlabOpening<E>,
}

impl<E: MulField> SlabCircuitTransparentProof<E> {
    const WIRE_TAG: &'static [u8; 4] = b"SLT1";

    /// Bytes on the wire: the length of [`Self::to_bytes`], the tag, each member's own wire form
    /// with its length word, and a count word before each list.
    pub fn byte_len(&self) -> usize {
        let framed = |n: usize| COUNT_BYTES + n;
        let list = |lens: &mut dyn Iterator<Item = usize>| COUNT_BYTES + lens.map(framed).sum::<usize>();
        COUNT_BYTES
            + framed(self.word_proof.to_bytes().len())
            + list(&mut self.mul_proofs.iter().map(IntMulProof::<E>::byte_len))
            + list(&mut self.shout_proofs.iter().map(|p| p.to_bytes().len()))
            + list(&mut self.arx_proofs.iter().map(|p| p.to_bytes().len()))
            + list(&mut self.call_proofs.iter().map(CallTransparentProof::byte_len))
            + framed(self.wiring_proof.wire_len())
            + framed(self.opening.byte_len())
    }

    /// `SLT1`: the word proof, the multiplication, lookup, arx and call proofs (each list a count,
    /// then each proof), the wiring proof and the opening, every proof in its own wire form after
    /// its length.
    pub fn to_bytes(&self) -> Vec<u8> {
        fn part(w: &mut Writer, bytes: &[u8]) {
            w.count(bytes.len());
            w.part(bytes);
        }
        fn list<P>(w: &mut Writer, ps: &[P], bytes: impl Fn(&P) -> Vec<u8>) {
            w.count(ps.len());
            ps.iter().for_each(|p| part(w, &bytes(p)));
        }
        let mut w = Writer::with_capacity(self.byte_len());
        w.tag(Self::WIRE_TAG);
        part(&mut w, &self.word_proof.to_bytes());
        list(&mut w, &self.mul_proofs, IntMulProof::<E>::to_bytes);
        list(&mut w, &self.shout_proofs, PointerLinkProof::<E>::to_bytes);
        list(&mut w, &self.arx_proofs, ArxProof::to_bytes);
        list(&mut w, &self.call_proofs, CallTransparentProof::to_bytes);
        part(&mut w, &self.wiring_proof.to_bytes());
        part(&mut w, &self.opening.to_bytes());
        w.finish()
    }
}

impl SlabCircuitTransparentProof {
    /// The inverse of [`Self::to_bytes`]; `None` unless `bytes` is exactly one proof.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        fn part<'a>(r: &mut WireReader<'a>) -> Option<&'a [u8]> {
            let n = r.count_within(usize::MAX, 1)?;
            r.part(n)
        }
        fn list<P>(r: &mut WireReader<'_>, read: impl Fn(&[u8]) -> Option<P>) -> Option<Vec<P>> {
            let n = r.count_within(usize::MAX, COUNT_BYTES)?;
            (0..n).map(|_| read(part(r)?)).collect()
        }
        let mut r = WireReader::new(bytes);
        r.tag(Self::WIRE_TAG)?;
        let word_proof = WordAndProof::from_bytes(part(&mut r)?)?;
        let mul_proofs = list(&mut r, IntMulProof::from_bytes)?;
        let shout_proofs = list(&mut r, PointerLinkProof::from_bytes)?;
        let arx_proofs = list(&mut r, ArxProof::from_bytes)?;
        let call_proofs = list(&mut r, CallTransparentProof::from_bytes)?;
        let wiring_proof = WiringProof::from_bytes(part(&mut r)?)?;
        let opening_bytes = part(&mut r)?;
        let opening = SlabOpening::from_bytes(opening_bytes)?;
        r.finish()?;
        // The opening's last part reads to its end: one form per opening.
        (opening.to_bytes() == opening_bytes).then_some(Self {
            word_proof,
            mul_proofs,
            shout_proofs,
            arx_proofs,
            call_proofs,
            wiring_proof,
            opening,
        })
    }
}

fn transparent_params(layout: &Layout, target: BinTarget, dest: Destination) -> Result<BinPcsParams, SlabCircuitError> {
    BinPcsParams::for_destination(layout.committed_vars(), target, dest)
        .map_err(|e| SlabCircuitError::Transparent(SlabError::Pcs(e)))
}

/// The least `i < n` with `!holds(i)`, the indices checked in parallel.
fn first_failing(n: usize, min_chunk: usize, holds: impl Fn(usize) -> bool + Sync) -> Option<usize> {
    par::fold_range(n, min_chunk, || None, |found: Option<usize>, i| found.or_else(|| (!holds(i)).then_some(i)), |a, b| a.or(b))
}

/// Committed table retained alongside [`prove_slab_circuit_transparent_with_table`].
pub struct CommittedSlabTable {
    pub table: crate::slab::RetainedSlabTable,
    /// Word offset of witness word `w[0]` inside `table.words()`.
    pub words_word_offset: usize,
    /// The word receiver's claim of the proof ([`verify_slab_circuit_transparent_words_claim`]).
    pub words_claim: crate::slab::Claim,
}

/// Prove `circuit` on `witness` transparently at `target` with `dest`'s rows. Refuses an
/// unsatisfying witness.
#[allow(clippy::too_many_arguments)]
pub fn prove_slab_circuit_transparent(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    witness: &[u64],
    context: &[u8],
    target: BinTarget,
    dest: Destination,
    rng: &mut XofRng,
) -> Result<SlabCircuitTransparentProof, SlabCircuitError> {
    prove_slab_circuit_transparent_at(circuit, pub_io, witness, context, target, dest, rng)
}

/// [`prove_slab_circuit_transparent`], also returning the committed table so secondary word
/// openings against `proof.opening.commitment` do not recommit the table.
#[allow(clippy::too_many_arguments)]
pub fn prove_slab_circuit_transparent_with_table(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    witness: &[u64],
    context: &[u8],
    target: BinTarget,
    dest: Destination,
    rng: &mut XofRng,
) -> Result<(SlabCircuitTransparentProof, CommittedSlabTable), SlabCircuitError> {
    let (proof, table) = prove_transparent_inner::<BinExt>(circuit, pub_io, witness, context, target, dest, rng, true, true)?;
    Ok((proof, table.expect("retained table requested")))
}

/// [`prove_slab_circuit_transparent`] over the challenge field `E`: the word rows, the
/// multipliers, the lookups, the wiring and the opening are `E`'s. A circuit with arx programs or
/// Keccak-f calls is refused at a field other than `GF(2^320)` ([`FIXED_COS`]).
#[allow(clippy::too_many_arguments)]
pub fn prove_slab_circuit_transparent_at<E: MulField>(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    witness: &[u64],
    context: &[u8],
    target: BinTarget,
    dest: Destination,
    rng: &mut XofRng,
) -> Result<SlabCircuitTransparentProof<E>, SlabCircuitError> {
    prove_transparent_at(circuit, pub_io, witness, context, target, dest, rng, true)
}

/// [`prove_slab_circuit_transparent`], the claims opened directly (`direct`) or through the claim
/// batch ([`SlabProver::open`]); the tests measure both.
#[cfg(test)]
#[allow(clippy::too_many_arguments)]
fn prove_transparent_opened(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    witness: &[u64],
    context: &[u8],
    target: BinTarget,
    dest: Destination,
    rng: &mut XofRng,
    direct: bool,
) -> Result<SlabCircuitTransparentProof, SlabCircuitError> {
    prove_transparent_at(circuit, pub_io, witness, context, target, dest, rng, direct)
}

/// What a plan at a field other than `GF(2^320)` cannot run yet.
pub const FIXED_COS: &str = "arx programs, Keccak-f calls and a transparent proof's batched opening run over GF(2^320) only";

/// What a verifier that asks for the compiled receivers cannot take: a plan with receivers that are
/// not compiled Lean.
pub const COMPILED_RECEIVERS: &str = "lookups and Keccak-f calls have no receiver compiled from Lean";

/// What a proof with [`ExtraClaims`] cannot have: lookups or Keccak-f calls, whose receivers are
/// not in the compiled sequence.
pub const EXTRA_CLAIMS: &str = "extra claims are opened with proofs that have no lookups and no Keccak-f calls";

/// What a plan at a field other than `GF(2^320)` refuses of a circuit's multiplication rows: a
/// row of the circuit holds modulo `2^320 - 1` (Lean `SlabCircuit.Sat`, `SumRow.Sat 320`), and
/// modulo the order of a smaller field it says the same only when neither side reaches that
/// order ([`SumShape::exact_at`], Lean `shapeExactAt`, `SumRow.exact_of_exactAt`).
pub const INEXACT_ROWS: &str = "a multiplication row not exact at the field (SumShape::exact_at) runs over GF(2^320) only";

/// `x` as `U` when they are one type (a field's instance of a generic, decided per instance when
/// it is compiled), else `x` back.
fn same_type<T: 'static, U: 'static>(x: T) -> Result<U, T> {
    let mut slot = Some(x);
    match (&mut slot as &mut dyn core::any::Any).downcast_mut::<Option<U>>() {
        Some(u) => Ok(u.take().expect("the value is there")),
        None => Err(slot.expect("the value is there")),
    }
}

/// The lookups, arx programs and Keccak-f calls of `plan`, in the prover's order: the lookups at
/// `E`; the arx programs and calls at `GF(2^320)`, a plan at another field with any of them
/// refused ([`FIXED_COS`]).
#[allow(clippy::type_complexity)]
fn prove_fixed_cos<E: MulField>(
    p: &mut SlabProver<E>,
    plan: &SlabCircuitPlan<'_, E>,
    rng: &mut XofRng,
    t: &mut BinTranscript,
) -> Result<(Vec<PointerLinkProof<E>>, Vec<ArxProof>, Vec<CallTransparentProof>), SlabCircuitError> {
    let mut shout_proofs = Vec::with_capacity(plan.shout_cos.len());
    for co in &plan.shout_cos {
        shout_proofs.push(p.run(co, rng, t).map_err(|e| tr_err(e, SlabCircuitError::Shout))?);
    }
    if plan.arx_cos.is_empty() && plan.call_cos.is_empty() {
        return Ok((shout_proofs, Vec::new(), Vec::new()));
    }
    let p = (p as &mut dyn core::any::Any).downcast_mut::<SlabProver>().ok_or(SlabCircuitError::Unsupported(FIXED_COS))?;
    let mut arx_proofs = Vec::with_capacity(plan.arx_cos.len());
    for co in &plan.arx_cos {
        arx_proofs.push(p.run(co, rng, t).map_err(|e| tr_err(e, SlabCircuitError::Arx))?);
    }
    let mut call_proofs = Vec::with_capacity(plan.call_cos.len());
    for co in &plan.call_cos {
        call_proofs.push(match co {
            CallCo::KeccakF(k) => CallTransparentProof::KeccakF(p.run(k, rng, t).map_err(|e| tr_err(e, SlabCircuitError::Keccak))?),
            CallCo::Mem(m) => CallTransparentProof::Mem(p.run(m, rng, t).map_err(|e| tr_err(e, SlabCircuitError::Memory))?),
        });
    }
    Ok((shout_proofs, arx_proofs, call_proofs))
}

/// [`prove_transparent_opened`] over the challenge field `E`.
#[allow(clippy::too_many_arguments)]
fn prove_transparent_at<E: MulField>(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    witness: &[u64],
    context: &[u8],
    target: BinTarget,
    dest: Destination,
    rng: &mut XofRng,
    direct: bool,
) -> Result<SlabCircuitTransparentProof<E>, SlabCircuitError> {
    prove_transparent_inner(circuit, pub_io, witness, context, target, dest, rng, direct, false).map(|(p, _)| p)
}

#[allow(clippy::too_many_arguments)]
fn prove_transparent_inner<E: MulField>(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    witness: &[u64],
    context: &[u8],
    target: BinTarget,
    dest: Destination,
    rng: &mut XofRng,
    direct: bool,
    retain_table: bool,
) -> Result<(SlabCircuitTransparentProof<E>, Option<CommittedSlabTable>), SlabCircuitError> {
    let mut pending = begin_transparent::<E>(circuit, pub_io, witness, context, target, dest, rng, direct)?;
    let words_word_offset = pending.table.layout.word_range(pending.table.words).start;
    let words_claim = pending.prover.collected_claims().first().cloned().filter(|_| retain_table).and_then(|c| same_type(c).ok());
    let (p, t) = (pending.prover, &mut pending.t);
    let (opening, retained) = if direct && retain_table {
        let (op, table) = p.open_direct_retaining_table(t).map_err(|e| SlabCircuitError::Transparent(SlabError::Pcs(e)))?;
        (op, words_claim.map(|words_claim| CommittedSlabTable { table, words_word_offset, words_claim }))
    } else if direct {
        (p.open_direct(t).map_err(|e| SlabCircuitError::Transparent(SlabError::Pcs(e)))?, None)
    } else {
        let p: SlabProver = same_type(p).map_err(|_| SlabCircuitError::Unsupported(FIXED_COS))?;
        (crate::hidden::from_320(p.open(t).map_err(|e| SlabCircuitError::Transparent(SlabError::Pcs(e)))?), None)
    };
    Ok((pending.parts.with_opening(opening), retained))
}

/// The coprocessors' proofs of a transparent proof, before its opening.
struct TransparentParts<E: MulField = BinExt> {
    word_proof: WordAndProof<E>,
    mul_proofs: Vec<IntMulProof<E>>,
    shout_proofs: Vec<PointerLinkProof<E>>,
    arx_proofs: Vec<ArxProof>,
    call_proofs: Vec<CallTransparentProof>,
    wiring_proof: WiringProof<E>,
}

impl<E: MulField> TransparentParts<E> {
    fn with_opening(self, opening: SlabOpening<E>) -> SlabCircuitTransparentProof<E> {
        let Self { word_proof, mul_proofs, shout_proofs, arx_proofs, call_proofs, wiring_proof } = self;
        SlabCircuitTransparentProof { word_proof, mul_proofs, shout_proofs, arx_proofs, call_proofs, wiring_proof, opening }
    }
}

/// Where a transparent proof of a circuit keeps its witness words: the committed table's layout and
/// opening parameters, and the segment holding the words. A function of the circuit and the
/// opening's row ([`LoadedSlabCircuit::transparent_table`]).
#[derive(Clone, Debug)]
pub struct TransparentTable {
    pub layout: Layout,
    pub params: BinPcsParams,
    pub words: SegId,
}

/// Claims on a transparent proof's committed table that another protocol over the same commitment
/// left, to be opened in the proof's one opening beside its own. `bound` is what that protocol's
/// transcript ended on; it is absorbed with the claims before the opening's first challenge.
///
/// One opening speaks of one codeword, so the claims are about the words the proof is about.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExtraClaims {
    pub bound: [u8; 32],
    pub claims: Vec<crate::slab::Claim>,
}

impl ExtraClaims {
    /// Absorb `bound` at the block boundary where a proof without extra claims starts its opening.
    fn absorb_bound(&self, t: &mut BinTranscript) {
        t.align();
        t.absorb_header(b"dsig-slab/extra-claims", &self.bound);
    }

    /// Absorb `bound`, then the claims' count, points and values ([`SlabProver::push_claims`]).
    fn absorb(&self, t: &mut BinTranscript) {
        self.absorb_bound(t);
        crate::claim_batch::BoundClaims::empty().bind_external(&self.claims, t);
        t.align();
    }
}

/// A transparent proof whose table is committed and whose coprocessors have run, waiting for its
/// opening: a protocol over several proofs' commitments runs between the two and hands each proof
/// the claims it left ([`Self::finish`]). Holds the committed table and the commitment's tree.
pub struct PendingTransparentProof<E: MulField = BinExt> {
    parts: TransparentParts<E>,
    prover: SlabProver<E>,
    t: BinTranscript,
    table: TransparentTable,
    #[cfg(feature = "vulkan")]
    _reservation: Option<crate::gpu::ProofReservation>,
}

impl PendingTransparentProof {
    pub fn commitment(&self) -> &dsig_binfield::pcs::BinCommitment {
        self.prover.commitment()
    }

    pub fn table(&self) -> &TransparentTable {
        &self.table
    }

    /// The committed words segment: the witness from word `0`, then zeros.
    pub fn words(&self) -> &[u64] {
        &self.prover.words()[self.table.layout.word_range(self.table.words)]
    }

    /// The claims the coprocessors left on the committed table.
    pub fn claims(&self) -> &[crate::slab::Claim] {
        self.prover.collected_claims()
    }

    /// Open the proof's claims, and `extra`'s with them, in one opening. With `None` the proof is
    /// the one [`prove_slab_circuit_transparent`] makes.
    pub fn finish(mut self, extra: Option<&ExtraClaims>) -> Result<SlabCircuitTransparentProof, SlabCircuitError> {
        self.push_extra(extra)?;
        let opening = self.prover.open_direct(&mut self.t).map_err(|e| SlabCircuitError::Transparent(SlabError::Pcs(e)))?;
        Ok(self.parts.with_opening(opening))
    }

    /// [`Self::finish`], also returning the committed table for later openings of its words.
    pub fn finish_with_table(mut self, extra: Option<&ExtraClaims>) -> Result<(SlabCircuitTransparentProof, CommittedSlabTable), SlabCircuitError> {
        let words_word_offset = self.table.layout.word_range(self.table.words).start;
        // The word receiver runs first, so its claim is the first collected.
        let words_claim = self.prover.collected_claims()[0].clone();
        self.push_extra(extra)?;
        let (opening, table) =
            self.prover.open_direct_retaining_table(&mut self.t).map_err(|e| SlabCircuitError::Transparent(SlabError::Pcs(e)))?;
        Ok((self.parts.with_opening(opening), CommittedSlabTable { table, words_word_offset, words_claim }))
    }

    fn push_extra(&mut self, extra: Option<&ExtraClaims>) -> Result<(), SlabCircuitError> {
        if let Some(extra) = extra {
            extra.absorb_bound(&mut self.t);
            self.prover.push_claims(extra.claims.iter().cloned(), &mut self.t).map_err(|e| tr_err(e, |x| match x {}))?;
        }
        Ok(())
    }
}

/// [`prove_slab_circuit_transparent`] up to its opening.
#[allow(clippy::too_many_arguments)]
pub fn begin_slab_circuit_transparent(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    witness: &[u64],
    context: &[u8],
    target: BinTarget,
    dest: Destination,
    rng: &mut XofRng,
) -> Result<PendingTransparentProof, SlabCircuitError> {
    begin_transparent(circuit, pub_io, witness, context, target, dest, rng, true)
}

/// [`begin_slab_circuit_transparent`] over the challenge field `E`. `direct` (no claim batch) decides
/// only what stays on the device.
#[allow(clippy::too_many_arguments)]
#[cfg_attr(not(feature = "vulkan"), allow(unused_variables))]
fn begin_transparent<E: MulField>(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    witness: &[u64],
    context: &[u8],
    target: BinTarget,
    dest: Destination,
    rng: &mut XofRng,
    direct: bool,
) -> Result<PendingTransparentProof<E>, SlabCircuitError> {
    let mut laps = crate::slab::PhaseTimer::start();
    circuit.prover_check(pub_io, witness)?;
    laps.lap("transparent: witness checked");
    let map = circuit.page_map(witness)?;
    let plan = circuit.build_plan_in::<E>(pub_io, map.as_ref())?;
    let words = plan.layout.id("words").ok_or(SlabCircuitError::Malformed("missing words segment"))?;
    laps.lap("transparent: plan");
    let statement = circuit.statement_bytes(pub_io, context);
    let params = transparent_params(&plan.layout, target, dest)?;
    let table = TransparentTable { layout: plan.layout.clone(), params: params.clone(), words };
    // The table's ARX slots are written on the device, so the reservation starts before it.
    #[cfg(feature = "vulkan")]
    let _reservation = crate::gpu::reserve_proof("slab transparent proof");
    #[cfg(feature = "vulkan")]
    let (data, resident) = circuit.fill_table_words_resident(&plan, witness, &statement, rng, direct)?;
    // Only the resident table is laid out by the ending.
    #[cfg(not(feature = "vulkan"))]
    let _ = direct;
    #[cfg(not(feature = "vulkan"))]
    let data = circuit.fill_table_words(&plan, witness, &statement, rng)?;
    laps.lap("transparent: table words");
    let mut t = BinTranscript::new(TRANSPARENT_TRANSCRIPT_TAG);
    #[cfg(feature = "vulkan")]
    let committed = match resident {
        Some(guard) => SlabProver::commit_resident(plan.layout.clone(), data, params, &statement, &mut t, guard),
        None => SlabProver::commit_with_params(plan.layout.clone(), data, params, &statement, &mut t),
    };
    #[cfg(not(feature = "vulkan"))]
    let committed = SlabProver::commit_with_params(plan.layout.clone(), data, params, &statement, &mut t);
    let mut p = committed.map_err(SlabCircuitError::Transparent)?.over::<E>();
    let word_proof = p.run(&plan.word_co, rng, &mut t).map_err(|e| tr_err(e, SlabCircuitError::WordOps))?;
    let mut mul_proofs = Vec::with_capacity(plan.mul_cos.len());
    for co in &plan.mul_cos {
        mul_proofs.push(p.run(co, rng, &mut t).map_err(|e| tr_err(e, SlabCircuitError::IntMul))?);
    }
    let (shout_proofs, arx_proofs, call_proofs) = prove_fixed_cos(&mut p, &plan, rng, &mut t)?;
    // The wiring is `build_plan`'s for `pub_io`, a function of the descriptor `digest50` binds and
    // of `pub_io`, which the statement absorbed with the commitment carries: the transcript holds
    // the header word `WIREGEN2` in place of the constraint lists.
    let wiring_proof = p.run(&plan.wiring.generated().over::<E>(), rng, &mut t).map_err(|e| tr_err(e, SlabCircuitError::Wiring))?;
    Ok(PendingTransparentProof {
        parts: TransparentParts { word_proof, mul_proofs, shout_proofs, arx_proofs, call_proofs, wiring_proof },
        prover: p,
        t,
        table,
        #[cfg(feature = "vulkan")]
        _reservation,
    })
}

/// Verify a [`SlabCircuitTransparentProof`] of `circuit` on `pub_io` under `context`, `target`
/// and `dest`'s rows.
pub fn verify_slab_circuit_transparent(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    context: &[u8],
    target: BinTarget,
    dest: Destination,
    proof: &SlabCircuitTransparentProof,
) -> Result<(), SlabCircuitError> {
    verify_slab_circuit_transparent_at(circuit, pub_io, context, target, dest, proof)
}

/// [`verify_slab_circuit_transparent`], returning the word receiver's claim: the value of the
/// committed table's multilinear extension at the end of the inner word sum-check, a point whose
/// coordinates inside the `words` segment were all drawn after the commitment (the others are the
/// segment's selector bits).
///
/// The opening is analysed inside the Johnson radius (`dsig_binfield::accounting`), where a
/// commitment has a list of codewords near it and each opening speaks of one of them. A later
/// opening of the same commitment is of this proof's codeword, on the `words` segment, when it
/// also opens this claim: two members that differ there agree at the point with probability at
/// most the segment's variables over `|E|`, for each pair of the list.
pub fn verify_slab_circuit_transparent_words_claim(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    context: &[u8],
    target: BinTarget,
    dest: Destination,
    proof: &SlabCircuitTransparentProof,
) -> Result<crate::slab::Claim, SlabCircuitError> {
    verify_transparent_at(circuit, pub_io, context, target, dest, proof, true, None, Receivers::Rust)
}

/// [`verify_slab_circuit_transparent`] of a proof finished with `extra`'s claims
/// ([`PendingTransparentProof::finish`]): its one opening is of the proof's claims and of `extra`'s.
/// The caller made `extra` by verifying the protocol that left the claims, on this proof's
/// commitment; `None` is [`verify_slab_circuit_transparent`].
pub fn verify_slab_circuit_transparent_with_claims(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    context: &[u8],
    target: BinTarget,
    dest: Destination,
    proof: &SlabCircuitTransparentProof,
    extra: Option<&ExtraClaims>,
) -> Result<crate::slab::Claim, SlabCircuitError> {
    verify_transparent_at(circuit, pub_io, context, target, dest, proof, true, extra, Receivers::Rust)
}

/// [`verify_slab_circuit_transparent`] over the challenge field `E`
/// ([`prove_slab_circuit_transparent_at`]): the receivers and the opening at `E`.
pub fn verify_slab_circuit_transparent_at<E: MulField>(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    context: &[u8],
    target: BinTarget,
    dest: Destination,
    proof: &SlabCircuitTransparentProof<E>,
) -> Result<(), SlabCircuitError> {
    verify_transparent_at(circuit, pub_io, context, target, dest, proof, true, None, Receivers::Rust).map(|_| ())
}

/// [`verify_slab_circuit_transparent`] with its sequence and receivers run by `receivers`. With
/// [`Receivers::Lean`] what runs is `Dsig.Verifier.FlatC.verify` and what it calls, compiled, which
/// `Dsig.Verifier.FlatCEnd.accepts` is about; a plan with lookups or Keccak-f calls is then refused
/// ([`COMPILED_RECEIVERS`]).
pub fn verify_slab_circuit_transparent_by(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    context: &[u8],
    target: BinTarget,
    dest: Destination,
    proof: &SlabCircuitTransparentProof,
    receivers: Receivers,
) -> Result<(), SlabCircuitError> {
    verify_transparent_at(circuit, pub_io, context, target, dest, proof, true, None, receivers).map(|_| ())
}

/// [`verify_slab_circuit_transparent`] of a proof whose claims were opened directly (`direct`) or
/// through the claim batch. The sequence up to the opening is the Lean definition
/// `Dsig.Verifier.FlatC.verify` (`crate::flat_lean`): it absorbs the binding words, runs every
/// coprocessor's receiver in order on one transcript, collects their claims at the
/// points its statement words describe, and ends with the claim batch (`!direct` with two claims
/// or more) or the claims as they are; the `BinPcs` opening is then checked on what it hands on.
/// The sequence, every receiver and the claim batch are run by `receivers`: every caller but
/// [`verify_slab_circuit_transparent_by`]'s runs them in Rust ([`crate::native`], [`Receivers::Rust`]).
/// A plan with lookups or Keccak-f calls, whose receivers are coprocessors' own, runs the Rust
/// sequence [`verify_transparent_rust`].
#[cfg(test)]
fn verify_transparent_opened(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    context: &[u8],
    target: BinTarget,
    dest: Destination,
    proof: &SlabCircuitTransparentProof,
    direct: bool,
) -> Result<(), SlabCircuitError> {
    verify_transparent_at(circuit, pub_io, context, target, dest, proof, direct, None, Receivers::Rust).map(|_| ())
}

/// [`verify_transparent_opened`] over the challenge field `E`, returning the first claim, the word
/// receiver's ([`verify_slab_circuit_transparent_words_claim`]).
#[allow(clippy::too_many_arguments)]
fn verify_transparent_at<E: MulField>(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    context: &[u8],
    target: BinTarget,
    dest: Destination,
    proof: &SlabCircuitTransparentProof<E>,
    direct: bool,
    extra: Option<&ExtraClaims>,
    receivers: Receivers,
) -> Result<crate::slab::Claim<E>, SlabCircuitError> {
    // `DSIG_SLAB_TRACE=1`: the wall time of each stage, by name `verify: <stage>` (with the
    // `opcount` feature, the field products, permutations and zero checks of each); the opening's
    // parts under `DSIG_PCS_TRACE=1`.
    let mut laps = crate::slab::PhaseTimer::start();
    // The wiring's key is the circuit's: the first verification of a circuit makes it from the whole
    // plan, a later one needs of the plan only the coprocessors. The compiled receiver reads the
    // wiring's words, which the key does not hold.
    let compiled = receivers == Receivers::Lean;
    let cell = &circuit.keys.wiring[usize::from(!crate::hidden::is_320::<E>())];
    let keyed = circuit.shout_batches.is_empty() && circuit.calls.is_empty();
    let map = proof.call_proofs.iter().find_map(CallTransparentProof::page_map);
    let plan = circuit.build_plan_wired::<E>(pub_io, compiled || !keyed || cell.get().is_none(), map)?;
    if proof.mul_proofs.len() != plan.mul_cos.len()
        || proof.shout_proofs.len() != plan.shout_cos.len()
        || proof.arx_proofs.len() != plan.arx_cos.len()
        || proof.call_proofs.len() != plan.call_cos.len()
    {
        return Err(SlabCircuitError::ProofShape);
    }
    let statement = circuit.statement_bytes(pub_io, context);
    let params = transparent_params(&plan.layout, target, dest)?;
    if !plan.shout_cos.is_empty() || !plan.call_cos.is_empty() {
        if extra.is_some() {
            return Err(SlabCircuitError::Unsupported(EXTRA_CLAIMS));
        }
        if compiled {
            return Err(SlabCircuitError::Unsupported(COMPILED_RECEIVERS));
        }
        return verify_transparent_rust(&plan, &statement, params, proof, direct);
    }
    let wiring = if compiled {
        plan.wiring.flat_run(true, &plan.layout, &proof.wiring_proof).map_err(SlabCircuitError::Wiring)?
    } else {
        let key = match cell.get() {
            Some(key) => key.clone(),
            None => {
                let key = Arc::new(circuit.wiring_key(&plan)?);
                cell.get_or_init(|| key).clone()
            }
        };
        let public = key.1.iter().copied().zip(pub_io.iter().copied()).collect();
        key.0.clone().flat_run(&proof.wiring_proof, public, None).map_err(SlabCircuitError::Wiring)?
    };
    let flat = transparent_flat(&plan, &statement, &params, proof, wiring, direct)?;
    laps.lap("verify: plan");
    let (mut t, verdict) = crate::flat_lean::verify(&flat.binding, flat.runs, flat.batch, receivers).ok_or(SlabCircuitError::Refused)?;
    laps.lap("verify: sequence");
    let words_claim = verdict.claims.first().cloned().ok_or(SlabCircuitError::Refused)?;
    let mut claims = match verdict.reduced {
        Some(reduced) => vec![reduced],
        None => verdict.claims,
    };
    if let Some(extra) = extra {
        if !direct || claims.len() + extra.claims.len() > dsig_binfield::pcs::MAX_CLAIMS || extra.claims.iter().any(|(z, _)| z.len() != plan.layout.bit_vars()) {
            return Err(SlabCircuitError::ProofShape);
        }
        extra.absorb(&mut t);
        claims.extend(crate::hidden::from_320::<_, Vec<crate::slab::Claim<E>>>(extra.claims.clone()));
    }
    // The opening's parameters and root are among the binding words the compiled sequence
    // absorbed; `bind_with` on a scratch transcript only makes the token that says so.
    let commitment = &proof.opening.commitment;
    let bound = dsig_binfield::pcs::BoundStatement::bind_with(&params, commitment, &mut BinTranscript::new(b""), b"", b"", |_| {}, |_| {});
    dsig_binfield::pcs::verify_bound(&bound, commitment, &claims, &proof.opening.pcs, &mut t)
        .map_err(|e| SlabCircuitError::Opening(OpeningError::Pcs(e)))?;
    laps.lap("verify: opening");
    Ok(words_claim)
}

pub use crate::flat_lean::{ReceiverRun, Receivers};

/// The receivers' runs of a transparent proof of `circuit` whose claims were opened
/// directly ([`verify_slab_circuit_transparent`] up to the opening, which is not checked here):
/// each receiver's statement words, received values and drawn challenges, in the order
/// `Dsig.Verifier.FlatC.verify` ran them. A verified cycle leaf lays them into the slots of the
/// receivers' recorded rows. `None` (an error) when the sequence refuses, or the plan has
/// lookups or Keccak-f calls.
pub fn transparent_receiver_runs(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    context: &[u8],
    target: BinTarget,
    dest: Destination,
    proof: &SlabCircuitTransparentProof,
) -> Result<Vec<ReceiverRun>, SlabCircuitError> {
    transparent_trace(circuit, pub_io, context, target, dest, proof, Receivers::Rust).map(|t| t.runs)
}

/// What the verifier of a transparent proof leaves before the opening ([`transparent_trace`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TransparentTrace {
    pub claims: Vec<crate::slab::Claim>,
    pub runs: Vec<ReceiverRun>,
    /// The challenge the transcript gives next: two transcripts that absorbed different words
    /// differ in it.
    pub next: BinExt,
}

/// The verifier of a transparent proof whose claims were opened directly, up to the opening (not
/// checked here), its sequence and receivers run by `receivers`: with [`Receivers::Lean`] the
/// compiled `Dsig.Verifier.FlatC.verify` and the compiled receivers, the oracle of what every
/// verifier runs. Refuses what the sequence refuses, and a plan with receivers of neither.
pub fn transparent_trace(
    circuit: &LoadedSlabCircuit,
    pub_io: &[u64],
    context: &[u8],
    target: BinTarget,
    dest: Destination,
    proof: &SlabCircuitTransparentProof,
    receivers: Receivers,
) -> Result<TransparentTrace, SlabCircuitError> {
    let plan = circuit.build_plan(pub_io)?;
    if !plan.shout_cos.is_empty() || !plan.call_cos.is_empty() {
        return Err(SlabCircuitError::Refused);
    }
    if proof.mul_proofs.len() != plan.mul_cos.len() || proof.arx_proofs.len() != plan.arx_cos.len() {
        return Err(SlabCircuitError::ProofShape);
    }
    let statement = circuit.statement_bytes(pub_io, context);
    let params = transparent_params(&plan.layout, target, dest)?;
    let wiring = plan.wiring.flat_run(true, &plan.layout, &proof.wiring_proof).map_err(SlabCircuitError::Wiring)?;
    let flat = transparent_flat(&plan, &statement, &params, proof, wiring, true)?;
    let (mut t, verdict, runs) =
        crate::flat_lean::verify_logged(&flat.binding, flat.runs, flat.batch, receivers).ok_or(SlabCircuitError::Refused)?;
    Ok(TransparentTrace { claims: verdict.claims, runs, next: t.challenge_field::<BinExt>() })
}

/// The flat statement of a transparent proof ([`crate::flat_lean::verify`]'s arguments).
struct TransparentFlat<E: MulField = BinExt> {
    binding: Vec<u64>,
    runs: Vec<crate::flat_lean::FlatRun<'static, crate::hidden::Plain, E>>,
    /// The claim batch's statement words and proof values, when the claims are batched.
    batch: Option<(Vec<u64>, Vec<E>)>,
}

/// The flat statement of `proof` on `plan` (no lookups, no Keccak-f calls): the binding words,
/// each coprocessor's run in the prover's order, and with the claim batch (`!direct`, and two
/// claims or more or a tiled table) its words and proof values. Refuses the opening's parameters
/// where `SlabVerifier::new_with_params` would, and a claim count the ending cannot take. `wiring`
/// is the wiring's run.
fn transparent_flat<E: MulField>(
    plan: &SlabCircuitPlan<'_, E>,
    statement: &[u8],
    params: &BinPcsParams,
    proof: &SlabCircuitTransparentProof<E>,
    wiring: FlatRun<'static, crate::hidden::Plain, E>,
    direct: bool,
) -> Result<TransparentFlat<E>, SlabCircuitError> {
    let layout = &plan.layout;
    if !params.target.is_deployable() || params.canonical().ok().as_ref() != Some(params) || params.bit_vars != layout.committed_vars() {
        return Err(SlabCircuitError::Transparent(SlabError::Pcs(dsig_binfield::pcs::BinPcsError::Shape)));
    }
    let mut runs = vec![plan.word_co.flat_run(layout, &proof.word_proof).map_err(SlabCircuitError::WordOps)?];
    for (co, x) in plan.mul_cos.iter().zip(&proof.mul_proofs) {
        runs.push(co.flat_run(layout, x).map_err(SlabCircuitError::IntMul)?);
    }
    if !plan.arx_cos.is_empty() {
        // The arx receivers run over `GF(2^320)` only so far.
        if !crate::hidden::is_320::<E>() {
            return Err(SlabCircuitError::Unsupported(FIXED_COS));
        }
        let mut arx: Vec<crate::flat_lean::FlatRun<'static, crate::hidden::Plain>> = Vec::with_capacity(plan.arx_cos.len());
        for (co, x) in plan.arx_cos.iter().zip(&proof.arx_proofs) {
            arx.push(co.flat_run(layout, x).map_err(SlabCircuitError::Arx)?);
        }
        runs.extend(crate::hidden::from_320::<_, Vec<crate::flat_lean::FlatRun<'static, crate::hidden::Plain, E>>>(arx));
    }
    runs.push(wiring);
    let claims: usize = runs.iter().map(|r| r.claims.len()).sum();
    let batched = !direct && (claims >= 2 || (layout.is_tiled() && claims > 0));
    let batch = match (batched, &proof.opening.batch) {
        (true, Some(b)) => Some(crate::claim_batch::flat_batch(layout, claims, b).map_err(|e| SlabCircuitError::Opening(OpeningError::Batch(e)))?),
        (false, None) => None,
        _ => return Err(SlabCircuitError::Opening(OpeningError::Batch(crate::claim_batch::ClaimBatchError::Shape))),
    };
    if direct && (layout.is_tiled() || claims == 0 || claims > dsig_binfield::pcs::MAX_CLAIMS) {
        return Err(SlabCircuitError::Opening(OpeningError::Batch(crate::claim_batch::ClaimBatchError::Shape)));
    }
    let binding = transparent_binding(layout, params, statement, &proof.opening.commitment);
    Ok(TransparentFlat { binding, runs, batch })
}

/// The words a transparent proof binds before its first coprocessor, in the order
/// `BinTranscript::new` and the slab's commitment binding absorb them: the format word, the
/// transcript tag as a byte string, the opening's descriptor words, the layout's descriptor
/// words, the statement as a byte string, the root's words at the opening's digest width.
fn transparent_binding(layout: &Layout, params: &BinPcsParams, statement: &[u8], commitment: &dsig_binfield::pcs::BinCommitment) -> Vec<u64> {
    let mut words = Vec::new();
    let mut h = crate::hidden::PublicHeader::recording(&mut words);
    h.absorb_word(b"format", dsig_binfield::transcript::FORMAT_WORD);
    h.absorb_header(b"context", TRANSPARENT_TRANSCRIPT_TAG);
    h.absorb_words(b"dsig-spine/pcs-params", &params.descriptor_words());
    h.absorb_words(b"dsig-spine/layout", &layout.descriptor_words());
    h.absorb_header(b"dsig-spine/statement", statement);
    let root: Vec<u64> =
        commitment.root.chunks(8).take(params.digest_width().words()).map(|c| u64::from_le_bytes(c.try_into().expect("whole words"))).collect();
    h.absorb_words(b"dsig-spine/root", &root);
    words
}

/// The Rust sequence of a transparent proof whose plan has lookups or Keccak-f calls: the
/// coprocessors' Rust verifiers in order on one transcript ([`SlabVerifier`]), then the opening.
fn verify_transparent_rust<E: MulField>(
    plan: &SlabCircuitPlan<'_, E>,
    statement: &[u8],
    params: BinPcsParams,
    proof: &SlabCircuitTransparentProof<E>,
    direct: bool,
) -> Result<crate::slab::Claim<E>, SlabCircuitError> {
    let mut t = BinTranscript::new(TRANSPARENT_TRANSCRIPT_TAG);
    let mut v = SlabVerifier::new_with_params(plan.layout.clone(), &proof.opening.commitment, params, statement, &mut t)
        .map_err(SlabCircuitError::Transparent)?
        .over::<E>();
    v.run(&plan.word_co, &proof.word_proof, &mut t).map_err(|e| tr_err(e, SlabCircuitError::WordOps))?;
    let words_claim = v.collected_claims().first().cloned().ok_or(SlabCircuitError::Refused)?;
    for (co, x) in plan.mul_cos.iter().zip(&proof.mul_proofs) {
        v.run(co, x, &mut t).map_err(|e| tr_err(e, SlabCircuitError::IntMul))?;
    }
    for (co, x) in plan.shout_cos.iter().zip(&proof.shout_proofs) {
        v.run(co, x, &mut t).map_err(|e| tr_err(e, SlabCircuitError::Shout))?;
    }
    if !plan.arx_cos.is_empty() || !plan.call_cos.is_empty() {
        let v = (&mut v as &mut dyn core::any::Any).downcast_mut::<SlabVerifier>().ok_or(SlabCircuitError::Unsupported(FIXED_COS))?;
        for (co, x) in plan.arx_cos.iter().zip(&proof.arx_proofs) {
            v.run(co, x, &mut t).map_err(|e| tr_err(e, SlabCircuitError::Arx))?;
        }
        for (co, x) in plan.call_cos.iter().zip(&proof.call_proofs) {
            match (co, x) {
                (CallCo::KeccakF(k), CallTransparentProof::KeccakF(x)) => v.run(k, x, &mut t).map_err(|e| tr_err(e, SlabCircuitError::Keccak))?,
                (CallCo::Mem(m), CallTransparentProof::Mem(x)) => v.run(m, x, &mut t).map_err(|e| tr_err(e, SlabCircuitError::Memory))?,
                _ => return Err(SlabCircuitError::ProofShape),
            }
        }
    }
    v.run(&plan.wiring.generated().over::<E>(), &proof.wiring_proof, &mut t).map_err(|e| tr_err(e, SlabCircuitError::Wiring))?;
    if direct {
        return v.finish_direct(&proof.opening, &mut t).map(|()| words_claim).map_err(SlabCircuitError::Opening);
    }
    let v: SlabVerifier = same_type(v).map_err(|_| SlabCircuitError::Unsupported(FIXED_COS))?;
    let opening = (&proof.opening as &dyn core::any::Any).downcast_ref::<SlabOpening>().ok_or(SlabCircuitError::Unsupported(FIXED_COS))?;
    v.finish(opening, &mut t).map(|()| words_claim).map_err(SlabCircuitError::Opening)
}

// ------------------------------------------------------------------------------------------------
// Batches: several circuit instances under one commitment and one opening
// ------------------------------------------------------------------------------------------------

const BATCH_STATEMENT_TAG: &[u8] = b"dsig-slab/slab-circuit/batch-statement/v1";
const BATCH_TRANSCRIPT_TAG: &[u8] = b"dsig-slab/slab-circuit/batch-transcript/v1";

// Match both count bounds used by the wire reader. The separate byte cap
// still depends on the actual opening and cannot be inferred from counts.
fn check_wire_count(count: usize, reason: &'static str) -> Result<(), SlabCircuitError> {
    if count > SlabBatchProof::MAX_WIRE_MEMBERS {
        return Err(SlabCircuitError::Unsupported(reason));
    }
    Ok(())
}

/// One instance of a batch: a circuit, its public words and its transcript context.
#[derive(Clone, Copy)]
pub struct SlabBatchItem<'a> {
    pub circuit: &'a LoadedSlabCircuit,
    pub pub_io: &'a [u64],
    pub context: &'a [u8],
}

/// The coprocessor proofs of one instance of a batch (its arx instances are in the batch's shared
/// [`ArxCo`]s, [`SlabBatchProof::arx_proofs`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlabBatchMemberProof {
    pub and_proof: HiddenProof<WordAndProof>,
    pub mul_proofs: Vec<HiddenProof<IntMulProof>>,
    pub shout_proofs: Vec<HiddenProof<PointerLinkProof>>,
}

impl SlabBatchMemberProof {
    pub fn byte_len(&self) -> usize {
        hidden_word_bytes(&self.and_proof)
            + self.mul_proofs.iter().map(hidden_mul_bytes).sum::<usize>()
            + self.shout_proofs.iter().map(hidden_shout_bytes).sum::<usize>()
    }
}

/// Hiding proof that every instance of a batch has a satisfying witness. The instances are
/// segments of one table: each has its own word, multiplier and lookup proofs; every arx block
/// of every member is an instance range of one [`ArxCo`] per program shared by the whole batch,
/// its ports tied to the members' witness words by the batch's one wiring; and all of them share
/// one commitment and one opening, so the opening and each program's coprocessor are paid once for
/// the batch. This is the hiding form of a block of steps whose hash calls are proved once (the
/// transparent form, separately provable steps against one table, is [`crate::deferred`]): the
/// links are wiring copies inside one hidden commitment, so a batch reveals what a single
/// [`SlabCircuitProof`] reveals, and the opening is the same hash-based one; a batch adds no
/// assumption to it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlabBatchProof {
    pub members: Vec<SlabBatchMemberProof>,
    /// One per arx program among all members' blocks (in order of first block, members in order).
    pub arx_proofs: Vec<HiddenProof<ArxProof>>,
    pub wiring_proof: HiddenProof<WiringProof>,
    pub opening: ZkSlabOpening,
}

impl SlabBatchProof {
    pub fn byte_len(&self) -> usize {
        self.members.iter().map(SlabBatchMemberProof::byte_len).sum::<usize>()
            + self.arx_proofs.iter().map(hidden_arx_bytes).sum::<usize>()
            + hidden_wiring_bytes(&self.wiring_proof)
            + self.opening.byte_len()
    }
}

/// The shared layout, the coprocessors of every instance, the batch's shared arx coprocessors and
/// their joint wiring.
struct SlabBatchPlan<'a> {
    layout: Layout,
    members: Vec<BaseCos<'a>>,
    arx_cos: Vec<ArxCo<'a>>,
    wiring: Wiring,
}

impl SlabBatchPlan<'_> {
    fn shapes(&self) -> Vec<Vec<Vec<usize>>> {
        let mut shapes = Vec::new();
        for (word_co, mul_cos, shout_cos) in &self.members {
            shapes.push(word_co.hidden_shape(&self.layout).mask_shape());
            shapes.extend(mul_cos.iter().map(|co| co.hidden_shape(&self.layout).mask_shape()));
            shapes.extend(shout_cos.iter().map(|co| co.hidden_shape(&self.layout).mask_shape()));
        }
        shapes.extend(self.arx_cos.iter().map(|co| co.hidden_shape(&self.layout).mask_shape()));
        shapes.push(self.wiring.hidden_shape(&self.layout).mask_shape());
        shapes
    }
}

fn batch_prefix(instance: usize) -> String {
    format!("i{instance}.")
}

fn build_batch_plan<'a>(items: &[SlabBatchItem<'a>]) -> Result<SlabBatchPlan<'a>, SlabCircuitError> {
    check_wire_count(items.len(), "too many batch members for wire format")?;
    if items.is_empty() {
        return Err(SlabCircuitError::ProofShape);
    }
    // A batch member runs the word, multiplication, lookup and arx coprocessors only.
    if items.iter().any(|item| !item.circuit.calls.is_empty()) {
        return Err(SlabCircuitError::Unsupported("a batch runs no call blocks"));
    }
    // Every member's own segments under its prefix, then one arx coprocessor per program for the
    // whole batch.
    let circuits: Vec<&'a LoadedSlabCircuit> = items.iter().map(|item| item.circuit).collect();
    let mut segments = Vec::new();
    for (i, item) in items.iter().enumerate() {
        segments.extend(item.circuit.base_segments::<BinExt>(&batch_prefix(i)));
    }
    segments.extend(arx_segments(&arx_groups(&circuits), ""));
    let layout = layout_of(&segments)?;
    let mut wiring = Wiring::default();
    let mut members = Vec::with_capacity(items.len());
    for (i, item) in items.iter().enumerate() {
        members.push(circuits[i].lower_base::<BinExt>(&layout, &batch_prefix(i), item.pub_io, &mut wiring)?);
    }
    let word_cos: Vec<&WordAndCo<'_>> = members.iter().map(|m| &m.0).collect();
    if has_arx_products(&circuits) {
        return Err(SlabCircuitError::Unsupported("products in an arx program of a batch"));
    }
    let arx_cos = lower_arx(&circuits, &word_cos, &layout, "", Some(&mut wiring))?;
    Ok(SlabBatchPlan { layout, members, arx_cos, wiring })
}

/// `BATCH_STATEMENT_TAG || count || (len || statement_bytes)*`: every instance's circuit digest,
/// public words and context, in order, absorbed before the first challenge.
fn batch_statement(items: &[SlabBatchItem<'_>]) -> Vec<u8> {
    let mut stmt = BATCH_STATEMENT_TAG.to_vec();
    stmt.extend_from_slice(&(items.len() as u32).to_le_bytes());
    for item in items {
        let one = item.circuit.statement_bytes(item.pub_io, item.context);
        stmt.extend_from_slice(&(one.len() as u64).to_le_bytes());
        stmt.extend_from_slice(&one);
    }
    stmt
}

/// Prove every instance of `items` (instance `i` with witness `witnesses[i]`) under one
/// commitment. Refuses an unsatisfying witness.
///
/// Under `ZKU1`, automatically retries from a fresh commitment with newly drawn
/// uniform words and mask pads if the opening's general-position coin check aborts.
pub fn prove_slab_circuit_batch(
    items: &[SlabBatchItem<'_>],
    witnesses: &[&[u64]],
    profile: BinZkProfile,
    dest: Destination,
    rng: &mut XofRng,
) -> Result<SlabBatchProof, SlabCircuitError> {
    check_wire_count(items.len(), "too many batch members for wire format")?;
    if witnesses.len() != items.len() {
        return Err(SlabCircuitError::ProofShape);
    }
    for (item, witness) in items.iter().zip(witnesses) {
        item.circuit.prover_check(item.pub_io, witness)?;
    }
    let plan = build_batch_plan(items)?;
    let shapes = plan.shapes();
    let statement = batch_statement(items);
    rng.rebind(PROVER_RNG_TAG, &[&statement], witnesses);
    let circuits: Vec<&LoadedSlabCircuit> = items.iter().map(|item| item.circuit).collect();
    let table = replay_table(rng, |r| {
        let mut data = vec![0u64; plan.layout.words()];
        for ((item, witness), (word_co, mul_cos, shout_cos)) in items.iter().zip(witnesses).zip(&plan.members) {
            item.circuit.fill_instance(&plan.layout, word_co, mul_cos, shout_cos, witness, r, &mut data);
        }
        fill_arx_slots(&circuits, witnesses, &plan.arx_cos, &plan.layout, &mut data)?;
        Ok::<_, SlabCircuitError>(data)
    })?;

    #[cfg(feature = "vulkan")]
    let _reservation = crate::gpu::reserve_proof("slab batch proof");
    for _ in 0..MAX_GP_RETRIES {
        let mut t = BinTranscript::new(BATCH_TRANSCRIPT_TAG);
        let mut prover = ZkSlabProver::commit_uniform_owned(
            plan.layout.clone(),
            table(),
            &table,
            &shapes,
            &statement,
            profile,
            &crate::zk::PlanChoice::Table(dest),
            rng,
            &mut t,
        )
        .map_err(SlabCircuitError::Slab)?;
        let mut members = Vec::with_capacity(plan.members.len());
        for (word_co, mul_cos, shout_cos) in &plan.members {
            let and_proof =
                prover.run_hidden(word_co, rng, &mut t).map_err(|e| slab_err(e, SlabCircuitError::WordOps))?;
            let mut mul_proofs = Vec::with_capacity(mul_cos.len());
            for mul in mul_cos {
                mul_proofs.push(prover.run_hidden(mul, rng, &mut t).map_err(|e| slab_err(e, SlabCircuitError::IntMul))?);
            }
            let mut shout_proofs = Vec::with_capacity(shout_cos.len());
            for co in shout_cos {
                shout_proofs.push(prover.run_hidden(co, rng, &mut t).map_err(|e| slab_err(e, SlabCircuitError::Shout))?);
            }
            members.push(SlabBatchMemberProof { and_proof, mul_proofs, shout_proofs });
        }
        let mut arx_proofs = Vec::with_capacity(plan.arx_cos.len());
        for co in &plan.arx_cos {
            arx_proofs.push(prover.run_hidden(co, rng, &mut t).map_err(|e| slab_err(e, SlabCircuitError::Arx))?);
        }
        let wiring_proof =
            prover.run_hidden(&plan.wiring, rng, &mut t).map_err(|e| slab_err(e, SlabCircuitError::Wiring))?;
        let opening = match prover.open_slab(&mut t) {
            Ok(opening) => opening,
            Err(ZkSlabError::GeneralPosition) => continue,
            Err(e) => return Err(SlabCircuitError::Slab(e)),
        };
        return Ok(SlabBatchProof { members, arx_proofs, wiring_proof, opening });
    }
    Err(SlabCircuitError::Slab(ZkSlabError::GeneralPosition))
}

/// Verify a [`SlabBatchProof`] against every instance's pinned circuit, public words and
/// context. Nothing about any instance is established unless this returns `Ok`.
pub fn verify_slab_circuit_batch(
    items: &[SlabBatchItem<'_>],
    profile: BinZkProfile,
    dest: Destination,
    proof: &SlabBatchProof,
) -> Result<(), SlabCircuitError> {
    let plan = build_batch_plan(items)?;
    if proof.members.len() != plan.members.len() || proof.arx_proofs.len() != plan.arx_cos.len() {
        return Err(SlabCircuitError::ProofShape);
    }
    for ((_, mul_cos, shout_cos), member) in plan.members.iter().zip(&proof.members) {
        if member.mul_proofs.len() != mul_cos.len() || member.shout_proofs.len() != shout_cos.len() {
            return Err(SlabCircuitError::ProofShape);
        }
    }
    let statement = batch_statement(items);
    if plan.members.iter().any(|(_, _, shout_cos)| !shout_cos.is_empty()) {
        return verify_batch_rust(&plan, &statement, profile, dest, proof);
    }
    let layout = &plan.layout;
    let mut runs = Vec::new();
    for ((word_co, mul_cos, _), member) in plan.members.iter().zip(&proof.members) {
        runs.push(hidden_run(word_co, layout, &member.and_proof, |x| word_co.flat_run(layout, x)).map_err(SlabCircuitError::WordOps)?);
        for (co, x) in mul_cos.iter().zip(&member.mul_proofs) {
            runs.push(hidden_run(co, layout, x, |x| co.flat_run(layout, x)).map_err(SlabCircuitError::IntMul)?);
        }
    }
    for (co, x) in plan.arx_cos.iter().zip(&proof.arx_proofs) {
        runs.push(hidden_run(co, layout, x, |x| co.flat_run(layout, x)).map_err(SlabCircuitError::Arx)?);
    }
    runs.push(hidden_run(&plan.wiring, layout, &proof.wiring_proof, |x| plan.wiring.flat_run(false, layout, x)).map_err(SlabCircuitError::Wiring)?);
    verify_hiding_flat(layout, &plan.shapes(), &proof.opening, BATCH_TRANSCRIPT_TAG, &statement, profile, dest, runs, Receivers::Rust, None)
}

/// The Rust sequence of a batch whose members have lookups: the coprocessors' verifiers in order
/// on one transcript ([`ZkSlabVerifier`]), then the opening.
fn verify_batch_rust(
    plan: &SlabBatchPlan<'_>,
    statement: &[u8],
    profile: BinZkProfile,
    dest: Destination,
    proof: &SlabBatchProof,
) -> Result<(), SlabCircuitError> {
    let mut t = BinTranscript::new(BATCH_TRANSCRIPT_TAG);
    let mut verifier =
        ZkSlabVerifier::new_for_opening(plan.layout.clone(), &plan.shapes(), &proof.opening, statement, profile, &crate::zk::PlanChoice::Table(dest), &mut t)
            .map_err(SlabCircuitError::Slab)?;
    for ((word_co, mul_cos, shout_cos), member) in plan.members.iter().zip(&proof.members) {
        verifier
            .run_hidden(word_co, &member.and_proof, &mut t)
            .map_err(|e| slab_err(e, SlabCircuitError::WordOps))?;
        for (mul, mul_proof) in mul_cos.iter().zip(&member.mul_proofs) {
            verifier.run_hidden(mul, mul_proof, &mut t).map_err(|e| slab_err(e, SlabCircuitError::IntMul))?;
        }
        for (co, shout_proof) in shout_cos.iter().zip(&member.shout_proofs) {
            verifier.run_hidden(co, shout_proof, &mut t).map_err(|e| slab_err(e, SlabCircuitError::Shout))?;
        }
    }
    for (co, arx_proof) in plan.arx_cos.iter().zip(&proof.arx_proofs) {
        verifier.run_hidden(co, arx_proof, &mut t).map_err(|e| slab_err(e, SlabCircuitError::Arx))?;
    }
    verifier
        .run_hidden(&plan.wiring, &proof.wiring_proof, &mut t)
        .map_err(|e| slab_err(e, SlabCircuitError::Wiring))?;
    verifier.finish_slab(&proof.opening, &mut t).map_err(SlabCircuitError::Slab)
}

// ------------------------------------------------------------------------------------------------
// Wire format of a proof (`SLP1`)
// ------------------------------------------------------------------------------------------------

/// Canonical wire encoding of one batch member's `run_hidden` AND, multiplication and lookup proofs.
fn encode_hidden_member_proofs<E: MulField>(
    w: &mut Writer,
    and_proof: &HiddenProof<WordAndProof<E>, E>,
    mul_proofs: &[HiddenProof<IntMulProof<E>, E>],
    shout_proofs: &[HiddenProof<PointerLinkProof<E>, E>],
) {
    and_proof.write_with(w, &and_proof.inner().to_bytes());
    w.count(mul_proofs.len());
    for m in mul_proofs {
        m.write_with(w, &m.inner().to_bytes());
    }
    w.count(shout_proofs.len());
    for s in shout_proofs {
        s.write_with(w, &s.inner().to_bytes());
    }
}

type DecodedHiddenMemberProofs<E = BinExt> = (
    HiddenProof<WordAndProof<E>, E>,
    Vec<HiddenProof<IntMulProof<E>, E>>,
    Vec<HiddenProof<PointerLinkProof<E>, E>>,
);

fn decode_hidden_member_proofs<E: MulField>(r: &mut WireReader<'_>) -> Option<DecodedHiddenMemberProofs<E>> {
    let and_proof = HiddenProof::decode_with(r, WordAndProof::decode)?;
    // One multiplier per row shape: the count is bounded by the bytes left.
    let n_mul = r.count_within(usize::MAX, COUNT_BYTES * 2)?;
    let mul_proofs = (0..n_mul)
        .map(|_| HiddenProof::decode_with(r, IntMulProof::from_bytes))
        .collect::<Option<_>>()?;
    let n = r.count_within(SlabBatchProof::MAX_WIRE_MEMBERS, COUNT_BYTES * 2)?;
    let shout_proofs = (0..n)
        .map(|_| HiddenProof::decode_with(r, PointerLinkProof::decode))
        .collect::<Option<_>>()?;
    Some((and_proof, mul_proofs, shout_proofs))
}

/// Canonical wire encoding of the arx proofs: a count, then each proof.
fn encode_arx_proofs(w: &mut Writer, arx_proofs: &[HiddenProof<ArxProof>]) {
    w.count(arx_proofs.len());
    for p in arx_proofs {
        p.write_with(w, &p.inner().to_bytes());
    }
}

fn decode_arx_proofs(r: &mut WireReader<'_>) -> Option<Vec<HiddenProof<ArxProof>>> {
    let n = r.count_within(SlabBatchProof::MAX_WIRE_MEMBERS, COUNT_BYTES * 2)?;
    (0..n).map(|_| HiddenProof::read_with(r, ArxProof::from_bytes)).collect()
}

/// Canonical wire encoding of the four [`LoadedSlabCircuit`] `run_hidden` coprocessor proofs
/// (`and_proof`, `mul_proofs`, `shout_proofs`, `wiring_proof`), shared across Uniform and `SLBZ` v2
/// backends, appended to `out`.
pub fn encode_coprocessor_proofs(
    and_proof: &HiddenProof<WordAndProof>,
    mul_proofs: &[HiddenProof<IntMulProof>],
    shout_proofs: &[HiddenProof<PointerLinkProof>],
    wiring_proof: &HiddenProof<WiringProof>,
    out: &mut Vec<u8>,
) {
    let mut w = Writer::new();
    encode_hidden_member_proofs(&mut w, and_proof, mul_proofs, shout_proofs);
    wiring_proof.write_with(&mut w, &wiring_proof.inner().to_bytes());
    out.extend_from_slice(&w.finish());
}

/// Canonical wire decoding of the four [`LoadedSlabCircuit`] `run_hidden` coprocessor proofs,
/// returning the decoded proofs and the remaining trailing bytes slice.
pub type DecodedCoprocessorProofs<'a> = (
    HiddenProof<WordAndProof>,
    Vec<HiddenProof<IntMulProof>>,
    Vec<HiddenProof<PointerLinkProof>>,
    HiddenProof<WiringProof>,
    &'a [u8],
);

pub fn decode_coprocessor_proofs(bytes: &[u8]) -> Option<DecodedCoprocessorProofs<'_>> {
    let mut r = WireReader::new(bytes);
    let (and_proof, mul_proofs, shout_proofs) = decode_hidden_member_proofs(&mut r)?;
    let wiring_proof = HiddenProof::read_with(&mut r, WiringProof::from_bytes)?;
    Some((and_proof, mul_proofs, shout_proofs, wiring_proof, r.rest()))
}

impl<E: MulField> SlabCircuitProof<E> {
    const WIRE_TAG: &'static [u8; 4] = b"SLP1";
    /// The tag of a proof that carries call proofs.
    const CALLS_WIRE_TAG: &'static [u8; 4] = b"SLPC";

    /// `SLP1`: the `run_hidden` AND, multiplication, lookup, arx and wiring proofs, then the opening.
    /// With call proofs the tag is `SLPC` and they follow the arx proofs: a count, then each
    /// with its kind byte.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.tag(if self.call_proofs.is_empty() { Self::WIRE_TAG } else { Self::CALLS_WIRE_TAG });
        encode_hidden_member_proofs(&mut w, &self.and_proof, &self.mul_proofs, &self.shout_proofs);
        encode_arx_proofs(&mut w, &self.arx_proofs);
        if !self.call_proofs.is_empty() {
            w.count(self.call_proofs.len());
            for p in &self.call_proofs {
                p.write(&mut w);
            }
        }
        self.wiring_proof.write_with(&mut w, &self.wiring_proof.inner().to_bytes());
        let opening = self.opening.to_bytes();
        w.count(opening.len());
        w.part(&opening);
        w.finish()
    }

    /// Canonical bounded network encoding of this proof.
    pub fn to_wire_bytes(&self) -> Vec<u8> {
        self.to_bytes()
    }

    /// Decode an `SLP1` proof over `E`; `None` unless the bytes are exactly one well-formed proof.
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let mut r = WireReader::new(bytes);
        let with_calls = !r.optional_tag(Self::WIRE_TAG);
        if with_calls {
            r.tag(Self::CALLS_WIRE_TAG)?;
        }
        let (and_proof, mul_proofs, shout_proofs) = decode_hidden_member_proofs(&mut r)?;
        let arx_proofs = decode_arx_proofs(&mut r)?;
        let call_proofs = if with_calls {
            let n = r.count_within(SlabBatchProof::MAX_WIRE_MEMBERS, COUNT_BYTES * 2)?;
            if n == 0 {
                return None;
            }
            (0..n).map(|_| CallProof::read(&mut r)).collect::<Option<Vec<_>>>()?
        } else {
            Vec::new()
        };
        let wiring_proof = HiddenProof::decode_with(&mut r, WiringProof::decode)?;
        let n = r.count_within(usize::MAX, 1)?;
        let opening = ZkSlabOpening::decode(r.part(n)?)?;
        if r.finish().is_none() || opening.to_bytes().len() != n {
            return None;
        }
        Some(SlabCircuitProof { and_proof, mul_proofs, shout_proofs, arx_proofs, call_proofs, wiring_proof, opening })
    }
}

impl SlabCircuitProof {
    /// Largest proof accepted by [`Self::from_wire_bytes`].
    pub const MAX_WIRE_BYTES: usize = 16 << 20;

    /// [`SlabCircuitProof::decode`] at `GF(2^320)`.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        Self::decode(bytes)
    }

    /// Decode exactly one canonical proof of at most [`Self::MAX_WIRE_BYTES`].
    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, SlabCircuitError> {
        if bytes.len() > Self::MAX_WIRE_BYTES {
            return Err(SlabCircuitError::Malformed("proof exceeds wire byte cap"));
        }
        let proof = Self::from_bytes(bytes).ok_or(SlabCircuitError::Malformed("invalid SLP1 proof"))?;
        if proof.to_bytes() != bytes {
            return Err(SlabCircuitError::Malformed("non-canonical SLP1 proof"));
        }
        Ok(proof)
    }
}

impl SlabBatchProof {
    const WIRE_TAG: &'static [u8; 4] = b"SLB2";
    /// Bounds the vector allocation before any member is decoded.
    pub const MAX_WIRE_MEMBERS: usize = 4096;

    /// `SLB2`: length-delimited member coprocessor proofs (word, multipliers, lookups), the
    /// batch's arx proofs (a count, then each as a length and its bytes), one shared wiring proof
    /// and the opening.
    pub fn to_wire_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.tag(Self::WIRE_TAG);
        w.count(self.members.len());
        for member in &self.members {
            let mut m = Writer::new();
            encode_hidden_member_proofs(&mut m, &member.and_proof, &member.mul_proofs, &member.shout_proofs);
            let encoded = m.finish();
            w.count(encoded.len());
            w.part(&encoded);
        }
        encode_arx_proofs(&mut w, &self.arx_proofs);
        self.wiring_proof.write_with(&mut w, &self.wiring_proof.inner().to_bytes());
        let opening = self.opening.to_bytes();
        w.count(opening.len());
        w.part(&opening);
        w.finish()
    }

    /// Decode exactly one canonical batch proof, checking all counts and lengths before allocating.
    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, SlabCircuitError> {
        if bytes.len() > SlabCircuitProof::MAX_WIRE_BYTES {
            return Err(SlabCircuitError::Malformed("batch proof exceeds wire byte cap"));
        }
        let mut r = WireReader::new(bytes);
        r.tag(Self::WIRE_TAG).ok_or(SlabCircuitError::Malformed("batch proof magic"))?;
        let n = r.count_within(usize::MAX, COUNT_BYTES).ok_or(SlabCircuitError::Malformed("batch member count"))?;
        if n > Self::MAX_WIRE_MEMBERS {
            return Err(SlabCircuitError::Malformed("batch member count exceeds cap"));
        }
        let mut members = Vec::with_capacity(n);
        for _ in 0..n {
            let len = r.count_within(usize::MAX, 1).ok_or(SlabCircuitError::Malformed("batch member length"))?;
            let encoded = r.part(len).ok_or(SlabCircuitError::Malformed("truncated batch member"))?;
            let mut m = WireReader::new(encoded);
            let (and_proof, mul_proofs, shout_proofs) =
                decode_hidden_member_proofs(&mut m).ok_or(SlabCircuitError::Malformed("batch member proof"))?;
            m.finish().ok_or(SlabCircuitError::Malformed("batch member trailing bytes"))?;
            members.push(SlabBatchMemberProof { and_proof, mul_proofs, shout_proofs });
        }
        let arx_proofs = decode_arx_proofs(&mut r).ok_or(SlabCircuitError::Malformed("batch arx proofs"))?;
        let wiring_proof = HiddenProof::read_with(&mut r, WiringProof::from_bytes)
            .ok_or(SlabCircuitError::Malformed("batch wiring proof"))?;
        let opening_len = r.count_within(usize::MAX, 1).ok_or(SlabCircuitError::Malformed("batch opening length"))?;
        let opening = ZkSlabOpening::from_bytes(
            r.part(opening_len).ok_or(SlabCircuitError::Malformed("truncated batch opening"))?,
        )
        .ok_or(SlabCircuitError::Malformed("batch opening"))?;
        if r.finish().is_none() || opening.to_bytes().len() != opening_len {
            return Err(SlabCircuitError::Malformed("batch opening is not canonical"));
        }
        let proof = Self { members, arx_proofs, wiring_proof, opening };
        if proof.to_wire_bytes() != bytes {
            return Err(SlabCircuitError::Malformed("non-canonical SLB2 proof"));
        }
        Ok(proof)
    }
}

#[cfg(test)]
mod tests {
    use dsig_binfield::BinExt;

    use super::*;

    mod arx_products;
    mod whole_proof;
    mod mem_call;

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
    fn arx_groups_preserve_block_order_and_lane_outputs() {
        let c = LoadedSlabCircuit::from_slcl_bytes(include_bytes!("../descriptors/sha256_mixed_pair.slcl")).unwrap();
        let groups = arx_groups(&[&c, &c]);
        assert_eq!(groups.len(), 1);
        assert_eq!(groups[0].blocks, [(0, 0), (0, 1), (1, 0), (1, 1)]);
        assert_eq!(groups[0].instances, 4);
        // Repeat the emitted packed and unpacked port maps over disjoint witness
        // slices. Compare a full group and both kinds of tail to scalar execution.
        let stride = c.num_words();
        for mut block in c.arx {
            let (ins, outs) = block.instances[0].clone();
            for n in [10usize, 14] {
                let shift = |ports: &[usize], i: usize| ports.iter().map(|p| p + i * stride).collect::<Vec<_>>();
                block.instances = (0..n).map(|i| (shift(&ins, i), shift(&outs, i))).collect();
                let mut words: Vec<_> = (0..n * stride).map(|i| (i as u64 + 1) * 0x1234_5678_9abc).collect();
                let mut expected = words.clone();
                for (i, (_, dest)) in block.instances.iter().enumerate() {
                    let values = block.program.outputs_of(&block.inputs_of(&words, i));
                    for (p, &o) in dest.iter().enumerate() {
                        expected[o] = if block.packed { values[2 * p] | values[2 * p + 1] << 32 } else { values[p] };
                    }
                }
                block.run_all(&mut words, &(0..n).rev().collect::<Vec<_>>());
                assert_eq!(words, expected);
            }
        }
    }

    #[test]
    fn slab_circuit_loader_rejects_malformed_bytes() {
        let bytes = kat_bytes();
        let c = LoadedSlabCircuit::from_slbc_bytes(&bytes).unwrap();
        assert_eq!((c.num_words(), c.pub_io_len()), (13, 2));
        // Table 0 (`tuple_words = 2`) and table 1 (`tuple_words = 1`) lower into 2 pointer links;
        // the third projection word is the reads' enable, fixed to `1`.
        assert_eq!((c.projections.len(), c.shout_batches.len()), (3, 2));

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
        assert_eq!(bad(12, 0), Err(SlabCircuitError::Unsatisfied { at: Some(Location::AndRow(0)) }));
        assert_eq!(bad(3, w[3] ^ 1), Err(SlabCircuitError::Unsatisfied { at: Some(Location::MulRow(0)) }));
        assert_eq!(bad(6, 41), Err(SlabCircuitError::Unsatisfied { at: Some(Location::ShoutRead(0)) }));
        assert_eq!(bad(7, 9), Err(SlabCircuitError::Unsatisfied { at: Some(Location::ShoutRead(1)) }));
        assert_eq!(bad(4, 6), Err(SlabCircuitError::Unsatisfied { at: Some(Location::ShoutRead(0)) }));
        assert_eq!(c.check_witness(&[pub_io[0], 31], &w), Err(SlabCircuitError::PubIoMismatch(1)));
        assert_eq!(c.check_witness(&pub_io[..1], &w), Err(SlabCircuitError::PubIoLength));
    }

    fn mod_inv_u64(a: u64) -> u64 {
        debug_assert_eq!(a & 1, 1);
        let mut inv = 1u64;
        for _ in 0..6 {
            inv = inv.wrapping_mul(2u64.wrapping_sub(a.wrapping_mul(inv)));
        }
        debug_assert_eq!(a.wrapping_mul(inv), 1);
        inv
    }

    /// A second valid witness for [`kat_bytes`] sharing the exact same `pub_io = [w2, 30]`,
    /// differing across `WordAndCo`, `IntMulCo`, the witness-slice table's `PointerLinkCo`, and `Wiring`.
    fn kat_witness_b(pub_io: &[u64]) -> Vec<u64> {
        let x = 0x1357_9BDF_2468_ACE1u64;
        let rhs = pub_io[0].wrapping_mul(mod_inv_u64(x));
        let y = rhs ^ 1;
        let prod = u128::from(x) * u128::from(y ^ 1);
        assert_eq!(prod as u64, pub_io[0]);
        let slice = [101u64, 202, 303, 404];
        let addr = 2u64;
        let mut w = vec![x, y, prod as u64, (prod >> 64) as u64, addr, 30, 31, slice[3]];
        w.extend_from_slice(&slice);
        w.push(x & y);
        w
    }

    // SHA-256 of the complete fixed-seed wire outputs of the borrowed-table prover
    // before 2f4481c28. Verification alone would miss a change in retry coin order.
    fn assert_borrowed_wire(wire: &[u8], digest: &str) {
        assert_eq!(dsig_realcrypto::sha256::sha256(wire).as_slice(), dsig_realcrypto::hex(digest));
    }

    #[test]
    fn slab_circuit_all_coprocessors_prove_and_verify_in_every_mode() {
        let c = LoadedSlabCircuit::from_slbc_bytes(&kat_bytes()).unwrap();
        let (pub_io, w) = kat_witness();
        for (profile, digest) in [
            (BinZkProfile::Everyday80, "fe3e854936bbae6710ab3ceb3f344b9301963b5c0d8f01be488285107756cf61"),
            (BinZkProfile::Standard128, "36e933cb989e294fec3b99811a9171cfbdaefd7cc57df60d1e32bdda0feaa4a1"),
        ] {
            let mut rng = XofRng::from_seed([0x5C ^ profile.id(); 32]);
            let proof = prove_slab_circuit(&c, &pub_io, &w, b"ctx", profile, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
            let wire = proof.to_wire_bytes();
            assert_borrowed_wire(&wire, digest);
            assert_eq!(SlabCircuitProof::from_wire_bytes(&wire), Ok(proof.clone()));
            let mut trailing = wire.clone();
            trailing.push(0);
            assert!(SlabCircuitProof::from_wire_bytes(&trailing).is_err());
            assert!(SlabCircuitProof::from_wire_bytes(&wire[..wire.len() - 1]).is_err());
            assert_eq!(proof.shout_proofs.len(), 2, "one indexed PointerLinkCo per read table");
            assert_eq!(proof.mul_proofs.len(), 1, "one IntMulCo for the 64-bit rows");
            assert_eq!(verify_slab_circuit(&c, &pub_io, b"ctx", profile, dsig_binfield::Destination::Offchain, &proof), Ok(()));

            assert!(verify_slab_circuit(&c, &[pub_io[0] ^ 1, pub_io[1]], b"ctx", profile, dsig_binfield::Destination::Offchain, &proof).is_err());
            assert!(verify_slab_circuit(&c, &pub_io, b"other", profile, dsig_binfield::Destination::Offchain, &proof).is_err());
            let mut no_mul = proof.clone();
            no_mul.mul_proofs.clear();
            assert_eq!(
                verify_slab_circuit(&c, &pub_io, b"ctx", profile, dsig_binfield::Destination::Offchain, &no_mul),
                Err(SlabCircuitError::ProofShape)
            );

            // Tampering any of the four coprocessor proofs must be rejected.
            let mut bad_and = proof.clone();
            bad_and.and_proof.tamper_for_test(|inner, _, _, _| inner.seg_val ^= BinExt::ONE);
            assert!(verify_slab_circuit(&c, &pub_io, b"ctx", profile, dsig_binfield::Destination::Offchain, &bad_and).is_err());

            let mut bad_mul = proof.clone();
            bad_mul.mul_proofs[0].tamper_for_test(|inner, _, _, _| inner.seg_val ^= BinExt::ONE);
            assert!(verify_slab_circuit(&c, &pub_io, b"ctx", profile, dsig_binfield::Destination::Offchain, &bad_mul).is_err());

            let mut bad_shout = proof.clone();
            bad_shout.shout_proofs[1].tamper_for_test(|inner, _, _, _| inner.access ^= BinExt::ONE);
            assert!(verify_slab_circuit(&c, &pub_io, b"ctx", profile, dsig_binfield::Destination::Offchain, &bad_shout).is_err());

            let mut bad_wiring = proof.clone();
            bad_wiring.wiring_proof.tamper_for_test(|inner, _, _, _| inner.parts[0].value ^= BinExt::ONE);
            assert!(verify_slab_circuit(&c, &pub_io, b"ctx", profile, dsig_binfield::Destination::Offchain, &bad_wiring).is_err());
        }
    }

    /// Under one seed, one witness gives one proof; two distinct witnesses sharing the same
    /// statement (`pub_io`, `context`) rekey the prover RNG differently and produce unrelated
    /// commitment roots and padded coprocessor proofs.
    #[test]
    fn slab_circuit_blinds_are_bound_to_the_witness() {
        let c = LoadedSlabCircuit::from_slbc_bytes(&kat_bytes()).unwrap();
        let (pub_io, w_a) = kat_witness();
        let w_b = kat_witness_b(&pub_io);
        assert_eq!(c.check_witness(&pub_io, &w_b), Ok(()));
        {
            let prove = |wit: &[u64]| {
                prove_slab_circuit(&c, &pub_io, wit, b"ctx", BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut XofRng::from_seed([0x5D; 32]))
                    .unwrap()
            };
            let p_a1 = prove(&w_a);
            let p_a2 = prove(&w_a);
            let p_b = prove(&w_b);
            assert_eq!(p_a1, p_a2, "one seed, one witness: one proof");
            assert_ne!(p_a1.opening, p_b.opening, "distinct witnesses draw distinct commitments");
            assert_ne!(p_a1.and_proof, p_b.and_proof, "distinct witnesses draw distinct mask pads");
            assert_eq!(verify_slab_circuit(&c, &pub_io, b"ctx", BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &p_b), Ok(()));
        }
    }

    #[test]
    fn slab_circuit_batch_shares_one_opening_and_binds_every_instance() {
        let c = LoadedSlabCircuit::from_slbc_bytes(&kat_bytes()).unwrap();
        let (pub_io, w) = kat_witness();
        let contexts: [&[u8]; 3] = [b"turn-0", b"turn-1", b"turn-2"];
        let items: Vec<SlabBatchItem<'_>> =
            contexts.iter().map(|ctx| SlabBatchItem { circuit: &c, pub_io: &pub_io, context: ctx }).collect();
        let witnesses: Vec<&[u64]> = vec![w.as_slice(); 3];
        for (profile, digest) in [
            (BinZkProfile::Everyday80, "1736b65c3ced0ea7a2f3532d9567a44aff5c2926e69e4fa39e5a5fd59290279a"),
            (BinZkProfile::Standard128, "0ffe4cd84d3498c5f047a36e99e725ed54c44562157aae0fb9f734773c378b4c"),
        ] {
            let mut rng = XofRng::from_seed([0xB7 ^ profile.id(); 32]);
            if profile == BinZkProfile::Everyday80 {
                crate::zk::set_force_general_position_fails_for_test(2);
            }
            let proof = prove_slab_circuit_batch(&items, &witnesses, profile, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
            assert_eq!(proof.members.len(), 3);
            let wire = proof.to_wire_bytes();
            assert_borrowed_wire(&wire, digest);
            assert_eq!(SlabBatchProof::from_wire_bytes(&wire), Ok(proof.clone()));
            let mut trailing = wire.clone();
            trailing.push(0);
            assert!(SlabBatchProof::from_wire_bytes(&trailing).is_err());
            assert!(SlabBatchProof::from_wire_bytes(&wire[..wire.len() - 1]).is_err());
            let mut bomb = wire.clone();
            bomb[8..16].copy_from_slice(&(u32::MAX as u64).to_le_bytes());
            assert!(SlabBatchProof::from_wire_bytes(&bomb).is_err());
            assert_eq!(verify_slab_circuit_batch(&items, profile, dsig_binfield::Destination::Offchain, &proof), Ok(()));

            // One opening for three instances costs less than three single proofs.
            let single = prove_slab_circuit(&c, &pub_io, &w, contexts[0], profile, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
            assert!(proof.byte_len() < 3 * single.byte_len());

            // Fewer instances, another order of contexts, another context, other public words.
            assert!(verify_slab_circuit_batch(&items[..2], profile, dsig_binfield::Destination::Offchain, &proof).is_err());
            let swapped = [items[1], items[0], items[2]];
            assert!(verify_slab_circuit_batch(&swapped, profile, dsig_binfield::Destination::Offchain, &proof).is_err());
            let mut other_ctx = items.clone();
            other_ctx[2].context = b"turn-9";
            assert!(verify_slab_circuit_batch(&other_ctx, profile, dsig_binfield::Destination::Offchain, &proof).is_err());
            let bad_pub = [pub_io[0] ^ 1, pub_io[1]];
            let mut other_pub = items.clone();
            other_pub[1].pub_io = &bad_pub;
            assert!(verify_slab_circuit_batch(&other_pub, profile, dsig_binfield::Destination::Offchain, &proof).is_err());

            // A member's proof moved to another slot, and a profile the verifier did not ask for.
            let mut moved = proof.clone();
            moved.members.swap(0, 1);
            let moved_ok = verify_slab_circuit_batch(&items, profile, dsig_binfield::Destination::Offchain, &moved).is_ok();
            assert_eq!(moved_ok, proof.members[0] == proof.members[1]);
            let other_profile = if profile == BinZkProfile::Everyday80 {
                BinZkProfile::Standard128
            } else {
                BinZkProfile::Everyday80
            };
            assert!(verify_slab_circuit_batch(&items, other_profile, dsig_binfield::Destination::Offchain, &proof).is_err());
        }
        // An unsatisfying witness for one instance refuses the whole batch.
        let mut bad = w.clone();
        bad[2] ^= 1;
        let bad_witnesses: Vec<&[u64]> = vec![w.as_slice(), bad.as_slice(), w.as_slice()];
        let mut rng = XofRng::from_seed([1; 32]);
        assert!(
            prove_slab_circuit_batch(&items, &bad_witnesses, BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut rng)
                .is_err()
        );
        // A batch of no instances is not a proof of anything.
        let one =
            prove_slab_circuit(&c, &pub_io, &w, b"x", BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
        let empty =
            SlabBatchProof { members: Vec::new(), arx_proofs: Vec::new(), wiring_proof: one.wiring_proof, opening: one.opening };
        assert_eq!(
            verify_slab_circuit_batch(&[], BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &empty),
            Err(SlabCircuitError::ProofShape)
        );
    }

    #[test]
    fn slab_circuit_binds_the_circuit_and_every_relation() {
        let bytes = kat_bytes();
        let c = LoadedSlabCircuit::from_slbc_bytes(&bytes).unwrap();
        let (pub_io, w) = kat_witness();
        let profile = BinZkProfile::Everyday80;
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
        let forged = prove_slab_circuit(&relaxed, &forged_pub, &w_relaxed, b"ctx", profile, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
        assert!(verify_slab_circuit(&c, &forged_pub, b"ctx", profile, dsig_binfield::Destination::Offchain, &forged).is_err());
        assert_eq!(
            prove_slab_circuit(&c, &forged_pub, &w_relaxed, b"ctx", profile, dsig_binfield::Destination::Offchain, &mut rng),
            Err(SlabCircuitError::Unsatisfied { at: Some(Location::MulRow(0)) })
        );
    }

    #[test]
    fn slab_circuit_general_position_retry_succeeds_under_uniform() {
        let c = LoadedSlabCircuit::from_slbc_bytes(&kat_bytes()).unwrap();
        let (pub_io, w) = kat_witness();
        let mut rng = XofRng::from_seed([0x69; 32]);
        crate::zk::set_force_general_position_fails_for_test(2);
        let proof = prove_slab_circuit(
            &c,
            &pub_io,
            &w,
            b"gp-retry",
            BinZkProfile::Everyday80,
            dsig_binfield::Destination::Offchain,
            &mut rng,
        )
        .unwrap();
        assert_borrowed_wire(&proof.to_wire_bytes(), "4ebd4402bc69ae34de7121f8096c36f7ba39e6caaa78cf0bcd235c6460ea54c0");
        assert_eq!(
            verify_slab_circuit(&c, &pub_io, b"gp-retry", BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &proof),
            Ok(())
        );
    }

    #[test]
    fn linked_slab_retries_bind_fresh_roots_to_the_same_witness() {
        let c = LoadedSlabCircuit::from_slbc_bytes(&kat_bytes()).unwrap();
        let (io, words) = kat_witness();
        let (profile, dest) = (BinZkProfile::Everyday80, Destination::Offchain);
        let link = |plan: &SlabCircuitPlan<'_>| LinearBitsCo {
            labels: [b"fixed", b"round", b"value"],
            fixed: vec![(plan.bit_position(0, 0), words[0] & 1 != 0)],
            forms: Vec::new(),
            header: Vec::new(),
        };
        let mut roots = Vec::new();
        crate::zk::set_force_general_position_fails_for_test(2);
        let (proof, linked) = prove_slab_circuit_linked(
            &c, &io, &words, b"linked", profile, dest, &mut XofRng::from_seed([0x53; 32]),
            |plan, root| {
                roots.push(root.to_vec());
                Ok::<_, ()>(link(plan))
            },
        ).unwrap().unwrap();
        assert_eq!(roots.len(), 3);
        assert!(roots.windows(2).all(|r| r[0] != r[1]));
        assert_eq!(roots[2], proof.opening.commitment_root());
        assert_borrowed_wire(
            &[proof.to_wire_bytes(), linked.to_bytes()].concat(),
            "3e51e0aeca26e68fe8ca575d4241c56999ee02774d7ebe40f1dbb510da1bbe23",
        );
        verify_slab_circuit_linked(&c, &io, b"linked", profile, dest, &proof, &linked, |plan| {
            Ok::<_, ()>(link(plan))
        }).unwrap().unwrap();
    }

    #[test]
    fn slab_circuit_wire_count_admission_matches_reader() {
        for reason in ["too many Shout batches for wire format", "too many batch members for wire format"] {
            for n in [4095, 4096] {
                assert_eq!(check_wire_count(n, reason), Ok(()));
            }
            assert_eq!(check_wire_count(4097, reason), Err(SlabCircuitError::Unsupported(reason)));
        }
    }

    #[test]
    fn slab_circuit_tiled_words_preserve_public_wiring_and_hidden_opening() {
        // Public inputs at the first two words and public output at the final live word.
        let mut b = b"SLBC".to_vec();
        b.extend(u32s(&[1, 6176, 3, 1, 0, 0, 0, 0, 1, 6175]));
        b.extend([word(0), word(1), word(6175)].concat());
        let c = LoadedSlabCircuit::from_slbc_bytes(&b).unwrap();
        let io = [0xaa, 0x0f, 0x0a];
        let mut witness = vec![0x55; c.num_words()];
        witness[..2].copy_from_slice(&io[..2]);
        witness[6175] = io[2];
        c.check_witness(&io, &witness).unwrap();
        assert!(matches!(c.build_tiled_plan(&io[..2]), Err(SlabCircuitError::PubIoLength)));
        let plan = c.build_tiled_plan(&io).unwrap();
        let classic = c.build_plan(&io).unwrap();
        assert_eq!(plan.layout.axes(SegId(0)), &[Axis::zero(13, 6176)]);
        assert_eq!(plan.layout.words(), 8192);
        assert_eq!(plan.layout.committed_data_bits(), 6176 * 64);
        assert_eq!(classic.layout.committed_data_bits(), 8192 * 64);
        assert_eq!(plan.shapes(), classic.shapes());
        let mut rng = XofRng::from_seed([0x61; 32]);
        let statement = c.statement_bytes(&io, b"tiled-words");
        let data = c.fill_table_words(&plan, &witness, &statement, &mut rng).unwrap();
        assert_eq!(&data[..6176], &witness);
        assert!(data[6176..].iter().all(|&w| w == 0));
        let profile = BinZkProfile::Standard128;
        let context = b"tiled-words";
        let proof = prove_slab_circuit(&c, &io, &witness, context, profile, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
        let proof = SlabCircuitProof::from_wire_bytes(&proof.to_wire_bytes()).unwrap();
        assert_eq!(verify_slab_circuit(&c, &io, context, profile, dsig_binfield::Destination::Offchain, &proof), Ok(()));
        assert!(verify_slab_circuit(&c, &[io[0], io[1], io[2] ^ 1], context, profile, dsig_binfield::Destination::Offchain, &proof).is_err());
        assert!(verify_slab_circuit(&c, &io, b"wrong context", profile, dsig_binfield::Destination::Offchain, &proof).is_err());
    }

    /// A hiding proof commits the smaller of the two tables, with the words' power of two or with the circuit's own words, and the
    /// first where they are of one size. It verifies either way, and the cut one's opening is a size smaller.
    #[test]
    fn a_hiding_proof_commits_the_smaller_table() {
        let (profile, dest) = (BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain);
        let mut seen = [false; 2];
        for words in [4u32, 1000, 1024, 1100, 1900, 2048, 2100, 4320] {
            let mut b = b"SLBC".to_vec();
            b.extend(u32s(&[1, words, 1, 1, 0, 0, 0, words - 1]));
            b.extend([word(0), word(1), word(words - 1)].concat());
            let c = LoadedSlabCircuit::from_slbc_bytes(&b).unwrap();
            let mut w = vec![0x0f0f; c.num_words()];
            w[words as usize - 1] = 0x0f0f;
            let io = [0x0f0f];
            let vars = |plan: &SlabCircuitPlan<'_>| {
                let slots = crate::zk::cop_mask_slots(&plan.shapes());
                let choice = crate::zk::PlanChoice::Table(dest);
                crate::zk::resolve_uniform_plan(&plan.layout, slots, crate::zk::uniform_target(profile), &choice).unwrap().0.params.bit_vars
            };
            let [whole, cut] = [c.build_plan(&io).unwrap(), c.build_tiled_plan(&io).unwrap()].map(|p| vars(&p));
            let plan = c.build_hiding_plan::<BinExt>(&io, profile, dest, None).unwrap();
            assert_eq!((vars(&plan), plan.layout.is_tiled()), (whole.min(cut), cut < whole), "{words} words: {whole} and {cut}");
            seen[usize::from(cut < whole)] = true;
            let proof = prove_slab_circuit(&c, &io, &w, b"cut", profile, dest, &mut XofRng::from_seed([0x62; 32])).unwrap();
            assert_eq!(verify_slab_circuit(&c, &io, b"cut", profile, dest, &proof), Ok(()), "{words} words");
            assert_eq!(verify_slab_circuit_by(&c, &io, b"cut", profile, dest, &proof, Receivers::Lean), Ok(()), "{words} words, compiled receivers");
        }
        assert_eq!(seen, [true; 2], "circuits of both kinds");
    }

    #[test]
    fn slab_circuit_pure_and_zero_wiring_proves_under_uniform() {
        let mut b = b"SLBC".to_vec();
        // v1, 3 words, 0 pub_io, 1 AND row, 0 mul, 0 tables, 0 reads
        for v in [1u32, 3, 0, 1, 0, 0, 0] {
            b.extend_from_slice(&v.to_le_bytes());
        }
        b.extend([word(0), word(1), word(2)].concat());
        let c = LoadedSlabCircuit::from_slbc_bytes(&b).unwrap();
        assert!(c.pure_and_system().is_some());
        let w = vec![0xAAAA_5555_1234_5678u64, 0xF0F0_0F0F_8765_4321u64, 0xAAAA_5555_1234_5678u64 & 0xF0F0_0F0F_8765_4321u64];
        let mut rng = XofRng::from_seed([0x3A; 32]);
        let proof = prove_slab_circuit(&c, &[], &w, b"pure-and", BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
        assert!(proof.wiring_proof.inner().parts.is_empty());
        let wire = proof.to_wire_bytes();
        assert_eq!(SlabCircuitProof::from_wire_bytes(&wire), Ok(proof.clone()));
        assert_eq!(verify_slab_circuit(&c, &[], b"pure-and", BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &proof), Ok(()));
        let mut tampered = proof;
        tampered.and_proof.tamper_for_test(|inner, _, _, _| inner.seg_val ^= BinExt::ONE);
        assert!(verify_slab_circuit(&c, &[], b"pure-and", BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &tampered).is_err());
    }

    /// A hiding proof over `GF(2^192)` (Everyday80's field) of a circuit of word rows, a 64-bit
    /// multiplier and wiring proves and verifies at `GF(2^192)`, and is refused for another
    /// `pub_io`, another context and a changed word-row value; it is smaller than the proof of the
    /// same statement at `GF(2^320)`. Neither field's proof bytes verify at the other field: they
    /// fail to decode there or decode to a proof the verifier refuses. A circuit with lookups (the
    /// KAT's two read tables) proves and verifies at `GF(2^192)` too, hiding and transparent, is
    /// smaller than at `GF(2^320)`, and a changed lookup value in either table's proof is refused.
    /// A `128 x 128 -> 256` row, exact at `GF(2^320)` and not at `GF(2^192)`, is refused there
    /// ([`INEXACT_ROWS`]).
    #[test]
    fn hiding_proof_at_192_verifies_at_its_own_field() {
        use dsig_binfield::BinExt192;
        let mut b = b"SLBC".to_vec();
        // v1, 5 words, 1 pub_io, 1 AND row, 1 mul row, 0 tables, 0 reads; pub_io w2.
        for v in [1u32, 5, 1, 1, 1, 0, 0, 2] {
            b.extend_from_slice(&v.to_le_bytes());
        }
        b.extend([word(0), word(1), word(4)].concat());
        b.extend([word(0), lin(1, &[(1, 0, 0)]), word(2), word(3)].concat());
        let c = LoadedSlabCircuit::from_slbc_bytes(&b).unwrap();
        let (x, y) = (0xDEAD_BEEF_0123_4567u64, 0xFEED_FACE_89AB_CDEEu64);
        let prod = u128::from(x) * u128::from(y ^ 1);
        let w = vec![x, y, prod as u64, (prod >> 64) as u64, x & y];
        let io = [prod as u64];
        let (profile, dest) = (BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain);
        let p192 = prove_slab_circuit_at::<BinExt192>(&c, &io, &w, b"f192", profile, dest, &mut XofRng::from_seed([0x19; 32])).unwrap();
        assert_eq!(p192.mul_proofs.len(), 1);
        assert_eq!(verify_slab_circuit_at(&c, &io, b"f192", profile, dest, &p192), Ok(()));
        assert!(verify_slab_circuit_at(&c, &[io[0] ^ 1], b"f192", profile, dest, &p192).is_err());
        assert!(verify_slab_circuit_at(&c, &io, b"other", profile, dest, &p192).is_err());
        let mut changed = p192.clone();
        changed.and_proof.tamper_for_test(|inner, _, _, _| inner.seg_val ^= BinExt192::ONE);
        assert!(verify_slab_circuit_at(&c, &io, b"f192", profile, dest, &changed).is_err());
        let bytes192 = p192.to_bytes();
        assert_borrowed_wire(&bytes192, "56c91517659ecc70e11154f6676fac951a4d701138361f75d52f7835e1c02f96");
        assert_eq!(SlabCircuitProof::<BinExt192>::decode(&bytes192), Some(p192.clone()));

        let p320 = prove_slab_circuit(&c, &io, &w, b"f192", profile, dest, &mut XofRng::from_seed([0x19; 32])).unwrap();
        assert_eq!(verify_slab_circuit(&c, &io, b"f192", profile, dest, &p320), Ok(()));
        assert!(p192.byte_len() < p320.byte_len(), "{} < {}", p192.byte_len(), p320.byte_len());
        assert!(
            SlabCircuitProof::from_bytes(&bytes192).is_none_or(|p| verify_slab_circuit(&c, &io, b"f192", profile, dest, &p).is_err()),
            "a GF(2^192) proof is refused at GF(2^320)"
        );
        assert!(
            SlabCircuitProof::<BinExt192>::decode(&p320.to_bytes()).is_none_or(|p| verify_slab_circuit_at(&c, &io, b"f192", profile, dest, &p).is_err()),
            "a GF(2^320) proof is refused at GF(2^192)"
        );

        let k = LoadedSlabCircuit::from_slbc_bytes(&kat_bytes()).unwrap();
        let (kio, kw) = kat_witness();
        let k192 = prove_slab_circuit_at::<BinExt192>(&k, &kio, &kw, b"f192", profile, dest, &mut XofRng::from_seed([0x19; 32])).unwrap();
        assert_eq!(k192.shout_proofs.len(), 2);
        assert_eq!(verify_slab_circuit_at(&k, &kio, b"f192", profile, dest, &k192), Ok(()));
        assert_eq!(SlabCircuitProof::<BinExt192>::decode(&k192.to_bytes()), Some(k192.clone()));
        for i in 0..2 {
            let mut changed = k192.clone();
            changed.shout_proofs[i].tamper_for_test(|inner, _, _, _| inner.access ^= BinExt192::ONE);
            assert!(verify_slab_circuit_at(&k, &kio, b"f192", profile, dest, &changed).is_err(), "table {i}");
        }
        let k320 = prove_slab_circuit(&k, &kio, &kw, b"f192", profile, dest, &mut XofRng::from_seed([0x19; 32])).unwrap();
        assert!(k192.byte_len() < k320.byte_len(), "{} < {}", k192.byte_len(), k320.byte_len());
        let wide = LoadedSlabCircuit::from_slbc_bytes(&slbc4(&[product_row()])).unwrap();
        assert!(wide.build_plan(&[]).is_ok());
        assert_eq!(wide.build_plan_at::<BinExt192>(&[]).err(), Some(SlabCircuitError::Unsupported(INEXACT_ROWS)));
        let target = BinTarget::Everyday80;
        let t192 = prove_slab_circuit_transparent_at::<BinExt192>(&k, &kio, &kw, b"f192", target, dest, &mut XofRng::from_seed([0x19; 32])).unwrap();
        assert_eq!(verify_slab_circuit_transparent_at(&k, &kio, b"f192", target, dest, &t192), Ok(()));
        let mut changed = t192.clone();
        changed.shout_proofs[0].access ^= BinExt192::ONE;
        assert!(verify_slab_circuit_transparent_at(&k, &kio, b"f192", target, dest, &changed).is_err());
    }

    /// The hiding verifier of a plan without lookups runs the compiled sequence (`FlatC.verify`,
    /// ending `2`): the word rows' run with its one product checked by `SealC.check`, the wiring,
    /// the hiding claim batch and the bank fold, then the opening. Not accepted: a padded product
    /// wire, cross term or opened value changed by one (the product check's two facts are bank
    /// queries, folded into the word claim the opening checks), the claim batch's final value
    /// changed, a claim descriptor naming another scratch value or draw range, a run whose declared
    /// products are not its bank block's. In the hiding mode the sequence decides nothing about a
    /// carried value: a claim on another scratch value of the run passes the sequence, its claim
    /// batch's checks are bank queries, and the opening is what fails on the folded word claim
    /// (`FlatCHidModel.verify_hid_spec`); the sequence itself refuses only what it reads in the
    /// clear (a descriptor past the run's values or draws, a bank block of another shape). A claim
    /// descriptor is not the prover's: each coprocessor's `flat_run` computes it from the plan and
    /// the layout, whose descriptor words are among the binding words, and nothing of it is read
    /// from the proof. The changed descriptors below stand for a verifier built on another plan.
    #[test]
    fn hiding_verifier_runs_the_compiled_sequence() {
        let mut b = b"SLBC".to_vec();
        for v in [1u32, 3, 0, 1, 0, 0, 0] {
            b.extend_from_slice(&v.to_le_bytes());
        }
        b.extend([word(0), word(1), word(2)].concat());
        let c = LoadedSlabCircuit::from_slbc_bytes(&b).unwrap();
        let w = vec![0xAAAA_5555_1234_5678u64, 0xF0F0_0F0F_8765_4321u64, 0xAAAA_5555_1234_5678u64 & 0xF0F0_0F0F_8765_4321u64];
        let (profile, dest, ctx) = (BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, b"flat".as_slice());
        let proof = prove_slab_circuit(&c, &[], &w, ctx, profile, dest, &mut XofRng::from_seed([0x4F; 32])).unwrap();
        let plan = c.build_plan(&[]).unwrap();
        assert!(plan.shout_cos.is_empty() && plan.call_cos.is_empty(), "the compiled path");
        assert!(proof.and_proof.products().len() == 1, "one product to check");
        assert_eq!(verify_slab_circuit(&c, &[], ctx, profile, dest, &proof), Ok(()));

        let changed = |f: &dyn Fn(&mut SlabCircuitProof)| {
            let mut p = proof.clone();
            f(&mut p);
            verify_slab_circuit(&c, &[], ctx, profile, dest, &p)
        };
        assert!(changed(&|p| p.and_proof.tamper_for_test(|_, w, _, _| w[0] += BinExt::ONE)).is_err());
        assert!(changed(&|p| p.and_proof.tamper_for_test(|_, _, x, _| x[0] += BinExt::ONE)).is_err());
        assert!(changed(&|p| p.and_proof.tamper_for_test(|_, _, _, z| z[0] += BinExt::ONE)).is_err());
        assert!(changed(&|p| {
            let ZkSlabOpening::Uniform(o) = &mut p.opening;
            o.batch.value += BinExt::ONE;
        })
        .is_err());

        let statement = c.statement_bytes(&[], ctx);
        let flat = |f: &dyn Fn(&mut Vec<crate::flat_lean::FlatRun<'_, crate::hidden::Recorder<'_>>>)| {
            let mut runs = hiding_runs(&plan, &proof).unwrap();
            f(&mut runs);
            verify_hiding_flat(&plan.layout, &plan.shapes(), &proof.opening, TRANSCRIPT_TAG, &statement, profile, dest, runs, Receivers::Rust, None)
        };
        assert_eq!(flat(&|_| {}), Ok(()));
        assert!(matches!(flat(&|r| r[0].claims[0].j += 1), Err(SlabCircuitError::Slab(ZkSlabError::Pcs(_)))), "the opening fails on another carried value");
        assert_eq!(flat(&|r| r[0].claims[0].j = u64::MAX - 1), Err(SlabCircuitError::Refused), "no such scratch value");
        assert!(flat(&|r| r[0].claims[0].b += 1).is_err());
        assert_eq!(flat(&|r| r[0].claims[0].b = u64::MAX), Err(SlabCircuitError::Refused), "no such draw");
        assert!(flat(&|r| r[0].hid.prods += 1).is_err());
    }

    /// Whole-proof zero knowledge for a full [`LoadedSlabCircuit`] (`WordAndCo` + `IntMulCo` +
    /// two `PointerLinkCo`s + `Wiring`) under `ZKU1`: two distinct valid witnesses
    /// sharing the same `pub_io` produce the EXACT SAME complete proof view (every coprocessor's
    /// padded inner proof and product-check wires, the multiplier's clear `columns`, padded
    /// claim-batch rounds, clear `m~(r)`, folded `WordClaim`, and `UniformPlan::open_bound` PCS
    /// opening) under shifted bank slots, a shifted multiplier mask segment and shifted uniform
    /// words.
    #[test]
    fn slab_circuit_two_witnesses_one_whole_uniform_proof_view() {
        use crate::claim_batch::{claim_batch_clear_rounds_at, prove_claim_batch_hidden, verify_claim_batch_hidden};
        use crate::hidden::{Hid, LABEL_PRODUCTS, Recorder, Tx};
        use crate::zk::{
            LABEL_RUN, bind_uniform_statement, cop_mask_slots, fold_bank_queries, resolve_uniform_plan, uniform_target,
        };
        use dsig_binfield::GF2_64;
        use dsig_binfield::pcs::{self, BoundStatement};
        use dsig_binfield::pcs::uniform::UniformShiftSolver;
        use dsig_binfield::zk_masks::SparseQuery;

        let c = LoadedSlabCircuit::from_slbc_bytes(&kat_bytes()).unwrap();
        let (pub_io, w_a) = kat_witness();
        let w_b = kat_witness_b(&pub_io);
        assert_eq!(c.check_witness(&pub_io, &w_a), Ok(()));
        assert_eq!(c.check_witness(&pub_io, &w_b), Ok(()));
        assert_ne!(w_a, w_b);

        let plan = c.build_plan(&pub_io).unwrap();
        let shapes = plan.shapes();
        let statement = c.statement_bytes(&pub_io, b"two-witness-slab-circuit");
        let data_a = c.fill_table_words(&plan, &w_a, &statement, &mut XofRng::from_seed([1; 32])).unwrap();
        let mut data_b = c.fill_table_words(&plan, &w_b, &statement, &mut XofRng::from_seed([2; 32])).unwrap();
        assert_ne!(data_a, data_b);

        let cop_slots = cop_mask_slots(&shapes);
        let profile = BinZkProfile::Everyday80;
        let (uplan, reserved) = resolve_uniform_plan(&plan.layout, cop_slots, uniform_target(profile), &crate::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain)).unwrap();
        let nc = uplan.params.bit_vars;
        let batch_slots = 2 * nc;
        let total_slots = cop_slots + batch_slots;
        let n_words = reserved.committed_words();

        let sh_and = plan.word_co.hidden_shape(&plan.layout);
        assert_eq!(plan.mul_cos.len(), 1, "one multiplier, for the 64-bit row");
        let mul_co = &plan.mul_cos[0];
        let sh_mul = mul_co.hidden_shape(&plan.layout);
        let sh_s0 = plan.shout_cos[0].hidden_shape(&plan.layout);
        let sh_s1 = plan.shout_cos[1].hidden_shape(&plan.layout);
        let sh_wr = plan.wiring.hidden_shape(&plan.layout);
        let bases = [
            0usize,
            sh_and.slots().max(1),
            sh_and.slots().max(1) + sh_mul.slots().max(1),
            sh_and.slots().max(1) + sh_mul.slots().max(1) + sh_s0.slots().max(1),
            sh_and.slots().max(1) + sh_mul.slots().max(1) + sh_s0.slots().max(1) + sh_s1.slots().max(1),
        ];
        assert_eq!(bases[4] + sh_wr.slots().max(1), cop_slots);
        let base_batch = cop_slots;

        let mut rng = XofRng::from_seed([0xA7; 32]);
        let rand_ext = |rng: &mut XofRng| {
            BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
        };
        let bank_a: Vec<BinExt> = (0..total_slots).map(|_| rand_ext(&mut rng)).collect();
        let mut table_a = vec![0u64; n_words];
        reserved.fill_committed_table(&data_a, &bank_a, &mut table_a).unwrap();
        for (s, len) in uplan.reserved_blocks() {
            for w in &mut table_a[s..s + len] {
                *w = rng.next_u64();
            }
        }
        let code_a: Vec<u64> = (0..n_words).map(|i| table_a[uplan.table_index(i)]).collect();
        let (comm_a, state_a) = pcs::commit(&uplan.params, &code_a);

        let mut t_a = BinTranscript::new(TRANSCRIPT_TAG);
        let bound_a = bind_uniform_statement(&mut t_a, &uplan, &shapes, total_slots, &statement, &plan.layout, profile, &comm_a);
        let t_post_root = t_a.clone();

        fn run_one<C: Coprocessor>(
            layout: &Layout,
            co: &C,
            run_idx: u64,
            base: usize,
            data: &[u64],
            bank: &[BinExt],
            t: &mut BinTranscript,
        ) -> (HiddenProof<C::Proof>, Vec<(Vec<BinExt>, Hid)>, Vec<SparseQuery>)
        where
            C::Error: core::fmt::Debug,
        {
            let shape = co.hidden_shape(layout);
            let bits = crate::slab::Bits { layout, words: data };
            let mut rng_c = XofRng::from_seed([0; 32]);
            t.absorb_word(LABEL_RUN, run_idx);
            let mut rep = t.clone();
            let pads = &bank[base..base + shape.slots()];
            let mut tx = Tx::padded(t, &pads[..shape.sends]);
            let (inner, _) = co.prove_in(&bits, &mut rng_c, &mut tx).unwrap();
            let mut rec = Recorder::prover(base, shape, pads);
            let hid = co.verify_in(layout, &inner, &mut rec, &mut rep).unwrap();
            let ((products, cross, opened), qs) = rec.seal_prover(t).unwrap();
            (HiddenProof { inner, products, cross, opened }, hid, qs)
        }

        let run_all = |data: &[u64], bank: &[BinExt], t: &mut BinTranscript| {
            let (p_and, h0, q0) = run_one(&plan.layout, &plan.word_co, 0, bases[0], data, bank, t);
            let (p_mul, h1, q1) = run_one(&plan.layout, mul_co, 1, bases[1], data, bank, t);
            let (p_s0, h2, q2) = run_one(&plan.layout, &plan.shout_cos[0], 2, bases[2], data, bank, t);
            let (p_s1, h3, q3) = run_one(&plan.layout, &plan.shout_cos[1], 3, bases[3], data, bank, t);
            let (p_wr, h4, q4) = run_one(&plan.layout, &plan.wiring, 4, bases[4], data, bank, t);
            let claims: Vec<_> = h0.into_iter().chain(h1).chain(h2).chain(h3).chain(h4).collect();
            let qs: Vec<_> = q0.into_iter().chain(q1).chain(q2).chain(q3).chain(q4).collect();
            ((p_and, p_mul, p_s0, p_s1, p_wr), claims, qs)
        };

        let (proofs_a, claims_a, mut queries_a) = run_all(&data_a, &bank_a, &mut t_a);
        let t_before_batch = t_a.clone();
        let (batch_a, r_batch, batch_q_a) =
            prove_claim_batch_hidden(&reserved, &table_a, &claims_a, base_batch, &bank_a[base_batch..], &mut t_a).unwrap();
        if let Some(q) = batch_q_a {
            queries_a.push(q);
        }
        let word_claim_a = fold_bank_queries(&reserved, total_slots, &queries_a, &mut t_a).unwrap();
        let (pcs_a, coins_a) = uplan
            .open_bound_with_coins(&bound_a, &state_a, &[(r_batch.clone(), batch_a.value)], word_claim_a.as_ref(), &mut t_a)
            .expect("general position");

        // Extract sent field elements from each coprocessor proof of Witness A.
        let sent_and: Vec<BinExt> = proofs_a.0.inner().outer.iter().flatten().copied()
            .chain(proofs_a.0.inner().finals)
            .chain(proofs_a.0.inner().inner.iter().flatten().copied())
            .chain(core::iter::once(proofs_a.0.inner().seg_val))
            .collect();
        // The multiplier's padded fields in the order `IntMulCo::prove_in` sends them; `columns`
        // goes in the clear and is not among them.
        let mp = proofs_a.1.inner();
        let sent_mul = mp.padded_values();
        assert_eq!(sent_mul.len(), mul_co.hidden_shape(&plan.layout).sends);
        let shout_sent = |s: &PointerLinkProof| -> Vec<BinExt> { s.sent_in_order() };
        let sent_s0 = shout_sent(proofs_a.2.inner());
        let sent_s1 = shout_sent(proofs_a.3.inner());
        let sent_wr: Vec<BinExt> = proofs_a.4.inner().parts.iter().map(|p| p.sum)
            .chain(proofs_a.4.inner().parts.iter().flat_map(|p| p.rounds.iter().flatten().copied().chain(core::iter::once(p.value))))
            .collect();

        // Solve Witness B's coprocessor bank pads so every coprocessor reproduces Witness A's view.
        fn explain_one<C: Coprocessor>(
            layout: &Layout,
            co: &C,
            run_idx: u64,
            base: usize,
            data_b: &[u64],
            hp_a: &HiddenProof<C::Proof>,
            sent_a: &[BinExt],
            bank_b: &mut [BinExt],
            tb: &mut BinTranscript,
        ) where
            C::Proof: PartialEq + core::fmt::Debug,
            C::Error: core::fmt::Debug,
        {
            let shape = co.hidden_shape(layout);
            let bits_b = crate::slab::Bits { layout, words: data_b };
            let mut rng_c = XofRng::from_seed([0; 32]);
            tb.absorb_word(LABEL_RUN, run_idx);
            let rep = tb.clone();
            let mut tx = Tx::explaining(tb, sent_a);
            let (inner_b, _) = co.prove_in(&bits_b, &mut rng_c, &mut tx).unwrap();
            assert_eq!(&inner_b, hp_a.inner());
            let mut pads = tx.explained_pads();
            if shape.products > 0 {
                pads.resize(shape.slots(), BinExt::ZERO);
                let factors = {
                    let mut rec = Recorder::prover(base, shape, &pads);
                    co.verify_in(layout, &inner_b, &mut rec, &mut rep.clone()).unwrap();
                    rec.factor_values()
                };
                tb.absorb_ext(LABEL_PRODUCTS, hp_a.products());
                tb.absorb_ext(LABEL_PRODUCTS, hp_a.cross());
                let e = tb.challenge_ext();
                tb.absorb_ext(b"dsig-spine/hidden/opened", hp_a.opened());
                pads.truncate(shape.sends);
                for (j, &(fa, fb)) in factors.iter().enumerate() {
                    let alpha = hp_a.opened()[j] + e * fa;
                    pads.extend([hp_a.products()[j] + fa * fb, alpha, hp_a.cross()[j] + alpha * fb]);
                }
            }
            bank_b[base..base + shape.slots()].copy_from_slice(&pads);
        }

        // The multiplier's `columns[i] = s_i + q_i` are sent in the clear, `q_i` the field element
        // in words `5 i .. 5 i + 5` of its mask segment, and `s_i` a function of the witness and
        // of challenges drawn before the columns. Those challenges are the same in A's run and in
        // B's explanation (every padded message before them is explained to be A's), so B's
        // explaining pass reads `s_B + q_B`, and adding `columns_A + columns_B` to B's mask
        // makes B send A's columns. The explanation below then runs on the shifted mask.
        {
            let mut tb = t_post_root.clone();
            let mut scratch = vec![BinExt::ZERO; total_slots];
            explain_one(&plan.layout, &plan.word_co, 0, bases[0], &data_b, &proofs_a.0, &sent_and, &mut scratch, &mut tb);
            tb.absorb_word(LABEL_RUN, 1);
            let mut tx = Tx::explaining(&mut tb, &sent_mul);
            let bits_b = crate::slab::Bits { layout: &plan.layout, words: &data_b };
            let (inner_b, _) = mul_co.prove_in(&bits_b, &mut XofRng::from_seed([0; 32]), &mut tx).unwrap();
            assert_ne!(inner_b.columns, mp.columns, "witness B's own mask sends other columns");
            let mask = plan.layout.word_range(mul_co.mask);
            for (i, (&ca, &cb)) in mp.columns.iter().zip(&inner_b.columns).enumerate() {
                let delta = ca ^ cb;
                for l in 0..5 {
                    data_b[mask.start + 5 * i + l] ^= delta.0[l].0;
                }
            }
        }

        let mut bank_b = vec![BinExt::ZERO; total_slots];
        {
            let mut tb = t_post_root.clone();
            explain_one(&plan.layout, &plan.word_co, 0, bases[0], &data_b, &proofs_a.0, &sent_and, &mut bank_b, &mut tb);
            explain_one(&plan.layout, mul_co, 1, bases[1], &data_b, &proofs_a.1, &sent_mul, &mut bank_b, &mut tb);
            explain_one(&plan.layout, &plan.shout_cos[0], 2, bases[2], &data_b, &proofs_a.2, &sent_s0, &mut bank_b, &mut tb);
            explain_one(&plan.layout, &plan.shout_cos[1], 3, bases[3], &data_b, &proofs_a.3, &sent_s1, &mut bank_b, &mut tb);
            explain_one(&plan.layout, &plan.wiring, 4, bases[4], &data_b, &proofs_a.4, &sent_wr, &mut bank_b, &mut tb);
        }

        // Solve Witness B's batch bank pads + uniform words using `UniformShiftSolver` + `pad_kernel_shifts`.
        let gammas: Vec<BinExt> = {
            let mut tg = t_before_batch;
            tg.absorb_count(b"dsig-slab/claim-batch/v1", claims_a.len());
            for (_, h) in &claims_a {
                tg.absorb_ext(b"dsig-slab/claim-batch/value", &[h.c]);
            }
            let gamma = tg.challenge_ext();
            core::iter::successors(Some(BinExt::ONE), |p| Some(*p * gamma)).take(claims_a.len()).collect()
        };
        let claim_pts: Vec<&[BinExt]> = claims_a.iter().map(|(z, _)| z.as_slice()).collect();

        let solver = UniformShiftSolver::new(&uplan, &[(r_batch.clone(), batch_a.value)], word_claim_a.as_ref(), &coins_a).unwrap();
        let make_non_uniform_delta = |bank_delta_batch: &[BinExt]| -> Vec<u64> {
            let mut full_bank = bank_b.clone();
            for j in 0..batch_slots {
                full_bank[base_batch + j] = bank_a[base_batch + j] ^ bank_delta_batch[j];
            }
            let mut tb = vec![0u64; n_words];
            reserved.fill_committed_table(&data_b, &full_bank, &mut tb).unwrap();
            (0..n_words).map(|i| if uplan.is_uniform(i) { 0 } else { table_a[i] ^ tb[i] }).collect()
        };
        let eval_q_batch = |delta: &[u64]| -> Vec<BinExt> {
            let (rounds, _) = claim_batch_clear_rounds_at(&reserved, delta, &claim_pts, &gammas, &r_batch);
            rounds.into_iter().flatten().collect()
        };

        let mut init_batch = vec![BinExt::ZERO; batch_slots];
        let batch_q = queries_a.last().expect("batch query");
        let cop_rhs = batch_q
            .terms
            .iter()
            .filter(|&&(s, _)| s < base_batch)
            .fold(BinExt::ZERO, |acc, &(s, c)| acc ^ (c * (bank_a[s] ^ bank_b[s])));
        let &(first_slot, first_c) = batch_q
            .terms
            .iter()
            .find(|&&(s, c)| s >= base_batch && c != BinExt::ZERO)
            .expect("batch slot term");
        init_batch[first_slot - base_batch] = cop_rhs * first_c.inverse();
        let delta_0 = make_non_uniform_delta(&init_batch);
        let u_0 = solver.explain_shift(&delta_0).expect("u_0");
        let d0_full: Vec<u64> = delta_0.iter().zip(&u_0).map(|(&a, &b)| a ^ b).collect();
        let delta_b_batch = eval_q_batch(&d0_full);

        let delta_1 = make_non_uniform_delta(&delta_b_batch);
        let u_1 = solver.explain_shift(&delta_1).expect("u_1");
        let d1_full: Vec<u64> = delta_1.iter().zip(&u_1).map(|(&a, &b)| a ^ b).collect();
        let q_1: Vec<BinExt> = eval_q_batch(&d1_full)
            .into_iter()
            .zip(&delta_b_batch)
            .map(|(a, &b)| a ^ b)
            .collect();
        assert!(q_1[..2 * (6 + uplan.pad_bits)].iter().all(|&x| x == BinExt::ZERO));

        let active_idx: Vec<usize> = (2 * (6 + uplan.pad_bits)..batch_slots).collect();
        let n_bits = 320 * active_idx.len();
        let pack_bits = |v: &[BinExt]| -> Vec<u64> {
            let mut out = Vec::with_capacity(5 * active_idx.len());
            for &idx in &active_idx {
                for l in 0..5 {
                    out.push(v[idx].0[l].0);
                }
            }
            out
        };
        // Each kernel vector, scaled by the 64 bits of `GF(2^64)`, adds at most 64 dimensions over
        // `GF(2)`, so the residual's `n_bits` need at least `n_bits / 64` of them; take twice that.
        let kernels = solver.pad_kernel_shifts(2 * n_bits / 64).expect("pad kernels");

        // Where each table word comes from, for the report below: segment `s` as `s + 1`, the
        // mask bank as `u64::MAX`, and 0 for a word neither writes (reserved or uniform).
        let origin: Vec<u64> = {
            let lay = &plan.layout;
            let mut logical = vec![0u64; lay.words()];
            for s in 0..lay.segments().len() {
                logical[lay.word_range(SegId(s))].fill(s as u64 + 1);
            }
            let bank = vec![BinExt(core::array::from_fn(|_| GF2_64(u64::MAX))); total_slots];
            let mut out = vec![0u64; n_words];
            reserved.fill_committed_table(&logical, &bank, &mut out).unwrap();
            out
        };
        let origin_name = |i: usize| -> String {
            match origin[i] {
                0 if uplan.is_uniform(i) => "uniform".into(),
                0 => "reserved".into(),
                u64::MAX => "bank".into(),
                s => plan.layout.segments()[s as usize - 1].name.clone(),
            }
        };
        // The nonzero words of `v` as runs `origin start..end`.
        let runs = |v: &[u64]| -> String {
            let mut out = Vec::new();
            let mut i = 0;
            while i < v.len() {
                if v[i] == 0 {
                    i += 1;
                    continue;
                }
                let (start, name) = (i, origin_name(i));
                while i < v.len() && v[i] != 0 && origin_name(i) == name {
                    i += 1;
                }
                out.push(format!("{name} {start}..{i}"));
            }
            out.join(", ")
        };
        // Per active slot, whether a packed vector is nonzero on it.
        let slots_hit = |v: &[u64]| -> Vec<bool> { v.chunks(5).map(|c| c.iter().any(|&w| w != 0)).collect() };
        let residual_source: Vec<u64> = d0_full.iter().zip(&d1_full).map(|(&a, &b)| a ^ b).collect();
        let residual_before = slots_hit(&pack_bits(&q_1));
        let mut reach = vec![0usize; active_idx.len()];
        let mut kernel_words = vec![0u64; n_words];
        for kv in &kernels {
            for (acc, &w) in kernel_words.iter_mut().zip(kv) {
                *acc |= w;
            }
        }

        let mut basis: Vec<(Vec<u64>, usize, Vec<(usize, u64)>)> = Vec::with_capacity(n_bits);
        let mut target = pack_bits(&q_1);
        let mut solved_comb: Vec<(usize, u64)> = Vec::new();
        'outer: for (ki, kv) in kernels.iter().enumerate() {
            for bit in 0..64u32 {
                let scale = GF2_64(1u64 << bit);
                let scaled: Vec<u64> = kv.iter().map(|&w| if w == 0 { 0 } else { (GF2_64(w) * scale).0 }).collect();
                let mut vec_b = pack_bits(&eval_q_batch(&scaled));
                for (r, hit) in reach.iter_mut().zip(slots_hit(&vec_b)) {
                    *r += usize::from(hit);
                }
                let mut comb: Vec<(usize, u64)> = vec![(ki, 1u64 << bit)];
                for (brow, p, bcomb) in &basis {
                    if (vec_b[p / 64] >> (p % 64)) & 1 == 1 {
                        vec_b.iter_mut().zip(brow).for_each(|(a, &c)| *a ^= c);
                        for &(bi, bm) in bcomb {
                            if let Some(s) = comb.iter_mut().find(|(i, _)| *i == bi) {
                                s.1 ^= bm;
                            } else {
                                comb.push((bi, bm));
                            }
                        }
                    }
                }
                if let Some(p) = (0..n_bits).find(|&p| (vec_b[p / 64] >> (p % 64)) & 1 == 1) {
                    comb.retain(|&(_, m)| m != 0);
                    if (target[p / 64] >> (p % 64)) & 1 == 1 {
                        target.iter_mut().zip(&vec_b).for_each(|(a, &c)| *a ^= c);
                        for &(bi, bm) in &comb {
                            if let Some(s) = solved_comb.iter_mut().find(|(i, _)| *i == bi) {
                                s.1 ^= bm;
                            } else {
                                solved_comb.push((bi, bm));
                            }
                        }
                        if target.iter().all(|&w| w == 0) {
                            break 'outer;
                        }
                    }
                    basis.push((vec_b, p, comb));
                }
            }
        }
        if target.iter().any(|&w| w != 0) {
            let left: Vec<u32> = target.chunks(5).map(|c| c.iter().map(|w| w.count_ones()).sum()).collect();
            println!(
                "claim batch: {} committed vars, pad_bits {}, row_bits {}, rows {}, uniform rows {}, batch slots {batch_slots}",
                nc,
                uplan.pad_bits,
                uplan.row_bits(),
                uplan.rows(),
                uplan.uniform_rows
            );
            println!("segments: {:?}", plan.layout.segments().iter().map(|s| (&s.name, s.vars)).collect::<Vec<_>>());
            println!("bank ranges: {:?}", reserved.bank_ranges());
            println!("residual source (d0 ^ d1): {}", runs(&residual_source));
            println!("kernel vectors' words: {}", runs(&kernel_words));
            for (k, &idx) in active_idx.iter().enumerate() {
                println!(
                    "active slot {idx} (round {}, {}): residual before kernels {}, kernel vectors reaching it {}, bits left {}",
                    idx / 2,
                    if idx % 2 == 0 { "c0" } else { "c2" },
                    if residual_before[k] { "nonzero" } else { "zero" },
                    reach[k],
                    left[k]
                );
            }
        }
        assert!(
            target.iter().all(|&w| w == 0),
            "ker(V_open) explains the entire claim-batch residual: {} of {n_bits} residual bits left, kernel rank {} \
             from {} kernel vectors, batch slots {batch_slots}, active {}",
            target.iter().map(|w| w.count_ones()).sum::<u32>(),
            basis.len(),
            kernels.len(),
            active_idx.len(),
        );

        for j in 0..batch_slots {
            bank_b[base_batch + j] = bank_a[base_batch + j] ^ delta_b_batch[j];
        }
        let mut u_ker = vec![0u64; n_words];
        for (ki, mask) in solved_comb {
            if mask == 0 {
                continue;
            }
            let scale = GF2_64(mask);
            for (dst, &w) in u_ker.iter_mut().zip(&kernels[ki]) {
                if w != 0 {
                    *dst ^= (GF2_64(w) * scale).0;
                }
            }
        }
        let mut table_b = vec![0u64; n_words];
        reserved.fill_committed_table(&data_b, &bank_b, &mut table_b).unwrap();
        for i in 0..n_words {
            if uplan.is_uniform(i) {
                table_b[i] = table_a[i] ^ u_1[i] ^ u_ker[i];
            }
        }
        assert_ne!(table_a, table_b);
        assert_ne!(bank_a, bank_b);

        // Run the unmodified prover on Witness B from `t_post_root` and check bit-for-bit view equality!
        let code_b: Vec<u64> = (0..n_words).map(|i| table_b[uplan.table_index(i)]).collect();
        let (comm_b, state_b) = pcs::commit(&uplan.params, &code_b);
        let bound_b = BoundStatement::bind_with(
            &uplan.params,
            &comm_b,
            &mut BinTranscript::new(b"hvzk-test-b"),
            b"p",
            b"r",
            |_| {},
            |_| {},
        );

        let mut t_b = t_post_root.clone();
        let (proofs_b, claims_b, mut queries_b) = run_all(&data_b, &bank_b, &mut t_b);
        assert_eq!(proofs_a.0, proofs_b.0, "WordAndCo hiding proof identical");
        assert_eq!(proofs_a.1, proofs_b.1, "IntMulCo hiding proof identical");
        assert_eq!(proofs_a.2, proofs_b.2, "PointerLinkCo #0 hiding proof identical");
        assert_eq!(proofs_a.3, proofs_b.3, "PointerLinkCo #1 hiding proof identical");
        assert_eq!(proofs_a.4, proofs_b.4, "Wiring hiding proof identical");
        assert_eq!(claims_a, claims_b, "hidden claims identical");

        let (batch_b, r_batch_b, batch_q_b) =
            prove_claim_batch_hidden(&reserved, &table_b, &claims_b, base_batch, &bank_b[base_batch..], &mut t_b).unwrap();
        assert_eq!(batch_a, batch_b, "padded claim-batch rounds and clear m~(r) identical");
        assert_eq!(r_batch, r_batch_b);
        if let Some(q) = batch_q_b {
            queries_b.push(q);
        }
        assert_eq!(queries_a, queries_b, "all bank queries identical");
        let word_claim_b = fold_bank_queries(&reserved, total_slots, &queries_b, &mut t_b).unwrap();
        assert_eq!(word_claim_a, word_claim_b, "folded WordClaim identical");

        let pcs_b = uplan
            .open_bound(&bound_b, &state_b, &[(r_batch_b, batch_b.value)], word_claim_b.as_ref(), &mut t_b)
            .expect("general position");
        assert_eq!(pcs_a.lane_evals, pcs_b.lane_evals);
        assert_eq!(pcs_a.sumcheck, pcs_b.sumcheck);
        assert_eq!(pcs_a.fold_terms, pcs_b.fold_terms);
        assert_eq!(pcs_a.inner_roots, pcs_b.inner_roots);
        assert_eq!(pcs_a.final_coeffs, pcs_b.final_coeffs);
        assert_eq!(pcs_a.pow_nonce, pcs_b.pow_nonce);
        for (s, (oa, ob)) in pcs_a.openings.iter().zip(&pcs_b.openings).enumerate() {
            assert_eq!(oa.base_fibers, ob.base_fibers, "stage {s} opened base fibers identical");
            assert_eq!(oa.ext_fibers, ob.ext_fibers, "stage {s} opened ext fibers identical");
        }

        // Verify Witness B's full proof view against `comm_b` under `t_post_root`.
        let mut tv_b = t_post_root;
        fn verify_one<C: Coprocessor>(
            layout: &Layout,
            co: &C,
            run_idx: u64,
            base: usize,
            hp: &HiddenProof<C::Proof>,
            t: &mut BinTranscript,
        ) -> (Vec<(Vec<BinExt>, Hid)>, Vec<SparseQuery>)
        where
            C::Error: core::fmt::Debug,
        {
            let shape = co.hidden_shape(layout);
            t.absorb_word(LABEL_RUN, run_idx);
            let mut rec = Recorder::verifier(base, shape, hp.products());
            let hid = co.verify_in(layout, hp.inner(), &mut rec, t).unwrap();
            let qs = rec.seal_verifier(hp.cross(), hp.opened(), t).unwrap();
            (hid, qs)
        }
        let (vh0, vq0) = verify_one(&plan.layout, &plan.word_co, 0, bases[0], &proofs_b.0, &mut tv_b);
        let (vh1, vq1) = verify_one(&plan.layout, mul_co, 1, bases[1], &proofs_b.1, &mut tv_b);
        let (vh2, vq2) = verify_one(&plan.layout, &plan.shout_cos[0], 2, bases[2], &proofs_b.2, &mut tv_b);
        let (vh3, vq3) = verify_one(&plan.layout, &plan.shout_cos[1], 3, bases[3], &proofs_b.3, &mut tv_b);
        let (vh4, vq4) = verify_one(&plan.layout, &plan.wiring, 4, bases[4], &proofs_b.4, &mut tv_b);
        let vclaims: Vec<_> = vh0.into_iter().chain(vh1).chain(vh2).chain(vh3).chain(vh4).collect();
        let mut vq: Vec<_> = vq0.into_iter().chain(vq1).chain(vq2).chain(vq3).chain(vq4).collect();
        let (vred, vbq) = verify_claim_batch_hidden(&reserved, &vclaims, base_batch, &batch_b, &mut tv_b).unwrap();
        if let Some(q) = vbq {
            vq.push(q);
        }
        let vwc = fold_bank_queries(&reserved, total_slots, &vq, &mut tv_b).unwrap();
        uplan.verify_bound(&bound_b, &comm_b, &[vred], vwc.as_ref(), &pcs_b, &mut tv_b).unwrap();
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
        slbc_with_table(blocks, ands, reads, [vec![1], u32s(&[12])].concat())
    }

    fn slbc_with_table(blocks: &[Vec<u8>], ands: &[Vec<u8>], reads: &[Vec<u8>], source: Vec<u8>) -> Vec<u8> {
        let version = if blocks.is_empty() { 1 } else { 2 };
        let mut b = b"SLBC".to_vec();
        b.extend(u32s(&[version, 18, 1, ands.len() as u32, 0, 1, reads.len() as u32]));
        if !blocks.is_empty() {
            b.extend(u32s(&[blocks.len() as u32]));
        }
        b.extend(u32s(&[16]));
        b.extend(ands.concat());
        b.extend(u32s(&[2, 1]));
        b.extend(source);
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
    fn slab_circuit_v2_run_uses_file_block_numbers() {
        let blocks = [
            block_bytes(4, 4, &block_refs(), &[], &[template_read()]),
            block_bytes(4, 4, &block_refs(), &[template_and()], &[]),
            block_bytes(0, 4, &block_refs(), &[template_and()], &[]),
        ];
        let (io, expected) = blocked_witness();
        // A public copy of the table lets SLRN define w17 from the first flat read,
        // which follows four block reads in the lowered circuit.
        let mut source = vec![0];
        for entry in &expected[12..16] {
            source.extend(entry.to_le_bytes());
        }
        let bytes = slbc_with_table(&blocks, &[flat_and()], &[flat_read()], source);
        let c = LoadedSlabCircuit::from_slbc_bytes(&bytes).unwrap();
        assert_eq!((c.block_count(), c.system.blocks.len()), (3, 1));
        let plan = |block| {
            let mut bytes = b"SLRN".to_vec();
            bytes.extend(u32s(&[1, 12]));
            for i in (0..8).step_by(2).chain(8..16) {
                bytes.extend(u32s(&[i, i]));
            }
            bytes.extend(u32s(&[6]));
            for i in 0..4 {
                bytes.extend(u32s(&[3, 2 * i + 1, block, i, 0]));
            }
            bytes.extend(u32s(&[0, 16, 0, 11, 17, 0]));
            bytes
        };
        let w = c.run(&plan(1), &expected).unwrap();
        assert_eq!(w, expected);
        for block in [0, 2, 3] {
            assert_eq!(c.run(&plan(block), &expected), Err(SlabCircuitError::Malformed("run block out of range")));
        }
        c.check_witness(&io, &w).unwrap();

        // Compare each block opcode with its flat counterpart on instance zero.
        let flat = LoadedSlabCircuit::from_slbc_bytes(&unrolled_bytes()).unwrap();
        let step = |op: &[u32]| [b"SLRN".to_vec(), u32s(&[1, 1, 0, 0, 1]), u32s(op)].concat();
        for (blk, row) in [(3, 0), (4, 2), (10, 9), (13, 12)] {
            let actual = c.run(&step(&[blk, 1, 1, 0, 0]), &expected).unwrap();
            assert_eq!(actual, flat.run(&step(&[row, 1, 0]), &expected).unwrap());
            let compact = step(&[15, 1, 0, 1, 0, 1, blk, 1, 0]);
            assert_eq!(actual, c.run(&compact, &expected).unwrap());
        }
        let masked = c.run(&step(&[8, 1, 16, 1, 0, 0, 0]), &expected).unwrap();
        assert_eq!(masked, flat.run(&step(&[7, 1, 16, 0, 0]), &expected).unwrap());

        // Compact uniform-block loop (kind 15) must match the 4 flat block defs bit-for-bit
        // and refuse zero count, out-of-range instances, stride overflow, and invalid step ops.
        let mut looped = b"SLRN".to_vec();
        looped.extend(u32s(&[1, 12]));
        for i in (0..8).step_by(2).chain(8..16) {
            looped.extend(u32s(&[i, i]));
        }
        looped.extend(u32s(&[3, 15, 1, 0, 4, 2, 1, 3, 1, 0, 0, 16, 0, 11, 17, 0]));
        let w_loop = c.run(&looped, &expected).unwrap();
        assert_eq!(w_loop, expected);
        c.check_witness(&io, &w_loop).unwrap();
        for bad in [
            vec![15, 1, 0, 0, 2, 1, 3, 1, 0],        // count == 0
            vec![15, 1, 0, 4, 2, 0],                 // n_steps == 0
            vec![15, 1, 0, 4, 2, u32::MAX],          // attacker-sized n_steps with no payload (must not OOM!)
            vec![15, 1, 0, 4, 2, 1, 3, 1],           // truncated step
            vec![15, 1, 1, 4, 2, 1, 3, 1, 0],        // first_inst + count > blk.count
            vec![15, 1, 0, 4, u32::MAX, 1, 3, 1, 0], // stride overflow
            vec![15, 1, 0, 4, 10, 1, 3, 1, 0],       // base_dst + 3*10 >= num_words
            vec![15, 1, 0, 4, 2, 1, 99, 1, 0],       // invalid step opcode
            vec![15, 1, 0, 4, 2, 1, 3, 1, 1],        // row >= template_rows
        ] {
            let mut b = b"SLRN".to_vec();
            b.extend(u32s(&[1, 1, 0, 0, 1]));
            b.extend(u32s(&bad));
            assert!(c.run(&b, &expected).is_err(), "expected malformed kind=15 rejection for {bad:?}");
        }
    }

    #[test]
    fn slab_circuit_v2_blocks_mean_their_unrolled_rows() {
        // The second index is 2^32 even when a host pointer is only 32 bits.
        let read = read_bytes(0, word(0), &[word(1)]);
        let block = block_bytes(2, u32::MAX, &[affine(8, 1), index()], &[], &[read]);
        let wide = LoadedSlabCircuit::from_slbc_bytes(&slbc(&[block], &[], &[])).unwrap();
        let flat = [0u32, 1].map(|r| read_bytes(0, word(8 + r), &[lin(u64::from(u32::MAX) + u64::from(r), &[])]));
        let expanded = LoadedSlabCircuit::from_slbc_bytes(&slbc(&[], &[], &flat)).unwrap();
        assert_eq!(wide.projections, expanded.projections);
        assert_eq!(wide.reads, expanded.reads);

        let blocked = LoadedSlabCircuit::from_slbc_bytes(&blocked_bytes()).unwrap();
        let unrolled = LoadedSlabCircuit::from_slbc_bytes(&unrolled_bytes()).unwrap();
        assert_eq!((blocked.block_count(), unrolled.block_count()), (1, 0));
        assert_eq!((blocked.and_rows, blocked.reads.len()), (5, 5));
        assert_eq!(blocked.system.blocks.len(), 1, "v2 block AND template stays compact without unrolling");
        assert_eq!(blocked.system.flat_num_rows(), 6, "1 flat AND row + 4 projection rows + the reads' enable word");
        assert_eq!(blocked.system.num_rows(), unrolled.system.num_rows());
        assert_eq!(blocked.projections, unrolled.projections);
        assert_eq!(blocked.reads, unrolled.reads);
        assert_eq!(blocked.shout_batches, unrolled.shout_batches);
        assert_eq!(blocked.mul_slots, unrolled.mul_slots);
        assert_eq!((&blocked.tables, &blocked.pub_io_words), (&unrolled.tables, &unrolled.pub_io_words));
        assert_ne!(blocked.digest50(), unrolled.digest50());

        let (pub_io, w) = blocked_witness();
        let ext_b = blocked.extend(&w);
        let ext_u = unrolled.extend(&w);
        assert_eq!(ext_b, ext_u);
        for row in 0..blocked.system.num_rows() {
            assert_eq!(blocked.system.eval_row(row, &ext_b), unrolled.system.eval_row(row, &ext_u), "row {row}");
        }
        let tampered = |idx: usize, v: u64| {
            let mut w = w.clone();
            w[idx] = v;
            w
        };
        let w16 = w[16] ^ 4;
        let cases = [
            (pub_io.clone(), w.clone(), Ok(())),
            (pub_io.clone(), tampered(5, w[5] ^ 1), Err(SlabCircuitError::Unsatisfied { at: Some(Location::AndRow(2)) })),
            (pub_io.clone(), tampered(7, w[7] ^ 2), Err(SlabCircuitError::Unsatisfied { at: Some(Location::AndRow(3)) })),
            (vec![w16], tampered(16, w16), Err(SlabCircuitError::Unsatisfied { at: Some(Location::AndRow(4)) })),
            (pub_io.clone(), tampered(14, w[14] ^ 1), Err(SlabCircuitError::Unsatisfied { at: Some(Location::ShoutRead(2)) })),
            (pub_io.clone(), tampered(11, 2), Err(SlabCircuitError::Unsatisfied { at: Some(Location::ShoutRead(3)) })),
            (pub_io.clone(), tampered(11, 4), Err(SlabCircuitError::Unsatisfied { at: Some(Location::ShoutRead(3)) })),
            (pub_io.clone(), tampered(17, w[17] ^ 1), Err(SlabCircuitError::Unsatisfied { at: Some(Location::ShoutRead(4)) })),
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
        let profile = BinZkProfile::Everyday80;
        {
            let mut rng = XofRng::from_seed([0xB2; 32]);
            let proof = prove_slab_circuit(&c, &pub_io, &w, b"ctx", profile, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
            assert_eq!(verify_slab_circuit(&c, &pub_io, b"ctx", profile, dsig_binfield::Destination::Offchain, &proof), Ok(()));
            assert!(verify_slab_circuit(&c, &[pub_io[0] ^ 1], b"ctx", profile, dsig_binfield::Destination::Offchain, &proof).is_err());
            assert!(verify_slab_circuit(&c, &pub_io, b"other", profile, dsig_binfield::Destination::Offchain, &proof).is_err());

            // Same constraints, different pinned bytes: the digest keeps the two statements apart.
            let flat_proof = prove_slab_circuit(&unrolled, &pub_io, &w, b"ctx", profile, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
            assert_eq!(verify_slab_circuit(&unrolled, &pub_io, b"ctx", profile, dsig_binfield::Destination::Offchain, &flat_proof), Ok(()));
            assert!(verify_slab_circuit(&c, &pub_io, b"ctx", profile, dsig_binfield::Destination::Offchain, &flat_proof).is_err());

            let mut broken = w.clone();
            broken[14] ^= 1;
            assert_eq!(
                prove_slab_circuit(&c, &pub_io, &broken, b"ctx", profile, dsig_binfield::Destination::Offchain, &mut rng),
                Err(SlabCircuitError::Unsatisfied { at: Some(Location::ShoutRead(2)) })
            );
        }
    }

    /// Lean `encodeRun`.
    fn sum_run(bits: u32, words: &[u32]) -> Vec<u8> {
        [u32s(&[bits, words.len() as u32]), u32s(words)].concat()
    }

    fn weight_bytes(w: [u64; 5]) -> Vec<u8> {
        w.iter().flat_map(|x| x.to_le_bytes()).collect()
    }

    /// `SLBC` v4 bytes (Lean `encodeSlbc4`) of an 8-word circuit with no other rows and the
    /// given sum rows, each `(prods, lins)` already encoded.
    fn slbc4(rows: &[(Vec<Vec<u8>>, Vec<Vec<u8>>)]) -> Vec<u8> {
        let mut b = b"SLBC".to_vec();
        b.extend(u32s(&[4, 8, 0, 0, 0, 0, 0, 0, rows.len() as u32]));
        for (prods, lins) in rows {
            b.extend(u32s(&[prods.len() as u32]));
            b.extend(prods.concat());
            b.extend(u32s(&[lins.len() as u32]));
            b.extend(lins.concat());
        }
        b
    }

    /// `x * y = p` for 128-bit `x` (words 0, 1), `y` (words 2, 3) and 256-bit `p` (words 4..8):
    /// the sum row Lean `SumRow.product [0, 1] [2, 3] [4, 5, 6, 7]`.
    fn product_row() -> (Vec<Vec<u8>>, Vec<Vec<u8>>) {
        let one = weight_bytes(crate::intmul::WEIGHT_ONE);
        (
            vec![[one.clone(), sum_run(128, &[0, 1]), sum_run(128, &[2, 3])].concat()],
            vec![[one, sum_run(256, &[4, 5, 6, 7])].concat()],
        )
    }

    fn product_witness(x: u128, y: u128) -> Vec<u64> {
        let (lo, hi) = (x as u64, (x >> 64) as u64);
        let (c, d) = (y as u64, (y >> 64) as u64);
        let mut p = [0u64; 4];
        for (i, &a) in [lo, hi].iter().enumerate() {
            let mut carry = 0u128;
            for (j, &b) in [c, d].iter().enumerate() {
                let t = u128::from(a) * u128::from(b) + u128::from(p[i + j]) + carry;
                p[i + j] = t as u64;
                carry = t >> 64;
            }
            p[i + 2] = carry as u64;
        }
        vec![lo, hi, c, d, p[0], p[1], p[2], p[3]]
    }

    #[test]
    fn slab_circuit_v4_sum_rows_load_group_by_shape_and_check() {
        let one = weight_bytes(crate::intmul::WEIGHT_ONE);
        // A second shape: `x_lo * y_lo = p` read as 64-bit runs, a row of another shape.
        let narrow = (
            vec![[one.clone(), sum_run(64, &[0]), sum_run(64, &[2])].concat()],
            vec![[one.clone(), sum_run(128, &[4, 5])].concat()],
        );
        let bytes = slbc4(&[product_row(), narrow, product_row()]);
        let c = LoadedSlabCircuit::from_slbc_bytes(&bytes).unwrap();
        let wide = SumShape {
            prods: vec![ProdShape { weight: crate::intmul::WEIGHT_ONE, a_bits: 128, b_bits: 128 }],
            lins: vec![LinShape { weight: crate::intmul::WEIGHT_ONE, bits: 256 }],
        };
        assert_eq!(c.sum_rows.len(), 2, "rows grouped by shape");
        assert_eq!(c.sum_rows[0].0, wide);
        assert_eq!(c.sum_rows[0].1, vec![0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7]);
        assert_eq!(c.sum_order, vec![0, 1, 0]);
        let mul_shapes: Vec<SumShape> = c.mul_rows().into_iter().map(|(s, _)| s).collect();
        assert_eq!(mul_shapes, vec![wide, c.sum_rows[1].0.clone()]);
        assert_eq!(c.mul_groups(), vec![vec![c.sum_rows[0].clone()], vec![c.sum_rows[1].clone()]]);

        // The narrow row holds only when `x_lo * y_lo` is the whole 256-bit product.
        let w = product_witness(u128::from(u64::MAX), 3);
        assert_eq!(c.check_witness(&[], &w), Ok(()));
        let mut false_wide = product_witness(u128::MAX, u128::MAX);
        assert_eq!(c.check_witness(&[], &false_wide), Err(SlabCircuitError::Unsatisfied { at: Some(Location::MulRow(1)) }));
        false_wide = w.clone();
        false_wide[7] ^= 1;
        assert_eq!(c.check_witness(&[], &false_wide), Err(SlabCircuitError::Unsatisfied { at: Some(Location::MulRow(0)) }));
    }

    #[test]
    fn slab_circuit_v4_loader_refuses_malformed_sum_rows() {
        let one = weight_bytes(crate::intmul::WEIGHT_ONE);
        let load = |rows: &[(Vec<Vec<u8>>, Vec<Vec<u8>>)]| LoadedSlabCircuit::from_slbc_bytes(&slbc4(rows));
        let malformed = |m: &'static str| Err(SlabCircuitError::Malformed(m));
        let lins = vec![[one.clone(), sum_run(256, &[4, 5, 6, 7])].concat()];
        let prod = |a: Vec<u8>, b: Vec<u8>| vec![[one.clone(), a, b].concat()];

        assert!(load(&[product_row()]).is_ok());
        assert_eq!(load(&[]), malformed("v4 circuit without sum rows"));
        assert_eq!(load(&[(Vec::new(), lins.clone())]), malformed("sum row without a product or a linear term"));
        assert_eq!(load(&[(product_row().0, Vec::new())]), malformed("sum row without a product or a linear term"));
        let wrong_count = "sum row run with a wrong word count";
        assert_eq!(load(&[(prod(sum_run(0, &[]), sum_run(128, &[2, 3])), lins.clone())]), malformed(wrong_count));
        assert_eq!(load(&[(prod(sum_run(128, &[0]), sum_run(128, &[2, 3])), lins.clone())]), malformed(wrong_count));
        assert_eq!(load(&[(prod(sum_run(64, &[0, 1]), sum_run(128, &[2, 3])), lins.clone())]), malformed(wrong_count));
        assert_eq!(load(&[(prod(sum_run(128, &[0, 8]), sum_run(128, &[2, 3])), lins.clone())]), malformed(WORD_OUT_OF_RANGE));

        let bytes = slbc4(&[product_row()]);
        for cut in 4..bytes.len() {
            assert!(LoadedSlabCircuit::from_slbc_bytes(&bytes[..cut]).is_err(), "cut at {cut}");
        }
        let mut trailing = bytes.clone();
        trailing.push(0);
        assert_eq!(LoadedSlabCircuit::from_slbc_bytes(&trailing), malformed("trailing bytes"));
        // A word count far beyond the input is refused before anything is allocated for it.
        let mut huge = slbc4(&[]);
        huge.splice(36.., u32s(&[1, 1]));
        huge.extend(weight_bytes(crate::intmul::WEIGHT_ONE));
        huge.extend(u32s(&[u32::MAX - 63, (u32::MAX - 63).div_ceil(64)]));
        assert_eq!(LoadedSlabCircuit::from_slbc_bytes(&huge), malformed("truncated"));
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
        for version in [0, 3, 5] {
            let mut other = bytes.clone();
            other[4] = version;
            assert_eq!(load(&other), malformed("magic or version"), "version {version}");
        }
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

    /// The transparent proof's batched ending through the compiled sequence (`FlatC.verify` ending
    /// with the claim batch, `fl_batch`), on the one-block SHA-256 arx circuit (word rows, one arx
    /// program, the generated wiring) at Everyday80 on the off-chain rows. The proof verifies, and
    /// the direct ending does not take it. The compiled sequence refuses a changed claim batch round
    /// or final value, and a flat statement whose claim reads another segment's point (`sel`),
    /// draws one earlier (`b`), or another scratch value (`j`).
    #[test]
    fn transparent_batched_ending_runs_the_compiled_claim_batch() {
        const SLCL: &[u8] = include_bytes!("../descriptors/sha256_one_block.slcl");
        const IV: [u64; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
        let c = LoadedSlabCircuit::from_slcl_bytes(SLCL).unwrap();
        let mut w = vec![0u64; c.num_words()];
        w[..8].copy_from_slice(&IV);
        (w[8], w[23]) = (0x61626380, 0x18);
        c.fill_arx(&mut w);
        let io: Vec<u64> = c.pub_io_words().iter().map(|&i| w[i]).collect();
        let (target, dest, ctx) = (BinTarget::Everyday80, Destination::Offchain, b"ctx".as_slice());
        let proof = prove_transparent_opened(&c, &io, &w, ctx, target, dest, &mut XofRng::from_seed([0x3B; 32]), false).unwrap();
        assert!(proof.opening.batch.is_some());
        assert_eq!(verify_transparent_opened(&c, &io, ctx, target, dest, &proof, false), Ok(()));
        assert!(verify_transparent_opened(&c, &io, ctx, target, dest, &proof, true).is_err());

        let mut round = proof.clone();
        round.opening.batch.as_mut().unwrap().rounds[0][1] ^= BinExt::ONE;
        assert_eq!(verify_transparent_opened(&c, &io, ctx, target, dest, &round, false), Err(SlabCircuitError::Refused));
        let mut value = proof.clone();
        value.opening.batch.as_mut().unwrap().value ^= BinExt::ONE;
        assert_eq!(verify_transparent_opened(&c, &io, ctx, target, dest, &value, false), Err(SlabCircuitError::Refused));

        let plan = c.build_plan(&io).unwrap();
        let statement = c.statement_bytes(&io, ctx);
        let params = transparent_params(&plan.layout, target, dest).unwrap();
        let run = |change: &dyn Fn(&mut crate::flat_lean::ClaimAt)| {
            let wiring = plan.wiring.flat_run(true, &plan.layout, &proof.wiring_proof).unwrap();
            let mut f = transparent_flat(&plan, &statement, &params, &proof, wiring, false).unwrap();
            let at = f.runs.iter_mut().flat_map(|r| &mut r.claims).find(|a| a.m > 0).expect("a claim on a proper segment");
            change(at);
            crate::flat_lean::verify(&f.binding, f.runs, f.batch, Receivers::Rust).map(|(_, v)| v.reduced.is_some())
        };
        assert_eq!(run(&|_| {}), Some(true));
        assert_eq!(run(&|a| a.sel ^= 1), None);
        assert_eq!(run(&|a| a.b += 1), None);
        assert_eq!(run(&|a| a.j += 1), None);
    }

    /// The one-block SHA-256 arx circuit and its witness on a message block.
    fn sha256_block(block: [u64; 16]) -> (LoadedSlabCircuit, Vec<u64>, Vec<u64>) {
        const SLCL: &[u8] = include_bytes!("../descriptors/sha256_one_block.slcl");
        const IV: [u64; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
        let c = LoadedSlabCircuit::from_slcl_bytes(SLCL).unwrap();
        let mut w = vec![0u64; c.num_words()];
        w[..8].copy_from_slice(&IV);
        w[8..24].copy_from_slice(&block);
        c.fill_arx(&mut w);
        let io = c.pub_io_words().iter().map(|&i| w[i]).collect();
        (c, w, io)
    }

    /// The Rust sequence and receivers against the compiled Lean ones on transparent proofs (an arx
    /// circuit; one of sum rows, with a multiplier): the same claims, runs and transcript, or the
    /// same refusal, on the proof and with one element changed in each of its messages, one public
    /// word changed, and another context. What the circuit's kept key gives
    /// ([`verify_slab_circuit_transparent`]) agrees, on the key's first proof and on one
    /// of other public words.
    #[test]
    fn rust_receivers_are_the_compiled_lean_on_transparent_proofs() {
        let (target, dest, ctx) = (BinTarget::Everyday80, Destination::Offchain, b"ctx".as_slice());
        let mut first = [0u64; 16];
        (first[0], first[15]) = (0x61626380, 0x18);
        let second = core::array::from_fn(|i| 0x0123_4567 * (i as u64 + 1) & 0xffff_ffff);
        let sums = LoadedSlabCircuit::from_slbc_bytes(&slbc4(&[product_row(), product_row()])).unwrap();
        let (arx, w1, io1) = sha256_block(first);
        let (_, w2, io2) = sha256_block(second);
        assert_ne!(io1, io2);
        let cases = [(&arx, w1, io1.clone()), (&arx, w2, io2), (&sums, product_witness(u128::MAX - 5, 1 << 77 | 9), Vec::new())];
        let mut refused = 0;
        for (k, (c, w, io)) in cases.iter().enumerate() {
            let proof = prove_slab_circuit_transparent(c, io, w, ctx, target, dest, &mut XofRng::from_seed([0x51 + k as u8; 32])).unwrap();
            let mut both = |what: &str, io: &[u64], ctx: &[u8], proof: &SlabCircuitTransparentProof| {
                let rust = transparent_trace(c, io, ctx, target, dest, proof, Receivers::Rust);
                assert_eq!(rust, transparent_trace(c, io, ctx, target, dest, proof, Receivers::Lean), "case {k}: {what}");
                let whole = verify_slab_circuit_transparent(c, io, ctx, target, dest, proof);
                match rust {
                    // Its claims are the opening's to decide.
                    Ok(_) => assert!(matches!(whole, Ok(()) | Err(SlabCircuitError::Opening(_))), "case {k}: {what}: {whole:?}"),
                    Err(e) => {
                        refused += 1;
                        assert_eq!(whole, Err(e), "case {k}: {what}");
                    }
                }
                whole.is_ok()
            };
            assert!(both("the proof", io, ctx, &proof));
            assert!(!both("another context", io, b"cty", &proof));
            for i in 0..io.len() {
                let mut moved = io.clone();
                moved[i] ^= 1 << (i % 32);
                assert!(!both("a public word", &moved, ctx, &proof));
            }
            let mut change = |what: &str, f: &dyn Fn(&mut SlabCircuitTransparentProof)| {
                let mut p = proof.clone();
                f(&mut p);
                assert!(!both(what, io, ctx, &p), "case {k}: {what} accepted");
            };
            let one = BinExt::ONE;
            for r in 0..proof.word_proof.outer.len() {
                change("an outer round", &|p| p.word_proof.outer[r][r % 3] ^= one);
            }
            for r in 0..proof.word_proof.inner.len() {
                change("an inner round", &|p| p.word_proof.inner[r][r % 2] ^= one);
            }
            (0..3).for_each(|i| change("a final", &|p| p.word_proof.finals[i] ^= one));
            change("the word segment's value", &|p| p.word_proof.seg_val ^= one);
            for b in 0..proof.wiring_proof.parts.len() {
                change("a block's share", &|p| p.wiring_proof.parts[b].sum ^= one);
                change("a block's value", &|p| p.wiring_proof.parts[b].value ^= one);
                for r in 0..proof.wiring_proof.parts[b].rounds.len() {
                    change("a block's round", &|p| p.wiring_proof.parts[b].rounds[r][r % 2] ^= one);
                }
            }
            if proof.wiring_proof.parts.len() > 1 {
                // Two shares moved together keep the target's sum: the blocks' last claims refuse.
                change("two shares", &|p| (0..2).for_each(|b| p.wiring_proof.parts[b].sum ^= one));
                change("a block left out", &|p| {
                    p.wiring_proof.parts.pop();
                });
            }
        }
        assert!(refused > 100, "{refused}");
    }

    /// The same on hiding proofs, whose receivers run on a recorder: the sequence decides nothing of
    /// a carried value, so equal queries show in the bank fold's claim, on which the opening passes
    /// or fails.
    #[test]
    fn rust_receivers_are_the_compiled_lean_on_hiding_proofs() {
        let (profile, dest, ctx) = (BinZkProfile::Everyday80, Destination::Offchain, b"ctx".as_slice());
        let mut block = [0u64; 16];
        (block[0], block[15]) = (0x61626380, 0x18);
        let (arx, w, io) = sha256_block(block);
        let sums = LoadedSlabCircuit::from_slbc_bytes(&slbc4(&[product_row()])).unwrap();
        for (k, (c, w, io)) in [(&arx, w, io), (&sums, product_witness(7, u128::MAX), Vec::new())].iter().enumerate() {
            let proof = prove_slab_circuit(c, io, w, ctx, profile, dest, &mut XofRng::from_seed([0x61 + k as u8; 32])).unwrap();
            let both = |what: &str, io: &[u64], proof: &SlabCircuitProof| {
                let plan = c.build_plan(io).unwrap();
                let statement = c.statement_bytes(io, ctx);
                let by = |receivers| {
                    let runs = hiding_runs(&plan, proof)?;
                    verify_hiding_flat(&plan.layout, &plan.shapes(), &proof.opening, TRANSCRIPT_TAG, &statement, profile, dest, runs, receivers, None)
                };
                let rust = by(Receivers::Rust);
                assert_eq!(rust, by(Receivers::Lean), "case {k}: {what}");
                assert_eq!(rust, verify_slab_circuit(c, io, ctx, profile, dest, proof), "case {k}: {what}");
                rust.is_ok()
            };
            assert!(both("the proof", io, &proof));
            if !io.is_empty() {
                let mut moved = io.clone();
                moved[0] ^= 1;
                assert!(!both("a public word", &moved, &proof));
            }
            let change = |what: &str, f: &dyn Fn(&mut SlabCircuitProof)| {
                let mut p = proof.clone();
                f(&mut p);
                assert!(!both(what, io, &p), "case {k}: {what} accepted");
            };
            let one = BinExt::ONE;
            change("a word round", &|p| p.and_proof.tamper_for_test(|x, _, _, _| x.outer[2][1] ^= one));
            change("a word value", &|p| p.and_proof.tamper_for_test(|x, _, _, _| x.seg_val ^= one));
            change("a word product", &|p| p.and_proof.tamper_for_test(|_, w, _, _| w[0] ^= one));
            // The circuit of sum rows has no public word, and so no wiring.
            if !io.is_empty() {
                change("a wiring share", &|p| p.wiring_proof.tamper_for_test(|x, _, _, _| x.parts[0].sum ^= one));
                change("a wiring round", &|p| p.wiring_proof.tamper_for_test(|x, _, _, _| x.parts[0].rounds[1][0] ^= one));
            }
        }
    }

    /// The transparent proof's wire form (`SLT1`), on the one-block SHA-256 arx circuit with the
    /// claims opened directly and through the claim batch: it is `byte_len` bytes, decodes to the
    /// proof, which verifies, and back to the same bytes; one byte more or less, or a member's
    /// length word changed, does not decode.
    #[test]
    fn transparent_proof_wire_form_roundtrips() {
        const SLCL: &[u8] = include_bytes!("../descriptors/sha256_one_block.slcl");
        const IV: [u64; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
        let c = LoadedSlabCircuit::from_slcl_bytes(SLCL).unwrap();
        let mut w = vec![0u64; c.num_words()];
        w[..8].copy_from_slice(&IV);
        (w[8], w[23]) = (0x61626380, 0x18);
        c.fill_arx(&mut w);
        let io: Vec<u64> = c.pub_io_words().iter().map(|&i| w[i]).collect();
        let (target, dest, ctx) = (BinTarget::Everyday80, Destination::Offchain, b"ctx".as_slice());
        for direct in [true, false] {
            let proof = prove_transparent_opened(&c, &io, &w, ctx, target, dest, &mut XofRng::from_seed([0x3C; 32]), direct).unwrap();
            let wire = proof.to_bytes();
            assert_eq!(wire.len(), proof.byte_len());
            let back = SlabCircuitTransparentProof::from_bytes(&wire).unwrap();
            assert_eq!((&back, back.to_bytes()), (&proof, wire.clone()));
            assert_eq!(verify_transparent_opened(&c, &io, ctx, target, dest, &back, direct), Ok(()));
            assert!(SlabCircuitTransparentProof::from_bytes(&[&wire[..], &[0]].concat()).is_none());
            assert!(SlabCircuitTransparentProof::from_bytes(&wire[..wire.len() - 1]).is_none());
            // The word proof's length word, right after the tag.
            for d in [1u64, u64::MAX] {
                let mut moved = wire.clone();
                let len = u64::from_le_bytes(moved[8..16].try_into().unwrap()).wrapping_add(d);
                moved[8..16].copy_from_slice(&len.to_le_bytes());
                assert!(SlabCircuitTransparentProof::from_bytes(&moved).is_none());
            }
        }
    }

    /// The Solana bank step's transparent proof (`SOLANA_STEP_DIR/{SOLANA_STEP_STEM}.{slcl,vec,slrn}`,
    /// default the tree-opened step; the witness from its run order) proved at `Everyday80` on the
    /// rows of each destination in `SOLANA_COUNT_DESTS` (default `offchain,chain`) and verified once:
    /// what a verifier recorded as cycle rows would hold. Prints the opening's parameters, the
    /// proof's bytes by part, the opening's fibers and siblings by stage, prove and verify ms, and
    /// the verifier's operations (`ext` products, `p12` Keccak-p[1600,12] permutations, `zero`
    /// checks of the compiled receivers) in all; with `DSIG_SLAB_TRACE=1` and `DSIG_PCS_TRACE=1`
    /// the same counts by stage. Counts need `--features opcount`; without it they are zero.
    /// The bank step of `SOLANA_STEP_DIR` (stem `SOLANA_STEP_STEM`, default
    /// `solana_bank_step_open`): its stem, circuit, witness (run from the vector's placed words) and
    /// public words, the circuit's output checked against the recorded bank hash.
    fn bank_step() -> (String, LoadedSlabCircuit, Vec<u64>, Vec<u64>) {
        let stem = std::env::var("SOLANA_STEP_STEM").unwrap_or_else(|_| "solana_bank_step_open".into());
        let dirs = std::env::var("SOLANA_STEP_DIR").expect("SOLANA_STEP_DIR");
        let read = |name: &str| {
            dirs.split(':').map(|d| std::path::Path::new(d).join(name)).find(|p| p.is_file()).map(|p| std::fs::read(p).unwrap())
        };
        let circuit = LoadedSlabCircuit::from_slcl_bytes(&read(&format!("{stem}.slcl")).expect("slcl")).unwrap();
        let vec = read(&format!("{stem}.vec")).expect("vec");
        // The vector's placed words (`solana-consensus-emit`): runs of `count, first, values` until a
        // zero count, then the frozen bank hash.
        let word = |at: usize| u64::from_le_bytes(vec[at..at + 8].try_into().unwrap());
        let (mut values, mut at) = (Vec::new(), 0);
        loop {
            let count = word(at) as usize;
            at += 8;
            if count == 0 {
                break;
            }
            values.extend((0..count).map(|k| word(at + 8 + 8 * k)));
            at += 8 + 8 * count;
        }
        let frozen = &vec[at..];
        let witness = circuit.run(&read(&format!("{stem}.slrn")).expect("the step's run order"), &values).unwrap();
        let io: Vec<u64> = circuit.pub_io_words().iter().map(|&i| witness[i]).collect();
        let digest: Vec<u8> = io[io.len() - 8..].iter().flat_map(|&x| (x as u32).to_be_bytes()).collect();
        assert_eq!(digest, frozen, "the circuit's output is the recorded bank hash");
        (stem, circuit, witness, io)
    }

    /// The bank step's hiding proof (Everyday80, off-chain rows), verified by the compiled sequence
    /// (`FlatC.verify`, ending `2`); `SOLANA_COUNT_RUNS=n` then times `n` verifies by it and `n` by
    /// the Rust sequence it replaced (`verify_hiding_rust`), alternating, the least wall time of
    /// each (each with its plan).
    #[test]
    #[ignore = "needs SOLANA_STEP_DIR holding the emitted bank step circuit"]
    fn bank_step_hiding_counts() {
        use std::time::Instant;
        let (stem, circuit, witness, io) = bank_step();
        let (profile, dest, context) = (BinZkProfile::Everyday80, Destination::Offchain, b"dsig-slab/bank-step-counts".as_slice());
        let t0 = Instant::now();
        let proof = prove_slab_circuit(&circuit, &io, &witness, context, profile, dest, &mut XofRng::from_seed([0xB6; 32])).unwrap();
        println!("{stem} hiding: prove {:.1} ms, {} B", t0.elapsed().as_secs_f64() * 1e3, proof.to_wire_bytes().len());
        let plan = circuit.build_plan(&io).unwrap();
        assert!(plan.shout_cos.is_empty() && plan.call_cos.is_empty(), "the compiled path");
        let t0 = Instant::now();
        verify_slab_circuit(&circuit, &io, context, profile, dest, &proof).unwrap();
        println!("{stem} hiding: verify {:.2} ms", t0.elapsed().as_secs_f64() * 1e3);
        let runs: usize = std::env::var("SOLANA_COUNT_RUNS").map_or(0, |v| v.parse().expect("SOLANA_COUNT_RUNS"));
        let (mut flat, mut rust) = (f64::INFINITY, f64::INFINITY);
        for _ in 0..runs {
            let t0 = Instant::now();
            verify_slab_circuit(&circuit, &io, context, profile, dest, &proof).unwrap();
            flat = flat.min(t0.elapsed().as_secs_f64() * 1e3);
            let t0 = Instant::now();
            let plan = circuit.build_plan(&io).unwrap();
            let statement = circuit.statement_bytes(&io, context);
            verify_hiding_rust(&plan, &statement, profile, dest, &proof, None, FiberWire::Full).unwrap();
            rust = rust.min(t0.elapsed().as_secs_f64() * 1e3);
        }
        if runs > 0 {
            println!("{stem} hiding: verify least of {runs}: compiled sequence {flat:.2} ms, Rust sequence {rust:.2} ms (each with its plan)");
        }
    }

    /// `SOLANA_COUNT_BATCH=1` opens the claims through the claim batch instead of directly.
    #[test]
    #[ignore = "needs SOLANA_STEP_DIR holding the emitted bank step circuit"]
    fn bank_step_transparent_counts() {
        use dsig_binfield::pcs::BinPcsParams;
        use dsig_field::opcount::{OPS, Op, snapshot};
        use std::time::Instant;
        let (stem, circuit, witness, io) = bank_step();
        let plan = circuit.build_plan(&io).unwrap();
        println!(
            "{stem}: {} words, {} rows, arx instances {:?}, table 2^{} logical, 2^{} committed; counting {}; threads {}",
            circuit.num_words(),
            circuit.word_system().num_rows(),
            circuit.arx_instances(),
            plan.layout.bit_vars(),
            plan.layout.committed_vars(),
            dsig_field::opcount::ENABLED,
            dsig_field::par::threads(),
        );
        let committed = plan.layout.committed_vars();
        drop(plan);
        let delta = |b: [u64; OPS.len()]| -> String {
            let a = snapshot();
            OPS.iter().zip(a.iter().zip(b)).map(|(op, (x, y))| format!("{op:?} {}", x - y)).collect::<Vec<_>>().join(", ")
        };
        let target = BinTarget::Everyday80;
        let context: &[u8] = b"dsig-slab/bank-step-counts";
        let direct = std::env::var("SOLANA_COUNT_BATCH").map_or(true, |v| v != "1");
        println!("claims opened {}", if direct { "directly" } else { "through the claim batch" });
        let dests = std::env::var("SOLANA_COUNT_DESTS").unwrap_or_else(|_| "offchain,chain".into());
        for name in dests.split(',') {
            let dest = match name {
                "offchain" => Destination::Offchain,
                "chain" => Destination::Chain,
                other => panic!("SOLANA_COUNT_DESTS: {other}"),
            };
            let p = BinPcsParams::for_destination(committed, target, dest).unwrap();
            println!(
                "[{name}] opening: rate 2^-{}, queries {}, fold schedule {:?}, final vars {}, grinding {} bits, word vars {}",
                p.log_inv_rate, p.queries, p.fold_schedule, p.final_vars, p.pow_bits, p.word_vars
            );
            let before = snapshot();
            let t0 = Instant::now();
            let proof =
                prove_transparent_opened(&circuit, &io, &witness, context, target, dest, &mut XofRng::from_seed([0xB5; 32]), direct).unwrap();
            let prove_ms = t0.elapsed().as_secs_f64() * 1e3;
            println!("[{name}] prove {prove_ms:.1} ms; prover {}", delta(before));
            let pcs = &proof.opening.pcs;
            println!(
                "[{name}] bytes {}: word rows {}, arx {}, wiring {}, opening {} (claim batch {} B; lane evals {} claims, sum-check {} rounds, fold terms {}, inner roots {}, final coeffs {}, canopies {})",
                proof.byte_len(),
                proof.word_proof.byte_len(),
                proof.arx_proofs.iter().map(|x| x.to_bytes().len()).sum::<usize>(),
                proof.wiring_proof.byte_len(),
                proof.opening.byte_len(),
                proof.opening.batch.as_ref().map_or(0, crate::claim_batch::ClaimBatchProof::byte_len),
                pcs.lane_evals.len(),
                pcs.sumcheck.len(),
                pcs.fold_terms.len(),
                pcs.inner_roots.len(),
                pcs.final_coeffs.len(),
                pcs.canopies.iter().map(Vec::len).sum::<usize>(),
            );
            for (i, o) in pcs.openings.iter().enumerate() {
                println!(
                    "[{name}] stage {i}: {} base fiber symbols, {} ext fiber symbols, {} sibling digests",
                    o.base_fibers.len(),
                    o.ext_fibers.len(),
                    o.siblings.len()
                );
            }
            let before = snapshot();
            let t0 = Instant::now();
            verify_transparent_opened(&circuit, &io, context, target, dest, &proof, direct).unwrap();
            let verify_ms = t0.elapsed().as_secs_f64() * 1e3;
            let after = snapshot();
            println!(
                "[{name}] verify {verify_ms:.1} ms; verifier {}; p12 {} zero {}",
                delta(before),
                after[Op::Permutation12 as usize] - before[Op::Permutation12 as usize],
                after[Op::ZeroCheck as usize] - before[Op::ZeroCheck as usize],
            );
            // `SOLANA_COUNT_RUNS=n`: `n` verifies by the compiled sequence (`FlatC.verify`) and `n`
            // by the Rust sequence it replaced (`verify_transparent_rust`), alternating, with the
            // least wall time of each.
            let runs: usize = std::env::var("SOLANA_COUNT_RUNS").map_or(0, |v| v.parse().expect("SOLANA_COUNT_RUNS"));
            let (mut flat, mut rust) = (f64::INFINITY, f64::INFINITY);
            for _ in 0..runs {
                let t0 = Instant::now();
                verify_transparent_opened(&circuit, &io, context, target, dest, &proof, direct).unwrap();
                flat = flat.min(t0.elapsed().as_secs_f64() * 1e3);
                let t0 = Instant::now();
                let plan = circuit.build_plan(&io).unwrap();
                let statement = circuit.statement_bytes(&io, context);
                verify_transparent_rust(&plan, &statement, p.clone(), &proof, direct).unwrap();
                rust = rust.min(t0.elapsed().as_secs_f64() * 1e3);
            }
            if runs > 0 {
                println!("[{name}] verify least of {runs}: compiled sequence {flat:.2} ms, Rust sequence {rust:.2} ms (each with its plan)");
            }
        }
    }
}
