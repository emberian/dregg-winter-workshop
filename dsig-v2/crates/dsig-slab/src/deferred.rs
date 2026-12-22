//! Deferred arx tables: the add-rotate-xor call instances of a block of slab circuits proved
//! once, in a proof of their own, instead of inside each circuit's proof.
//!
//! The Lean statement is `Dsig.Compiler.SlabCallDefer`
//! (`dsig-v2/lean/Dsig/Compiler/SlabCallDefer.lean`). A *step* is a [`LoadedSlabCircuit`] with its
//! public words and witness. Every arx call block of every step is **deferred**: its instances
//! are entries of a **table**, a slab of [`ArxCo`] runs proved once for the whole block of steps,
//! and the step's own proof (its **main proof**) commits only the instances' port words and links
//! them to the table's entries. Each step's main proof discharges its base circuit; this module's
//! link discharges `Linked` for every arx call block; the table's [`ArxCo`] runs discharge
//! `TableSat` through `arx_tableSat`; `arx_relProj` is why the link compares only the low `w` bits
//! of each word. So every call block is `BlockOk`, and `sat_of_calls` gives every step's
//! `Circuit.Sat` (any number of programs, blocks in any order), so every theorem about a step's
//! circuit holds of the deferred proof.
//!
//! # The table
//!
//! One [`ArxCo`] of `N_p` instances in one table slab per distinct `ARXP` program `p` among the
//! steps' arx blocks, on its segments named under `arx_{p}` ([`ArxCo::segments`]: per binary digit
//! of `N_p`, a part with sub-slot A, and sub-slot B when the program's slot is split). Arx block
//! `k` of a step, of `n_k` instances, takes the instance count its inline [`ArxCo`] would have,
//! [`ArxCo::capacity`]`(p, n_k)` (at most an eighth more than `n_k`), as **ranges**: one per binary
//! digit `2^g` of it, largest first (6,041 BLAKE3 runs are `4,096 + 2,048`). Range `j` of the block
//! holds the block's instances `start_j .. start_j + 2^g_j`, `start_j` the sum of the earlier
//! ranges, so the block's instance `i` is entry `offset_j + i - start_j`. Ranges are placed largest
//! first (step, block and range order among equals) from offset 0 with no gaps, so every offset is
//! a multiple of its range's size, and `N_p` is exactly their sum. Each range then lies inside one
//! part of the table's [`ArxCo`] (the parts of sizes at least `2^g` cover `0 .. N_p` rounded down to
//! a multiple of `2^g` and their boundaries are multiples of `2^g`), at an offset within the part
//! that is a multiple of `2^g`. An entry past a block's `n_k` instances is a run on zero inputs.
//! The placement is a function of the circuits alone ([`table_instances`]), so the receiver
//! recomputes it.
//!
//! The table is committed first; its statement binds the context, each step's circuit digest and
//! each program's bytes and instance count. Its root is in every main proof's statement, bound
//! before that proof's first challenge.
//!
//! # The main proofs
//!
//! A step's main proof is its circuit's plan ([`LoadedSlabCircuit::build_plan`]) with every arx
//! segment replaced by one **port segment** per range: `arxport_{k}` for block `k`'s first range,
//! `arxport_{k}_p{j}` for its range `j > 0`, of `2^(pv_k + g)` bits each. Lane `i` of range `j`
//! holds the ports of the block's instance `start_j + i`, the inputs then the outputs, `w` bits
//! each at bit `q w` of the lane (`2^pv_k` is `ports w` rounded up to a power of two). The
//! circuit's [`Wiring`] equates each port with the low `w` bits of its witness word, as the inline
//! plan equates it with the arx slot. No [`ArxCo`] runs in a main proof. The padding lanes past
//! `n_k` hold the ports of the table's padding entries (zero inputs and the program's outputs on
//! them); nothing in the circuit reads them. A main proof runs the circuit's other coprocessors as
//! the inline plan does (word system, multipliers, lookups, Keccak calls, wiring), all transparent.
//!
//! # The link
//!
//! In a main proof's transcript, after its commitment and its other coprocessors: per range (of
//! every deferred block, in block then range order) the receiver draws `tau` (`log2 w`
//! coordinates) and `r` (`g` coordinates), and for each port `q` the prover sends
//! `v_q = P~(tau, bits(q), r)`, the range's port segment at a point whose word coordinates are
//! Boolean. Every `v` is absorbed before anything else is drawn. Each `v_q` is two claims:
//!
//! * on the main proof's table, `(lift(port segment, tau || bits(q) || r), v_q)`;
//! * on the arx table, slot word `s_q` at bit point `tau` of the entries of the part holding the
//!   range, at instance point `r || bits((offset - first) >> g)` within the part
//!   ([`ArxCo::word_point_in`], which places the word in its sub-slot), `s_q` the slot word of
//!   port `q` (input `q` is slot word `q`, output `q'` is [`ArxCo::output_word`]`(q')`).
//!
//! The main proof's claims join its own claim batch and opening. The arx table's claims from
//! every step, in step order, are pushed into the table's transcript after its [`ArxCo`] runs and
//! batched into its one opening (Lean `Dsig.Spine.ClaimBatch.claim_batch_sound`).
//!
//! **Soundness of the link.** Fix a range of `2^g` entries and a port `q`. Both claims are
//! evaluations at one point of a multilinear in the `log2 w + g` variables `(b, i)`: the port's
//! bit `b` in lane `i` of the range's port segment, and bit `b` of slot word `s_q` of entry
//! `offset + i` of the table. Both tables are committed before the point is drawn (the table's root
//! is in the main statement; the main root is bound by its commitment). If any bit differs, their
//! difference is a nonzero multilinear, and both claims hold with probability at most
//! `(log2 w + g) / |E|` over `(tau, r)` (`|E| = 2^320`). When every claim of every range of block
//! `k` holds, the block's instance `i` equals in every port the entry its range places it at: Lean
//! `Linked lowWord T 0 b w` for the table `T` listing those entries in the block's instance order
//! (the first range's entries, then the next range's, up to `n_k`). Each entry of that `T` is a
//! slot of the table's [`ArxCo`], so `arx_tableSat` gives `TableSat`, and the block is `BlockOk`
//! (Lean `sat_of_calls`).
//!
//! # Wire format
//!
//! [`DeferredBlockProof::to_bytes`], in whole little-endian words ([`dsig_binfield::wire`]): the
//! tag `DFARX`, the version, then the table proof (the count of programs, each [`ArxProof`] as a
//! length and its bytes, the opening as a length and its bytes), then the count of steps and per
//! step its main proof: the word proof, the counts and proofs of the multipliers, lookups and
//! Keccak-f calls, the wiring proof (each as a length and its bytes), the count and values of the
//! link, and the opening. [`DeferredBlockProof::from_bytes`] reads it against the steps' circuits:
//! every count is the one the circuits imply, every part decodes whole, and no byte is left over.
//!
//! # Transparent here; the hiding form is a batch
//!
//! Everything here is transparent ([`SlabProver`] / [`SlabVerifier`]): the form for chain data
//! and other compression, where each step's main proof stands alone against one table. Each link
//! value `v_{k,q}` is one random combination of a port's words over a range's lanes, sent in the
//! clear.
//!
//! **Hiding, one prover:** [`crate::slab_circuit::prove_slab_circuit_batch`]. The steps are the
//! members of one hiding batch: every member's arx blocks are instance ranges of one
//! [`ArxCo`] per program shared by the batch, tied to the members' port words by the batch's
//! wiring inside the one commitment. No link value exists: the batch reveals what one hiding
//! slab proof reveals, under the slab's existing hiding argument, and soundness is each member's
//! `Circuit.Sat` as for a single circuit (`ofArxBlock_sat` / `ofPackedBlock_sat`, the wiring).
//! It needs every step's witness in one prover, and the steps are not separately provable.
//!
//! **Hiding, separately proved or cross-prover tables** (not built; what each needs):
//!
//! * *Mask lanes.* Each range gets at least `ceil(320 / w)` (16 used in the estimate) extra lanes
//!   of uniform port words, the same in the main port segment and in a table region outside the
//!   [`ArxCo`] relation, linked like real lanes at a point that covers them (their own small
//!   range, since a range is a power of two). The sent `v_q` then carry a uniform mask term. Both
//!   proofs run hiding (claims pushed with the public values). Soundness is `Linked` over the real
//!   lanes, unchanged. Hiding needs a new theorem: for every assignment of the real lanes, the
//!   sent values are uniform over the masks whenever the mask lanes' weights at the drawn point
//!   form a full-rank map onto the `320`-bit values, with a bound on how often a drawn point
//!   misses full rank. Cost: the mask lanes on both sides (small), one more range per range.
//! * *Joint opening.* The table and the main proofs open together in one forest opening
//!   ([`dsig_binfield::pcs::forest`]) with the link as a zero claim inside its hidden sum-check, so
//!   no `v_q` is sent. Needs a hiding forest opening over tables of different shapes (the forest is
//!   one-shape and transparent today) and a cross-commitment claim-batch statement (a
//!   generalisation of `Dsig.Spine.ClaimBatch` to claims on several commitments) with that
//!   opening's hiding. The steps' proofs are then one object.

use core::convert::Infallible;

use dsig_binfield::poly::eq_table;
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BinDigest, BinExt, BinTarget, BinTranscript, Destination};
use dsig_field::rng::XofRng;

use crate::arx::{ArxCo, ArxError, ArxProgram, ArxProof};
use crate::intmul::IntMulProof;
use crate::keccak_in_place::KeccakInPlaceProof;
use crate::layout::{Layout, LayoutError, SegId};
use crate::pointer_link::PointerLinkProof;
use crate::slab::{Claim, SlabError, SlabOpening, SlabProver, SlabVerifier};
use crate::slab_circuit::{CallCo, LoadedSlabCircuit, SlabCircuitError, SlabCircuitPlan};
use crate::wiring::WiringProof;
use crate::word_ops::WordAndProof;

/// A deferred proof's plan has no page table to make a memory call with
/// ([`LoadedSlabCircuit::build_deferred_plan`] refuses the circuit).
const NO_MEMORY_CALL: &str = "a memory call in a deferred proof";

const TABLE_TRANSCRIPT_TAG: &[u8] = b"dsig-slab/deferred-arx/table/v1";
const MAIN_TRANSCRIPT_TAG: &[u8] = b"dsig-slab/deferred-arx/main/v1";
const TABLE_STATEMENT_TAG: &[u8] = b"dsig-slab/deferred-arx/table-statement/v1";
const MAIN_STATEMENT_TAG: &[u8] = b"dsig-slab/deferred-arx/main-statement/v1";
const LABEL_LINK: &[u8] = b"dsig-slab/deferred-arx/link";
const LABEL_LINK_VALUES: &[u8] = b"dsig-slab/deferred-arx/link-values";

/// One step of a block, for the prover: a circuit, its public words and its witness.
pub type DeferredStep<'a> = (&'a LoadedSlabCircuit, &'a [u64], &'a [u64]);

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeferredError {
    /// No step has an arx block.
    NothingDeferred,
    /// The proof does not have the shape of these steps.
    ProofShape,
    /// Step `.0`: its witness, its plan or one of its coprocessors.
    Step(usize, SlabCircuitError),
    /// Step `.0`'s commitment, claims or opening.
    MainSlab(usize, SlabError<Infallible>),
    /// The arx run of the table's program `.0`.
    Table(usize, ArxError),
    /// The table's segments do not fit a layout.
    TableLayout(LayoutError),
    /// The table's commitment, claims or opening.
    TableSlab(SlabError<Infallible>),
}

/// A slab error without its coprocessor's, or the coprocessor's error.
fn split<E>(e: SlabError<E>) -> Result<E, SlabError<Infallible>> {
    Err(match e {
        SlabError::Coprocessor(x) => return Ok(x),
        SlabError::TableSize => SlabError::TableSize,
        SlabError::Padding(p) => SlabError::Padding(p),
        SlabError::ClaimShape => SlabError::ClaimShape,
        SlabError::Pcs(p) => SlabError::Pcs(p),
        SlabError::Batch(b) => SlabError::Batch(b),
        SlabError::Commitment => SlabError::Commitment,
    })
}

/// The error of step `step`'s coprocessor run.
fn step_err<E>(step: usize, co: impl FnOnce(E) -> SlabCircuitError) -> impl FnOnce(SlabError<E>) -> DeferredError {
    move |e| match split(e) {
        Ok(x) => DeferredError::Step(step, co(x)),
        Err(s) => DeferredError::MainSlab(step, s),
    }
}

fn table_err(program: usize) -> impl FnOnce(SlabError<ArxError>) -> DeferredError {
    move |e| match split(e) {
        Ok(x) => DeferredError::Table(program, x),
        Err(s) => DeferredError::TableSlab(s),
    }
}

/// A step's proof: its circuit's coprocessors other than arx, the link values and its opening.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeferredMainProof {
    pub word: WordAndProof,
    pub muls: Vec<IntMulProof>,
    pub shouts: Vec<PointerLinkProof>,
    /// One per Keccak-f call coprocessor of the plan.
    pub calls: Vec<KeccakInPlaceProof>,
    pub wiring: WiringProof,
    /// Per range of every deferred block in order, per port in order (inputs, then outputs): `v_q`.
    pub link: Vec<BinExt>,
    pub opening: SlabOpening,
}

/// A length, then the bytes of a part encoded by its own writer.
fn put(w: &mut Writer, bytes: &[u8]) {
    w.count(bytes.len());
    w.part(bytes);
}

/// The bytes of a part written by [`put`].
fn get<'a>(r: &mut Reader<'a>) -> Option<&'a [u8]> {
    let n = r.count_within(usize::MAX, 1)?;
    r.part(n)
}

/// A count that must be `expected`, then that many parts decoded by `decode`.
fn get_all<T>(r: &mut Reader<'_>, expected: usize, decode: impl Fn(&[u8]) -> Option<T>) -> Option<Vec<T>> {
    if r.count()? != expected {
        return None;
    }
    (0..expected).map(|_| decode(get(r)?)).collect()
}

impl DeferredMainProof {
    fn write_to(&self, w: &mut Writer) {
        put(w, &self.word.to_bytes());
        for (n, parts) in [
            (self.muls.len(), self.muls.iter().map(IntMulProof::to_bytes).collect::<Vec<_>>()),
            (self.shouts.len(), self.shouts.iter().map(PointerLinkProof::to_bytes).collect()),
            (self.calls.len(), self.calls.iter().map(KeccakInPlaceProof::to_bytes).collect()),
        ] {
            w.count(n);
            parts.iter().for_each(|p| put(w, p));
        }
        put(w, &self.wiring.to_bytes());
        w.count(self.link.len());
        w.exts(&self.link);
        put(w, &self.opening.to_bytes());
    }

    /// The inverse of [`Self::write_to`] for a step of `shape`.
    fn read_from(r: &mut Reader<'_>, shape: &StepShape) -> Option<Self> {
        let [muls, shouts, calls] = shape.coprocessors;
        let word = WordAndProof::from_bytes(get(r)?)?;
        let muls = get_all(r, muls, IntMulProof::from_bytes)?;
        let shouts = get_all(r, shouts, PointerLinkProof::from_bytes)?;
        let calls = get_all(r, calls, KeccakInPlaceProof::from_bytes)?;
        let wiring = WiringProof::from_bytes(get(r)?)?;
        if r.count()? != shape.ports {
            return None;
        }
        let link = r.exts(shape.ports)?;
        let opening = SlabOpening::from_bytes(get(r)?)?;
        Some(Self { word, muls, shouts, calls, wiring, link, opening })
    }

    /// Bytes of its encoding inside [`DeferredBlockProof::to_bytes`].
    pub fn byte_len(&self) -> usize {
        let mut w = Writer::new();
        self.write_to(&mut w);
        w.len()
    }
}

/// The table's proof: one [`ArxCo`] run per program, and its opening.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeferredTableProof {
    pub arx: Vec<ArxProof>,
    pub opening: SlabOpening,
}

impl DeferredTableProof {
    fn write_to(&self, w: &mut Writer) {
        w.count(self.arx.len());
        self.arx.iter().for_each(|p| put(w, &p.to_bytes()));
        put(w, &self.opening.to_bytes());
    }

    fn read_from(r: &mut Reader<'_>, programs: usize) -> Option<Self> {
        let arx = get_all(r, programs, ArxProof::from_bytes)?;
        let opening = SlabOpening::from_bytes(get(r)?)?;
        Some(Self { arx, opening })
    }

    /// Bytes of its encoding inside [`DeferredBlockProof::to_bytes`].
    pub fn byte_len(&self) -> usize {
        let mut w = Writer::new();
        self.write_to(&mut w);
        w.len()
    }
}

/// The proof of a block of steps sharing one arx table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeferredBlockProof {
    pub table: DeferredTableProof,
    /// One per step, in order.
    pub mains: Vec<DeferredMainProof>,
}

/// What the circuits fix of a main proof's shape: its coprocessor counts (multipliers, lookups,
/// Keccak-f calls) and its link values.
struct StepShape {
    coprocessors: [usize; 3],
    ports: usize,
}

impl DeferredBlockProof {
    const WIRE_TAG: &'static [u8] = b"DFARX";
    const WIRE_VERSION: u64 = 1;

    /// The proof's bytes (module docs, "Wire format").
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.tag(Self::WIRE_TAG);
        w.word(Self::WIRE_VERSION);
        self.table.write_to(&mut w);
        w.count(self.mains.len());
        self.mains.iter().for_each(|m| m.write_to(&mut w));
        w.finish()
    }

    /// The inverse of [`Self::to_bytes`] for a block of steps on `circuits`: refuses another tag
    /// or version, any count other than the circuits', a part that does not decode whole and
    /// trailing bytes.
    pub fn from_bytes(bytes: &[u8], circuits: &[&LoadedSlabCircuit]) -> Option<Self> {
        let pl = place(circuits);
        let mut r = Reader::new(bytes);
        r.tag(Self::WIRE_TAG)?;
        if r.word()? != Self::WIRE_VERSION {
            return None;
        }
        let table = DeferredTableProof::read_from(&mut r, pl.programs.len())?;
        if r.count()? != circuits.len() {
            return None;
        }
        let mains = circuits
            .iter()
            .zip(&pl.ranges)
            .map(|(c, ranges)| {
                let ports = c
                    .arx_blocks()
                    .zip(ranges)
                    .map(|((p, _), block)| block.len() * (p.inputs + p.outputs.len()))
                    .sum();
                DeferredMainProof::read_from(&mut r, &StepShape { coprocessors: c.coprocessor_counts(), ports })
            })
            .collect::<Option<Vec<_>>>()?;
        r.finish()?;
        Some(Self { table, mains })
    }

    /// Bytes of [`Self::to_bytes`].
    pub fn byte_len(&self) -> usize {
        self.to_bytes().len()
    }
}

/// Wall time of each phase, in milliseconds (zero where there is no clock).
#[derive(Clone, Debug, Default, PartialEq)]
pub struct DeferredTimes {
    /// Placing, filling and committing the table (the receiver: binding its root).
    pub table_commit_ms: f64,
    /// Per step: its main proof, link included.
    pub mains_ms: Vec<f64>,
    /// The table's arx runs and its opening.
    pub table_ms: f64,
}

#[cfg(not(target_arch = "wasm32"))]
struct Stopwatch(std::time::Instant);

#[cfg(not(target_arch = "wasm32"))]
impl Stopwatch {
    fn start() -> Self {
        Self(std::time::Instant::now())
    }

    fn ms(&self) -> f64 {
        self.0.elapsed().as_secs_f64() * 1e3
    }
}

#[cfg(target_arch = "wasm32")]
struct Stopwatch;

#[cfg(target_arch = "wasm32")]
impl Stopwatch {
    fn start() -> Self {
        Self
    }

    fn ms(&self) -> f64 {
        0.0
    }
}

/// Where one range of a deferred block sits in the table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Range {
    /// Index of the block's program among the table's.
    program: usize,
    /// `g`: the range has `2^g` entries.
    log: usize,
    /// First entry, a multiple of `2^g`.
    offset: usize,
}

impl Range {
    fn len(&self) -> usize {
        1 << self.log
    }
}

/// The binary digits of `n`, largest first.
fn digits(n: usize) -> impl Iterator<Item = usize> {
    (0..usize::BITS).rev().map(|j| 1usize << j).filter(move |d| n & d != 0)
}

/// The table's programs, their instance counts and every block's ranges.
struct Placement<'c> {
    programs: Vec<&'c ArxProgram>,
    /// `N_p`: the sum of program `p`'s ranges.
    sizes: Vec<usize>,
    /// Per step, per arx block, its ranges (largest first).
    ranges: Vec<Vec<Vec<Range>>>,
}

/// The deferred link is stated for `arx` ports (Lean `Linked lowWord`): a step with an `arx2`
/// block (two values a port word) is proved inline.
fn unpacked_only(circuits: &[&LoadedSlabCircuit]) -> Result<(), DeferredError> {
    match circuits.iter().position(|c| c.has_packed_arx()) {
        Some(s) => Err(DeferredError::Step(s, SlabCircuitError::Unsupported("arx2 blocks are proved inline, not deferred"))),
        None => Ok(()),
    }
}

fn place<'c>(circuits: &[&'c LoadedSlabCircuit]) -> Placement<'c> {
    let mut programs: Vec<&'c ArxProgram> = Vec::new();
    let mut ranges: Vec<Vec<Vec<Range>>> = Vec::with_capacity(circuits.len());
    // (program, size, step, block, range)
    let mut order = Vec::new();
    for (s, &c) in circuits.iter().enumerate() {
        let mut step = Vec::new();
        for (k, (prog, instances)) in c.arx_blocks().enumerate() {
            let p = match programs.iter().position(|q| q.bytes() == prog.bytes()) {
                Some(p) => p,
                None => {
                    programs.push(prog);
                    programs.len() - 1
                }
            };
            let block: Vec<Range> = digits(ArxCo::capacity(prog, instances.len()))
                .map(|n| Range { program: p, log: n.trailing_zeros() as usize, offset: 0 })
                .collect();
            order.extend(block.iter().enumerate().map(|(j, r)| (p, r.len(), s, k, j)));
            step.push(block);
        }
        ranges.push(step);
    }
    // Largest first, then step, block and range order: every offset is a multiple of its size.
    order.sort_by(|a, b| b.1.cmp(&a.1).then((a.2, a.3, a.4).cmp(&(b.2, b.3, b.4))));
    let mut sizes = vec![0usize; programs.len()];
    for (p, size, s, k, j) in order {
        ranges[s][k][j].offset = sizes[p];
        sizes[p] += size;
    }
    Placement { programs, sizes, ranges }
}

/// The instance count `N_p` of each program's table for a block of steps on `circuits`, programs
/// in order of first appearance: the sum over every arx block of the program of
/// [`ArxCo::capacity`] of its instance count.
pub fn table_instances(circuits: &[&LoadedSlabCircuit]) -> Vec<usize> {
    place(circuits).sizes
}

/// The table's layout: the segments of program `p`'s [`ArxCo`] named under `arx_{p}`.
fn table_layout(pl: &Placement<'_>) -> Result<Layout, DeferredError> {
    let segments: Vec<(String, usize)> = pl
        .programs
        .iter()
        .zip(&pl.sizes)
        .enumerate()
        .flat_map(|(p, (prog, &size))| ArxCo::segments(prog, &format!("arx_{p}"), size))
        .collect();
    let named: Vec<(&str, usize)> = segments.iter().map(|(n, v)| (n.as_str(), *v)).collect();
    Layout::new(&named).map_err(DeferredError::TableLayout)
}

/// The table's [`ArxCo`] of every program.
fn table_cos<'c>(pl: &Placement<'c>, layout: &Layout) -> Result<Vec<ArxCo<'c>>, DeferredError> {
    pl.programs
        .iter()
        .zip(&pl.sizes)
        .enumerate()
        .map(|(p, (prog, &size))| ArxCo::in_layout(prog, layout, &format!("arx_{p}"), size).map_err(|e| DeferredError::Table(p, e)))
        .collect()
}

fn table_statement(circuits: &[&LoadedSlabCircuit], pl: &Placement<'_>, context: &[u8]) -> Vec<u8> {
    let mut s = TABLE_STATEMENT_TAG.to_vec();
    s.extend_from_slice(&(context.len() as u32).to_le_bytes());
    s.extend_from_slice(context);
    s.extend_from_slice(&(circuits.len() as u32).to_le_bytes());
    for c in circuits {
        s.extend_from_slice(c.digest50());
    }
    s.extend_from_slice(&(pl.programs.len() as u32).to_le_bytes());
    for (prog, &size) in pl.programs.iter().zip(&pl.sizes) {
        s.extend_from_slice(&(prog.bytes().len() as u32).to_le_bytes());
        s.extend_from_slice(prog.bytes());
        s.extend_from_slice(&(size as u64).to_le_bytes());
    }
    s
}

fn main_statement(c: &LoadedSlabCircuit, pub_io: &[u64], context: &[u8], root: &BinDigest, step: usize, steps: usize) -> Vec<u8> {
    let mut s = MAIN_STATEMENT_TAG.to_vec();
    s.extend_from_slice(root);
    s.extend_from_slice(&(step as u32).to_le_bytes());
    s.extend_from_slice(&(steps as u32).to_le_bytes());
    s.extend_from_slice(&c.statement_bytes(pub_io, context));
    s
}

/// One range of a deferred block in a main proof: its port segment and its place in the table.
struct PortRange<'c> {
    program: &'c ArxProgram,
    /// The block's instances in the range, lane by lane (fewer than `2^g` in a block's last
    /// ranges).
    instances: &'c [(Vec<usize>, Vec<usize>)],
    seg: SegId,
    /// `pv_k`: a lane has `2^pv_k` bits.
    lane_vars: usize,
    range: Range,
}

impl PortRange<'_> {
    fn ports(&self) -> usize {
        self.program.inputs + self.program.outputs.len()
    }

    fn mask(&self) -> u64 {
        if self.program.width == 64 { u64::MAX } else { (1u64 << self.program.width) - 1 }
    }

    /// Bit of port `q` of lane `i` in the port segment.
    fn port_bit(&self, i: usize, q: usize) -> usize {
        (i << self.lane_vars) | (q * self.program.width)
    }

    /// Slot word of port `q` in the program's [`ArxCo`] slot.
    fn slot_word(&self, q: usize) -> usize {
        let p = self.program;
        if q < p.inputs { q } else { p.inputs + p.advice_words() + (q - p.inputs) }
    }

    /// The ports of every lane, lane-major: the instances' low `w` bits of their witness words,
    /// then the zero-input run's ports in the padding lanes.
    fn lanes(&self, witness: &[u64]) -> Vec<u64> {
        let p = self.program;
        let zero_in = vec![0u64; p.inputs];
        let zero_out = p.outputs_of(&zero_in);
        let m = self.mask();
        let mut out = Vec::with_capacity(self.ports() << self.range.log);
        for (ins, outs) in self.instances {
            out.extend(ins.iter().chain(outs).map(|&word| witness[word] & m));
        }
        for _ in self.instances.len()..self.range.len() {
            out.extend_from_slice(&zero_in);
            out.extend_from_slice(&zero_out);
        }
        out
    }
}

/// The main plan of one step: its circuit's plan without arx and the ranges of its deferred
/// blocks, wired.
struct MainPlan<'c> {
    plan: SlabCircuitPlan<'c>,
    ranges: Vec<PortRange<'c>>,
}

/// The port segment of range `j` of deferred block `k`.
fn port_name(k: usize, j: usize) -> String {
    if j == 0 { format!("arxport_{k}") } else { format!("arxport_{k}_p{j}") }
}

/// `pv`: a lane of `program`'s ports has `2^pv` bits, at least one 64-bit word.
fn lane_vars(program: &ArxProgram) -> usize {
    let ports = program.inputs + program.outputs.len();
    ((ports * program.width).next_power_of_two().trailing_zeros() as usize).max(6)
}

fn main_plan<'c>(c: &'c LoadedSlabCircuit, pub_io: &[u64], ranges: &[Vec<Range>]) -> Result<MainPlan<'c>, SlabCircuitError> {
    let segments: Vec<(String, usize)> = c
        .arx_blocks()
        .zip(ranges)
        .enumerate()
        .flat_map(|(k, ((prog, _), block))| {
            let pv = lane_vars(prog);
            block.iter().enumerate().map(move |(j, r)| (port_name(k, j), pv + r.log))
        })
        .collect();
    let mut plan = c.build_deferred_plan(pub_io, &segments)?;
    let mut out = Vec::with_capacity(segments.len());
    for (k, ((program, instances), block)) in c.arx_blocks().zip(ranges).enumerate() {
        let mut start = 0;
        for (j, &range) in block.iter().enumerate() {
            let seg = plan.layout.id(&port_name(k, j)).ok_or(SlabCircuitError::ProofShape)?;
            let lanes = &instances[start.min(instances.len())..(start + range.len()).min(instances.len())];
            start += range.len();
            let b = PortRange { program, instances: lanes, seg, lane_vars: lane_vars(program), range };
            let w = program.width;
            for (i, (ins, outs)) in lanes.iter().enumerate() {
                for (q, &word) in ins.iter().chain(outs).enumerate() {
                    let port = plan.layout.position(seg, b.port_bit(i, q));
                    plan.wiring.equal_run(plan.word_co.bit_position(&plan.layout, word, 0), port, w);
                }
            }
            out.push(b);
        }
    }
    Ok(MainPlan { plan, ranges: out })
}

fn bits(x: usize, n: usize) -> impl Iterator<Item = BinExt> {
    (0..n).map(move |i| BinExt::from_bit((x >> i) & 1 == 1))
}

/// Per range, `(tau, r)`, drawn after the range count is absorbed.
fn link_points(t: &mut BinTranscript, ranges: &[PortRange<'_>]) -> Vec<(Vec<BinExt>, Vec<BinExt>)> {
    t.absorb_word(LABEL_LINK, ranges.len() as u64);
    ranges
        .iter()
        .map(|b| {
            let tau = t.challenge_exts(b.program.width.trailing_zeros() as usize);
            let r = t.challenge_exts(b.range.log);
            (tau, r)
        })
        .collect()
}

/// `v_q` for every port of a range from its lanes ([`PortRange::lanes`]).
fn link_values(b: &PortRange<'_>, lanes: &[u64], tau: &[BinExt], r: &[BinExt]) -> Vec<BinExt> {
    let ports = b.ports();
    let eq_t = eq_table(tau);
    let eq_r = eq_table(r);
    let mut out = vec![BinExt::ZERO; ports];
    for (i, &e) in eq_r.iter().enumerate() {
        for (q, v) in out.iter_mut().enumerate() {
            let mut x = lanes[i * ports + q];
            let mut s = BinExt::ZERO;
            while x != 0 {
                s ^= eq_t[x.trailing_zeros() as usize];
                x &= x - 1;
            }
            *v ^= e * s;
        }
    }
    out
}

/// The two claims of every `v_q`: on the main proof's table and on the arx table.
fn link_claims(
    main: &Layout,
    table: &Layout,
    cos: &[ArxCo<'_>],
    ranges: &[PortRange<'_>],
    points: &[(Vec<BinExt>, Vec<BinExt>)],
    values: &[BinExt],
) -> (Vec<Claim>, Vec<Claim>) {
    let (mut on_main, mut on_table) = (Vec::with_capacity(values.len()), Vec::with_capacity(values.len()));
    let mut vals = values.iter();
    for (b, (tau, r)) in ranges.iter().zip(points) {
        let lw = b.program.width.trailing_zeros() as usize;
        let co = &cos[b.range.program];
        let at = b.range.offset;
        let part = co.parts.iter().find(|p| p.first <= at && at < p.first + p.instances).expect("a range lies in one part");
        let log_part = part.instances.trailing_zeros() as usize;
        let instance: Vec<BinExt> =
            r.iter().copied().chain(bits((at - part.first) >> b.range.log, log_part - b.range.log)).collect();
        for q in 0..b.ports() {
            let v = *vals.next().expect("one value per port");
            let z: Vec<BinExt> = tau.iter().copied().chain(bits(q, b.lane_vars - lw)).chain(r.iter().copied()).collect();
            on_main.push((main.lift(b.seg, &z), v));
            on_table.push((co.word_point_in(table, part, b.slot_word(q), tau, &instance), v));
        }
    }
    (on_main, on_table)
}

/// Prove every step's circuit with its arx blocks deferred into one table proved once
/// (module docs). Refuses a witness that does not satisfy its circuit.
pub fn prove_deferred_block(
    steps: &[DeferredStep<'_>],
    context: &[u8],
    target: BinTarget,
    dest: Destination,
    rng: &mut XofRng,
) -> Result<(DeferredBlockProof, DeferredTimes), DeferredError> {
    for (s, &(c, pub_io, witness)) in steps.iter().enumerate() {
        c.check_witness(pub_io, witness).map_err(|e| DeferredError::Step(s, e))?;
    }
    prove_deferred_block_unchecked(steps, context, target, dest, rng, &mut |_, _| {})
}

/// [`prove_deferred_block`] without the witness check, with the table's instance inputs passed
/// to `table_inputs(p, inputs)` (program `p`, one input list per entry) before the table is filled:
/// a receiver's verdict on a table or on port words that are not one satisfying run.
pub fn prove_deferred_block_unchecked(
    steps: &[DeferredStep<'_>],
    context: &[u8],
    target: BinTarget,
    dest: Destination,
    rng: &mut XofRng,
    table_inputs: &mut dyn FnMut(usize, &mut [Vec<u64>]),
) -> Result<(DeferredBlockProof, DeferredTimes), DeferredError> {
    let mut times = DeferredTimes::default();
    let clock = Stopwatch::start();
    let circuits: Vec<&LoadedSlabCircuit> = steps.iter().map(|s| s.0).collect();
    unpacked_only(&circuits)?;
    let pl = place(&circuits);
    if pl.programs.is_empty() {
        return Err(DeferredError::NothingDeferred);
    }
    let tlayout = table_layout(&pl)?;
    let cos = table_cos(&pl, &tlayout)?;
    let mut twords = vec![0u64; tlayout.words()];
    for (p, (prog, &size)) in pl.programs.iter().zip(&pl.sizes).enumerate() {
        let mut inputs = vec![vec![0u64; prog.inputs]; size];
        let m = if prog.width == 64 { u64::MAX } else { (1u64 << prog.width) - 1 };
        for (&(c, _, witness), ranges) in steps.iter().zip(&pl.ranges) {
            for ((_, instances), block) in c.arx_blocks().zip(ranges) {
                if block[0].program != p {
                    continue;
                }
                let mut lanes = instances.iter();
                for r in block {
                    for (entry, (ins, _)) in (r.offset..).zip(lanes.by_ref().take(r.len())) {
                        inputs[entry] = ins.iter().map(|&word| witness[word] & m).collect();
                    }
                }
            }
        }
        table_inputs(p, &mut inputs);
        cos[p].fill(&tlayout, &inputs, &mut twords);
    }
    let mut t0 = BinTranscript::new(TABLE_TRANSCRIPT_TAG);
    let tstatement = table_statement(&circuits, &pl, context);
    let mut table =
        SlabProver::commit(tlayout.clone(), twords, target, dest, &tstatement, &mut t0).map_err(DeferredError::TableSlab)?;
    let root = table.commitment().root;
    times.table_commit_ms = clock.ms();

    let mut mains = Vec::with_capacity(steps.len());
    let mut table_claims = Vec::new();
    for (s, (&(c, pub_io, witness), ranges)) in steps.iter().zip(&pl.ranges).enumerate() {
        let clock = Stopwatch::start();
        let mp = main_plan(c, pub_io, ranges).map_err(|e| DeferredError::Step(s, e))?;
        let plan = &mp.plan;
        let statement = main_statement(c, pub_io, context, &root, s, steps.len());
        let mut data = c.fill_table_words(plan, witness, &statement, rng).map_err(|e| DeferredError::Step(s, e))?;
        let lanes: Vec<Vec<u64>> = mp.ranges.iter().map(|b| b.lanes(witness)).collect();
        for (b, lanes) in mp.ranges.iter().zip(&lanes) {
            let start = plan.layout.word_range(b.seg).start;
            let ports = b.ports();
            for (n, &v) in lanes.iter().enumerate() {
                let bit = b.port_bit(n / ports, n % ports);
                data[start + bit / 64] |= v << (bit % 64);
            }
        }
        let mut t = BinTranscript::new(MAIN_TRANSCRIPT_TAG);
        let mut prover = SlabProver::commit(plan.layout.clone(), data, target, dest, &statement, &mut t)
            .map_err(|e| DeferredError::MainSlab(s, e))?;
        let word = prover.run(&plan.word_co, rng, &mut t).map_err(step_err(s, SlabCircuitError::WordOps))?;
        let mut muls = Vec::with_capacity(plan.mul_cos.len());
        for co in &plan.mul_cos {
            muls.push(prover.run(co, rng, &mut t).map_err(step_err(s, SlabCircuitError::IntMul))?);
        }
        let mut shouts = Vec::with_capacity(plan.shout_cos.len());
        for co in &plan.shout_cos {
            shouts.push(prover.run(co, rng, &mut t).map_err(step_err(s, SlabCircuitError::Shout))?);
        }
        let mut calls = Vec::with_capacity(plan.call_cos.len());
        for co in &plan.call_cos {
            match co {
                CallCo::KeccakF(k) => calls.push(prover.run(k, rng, &mut t).map_err(step_err(s, SlabCircuitError::Keccak))?),
                CallCo::Mem(_) => return Err(DeferredError::Step(s, SlabCircuitError::Unsupported(NO_MEMORY_CALL))),
            }
        }
        let wiring = prover.run(&plan.wiring, rng, &mut t).map_err(step_err(s, SlabCircuitError::Wiring))?;
        let points = link_points(&mut t, &mp.ranges);
        let link: Vec<BinExt> = mp
            .ranges
            .iter()
            .zip(&lanes)
            .zip(&points)
            .flat_map(|((b, lanes), (tau, r))| link_values(b, lanes, tau, r))
            .collect();
        t.absorb_ext(LABEL_LINK_VALUES, &link);
        let (on_main, on_table) = link_claims(&plan.layout, &tlayout, &cos, &mp.ranges, &points, &link);
        prover.push_claims(on_main, &mut t).map_err(|e| DeferredError::MainSlab(s, e))?;
        let opening = prover.open(&mut t).map_err(|e| DeferredError::MainSlab(s, SlabError::Pcs(e)))?;
        table_claims.extend(on_table);
        mains.push(DeferredMainProof { word, muls, shouts, calls, wiring, link, opening });
        times.mains_ms.push(clock.ms());
    }

    let clock = Stopwatch::start();
    let mut arx = Vec::with_capacity(pl.programs.len());
    for (p, co) in cos.iter().enumerate() {
        arx.push(table.run(co, rng, &mut t0).map_err(table_err(p))?);
    }
    table.push_claims(table_claims, &mut t0).map_err(DeferredError::TableSlab)?;
    let opening = table.open(&mut t0).map_err(|e| DeferredError::TableSlab(SlabError::Pcs(e)))?;
    times.table_ms = clock.ms();
    Ok((DeferredBlockProof { table: DeferredTableProof { arx, opening }, mains }, times))
}

/// Verify a [`DeferredBlockProof`] for the steps `(circuit, pub_io)`: the table's root bound into
/// each main statement, each main proof with its link claims, then the table with every step's
/// link claims pushed.
pub fn verify_deferred_block(
    steps: &[(&LoadedSlabCircuit, &[u64])],
    context: &[u8],
    target: BinTarget,
    dest: Destination,
    proof: &DeferredBlockProof,
) -> Result<DeferredTimes, DeferredError> {
    let mut times = DeferredTimes::default();
    let clock = Stopwatch::start();
    if proof.mains.len() != steps.len() {
        return Err(DeferredError::ProofShape);
    }
    let circuits: Vec<&LoadedSlabCircuit> = steps.iter().map(|s| s.0).collect();
    unpacked_only(&circuits)?;
    let pl = place(&circuits);
    if pl.programs.is_empty() {
        return Err(DeferredError::NothingDeferred);
    }
    if proof.table.arx.len() != pl.programs.len() {
        return Err(DeferredError::ProofShape);
    }
    let tlayout = table_layout(&pl)?;
    let cos = table_cos(&pl, &tlayout)?;
    let mut t0 = BinTranscript::new(TABLE_TRANSCRIPT_TAG);
    let tstatement = table_statement(&circuits, &pl, context);
    let root = proof.table.opening.commitment.root;
    let mut table = SlabVerifier::new(tlayout.clone(), &proof.table.opening.commitment, target, dest, &tstatement, &mut t0)
        .map_err(DeferredError::TableSlab)?;
    times.table_commit_ms = clock.ms();

    let mut table_claims = Vec::new();
    for (s, ((&(c, pub_io), ranges), mp_proof)) in steps.iter().zip(&pl.ranges).zip(&proof.mains).enumerate() {
        let clock = Stopwatch::start();
        let mp = main_plan(c, pub_io, ranges).map_err(|e| DeferredError::Step(s, e))?;
        let plan = &mp.plan;
        let ports: usize = mp.ranges.iter().map(PortRange::ports).sum();
        if mp_proof.muls.len() != plan.mul_cos.len()
            || mp_proof.shouts.len() != plan.shout_cos.len()
            || mp_proof.calls.len() != plan.call_cos.len()
            || mp_proof.link.len() != ports
        {
            return Err(DeferredError::ProofShape);
        }
        let statement = main_statement(c, pub_io, context, &root, s, steps.len());
        let mut t = BinTranscript::new(MAIN_TRANSCRIPT_TAG);
        let mut v = SlabVerifier::new(plan.layout.clone(), &mp_proof.opening.commitment, target, dest, &statement, &mut t)
            .map_err(|e| DeferredError::MainSlab(s, e))?;
        v.run(&plan.word_co, &mp_proof.word, &mut t).map_err(step_err(s, SlabCircuitError::WordOps))?;
        for (co, p) in plan.mul_cos.iter().zip(&mp_proof.muls) {
            v.run(co, p, &mut t).map_err(step_err(s, SlabCircuitError::IntMul))?;
        }
        for (co, p) in plan.shout_cos.iter().zip(&mp_proof.shouts) {
            v.run(co, p, &mut t).map_err(step_err(s, SlabCircuitError::Shout))?;
        }
        for (co, p) in plan.call_cos.iter().zip(&mp_proof.calls) {
            match co {
                CallCo::KeccakF(k) => v.run(k, p, &mut t).map_err(step_err(s, SlabCircuitError::Keccak))?,
                CallCo::Mem(_) => return Err(DeferredError::Step(s, SlabCircuitError::Unsupported(NO_MEMORY_CALL))),
            }
        }
        v.run(&plan.wiring, &mp_proof.wiring, &mut t).map_err(step_err(s, SlabCircuitError::Wiring))?;
        let points = link_points(&mut t, &mp.ranges);
        t.absorb_ext(LABEL_LINK_VALUES, &mp_proof.link);
        let (on_main, on_table) = link_claims(&plan.layout, &tlayout, &cos, &mp.ranges, &points, &mp_proof.link);
        v.push_claims(on_main, &mut t).map_err(|e| DeferredError::MainSlab(s, e))?;
        v.finish(&mp_proof.opening, &mut t).map_err(|e| DeferredError::MainSlab(s, e.into()))?;
        table_claims.extend(on_table);
        times.mains_ms.push(clock.ms());
    }

    let clock = Stopwatch::start();
    for (p, (co, arx)) in cos.iter().zip(&proof.table.arx).enumerate() {
        table.run(co, arx, &mut t0).map_err(table_err(p))?;
    }
    table.push_claims(table_claims, &mut t0).map_err(DeferredError::TableSlab)?;
    table.finish(&proof.table.opening, &mut t0).map_err(|e| DeferredError::TableSlab(e.into()))?;
    times.table_ms = clock.ms();
    Ok(times)
}
