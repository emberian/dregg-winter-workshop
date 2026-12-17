//! Deferred arx tables: the add-rotate-xor call instances of a block of slab circuits proved
//! once, in a proof of their own, instead of inside each circuit's proof.
//!
//! The Lean statement is `Dsig.Compiler.SlabCallDefer`
//! (`dsig-v2/lean/Dsig/Compiler/SlabCallDefer.lean`). A *step* is a [`LoadedSlabCircuit`] with its
//! public words and witness. Every arx call block of every step is **deferred**: its instances
//! are entries of a **table**, a slab of [`ArxCo`] runs proved once for the whole block of steps,
//! and the step's own proof (its **main proof**) commits only the instances' port words and links
//! them to the table's entries. This module discharges Lean's `Linked` / `LinkedAll` / `MainAll`;
//! the table's [`ArxCo`] runs discharge `TableSat` through `arx_tableSat`; `arx_relProj` is why the
//! link compares only the low `w` bits of each word; `block_sat` then gives every step's
//! `Circuit.Sat`, so every theorem about a step's circuit holds of the deferred proof.
//!
//! # The table
//!
//! One segment `arx_{p}` of one table slab per distinct `ARXP` program `p` among the steps' arx
//! blocks, holding one [`ArxCo`] of `N_p` instances. Arx block `k` of a step, of `n_k` instances,
//! gets an **aligned range** of its program's segment: `2^g_k` entries (`2^g_k` the instance count
//! its inline [`ArxCo`] would have: `n_k` rounded up to a power of two, at least two when
//! `w = 32`) from an offset that is a multiple of `2^g_k`. Ranges are placed largest first, step
//! order and block order among equals, so the offsets are aligned with no gaps; `N_p` is their sum
//! rounded up to a power of two. Entry `offset_k + i` is instance `i` of the block for `i < n_k`.
//! Every other entry is an honest run on zero inputs. The placement is a function of the circuits
//! alone, so the receiver recomputes it.
//!
//! The table is committed first; its statement binds the context, each step's circuit digest and
//! each program's bytes and instance count. Its root is in every main proof's statement, bound
//! before that proof's first challenge.
//!
//! # The main proofs
//!
//! A step's main proof is its circuit's plan ([`LoadedSlabCircuit::build_plan`]) with every arx
//! segment replaced by a **port segment** `arxport_{k}` of `2^(pv_k + g_k)` bits: lane `i` holds
//! instance `i`'s ports, the inputs then the outputs, `w` bits each at bit `q w` of the lane
//! (`2^pv_k` is `ports w` rounded up to a power of two). The circuit's [`Wiring`] equates each port
//! with the low `w` bits of its witness word, as the inline plan equates it with the arx slot. No
//! [`ArxCo`] runs in a main proof. The padding lanes `n_k <= i < 2^g_k` hold the ports of the
//! table's padding entries (zero inputs and the program's outputs on them); nothing in the circuit
//! reads them. A main proof runs the circuit's other coprocessors as the inline plan does
//! (word system, multipliers, lookups, Keccak calls, wiring), all transparent.
//!
//! # The link
//!
//! In a main proof's transcript, after its commitment and its other coprocessors: per deferred
//! block `k` the receiver draws `tau_k` (`log2 w` coordinates) and `r_k` (`g_k` coordinates), and
//! for each port `q` the prover sends `v_{k,q} = P~(tau_k, bits(q), r_k)`, the port segment at a
//! point whose word coordinates are Boolean. Every `v` is absorbed before anything else is drawn.
//! Each `v_{k,q}` is two claims:
//!
//! * on the main proof's table, `(lift(arxport_k, tau_k || bits(q) || r_k), v_{k,q})`;
//! * on the arx table, `(lift(arx_p, tau_k || bits(s_q) || r_k || bits(offset_k >> g_k)), v_{k,q})`,
//!   `s_q` the slot word of port `q` (input `q` is slot word `q`, output `q'` is
//!   [`ArxCo::output_word`]`(q')`).
//!
//! The main proof's claims join its own claim batch and opening. The arx table's claims from
//! every step, in step order, are pushed into the table's transcript after its [`ArxCo`] runs and
//! batched into its one opening (Lean `Dsig.Spine.ClaimBatch.claim_batch_sound`).
//!
//! **Soundness of the link.** Fix block `k` and port `q`. Both claims are evaluations at one point
//! of a multilinear in the `log2 w + g_k` variables `(b, i)`: the port's bit `b` in lane `i` of the
//! main proof, and bit `b` of slot word `s_q` of entry `offset_k + i` of the table. Both tables are
//! committed before the point is drawn (the table's root is in the main statement; the main root
//! is bound by its commitment). If any bit differs, their difference is a nonzero multilinear, and
//! both claims hold with probability at most `(log2 w + g_k) / |E|` over `(tau_k, r_k)`
//! (`|E| = 2^320`). When every claim holds, lane `i` of block `k` equals entry `offset_k + i` in
//! every port: Lean `Linked lowWord T first b w` for the table `T` that is, per program, the
//! concatenation of the ranges' first `n_k` entries in the order the blocks are visited (`first`
//! the position of block `k`'s range in it). Each entry of that `T` is a slot of the table's
//! [`ArxCo`], so `arx_tableSat` gives `TableSat`. `Linked` for the blocks of a step in order is
//! `LinkedAll`; for every step in order, `MainAll`.
//!
//! **What the Lean statement does not yet cover.** `deferred_sat` and `block_sat` take one
//! coprocessor and one table, with a circuit's calls split as `kept ++ deferred`. A step with two
//! programs (the Solana bank step calls BLAKE3 and SHA-256) needs the statement per coprocessor,
//! and a circuit whose calls interleave programs needs the split as a permutation, not an append.
//!
//! # Hiding (open)
//!
//! Everything here is transparent ([`SlabProver`] / [`SlabVerifier`]). In the hiding mode the
//! link values `v_{k,q}` would reveal one random combination of port words per port. A hiding link
//! needs the claim values hidden on both sides with a check of their equality, which neither proof
//! can do alone. Until then the deferred path is for public-data workloads (the Solana bank's
//! images and hashes are chain data).

use core::convert::Infallible;

use dsig_binfield::poly::eq_table;
use dsig_binfield::{BIN_EXT_BYTES, BinDigest, BinExt, BinTarget, BinTranscript};
use dsig_field::rng::XofRng;

use crate::arx::{ArxCo, ArxError, ArxProgram, ArxProof};
use crate::intmul::IntMulProof;
use crate::keccak_in_place::KeccakInPlaceProof;
use crate::layout::{Layout, LayoutError, SegId};
use crate::self_shout::SelfShoutProof;
use crate::slab::{Claim, SlabError, SlabOpening, SlabProver, SlabVerifier};
use crate::slab_circuit::{CallCo, LoadedSlabCircuit, SlabCircuitError, SlabCircuitPlan};
use crate::wiring::WiringProof;
use crate::word_ops::WordAndProof;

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
    pub shouts: Vec<SelfShoutProof>,
    /// One per Keccak-f call coprocessor of the plan.
    pub calls: Vec<KeccakInPlaceProof>,
    pub wiring: WiringProof,
    /// Per deferred block in order, per port in order (inputs, then outputs): `v_{k,q}`.
    pub link: Vec<BinExt>,
    pub opening: SlabOpening,
}

impl DeferredMainProof {
    pub fn byte_len(&self) -> usize {
        self.word.byte_len()
            + self.muls.iter().map(IntMulProof::byte_len).sum::<usize>()
            + self.shouts.iter().map(SelfShoutProof::byte_len).sum::<usize>()
            + self.calls.iter().map(KeccakInPlaceProof::byte_len).sum::<usize>()
            + self.wiring.byte_len()
            + self.link.len() * BIN_EXT_BYTES
            + self.opening.byte_len()
    }
}

/// The table's proof: one [`ArxCo`] run per program, and its opening.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeferredTableProof {
    pub arx: Vec<ArxProof>,
    pub opening: SlabOpening,
}

impl DeferredTableProof {
    pub fn byte_len(&self) -> usize {
        self.arx.iter().map(|p| p.to_bytes().len()).sum::<usize>() + self.opening.byte_len()
    }
}

/// The proof of a block of steps sharing one arx table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeferredBlockProof {
    pub table: DeferredTableProof,
    /// One per step, in order.
    pub mains: Vec<DeferredMainProof>,
}

impl DeferredBlockProof {
    pub fn byte_len(&self) -> usize {
        self.table.byte_len() + self.mains.iter().map(DeferredMainProof::byte_len).sum::<usize>()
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

/// Where one deferred block's instances sit in the table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Range {
    /// Index of the block's program among the table's.
    program: usize,
    /// `g_k`: the range has `2^g_k` entries.
    log: usize,
    /// First entry, a multiple of `2^g_k`.
    offset: usize,
}

/// The table's programs, their instance counts and every block's range.
struct Placement<'c> {
    programs: Vec<&'c ArxProgram>,
    /// `N_p`, a power of two.
    sizes: Vec<usize>,
    /// Per step, per arx block.
    ranges: Vec<Vec<Range>>,
}

fn place<'c>(circuits: &[&'c LoadedSlabCircuit]) -> Placement<'c> {
    let mut programs: Vec<&'c ArxProgram> = Vec::new();
    let mut ranges: Vec<Vec<Range>> = Vec::with_capacity(circuits.len());
    // (program, size, step, block)
    let mut order = Vec::new();
    for (s, &c) in circuits.iter().enumerate() {
        let mut step = Vec::new();
        for (k, (prog, _, padded)) in c.arx_blocks().enumerate() {
            let p = match programs.iter().position(|q| q.bytes() == prog.bytes()) {
                Some(p) => p,
                None => {
                    programs.push(prog);
                    programs.len() - 1
                }
            };
            step.push(Range { program: p, log: padded.trailing_zeros() as usize, offset: 0 });
            order.push((p, padded, s, k));
        }
        ranges.push(step);
    }
    // Largest first, then step and block order: every offset is a multiple of its range's size.
    order.sort_by(|a, b| b.1.cmp(&a.1).then((a.2, a.3).cmp(&(b.2, b.3))));
    let mut used = vec![0usize; programs.len()];
    for (p, size, s, k) in order {
        ranges[s][k].offset = used[p];
        used[p] += size;
    }
    let sizes = programs.iter().zip(&used).map(|(prog, &n)| n.next_power_of_two().max(64 / prog.width)).collect();
    Placement { programs, sizes, ranges }
}

fn table_layout(pl: &Placement<'_>) -> Result<Layout, DeferredError> {
    let names: Vec<String> = (0..pl.programs.len()).map(|p| format!("arx_{p}")).collect();
    let segments: Vec<(&str, usize)> =
        names.iter().zip(pl.programs.iter().zip(&pl.sizes)).map(|(n, (prog, &size))| (n.as_str(), ArxCo::vars(prog, size))).collect();
    Layout::new(&segments).map_err(DeferredError::TableLayout)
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

/// One deferred block of a main proof: its port segment and its range in the table.
struct PortBlock<'c> {
    program: &'c ArxProgram,
    instances: &'c [(Vec<usize>, Vec<usize>)],
    seg: SegId,
    /// `pv_k`: a lane has `2^pv_k` bits.
    lane_vars: usize,
    range: Range,
}

impl PortBlock<'_> {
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
        for _ in self.instances.len()..1 << self.range.log {
            out.extend_from_slice(&zero_in);
            out.extend_from_slice(&zero_out);
        }
        out
    }
}

/// The main plan of one step: its circuit's plan without arx and its port blocks, wired.
struct MainPlan<'c> {
    plan: SlabCircuitPlan<'c>,
    blocks: Vec<PortBlock<'c>>,
}

fn main_plan<'c>(c: &'c LoadedSlabCircuit, pub_io: &[u64], ranges: &[Range]) -> Result<MainPlan<'c>, SlabCircuitError> {
    let geometry: Vec<(String, usize, usize)> = c
        .arx_blocks()
        .enumerate()
        .map(|(k, (prog, _, padded))| {
            let ports = prog.inputs + prog.outputs.len();
            let lane_vars = ((ports * prog.width).next_power_of_two().trailing_zeros() as usize).max(6);
            (format!("arxport_{k}"), lane_vars, lane_vars + padded.trailing_zeros() as usize)
        })
        .collect();
    let segments: Vec<(String, usize)> = geometry.iter().map(|(n, _, v)| (n.clone(), *v)).collect();
    let mut plan = c.build_deferred_plan(pub_io, &segments)?;
    let mut blocks = Vec::with_capacity(ranges.len());
    for ((name, lane_vars, _), ((program, instances, _), &range)) in geometry.iter().zip(c.arx_blocks().zip(ranges)) {
        let seg = plan.layout.id(name).ok_or(SlabCircuitError::ProofShape)?;
        let b = PortBlock { program, instances, seg, lane_vars: *lane_vars, range };
        let w = program.width;
        for (i, (ins, outs)) in instances.iter().enumerate() {
            for (q, &word) in ins.iter().chain(outs).enumerate() {
                let port = plan.layout.position(seg, b.port_bit(i, q));
                plan.wiring.equal_run(plan.word_co.bit_position(&plan.layout, word, 0), port, w);
            }
        }
        blocks.push(b);
    }
    Ok(MainPlan { plan, blocks })
}

fn bits(x: usize, n: usize) -> impl Iterator<Item = BinExt> {
    (0..n).map(move |i| BinExt::from_bit((x >> i) & 1 == 1))
}

/// Per block, `(tau_k, r_k)`, drawn after the block count is absorbed.
fn link_points(t: &mut BinTranscript, blocks: &[PortBlock<'_>]) -> Vec<(Vec<BinExt>, Vec<BinExt>)> {
    t.absorb_word(LABEL_LINK, blocks.len() as u64);
    blocks
        .iter()
        .map(|b| {
            let tau = t.challenge_exts(b.program.width.trailing_zeros() as usize);
            let r = t.challenge_exts(b.range.log);
            (tau, r)
        })
        .collect()
}

/// `v_{k,q}` for every port of a block from its lanes ([`PortBlock::lanes`]).
fn link_values(b: &PortBlock<'_>, lanes: &[u64], tau: &[BinExt], r: &[BinExt]) -> Vec<BinExt> {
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

/// The two claims of every `v_{k,q}`: on the main proof's table and on the arx table.
fn link_claims(
    main: &Layout,
    table: &Layout,
    pl: &Placement<'_>,
    blocks: &[PortBlock<'_>],
    points: &[(Vec<BinExt>, Vec<BinExt>)],
    values: &[BinExt],
) -> (Vec<Claim>, Vec<Claim>) {
    let (mut on_main, mut on_table) = (Vec::with_capacity(values.len()), Vec::with_capacity(values.len()));
    let mut vals = values.iter();
    for (b, (tau, r)) in blocks.iter().zip(points) {
        let lw = b.program.width.trailing_zeros() as usize;
        let p = b.range.program;
        let seg = SegId(p);
        let sv = b.program.slot_vars();
        let log_n = pl.sizes[p].trailing_zeros() as usize;
        for q in 0..b.ports() {
            let v = *vals.next().expect("one value per port");
            let z: Vec<BinExt> = tau.iter().copied().chain(bits(q, b.lane_vars - lw)).chain(r.iter().copied()).collect();
            on_main.push((main.lift(b.seg, &z), v));
            let z: Vec<BinExt> = tau
                .iter()
                .copied()
                .chain(bits(b.slot_word(q), sv - lw))
                .chain(r.iter().copied())
                .chain(bits(b.range.offset >> b.range.log, log_n - b.range.log))
                .collect();
            on_table.push((table.lift(seg, &z), v));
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
    rng: &mut XofRng,
) -> Result<(DeferredBlockProof, DeferredTimes), DeferredError> {
    for (s, &(c, pub_io, witness)) in steps.iter().enumerate() {
        c.check_witness(pub_io, witness).map_err(|e| DeferredError::Step(s, e))?;
    }
    prove_deferred_block_unchecked(steps, context, target, rng, &mut |_, _| {})
}

/// [`prove_deferred_block`] without the witness check, with the table's instance inputs passed
/// to `table_inputs(p, inputs)` (program `p`, one input list per entry) before the table is filled:
/// a receiver's verdict on a table or on port words that are not one satisfying run.
pub fn prove_deferred_block_unchecked(
    steps: &[DeferredStep<'_>],
    context: &[u8],
    target: BinTarget,
    rng: &mut XofRng,
    table_inputs: &mut dyn FnMut(usize, &mut [Vec<u64>]),
) -> Result<(DeferredBlockProof, DeferredTimes), DeferredError> {
    let mut times = DeferredTimes::default();
    let clock = Stopwatch::start();
    let circuits: Vec<&LoadedSlabCircuit> = steps.iter().map(|s| s.0).collect();
    let pl = place(&circuits);
    if pl.programs.is_empty() {
        return Err(DeferredError::NothingDeferred);
    }
    let tlayout = table_layout(&pl)?;
    let mut twords = vec![0u64; tlayout.words()];
    for (p, (prog, &size)) in pl.programs.iter().zip(&pl.sizes).enumerate() {
        let mut inputs = vec![vec![0u64; prog.inputs]; size];
        let m = if prog.width == 64 { u64::MAX } else { (1u64 << prog.width) - 1 };
        for (&(c, _, witness), ranges) in steps.iter().zip(&pl.ranges) {
            for ((_, instances, _), r) in c.arx_blocks().zip(ranges) {
                if r.program != p {
                    continue;
                }
                for (i, (ins, _)) in instances.iter().enumerate() {
                    inputs[r.offset + i] = ins.iter().map(|&word| witness[word] & m).collect();
                }
            }
        }
        table_inputs(p, &mut inputs);
        let co = ArxCo::new(prog, SegId(p), size).map_err(|e| DeferredError::Table(p, e))?;
        co.fill(&tlayout, &inputs, &mut twords);
    }
    let mut t0 = BinTranscript::new(TABLE_TRANSCRIPT_TAG);
    let tstatement = table_statement(&circuits, &pl, context);
    let mut table =
        SlabProver::commit(tlayout.clone(), twords, target, &tstatement, &mut t0).map_err(DeferredError::TableSlab)?;
    let root = table.commitment().root;
    times.table_commit_ms = clock.ms();

    let mut mains = Vec::with_capacity(steps.len());
    let mut table_claims = Vec::new();
    for (s, (&(c, pub_io, witness), ranges)) in steps.iter().zip(&pl.ranges).enumerate() {
        let clock = Stopwatch::start();
        let mp = main_plan(c, pub_io, ranges).map_err(|e| DeferredError::Step(s, e))?;
        let plan = &mp.plan;
        let statement = main_statement(c, pub_io, context, &root, s, steps.len());
        let mut data = c.fill_table_words(plan, witness, &statement, rng);
        let lanes: Vec<Vec<u64>> = mp.blocks.iter().map(|b| b.lanes(witness)).collect();
        for (b, lanes) in mp.blocks.iter().zip(&lanes) {
            let start = plan.layout.word_range(b.seg).start;
            let ports = b.ports();
            for (n, &v) in lanes.iter().enumerate() {
                let bit = b.port_bit(n / ports, n % ports);
                data[start + bit / 64] |= v << (bit % 64);
            }
        }
        let mut t = BinTranscript::new(MAIN_TRANSCRIPT_TAG);
        let mut prover = SlabProver::commit(plan.layout.clone(), data, target, &statement, &mut t)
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
            }
        }
        let wiring = prover.run(&plan.wiring, rng, &mut t).map_err(step_err(s, SlabCircuitError::Wiring))?;
        let points = link_points(&mut t, &mp.blocks);
        let link: Vec<BinExt> = mp
            .blocks
            .iter()
            .zip(&lanes)
            .zip(&points)
            .flat_map(|((b, lanes), (tau, r))| link_values(b, lanes, tau, r))
            .collect();
        t.absorb_ext(LABEL_LINK_VALUES, &link);
        let (on_main, on_table) = link_claims(&plan.layout, &tlayout, &pl, &mp.blocks, &points, &link);
        prover.push_claims(on_main, &mut t).map_err(|e| DeferredError::MainSlab(s, e))?;
        let opening = prover.open(&mut t).map_err(|e| DeferredError::MainSlab(s, SlabError::Pcs(e)))?;
        table_claims.extend(on_table);
        mains.push(DeferredMainProof { word, muls, shouts, calls, wiring, link, opening });
        times.mains_ms.push(clock.ms());
    }

    let clock = Stopwatch::start();
    let mut arx = Vec::with_capacity(pl.programs.len());
    for (p, (prog, &size)) in pl.programs.iter().zip(&pl.sizes).enumerate() {
        let co = ArxCo::new(prog, SegId(p), size).map_err(|e| DeferredError::Table(p, e))?;
        arx.push(table.run(&co, rng, &mut t0).map_err(table_err(p))?);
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
    proof: &DeferredBlockProof,
) -> Result<DeferredTimes, DeferredError> {
    let mut times = DeferredTimes::default();
    let clock = Stopwatch::start();
    if proof.mains.len() != steps.len() {
        return Err(DeferredError::ProofShape);
    }
    let circuits: Vec<&LoadedSlabCircuit> = steps.iter().map(|s| s.0).collect();
    let pl = place(&circuits);
    if pl.programs.is_empty() {
        return Err(DeferredError::NothingDeferred);
    }
    if proof.table.arx.len() != pl.programs.len() {
        return Err(DeferredError::ProofShape);
    }
    let tlayout = table_layout(&pl)?;
    let mut t0 = BinTranscript::new(TABLE_TRANSCRIPT_TAG);
    let tstatement = table_statement(&circuits, &pl, context);
    let root = proof.table.opening.commitment.root;
    let mut table = SlabVerifier::new(tlayout.clone(), &proof.table.opening.commitment, target, &tstatement, &mut t0)
        .map_err(DeferredError::TableSlab)?;
    times.table_commit_ms = clock.ms();

    let mut table_claims = Vec::new();
    for (s, ((&(c, pub_io), ranges), mp_proof)) in steps.iter().zip(&pl.ranges).zip(&proof.mains).enumerate() {
        let clock = Stopwatch::start();
        let mp = main_plan(c, pub_io, ranges).map_err(|e| DeferredError::Step(s, e))?;
        let plan = &mp.plan;
        let ports: usize = mp.blocks.iter().map(PortBlock::ports).sum();
        if mp_proof.muls.len() != plan.mul_cos.len()
            || mp_proof.shouts.len() != plan.shout_cos.len()
            || mp_proof.calls.len() != plan.call_cos.len()
            || mp_proof.link.len() != ports
        {
            return Err(DeferredError::ProofShape);
        }
        let statement = main_statement(c, pub_io, context, &root, s, steps.len());
        let mut t = BinTranscript::new(MAIN_TRANSCRIPT_TAG);
        let mut v = SlabVerifier::new(plan.layout.clone(), &mp_proof.opening.commitment, target, &statement, &mut t)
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
            }
        }
        v.run(&plan.wiring, &mp_proof.wiring, &mut t).map_err(step_err(s, SlabCircuitError::Wiring))?;
        let points = link_points(&mut t, &mp.blocks);
        t.absorb_ext(LABEL_LINK_VALUES, &mp_proof.link);
        let (on_main, on_table) = link_claims(&plan.layout, &tlayout, &pl, &mp.blocks, &points, &mp_proof.link);
        v.push_claims(on_main, &mut t).map_err(|e| DeferredError::MainSlab(s, e))?;
        v.finish(&mp_proof.opening, &mut t).map_err(|e| DeferredError::MainSlab(s, e.into()))?;
        table_claims.extend(on_table);
        times.mains_ms.push(clock.ms());
    }

    let clock = Stopwatch::start();
    for (p, ((prog, &size), arx)) in pl.programs.iter().zip(&pl.sizes).zip(&proof.table.arx).enumerate() {
        let co = ArxCo::new(prog, SegId(p), size).map_err(|e| DeferredError::Table(p, e))?;
        table.run(&co, arx, &mut t0).map_err(table_err(p))?;
    }
    table.push_claims(table_claims, &mut t0).map_err(DeferredError::TableSlab)?;
    table.finish(&proof.table.opening, &mut t0).map_err(|e| DeferredError::TableSlab(e.into()))?;
    times.table_ms = clock.ms();
    Ok(times)
}
