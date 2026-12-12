//! General Lean-emitted `ProgramBundle` / `WiringSpec` loader and hiding ZK spine prover/verifier.
//!
//! Eliminates hand-transcribed Rust register IDs (`program.rs`) and per-program Rust wiring:
//! any externalized Pancake `ZkvmProgram` compiled by `panzk-zkvm-emit emit-bundle` emits its
//! binary gate rows (`.gates`), lowered XOR-AND circuit (`.xorand`), exact port/RAM/coprocessor
//! wiring specification (`.wiring`), and CakeML Target A Pancake source (`.pnk`).
//!
//! Soundness in Lean (`PanZk.Zkvm.ProgramBundle.wiringSpec_sound` and `wiringSpec_xorand_sound`)
//! proves that satisfied gate/XOR-AND rows + Twist identities + `WiringSpec.Holds` imply the real
//! source Pancake execution (`Events.execAll`) terminates normally with `resultVar = 0`, matching
//! public outputs and final memory.

use std::collections::HashMap;

pub use dsig_binfield::BinZkProfile;
use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::{H0 as SHA256_H0, hash_trace as sha256_hash_trace, pad as sha256_pad, sha256};
use dsig_slab::circuit::CircuitTable;
use dsig_slab::intmul::{
    IntMulCo, IntMulInstance, IntMulMode, IntMulProof, IntMulZkCo, IntMulZkProof, mul_u64_to_u128,
};
use dsig_slab::twist::{self, TwistCo, TwistZkCo};
use dsig_slab::word_ops::{WordAndCo, WordAndProof, WordAndZkCo, WordAndZkProof, WordSystem};
use dsig_slab::wiring::{Wiring, WiringProof, WiringZk, WiringZkProof};
use dsig_slab::zk::{ZkCoProver, ZkOpening, ZkSlabProver, ZkSlabVerifier};
use dsig_slab::{Bits, Layout, SlabOpening, SlabProver, SlabVerifier};
use dsig_twist::{ColumnId, Cycle, Init, TwistProof, TwistWitness, ZkTwistProof};
use panzk_xorand::blake3::{
    CHUNK_END, CHUNK_START, IV as BLAKE3_IV, ROOT, blake3_block_len_wire, blake3_compress,
    blake3_counter_wire, blake3_cv_wire, blake3_flags_wire, blake3_hash_trace, blake3_inputs,
};
use panzk_xorand::zk::{XorAndZkCo, XorAndZkProof};
use panzk_xorand::{
    Circuit as XorAndCircuit, XorAndCo, XorAndProof, sha256 as sha256_circuit, sha256_block_wire,
    sha256_hin_wire, sha256_inputs_words,
};

use crate::program::ZK_LOG_CYCLES;
use crate::simd_jit::CompiledWordWitness;
use crate::{le_words, lowering_mismatch};

const PROTOCOL_PLAIN: &[u8] = b"panzk-zkvm/bundle/plain/v1";
const PROTOCOL_ZK: &[u8] = b"panzk-zkvm/bundle/zk/v1";
/// The label under which the hiding bundle prover binds its generator to what it proves.
const PROVER_RNG_ZK: &[u8] = b"panzk-zkvm/bundle/zk/prover-rng/v1";
const TARGET: BinTarget = BinTarget::Qrom128;

/// Errors from parsing, executing, proving, or verifying a general Lean-emitted `ProgramBundle`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BundleError {
    Parse(String),
    Artifact(String),
    Statement(String),
    WitnessMismatch(String),
    OutOfBoundsAddress { cycle: usize, addr: u64, base: u64, cells: usize },
    Prove(String),
    Rejected { coprocessor: String, reason: String },
    Opening(String),
}

/// Supported hash coprocessor kinds emitted by `PanZk.Zkvm.ProgramBundle.HashKind`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HashKind {
    Sha256 { in_bytes: usize },
    Blake3 { in_bytes: usize },
}

impl HashKind {
    pub fn in_bytes(self) -> usize {
        match self {
            HashKind::Sha256 { in_bytes } | HashKind::Blake3 { in_bytes } => in_bytes,
        }
    }

    pub fn in_words(self) -> usize {
        self.in_bytes().div_ceil(8)
    }

    pub fn out_words(self) -> usize {
        4
    }

    pub fn blocks(self) -> usize {
        match self {
            HashKind::Sha256 { in_bytes } => (in_bytes + 9).div_ceil(64),
            HashKind::Blake3 { in_bytes } => {
                if in_bytes == 0 {
                    1
                } else {
                    in_bytes.div_ceil(64)
                }
            }
        }
    }
}

/// Named register in a program's public or secret interface.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NamedVar {
    pub idx: usize,
    pub name: String,
}

/// One Twist RAM cycle emitted by `PanZk.Zkvm.ProgramBundle.RamCycleKind`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RamCycleKind {
    Input { cell: usize },
    Load { req_var: usize, resp_var: usize },
    Store { req_var: usize, val_var: usize },
    CallRead { call_idx: usize, word_idx: usize, req_var: usize },
    CallWrite { call_idx: usize, word_idx: usize, req_var: usize },
}

/// One hash coprocessor call emitted by `PanZk.Zkvm.ProgramBundle.HashCallSpec`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HashCallSpec {
    pub call_idx: usize,
    pub kind: HashKind,
    pub read_cycle_start: usize,
    pub in_words: usize,
    pub write_cycle_start: usize,
    pub out_words: usize,
}

/// Lean-emitted wiring specification parsed from `<name>.wiring`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WiringSpec {
    pub name: String,
    pub nvars: usize,
    pub io_words: usize,
    pub base_var: usize,
    pub result_var: usize,
    pub clock_port: usize,
    pub ok_port: usize,
    pub init_clock: u64,
    pub input_cells: usize,
    pub cells_used: usize,
    pub log_cells: usize,
    pub pub_inputs: Vec<NamedVar>,
    pub sec_inputs: Vec<NamedVar>,
    pub pub_outputs: Vec<NamedVar>,
    pub zero_inputs: Vec<usize>,
    pub ram_cycles: Vec<RamCycleKind>,
    pub hash_calls: Vec<HashCallSpec>,
}

impl WiringSpec {
    pub fn cells(&self) -> usize {
        1usize << self.log_cells
    }

    pub fn log_cycles(&self, min_log_cycles: usize) -> usize {
        let min_pow = self.ram_cycles.len().max(2).next_power_of_two().trailing_zeros() as usize;
        min_pow.max(min_log_cycles)
    }

    pub fn cycles(&self, min_log_cycles: usize) -> usize {
        1usize << self.log_cycles(min_log_cycles)
    }

    /// Parse the text emitted by `PanZk.Zkvm.ProgramSexp.renderWiringSpec`.
    pub fn parse(text: &str) -> Result<Self, BundleError> {
        let err = |msg: String| BundleError::Parse(msg);
        let mut lines = text.lines().map(str::trim).filter(|l| !l.is_empty());
        match lines.next() {
            Some("wiring-spec v1") => {}
            other => return Err(err(format!("expected 'wiring-spec v1' header, got {other:?}"))),
        }
        let name = match lines.next().map(|l| l.split_whitespace().collect::<Vec<_>>()) {
            Some(ref parts) if parts.len() == 2 && parts[0] == "name" => parts[1].to_owned(),
            other => return Err(err(format!("expected 'name <id>', got {other:?}"))),
        };
        let layout_line = lines.next().ok_or_else(|| err("missing layout line".into()))?;
        let lp: Vec<&str> = layout_line.split_whitespace().collect();
        if lp.len() != 11 || lp[0] != "layout" {
            return Err(err(format!("malformed layout line: {layout_line}")));
        }
        let parse_usize = |s: &str, what: &str| {
            s.parse::<usize>().map_err(|_| err(format!("invalid {what}: {s}")))
        };
        let nvars = parse_usize(lp[1], "nvars")?;
        let io_words = parse_usize(lp[2], "io_words")?;
        let base_var = parse_usize(lp[3], "base_var")?;
        let result_var = parse_usize(lp[4], "result_var")?;
        let clock_port = parse_usize(lp[5], "clock_port")?;
        let ok_port = parse_usize(lp[6], "ok_port")?;
        let init_clock = lp[7].parse::<u64>().map_err(|_| err(format!("invalid init_clock: {}", lp[7])))?;
        let input_cells = parse_usize(lp[8], "input_cells")?;
        let cells_used = parse_usize(lp[9], "cells_used")?;
        let log_cells = parse_usize(lp[10], "log_cells")?;

        if io_words != nvars + 2 || clock_port != nvars || ok_port != nvars + 1 {
            return Err(err("inconsistent nvars/io_words/clock_port/ok_port".into()));
        }
        if base_var >= nvars || result_var >= nvars || log_cells == 0 || log_cells >= 61 {
            return Err(err("out-of-range base_var/result_var/log_cells".into()));
        }
        if input_cells > cells_used || cells_used >= (1usize << log_cells) {
            return Err(err("cells_used/input_cells out of 2^log_cells range".into()));
        }

        let mut pub_inputs = Vec::new();
        let mut sec_inputs = Vec::new();
        let mut pub_outputs = Vec::new();
        let mut zero_inputs = Vec::new();
        let mut hash_calls = Vec::new();
        let mut ram_cycles = Vec::new();

        for line in lines {
            let parts: Vec<&str> = line.split_whitespace().collect();
            match parts.as_slice() {
                ["pub-in", idx, vname] => {
                    let idx = parse_usize(idx, "pub-in idx")?;
                    if idx >= nvars {
                        return Err(err(format!("pub-in idx {idx} >= nvars {nvars}")));
                    }
                    pub_inputs.push(NamedVar { idx, name: (*vname).to_owned() });
                }
                ["sec-in", idx, vname] => {
                    let idx = parse_usize(idx, "sec-in idx")?;
                    if idx >= nvars {
                        return Err(err(format!("sec-in idx {idx} >= nvars {nvars}")));
                    }
                    sec_inputs.push(NamedVar { idx, name: (*vname).to_owned() });
                }
                ["pub-out", idx, vname] => {
                    let idx = parse_usize(idx, "pub-out idx")?;
                    if idx >= nvars {
                        return Err(err(format!("pub-out idx {idx} >= nvars {nvars}")));
                    }
                    pub_outputs.push(NamedVar { idx, name: (*vname).to_owned() });
                }
                ["zero-in", rest @ ..] => {
                    for &tok in rest {
                        let v = parse_usize(tok, "zero-in var")?;
                        if v >= nvars {
                            return Err(err(format!("zero-in var {v} >= nvars {nvars}")));
                        }
                        zero_inputs.push(v);
                    }
                }
                ["hash-call", cid, kind_s, in_b, r_start, in_w, w_start, out_w] => {
                    let call_idx = parse_usize(cid, "call_idx")?;
                    let in_bytes = parse_usize(in_b, "in_bytes")?;
                    let kind = match *kind_s {
                        "sha256" => HashKind::Sha256 { in_bytes },
                        "blake3" => {
                            if in_bytes > 1024 {
                                return Err(err(format!("blake3 single-chunk limit 1024B exceeded: {in_bytes}")));
                            }
                            HashKind::Blake3 { in_bytes }
                        }
                        other => return Err(err(format!("unknown hash kind: {other}"))),
                    };
                    let read_cycle_start = parse_usize(r_start, "read_cycle_start")?;
                    let in_words = parse_usize(in_w, "in_words")?;
                    let write_cycle_start = parse_usize(w_start, "write_cycle_start")?;
                    let out_words = parse_usize(out_w, "out_words")?;
                    if in_words != kind.in_words() || out_words != kind.out_words() {
                        return Err(err(format!("hash-call {call_idx} word count mismatch")));
                    }
                    hash_calls.push(HashCallSpec {
                        call_idx,
                        kind,
                        read_cycle_start,
                        in_words,
                        write_cycle_start,
                        out_words,
                    });
                }
                ["ram", "input", cell] => {
                    let cell = parse_usize(cell, "input cell")?;
                    if cell >= (1usize << log_cells) {
                        return Err(err(format!("input cell {cell} >= 2^log_cells")));
                    }
                    ram_cycles.push(RamCycleKind::Input { cell });
                }
                ["ram", "load", req, resp] => {
                    let req_var = parse_usize(req, "load req_var")?;
                    let resp_var = parse_usize(resp, "load resp_var")?;
                    if req_var >= nvars || resp_var >= nvars {
                        return Err(err("load var >= nvars".into()));
                    }
                    ram_cycles.push(RamCycleKind::Load { req_var, resp_var });
                }
                ["ram", "store", req, val] => {
                    let req_var = parse_usize(req, "store req_var")?;
                    let val_var = parse_usize(val, "store val_var")?;
                    if req_var >= nvars || val_var >= nvars {
                        return Err(err("store var >= nvars".into()));
                    }
                    ram_cycles.push(RamCycleKind::Store { req_var, val_var });
                }
                ["ram", "call-read", cid, wid, req] => {
                    let call_idx = parse_usize(cid, "call-read call_idx")?;
                    let word_idx = parse_usize(wid, "call-read word_idx")?;
                    let req_var = parse_usize(req, "call-read req_var")?;
                    if req_var >= nvars {
                        return Err(err("call-read req_var >= nvars".into()));
                    }
                    ram_cycles.push(RamCycleKind::CallRead { call_idx, word_idx, req_var });
                }
                ["ram", "call-write", cid, wid, req] => {
                    let call_idx = parse_usize(cid, "call-write call_idx")?;
                    let word_idx = parse_usize(wid, "call-write word_idx")?;
                    let req_var = parse_usize(req, "call-write req_var")?;
                    if req_var >= nvars {
                        return Err(err("call-write req_var >= nvars".into()));
                    }
                    ram_cycles.push(RamCycleKind::CallWrite { call_idx, word_idx, req_var });
                }
                _ => return Err(err(format!("unrecognized wiring-spec line: {line}"))),
            }
        }

        for (i, hc) in hash_calls.iter().enumerate() {
            if hc.call_idx != i {
                return Err(err(format!("non-sequential hash-call index: expected {i}, got {}", hc.call_idx)));
            }
            if hc.read_cycle_start + hc.in_words > ram_cycles.len()
                || hc.write_cycle_start + hc.out_words > ram_cycles.len()
            {
                return Err(err(format!("hash-call {i} cycle range out of bounds")));
            }
        }

        Ok(Self {
            name,
            nvars,
            io_words,
            base_var,
            result_var,
            clock_port,
            ok_port,
            init_clock,
            input_cells,
            cells_used,
            log_cells,
            pub_inputs,
            sec_inputs,
            pub_outputs,
            zero_inputs,
            ram_cycles,
            hash_calls,
        })
    }
}

/// Public statement for any [`CompiledZkvmProgram`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProgramStatement {
    /// Base address of cell 0; must be a multiple of `8 * 2^log_cells`.
    pub base: u64,
    /// Values for `spec.pub_inputs`, in order.
    pub pub_inputs: Vec<u64>,
    /// Values for `spec.pub_outputs`, in order.
    pub pub_outputs: Vec<u64>,
}

/// Secret witness for any [`CompiledZkvmProgram`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProgramWitness {
    /// Initial secret memory cells `0 .. spec.input_cells`.
    pub init_mem: Vec<u64>,
    /// Secret input register values matching `spec.sec_inputs`, in order.
    pub sec_inputs: Vec<u64>,
}

/// One coprocessor block's evaluated wire vector (for filling its spine segment).
#[derive(Clone, Debug)]
pub struct BlockWires {
    pub seg_name: String,
    pub wires: Vec<bool>,
}

/// Complete native execution trace of a [`CompiledZkvmProgram`] on `(stmt, wit)`.
#[derive(Clone, Debug)]
pub struct ProgramExecution {
    pub input_words: Vec<u64>,
    pub wires: Vec<bool>,
    pub output_words: Vec<u64>,
    pub trace: TwistWitness,
    pub final_mem: Vec<u64>,
    pub hash_blocks: Vec<BlockWires>,
    pub result_word: u64,
    pub ok_word: u64,
}

enum BundleRam {
    Plain(TwistCo),
    Zk(TwistZkCo),
}

impl BundleRam {
    fn params(&self) -> &dsig_twist::TwistParams {
        match self {
            BundleRam::Plain(co) => &co.params,
            BundleRam::Zk(co) => &co.params,
        }
    }

    fn init(&self) -> &Init {
        match self {
            BundleRam::Plain(co) => &co.init,
            BundleRam::Zk(co) => &co.init,
        }
    }

    fn position(&self, layout: &Layout, column: ColumnId, cycle: usize, bit: usize) -> usize {
        match self {
            BundleRam::Plain(co) => co.position(layout, column, cycle, bit),
            BundleRam::Zk(co) => co.position(layout, column, cycle, bit, false),
        }
    }
}

/// Plain-spine proof of a general [`CompiledZkvmProgram`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BundleProof {
    pub opening: SlabOpening,
    pub prog: XorAndProof,
    pub hash_blocks: Vec<XorAndProof>,
    pub ram: TwistProof,
    pub wiring: WiringProof,
}

impl BundleProof {
    pub fn byte_len(&self) -> usize {
        self.opening.byte_len()
            + self.prog.byte_len()
            + self.hash_blocks.iter().map(XorAndProof::byte_len).sum::<usize>()
            + self.ram.to_bytes().len()
            + self.wiring.byte_len()
    }
}

/// Zero-knowledge hiding-spine proof of a general [`CompiledZkvmProgram`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkBundleProof {
    pub opening: ZkOpening,
    pub prog: XorAndZkProof,
    pub hash_blocks: Vec<XorAndZkProof>,
    pub ram: ZkTwistProof,
    pub wiring: WiringZkProof,
}

fn zk_twist_bytes(p: &ZkTwistProof) -> usize {
    let e = dsig_binfield::BIN_EXT_BYTES;
    p.first.byte_len()
        + p.second.byte_len()
        + p.lanes.byte_len()
        + e * (p.ra_evals.len() + p.wa_evals.len() + 3 + 1 + p.wa_evals2.len() + 1 + p.lane_evals.len())
}

impl ZkBundleProof {
    /// `(total, [opening, prog, hash_blocks, ram, wiring])` in bytes.
    pub fn byte_len(&self) -> (usize, [usize; 5]) {
        let parts = [
            self.opening.byte_len(),
            self.prog.byte_len(),
            self.hash_blocks.iter().map(XorAndZkProof::byte_len).sum(),
            zk_twist_bytes(&self.ram),
            self.wiring.byte_len(),
        ];
        (parts.iter().sum(), parts)
    }
}

/// Descriptor for one hash compression block segment on the spine.
#[derive(Clone, Debug)]
struct HashBlockSeg {
    seg_name: String,
    kind: HashKind,
}

/// General compiled semantic zkVM program loaded strictly from Lean-emitted `(wiring, gates, xorand)`.
pub struct CompiledZkvmProgram {
    spec: WiringSpec,
    gates: CircuitTable,
    lowered: XorAndCircuit,
    hash_segs: Vec<HashBlockSeg>,
    layout: Layout,
    ram: BundleRam,
    min_log_cycles: usize,
    zk: bool,
}

fn hash_seg_name(call_idx: usize, block_idx: usize) -> String {
    format!("hc{call_idx}_b{block_idx}")
}

fn block_circuit(kind: HashKind) -> &'static XorAndCircuit {
    match kind {
        HashKind::Sha256 { .. } => sha256_circuit(),
        HashKind::Blake3 { .. } => blake3_compress(),
    }
}

fn words_to_bytes(words: &[u64], n_bytes: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(words.len() * 8);
    for &w in words {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out.truncate(n_bytes);
    out
}

impl CompiledZkvmProgram {
    /// Load a general plain-spine zkVM program from Lean-emitted `wiring`, `gates`, and `xorand`.
    pub fn new(wiring_text: &str, gates_text: &str, xorand_text: &str) -> Result<Self, BundleError> {
        Self::build(wiring_text, gates_text, xorand_text, false)
    }

    /// Load a general zero-knowledge hiding-spine zkVM program from Lean-emitted `wiring`, `gates`, and `xorand`.
    pub fn new_zk(wiring_text: &str, gates_text: &str, xorand_text: &str) -> Result<Self, BundleError> {
        Self::build(wiring_text, gates_text, xorand_text, true)
    }

    /// Embedded Lean-emitted `slice_k4` bundle (`"panzkv01"` 32B SHA-256).
    pub fn embedded_slice_k4(zk: bool) -> Result<Self, BundleError> {
        Self::build(
            include_str!("../artifacts/bundles/slice_k4.wiring"),
            include_str!("../artifacts/bundles/slice_k4.gates"),
            include_str!("../artifacts/bundles/slice_k4.xorand"),
            zk,
        )
    }

    /// Embedded Lean-emitted `kv_commit_blake3` bundle (dynamic KV lookup + `ite` + dynamic store + dual `@blake3`).
    pub fn embedded_kv_commit_blake3(zk: bool) -> Result<Self, BundleError> {
        Self::build(
            include_str!("../artifacts/bundles/kv_commit_blake3.wiring"),
            include_str!("../artifacts/bundles/kv_commit_blake3.gates"),
            include_str!("../artifacts/bundles/kv_commit_blake3.xorand"),
            zk,
        )
    }

    /// Embedded Lean-emitted `merkle_update_sha256` bundle (branchless swap + 18 stores + overflow check + dual 2-block `@sha256`).
    pub fn embedded_merkle_update_sha256(zk: bool) -> Result<Self, BundleError> {
        Self::build(
            include_str!("../artifacts/bundles/merkle_update_sha256.wiring"),
            include_str!("../artifacts/bundles/merkle_update_sha256.gates"),
            include_str!("../artifacts/bundles/merkle_update_sha256.xorand"),
            zk,
        )
    }

    fn build(wiring_text: &str, gates_text: &str, xorand_text: &str, zk: bool) -> Result<Self, BundleError> {
        let art_err = |msg: String| BundleError::Artifact(msg);
        let spec = WiringSpec::parse(wiring_text)?;
        let gates = CircuitTable::parse(gates_text).map_err(|e| art_err(format!("{e:?}")))?;
        let expected_io_bits = 64 * spec.io_words;
        if gates.inputs() != expected_io_bits || gates.outputs() != expected_io_bits {
            return Err(art_err(format!(
                "gate table interface ({}, {}) does not match WiringSpec io_words={} ({expected_io_bits} bits)",
                gates.inputs(),
                gates.outputs(),
                spec.io_words
            )));
        }
        let lowered = XorAndCircuit::parse(xorand_text).map_err(|e| art_err(format!("{e:?}")))?;
        if lowered.inputs() != gates.inputs() || lowered.wires() != gates.rows().len() {
            return Err(art_err("lowered XOR-AND table does not match gate table wire count".into()));
        }
        if let Some(r) = lowering_mismatch(&gates, &lowered) {
            return Err(art_err(format!("lowered XOR-AND row {r} mismatches gate row {r}")));
        }

        let mut hash_segs = Vec::new();
        for hc in &spec.hash_calls {
            let c = block_circuit(hc.kind);
            if (0..256).any(|j| c.output_wire(j).is_none()) {
                return Err(art_err("hash coprocessor circuit output bit is not a single wire".into()));
            }
            for b in 0..hc.kind.blocks() {
                hash_segs.push(HashBlockSeg { seg_name: hash_seg_name(hc.call_idx, b), kind: hc.kind });
            }
        }

        let min_log_cycles = if zk { ZK_LOG_CYCLES } else { 0 };
        let log_cycles = spec.log_cycles(min_log_cycles);
        let params = twist::params(spec.log_cells, log_cycles).map_err(|e| art_err(format!("{e:?}")))?;
        let ram_segments = if zk { twist::zk_segments(&params) } else { twist::segments(&params) };
        let ram_names: Vec<(String, usize)> = ram_segments.iter().map(|(s, v)| (format!("ram/{s}"), *v)).collect();

        let xa_vars = |c: &XorAndCircuit| {
            if zk {
                XorAndZkCo::segment_vars(c)
            } else {
                c.segment_vars()
            }
        };

        let mut seg_specs: Vec<(String, usize)> = vec![("prog".into(), xa_vars(&lowered))];
        for hs in &hash_segs {
            seg_specs.push((hs.seg_name.clone(), xa_vars(block_circuit(hs.kind))));
        }
        seg_specs.extend(ram_names);

        let spec_refs: Vec<(&str, usize)> = seg_specs.iter().map(|(n, v)| (n.as_str(), *v)).collect();
        let layout = Layout::new(&spec_refs).map_err(|e| art_err(format!("{e:?}")))?;
        let ram = if zk {
            BundleRam::Zk(TwistZkCo::new(&layout, "ram", params, Init::Zero).map_err(|e| art_err(format!("{e:?}")))?)
        } else {
            BundleRam::Plain(TwistCo::new(&layout, "ram", params, Init::Zero).map_err(|e| art_err(format!("{e:?}")))?)
        };

        Ok(Self { spec, gates, lowered, hash_segs, layout, ram, min_log_cycles, zk })
    }

    pub fn spec(&self) -> &WiringSpec {
        &self.spec
    }

    pub fn layout(&self) -> &Layout {
        &self.layout
    }

    pub fn is_zero_knowledge(&self) -> bool {
        self.zk
    }

    pub fn gates(&self) -> usize {
        self.gates.rows().len()
    }

    pub fn hash_block_count(&self) -> usize {
        self.hash_segs.len()
    }

    fn seg_position(&self, name: &str, idx: usize) -> usize {
        self.layout.position(self.layout.id(name).expect("segment in layout"), idx)
    }

    pub fn prog_wire_position(&self, wire: usize) -> usize {
        assert!(wire < self.lowered.wires(), "wire index in bounds");
        self.seg_position("prog", wire)
    }

    fn input_bit(&self, word: usize, bit: usize) -> usize {
        self.prog_wire_position(64 * word + bit)
    }

    fn output_bit(&self, word: usize, bit: usize) -> usize {
        let first = self.gates() - 64 * self.spec.io_words;
        self.prog_wire_position(first + 64 * word + bit)
    }

    pub fn ram_bit(&self, column: ColumnId, cycle: usize, bit: usize) -> usize {
        self.ram.position(&self.layout, column, cycle, bit)
    }

    pub fn hash_wire_position(&self, call_idx: usize, block_idx: usize, wire: usize) -> usize {
        self.seg_position(&hash_seg_name(call_idx, block_idx), wire)
    }

    fn check_statement(&self, stmt: &ProgramStatement) -> Result<(), BundleError> {
        let mem_bytes = 8u64 * (self.spec.cells() as u64);
        if !stmt.base.is_multiple_of(mem_bytes) {
            return Err(BundleError::Statement(format!(
                "base {:#x} is not a multiple of memory window size {mem_bytes}",
                stmt.base
            )));
        }
        if stmt.base.checked_add(mem_bytes).is_none() {
            return Err(BundleError::Statement("base + memory window overflows u64".into()));
        }
        if stmt.pub_inputs.len() != self.spec.pub_inputs.len() {
            return Err(BundleError::Statement(format!(
                "expected {} pub_inputs, got {}",
                self.spec.pub_inputs.len(),
                stmt.pub_inputs.len()
            )));
        }
        if stmt.pub_outputs.len() != self.spec.pub_outputs.len() {
            return Err(BundleError::Statement(format!(
                "expected {} pub_outputs, got {}",
                self.spec.pub_outputs.len(),
                stmt.pub_outputs.len()
            )));
        }
        Ok(())
    }

    fn statement_bytes(&self, stmt: &ProgramStatement) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&(self.spec.name.len() as u64).to_le_bytes());
        out.extend_from_slice(self.spec.name.as_bytes());
        out.extend_from_slice(&stmt.base.to_le_bytes());
        out.extend_from_slice(&(stmt.pub_inputs.len() as u64).to_le_bytes());
        for &v in &stmt.pub_inputs {
            out.extend_from_slice(&v.to_le_bytes());
        }
        out.extend_from_slice(&(stmt.pub_outputs.len() as u64).to_le_bytes());
        for &v in &stmt.pub_outputs {
            out.extend_from_slice(&v.to_le_bytes());
        }
        out
    }

    /// Build the exact `Wiring` directly from the Lean-emitted [`WiringSpec`] (`WiringSpec.Holds`).
    pub fn wiring(&self, stmt: &ProgramStatement) -> Result<Wiring, BundleError> {
        self.check_statement(stmt)?;
        let sp = &self.spec;
        let log_cells = sp.log_cells;
        let total_cycles = sp.cycles(self.min_log_cycles);
        let mut w = Wiring::default();

        // 1. Program input state pins (base, pub_inputs, zero_inputs, clock, ok).
        w.fix_word(self.input_bit(sp.base_var, 0), stmt.base, 64);
        for (nv, &val) in sp.pub_inputs.iter().zip(&stmt.pub_inputs) {
            w.fix_word(self.input_bit(nv.idx, 0), val, 64);
        }
        for &v in &sp.zero_inputs {
            w.fix_word(self.input_bit(v, 0), 0, 64);
        }
        w.fix_word(self.input_bit(sp.clock_port, 0), sp.init_clock, 64);
        w.fix_word(self.input_bit(sp.ok_port, 0), 1, 64);

        // 2. Program output state pins (result = 0, ok = 1, pub_outputs).
        w.fix_word(self.output_bit(sp.result_var, 0), 0, 64);
        w.fix_word(self.output_bit(sp.ok_port, 0), 1, 64);
        for (nv, &val) in sp.pub_outputs.iter().zip(&stmt.pub_outputs) {
            w.fix_word(self.output_bit(nv.idx, 0), val, 64);
        }

        // Helper: wire output request address `req_var` to Twist `Wa(cycle)` + alignment + base.
        let wire_req_addr = |w: &mut Wiring, req_var: usize, cycle: usize| {
            let p = self.output_bit(req_var, 0);
            w.fix_word(p, 0, 3);
            w.fix_word(p + 3 + log_cells, stmt.base >> (3 + log_cells), 64 - 3 - log_cells);
            for i in 0..log_cells {
                w.equal(p + 3 + i, self.ram_bit(ColumnId::Wa(i), cycle, 0));
            }
        };
        let wire_read_only = |w: &mut Wiring, cycle: usize| {
            for i in 0..log_cells {
                w.equal(self.ram_bit(ColumnId::Ra(i), cycle, 0), self.ram_bit(ColumnId::Wa(i), cycle, 0));
            }
            w.equal_run(self.ram_bit(ColumnId::Rv, cycle, 0), self.ram_bit(ColumnId::Wv, cycle, 0), 64);
        };

        // 3. Twist RAM cycle wiring (exact schedule from `spec.ram_cycles`, padded with idle cycles).
        for cycle in 0..total_cycles {
            match sp.ram_cycles.get(cycle).copied() {
                Some(RamCycleKind::Input { cell }) => {
                    for i in 0..log_cells {
                        w.fix(self.ram_bit(ColumnId::Wa(i), cycle, 0), ((cell >> i) & 1) == 1);
                        w.equal(self.ram_bit(ColumnId::Ra(i), cycle, 0), self.ram_bit(ColumnId::Wa(i), cycle, 0));
                    }
                }
                Some(RamCycleKind::Load { req_var, resp_var }) => {
                    wire_req_addr(&mut w, req_var, cycle);
                    wire_read_only(&mut w, cycle);
                    w.equal_run(self.input_bit(resp_var, 0), self.ram_bit(ColumnId::Rv, cycle, 0), 64);
                }
                Some(RamCycleKind::Store { req_var, val_var }) => {
                    wire_req_addr(&mut w, req_var, cycle);
                    for i in 0..log_cells {
                        w.equal(self.ram_bit(ColumnId::Ra(i), cycle, 0), self.ram_bit(ColumnId::Wa(i), cycle, 0));
                    }
                    w.equal_run(self.ram_bit(ColumnId::Wv, cycle, 0), self.output_bit(val_var, 0), 64);
                }
                Some(RamCycleKind::CallRead { req_var, .. }) => {
                    wire_req_addr(&mut w, req_var, cycle);
                    wire_read_only(&mut w, cycle);
                }
                Some(RamCycleKind::CallWrite { req_var, .. }) => {
                    wire_req_addr(&mut w, req_var, cycle);
                    for i in 0..log_cells {
                        w.equal(self.ram_bit(ColumnId::Ra(i), cycle, 0), self.ram_bit(ColumnId::Wa(i), cycle, 0));
                    }
                }
                None => {
                    // Idle cycle: read-only on unused top cell `2^log_cells - 1`.
                    for i in 0..log_cells {
                        w.fix(self.ram_bit(ColumnId::Ra(i), cycle, 0), true);
                    }
                    wire_read_only(&mut w, cycle);
                }
            }
        }

        // 4. Hash coprocessor wiring (`@sha256` and `@blake3`) from `spec.hash_calls`.
        for hc in &sp.hash_calls {
            match hc.kind {
                HashKind::Sha256 { in_bytes } => {
                    let blocks = hc.kind.blocks();
                    let padded: Vec<u8> = sha256_pad(&vec![0u8; in_bytes]).concat();
                    let sha_c = sha256_circuit();
                    for b in 0..blocks {
                        for t in 0..16 {
                            for j in 0..32 {
                                let p = self.hash_wire_position(hc.call_idx, b, sha256_block_wire(t, j));
                                let d = 64 * b + 4 * t + 3 - j / 8;
                                if d < in_bytes {
                                    w.equal(
                                        p,
                                        self.ram_bit(ColumnId::Rv, hc.read_cycle_start + d / 8, 8 * (d % 8) + (j % 8)),
                                    );
                                } else {
                                    w.fix(p, ((padded[d] >> (j % 8)) & 1) == 1);
                                }
                            }
                        }
                        for (i, &h0) in SHA256_H0.iter().enumerate() {
                            for j in 0..32 {
                                let hin_p = self.hash_wire_position(hc.call_idx, b, sha256_hin_wire(i, j));
                                if b == 0 {
                                    w.fix(hin_p, ((h0 >> j) & 1) == 1);
                                } else {
                                    let prev_out = self.hash_wire_position(
                                        hc.call_idx,
                                        b - 1,
                                        sha_c.output_wire(32 * i + j).expect("sha256 output wire"),
                                    );
                                    w.equal(hin_p, prev_out);
                                }
                                if b + 1 == blocks {
                                    let hout_p = self.hash_wire_position(
                                        hc.call_idx,
                                        b,
                                        sha_c.output_wire(32 * i + j).expect("sha256 output wire"),
                                    );
                                    let d = 4 * i + 3 - j / 8;
                                    w.equal(
                                        hout_p,
                                        self.ram_bit(ColumnId::Wv, hc.write_cycle_start + d / 8, 8 * (d % 8) + (j % 8)),
                                    );
                                }
                            }
                        }
                    }
                }
                HashKind::Blake3 { in_bytes } => {
                    let blocks = hc.kind.blocks();
                    let b3_c = blake3_compress();
                    for b in 0..blocks {
                        let start = 64 * b;
                        let blen = in_bytes.saturating_sub(start).min(64) as u32;
                        let mut flags = 0u32;
                        if b == 0 {
                            flags |= CHUNK_START;
                        }
                        if b + 1 == blocks {
                            flags |= CHUNK_END | ROOT;
                        }
                        // Chaining value `cv[0..8]`
                        for (i, &iv) in BLAKE3_IV.iter().enumerate() {
                            for j in 0..32 {
                                let cv_p = self.hash_wire_position(hc.call_idx, b, blake3_cv_wire(i, j));
                                if b == 0 {
                                    w.fix(cv_p, ((iv >> j) & 1) == 1);
                                } else {
                                    let prev_out = self.hash_wire_position(
                                        hc.call_idx,
                                        b - 1,
                                        b3_c.output_wire(32 * i + j).expect("blake3 output wire"),
                                    );
                                    w.equal(cv_p, prev_out);
                                }
                            }
                        }
                        // Message block bytes (little-endian `256 + 8*off + bit`)
                        for off in 0..64 {
                            let d = start + off;
                            for bit in 0..8 {
                                let p = self.hash_wire_position(hc.call_idx, b, 256 + 8 * off + bit);
                                if d < in_bytes {
                                    w.equal(
                                        p,
                                        self.ram_bit(ColumnId::Rv, hc.read_cycle_start + d / 8, 8 * (d % 8) + bit),
                                    );
                                } else {
                                    w.fix(p, false);
                                }
                            }
                        }
                        // Counter = 0 (64 bits), block_len (32 bits), flags (32 bits)
                        for j in 0..64 {
                            w.fix(self.hash_wire_position(hc.call_idx, b, blake3_counter_wire(j)), false);
                        }
                        for j in 0..32 {
                            w.fix(
                                self.hash_wire_position(hc.call_idx, b, blake3_block_len_wire(j)),
                                ((blen >> j) & 1) == 1,
                            );
                            w.fix(
                                self.hash_wire_position(hc.call_idx, b, blake3_flags_wire(j)),
                                ((flags >> j) & 1) == 1,
                            );
                        }
                        // Final block output digest (32 bytes LE) -> `ram/Wv`
                        if b + 1 == blocks {
                            for d in 0..32 {
                                for bit in 0..8 {
                                    let out_p = self.hash_wire_position(
                                        hc.call_idx,
                                        b,
                                        b3_c.output_wire(8 * d + bit).expect("blake3 output wire"),
                                    );
                                    w.equal(
                                        out_p,
                                        self.ram_bit(ColumnId::Wv, hc.write_cycle_start + d / 8, 8 * (d % 8) + bit),
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }

        Ok(w)
    }

    fn eval_circuit_words(&self, input_words: &[u64]) -> (Vec<bool>, Vec<u64>) {
        assert_eq!(input_words.len(), self.spec.io_words);
        let bits: Vec<bool> = (0..64 * input_words.len())
            .map(|i| ((input_words[i / 64] >> (i % 64)) & 1) == 1)
            .collect();
        let wires = self.lowered.eval(&bits);
        let first = self.gates() - 64 * self.spec.io_words;
        let output_words: Vec<u64> = (0..self.spec.io_words)
            .map(|w| (0..64).fold(0u64, |acc, b| acc | ((wires[first + 64 * w + b] as u64) << b)))
            .collect();
        (wires, output_words)
    }

    fn addr_to_cell(&self, cycle: usize, addr: u64, base: u64) -> Result<usize, BundleError> {
        let cells = self.spec.cells();
        if addr < base || !(addr - base).is_multiple_of(8) {
            return Err(BundleError::OutOfBoundsAddress { cycle, addr, base, cells });
        }
        let cell = ((addr - base) / 8) as usize;
        if cell >= cells {
            return Err(BundleError::OutOfBoundsAddress { cycle, addr, base, cells });
        }
        Ok(cell)
    }

    /// General native witness evaluator driven 100% by the Lean-emitted `WiringSpec` and gate table!
    /// Uses fixed-point convergence over `(eval_circuit, Twist RAM + hash replay)` so arbitrary
    /// dynamic loads, dynamic stores, and chained hash calls work with zero per-program Rust code.
    pub fn evaluate(&self, stmt: &ProgramStatement, wit: &ProgramWitness) -> Result<ProgramExecution, BundleError> {
        self.check_statement(stmt)?;
        let sp = &self.spec;
        if wit.init_mem.len() != sp.input_cells {
            return Err(BundleError::WitnessMismatch(format!(
                "expected {} init_mem cells, got {}",
                sp.input_cells,
                wit.init_mem.len()
            )));
        }
        if wit.sec_inputs.len() != sp.sec_inputs.len() {
            return Err(BundleError::WitnessMismatch(format!(
                "expected {} sec_inputs, got {}",
                sp.sec_inputs.len(),
                wit.sec_inputs.len()
            )));
        }

        let mut input_words = vec![0u64; sp.io_words];
        input_words[sp.base_var] = stmt.base;
        for (nv, &val) in sp.pub_inputs.iter().zip(&stmt.pub_inputs) {
            input_words[nv.idx] = val;
        }
        for (nv, &val) in sp.sec_inputs.iter().zip(&wit.sec_inputs) {
            input_words[nv.idx] = val;
        }
        input_words[sp.clock_port] = sp.init_clock;
        input_words[sp.ok_port] = 1;

        let total_cycles = sp.cycles(self.min_log_cycles);
        let max_iters = 2 + sp.ram_cycles.len();
        let mut last_wires = Vec::new();
        let mut last_outputs = Vec::new();
        let mut last_cycles = Vec::new();
        let mut last_mem = Vec::new();
        let mut last_hash_blocks = Vec::new();

        for _ in 0..max_iters {
            let (wires, output_words) = self.eval_circuit_words(&input_words);
            let mut next_inputs = input_words.clone();
            let mut mem = vec![0u64; sp.cells()];
            let mut cycles = Vec::with_capacity(total_cycles);
            let mut call_in_bufs: HashMap<usize, Vec<u64>> = HashMap::new();
            let mut call_out_bufs: HashMap<usize, Vec<u64>> = HashMap::new();
            let mut hash_blocks = Vec::with_capacity(self.hash_segs.len());

            for cyc_idx in 0..total_cycles {
                match sp.ram_cycles.get(cyc_idx).copied() {
                    Some(RamCycleKind::Input { cell }) => {
                        let wv = wit.init_mem[cell];
                        mem[cell] = wv;
                        cycles.push(Cycle { ra: cell as u32, wa: cell as u32, wv });
                    }
                    Some(RamCycleKind::Load { req_var, resp_var }) => {
                        let cell = self.addr_to_cell(cyc_idx, output_words[req_var], stmt.base)?;
                        let rv = mem[cell];
                        next_inputs[resp_var] = rv;
                        cycles.push(Cycle { ra: cell as u32, wa: cell as u32, wv: rv });
                    }
                    Some(RamCycleKind::Store { req_var, val_var }) => {
                        let cell = self.addr_to_cell(cyc_idx, output_words[req_var], stmt.base)?;
                        let wv = output_words[val_var];
                        mem[cell] = wv;
                        cycles.push(Cycle { ra: cell as u32, wa: cell as u32, wv });
                    }
                    Some(RamCycleKind::CallRead { call_idx, word_idx, req_var }) => {
                        let cell = self.addr_to_cell(cyc_idx, output_words[req_var], stmt.base)?;
                        let rv = mem[cell];
                        cycles.push(Cycle { ra: cell as u32, wa: cell as u32, wv: rv });
                        let hc = sp.hash_calls[call_idx];
                        let buf = call_in_bufs.entry(call_idx).or_insert_with(|| vec![0u64; hc.in_words]);
                        buf[word_idx] = rv;
                        if word_idx + 1 == hc.in_words {
                            let in_bytes = words_to_bytes(buf, hc.kind.in_bytes());
                            match hc.kind {
                                HashKind::Sha256 { .. } => {
                                    let dig = sha256(&in_bytes);
                                    call_out_bufs.insert(call_idx, le_words(&dig));
                                    let cts = sha256_hash_trace(&in_bytes);
                                    let sha_c = sha256_circuit();
                                    for (b, ct) in cts.iter().enumerate() {
                                        let m: [u32; 16] = ct.w[..16].try_into().expect("16 words");
                                        let bw = sha_c.eval(&sha256_inputs_words(&ct.h_in, &m));
                                        hash_blocks.push(BlockWires {
                                            seg_name: hash_seg_name(call_idx, b),
                                            wires: bw,
                                        });
                                    }
                                }
                                HashKind::Blake3 { .. } => {
                                    let (calls, dig) = blake3_hash_trace(&in_bytes);
                                    call_out_bufs.insert(call_idx, le_words(&dig));
                                    let b3_c = blake3_compress();
                                    for (b, cc) in calls.iter().enumerate() {
                                        let bw = b3_c.eval(&blake3_inputs(
                                            &cc.cv,
                                            &cc.block_words,
                                            cc.counter,
                                            cc.block_len,
                                            cc.flags,
                                        ));
                                        hash_blocks.push(BlockWires {
                                            seg_name: hash_seg_name(call_idx, b),
                                            wires: bw,
                                        });
                                    }
                                }
                            }
                        }
                    }
                    Some(RamCycleKind::CallWrite { call_idx, word_idx, req_var }) => {
                        let cell = self.addr_to_cell(cyc_idx, output_words[req_var], stmt.base)?;
                        let wv = call_out_bufs
                            .get(&call_idx)
                            .and_then(|v| v.get(word_idx).copied())
                            .ok_or_else(|| BundleError::Prove(format!("missing output for hash call {call_idx}")))?;
                        mem[cell] = wv;
                        cycles.push(Cycle { ra: cell as u32, wa: cell as u32, wv });
                    }
                    None => {
                        let idle_cell = sp.cells() - 1;
                        let rv = mem[idle_cell];
                        cycles.push(Cycle { ra: idle_cell as u32, wa: idle_cell as u32, wv: rv });
                    }
                }
            }

            let converged = next_inputs == input_words && output_words == last_outputs;
            input_words = next_inputs;
            last_wires = wires;
            last_outputs = output_words;
            last_cycles = cycles;
            last_mem = mem;
            last_hash_blocks = hash_blocks;
            if converged {
                break;
            }
        }

        let (trace, _) = TwistWitness::execute(self.ram.params(), self.ram.init(), &last_cycles)
            .map_err(|e| BundleError::Prove(format!("Twist execute: {e:?}")))?;
        let result_word = last_outputs[sp.result_var];
        let ok_word = last_outputs[sp.ok_port];
        Ok(ProgramExecution {
            input_words,
            wires: last_wires,
            output_words: last_outputs,
            trace,
            final_mem: last_mem,
            hash_blocks: last_hash_blocks,
            result_word,
            ok_word,
        })
    }

    /// Fill a plain-spine committed bit table from an execution.
    pub fn plain_table(&self, exec: &ProgramExecution) -> Result<Vec<u64>, BundleError> {
        let BundleRam::Plain(ram) = &self.ram else {
            return Err(BundleError::Prove("plain_table called on a ZK program".into()));
        };
        let mut words = vec![0u64; self.layout.words()];
        let prog_co = XorAndCo::new(&self.layout, "prog", &self.lowered)
            .map_err(|e| BundleError::Prove(format!("prog: {e:?}")))?;
        prog_co.fill(&self.layout, &exec.wires, &mut words);
        for (hs, bw) in self.hash_segs.iter().zip(&exec.hash_blocks) {
            let co = XorAndCo::new(&self.layout, &hs.seg_name, block_circuit(hs.kind))
                .map_err(|e| BundleError::Prove(format!("{}: {e:?}", hs.seg_name)))?;
            co.fill(&self.layout, &bw.wires, &mut words);
        }
        ram.fill(&self.layout, &exec.trace, &mut words)
            .map_err(|e| BundleError::Prove(format!("ram: {e:?}")))?;
        Ok(words)
    }

    /// Prove on the plain binary spine (`XorAndCo` + `TwistCo` + `Wiring`).
    pub fn prove(
        &self,
        stmt: &ProgramStatement,
        wit: &ProgramWitness,
        seed: [u8; 32],
    ) -> Result<BundleProof, BundleError> {
        let exec = self.evaluate(stmt, wit)?;
        let words = self.plain_table(&exec)?;
        let wiring = self.wiring(stmt)?;
        if !wiring.holds(&Bits { layout: &self.layout, words: &words }) {
            return Err(BundleError::WitnessMismatch(format!(
                "program '{}' rejected witness (result={:#x}, ok={})",
                self.spec.name, exec.result_word, exec.ok_word
            )));
        }
        self.prove_table(stmt, words, &wiring, seed)
    }

    /// Run plain-spine provers on an arbitrary table (allows adversarial tamper tests).
    pub fn prove_table(
        &self,
        stmt: &ProgramStatement,
        words: Vec<u64>,
        wiring: &Wiring,
        seed: [u8; 32],
    ) -> Result<BundleProof, BundleError> {
        self.check_statement(stmt)?;
        let BundleRam::Plain(ram_co) = &self.ram else {
            return Err(BundleError::Prove("prove_table called on a ZK program".into()));
        };
        let fail = |e: String| BundleError::Prove(e);
        let prog_co = XorAndCo::new(&self.layout, "prog", &self.lowered).map_err(|e| fail(format!("{e:?}")))?;
        let mut rng = XofRng::from_seed(seed);
        let mut t = BinTranscript::new(PROTOCOL_PLAIN);
        let mut p = SlabProver::commit(self.layout.clone(), words, TARGET, &self.statement_bytes(stmt), &mut t)
            .map_err(|e| fail(format!("{e:?}")))?;
        let prog = p.run(&prog_co, &mut rng, &mut t).map_err(|e| fail(format!("prog: {e:?}")))?;
        let mut hash_blocks = Vec::with_capacity(self.hash_segs.len());
        for hs in &self.hash_segs {
            let co = XorAndCo::new(&self.layout, &hs.seg_name, block_circuit(hs.kind))
                .map_err(|e| fail(format!("{}: {e:?}", hs.seg_name)))?;
            hash_blocks.push(p.run(&co, &mut rng, &mut t).map_err(|e| fail(format!("{}: {e:?}", hs.seg_name)))?);
        }
        let ram = p.run(ram_co, &mut rng, &mut t).map_err(|e| fail(format!("ram: {e:?}")))?;
        let wiring_proof = p.run(wiring, &mut rng, &mut t).map_err(|e| fail(format!("wiring: {e:?}")))?;
        let opening = p.open(&mut t).map_err(|e| fail(format!("open: {e:?}")))?;
        Ok(BundleProof { opening, prog, hash_blocks, ram, wiring: wiring_proof })
    }

    /// Verify a plain-spine [`BundleProof`].
    pub fn verify(&self, stmt: &ProgramStatement, proof: &BundleProof) -> Result<(), BundleError> {
        self.check_statement(stmt)?;
        let BundleRam::Plain(ram_co) = &self.ram else {
            return Err(BundleError::Statement("verify called on a ZK program".into()));
        };
        if proof.hash_blocks.len() != self.hash_segs.len() {
            return Err(BundleError::Rejected {
                coprocessor: "hash".into(),
                reason: "wrong number of hash block proofs".into(),
            });
        }
        let prog_co = XorAndCo::new(&self.layout, "prog", &self.lowered)
            .map_err(|e| BundleError::Artifact(format!("{e:?}")))?;
        let wiring = self.wiring(stmt)?;
        let mut t = BinTranscript::new(PROTOCOL_PLAIN);
        let mut v = SlabVerifier::new(
            self.layout.clone(),
            &proof.opening.commitment,
            TARGET,
            &self.statement_bytes(stmt),
            &mut t,
        )
        .map_err(|e| BundleError::Opening(format!("{e:?}")))?;
        v.run(&prog_co, &proof.prog, &mut t).map_err(|e| BundleError::Rejected {
            coprocessor: "prog".into(),
            reason: format!("{e:?}"),
        })?;
        for (hs, hp) in self.hash_segs.iter().zip(&proof.hash_blocks) {
            let co = XorAndCo::new(&self.layout, &hs.seg_name, block_circuit(hs.kind))
                .map_err(|e| BundleError::Artifact(format!("{e:?}")))?;
            v.run(&co, hp, &mut t).map_err(|e| BundleError::Rejected {
                coprocessor: hs.seg_name.clone(),
                reason: format!("{e:?}"),
            })?;
        }
        v.run(ram_co, &proof.ram, &mut t).map_err(|e| BundleError::Rejected {
            coprocessor: "ram".into(),
            reason: format!("{e:?}"),
        })?;
        v.run(&wiring, &proof.wiring, &mut t).map_err(|e| BundleError::Rejected {
            coprocessor: "wiring".into(),
            reason: format!("{e:?}"),
        })?;
        v.finish(&proof.opening, &mut t).map_err(|e| BundleError::Opening(format!("{e:?}")))
    }

    fn zk_parts(&self) -> Result<(XorAndZkCo<'_>, Vec<XorAndZkCo<'_>>, &TwistZkCo), BundleError> {
        let fail = |e: String| BundleError::Prove(e);
        let BundleRam::Zk(ram) = &self.ram else {
            return Err(fail("not a zero-knowledge program".into()));
        };
        let prog = XorAndZkCo::new(&self.layout, "prog", &self.lowered).map_err(|e| fail(format!("{e:?}")))?;
        let hash_cos = self
            .hash_segs
            .iter()
            .map(|hs| {
                XorAndZkCo::new(&self.layout, &hs.seg_name, block_circuit(hs.kind))
                    .map_err(|e| fail(format!("{}: {e:?}", hs.seg_name)))
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok((prog, hash_cos, ram))
    }

    fn zk_shapes(&self) -> Result<Vec<Vec<Vec<usize>>>, BundleError> {
        let (prog, hash_cos, ram) = self.zk_parts()?;
        let mut shapes = vec![prog.mask_degrees(&self.layout)];
        shapes.extend(hash_cos.iter().map(|co| co.mask_degrees(&self.layout)));
        shapes.push(ram.mask_degrees(&self.layout));
        shapes.push(ZkCoProver::mask_degrees(&WiringZk(&Wiring::default()), &self.layout));
        Ok(shapes)
    }

    /// The hiding prover's generator: keyed on `seed`, the statement and the witness (the secret
    /// memory and inputs the table is evaluated from), so a seed reused with another witness
    /// draws unrelated blinds, and one seed with one witness gives one proof.
    pub fn zk_prover_rng(&self, stmt: &ProgramStatement, wit: &ProgramWitness, seed: [u8; 32]) -> XofRng {
        XofRng::bound(seed, PROVER_RNG_ZK, &[&self.statement_bytes(stmt)], &[&wit.init_mem, &wit.sec_inputs])
    }

    /// Fill the data half of the hiding ZK table for `exec` with fresh blinding bits from `rng`.
    pub fn zk_table(&self, exec: &ProgramExecution, rng: &mut XofRng) -> Result<Vec<u64>, BundleError> {
        let (prog, hash_cos, ram) = self.zk_parts()?;
        let mut words = vec![0u64; self.layout.words()];
        prog.fill(&self.layout, &exec.wires, &mut words, rng);
        for (co, bw) in hash_cos.iter().zip(&exec.hash_blocks) {
            co.fill(&self.layout, &bw.wires, &mut words, rng);
        }
        ram.fill(&self.layout, &exec.trace, &mut words, rng)
            .map_err(|e| BundleError::Prove(format!("ram: {e:?}")))?;
        Ok(words)
    }

    /// Prove on the zero-knowledge hiding spine (`XorAndZkCo` + `TwistZkCo` + `WiringZk`) under
    /// the default [`BinZkProfile::Everyday80`] profile.
    pub fn zk_prove(
        &self,
        stmt: &ProgramStatement,
        wit: &ProgramWitness,
        seed: [u8; 32],
    ) -> Result<ZkBundleProof, BundleError> {
        self.zk_prove_with_profile(stmt, wit, BinZkProfile::Everyday80, seed)
    }

    /// Prove on the zero-knowledge hiding spine (`XorAndZkCo` + `TwistZkCo` + `WiringZk`) under
    /// `profile` ([`BinZkProfile::Everyday80`] or [`BinZkProfile::Standard128`]).
    pub fn zk_prove_with_profile(
        &self,
        stmt: &ProgramStatement,
        wit: &ProgramWitness,
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<ZkBundleProof, BundleError> {
        let exec = self.evaluate(stmt, wit)?;
        let mut rng = self.zk_prover_rng(stmt, wit, seed);
        let words = self.zk_table(&exec, &mut rng)?;
        let wiring = self.wiring(stmt)?;
        if !wiring.holds(&Bits { layout: &self.layout, words: &words }) {
            return Err(BundleError::WitnessMismatch(format!(
                "program '{}' rejected witness (result={:#x}, ok={})",
                self.spec.name, exec.result_word, exec.ok_word
            )));
        }
        self.zk_prove_table_with_profile(stmt, &words, profile, &mut rng)
    }

    /// Run hiding-spine ZK provers on an arbitrary data half (for adversarial tamper tests) under
    /// the default [`BinZkProfile::Everyday80`] profile.
    pub fn zk_prove_table(
        &self,
        stmt: &ProgramStatement,
        words: &[u64],
        rng: &mut XofRng,
    ) -> Result<ZkBundleProof, BundleError> {
        self.zk_prove_table_with_profile(stmt, words, BinZkProfile::Everyday80, rng)
    }

    /// Run hiding-spine ZK provers on an arbitrary data half under `profile`.
    pub fn zk_prove_table_with_profile(
        &self,
        stmt: &ProgramStatement,
        words: &[u64],
        profile: BinZkProfile,
        rng: &mut XofRng,
    ) -> Result<ZkBundleProof, BundleError> {
        self.check_statement(stmt)?;
        let fail = |e: String| BundleError::Prove(e);
        let (prog, hash_cos, ram) = self.zk_parts()?;
        let wiring = self.wiring(stmt)?;
        let wz = WiringZk(&wiring);
        let shapes = self.zk_shapes()?;
        let mut t = BinTranscript::new(PROTOCOL_ZK);
        let mut p = ZkSlabProver::commit_with_profile(
            self.layout.clone(),
            words,
            &shapes,
            &self.statement_bytes(stmt),
            profile,
            rng,
            &mut t,
        )
        .map_err(|e| fail(format!("{e:?}")))?;
        let prog_proof = p.run(&prog, rng, &mut t).map_err(|e| fail(format!("prog: {e:?}")))?;
        let hash_proofs = hash_cos
            .iter()
            .zip(&self.hash_segs)
            .map(|(co, hs)| p.run(co, rng, &mut t).map_err(|e| fail(format!("{}: {e:?}", hs.seg_name))))
            .collect::<Result<Vec<_>, _>>()?;
        let ram_proof = p.run(ram, rng, &mut t).map_err(|e| fail(format!("ram: {e:?}")))?;
        let wiring_proof = p.run(&wz, rng, &mut t).map_err(|e| fail(format!("wiring: {e:?}")))?;
        let opening = p.open(&mut t).map_err(|e| fail(format!("open: {e:?}")))?;
        Ok(ZkBundleProof {
            opening,
            prog: prog_proof,
            hash_blocks: hash_proofs,
            ram: ram_proof,
            wiring: wiring_proof,
        })
    }

    /// Verify a hiding-spine zero-knowledge [`ZkBundleProof`] under the default
    /// [`BinZkProfile::Everyday80`] profile.
    pub fn zk_verify(&self, stmt: &ProgramStatement, proof: &ZkBundleProof) -> Result<(), BundleError> {
        self.zk_verify_with_profile(stmt, BinZkProfile::Everyday80, proof)
    }

    /// Verify a hiding-spine zero-knowledge [`ZkBundleProof`] strictly enforcing `profile`
    /// (rejecting any profile downgrade or mismatch).
    pub fn zk_verify_with_profile(
        &self,
        stmt: &ProgramStatement,
        profile: BinZkProfile,
        proof: &ZkBundleProof,
    ) -> Result<(), BundleError> {
        self.check_statement(stmt)?;
        if proof.hash_blocks.len() != self.hash_segs.len() {
            return Err(BundleError::Rejected {
                coprocessor: "hash".into(),
                reason: "wrong number of hash block proofs".into(),
            });
        }
        let (prog, hash_cos, ram) = self.zk_parts()?;
        let wiring = self.wiring(stmt)?;
        let wz = WiringZk(&wiring);
        let shapes = self.zk_shapes()?;
        let mut t = BinTranscript::new(PROTOCOL_ZK);
        let mut v = ZkSlabVerifier::new_with_profile(
            self.layout.clone(),
            &shapes,
            &proof.opening,
            &self.statement_bytes(stmt),
            profile,
            &mut t,
        )
        .map_err(|e| BundleError::Opening(format!("{e:?}")))?;
        v.run(&prog, &proof.prog, &mut t).map_err(|e| BundleError::Rejected {
            coprocessor: "prog".into(),
            reason: format!("{e:?}"),
        })?;
        for ((co, hs), hp) in hash_cos.iter().zip(&self.hash_segs).zip(&proof.hash_blocks) {
            v.run(co, hp, &mut t).map_err(|e| BundleError::Rejected {
                coprocessor: hs.seg_name.clone(),
                reason: format!("{e:?}"),
            })?;
        }
        v.run(ram, &proof.ram, &mut t).map_err(|e| BundleError::Rejected {
            coprocessor: "ram".into(),
            reason: format!("{e:?}"),
        })?;
        v.run(&wz, &proof.wiring, &mut t).map_err(|e| BundleError::Rejected {
            coprocessor: "wiring".into(),
            reason: format!("{e:?}"),
        })?;
        v.finish(&proof.opening, &mut t).map_err(|e| BundleError::Opening(format!("{e:?}")))
    }
}


// ------------------------------------------------------------------------------------------------
// Binary `WPRG` 64-bit word bundles (`WordAndCo`/`WordAndZkCo` + `IntMulCo`/`IntMulZkCo`)
// ------------------------------------------------------------------------------------------------

const PROTOCOL_WORD_PLAIN: &[u8] = b"panzk-zkvm/word-bundle/plain/v1";
const PROTOCOL_WORD_ZK: &[u8] = b"panzk-zkvm/word-bundle/zk/v1";
/// The label under which the hiding word-bundle prover binds its generator to what it proves.
const PROVER_RNG_WORD_ZK: &[u8] = b"panzk-zkvm/word-bundle/zk/prover-rng/v1";
const WORD_BUNDLE_PROOF_MAGIC: &[u8; 4] = b"WBP1";

/// Bit offset of operand `a` (`0..130`) inside an `IntMul` 1024-bit instance slot.
pub const INTMUL_OFF_A: usize = 0;
/// Bit offset of operand `b` (`0..130`) inside an `IntMul` 1024-bit instance slot.
pub const INTMUL_OFF_B: usize = 130;
/// Bit offset of product `c` (`0..260`) inside an `IntMul` 1024-bit instance slot.
pub const INTMUL_OFF_C: usize = 260;

/// One 64x64->128 unsigned integer multiplication binding inside a [`WordBundle`].
///
/// Enforces `(lo_word as u128) | ((hi_word as u128) << 64) == (a_word as u128) * (b_word as u128)`
/// via [`IntMulCo`] (transparent) or [`IntMulZkCo`] (hiding ZK), with upper bits `64..130` of
/// `a, b` and `128..260` of `c` pinned to `0` by [`Wiring`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WordMulBinding {
    pub a_word: usize,
    pub b_word: usize,
    pub lo_word: usize,
    pub hi_word: usize,
}

/// Interface and multiplication metadata accompanying a binary `b"WPRG"` [`WordSystem`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordBundleSpec {
    pub name: String,
    pub pub_input_words: Vec<usize>,
    pub sec_input_words: Vec<usize>,
    pub pub_output_words: Vec<usize>,
    pub muls: Vec<WordMulBinding>,
}

/// Public statement for a binary `WPRG` [`WordBundle`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordBundleStatement {
    pub pub_inputs: Vec<u64>,
    pub pub_outputs: Vec<u64>,
}

/// Prover witness for a binary `WPRG` [`WordBundle`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordBundleWitness {
    pub words: Vec<u64>,
    pub muls: Vec<IntMulInstance>,
}

/// Transparent binary-table proof of a [`WordBundle`] over `WordAndCo` (+ optional `IntMulCo`) + `Wiring`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordBundleProof {
    pub opening: SlabOpening,
    pub word: WordAndProof,
    pub intmul: Option<IntMulProof>,
    pub wiring: WiringProof,
}

impl WordBundleProof {
    pub fn byte_len(&self) -> usize {
        self.opening.byte_len()
            + self.word.byte_len()
            + self.intmul.as_ref().map_or(0, IntMulProof::byte_len)
            + self.wiring.byte_len()
    }

    /// Canonical little-endian binary encoding (`b"WBP1"` magic).
    pub fn to_bytes(&self) -> Vec<u8> {
        let opening = self.opening.to_bytes();
        let word = self.word.to_bytes();
        let intmul = self.intmul.as_ref().map(IntMulProof::to_bytes);
        let wiring = self.wiring.to_bytes();
        let mut out = Vec::with_capacity(
            4 + 16 + opening.len() + word.len() + intmul.as_ref().map_or(0, Vec::len) + wiring.len(),
        );
        out.extend_from_slice(WORD_BUNDLE_PROOF_MAGIC);
        let push_blob = |dst: &mut Vec<u8>, b: &[u8]| {
            let len = u32::try_from(b.len()).expect("proof blob fits u32");
            dst.extend_from_slice(&len.to_le_bytes());
            dst.extend_from_slice(b);
        };
        push_blob(&mut out, &opening);
        push_blob(&mut out, &word);
        match intmul {
            None => out.push(0),
            Some(ref b) => {
                out.push(1);
                push_blob(&mut out, b);
            }
        }
        push_blob(&mut out, &wiring);
        out
    }

    /// Decode a canonical [`WordBundleProof`]; returns `None` on bad magic, truncation, or trailing bytes.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let rest = bytes.strip_prefix(WORD_BUNDLE_PROOF_MAGIC.as_slice())?;
        fn take_blob(slice: &[u8]) -> Option<(&[u8], &[u8])> {
            let (len_b, rem) = slice.split_at_checked(4)?;
            let len = u32::from_le_bytes(len_b.try_into().ok()?) as usize;
            rem.split_at_checked(len)
        }
        let (opening_b, rest) = take_blob(rest)?;
        let opening = SlabOpening::from_bytes(opening_b)?;
        let (word_b, rest) = take_blob(rest)?;
        let word = WordAndProof::from_bytes(word_b)?;
        let (&has_mul, rest) = rest.split_first()?;
        let (intmul, rest) = match has_mul {
            0 => (None, rest),
            1 => {
                let (mul_b, rem) = take_blob(rest)?;
                (Some(IntMulProof::from_bytes(mul_b)?), rem)
            }
            _ => return None,
        };
        let (wiring_b, rest) = take_blob(rest)?;
        if !rest.is_empty() {
            return None;
        }
        let wiring = WiringProof::from_bytes(wiring_b)?;
        Some(Self { opening, word, intmul, wiring })
    }
}

/// Zero-knowledge hiding proof of a [`WordBundle`] over `WordAndZkCo` (+ optional `IntMulZkCo`) + `WiringZk`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordBundleZkProof {
    pub opening: ZkOpening,
    pub word: WordAndZkProof,
    pub intmul: Option<IntMulZkProof>,
    pub wiring: WiringZkProof,
}

// Made only by `ZkSlabProver` (`prove_word_bundle_zk*`): its opening and every coprocessor
// proof are the hiding ones.
dsig_slab::impl_hiding_proof!(WordBundleZkProof);

impl WordBundleZkProof {
    /// `(total, [opening, word, intmul, wiring])` in bytes.
    pub fn byte_len(&self) -> (usize, [usize; 4]) {
        let parts = [
            self.opening.byte_len(),
            self.word.byte_len(),
            self.intmul.as_ref().map_or(0, IntMulZkProof::byte_len),
            self.wiring.byte_len(),
        ];
        (parts.iter().sum(), parts)
    }
}

/// A compiled 64-bit word-level program bundle loaded directly from binary `b"WPRG"` bytes.
#[derive(Clone, Debug)]
pub struct WordBundle {
    pub spec: WordBundleSpec,
    pub system: WordSystem,
    /// Optional 1-pass SIMD witness schedule (present when every non-input, non-mul-output word is
    /// straight-line derivable from `WordSystem`).
    jit: Option<CompiledWordWitness>,
}

impl WordBundle {
    /// Load and validate a binary `b"WPRG"` word program together with its [`WordBundleSpec`].
    pub fn from_wprg_bytes(spec: WordBundleSpec, wprg_bytes: &[u8]) -> Result<Self, BundleError> {
        let system = WordSystem::from_bytes(wprg_bytes)
            .map_err(|e| BundleError::Parse(format!("invalid WPRG binary program: {e:?}")))?;
        Self::from_system(spec, system)
    }

    /// Construct a [`WordBundle`] from an already-built [`WordSystem`].
    pub fn from_system(spec: WordBundleSpec, system: WordSystem) -> Result<Self, BundleError> {
        system
            .validate()
            .map_err(|e| BundleError::Artifact(format!("invalid WordSystem: {e:?}")))?;
        let wc = system.word_count;
        if wc == 0 {
            return Err(BundleError::Artifact("WordSystem must have at least 1 word".into()));
        }
        let mut input_seen = std::collections::BTreeSet::new();
        for &w in spec.pub_input_words.iter().chain(&spec.sec_input_words) {
            if w >= wc {
                return Err(BundleError::Artifact(format!("input word {w} >= word_count {wc}")));
            }
            if !input_seen.insert(w) {
                return Err(BundleError::Artifact(format!("duplicate input word {w}")));
            }
        }
        for &w in &spec.pub_output_words {
            if w >= wc {
                return Err(BundleError::Artifact(format!("output word {w} >= word_count {wc}")));
            }
        }
        for (i, m) in spec.muls.iter().enumerate() {
            if m.a_word >= wc || m.b_word >= wc || m.lo_word >= wc || m.hi_word >= wc {
                return Err(BundleError::Artifact(format!("mul binding {i} word index >= word_count {wc}")));
            }
            if m.lo_word == m.hi_word {
                return Err(BundleError::Artifact(format!("mul binding {i} aliases lo_word and hi_word")));
            }
            input_seen.insert(m.lo_word);
            input_seen.insert(m.hi_word);
        }
        let all_base_inputs: Vec<usize> = input_seen.into_iter().collect();
        let jit = CompiledWordWitness::compile(&system, &all_base_inputs).ok();
        Ok(Self { spec, system, jit })
    }

    /// Serialize the underlying [`WordSystem`] into canonical `b"WPRG"` bytes.
    pub fn to_wprg_bytes(&self) -> Vec<u8> {
        self.system.to_bytes()
    }

    /// Access the compiled 1-pass SIMD witness schedule, if available.
    pub fn compiled_witness(&self) -> Option<&CompiledWordWitness> {
        self.jit.as_ref()
    }

    fn intmul_mode(&self, zk: bool) -> Option<IntMulMode> {
        if self.spec.muls.is_empty() {
            return None;
        }
        let min_log = if zk { 2 } else { 0 };
        let log_n = (self.spec.muls.len().next_power_of_two().trailing_zeros() as usize).max(min_log);
        Some(IntMulMode::General { log_n })
    }

    /// Build the transparent spine [`Layout`] for this word bundle.
    pub fn plain_layout(&self) -> Result<Layout, BundleError> {
        let mut specs: Vec<(&str, usize)> = vec![("word", WordAndCo::segment_vars(&self.system))];
        if let Some(mode) = self.intmul_mode(false) {
            specs.push(("intmul", IntMulCo::segment_vars(mode)));
        }
        Layout::new(&specs).map_err(|e| BundleError::Artifact(format!("layout: {e:?}")))
    }

    /// Build the hiding-ZK spine [`Layout`] for this word bundle.
    pub fn zk_layout(&self) -> Result<Layout, BundleError> {
        let mut specs: Vec<(&str, usize)> = vec![("word", self.system.segment_vars())];
        if let Some(mode) = self.intmul_mode(true) {
            specs.push(("intmul", mode.segment_vars()));
        }
        Layout::new(&specs).map_err(|e| BundleError::Artifact(format!("zk layout: {e:?}")))
    }

    fn check_statement(&self, stmt: &WordBundleStatement) -> Result<(), BundleError> {
        if stmt.pub_inputs.len() != self.spec.pub_input_words.len() {
            return Err(BundleError::Statement(format!(
                "expected {} pub_inputs, got {}",
                self.spec.pub_input_words.len(),
                stmt.pub_inputs.len()
            )));
        }
        if stmt.pub_outputs.len() != self.spec.pub_output_words.len() {
            return Err(BundleError::Statement(format!(
                "expected {} pub_outputs, got {}",
                self.spec.pub_output_words.len(),
                stmt.pub_outputs.len()
            )));
        }
        Ok(())
    }

    fn statement_bytes(&self, stmt: &WordBundleStatement) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&(self.spec.name.len() as u64).to_le_bytes());
        out.extend_from_slice(self.spec.name.as_bytes());
        out.extend_from_slice(&(stmt.pub_inputs.len() as u64).to_le_bytes());
        for &v in &stmt.pub_inputs {
            out.extend_from_slice(&v.to_le_bytes());
        }
        out.extend_from_slice(&(stmt.pub_outputs.len() as u64).to_le_bytes());
        for &v in &stmt.pub_outputs {
            out.extend_from_slice(&v.to_le_bytes());
        }
        out
    }

    fn build_wiring(
        &self,
        layout: &Layout,
        stmt: &WordBundleStatement,
        zk: bool,
    ) -> Result<Wiring, BundleError> {
        self.check_statement(stmt)?;
        let mut w = Wiring::default();
        let word_pos = |word_idx: usize, bit_idx: usize| -> usize {
            if zk {
                let co = WordAndZkCo::new(layout, "word", &self.system).expect("word zk seg");
                co.bit_position(layout, word_idx, bit_idx)
            } else {
                let co = WordAndCo::new(layout, "word", &self.system).expect("word seg");
                co.bit_position(layout, word_idx, bit_idx)
            }
        };
        for (&w_idx, &val) in self.spec.pub_input_words.iter().zip(&stmt.pub_inputs) {
            w.fix_word(word_pos(w_idx, 0), val, 64);
        }
        for (&w_idx, &val) in self.spec.pub_output_words.iter().zip(&stmt.pub_outputs) {
            w.fix_word(word_pos(w_idx, 0), val, 64);
        }
        if let Some(mode) = self.intmul_mode(zk) {
            let mul_pos = |slot: usize, off: usize, bit: usize| -> usize {
                if zk {
                    let co = IntMulZkCo::new(layout, "intmul", mode).expect("intmul zk seg");
                    co.bit_position(layout, slot, off, bit)
                } else {
                    let co = IntMulCo::new(layout, "intmul", mode).expect("intmul seg");
                    co.bit_position(layout, slot, off, bit)
                }
            };
            for (slot, m) in self.spec.muls.iter().enumerate() {
                w.equal_run(word_pos(m.a_word, 0), mul_pos(slot, INTMUL_OFF_A, 0), 64);
                w.fix_word(mul_pos(slot, INTMUL_OFF_A, 64), 0, 64);
                w.fix_word(mul_pos(slot, INTMUL_OFF_A, 128), 0, 2);

                w.equal_run(word_pos(m.b_word, 0), mul_pos(slot, INTMUL_OFF_B, 0), 64);
                w.fix_word(mul_pos(slot, INTMUL_OFF_B, 64), 0, 64);
                w.fix_word(mul_pos(slot, INTMUL_OFF_B, 128), 0, 2);

                w.equal_run(word_pos(m.lo_word, 0), mul_pos(slot, INTMUL_OFF_C, 0), 64);
                w.equal_run(word_pos(m.hi_word, 0), mul_pos(slot, INTMUL_OFF_C, 64), 64);
                w.fix_word(mul_pos(slot, INTMUL_OFF_C, 128), 0, 64);
                w.fix_word(mul_pos(slot, INTMUL_OFF_C, 192), 0, 64);
                w.fix_word(mul_pos(slot, INTMUL_OFF_C, 256), 0, 4);
            }
        }
        Ok(w)
    }

    /// Evaluate the word bundle forward on `(pub_inputs, sec_inputs)` to compute the full
    /// [`WordBundleWitness`] and public output words, handling interleaved `WordSystem` rows
    /// and 64x64->128 [`WordMulBinding`] multiplications in topological order.
    pub fn evaluate(
        &self,
        pub_inputs: &[u64],
        sec_inputs: &[u64],
    ) -> Result<(WordBundleWitness, Vec<u64>), BundleError> {
        if pub_inputs.len() != self.spec.pub_input_words.len() {
            return Err(BundleError::Statement(format!(
                "expected {} pub_inputs, got {}",
                self.spec.pub_input_words.len(),
                pub_inputs.len()
            )));
        }
        if sec_inputs.len() != self.spec.sec_input_words.len() {
            return Err(BundleError::WitnessMismatch(format!(
                "expected {} sec_inputs, got {}",
                self.spec.sec_input_words.len(),
                sec_inputs.len()
            )));
        }

        let wc = self.system.word_count;
        let mut words = vec![0u64; wc];

        // Fast path: pure WordSystem with no IntMul bindings uses compiled 1-pass SIMD JIT directly.
        if self.spec.muls.is_empty() {
            if let Some(jit) = &self.jit {
                let mut input_map = vec![0u64; wc];
                for (&w, &v) in self.spec.pub_input_words.iter().zip(pub_inputs) {
                    input_map[w] = v;
                }
                for (&w, &v) in self.spec.sec_input_words.iter().zip(sec_inputs) {
                    input_map[w] = v;
                }
                let ordered_in: Vec<u64> = jit.input_words().iter().map(|&w| input_map[w as usize]).collect();
                jit.eval_1(&ordered_in, &mut words);
                if !self.system.eval_check(&words) {
                    return Err(BundleError::WitnessMismatch("WordSystem constraints failed".into()));
                }
                let outputs = self.spec.pub_output_words.iter().map(|&w| words[w]).collect();
                return Ok((WordBundleWitness { words, muls: Vec::new() }, outputs));
            }
        }

        // General topological evaluation supporting interleaved WordSystem rows + 64x64->128 muls.
        let mut defined = vec![false; wc];
        for (&w, &v) in self.spec.pub_input_words.iter().zip(pub_inputs) {
            words[w] = v;
            defined[w] = true;
        }
        for (&w, &v) in self.spec.sec_input_words.iter().zip(sec_inputs) {
            words[w] = v;
            defined[w] = true;
        }

        let mut mul_done = vec![false; self.spec.muls.len()];
        let mut mul_insts = vec![IntMulInstance::from_u64(0, 0); self.spec.muls.len()];
        let num_rows = self.system.num_rows();
        let mut row_done = vec![false; num_rows];

        loop {
            let mut progress = false;
            // Resolve any ready 64x64->128 multiplications.
            for (idx, m) in self.spec.muls.iter().enumerate() {
                if !mul_done[idx] && defined[m.a_word] && defined[m.b_word] {
                    let a = words[m.a_word];
                    let b = words[m.b_word];
                    let prod = mul_u64_to_u128(a, b);
                    words[m.lo_word] = prod as u64;
                    words[m.hi_word] = (prod >> 64) as u64;
                    defined[m.lo_word] = true;
                    defined[m.hi_word] = true;
                    mul_insts[idx] = IntMulInstance::from_u64(a, b);
                    mul_done[idx] = true;
                    progress = true;
                }
            }
            // Resolve any ready WordSystem rows.
            for r in 0..num_rows {
                if row_done[r] {
                    continue;
                }
                let ta = self.system.row_terms(r, 0);
                let tb = self.system.row_terms(r, 1);
                let tc = self.system.row_terms(r, 2);
                let mut undef: Option<usize> = None;
                let mut multi = false;
                for &t in ta.iter().chain(tb).chain(tc) {
                    let w = t.word_index();
                    if !defined[w] {
                        match undef {
                            None => undef = Some(w),
                            Some(prev) if prev == w => {}
                            Some(_) => {
                                multi = true;
                                break;
                            }
                        }
                    }
                }
                if multi {
                    continue;
                }
                let Some(dst) = undef else {
                    row_done[r] = true;
                    continue;
                };
                // Evaluate directly if straight-line, or slice the single row for upward recurrence.
                let id_packed = dsig_slab::word_ops::ShiftOp::Id.pack();
                let mut dst_in_ab = false;
                for &t in ta.iter().chain(tb) {
                    if t.word_index() == dst {
                        dst_in_ab = true;
                    }
                }
                let mut dst_c_id = 0usize;
                let mut dst_c_other = false;
                for &t in tc {
                    if t.word_index() == dst {
                        if t.op == id_packed {
                            dst_c_id ^= 1;
                        } else {
                            dst_c_other = true;
                        }
                    }
                }
                if dst_c_id != 1 {
                    continue;
                }
                if !dst_in_ab && !dst_c_other {
                    let [ca, cb, cc] = self.system.consts[r];
                    let mut va = ca;
                    for &t in ta {
                        va ^= t.shift_op().apply(words[t.word_index()]);
                    }
                    let mut vb = cb;
                    for &t in tb {
                        vb ^= t.shift_op().apply(words[t.word_index()]);
                    }
                    let mut vc = cc;
                    for &t in tc {
                        if t.word_index() != dst || t.op != id_packed {
                            vc ^= t.shift_op().apply(words[t.word_index()]);
                        }
                    }
                    words[dst] = (va & vb) ^ vc;
                    defined[dst] = true;
                    row_done[r] = true;
                    progress = true;
                } else {
                    // Slice this single row so `CompiledWordWitness` solves Add64/Add32/BitRecur.
                    let single = self.system.slice_single_row(r);
                    let known: Vec<usize> = (0..wc).filter(|&w| w != dst).collect();
                    if let Ok(step_jit) = CompiledWordWitness::compile(&single, &known) {
                        let step_in: Vec<u64> = known.iter().map(|&w| words[w]).collect();
                        let mut tmp = words.clone();
                        step_jit.eval_1(&step_in, &mut tmp);
                        words[dst] = tmp[dst];
                        defined[dst] = true;
                        row_done[r] = true;
                        progress = true;
                    }
                }
            }
            if !progress {
                break;
            }
        }

        if defined.iter().any(|&d| !d) || mul_done.iter().any(|&d| !d) {
            return Err(BundleError::WitnessMismatch("could not resolve all word bundle witness words".into()));
        }
        if !self.system.eval_check(&words) {
            return Err(BundleError::WitnessMismatch("WordSystem constraints failed".into()));
        }
        if mul_insts.iter().any(|m| !m.holds()) {
            return Err(BundleError::WitnessMismatch("IntMul constraint failed".into()));
        }
        let outputs = self.spec.pub_output_words.iter().map(|&w| words[w]).collect();
        Ok((WordBundleWitness { words, muls: mul_insts }, outputs))
    }

    /// Fill a transparent spine table for `(wit)` (exposed for adversarial tamper testing).
    pub fn plain_table(&self, wit: &WordBundleWitness) -> Result<(Layout, Vec<u64>), BundleError> {
        if wit.words.len() != self.system.word_count {
            return Err(BundleError::WitnessMismatch("wrong witness word count".into()));
        }
        if wit.muls.len() != self.spec.muls.len() {
            return Err(BundleError::WitnessMismatch("wrong IntMul witness count".into()));
        }
        let layout = self.plain_layout()?;
        let mut table = vec![0u64; layout.words()];
        let word_co = WordAndCo::new(&layout, "word", &self.system)
            .map_err(|e| BundleError::Prove(format!("word co: {e:?}")))?;
        word_co.fill(&layout, &wit.words, &mut table);
        if let Some(mode) = self.intmul_mode(false) {
            let mul_co = IntMulCo::new(&layout, "intmul", mode)
                .map_err(|e| BundleError::Prove(format!("intmul co: {e:?}")))?;
            let mut padded = wit.muls.clone();
            padded.resize(mode.count(), IntMulInstance::from_u64(0, 0));
            mul_co.fill(&layout, &padded, &mut table);
        }
        Ok((layout, table))
    }

    /// Run transparent word-bundle provers on an arbitrary table (allows adversarial tamper tests).
    pub fn prove_plain_table(
        &self,
        stmt: &WordBundleStatement,
        layout: Layout,
        table: Vec<u64>,
        seed: [u8; 32],
    ) -> Result<WordBundleProof, BundleError> {
        self.check_statement(stmt)?;
        let word_co = WordAndCo::new(&layout, "word", &self.system)
            .map_err(|e| BundleError::Prove(format!("word co: {e:?}")))?;
        let mul_co = self
            .intmul_mode(false)
            .map(|mode| IntMulCo::new(&layout, "intmul", mode))
            .transpose()
            .map_err(|e| BundleError::Prove(format!("intmul co: {e:?}")))?;
        let wiring = self.build_wiring(&layout, stmt, false)?;

        let mut rng = XofRng::from_seed(seed);
        let mut t = BinTranscript::new(PROTOCOL_WORD_PLAIN);
        let mut sp = SlabProver::commit(layout, table, TARGET, &self.statement_bytes(stmt), &mut t)
            .map_err(|e| BundleError::Prove(format!("commit: {e:?}")))?;
        let word = sp
            .run(&word_co, &mut rng, &mut t)
            .map_err(|e| BundleError::Prove(format!("word: {e:?}")))?;
        let intmul = mul_co
            .as_ref()
            .map(|co| sp.run(co, &mut rng, &mut t).map_err(|e| BundleError::Prove(format!("intmul: {e:?}"))))
            .transpose()?;
        let wiring_proof = sp
            .run(&wiring, &mut rng, &mut t)
            .map_err(|e| BundleError::Prove(format!("wiring: {e:?}")))?;
        let opening = sp
            .open(&mut t)
            .map_err(|e| BundleError::Prove(format!("open: {e:?}")))?;
        Ok(WordBundleProof { opening, word, intmul, wiring: wiring_proof })
    }
}

/// Prove a binary `WPRG` [`WordBundle`] on the transparent spine (`WordAndCo` + optional `IntMulCo` + `Wiring`).
pub fn prove_word_bundle(
    bundle: &WordBundle,
    stmt: &WordBundleStatement,
    wit: &WordBundleWitness,
    seed: [u8; 32],
) -> Result<WordBundleProof, BundleError> {
    let (layout, table) = bundle.plain_table(wit)?;
    let wiring = bundle.build_wiring(&layout, stmt, false)?;
    if !bundle.system.eval_check(&wit.words)
        || wit.muls.iter().any(|m| !m.holds())
        || !wiring.holds(&Bits { layout: &layout, words: &table })
    {
        return Err(BundleError::WitnessMismatch("word bundle witness does not satisfy statement".into()));
    }
    bundle.prove_plain_table(stmt, layout, table, seed)
}

/// Verify a transparent [`WordBundleProof`] against `(bundle, stmt)`.
pub fn verify_word_bundle(
    bundle: &WordBundle,
    stmt: &WordBundleStatement,
    proof: &WordBundleProof,
) -> Result<(), BundleError> {
    bundle.check_statement(stmt)?;
    let layout = bundle.plain_layout()?;
    let word_co = WordAndCo::new(&layout, "word", &bundle.system)
        .map_err(|e| BundleError::Artifact(format!("word co: {e:?}")))?;
    let mul_co = bundle
        .intmul_mode(false)
        .map(|mode| IntMulCo::new(&layout, "intmul", mode))
        .transpose()
        .map_err(|e| BundleError::Artifact(format!("intmul co: {e:?}")))?;
    if mul_co.is_some() != proof.intmul.is_some() {
        return Err(BundleError::Rejected {
            coprocessor: "intmul".into(),
            reason: "presence mismatch".into(),
        });
    }
    let wiring = bundle.build_wiring(&layout, stmt, false)?;

    let mut t = BinTranscript::new(PROTOCOL_WORD_PLAIN);
    let mut sv = SlabVerifier::new(
        layout,
        &proof.opening.commitment,
        TARGET,
        &bundle.statement_bytes(stmt),
        &mut t,
    )
    .map_err(|e| BundleError::Opening(format!("{e:?}")))?;
    sv.run(&word_co, &proof.word, &mut t).map_err(|e| BundleError::Rejected {
        coprocessor: "word".into(),
        reason: format!("{e:?}"),
    })?;
    if let (Some(co), Some(mp)) = (&mul_co, &proof.intmul) {
        sv.run(co, mp, &mut t).map_err(|e| BundleError::Rejected {
            coprocessor: "intmul".into(),
            reason: format!("{e:?}"),
        })?;
    }
    sv.run(&wiring, &proof.wiring, &mut t).map_err(|e| BundleError::Rejected {
        coprocessor: "wiring".into(),
        reason: format!("{e:?}"),
    })?;
    sv.finish(&proof.opening, &mut t)
        .map_err(|e| BundleError::Opening(format!("{e:?}")))
}

fn statement_bytes_with_context(
    bundle: &WordBundle,
    stmt: &WordBundleStatement,
    context: Option<&[u8]>,
) -> Vec<u8> {
    let mut out = bundle.statement_bytes(stmt);
    if let Some(ctx) = context {
        out.extend_from_slice(b"panzk-zkvm/word-bundle/context/v1");
        out.extend_from_slice(&(ctx.len() as u64).to_le_bytes());
        out.extend_from_slice(ctx);
    }
    out
}

/// Prove a binary `WPRG` [`WordBundle`] in zero knowledge (`WordAndZkCo` + optional `IntMulZkCo` + `WiringZk`).
pub fn prove_word_bundle_zk(
    bundle: &WordBundle,
    stmt: &WordBundleStatement,
    wit: &WordBundleWitness,
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<WordBundleZkProof, BundleError> {
    prove_word_bundle_zk_inner(bundle, stmt, wit, None, profile, seed)
}

/// Prove a binary `WPRG` [`WordBundle`] in zero knowledge while binding caller-supplied public
/// `context` bytes into the Fiat–Shamir transcript before round-0 challenges.
pub fn prove_word_bundle_zk_with_context(
    bundle: &WordBundle,
    stmt: &WordBundleStatement,
    wit: &WordBundleWitness,
    context: &[u8],
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<WordBundleZkProof, BundleError> {
    prove_word_bundle_zk_inner(bundle, stmt, wit, Some(context), profile, seed)
}

/// The hiding word-bundle prover's generator: keyed on `seed`, the statement bytes (with any
/// context) and the witness words and multiplications.
fn word_bundle_zk_rng(stmt_bytes: &[u8], wit: &WordBundleWitness, seed: [u8; 32]) -> XofRng {
    let muls: Vec<u64> = wit.muls.iter().flat_map(|m| m.a.iter().chain(&m.b).chain(&m.c).copied()).collect();
    XofRng::bound(seed, PROVER_RNG_WORD_ZK, &[stmt_bytes], &[&wit.words, &muls])
}

fn prove_word_bundle_zk_inner(
    bundle: &WordBundle,
    stmt: &WordBundleStatement,
    wit: &WordBundleWitness,
    context: Option<&[u8]>,
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<WordBundleZkProof, BundleError> {
    bundle.check_statement(stmt)?;
    if wit.words.len() != bundle.system.word_count || wit.muls.len() != bundle.spec.muls.len() {
        return Err(BundleError::WitnessMismatch("word/mul witness length mismatch".into()));
    }
    let layout = bundle.zk_layout()?;
    let word_co = WordAndZkCo::new(&layout, "word", &bundle.system)
        .map_err(|e| BundleError::Prove(format!("word zk co: {e:?}")))?;
    let mul_co = bundle
        .intmul_mode(true)
        .map(|mode| IntMulZkCo::new(&layout, "intmul", mode))
        .transpose()
        .map_err(|e| BundleError::Prove(format!("intmul zk co: {e:?}")))?;
    let wiring = bundle.build_wiring(&layout, stmt, true)?;
    let wz = WiringZk(&wiring);

    let stmt_bytes = statement_bytes_with_context(bundle, stmt, context);
    let mut rng = word_bundle_zk_rng(&stmt_bytes, wit, seed);
    let mut data_words = vec![0u64; layout.words()];
    word_co.fill(&layout, &wit.words, &mut data_words, &mut rng);
    if let Some(co) = &mul_co {
        let mut padded = wit.muls.clone();
        padded.resize(co.mode.count(), IntMulInstance::from_u64(0, 0));
        co.fill(&layout, &padded, &mut data_words, &mut rng);
    }
    if !bundle.system.eval_check(&wit.words)
        || wit.muls.iter().any(|m| !m.holds())
        || !wiring.holds(&Bits { layout: &layout, words: &data_words })
    {
        return Err(BundleError::WitnessMismatch("word bundle ZK witness does not satisfy statement".into()));
    }

    let mut shapes = vec![word_co.mask_degrees(&layout)];
    if let Some(co) = &mul_co {
        shapes.push(co.mask_degrees(&layout));
    }
    shapes.push(ZkCoProver::mask_degrees(&wz, &layout));

    let mut t = BinTranscript::new(PROTOCOL_WORD_ZK);
    let mut sp = ZkSlabProver::commit_with_profile(
        layout,
        &data_words,
        &shapes,
        &stmt_bytes,
        profile,
        &mut rng,
        &mut t,
    )
    .map_err(|e| BundleError::Prove(format!("zk commit: {e:?}")))?;
    let word = sp
        .run(&word_co, &mut rng, &mut t)
        .map_err(|e| BundleError::Prove(format!("word zk: {e:?}")))?;
    let intmul = mul_co
        .as_ref()
        .map(|co| sp.run(co, &mut rng, &mut t).map_err(|e| BundleError::Prove(format!("intmul zk: {e:?}"))))
        .transpose()?;
    let wiring_proof = sp
        .run(&wz, &mut rng, &mut t)
        .map_err(|e| BundleError::Prove(format!("wiring zk: {e:?}")))?;
    let opening = sp
        .open(&mut t)
        .map_err(|e| BundleError::Prove(format!("zk open: {e:?}")))?;
    Ok(WordBundleZkProof { opening, word, intmul, wiring: wiring_proof })
}

/// Verify a zero-knowledge [`WordBundleZkProof`] enforcing `profile`.
pub fn verify_word_bundle_zk(
    bundle: &WordBundle,
    stmt: &WordBundleStatement,
    profile: BinZkProfile,
    proof: &WordBundleZkProof,
) -> Result<(), BundleError> {
    verify_word_bundle_zk_inner(bundle, stmt, None, profile, proof)
}

/// Verify a zero-knowledge [`WordBundleZkProof`] bound to caller-supplied public `context` bytes
/// before round-0 challenges.
pub fn verify_word_bundle_zk_with_context(
    bundle: &WordBundle,
    stmt: &WordBundleStatement,
    context: &[u8],
    profile: BinZkProfile,
    proof: &WordBundleZkProof,
) -> Result<(), BundleError> {
    verify_word_bundle_zk_inner(bundle, stmt, Some(context), profile, proof)
}

fn verify_word_bundle_zk_inner(
    bundle: &WordBundle,
    stmt: &WordBundleStatement,
    context: Option<&[u8]>,
    profile: BinZkProfile,
    proof: &WordBundleZkProof,
) -> Result<(), BundleError> {
    bundle.check_statement(stmt)?;
    let layout = bundle.zk_layout()?;
    let word_co = WordAndZkCo::new(&layout, "word", &bundle.system)
        .map_err(|e| BundleError::Artifact(format!("word zk co: {e:?}")))?;
    let mul_co = bundle
        .intmul_mode(true)
        .map(|mode| IntMulZkCo::new(&layout, "intmul", mode))
        .transpose()
        .map_err(|e| BundleError::Artifact(format!("intmul zk co: {e:?}")))?;
    if mul_co.is_some() != proof.intmul.is_some() {
        return Err(BundleError::Rejected {
            coprocessor: "intmul".into(),
            reason: "presence mismatch".into(),
        });
    }
    let wiring = bundle.build_wiring(&layout, stmt, true)?;
    let wz = WiringZk(&wiring);

    let mut shapes = vec![word_co.mask_degrees(&layout)];
    if let Some(co) = &mul_co {
        shapes.push(co.mask_degrees(&layout));
    }
    shapes.push(ZkCoProver::mask_degrees(&wz, &layout));

    let stmt_bytes = statement_bytes_with_context(bundle, stmt, context);
    let mut t = BinTranscript::new(PROTOCOL_WORD_ZK);
    let mut sv = ZkSlabVerifier::new_with_profile(
        layout,
        &shapes,
        &proof.opening,
        &stmt_bytes,
        profile,
        &mut t,
    )
    .map_err(|e| BundleError::Opening(format!("{e:?}")))?;
    sv.run(&word_co, &proof.word, &mut t).map_err(|e| BundleError::Rejected {
        coprocessor: "word".into(),
        reason: format!("{e:?}"),
    })?;
    if let (Some(co), Some(mp)) = (&mul_co, &proof.intmul) {
        sv.run(co, mp, &mut t).map_err(|e| BundleError::Rejected {
            coprocessor: "intmul".into(),
            reason: format!("{e:?}"),
        })?;
    }
    sv.run(&wz, &proof.wiring, &mut t).map_err(|e| BundleError::Rejected {
        coprocessor: "wiring".into(),
        reason: format!("{e:?}"),
    })?;
    sv.finish(&proof.opening, &mut t)
        .map_err(|e| BundleError::Opening(format!("{e:?}")))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::program::MAGIC;

    #[test]
    fn zk_bundle_supports_everyday80_and_standard128_and_rejects_downgrade() {
        let zk = CompiledZkvmProgram::embedded_slice_k4(true).unwrap();
        let payload: Vec<u8> = (0..32).map(|i| (11 * i + 5) as u8).collect();
        let mut init_mem = vec![MAGIC, 32];
        init_mem.extend(le_words(&payload));
        let stmt = ProgramStatement { base: 4096, pub_inputs: le_words(&sha256(&payload)), pub_outputs: vec![] };
        let wit = ProgramWitness { init_mem, sec_inputs: vec![] };

        let p80 = zk.zk_prove(&stmt, &wit, [0x31; 32]).unwrap();
        assert_eq!(p80.opening.profile(), BinZkProfile::Everyday80);
        zk.zk_verify(&stmt, &p80).unwrap();

        let p128 = zk
            .zk_prove_with_profile(&stmt, &wit, BinZkProfile::Standard128, [0x32; 32])
            .unwrap();
        assert_eq!(p128.opening.profile(), BinZkProfile::Standard128);
        zk.zk_verify_with_profile(&stmt, BinZkProfile::Standard128, &p128).unwrap();

        assert!(zk.zk_verify_with_profile(&stmt, BinZkProfile::Standard128, &p80).is_err());
        assert!(zk.zk_verify_with_profile(&stmt, BinZkProfile::Everyday80, &p128).is_err());
    }

    #[test]
    fn wprg_word_bundle_plain_zk_intmul_and_tamper_falsifiers() {
        use dsig_slab::word_ops::{ShiftOp, WordLin};

        // Build a 64-bit word circuit with 64x64->128 IntMul + bitwise shift/XOR/AND:
        //   w0 = pub_in a, w1 = sec_in b, w2 = lo(a*b), w3 = hi(a*b),
        //   w4 = (w2 & Rotr64(7)(w3)) ^ (w0 >> 3) ^ 0xCAFE_BABE_1234_5678
        //   pub_out = [w4, w3]
        let mut sys = WordSystem::new(5);
        sys.push_lin(
            &WordLin::word(2),
            &WordLin::shifted(3, ShiftOp::Rotr64(7)),
            &WordLin::word(4)
                .xor_with(&WordLin::shifted(0, ShiftOp::Srl(3)))
                .xor_with(&WordLin::from_const(0xCAFE_BABE_1234_5678)),
        );
        let wprg_bytes = sys.to_bytes();
        assert_eq!(&wprg_bytes[..4], b"WPRG");

        let spec = WordBundleSpec {
            name: "mul_mix_64".into(),
            pub_input_words: vec![0],
            sec_input_words: vec![1],
            pub_output_words: vec![4, 3],
            muls: vec![WordMulBinding { a_word: 0, b_word: 1, lo_word: 2, hi_word: 3 }],
        };
        let bundle = WordBundle::from_wprg_bytes(spec, &wprg_bytes).unwrap();
        assert_eq!(bundle.to_wprg_bytes(), wprg_bytes);

        let a = 0xF123_4567_89AB_CDEFu64;
        let b = 0x9876_5432_10FE_DCBAu64;
        let (wit, outputs) = bundle.evaluate(&[a], &[b]).unwrap();
        let prod = mul_u64_to_u128(a, b);
        assert_eq!(wit.words[2], prod as u64);
        assert_eq!(wit.words[3], (prod >> 64) as u64);
        let expected_w4 = (wit.words[2] & wit.words[3].rotate_right(7)) ^ (a >> 3) ^ 0xCAFE_BABE_1234_5678;
        assert_eq!(outputs, vec![expected_w4, wit.words[3]]);

        let stmt = WordBundleStatement { pub_inputs: vec![a], pub_outputs: outputs.clone() };

        // 1. Transparent WordAndCo + IntMulCo proof + binary codec roundtrip.
        let proof = prove_word_bundle(&bundle, &stmt, &wit, [0x41; 32]).unwrap();
        verify_word_bundle(&bundle, &stmt, &proof).unwrap();
        let pbytes = proof.to_bytes();
        let decoded = WordBundleProof::from_bytes(&pbytes).unwrap();
        assert_eq!(decoded, proof);
        verify_word_bundle(&bundle, &stmt, &decoded).unwrap();
        assert!(WordBundleProof::from_bytes(&pbytes[..pbytes.len() - 1]).is_none());

        // Wrong public output rejected.
        let bad_stmt = WordBundleStatement { pub_inputs: vec![a], pub_outputs: vec![outputs[0] ^ 1, outputs[1]] };
        assert!(verify_word_bundle(&bundle, &bad_stmt, &proof).is_err());

        // Adversarial tamper: forge a 1-bit high limb in IntMul operand `a` (bit 64) -> rejected by Wiring!
        let (layout, mut bad_table) = bundle.plain_table(&wit).unwrap();
        let mul_co = IntMulCo::new(&layout, "intmul", IntMulMode::General { log_n: 0 }).unwrap();
        let smuggle_bit = mul_co.bit_position(&layout, 0, INTMUL_OFF_A, 64);
        bad_table[smuggle_bit / 64] ^= 1u64 << (smuggle_bit % 64);
        let bad_proof_res = bundle.prove_plain_table(&stmt, layout, bad_table, [0x42; 32]);
        if let Ok(bp) = bad_proof_res {
            assert!(verify_word_bundle(&bundle, &stmt, &bp).is_err(), "smuggled bit 64 must be rejected");
        }

        // 2. Zero-knowledge hiding WordAndZkCo + IntMulZkCo proof.
        let zk_proof = prove_word_bundle_zk(&bundle, &stmt, &wit, BinZkProfile::Everyday80, [0x43; 32]).unwrap();
        verify_word_bundle_zk(&bundle, &stmt, BinZkProfile::Everyday80, &zk_proof).unwrap();
        assert!(verify_word_bundle_zk(&bundle, &bad_stmt, BinZkProfile::Everyday80, &zk_proof).is_err());
        assert!(verify_word_bundle_zk(&bundle, &stmt, BinZkProfile::Standard128, &zk_proof).is_err());

        // 3. The hiding prover's coins under one seed: another secret `b` (so another witness and
        //    statement) draws unrelated blinds from the first draw on; the same witness gives the
        //    same proof.
        let (wit_b, out_b) = bundle.evaluate(&[a], &[b ^ 1]).unwrap();
        let stmt_b = WordBundleStatement { pub_inputs: vec![a], pub_outputs: out_b };
        let draws = |st: &WordBundleStatement, w: &WordBundleWitness| {
            let mut r = word_bundle_zk_rng(&statement_bytes_with_context(&bundle, st, None), w, [0x43; 32]);
            (0..8).map(|_| r.next_u64()).collect::<Vec<_>>()
        };
        assert_eq!(draws(&stmt, &wit), draws(&stmt, &wit));
        assert!(draws(&stmt, &wit).iter().zip(draws(&stmt_b, &wit_b)).all(|(x, y)| *x != y), "blinds shared");
        let again = prove_word_bundle_zk(&bundle, &stmt, &wit, BinZkProfile::Everyday80, [0x43; 32]).unwrap();
        assert_eq!(again, zk_proof, "one seed, one witness: one proof");
    }

}
