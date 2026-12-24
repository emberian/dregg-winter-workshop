//! The canonical dCBOR loader and `dsigc` bridge for Lean-verified hypergraphs
//! (`lean/Dsig/Hypergraph/Encode.lean`, `lean/Dsigc.lean`).
//!
//! Every [`OpenHypergraph`] returned by this module comes from canonical RFC 8949 §4.2 dCBOR
//! emitted by Lean (either the pinned `test_circuits` / `optics` test bundles or dynamically
//! compiled on demand by the native Lean compiler `dsigc`), verified by [`OpenHypergraph::validate`],
//! [`OpenHypergraph::stratify_parallel_layers`], and topological edge ordering (`Hg.wf` and
//! `Hg.ordered`).

use dsig_field::Fp;
use dsig_field::dcbor::{self, Cbor};
use dsig_field::keccak::turboshake256;

use super::{HgError, Op, OpenHypergraph, Sort, WireId};
use crate::dsigc::{
    CMD_CHAIN_LINK, CMD_COMPILE_MODEL, CMD_TO_OPTIC, CMD_TRAINING_STEP, CborBuf,
    DsigcError, call,
};
use crate::optic_adjoint::OpticHypergraph;

/// The test-circuit bundle (`Dsig.Hypergraph.hgBundle`, written by `lake exe hg-emit`).
pub const TEST_CIRCUITS_CBOR: &[u8] = include_bytes!("../../descriptors/test_circuits.dsig.cbor");
/// `TurboSHAKE256(TEST_CIRCUITS_CBOR, 0x21, 32)`.
pub const TEST_CIRCUITS_PIN: &str = "871730496b98848c89c528a71a76438f909faa38f6e9ee901676beb2015e4b19";

/// The optics of the differentiated test circuits (`Dsig.Hypergraph.opticFixtures`).
pub const OPTICS_CBOR: &[u8] = include_bytes!("../../descriptors/optics.dsig.cbor");
/// `TurboSHAKE256(OPTICS_CBOR, 0x21, 32)`.
pub const OPTICS_PIN: &str = "311078e71d8d7a7f613213d0560a070bd3b10e68c27285ccf0fe4ed2f87f7ca7";

const MAX_BYTES: usize = 1 << 25;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LoadError {
    /// The bytes do not hash to the expected pin, or the pin is not 64 hex digits.
    Pin,
    /// Not canonical dCBOR, or too large.
    Cbor,
    /// The CBOR value does not have the shape `encodeHg` writes.
    Shape,
    /// The hypergraph fails a structural, functionality or acyclicity check.
    Graph(HgError),
    /// No fixture of that name.
    Name,
    /// Edge `edge` reads a wire that no input or earlier edge drives (`Hg.ordered` fails).
    Order { edge: usize },
    /// The two legs of an optic do not fit together.
    Optic,
    /// The Lean compiler (`dsigc`) refused the region at these widths.
    Unpinned,
    /// The Lean compiler gave no answer: its program is not there, or its exchange broke off. This
    /// says nothing about the input.
    NoCompiler,
    /// A training step or chain link does not fit its source.
    Step,
}

impl LoadError {
    /// What a failed exchange with `dsigc` says: `refused` when the compiler answered and refused the
    /// input, [`LoadError::NoCompiler`] when it gave no answer.
    pub(crate) fn of_exchange(e: DsigcError, refused: LoadError) -> Self {
        match e {
            DsigcError::Compiler(_) => refused,
            DsigcError::Spawn(_) | DsigcError::Io(_) | DsigcError::Protocol(_) => LoadError::NoCompiler,
        }
    }

    /// The error of a training step or chain link that was to be compiled from a hypergraph.
    pub(crate) fn of_step(self) -> HgError {
        match self {
            LoadError::NoCompiler => HgError::NoCompiler,
            LoadError::Graph(e) => e,
            _ => HgError::Boundary,
        }
    }
}

fn parse_pin(hex: &str) -> Result<[u8; 32], LoadError> {
    if hex.len() != 64 || !hex.is_ascii() {
        return Err(LoadError::Pin);
    }
    let mut out = [0u8; 32];
    for (i, b) in out.iter_mut().enumerate() {
        *b = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).map_err(|_| LoadError::Pin)?;
    }
    Ok(out)
}

/// Canonical dCBOR decode without a static pin (used for live `dsigc` compiler responses).
pub(crate) fn canonical_cbor(bytes: &[u8]) -> Result<Cbor, LoadError> {
    if bytes.len() > MAX_BYTES {
        return Err(LoadError::Cbor);
    }
    let item = dcbor::decode(bytes).ok_or(LoadError::Cbor)?;
    if dcbor::encode_to_vec(&item) != bytes {
        return Err(LoadError::Cbor);
    }
    Ok(item)
}

/// Pin check, then canonical decode.
pub(crate) fn pinned_cbor(bytes: &[u8], pin_hex: &str) -> Result<Cbor, LoadError> {
    digested_cbor(bytes, &parse_pin(pin_hex)?)
}

/// What a pin is of: `TurboSHAKE256(bytes, 0x21, 32)`.
pub(crate) fn digest(bytes: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    turboshake256(bytes, 0x21, &mut out);
    out
}

/// [`pinned_cbor`] against a digest given as bytes.
pub(crate) fn digested_cbor(bytes: &[u8], want: &[u8; 32]) -> Result<Cbor, LoadError> {
    let got = digest(bytes);
    if got.iter().zip(want).fold(0u8, |acc, (a, b)| acc | (a ^ b)) != 0 {
        return Err(LoadError::Pin);
    }
    canonical_cbor(bytes)
}

pub(crate) fn uint(c: &Cbor) -> Result<u64, LoadError> {
    match c {
        Cbor::Uint(n) => Ok(*n),
        _ => Err(LoadError::Shape),
    }
}

fn u32_of(c: &Cbor) -> Result<u32, LoadError> {
    u32::try_from(uint(c)?).map_err(|_| LoadError::Shape)
}

fn fp_of(c: &Cbor) -> Result<Fp, LoadError> {
    Fp::from_canonical(uint(c)?).ok_or(LoadError::Shape)
}

pub(crate) fn array(c: &Cbor) -> Result<&[Cbor], LoadError> {
    match c {
        Cbor::Array(xs) => Ok(xs),
        _ => Err(LoadError::Shape),
    }
}

fn u32s(c: &Cbor) -> Result<Vec<u32>, LoadError> {
    array(c)?.iter().map(u32_of).collect()
}

/// Serialize `g` as canonical RFC 8949 §4.2 dCBOR matching `Dsig.Hypergraph.encodeHg`
/// (keys in canonical order: length, then bytes).
pub(crate) fn write_hg_dcbor(buf: &mut CborBuf, g: &OpenHypergraph) {
    buf.map_head(10);
    // 1. "ops"
    buf.text("ops");
    buf.array_head(g.ops.len());
    for op in &g.ops {
        match *op {
            Op::Const(c) => {
                buf.array_head(2);
                buf.uint(0);
                buf.uint(c.value());
            }
            Op::Add => {
                buf.array_head(1);
                buf.uint(1);
            }
            Op::Scale(c) => {
                buf.array_head(2);
                buf.uint(2);
                buf.uint(c.value());
            }
            Op::Mul => {
                buf.array_head(1);
                buf.uint(3);
            }
            Op::MatVec { rows, cols, at } => {
                buf.array_head(4);
                buf.uint(4);
                buf.uint(rows as u64);
                buf.uint(cols as u64);
                buf.uint(at as u64);
            }
            Op::VarMatVec { rows, cols, transpose } => {
                buf.array_head(4);
                buf.uint(5);
                buf.uint(rows as u64);
                buf.uint(cols as u64);
                buf.uint(u64::from(transpose));
            }
            Op::Outer { rows, cols } => {
                buf.array_head(3);
                buf.uint(6);
                buf.uint(rows as u64);
                buf.uint(cols as u64);
            }
            Op::RankOneUpdate { d, alpha } => {
                buf.array_head(3);
                buf.uint(7);
                buf.uint(d as u64);
                buf.uint(alpha.value());
            }
            Op::Lookup { len, at } => {
                buf.array_head(3);
                buf.uint(8);
                buf.uint(len as u64);
                buf.uint(at as u64);
            }
            Op::GateIndex => {
                buf.array_head(1);
                buf.uint(9);
            }
        }
    }
    // 2. "wires"
    buf.text("wires");
    buf.array_head(g.wires.len());
    for s in &g.wires {
        buf.uint(match s {
            Sort::Field => 0,
            Sort::Index => 1,
        });
    }
    // 3. "inputs"
    buf.text("inputs");
    buf.array_head(g.inputs.len());
    for &w in &g.inputs {
        buf.uint(w as u64);
    }
    // 4. "params"
    buf.text("params");
    buf.array_head(g.params.len());
    for &p in &g.params {
        buf.uint(p.value());
    }
    // 5. "outputs"
    buf.text("outputs");
    buf.array_head(g.outputs.len());
    for &w in &g.outputs {
        buf.uint(w as u64);
    }
    // 6. "s_wires"
    buf.text("s_wires");
    buf.array_head(g.s_wires.len());
    for &w in &g.s_wires {
        buf.uint(w as u64);
    }
    // 7. "t_wires"
    buf.text("t_wires");
    buf.array_head(g.t_wires.len());
    for &w in &g.t_wires {
        buf.uint(w as u64);
    }
    // 8. "version"
    buf.text("version");
    buf.uint(1);
    // 9. "s_offsets"
    buf.text("s_offsets");
    buf.array_head(g.s_offsets.len());
    for &o in &g.s_offsets {
        buf.uint(o as u64);
    }
    // 10. "t_offsets"
    buf.text("t_offsets");
    buf.array_head(g.t_offsets.len());
    for &o in &g.t_offsets {
        buf.uint(o as u64);
    }
}

pub(crate) fn encode_hg_dcbor(g: &OpenHypergraph) -> Vec<u8> {
    let mut buf = CborBuf::with_capacity(64 + g.ops.len() * 8 + g.params.len() * 8);
    write_hg_dcbor(&mut buf, g);
    buf.into_bytes()
}

/// `[tag, fields..]` as `Dsig.Hypergraph.encodeOp` writes it.
pub(crate) fn op_of(c: &Cbor) -> Result<Op, LoadError> {
    let xs = array(c)?;
    let (tag, rest) = xs.split_first().ok_or(LoadError::Shape)?;
    let fits = |n: u64| n < (1 << 32);
    let op = match (uint(tag)?, rest) {
        (0, [c]) => Op::Const(fp_of(c)?),
        (1, []) => Op::Add,
        (2, [c]) => Op::Scale(fp_of(c)?),
        (3, []) => Op::Mul,
        (4, [r, c, o]) => Op::MatVec { rows: u32_of(r)?, cols: u32_of(c)?, at: u32_of(o)? },
        (5, [r, c, t]) => Op::VarMatVec {
            rows: u32_of(r)?,
            cols: u32_of(c)?,
            transpose: match uint(t)? {
                0 => false,
                1 => true,
                _ => return Err(LoadError::Shape),
            },
        },
        (6, [r, c]) => Op::Outer { rows: u32_of(r)?, cols: u32_of(c)? },
        (7, [d, a]) => Op::RankOneUpdate { d: u32_of(d)?, alpha: fp_of(a)? },
        (8, [l, o]) => Op::Lookup { len: u32_of(l)?, at: u32_of(o)? },
        (9, []) => Op::GateIndex,
        _ => return Err(LoadError::Shape),
    };
    let ok = match op {
        Op::MatVec { rows, cols, .. } => fits(rows as u64 * cols as u64),
        Op::VarMatVec { rows, cols, .. } | Op::Outer { rows, cols } => {
            fits(rows as u64 * cols as u64 + rows as u64 + cols as u64)
        }
        Op::RankOneUpdate { d, .. } => fits(d as u64 * d as u64 + 2 * d as u64),
        _ => true,
    };
    if ok { Ok(op) } else { Err(LoadError::Shape) }
}

const KEYS: [&str; 10] =
    ["ops", "wires", "inputs", "params", "outputs", "s_wires", "t_wires", "version", "s_offsets", "t_offsets"];

/// A hypergraph from its CSR arrays, where several edges may read one range of `params` (one
/// table, many lookups); refused unless it passes `validate`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn hypergraph_of_csr(
    wires: Vec<Sort>,
    ops: Vec<Op>,
    s_offsets: Vec<u32>,
    s_wires: Vec<WireId>,
    t_offsets: Vec<u32>,
    t_wires: Vec<WireId>,
    inputs: Vec<WireId>,
    outputs: Vec<WireId>,
    params: Vec<Fp>,
) -> Result<OpenHypergraph, HgError> {
    let g = OpenHypergraph { wires, ops, s_offsets, s_wires, t_offsets, t_wires, inputs, outputs, params };
    g.validate()?;
    Ok(g)
}

/// A hypergraph from its netlist: wire sorts, edges `(op, payload, sources, targets)` in list
/// order with each payload of its op's length at the offset its op names; refused unless it
/// passes `validate`.
pub(crate) fn hypergraph_of_netlist(
    wires: Vec<Sort>,
    edges: Vec<(Op, Vec<Fp>, Vec<WireId>, Vec<WireId>)>,
    inputs: Vec<WireId>,
    outputs: Vec<WireId>,
) -> Result<OpenHypergraph, HgError> {
    let mut g = OpenHypergraph {
        wires,
        ops: Vec::new(),
        s_offsets: vec![0],
        s_wires: Vec::new(),
        t_offsets: vec![0],
        t_wires: Vec::new(),
        inputs,
        outputs,
        params: Vec::new(),
    };
    for (op, pl, srcs, tgts) in edges {
        if pl.len() != op.payload_len() || (op.payload_len() > 0 && op.with_at(g.params.len()) != op) {
            return Err(HgError::Csr);
        }
        g.ops.push(op);
        g.params.extend(pl);
        g.s_wires.extend(srcs);
        g.t_wires.extend(tgts);
        g.s_offsets.push(g.s_wires.len() as u32);
        g.t_offsets.push(g.t_wires.len() as u32);
    }
    g.validate()?;
    Ok(g)
}

/// One `Dsig.Hypergraph.encodeHg` map.
pub(crate) fn hypergraph_of(c: &Cbor) -> Result<OpenHypergraph, LoadError> {
    let Cbor::Map(kvs) = c else { return Err(LoadError::Shape) };
    if kvs.len() != KEYS.len() || kvs.iter().zip(KEYS).any(|((k, _), want)| *k != Cbor::Text(want.as_bytes().to_vec())) {
        return Err(LoadError::Shape);
    }
    let v = |i: usize| &kvs[i].1;
    if uint(v(7))? != 1 {
        return Err(LoadError::Shape);
    }
    let wires = array(v(1))?
        .iter()
        .map(|s| match uint(s)? {
            0 => Ok(Sort::Field),
            1 => Ok(Sort::Index),
            _ => Err(LoadError::Shape),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let g = OpenHypergraph {
        wires,
        ops: array(v(0))?.iter().map(op_of).collect::<Result<_, _>>()?,
        s_offsets: u32s(v(8))?,
        s_wires: u32s(v(5))?,
        t_offsets: u32s(v(9))?,
        t_wires: u32s(v(6))?,
        inputs: u32s(v(2))?,
        outputs: u32s(v(4))?,
        params: array(v(3))?.iter().map(fp_of).collect::<Result<_, _>>()?,
    };
    if g.wires.len() > u32::MAX as usize || g.ops.len() > u32::MAX as usize {
        return Err(LoadError::Shape);
    }
    g.validate().map_err(LoadError::Graph)?;
    g.stratify_parallel_layers().map_err(LoadError::Graph)?;
    let mut defined = vec![false; g.wires.len()];
    for w in &g.inputs {
        defined[*w as usize] = true;
    }
    for e in 0..g.ops.len() {
        if g.sources(e).iter().any(|w| !defined[*w as usize]) {
            return Err(LoadError::Order { edge: e });
        }
        for w in g.targets(e) {
            defined[*w as usize] = true;
        }
    }
    Ok(g)
}

/// Load a pinned bundle `[[name, hypergraph], ..]` (`Dsig.Hypergraph.encodeHgBundle`).
pub fn load_pinned_bundle(bytes: &[u8], pin_hex: &str) -> Result<Vec<(String, OpenHypergraph)>, LoadError> {
    let item = pinned_cbor(bytes, pin_hex)?;
    array(&item)?
        .iter()
        .map(|entry| match array(entry)? {
            [Cbor::Text(name), g] => {
                Ok((String::from_utf8(name.clone()).map_err(|_| LoadError::Shape)?, hypergraph_of(g)?))
            }
            _ => Err(LoadError::Shape),
        })
        .collect()
}

/// The pinned test bundle, loaded once.
pub fn test_circuits() -> &'static [(String, OpenHypergraph)] {
    static BUNDLE: std::sync::OnceLock<Vec<(String, OpenHypergraph)>> = std::sync::OnceLock::new();
    BUNDLE.get_or_init(|| load_pinned_bundle(TEST_CIRCUITS_CBOR, TEST_CIRCUITS_PIN).expect("the pinned test bundle loads"))
}

/// A named circuit of the pinned test bundle.
pub fn test_circuit(name: &str) -> Result<OpenHypergraph, LoadError> {
    test_circuits().iter().find(|(n, _)| n == name).map(|(_, g)| g.clone()).ok_or(LoadError::Name)
}

/// One optic entry: the legs fit together.
fn optic_of_entry(fwd: OpenHypergraph, rev: OpenHypergraph, residual_wires: Vec<u32>) -> Result<OpticHypergraph, LoadError> {
    let n_res = residual_wires.len();
    let n_out = fwd.outputs.len().checked_sub(n_res).ok_or(LoadError::Optic)?;
    if fwd.outputs[n_out..] != residual_wires[..]
        || rev.inputs.len() != n_res + n_out
        || rev.outputs.len() != fwd.inputs.len()
        || rev.wires.iter().any(|s| *s != Sort::Field)
    {
        return Err(LoadError::Optic);
    }
    Ok(OpticHypergraph { fwd, rev, residual_wires })
}

/// Load a pinned optic bundle `[[name, fwd, rev, residuals], ..]` (`Dsig.Hypergraph.encodeOpticBundle`).
pub fn load_pinned_optics(bytes: &[u8], pin_hex: &str) -> Result<Vec<(String, OpticHypergraph)>, LoadError> {
    let item = pinned_cbor(bytes, pin_hex)?;
    array(&item)?
        .iter()
        .map(|entry| match array(entry)? {
            [Cbor::Text(name), f, r, res] => Ok((
                String::from_utf8(name.clone()).map_err(|_| LoadError::Shape)?,
                optic_of_entry(hypergraph_of(f)?, hypergraph_of(r)?, u32s(res)?)?,
            )),
            _ => Err(LoadError::Shape),
        })
        .collect()
}

/// The pinned optic bundle, loaded once.
pub fn test_optics() -> &'static [(String, OpticHypergraph)] {
    static BUNDLE: std::sync::OnceLock<Vec<(String, OpticHypergraph)>> = std::sync::OnceLock::new();
    BUNDLE.get_or_init(|| load_pinned_optics(OPTICS_CBOR, OPTICS_PIN).expect("the pinned optic bundle loads"))
}

/// The optic of a named test circuit.
pub fn test_optic(name: &str) -> Result<OpticHypergraph, LoadError> {
    test_optics().iter().find(|(n, _)| n == name).map(|(_, o)| o.clone()).ok_or(LoadError::Name)
}

fn parse_lora_spec(name: &str) -> Option<(u64, u64, u64, u64, u64, bool)> {
    let rest = name.strip_prefix("lora_")?;
    let (rest, sq) = match rest.strip_suffix("_sq") {
        Some(r) => (r, true),
        None => (rest, false),
    };
    let parts: Vec<&str> = rest.split('_').collect();
    if parts.len() != 4 {
        return None;
    }
    let (rows_s, cols_s) = parts[0].split_once('x')?;
    let rows: u64 = rows_s.parse().ok()?;
    let cols: u64 = cols_s.parse().ok()?;
    let seed: u64 = parts[1].strip_prefix('s')?.parse().ok()?;
    let rank: u64 = parts[2].strip_prefix('r')?.parse().ok()?;
    let block: u64 = parts[3].strip_prefix('b')?.parse().ok()?;
    if block == 0 || !block.is_power_of_two() {
        return None;
    }
    Some((rows, cols, seed, rank, block.trailing_zeros() as u64, sq))
}

fn model_req_for(name: &str) -> Result<Vec<u8>, LoadError> {
    let mut buf = CborBuf::with_capacity(64);
    if let Some(csv) = name.strip_prefix("agentic_lora:") {
        let vals: Vec<u64> = csv
            .split(',')
            .filter(|s| !s.is_empty())
            .map(|s| s.parse::<u64>().ok().and_then(Fp::from_canonical).map(Fp::value))
            .collect::<Option<Vec<_>>>()
            .ok_or(LoadError::Shape)?;
        buf.array_head(2);
        buf.uint(2);
        buf.array_head(vals.len());
        for v in vals {
            buf.uint(v);
        }
        return Ok(buf.into_bytes());
    }
    if let Some((rows, cols, seed, rank, k, sq)) = parse_lora_spec(name) {
        buf.array_head(7);
        buf.uint(0);
        buf.uint(rows);
        buf.uint(cols);
        buf.uint(seed);
        buf.uint(rank);
        buf.uint(k);
        buf.uint(u64::from(sq));
        return Ok(buf.into_bytes());
    }
    buf.array_head(2);
    buf.uint(3);
    buf.text(name);
    Ok(buf.into_bytes())
}

/// Dynamically compile a model circuit in Lean via `dsigc compile-model` (cached in memory).
/// Supports named circuits (`hadamard_1024_s2026`, `agentic_lora_w0`, `egraph_*`), arbitrary
/// Bonsai LoRA shapes (`lora_{rows}x{cols}_s{seed}_r{rank}_b{block}[_sq]`), and arbitrary
/// agentic LoRA weights (`agentic_lora:<w0_csv>`).
pub fn model_circuit(name: &str) -> Result<OpenHypergraph, LoadError> {
    let req = model_req_for(name)?;
    let resp = call(CMD_COMPILE_MODEL, &req).map_err(|e| match e {
        DsigcError::Compiler(m) if m.contains("unknown circuit") => LoadError::Name,
        e => LoadError::of_exchange(e, LoadError::Shape),
    })?;
    let item = canonical_cbor(&resp)?;
    hypergraph_of(&item)
}

/// Dynamically compile a named benchmark circuit in Lean via `dsigc compile-model`.
pub fn bench_circuit(name: &str) -> Result<OpenHypergraph, LoadError> {
    model_circuit(name)
}

/// A Lean-compiled training step (`Dsig.Hypergraph.trainingStep`).
#[derive(Clone, Debug)]
pub struct PinnedStep {
    pub name: String,
    pub source: String,
    pub n_params: usize,
    pub eta: Fp,
    /// Inputs `W ++ x ++ t`, outputs `y ++ [L] ++ g_W ++ g_x ++ W'`.
    pub hg: OpenHypergraph,
}

/// Dynamically compile the training step (`Dsig.Hypergraph.trainingStep`) of ANY hypergraph `f`
/// with `n_params` trainable parameters and learning rate `eta` via `dsigc training-step`.
pub fn step_of(f: &OpenHypergraph, n_params: usize, eta: Fp) -> Result<PinnedStep, LoadError> {
    let (n_in, n_out) = (f.inputs.len(), f.outputs.len());
    if n_params > n_in || f.input_sorts().iter().chain(&f.output_sorts()).any(|s| *s != Sort::Field) {
        return Err(LoadError::Step);
    }
    let mut buf = CborBuf::with_capacity(128 + f.ops.len() * 8 + f.params.len() * 8);
    buf.array_head(3);
    write_hg_dcbor(&mut buf, f);
    buf.uint(n_params as u64);
    buf.uint(eta.value());
    let resp = call(CMD_TRAINING_STEP, &buf.into_bytes()).map_err(|e| LoadError::of_exchange(e, LoadError::Step))?;
    let item = canonical_cbor(&resp)?;
    let hg = hypergraph_of(&item)?;
    if hg.inputs.len() != n_in + n_out
        || hg.outputs.len() != n_out + 1 + n_in + n_params
        || hg.input_sorts().iter().chain(&hg.output_sorts()).any(|s| *s != Sort::Field)
    {
        return Err(LoadError::Step);
    }
    Ok(PinnedStep {
        name: String::new(),
        source: String::new(),
        n_params,
        eta,
        hg,
    })
}

/// Dynamically compile the chain link (`Dsig.Hypergraph.chainLink`) of ANY hypergraph `f`
/// with `n_params` trainable parameters and learning rate `eta` via `dsigc chain-link`.
pub fn link_of(f: &OpenHypergraph, n_params: usize, eta: Fp) -> Result<OpenHypergraph, LoadError> {
    let (n_in, n_out) = (f.inputs.len(), f.outputs.len());
    if n_params > n_in || f.input_sorts().iter().chain(&f.output_sorts()).any(|s| *s != Sort::Field) {
        return Err(LoadError::Step);
    }
    let mut buf = CborBuf::with_capacity(128 + f.ops.len() * 8 + f.params.len() * 8);
    buf.array_head(3);
    write_hg_dcbor(&mut buf, f);
    buf.uint(n_params as u64);
    buf.uint(eta.value());
    let resp = call(CMD_CHAIN_LINK, &buf.into_bytes()).map_err(|e| LoadError::of_exchange(e, LoadError::Step))?;
    let item = canonical_cbor(&resp)?;
    let link = hypergraph_of(&item)?;
    if link.inputs.len() != n_params + n_in + n_out
        || link.outputs.len() != 1 + n_params
        || link.input_sorts().iter().chain(&link.output_sorts()).any(|s| *s != Sort::Field)
    {
        return Err(LoadError::Step);
    }
    Ok(link)
}

/// Dynamically compile the reverse-mode AD optic (`Dsig.Hypergraph.toOptic`) of ANY hypergraph
/// `hg` via `dsigc to-optic`.
pub fn optic_of(hg: &OpenHypergraph) -> Result<OpticHypergraph, LoadError> {
    let req = encode_hg_dcbor(hg);
    let resp = call(CMD_TO_OPTIC, &req).map_err(|e| LoadError::of_exchange(e, LoadError::Optic))?;
    let item = canonical_cbor(&resp)?;
    match array(&item)? {
        [f, r, res] => optic_of_entry(hypergraph_of(f)?, hypergraph_of(r)?, u32s(res)?),
        _ => Err(LoadError::Shape),
    }
}

/// Alias for [`optic_of`]: dynamically compiles `(fwd, rev, residuals)` via Lean `toOptic`.
pub use optic_of as to_optic;
