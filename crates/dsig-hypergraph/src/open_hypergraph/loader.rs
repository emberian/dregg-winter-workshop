//! The pinned loader of Lean-emitted hypergraphs (`lean/Dsig/Hypergraph/Encode.lean`).
//!
//! A hypergraph file is RFC 8949 §4.2 canonical CBOR. [`load_pinned_bundle`] checks
//! `TurboSHAKE256(bytes, 0x21, 32)` against the expected pin before parsing a byte, requires the
//! bytes to be the canonical re-encoding of what they decode to, reads every field of
//! [`OpenHypergraph`] exactly as `Dsig.Hypergraph.encodeHg` writes it, and accepts the result only
//! if it passes [`OpenHypergraph::validate`] and is functional and acyclic
//! ([`OpenHypergraph::stratify_parallel_layers`]) with its edges listed in a topological order
//! (every source an input or a target of an earlier edge): exactly `Hg.wf` and `Hg.ordered` of the
//! Lean side, the hypotheses of `evalWires_holds`, `evalWires_unique` and `evalWires_complete`.
//!
//! [`load_pinned_optics`] loads the optics `Dsig.Hypergraph.toOptic` emits
//! (`lean/Dsig/Hypergraph/OpticEmit.lean`): both legs pass the same checks, and the legs must fit
//! together (the forward leg's outputs end with the residual wires, the reverse leg takes one input
//! per residual and per output and returns one cotangent per input). `toOptic_vjp` proves that
//! every emitted reverse leg computes `J^T q`; Rust derives no adjoint itself, [`optic_of`] only
//! looks one up.

use dsig_field::Fp;
use dsig_field::dcbor::{self, Cbor};
use dsig_field::keccak::turboshake256;

use super::{HgError, Op, OpenHypergraph, Sort, WireId};
use crate::optic_adjoint::OpticHypergraph;

/// The test-circuit bundle (`Dsig.Hypergraph.hgBundle`, written by `lake exe dsig-emit`).
pub const TEST_CIRCUITS_CBOR: &[u8] = include_bytes!("../../descriptors/test_circuits.dsig.cbor");
/// `TurboSHAKE256(TEST_CIRCUITS_CBOR, 0x21, 32)`.
pub const TEST_CIRCUITS_PIN: &str = "871730496b98848c89c528a71a76438f909faa38f6e9ee901676beb2015e4b19";

/// The optics of the differentiated test circuits (`Dsig.Hypergraph.opticFixtures`).
pub const OPTICS_CBOR: &[u8] = include_bytes!("../../descriptors/optics.dsig.cbor");
/// `TurboSHAKE256(OPTICS_CBOR, 0x21, 32)`.
pub const OPTICS_PIN: &str = "311078e71d8d7a7f613213d0560a070bd3b10e68c27285ccf0fe4ed2f87f7ca7";

/// The model circuits: the rotated Hadamard and LoRA-on-Bonsai blocks of the tests, and the LoRA
/// forward of `agentic_pipeline` (`Dsig.Hypergraph.modelBundle`).
pub const MODEL_CIRCUITS_CBOR: &[u8] = include_bytes!("../../descriptors/model_circuits.dsig.cbor");
/// `TurboSHAKE256(MODEL_CIRCUITS_CBOR, 0x21, 32)`.
pub const MODEL_CIRCUITS_PIN: &str = "88df7e002f3a899d0c5c23765408a142765ae6d85f82216cb5822848f8efcf6c";

/// The optics of the model circuits (`Dsig.Hypergraph.modelOptics`).
pub const MODEL_OPTICS_CBOR: &[u8] = include_bytes!("../../descriptors/model_optics.dsig.cbor");
/// `TurboSHAKE256(MODEL_OPTICS_CBOR, 0x21, 32)`.
pub const MODEL_OPTICS_PIN: &str = "bb794485ab3fcdbcf3e9e4c02b087d245b8743559bce11d79a4d596bbaf35e83";

/// The training steps (`Dsig.Hypergraph.stepFixtures`).
pub const TRAINING_STEPS_CBOR: &[u8] = include_bytes!("../../descriptors/training_steps.dsig.cbor");
/// `TurboSHAKE256(TRAINING_STEPS_CBOR, 0x21, 32)`.
pub const TRAINING_STEPS_PIN: &str = "05b7e826ca33ef2bb538166f208b2bc305cef55ec396156da98559b2314b9c26";

/// The links of the chained-training steps (`Dsig.Hypergraph.linkFixtures`).
pub const CHAIN_LINKS_CBOR: &[u8] = include_bytes!("../../descriptors/chain_links.dsig.cbor");
/// `TurboSHAKE256(CHAIN_LINKS_CBOR, 0x21, 32)`.
pub const CHAIN_LINKS_PIN: &str = "3c39a3bd3a9440e3602946db744c78b825dd7c889dc20c1a14d5489569424f37";

/// The circuits of `examples/bench.rs` (`Dsig.Hypergraph.benchBundle`); loaded only by the bench.
pub const BENCH_CIRCUITS_CBOR: &[u8] = include_bytes!("../../descriptors/bench_circuits.dsig.cbor");
/// `TurboSHAKE256(BENCH_CIRCUITS_CBOR, 0x21, 32)`.
pub const BENCH_CIRCUITS_PIN: &str = "f9635ae8d43ce3617d46ed8be053a33a94cdf280aa58fcd9551c53103c14e877";

/// The optic of the bench recurrence (`Dsig.Hypergraph.benchOptics`).
pub const BENCH_OPTICS_CBOR: &[u8] = include_bytes!("../../descriptors/bench_optics.dsig.cbor");
/// `TurboSHAKE256(BENCH_OPTICS_CBOR, 0x21, 32)`.
pub const BENCH_OPTICS_PIN: &str = "000fca1a37015a9d0352a05e3bc040e3571f4c2bd62ef65183d2310ceb83359f";

const MAX_BYTES: usize = 1 << 24;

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
    /// No fixture of that name in the bundle.
    Name,
    /// Edge `edge` reads a wire that no input or earlier edge drives (`Hg.ordered` fails).
    Order { edge: usize },
    /// The two legs of an optic do not fit together.
    Optic,
    /// No pinned optic has this hypergraph as its source.
    Unpinned,
    /// A training step does not fit its source (boundary lengths, sorts or parameter count).
    Step,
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

/// Pin check, then canonical decode.
pub(crate) fn pinned_cbor(bytes: &[u8], pin_hex: &str) -> Result<Cbor, LoadError> {
    digested_cbor(bytes, &parse_pin(pin_hex)?)
}

/// [`pinned_cbor`] against a digest given as bytes.
pub(crate) fn digested_cbor(bytes: &[u8], want: &[u8; 32]) -> Result<Cbor, LoadError> {
    let mut got = [0u8; 32];
    turboshake256(bytes, 0x21, &mut got);
    if got.iter().zip(want).fold(0u8, |acc, (a, b)| acc | (a ^ b)) != 0 {
        return Err(LoadError::Pin);
    }
    if bytes.len() > MAX_BYTES {
        return Err(LoadError::Cbor);
    }
    let item = dcbor::decode(bytes).ok_or(LoadError::Cbor)?;
    if dcbor::encode_to_vec(&item) != bytes {
        return Err(LoadError::Cbor);
    }
    Ok(item)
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

/// `[tag, fields..]` as `Dsig.Hypergraph.encodeOp` writes it. Dimensions are `u32`, and the
/// port counts they imply must fit a `u32` too (the Lean `Hg.wf` bound), so that
/// [`Op::arity`] cannot overflow on a loaded op.
fn op_of(c: &Cbor) -> Result<Op, LoadError> {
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

/// One `Dsig.Hypergraph.encodeHg` map.
/// A hypergraph from its netlist: wire sorts, edges `(op, payload, sources, targets)` in list
/// order with each payload of its op's length at the offset its op names (payloads laid out in
/// edge order), and the two legs; refused unless it passes `validate`. The constructor for netlists read from the
/// Lean term of a pinned region (`pancake_catena_weld::region_of_lean_term`).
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
    // `Hg.ordered`: the edge list itself is a topological order. (Single drivers and full
    // coverage are already checked by `producers` inside the layering.)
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

/// One optic entry: the legs fit together (see the module docs).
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

/// The pinned model bundle, loaded once.
pub fn model_circuits() -> &'static [(String, OpenHypergraph)] {
    static BUNDLE: std::sync::OnceLock<Vec<(String, OpenHypergraph)>> = std::sync::OnceLock::new();
    BUNDLE.get_or_init(|| load_pinned_bundle(MODEL_CIRCUITS_CBOR, MODEL_CIRCUITS_PIN).expect("the pinned model bundle loads"))
}

/// A named circuit of the pinned model bundle.
pub fn model_circuit(name: &str) -> Result<OpenHypergraph, LoadError> {
    model_circuits().iter().find(|(n, _)| n == name).map(|(_, g)| g.clone()).ok_or(LoadError::Name)
}

/// The pinned model optic bundle, loaded once.
pub fn model_optics() -> &'static [(String, OpticHypergraph)] {
    static BUNDLE: std::sync::OnceLock<Vec<(String, OpticHypergraph)>> = std::sync::OnceLock::new();
    BUNDLE.get_or_init(|| load_pinned_optics(MODEL_OPTICS_CBOR, MODEL_OPTICS_PIN).expect("the pinned model optic bundle loads"))
}

/// The pinned bench bundle, loaded once.
pub fn bench_circuits() -> &'static [(String, OpenHypergraph)] {
    static BUNDLE: std::sync::OnceLock<Vec<(String, OpenHypergraph)>> = std::sync::OnceLock::new();
    BUNDLE.get_or_init(|| load_pinned_bundle(BENCH_CIRCUITS_CBOR, BENCH_CIRCUITS_PIN).expect("the pinned bench bundle loads"))
}

/// A named circuit of the pinned bench bundle.
pub fn bench_circuit(name: &str) -> Result<OpenHypergraph, LoadError> {
    bench_circuits().iter().find(|(n, _)| n == name).map(|(_, g)| g.clone()).ok_or(LoadError::Name)
}

/// The pinned bench optic bundle, loaded once.
pub fn bench_optics() -> &'static [(String, OpticHypergraph)] {
    static BUNDLE: std::sync::OnceLock<Vec<(String, OpticHypergraph)>> = std::sync::OnceLock::new();
    BUNDLE.get_or_init(|| load_pinned_optics(BENCH_OPTICS_CBOR, BENCH_OPTICS_PIN).expect("the pinned bench optic bundle loads"))
}

/// A named circuit of the test or the model bundle.
fn pinned_circuit(name: &str) -> Option<&'static OpenHypergraph> {
    test_circuits().iter().chain(model_circuits()).find(|(n, _)| n == name).map(|(_, g)| g)
}

/// A Lean-emitted training step (`Dsig.Hypergraph.trainingStep`) of the source circuit `source`.
#[derive(Clone, Debug)]
pub struct PinnedStep {
    pub name: String,
    /// The name of the source circuit in the test or the model bundle.
    pub source: String,
    pub n_params: usize,
    pub eta: Fp,
    /// Inputs `W ++ x ++ t`, outputs `y ++ [L] ++ g_W ++ g_x ++ W'`.
    pub hg: OpenHypergraph,
}

/// Load a pinned step bundle `[[name, source, n_params, eta, step], ..]`
/// (`Dsig.Hypergraph.encodeStepBundle`). Every source must be a pinned circuit, and the step's
/// boundary must be the one `trainingStep` gives it: `inputs = |src.inputs| + |src.outputs|`,
/// `outputs = |y| + 1 + |src.inputs| + n_params`, all `Field`, with `n_params <= |src.inputs|`.
/// These are shape checks against an emitter mistake; that the step IS `trainingStep` of its
/// source is what the pin fixes (the bytes the Lean emitter wrote after `stepChecks`).
pub fn load_pinned_steps(bytes: &[u8], pin_hex: &str) -> Result<Vec<PinnedStep>, LoadError> {
    let item = pinned_cbor(bytes, pin_hex)?;
    array(&item)?
        .iter()
        .map(|entry| match array(entry)? {
            [Cbor::Text(name), Cbor::Text(source), n_params, eta, g] => {
                let name = String::from_utf8(name.clone()).map_err(|_| LoadError::Shape)?;
                let source = String::from_utf8(source.clone()).map_err(|_| LoadError::Shape)?;
                let n_params = usize::try_from(uint(n_params)?).map_err(|_| LoadError::Shape)?;
                let eta = fp_of(eta)?;
                let hg = hypergraph_of(g)?;
                let src = pinned_circuit(&source).ok_or(LoadError::Name)?;
                let (n_in, n_out) = (src.inputs.len(), src.outputs.len());
                if n_params > n_in
                    || hg.inputs.len() != n_in + n_out
                    || hg.outputs.len() != n_out + 1 + n_in + n_params
                    || hg.input_sorts().iter().chain(&hg.output_sorts()).any(|s| *s != Sort::Field)
                {
                    return Err(LoadError::Step);
                }
                Ok(PinnedStep { name, source, n_params, eta, hg })
            }
            _ => Err(LoadError::Shape),
        })
        .collect()
}

/// The pinned training steps, loaded once.
pub fn training_steps() -> &'static [PinnedStep] {
    static BUNDLE: std::sync::OnceLock<Vec<PinnedStep>> = std::sync::OnceLock::new();
    BUNDLE.get_or_init(|| load_pinned_steps(TRAINING_STEPS_CBOR, TRAINING_STEPS_PIN).expect("the pinned step bundle loads"))
}

/// The pinned step of `f` with `n_params` parameters and learning rate `eta`.
pub fn step_of(f: &OpenHypergraph, n_params: usize, eta: Fp) -> Result<&'static PinnedStep, LoadError> {
    training_steps()
        .iter()
        .find(|s| s.n_params == n_params && s.eta == eta && pinned_circuit(&s.source).is_some_and(|src| src == f))
        .ok_or(LoadError::Unpinned)
}

/// Load a pinned link bundle `[[name, step, link], ..]` (`Dsig.Hypergraph.encodeLinkBundle`):
/// every step must be a pinned training step, and the link's boundary the one `chainLink` gives
/// it: inputs `W ++ W_next ++ x ++ t`, outputs `[L] ++ (W' - W_next)`, all `Field`.
/// As for steps, these are shape checks; the pin fixes that the link is `chainLink` of its step.
pub fn load_pinned_links(bytes: &[u8], pin_hex: &str) -> Result<Vec<(String, String, OpenHypergraph)>, LoadError> {
    let item = pinned_cbor(bytes, pin_hex)?;
    array(&item)?
        .iter()
        .map(|entry| match array(entry)? {
            [Cbor::Text(name), Cbor::Text(step), g] => {
                let name = String::from_utf8(name.clone()).map_err(|_| LoadError::Shape)?;
                let step = String::from_utf8(step.clone()).map_err(|_| LoadError::Shape)?;
                let link = hypergraph_of(g)?;
                let s = training_steps().iter().find(|s| s.name == step).ok_or(LoadError::Name)?;
                let p = s.n_params;
                if link.inputs.len() != p + s.hg.inputs.len()
                    || link.outputs.len() != 1 + p
                    || link.input_sorts().iter().chain(&link.output_sorts()).any(|s| *s != Sort::Field)
                {
                    return Err(LoadError::Step);
                }
                Ok((name, step, link))
            }
            _ => Err(LoadError::Shape),
        })
        .collect()
}

/// The pinned chain links, loaded once.
pub fn chain_links() -> &'static [(String, String, OpenHypergraph)] {
    static BUNDLE: std::sync::OnceLock<Vec<(String, String, OpenHypergraph)>> = std::sync::OnceLock::new();
    BUNDLE.get_or_init(|| load_pinned_links(CHAIN_LINKS_CBOR, CHAIN_LINKS_PIN).expect("the pinned link bundle loads"))
}

/// The pinned link of the pinned step `step`.
pub fn link_of(step: &str) -> Result<&'static OpenHypergraph, LoadError> {
    chain_links().iter().find(|(_, s, _)| s == step).map(|(_, _, g)| g).ok_or(LoadError::Unpinned)
}

/// The pinned optic whose source is `hg` (its forward leg without the residual outputs).
pub fn optic_of(hg: &OpenHypergraph) -> Result<OpticHypergraph, LoadError> {
    let source_is = |o: &&OpticHypergraph| {
        let f = &o.fwd;
        let n_out = f.outputs.len() - o.residual_wires.len();
        f.wires == hg.wires
            && f.ops == hg.ops
            && f.s_offsets == hg.s_offsets
            && f.s_wires == hg.s_wires
            && f.t_offsets == hg.t_offsets
            && f.t_wires == hg.t_wires
            && f.inputs == hg.inputs
            && f.params == hg.params
            && f.outputs[..n_out] == hg.outputs[..]
    };
    let pinned = |b: &'static [(String, OpticHypergraph)]| b.iter().map(|(_, o)| o).find(|o| source_is(o)).cloned();
    // The bench bundle is large and loaded only if no test or model optic matches.
    pinned(test_optics()).or_else(|| pinned(model_optics())).or_else(|| pinned(bench_optics())).ok_or(LoadError::Unpinned)
}
