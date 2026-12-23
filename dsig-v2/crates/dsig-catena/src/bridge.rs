//! The bridge from upstream `catena-lang` graphs to the Lean compiler `dsigc`.
//!
//! [`encode_program`] writes `report.unpacked_products` as canonical dCBOR; `dsigc`
//! (`Dsig.Compiler.CatenaLower`) classifies the operations, lowers them to a `WRegion` or a
//! [`Region`], or evaluates them. No operation is interpreted on this side.
//!
//! A lowering is keyed by the digest of the compiled program ([`program_digest`]) and the
//! definition's name, so its result can be pinned (`dsig_hypergraph::dsigc::export_pins`): a
//! process holding a bundle with that key lowers the kernel without a `dsigc` binary, and
//! `examples/pin_kernels.rs` writes the bundle `dsig-hypergraph` ships. Evaluation through
//! `dsigc` ([`eval_words`], [`eval_memory`], [`eval_wregion`]) is not pinned; a lowered [`Region`]
//! evaluates in Rust (`Region::eval`).

use dsig_field::dcbor::{Cbor, decode as decode_cbor};
use dsig_field::keccak::turboshake256;
use dsig_hypergraph::dsigc::{
    CMD_EVAL_CATENA, CMD_EVAL_WREGION, CMD_LOAD_CATENA_PROG, CMD_LOWER_CATENA_REGION,
    CMD_LOWER_CATENA_SLAB, CMD_LOWER_CATENA_WREGION, CborBuf, DsigcError, call_keyed, call_uncached,
    call_uncached_with_gen, current_generation,
};
use dsig_hypergraph::pancake_catena_weld::{Region, region_of_lean_term};
use hexpr::Operation;
use metacat::tree::Tree;

use crate::{CatenaError, CatenaProgram, RuntimeTerm};

/// Upstream object type of a graph node.
pub type Obj = Tree<(), Operation>;

/// A lowered `Dsig.Compiler.WRegion.WRegion`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WRegionArtifact {
    /// Canonical dCBOR of the Lean `Dsig.Compiler.WRegion.WRegion`.
    pub dcbor: Vec<u8>,
    pub num_inputs: usize,
    pub num_outputs: usize,
    pub node_count: usize,
    pub has_ram_ports: bool,
    pub has_shout_ports: bool,
}

/// A kernel as a slab circuit over all 64-bit words. Its public words are the inputs named when it was
/// lowered, then the outputs; it has a witness exactly on the runs of the lowered region, which stop at a
/// failed assertion (Lean `Dsig.Compiler.WRegion.Slab.compileOpt_sat_iff`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlabKernel {
    /// The circuit (`SLBC`), its digest the verifying key.
    pub slbc: Vec<u8>,
    /// The order in which a prover computes the words from the inputs (`SLRN`, whose values are the inputs).
    pub slrn: Vec<u8>,
    pub num_inputs: usize,
    pub num_outputs: usize,
    pub num_words: usize,
    pub and_rows: usize,
    pub mul_rows: usize,
}

/// Memory as `(address, cell)` pairs; an absent cell holds `0`. A cell is one element of the
/// smallest size the kernel's memory operations touch.
pub type Memory = Vec<(u64, u64)>;

/// A run of a [`WRegionArtifact`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WRegionEvalOutput {
    pub outputs: Vec<u64>,
    pub extracted_angelic_witnesses: Vec<u64>,
    pub ram_trace_len: usize,
    pub shout_trace_len: usize,
    /// The cells given and those written, in address order, after the run.
    pub memory: Memory,
}

fn write_obj(buf: &mut CborBuf, obj: &Obj) {
    match obj {
        Tree::Empty => {
            buf.array_head(1);
            buf.uint(0);
        }
        Tree::Leaf(id, ()) => {
            buf.array_head(2);
            buf.uint(1);
            buf.uint(*id as u64);
        }
        Tree::Node(op, arity, args) => {
            buf.array_head(4);
            buf.uint(2);
            buf.text(op.as_str());
            buf.uint(*arity as u64);
            buf.array_head(args.len());
            for a in args {
                write_obj(buf, a);
            }
        }
    }
}

fn write_term(buf: &mut CborBuf, name: &str, term: &RuntimeTerm) {
    let g = &term.hypergraph;
    buf.array_head(6);
    buf.text(name);
    buf.array_head(g.nodes.len());
    for n in &g.nodes {
        write_obj(buf, n);
    }
    buf.array_head(g.edges.len());
    for (edge, adj) in g.edges.iter().zip(&g.adjacency) {
        buf.array_head(5);
        buf.text(edge.operation.as_str());
        buf.array_head(edge.source_sizes.len());
        for &s in &edge.source_sizes {
            buf.uint(s as u64);
        }
        buf.array_head(edge.target_sizes.len());
        for &t in &edge.target_sizes {
            buf.uint(t as u64);
        }
        buf.array_head(adj.sources.len());
        for s in &adj.sources {
            buf.uint(s.0 as u64);
        }
        buf.array_head(adj.targets.len());
        for t in &adj.targets {
            buf.uint(t.0 as u64);
        }
    }
    buf.array_head(term.sources.len());
    for s in &term.sources {
        buf.uint(s.0 as u64);
    }
    buf.array_head(term.targets.len());
    for t in &term.targets {
        buf.uint(t.0 as u64);
    }
    buf.uint(u64::from(g.quotient.0.is_empty()));
}

fn write_memory(buf: &mut CborBuf, memory: &[(u64, u64)]) {
    buf.array_head(memory.len());
    for &(a, v) in memory {
        buf.array_head(2);
        buf.uint(a);
        buf.uint(v);
    }
}

fn read_words(xs: &[Cbor]) -> Result<Vec<u64>, CatenaError> {
    xs.iter()
        .map(|c| match c {
            Cbor::Uint(v) => Ok(*v),
            _ => Err(CatenaError::Graph("dsigc: expected a word".into())),
        })
        .collect()
}

fn read_memory(xs: &[Cbor]) -> Result<Memory, CatenaError> {
    xs.iter()
        .map(|c| match c {
            Cbor::Array(p) => match p.as_slice() {
                [Cbor::Uint(a), Cbor::Uint(v)] => Ok((*a, *v)),
                _ => Err(CatenaError::Graph("dsigc: expected a memory cell".into())),
            },
            _ => Err(CatenaError::Graph("dsigc: expected a memory cell".into())),
        })
        .collect()
}

/// `prog`'s runtime definitions (`report.unpacked_products`) and lowered entry names as canonical
/// dCBOR (RFC 8949 §4.2).
pub(crate) fn encode_program(prog: &CatenaProgram) -> Result<Vec<u8>, CatenaError> {
    let names = prog.definition_names();
    let mut terms: Vec<(&str, &RuntimeTerm)> = Vec::with_capacity(names.len());
    for name in &names {
        if let Some(t) = prog.runtime_term(name)? {
            terms.push((name.as_str(), t));
        }
    }
    let mut buf = CborBuf::with_capacity(1024);
    buf.array_head(2);
    buf.array_head(terms.len());
    for (name, term) in terms {
        write_term(&mut buf, name, term);
    }
    let entries = prog.lowered_entries();
    buf.array_head(entries.len());
    for e in entries {
        buf.text(e);
    }
    Ok(buf.into_bytes())
}

fn map_dsigc_err(e: DsigcError) -> CatenaError {
    match e {
        DsigcError::Compiler(msg) => {
            if let Some(rest) = msg.strip_prefix("DEF|") {
                CatenaError::Definition(rest.to_owned())
            } else if let Some(rest) = msg.strip_prefix("TRAP|") {
                CatenaError::Trap(rest.to_owned())
            } else if let Some(rest) = msg.strip_prefix("GRAPH|") {
                CatenaError::Graph(rest.to_owned())
            } else if let Some(rest) = msg.strip_prefix("UNSUPPORTED|") {
                let (op, reason) = rest.split_once('|').unwrap_or(("", rest));
                CatenaError::Unsupported {
                    op: op.to_owned(),
                    reason: reason.to_owned(),
                }
            } else {
                CatenaError::Graph(format!("dsigc: {msg}"))
            }
        }
        other => CatenaError::Graph(format!("dsigc bridge: {other}")),
    }
}

/// The pinned digest of a compiled program: `TurboSHAKE256(encode_program(prog), 0x21, 32)`,
/// over every runtime graph upstream produced and the entry points it lowered. Two programs with
/// the same digest hand the Lean lowering the same bytes.
pub fn program_digest(prog: &CatenaProgram) -> Result<[u8; 32], CatenaError> {
    let mut out = [0u8; 32];
    turboshake256(&encode_program(prog)?, 0x21, &mut out);
    Ok(out)
}

/// The start of a lowering's key in the pin bundle (`dsig_hypergraph::dsigc::call_keyed`): the
/// first two items of a three-item array, `program digest` and `definition`. The wire request
/// names a per-process handle instead, so it cannot be the key.
fn pin_key(prog: &CatenaProgram, def: &str) -> Result<CborBuf, CatenaError> {
    let mut key = CborBuf::with_capacity(def.len() + 48);
    key.array_head(3);
    key.bytes(&program_digest(prog)?);
    key.text(def);
    Ok(key)
}

/// The pin-bundle key of [`catena_to_region`]`(prog, def)`.
pub fn region_pin_key(prog: &CatenaProgram, def: &str) -> Result<Vec<u8>, CatenaError> {
    let mut key = pin_key(prog, def)?;
    key.uint(0);
    Ok(key.into_bytes())
}

/// An error of this crate as the compiler-error text [`map_dsigc_err`] reads back.
fn compiler_text(e: &CatenaError) -> String {
    match e {
        CatenaError::Definition(m) => format!("DEF|{m}"),
        CatenaError::Trap(m) => format!("TRAP|{m}"),
        CatenaError::Graph(m) => format!("GRAPH|{m}"),
        CatenaError::Unsupported { op, reason } => format!("UNSUPPORTED|{op}|{reason}"),
        other => format!("GRAPH|{other}"),
    }
}

fn ensure_loaded_handle(prog: &CatenaProgram) -> Result<u64, CatenaError> {
    let cur_gen = current_generation();
    if let Some((generation, handle)) = prog.cached_dsigc_handle() {
        if generation == cur_gen && cur_gen != 0 {
            return Ok(handle);
        }
    }
    let bytes = encode_program(prog)?;
    let (resp, generation) =
        call_uncached_with_gen(CMD_LOAD_CATENA_PROG, &bytes).map_err(map_dsigc_err)?;
    let Cbor::Uint(handle) = decode_cbor(&resp)
        .ok_or_else(|| CatenaError::Graph("dsigc load-catena returned invalid dCBOR".into()))?
    else {
        return Err(CatenaError::Graph("dsigc load-catena expected handle uint".into()));
    };
    prog.set_dsigc_handle(generation, handle);
    Ok(handle)
}

/// Lower the compiled definition `def` to a `WRegion` (`CatenaLower.lowerCatenaProgToWRegion`).
///
/// With `allow_ram_deref`, `unsafe.launch`, `global_read` and `global_write` are lowered, the last
/// two to RAM ports; without it they are refused.
pub fn catena_to_wregion(
    prog: &CatenaProgram,
    def: &str,
    allow_ram_deref: bool,
) -> Result<WRegionArtifact, CatenaError> {
    let mut key = pin_key(prog, def)?;
    key.uint(u64::from(allow_ram_deref));
    let resp = call_keyed(CMD_LOWER_CATENA_WREGION, &key.into_bytes(), || {
        let handle = ensure_loaded_handle(prog).map_err(|e| DsigcError::Compiler(compiler_text(&e)))?;
        let mut buf = CborBuf::with_capacity(def.len() + 24);
        buf.array_head(3);
        buf.uint(handle);
        buf.text(def);
        buf.uint(u64::from(allow_ram_deref));
        call_uncached(CMD_LOWER_CATENA_WREGION, &buf.into_bytes())
    })
    .map_err(map_dsigc_err)?;
    let Cbor::Array(items) = decode_cbor(&resp)
        .ok_or_else(|| CatenaError::Graph("dsigc lower-catena-wregion returned invalid dCBOR".into()))?
    else {
        return Err(CatenaError::Graph("dsigc lower-catena-wregion expected array".into()));
    };
    let [wr_cbor, Cbor::Uint(nin), Cbor::Uint(nout), Cbor::Uint(ncnt), Cbor::Uint(hram), Cbor::Uint(hsh)] =
        items.as_slice()
    else {
        return Err(CatenaError::Graph("dsigc lower-catena-wregion malformed tuple".into()));
    };
    let mut dcbor = Vec::new();
    dsig_field::dcbor::encode(wr_cbor, &mut dcbor);
    Ok(WRegionArtifact {
        dcbor,
        num_inputs: *nin as usize,
        num_outputs: *nout as usize,
        node_count: *ncnt as usize,
        has_ram_ports: *hram != 0,
        has_shout_ports: *hsh != 0,
    })
}

/// Lower the compiled definition `def`, which must not touch memory, to a slab circuit whose public words are
/// the inputs at `public_inputs`, then the outputs.
pub fn catena_to_slab(prog: &CatenaProgram, def: &str, public_inputs: &[usize]) -> Result<SlabKernel, CatenaError> {
    let write_public = |buf: &mut CborBuf| {
        buf.array_head(public_inputs.len());
        for &i in public_inputs {
            buf.uint(i as u64);
        }
    };
    let mut key = pin_key(prog, def)?;
    write_public(&mut key);
    let resp = call_keyed(CMD_LOWER_CATENA_SLAB, &key.into_bytes(), || {
        let handle = ensure_loaded_handle(prog).map_err(|e| DsigcError::Compiler(compiler_text(&e)))?;
        let mut buf = CborBuf::with_capacity(def.len() + 24 + 9 * public_inputs.len());
        buf.array_head(3);
        buf.uint(handle);
        buf.text(def);
        write_public(&mut buf);
        call_uncached(CMD_LOWER_CATENA_SLAB, &buf.into_bytes())
    })
    .map_err(map_dsigc_err)?;
    let malformed = || CatenaError::Graph("dsigc lower-catena-slab malformed response".into());
    let Some(Cbor::Array(items)) = decode_cbor(&resp) else { return Err(malformed()) };
    let Ok([Cbor::Bytes(slbc), Cbor::Bytes(slrn), Cbor::Uint(nin), Cbor::Uint(nout), Cbor::Uint(words), Cbor::Uint(ands), Cbor::Uint(muls)]) =
        <[Cbor; 7]>::try_from(items)
    else {
        return Err(malformed());
    };
    Ok(SlabKernel {
        slbc,
        slrn,
        num_inputs: nin as usize,
        num_outputs: nout as usize,
        num_words: words as usize,
        and_rows: ands as usize,
        mul_rows: muls as usize,
    })
}

/// Run `wr` (`WRegion.eval`) from `memory`, with the public tables of its `shoutRead`s and the words
/// its `angelicWitness`es take.
pub fn eval_wregion(
    wr: &WRegionArtifact,
    inputs: &[u64],
    tables: &[&[u64]],
    angelic: &[u64],
    memory: &[(u64, u64)],
) -> Result<WRegionEvalOutput, CatenaError> {
    let mut buf = CborBuf::with_capacity(wr.dcbor.len() + 64 + 12 * memory.len());
    buf.array_head(5);
    buf.raw(&wr.dcbor);
    buf.array_head(inputs.len());
    for &x in inputs {
        buf.uint(x);
    }
    buf.array_head(tables.len());
    for tbl in tables {
        buf.array_head(tbl.len());
        for &v in *tbl {
            buf.uint(v);
        }
    }
    buf.array_head(angelic.len());
    for &w in angelic {
        buf.uint(w);
    }
    write_memory(&mut buf, memory);
    let resp = call_uncached(CMD_EVAL_WREGION, &buf.into_bytes()).map_err(map_dsigc_err)?;
    let Cbor::Array(items) = decode_cbor(&resp)
        .ok_or_else(|| CatenaError::Graph("dsigc eval-wregion returned invalid dCBOR".into()))?
    else {
        return Err(CatenaError::Graph("dsigc eval-wregion expected array".into()));
    };
    let [
        Cbor::Array(outs),
        Cbor::Array(taken),
        Cbor::Uint(ram_len),
        Cbor::Uint(shout_len),
        Cbor::Array(cells),
    ] = items.as_slice()
    else {
        return Err(CatenaError::Graph("dsigc eval-wregion malformed response".into()));
    };
    Ok(WRegionEvalOutput {
        outputs: read_words(outs)?,
        extracted_angelic_witnesses: read_words(taken)?,
        ram_trace_len: *ram_len as usize,
        shout_trace_len: *shout_len as usize,
        memory: read_memory(cells)?,
    })
}

/// Lower the compiled definition `def`, which must not touch memory, to a [`Region`]
/// (`CatenaLower.lowerCatenaProgToWeldRegion`).
pub fn catena_to_region(prog: &CatenaProgram, def: &str) -> Result<Region, CatenaError> {
    let resp = call_keyed(CMD_LOWER_CATENA_REGION, &region_pin_key(prog, def)?, || {
        let handle = ensure_loaded_handle(prog).map_err(|e| DsigcError::Compiler(compiler_text(&e)))?;
        let mut buf = CborBuf::with_capacity(def.len() + 16);
        buf.array_head(2);
        buf.uint(handle);
        buf.text(def);
        call_uncached(CMD_LOWER_CATENA_REGION, &buf.into_bytes())
    })
    .map_err(map_dsigc_err)?;
    let Cbor::Text(term_bytes) = decode_cbor(&resp)
        .ok_or_else(|| CatenaError::Graph("dsigc lower-catena-region returned invalid dCBOR".into()))?
    else {
        return Err(CatenaError::Graph("dsigc lower-catena-region expected Lean term text".into()));
    };
    let term = String::from_utf8(term_bytes)
        .map_err(|_| CatenaError::Graph("dsigc lower-catena-region returned invalid UTF-8".into()))?;
    let region = region_of_lean_term(&term)?;
    region.check()?;
    Ok(region)
}

/// Evaluate the compiled definition `def` on its flattened input words from `memory`, with C and
/// IEEE-754 arithmetic (`CatenaLower.evalCatenaProgMem`): the outputs and the memory afterwards.
/// A launch runs its threads one after another.
pub fn eval_memory(
    prog: &CatenaProgram,
    def: &str,
    inputs: &[u64],
    memory: &[(u64, u64)],
) -> Result<(Vec<u64>, Memory), CatenaError> {
    let handle = ensure_loaded_handle(prog)?;
    let mut buf = CborBuf::with_capacity(def.len() + 24 + inputs.len() * 9 + 12 * memory.len());
    buf.array_head(4);
    buf.uint(handle);
    buf.text(def);
    buf.array_head(inputs.len());
    for &x in inputs {
        buf.uint(x);
    }
    write_memory(&mut buf, memory);
    let resp = call_uncached(CMD_EVAL_CATENA, &buf.into_bytes()).map_err(map_dsigc_err)?;
    match decode_cbor(&resp) {
        Some(Cbor::Array(items)) => match items.as_slice() {
            [Cbor::Array(outs), Cbor::Array(cells)] => Ok((read_words(outs)?, read_memory(cells)?)),
            _ => Err(CatenaError::Graph("dsigc eval-catena malformed response".into())),
        },
        _ => Err(CatenaError::Graph("dsigc eval-catena returned invalid dCBOR".into())),
    }
}

/// [`eval_memory`] from empty memory, returning only the outputs.
pub fn eval_words(prog: &CatenaProgram, def: &str, inputs: &[u64]) -> Result<Vec<u64>, CatenaError> {
    eval_memory(prog, def, inputs, &[]).map(|(outs, _)| outs)
}

/// The same as [`eval_words`].
pub fn eval_u64(prog: &CatenaProgram, def: &str, inputs: &[u64]) -> Result<Vec<u64>, CatenaError> {
    eval_words(prog, def, inputs)
}
