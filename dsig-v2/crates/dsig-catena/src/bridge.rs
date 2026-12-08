//! Thin canonical dCBOR bridge from upstream `catena-lang` CSR `OpenHypergraph`s
//! (`report.unpacked_products`) to the verified Lean compiler `dsigc`
//! (`Dsig.Compiler.CatenaLower` + `Dsig.Compiler.WRegion`).
//!
//! This module performs **zero** region or circuit authoring in Rust (`OPEN_MOVES = 0` in Law #1):
//! every operation classification, soft-float lowering, `Gamma`/`Theta` construction, `WRegion`
//! emission, and `Weld.Region` emission runs inside the native Lean `dsigc` compiler.
//!
//! A lowering is keyed by the digest of the compiled program ([`program_digest`]) and the
//! definition's name, so its result can be pinned (`dsig_hypergraph::dsigc::export_pins`): a
//! process holding a bundle with that key lowers the kernel without a `dsigc` binary, and
//! `examples/pin_kernels.rs` writes the bundle `dsig-hypergraph` ships. Evaluation through
//! `dsigc` ([`eval_words`], [`eval_wregion`]) is not pinned; a lowered [`Region`] evaluates in
//! Rust (`Region::eval`).

use dsig_field::dcbor::{Cbor, decode as decode_cbor};
use dsig_field::keccak::turboshake256;
use dsig_hypergraph::dsigc::{
    CMD_EVAL_CATENA, CMD_EVAL_WREGION, CMD_LOAD_CATENA_PROG, CMD_LOWER_CATENA_REGION,
    CMD_LOWER_CATENA_WREGION, CborBuf, DsigcError, call_keyed, call_uncached,
    call_uncached_with_gen,
    current_generation,
};
use dsig_hypergraph::pancake_catena_weld::{Region, region_of_lean_term};
use hexpr::Operation;
use metacat::tree::Tree;

use crate::{CatenaError, CatenaProgram, RuntimeTerm};

/// Upstream object type of a graph node.
pub type Obj = Tree<(), Operation>;

/// Opaque Lean-compiled 64-bit `WRegion` artifact returned by `dsigc` (`Dsig.Compiler.WRegion`).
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

/// Result of evaluating a Lean `WRegionArtifact` via `dsigc eval-wregion`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WRegionEvalOutput {
    pub outputs: Vec<u64>,
    pub extracted_angelic_witnesses: Vec<u64>,
    pub ram_trace_len: usize,
    pub shout_trace_len: usize,
}

fn write_obj(buf: &mut CborBuf, obj: &Obj) {
    match obj {
        Tree::Empty => {
            buf.array_head(1);
            buf.uint(0);
        }
        Tree::Leaf(_, ()) => {
            buf.array_head(1);
            buf.uint(1);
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

/// Serialize `prog`'s `report.unpacked_products` runtime definitions and lowered entry names as
/// canonical RFC 8949 §4.2 dCBOR for `dsigc`.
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

/// Lower the compiled definition `def` to an exact 64-bit `WRegion` via Lean `dsigc`
/// (`Dsig.Compiler.CatenaLower.lowerCatenaProgToWRegion`).
///
/// When `allow_ram_deref` is true, `stdlib.gpu.memory.{load,store}` lower directly to `O(1)`
/// `Twist` `RamLoad`/`RamStore` ports inside `WRegion`.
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

/// Evaluate a Lean-compiled `WRegionArtifact` via `dsigc eval-wregion`, returning exact wrapping
/// 64-bit outputs, extracted angelic witnesses, and `Twist`/`Shout` trace lengths.
pub fn eval_wregion(
    wr: &WRegionArtifact,
    inputs: &[u64],
    tables: &[&[u64]],
    angelic: &[u64],
) -> Result<WRegionEvalOutput, CatenaError> {
    let mut buf = CborBuf::with_capacity(wr.dcbor.len() + 64);
    buf.array_head(4);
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
    let resp = call_uncached(CMD_EVAL_WREGION, &buf.into_bytes()).map_err(map_dsigc_err)?;
    let Cbor::Array(items) = decode_cbor(&resp)
        .ok_or_else(|| CatenaError::Graph("dsigc eval-wregion returned invalid dCBOR".into()))?
    else {
        return Err(CatenaError::Graph("dsigc eval-wregion expected array".into()));
    };
    let [Cbor::Array(outs_c), Cbor::Array(ang_c), Cbor::Uint(ram_len), Cbor::Uint(shout_len)] =
        items.as_slice()
    else {
        return Err(CatenaError::Graph("dsigc eval-wregion malformed response".into()));
    };
    let parse_u64s = |xs: &[Cbor]| -> Result<Vec<u64>, CatenaError> {
        xs.iter()
            .map(|c| match c {
                Cbor::Uint(v) => Ok(*v),
                _ => Err(CatenaError::Graph("expected uint in eval-wregion response".into())),
            })
            .collect()
    };
    Ok(WRegionEvalOutput {
        outputs: parse_u64s(outs_c)?,
        extracted_angelic_witnesses: parse_u64s(ang_c)?,
        ram_trace_len: *ram_len as usize,
        shout_trace_len: *shout_len as usize,
    })
}

/// Lower the compiled definition `def` to a `Weld.Region` via Lean `dsigc`
/// (`Dsig.Compiler.CatenaLower.lowerCatenaProgToWeldRegion` = `lowerCatenaProgToWRegion` +
/// `wregionToWeldRegion`).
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

/// Evaluate the compiled definition `def` on its flattened runtime input words with upstream
/// C/IEEE-754 semantics via Lean `dsigc` (`Dsig.Compiler.CatenaLower.evalCatenaProgWords`).
pub fn eval_words(prog: &CatenaProgram, def: &str, inputs: &[u64]) -> Result<Vec<u64>, CatenaError> {
    let handle = ensure_loaded_handle(prog)?;
    let mut buf = CborBuf::with_capacity(def.len() + 16 + inputs.len() * 9);
    buf.array_head(3);
    buf.uint(handle);
    buf.text(def);
    buf.array_head(inputs.len());
    for &x in inputs {
        buf.uint(x);
    }
    let resp = call_uncached(CMD_EVAL_CATENA, &buf.into_bytes()).map_err(map_dsigc_err)?;
    let Cbor::Array(items) = decode_cbor(&resp)
        .ok_or_else(|| CatenaError::Graph("dsigc eval-catena returned invalid dCBOR".into()))?
    else {
        return Err(CatenaError::Graph("dsigc eval-catena expected array".into()));
    };
    items
        .iter()
        .map(|c| match c {
            Cbor::Uint(v) => Ok(*v),
            _ => Err(CatenaError::Graph("dsigc eval-catena expected u64 outputs".into())),
        })
        .collect()
}

/// Evaluate the compiled definition `def` on its runtime input words with upstream semantics
/// (alias of [`eval_words`]).
pub fn eval_u64(prog: &CatenaProgram, def: &str, inputs: &[u64]) -> Result<Vec<u64>, CatenaError> {
    eval_words(prog, def, inputs)
}
