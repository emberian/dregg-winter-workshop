//! Catena kernels as circuits: upstream `catena-lang` compiles them, the Lean compiler `dsigc` lowers them.
//!
//! ```text
//! .hex sources --(metacat RawTheorySet)--> catena-lang: elaborate, typecheck, inline,
//!     closure-convert, record boundary sizes, unpack products, codegen
//!   --> runtime graphs: open_hypergraphs::lax::OpenHypergraph<Tree<(), Operation>, OperationWithBoundarySizes<Operation>>
//!   --(dsigc)--> WRegion (word operations, conditionals, loops, assertions)
//!     --(catena_to_slab)--> SLBC circuit, all 64 bits, proved by dsig-slab
//!     --(catena_to_region)--> Region, words of at most 59 bits, proved over Fp61
//!     --(catena_to_wregion)--> the region itself, with RAM ports when asked
//! ```
//!
//! Nothing in this crate parses `.hex`. [`CatenaProgram::compile`] runs the real catena-lang
//! compiler (pinned in `Cargo.toml`) all the way through code generation. Upstream code
//! generation lowers `stdlib.*`, `core.*` and the other library definitions only at their call
//! sites, never as entry points, so for such a root `compile` adds an entry definition
//! `dsig.entry.<root>` that applies the root to its inputs ([`entry_name`]). Lowering refuses a
//! definition that upstream code generation did not lower from an entry point
//! ([`CatenaProgram::lowered_by_codegen`]), so a kernel that reaches the prover has passed the
//! elaborator, the metacat type checker, the passes, and upstream code generation's operation
//! dispatch and type binding. The graphs lowered here are `report.unpacked_products`: the input
//! of upstream code generation.
//!
//! `Dsig.Compiler.CatenaLower` gives those graphs meaning by following upstream code generation
//! (`catena-lang/src/codegen/default`) operation by operation:
//!
//! | operation | upstream codegen | here |
//! |---|---|---|
//! | `const.{u64,u32}.0x…`, `stdlib.numeric.{zero,numeric_size}` | literals, `sizeof(T)` | constant word |
//! | `stdlib.numeric.{+,-,*}` on `u64` / `u32` | wrapping C arithmetic | `Add`/`Sub`/`Mul`, masked to 32 bits for `u32` |
//! | `stdlib.numeric.{/,escaped.25,ceil_div*}` on `u64` / `u32` | `assert(y != 0)`, then C division | an assertion on `y`, then `Div`/`Rem` |
//! | `stdlib.numeric.{less,…,not_equal,min,max}` | C comparison, ternary | unsigned comparison, `Gamma` (on an order key for floats) |
//! | `stdlib.numeric.{+,-,*,/,negate}` on `f32` / `bf16` | C `float` / `bf16`, ties to even | IEEE-754 in word operations |
//! | `stdlib.numeric.{coerce,…}`, `stdlib.math.{f32_bits,from_bits,round_to_u32,shift_right}`, `bf16*` | casts, bitcasts, shifts | words, shifts (a barrel shifter for a variable amount) |
//! | `bool.{t,f,and,or}` | `1`, `0`, `&&`, `\|\|` | words `0`/`1`, `And`/`Or` |
//! | `stdlib.assert.assert_true` | `catena_assert(cond)` | assertion |
//! | `stdlib.gpu.memory.{mem_cast_*,global_*,size,ix}`, `stdlib.gpu.geometry.*` | handles and index structs | one word per field, with upstream's checks |
//! | `smolcat.*`, `:.*`, `meta.*`, `unsafe.{discard,assume}`, proof evidence | retyping, erased witnesses | forwarded, erased |
//! | direct calls, `name.<def>`, `eval` | call with type arguments inferred | inlined |
//! | `core.if`, `core.if_guarded` | C `if` | `Gamma`; one arm when the condition is known |
//! | `core.fold.{bounded,trace}[_u64]` | counted `for` | `Theta`; the bound must be known when lowering |
//! | `unsafe.launch` | one thread per grid point | loops over blocks and threads |
//! | `global_read`, `global_read_unsafe`, `global_write` | bounds assertion, load or store | the same assertion, RAM ports |
//!
//! Callbacks are bound as upstream `Callback::new` binds them: the environment's non-unit fields
//! are the leading captures, the remaining flattened domain parameters take the runtime values
//! of the context and contracts in order.
//!
//! The last two rows need RAM ports: [`catena_to_wregion`] lowers them when asked, and
//! [`catena_to_region`], whose circuits have none, refuses them. A launch runs its threads one after
//! another, which is one of the orders the GPU may take; a kernel whose threads race on memory may
//! give other results there. Shared memory, barriers, `allocate`/`free` and the matrix intrinsics are
//! refused with [`CatenaError::Unsupported`], as is a fold whose bound is not known when lowering
//! ([`eval_memory`] runs it).
//!
//! A slab circuit ([`SlabKernel`]) has a witness exactly on the runs of the lowered region: words wrap at 64
//! bits, and a zero divisor or a failed assertion leaves none (Lean
//! `Dsig.Compiler.WRegion.Slab.compileOpt_sat_iff`). No theorem covers the step from upstream's graph to
//! the region; the tests compare it with upstream's arithmetic.
//!
//! A [`catena_to_region`] region is proved only while every word stays below the widths of
//! [`dsig_hypergraph::pancake_catena_weld::ProofSpec`] (at most 59 bits) and no subtraction
//! underflows. There `u64` arithmetic does not wrap, so a verified output is upstream's. A division
//! by zero or a failed assertion has no proof, as upstream stops on it.

pub mod bridge;
pub mod lean;
pub mod sources;
pub mod umem_program;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::Mutex;

use catena_lang::check::AnnotatedTerm;
use catena_lang::codegen::{CodegenKind, GpuDialect};
use catena_lang::pass::record_boundary_sizes::OperationWithBoundarySizes;
use catena_lang::report::CompileReport;
use dsig_hypergraph::pancake_catena_weld::WeldError;
use hexpr::{Hexpr, Operation};
use metacat::theory::ast::RawTheoryArrow;
use metacat::theory::{RawTheorySet, TheoryId};

pub use bridge::{
    Memory, Obj, SlabKernel, WRegionArtifact, WRegionEvalOutput, catena_to_region, catena_to_slab, catena_to_wregion,
    eval_memory, eval_u64, eval_words, eval_wregion, program_digest, region_pin_key,
};

/// One compiled runtime definition: the graph upstream code generation consumes.
pub type RuntimeTerm = AnnotatedTerm<OperationWithBoundarySizes<Operation>>;

#[derive(Debug)]
pub enum CatenaError {
    /// metacat could not read the sources.
    Load(String),
    /// A requested root definition is not in the sources.
    MissingRoot(String),
    /// The upstream compiler rejected the program (elaboration, type checking, a pass, codegen).
    Compile(String),
    /// No runtime definition with this name, or more than one.
    Definition(String),
    /// An operation or runtime type outside the lowered fragment (see the crate docs).
    Unsupported {
        op: String,
        reason: String,
    },
    /// The runtime graph is not a functional acyclic graph (dangling or doubly driven node).
    Graph(String),
    /// The upstream semantics trap (`u64` division or remainder by zero).
    Trap(String),
    Weld(WeldError),
}

impl fmt::Display for CatenaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Load(e) => write!(f, "loading sources: {e}"),
            Self::MissingRoot(r) => write!(f, "root definition `{r}` is not in the sources"),
            Self::Compile(e) => write!(f, "catena-lang rejected the program: {e}"),
            Self::Definition(d) => write!(f, "runtime definition: {d}"),
            Self::Unsupported { op, reason } => write!(f, "unsupported `{op}`: {reason}"),
            Self::Graph(e) => write!(f, "runtime graph: {e}"),
            Self::Trap(e) => write!(f, "trap: {e}"),
            Self::Weld(e) => write!(f, "region: {e:?}"),
        }
    }
}

impl std::error::Error for CatenaError {}

impl From<WeldError> for CatenaError {
    fn from(e: WeldError) -> Self {
        Self::Weld(e)
    }
}

/// A Catena program compiled by upstream catena-lang, keeping the runtime graphs of every
/// definition reachable from the requested roots.
pub struct CatenaProgram {
    report: CompileReport,
    /// The `program` theory's runtime graphs by name: the definitions upstream code generation
    /// can call (its `templates`).
    defs: BTreeMap<String, Operation>,
    /// Source names of the entry points upstream code generation lowered.
    entries: BTreeSet<String>,
    /// Cached `(dsigc_worker_generation, handle)` once serialized to `dsigc serve`.
    dsigc_handle: Mutex<Option<(u64, u64)>>,
}

/// Name prefixes upstream code generation does not lower as entry points
/// (`codegen/default/mod.rs::lower_to_ir`); it lowers such definitions only at call sites.
const CALL_SITE_ONLY: &[&str] = &["stdlib.", "core.", "partial.", "catena.", "closure."];

/// Prefix of the entry definitions [`CatenaProgram::compile`] adds for call-site-only roots.
pub const ENTRY_PREFIX: &str = "dsig.entry.";

/// The definition upstream code generation lowers as the entry point for `def`: `def` itself,
/// or the wrapper `dsig.entry.<def>` that calls it.
pub fn entry_name(def: &str) -> String {
    if def == "evaluate" || CALL_SITE_ONLY.iter().any(|p| def.starts_with(p)) {
        format!("{ENTRY_PREFIX}{def}")
    } else {
        def.to_owned()
    }
}

impl fmt::Debug for CatenaProgram {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CatenaProgram")
            .field("definitions", &self.definition_names())
            .finish()
    }
}

impl CatenaProgram {
    /// Compile `texts` (upstream core stdlib is NOT implied; pass it explicitly, e.g. through
    /// [`sources::with_core_stdlib`]) keeping the `program` definitions reachable from `roots`
    /// plus every declared primitive, as catena-models' `prepare_sources` does for its entry
    /// points. Runs the whole upstream pipeline, including code generation for `dialect`.
    pub fn compile<'a>(
        texts: impl IntoIterator<Item = &'a str>,
        roots: &[&str],
        dialect: GpuDialect,
    ) -> Result<Self, CatenaError> {
        Self::compile_raw(load(texts)?, roots, dialect)
    }

    /// [`CatenaProgram::compile`] on sources already read by [`load`] (so one parse serves many
    /// roots).
    pub fn compile_raw(
        raw: RawTheorySet,
        roots: &[&str],
        dialect: GpuDialect,
    ) -> Result<Self, CatenaError> {
        let raw = add_entries(prune_to_roots(raw, roots)?, roots)?;
        let mut report = CompileReport::new(raw);
        let module = catena_lang::compile::compile(&mut report, CodegenKind::Default, dialect)
            .map_err(|e| CatenaError::Compile(e.to_string()))?;
        let program = TheoryId(PROGRAM.parse().expect("theory name"));
        let defs = report
            .unpacked_products
            .as_ref()
            .ok_or_else(|| CatenaError::Compile("compiler returned without runtime graphs".into()))?
            .get(&program)
            .map(|d| {
                d.keys()
                    .map(|n| (n.as_str().to_owned(), n.clone()))
                    .collect()
            })
            .unwrap_or_default();
        let entries = module
            .functions
            .iter()
            .map(|f| f.source_name.clone())
            .collect();
        Ok(Self {
            report,
            defs,
            entries,
            dsigc_handle: Mutex::new(None),
        })
    }

    /// Names of entry points lowered by upstream code generation.
    pub(crate) fn lowered_entries(&self) -> Vec<&str> {
        self.entries.iter().map(String::as_str).collect()
    }

    pub(crate) fn cached_dsigc_handle(&self) -> Option<(u64, u64)> {
        *self.dsigc_handle.lock().unwrap_or_else(|e| e.into_inner())
    }

    pub(crate) fn set_dsigc_handle(&self, generation: u64, handle: u64) {
        *self.dsigc_handle.lock().unwrap_or_else(|e| e.into_inner()) = Some((generation, handle));
    }

    /// Whether upstream code generation lowered `def` from an entry point (`def` itself or its
    /// `dsig.entry.` wrapper), so that its graph went through upstream's operation dispatch and
    /// type binding (`Lowerer::call`).
    pub fn lowered_by_codegen(&self, def: &str) -> bool {
        self.entries.contains(&entry_name(def))
    }

    /// The upstream compile report (elaborated theories, types, every pass's graphs).
    pub fn report(&self) -> &CompileReport {
        &self.report
    }

    /// Names of every compiled runtime definition of the `program` theory.
    pub fn definition_names(&self) -> Vec<String> {
        self.defs.keys().cloned().collect()
    }

    /// The runtime graph of the `program` definition `name`, or `None` if there is none (it is
    /// then a primitive operation). Only the `program` theory is consulted, as upstream code
    /// generation only calls `program` definitions.
    pub fn runtime_term(&self, name: &str) -> Result<Option<&RuntimeTerm>, CatenaError> {
        let Some(op) = self.defs.get(name) else {
            return Ok(None);
        };
        let program = TheoryId(PROGRAM.parse().expect("theory name"));
        Ok(self
            .report
            .unpacked_products
            .as_ref()
            .and_then(|t| t.get(&program))
            .and_then(|d| d.get(op)))
    }
}

const PROGRAM: &str = "program";

/// For each root upstream code generation would only lower at call sites, add the entry
/// definition `dsig.entry.<root>` with the root's type that applies the root to its inputs.
fn add_entries(mut raw: RawTheorySet, roots: &[&str]) -> Result<RawTheorySet, CatenaError> {
    let key: Operation = PROGRAM
        .parse()
        .map_err(|_| CatenaError::Load("theory name".into()))?;
    let program = raw
        .theories
        .get_mut(&key)
        .ok_or_else(|| CatenaError::Load("no `program` theory".into()))?;
    for root in roots {
        let entry = entry_name(root);
        if entry == *root {
            continue;
        }
        let arrow = program
            .arrows
            .iter()
            .find(|(n, _)| n.as_str() == *root)
            .map(|(_, a)| a.clone())
            .ok_or_else(|| CatenaError::MissingRoot((*root).to_owned()))?;
        // `{a b ...}` is a tensor of objects; anything else is one object.
        let arity = |h: &Hexpr| match h {
            Hexpr::Tensor(xs) => xs.len(),
            _ => 1,
        };
        let xs: Vec<String> = (0..arity(&arrow.type_maps.0))
            .map(|i| format!("x{i}"))
            .collect();
        let ys: Vec<String> = (0..arity(&arrow.type_maps.1))
            .map(|i| format!("y{i}"))
            .collect();
        let (xs, ys) = (xs.join(" "), ys.join(" "));
        let body = format!("([{xs} .] ([. {xs}] {root} [{ys} .]) [. {ys}])");
        let definition: Hexpr = body
            .parse()
            .map_err(|e| CatenaError::Load(format!("entry for `{root}`: {e:?}")))?;
        let name: Operation = entry
            .parse()
            .map_err(|_| CatenaError::Load(format!("entry name `{entry}`")))?;
        if program.arrows.contains_key(&name) {
            return Err(CatenaError::Load(format!("`{entry}` is already defined")));
        }
        program.arrows.insert(
            name.clone(),
            RawTheoryArrow {
                name,
                type_maps: arrow.type_maps.clone(),
                definition: Some(definition),
            },
        );
    }
    Ok(raw)
}

/// Read `.hex` sources with metacat (and its extensions), as [`CatenaProgram::compile`] does.
pub fn load<'a>(texts: impl IntoIterator<Item = &'a str>) -> Result<RawTheorySet, CatenaError> {
    RawTheorySet::from_texts(texts)
        .map_err(|e| CatenaError::Load(format!("{e:?}")))?
        .with_extensions()
        .map_err(|e| CatenaError::Load(format!("{e:?}")))
}

/// The `program` arrows of `raw` that have a definition, by name.
pub fn program_definitions(raw: &RawTheorySet) -> Vec<String> {
    let Ok(key) = "program".parse::<Operation>() else {
        return Vec::new();
    };
    raw.theories.get(&key).map_or_else(Vec::new, |t| {
        t.arrows
            .iter()
            .filter(|(_, a)| a.definition.is_some())
            .map(|(n, _)| n.as_str().to_owned())
            .collect()
    })
}

/// Keep the `program` arrows reachable from `roots` (by name occurrence in type maps and
/// definitions) and every declared arrow without a definition. Unused `stdlib` definitions are
/// dropped so that only what the roots need has to typecheck.
fn prune_to_roots(mut raw: RawTheorySet, roots: &[&str]) -> Result<RawTheorySet, CatenaError> {
    let key: Operation = "program"
        .parse()
        .map_err(|_| CatenaError::Load("theory name".into()))?;
    let program = raw
        .theories
        .get_mut(&key)
        .ok_or_else(|| CatenaError::Load("no `program` theory".into()))?;
    let available: BTreeSet<String> = program
        .arrows
        .keys()
        .map(|n| n.as_str().to_owned())
        .collect();
    for r in roots {
        if !available.contains(*r) {
            return Err(CatenaError::MissingRoot((*r).to_owned()));
        }
    }
    let mut pending: Vec<String> = program
        .arrows
        .iter()
        .filter(|(n, a)| a.definition.is_none() && !n.as_str().starts_with("meta."))
        .map(|(n, _)| n.as_str().to_owned())
        .chain(roots.iter().map(|r| (*r).to_owned()))
        .collect();
    let mut used = BTreeSet::new();
    while let Some(name) = pending.pop() {
        if !used.insert(name.clone()) {
            continue;
        }
        let Some(arrow) = name
            .parse::<Operation>()
            .ok()
            .and_then(|op| program.arrows.get(&op))
        else {
            continue;
        };
        for e in [&arrow.type_maps.0, &arrow.type_maps.1]
            .into_iter()
            .chain(arrow.definition.iter())
        {
            for tok in e
                .to_string()
                .split(|c: char| c.is_whitespace() || "(){}[]^".contains(c))
            {
                let tok = tok.strip_prefix("name.").unwrap_or(tok);
                // `partial.<def>.<n>` names a partial application of `<def>`.
                let tok = tok
                    .strip_prefix("partial.")
                    .and_then(|s| s.rsplit_once('.'))
                    .filter(|(_, n)| n.parse::<usize>().is_ok())
                    .map_or(tok, |(s, _)| s);
                if available.contains(tok) && !used.contains(tok) {
                    pending.push(tok.to_owned());
                }
            }
        }
    }
    program.arrows.retain(|n, _| used.contains(n.as_str()));
    Ok(raw)
}
