//! Prove Catena kernels with dsig, on top of the upstream Catena toolchain.
//!
//! ```text
//! .hex sources --(metacat RawTheorySet)--> catena-lang: elaborate, typecheck, inline,
//!     closure-convert, record boundary sizes, unpack products, codegen
//!   --> runtime graphs: open_hypergraphs::lax::OpenHypergraph<Tree<(), Operation>, OperationWithBoundarySizes<Operation>>
//!   --(lower)--> dsig Region (word nodes) --(prove_region)--> one Optic + Shout + WHIR proof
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
//! [`lower`] gives those graphs meaning by following upstream code generation
//! (`catena-lang/src/codegen/default`) operation by operation:
//!
//! | operation | upstream codegen | here |
//! |---|---|---|
//! | `const.u64.0x…` | `ops/numeric.rs`: a `uint64_t` literal | constant word |
//! | `stdlib.numeric.{+,-,*}` on `u64` | `ops/numeric.rs`: C `uint64_t` arithmetic (wrapping) | `Add`/`Sub`/`Mul` word node |
//! | `stdlib.numeric./`, `escaped.25` (`%`) on `u64` | `assert(y != 0)`, then C `/`, `%` | `Div`/`Rem` word node; the evaluator traps on `y = 0` |
//! | `stdlib.numeric.{less,less_equal,greater,greater_equal,equal,not_equal}` on `u64` | C comparison, `bool` result | unsigned comparison word node (`0`/`1`) |
//! | `stdlib.numeric.{min,max}` on `u64` | `x < y ? x : y` | `Gamma` on the unsigned comparison |
//! | `stdlib.numeric.numeric.u64`, `stdlib.numeric.integral.u64` | erased proofs | erased |
//! | `smolcat.value.named_at`, `:.forget`, `:.ty` | forward the value, retype it | forward the value |
//! | `:.param`, `meta.*` | erased outputs / forward the typed data prefix | same |
//! | a call to another runtime definition | a device function call | inlined |
//! | `name.<def>` | `lower.rs`: a statically known function reference | function reference |
//! | `core.if` (and its converted name `core.ifc`) | `ops/control.rs`: both callbacks inlined into a C `if` | `Gamma` over both arms (both lowered, constraints gated); the evaluator runs only the taken arm |
//! | `bool.t`, `bool.f`, `bool.and`, `bool.or` | `ops/numeric.rs`: `1`, `0`, `&&`, `\|\|` | constant word; bitwise `And`/`Or` of `0`/`1` words |
//! | `unsafe.discard` | erases a proof | erased |
//!
//! Callbacks are bound as upstream `Callback::new` binds them: the environment's non-unit fields
//! are the leading captures, the remaining flattened domain parameters take the runtime values
//! of the context and contracts in order.
//!
//! Every other operation, and every runtime type other than `u64` and `bool`, is refused with
//! [`CatenaError::Unsupported`]: in particular `u32` (it wraps at `2^32`, the region words at
//! `2^64`), floats, memory capabilities, `eval` of a function value, folds and launches.
//!
//! Proof regime: the region proof exists only while every word stays below the static widths of
//! [`dsig_hypergraph::pancake_catena_weld::ProofSpec`] (at most 59 bits) and no subtraction
//! underflows; in that regime `u64` wrapping never happens, so a verified output equals the
//! upstream `uint64_t` semantics. Division by zero has no proof (the gap gadget needs `d >= 1`),
//! matching the upstream `assert(y != 0)`.

pub mod lean;
pub mod lower;
pub mod sources;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use catena_lang::check::AnnotatedTerm;
use catena_lang::codegen::{CodegenKind, GpuDialect};
use catena_lang::pass::record_boundary_sizes::OperationWithBoundarySizes;
use catena_lang::report::CompileReport;
use dsig_hypergraph::pancake_catena_weld::WeldError;
use hexpr::{Hexpr, Operation};
use metacat::theory::ast::RawTheoryArrow;
use metacat::theory::{RawTheorySet, TheoryId};

pub use lower::{catena_to_region, eval_u64};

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
        })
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
        let Some(arrow) = program
            .arrows
            .iter()
            .find(|(n, _)| n.as_str() == name)
            .map(|(_, a)| a)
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
