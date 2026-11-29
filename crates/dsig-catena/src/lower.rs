//! Lowering of upstream runtime graphs (`report.unpacked_products`) to dsig regions, and an
//! independent `u64` evaluator over the same graphs.
//!
//! Both walk the graph once in dependency order and share the operation classification
//! ([`classify`]): the part that decides what an upstream operation means, mirroring upstream
//! code generation (see the crate docs for the table). The two backends then give the
//! classified operations their meaning separately: [`RegionBackend`] emits region word nodes,
//! [`EvalBackend`] computes C `uint64_t` results with Rust's wrapping arithmetic and traps on
//! division by zero, without touching any region code. Tests compare the two.

use catena_lang::pass::record_boundary_sizes::OperationWithBoundarySizes;
use dsig_hypergraph::pancake_catena_weld::{Node, PBin, PCmp, Port, Region, RegionBuilder, Ty, WOp};
use hexpr::Operation;
use metacat::tree::Tree;

use crate::{CatenaError, CatenaProgram, RuntimeTerm};

/// Upstream object type of a graph node.
pub type Obj = Tree<(), Operation>;

/// Inline depth bound. Catena definitions do not recurse; this only stops a malformed program.
const MAX_INLINE_DEPTH: usize = 256;

/// Runtime representation of a node, as upstream `lower_types::runtime` decides it, restricted
/// to the lowered fragment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rt {
    U64,
    Bool,
}

/// A binary `u64` primitive of `stdlib.numeric`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Prim {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    Equal,
    NotEqual,
    Min,
    Max,
}

impl Prim {
    fn from_numeric(name: &str) -> Option<Self> {
        Some(match name {
            "+" => Self::Add,
            "-" => Self::Sub,
            "*" => Self::Mul,
            "/" => Self::Div,
            // Smolcat exports `%` under its hexadecimal escape (upstream `ops/numeric.rs`).
            "escaped.25" => Self::Rem,
            "less" => Self::Less,
            "less_equal" => Self::LessEqual,
            "greater" => Self::Greater,
            "greater_equal" => Self::GreaterEqual,
            "equal" => Self::Equal,
            "not_equal" => Self::NotEqual,
            "min" => Self::Min,
            "max" => Self::Max,
            _ => return None,
        })
    }

    fn result(self) -> Rt {
        match self {
            Self::Less
            | Self::LessEqual
            | Self::Greater
            | Self::GreaterEqual
            | Self::Equal
            | Self::NotEqual => Rt::Bool,
            _ => Rt::U64,
        }
    }
}

/// Value of a node during the walk: erased (proofs, names, units) or a runtime value.
#[derive(Clone, Debug)]
enum Slot<V> {
    Erased,
    Val(Rt, V),
}

impl<V> Slot<V> {
    fn rt(&self) -> Option<Rt> {
        match self {
            Slot::Erased => None,
            Slot::Val(r, _) => Some(*r),
        }
    }
}

fn unsupported(op: &str, reason: impl Into<String>) -> CatenaError {
    CatenaError::Unsupported {
        op: op.to_owned(),
        reason: reason.into(),
    }
}

fn node<'a>(ty: &'a Obj, name: &str) -> Option<&'a [Obj]> {
    match ty {
        Tree::Node(op, 0, args) if op.as_str() == name => Some(args),
        _ => None,
    }
}

/// `lower_types::runtime`: `val T` and `: name T` carry a `T`; products must already be
/// unpacked; everything else (propositions, names, units) is erased. `T` must be `u64` or `bool`.
pub fn runtime_ty(ty: &Obj) -> Result<Option<Rt>, CatenaError> {
    let inner = if let Some([inner]) = node(ty, "val") {
        inner
    } else if let Some([_, inner]) = node(ty, ":") {
        inner
    } else if node(ty, "*").is_some() {
        return Err(unsupported("*", "a product reached lowering unflattened"));
    } else {
        return Ok(None);
    };
    match inner {
        Tree::Node(op, 0, args) if args.is_empty() && op.as_str() == "u64" => Ok(Some(Rt::U64)),
        Tree::Node(op, 0, args) if args.is_empty() && op.as_str() == "bool" => Ok(Some(Rt::Bool)),
        other => Err(unsupported(
            &format!("{other:?}"),
            "runtime type outside the u64/bool fragment",
        )),
    }
}

/// What an upstream operation means, given its operand slots and result types.
enum Class {
    Call,
    Const(u64),
    /// All results erased.
    Erased,
    /// Forward operand `k` (if any) as result 0; the other results are erased.
    Forward(Option<usize>),
    /// Forward the first `k` operands as the first `k` results; the rest are erased.
    Prefix(usize),
    Prim(Prim, usize, usize),
}

fn classify<V>(
    prog: &CatenaProgram,
    op: &str,
    ins: &[Slot<V>],
    in_tys: &[&Obj],
    out_tys: &[Option<Rt>],
    out_objs: &[&Obj],
) -> Result<Class, CatenaError> {
    if prog.runtime_term(op)?.is_some() {
        return Ok(Class::Call);
    }
    let all_out_erased = || {
        if out_tys.iter().all(Option::is_none) {
            Ok(())
        } else {
            Err(unsupported(op, "an erased operation has a runtime result"))
        }
    };
    if let Some(hex) = op.strip_prefix("const.u64.0x") {
        if !ins.is_empty() || out_tys != [Some(Rt::U64)] {
            return Err(unsupported(op, "constant must be () -> u64"));
        }
        if hex.len() != 16 || !hex.bytes().all(|c| c.is_ascii_hexdigit()) {
            return Err(unsupported(op, "u64 constants have 16 hex digits"));
        }
        let c = u64::from_str_radix(hex, 16).map_err(|e| unsupported(op, e.to_string()))?;
        return Ok(Class::Const(c));
    }
    if matches!(
        op,
        "stdlib.numeric.numeric.u64" | "stdlib.numeric.integral.u64"
    ) {
        all_out_erased()?;
        return Ok(Class::Erased);
    }
    if op.starts_with("meta.") {
        // `codegen/default/meta.rs`: forward the operands whose types equal the result types,
        // as a prefix; every other operand and result must be erased.
        let prefix = in_tys
            .iter()
            .zip(out_objs)
            .take_while(|(a, b)| a == b)
            .count();
        if ins[prefix..].iter().any(|s| s.rt().is_some()) {
            return Err(unsupported(op, "meta projection drops a runtime operand"));
        }
        if out_tys[prefix..].iter().any(Option::is_some) {
            return Err(unsupported(op, "meta projection adds a runtime result"));
        }
        return Ok(Class::Prefix(prefix));
    }
    match op {
        "smolcat.value.named_at" => {
            // `smolcat_compat/symbols.rs`: the witness is erased; the value keeps its runtime
            // representation under the named type.
            let [value, witness] = ins else {
                return Err(unsupported(op, "named_at takes a value and a witness"));
            };
            if witness.rt().is_some() || out_tys.len() != 1 || value.rt() != out_tys[0] {
                return Err(unsupported(op, "named_at must preserve the runtime value"));
            }
            return Ok(Class::Forward(Some(0)));
        }
        ":.forget" | ":.ty" => {
            // `ops/structure.rs`: result 0 is the operand retyped, the rest erased.
            let [value] = ins else {
                return Err(unsupported(op, "expected one operand"));
            };
            if out_tys.is_empty() || value.rt() != out_tys[0] {
                return Err(unsupported(op, "must preserve the runtime value"));
            }
            if out_tys[1..].iter().any(Option::is_some) {
                return Err(unsupported(op, "extra results must be erased"));
            }
            return Ok(Class::Forward(Some(0)));
        }
        ":.param" => {
            all_out_erased()?;
            return Ok(Class::Forward(None));
        }
        _ => {}
    }
    if let Some(name) = op.strip_prefix("stdlib.numeric.") {
        let Some(p) = Prim::from_numeric(name) else {
            return Err(unsupported(op, "numeric operation outside the lowered fragment"));
        };
        // `ops/numeric.rs`: the runtime operands (erased proof operands are skipped) are two
        // values of one numeric type; the result is that type, or `bool` for comparisons.
        let rt: Vec<usize> = ins
            .iter()
            .enumerate()
            .filter(|(_, s)| s.rt().is_some())
            .map(|(i, _)| i)
            .collect();
        let [x, y] = rt[..] else {
            return Err(unsupported(op, "expected two runtime operands"));
        };
        if ins[x].rt() != Some(Rt::U64) || ins[y].rt() != Some(Rt::U64) {
            return Err(unsupported(op, "operands must both be u64"));
        }
        if out_tys != [Some(p.result())] {
            return Err(unsupported(op, "result type does not match the operation"));
        }
        return Ok(Class::Prim(p, x, y));
    }
    Err(unsupported(op, "operation outside the lowered fragment"))
}

/// How classified operations get their meaning.
trait Backend {
    type V: Clone;
    fn konst(&mut self, c: u64) -> Result<Self::V, CatenaError>;
    fn prim(&mut self, p: Prim, x: Self::V, y: Self::V) -> Result<Self::V, CatenaError>;
}

/// Emits region word nodes.
struct RegionBackend {
    b: RegionBuilder,
}

impl Backend for RegionBackend {
    type V = Port;

    fn konst(&mut self, c: u64) -> Result<Port, CatenaError> {
        Ok(self.b.constant(c))
    }

    fn prim(&mut self, p: Prim, x: Port, y: Port) -> Result<Port, CatenaError> {
        let b = &mut self.b;
        let cmp = |b: &mut RegionBuilder, c: PCmp, l: Port, r: Port| b.word(WOp::Cmp(c), l, r);
        Ok(match p {
            Prim::Add => b.word(WOp::Bin(PBin::Add), x, y),
            Prim::Sub => b.word(WOp::Bin(PBin::Sub), x, y),
            Prim::Mul => b.word(WOp::Bin(PBin::Mul), x, y),
            Prim::Div => b.word(WOp::Div, x, y),
            Prim::Rem => b.word(WOp::Rem, x, y),
            // `Lower` is unsigned `<`, `NotLower` unsigned `>=`.
            Prim::Less => cmp(b, PCmp::Lower, x, y),
            Prim::LessEqual => cmp(b, PCmp::NotLower, y, x),
            Prim::Greater => cmp(b, PCmp::Lower, y, x),
            Prim::GreaterEqual => cmp(b, PCmp::NotLower, x, y),
            Prim::Equal => cmp(b, PCmp::Equal, x, y),
            Prim::NotEqual => cmp(b, PCmp::NotEqual, x, y),
            Prim::Min | Prim::Max => {
                // min: x < y ? x : y.  max: y < x ? x : y.
                let pred = if p == Prim::Min {
                    cmp(b, PCmp::Lower, x, y)
                } else {
                    cmp(b, PCmp::Lower, y, x)
                };
                let pass = |k: u32| Region {
                    inputs: vec![Ty::Word; 2],
                    nodes: vec![],
                    outputs: vec![Port::In(k)],
                };
                b.push1(Node::Gamma {
                    pred,
                    args: vec![x, y],
                    arms: Box::new([pass(0), pass(1)]),
                })
            }
        })
    }
}

/// C `uint64_t` semantics, computed directly.
struct EvalBackend;

impl Backend for EvalBackend {
    type V = u64;

    fn konst(&mut self, c: u64) -> Result<u64, CatenaError> {
        Ok(c)
    }

    fn prim(&mut self, p: Prim, x: u64, y: u64) -> Result<u64, CatenaError> {
        Ok(match p {
            Prim::Add => x.wrapping_add(y),
            Prim::Sub => x.wrapping_sub(y),
            Prim::Mul => x.wrapping_mul(y),
            Prim::Div => x
                .checked_div(y)
                .ok_or_else(|| CatenaError::Trap(format!("{x} / 0")))?,
            Prim::Rem => x
                .checked_rem(y)
                .ok_or_else(|| CatenaError::Trap(format!("{x} % 0")))?,
            Prim::Less => (x < y) as u64,
            Prim::LessEqual => (x <= y) as u64,
            Prim::Greater => (x > y) as u64,
            Prim::GreaterEqual => (x >= y) as u64,
            Prim::Equal => (x == y) as u64,
            Prim::NotEqual => (x != y) as u64,
            Prim::Min => x.min(y),
            Prim::Max => x.max(y),
        })
    }
}

type Edge = OperationWithBoundarySizes<Operation>;

/// Walk `term` in dependency order with `args` bound to its sources; returns its targets.
fn walk<B: Backend>(
    prog: &CatenaProgram,
    name: &str,
    term: &RuntimeTerm,
    args: Vec<Slot<B::V>>,
    be: &mut B,
    depth: usize,
) -> Result<Vec<Slot<B::V>>, CatenaError> {
    let g = &term.hypergraph;
    if !g.quotient.0.is_empty() {
        return Err(CatenaError::Graph(format!("`{name}` is not quotiented")));
    }
    if args.len() != term.sources.len() {
        return Err(CatenaError::Graph(format!(
            "`{name}` takes {} operands, given {}",
            term.sources.len(),
            args.len()
        )));
    }
    let tys: Vec<Option<Rt>> = g.nodes.iter().map(runtime_ty).collect::<Result<_, _>>()?;
    let mut val: Vec<Option<Slot<B::V>>> = vec![None; g.nodes.len()];
    let mut driven = vec![false; g.nodes.len()];
    let drive = |driven: &mut Vec<bool>, n: usize| -> Result<(), CatenaError> {
        if std::mem::replace(&mut driven[n], true) {
            return Err(CatenaError::Graph(format!(
                "`{name}`: node {n} is driven twice"
            )));
        }
        Ok(())
    };
    for (s, a) in term.sources.iter().zip(args) {
        drive(&mut driven, s.0)?;
        if a.rt() != tys[s.0] {
            return Err(CatenaError::Graph(format!(
                "`{name}`: operand type mismatch at node {}",
                s.0
            )));
        }
        val[s.0] = Some(a);
    }
    for adj in &g.adjacency {
        for t in &adj.targets {
            drive(&mut driven, t.0)?;
        }
    }
    // Kahn order over edges: `missing[e]` counts operand positions not yet valued.
    let mut consumers: Vec<Vec<usize>> = vec![Vec::new(); g.nodes.len()];
    let mut missing: Vec<usize> = vec![0; g.edges.len()];
    for (e, adj) in g.adjacency.iter().enumerate() {
        for s in &adj.sources {
            if val[s.0].is_none() {
                consumers[s.0].push(e);
                missing[e] += 1;
            }
        }
    }
    let mut ready: Vec<usize> = (0..g.edges.len()).filter(|&e| missing[e] == 0).collect();
    let mut done = 0usize;
    while let Some(e) = ready.pop() {
        done += 1;
        let adj = &g.adjacency[e];
        let edge: &Edge = &g.edges[e];
        let op = edge.operation.as_str();
        let ins: Vec<Slot<B::V>> = adj
            .sources
            .iter()
            .map(|s| val[s.0].clone().expect("ready edge has all operands"))
            .collect();
        let in_objs: Vec<&Obj> = adj.sources.iter().map(|s| &g.nodes[s.0]).collect();
        let out_objs: Vec<&Obj> = adj.targets.iter().map(|t| &g.nodes[t.0]).collect();
        let out_tys: Vec<Option<Rt>> = adj.targets.iter().map(|t| tys[t.0]).collect();
        let outs: Vec<Slot<B::V>> =
            match classify(prog, op, &ins, &in_objs, &out_tys, &out_objs)? {
                Class::Call => {
                    if depth >= MAX_INLINE_DEPTH {
                        return Err(unsupported(op, "inline depth exceeded"));
                    }
                    let callee = prog.runtime_term(op)?.expect("classified as a call");
                    walk(prog, op, callee, ins, be, depth + 1)?
                }
                Class::Const(c) => vec![Slot::Val(Rt::U64, be.konst(c)?)],
                Class::Erased => vec![Slot::Erased; out_tys.len()],
                Class::Forward(k) => {
                    let mut o = vec![Slot::Erased; out_tys.len()];
                    if let Some(k) = k {
                        o[0] = ins[k].clone();
                    }
                    o
                }
                Class::Prefix(k) => {
                    let mut o: Vec<Slot<B::V>> = ins[..k].to_vec();
                    o.resize(out_tys.len(), Slot::Erased);
                    o
                }
                Class::Prim(p, x, y) => {
                    let (Slot::Val(_, xv), Slot::Val(_, yv)) = (&ins[x], &ins[y]) else {
                        unreachable!("classify checked both operands are runtime values")
                    };
                    vec![Slot::Val(p.result(), be.prim(p, xv.clone(), yv.clone())?)]
                }
            };
        if outs.len() != adj.targets.len() {
            return Err(CatenaError::Graph(format!(
                "`{op}` produced {} results for {} targets",
                outs.len(),
                adj.targets.len()
            )));
        }
        for (t, o) in adj.targets.iter().zip(outs) {
            if o.rt() != tys[t.0] {
                return Err(CatenaError::Graph(format!(
                    "`{name}`: `{op}` result type mismatch at node {}",
                    t.0
                )));
            }
            val[t.0] = Some(o);
            for &c in &consumers[t.0] {
                missing[c] -= 1;
                if missing[c] == 0 {
                    ready.push(c);
                }
            }
        }
    }
    if done != g.edges.len() {
        return Err(CatenaError::Graph(format!(
            "`{name}`: {} operations never became ready (cycle or undriven operand)",
            g.edges.len() - done
        )));
    }
    term.targets
        .iter()
        .map(|t| {
            val[t.0]
                .clone()
                .ok_or_else(|| CatenaError::Graph(format!("`{name}`: output node {} undriven", t.0)))
        })
        .collect()
}

fn kernel<'p>(prog: &'p CatenaProgram, def: &str) -> Result<&'p RuntimeTerm, CatenaError> {
    prog.runtime_term(def)?
        .ok_or_else(|| CatenaError::Definition(format!("`{def}` was not compiled")))
}

/// Runtime boundary of a kernel: `Some(rt)` per runtime source, in order. Kernel inputs must be
/// `u64` (a `bool` input would need a `0`/`1` range the region boundary does not state).
fn kernel_inputs(def: &str, term: &RuntimeTerm) -> Result<Vec<Option<Rt>>, CatenaError> {
    let tys: Vec<Option<Rt>> = term
        .sources
        .iter()
        .map(|s| runtime_ty(&term.hypergraph.nodes[s.0]))
        .collect::<Result<_, _>>()?;
    if tys.contains(&Some(Rt::Bool)) {
        return Err(unsupported(def, "bool kernel inputs"));
    }
    Ok(tys)
}

/// Lower the compiled definition `def` to a region: one `Word` input per runtime (`u64`)
/// source, one output per runtime target (`bool` results are `0`/`1` words); erased boundary
/// nodes are dropped. Calls are inlined.
pub fn catena_to_region(prog: &CatenaProgram, def: &str) -> Result<Region, CatenaError> {
    let term = kernel(prog, def)?;
    let tys = kernel_inputs(def, term)?;
    let n = tys.iter().flatten().count();
    let mut be = RegionBackend {
        b: RegionBuilder::new(vec![Ty::Word; n]),
    };
    let ports = be.b.inputs();
    let mut next = ports.into_iter();
    let args: Vec<Slot<Port>> = tys
        .iter()
        .map(|t| match t {
            Some(rt) => Slot::Val(*rt, next.next().expect("one port per runtime input")),
            None => Slot::Erased,
        })
        .collect();
    let outs = walk(prog, def, term, args, &mut be, 0)?;
    let outs: Vec<Port> = outs
        .into_iter()
        .filter_map(|s| match s {
            Slot::Val(_, p) => Some(p),
            Slot::Erased => None,
        })
        .collect();
    let region = be.b.finish(outs);
    region.check()?;
    Ok(region)
}

/// Evaluate the compiled definition `def` on its runtime inputs with upstream `uint64_t`
/// semantics, directly over the upstream graph.
pub fn eval_u64(prog: &CatenaProgram, def: &str, inputs: &[u64]) -> Result<Vec<u64>, CatenaError> {
    let term = kernel(prog, def)?;
    let tys = kernel_inputs(def, term)?;
    let n = tys.iter().flatten().count();
    if inputs.len() != n {
        return Err(CatenaError::Graph(format!(
            "`{def}` takes {n} runtime inputs, given {}",
            inputs.len()
        )));
    }
    let mut next = inputs.iter().copied();
    let args: Vec<Slot<u64>> = tys
        .iter()
        .map(|t| match t {
            Some(rt) => Slot::Val(*rt, next.next().expect("counted")),
            None => Slot::Erased,
        })
        .collect();
    let outs = walk(prog, def, term, args, &mut EvalBackend, 0)?;
    Ok(outs
        .into_iter()
        .filter_map(|s| match s {
            Slot::Val(_, v) => Some(v),
            Slot::Erased => None,
        })
        .collect())
}
