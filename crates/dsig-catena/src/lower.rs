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
use dsig_hypergraph::pancake_catena_weld::{
    Node, PBin, PCmp, Port, Region, RegionBuilder, Ty, WOp,
};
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
    /// `bool.and`, `bool.or`: C `&&`, `||` on `bool` operands.
    And,
    Or,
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
            | Self::NotEqual
            | Self::And
            | Self::Or => Rt::Bool,
            _ => Rt::U64,
        }
    }

    /// Runtime type of both operands.
    fn operand(self) -> Rt {
        match self {
            Self::And | Self::Or => Rt::Bool,
            _ => Rt::U64,
        }
    }
}

/// What a graph node carries: nothing at run time, a runtime value, or a statically known
/// function reference (the `val (-> D C)` nodes closure conversion produces).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Erased,
    Rt(Rt),
    Func,
}

/// Value of a node during the walk: erased (proofs, names, units), a runtime value, or a
/// function reference naming a compiled definition (upstream `Repr::Function`).
#[derive(Clone, Debug)]
enum Slot<V> {
    Erased,
    Val(Rt, V),
    Func(String),
}

impl<V> Slot<V> {
    fn rt(&self) -> Option<Rt> {
        match self {
            Slot::Val(r, _) => Some(*r),
            Slot::Erased | Slot::Func(_) => None,
        }
    }

    fn kind(&self) -> Kind {
        match self {
            Slot::Erased => Kind::Erased,
            Slot::Val(r, _) => Kind::Rt(*r),
            Slot::Func(_) => Kind::Func,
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

/// `lower_types::runtime` plus function references: `val (-> D C)` is a function reference
/// (upstream gives it no runtime representation; it only feeds callbacks).
fn node_kind(ty: &Obj) -> Result<Kind, CatenaError> {
    if let Some([inner]) = node(ty, "val")
        && node(inner, "->").is_some()
    {
        return Ok(Kind::Func);
    }
    Ok(runtime_ty(ty)?.map_or(Kind::Erased, Kind::Rt))
}

/// `codegen::default::function_parts`: the domain and codomain of a function reference type.
fn function_parts(ty: &Obj) -> Option<(&Obj, &Obj)> {
    let inner = match node(ty, "val") {
        Some([inner]) => inner,
        _ => ty,
    };
    match node(inner, "->") {
        Some([d, c]) => Some((d, c)),
        _ => None,
    }
}

/// A `1`-headed type, with or without arguments: what upstream `Value::flatten` drops
/// (`children(ty, "1").is_some()`).
fn is_unit(ty: &Obj) -> bool {
    node(ty, "1").is_some()
}

/// What an upstream operation means, given its operand slots and result types.
enum Class {
    Call,
    /// `name.<def>`: a reference to the compiled definition `<def>`.
    FnRef(String),
    /// `core.if` after closure conversion (`core.if_guarded` is refused: nothing exercises it).
    If,
    Const(u64),
    /// `bool.t` (`1`) or `bool.f` (`0`).
    BoolConst(u64),
    /// All results erased.
    Erased,
    /// Forward operand `k` (if any) as result 0; the other results are erased.
    Forward(Option<usize>),
    /// Forward these operands, in order, as the first results; the rest are erased.
    Prefix(Vec<usize>),
    Prim(Prim, usize, usize),
}

fn classify<V>(
    prog: &CatenaProgram,
    op: &str,
    ins: &[Slot<V>],
    in_tys: &[&Obj],
    out_tys: &[Kind],
    out_objs: &[&Obj],
) -> Result<Class, CatenaError> {
    if prog.runtime_term(op)?.is_some() {
        return Ok(Class::Call);
    }
    let all_out_erased = || {
        if out_tys.iter().all(|k| *k == Kind::Erased) {
            Ok(())
        } else {
            Err(unsupported(op, "an erased operation has a runtime result"))
        }
    };
    if let Some(hex) = op.strip_prefix("const.u64.0x") {
        if !ins.is_empty() || out_tys != [Kind::Rt(Rt::U64)] {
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
        // `codegen/default/meta.rs`: after flattening the operands (unit-typed ones vanish),
        // forward the prefix whose types equal the result types; every other operand and
        // result must be erased.
        let flat: Vec<usize> = (0..ins.len()).filter(|&i| !is_unit(in_tys[i])).collect();
        let prefix = flat
            .iter()
            .zip(out_objs)
            .take_while(|(i, b)| in_tys[**i] == **b)
            .count();
        if flat[prefix..]
            .iter()
            .any(|&i| ins[i].kind() != Kind::Erased)
        {
            return Err(unsupported(op, "meta projection drops a runtime operand"));
        }
        if out_tys[prefix..].iter().any(|k| *k != Kind::Erased) {
            return Err(unsupported(op, "meta projection adds a runtime result"));
        }
        return Ok(Class::Prefix(flat[..prefix].to_vec()));
    }
    match op {
        "smolcat.value.named_at" => {
            // `smolcat_compat/symbols.rs`: the witness is erased; the value keeps its runtime
            // representation under the named type.
            let [value, witness] = ins else {
                return Err(unsupported(op, "named_at takes a value and a witness"));
            };
            if witness.kind() != Kind::Erased
                || out_tys.len() != 1
                || !matches!(value.kind(), Kind::Rt(_))
                || value.kind() != out_tys[0]
            {
                return Err(unsupported(op, "named_at must preserve the runtime value"));
            }
            return Ok(Class::Forward(Some(0)));
        }
        ":.forget" | ":.ty" => {
            // `ops/structure.rs`: result 0 is the operand retyped, the rest erased.
            let [value] = ins else {
                return Err(unsupported(op, "expected one operand"));
            };
            if out_tys.is_empty()
                || !matches!(value.kind(), Kind::Rt(_))
                || value.kind() != out_tys[0]
            {
                return Err(unsupported(op, "must preserve the runtime value"));
            }
            if out_tys[1..].iter().any(|k| *k != Kind::Erased) {
                return Err(unsupported(op, "extra results must be erased"));
            }
            return Ok(Class::Forward(Some(0)));
        }
        ":.param" => {
            // `ops/structure.rs`: one operand; every result erased.
            if ins.len() != 1 {
                return Err(unsupported(op, "expected one operand"));
            }
            all_out_erased()?;
            return Ok(Class::Forward(None));
        }
        "unsafe.discard" => {
            // `ops/mod.rs`: one proof operand, unit results only.
            let ([proof], [ty]) = (ins, in_tys) else {
                return Err(unsupported(op, "discard requires one proof"));
            };
            if proof.kind() != Kind::Erased || !matches!(node(ty, "|-"), Some([_])) {
                return Err(unsupported(op, "discard requires a proof"));
            }
            if !out_objs.iter().all(|t| is_unit(t)) {
                return Err(unsupported(op, "discard can only return unit"));
            }
            return Ok(Class::Erased);
        }
        // `primitives::CONVERTED_PRIMITIVES`: the converted names dispatch as their source.
        "core.if" | "core.ifc" => return Ok(Class::If),
        _ => {}
    }
    if let Some(def) = op.strip_prefix("name.") {
        // `lower.rs::lower_operation`: a function reference has no operands and one output of
        // function type. Only compiled definitions can be called back.
        if !ins.is_empty() || out_tys != [Kind::Func] {
            return Err(unsupported(
                op,
                "function reference must be () -> (val (-> D C))",
            ));
        }
        if prog.runtime_term(def)?.is_none() {
            return Err(unsupported(op, "function reference to a non-definition"));
        }
        return Ok(Class::FnRef(def.to_owned()));
    }
    // `ops/numeric.rs`: `bool.t`/`bool.f` are `1`/`0`; `bool.and`/`bool.or` are `&&`/`||` on
    // two runtime `bool` operands with a `bool` result.
    if let Some(c) = match op {
        "bool.t" => Some(1),
        "bool.f" => Some(0),
        _ => None,
    } {
        if ins.iter().any(|s| s.kind() != Kind::Erased) || out_tys != [Kind::Rt(Rt::Bool)] {
            return Err(unsupported(op, "boolean constant must be () -> bool"));
        }
        return Ok(Class::BoolConst(c));
    }
    let prim = match op {
        "bool.and" => Some(Prim::And),
        "bool.or" => Some(Prim::Or),
        _ => match op.strip_prefix("stdlib.numeric.") {
            Some(name) => Some(Prim::from_numeric(name).ok_or_else(|| {
                unsupported(op, "numeric operation outside the lowered fragment")
            })?),
            None => None,
        },
    };
    if let Some(p) = prim {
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
        if ins[x].rt() != Some(p.operand()) || ins[y].rt() != Some(p.operand()) {
            return Err(unsupported(op, "operand types do not match the operation"));
        }
        if ins.iter().any(|s| s.kind() == Kind::Func) {
            return Err(unsupported(op, "function reference as a numeric operand"));
        }
        if out_tys != [Kind::Rt(p.result())] {
            return Err(unsupported(op, "result type does not match the operation"));
        }
        return Ok(Class::Prim(p, x, y));
    }
    Err(unsupported(op, "operation outside the lowered fragment"))
}

/// Builds one arm of a conditional (see [`Backend::cond`]).
type ArmFn<'a, B, V> = dyn FnMut(&mut B, usize, Vec<V>) -> Result<Vec<V>, CatenaError> + 'a;

/// How classified operations get their meaning.
trait Backend: Sized {
    type V: Clone;
    fn konst(&mut self, c: u64) -> Result<Self::V, CatenaError>;
    fn prim(&mut self, p: Prim, x: Self::V, y: Self::V) -> Result<Self::V, CatenaError>;
    /// Two-armed conditional: `arm(be, k, args)` builds arm `k` (`0` when `pred` is true) over
    /// `args` and returns its runtime results; the results of the conditional are those of the
    /// arm `pred` selects.
    fn cond(
        &mut self,
        pred: Self::V,
        args: Vec<Self::V>,
        arm: &mut ArmFn<'_, Self, Self::V>,
    ) -> Result<Vec<Self::V>, CatenaError>;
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
            // Both operands are `0`/`1` words, where bitwise `&`/`|` are `&&`/`||`.
            Prim::And => b.word(WOp::Bin(PBin::And), x, y),
            Prim::Or => b.word(WOp::Bin(PBin::Or), x, y),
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

    /// Both arms become sub-regions over `args` (a `Gamma` lowers and gates both).
    fn cond(
        &mut self,
        pred: Port,
        args: Vec<Port>,
        arm: &mut ArmFn<'_, Self, Port>,
    ) -> Result<Vec<Port>, CatenaError> {
        let mut arms = Vec::with_capacity(2);
        for k in 0..2 {
            let outer =
                std::mem::replace(&mut self.b, RegionBuilder::new(vec![Ty::Word; args.len()]));
            let ports = self.b.inputs();
            let built = arm(self, k, ports);
            let inner = std::mem::replace(&mut self.b, outer);
            arms.push(inner.finish(built?));
        }
        let [yes, no]: [Region; 2] = arms.try_into().expect("two arms");
        if yes.outputs.len() != no.outputs.len() {
            return Err(CatenaError::Graph(
                "conditional arms differ in result count".into(),
            ));
        }
        Ok(self.b.push(Node::Gamma {
            pred,
            args,
            arms: Box::new([yes, no]),
        }))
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
            Prim::And => u64::from(x != 0 && y != 0),
            Prim::Or => u64::from(x != 0 || y != 0),
        })
    }

    /// Only the selected arm runs, as in the upstream C `if`.
    fn cond(
        &mut self,
        pred: u64,
        args: Vec<u64>,
        arm: &mut ArmFn<'_, Self, u64>,
    ) -> Result<Vec<u64>, CatenaError> {
        arm(self, usize::from(pred == 0), args)
    }
}

/// One arm of a converted conditional: the callee and its operand slots. Runtime operand
/// values are placeholders, renumbered per arm by [`Backend::cond`].
struct ArmPlan<'p, V> {
    name: String,
    callee: &'p RuntimeTerm,
    args: Vec<Slot<V>>,
    /// Runtime kinds of the callee's results, in order.
    results: Vec<Rt>,
}

/// `lower.rs::callback` + `values.rs::Callback::new`: the captures are the environment's
/// non-unit fields; the function domain, flattened, starts with them; the remaining
/// parameters take `data` (runtime values) in order and are otherwise erased.
fn plan_arm<'p, V: Clone>(
    prog: &'p CatenaProgram,
    op: &str,
    env: &[Slot<V>],
    env_objs: &[&Obj],
    fun: &[Slot<V>],
    fun_objs: &[&Obj],
    data: &[(Rt, V)],
) -> Result<ArmPlan<'p, V>, CatenaError> {
    let ([Slot::Func(name)], [fty]) = (fun, fun_objs) else {
        return Err(unsupported(
            op,
            "expected a statically known function reference",
        ));
    };
    let (domain, _) =
        function_parts(fty).ok_or_else(|| unsupported(op, "expected a converted function type"))?;
    let mut params = catena_lang::pass::unpack_products::flatten_object(domain);
    let mut args: Vec<Slot<V>> = env
        .iter()
        .zip(env_objs)
        .filter(|(_, t)| !is_unit(t))
        .map(|(s, _)| s.clone())
        .collect();
    if args.len() > params.len() {
        return Err(unsupported(op, "environment exceeds function domain"));
    }
    let params = params.split_off(args.len());
    let mut data = data.iter();
    for p in &params {
        match node_kind(p)? {
            Kind::Rt(r) => {
                let (got, v) = data
                    .next()
                    .ok_or_else(|| unsupported(op, "not enough callback arguments"))?;
                if *got != r {
                    return Err(unsupported(op, "callback runtime argument type mismatch"));
                }
                args.push(Slot::Val(r, v.clone()));
            }
            Kind::Erased => args.push(Slot::Erased),
            Kind::Func => return Err(unsupported(op, "function-valued callback parameter")),
        }
    }
    if data.next().is_some() {
        return Err(unsupported(op, "too many runtime operands"));
    }
    let callee = prog
        .runtime_term(name)?
        .ok_or_else(|| unsupported(op, "callback to a non-definition"))?;
    let results = callee
        .targets
        .iter()
        .filter_map(|t| match node_kind(&callee.hypergraph.nodes[t.0]) {
            Ok(Kind::Rt(r)) => Some(Ok(r)),
            Ok(Kind::Erased) => None,
            Ok(Kind::Func) => Some(Err(unsupported(op, "function-valued branch result"))),
            Err(e) => Some(Err(e)),
        })
        .collect::<Result<_, _>>()?;
    Ok(ArmPlan {
        name: name.clone(),
        callee,
        args,
        results,
    })
}

/// Split `items` into the port groups `sizes` (upstream `source_sizes`).
fn groups<'a, T>(op: &str, items: &'a [T], sizes: &[usize]) -> Result<Vec<&'a [T]>, CatenaError> {
    if sizes.iter().sum::<usize>() != items.len() {
        return Err(CatenaError::Graph(format!(
            "`{op}`: port groups do not cover its operands"
        )));
    }
    let mut rest = items;
    Ok(sizes
        .iter()
        .map(|&n| {
            let (g, r) = rest.split_at(n);
            rest = r;
            g
        })
        .collect())
}

/// Lower a converted `core.if` (`ops/control.rs::conditional`).
#[allow(clippy::too_many_arguments)]
fn conditional<B: Backend>(
    prog: &CatenaProgram,
    op: &str,
    edge: &Edge,
    ins: &[Slot<B::V>],
    in_objs: &[&Obj],
    out_tys: &[Kind],
    be: &mut B,
    depth: usize,
) -> Result<Vec<Slot<B::V>>, CatenaError> {
    if depth >= MAX_INLINE_DEPTH {
        return Err(unsupported(op, "inline depth exceeded"));
    }
    let g = groups(op, ins, &edge.source_sizes)?;
    let go = groups(op, in_objs, &edge.source_sizes)?;
    let want = 7;
    if g.len() != want {
        return Err(unsupported(op, "invalid conditional operands"));
    }
    let [Slot::Val(Rt::Bool, pred)] = g[0] else {
        return Err(unsupported(op, "the condition must be one bool"));
    };
    // `runtime_args(&[context, contracts])`: function references are not runtime values.
    let data: Vec<(Rt, B::V)> = g[1]
        .iter()
        .chain(g[6])
        .filter_map(|s| match s {
            Slot::Val(r, v) => Some((*r, v.clone())),
            _ => None,
        })
        .collect();
    let plans = [
        plan_arm(prog, op, g[2], go[2], g[3], go[3], &data)?,
        plan_arm(prog, op, g[4], go[4], g[5], go[5], &data)?,
    ];
    if plans[0].results != plans[1].results {
        return Err(unsupported(op, "branch result types differ"));
    }
    // The conditional's operands: arm 0's runtime operands, then arm 1's.
    let runtime = |p: &ArmPlan<'_, B::V>| -> Vec<B::V> {
        p.args
            .iter()
            .filter_map(|s| match s {
                Slot::Val(_, v) => Some(v.clone()),
                _ => None,
            })
            .collect()
    };
    let offsets = [0, runtime(&plans[0]).len()];
    let mut all = runtime(&plans[0]);
    all.extend(runtime(&plans[1]));
    let mut arm = |be: &mut B, k: usize, given: Vec<B::V>| -> Result<Vec<B::V>, CatenaError> {
        let plan = &plans[k];
        let mut given = given.into_iter().skip(offsets[k]);
        let args = plan
            .args
            .iter()
            .map(|s| match s {
                Slot::Val(r, _) => Slot::Val(*r, given.next().expect("one value per operand")),
                other => other.clone(),
            })
            .collect();
        let outs = walk(prog, &plan.name, plan.callee, args, be, depth + 1)?;
        Ok(outs
            .into_iter()
            .filter_map(|s| match s {
                Slot::Val(_, v) => Some(v),
                _ => None,
            })
            .collect())
    };
    let merged = be.cond(pred.clone(), all, &mut arm)?;
    // `ops::results`: runtime results take the merged values in order; the rest are erased.
    let mut merged = plans[0].results.iter().copied().zip(merged);
    let outs = out_tys
        .iter()
        .map(|k| match k {
            Kind::Rt(r) => match merged.next() {
                Some((got, v)) if got == *r => Ok(Slot::Val(*r, v)),
                _ => Err(unsupported(op, "conditional result type mismatch")),
            },
            Kind::Erased => Ok(Slot::Erased),
            Kind::Func => Err(unsupported(op, "function-valued conditional result")),
        })
        .collect::<Result<Vec<_>, _>>()?;
    if merged.next().is_some() {
        return Err(unsupported(op, "too many conditional results"));
    }
    Ok(outs)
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
    let tys: Vec<Kind> = g.nodes.iter().map(node_kind).collect::<Result<_, _>>()?;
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
        if a.kind() != tys[s.0] {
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
        let out_tys: Vec<Kind> = adj.targets.iter().map(|t| tys[t.0]).collect();
        let outs: Vec<Slot<B::V>> = match classify(prog, op, &ins, &in_objs, &out_tys, &out_objs)? {
            Class::Call => {
                if depth >= MAX_INLINE_DEPTH {
                    return Err(unsupported(op, "inline depth exceeded"));
                }
                let callee = prog.runtime_term(op)?.expect("classified as a call");
                walk(prog, op, callee, ins, be, depth + 1)?
            }
            Class::FnRef(def) => vec![Slot::Func(def)],
            Class::If => conditional(prog, op, edge, &ins, &in_objs, &out_tys, be, depth)?,
            Class::Const(c) => vec![Slot::Val(Rt::U64, be.konst(c)?)],
            Class::BoolConst(c) => vec![Slot::Val(Rt::Bool, be.konst(c)?)],
            Class::Erased => vec![Slot::Erased; out_tys.len()],
            Class::Forward(k) => {
                let mut o = vec![Slot::Erased; out_tys.len()];
                if let Some(k) = k {
                    o[0] = ins[k].clone();
                }
                o
            }
            Class::Prefix(k) => {
                let mut o: Vec<Slot<B::V>> = k.iter().map(|&i| ins[i].clone()).collect();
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
            if o.kind() != tys[t.0] {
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
            val[t.0].clone().ok_or_else(|| {
                CatenaError::Graph(format!("`{name}`: output node {} undriven", t.0))
            })
        })
        .collect()
}

/// The graph of `def`, which upstream code generation must have lowered from an entry point
/// (so it passed upstream's operation dispatch and type binding, not only this crate's).
fn kernel<'p>(prog: &'p CatenaProgram, def: &str) -> Result<&'p RuntimeTerm, CatenaError> {
    let term = prog
        .runtime_term(def)?
        .ok_or_else(|| CatenaError::Definition(format!("`{def}` was not compiled")))?;
    if !prog.lowered_by_codegen(def) {
        return Err(CatenaError::Definition(format!(
            "upstream code generation did not lower `{def}` from an entry point"
        )));
    }
    Ok(term)
}

/// Runtime boundary of a kernel: `Some(rt)` per runtime source, in order. Kernel inputs must be
/// `u64` (a `bool` input would need a `0`/`1` range the region boundary does not state).
fn kernel_inputs(def: &str, term: &RuntimeTerm) -> Result<Vec<Option<Rt>>, CatenaError> {
    let tys: Vec<Option<Rt>> = term
        .sources
        .iter()
        .map(|s| match node_kind(&term.hypergraph.nodes[s.0])? {
            Kind::Rt(r) => Ok(Some(r)),
            Kind::Erased => Ok(None),
            Kind::Func => Err(unsupported(def, "function-valued kernel input")),
        })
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
    let outs: Vec<Port> = runtime_outputs(def, outs)?;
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
    runtime_outputs(def, outs)
}

/// The runtime values among a kernel's results; a function-valued kernel result is refused.
fn runtime_outputs<V>(def: &str, outs: Vec<Slot<V>>) -> Result<Vec<V>, CatenaError> {
    outs.into_iter()
        .filter_map(|s| match s {
            Slot::Val(_, v) => Some(Ok(v)),
            Slot::Erased => None,
            Slot::Func(_) => Some(Err(unsupported(def, "function-valued kernel result"))),
        })
        .collect()
}
