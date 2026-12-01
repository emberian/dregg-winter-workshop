//! Lowering of upstream runtime graphs (`report.unpacked_products`) to dsig regions, and an
//! independent evaluator over the same graphs.
//!
//! Both walk the graph once in dependency order and share the operation classification
//! ([`classify`]): the part that decides what an upstream operation means, mirroring upstream
//! code generation (`catena-lang/src/codegen/default`). The two backends then give the
//! classified operations their meaning separately: [`RegionBackend`] emits region word nodes
//! (lowering `f32`/`bf16` and dynamic shifts via [`crate::softfloat`]), while [`EvalBackend`]
//! computes C/IEEE-754 semantics directly using Rust's native integer and `f32` operations
//! without touching any region code. Tests compare the two.

use catena_lang::pass::record_boundary_sizes::OperationWithBoundarySizes;
use dsig_hypergraph::pancake_catena_weld::{
    Node, PBin, PCmp, PShift, Port, Region, RegionBuilder, Ty, WOp,
};
use hexpr::Operation;
use metacat::tree::Tree;

use crate::{CatenaError, CatenaProgram, RuntimeTerm, softfloat};

/// Upstream object type of a graph node.
pub type Obj = Tree<(), Operation>;

/// Inline depth bound. Catena definitions do not recurse; this only stops a malformed program.
const MAX_INLINE_DEPTH: usize = 256;

/// Maximum static trip count lowered to `Node::Theta`.
const MAX_THETA_TRIP: u64 = 4096;

/// Runtime representation of a node, as upstream `lower_types::runtime` decides it, covering the
/// pure value, scalar, and handle-descriptor fragment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rt {
    Bool,
    U32,
    U64,
    F32,
    Bf16,
    Bf16x2,
    /// `catena_mem_own_t { void* data; uint64_t len; }` (2 words).
    MemOwn,
    /// `catena_mem_ref_t { void* data; uint64_t len; }` (2 words).
    MemRef,
    /// `catena_global<T> { T* data; uint64_t count; uint64_t bytes; }` (3 words) carrying
    /// `(sizeof(T), alignof(T))`.
    Global(usize, usize),
    /// `catena_grid { dim3 blocks, threads; }` as `(bx, by, tx, ty)` (4 words).
    Grid,
    /// `catena_index { uint64_t x, y, z; }` (3 words).
    Index,
    /// `catena_block { catena_grid grid; catena_index index; }` (7 words).
    Block,
    /// `catena_thread { catena_block block; catena_index index; }` (10 words).
    Thread,
}

impl Rt {
    /// Number of 64-bit `Ty::Word` ports carrying one value of this runtime type.
    pub fn word_count(self) -> usize {
        match self {
            Self::Bool | Self::U32 | Self::U64 | Self::F32 | Self::Bf16 | Self::Bf16x2 => 1,
            Self::MemOwn | Self::MemRef => 2,
            Self::Global(..) | Self::Index => 3,
            Self::Grid => 4,
            Self::Block => 7,
            Self::Thread => 10,
        }
    }

    fn is_numeric(self) -> bool {
        matches!(self, Self::U32 | Self::U64 | Self::F32 | Self::Bf16)
    }

    fn is_integral(self) -> bool {
        matches!(self, Self::U32 | Self::U64)
    }

    fn elem_layout(self) -> Option<(usize, usize)> {
        Some(match self {
            Self::Bool => (1, 1),
            Self::Bf16 => (2, 2),
            Self::U32 | Self::F32 | Self::Bf16x2 => (4, 4),
            Self::U64 => (8, 8),
            _ => return None,
        })
    }
}

/// Scalar word primitive lowered by [`Backend::prim`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Prim {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    CeilDivU64,
    BitAnd,
    BitOr,
    BitXor,
    Lsl(u32),
    Lsr(u32),
    Asr(u32),
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    Equal,
    NotEqual,
    Min,
    Max,
    /// `bool.and`, `bool.or`: C `&&`, `||` on `0`/`1` `bool` operands.
    And,
    Or,
    /// Assert `x != 0`: traps in `EvalBackend` and fails `Region::eval_honest` / proof via
    /// division by zero (`0 / x`).
    Assert,
    U32Add,
    U32Sub,
    U32Mul,
    U32Div,
    U32Rem,
    U32CeilDiv,
    U32ShiftRight,
    U64ToU32,
    U32ToF32,
    F32RoundToU32,
    F32Add,
    F32Sub,
    F32Mul,
    F32Div,
    F32Neg,
    F32Less,
    F32LessEqual,
    F32Greater,
    F32GreaterEqual,
    F32Equal,
    F32NotEqual,
    F32Min,
    F32Max,
    Bf16Add,
    Bf16Sub,
    Bf16Mul,
    Bf16Div,
    Bf16Neg,
    Bf16Less,
    Bf16LessEqual,
    Bf16Greater,
    Bf16GreaterEqual,
    Bf16Equal,
    Bf16NotEqual,
    Bf16Min,
    Bf16Max,
    Bf16ToF32,
    F32ToBf16,
    Bf16x2Pack,
    Bf16x2Low,
    Bf16x2High,
}

impl Prim {
    fn from_numeric(name: &str, ty: Rt) -> Option<Self> {
        Some(match (ty, name) {
            (Rt::U64, "+") => Self::Add,
            (Rt::U64, "-") => Self::Sub,
            (Rt::U64, "*") => Self::Mul,
            (Rt::U64, "/") => Self::Div,
            // Smolcat exports `%` under its hexadecimal escape (upstream `ops/numeric.rs`).
            (Rt::U64, "escaped.25") => Self::Rem,
            (Rt::U64, "ceil_div" | "ceil_div_u64") => Self::CeilDivU64,
            (Rt::U64, "less") => Self::Less,
            (Rt::U64, "less_equal") => Self::LessEqual,
            (Rt::U64, "greater") => Self::Greater,
            (Rt::U64, "greater_equal") => Self::GreaterEqual,
            (Rt::U64, "equal") => Self::Equal,
            (Rt::U64, "not_equal") => Self::NotEqual,
            (Rt::U64, "min") => Self::Min,
            (Rt::U64, "max") => Self::Max,
            (Rt::U32, "+") => Self::U32Add,
            (Rt::U32, "-") => Self::U32Sub,
            (Rt::U32, "*") => Self::U32Mul,
            (Rt::U32, "/") => Self::U32Div,
            (Rt::U32, "escaped.25") => Self::U32Rem,
            (Rt::U32, "ceil_div" | "ceil_div_u32") => Self::U32CeilDiv,
            (Rt::U32, "less") => Self::Less,
            (Rt::U32, "less_equal") => Self::LessEqual,
            (Rt::U32, "greater") => Self::Greater,
            (Rt::U32, "greater_equal") => Self::GreaterEqual,
            (Rt::U32, "equal") => Self::Equal,
            (Rt::U32, "not_equal") => Self::NotEqual,
            (Rt::U32, "min") => Self::Min,
            (Rt::U32, "max") => Self::Max,
            (Rt::F32, "+") => Self::F32Add,
            (Rt::F32, "-") => Self::F32Sub,
            (Rt::F32, "*") => Self::F32Mul,
            (Rt::F32, "/") => Self::F32Div,
            (Rt::F32, "less") => Self::F32Less,
            (Rt::F32, "less_equal") => Self::F32LessEqual,
            (Rt::F32, "greater") => Self::F32Greater,
            (Rt::F32, "greater_equal") => Self::F32GreaterEqual,
            (Rt::F32, "equal") => Self::F32Equal,
            (Rt::F32, "not_equal") => Self::F32NotEqual,
            (Rt::F32, "min") => Self::F32Min,
            (Rt::F32, "max") => Self::F32Max,
            (Rt::Bf16, "+") => Self::Bf16Add,
            (Rt::Bf16, "-") => Self::Bf16Sub,
            (Rt::Bf16, "*") => Self::Bf16Mul,
            (Rt::Bf16, "/") => Self::Bf16Div,
            (Rt::Bf16, "less") => Self::Bf16Less,
            (Rt::Bf16, "less_equal") => Self::Bf16LessEqual,
            (Rt::Bf16, "greater") => Self::Bf16Greater,
            (Rt::Bf16, "greater_equal") => Self::Bf16GreaterEqual,
            (Rt::Bf16, "equal") => Self::Bf16Equal,
            (Rt::Bf16, "not_equal") => Self::Bf16NotEqual,
            (Rt::Bf16, "min") => Self::Bf16Min,
            (Rt::Bf16, "max") => Self::Bf16Max,
            _ => return None,
        })
    }

    fn result_for(self, operand: Rt) -> Rt {
        match self {
            Self::Less
            | Self::LessEqual
            | Self::Greater
            | Self::GreaterEqual
            | Self::Equal
            | Self::NotEqual
            | Self::And
            | Self::Or
            | Self::F32Less
            | Self::F32LessEqual
            | Self::F32Greater
            | Self::F32GreaterEqual
            | Self::F32Equal
            | Self::F32NotEqual
            | Self::Bf16Less
            | Self::Bf16LessEqual
            | Self::Bf16Greater
            | Self::Bf16GreaterEqual
            | Self::Bf16Equal
            | Self::Bf16NotEqual => Rt::Bool,
            Self::U64ToU32 | Self::F32RoundToU32 | Self::U32ShiftRight => Rt::U32,
            Self::U32ToF32 | Self::Bf16ToF32 => Rt::F32,
            Self::F32ToBf16 | Self::Bf16x2Low | Self::Bf16x2High => Rt::Bf16,
            Self::Bf16x2Pack => Rt::Bf16x2,
            _ => operand,
        }
    }
}

/// Evaluate pure integer primitives on statically known constants (for constant-bound folds and
/// constant shift amounts).
fn fold_const(p: Prim, x: u64, y: u64) -> Option<u64> {
    Some(match p {
        Prim::Add => x.wrapping_add(y),
        Prim::Sub => x.wrapping_sub(y),
        Prim::Mul => x.wrapping_mul(y),
        Prim::Div => x.checked_div(y)?,
        Prim::Rem => x.checked_rem(y)?,
        Prim::CeilDivU64 => x.checked_div(y)?.wrapping_add(u64::from(x.checked_rem(y)? != 0)),
        Prim::BitAnd => x & y,
        Prim::BitOr => x | y,
        Prim::BitXor => x ^ y,
        Prim::Lsl(k) if k < 64 => x.wrapping_shl(k),
        Prim::Lsr(k) if k < 64 => x.wrapping_shr(k),
        Prim::Asr(k) if k < 64 => ((x as i64).wrapping_shr(k)) as u64,
        Prim::Less => u64::from(x < y),
        Prim::LessEqual => u64::from(x <= y),
        Prim::Greater => u64::from(x > y),
        Prim::GreaterEqual => u64::from(x >= y),
        Prim::Equal => u64::from(x == y),
        Prim::NotEqual => u64::from(x != y),
        Prim::Min => x.min(y),
        Prim::Max => x.max(y),
        Prim::And => u64::from(x != 0 && y != 0),
        Prim::Or => u64::from(x != 0 || y != 0),
        Prim::U32Add => u64::from((x as u32).wrapping_add(y as u32)),
        Prim::U32Sub => u64::from((x as u32).wrapping_sub(y as u32)),
        Prim::U32Mul => u64::from((x as u32).wrapping_mul(y as u32)),
        Prim::U32Div => u64::from((x as u32).checked_div(y as u32)?),
        Prim::U32Rem => u64::from((x as u32).checked_rem(y as u32)?),
        Prim::U32CeilDiv => {
            let (a, b) = (x as u32, y as u32);
            u64::from(a.checked_div(b)?.wrapping_add(u32::from(a.checked_rem(b)? != 0)))
        }
        Prim::U32ShiftRight if y < 32 => u64::from((x as u32) >> (y as u32)),
        Prim::U64ToU32 if x <= u64::from(u32::MAX) => x,
        _ => return None,
    })
}

/// What a graph node carries: nothing at run time, a runtime value, or a statically known
/// function reference (the `val (-> D C)` nodes closure conversion produces).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Erased,
    Rt(Rt),
    Func,
}

/// Value of a node during the walk: erased (proofs, names, units), a runtime value (one or more
/// 64-bit words plus optional statically known scalar constant), or a function reference naming
/// a compiled definition or primitive (upstream `Repr::Function`).
#[derive(Clone, Debug)]
enum Slot<V> {
    Erased,
    Val(Rt, Vec<V>, Option<u64>),
    Func(String),
}

impl<V> Slot<V> {
    fn rt(&self) -> Option<Rt> {
        match self {
            Slot::Val(r, _, _) => Some(*r),
            Slot::Erased | Slot::Func(_) => None,
        }
    }

    fn kind(&self) -> Kind {
        match self {
            Slot::Erased => Kind::Erased,
            Slot::Val(r, _, _) => Kind::Rt(*r),
            Slot::Func(_) => Kind::Func,
        }
    }

    fn single(&self) -> Option<(Rt, &V, Option<u64>)> {
        match self {
            Slot::Val(r, ws, c) if ws.len() == 1 => Some((*r, &ws[0], *c)),
            _ => None,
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

fn concrete_ty(ty: &Obj) -> Result<Rt, CatenaError> {
    let Tree::Node(op, 0, args) = ty else {
        return Err(unsupported(
            &format!("{ty:?}"),
            "abstract type has no runtime representation",
        ));
    };
    match (op.as_str(), args.as_slice()) {
        ("bool", []) => Ok(Rt::Bool),
        ("u32", []) => Ok(Rt::U32),
        ("u64", []) => Ok(Rt::U64),
        ("f32", []) => Ok(Rt::F32),
        ("bf16", []) => Ok(Rt::Bf16),
        ("bf16x2", []) => Ok(Rt::Bf16x2),
        ("mem", [cap]) if node(cap, "cap.own") == Some(&[]) => Ok(Rt::MemOwn),
        ("mem", [cap]) if node(cap, "cap.ref") == Some(&[]) => Ok(Rt::MemRef),
        ("stdlib.gpu.memory.type.Ix" | "stdlib.gpu.memory.type.SlotName", [_]) => Ok(Rt::U64),
        ("stdlib.gpu.memory.type.Global", [_, element]) => {
            let elem = concrete_ty(element)?;
            let (sz, al) = elem.elem_layout().ok_or_else(|| {
                unsupported(&format!("{ty:?}"), "unsupported global element type")
            })?;
            Ok(Rt::Global(sz, al))
        }
        ("stdlib.gpu.geometry.type.Grid", [_, _]) => Ok(Rt::Grid),
        ("stdlib.gpu.geometry.type.Block", [_, _, _]) => Ok(Rt::Block),
        ("stdlib.gpu.geometry.type.Thread", [_, _, _, _]) => Ok(Rt::Thread),
        ("stdlib.gpu.geometry.type.Index", [_]) => Ok(Rt::Index),
        _ => Err(unsupported(
            &format!("{ty:?}"),
            "runtime type outside the lowered fragment",
        )),
    }
}

/// `lower_types::runtime`: `val T` and `: name T` carry a `T`; products must already be
/// unpacked; everything else (propositions, names, units) is erased.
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
    concrete_ty(inner).map(Some)
}

/// `lower_types::runtime` plus function references: `val (-> D C)` is a function reference
/// (upstream gives it no runtime representation; it only feeds callbacks and `eval`).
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

/// Resolve closure-converted callback alias names to their source primitive name
/// (`codegen/default/primitives.rs`).
fn source_primitive(op: &str) -> &str {
    match op {
        "core.ifc" => "core.if",
        "core.if_guardedc" => "core.if_guarded",
        "core.fold.boundedc" => "core.fold.bounded",
        "core.fold.tracec" => "core.fold.trace",
        "core.fold.bounded_u64c" => "core.fold.bounded_u64",
        "core.fold.trace_u64c" => "core.fold.trace_u64",
        "unsafe.launchc" => "unsafe.launch",
        "unsafe.launch_sharedc" => "unsafe.launch_shared",
        other => other,
    }
}

/// Descriptor / geometry operations that take or produce multi-word structs.
#[derive(Clone, Copy, Debug)]
enum StructOp {
    MemCast { size: usize, align: usize },
    GlobalFromMem { size: usize, align: usize },
    GlobalToMem,
    GlobalCastEqual,
    GlobalSize,
    MakeGrid,
    BlockIndex,
    InBlockIndex,
    InGridIndex,
    IndexCoord(usize),
    RowMajor,
}

/// What an upstream operation means, given its operand slots and result types.
enum Class {
    Call,
    /// `eval` of a statically known function reference.
    Eval,
    /// `name.<def>`: a reference to a compiled definition or primitive `<def>`.
    FnRef(String),
    /// `core.if` / `core.if_guarded` after closure conversion.
    If { guarded: bool },
    /// `core.fold.{bounded,trace}[_u64]` after closure conversion.
    Fold { is_u64: bool, has_trace: bool },
    /// Scalar constant `(rt, bits)`.
    Const(Rt, u64),
    /// All results erased.
    Erased,
    /// `stdlib.assert.assert_true`: assert operand `idx` is nonzero, all outputs erased.
    Assert(usize),
    /// Forward operand `k` (if any) as result 0 (retyped to `out_tys[0]`); the rest are erased.
    Forward(Option<usize>),
    /// Forward operand `k` into the single runtime output, preserving bits under a new scalar `Rt`.
    Retype(usize, Rt),
    /// Forward these operands, in order, as the first results; the rest are erased.
    Prefix(Vec<usize>),
    /// Unary scalar primitive on runtime operand `x` producing `result_rt`.
    Unary(Prim, usize, Rt),
    /// Binary scalar primitive on runtime operands `(x, y)` producing `result_rt`.
    Prim(Prim, usize, usize, Rt),
    /// Pure memory-descriptor or GPU-geometry struct operation.
    Struct(StructOp),
}

fn single_rt_out(op: &str, out_tys: &[Kind]) -> Result<Rt, CatenaError> {
    let mut found = None;
    for k in out_tys {
        match k {
            Kind::Rt(r) => {
                if found.is_some() {
                    return Err(unsupported(op, "expected one runtime result"));
                }
                found = Some(*r);
            }
            Kind::Erased => {}
            Kind::Func => return Err(unsupported(op, "function-valued primitive result")),
        }
    }
    found.ok_or_else(|| unsupported(op, "expected one runtime result"))
}

fn classify<V>(
    prog: &CatenaProgram,
    op_raw: &str,
    ins: &[Slot<V>],
    in_tys: &[&Obj],
    out_tys: &[Kind],
    out_objs: &[&Obj],
) -> Result<Class, CatenaError> {
    if prog.runtime_term(op_raw)?.is_some() {
        return Ok(Class::Call);
    }
    let op = source_primitive(op_raw);
    let all_out_erased = || {
        if out_tys.iter().all(|k| *k == Kind::Erased) {
            Ok(())
        } else {
            Err(unsupported(op, "an erased operation has a runtime result"))
        }
    };
    if let Some(rest) = op
        .strip_prefix("type.const.")
        .or_else(|| op.strip_prefix("const."))
    {
        let (kind, hex) = rest
            .split_once(".0x")
            .ok_or_else(|| unsupported(op, "invalid integer constant"))?;
        let (width, rt) = match kind {
            "u32" => (8, Rt::U32),
            "u64" => (16, Rt::U64),
            _ => return Err(unsupported(op, "integer constant outside u32/u64")),
        };
        if !ins.is_empty() || single_rt_out(op, out_tys)? != rt {
            return Err(unsupported(op, "constant type or arity mismatch"));
        }
        if hex.len() != width || !hex.bytes().all(|c| c.is_ascii_hexdigit()) {
            return Err(unsupported(op, "invalid integer constant width"));
        }
        let c = u64::from_str_radix(hex, 16).map_err(|e| unsupported(op, e.to_string()))?;
        return Ok(Class::Const(rt, c));
    }
    if matches!(
        op,
        "numeric.u32_subtype_u64"
            | "stdlib.numeric.integral.int"
            | "stdlib.numeric.integral.u32"
            | "stdlib.numeric.integral.u64"
            | "stdlib.numeric.numeric.int"
            | "stdlib.numeric.numeric.u32"
            | "stdlib.numeric.numeric.u64"
            | "stdlib.numeric.numeric.f32"
            | "stdlib.numeric.numeric.bf16"
            | "stdlib.numeric.signed.int"
            | "stdlib.numeric.signed.f32"
            | "stdlib.numeric.signed.bf16"
            | "stdlib.numeric.floating.f32"
            | "stdlib.numeric.floating.bf16"
            | "stdlib.gpu.memory.memoryelement.u32"
            | "stdlib.gpu.memory.memoryelement.u64"
            | "stdlib.gpu.memory.memoryelement.f32"
            | "stdlib.gpu.memory.memoryelement.bf16"
            | "stdlib.gpu.memory.memoryelement.bf16x2"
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
        "eval" => return Ok(Class::Eval),
        "smolcat.callback.symbol" => {
            if ins.iter().any(|s| s.kind() != Kind::Erased) {
                return Err(unsupported(op, "callback symbol requires erased inputs"));
            }
            all_out_erased()?;
            return Ok(Class::Erased);
        }
        "smolcat.value.named" => {
            let flat: Vec<usize> = (0..ins.len()).filter(|&i| !is_unit(in_tys[i])).collect();
            let [v_idx] = flat.as_slice() else {
                return Err(unsupported(op, "named takes one operand"));
            };
            if out_tys.len() != 1 || ins[*v_idx].kind() != out_tys[0] {
                return Err(unsupported(op, "named must preserve the runtime value"));
            }
            return Ok(Class::Forward(Some(*v_idx)));
        }
        "smolcat.value.named_at" => {
            let flat: Vec<usize> = (0..ins.len()).filter(|&i| !is_unit(in_tys[i])).collect();
            let [v_idx, w_idx] = flat.as_slice() else {
                return Err(unsupported(op, "named_at takes a value and a witness"));
            };
            if ins[*w_idx].kind() != Kind::Erased
                || out_tys.len() != 1
                || ins[*v_idx].kind() != out_tys[0]
            {
                return Err(unsupported(op, "named_at must preserve the runtime value"));
            }
            return Ok(Class::Forward(Some(*v_idx)));
        }
        ":.forget" | ":.ty" => {
            // `ops/structure.rs`: result 0 is the operand retyped, the rest erased.
            let [value] = ins else {
                return Err(unsupported(op, "expected one operand"));
            };
            if out_tys.is_empty() || value.kind() != out_tys[0] {
                return Err(unsupported(op, "must preserve the runtime value"));
            }
            if out_tys[1..].iter().any(|k| *k != Kind::Erased) {
                return Err(unsupported(op, "extra results must be erased"));
            }
            return Ok(Class::Forward(Some(0)));
        }
        ":.param" => {
            if ins.len() != 1 {
                return Err(unsupported(op, "expected one operand"));
            }
            all_out_erased()?;
            return Ok(Class::Forward(None));
        }
        "unsafe.discard" => {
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
        "unsafe.assume" => {
            if in_tys.iter().any(|ty| !is_unit(ty)) {
                return Err(unsupported(op, "assume requires unit"));
            }
            if !matches!(out_objs, [ty] if matches!(node(ty, "|-"), Some([_]))) {
                return Err(unsupported(op, "assume must return one proof"));
            }
            all_out_erased()?;
            return Ok(Class::Erased);
        }
        "ax-mp" | "stdlib.assert.ax_mp" | "core.and_intro" | "core.and_elim" | "core.truth" => {
            if ins.iter().any(|s| s.kind() != Kind::Erased) {
                return Err(unsupported(op, "logical rule requires erased operands"));
            }
            all_out_erased()?;
            return Ok(Class::Erased);
        }
        "stdlib.assert.assert_true" => {
            let rt: Vec<usize> = ins
                .iter()
                .enumerate()
                .filter(|(_, s)| s.rt().is_some())
                .map(|(i, _)| i)
                .collect();
            let [cond] = rt.as_slice() else {
                return Err(unsupported(op, "assert_true requires one condition"));
            };
            if ins[*cond].rt() != Some(Rt::Bool) {
                return Err(unsupported(op, "assert_true condition must be bool"));
            }
            all_out_erased()?;
            return Ok(Class::Assert(*cond));
        }
        "core.if" => return Ok(Class::If { guarded: false }),
        "core.if_guarded" => return Ok(Class::If { guarded: true }),
        "core.fold.bounded" => {
            return Ok(Class::Fold {
                is_u64: false,
                has_trace: false,
            });
        }
        "core.fold.trace" => {
            return Ok(Class::Fold {
                is_u64: false,
                has_trace: true,
            });
        }
        "core.fold.bounded_u64" => {
            return Ok(Class::Fold {
                is_u64: true,
                has_trace: false,
            });
        }
        "core.fold.trace_u64" => {
            return Ok(Class::Fold {
                is_u64: true,
                has_trace: true,
            });
        }
        _ => {}
    }
    if let Some(def) = op.strip_prefix("name.") {
        // `lower.rs::lower_operation`: a function reference has no operands and one output of
        // function type. May name a compiled definition or a primitive (invoked via `eval`).
        if !ins.is_empty() || out_tys != [Kind::Func] {
            return Err(unsupported(
                op,
                "function reference must be () -> (val (-> D C))",
            ));
        }
        return Ok(Class::FnRef(def.to_owned()));
    }
    if let Some(c) = match op {
        "bool.t" => Some(1),
        "bool.f" => Some(0),
        _ => None,
    } {
        if ins.iter().any(|s| s.kind() != Kind::Erased) || single_rt_out(op, out_tys)? != Rt::Bool {
            return Err(unsupported(op, "boolean constant must be () -> bool"));
        }
        return Ok(Class::Const(Rt::Bool, c));
    }

    // Collect runtime operands in order (erased proofs/names/units are skipped).
    if ins.iter().any(|s| s.kind() == Kind::Func) {
        return Err(unsupported(op, "unexpected function reference operand"));
    }
    let rt_idx: Vec<usize> = ins
        .iter()
        .enumerate()
        .filter(|(_, s)| s.rt().is_some())
        .map(|(i, _)| i)
        .collect();

    // Pure memory-descriptor & GPU-geometry operations (`ops/memory.rs`, `ops/geometry.rs`).
    if let Some(mname) = op.strip_prefix("stdlib.gpu.memory.") {
        match mname {
            "mem_cast_own_f32" | "mem_cast_ref_f32" => {
                return Ok(Class::Struct(StructOp::MemCast { size: 4, align: 4 }));
            }
            "mem_cast_own_u64" | "mem_cast_ref_u64" => {
                return Ok(Class::Struct(StructOp::MemCast { size: 8, align: 8 }));
            }
            "mem_cast_own_bf16" | "mem_cast_ref_bf16" => {
                return Ok(Class::Struct(StructOp::MemCast { size: 2, align: 2 }));
            }
            "mem_cast_own_bf16x2" | "mem_cast_ref_bf16x2" => {
                return Ok(Class::Struct(StructOp::MemCast { size: 4, align: 4 }));
            }
            "global_own_u32" | "global_ref_u32" | "global_own_f32" | "global_ref_f32"
            | "global_own_bf16x2" | "global_ref_bf16x2" => {
                return Ok(Class::Struct(StructOp::GlobalFromMem {
                    size: 4,
                    align: 4,
                }));
            }
            "global_own_u64" | "global_ref_u64" => {
                return Ok(Class::Struct(StructOp::GlobalFromMem {
                    size: 8,
                    align: 8,
                }));
            }
            "global_own_bf16" | "global_ref_bf16" => {
                return Ok(Class::Struct(StructOp::GlobalFromMem {
                    size: 2,
                    align: 2,
                }));
            }
            "global_u32_to_mem"
            | "global_u64_to_mem"
            | "global_f32_to_mem"
            | "global_bf16_to_mem"
            | "global_bf16x2_to_mem" => {
                return Ok(Class::Struct(StructOp::GlobalToMem));
            }
            "global_cast_equal_own" | "global_cast_equal_ref" => {
                return Ok(Class::Struct(StructOp::GlobalCastEqual));
            }
            "size" => return Ok(Class::Struct(StructOp::GlobalSize)),
            "ix" | "slot_name" => {
                let [x] = rt_idx.as_slice() else {
                    return Err(unsupported(op, "ix/slot_name requires one u64 operand"));
                };
                if ins[*x].rt() != Some(Rt::U64) || single_rt_out(op, out_tys)? != Rt::U64 {
                    return Err(unsupported(op, "ix/slot_name must be u64 -> u64"));
                }
                return Ok(Class::Retype(*x, Rt::U64));
            }
            _ => {
                return Err(unsupported(
                    op,
                    "memory operation outside the pure descriptor fragment",
                ));
            }
        }
    }
    if let Some(gname) = op.strip_prefix("stdlib.gpu.geometry.") {
        return match gname {
            "make_grid" => Ok(Class::Struct(StructOp::MakeGrid)),
            "block_index" => Ok(Class::Struct(StructOp::BlockIndex)),
            "in_block_index" => Ok(Class::Struct(StructOp::InBlockIndex)),
            "in_grid_index" => Ok(Class::Struct(StructOp::InGridIndex)),
            "x" => Ok(Class::Struct(StructOp::IndexCoord(0))),
            "y" => Ok(Class::Struct(StructOp::IndexCoord(1))),
            "z" => Ok(Class::Struct(StructOp::IndexCoord(2))),
            "row_major" => Ok(Class::Struct(StructOp::RowMajor)),
            _ => Err(unsupported(op, "unsupported geometry operation")),
        };
    }

    // Scalar math / conversion / bf16 primitives (`ops/math.rs`, `ops/bf16.rs`, `ops/numeric.rs`).
    match op {
        "u32.bitcast-f32" | "stdlib.math.from_bits" => {
            let [x] = rt_idx.as_slice() else {
                return Err(unsupported(op, "expected one u32 operand"));
            };
            if ins[*x].rt() != Some(Rt::U32) || single_rt_out(op, out_tys)? != Rt::F32 {
                return Err(unsupported(op, "expected u32 -> f32"));
            }
            return Ok(Class::Retype(*x, Rt::F32));
        }
        "stdlib.math.f32_bits" => {
            let [x] = rt_idx.as_slice() else {
                return Err(unsupported(op, "expected one f32 operand"));
            };
            if ins[*x].rt() != Some(Rt::F32) || single_rt_out(op, out_tys)? != Rt::U32 {
                return Err(unsupported(op, "expected f32 -> u32"));
            }
            return Ok(Class::Retype(*x, Rt::U32));
        }
        "stdlib.math.round_to_u32" => {
            let [x] = rt_idx.as_slice() else {
                return Err(unsupported(op, "expected one f32 operand"));
            };
            if ins[*x].rt() != Some(Rt::F32) || single_rt_out(op, out_tys)? != Rt::U32 {
                return Err(unsupported(op, "expected f32 -> u32"));
            }
            return Ok(Class::Unary(Prim::F32RoundToU32, *x, Rt::U32));
        }
        "stdlib.math.shift_right" => {
            let [x, y] = rt_idx.as_slice() else {
                return Err(unsupported(op, "expected two u32 operands"));
            };
            if ins[*x].rt() != Some(Rt::U32)
                || ins[*y].rt() != Some(Rt::U32)
                || single_rt_out(op, out_tys)? != Rt::U32
            {
                return Err(unsupported(op, "expected (u32, u32) -> u32"));
            }
            return Ok(Class::Prim(Prim::U32ShiftRight, *x, *y, Rt::U32));
        }
        "bf16.to-f32" => {
            let [x] = rt_idx.as_slice() else {
                return Err(unsupported(op, "expected one bf16 operand"));
            };
            if ins[*x].rt() != Some(Rt::Bf16) || single_rt_out(op, out_tys)? != Rt::F32 {
                return Err(unsupported(op, "expected bf16 -> f32"));
            }
            return Ok(Class::Unary(Prim::Bf16ToF32, *x, Rt::F32));
        }
        "f32.to-bf16" => {
            let [x] = rt_idx.as_slice() else {
                return Err(unsupported(op, "expected one f32 operand"));
            };
            if ins[*x].rt() != Some(Rt::F32) || single_rt_out(op, out_tys)? != Rt::Bf16 {
                return Err(unsupported(op, "expected f32 -> bf16"));
            }
            return Ok(Class::Unary(Prim::F32ToBf16, *x, Rt::Bf16));
        }
        "bf16x2.pack" => {
            let [x, y] = rt_idx.as_slice() else {
                return Err(unsupported(op, "expected two bf16 operands"));
            };
            if ins[*x].rt() != Some(Rt::Bf16)
                || ins[*y].rt() != Some(Rt::Bf16)
                || single_rt_out(op, out_tys)? != Rt::Bf16x2
            {
                return Err(unsupported(op, "expected (bf16, bf16) -> bf16x2"));
            }
            return Ok(Class::Prim(Prim::Bf16x2Pack, *x, *y, Rt::Bf16x2));
        }
        "bf16x2.low" => {
            let [x] = rt_idx.as_slice() else {
                return Err(unsupported(op, "expected one bf16x2 operand"));
            };
            if ins[*x].rt() != Some(Rt::Bf16x2) || single_rt_out(op, out_tys)? != Rt::Bf16 {
                return Err(unsupported(op, "expected bf16x2 -> bf16"));
            }
            return Ok(Class::Unary(Prim::Bf16x2Low, *x, Rt::Bf16));
        }
        "bf16x2.high" => {
            let [x] = rt_idx.as_slice() else {
                return Err(unsupported(op, "expected one bf16x2 operand"));
            };
            if ins[*x].rt() != Some(Rt::Bf16x2) || single_rt_out(op, out_tys)? != Rt::Bf16 {
                return Err(unsupported(op, "expected bf16x2 -> bf16"));
            }
            return Ok(Class::Unary(Prim::Bf16x2High, *x, Rt::Bf16));
        }
        "bool.and" | "bool.or" => {
            let [x, y] = rt_idx.as_slice() else {
                return Err(unsupported(op, "expected two bool operands"));
            };
            if ins[*x].rt() != Some(Rt::Bool)
                || ins[*y].rt() != Some(Rt::Bool)
                || single_rt_out(op, out_tys)? != Rt::Bool
            {
                return Err(unsupported(op, "boolean operand or result type mismatch"));
            }
            let p = if op == "bool.and" { Prim::And } else { Prim::Or };
            return Ok(Class::Prim(p, *x, *y, Rt::Bool));
        }
        _ => {}
    }

    if let Some(name) = op.strip_prefix("stdlib.numeric.") {
        let out_rt = single_rt_out(op, out_tys)?;
        match (name, rt_idx.as_slice()) {
            ("zero", []) if out_rt.is_numeric() => return Ok(Class::Const(out_rt, 0)),
            ("numeric_size", []) if out_rt == Rt::U32 => {
                let elem_obj = in_tys
                    .iter()
                    .find_map(|t| {
                        node(t, "|-")
                            .and_then(|p| p.first())
                            .and_then(|p| node(p, "stdlib.numeric.prop.Numeric"))
                            .and_then(|p| p.first())
                    })
                    .ok_or_else(|| unsupported(op, "missing Numeric evidence"))?;
                let (sz, _) = concrete_ty(elem_obj)?
                    .elem_layout()
                    .ok_or_else(|| unsupported(op, "unsupported numeric_size type"))?;
                return Ok(Class::Const(Rt::U32, sz as u64));
            }
            ("coerce", [x]) if ins[*x].rt() == Some(Rt::U32) && out_rt == Rt::U64 => {
                return Ok(Class::Retype(*x, Rt::U64));
            }
            ("u64_to_u32", [x]) if ins[*x].rt() == Some(Rt::U64) && out_rt == Rt::U32 => {
                return Ok(Class::Unary(Prim::U64ToU32, *x, Rt::U32));
            }
            ("u32_to_f32", [x]) if ins[*x].rt() == Some(Rt::U32) && out_rt == Rt::F32 => {
                return Ok(Class::Unary(Prim::U32ToF32, *x, Rt::F32));
            }
            ("negate", [x]) if ins[*x].rt() == Some(Rt::F32) && out_rt == Rt::F32 => {
                return Ok(Class::Unary(Prim::F32Neg, *x, Rt::F32));
            }
            ("negate", [x]) if ins[*x].rt() == Some(Rt::Bf16) && out_rt == Rt::Bf16 => {
                return Ok(Class::Unary(Prim::Bf16Neg, *x, Rt::Bf16));
            }
            (bname, [x, y]) => {
                let lhs = ins[*x]
                    .rt()
                    .ok_or_else(|| unsupported(op, "expected numeric operand"))?;
                if !lhs.is_numeric() || ins[*y].rt() != Some(lhs) {
                    return Err(unsupported(op, "numeric operand type mismatch"));
                }
                if matches!(bname, "escaped.25" | "ceil_div" | "ceil_div_u32" | "ceil_div_u64")
                    && !lhs.is_integral()
                {
                    return Err(unsupported(op, "requires integral operands"));
                }
                let p = Prim::from_numeric(bname, lhs).ok_or_else(|| {
                    unsupported(op, "numeric operation outside the lowered fragment")
                })?;
                let res_rt = p.result_for(lhs);
                if out_rt != res_rt {
                    return Err(unsupported(op, "result type does not match the operation"));
                }
                return Ok(Class::Prim(p, *x, *y, res_rt));
            }
            _ => {
                return Err(unsupported(
                    op,
                    "numeric operation outside the lowered fragment",
                ));
            }
        }
    }
    Err(unsupported(op, "operation outside the lowered fragment"))
}

/// Builds one arm of a conditional or the body of a loop (see [`Backend::ctrl`]).
pub(crate) type ArmFn<'a, B, V> =
    dyn FnMut(&mut B, usize, Vec<V>) -> Result<Vec<V>, CatenaError> + 'a;

/// Structured control construct lowered by [`Backend::ctrl`].
pub(crate) enum Ctrl<V> {
    /// Two-armed conditional: `pred != 0` runs arm 0, else arm 1.
    Cond(V),
    /// Static counted loop: runs arm 0 `trip` times on carries.
    Theta(u32),
    /// Dynamic counted loop (evaluated by `EvalBackend`; refused by `RegionBackend`).
    DynamicLoop(V),
}

/// How classified operations get their meaning.
pub(crate) trait Backend: Sized {
    type V: Clone;
    fn konst(&mut self, c: u64) -> Result<Self::V, CatenaError>;
    fn prim(&mut self, p: Prim, x: Self::V, y: Self::V) -> Result<Self::V, CatenaError>;
    fn ctrl(
        &mut self,
        c: Ctrl<Self::V>,
        args: Vec<Self::V>,
        arm: &mut ArmFn<'_, Self, Self::V>,
    ) -> Result<Vec<Self::V>, CatenaError>;

    fn cond(
        &mut self,
        pred: Self::V,
        args: Vec<Self::V>,
        arm: &mut ArmFn<'_, Self, Self::V>,
    ) -> Result<Vec<Self::V>, CatenaError> {
        self.ctrl(Ctrl::Cond(pred), args, arm)
    }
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
        match p {
            Prim::Add => Ok(self.b.word(WOp::Bin(PBin::Add), x, y)),
            Prim::Sub => Ok(self.b.word(WOp::Bin(PBin::Sub), x, y)),
            Prim::Mul => Ok(self.b.word(WOp::Bin(PBin::Mul), x, y)),
            // Both operands are `0`/`1` words, where bitwise `&`/`|` are `&&`/`||`.
            Prim::And | Prim::BitAnd => Ok(self.b.word(WOp::Bin(PBin::And), x, y)),
            Prim::Or | Prim::BitOr => Ok(self.b.word(WOp::Bin(PBin::Or), x, y)),
            Prim::BitXor => Ok(self.b.word(WOp::Bin(PBin::Xor), x, y)),
            Prim::Div | Prim::U32Div => Ok(self.b.word(WOp::Div, x, y)),
            Prim::Rem | Prim::U32Rem => Ok(self.b.word(WOp::Rem, x, y)),
            Prim::Lsl(k) | Prim::Lsr(k) | Prim::Asr(k) => {
                let s = match p {
                    Prim::Lsl(_) => PShift::Lsl,
                    Prim::Lsr(_) => PShift::Lsr,
                    _ => PShift::Asr,
                };
                Ok(self.b.push1(Node::Shift(s, x, k)))
            }
            // `Lower` is unsigned `<`, `NotLower` unsigned `>=`.
            Prim::Less => Ok(self.b.word(WOp::Cmp(PCmp::Lower), x, y)),
            Prim::LessEqual => Ok(self.b.word(WOp::Cmp(PCmp::NotLower), y, x)),
            Prim::Greater => Ok(self.b.word(WOp::Cmp(PCmp::Lower), y, x)),
            Prim::GreaterEqual => Ok(self.b.word(WOp::Cmp(PCmp::NotLower), x, y)),
            Prim::Equal => Ok(self.b.word(WOp::Cmp(PCmp::Equal), x, y)),
            Prim::NotEqual => Ok(self.b.word(WOp::Cmp(PCmp::NotEqual), x, y)),
            Prim::Min => {
                let pred = self.b.word(WOp::Cmp(PCmp::Lower), x, y);
                softfloat::select(self, pred, x, y)
            }
            Prim::Max => {
                let pred = self.b.word(WOp::Cmp(PCmp::Lower), y, x);
                softfloat::select(self, pred, x, y)
            }
            Prim::Assert => {
                // `0 / x` is unsatisfiable in `Region::eval_honest` and the Weld prover iff `x == 0`.
                let z = self.b.constant(0);
                Ok(self.b.word(WOp::Div, z, x))
            }
            Prim::CeilDivU64 | Prim::U32CeilDiv => {
                let q = self.b.word(WOp::Div, x, y);
                let r = self.b.word(WOp::Rem, x, y);
                let z = self.b.constant(0);
                let nz = self.b.word(WOp::Cmp(PCmp::NotEqual), r, z);
                let sum = self.b.word(WOp::Bin(PBin::Add), q, nz);
                if p == Prim::U32CeilDiv {
                    let mask = self.b.constant(0xFFFF_FFFF);
                    Ok(self.b.word(WOp::Bin(PBin::And), sum, mask))
                } else {
                    Ok(sum)
                }
            }
            Prim::U32Add => {
                let s = self.b.word(WOp::Bin(PBin::Add), x, y);
                let m = self.b.constant(0xFFFF_FFFF);
                Ok(self.b.word(WOp::Bin(PBin::And), s, m))
            }
            Prim::U32Sub => {
                // `(x + 2^32) - y` never underflows 64-bit unsigned subtraction for 32-bit `y`.
                let bias = self.b.constant(1u64 << 32);
                let xb = self.b.word(WOp::Bin(PBin::Add), x, bias);
                let d = self.b.word(WOp::Bin(PBin::Sub), xb, y);
                let m = self.b.constant(0xFFFF_FFFF);
                Ok(self.b.word(WOp::Bin(PBin::And), d, m))
            }
            Prim::U32Mul => {
                let prod = self.b.word(WOp::Bin(PBin::Mul), x, y);
                let m = self.b.constant(0xFFFF_FFFF);
                Ok(self.b.word(WOp::Bin(PBin::And), prod, m))
            }
            Prim::U64ToU32 => {
                let m = self.b.constant(0xFFFF_FFFF);
                let ok = self.b.word(WOp::Cmp(PCmp::NotLower), m, x);
                let z = self.b.constant(0);
                let _ = self.b.word(WOp::Div, z, ok);
                Ok(self.b.word(WOp::Bin(PBin::And), x, m))
            }
            Prim::U32ShiftRight => {
                let lim = self.b.constant(32);
                let ok = self.b.word(WOp::Cmp(PCmp::Lower), y, lim);
                let z = self.b.constant(0);
                let _ = self.b.word(WOp::Div, z, ok);
                softfloat::shr32_var(self, x, y)
            }
            Prim::U32ToF32 => softfloat::u32_to_f32(self, x),
            Prim::F32RoundToU32 => softfloat::round_to_u32(self, x),
            Prim::F32Add => softfloat::f32_add(self, x, y),
            Prim::F32Sub => softfloat::f32_sub(self, x, y),
            Prim::F32Mul => softfloat::f32_mul(self, x, y),
            Prim::F32Div => softfloat::f32_div(self, x, y),
            Prim::F32Neg => softfloat::f32_neg(self, x),
            Prim::F32Less
            | Prim::F32LessEqual
            | Prim::F32Greater
            | Prim::F32GreaterEqual
            | Prim::F32Equal
            | Prim::F32NotEqual
            | Prim::F32Min
            | Prim::F32Max => softfloat::f32_cmp(self, p, x, y),
            Prim::Bf16Add | Prim::Bf16Sub | Prim::Bf16Mul | Prim::Bf16Div => {
                softfloat::bf16_bin(self, p, x, y)
            }
            Prim::Bf16Neg => softfloat::bf16_neg(self, x),
            Prim::Bf16Less
            | Prim::Bf16LessEqual
            | Prim::Bf16Greater
            | Prim::Bf16GreaterEqual
            | Prim::Bf16Equal
            | Prim::Bf16NotEqual
            | Prim::Bf16Min
            | Prim::Bf16Max => softfloat::bf16_cmp(self, p, x, y),
            Prim::Bf16ToF32 => softfloat::bf16_to_f32(self, x),
            Prim::F32ToBf16 => softfloat::f32_to_bf16(self, x),
            Prim::Bf16x2Pack => softfloat::bf16x2_pack(self, x, y),
            Prim::Bf16x2Low => softfloat::bf16x2_low(self, x),
            Prim::Bf16x2High => softfloat::bf16x2_high(self, x),
        }
    }

    fn ctrl(
        &mut self,
        c: Ctrl<Port>,
        args: Vec<Port>,
        arm: &mut ArmFn<'_, Self, Port>,
    ) -> Result<Vec<Port>, CatenaError> {
        let count = match &c {
            Ctrl::Cond(_) => 2,
            Ctrl::Theta(_) => 1,
            Ctrl::DynamicLoop(_) => {
                return Err(unsupported(
                    "core.fold",
                    "fold bound is not statically known",
                ));
            }
        };
        let mut built_regions = Vec::with_capacity(count);
        for k in 0..count {
            let outer =
                std::mem::replace(&mut self.b, RegionBuilder::new(vec![Ty::Word; args.len()]));
            let ports = self.b.inputs();
            let built = arm(self, k, ports);
            let inner = std::mem::replace(&mut self.b, outer);
            built_regions.push(inner.finish(built?));
        }
        match c {
            Ctrl::Cond(pred) => {
                let [yes, no]: [Region; 2] = built_regions.try_into().expect("two arms");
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
            Ctrl::Theta(trip) => {
                let [body]: [Region; 1] = built_regions.try_into().expect("one body");
                if body.outputs.len() != body.inputs.len() {
                    return Err(CatenaError::Graph(
                        "theta body outputs differ from carry count".into(),
                    ));
                }
                Ok(self.b.push(Node::Theta {
                    trip,
                    args,
                    body: Box::new(body),
                }))
            }
            Ctrl::DynamicLoop(_) => unreachable!(),
        }
    }
}

fn canon_f32(f: f32) -> u64 {
    if f.is_nan() {
        softfloat::F32_QNAN
    } else {
        u64::from(f.to_bits())
    }
}

fn eval_bf16_to_f32(b: u64) -> f32 {
    f32::from_bits(((b as u32) & 0xFFFF) << 16)
}

fn eval_f32_to_bf16(x: u64) -> u64 {
    let u = x as u32;
    if (u & 0x7FFF_FFFF) > 0x7F80_0000 {
        return softfloat::BF16_QNAN;
    }
    let lsb = (u >> 16) & 1;
    let rounded = u.wrapping_add(0x7FFF + lsb) >> 16;
    u64::from(rounded & 0xFFFF)
}

/// Upstream C / IEEE-754 semantics, computed directly with Rust's native integer & `f32` ops.
struct EvalBackend;

impl Backend for EvalBackend {
    type V = u64;

    fn konst(&mut self, c: u64) -> Result<u64, CatenaError> {
        Ok(c)
    }

    fn prim(&mut self, p: Prim, x: u64, y: u64) -> Result<u64, CatenaError> {
        let fx = f32::from_bits(x as u32);
        let fy = f32::from_bits(y as u32);
        let bx = eval_bf16_to_f32(x);
        let by = eval_bf16_to_f32(y);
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
            Prim::CeilDivU64 => {
                let q = x
                    .checked_div(y)
                    .ok_or_else(|| CatenaError::Trap(format!("ceil_div({x}, 0)")))?;
                let r = x % y;
                q.wrapping_add(u64::from(r != 0))
            }
            Prim::BitAnd => x & y,
            Prim::BitOr => x | y,
            Prim::BitXor => x ^ y,
            Prim::Lsl(k) => x.wrapping_shl(k),
            Prim::Lsr(k) => x.wrapping_shr(k),
            Prim::Asr(k) => ((x as i64).wrapping_shr(k)) as u64,
            Prim::Less => u64::from(x < y),
            Prim::LessEqual => u64::from(x <= y),
            Prim::Greater => u64::from(x > y),
            Prim::GreaterEqual => u64::from(x >= y),
            Prim::Equal => u64::from(x == y),
            Prim::NotEqual => u64::from(x != y),
            Prim::Min => x.min(y),
            Prim::Max => x.max(y),
            Prim::And => u64::from(x != 0 && y != 0),
            Prim::Or => u64::from(x != 0 || y != 0),
            Prim::Assert => {
                if x == 0 {
                    return Err(CatenaError::Trap("assertion failed".into()));
                }
                0
            }
            Prim::U32Add => u64::from((x as u32).wrapping_add(y as u32)),
            Prim::U32Sub => u64::from((x as u32).wrapping_sub(y as u32)),
            Prim::U32Mul => u64::from((x as u32).wrapping_mul(y as u32)),
            Prim::U32Div => u64::from(
                (x as u32)
                    .checked_div(y as u32)
                    .ok_or_else(|| CatenaError::Trap(format!("{}u32 / 0", x as u32)))?,
            ),
            Prim::U32Rem => u64::from(
                (x as u32)
                    .checked_rem(y as u32)
                    .ok_or_else(|| CatenaError::Trap(format!("{}u32 % 0", x as u32)))?,
            ),
            Prim::U32CeilDiv => {
                let (a, b) = (x as u32, y as u32);
                let q = a
                    .checked_div(b)
                    .ok_or_else(|| CatenaError::Trap(format!("ceil_div_u32({a}, 0)")))?;
                u64::from(q.wrapping_add(u32::from(a % b != 0)))
            }
            Prim::U32ShiftRight => {
                if y >= 32 {
                    return Err(CatenaError::Trap(format!("u32 shift_right by {y} >= 32")));
                }
                u64::from((x as u32) >> (y as u32))
            }
            Prim::U64ToU32 => {
                if x > u64::from(u32::MAX) {
                    return Err(CatenaError::Trap(format!("u64_to_u32 overflow: {x}")));
                }
                x
            }
            Prim::U32ToF32 => u64::from(((x as u32) as f32).to_bits()),
            Prim::F32RoundToU32 => {
                if !(fx >= 0.0 && f64::from(fx) <= f64::from(u32::MAX)) {
                    return Err(CatenaError::Trap(format!("round_to_u32 out of range: {fx}")));
                }
                let mut result = fx as u32;
                let fraction = fx - (result as f32);
                if fraction > 0.5 || (fraction == 0.5 && (result & 1) != 0) {
                    if result == u32::MAX {
                        return Err(CatenaError::Trap("round_to_u32 overflow".into()));
                    }
                    result += 1;
                }
                u64::from(result)
            }
            Prim::F32Add => canon_f32(fx + fy),
            Prim::F32Sub => canon_f32(fx - fy),
            Prim::F32Mul => canon_f32(fx * fy),
            Prim::F32Div => canon_f32(fx / fy),
            Prim::F32Neg => u64::from((x as u32) ^ 0x8000_0000),
            Prim::F32Less => u64::from(fx < fy),
            Prim::F32LessEqual => u64::from(fx <= fy),
            Prim::F32Greater => u64::from(fx > fy),
            Prim::F32GreaterEqual => u64::from(fx >= fy),
            Prim::F32Equal => u64::from(fx == fy),
            Prim::F32NotEqual => u64::from(fx != fy),
            Prim::F32Min => if fx < fy { x & 0xFFFF_FFFF } else { y & 0xFFFF_FFFF },
            Prim::F32Max => if fx > fy { x & 0xFFFF_FFFF } else { y & 0xFFFF_FFFF },
            Prim::Bf16Add => eval_f32_to_bf16(canon_f32(bx + by)),
            Prim::Bf16Sub => eval_f32_to_bf16(canon_f32(bx - by)),
            Prim::Bf16Mul => eval_f32_to_bf16(canon_f32(bx * by)),
            Prim::Bf16Div => eval_f32_to_bf16(canon_f32(bx / by)),
            Prim::Bf16Neg => (x & 0xFFFF) ^ 0x8000,
            Prim::Bf16Less => u64::from(bx < by),
            Prim::Bf16LessEqual => u64::from(bx <= by),
            Prim::Bf16Greater => u64::from(bx > by),
            Prim::Bf16GreaterEqual => u64::from(bx >= by),
            Prim::Bf16Equal => u64::from(bx == by),
            Prim::Bf16NotEqual => u64::from(bx != by),
            Prim::Bf16Min => if bx < by { x & 0xFFFF } else { y & 0xFFFF },
            Prim::Bf16Max => if bx > by { x & 0xFFFF } else { y & 0xFFFF },
            Prim::Bf16ToF32 => u64::from(((x as u32) & 0xFFFF) << 16),
            Prim::F32ToBf16 => eval_f32_to_bf16(x),
            Prim::Bf16x2Pack => (x & 0xFFFF) | ((y & 0xFFFF) << 16),
            Prim::Bf16x2Low => x & 0xFFFF,
            Prim::Bf16x2High => (x >> 16) & 0xFFFF,
        })
    }

    fn ctrl(
        &mut self,
        c: Ctrl<u64>,
        args: Vec<u64>,
        arm: &mut ArmFn<'_, Self, u64>,
    ) -> Result<Vec<u64>, CatenaError> {
        match c {
            Ctrl::Cond(pred) => arm(self, usize::from(pred == 0), args),
            Ctrl::Theta(trip) => {
                let mut state = args;
                for _ in 0..trip {
                    state = arm(self, 0, state)?;
                }
                Ok(state)
            }
            Ctrl::DynamicLoop(bound) => {
                let mut state = args;
                for _ in 0..bound {
                    state = arm(self, 0, state)?;
                }
                Ok(state)
            }
        }
    }
}

/// Pack runtime values in order into `out_tys`, filling erased outputs with `Slot::Erased`.
fn fill_results<V>(
    op: &str,
    out_tys: &[Kind],
    values: Vec<(Rt, Vec<V>, Option<u64>)>,
) -> Result<Vec<Slot<V>>, CatenaError> {
    let mut it = values.into_iter();
    let outs = out_tys
        .iter()
        .map(|k| match k {
            Kind::Rt(r) => match it.next() {
                Some((got, ws, c)) if got == *r => Ok(Slot::Val(*r, ws, c)),
                _ => Err(unsupported(op, "result type mismatch")),
            },
            Kind::Erased => Ok(Slot::Erased),
            Kind::Func => Err(unsupported(op, "function-valued operation result")),
        })
        .collect::<Result<Vec<_>, _>>()?;
    if it.next().is_some() {
        return Err(unsupported(op, "too many runtime results"));
    }
    Ok(outs)
}

/// Execute a pure memory-descriptor or GPU-geometry struct operation.
fn eval_struct_op<B: Backend>(
    op: &str,
    sop: StructOp,
    ins: &[Slot<B::V>],
    out_tys: &[Kind],
    be: &mut B,
) -> Result<Vec<Slot<B::V>>, CatenaError> {
    let rts: Vec<&Slot<B::V>> = ins.iter().filter(|s| s.rt().is_some()).collect();
    let assert_nz = |be: &mut B, cond: B::V| -> Result<(), CatenaError> {
        let z = be.konst(0)?;
        let _ = be.prim(Prim::Assert, cond, z)?;
        Ok(())
    };
    let check_global =
        |be: &mut B, data: B::V, len: B::V, count: B::V, size: usize, align: usize| -> Result<(), CatenaError> {
            let sz = be.konst(size as u64)?;
            let cap = be.prim(Prim::Div, len, sz)?;
            let c_ok = be.prim(Prim::LessEqual, count.clone(), cap)?;
            assert_nz(be, c_ok)?;
            let z = be.konst(0)?;
            let count_zero = be.prim(Prim::Equal, count, z.clone())?;
            let data_nz = be.prim(Prim::NotEqual, data.clone(), z.clone())?;
            let ptr_ok = be.prim(Prim::Or, count_zero, data_nz)?;
            assert_nz(be, ptr_ok)?;
            let al = be.konst(align as u64)?;
            let rem = be.prim(Prim::Rem, data, al)?;
            let al_ok = be.prim(Prim::Equal, rem, z)?;
            assert_nz(be, al_ok)?;
            Ok(())
        };
    let produced: Vec<(Rt, Vec<B::V>, Option<u64>)> = match sop {
        StructOp::MemCast { size, align } => {
            let [Slot::Val(Rt::MemOwn | Rt::MemRef, mw, _)] = rts.as_slice() else {
                return Err(unsupported(op, "mem_cast requires one memory handle"));
            };
            let (data, len) = (mw[0].clone(), mw[1].clone());
            let sz = be.konst(size as u64)?;
            let rem = be.prim(Prim::Rem, len.clone(), sz.clone())?;
            let z = be.konst(0)?;
            let aligned_len = be.prim(Prim::Equal, rem, z)?;
            assert_nz(be, aligned_len)?;
            let count = be.prim(Prim::Div, len.clone(), sz)?;
            check_global(be, data.clone(), len.clone(), count.clone(), size, align)?;
            vec![
                (Rt::U64, vec![count.clone()], None),
                (Rt::Global(size, align), vec![data, count, len], None),
            ]
        }
        StructOp::GlobalFromMem { size, align } => {
            let [
                Slot::Val(Rt::MemOwn | Rt::MemRef, mw, _),
                Slot::Val(Rt::U64, cw, _),
            ] = rts.as_slice()
            else {
                return Err(unsupported(op, "global_from_mem requires (mem, u64)"));
            };
            let (data, len, count) = (mw[0].clone(), mw[1].clone(), cw[0].clone());
            check_global(be, data.clone(), len.clone(), count.clone(), size, align)?;
            vec![(Rt::Global(size, align), vec![data, count, len], None)]
        }
        StructOp::GlobalToMem => {
            let [Slot::Val(Rt::Global(..), gw, _)] = rts.as_slice() else {
                return Err(unsupported(op, "global_to_mem requires one Global"));
            };
            vec![(Rt::MemOwn, vec![gw[0].clone(), gw[2].clone()], None)]
        }
        StructOp::GlobalCastEqual => {
            let [
                Slot::Val(Rt::Global(sz, al), gw, _),
                Slot::Val(Rt::U64, cw, _),
            ] = rts.as_slice()
            else {
                return Err(unsupported(op, "global_cast_equal requires (Global, u64)"));
            };
            let eq = be.prim(Prim::Equal, gw[1].clone(), cw[0].clone())?;
            assert_nz(be, eq)?;
            vec![(Rt::Global(*sz, *al), gw.clone(), None)]
        }
        StructOp::GlobalSize => {
            let [Slot::Val(Rt::Global(..), gw, _)] = rts.as_slice() else {
                return Err(unsupported(op, "size requires one Global"));
            };
            vec![(Rt::U64, vec![gw[1].clone()], None)]
        }
        StructOp::MakeGrid => {
            let [
                Slot::Val(Rt::U64, bx, _),
                Slot::Val(Rt::U64, by, _),
                Slot::Val(Rt::U64, tx, _),
                Slot::Val(Rt::U64, ty, _),
            ] = rts.as_slice()
            else {
                return Err(unsupported(op, "make_grid requires four u64s"));
            };
            let z = be.konst(0)?;
            let max32 = be.konst(u64::from(u32::MAX))?;
            for d in [&bx[0], &by[0], &tx[0], &ty[0]] {
                let nz = be.prim(Prim::NotEqual, d.clone(), z.clone())?;
                assert_nz(be, nz)?;
                let le = be.prim(Prim::LessEqual, d.clone(), max32.clone())?;
                assert_nz(be, le)?;
            }
            vec![(
                Rt::Grid,
                vec![bx[0].clone(), by[0].clone(), tx[0].clone(), ty[0].clone()],
                None,
            )]
        }
        StructOp::BlockIndex => {
            let [Slot::Val(Rt::Block, bw, _)] = rts.as_slice() else {
                return Err(unsupported(op, "block_index requires one Block"));
            };
            vec![(Rt::Index, bw[4..7].to_vec(), None)]
        }
        StructOp::InBlockIndex => {
            let [Slot::Val(Rt::Thread, tw, _)] = rts.as_slice() else {
                return Err(unsupported(op, "in_block_index requires one Thread"));
            };
            vec![(Rt::Index, tw[7..10].to_vec(), None)]
        }
        StructOp::InGridIndex => {
            let [Slot::Val(Rt::Thread, tw, _)] = rts.as_slice() else {
                return Err(unsupported(op, "in_grid_index requires one Thread"));
            };
            // `tw = [bx, by, tx, ty, bix, biy, biz, tix, tiy, tiz]`, `grid.threads.z = 1`.
            let gx_mul = be.prim(Prim::Mul, tw[4].clone(), tw[2].clone())?;
            let gx = be.prim(Prim::Add, gx_mul, tw[7].clone())?;
            let gy_mul = be.prim(Prim::Mul, tw[5].clone(), tw[3].clone())?;
            let gy = be.prim(Prim::Add, gy_mul, tw[8].clone())?;
            let gz = be.prim(Prim::Add, tw[6].clone(), tw[9].clone())?;
            vec![(Rt::Index, vec![gx, gy, gz], None)]
        }
        StructOp::IndexCoord(k) => {
            let [Slot::Val(Rt::Index, iw, _)] = rts.as_slice() else {
                return Err(unsupported(op, "index coordinate requires one Index"));
            };
            vec![(Rt::U64, vec![iw[k].clone()], None)]
        }
        StructOp::RowMajor => {
            let [
                Slot::Val(Rt::U64, r, _),
                Slot::Val(Rt::U64, c, _),
                Slot::Val(Rt::U64, rows, _),
                Slot::Val(Rt::U64, cols, _),
            ] = rts.as_slice()
            else {
                return Err(unsupported(op, "row_major requires four u64s"));
            };
            let ok_r = be.prim(Prim::Less, r[0].clone(), rows[0].clone())?;
            let ok_c = be.prim(Prim::Less, c[0].clone(), cols[0].clone())?;
            assert_nz(be, ok_r)?;
            assert_nz(be, ok_c)?;
            // Since `r < rows`, `rows >= 1`, so `UINT64_MAX / rows` is safe.
            let max64 = be.konst(u64::MAX)?;
            let lim = be.prim(Prim::Div, max64, rows[0].clone())?;
            let ok_mul = be.prim(Prim::LessEqual, cols[0].clone(), lim)?;
            assert_nz(be, ok_mul)?;
            let prod = be.prim(Prim::Mul, r[0].clone(), cols[0].clone())?;
            let res = be.prim(Prim::Add, prod, c[0].clone())?;
            vec![(Rt::U64, vec![res], None)]
        }
    };
    fill_results(op, out_tys, produced)
}

/// One callback target: the callee and its operand slots. Runtime operand values are placeholders
/// renumbered inside each `Gamma` arm or `Theta` body.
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
    data: &[(Rt, Vec<V>, Option<u64>)],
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
                let (got, ws, c) = data
                    .next()
                    .ok_or_else(|| unsupported(op, "not enough callback arguments"))?;
                if *got != r {
                    return Err(unsupported(op, "callback runtime argument type mismatch"));
                }
                args.push(Slot::Val(r, ws.clone(), *c));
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

/// Flatten all runtime words across `slots`.
fn flatten_words<V: Clone>(slots: &[Slot<V>]) -> Vec<V> {
    let mut out = Vec::new();
    for s in slots {
        if let Slot::Val(_, ws, _) = s {
            out.extend(ws.iter().cloned());
        }
    }
    out
}

/// Rebind all `Slot::Val` entries in `template` using words taken from `words`.
fn rebind_slots<V: Clone>(
    template: &[Slot<V>],
    words: &mut impl Iterator<Item = V>,
) -> Vec<Slot<V>> {
    template
        .iter()
        .map(|s| match s {
            Slot::Val(r, ws, _) => {
                let bound: Vec<V> = words.take(ws.len()).collect();
                debug_assert_eq!(bound.len(), ws.len());
                Slot::Val(*r, bound, None)
            }
            other => other.clone(),
        })
        .collect()
}

/// Reconstruct typed runtime results from flat `words` according to `rts`.
fn unflatten_results<V>(rts: &[Rt], words: Vec<V>) -> Vec<(Rt, Vec<V>, Option<u64>)> {
    let mut it = words.into_iter();
    rts.iter()
        .map(|&r| {
            let ws: Vec<V> = it.by_ref().take(r.word_count()).collect();
            (r, ws, None)
        })
        .collect()
}

/// Lower a converted `core.if` or `core.if_guarded` (`ops/control.rs::conditional`).
#[allow(clippy::too_many_arguments)]
fn conditional<B: Backend>(
    prog: &CatenaProgram,
    op: &str,
    edge: &Edge,
    guarded: bool,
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
    let want = if guarded { 8 } else { 7 };
    if g.len() != want {
        return Err(unsupported(op, "invalid conditional operands"));
    }
    if guarded && g[7].iter().any(|s| s.kind() != Kind::Erased) {
        return Err(unsupported(op, "guarded conditional permission must be erased"));
    }
    let [Slot::Val(Rt::Bool, pred_ws, _)] = g[0] else {
        return Err(unsupported(op, "the condition must be one bool"));
    };
    let pred = pred_ws[0].clone();
    let data: Vec<(Rt, Vec<B::V>, Option<u64>)> = g[1]
        .iter()
        .chain(g[6])
        .filter_map(|s| match s {
            Slot::Val(r, ws, c) => Some((*r, ws.clone(), *c)),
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
    let w0 = flatten_words(&plans[0].args);
    let w1 = flatten_words(&plans[1].args);
    let offsets = [0, w0.len()];
    let mut all = w0;
    all.extend(w1);
    let mut arm = |be: &mut B, k: usize, given: Vec<B::V>| -> Result<Vec<B::V>, CatenaError> {
        let plan = &plans[k];
        let mut given = given.into_iter().skip(offsets[k]);
        let args = rebind_slots(&plan.args, &mut given);
        let outs = walk(prog, &plan.name, plan.callee, args, be, depth + 1)?;
        Ok(flatten_words(&outs))
    };
    let merged = be.cond(pred, all, &mut arm)?;
    let packed = unflatten_results(&plans[0].results, merged);
    fill_results(op, out_tys, packed)
}

/// Lower a converted `core.fold.{bounded,trace}[_u64]` (`ops/control.rs::fold`).
/// Static constant bounds lower to `Node::Theta`; dynamic bounds evaluate in `EvalBackend` and
/// are refused by `RegionBackend`.
#[allow(clippy::too_many_arguments)]
fn fold_loop<B: Backend>(
    prog: &CatenaProgram,
    op: &str,
    edge: &Edge,
    is_u64: bool,
    has_trace: bool,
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
    let want = if has_trace { 6 } else { 5 };
    if g.len() != want {
        return Err(unsupported(op, "invalid fold operands"));
    }
    if has_trace && g[5].iter().any(|s| s.kind() != Kind::Erased) {
        return Err(unsupported(op, "fold trace must be erased"));
    }
    let idx_rt = if is_u64 { Rt::U64 } else { Rt::U32 };
    let [Slot::Val(b_rt, b_ws, b_const)] = g[0] else {
        return Err(unsupported(op, "fold bound must be one scalar"));
    };
    if *b_rt != idx_rt {
        return Err(unsupported(op, "fold bound type mismatch"));
    }
    let initial: Vec<(Rt, Vec<B::V>, Option<u64>)> = g[1]
        .iter()
        .chain(g[4])
        .filter_map(|s| match s {
            Slot::Val(r, ws, c) => Some((*r, ws.clone(), *c)),
            _ => None,
        })
        .collect();
    let state_rts: Vec<Rt> = initial.iter().map(|(r, _, _)| *r).collect();
    let state_words: Vec<B::V> = initial.iter().flat_map(|(_, ws, _)| ws.iter().cloned()).collect();

    // Plan the callback with `[index(idx_rt), initial...]`.
    let zero_idx = be.konst(0)?;
    let mut cb_data = Vec::with_capacity(1 + initial.len());
    cb_data.push((idx_rt, vec![zero_idx.clone()], None));
    cb_data.extend(initial.iter().cloned());
    let plan = plan_arm(prog, op, g[2], go[2], g[3], go[3], &cb_data)?;
    if plan.results != state_rts {
        return Err(unsupported(op, "fold state types changed"));
    }

    // Zero-trip static fold: return initial state directly without emitting a Theta.
    if *b_const == Some(0) {
        return fill_results(op, out_tys, initial);
    }

    // Carries = `[cap_words..., index_word, state_words...]`, matching `plan.args` runtime order!
    let cap_count: usize = g[2]
        .iter()
        .zip(go[2])
        .filter(|(_, t)| !is_unit(t))
        .filter_map(|(s, _)| match s {
            Slot::Val(_, ws, _) => Some(ws.len()),
            _ => None,
        })
        .sum();
    let carries = flatten_words(&plan.args);
    debug_assert_eq!(carries.len(), cap_count + 1 + state_words.len());

    let ctrl = match *b_const {
        Some(trip) if trip <= MAX_THETA_TRIP => Ctrl::Theta(trip as u32),
        Some(_) => {
            return Err(unsupported(
                op,
                "static fold trip count exceeds Theta unroll limit",
            ));
        }
        None => Ctrl::DynamicLoop(b_ws[0].clone()),
    };

    let mut body = |be: &mut B, _k: usize, given: Vec<B::V>| -> Result<Vec<B::V>, CatenaError> {
        let caps = given[..cap_count].to_vec();
        let idx_v = given[cap_count].clone();
        let mut iter_words = given.into_iter();
        let args = rebind_slots(&plan.args, &mut iter_words);
        let outs = walk(prog, &plan.name, plan.callee, args, be, depth + 1)?;
        let next_state = flatten_words(&outs);
        let one = be.konst(1)?;
        let inc_prim = if is_u64 { Prim::Add } else { Prim::U32Add };
        let next_idx = be.prim(inc_prim, idx_v, one)?;
        let mut next_carries = Vec::with_capacity(caps.len() + 1 + next_state.len());
        next_carries.extend(caps);
        next_carries.push(next_idx);
        next_carries.extend(next_state);
        Ok(next_carries)
    };

    let final_carries = be.ctrl(ctrl, carries, &mut body)?;
    let final_state_words = final_carries[cap_count + 1..].to_vec();
    let packed = unflatten_results(&state_rts, final_state_words);
    fill_results(op, out_tys, packed)
}

type Edge = OperationWithBoundarySizes<Operation>;

/// Execute one operation (either a direct graph edge or a target called through `eval`).
#[allow(clippy::too_many_arguments)]
fn eval_op<B: Backend>(
    prog: &CatenaProgram,
    op: &str,
    edge: &Edge,
    ins: &[Slot<B::V>],
    in_objs: &[&Obj],
    out_tys: &[Kind],
    out_objs: &[&Obj],
    be: &mut B,
    depth: usize,
) -> Result<Vec<Slot<B::V>>, CatenaError> {
    match classify(prog, op, ins, in_objs, out_tys, out_objs)? {
        Class::Call => {
            if depth >= MAX_INLINE_DEPTH {
                return Err(unsupported(op, "inline depth exceeded"));
            }
            let callee = prog.runtime_term(op)?.expect("classified as a call");
            walk(prog, op, callee, ins.to_vec(), be, depth + 1)
        }
        Class::Eval => {
            if depth >= MAX_INLINE_DEPTH {
                return Err(unsupported(op, "inline depth exceeded"));
            }
            let Some((Slot::Func(target), rest_ins)) = ins.split_last() else {
                return Err(unsupported(
                    op,
                    "eval requires a statically known function reference",
                ));
            };
            let rest_objs = &in_objs[..in_objs.len() - 1];
            let mut flat_ins = Vec::new();
            let mut flat_objs = Vec::new();
            for (s, &o) in rest_ins.iter().zip(rest_objs) {
                if !is_unit(o) {
                    flat_ins.push(s.clone());
                    flat_objs.push(o);
                }
            }
            let fake_edge = OperationWithBoundarySizes {
                operation: target
                    .parse()
                    .map_err(|_| unsupported(op, "invalid eval target name"))?,
                source_sizes: vec![1; flat_ins.len()],
                target_sizes: vec![1; out_tys.len()],
            };
            eval_op(
                prog,
                target,
                &fake_edge,
                &flat_ins,
                &flat_objs,
                out_tys,
                out_objs,
                be,
                depth + 1,
            )
        }
        Class::FnRef(def) => Ok(vec![Slot::Func(def)]),
        Class::If { guarded } => {
            conditional(prog, op, edge, guarded, ins, in_objs, out_tys, be, depth)
        }
        Class::Fold { is_u64, has_trace } => {
            fold_loop(prog, op, edge, is_u64, has_trace, ins, in_objs, out_tys, be, depth)
        }
        Class::Const(rt, c) => fill_results(op, out_tys, vec![(rt, vec![be.konst(c)?], Some(c))]),
        Class::Erased => Ok(vec![Slot::Erased; out_tys.len()]),
        Class::Assert(cond_idx) => {
            let Some((_, cv, _)) = ins[cond_idx].single() else {
                unreachable!("classify checked bool operand");
            };
            let z = be.konst(0)?;
            let _ = be.prim(Prim::Assert, cv.clone(), z)?;
            Ok(vec![Slot::Erased; out_tys.len()])
        }
        Class::Forward(k) => {
            let mut o = vec![Slot::Erased; out_tys.len()];
            if let Some(k) = k {
                o[0] = ins[k].clone();
            }
            Ok(o)
        }
        Class::Retype(k, new_rt) => {
            let Some((_, v, c)) = ins[k].single() else {
                unreachable!("classify checked scalar operand");
            };
            fill_results(op, out_tys, vec![(new_rt, vec![v.clone()], c)])
        }
        Class::Prefix(k) => {
            let mut o: Vec<Slot<B::V>> = k.iter().map(|&i| ins[i].clone()).collect();
            o.resize(out_tys.len(), Slot::Erased);
            Ok(o)
        }
        Class::Unary(p, x, res_rt) => {
            let Some((_, xv, xc)) = ins[x].single() else {
                unreachable!("classify checked scalar operand");
            };
            let z = be.konst(0)?;
            let val = be.prim(p, xv.clone(), z)?;
            let c = xc.and_then(|cx| fold_const(p, cx, 0));
            fill_results(op, out_tys, vec![(res_rt, vec![val], c)])
        }
        Class::Prim(p, x, y, res_rt) => {
            let (Some((_, xv, xc)), Some((_, yv, yc))) = (ins[x].single(), ins[y].single()) else {
                unreachable!("classify checked both operands are scalar values");
            };
            // Constant-shift specialization: `u32 >> k` with known `k < 32` emits one `Node::Shift`.
            let (val, c) = if p == Prim::U32ShiftRight
                && let Some(k) = yc
                && k < 32
            {
                let z = be.konst(0)?;
                let v = be.prim(Prim::Lsr(k as u32), xv.clone(), z)?;
                let c = xc.and_then(|cx| fold_const(p, cx, k));
                (v, c)
            } else {
                let v = be.prim(p, xv.clone(), yv.clone())?;
                let c = xc.zip(yc).and_then(|(cx, cy)| fold_const(p, cx, cy));
                (v, c)
            };
            fill_results(op, out_tys, vec![(res_rt, vec![val], c)])
        }
        Class::Struct(sop) => eval_struct_op(op, sop, ins, out_tys, be),
    }
}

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
    // Context erasure in upstream passes can leave producer-free erased type witnesses
    // (`codegen/default/lower.rs:226, 269`).
    for n in 0..g.nodes.len() {
        if !driven[n] && tys[n] == Kind::Erased {
            val[n] = Some(Slot::Erased);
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
        let outs = eval_op(prog, op, edge, &ins, &in_objs, &out_tys, &out_objs, be, depth)?;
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

/// Runtime boundary of a kernel: `Some(rt)` per runtime source, in order.
fn kernel_inputs(def: &str, term: &RuntimeTerm) -> Result<Vec<Option<Rt>>, CatenaError> {
    term.sources
        .iter()
        .map(|s| match node_kind(&term.hypergraph.nodes[s.0])? {
            Kind::Rt(r) => Ok(Some(r)),
            Kind::Erased => Ok(None),
            Kind::Func => Err(unsupported(def, "function-valued kernel input")),
        })
        .collect()
}

/// Normalize a kernel input word to the canonical domain of `rt` (`bool` -> `0`/`1`, sub-64-bit
/// scalars masked to their exact bit width; `u64` and struct words pass through unchanged so
/// existing `u64` regions emit zero extra nodes).
fn normalize_input<B: Backend>(be: &mut B, rt: Rt, w: B::V) -> Result<B::V, CatenaError> {
    match rt {
        Rt::Bool => {
            let z = be.konst(0)?;
            be.prim(Prim::NotEqual, w, z)
        }
        Rt::U32 | Rt::F32 | Rt::Bf16x2 => {
            let m = be.konst(0xFFFF_FFFF)?;
            be.prim(Prim::BitAnd, w, m)
        }
        Rt::Bf16 => {
            let m = be.konst(0xFFFF)?;
            be.prim(Prim::BitAnd, w, m)
        }
        _ => Ok(w),
    }
}

fn bind_kernel_inputs<B: Backend>(
    tys: &[Option<Rt>],
    raw_words: Vec<B::V>,
    be: &mut B,
) -> Result<Vec<Slot<B::V>>, CatenaError> {
    let mut next = raw_words.into_iter();
    tys.iter()
        .map(|t| match t {
            Some(rt) => {
                let k = rt.word_count();
                let mut ws = Vec::with_capacity(k);
                for _ in 0..k {
                    let w = next.next().expect("counted word per runtime input");
                    ws.push(if k == 1 {
                        normalize_input(be, *rt, w)?
                    } else {
                        w
                    });
                }
                Ok(Slot::Val(*rt, ws, None))
            }
            None => Ok(Slot::Erased),
        })
        .collect()
}

/// Lower the compiled definition `def` to a region: `rt.word_count()` `Word` inputs per runtime
/// source (`bool` inputs normalized to `0`/`1`, `u32`/`f32`/`bf16x2` masked to 32 bits, `bf16` to
/// 16 bits, `u64` untouched), flattened `Word` outputs per runtime target; erased boundary nodes
/// are dropped. Calls are inlined.
pub fn catena_to_region(prog: &CatenaProgram, def: &str) -> Result<Region, CatenaError> {
    let term = kernel(prog, def)?;
    let tys = kernel_inputs(def, term)?;
    let n: usize = tys.iter().flatten().map(|r| r.word_count()).sum();
    let mut be = RegionBackend {
        b: RegionBuilder::new(vec![Ty::Word; n]),
    };
    let ports = be.b.inputs();
    let args = bind_kernel_inputs(&tys, ports, &mut be)?;
    let outs = walk(prog, def, term, args, &mut be, 0)?;
    let outs: Vec<Port> = runtime_outputs(def, outs)?;
    let region = be.b.finish(outs);
    region.check()?;
    Ok(region)
}

/// Evaluate the compiled definition `def` on its flattened runtime input words (`u64`, `bool` as
/// `0`/`1`, `u32`/`f32`/`bf16x2` as low 32 bits, `bf16` as low 16 bits, `MemOwn`/`MemRef` as
/// `[data, len]`) with upstream C/IEEE-754 semantics, directly over the upstream graph.
pub fn eval_words(prog: &CatenaProgram, def: &str, inputs: &[u64]) -> Result<Vec<u64>, CatenaError> {
    let term = kernel(prog, def)?;
    let tys = kernel_inputs(def, term)?;
    let n: usize = tys.iter().flatten().map(|r| r.word_count()).sum();
    if inputs.len() != n {
        return Err(CatenaError::Graph(format!(
            "`{def}` takes {n} runtime input words, given {}",
            inputs.len()
        )));
    }
    let mut be = EvalBackend;
    let args = bind_kernel_inputs(&tys, inputs.to_vec(), &mut be)?;
    let outs = walk(prog, def, term, args, &mut be, 0)?;
    runtime_outputs(def, outs)
}

/// Evaluate the compiled definition `def` on its runtime input words with upstream semantics
/// (alias of [`eval_words`]).
pub fn eval_u64(prog: &CatenaProgram, def: &str, inputs: &[u64]) -> Result<Vec<u64>, CatenaError> {
    eval_words(prog, def, inputs)
}

/// The runtime words among a kernel's results; a function-valued kernel result is refused.
fn runtime_outputs<V>(def: &str, outs: Vec<Slot<V>>) -> Result<Vec<V>, CatenaError> {
    let mut flat = Vec::new();
    for s in outs {
        match s {
            Slot::Val(_, ws, _) => flat.extend(ws),
            Slot::Erased => {}
            Slot::Func(_) => return Err(unsupported(def, "function-valued kernel result")),
        }
    }
    Ok(flat)
}
