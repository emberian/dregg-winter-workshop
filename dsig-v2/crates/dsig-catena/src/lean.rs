//! Word regions as terms of the Lean region model (`Dsig.Compiler.PanCatenaWeld.URegion`).
//!
//! [`region_to_uregion`] translates a region of word nodes into a `URegion` whose `URegion.run`
//! on the region's inputs is meant to give [`Region::eval`]'s outputs. The translation carries
//! the vector of every value computed so far: a node appends its results with
//! `seq (wire k (0..k ++ operands)) (par (wire k (0..k)) op)`, a `Gamma` becomes `URegion.gamma`
//! of its translated arms over `args ++ [pred]` (the Lean predicate is the last port), and the
//! outputs are a final `wire`.
//!
//! The Lean model's operations are `BOp` (`add sub mul div rem and or xor shl lsr asr ltu
//! notLower eq ne`, wrapping 64-bit), plus `Gamma` and `Theta`. Nodes it has no operation for are
//! refused with [`LeanError`]: signed comparisons (`PCmp::Less`, `PCmp::NotLess`) and `F_p` nodes
//! (`Embed`, `Narrow`, `Box`).

use std::fmt::{self, Write as _};

use dsig_hypergraph::pancake_catena_weld::{Node, PBin, PCmp, PShift, Port, Region, Ty, WOp};

/// A node or port the Lean region model does not express.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeanError(pub String);

impl fmt::Display for LeanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "outside the Lean region model: {}", self.0)
    }
}

impl std::error::Error for LeanError {}

fn bop(op: WOp) -> Result<&'static str, LeanError> {
    Ok(match op {
        WOp::Bin(PBin::Add) => "add",
        WOp::Bin(PBin::Sub) => "sub",
        WOp::Bin(PBin::Mul) => "mul",
        WOp::Div => "div",
        WOp::Rem => "rem",
        WOp::Bin(PBin::And) => "and",
        WOp::Bin(PBin::Or) => "or",
        WOp::Bin(PBin::Xor) => "xor",
        WOp::Cmp(PCmp::Lower) => "ltu",
        WOp::Cmp(PCmp::NotLower) => "notLower",
        WOp::Cmp(PCmp::Equal) => "eq",
        WOp::Cmp(PCmp::NotEqual) => "ne",
        other => return Err(LeanError(format!("{other:?}"))),
    })
}

fn shift_bop(op: PShift) -> &'static str {
    match op {
        PShift::Lsl => "shl",
        PShift::Lsr => "lsr",
        PShift::Asr => "asr",
    }
}

fn list(xs: impl IntoIterator<Item = usize>) -> String {
    let v: Vec<String> = xs.into_iter().map(|x| x.to_string()).collect();
    format!("[{}]", v.join(", "))
}

/// `wire k [0, .., k - 1]`.
fn id(k: usize) -> String {
    format!(".wire {k} {}", list(0..k))
}

/// The Lean term (a `URegion`) of `r`. Every input and every node output must be a word.
pub fn region_to_uregion(r: &Region) -> Result<String, LeanError> {
    if r.inputs.iter().any(|t| *t != Ty::Word) {
        return Err(LeanError("a non-word region input".into()));
    }
    // `first[n]`: index in the value vector of node `n`'s output 0.
    let mut first: Vec<usize> = Vec::with_capacity(r.nodes.len());
    let mut k = r.inputs.len();
    let idx = |p: Port, first: &[usize]| -> Result<usize, LeanError> {
        match p {
            Port::In(i) => Ok(i as usize),
            Port::Out(n, j) => first
                .get(n as usize)
                .map(|f| f + j as usize)
                .ok_or_else(|| LeanError(format!("port {p:?} before its node"))),
        }
    };
    let mut term = id(k);
    for (n, node) in r.nodes.iter().enumerate() {
        let (operands, op, outs) = match node {
            Node::Const(c) => (vec![], format!("(.const {c})"), 1),
            Node::Word(op, x, y) => (
                vec![idx(*x, &first)?, idx(*y, &first)?],
                format!("(.prim .{})", bop(*op)?),
                1,
            ),
            Node::Shift(op, x, shift) => {
                let xi = idx(*x, &first)?;
                (
                    vec![xi, xi],
                    format!("(.prim (.{} {shift}))", shift_bop(*op)),
                    1,
                )
            }
            Node::Gamma { pred, args, arms } => {
                let mut ops = args
                    .iter()
                    .map(|p| idx(*p, &first))
                    .collect::<Result<Vec<_>, _>>()?;
                ops.push(idx(*pred, &first)?);
                let outs = arms[0].outputs.len();
                if r.node_out_tys(n).iter().any(|t| *t != Ty::Word) {
                    return Err(LeanError("a non-word Gamma result".into()));
                }
                let t = region_to_uregion(&arms[0])?;
                let e = region_to_uregion(&arms[1])?;
                (ops, format!("(.gamma ({t}) ({e}))"), outs)
            }
            Node::Theta { trip, args, body } => {
                let ops = args
                    .iter()
                    .map(|p| idx(*p, &first))
                    .collect::<Result<Vec<_>, _>>()?;
                let outs = body.inputs.len();
                if r.node_out_tys(n).iter().any(|t| *t != Ty::Word) {
                    return Err(LeanError("a non-word Theta result".into()));
                }
                let b = region_to_uregion(body)?;
                (ops, format!("(.theta {trip} ({b}))"), outs)
            }
            other => {
                let name = format!("{other:?}");
                return Err(LeanError(
                    name.split([' ', '(', '{']).next().unwrap_or("?").to_owned(),
                ));
            }
        };
        let gather = list((0..k).chain(operands));
        let mut step = String::new();
        write!(step, ".seq (.wire {k} {gather}) (.par ({}) {op})", id(k)).expect("string");
        term = format!(".seq ({term}) ({step})");
        first.push(k);
        k += outs;
    }
    let outs = r
        .outputs
        .iter()
        .map(|p| idx(*p, &first))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(format!(".seq ({term}) (.wire {k} {})", list(outs)))
}
