//! Semiring-graded coeffects for open hypergraphs and structured RVSDG regions.
//!
//! Mirrors `lean/Dsig/Compiler/Coeffects.lean`:
//! * **Affine usage semiring** [`Usage`] (`Zero`, `One`, `Many` = `{0, 1, ω}`): marks mask,
//!   correlation, and salt wires as affine (`≤ One`) so reusing them (`1 + 1 = ω > 1`) is a
//!   static error ([`CoeffectError::AffineReuse`]).
//! * **Tropical noise/width semiring** [`WidthGrade`] (`Finite(u32)` | `Inf`, `max` join, `+`
//!   sequence/product budget, `0` unit): tracks static bit-width / noise growth along wires and
//!   rejects budget overflows ([`CoeffectError::BudgetExceeded`]).
//! * **Product coeffect algebra** [`Coeffect`] = `Usage × WidthGrade` checked by
//!   [`check_hg_coeffects`] and [`check_region_coeffects`].

use dsig_field::Fp;

use crate::open_hypergraph::{Op, OpenHypergraph};
use crate::pancake_catena_weld::{MAX_PROOF_BITS, Node, PBin, PShift, Port, Region, WOp};

/// Affine usage semiring `{0, 1, ω}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Usage {
    Zero,
    One,
    Many,
}

impl Usage {
    /// Parallel contraction / fanout addition (`1 + 1 = ω`).
    pub const fn add(self, other: Self) -> Self {
        match (self, other) {
            (Usage::Zero, u) | (u, Usage::Zero) => u,
            (Usage::One, Usage::One) | (Usage::Many, _) | (_, Usage::Many) => Usage::Many,
        }
    }

    /// Sequential composition / loop scaling multiplication.
    pub const fn mul(self, other: Self) -> Self {
        match (self, other) {
            (Usage::Zero, _) | (_, Usage::Zero) => Usage::Zero,
            (Usage::One, u) | (u, Usage::One) => u,
            (Usage::Many, Usage::Many) => Usage::Many,
        }
    }

    /// Least upper bound across mutually exclusive `Gamma` branches (`max(1, 1) = 1`).
    pub const fn join_branch(self, other: Self) -> Self {
        match (self, other) {
            (Usage::Zero, u) | (u, Usage::Zero) => u,
            (Usage::One, Usage::One) => Usage::One,
            (Usage::Many, _) | (_, Usage::Many) => Usage::Many,
        }
    }

    /// Partial order `Zero ≤ One ≤ Many`.
    pub const fn le(self, other: Self) -> bool {
        match (self, other) {
            (Usage::Zero, _) => true,
            (Usage::One, Usage::One) | (Usage::One, Usage::Many) => true,
            (Usage::Many, Usage::Many) => true,
            _ => false,
        }
    }

    pub const fn is_affine(self) -> bool {
        self.le(Usage::One)
    }

    pub const fn from_count(n: usize) -> Self {
        match n {
            0 => Usage::Zero,
            1 => Usage::One,
            _ => Usage::Many,
        }
    }
}

/// Tropical noise / bit-width semiring (`max` join, `+` sequence, `Finite(0)` unit, `Inf` top).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WidthGrade {
    Finite(u32),
    Inf,
}

impl WidthGrade {
    pub const ZERO: Self = WidthGrade::Finite(0);

    /// Parallel / branch join (`max`).
    pub const fn join(self, other: Self) -> Self {
        match (self, other) {
            (WidthGrade::Finite(a), WidthGrade::Finite(b)) => {
                WidthGrade::Finite(if a >= b { a } else { b })
            }
            _ => WidthGrade::Inf,
        }
    }

    /// Sequential / product width accumulation (`+`).
    pub const fn seq(self, other: Self) -> Self {
        match (self, other) {
            (WidthGrade::Finite(a), WidthGrade::Finite(b)) => match a.checked_add(b) {
                Some(sum) => WidthGrade::Finite(sum),
                None => WidthGrade::Inf,
            },
            _ => WidthGrade::Inf,
        }
    }

    pub const fn le(self, other: Self) -> bool {
        match (self, other) {
            (WidthGrade::Finite(a), WidthGrade::Finite(b)) => a <= b,
            (_, WidthGrade::Inf) => true,
            (WidthGrade::Inf, WidthGrade::Finite(_)) => false,
        }
    }

    pub const fn within(self, budget: u32) -> bool {
        self.le(WidthGrade::Finite(budget))
    }
}

/// Product coeffect `Usage × WidthGrade` attached to wire declarations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Coeffect {
    pub usage: Usage,
    pub width: WidthGrade,
}

impl Coeffect {
    pub const fn new(usage: Usage, width: WidthGrade) -> Self {
        Self { usage, width }
    }

    /// Affine wire (mask / salt / correlation) with finite bit-width bound.
    pub const fn affine(bits: u32) -> Self {
        Self { usage: Usage::One, width: WidthGrade::Finite(bits) }
    }

    /// Unrestricted wire with finite bit-width bound.
    pub const fn unrestricted(bits: u32) -> Self {
        Self { usage: Usage::Many, width: WidthGrade::Finite(bits) }
    }

    /// Affine field wire (unbounded width).
    pub const fn affine_field() -> Self {
        Self { usage: Usage::One, width: WidthGrade::Inf }
    }

    /// Unrestricted field wire (unbounded width).
    pub const fn unrestricted_field() -> Self {
        Self { usage: Usage::Many, width: WidthGrade::Inf }
    }

    pub const fn join(self, other: Self) -> Self {
        Self {
            usage: self.usage.add(other.usage),
            width: self.width.join(other.width),
        }
    }

    pub const fn seq(self, other: Self) -> Self {
        Self {
            usage: self.usage.mul(other.usage),
            width: self.width.seq(other.width),
        }
    }

    pub const fn le(self, other: Self) -> bool {
        self.usage.le(other.usage) && self.width.le(other.width)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoeffectError {
    MalformedGraph(String),
    ArityMismatch { expected: usize, found: usize },
    AffineReuse { wire: usize, uses: usize },
    BudgetExceeded { wire: usize, grade: WidthGrade, budget: u32 },
    PortOutOfRange(String),
}

impl core::fmt::Display for CoeffectError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            CoeffectError::MalformedGraph(m) => write!(f, "malformed graph: {m}"),
            CoeffectError::ArityMismatch { expected, found } => {
                write!(f, "arity mismatch: expected {expected}, found {found}")
            }
            CoeffectError::AffineReuse { wire, uses } => {
                write!(f, "affine wire {wire} reused {uses} times")
            }
            CoeffectError::BudgetExceeded { wire, grade, budget } => {
                write!(f, "width budget exceeded on wire {wire}: {grade:?} > {budget}")
            }
            CoeffectError::PortOutOfRange(m) => write!(f, "port out of range: {m}"),
        }
    }
}

impl std::error::Error for CoeffectError {}

fn bitlen_u64(x: u64) -> u32 {
    64 - x.leading_zeros()
}

fn max_bitlen(xs: &[Fp]) -> u32 {
    xs.iter().fold(0u32, |acc, c| acc.max(bitlen_u64(c.value())))
}

fn max_wire_width(ws: &[u32], grades: &[WidthGrade]) -> WidthGrade {
    ws.iter().fold(WidthGrade::ZERO, |acc, &w| {
        acc.join(grades.get(w as usize).copied().unwrap_or(WidthGrade::Inf))
    })
}

/// Number of times `wire` is consumed across all edge sources and graph outputs.
pub fn fanout(hg: &OpenHypergraph, wire: usize) -> usize {
    let target = wire as u32;
    let src_uses: usize = (0..hg.num_edges())
        .map(|e| hg.sources(e).iter().filter(|&&w| w == target).count())
        .sum();
    let out_uses = hg.outputs().iter().filter(|&&w| w == target).count();
    src_uses + out_uses
}

fn is_ordered(hg: &OpenHypergraph) -> bool {
    let nw = hg.num_wires();
    let mut defined = vec![false; nw];
    for &w in hg.inputs() {
        let wi = w as usize;
        if wi >= nw || defined[wi] {
            return false;
        }
        defined[wi] = true;
    }
    for e in 0..hg.num_edges() {
        if hg.sources(e).iter().any(|&w| !defined[w as usize]) {
            return false;
        }
        for &w in hg.targets(e) {
            let wi = w as usize;
            if wi >= nw || defined[wi] {
                return false;
            }
            defined[wi] = true;
        }
    }
    defined.iter().all(|&d| d)
}

fn edge_out_width(op: Op, payload: &[Fp], srcs: &[u32], grades: &[WidthGrade]) -> WidthGrade {
    let g0 = srcs
        .first()
        .and_then(|&w| grades.get(w as usize))
        .copied()
        .unwrap_or(WidthGrade::Inf);
    let g1 = srcs
        .get(1)
        .and_then(|&w| grades.get(w as usize))
        .copied()
        .unwrap_or(WidthGrade::Inf);
    match op {
        Op::Const(c) => WidthGrade::Finite(bitlen_u64(c.value())),
        Op::Add => g0.join(g1).seq(WidthGrade::Finite(1)),
        Op::Scale(c) => {
            if c == Fp::ZERO {
                WidthGrade::ZERO
            } else {
                g0.seq(WidthGrade::Finite(bitlen_u64(c.value())))
            }
        }
        Op::Mul | Op::GateIndex => g0.seq(g1),
        Op::MatVec { cols, .. } => {
            if cols == 0 {
                WidthGrade::ZERO
            } else {
                max_wire_width(srcs, grades)
                    .seq(WidthGrade::Finite(max_bitlen(payload)))
                    .seq(WidthGrade::Finite(bitlen_u64(cols as u64)))
            }
        }
        Op::VarMatVec { rows, cols, transpose } => {
            let rc = rows as usize * cols as usize;
            let mat_w = max_wire_width(&srcs[..rc.min(srcs.len())], grades);
            let vec_w = max_wire_width(&srcs[rc.min(srcs.len())..], grades);
            let inner = if transpose { rows } else { cols };
            if inner == 0 {
                WidthGrade::ZERO
            } else {
                mat_w
                    .seq(vec_w)
                    .seq(WidthGrade::Finite(bitlen_u64(inner as u64)))
            }
        }
        Op::Outer { rows, .. } => {
            let r = (rows as usize).min(srcs.len());
            max_wire_width(&srcs[..r], grades).seq(max_wire_width(&srcs[r..], grades))
        }
        Op::RankOneUpdate { d, alpha } => {
            let d = d as usize;
            let dd = (d * d).min(srcs.len());
            let dd_d = (dd + d).min(srcs.len());
            let s_w = max_wire_width(&srcs[..dd], grades);
            let u_w = max_wire_width(&srcs[dd..dd_d], grades);
            let k_w = max_wire_width(&srcs[dd_d..], grades);
            let scaled = if alpha == Fp::ZERO {
                WidthGrade::ZERO
            } else {
                s_w.seq(WidthGrade::Finite(bitlen_u64(alpha.value())))
            };
            scaled.join(u_w.seq(k_w)).seq(WidthGrade::Finite(1))
        }
        Op::Lookup { .. } => WidthGrade::Finite(max_bitlen(payload)),
    }
}

/// Decidable coeffect checker for an [`OpenHypergraph`] (mirrors Lean `checkHgCoeffects`).
pub fn check_hg_coeffects(
    hg: &OpenHypergraph,
    input_grades: &[Coeffect],
    budget: u32,
) -> Result<Vec<Coeffect>, CoeffectError> {
    hg.validate()
        .map_err(|e| CoeffectError::MalformedGraph(format!("{e:?}")))?;
    if !is_ordered(hg) {
        return Err(CoeffectError::MalformedGraph(
            "hypergraph is not topologically ordered".into(),
        ));
    }
    if input_grades.len() != hg.inputs().len() {
        return Err(CoeffectError::ArityMismatch {
            expected: hg.inputs().len(),
            found: input_grades.len(),
        });
    }
    for (&w, decl) in hg.inputs().iter().zip(input_grades) {
        let uses = fanout(hg, w as usize);
        if !Usage::from_count(uses).le(decl.usage) {
            return Err(CoeffectError::AffineReuse {
                wire: w as usize,
                uses,
            });
        }
    }
    let mut widths = vec![WidthGrade::ZERO; hg.num_wires()];
    for (&w, decl) in hg.inputs().iter().zip(input_grades) {
        widths[w as usize] = decl.width;
    }
    for e in 0..hg.num_edges() {
        let w = edge_out_width(hg.ops()[e], hg.payload(e), hg.sources(e), &widths);
        for &t in hg.targets(e) {
            widths[t as usize] = w;
        }
    }
    for (w, &grade) in widths.iter().enumerate() {
        if !grade.within(budget) {
            return Err(CoeffectError::BudgetExceeded {
                wire: w,
                grade,
                budget,
            });
        }
    }
    Ok(widths
        .into_iter()
        .enumerate()
        .map(|(w, width)| Coeffect {
            usage: Usage::from_count(fanout(hg, w)),
            width,
        })
        .collect())
}

/// Default proof-regime budget (`MAX_PROOF_BITS = 59`).
pub fn check_hg_coeffects_default(
    hg: &OpenHypergraph,
    input_grades: &[Coeffect],
) -> Result<Vec<Coeffect>, CoeffectError> {
    check_hg_coeffects(hg, input_grades, MAX_PROOF_BITS)
}

struct PortUses {
    inp: Vec<Usage>,
    out: Vec<Vec<Usage>>,
}

impl PortUses {
    fn empty(n_in: usize, out_lens: &[usize]) -> Self {
        Self {
            inp: vec![Usage::Zero; n_in],
            out: out_lens.iter().map(|&k| vec![Usage::Zero; k]).collect(),
        }
    }

    fn add_port(&mut self, p: Port, delta: Usage) {
        match p {
            Port::In(i) => {
                if let Some(slot) = self.inp.get_mut(i as usize) {
                    *slot = slot.add(delta);
                }
            }
            Port::Out(n, k) => {
                if let Some(slot) = self.out.get_mut(n as usize).and_then(|r| r.get_mut(k as usize))
                {
                    *slot = slot.add(delta);
                }
            }
        }
    }

    fn add_ports(&mut self, ps: &[Port], deltas: &[Usage]) {
        for (&p, &d) in ps.iter().zip(deltas) {
            self.add_port(p, d);
        }
    }
}

fn get_port_width(
    in_w: &[WidthGrade],
    node_w: &[Vec<WidthGrade>],
    p: Port,
) -> Result<WidthGrade, CoeffectError> {
    match p {
        Port::In(i) => in_w
            .get(i as usize)
            .copied()
            .ok_or_else(|| CoeffectError::PortOutOfRange(format!("input {i} out of range"))),
        Port::Out(n, k) => node_w
            .get(n as usize)
            .and_then(|v| v.get(k as usize))
            .copied()
            .ok_or_else(|| {
                CoeffectError::PortOutOfRange(format!("node output ({n}, {k}) out of range"))
            }),
    }
}

fn word_out_width(op: WOp, wa: WidthGrade, wb: WidthGrade) -> WidthGrade {
    match op {
        WOp::Bin(PBin::Add) => wa.join(wb).seq(WidthGrade::Finite(1)),
        WOp::Bin(PBin::Sub) => wa,
        WOp::Bin(PBin::Mul) => wa.seq(wb),
        WOp::Bin(PBin::And) => match (wa, wb) {
            (WidthGrade::Finite(a), WidthGrade::Finite(b)) => WidthGrade::Finite(a.min(b)),
            (WidthGrade::Finite(a), WidthGrade::Inf) => WidthGrade::Finite(a),
            (WidthGrade::Inf, WidthGrade::Finite(b)) => WidthGrade::Finite(b),
            (WidthGrade::Inf, WidthGrade::Inf) => WidthGrade::Inf,
        },
        WOp::Bin(PBin::Or | PBin::Xor) => wa.join(wb),
        WOp::Cmp(_) => WidthGrade::Finite(1),
        WOp::Div => wa,
        WOp::Rem => wb,
    }
}

fn shift_out_width(op: PShift, wa: WidthGrade, k: u32) -> WidthGrade {
    match (op, wa) {
        (PShift::Lsl, WidthGrade::Finite(b)) => match b.checked_add(k) {
            Some(sum) => WidthGrade::Finite(sum),
            None => WidthGrade::Inf,
        },
        (PShift::Lsr | PShift::Asr, WidthGrade::Finite(b)) => {
            WidthGrade::Finite(b.saturating_sub(k))
        }
        (_, WidthGrade::Inf) => WidthGrade::Inf,
    }
}

fn check_region_go(
    region: &Region,
    in_grades: &[Coeffect],
    budget: u32,
) -> Result<(Vec<Coeffect>, Vec<Usage>), CoeffectError> {
    if in_grades.len() != region.inputs.len() {
        return Err(CoeffectError::ArityMismatch {
            expected: region.inputs.len(),
            found: in_grades.len(),
        });
    }
    for (i, g) in in_grades.iter().enumerate() {
        if !g.width.within(budget) {
            return Err(CoeffectError::BudgetExceeded {
                wire: i,
                grade: g.width,
                budget,
            });
        }
    }
    let in_w: Vec<WidthGrade> = in_grades.iter().map(|g| g.width).collect();
    let out_lens: Vec<usize> = (0..region.nodes.len())
        .map(|n| region.node_out_tys(n).len())
        .collect();
    let mut uses = PortUses::empty(region.inputs.len(), &out_lens);
    let mut node_w: Vec<Vec<WidthGrade>> = Vec::with_capacity(region.nodes.len());

    for (idx, node) in region.nodes.iter().enumerate() {
        let ow = match node {
            Node::Const(c) => vec![WidthGrade::Finite(bitlen_u64(*c))],
            Node::Word(op, a, b) => {
                let wa = get_port_width(&in_w, &node_w, *a)?;
                let wb = get_port_width(&in_w, &node_w, *b)?;
                uses.add_port(*a, Usage::One);
                uses.add_port(*b, Usage::One);
                vec![word_out_width(*op, wa, wb)]
            }
            Node::Shift(op, a, k) => {
                let wa = get_port_width(&in_w, &node_w, *a)?;
                uses.add_port(*a, Usage::One);
                vec![shift_out_width(*op, wa, *k)]
            }
            Node::Embed(a) => {
                let wa = get_port_width(&in_w, &node_w, *a)?;
                uses.add_port(*a, Usage::One);
                vec![wa]
            }
            Node::Narrow { bits, arg } => {
                let _ = get_port_width(&in_w, &node_w, *arg)?;
                if *bits > budget {
                    return Err(CoeffectError::BudgetExceeded {
                        wire: 0,
                        grade: WidthGrade::Finite(*bits),
                        budget,
                    });
                }
                uses.add_port(*arg, Usage::One);
                vec![WidthGrade::Finite(*bits)]
            }
            Node::Gamma { pred, args, arms } => {
                let _ = get_port_width(&in_w, &node_w, *pred)?;
                let arg_w: Vec<WidthGrade> = args
                    .iter()
                    .map(|&p| get_port_width(&in_w, &node_w, p))
                    .collect::<Result<_, _>>()?;
                let arm_grades: Vec<Coeffect> = arg_w
                    .iter()
                    .map(|&w| Coeffect::new(Usage::Many, w))
                    .collect();
                let (t_out, t_uses) = check_region_go(&arms[0], &arm_grades, budget)?;
                let (e_out, e_uses) = check_region_go(&arms[1], &arm_grades, budget)?;
                if t_out.len() != e_out.len() {
                    return Err(CoeffectError::ArityMismatch {
                        expected: t_out.len(),
                        found: e_out.len(),
                    });
                }
                let merged_uses: Vec<Usage> = t_uses
                    .iter()
                    .zip(&e_uses)
                    .map(|(&a, &b)| a.join_branch(b))
                    .collect();
                uses.add_port(*pred, Usage::One);
                uses.add_ports(args, &merged_uses);
                t_out
                    .iter()
                    .zip(&e_out)
                    .map(|(a, b)| a.width.join(b.width))
                    .collect()
            }
            Node::Theta { trip, args, body } => {
                let mut cur_w: Vec<WidthGrade> = args
                    .iter()
                    .map(|&p| get_port_width(&in_w, &node_w, p))
                    .collect::<Result<_, _>>()?;
                let mut body_uses = vec![Usage::Zero; args.len()];
                for _ in 0..*trip {
                    let cg: Vec<Coeffect> = cur_w
                        .iter()
                        .map(|&w| Coeffect::new(Usage::Many, w))
                        .collect();
                    let (o, u) = check_region_go(body, &cg, budget)?;
                    cur_w = o.into_iter().map(|c| c.width).collect();
                    for (acc, du) in body_uses.iter_mut().zip(u) {
                        *acc = acc.add(du);
                    }
                }
                if *trip == 0 {
                    let ones = vec![Usage::One; args.len()];
                    uses.add_ports(args, &ones);
                } else {
                    uses.add_ports(args, &body_uses);
                }
                cur_w
            }
            Node::Box { hg, args, .. } => {
                let arg_w: Vec<WidthGrade> = args
                    .iter()
                    .map(|&p| get_port_width(&in_w, &node_w, p))
                    .collect::<Result<_, _>>()?;
                let box_grades: Vec<Coeffect> = arg_w
                    .iter()
                    .map(|&w| Coeffect::new(Usage::Many, w))
                    .collect();
                let wire_grades = check_hg_coeffects(hg, &box_grades, budget)?;
                let arg_uses: Vec<Usage> = hg
                    .inputs()
                    .iter()
                    .map(|&w| Usage::from_count(fanout(hg, w as usize)))
                    .collect();
                uses.add_ports(args, &arg_uses);
                hg.outputs()
                    .iter()
                    .map(|&w| {
                        wire_grades
                            .get(w as usize)
                            .map_or(WidthGrade::Inf, |c| c.width)
                    })
                    .collect()
            }
        };
        for (k, &w) in ow.iter().enumerate() {
            if !w.within(budget) {
                return Err(CoeffectError::BudgetExceeded {
                    wire: idx * 64 + k,
                    grade: w,
                    budget,
                });
            }
        }
        node_w.push(ow);
    }

    let mut out_w = Vec::with_capacity(region.outputs.len());
    for &p in &region.outputs {
        let w = get_port_width(&in_w, &node_w, p)?;
        if !w.within(budget) {
            return Err(CoeffectError::BudgetExceeded {
                wire: 0,
                grade: w,
                budget,
            });
        }
        uses.add_port(p, Usage::One);
        out_w.push(w);
    }

    for (i, (decl, &used)) in in_grades.iter().zip(&uses.inp).enumerate() {
        if !used.le(decl.usage) {
            let count = match used {
                Usage::Zero => 0,
                Usage::One => 1,
                Usage::Many => 2,
            };
            return Err(CoeffectError::AffineReuse {
                wire: i,
                uses: count,
            });
        }
    }

    let out_grades = out_w
        .into_iter()
        .map(|w| Coeffect::new(Usage::Many, w))
        .collect();
    Ok((out_grades, uses.inp))
}

/// Decidable coeffect checker for a structured [`Region`] (mirrors Lean `checkRegionCoeffects`).
pub fn check_region_coeffects(
    region: &Region,
    input_grades: &[Coeffect],
    budget: u32,
) -> Result<Vec<Coeffect>, CoeffectError> {
    let (outs, _) = check_region_go(region, input_grades, budget)?;
    Ok(outs)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pancake_catena_weld::{pan_to_region, parse_pancake};

    #[test]
    fn semiring_laws_hold_exhaustively() {
        let usages = [Usage::Zero, Usage::One, Usage::Many];
        for a in usages {
            assert_eq!(Usage::Zero.add(a), a);
            assert_eq!(a.add(Usage::Zero), a);
            assert_eq!(Usage::One.mul(a), a);
            assert_eq!(a.mul(Usage::One), a);
            assert_eq!(Usage::Zero.mul(a), Usage::Zero);
            assert_eq!(a.mul(Usage::Zero), Usage::Zero);
            for b in usages {
                assert_eq!(a.add(b), b.add(a));
                assert_eq!(a.mul(b), b.mul(a));
                for c in usages {
                    assert_eq!(a.add(b).add(c), a.add(b.add(c)));
                    assert_eq!(a.mul(b).mul(c), a.mul(b.mul(c)));
                    assert_eq!(a.mul(b.add(c)), a.mul(b).add(a.mul(c)));
                    assert_eq!(a.add(b).mul(c), a.mul(c).add(b.mul(c)));
                }
            }
        }
        let widths = [
            WidthGrade::Finite(0),
            WidthGrade::Finite(1),
            WidthGrade::Finite(16),
            WidthGrade::Finite(59),
            WidthGrade::Inf,
        ];
        for a in widths {
            assert_eq!(WidthGrade::ZERO.join(a), a);
            assert_eq!(WidthGrade::ZERO.seq(a), a);
            assert_eq!(a.join(a), a);
            for b in widths {
                assert_eq!(a.join(b), b.join(a));
                assert_eq!(a.seq(b), b.seq(a));
                for c in widths {
                    assert_eq!(a.join(b).join(c), a.join(b.join(c)));
                    assert_eq!(a.seq(b).seq(c), a.seq(b.seq(c)));
                    assert_eq!(a.seq(b.join(c)), a.seq(b).join(a.seq(c)));
                }
            }
        }
    }

    #[test]
    fn regression_region_affine_reuse_and_gamma_exclusive_branches() {
        // Consuming `mask` in-place once in each mutually exclusive `Gamma` arm: max(1, 1) = 1.
        let ok_prog = parse_pancake(
            "fun f(1 pred, 1 x, 1 mask) {
                if pred { mask = x + mask; } else { mask = x ^ mask; }
                return mask;
            }",
        )
        .unwrap();
        let ok_reg = pan_to_region(&ok_prog, "f").unwrap();
        let grades = [
            Coeffect::unrestricted(1),
            Coeffect::unrestricted(16),
            Coeffect::affine(16),
        ];
        let out = check_region_coeffects(&ok_reg, &grades, MAX_PROOF_BITS).unwrap();
        assert_eq!(out, vec![Coeffect::unrestricted(17)]);

        // Reusing `mask` twice in one arm: 1 + 1 = ω > 1 -> AffineReuse.
        let bad_prog = parse_pancake(
            "fun f(1 pred, 1 x, 1 mask) {
                if pred { mask = (x + mask) + mask; } else { mask = x ^ mask; }
                return mask;
            }",
        )
        .unwrap();
        let bad_reg = pan_to_region(&bad_prog, "f").unwrap();
        assert_eq!(
            check_region_coeffects(&bad_reg, &grades, MAX_PROOF_BITS),
            Err(CoeffectError::AffineReuse { wire: 2, uses: 2 })
        );
    }

    #[test]
    fn regression_region_budget_exceeded() {
        let prog = parse_pancake("fun f(1 a, 1 b) { return a * b; }").unwrap();
        let reg = pan_to_region(&prog, "f").unwrap();
        let wide = [Coeffect::unrestricted(32), Coeffect::unrestricted(32)];
        assert_eq!(
            check_region_coeffects(&reg, &wide, MAX_PROOF_BITS),
            Err(CoeffectError::BudgetExceeded {
                wire: 0,
                grade: WidthGrade::Finite(64),
                budget: MAX_PROOF_BITS,
            })
        );
        let fits = [Coeffect::unrestricted(28), Coeffect::unrestricted(28)];
        assert_eq!(
            check_region_coeffects(&reg, &fits, MAX_PROOF_BITS),
            Ok(vec![Coeffect::unrestricted(56)])
        );
    }
}
