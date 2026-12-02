//! Private constraint IR loaded from canonical, pin-verified dCBOR.

mod loader;

use core::ops::{Add, Mul, Neg, Sub};
use dsig_field::{Ext5, Fp, poly};

pub use loader::{DCBOR_PIN_DOMAIN, DescriptorError, canonical_dcbor_without};

/// A loaded, validated descriptor.
#[derive(Debug)]
pub struct PiopDescriptor {
    pin: [u8; 32],
    tables: Vec<Table>,
    gates: Vec<PolyGate>,
    buses: Vec<Bus>,
    before: Vec<BeforeBound>,
    keccak: Vec<KeccakGkrCall>,
    evals: Vec<EvalCheck>,
    second: Option<SecondPhase>,
}

impl PiopDescriptor {
    /// The descriptor format version (always 1).
    pub fn version(&self) -> u64 {
        1
    }

    /// The pinned digest the bytes were checked against.
    pub fn pin(&self) -> &[u8; 32] {
        &self.pin
    }

    pub fn tables(&self) -> &[Table] {
        &self.tables
    }

    /// A table and its index, by name.
    pub fn table(&self, name: &str) -> Option<(usize, &Table)> {
        self.tables.iter().enumerate().find(|(_, t)| t.name == name)
    }

    pub fn poly_gates(&self) -> &[PolyGate] {
        &self.gates
    }

    /// Every fractional-sum bus: the LogUp pulls, then the LinMem buses, then the bus each
    /// Before bound compiles to, in descriptor order.
    pub fn buses(&self) -> &[Bus] {
        &self.buses
    }

    pub fn before_bounds(&self) -> &[BeforeBound] {
        &self.before
    }

    pub fn keccak_gkr_calls(&self) -> &[KeccakGkrCall] {
        &self.keccak
    }

    /// The polynomial identities checked at a verifier challenge (`Dsig.Ir.EvalCheck`).
    pub fn eval_checks(&self) -> &[EvalCheck] {
        &self.evals
    }

    /// The columns bound after a challenge (`Dsig.Ir.SecondPhase`), if any.
    pub fn second_phase(&self) -> Option<&SecondPhase> {
        self.second.as_ref()
    }

    /// Whether column `column` of table `table` is a second-phase column.
    pub fn is_second_phase(&self, table: usize, column: usize) -> bool {
        self.tables.get(table).and_then(|t| t.columns.get(column)).is_some_and(|c| c.second)
    }

    /// Whether the descriptor has both a multi-term bus schedule and committed second-phase
    /// columns, enabling a 3-commitment staggered WHIR opening (`batch`, `psi`, `late`).
    /// Derived purely from schema structure — never inspects the descriptor pin.
    pub fn supports_joint_phase2_opening(&self) -> bool {
        let total_bus_terms: usize = self.buses.iter().map(|b| b.terms.len()).sum();
        let has_late_committed = self.second.is_some()
            && self.tables.iter().any(|t| {
                t.columns.iter().any(|c| c.kind == ColumnKind::Committed && c.second)
            });
        has_late_committed && total_bus_terms >= 8
    }

    /// Whether the descriptor matches the 6-table two-phase schema eligible for the unified
    /// 12-round sumcheck, `(4+1)` Kronecker `psi` opening, and nested evaluation collapse.
    /// Derived purely from schema structure — never inspects the descriptor pin.
    pub fn supports_unified_linked(&self) -> bool {
        if !self.supports_joint_phase2_opening() || self.tables.len() != 6 {
            return false;
        }
        let expected_log_rows = [9usize, 1, 1, 8, 10, 9];
        let expected_p1_comm = [572usize, 3641, 2838, 1, 3, 0];
        let expected_p2_comm = [0usize, 0, 0, 0, 2, 1];
        for (ti, t) in self.tables.iter().enumerate() {
            if t.log_rows != expected_log_rows[ti] {
                return false;
            }
            let p1 = t.columns.iter().filter(|c| c.kind == ColumnKind::Committed && !c.second).count();
            let p2 = t.columns.iter().filter(|c| c.kind == ColumnKind::Committed && c.second).count();
            let pubs = t.columns.iter().filter(|c| c.kind == ColumnKind::Public).count();
            if p1 != expected_p1_comm[ti] || p2 != expected_p2_comm[ti] {
                return false;
            }
            if ti <= 2 && pubs != 0 {
                return false;
            }
        }
        self.gates.iter().all(|g| g.expr.degree() <= 3)
    }

    /// Default LogUp inverse group size `k` for `psi` tables derived purely from schema structure
    /// (`13` when [`Self::supports_unified_linked`] holds, `8` for other joint phase-2 circuits,
    /// otherwise `4`).
    pub fn default_psi_group_size(&self) -> usize {
        if self.supports_unified_linked() {
            crate::zk::LINKED_PSI_GROUP
        } else if self.supports_joint_phase2_opening() {
            8
        } else {
            4
        }
    }
}

/// The second phase of a descriptor (`Dsig.Ir.SecondPhase`): committed and public columns whose
/// values are fixed only after the challenge named `challenge`, which is drawn once every other
/// column is bound. A second-phase committed column is a function of the challenge in the
/// statement `piop_sound_phase2` proves; every other column is fixed before it.
#[derive(Debug)]
pub struct SecondPhase {
    challenge: String,
    columns: Vec<(usize, usize)>,
}

impl SecondPhase {
    /// The challenge's name.
    pub fn challenge(&self) -> &str {
        &self.challenge
    }

    /// The `(table, column)` pairs, strictly increasing.
    pub fn columns(&self) -> &[(usize, usize)] {
        &self.columns
    }
}

/// How a column's values reach the verifier.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum ColumnKind {
    /// Witness, bound through the [`crate::Oracle`].
    Committed,
    /// Supplied to the verifier as a public input.
    Public,
    /// Fixed by the descriptor itself.
    Preprocessed,
}

#[derive(Debug)]
pub struct Table {
    name: String,
    log_rows: usize,
    columns: Vec<Column>,
}

impl Table {
    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn log_rows(&self) -> usize {
        self.log_rows
    }

    pub fn rows(&self) -> usize {
        1 << self.log_rows
    }

    pub fn columns(&self) -> &[Column] {
        &self.columns
    }

    /// A column and its index, by name.
    pub fn column(&self, name: &str) -> Option<(usize, &Column)> {
        self.columns.iter().enumerate().find(|(_, c)| c.name == name)
    }

    /// The values of a preprocessed column.
    pub fn preprocessed_values(&self, column: usize) -> Option<Vec<Fp>> {
        match &self.columns.get(column)?.fill {
            Fill::Index => Some((0..self.rows() as u64).map(Fp::new).collect()),
            Fill::Values(v) => Some(v.clone()),
            Fill::Witness => None,
        }
    }

    /// The multilinear extension of a preprocessed column at `point` (`O(log n)` for an
    /// index column).
    pub fn preprocessed_eval(&self, column: usize, point: &[Ext5]) -> Option<Ext5> {
        assert_eq!(point.len(), self.log_rows);
        match &self.columns.get(column)?.fill {
            Fill::Index => Some(point.iter().enumerate().map(|(k, r)| r.mul_base(Fp::new(1 << k))).sum()),
            Fill::Values(v) => Some(poly::mle_eval_base(v, point)),
            Fill::Witness => None,
        }
    }
}

#[derive(Debug)]
pub struct Column {
    name: String,
    kind: ColumnKind,
    fill: Fill,
    second: bool,
}

#[derive(Debug)]
enum Fill {
    Witness,
    Index,
    Values(Vec<Fp>),
}

impl Column {
    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn kind(&self) -> ColumnKind {
        self.kind
    }

    /// Whether the column belongs to the descriptor's [`SecondPhase`].
    pub fn second_phase(&self) -> bool {
        self.second
    }

    /// Whether this is a preprocessed column holding its row index.
    pub fn is_index(&self) -> bool {
        matches!(self.fill, Fill::Index)
    }
}

/// The scalars an [`Expr`] evaluates over: `Fp` (rows) and `Ext5` (random points). Sealed.
pub trait Scalar:
    Copy + Add<Output = Self> + Sub<Output = Self> + Mul<Output = Self> + Neg<Output = Self> + sealed::Sealed
{
    fn from_fp(c: Fp) -> Self;
    fn mul_fp(self, c: Fp) -> Self;
}

mod sealed {
    pub trait Sealed {}
    impl Sealed for dsig_field::Fp {}
    impl Sealed for dsig_field::Ext5 {}
}

impl Scalar for Fp {
    fn from_fp(c: Fp) -> Self {
        c
    }

    fn mul_fp(self, c: Fp) -> Self {
        self * c
    }
}

impl Scalar for Ext5 {
    fn from_fp(c: Fp) -> Self {
        Ext5::from_base(c)
    }

    fn mul_fp(self, c: Fp) -> Self {
        self.mul_base(c)
    }
}

/// A polynomial over the columns of one table.
#[derive(Debug, PartialEq)]
pub struct Expr(Node);

#[derive(Debug, PartialEq)]
enum Node {
    Col(usize),
    Const(Fp),
    Add(Vec<Node>),
    Mul(Vec<Node>),
    Sub(Box<Node>, Box<Node>),
    Neg(Box<Node>),
    Pow(Box<Node>, u32),
}

impl Node {
    fn eval<T: Scalar>(&self, col: &impl Fn(usize) -> T) -> T {
        match self {
            Node::Col(c) => col(*c),
            Node::Const(c) => T::from_fp(*c),
            Node::Add(xs) => xs[1..].iter().fold(xs[0].eval(col), |a, x| a + x.eval(col)),
            Node::Mul(xs) => {
                let mut constant = Fp::ONE;
                let mut value = None;
                for x in xs {
                    if let Node::Const(c) = x {
                        constant *= *c;
                    } else {
                        let v = x.eval(col);
                        value = Some(value.map_or(v, |acc| acc * v));
                    }
                }
                match value {
                    Some(v) if constant != Fp::ONE => v.mul_fp(constant),
                    Some(v) => v,
                    None => T::from_fp(constant),
                }
            }
            Node::Sub(a, b) => a.eval(col) - b.eval(col),
            Node::Neg(a) => -a.eval(col),
            Node::Pow(a, k) => {
                let base = a.eval(col);
                (1..*k).fold(base, |acc, _| acc * base)
            }
        }
    }

    fn degree(&self) -> usize {
        match self {
            Node::Col(_) => 1,
            Node::Const(_) => 0,
            Node::Add(xs) => xs.iter().map(Node::degree).max().unwrap_or(0),
            Node::Mul(xs) => xs.iter().map(Node::degree).fold(0, usize::saturating_add),
            Node::Sub(a, b) => a.degree().max(b.degree()),
            Node::Neg(a) => a.degree(),
            Node::Pow(a, k) => a.degree().saturating_mul(*k as usize),
        }
    }

    /// `Some(c)` if this is `c (c - 1)` or `c (1 - c)` (either factor order): the gate that
    /// forces column `c` into `{0, 1}`.
    fn booleanity_of(&self) -> Option<usize> {
        let Node::Mul(xs) = self else { return None };
        let [a, b] = xs.as_slice() else { return None };
        let one = |n: &Node| matches!(n, Node::Const(c) if *c == Fp::ONE);
        let pair = |col: &Node, sub: &Node| match (col, sub) {
            (Node::Col(c), Node::Sub(x, y)) => {
                let same = |n: &Node| matches!(n, Node::Col(d) if d == c);
                ((same(x) && one(y)) || (one(x) && same(y))).then_some(*c)
            }
            _ => None,
        };
        pair(a, b).or_else(|| pair(b, a))
    }

    fn collect_columns(&self, out: &mut Vec<usize>) {
        match self {
            Node::Col(c) => out.push(*c),
            Node::Const(_) => {}
            Node::Add(xs) | Node::Mul(xs) => xs.iter().for_each(|x| x.collect_columns(out)),
            Node::Sub(a, b) => {
                a.collect_columns(out);
                b.collect_columns(out);
            }
            Node::Neg(a) | Node::Pow(a, _) => a.collect_columns(out),
        }
    }
}

#[derive(Debug)]
pub(crate) struct Affine {
    constant: Fp,
    terms: Vec<(usize, Fp)>,
}

impl Affine {
    fn scale(mut self, c: Fp) -> Self {
        self.constant *= c;
        for (_, a) in &mut self.terms {
            *a *= c;
        }
        self
    }

    fn add(&mut self, other: Self, subtract: bool) {
        self.constant = if subtract { self.constant - other.constant } else { self.constant + other.constant };
        self.terms.extend(other.terms.into_iter().map(|(c, a)| (c, if subtract { -a } else { a })));
    }

    pub(crate) fn eval<T: Scalar>(&self, col: &impl Fn(usize) -> T) -> T {
        self.terms.iter().fold(T::from_fp(self.constant), |acc, &(c, a)| acc + col(c).mul_fp(a))
    }

    pub(crate) fn eval_step<T: Scalar>(&self, col: &impl Fn(usize) -> T) -> T {
        self.terms.iter().fold(T::from_fp(Fp::ZERO), |acc, &(c, a)| acc + col(c).mul_fp(a))
    }
}

fn affine(node: &Node) -> Option<Affine> {
    match node {
        Node::Col(c) => Some(Affine { constant: Fp::ZERO, terms: vec![(*c, Fp::ONE)] }),
        Node::Const(c) => Some(Affine { constant: *c, terms: Vec::new() }),
        Node::Add(xs) => {
            let mut out = Affine { constant: Fp::ZERO, terms: Vec::new() };
            for x in xs {
                out.add(affine(x)?, false);
            }
            Some(out)
        }
        Node::Mul(xs) => {
            let mut constant = Fp::ONE;
            let mut linear = None;
            for x in xs {
                if let Node::Const(c) = x {
                    constant *= *c;
                } else if linear.is_some() {
                    return None;
                } else {
                    linear = Some(affine(x)?);
                }
            }
            Some(match linear {
                Some(v) => v.scale(constant),
                None => Affine { constant, terms: Vec::new() },
            })
        }
        Node::Sub(a, b) => {
            let mut out = affine(a)?;
            out.add(affine(b)?, true);
            Some(out)
        }
        Node::Neg(a) => affine(a).map(|v| v.scale(-Fp::ONE)),
        Node::Pow(a, 1) => affine(a),
        Node::Pow(_, _) => None,
    }
}

#[derive(Debug)]
pub(crate) struct Cubic {
    pub(crate) output: usize,
    pub(crate) input: Affine,
    pub(crate) negated: bool,
}

/// An affine form `constant + sum_i coeffs[i] * v[cols[i]]` over `Ext5` after substituting known
/// public and preprocessed column evaluations as constants.
#[derive(Debug)]
pub(crate) struct FlatLin {
    pub(crate) constant: Ext5,
    pub(crate) cols: Vec<usize>,
    pub(crate) coeffs: Vec<Ext5>,
}

impl FlatLin {
    pub(crate) fn scalar(constant: Ext5) -> FlatLin {
        FlatLin { constant, cols: Vec::new(), coeffs: Vec::new() }
    }

    pub(crate) fn copy_lin(&self) -> FlatLin {
        FlatLin { constant: self.constant, cols: self.cols.clone(), coeffs: self.coeffs.clone() }
    }

    pub(crate) fn scale(&mut self, s: Ext5) {
        if s == Ext5::ZERO {
            self.constant = Ext5::ZERO;
            self.cols.clear();
            self.coeffs.clear();
            return;
        }
        self.constant *= s;
        for c in &mut self.coeffs {
            *c *= s;
        }
    }

    pub(crate) fn add_scaled(&mut self, other: &Self, s: Ext5) {
        if s == Ext5::ZERO {
            return;
        }
        self.constant += other.constant * s;
        for (&col, &coef) in other.cols.iter().zip(&other.coeffs) {
            let sc = coef * s;
            if sc == Ext5::ZERO {
                continue;
            }
            if let Some(pos) = self.cols.iter().position(|&c| c == col) {
                self.coeffs[pos] += sc;
                if self.coeffs[pos] == Ext5::ZERO {
                    self.cols.swap_remove(pos);
                    self.coeffs.swap_remove(pos);
                }
            } else {
                self.cols.push(col);
                self.coeffs.push(sc);
            }
        }
    }

    pub(crate) fn eval_dense(&self, vals: &[Ext5]) -> Ext5 {
        let mut acc = self.constant;
        for (&col, &coef) in self.cols.iter().zip(&self.coeffs) {
            acc += coef * vals[col];
        }
        acc
    }
}

fn node_flat_lin(node: &Node, known: &impl Fn(usize) -> Option<Ext5>) -> Option<FlatLin> {
    match node {
        Node::Const(c) => Some(FlatLin::scalar(Ext5::from_base(*c))),
        Node::Col(c) => match known(*c) {
            Some(v) => Some(FlatLin::scalar(v)),
            None => Some(FlatLin { constant: Ext5::ZERO, cols: vec![*c], coeffs: vec![Ext5::ONE] }),
        },
        Node::Neg(a) => {
            let mut fl = node_flat_lin(a, known)?;
            fl.scale(-Ext5::ONE);
            Some(fl)
        }
        Node::Add(xs) => {
            let mut out = FlatLin::scalar(Ext5::ZERO);
            for x in xs {
                out.add_scaled(&node_flat_lin(x, known)?, Ext5::ONE);
            }
            Some(out)
        }
        Node::Sub(a, b) => {
            let mut out = node_flat_lin(a, known)?;
            out.add_scaled(&node_flat_lin(b, known)?, -Ext5::ONE);
            Some(out)
        }
        Node::Mul(xs) => {
            let mut c_prod = Ext5::ONE;
            let mut lin: Option<FlatLin> = None;
            for x in xs {
                let sub = node_flat_lin(x, known)?;
                if sub.cols.is_empty() {
                    c_prod *= sub.constant;
                } else if lin.is_some() {
                    return None;
                } else {
                    lin = Some(sub);
                }
            }
            match lin {
                Some(mut fl) => {
                    fl.scale(c_prod);
                    Some(fl)
                }
                None => Some(FlatLin::scalar(c_prod)),
            }
        }
        Node::Pow(a, 1) => node_flat_lin(a, known),
        Node::Pow(a, k) => {
            let sub = node_flat_lin(a, known)?;
            sub.cols.is_empty().then(|| FlatLin::scalar(sub.constant.pow(*k as u64)))
        }
    }
}

fn flatten_node_products(node: &Node, known: &impl Fn(usize) -> Option<Ext5>) -> Vec<(Ext5, Vec<FlatLin>)> {
    if let Some(fl) = node_flat_lin(node, known) {
        if fl.cols.is_empty() {
            return if fl.constant == Ext5::ZERO { Vec::new() } else { vec![(fl.constant, Vec::new())] };
        }
        return vec![(Ext5::ONE, vec![fl])];
    }
    let mul_lists = |lhs: &[(Ext5, Vec<FlatLin>)], rhs: &[(Ext5, Vec<FlatLin>)]| -> Vec<(Ext5, Vec<FlatLin>)> {
        let mut out = Vec::with_capacity(lhs.len() * rhs.len());
        for (c1, f1) in lhs {
            for (c2, f2) in rhs {
                let c = *c1 * *c2;
                if c != Ext5::ZERO {
                    let mut fs = Vec::with_capacity(f1.len() + f2.len());
                    fs.extend(f1.iter().map(FlatLin::copy_lin));
                    fs.extend(f2.iter().map(FlatLin::copy_lin));
                    out.push((c, fs));
                }
            }
        }
        out
    };
    match node {
        Node::Const(_) | Node::Col(_) => unreachable!("handled by node_flat_lin"),
        Node::Neg(a) => flatten_node_products(a, known).into_iter().map(|(c, fs)| (-c, fs)).collect(),
        Node::Add(xs) => {
            let mut out = Vec::new();
            for x in xs {
                out.extend(flatten_node_products(x, known));
            }
            out
        }
        Node::Sub(a, b) => {
            let mut out = flatten_node_products(a, known);
            out.extend(flatten_node_products(b, known).into_iter().map(|(c, fs)| (-c, fs)));
            out
        }
        Node::Mul(xs) => {
            let mut acc = vec![(Ext5::ONE, Vec::new())];
            for x in xs {
                let sub = flatten_node_products(x, known);
                acc = mul_lists(&acc, &sub);
                if acc.is_empty() {
                    break;
                }
            }
            acc
        }
        Node::Pow(a, k) => {
            if *k == 0 {
                return vec![(Ext5::ONE, Vec::new())];
            }
            if let Some(fl) = node_flat_lin(a, known) {
                if fl.cols.is_empty() {
                    let p = fl.constant.pow(*k as u64);
                    return if p == Ext5::ZERO { Vec::new() } else { vec![(p, Vec::new())] };
                }
                return vec![(Ext5::ONE, (0..*k).map(|_| fl.copy_lin()).collect())];
            }
            let sub = flatten_node_products(a, known);
            let mut acc = vec![(Ext5::ONE, Vec::new())];
            for _ in 0..*k {
                acc = mul_lists(&acc, &sub);
                if acc.is_empty() {
                    break;
                }
            }
            acc
        }
    }
}

impl Expr {
    pub(crate) fn to_flat_lin(&self, known: &impl Fn(usize) -> Option<Ext5>) -> Option<FlatLin> {
        node_flat_lin(&self.0, known)
    }

    pub(crate) fn append_flat_products(
        &self,
        scale: Ext5,
        known: &impl Fn(usize) -> Option<Ext5>,
        const_acc: &mut Ext5,
        out: &mut Vec<(Ext5, Vec<FlatLin>)>,
    ) {
        if scale == Ext5::ZERO {
            return;
        }
        for (c, fs) in flatten_node_products(&self.0, known) {
            let sc = scale * c;
            if sc == Ext5::ZERO {
                continue;
            }
            if fs.is_empty() {
                *const_acc += sc;
            } else {
                out.push((sc, fs));
            }
        }
    }

    pub(crate) fn cubic_affine(&self) -> Option<Cubic> {
        let Node::Sub(a, b) = &self.0 else { return None };
        match (&**a, &**b) {
            (Node::Col(output), Node::Pow(input, 3)) => {
                Some(Cubic { output: *output, input: affine(input)?, negated: false })
            }
            (Node::Pow(input, 3), Node::Col(output)) => {
                Some(Cubic { output: *output, input: affine(input)?, negated: true })
            }
            _ => None,
        }
    }

    /// Evaluate with `col(c)` supplying the value of column `c` of the expression's table.
    pub fn eval<T: Scalar>(&self, col: impl Fn(usize) -> T) -> T {
        self.0.eval(&col)
    }

    /// The total degree in the columns.
    pub fn degree(&self) -> usize {
        self.0.degree()
    }

    /// The columns referenced, sorted and deduplicated.
    pub fn columns(&self) -> Vec<usize> {
        let mut out = Vec::new();
        self.0.collect_columns(&mut out);
        out.sort_unstable();
        out.dedup();
        out
    }
}

/// A polynomial that must vanish on every row of its table.
#[derive(Debug)]
pub struct PolyGate {
    name: String,
    table: usize,
    expr: Expr,
}

impl PolyGate {
    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn table(&self) -> usize {
        self.table
    }

    pub fn expr(&self) -> &Expr {
        &self.expr
    }
}

/// Which descriptor section a bus came from.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum BusKind {
    Logup,
    LinMem,
    Before,
}

/// A fractional-sum identity: over all terms, the sum over the term's table rows of
/// `numerator / (alpha - sum_k beta^k tuple_k)` is zero.
#[derive(Debug)]
pub struct Bus {
    name: String,
    kind: BusKind,
    terms: Vec<BusTerm>,
}

impl Bus {
    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn kind(&self) -> BusKind {
        self.kind
    }

    pub fn terms(&self) -> &[BusTerm] {
        &self.terms
    }
}

/// One side of a bus over one table. Numerator and tuple entries have degree at most 1, so
/// their multilinear extensions are the same affine forms of the column extensions.
#[derive(Debug)]
pub struct BusTerm {
    table: usize,
    numerator: Expr,
    tuple: Vec<Expr>,
}

impl BusTerm {
    pub fn table(&self) -> usize {
        self.table
    }

    pub fn numerator(&self) -> &Expr {
        &self.numerator
    }

    pub fn tuple(&self) -> &[Expr] {
        &self.tuple
    }

    /// Affine forms `(numerator, alpha - sum_k bpows[k] * tuple[k])` after substituting known columns.
    pub(crate) fn flat_leaf(
        &self,
        alpha: Ext5,
        bpows: &[Ext5],
        known: &impl Fn(usize) -> Option<Ext5>,
    ) -> (FlatLin, FlatLin) {
        let num = self.numerator.to_flat_lin(known).expect("bus numerator has degree <= 1");
        let mut den = FlatLin::scalar(alpha);
        for (entry, &bpow) in self.tuple.iter().zip(bpows) {
            let tf = entry.to_flat_lin(known).expect("bus tuple entry has degree <= 1");
            den.add_scaled(&tf, -bpow);
        }
        (num, den)
    }

    /// The columns the numerator and tuple reference, sorted and deduplicated.
    pub fn columns(&self) -> Vec<usize> {
        let mut out = self.numerator.columns();
        for e in &self.tuple {
            out.extend(e.columns());
        }
        out.sort_unstable();
        out.dedup();
        out
    }
}

/// A strict rank descent `lower < upper` on selected rows of `table`, compiled to the bus
/// `bus()` that pulls `upper - lower - 1` into the index column of a `2^range_bits` table.
#[derive(Debug)]
pub struct BeforeBound {
    name: String,
    table: usize,
    range_table: usize,
    range_bits: usize,
    bus: usize,
}

impl BeforeBound {
    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn table(&self) -> usize {
        self.table
    }

    pub fn range_table(&self) -> usize {
        self.range_table
    }

    pub fn range_bits(&self) -> usize {
        self.range_bits
    }

    /// Index of the compiled bus in [`PiopDescriptor::buses`].
    pub fn bus(&self) -> usize {
        self.bus
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum KeccakVariant {
    /// 12-round `Keccak-p[1600]` (TurboSHAKE); no midpoint.
    TurboShake12,
    /// 24-round `Keccak-f[1600]`, optionally checkpointed after round 12.
    Keccak24,
}

/// Keccak instances size the bit tables: instance `i` occupies rows `2048 i .. 2048 (i+1)`.
pub const KECCAK_BITS_PER_INSTANCE: usize = 2048;

/// A Keccak GKR coprocessor boundary. Each side is a `(table, column)` pair naming a committed
/// bit column; the tables share `log_rows >= 11`.
#[derive(Debug)]
pub struct KeccakGkrCall {
    name: String,
    variant: KeccakVariant,
    input: (usize, usize),
    midpoint: Option<(usize, usize)>,
    output: (usize, usize),
    log_rows: usize,
}

impl KeccakGkrCall {
    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn variant(&self) -> KeccakVariant {
        self.variant
    }

    pub fn input(&self) -> (usize, usize) {
        self.input
    }

    pub fn midpoint(&self) -> Option<(usize, usize)> {
        self.midpoint
    }

    pub fn output(&self) -> (usize, usize) {
        self.output
    }

    pub fn instances(&self) -> usize {
        (1 << self.log_rows) / KECCAK_BITS_PER_INSTANCE
    }
}

/// The polynomial `sum_rows weight(row) * value(row) * X^exponent(row)` over the rows of `table`
/// (`Dsig.Ir.EmitEvalPoly`): `weight` and `exponent` are preprocessed columns, `value` is affine.
#[derive(Debug)]
pub struct EvalPoly {
    table: usize,
    weight: usize,
    exponent: usize,
    value: Expr,
}

impl EvalPoly {
    pub fn table(&self) -> usize {
        self.table
    }

    pub fn weight(&self) -> usize {
        self.weight
    }

    pub fn exponent(&self) -> usize {
        self.exponent
    }

    pub fn value(&self) -> &Expr {
        &self.value
    }
}

/// `coeff * X^shift * F(X) * V(X)`, with `F` read from `factor` (public and preprocessed
/// columns only; `None` is `1`) and `V` from `poly`.
#[derive(Debug)]
pub struct EvalTerm {
    coeff: Fp,
    shift: u64,
    factor: Option<EvalPoly>,
    poly: EvalPoly,
}

impl EvalTerm {
    pub fn coeff(&self) -> Fp {
        self.coeff
    }

    pub fn shift(&self) -> u64 {
        self.shift
    }

    pub fn factor(&self) -> Option<&EvalPoly> {
        self.factor.as_ref()
    }

    pub fn poly(&self) -> &EvalPoly {
        &self.poly
    }
}

/// The identity `sum_terms coeff * X^shift * F(X) * V(X) = 0` in `Fp[X]`, checked by the
/// verifier at one random point (`Dsig.Ir.evalCheckSat` is the relation). `degree` bounds the
/// identity's degree; it is the Schwartz-Zippel numerator of the check.
#[derive(Debug)]
pub struct EvalCheck {
    name: String,
    terms: Vec<EvalTerm>,
    degree: u64,
}

impl EvalCheck {
    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn terms(&self) -> &[EvalTerm] {
        &self.terms
    }

    pub fn degree(&self) -> u64 {
        self.degree
    }
}
