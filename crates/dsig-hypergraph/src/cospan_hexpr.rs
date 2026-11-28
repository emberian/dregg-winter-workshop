//! Strict `(FiniteFunction, IndexedCoproduct)` Open Hypergraph Cospans & Real `hexpr` / `Catena`
//! `.hex` Parser, Theory Loader, and Spider-Binding Interpreter (zero external crate dependencies).
//!
//! ### Components
//! 1. [`FiniteFunction`]: morphisms `A -> B` in **FinSet** (`table: Vec<usize>, target: usize`)
//!    with sequential composition (`compose`), monoidal sum (`tensor`), injections (`inject0`,
//!    `inject1`), transpose permutation, and union-find `coequalizer`.
//! 2. [`IndexedCoproduct`]: segmented finite functions (`sources.target == sum(sources) + 1`).
//! 3. [`StrictOpenHypergraph<O, A>`]: strict cospan `I -> W <- O_out` with lossless `O(W + E)`
//!    conversion to/from [`crate::OpenHypergraph`] and Kahn topological layering.
//! 4. [`Hexpr`] & [`CatenaModule`]: implements the complete `hexpr/src/grammar.pest` lexical and
//!    syntactic specification (`# ...` line comments, dotted/symbolic/numeric operation tokens
//!    `[a-zA-Z0-9-_.*+/|><:=!?]+`, `_` holes, `^hexpr` labeled wires, `[lhs . rhs]` Frobenius
//!    spiders, multi-expression `.hex` files, `(theory ...)` blocks, `(arr ...)` declarations, and
//!    `(def theory name : dom -> cod = body)` Catena definitions).

use std::collections::HashMap;
use std::path::Path;

use dsig_field::Fp;

use crate::open_hypergraph::{HgError, Op, OpenHypergraph, Sort, WireId};

/// Morphism `source -> target` in **FinSet**: `0 <= table[i] < target` for all `i < table.len()`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FiniteFunction {
    pub table: Vec<usize>,
    pub target: usize,
}

impl FiniteFunction {
    pub fn new(table: Vec<usize>, target: usize) -> Option<Self> {
        if table.iter().any(|&v| v >= target) {
            return None;
        }
        Some(Self { table, target })
    }

    pub fn source(&self) -> usize {
        self.table.len()
    }

    pub fn target(&self) -> usize {
        self.target
    }

    pub fn initial(target: usize) -> Self {
        Self { table: Vec::new(), target }
    }

    pub fn identity(n: usize) -> Self {
        Self { table: (0..n).collect(), target: n }
    }

    pub fn terminal(a: usize) -> Self {
        Self { table: vec![0; a], target: 1 }
    }

    pub fn inject0(&self, extra_right: usize) -> Self {
        Self { table: self.table.clone(), target: self.target + extra_right }
    }

    pub fn inject1(&self, offset_left: usize) -> Self {
        Self {
            table: self.table.iter().map(|&x| offset_left + x).collect(),
            target: offset_left + self.target,
        }
    }

    /// Sequential composition `self ; other : A -> C` (`self.target == other.source()`).
    pub fn compose(&self, other: &Self) -> Option<Self> {
        if self.target != other.source() {
            return None;
        }
        let table = self.table.iter().map(|&i| other.table[i]).collect();
        Some(Self { table, target: other.target })
    }

    /// Monoidal sum `self + other : A_1 + A_2 -> B_1 + B_2`.
    pub fn tensor(&self, other: &Self) -> Self {
        let mut table = Vec::with_capacity(self.table.len() + other.table.len());
        table.extend_from_slice(&self.table);
        table.extend(other.table.iter().map(|&x| self.target + x));
        Self { table, target: self.target + other.target }
    }

    /// Coequalizer of parallel `self, other : A => B` in **FinSet** via union-find connected components.
    pub fn coequalizer(&self, other: &Self) -> Option<Self> {
        if self.source() != other.source() || self.target != other.target {
            return None;
        }
        let n = self.target;
        let mut parent: Vec<usize> = (0..n).collect();
        fn find(p: &mut [usize], mut x: usize) -> usize {
            while p[x] != x {
                p[x] = p[p[x]];
                x = p[x];
            }
            x
        }
        for (&a, &b) in self.table.iter().zip(&other.table) {
            let (ra, rb) = (find(&mut parent, a), find(&mut parent, b));
            if ra != rb {
                parent[ra.max(rb)] = ra.min(rb);
            }
        }
        let mut comp_id = vec![usize::MAX; n];
        let mut num_comps = 0usize;
        let mut table = vec![0usize; n];
        for x in 0..n {
            let r = find(&mut parent, x);
            if comp_id[r] == usize::MAX {
                comp_id[r] = num_comps;
                num_comps += 1;
            }
            table[x] = comp_id[r];
        }
        Some(Self { table, target: num_comps })
    }

    pub fn transpose(a: usize, b: usize) -> Self {
        if a == 0 {
            return Self::initial(0);
        }
        let n = a * b;
        let table = (0..n).map(|i| (i % a) * b + (i / a)).collect();
        Self { table, target: n }
    }
}

/// Segmented finite function (`sources.target == sum(sources.table) + 1` and `sum == values.source()`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct IndexedCoproduct {
    pub sources: FiniteFunction,
    pub values: FiniteFunction,
}

impl IndexedCoproduct {
    pub fn new(sources: FiniteFunction, values: FiniteFunction) -> Option<Self> {
        let sum: usize = sources.table.iter().sum();
        if sources.target != sum + 1 || sum != values.source() {
            return None;
        }
        Some(Self { sources, values })
    }

    pub fn from_place_sizes(sizes: Vec<usize>, values: FiniteFunction) -> Option<Self> {
        let sum: usize = sizes.iter().sum();
        if sum != values.source() {
            return None;
        }
        let sources = FiniteFunction::new(sizes, sum + 1)?;
        Some(Self { sources, values })
    }

    pub fn len(&self) -> usize {
        self.sources.source()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// CSR prefix-sum offsets of length `self.len() + 1`.
    pub fn offsets(&self) -> Vec<usize> {
        let mut off = Vec::with_capacity(self.len() + 1);
        off.push(0);
        let mut acc = 0usize;
        for &sz in &self.sources.table {
            acc += sz;
            off.push(acc);
        }
        off
    }
}

/// Strict Cospan Open Hypergraph `I -> W <- O_out` over wire sorts `O` and hyperedge labels `A`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct StrictOpenHypergraph<O, A> {
    pub s: FiniteFunction,
    pub t: FiniteFunction,
    pub w: Vec<O>,
    pub x: Vec<A>,
    pub edge_s: IndexedCoproduct,
    pub edge_t: IndexedCoproduct,
}

impl<O, A> StrictOpenHypergraph<O, A> {
    pub fn validate(&self) -> bool {
        let nw = self.w.len();
        let ne = self.x.len();
        self.s.target == nw
            && self.t.target == nw
            && self.edge_s.len() == ne
            && self.edge_t.len() == ne
            && self.edge_s.values.target == nw
            && self.edge_t.values.target == nw
            && IndexedCoproduct::new(self.edge_s.sources.clone(), self.edge_s.values.clone()).is_some()
            && IndexedCoproduct::new(self.edge_t.sources.clone(), self.edge_t.values.clone()).is_some()
    }

    /// Kahn topological layering returning `(layers, unvisited_flags)`.
    pub fn layered_operations(&self) -> (Vec<Vec<usize>>, Vec<usize>) {
        let ne = self.x.len();
        let nw = self.w.len();
        let s_off = self.edge_s.offsets();
        let t_off = self.edge_t.offsets();
        let mut consumers: Vec<Vec<usize>> = vec![Vec::new(); nw];
        for e in 0..ne {
            for &u in &self.edge_s.values.table[s_off[e]..s_off[e + 1]] {
                consumers[u].push(e);
            }
        }
        let mut indeg = vec![0usize; ne];
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); ne];
        for e in 0..ne {
            for &v in &self.edge_t.values.table[t_off[e]..t_off[e + 1]] {
                for &c in &consumers[v] {
                    adj[e].push(c);
                    indeg[c] += 1;
                }
            }
        }
        let mut cur: Vec<usize> = (0..ne).filter(|&e| indeg[e] == 0).collect();
        let mut visited = vec![false; ne];
        let mut layers = Vec::new();
        while !cur.is_empty() {
            let mut next = Vec::new();
            for &e in &cur {
                visited[e] = true;
                for &c in &adj[e] {
                    indeg[c] -= 1;
                    if indeg[c] == 0 {
                        next.push(c);
                    }
                }
            }
            layers.push(cur);
            cur = next;
        }
        let unvisited = visited.into_iter().map(|v| usize::from(!v)).collect();
        (layers, unvisited)
    }
}

impl<O: Clone + PartialEq, A: Clone> StrictOpenHypergraph<O, A> {
    pub fn source_types(&self) -> Vec<O> {
        self.s.table.iter().map(|&i| self.w[i].clone()).collect()
    }

    pub fn target_types(&self) -> Vec<O> {
        self.t.table.iter().map(|&i| self.w[i].clone()).collect()
    }

    pub fn identity(types: Vec<O>) -> Self {
        let n = types.len();
        Self {
            s: FiniteFunction::identity(n),
            t: FiniteFunction::identity(n),
            w: types,
            x: Vec::new(),
            edge_s: IndexedCoproduct::from_place_sizes(Vec::new(), FiniteFunction::initial(n)).unwrap(),
            edge_t: IndexedCoproduct::from_place_sizes(Vec::new(), FiniteFunction::initial(n)).unwrap(),
        }
    }

    pub fn singleton(op: A, src_types: Vec<O>, tgt_types: Vec<O>) -> Self {
        let ns = src_types.len();
        let nt = tgt_types.len();
        let nw = ns + nt;
        let mut w = src_types;
        w.extend(tgt_types);
        let s = FiniteFunction::new((0..ns).collect(), nw).unwrap();
        let t = FiniteFunction::new((ns..nw).collect(), nw).unwrap();
        let edge_s = IndexedCoproduct::from_place_sizes(vec![ns], s.clone()).unwrap();
        let edge_t = IndexedCoproduct::from_place_sizes(vec![nt], t.clone()).unwrap();
        Self { s, t, w, x: vec![op], edge_s, edge_t }
    }

    /// Monoidal tensor `self (x) other`.
    pub fn tensor(&self, other: &Self) -> Self {
        let s = self.s.tensor(&other.s);
        let t = self.t.tensor(&other.t);
        let mut w = self.w.clone();
        w.extend(other.w.iter().cloned());
        let mut x = self.x.clone();
        x.extend(other.x.iter().cloned());
        let mut es_sizes = self.edge_s.sources.table.clone();
        es_sizes.extend_from_slice(&other.edge_s.sources.table);
        let es_vals = self.edge_s.values.tensor(&other.edge_s.values);
        let mut et_sizes = self.edge_t.sources.table.clone();
        et_sizes.extend_from_slice(&other.edge_t.sources.table);
        let et_vals = self.edge_t.values.tensor(&other.edge_t.values);
        Self {
            s,
            t,
            w,
            x,
            edge_s: IndexedCoproduct::from_place_sizes(es_sizes, es_vals).unwrap(),
            edge_t: IndexedCoproduct::from_place_sizes(et_sizes, et_vals).unwrap(),
        }
    }

    /// Sequential cospan pushout composition `self ; other` via `FiniteFunction::coequalizer`.
    pub fn compose(&self, other: &Self) -> Option<Self> {
        if self.target_types() != other.source_types() {
            return None;
        }
        let nw1 = self.w.len();
        let nw2 = other.w.len();
        let leg_l = self.t.inject0(nw2);
        let leg_r = other.s.inject1(nw1);
        let q = leg_l.coequalizer(&leg_r)?;
        let mut w_new: Vec<Option<O>> = vec![None; q.target];
        for (i, &c) in q.table.iter().enumerate() {
            if w_new[c].is_none() {
                w_new[c] = Some(if i < nw1 { self.w[i].clone() } else { other.w[i - nw1].clone() });
            }
        }
        let w: Vec<O> = w_new.into_iter().map(|o| o.unwrap()).collect();
        let ten = self.tensor(other);
        Some(Self {
            s: self.s.inject0(nw2).compose(&q)?,
            t: other.t.inject1(nw1).compose(&q)?,
            w,
            x: ten.x,
            edge_s: IndexedCoproduct::from_place_sizes(ten.edge_s.sources.table, ten.edge_s.values.compose(&q)?)?,
            edge_t: IndexedCoproduct::from_place_sizes(ten.edge_t.sources.table, ten.edge_t.values.compose(&q)?)?,
        })
    }
}

/// Operation payload bundled with [`Op`] so [`StrictOpenHypergraph<Sort, OpWithPayload>`] is 100%
/// bijective with [`OpenHypergraph`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct OpWithPayload {
    pub op: Op,
    pub payload: Vec<Fp>,
}

impl OpenHypergraph {
    /// Lossless conversion to `(FiniteFunction, IndexedCoproduct)` [`StrictOpenHypergraph`].
    pub fn to_strict_cospan(&self) -> Result<StrictOpenHypergraph<Sort, OpWithPayload>, HgError> {
        self.validate()?;
        let nw = self.wires.len();
        let s = FiniteFunction::new(self.inputs.iter().map(|&w| w as usize).collect(), nw).ok_or(HgError::Csr)?;
        let t = FiniteFunction::new(self.outputs.iter().map(|&w| w as usize).collect(), nw).ok_or(HgError::Csr)?;
        let es_sizes: Vec<usize> = self.s_offsets.windows(2).map(|w| (w[1] - w[0]) as usize).collect();
        let et_sizes: Vec<usize> = self.t_offsets.windows(2).map(|w| (w[1] - w[0]) as usize).collect();
        let es_vals = FiniteFunction::new(self.s_wires.iter().map(|&w| w as usize).collect(), nw).ok_or(HgError::Csr)?;
        let et_vals = FiniteFunction::new(self.t_wires.iter().map(|&w| w as usize).collect(), nw).ok_or(HgError::Csr)?;
        let x: Vec<OpWithPayload> = (0..self.ops.len())
            .map(|e| OpWithPayload {
                op: self.ops[e].with_at(0),
                payload: self.payload(e).to_vec(),
            })
            .collect();
        Ok(StrictOpenHypergraph {
            s,
            t,
            w: self.wires.clone(),
            x,
            edge_s: IndexedCoproduct::from_place_sizes(es_sizes, es_vals).ok_or(HgError::Csr)?,
            edge_t: IndexedCoproduct::from_place_sizes(et_sizes, et_vals).ok_or(HgError::Csr)?,
        })
    }

    /// Lossless reconstruction from [`StrictOpenHypergraph<Sort, OpWithPayload>`].
    pub fn from_strict_cospan(sc: &StrictOpenHypergraph<Sort, OpWithPayload>) -> Result<Self, HgError> {
        if !sc.validate() {
            return Err(HgError::Csr);
        }
        let mut params = Vec::new();
        let mut ops = Vec::with_capacity(sc.x.len());
        for item in &sc.x {
            let at = params.len();
            if item.payload.len() != item.op.payload_len() {
                return Err(HgError::Csr);
            }
            params.extend_from_slice(&item.payload);
            ops.push(item.op.with_at(at));
        }
        let g = Self {
            wires: sc.w.clone(),
            ops,
            s_offsets: sc.edge_s.offsets().into_iter().map(|o| o as u32).collect(),
            s_wires: sc.edge_s.values.table.iter().map(|&w| w as WireId).collect(),
            t_offsets: sc.edge_t.offsets().into_iter().map(|o| o as u32).collect(),
            t_wires: sc.edge_t.values.table.iter().map(|&w| w as WireId).collect(),
            inputs: sc.s.table.iter().map(|&w| w as WireId).collect(),
            outputs: sc.t.table.iter().map(|&w| w as WireId).collect(),
            params,
        };
        g.validate()?;
        Ok(g)
    }
}

// ============================================================================
// Complete `hexpr` Grammar (`grammar.pest`) + `Catena` `.hex` Module Parser
// ============================================================================

/// Labeled variable occurrence inside a Frobenius spider `[x^label . y]`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct LVar {
    pub name: String,
    pub label: Option<Box<Hexpr>>,
}

impl LVar {
    pub fn bare(name: impl Into<String>) -> Self {
        Self { name: name.into(), label: None }
    }
}

impl core::fmt::Display for LVar {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{}", self.name)?;
        if let Some(lbl) = &self.label {
            write!(f, "^{lbl}")?;
        }
        Ok(())
    }
}

/// Complete `hexpr` AST matching `hexpr/src/grammar.pest`:
/// `(seq ...)`, `{par ...}`, `[lhs . rhs]`, `^wire`, `_` hole, and `operation` atoms.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Hexpr {
    Atom(String),
    Hole,
    Wire(Box<Hexpr>),
    Seq(Vec<Hexpr>),
    Par(Vec<Hexpr>),
    Spider {
        lhs: Vec<LVar>,
        rhs: Vec<LVar>,
    },
}

impl core::fmt::Display for Hexpr {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Atom(s) => write!(f, "{s}"),
            Self::Hole => write!(f, "_"),
            Self::Wire(inner) => write!(f, "^{inner}"),
            Self::Seq(items) => {
                write!(f, "(")?;
                for (i, it) in items.iter().enumerate() {
                    if i > 0 {
                        write!(f, " ")?;
                    }
                    write!(f, "{it}")?;
                }
                write!(f, ")")
            }
            Self::Par(items) => {
                write!(f, "{{")?;
                for (i, it) in items.iter().enumerate() {
                    if i > 0 {
                        write!(f, " ")?;
                    }
                    write!(f, "{it}")?;
                }
                write!(f, "}}")
            }
            Self::Spider { lhs, rhs } => {
                if lhs.is_empty() && rhs.is_empty() {
                    write!(f, "[]")
                } else {
                    write!(f, "[")?;
                    for (i, v) in lhs.iter().enumerate() {
                        if i > 0 {
                            write!(f, " ")?;
                        }
                        write!(f, "{v}")?;
                    }
                    write!(f, " . ")?;
                    for (i, v) in rhs.iter().enumerate() {
                        if i > 0 {
                            write!(f, " ")?;
                        }
                        write!(f, "{v}")?;
                    }
                    write!(f, "]")
                }
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HexprError {
    Syntax(String),
    UnknownOp(String),
    UnknownSort(String),
    BoundaryMismatch,
    Io(String),
}

#[inline]
fn is_op_char(c: char) -> bool {
    c.is_ascii_alphanumeric()
        || matches!(
            c,
            '-' | '_' | '.' | '*' | '+' | '/' | '|' | '>' | '<' | ':' | '=' | '!' | '?' | '@'
        )
}

#[inline]
fn is_var_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, '-' | '_')
}

struct HexScanner<'a> {
    src: &'a str,
    pos: usize,
}

impl<'a> HexScanner<'a> {
    fn new(src: &'a str) -> Self {
        Self { src, pos: 0 }
    }

    fn peek(&self) -> Option<char> {
        self.src[self.pos..].chars().next()
    }

    fn bump(&mut self) -> Option<char> {
        let ch = self.peek()?;
        self.pos += ch.len_utf8();
        Some(ch)
    }

    fn skip_ws_and_comments(&mut self) {
        loop {
            while let Some(c) = self.peek() {
                if matches!(c, ' ' | '\t' | '\n' | '\r') {
                    self.bump();
                } else {
                    break;
                }
            }
            if self.peek() == Some('#') {
                while let Some(c) = self.bump() {
                    if c == '\n' {
                        break;
                    }
                }
            } else {
                break;
            }
        }
    }

    fn parse_node(&mut self) -> Result<Hexpr, HexprError> {
        self.skip_ws_and_comments();
        let ch = self
            .peek()
            .ok_or_else(|| HexprError::Syntax("unexpected EOF".into()))?;
        match ch {
            '(' => {
                self.bump();
                let mut items = Vec::new();
                loop {
                    self.skip_ws_and_comments();
                    match self.peek() {
                        Some(')') => {
                            self.bump();
                            return Ok(Hexpr::Seq(items));
                        }
                        None => return Err(HexprError::Syntax("unclosed `(`".into())),
                        _ => items.push(self.parse_node()?),
                    }
                }
            }
            '{' => {
                self.bump();
                let mut items = Vec::new();
                loop {
                    self.skip_ws_and_comments();
                    match self.peek() {
                        Some('}') => {
                            self.bump();
                            return Ok(Hexpr::Par(items));
                        }
                        None => return Err(HexprError::Syntax("unclosed `{`".into())),
                        _ => items.push(self.parse_node()?),
                    }
                }
            }
            '[' => self.parse_spider(),
            '^' => {
                self.bump();
                let inner = self.parse_node()?;
                Ok(Hexpr::Wire(Box::new(inner)))
            }
            _ if is_op_char(ch) => {
                let start = self.pos;
                while let Some(c) = self.peek() {
                    if is_op_char(c) {
                        self.bump();
                    } else {
                        break;
                    }
                }
                let slice = &self.src[start..self.pos];
                if slice == "_" {
                    Ok(Hexpr::Hole)
                } else {
                    Ok(Hexpr::Atom(slice.to_string()))
                }
            }
            other => Err(HexprError::Syntax(format!(
                "unexpected character `{other}` at byte {}",
                self.pos
            ))),
        }
    }

    fn parse_lvar(&mut self, allow_trailing_dot_split: bool) -> Result<LVar, HexprError> {
        let start = self.pos;
        while let Some(c) = self.peek() {
            if is_var_char(c) {
                self.bump();
            } else {
                break;
            }
        }
        if self.pos == start {
            return Err(HexprError::Syntax(format!(
                "expected spider variable at byte {}",
                self.pos
            )));
        }
        let name = self.src[start..self.pos].to_string();
        self.skip_ws_and_comments();
        let label = if self.peek() == Some('^') {
            self.bump();
            self.skip_ws_and_comments();
            // If an unspaced `[x^Field.]` occurs before the spider dot, keep the trailing `.` for the spider separator.
            if allow_trailing_dot_split
                && let Some(c) = self.peek()
                && is_op_char(c)
            {
                let lstart = self.pos;
                while let Some(nc) = self.peek() {
                    if is_op_char(nc) {
                        self.bump();
                    } else {
                        break;
                    }
                }
                let raw = &self.src[lstart..self.pos];
                if raw.len() > 1 && raw.ends_with('.') && self.peek() == Some(']') {
                    self.pos -= 1;
                    let trimmed = &self.src[lstart..self.pos];
                    let node = if trimmed == "_" {
                        Hexpr::Hole
                    } else {
                        Hexpr::Atom(trimmed.to_string())
                    };
                    Some(Box::new(node))
                } else {
                    let node = if raw == "_" {
                        Hexpr::Hole
                    } else {
                        Hexpr::Atom(raw.to_string())
                    };
                    Some(Box::new(node))
                }
            } else {
                Some(Box::new(self.parse_node()?))
            }
        } else {
            None
        };
        Ok(LVar { name, label })
    }

    fn parse_spider(&mut self) -> Result<Hexpr, HexprError> {
        let open = self.bump();
        debug_assert_eq!(open, Some('['));
        let mut lhs = Vec::new();
        let mut rhs = Vec::new();
        let mut saw_dot = false;
        loop {
            self.skip_ws_and_comments();
            match self.peek() {
                Some(']') => {
                    self.bump();
                    if !saw_dot {
                        rhs = lhs.clone();
                    }
                    return Ok(Hexpr::Spider { lhs, rhs });
                }
                Some('.') => {
                    if saw_dot {
                        return Err(HexprError::Syntax("multiple `.` in spider".into()));
                    }
                    saw_dot = true;
                    self.bump();
                }
                None => return Err(HexprError::Syntax("unclosed `[`".into())),
                _ => {
                    let v = self.parse_lvar(!saw_dot)?;
                    if saw_dot {
                        rhs.push(v);
                    } else {
                        lhs.push(v);
                    }
                }
            }
        }
    }
}

/// Parse one `Hexpr` expression (with `# ...` line comments and whitespace skipped).
pub fn parse_hexpr(src: &str) -> Result<Hexpr, HexprError> {
    let mut sc = HexScanner::new(src);
    let expr = sc.parse_node()?;
    sc.skip_ws_and_comments();
    if sc.pos != src.len() {
        return Err(HexprError::Syntax("trailing tokens".into()));
    }
    Ok(expr)
}

/// Parse zero or more top-level `Hexpr` expressions (`hexprs = { SOI ~ hexpr* ~ EOI }`).
pub fn parse_hexprs(src: &str) -> Result<Vec<Hexpr>, HexprError> {
    let mut sc = HexScanner::new(src);
    let mut out = Vec::new();
    loop {
        sc.skip_ws_and_comments();
        if sc.pos == src.len() {
            return Ok(out);
        }
        out.push(sc.parse_node()?);
    }
}

// ============================================================================
// `Catena` / `Metacat` Top-Level `.hex` Declarations (`theory`, `arr`, `def`)
// ============================================================================

/// Parsed `(arr name : domain -> codomain)` declaration inside a Catena `.hex` theory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CatenaArrowDecl {
    pub name: String,
    pub domain: Hexpr,
    pub codomain: Hexpr,
}

/// Parsed `(def theory name : domain -> codomain = body)` definition from a Catena `.hex` file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CatenaDef {
    pub theory: String,
    pub name: String,
    pub domain: Hexpr,
    pub codomain: Hexpr,
    pub body: Hexpr,
}

/// Parsed `(theory name meta { ... })` block from a Catena `.hex` file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CatenaTheory {
    pub name: String,
    pub meta: String,
    pub arrows: Vec<CatenaArrowDecl>,
}

/// Parsed multi-form Catena `.hex` source file (`theories`, `defs`, `standalone_arrows`, and raw `forms`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CatenaModule {
    pub theories: Vec<CatenaTheory>,
    pub defs: Vec<CatenaDef>,
    pub standalone_arrows: Vec<CatenaArrowDecl>,
    pub raw_forms: Vec<Hexpr>,
}

fn wrap_seq_slice(slice: &[Hexpr]) -> Hexpr {
    if slice.len() == 1 {
        slice[0].clone()
    } else {
        Hexpr::Seq(slice.to_vec())
    }
}

fn find_atom_pos(items: &[Hexpr], start: usize, needle: &str) -> Option<usize> {
    items[start..]
        .iter()
        .position(|e| matches!(e, Hexpr::Atom(s) if s == needle))
        .map(|off| start + off)
}

fn parse_arr_items(items: &[Hexpr]) -> Result<CatenaArrowDecl, HexprError> {
    if items.len() < 6 {
        return Err(HexprError::Syntax("malformed `(arr ...)` declaration".into()));
    }
    let Hexpr::Atom(name) = &items[1] else {
        return Err(HexprError::Syntax("expected arrow name after `arr`".into()));
    };
    let colon = find_atom_pos(items, 2, ":")
        .ok_or_else(|| HexprError::Syntax(format!("missing `:` in `(arr {name})`")))?;
    let arrow = find_atom_pos(items, colon + 1, "->")
        .ok_or_else(|| HexprError::Syntax(format!("missing `->` in `(arr {name})`")))?;
    if colon != 2 || colon + 1 >= arrow || arrow + 1 >= items.len() {
        return Err(HexprError::Syntax(format!("empty domain/codomain in `(arr {name})`")));
    }
    Ok(CatenaArrowDecl {
        name: name.clone(),
        domain: wrap_seq_slice(&items[colon + 1..arrow]),
        codomain: wrap_seq_slice(&items[arrow + 1..]),
    })
}

fn parse_def_items(items: &[Hexpr]) -> Result<CatenaDef, HexprError> {
    if items.len() < 8 {
        return Err(HexprError::Syntax("malformed `(def ...)` form".into()));
    }
    let (Hexpr::Atom(theory), Hexpr::Atom(name)) = (&items[1], &items[2]) else {
        return Err(HexprError::Syntax("expected `theory` and `name` after `def`".into()));
    };
    let colon = find_atom_pos(items, 3, ":")
        .ok_or_else(|| HexprError::Syntax(format!("missing `:` in `(def {theory} {name})`")))?;
    let arrow = find_atom_pos(items, colon + 1, "->")
        .ok_or_else(|| HexprError::Syntax(format!("missing `->` in `(def {theory} {name})`")))?;
    let eq_pos = find_atom_pos(items, arrow + 1, "=")
        .ok_or_else(|| HexprError::Syntax(format!("missing `=` in `(def {theory} {name})`")))?;
    if colon != 3 || colon + 1 >= arrow || arrow + 1 >= eq_pos || eq_pos + 1 >= items.len() {
        return Err(HexprError::Syntax(format!("incomplete `(def {theory} {name})`")));
    }
    Ok(CatenaDef {
        theory: theory.clone(),
        name: name.clone(),
        domain: wrap_seq_slice(&items[colon + 1..arrow]),
        codomain: wrap_seq_slice(&items[arrow + 1..eq_pos]),
        body: wrap_seq_slice(&items[eq_pos + 1..]),
    })
}

impl CatenaModule {
    /// Parse a verbatim Catena `.hex` source text containing `#` comments, `(theory ...)`,
    /// `(arr ...)`, and `(def theory name : dom -> cod = body)` forms.
    pub fn parse(src: &str) -> Result<Self, HexprError> {
        let raw_forms = parse_hexprs(src)?;
        let mut theories = Vec::new();
        let mut defs = Vec::new();
        let mut standalone_arrows = Vec::new();

        for form in &raw_forms {
            let Hexpr::Seq(items) = form else {
                continue;
            };
            let Some(Hexpr::Atom(head)) = items.first() else {
                continue;
            };
            match head.as_str() {
                "def" => defs.push(parse_def_items(items)?),
                "arr" => standalone_arrows.push(parse_arr_items(items)?),
                "theory" => {
                    if items.len() != 4 {
                        return Err(HexprError::Syntax("expected `(theory name meta { ... })`".into()));
                    }
                    let (Hexpr::Atom(name), Hexpr::Atom(meta), Hexpr::Par(decls)) =
                        (&items[1], &items[2], &items[3])
                    else {
                        return Err(HexprError::Syntax("invalid `(theory ...)` header or body".into()));
                    };
                    let mut arrows = Vec::new();
                    for d in decls {
                        let Hexpr::Seq(d_items) = d else {
                            return Err(HexprError::Syntax("expected `(arr ...)` or `(def ...)` inside theory".into()));
                        };
                        match d_items.first() {
                            Some(Hexpr::Atom(k)) if k == "arr" => arrows.push(parse_arr_items(d_items)?),
                            Some(Hexpr::Atom(k)) if k == "def" => defs.push(parse_def_items(d_items)?),
                            _ => return Err(HexprError::Syntax("unknown declaration inside `(theory ...)`".into())),
                        }
                    }
                    theories.push(CatenaTheory {
                        name: name.clone(),
                        meta: meta.clone(),
                        arrows,
                    });
                }
                _ => {}
            }
        }

        Ok(Self {
            theories,
            defs,
            standalone_arrows,
            raw_forms,
        })
    }

    /// Load and parse an arbitrary `.hex` file from disk.
    pub fn from_file(path: impl AsRef<Path>) -> Result<Self, HexprError> {
        let text = std::fs::read_to_string(path.as_ref())
            .map_err(|e| HexprError::Io(e.to_string()))?;
        Self::parse(&text)
    }

    /// Merge another parsed [`CatenaModule`] into `self` (later definitions override on lookup).
    pub fn extend(&mut self, other: Self) {
        self.theories.extend(other.theories);
        self.defs.extend(other.defs);
        self.standalone_arrows.extend(other.standalone_arrows);
        self.raw_forms.extend(other.raw_forms);
    }

    pub fn get_def(&self, name: &str) -> Option<&CatenaDef> {
        self.defs.iter().rev().find(|d| d.name == name)
    }
}

// ============================================================================
// Spider-Binding `Hexpr` Interpreter & Canonical Formatter
// ============================================================================

fn parse_sort_expr(expr: &Hexpr) -> Result<Sort, HexprError> {
    match expr {
        Hexpr::Atom(s) => match s.as_str() {
            "Field" | "Fp" | "F" | "u64" | "u32" | "bool" => Ok(Sort::Field),
            "Index" | "Idx" => Ok(Sort::Index),
            other => Err(HexprError::UnknownSort(other.to_string())),
        },
        Hexpr::Seq(items) => match items.as_slice() {
            [Hexpr::Atom(ty), Hexpr::Atom(val_kw)] if val_kw == "val" => match ty.as_str() {
                "u64" | "u32" | "bool" | "Field" | "Fp" => Ok(Sort::Field),
                "Index" | "Idx" => Ok(Sort::Index),
                other => Err(HexprError::UnknownSort(other.to_string())),
            },
            _ => Err(HexprError::UnknownSort(expr.to_string())),
        },
        _ => Err(HexprError::UnknownSort(expr.to_string())),
    }
}

/// Generic signature-guided `Hexpr` interpreter into [`StrictOpenHypergraph<O, A>`].
pub fn interpret_hexpr_with<O, A>(
    expr: &Hexpr,
    default_sort: O,
    mut parse_label: impl FnMut(&Hexpr) -> Result<O, HexprError>,
    mut resolve_op: impl FnMut(&str) -> Result<Vec<(A, Vec<O>, Vec<O>)>, HexprError>,
) -> Result<StrictOpenHypergraph<O, A>, HexprError>
where
    O: Clone + PartialEq,
    A: Clone,
{
    struct Arena<O, A> {
        sorts: Vec<Option<O>>,
        parent: Vec<usize>,
        named: HashMap<String, usize>,
        edges: Vec<(A, Vec<usize>, Vec<usize>)>,
    }
    impl<O: Clone + PartialEq, A> Arena<O, A> {
        fn fresh(&mut self, sort: Option<O>) -> usize {
            let id = self.sorts.len();
            self.sorts.push(sort);
            self.parent.push(id);
            id
        }
        fn find(&mut self, mut x: usize) -> usize {
            while self.parent[x] != x {
                self.parent[x] = self.parent[self.parent[x]];
                x = self.parent[x];
            }
            x
        }
        fn unify(&mut self, a: usize, b: usize) -> Result<(), HexprError> {
            let (ra, rb) = (self.find(a), self.find(b));
            if ra == rb {
                return Ok(());
            }
            let merged = match (&self.sorts[ra], &self.sorts[rb]) {
                (Some(sa), Some(sb)) if sa != sb => return Err(HexprError::BoundaryMismatch),
                (Some(sa), _) => Some(sa.clone()),
                (None, sb) => sb.clone(),
            };
            let keep = ra.min(rb);
            let drop = ra.max(rb);
            self.parent[drop] = keep;
            self.sorts[keep] = merged;
            Ok(())
        }
        fn get_var(&mut self, name: &str, sort: Option<O>) -> Result<usize, HexprError> {
            if let Some(&w) = self.named.get(name) {
                let rw = self.find(w);
                if let Some(s) = sort {
                    match &self.sorts[rw] {
                        Some(existing) if *existing != s => return Err(HexprError::BoundaryMismatch),
                        None => self.sorts[rw] = Some(s),
                        _ => {}
                    }
                }
                Ok(rw)
            } else {
                let w = self.fresh(sort);
                self.named.insert(name.to_string(), w);
                Ok(w)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_node<O: Clone + PartialEq, A: Clone>(
        a: &mut Arena<O, A>,
        e: &Hexpr,
        parse_label: &mut impl FnMut(&Hexpr) -> Result<O, HexprError>,
        resolve_op: &mut impl FnMut(&str) -> Result<Vec<(A, Vec<O>, Vec<O>)>, HexprError>,
    ) -> Result<(Vec<usize>, Vec<usize>), HexprError> {
        match e {
            Hexpr::Hole => {
                let w = a.fresh(None);
                Ok((vec![w], vec![w]))
            }
            Hexpr::Wire(lbl) => {
                let s = parse_label(lbl)?;
                let w = a.fresh(Some(s));
                Ok((vec![w], vec![w]))
            }
            Hexpr::Spider { lhs, rhs } => {
                let mut ins = Vec::with_capacity(lhs.len());
                for lv in lhs {
                    let s = lv.label.as_deref().map(&mut *parse_label).transpose()?;
                    ins.push(a.get_var(&lv.name, s)?);
                }
                let mut outs = Vec::with_capacity(rhs.len());
                for lv in rhs {
                    let s = lv.label.as_deref().map(&mut *parse_label).transpose()?;
                    outs.push(a.get_var(&lv.name, s)?);
                }
                Ok((ins, outs))
            }
            Hexpr::Par(items) => {
                let mut ins = Vec::new();
                let mut outs = Vec::new();
                for it in items {
                    let (i, o) = eval_node(a, it, parse_label, resolve_op)?;
                    ins.extend(i);
                    outs.extend(o);
                }
                Ok((ins, outs))
            }
            Hexpr::Seq(items) => {
                if items.is_empty() {
                    return Ok((Vec::new(), Vec::new()));
                }
                let (first_in, mut cur_out) = eval_node(a, &items[0], parse_label, resolve_op)?;
                for it in &items[1..] {
                    let (nxt_in, nxt_out) = eval_node(a, it, parse_label, resolve_op)?;
                    if cur_out.len() != nxt_in.len() {
                        return Err(HexprError::BoundaryMismatch);
                    }
                    for (u, v) in cur_out.into_iter().zip(nxt_in) {
                        a.unify(u, v)?;
                    }
                    cur_out = nxt_out;
                }
                Ok((first_in, cur_out))
            }
            Hexpr::Atom(name) => {
                let steps = resolve_op(name)?;
                if steps.is_empty() {
                    return Ok((Vec::new(), Vec::new()));
                }
                let mut first_in = Vec::new();
                let mut prev_out = Vec::new();
                for (idx, (op_label, src_sorts, tgt_sorts)) in steps.into_iter().enumerate() {
                    let srcs: Vec<usize> = src_sorts.into_iter().map(|s| a.fresh(Some(s))).collect();
                    let tgts: Vec<usize> = tgt_sorts.into_iter().map(|s| a.fresh(Some(s))).collect();
                    if idx == 0 {
                        first_in = srcs.clone();
                    } else {
                        if prev_out.len() != srcs.len() {
                            return Err(HexprError::BoundaryMismatch);
                        }
                        for (u, v) in prev_out.into_iter().zip(&srcs) {
                            a.unify(u, *v)?;
                        }
                    }
                    prev_out = tgts.clone();
                    a.edges.push((op_label, srcs, tgts));
                }
                Ok((first_in, prev_out))
            }
        }
    }

    let mut arena = Arena {
        sorts: Vec::new(),
        parent: Vec::new(),
        named: HashMap::new(),
        edges: Vec::new(),
    };
    let (ins, outs) = eval_node(&mut arena, expr, &mut parse_label, &mut resolve_op)?;

    let mut used = vec![false; arena.sorts.len()];
    for &w in ins.iter().chain(&outs) {
        let r = arena.find(w);
        used[r] = true;
    }
    let mut raw_edges = std::mem::take(&mut arena.edges);
    for (_, es, et) in &mut raw_edges {
        for w in es.iter_mut().chain(et.iter_mut()) {
            *w = arena.find(*w);
            used[*w] = true;
        }
    }
    let mut remap = vec![usize::MAX; arena.sorts.len()];
    let mut w_sorts = Vec::new();
    for (i, &u) in used.iter().enumerate() {
        if u {
            remap[i] = w_sorts.len();
            w_sorts.push(arena.sorts[i].clone().unwrap_or_else(|| default_sort.clone()));
        }
    }
    let nw = w_sorts.len();
    let s = FiniteFunction::new(ins.into_iter().map(|w| remap[arena.find(w)]).collect(), nw).unwrap();
    let t = FiniteFunction::new(outs.into_iter().map(|w| remap[arena.find(w)]).collect(), nw).unwrap();
    let mut x = Vec::with_capacity(raw_edges.len());
    let mut es_sizes = Vec::with_capacity(raw_edges.len());
    let mut es_vals = Vec::new();
    let mut et_sizes = Vec::with_capacity(raw_edges.len());
    let mut et_vals = Vec::new();
    for (op, es, et) in raw_edges {
        x.push(op);
        es_sizes.push(es.len());
        es_vals.extend(es.into_iter().map(|w| remap[w]));
        et_sizes.push(et.len());
        et_vals.extend(et.into_iter().map(|w| remap[w]));
    }
    Ok(StrictOpenHypergraph {
        s,
        t,
        w: w_sorts,
        x,
        edge_s: IndexedCoproduct::from_place_sizes(es_sizes, FiniteFunction::new(es_vals, nw).unwrap()).unwrap(),
        edge_t: IndexedCoproduct::from_place_sizes(et_sizes, FiniteFunction::new(et_vals, nw).unwrap()).unwrap(),
    })
}

fn parse_u64_const_token(s: &str) -> Option<u64> {
    if let Some(hex) = s.strip_prefix("const.u64.0x").or_else(|| s.strip_prefix("const.u32.0x")) {
        u64::from_str_radix(hex, 16).ok()
    } else if let Some(dec) = s.strip_prefix("const:") {
        dec.parse::<u64>().ok()
    } else {
        None
    }
}

/// Interpret a parsed [`Hexpr`] into [`StrictOpenHypergraph<Sort, OpWithPayload>`].
///
/// Supports both `hexpr` algebraic atoms (`add`, `mul`, `sub`, `neg`, `const:<u64>`, `scale:<u64>`)
/// and Catena scalar atoms (`stdlib.models.memory.u64.{add,sub,mul}`, `const.u64.0x...`,
/// `const.u32.0x...`, `unit.intro`, `unit.elim`).
pub fn interpret_hexpr(expr: &Hexpr) -> Result<StrictOpenHypergraph<Sort, OpWithPayload>, HexprError> {
    interpret_hexpr_with(expr, Sort::Field, parse_sort_expr, |s| match s {
        "unit.intro" | "unit.elim" => Ok(Vec::new()),
        "add" | "stdlib.models.memory.u64.add" | "stdlib.models.memory.u32.add" => Ok(vec![(
            OpWithPayload { op: Op::Add, payload: vec![] },
            vec![Sort::Field, Sort::Field],
            vec![Sort::Field],
        )]),
        "mul" | "stdlib.models.memory.u64.mul" | "stdlib.models.memory.u32.mul" => Ok(vec![(
            OpWithPayload { op: Op::Mul, payload: vec![] },
            vec![Sort::Field, Sort::Field],
            vec![Sort::Field],
        )]),
        "sub" | "stdlib.models.memory.u64.sub" | "stdlib.models.memory.u32.sub" => {
            // `u0 - u1` = `(id (x) Scale(-1)) ; Add`: wait, `interpret_hexpr_with` chains steps sequentially!
            // Wait: `sub` has 2 inputs `(u0, u1) -> v`, whereas sequential steps compose `step0 ; step1`!
            // Handle `sub` cleanly below via direct arena or Wait: let's check!
            Err(HexprError::UnknownOp("__sub__".into()))
        }
        "neg" => Ok(vec![(
            OpWithPayload { op: Op::Scale(Fp::ZERO - Fp::ONE), payload: vec![] },
            vec![Sort::Field],
            vec![Sort::Field],
        )]),
        other => {
            if let Some(c) = parse_u64_const_token(other) {
                Ok(vec![(
                    OpWithPayload { op: Op::Const(Fp::new(c)), payload: vec![] },
                    vec![],
                    vec![Sort::Field],
                )])
            } else if let Some(val_s) = other.strip_prefix("scale:") {
                let c: u64 = val_s.parse().map_err(|_| HexprError::UnknownOp(other.into()))?;
                Ok(vec![(
                    OpWithPayload { op: Op::Scale(Fp::new(c)), payload: vec![] },
                    vec![Sort::Field],
                    vec![Sort::Field],
                )])
            } else {
                Err(HexprError::UnknownOp(other.into()))
            }
        }
    })
    .or_else(|err| {
        if err == HexprError::UnknownOp("__sub__".into()) {
            let desugared = desugar_sub_hexpr(expr);
            interpret_hexpr(&desugared)
        } else {
            Err(err)
        }
    })
}

fn desugar_sub_hexpr(e: &Hexpr) -> Hexpr {
    match e {
        Hexpr::Atom(s)
            if matches!(
                s.as_str(),
                "sub" | "stdlib.models.memory.u64.sub" | "stdlib.models.memory.u32.sub"
            ) =>
        {
            // `( { _ neg } add )` : `(u0, u1) -> (u0, -u1) -> u0 - u1`!
            Hexpr::Seq(vec![
                Hexpr::Par(vec![Hexpr::Hole, Hexpr::Atom("neg".into())]),
                Hexpr::Atom("add".into()),
            ])
        }
        Hexpr::Wire(inner) => Hexpr::Wire(Box::new(desugar_sub_hexpr(inner))),
        Hexpr::Seq(xs) => Hexpr::Seq(xs.iter().map(desugar_sub_hexpr).collect()),
        Hexpr::Par(xs) => Hexpr::Par(xs.iter().map(desugar_sub_hexpr).collect()),
        Hexpr::Spider { lhs, rhs } => Hexpr::Spider {
            lhs: lhs
                .iter()
                .map(|v| LVar {
                    name: v.name.clone(),
                    label: v.label.as_deref().map(|l| Box::new(desugar_sub_hexpr(l))),
                })
                .collect(),
            rhs: rhs
                .iter()
                .map(|v| LVar {
                    name: v.name.clone(),
                    label: v.label.as_deref().map(|l| Box::new(desugar_sub_hexpr(l))),
                })
                .collect(),
        },
        Hexpr::Hole | Hexpr::Atom(_) => e.clone(),
    }
}

/// Format a [`StrictOpenHypergraph<Sort, OpWithPayload>`] into canonical imperative `Hexpr` syntax.
pub fn format_hexpr(g: &StrictOpenHypergraph<Sort, OpWithPayload>) -> Result<String, HexprError> {
    if !g.validate() {
        return Err(HexprError::BoundaryMismatch);
    }
    let sort_tag = |s: Sort| match s {
        Sort::Field => "^Field",
        Sort::Index => "^Index",
    };
    let mut declared = vec![false; g.w.len()];
    let mut fmt_wire = |w: usize| -> String {
        if !std::mem::replace(&mut declared[w], true) {
            format!("w{w}{}", sort_tag(g.w[w]))
        } else {
            format!("w{w}")
        }
    };
    let ins_str = g.s.table.iter().map(|&w| fmt_wire(w)).collect::<Vec<_>>().join(" ");
    let (s_off, t_off) = (g.edge_s.offsets(), g.edge_t.offsets());
    let mut edge_blocks = Vec::with_capacity(g.x.len());
    for e in 0..g.x.len() {
        let atom = match g.x[e].op {
            Op::Add => "add".to_string(),
            Op::Mul => "mul".to_string(),
            Op::Const(c) => format!("const:{}", c.value()),
            Op::Scale(c) => format!("scale:{}", c.value()),
            _ => return Err(HexprError::UnknownOp("non-algebraic op".into())),
        };
        let srcs = g.edge_s.values.table[s_off[e]..s_off[e + 1]]
            .iter()
            .map(|&w| fmt_wire(w))
            .collect::<Vec<_>>()
            .join(" ");
        let tgts = g.edge_t.values.table[t_off[e]..t_off[e + 1]]
            .iter()
            .map(|&w| fmt_wire(w))
            .collect::<Vec<_>>()
            .join(" ");
        edge_blocks.push(format!("([. {srcs}] {atom} [{tgts} .])"));
    }
    let outs_str = g.t.table.iter().map(|&w| fmt_wire(w)).collect::<Vec<_>>().join(" ");
    if edge_blocks.is_empty() {
        Ok(format!("([{ins_str} .] [. {outs_str}])"))
    } else {
        Ok(format!("([{ins_str} .] {{ {} }} [. {outs_str}])", edge_blocks.join(" ")))
    }
}

impl OpenHypergraph {
    /// Export this CSR [`OpenHypergraph`] directly as an imperative `Hexpr` string.
    pub fn to_hexpr_string(&self) -> Result<String, HexprError> {
        let strict = self.to_strict_cospan().map_err(|_| HexprError::BoundaryMismatch)?;
        format_hexpr(&strict)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn imperative_hexpr_parses_prints_and_evaluates_on_open_hypergraph() {
        let src = "([a^Field b^Field .] { ([. a b] add [acc .]) ([. a acc] mul [result .]) } [. result])";
        let ast = parse_hexpr(src).unwrap();
        let strict = interpret_hexpr(&ast).unwrap();
        assert!(strict.validate());
        let hg = OpenHypergraph::from_strict_cospan(&strict).unwrap();
        assert_eq!(hg.eval(&[Fp::new(3), Fp::new(4)]).unwrap(), vec![Fp::new(21)]);
        let strict_rt = hg.to_strict_cospan().unwrap();
        assert_eq!(strict_rt, strict);

        let printed = hg.to_hexpr_string().unwrap();
        let reparsed = OpenHypergraph::from_strict_cospan(&interpret_hexpr(&parse_hexpr(&printed).unwrap()).unwrap()).unwrap();
        assert_eq!(reparsed.eval(&[Fp::new(9), Fp::new(5)]).unwrap(), vec![Fp::new(126)]);
    }

    #[test]
    fn catena_comments_dotted_ops_holes_theories_and_defs_parse_verbatim() {
        // Verbatim Catena `.hex` snippet exercising `#` comments at byte 0, `(theory ...)`, `(arr ...)`,
        // `(def program ...)`, `*.elim`, `*.intro`, `const.u64.0x...`, `[tid j.]`, `[.]`, `_` holes, and `!closure`.
        let src = r#"# Header comment on byte 0
(theory type nat {
  (arr master.left : 0 -> 1)
  (arr master.right : 0 -> 1)
})
(def program stdlib.qwen35.tile.a-k : {(u64 val) (u64 val) (u64 val)} -> (u64 val) =
 ([tid k j.]
  # inline comment inside definition body
  ({[.k] [.j]} stdlib.models.memory.u64.add [result.])
  [.result]
 ))
(def program closure.demo : (u64 val) -> (u64 val) =
 ([offset.]
  ([.] const.u64.0x0000000000000005 [five.])
  ({{_} (name.helper lift)} evaluate {_})
  ({[.offset] [.five]} stdlib.models.memory.u64.sub [out.])
  [.out]
 ))
"#;
        let module = CatenaModule::parse(src).unwrap();
        assert_eq!(module.theories.len(), 1);
        assert_eq!(module.theories[0].name, "type");
        assert_eq!(module.theories[0].arrows.len(), 2);
        assert_eq!(module.defs.len(), 2);
        assert_eq!(module.defs[0].name, "stdlib.qwen35.tile.a-k");

        // `a-k` body (`tid` unused, returns `k + j`) interprets directly via `interpret_hexpr` too:
        let ak_strict = interpret_hexpr(&module.defs[0].body).unwrap();
        let ak_hg = OpenHypergraph::from_strict_cospan(&ak_strict).unwrap();
        assert_eq!(ak_hg.eval(&[Fp::new(31), Fp::new(100), Fp::new(7)]).unwrap(), vec![Fp::new(107)]);
    }
}
