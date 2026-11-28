//! Strict `(FiniteFunction, IndexedCoproduct)` Open Hypergraph Cospans & `HExpr` S-Expression
//! Parser/Printer (`open-hypergraphs` + `hexpr` compatible, zero external crate dependencies).
//!
//! ### Components
//! 1. [`FiniteFunction`]: morphisms `A -> B` in **FinSet** (`table: Vec<usize>, target: usize`)
//!    equipped with sequential composition (`compose`), coproduct/tensor (`tensor`), injections
//!    (`inject0`, `inject1`), transpose permutation, and connected-components `coequalizer`.
//! 2. [`IndexedCoproduct`]: segmented finite functions (`sources.target == sum(sources) + 1`),
//!    matching `open_hypergraphs::indexed_coproduct::IndexedCoproduct`.
//! 3. [`StrictOpenHypergraph<O, A>`]: strict cospan `I -> W <- O_out` (`s`, `t`, `h.s`, `h.t`,
//!    `h.w`, `h.x`), with lossless `O(W + E)` conversion to/from [`crate::OpenHypergraph`] plus
//!    Kahn topological layering (`layered_operations` / `parallel_ssa`).
//! 4. [`HExpr`] parser & interpreter (`parse_hexpr`, `interpret_hexpr`, `format_hexpr`):
//!    supports `(seq ...)`, `{par ...}`, Frobenius spider brackets `[x y . z w]` (`[x]` identity,
//!    `[x . x x]` split/copy, `[x x . x]` join, `[x.]` discard, `[.x]` summon), and `^Sort`
//!    wire annotations!

use std::collections::HashMap;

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

/// Strict Cospan Open Hypergraph `I -> W <- O_out` over wire sorts `O` and hyperedge labels `A`,
/// matching `open_hypergraphs::strict::OpenHypergraph`.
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

    /// Kahn topological layering (`open_hypergraphs::strict::layer::layered_operations` + `unvisited` flags).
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
// `HExpr` S-Expression Parser, Spider-Binding Interpreter & Pretty-Printer
// ============================================================================

/// Parsed `HExpr` AST (`hexpr` crate grammar: `(seq)`, `{par}`, `[lhs . rhs]`, `^Sort`, atoms).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HExpr {
    Atom(String),
    IdentityObj(Sort),
    Seq(Vec<HExpr>),
    Par(Vec<HExpr>),
    Spider {
        lhs: Vec<(String, Option<Sort>)>,
        rhs: Vec<(String, Option<Sort>)>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HExprError {
    Syntax(String),
    UnknownOp(String),
    UnknownSort(String),
    BoundaryMismatch,
}

fn parse_sort_name(s: &str) -> Result<Sort, HExprError> {
    match s {
        "Field" | "Fp" | "F" => Ok(Sort::Field),
        "Index" | "Idx" => Ok(Sort::Index),
        other => Err(HExprError::UnknownSort(other.to_string())),
    }
}

fn parse_var_annot(tok: &str) -> Result<(String, Option<Sort>), HExprError> {
    if let Some((name, sort_s)) = tok.split_once('^') {
        Ok((name.to_string(), Some(parse_sort_name(sort_s)?)))
    } else {
        Ok((tok.to_string(), None))
    }
}

fn tokenize_hexpr(src: &str) -> Vec<String> {
    let mut toks = Vec::new();
    let mut cur = String::new();
    let flush = |cur: &mut String, toks: &mut Vec<String>| {
        if !cur.is_empty() {
            toks.push(std::mem::take(cur));
        }
    };
    for ch in src.chars() {
        if ch.is_whitespace() {
            flush(&mut cur, &mut toks);
        } else if matches!(ch, '(' | ')' | '{' | '}' | '[' | ']' | '.') {
            flush(&mut cur, &mut toks);
            toks.push(ch.to_string());
        } else {
            cur.push(ch);
        }
    }
    flush(&mut cur, &mut toks);
    toks
}

fn parse_one(toks: &[String], pos: &mut usize) -> Result<HExpr, HExprError> {
    let tok = toks.get(*pos).ok_or_else(|| HExprError::Syntax("unexpected EOF".into()))?;
    *pos += 1;
    match tok.as_str() {
        "(" => {
            let mut items = Vec::new();
            while toks.get(*pos).map(String::as_str) != Some(")") {
                items.push(parse_one(toks, pos)?);
            }
            *pos += 1;
            Ok(HExpr::Seq(items))
        }
        "{" => {
            let mut items = Vec::new();
            while toks.get(*pos).map(String::as_str) != Some("}") {
                items.push(parse_one(toks, pos)?);
            }
            *pos += 1;
            Ok(HExpr::Par(items))
        }
        "[" => {
            let mut before_dot = Vec::new();
            let mut after_dot = Vec::new();
            let mut saw_dot = false;
            while let Some(t) = toks.get(*pos) {
                if t == "]" {
                    *pos += 1;
                    let (lhs, rhs) = if saw_dot {
                        (before_dot, after_dot)
                    } else {
                        (before_dot.clone(), before_dot)
                    };
                    return Ok(HExpr::Spider { lhs, rhs });
                } else if t == "." {
                    if saw_dot {
                        return Err(HExprError::Syntax("multiple dots in spider".into()));
                    }
                    saw_dot = true;
                    *pos += 1;
                } else {
                    let parsed = parse_var_annot(t)?;
                    if saw_dot {
                        after_dot.push(parsed);
                    } else {
                        before_dot.push(parsed);
                    }
                    *pos += 1;
                }
            }
            Err(HExprError::Syntax("unclosed `[`".into()))
        }
        s if s.starts_with('^') => Ok(HExpr::IdentityObj(parse_sort_name(&s[1..])?)),
        ")" | "}" | "]" | "." => Err(HExprError::Syntax(format!("unexpected `{tok}`"))),
        atom => Ok(HExpr::Atom(atom.to_string())),
    }
}

/// Parse an `HExpr` string (`([a b.] { ([.a b] add [acc.]) ([.a acc] mul [res.]) } [.res])`).
pub fn parse_hexpr(src: &str) -> Result<HExpr, HExprError> {
    let toks = tokenize_hexpr(src);
    let mut pos = 0;
    let expr = parse_one(&toks, &mut pos)?;
    if pos != toks.len() {
        return Err(HExprError::Syntax("trailing tokens".into()));
    }
    Ok(expr)
}

/// Interpret a parsed [`HExpr`] into a strict cospan [`StrictOpenHypergraph<Sort, OpWithPayload>`]
/// (and via [`OpenHypergraph::from_strict_cospan`] into a CSR [`OpenHypergraph`]).
///
/// Supports atoms `add`, `mul`, `sub`, `const:<u64>`, `scale:<u64>`, sequential `( ... )`,
/// parallel `{ ... }`, global Frobenius spider brackets `[x y . z w]`, and `^Field`/`^Index`.
pub fn interpret_hexpr(expr: &HExpr) -> Result<StrictOpenHypergraph<Sort, OpWithPayload>, HExprError> {
    struct Arena {
        sorts: Vec<Sort>,
        parent: Vec<usize>,
        named: HashMap<String, usize>,
        edges: Vec<(OpWithPayload, Vec<usize>, Vec<usize>)>,
    }
    impl Arena {
        fn fresh(&mut self, sort: Sort) -> usize {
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
        fn unify(&mut self, a: usize, b: usize) -> Result<(), HExprError> {
            let (ra, rb) = (self.find(a), self.find(b));
            if self.sorts[ra] != self.sorts[rb] {
                return Err(HExprError::BoundaryMismatch);
            }
            if ra != rb {
                self.parent[ra.max(rb)] = ra.min(rb);
            }
            Ok(())
        }
        fn get_var(&mut self, name: &str, sort: Option<Sort>) -> Result<usize, HExprError> {
            if let Some(&w) = self.named.get(name) {
                let rw = self.find(w);
                if let Some(s) = sort
                    && self.sorts[rw] != s
                {
                    return Err(HExprError::BoundaryMismatch);
                }
                Ok(rw)
            } else {
                let w = self.fresh(sort.unwrap_or(Sort::Field));
                self.named.insert(name.to_string(), w);
                Ok(w)
            }
        }
    }

    fn eval_ast(a: &mut Arena, e: &HExpr) -> Result<(Vec<usize>, Vec<usize>), HExprError> {
        match e {
            HExpr::IdentityObj(s) => {
                let w = a.fresh(*s);
                Ok((vec![w], vec![w]))
            }
            HExpr::Spider { lhs, rhs } => {
                let mut ins = Vec::with_capacity(lhs.len());
                for (n, s) in lhs {
                    ins.push(a.get_var(n, *s)?);
                }
                let mut outs = Vec::with_capacity(rhs.len());
                for (n, s) in rhs {
                    outs.push(a.get_var(n, *s)?);
                }
                Ok((ins, outs))
            }
            HExpr::Par(items) => {
                let mut ins = Vec::new();
                let mut outs = Vec::new();
                for it in items {
                    let (i, o) = eval_ast(a, it)?;
                    ins.extend(i);
                    outs.extend(o);
                }
                Ok((ins, outs))
            }
            HExpr::Seq(items) => {
                if items.is_empty() {
                    return Ok((Vec::new(), Vec::new()));
                }
                let (first_in, mut cur_out) = eval_ast(a, &items[0])?;
                for it in &items[1..] {
                    let (nxt_in, nxt_out) = eval_ast(a, it)?;
                    if cur_out.len() != nxt_in.len() {
                        return Err(HExprError::BoundaryMismatch);
                    }
                    for (u, v) in cur_out.into_iter().zip(nxt_in) {
                        a.unify(u, v)?;
                    }
                    cur_out = nxt_out;
                }
                Ok((first_in, cur_out))
            }
            HExpr::Atom(s) => match s.as_str() {
                "add" => {
                    let (u0, u1, v) = (a.fresh(Sort::Field), a.fresh(Sort::Field), a.fresh(Sort::Field));
                    a.edges.push((OpWithPayload { op: Op::Add, payload: vec![] }, vec![u0, u1], vec![v]));
                    Ok((vec![u0, u1], vec![v]))
                }
                "mul" => {
                    let (u0, u1, v) = (a.fresh(Sort::Field), a.fresh(Sort::Field), a.fresh(Sort::Field));
                    a.edges.push((OpWithPayload { op: Op::Mul, payload: vec![] }, vec![u0, u1], vec![v]));
                    Ok((vec![u0, u1], vec![v]))
                }
                "sub" => {
                    let (u0, u1, neg_w, v) = (
                        a.fresh(Sort::Field),
                        a.fresh(Sort::Field),
                        a.fresh(Sort::Field),
                        a.fresh(Sort::Field),
                    );
                    let neg_one = Fp::ZERO - Fp::ONE;
                    a.edges.push((OpWithPayload { op: Op::Scale(neg_one), payload: vec![] }, vec![u1], vec![neg_w]));
                    a.edges.push((OpWithPayload { op: Op::Add, payload: vec![] }, vec![u0, neg_w], vec![v]));
                    Ok((vec![u0, u1], vec![v]))
                }
                "neg" => {
                    let (u, v) = (a.fresh(Sort::Field), a.fresh(Sort::Field));
                    a.edges.push((OpWithPayload { op: Op::Scale(Fp::ZERO - Fp::ONE), payload: vec![] }, vec![u], vec![v]));
                    Ok((vec![u], vec![v]))
                }
                other => {
                    if let Some(val_s) = other.strip_prefix("const:") {
                        let c: u64 = val_s.parse().map_err(|_| HExprError::UnknownOp(other.into()))?;
                        let v = a.fresh(Sort::Field);
                        a.edges.push((OpWithPayload { op: Op::Const(Fp::new(c)), payload: vec![] }, vec![], vec![v]));
                        Ok((vec![], vec![v]))
                    } else if let Some(val_s) = other.strip_prefix("scale:") {
                        let c: u64 = val_s.parse().map_err(|_| HExprError::UnknownOp(other.into()))?;
                        let (u, v) = (a.fresh(Sort::Field), a.fresh(Sort::Field));
                        a.edges.push((OpWithPayload { op: Op::Scale(Fp::new(c)), payload: vec![] }, vec![u], vec![v]));
                        Ok((vec![u], vec![v]))
                    } else {
                        Err(HExprError::UnknownOp(other.into()))
                    }
                }
            },
        }
    }

    let mut arena = Arena {
        sorts: Vec::new(),
        parent: Vec::new(),
        named: HashMap::new(),
        edges: Vec::new(),
    };
    let (ins, outs) = eval_ast(&mut arena, expr)?;

    // Quotient keep only live/referenced union-find representatives:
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
            w_sorts.push(arena.sorts[i]);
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

/// Format a [`StrictOpenHypergraph<Sort, OpWithPayload>`] into canonical imperative `HExpr` syntax
/// (`([w0^Field .] { ([. w0 w1] add [w2 .]) ... } [. w2])`).
pub fn format_hexpr(g: &StrictOpenHypergraph<Sort, OpWithPayload>) -> Result<String, HExprError> {
    if !g.validate() {
        return Err(HExprError::BoundaryMismatch);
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
            _ => return Err(HExprError::UnknownOp("non-algebraic op".into())),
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
    /// Export this CSR [`OpenHypergraph`] directly as an imperative `HExpr` string.
    pub fn to_hexpr_string(&self) -> Result<String, HExprError> {
        let strict = self.to_strict_cospan().map_err(|_| HExprError::BoundaryMismatch)?;
        format_hexpr(&strict)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn imperative_hexpr_parses_prints_and_evaluates_on_open_hypergraph() {
        // Exact imperative `HExpr` from `hexpr/README.md`: `result = a * (a + b)`!
        let src = "([a^Field b^Field .] { ([. a b] add [acc .]) ([. a acc] mul [result .]) } [. result])";
        let ast = parse_hexpr(src).unwrap();
        let strict = interpret_hexpr(&ast).unwrap();
        assert!(strict.validate());
        let hg = OpenHypergraph::from_strict_cospan(&strict).unwrap();
        assert_eq!(hg.eval(&[Fp::new(3), Fp::new(4)]).unwrap(), vec![Fp::new(21)]);
        let strict_rt = hg.to_strict_cospan().unwrap();
        assert_eq!(strict_rt, strict);
        // Round-trip `to_hexpr_string` -> `parse_hexpr` -> `interpret_hexpr`:
        let printed = hg.to_hexpr_string().unwrap();
        let reparsed = interpret_hexpr(&parse_hexpr(&printed).unwrap()).unwrap();
        let hg2 = OpenHypergraph::from_strict_cospan(&reparsed).unwrap();
        assert_eq!(hg2.eval(&[Fp::new(3), Fp::new(4)]).unwrap(), vec![Fp::new(21)]);
    }
}
