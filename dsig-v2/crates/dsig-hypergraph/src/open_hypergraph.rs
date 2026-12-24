//! Open hypergraphs as flat CSR arrays (Wilson and Zanasi, *Data-Parallel Algorithms for String
//! Diagrams*).
//!
//! A morphism `A -> B` of the free symmetric monoidal category on the operations [`Op`] is a
//! hypergraph `H` (wires labelled by [`Sort`], hyperedges labelled by operations) together with
//! a cospan `A -> H <- B` given by the boundary maps `inputs` and `outputs`. Everything is stored
//! in flat arrays indexed by integers:
//!
//! * `wires[w]`: the sort of wire `w` (the set `W` with its labelling);
//! * `ops[e]`: the operation of hyperedge `e` (the set `E` with its labelling);
//! * `s_wires[s_offsets[e]..s_offsets[e + 1]]`: the ordered source wires of `e`, and likewise
//!   `t_offsets`/`t_wires` for targets;
//! * `inputs`, `outputs`: the legs of the cospan;
//! * `params`: one arena for constant payloads (matrices, tables); an operation refers to its
//!   payload by offset, so no operation holds a pointer.
//!
//! Tensor is concatenation with offset shifts. Composition is the pushout of the shared
//! boundary: a union-find over `W_f + W_g` identifying `f.outputs[i]` with `g.inputs[i]`, then a
//! relabelling of every array through the quotient. Layering assigns each hyperedge
//! `1 + max(level of its sources)`; the edges of one layer are independent, so evaluation runs
//! layer by layer with each layer data-parallel.
//!
//! A hypergraph is *functional* (it denotes a function `F^inputs -> F^outputs`) when it is acyclic
//! and every wire has exactly one driver: one producing hyperedge, or one occurrence in
//! `inputs`. Evaluation, layering, partial evaluation and the optic functor require it.

use std::collections::HashMap;

use dsig_field::{Ext5, Fp, par};

use crate::scalar::Scalar;

pub mod loader;

pub type WireId = u32;
pub type EdgeId = u32;

const NONE: u32 = u32::MAX;

/// Hash-consing table: `(op, payload, sources)` to targets.
type ConsTable = HashMap<(Op, Vec<Fp>, Vec<WireId>), Vec<WireId>>;

/// Wire labels. `Index` wires carry table addresses: `Index` inputs receive no initial tangent in
/// [`crate::jvp`] and zero cotangent in `to_optic`, while `Lookup` cuts tangents and cotangents
/// (`GateIndex` propagates its `Field` gate's tangent onto its gated `Index` target until consumed
/// by `Lookup`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Sort {
    Field,
    Index,
}

/// The generating operations. Every operation except `Lookup` is a polynomial of degree at most
/// two in its sources ([`Op::for_each_term`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Op {
    /// `[] -> [c]`.
    Const(Fp),
    /// `[x, y] -> [x + y]`.
    Add,
    /// `[x] -> [c x]`.
    Scale(Fp),
    /// `[x, y] -> [x y]`.
    Mul,
    /// `x (cols) -> M x (rows)` for the public row-major matrix `params[at..at + rows cols]`.
    MatVec { rows: u32, cols: u32, at: u32 },
    /// `[M (rows cols, row-major), v] -> M v`, or `M^T v` when `transpose`.
    VarMatVec { rows: u32, cols: u32, transpose: bool },
    /// `[a (rows), b (cols)] -> a b^T (row-major)`.
    Outer { rows: u32, cols: u32 },
    /// `[S (d d, row-major), u (d), k (d)] -> alpha S + u k^T`.
    RankOneUpdate { d: u32, alpha: Fp },
    /// `[i] -> [table[i]]` for the public table `params[at..at + len]`; `i` is an `Index` wire.
    Lookup { len: u32, at: u32 },
    /// `[act (Field), idx (Index)] -> [act * idx (Index)]`: gates a `Lookup` address under a
    /// `Gamma` arm's `{0, 1}` activity wire so untaken arms read index `0`.
    GateIndex,
}

/// One monomial of an output port as a polynomial in the source ports.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QTerm {
    Const(Fp),
    Lin(Fp, usize),
    Bil(Fp, usize, usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HgError {
    /// Offsets, ids or payload ranges are inconsistent.
    Csr,
    /// An edge has the wrong number of sources or targets for its operation.
    Arity { edge: usize },
    /// A wire's sort disagrees with an operation port or a boundary.
    Sort { wire: usize },
    /// A wire has no driver or more than one.
    NotFunctional { wire: usize },
    Cycle,
    /// Boundaries of a composite disagree in length or sort.
    Boundary,
    /// Wrong number of input values.
    InputLen,
    /// A table address is out of range or not a base-field value.
    Index { edge: usize },
    /// The operation is outside the fragment a pass supports.
    Unsupported { edge: usize },
    /// The Lean compiler that builds a derived circuit gave no answer ([`crate::LoadError::NoCompiler`]).
    NoCompiler,
}

impl Op {
    /// `(sources, targets)`.
    pub fn arity(&self) -> (usize, usize) {
        match *self {
            Op::Const(_) => (0, 1),
            Op::Add | Op::Mul | Op::GateIndex => (2, 1),
            Op::Scale(_) => (1, 1),
            Op::MatVec { rows, cols, .. } => (cols as usize, rows as usize),
            Op::VarMatVec { rows, cols, transpose } => {
                let (r, c) = (rows as usize, cols as usize);
                if transpose { (r * c + r, c) } else { (r * c + c, r) }
            }
            Op::Outer { rows, cols } => ((rows + cols) as usize, (rows * cols) as usize),
            Op::RankOneUpdate { d, .. } => {
                let d = d as usize;
                (d * d + 2 * d, d * d)
            }
            Op::Lookup { .. } => (1, 1),
        }
    }

    pub fn payload_len(&self) -> usize {
        match *self {
            Op::MatVec { rows, cols, .. } => (rows * cols) as usize,
            Op::Lookup { len, .. } => len as usize,
            _ => 0,
        }
    }

    pub fn payload_at(&self) -> usize {
        match *self {
            Op::MatVec { at, .. } | Op::Lookup { at, .. } => at as usize,
            _ => 0,
        }
    }

    /// The same operation with its payload at `at`.
    pub fn with_at(self, at: usize) -> Op {
        let at = at as u32;
        match self {
            Op::MatVec { rows, cols, .. } => Op::MatVec { rows, cols, at },
            Op::Lookup { len, .. } => Op::Lookup { len, at },
            o => o,
        }
    }

    pub fn source_sort(&self, port: usize) -> Sort {
        if matches!(self, Op::Lookup { .. }) || (matches!(self, Op::GateIndex) && port != 0) {
            Sort::Index
        } else {
            Sort::Field
        }
    }

    pub fn target_sort(&self, _port: usize) -> Sort {
        match self {
            Op::GateIndex => Sort::Index,
            _ => Sort::Field,
        }
    }

    pub fn is_quadratic(&self) -> bool {
        !matches!(self, Op::Lookup { .. })
    }

    /// Every monomial of every target port: `f(target_port, term)`. Not defined for `Lookup`.
    pub fn for_each_term(&self, payload: &[Fp], mut f: impl FnMut(usize, QTerm)) {
        match *self {
            Op::Const(c) => f(0, QTerm::Const(c)),
            Op::Add => {
                f(0, QTerm::Lin(Fp::ONE, 0));
                f(0, QTerm::Lin(Fp::ONE, 1));
            }
            Op::Scale(c) => f(0, QTerm::Lin(c, 0)),
            Op::Mul | Op::GateIndex => f(0, QTerm::Bil(Fp::ONE, 0, 1)),
            Op::MatVec { rows, cols, .. } => {
                let (r, c) = (rows as usize, cols as usize);
                for i in 0..r {
                    for j in 0..c {
                        let m = payload[i * c + j];
                        if m != Fp::ZERO {
                            f(i, QTerm::Lin(m, j));
                        }
                    }
                }
            }
            Op::VarMatVec { rows, cols, transpose } => {
                let (r, c) = (rows as usize, cols as usize);
                for i in 0..r {
                    for j in 0..c {
                        if transpose {
                            f(j, QTerm::Bil(Fp::ONE, i * c + j, r * c + i));
                        } else {
                            f(i, QTerm::Bil(Fp::ONE, i * c + j, r * c + j));
                        }
                    }
                }
            }
            Op::Outer { rows, cols } => {
                let (r, c) = (rows as usize, cols as usize);
                for i in 0..r {
                    for j in 0..c {
                        f(i * c + j, QTerm::Bil(Fp::ONE, i, r + j));
                    }
                }
            }
            Op::RankOneUpdate { d, alpha } => {
                let d = d as usize;
                for i in 0..d {
                    for j in 0..d {
                        if alpha != Fp::ZERO {
                            f(i * d + j, QTerm::Lin(alpha, i * d + j));
                        }
                        f(i * d + j, QTerm::Bil(Fp::ONE, d * d + i, d * d + d + j));
                    }
                }
            }
            Op::Lookup { .. } => panic!("Lookup is not a polynomial"),
        }
    }

    /// Evaluate on `ins` into `outs`. `edge` only labels errors.
    pub fn eval<F: Scalar>(&self, payload: &[Fp], ins: &[F], outs: &mut [F], edge: usize) -> Result<(), HgError> {
        match *self {
            Op::Const(c) => outs[0] = F::from_fp(c),
            Op::Add => outs[0] = ins[0] + ins[1],
            Op::Scale(c) => outs[0] = F::from_fp(c) * ins[0],
            Op::Mul | Op::GateIndex => outs[0] = ins[0] * ins[1],
            Op::MatVec { rows, cols, .. } => {
                let c = cols as usize;
                for (i, o) in outs.iter_mut().enumerate().take(rows as usize) {
                    let row = &payload[i * c..(i + 1) * c];
                    *o = row.iter().zip(ins).fold(F::ZERO, |acc, (m, x)| acc + F::from_fp(*m) * *x);
                }
            }
            Op::VarMatVec { rows, cols, transpose } => {
                let (r, c) = (rows as usize, cols as usize);
                let (m, v) = ins.split_at(r * c);
                if transpose {
                    for (j, o) in outs.iter_mut().enumerate() {
                        *o = (0..r).fold(F::ZERO, |acc, i| acc + m[i * c + j] * v[i]);
                    }
                } else {
                    for (i, o) in outs.iter_mut().enumerate() {
                        *o = (0..c).fold(F::ZERO, |acc, j| acc + m[i * c + j] * v[j]);
                    }
                }
            }
            Op::Outer { rows, cols } => {
                let (r, c) = (rows as usize, cols as usize);
                for i in 0..r {
                    for j in 0..c {
                        outs[i * c + j] = ins[i] * ins[r + j];
                    }
                }
            }
            Op::RankOneUpdate { d, alpha } => {
                let d = d as usize;
                let a = F::from_fp(alpha);
                let (s, uk) = ins.split_at(d * d);
                for i in 0..d {
                    for j in 0..d {
                        outs[i * d + j] = a * s[i * d + j] + uk[i] * uk[d + j];
                    }
                }
            }
            Op::Lookup { len, .. } => {
                let i = ins[0].as_index().filter(|i| *i < len as u64).ok_or(HgError::Index { edge })?;
                outs[0] = F::from_fp(payload[i as usize]);
            }
        }
        Ok(())
    }

    fn tag(&self) -> u8 {
        match self {
            Op::Const(_) => 0,
            Op::Add => 1,
            Op::Scale(_) => 2,
            Op::Mul => 3,
            Op::MatVec { .. } => 4,
            Op::VarMatVec { .. } => 5,
            Op::Outer { .. } => 6,
            Op::RankOneUpdate { .. } => 7,
            Op::Lookup { .. } => 8,
            Op::GateIndex => 9,
        }
    }

    /// Canonical bytes, payload offset excluded.
    fn encode(&self, out: &mut Vec<u8>) {
        out.push(self.tag());
        let mut put = |x: u64| out.extend_from_slice(&x.to_le_bytes());
        match *self {
            Op::Const(c) | Op::Scale(c) => put(c.value()),
            Op::Add | Op::Mul | Op::GateIndex => {}
            Op::MatVec { rows, cols, .. } | Op::Outer { rows, cols } => {
                put(rows as u64);
                put(cols as u64);
            }
            Op::VarMatVec { rows, cols, transpose } => {
                put(rows as u64);
                put(cols as u64);
                put(transpose as u64);
            }
            Op::RankOneUpdate { d, alpha } => {
                put(d as u64);
                put(alpha.value());
            }
            Op::Lookup { len, .. } => put(len as u64),
        }
    }
}

/// A morphism of the free symmetric monoidal category, in flat CSR form (see the module docs).
/// Its fields are private to this module and its loader: a hypergraph is read through the
/// accessors, and made only by the loader from Lean-emitted bytes, by the loader's netlist
/// constructor, or by this module's own operations on existing hypergraphs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenHypergraph {
    pub(in crate::open_hypergraph) wires: Vec<Sort>,
    pub(in crate::open_hypergraph) ops: Vec<Op>,
    pub(in crate::open_hypergraph) s_offsets: Vec<u32>,
    pub(in crate::open_hypergraph) s_wires: Vec<WireId>,
    pub(in crate::open_hypergraph) t_offsets: Vec<u32>,
    pub(in crate::open_hypergraph) t_wires: Vec<WireId>,
    pub(in crate::open_hypergraph) inputs: Vec<WireId>,
    pub(in crate::open_hypergraph) outputs: Vec<WireId>,
    pub(in crate::open_hypergraph) params: Vec<Fp>,
}

/// Topological layers in CSR form: the edges of layer `l` are
/// `edges[offsets[l]..offsets[l + 1]]`. Layer 0 is empty (it holds the sources: inputs, and
/// targets of cut edges).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layers {
    pub offsets: Vec<u32>,
    pub edges: Vec<EdgeId>,
    pub wire_level: Vec<u32>,
    /// The producing edge of each wire, `u32::MAX` for sources.
    pub producer: Vec<u32>,
}

impl Layers {
    pub fn depth(&self) -> usize {
        self.offsets.len() - 1
    }

    pub fn layer(&self, l: usize) -> &[EdgeId] {
        &self.edges[self.offsets[l] as usize..self.offsets[l + 1] as usize]
    }
}

impl OpenHypergraph {
    /// No wires and no edges (the CSR offsets of zero edges).
    fn empty() -> Self {
        Self {
            wires: Vec::new(),
            ops: Vec::new(),
            s_offsets: vec![0],
            s_wires: Vec::new(),
            t_offsets: vec![0],
            t_wires: Vec::new(),
            inputs: Vec::new(),
            outputs: Vec::new(),
            params: Vec::new(),
        }
    }

    /// The sort of every wire.
    pub fn wires(&self) -> &[Sort] {
        &self.wires
    }

    /// The operation of every edge.
    pub fn ops(&self) -> &[Op] {
        &self.ops
    }

    /// The input leg.
    pub fn inputs(&self) -> &[WireId] {
        &self.inputs
    }

    /// The output leg.
    pub fn outputs(&self) -> &[WireId] {
        &self.outputs
    }

    /// Change the public output from f(x) to (f(x), x), reusing the input wires.
    /// This lets an output-checking verifier pin the exact public input without
    /// an identity matrix, extra edges or a second input commitment.
    pub fn expose_inputs(mut self) -> Self {
        self.outputs.extend_from_slice(&self.inputs);
        self
    }

    /// The payloads of all edges, laid out by each op's `at`.
    pub fn params(&self) -> &[Fp] {
        &self.params
    }

    pub fn num_wires(&self) -> usize {
        self.wires.len()
    }

    pub fn num_edges(&self) -> usize {
        self.ops.len()
    }

    pub fn sources(&self, e: usize) -> &[WireId] {
        &self.s_wires[self.s_offsets[e] as usize..self.s_offsets[e + 1] as usize]
    }

    pub fn targets(&self, e: usize) -> &[WireId] {
        &self.t_wires[self.t_offsets[e] as usize..self.t_offsets[e + 1] as usize]
    }

    pub fn payload(&self, e: usize) -> &[Fp] {
        let op = self.ops[e];
        &self.params[op.payload_at()..op.payload_at() + op.payload_len()]
    }

    pub fn input_sorts(&self) -> Vec<Sort> {
        self.inputs.iter().map(|w| self.wires[*w as usize]).collect()
    }

    pub fn output_sorts(&self) -> Vec<Sort> {
        self.outputs.iter().map(|w| self.wires[*w as usize]).collect()
    }

    /// The identity on `sorts`: one wire per sort, both legs the identity.
    pub fn identity(sorts: &[Sort]) -> Self {
        let ids: Vec<WireId> = (0..sorts.len() as u32).collect();
        Self { wires: sorts.to_vec(), inputs: ids.clone(), outputs: ids, ..Self::empty() }
    }

    /// The symmetry `A (x) B -> B (x) A`.
    pub fn swap(a: &[Sort], b: &[Sort]) -> Self {
        let mut g = Self::identity(&[a, b].concat());
        let (na, nb) = (a.len() as u32, b.len() as u32);
        g.outputs = (na..na + nb).chain(0..na).collect();
        g
    }

    /// One operation with fresh wires on both legs.
    pub fn singleton(op: Op, payload: &[Fp]) -> Self {
        let mut b = Builder::new();
        let ins: Vec<WireId> = (0..op.arity().0).map(|i| b.input(op.source_sort(i))).collect();
        for w in b.edge(op, payload, &ins) {
            b.output(w);
        }
        b.finish()
    }

    /// Structural checks: CSR shape, ids in range, arities, sorts, payload ranges.
    pub fn validate(&self) -> Result<(), HgError> {
        let (ne, nw) = (self.ops.len(), self.wires.len());
        let csr_ok = |off: &[u32], ws: &[WireId]| {
            off.len() == ne + 1
                && off[0] == 0
                && off.windows(2).all(|p| p[0] <= p[1])
                && off[ne] as usize == ws.len()
                && ws.iter().all(|w| (*w as usize) < nw)
        };
        if !csr_ok(&self.s_offsets, &self.s_wires) || !csr_ok(&self.t_offsets, &self.t_wires) {
            return Err(HgError::Csr);
        }
        if self.inputs.iter().chain(&self.outputs).any(|w| *w as usize >= nw) {
            return Err(HgError::Csr);
        }
        for (e, op) in self.ops.iter().enumerate() {
            let (ns, nt) = op.arity();
            if self.sources(e).len() != ns || self.targets(e).len() != nt {
                return Err(HgError::Arity { edge: e });
            }
            if op.payload_at().checked_add(op.payload_len()).is_none_or(|end| end > self.params.len()) {
                return Err(HgError::Csr);
            }
            for (i, w) in self.sources(e).iter().enumerate() {
                if self.wires[*w as usize] != op.source_sort(i) {
                    return Err(HgError::Sort { wire: *w as usize });
                }
            }
            for (i, w) in self.targets(e).iter().enumerate() {
                if self.wires[*w as usize] != op.target_sort(i) {
                    return Err(HgError::Sort { wire: *w as usize });
                }
            }
        }
        Ok(())
    }

    /// Parallel composition: concatenate every array, shifting `g`'s wire ids, CSR offsets and
    /// payload offsets. Linear in the size of `g`; `f`'s arrays are copied once.
    pub fn tensor(&self, g: &Self) -> Self {
        let (wo, so, to, po) = (self.wires.len() as u32, self.s_wires.len() as u32, self.t_wires.len() as u32, self.params.len());
        fn shift(ws: &[WireId], wo: u32) -> impl Iterator<Item = WireId> + '_ {
            ws.iter().map(move |w| w + wo)
        }
        let mut out = self.clone();
        out.wires.extend_from_slice(&g.wires);
        out.ops.extend(g.ops.iter().map(|op| op.with_at(op.payload_at() + po)));
        out.s_offsets.extend(g.s_offsets[1..].iter().map(|o| o + so));
        out.s_wires.extend(shift(&g.s_wires, wo));
        out.t_offsets.extend(g.t_offsets[1..].iter().map(|o| o + to));
        out.t_wires.extend(shift(&g.t_wires, wo));
        out.inputs.extend(shift(&g.inputs, wo));
        out.outputs.extend(shift(&g.outputs, wo));
        out.params.extend_from_slice(&g.params);
        out
    }

    /// Sequential composition `g . self`: the pushout of `self.outputs` and `g.inputs`.
    pub fn compose(&self, g: &Self) -> Result<Self, HgError> {
        if self.outputs.len() != g.inputs.len() || self.output_sorts() != g.input_sorts() {
            return Err(HgError::Boundary);
        }
        let wo = self.wires.len();
        let n = wo + g.wires.len();
        let mut parent: Vec<u32> = (0..n as u32).collect();
        fn find(p: &mut [u32], mut x: u32) -> u32 {
            while p[x as usize] != x {
                let up = p[p[x as usize] as usize];
                p[x as usize] = up;
                x = up;
            }
            x
        }
        for (a, b) in self.outputs.iter().zip(&g.inputs) {
            let (ra, rb) = (find(&mut parent, *a), find(&mut parent, *b + wo as u32));
            if ra != rb {
                let (lo, hi) = (ra.min(rb), ra.max(rb));
                parent[hi as usize] = lo;
            }
        }
        // Quotient W_f + W_g -> W, numbered by first representative.
        let mut new_id = vec![NONE; n];
        let mut wires = Vec::new();
        let mut remap = vec![0u32; n];
        for x in 0..n {
            let r = find(&mut parent, x as u32) as usize;
            if new_id[r] == NONE {
                new_id[r] = wires.len() as u32;
                wires.push(if r < wo { self.wires[r] } else { g.wires[r - wo] });
            }
            remap[x] = new_id[r];
        }
        let mut out = self.tensor(g);
        out.wires = wires;
        for w in out.s_wires.iter_mut().chain(out.t_wires.iter_mut()) {
            *w = remap[*w as usize];
        }
        out.inputs = self.inputs.iter().map(|w| remap[*w as usize]).collect();
        out.outputs = g.outputs.iter().map(|w| remap[*w as usize + wo]).collect();
        Ok(out)
    }

    /// The driver of every wire (`u32::MAX` for an input), checking functionality.
    pub fn producers(&self) -> Result<Vec<u32>, HgError> {
        self.validate()?;
        let mut producer = vec![NONE; self.wires.len()];
        let mut driven = vec![false; self.wires.len()];
        for w in &self.inputs {
            if std::mem::replace(&mut driven[*w as usize], true) {
                return Err(HgError::NotFunctional { wire: *w as usize });
            }
        }
        for e in 0..self.ops.len() {
            for w in self.targets(e) {
                if std::mem::replace(&mut driven[*w as usize], true) {
                    return Err(HgError::NotFunctional { wire: *w as usize });
                }
                producer[*w as usize] = e as u32;
            }
        }
        if let Some(w) = driven.iter().position(|d| !d) {
            return Err(HgError::NotFunctional { wire: w });
        }
        Ok(producer)
    }

    /// Topological layers for segmented, data-parallel evaluation.
    pub fn stratify_parallel_layers(&self) -> Result<Layers, HgError> {
        self.stratify_cut(|_| false)
    }

    /// Layers after cutting every edge with `cut(op)`: a cut edge belongs to no layer and its
    /// targets become sources (level 0).
    pub fn stratify_cut(&self, cut: impl Fn(&Op) -> bool) -> Result<Layers, HgError> {
        let mut producer = self.producers()?;
        let ne = self.ops.len();
        let is_cut: Vec<bool> = self.ops.iter().map(&cut).collect();
        for p in producer.iter_mut() {
            if *p != NONE && is_cut[*p as usize] {
                *p = NONE;
            }
        }
        // Kahn over non-cut edges: each non-cut edge waits for the non-cut producers of its sources.
        let mut pending = vec![0u32; ne];
        let mut consumers_off = vec![0u32; ne + 1];
        for e in 0..ne {
            if is_cut[e] {
                continue;
            }
            for w in self.sources(e) {
                let p = producer[*w as usize];
                if p != NONE {
                    pending[e] += 1;
                    consumers_off[p as usize + 1] += 1;
                }
            }
        }
        for e in 0..ne {
            consumers_off[e + 1] += consumers_off[e];
        }
        let mut fill = consumers_off.clone();
        let mut consumers = vec![0u32; consumers_off[ne] as usize];
        for e in 0..ne {
            if is_cut[e] {
                continue;
            }
            for w in self.sources(e) {
                let p = producer[*w as usize];
                if p != NONE {
                    consumers[fill[p as usize] as usize] = e as u32;
                    fill[p as usize] += 1;
                }
            }
        }
        let mut level = vec![0u32; ne];
        let mut wire_level = vec![0u32; self.wires.len()];
        let mut stack: Vec<u32> = (0..ne as u32).filter(|e| !is_cut[*e as usize] && pending[*e as usize] == 0).collect();
        let mut seen = 0usize;
        while let Some(e) = stack.pop() {
            let e = e as usize;
            seen += 1;
            let l = 1 + self.sources(e).iter().map(|w| wire_level[*w as usize]).max().unwrap_or(0);
            level[e] = l;
            for w in self.targets(e) {
                wire_level[*w as usize] = l;
            }
            for &c in &consumers[consumers_off[e] as usize..consumers_off[e + 1] as usize] {
                pending[c as usize] -= 1;
                if pending[c as usize] == 0 {
                    stack.push(c);
                }
            }
        }
        if seen != is_cut.iter().filter(|c| !**c).count() {
            return Err(HgError::Cycle);
        }
        // Counting sort of edges by level.
        let depth = (0..ne).filter(|e| !is_cut[*e]).map(|e| level[e]).max().unwrap_or(0) as usize;
        let mut offsets = vec![0u32; depth + 2];
        for e in (0..ne).filter(|e| !is_cut[*e]) {
            offsets[level[e] as usize + 1] += 1;
        }
        for l in 0..=depth {
            offsets[l + 1] += offsets[l];
        }
        let mut fill = offsets.clone();
        let mut edges = vec![0u32; offsets[depth + 1] as usize];
        for e in (0..ne).filter(|e| !is_cut[*e]) {
            edges[fill[level[e] as usize] as usize] = e as u32;
            fill[level[e] as usize] += 1;
        }
        Ok(Layers { offsets, edges, wire_level, producer })
    }

    /// The value of every wire.
    pub fn eval_wires<F: Scalar>(&self, inputs: &[F]) -> Result<Vec<F>, HgError> {
        let layers = self.stratify_parallel_layers()?;
        self.eval_wires_with(&layers, inputs)
    }

    /// [`Self::eval_wires`] with precomputed layers. Wide layers are evaluated in parallel.
    pub fn eval_wires_with<F: Scalar>(&self, layers: &Layers, inputs: &[F]) -> Result<Vec<F>, HgError> {
        if inputs.len() != self.inputs.len() {
            return Err(HgError::InputLen);
        }
        let mut vals = vec![F::ZERO; self.wires.len()];
        for (w, x) in self.inputs.iter().zip(inputs) {
            vals[*w as usize] = *x;
        }
        let mut ins = Vec::new();
        let mut outs = Vec::new();
        for l in 1..layers.depth() {
            let edges = layers.layer(l);
            if edges.len() >= 256 {
                let results = par::map_range(edges.len(), 32, |k| {
                    let e = edges[k] as usize;
                    let ins: Vec<F> = self.sources(e).iter().map(|w| vals[*w as usize]).collect();
                    let mut outs = vec![F::ZERO; self.targets(e).len()];
                    self.ops[e].eval(self.payload(e), &ins, &mut outs, e).map(|_| outs)
                });
                for (k, r) in results.into_iter().enumerate() {
                    let e = edges[k] as usize;
                    for (w, v) in self.targets(e).iter().zip(r?) {
                        vals[*w as usize] = v;
                    }
                }
            } else {
                for &e in edges {
                    let e = e as usize;
                    ins.clear();
                    ins.extend(self.sources(e).iter().map(|w| vals[*w as usize]));
                    outs.clear();
                    outs.resize(self.targets(e).len(), F::ZERO);
                    self.ops[e].eval(self.payload(e), &ins, &mut outs, e)?;
                    for (w, v) in self.targets(e).iter().zip(&outs) {
                        vals[*w as usize] = *v;
                    }
                }
            }
        }
        Ok(vals)
    }

    pub fn eval<F: Scalar>(&self, inputs: &[F]) -> Result<Vec<F>, HgError> {
        let vals = self.eval_wires(inputs)?;
        Ok(self.outputs.iter().map(|w| vals[*w as usize]).collect())
    }

    /// Evaluate on `inputs`, totalizing out-of-range `Op::Lookup` reads to `F::ZERO`
    /// (matching Lean `Weld.boxEval`, `PanCatenaWeld`, and Rust `emit_box`).
    pub fn eval_total<F: Scalar>(&self, inputs: &[F]) -> Result<Vec<F>, HgError> {
        let layers = self.stratify_parallel_layers()?;
        if inputs.len() != self.inputs.len() {
            return Err(HgError::InputLen);
        }
        let mut vals = vec![F::ZERO; self.wires.len()];
        for (w, v) in self.inputs.iter().zip(inputs) {
            vals[*w as usize] = *v;
        }
        let mut ins = Vec::new();
        let mut outs = Vec::new();
        for l in 1..layers.depth() {
            for &e in layers.layer(l) {
                let e = e as usize;
                ins.clear();
                ins.extend(self.sources(e).iter().map(|w| vals[*w as usize]));
                outs.clear();
                outs.resize(self.targets(e).len(), F::ZERO);
                match self.ops[e] {
                    Op::Lookup { len, .. } => {
                        outs[0] = match ins[0].as_index().filter(|&i| i < len as u64) {
                            Some(i) => F::from_fp(self.payload(e)[i as usize]),
                            None => F::ZERO,
                        };
                    }
                    op => op.eval(self.payload(e), &ins, &mut outs, e)?,
                }
                for (w, v) in self.targets(e).iter().zip(&outs) {
                    vals[*w as usize] = *v;
                }
            }
        }
        Ok(self.outputs.iter().map(|w| vals[*w as usize]).collect())
    }

    /// Canonical bytes of the whole morphism (payload offsets normalised), for transcripts.
    pub fn canonical_bytes(&self) -> Vec<u8> {
        let mut out = b"dsig-hypergraph/v1".to_vec();
        let put = |out: &mut Vec<u8>, x: usize| out.extend_from_slice(&(x as u64).to_le_bytes());
        put(&mut out, self.wires.len());
        out.extend(self.wires.iter().map(|s| *s as u8));
        put(&mut out, self.ops.len());
        for e in 0..self.ops.len() {
            self.ops[e].encode(&mut out);
            for x in self.payload(e) {
                out.extend_from_slice(&x.to_bytes());
            }
            for ws in [self.sources(e), self.targets(e)] {
                put(&mut out, ws.len());
                for w in ws {
                    out.extend_from_slice(&w.to_le_bytes());
                }
            }
        }
        for ws in [&self.inputs, &self.outputs] {
            put(&mut out, ws.len());
            for w in ws {
                out.extend_from_slice(&w.to_le_bytes());
            }
        }
        out
    }

    /// Keep only the edges with `keep[e]`, and the wires they touch or the boundary names;
    /// wires and edges are renumbered in order.
    pub fn restrict(&self, keep: &[bool]) -> Self {
        let mut used = vec![false; self.wires.len()];
        for w in self.inputs.iter().chain(&self.outputs) {
            used[*w as usize] = true;
        }
        for e in (0..self.ops.len()).filter(|e| keep[*e]) {
            for w in self.sources(e).iter().chain(self.targets(e)) {
                used[*w as usize] = true;
            }
        }
        let mut remap = vec![NONE; self.wires.len()];
        let mut b = Builder::new();
        for (w, u) in used.iter().enumerate() {
            if *u {
                remap[w] = b.wire(self.wires[w]);
            }
        }
        for e in (0..self.ops.len()).filter(|e| keep[*e]) {
            let ins: Vec<WireId> = self.sources(e).iter().map(|w| remap[*w as usize]).collect();
            let outs: Vec<WireId> = self.targets(e).iter().map(|w| remap[*w as usize]).collect();
            b.edge_into(self.ops[e], self.payload(e), &ins, &outs);
        }
        b.g.inputs = self.inputs.iter().map(|w| remap[*w as usize]).collect();
        b.g.outputs = self.outputs.iter().map(|w| remap[*w as usize]).collect();
        b.finish()
    }

    /// Drop every edge no output depends on.
    pub fn prune(&self) -> Result<Self, HgError> {
        let producer = self.producers()?;
        let mut keep = vec![false; self.ops.len()];
        let mut stack: Vec<u32> = self.outputs.clone();
        let mut seen = vec![false; self.wires.len()];
        while let Some(w) = stack.pop() {
            if std::mem::replace(&mut seen[w as usize], true) {
                continue;
            }
            let p = producer[w as usize];
            if p != NONE && !keep[p as usize] {
                keep[p as usize] = true;
                stack.extend_from_slice(self.sources(p as usize));
            }
        }
        Ok(self.restrict(&keep))
    }

    /// Partial evaluation and hash-consed common-subexpression elimination.
    ///
    /// `known` fixes some input ports to constants; the result has the remaining input ports in
    /// their original order and the same outputs, and denotes the same function on them
    /// ([`schwartz_zippel_equivalent`] checks this probabilistically, the tests differentially).
    ///
    /// One pass in topological order keeps every wire as either a constant or a wire of the new
    /// graph. An edge whose sources are all constant is evaluated. Otherwise the algebraic rules
    /// `x + 0 = x`, `0 x = 0`, `1 x = x`, `c x = Scale(c) x`, `Scale(1) = id`, `Scale(0) = 0` and
    /// `VarMatVec` with a constant matrix `= MatVec` fire; remaining edges are hash-consed on
    /// `(op, payload, canonical sources)` (sources sorted for `Add` and `Mul`), so equal
    /// subterms share one edge, and constants share one `Const` edge per value. Finally every
    /// edge no output depends on is dropped.
    pub fn specialize_and_cse(&self, known: &[(usize, Fp)]) -> Result<Self, HgError> {
        let layers = self.stratify_parallel_layers()?;
        #[derive(Clone, Copy, PartialEq)]
        enum Val {
            K(Fp),
            W(WireId),
        }
        let mut fixed: Vec<Option<Fp>> = vec![None; self.inputs.len()];
        for (i, v) in known {
            *fixed.get_mut(*i).ok_or(HgError::InputLen)? = Some(*v);
        }
        let mut b = Builder::new();
        let mut val = vec![Val::K(Fp::ZERO); self.wires.len()];
        for (i, w) in self.inputs.iter().enumerate() {
            val[*w as usize] = match fixed[i] {
                Some(c) => Val::K(c),
                None => Val::W(b.input(self.wires[*w as usize])),
            };
        }
        let mut consts: HashMap<Fp, WireId> = HashMap::new();
        let mut table: ConsTable = HashMap::new();
        let materialize = |b: &mut Builder, consts: &mut HashMap<Fp, WireId>, v: Val| match v {
            Val::W(w) => w,
            Val::K(c) => *consts.entry(c).or_insert_with(|| b.edge(Op::Const(c), &[], &[])[0]),
        };
        // Hash-consed emission of `op(ins)`.
        let emit = |b: &mut Builder, table: &mut ConsTable, op: Op, payload: &[Fp], mut ins: Vec<WireId>| {
            if matches!(op, Op::Add | Op::Mul) {
                ins.sort_unstable();
            }
            let key = (op.with_at(0), payload.to_vec(), ins);
            if let Some(outs) = table.get(&key) {
                return outs.clone();
            }
            let outs = b.edge(op, payload, &key.2);
            table.insert(key, outs.clone());
            outs
        };
        let mut ins_k = Vec::new();
        for l in 1..layers.depth() {
            for &e in layers.layer(l) {
                let e = e as usize;
                let op = self.ops[e];
                let srcs: Vec<Val> = self.sources(e).iter().map(|w| val[*w as usize]).collect();
                let tgts = self.targets(e);
                if srcs.iter().all(|v| matches!(v, Val::K(_))) {
                    ins_k.clear();
                    ins_k.extend(srcs.iter().map(|v| if let Val::K(c) = v { *c } else { unreachable!() }));
                    let mut outs = vec![Fp::ZERO; tgts.len()];
                    op.eval(self.payload(e), &ins_k, &mut outs, e)?;
                    for (w, c) in tgts.iter().zip(outs) {
                        val[*w as usize] = Val::K(c);
                    }
                    continue;
                }
                let zero = Val::K(Fp::ZERO);
                let one = Val::K(Fp::ONE);
                let simplified: Option<Val> = match (op, srcs.as_slice()) {
                    (Op::Add, [a, b]) if *a == zero => Some(*b),
                    (Op::Add, [a, b]) if *b == zero => Some(*a),
                    (Op::Mul, [a, b]) if *a == zero || *b == zero => Some(zero),
                    (Op::Mul, [a, b]) if *a == one => Some(*b),
                    (Op::Mul, [a, b]) if *b == one => Some(*a),
                    (Op::Mul, [Val::K(c), Val::W(x)]) | (Op::Mul, [Val::W(x), Val::K(c)]) => {
                        Some(Val::W(emit(&mut b, &mut table, Op::Scale(*c), &[], vec![*x])[0]))
                    }
                    (Op::Scale(c), [x]) if c == Fp::ONE => Some(*x),
                    (Op::Scale(c), _) if c == Fp::ZERO => Some(zero),
                    _ => None,
                };
                if let Some(v) = simplified {
                    val[tgts[0] as usize] = v;
                    continue;
                }
                let outs = match op {
                    Op::VarMatVec { rows, cols, transpose }
                        if srcs[..(rows * cols) as usize].iter().all(|v| matches!(v, Val::K(_))) =>
                    {
                        let (r, c) = (rows as usize, cols as usize);
                        let m: Vec<Fp> = srcs[..r * c].iter().map(|v| if let Val::K(x) = v { *x } else { unreachable!() }).collect();
                        let (mr, mc, mat) = if transpose {
                            (c, r, (0..c).flat_map(|j| (0..r).map(move |i| (i, j))).map(|(i, j)| m[i * c + j]).collect::<Vec<_>>())
                        } else {
                            (r, c, m)
                        };
                        let v: Vec<WireId> = srcs[r * c..].iter().map(|s| materialize(&mut b, &mut consts, *s)).collect();
                        emit(&mut b, &mut table, Op::MatVec { rows: mr as u32, cols: mc as u32, at: 0 }, &mat, v)
                    }
                    _ => {
                        let ins: Vec<WireId> = srcs.iter().map(|s| materialize(&mut b, &mut consts, *s)).collect();
                        emit(&mut b, &mut table, op, self.payload(e), ins)
                    }
                };
                for (w, o) in tgts.iter().zip(outs) {
                    val[*w as usize] = Val::W(o);
                }
            }
        }
        for w in &self.outputs {
            let o = materialize(&mut b, &mut consts, val[*w as usize]);
            b.output(o);
        }
        b.finish().prune()
    }

    /// An upper bound on the total degree of every output in the inputs, or `None` if the graph
    /// has a `Lookup`.
    pub fn degree_bound(&self) -> Result<Option<u64>, HgError> {
        let layers = self.stratify_parallel_layers()?;
        let mut deg = vec![0u64; self.wires.len()];
        for w in &self.inputs {
            deg[*w as usize] = 1;
        }
        for l in 1..layers.depth() {
            for &e in layers.layer(l) {
                let e = e as usize;
                let op = self.ops[e];
                if !op.is_quadratic() {
                    return Ok(None);
                }
                let (srcs, tgts) = (self.sources(e), self.targets(e));
                let mut out = vec![0u64; tgts.len()];
                op.for_each_term(self.payload(e), |port, t| {
                    let d = match t {
                        QTerm::Const(_) => 0,
                        QTerm::Lin(_, a) => deg[srcs[a] as usize],
                        QTerm::Bil(_, a, b) => deg[srcs[a] as usize].saturating_add(deg[srcs[b] as usize]),
                    };
                    out[port] = out[port].max(d);
                });
                for (w, d) in tgts.iter().zip(out) {
                    deg[*w as usize] = d;
                }
            }
        }
        Ok(Some(self.outputs.iter().map(|w| deg[*w as usize]).max().unwrap_or(0)))
    }
}

/// Probabilistic identity test of `spec` against `orig` with the `known` inputs fixed: both are
/// evaluated at `trials` uniform points of `E^free`. For polynomial (lookup-free) graphs of
/// degree at most `D`, distinct functions agree at a random point with probability at most
/// `D / |E|` (Schwartz-Zippel), `|E| = p^5 ~ 2^305`. `Ok(None)` if either graph has a `Lookup`.
pub fn schwartz_zippel_equivalent(
    orig: &OpenHypergraph,
    spec: &OpenHypergraph,
    known: &[(usize, Fp)],
    trials: usize,
    rng: &mut dsig_field::rng::XofRng,
) -> Result<Option<bool>, HgError> {
    if orig.degree_bound()?.is_none() || spec.degree_bound()?.is_none() {
        return Ok(None);
    }
    for _ in 0..trials {
        let free: Vec<Ext5> = (0..spec.inputs.len()).map(|_| rng.ext5()).collect();
        let mut it = free.iter();
        let full: Vec<Ext5> = (0..orig.inputs.len())
            .map(|i| match known.iter().find(|(j, _)| *j == i) {
                Some((_, c)) => Ext5::from_base(*c),
                None => *it.next().expect("free inputs"),
            })
            .collect();
        if orig.eval(&full)? != spec.eval(&free)? {
            return Ok(Some(false));
        }
    }
    Ok(Some(true))
}

// ---------------------------------------------------------------------------------------------
// Veil lowering: a lookup-free statement over hidden cells
// ---------------------------------------------------------------------------------------------

/// A value a [`VeilSpec`] speaks about: input `i` or output `k` of the source hypergraph, or
/// external cell `x` (a cell of a table the caller commits).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum VeilRef {
    Input(usize),
    Output(usize),
    Ext(usize),
}

/// What [`OpenHypergraph::lower_for_veil`] adds around a hypergraph.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct VeilSpec {
    /// External cells: the first inputs of the lowered hypergraph.
    pub ext: usize,
    /// Linear constraints `sum_j coeff_j value_j = 0`.
    pub linear: Vec<Vec<(VeilRef, Fp)>>,
    /// `(input, bits)`: input `input` of the source is an integer below `2^bits` (`bits < 61`).
    pub ranges: Vec<(usize, u32)>,
    /// Outputs of the source that stay outputs, in this order.
    pub public_outputs: Vec<usize>,
    /// Values that become outputs as they are, after the public outputs.
    pub exposed: Vec<VeilRef>,
}

/// How one `Lookup` edge was lowered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct VeilLookup {
    /// Address and value wires of the source hypergraph.
    src: WireId,
    tgt: WireId,
    len: usize,
    /// `Some(b)`: two one-hot digit vectors of `b` cells (`len = b^2`); `None`: one of `len`.
    digit: Option<usize>,
}

/// A hypergraph without `Lookup` edges that states the same relation as its source, with every
/// lookup, range and binding as a polynomial constraint on input cells
/// ([`OpenHypergraph::lower_for_veil`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VeilLowered {
    pub hg: OpenHypergraph,
    /// The values the outputs after the public and exposed ones must take (`0` or `1`).
    pub expected_tail: Vec<Fp>,
    ext: usize,
    lookups: Vec<VeilLookup>,
    ranges: Vec<(usize, u32)>,
}

impl VeilLowered {
    /// Inputs of the lowered hypergraph that are not external cells: the source's inputs, its
    /// lookup values, the selector cells and the range bits.
    pub fn witness_len(&self) -> usize {
        self.hg.inputs.len() - self.ext
    }

    /// The lowered inputs for external cells `ext` and the wire values `wires` of `src` (the
    /// hypergraph this was lowered from). Refused when a lookup address is outside its table or
    /// a ranged input outside its range: such a trace has no witness.
    pub fn inputs(&self, src: &OpenHypergraph, ext: &[Fp], wires: &[Fp]) -> Result<Vec<Fp>, HgError> {
        if ext.len() != self.ext || wires.len() != src.wires.len() {
            return Err(HgError::InputLen);
        }
        let mut out = ext.to_vec();
        out.extend(src.inputs.iter().map(|w| wires[*w as usize]));
        out.extend(self.lookups.iter().map(|l| wires[l.tgt as usize]));
        let one_hot = |out: &mut Vec<Fp>, n: usize, at: usize| out.extend((0..n).map(|i| Fp::from(i == at)));
        for (m, l) in self.lookups.iter().enumerate() {
            let a = wires[l.src as usize].value();
            if a >= l.len as u64 {
                return Err(HgError::Index { edge: m });
            }
            match l.digit {
                Some(b) => {
                    one_hot(&mut out, b, a as usize % b);
                    one_hot(&mut out, b, a as usize / b);
                }
                None => one_hot(&mut out, l.len, a as usize),
            }
        }
        for &(i, bits) in &self.ranges {
            let v = wires[src.inputs[i] as usize].value();
            if bits < 64 && v >> bits != 0 {
                return Err(HgError::InputLen);
            }
            out.extend((0..bits).map(|k| Fp::new((v >> k) & 1)));
        }
        debug_assert_eq!(out.len(), self.hg.inputs.len());
        Ok(out)
    }
}

impl OpenHypergraph {
    /// The veil lowering of `self` under `spec`: a hypergraph with no `Lookup` edge whose inputs
    /// are `spec.ext` external cells, then the inputs of `self`, then one value cell per lookup,
    /// then selector cells and range bits; and whose outputs are `spec.public_outputs`, then
    /// `spec.exposed`, then one constraint output per check, with the value
    /// [`VeilLowered::expected_tail`] gives it.
    ///
    /// Each `Lookup` edge `v = T[a]` (table of `L` entries) is replaced by a one-hot selector
    /// `s` and the constraints `s_i^2 = s_i`, `sum_i s_i = 1`, `sum_i i s_i = a`,
    /// `sum_i T_i s_i = v`. When `L = B^2 >= 16` the selector is the outer product of two
    /// one-hot digit vectors of `B` cells (low digit first), so `2B` cells are committed
    /// instead of `L`. A boolean vector that sums to one over `F_p` (`L < p`) has exactly one
    /// `1`, at some `i < L`, hence `a = i` and `v = T_i`: the constraints hold iff the lookup
    /// does. A range `(input, bits)` adds `bits` boolean cells `b_k` with
    /// `sum_k 2^k b_k = input`. `GateIndex` becomes `Mul` (the same monomial) and every wire has
    /// sort `Field`.
    ///
    /// The lowered outputs take their expected values iff there are values of the lookup, selector
    /// and bit cells for which every source edge holds, every linear constraint holds and every
    /// ranged input is in range.
    pub fn lower_for_veil(&self, spec: &VeilSpec) -> Result<VeilLowered, HgError> {
        self.validate()?;
        let (n_in, n_out) = (self.inputs.len(), self.outputs.len());
        let in_range = |r: &VeilRef| match *r {
            VeilRef::Input(i) => i < n_in,
            VeilRef::Output(k) => k < n_out,
            VeilRef::Ext(x) => x < spec.ext,
        };
        if spec.linear.iter().flatten().any(|(r, _)| !in_range(r))
            || spec.linear.iter().any(Vec::is_empty)
            || !spec.exposed.iter().all(in_range)
            || spec.public_outputs.iter().any(|k| *k >= n_out)
            || spec.ranges.iter().any(|(i, bits)| *i >= n_in || *bits > 60)
        {
            return Err(HgError::Boundary);
        }
        let mut b = Builder::new();
        let ext: Vec<WireId> = (0..spec.ext).map(|_| b.input(Sort::Field)).collect();
        let base = b.g.wires.len() as WireId;
        for _ in &self.wires {
            b.wire(Sort::Field);
        }
        b.g.inputs.extend(self.inputs.iter().map(|w| base + w));
        let at = |r: VeilRef| match r {
            VeilRef::Input(i) => base + self.inputs[i],
            VeilRef::Output(k) => base + self.outputs[k],
            VeilRef::Ext(x) => ext[x],
        };
        let mut lookups = Vec::new();
        for (e, op) in self.ops.iter().enumerate() {
            let ins: Vec<WireId> = self.sources(e).iter().map(|w| base + w).collect();
            let outs: Vec<WireId> = self.targets(e).iter().map(|w| base + w).collect();
            match *op {
                Op::Lookup { len, .. } => {
                    let len = len as usize;
                    if len == 0 || len as u64 >= dsig_field::fp::P {
                        return Err(HgError::Unsupported { edge: e });
                    }
                    let log = len.trailing_zeros() as usize;
                    let digit = (len.is_power_of_two() && log >= 4 && log.is_multiple_of(2)).then(|| 1usize << (log / 2));
                    lookups.push((VeilLookup { src: self.sources(e)[0], tgt: self.targets(e)[0], len, digit }, e));
                }
                Op::GateIndex => b.edge_into(Op::Mul, &[], &ins, &outs),
                op => b.edge_into(op, self.payload(e), &ins, &outs),
            }
        }
        // The value of every lookup is an input now: nothing produces it.
        b.g.inputs.extend(lookups.iter().map(|(l, _)| base + l.tgt));

        let mut tail: Vec<WireId> = Vec::new();
        let mut expected: Vec<Fp> = Vec::new();
        let minus_one = -Fp::ONE;
        for row in &spec.linear {
            let ins: Vec<WireId> = row.iter().map(|(r, _)| at(*r)).collect();
            let coeffs: Vec<Fp> = row.iter().map(|(_, c)| *c).collect();
            tail.extend(b.edge(Op::MatVec { rows: 1, cols: ins.len() as u32, at: 0 }, &coeffs, &ins));
            expected.push(Fp::ZERO);
        }
        // `x^2 - x = 0`.
        fn boolean(b: &mut Builder, x: WireId, tail: &mut Vec<WireId>, expected: &mut Vec<Fp>) {
            let q = b.edge(Op::Mul, &[], &[x, x])[0];
            tail.extend(b.edge(Op::MatVec { rows: 1, cols: 2, at: 0 }, &[Fp::ONE, -Fp::ONE], &[q, x]));
            expected.push(Fp::ZERO);
        }
        for (l, e) in &lookups {
            let table = self.payload(*e);
            let (a, v) = (base + l.src, base + l.tgt);
            let cells: Vec<WireId>;
            let selector: Vec<WireId>;
            match l.digit {
                Some(d) => {
                    let lo: Vec<WireId> = (0..d).map(|_| b.input(Sort::Field)).collect();
                    let hi: Vec<WireId> = (0..d).map(|_| b.input(Sort::Field)).collect();
                    // `outer[i d + j] = hi_i lo_j`: the selector of address `i d + j`.
                    selector = b.edge(Op::Outer { rows: d as u32, cols: d as u32 }, &[], &[&hi[..], &lo].concat());
                    cells = [&lo[..], &hi].concat();
                    let mut sums = vec![Fp::ZERO; 4 * d];
                    sums[..d].fill(Fp::ONE);
                    sums[3 * d..].fill(Fp::ONE);
                    tail.extend(b.edge(Op::MatVec { rows: 2, cols: 2 * d as u32, at: 0 }, &sums, &cells));
                    expected.extend([Fp::ONE, Fp::ONE]);
                }
                None => {
                    selector = (0..l.len).map(|_| b.input(Sort::Field)).collect();
                    cells = selector.clone();
                    tail.extend(b.edge(Op::MatVec { rows: 1, cols: l.len as u32, at: 0 }, &vec![Fp::ONE; l.len], &cells));
                    expected.push(Fp::ONE);
                }
            }
            // `sum_i i s_i - a = 0` and `sum_i T_i s_i - v = 0`.
            let cols = l.len + 2;
            let mut m = vec![Fp::ZERO; 2 * cols];
            for i in 0..l.len {
                m[i] = Fp::new(i as u64);
                m[cols + i] = table[i];
            }
            m[l.len] = minus_one;
            m[cols + l.len + 1] = minus_one;
            let ins = [&selector[..], &[a, v]].concat();
            tail.extend(b.edge(Op::MatVec { rows: 2, cols: cols as u32, at: 0 }, &m, &ins));
            expected.extend([Fp::ZERO, Fp::ZERO]);
            for x in cells {
                boolean(&mut b, x, &mut tail, &mut expected);
            }
        }
        for &(i, bits) in &spec.ranges {
            let cells: Vec<WireId> = (0..bits).map(|_| b.input(Sort::Field)).collect();
            let mut m: Vec<Fp> = (0..bits).map(|k| Fp::new(1u64 << k)).collect();
            m.push(minus_one);
            let ins = [&cells[..], &[at(VeilRef::Input(i))]].concat();
            tail.extend(b.edge(Op::MatVec { rows: 1, cols: bits + 1, at: 0 }, &m, &ins));
            expected.push(Fp::ZERO);
            for x in cells {
                boolean(&mut b, x, &mut tail, &mut expected);
            }
        }
        b.g.outputs.extend(spec.public_outputs.iter().map(|k| base + self.outputs[*k]));
        b.g.outputs.extend(spec.exposed.iter().map(|r| at(*r)));
        b.g.outputs.extend(tail);
        let hg = b.finish();
        hg.validate()?;
        Ok(VeilLowered {
            hg,
            expected_tail: expected,
            ext: spec.ext,
            lookups: lookups.into_iter().map(|(l, _)| l).collect(),
            ranges: spec.ranges.clone(),
        })
    }
}

/// Incremental construction, for this module's own operations (`singleton`, `restrict`,
/// `specialize_and_cse`) only: outside it a hypergraph is made by the loader.
pub(in crate::open_hypergraph) struct Builder {
    g: OpenHypergraph,
}

impl Builder {
    pub fn new() -> Self {
        Self { g: OpenHypergraph::empty() }
    }

    pub fn wire(&mut self, sort: Sort) -> WireId {
        self.g.wires.push(sort);
        self.g.wires.len() as WireId - 1
    }

    /// A fresh wire on the input leg.
    pub fn input(&mut self, sort: Sort) -> WireId {
        let w = self.wire(sort);
        self.g.inputs.push(w);
        w
    }

    pub fn output(&mut self, w: WireId) {
        self.g.outputs.push(w);
    }

    /// `op` on `ins` with fresh target wires (returned). The payload is copied into the arena.
    pub fn edge(&mut self, op: Op, payload: &[Fp], ins: &[WireId]) -> Vec<WireId> {
        let outs: Vec<WireId> = (0..op.arity().1).map(|i| self.wire(op.target_sort(i))).collect();
        self.edge_into(op, payload, ins, &outs);
        outs
    }

    /// `op` from `ins` to existing wires `outs`.
    pub fn edge_into(&mut self, op: Op, payload: &[Fp], ins: &[WireId], outs: &[WireId]) {
        assert_eq!(payload.len(), op.payload_len(), "payload length");
        let op = op.with_at(self.g.params.len());
        self.g.params.extend_from_slice(payload);
        self.g.ops.push(op);
        self.g.s_wires.extend_from_slice(ins);
        self.g.s_offsets.push(self.g.s_wires.len() as u32);
        self.g.t_wires.extend_from_slice(outs);
        self.g.t_offsets.push(self.g.t_wires.len() as u32);
    }

    pub fn finish(self) -> OpenHypergraph {
        self.g
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    /// The netlist constructor refuses a payload shorter than its op's: two lookups into
    /// two-entry tables, the first given one entry, would otherwise read the second's first entry.
    #[test]
    fn regression_netlist_payload_lengths() {
        let lk = |at| Op::Lookup { len: 2, at };
        let wires = vec![Sort::Index, Sort::Field, Sort::Index, Sort::Field];
        let net = |first: Vec<Fp>, at2| {
            loader::hypergraph_of_netlist(
                wires.clone(),
                vec![(lk(0), first, vec![0], vec![1]), (lk(at2), vec![Fp::new(9), Fp::new(5)], vec![2], vec![3])],
                vec![0, 2],
                vec![1, 3],
            )
        };
        assert!(net(vec![Fp::new(7), Fp::new(8)], 2).is_ok());
        assert_eq!(net(vec![Fp::new(7)], 1), Err(HgError::Csr));
    }

    /// Every quadratic operation evaluates to the sum of its own monomials.
    #[test]
    fn eval_matches_terms() {
        let mut rng = SplitMix64::new(1);
        let m: Vec<Fp> = (0..6).map(|_| rng.fp()).collect();
        let ops = [
            (Op::Const(Fp::new(7)), vec![]),
            (Op::Add, vec![]),
            (Op::Scale(Fp::new(9)), vec![]),
            (Op::Mul, vec![]),
            (Op::MatVec { rows: 2, cols: 3, at: 0 }, m.clone()),
            (Op::VarMatVec { rows: 2, cols: 3, transpose: false }, vec![]),
            (Op::VarMatVec { rows: 2, cols: 3, transpose: true }, vec![]),
            (Op::Outer { rows: 2, cols: 3 }, vec![]),
            (Op::RankOneUpdate { d: 3, alpha: Fp::new(5) }, vec![]),
        ];
        for (op, payload) in ops {
            let (ns, nt) = op.arity();
            let ins: Vec<Ext5> = (0..ns).map(|_| rng.ext5()).collect();
            let mut direct = vec![Ext5::ZERO; nt];
            op.eval(&payload, &ins, &mut direct, 0).unwrap();
            let mut by_terms = vec![Ext5::ZERO; nt];
            op.for_each_term(&payload, |port, t| {
                by_terms[port] += match t {
                    QTerm::Const(c) => Ext5::from_base(c),
                    QTerm::Lin(c, a) => ins[a].mul_base(c),
                    QTerm::Bil(c, a, b) => (ins[a] * ins[b]).mul_base(c),
                }
            });
            assert_eq!(direct, by_terms, "{op:?}");
        }
    }
}
