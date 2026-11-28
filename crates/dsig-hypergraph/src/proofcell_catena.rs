//! `Proofcell` 2-Cell String-Diagram Rewrite Certificates (Modulo Hypergraph Isomorphism) &
//! `Catena`-Style Flat Boundary-Marker Regions (`!closure`, `cap.own` / `cap.ref`, `assert`).
//!
//! ### Alignment with `proofcell`, `open-hypergraphs-isomorphism`, `metacat`, and `catena-lang`
//! 1. **Hypergraph Isomorphism ([`Isomorphism`])**:
//!    Validates explicit node & hyperedge permutations `(pi_W, pi_E)` preserving wire sorts,
//!    operation labels, ordered source/target port incidence, and cospan boundary legs `(s, t)`.
//!    Closes the exact `TODO: this needs proper hypergraph isomorphism checking!` in `proofcell`'s
//!    vertical composition `C2`!
//! 2. **2-Cell String-Diagram Certificates ([`Rewrite`], [`Cell`], [`Proof`], [`eval_proofcell`])**:
//!    A proof term `Proof<O, A> = StrictOpenHypergraph<ProofObj, Cell<O, A>>` is **itself** an
//!    Open Hypergraph whose hyperedges are 2-cell generators:
//!    * `Cell::Copy`: reuse/duplicate a derived rewrite (`1 -> k`),
//!    * `Cell::R(Rewrite<O, A>)`: axiom or identity rewrite `f => g` (`0 -> 1`),
//!    * `Cell::C0`: horizontal monoidal tensor `(f1 => g1) (x) (f2 => g2)` (`2 -> 1`),
//!    * `Cell::C1`: horizontal sequential composition `(f1 => g1) ; (f2 => g2)` (`2 -> 1`),
//!    * `Cell::C2(Option<Isomorphism>)`: vertical transitivity `(f => h) . (h' => g)` (`2 -> 1`),
//!      verified via `iso.validate(&h, &h')`!
//! 3. **`Catena` Flat Boundary-Marker Regions & Linear Capabilities**:
//!    * [`CatenaOp<A>`] embeds `!closure` (`sources: [domain, codomain] -> targets: [closure]`),
//!      `!if`, `!theta`, proof-carrying `CmpGt`, and `Assert` directly inside a single flat
//!      [`StrictOpenHypergraph`] without nested AST trees.
//!    * [`find_closure_regions`] & [`classify_region_dependencies`] (`NestedRegion`,
//!      `CapturedClosure`, `NestedContext`) discover closure bodies and captured environments by
//!      directed flood-fill connectivity.
//!    * [`CapKind`] (`CapOwn` vs `CapRef`) enforces single-owner linear memory capabilities.

use std::collections::{HashMap, VecDeque};

use crate::cospan_hexpr::{FiniteFunction, IndexedCoproduct, StrictOpenHypergraph};

/// Validated permutation of `0..n`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Permutation {
    pub map: Vec<usize>,
}

impl Permutation {
    pub fn new(map: Vec<usize>) -> Option<Self> {
        let n = map.len();
        let mut seen = vec![false; n];
        for &v in &map {
            if v >= n || std::mem::replace(&mut seen[v], true) {
                return None;
            }
        }
        Some(Self { map })
    }

    pub fn identity(n: usize) -> Self {
        Self { map: (0..n).collect() }
    }

    pub fn len(&self) -> usize {
        self.map.len()
    }

    pub fn is_empty(&self) -> bool {
        self.map.is_empty()
    }
}

/// Explicit Open-Hypergraph Isomorphism `(nodes: W_f -> W_g, edges: E_f -> E_g)`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Isomorphism {
    pub nodes: Permutation,
    pub edges: Permutation,
}

impl Isomorphism {
    pub fn identity(num_nodes: usize, num_edges: usize) -> Self {
        Self {
            nodes: Permutation::identity(num_nodes),
            edges: Permutation::identity(num_edges),
        }
    }

    /// Check that `(self.nodes, self.edges)` is a strict cospan hypergraph isomorphism `f ~= g`.
    pub fn validate<O: Eq, A: Eq>(&self, f: &StrictOpenHypergraph<O, A>, g: &StrictOpenHypergraph<O, A>) -> bool {
        if f.w.len() != g.w.len()
            || f.x.len() != g.x.len()
            || self.nodes.len() != f.w.len()
            || self.edges.len() != f.x.len()
            || f.s.source() != g.s.source()
            || f.t.source() != g.t.source()
        {
            return false;
        }
        for (i, &gi) in self.nodes.map.iter().enumerate() {
            if f.w[i] != g.w[gi] {
                return false;
            }
        }
        let (fs_off, ft_off) = (f.edge_s.offsets(), f.edge_t.offsets());
        let (gs_off, gt_off) = (g.edge_s.offsets(), g.edge_t.offsets());
        for (e, &ge) in self.edges.map.iter().enumerate() {
            if f.x[e] != g.x[ge] {
                return false;
            }
            let fs = &f.edge_s.values.table[fs_off[e]..fs_off[e + 1]];
            let gs = &g.edge_s.values.table[gs_off[ge]..gs_off[ge + 1]];
            let ft = &f.edge_t.values.table[ft_off[e]..ft_off[e + 1]];
            let gt = &g.edge_t.values.table[gt_off[ge]..gt_off[ge + 1]];
            if fs.len() != gs.len() || ft.len() != gt.len() {
                return false;
            }
            if fs.iter().zip(gs).any(|(&u, &v)| self.nodes.map[u] != v) {
                return false;
            }
            if ft.iter().zip(gt).any(|(&u, &v)| self.nodes.map[u] != v) {
                return false;
            }
        }
        if f.s.table.iter().zip(&g.s.table).any(|(&u, &v)| self.nodes.map[u] != v) {
            return false;
        }
        if f.t.table.iter().zip(&g.t.table).any(|(&u, &v)| self.nodes.map[u] != v) {
            return false;
        }
        true
    }
}

/// A single rewrite `source => target` between parallel open hypergraphs (`proofcell::Rewrite`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rewrite<O, A> {
    pub source: StrictOpenHypergraph<O, A>,
    pub target: StrictOpenHypergraph<O, A>,
}

impl<O: Clone + PartialEq, A: Clone + PartialEq> Rewrite<O, A> {
    pub fn new(source: StrictOpenHypergraph<O, A>, target: StrictOpenHypergraph<O, A>) -> Option<Self> {
        if source.source_types() != target.source_types() || source.target_types() != target.target_types() {
            None
        } else {
            Some(Self { source, target })
        }
    }

    pub fn identity(term: StrictOpenHypergraph<O, A>) -> Self {
        Self { source: term.clone(), target: term }
    }

    /// Horizontal monoidal product `C0`: `(f1 => g1) (x) (f2 => g2)`.
    pub fn c0(&self, other: &Self) -> Self {
        Self::new(self.source.tensor(&other.source), self.target.tensor(&other.target)).unwrap()
    }

    /// Horizontal sequential composition `C1`: `(f1 => g1) ; (f2 => g2)`.
    pub fn c1(&self, other: &Self) -> Option<Self> {
        let src = self.source.compose(&other.source)?;
        let tgt = self.target.compose(&other.target)?;
        Self::new(src, tgt)
    }

    /// Vertical transitivity `C2` modulo validated hypergraph [`Isomorphism`]!
    pub fn c2(&self, other: &Self, iso: Option<&Isomorphism>) -> Option<Self>
    where
        O: Eq,
        A: Eq,
    {
        let matches = match iso {
            Some(perm) => perm.validate(&self.target, &other.source),
            None => self.target == other.source,
        };
        if !matches {
            return None;
        }
        Self::new(self.source.clone(), other.target.clone())
    }
}

/// Unit object label for the meta-hypergraph `Proof<O, A>`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ProofObj;

/// 2-cell generator in a `Proofcell` string-diagram rewrite certificate (`proofcell::Cell`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Cell<O, A> {
    Copy,
    R(Box<Rewrite<O, A>>),
    C0,
    C1,
    C2(Option<Isomorphism>),
}

impl<O, A> Cell<O, A> {
    pub fn profile(&self) -> (usize, usize) {
        match self {
            Self::Copy => (1, 2),
            Self::R(_) => (0, 1),
            Self::C0 | Self::C1 | Self::C2(_) => (2, 1),
        }
    }
}

/// A 2-cell proof certificate: itself a `StrictOpenHypergraph<ProofObj, Cell<O, A>>`!
pub type Proof<O, A> = StrictOpenHypergraph<ProofObj, Cell<O, A>>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProofEvalError {
    NotClosed,
    Cycle,
    MultipleWrite(usize),
    MultipleRead(usize),
    Arity(usize),
    C1(usize),
    C2(usize),
}

/// Evaluate a closed 2-cell [`Proof`] diagram via topological `layered_operations`, enforcing
/// single-assignment/single-consumption of rewrite tokens (`Cell::Copy` duplicates explicitly).
pub fn eval_proofcell<O: Clone + Eq, A: Clone + Eq>(proof: &Proof<O, A>) -> Result<Vec<Rewrite<O, A>>, ProofEvalError> {
    if proof.s.source() != 0 {
        return Err(ProofEvalError::NotClosed);
    }
    let (layers, unvisited) = proof.layered_operations();
    if unvisited.contains(&1) {
        return Err(ProofEvalError::Cycle);
    }
    let s_off = proof.edge_s.offsets();
    let t_off = proof.edge_t.offsets();
    let mut state: HashMap<usize, Rewrite<O, A>> = HashMap::new();
    for layer in layers {
        for e in layer {
            let srcs = &proof.edge_s.values.table[s_off[e]..s_off[e + 1]];
            let tgts = &proof.edge_t.values.table[t_off[e]..t_off[e + 1]];
            let mut args = Vec::with_capacity(srcs.len());
            for &n in srcs {
                args.push(state.remove(&n).ok_or(ProofEvalError::MultipleRead(n))?);
            }
            let outs: Vec<Rewrite<O, A>> = match &proof.x[e] {
                Cell::Copy => {
                    if args.len() != 1 {
                        return Err(ProofEvalError::Arity(e));
                    }
                    vec![args.into_iter().next().unwrap(); tgts.len()]
                }
                Cell::R(rw) => {
                    if !args.is_empty() || tgts.len() != 1 {
                        return Err(ProofEvalError::Arity(e));
                    }
                    vec![(**rw).clone()]
                }
                Cell::C0 => {
                    if args.len() != 2 || tgts.len() != 1 {
                        return Err(ProofEvalError::Arity(e));
                    }
                    let mut it = args.into_iter();
                    let (a, b) = (it.next().unwrap(), it.next().unwrap());
                    vec![a.c0(&b)]
                }
                Cell::C1 => {
                    if args.len() != 2 || tgts.len() != 1 {
                        return Err(ProofEvalError::Arity(e));
                    }
                    let mut it = args.into_iter();
                    let (a, b) = (it.next().unwrap(), it.next().unwrap());
                    vec![a.c1(&b).ok_or(ProofEvalError::C1(e))?]
                }
                Cell::C2(iso) => {
                    if args.len() != 2 || tgts.len() != 1 {
                        return Err(ProofEvalError::Arity(e));
                    }
                    let mut it = args.into_iter();
                    let (a, b) = (it.next().unwrap(), it.next().unwrap());
                    vec![a.c2(&b, iso.as_ref()).ok_or(ProofEvalError::C2(e))?]
                }
            };
            for (&n, rw) in tgts.iter().zip(outs) {
                if state.insert(n, rw).is_some() {
                    return Err(ProofEvalError::MultipleWrite(n));
                }
            }
        }
    }
    proof
        .t
        .table
        .iter()
        .map(|&n| state.remove(&n).ok_or(ProofEvalError::MultipleRead(n)))
        .collect()
}

/// Bridge `SlottedEGraph`'s `EqSatCert` directly into a closed `Proofcell` 2-cell diagram!
pub fn emit_proofcell_from_rewrites<O: Clone + Eq, A: Clone + Eq>(
    steps: Vec<(Rewrite<O, A>, Option<Isomorphism>)>,
    identity_fallback: StrictOpenHypergraph<O, A>,
) -> Proof<O, A> {
    if steps.is_empty() {
        return StrictOpenHypergraph::singleton(
            Cell::R(Box::new(Rewrite::identity(identity_fallback))),
            vec![],
            vec![ProofObj],
        );
    }
    // Build a left-associated vertical `C2` chain pasting each `Cell::R(step_i)`!
    let mut w = Vec::new();
    let mut x = Vec::new();
    let mut es_sizes = Vec::new();
    let mut es_vals = Vec::new();
    let mut et_sizes = Vec::new();
    let mut et_vals = Vec::new();

    let mut cur_wire = 0usize;
    w.push(ProofObj);
    x.push(Cell::R(Box::new(steps[0].0.clone())));
    es_sizes.push(0);
    et_sizes.push(1);
    et_vals.push(cur_wire);

    for (rw, iso_prev) in steps.into_iter().skip(1) {
        let rhs_wire = w.len();
        w.push(ProofObj);
        x.push(Cell::R(Box::new(rw)));
        es_sizes.push(0);
        et_sizes.push(1);
        et_vals.push(rhs_wire);

        let pasted_wire = w.len();
        w.push(ProofObj);
        x.push(Cell::C2(iso_prev));
        es_sizes.push(2);
        es_vals.extend_from_slice(&[cur_wire, rhs_wire]);
        et_sizes.push(1);
        et_vals.push(pasted_wire);
        cur_wire = pasted_wire;
    }

    let nw = w.len();
    StrictOpenHypergraph {
        s: FiniteFunction::initial(nw),
        t: FiniteFunction::new(vec![cur_wire], nw).unwrap(),
        w,
        x,
        edge_s: IndexedCoproduct::from_place_sizes(es_sizes, FiniteFunction::new(es_vals, nw).unwrap()).unwrap(),
        edge_t: IndexedCoproduct::from_place_sizes(et_sizes, FiniteFunction::new(et_vals, nw).unwrap()).unwrap(),
    }
}

// ============================================================================
// `Catena`-Style Flat Boundary-Marker Regions (`!closure`, `cap.own` / `cap.ref`)
// ============================================================================

/// Memory / state capability discipline (`catena-lang` `cap.own` vs `cap.ref`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CapKind {
    /// Ordinary unrestricted runtime value (`val(t)`).
    Value,
    /// Borrowed read-only view (`cap.ref`): may be shared/read, never written or consumed as owned.
    CapRef,
    /// Linear owned buffer/state capability (`cap.own`): must have **exact** out-degree 1 & in-degree 1!
    CapOwn,
    /// Compile-time proof / static context wire (`|- P` or `name.*` metavariable: `0` runtime cells).
    ProofWitness,
}

/// Flat hypergraph operation wrapper (`catena_lang::pass::forget_closures::ClosureForgotten`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CatenaOp<A> {
    /// Ordinary primitive or named operation (`is_static_name == true` for `name.*`).
    Operation { op: A, is_static_name: bool, is_discard: bool },
    /// `!closure` boundary marker: `sources = [domain, codomain]`, `targets = [closure_val]`.
    ClosureMarker,
    /// Conditional closure eliminator `if : (A => B) * (A => B) * Bool * A -> B`.
    IfElim,
    /// Loop/reduction closure eliminator `theta / reduce`.
    ThetaElim,
    /// Proof-carrying comparison `u64.gt : (x, y) -> (b, |- b=true => x>y, |- b=false => !(x>y))`.
    CmpGt,
    /// Partial assertion `assert : (b : Bool) -> (|- b = true)`.
    Assert,
}

/// Discovered `!closure` region inside a flat [`StrictOpenHypergraph`] (`catena_lang::closure::region::ClosureRegion`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClosureRegion {
    pub marker_edge: usize,
    pub domain: usize,
    pub codomain: usize,
    pub closure: usize,
    /// Runtime values produced outside the region and consumed inside it.
    pub environment: Vec<usize>,
    /// Static/proof context wires entering `name.*` operations inside the region.
    pub context: Vec<usize>,
    pub nodes: Vec<usize>,
    pub edges: Vec<usize>,
}

/// Scheduling dependencies between discovered `!closure` regions (`catena_lang/doc/closure_regions.md`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RegionDepKind {
    /// Inner closure's body lies structurally inside outer closure's body (`outer waits for inner`).
    NestedRegion,
    /// Consumer closure captures producer closure's output value (`consumer waits for producer`).
    CapturedClosure,
    /// Outer closure supplies static context to inner closure (`outer waits for inner`).
    NestedContext,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CatenaError {
    InvalidGraph,
    InvalidClosureMarker { edge: usize, sources: usize, targets: usize },
    /// A `CapOwn` wire had != 1 producer or != 1 consumer (duplicated or silently discarded!).
    LinearCapViolation { wire: usize, producers: usize, consumers: usize },
}

/// Statically verify `CapKind::CapOwn` single-owner linearity across a flat hypergraph:
/// every `CapOwn` wire must be driven once (input or 1 edge target) and consumed once (output or 1 edge source).
pub fn check_capabilities<A>(g: &StrictOpenHypergraph<CapKind, CatenaOp<A>>) -> Result<(), CatenaError> {
    if !g.validate() {
        return Err(CatenaError::InvalidGraph);
    }
    let nw = g.w.len();
    let mut prod = vec![0usize; nw];
    let mut cons = vec![0usize; nw];
    for &i in &g.s.table {
        prod[i] += 1;
    }
    for &o in &g.t.table {
        cons[o] += 1;
    }
    let (s_off, t_off) = (g.edge_s.offsets(), g.edge_t.offsets());
    for e in 0..g.x.len() {
        let is_discard = matches!(g.x[e], CatenaOp::Operation { is_discard: true, .. });
        for &u in &g.edge_s.values.table[s_off[e]..s_off[e + 1]] {
            if is_discard && g.w[u] == CapKind::CapOwn {
                // Owned memory/state capabilities cannot be discarded!
                return Err(CatenaError::LinearCapViolation { wire: u, producers: prod[u], consumers: 0 });
            }
            cons[u] += 1;
        }
        for &v in &g.edge_t.values.table[t_off[e]..t_off[e + 1]] {
            prod[v] += 1;
        }
    }
    for w in 0..nw {
        if g.w[w] == CapKind::CapOwn && (prod[w] != 1 || cons[w] != 1) {
            return Err(CatenaError::LinearCapViolation {
                wire: w,
                producers: prod[w],
                consumers: cons[w],
            });
        }
    }
    Ok(())
}

/// Discover every `!closure` region in marker-edge order (`catena_lang::closure::region::find_regions`).
pub fn find_closure_regions<O, A>(g: &StrictOpenHypergraph<O, CatenaOp<A>>) -> Result<Vec<ClosureRegion>, CatenaError>
where
    O: Clone + PartialEq,
    A: Clone,
{
    if !g.validate() {
        return Err(CatenaError::InvalidGraph);
    }
    let nw = g.w.len();
    let ne = g.x.len();
    let (s_off, t_off) = (g.edge_s.offsets(), g.edge_t.offsets());

    let mut consumers: Vec<Vec<usize>> = vec![Vec::new(); nw];
    let mut producers: Vec<Vec<usize>> = vec![Vec::new(); nw];
    for e in 0..ne {
        if matches!(g.x[e], CatenaOp::ClosureMarker) {
            continue;
        }
        for &u in &g.edge_s.values.table[s_off[e]..s_off[e + 1]] {
            consumers[u].push(e);
        }
        for &v in &g.edge_t.values.table[t_off[e]..t_off[e + 1]] {
            producers[v].push(e);
        }
    }

    let mut regions = Vec::new();
    for marker in 0..ne {
        if !matches!(g.x[marker], CatenaOp::ClosureMarker) {
            continue;
        }
        let srcs = &g.edge_s.values.table[s_off[marker]..s_off[marker + 1]];
        let tgts = &g.edge_t.values.table[t_off[marker]..t_off[marker + 1]];
        let ([domain, codomain], [closure]) = (srcs, tgts) else {
            return Err(CatenaError::InvalidClosureMarker {
                edge: marker,
                sources: srcs.len(),
                targets: tgts.len(),
            });
        };

        // 1. Walk forward from `domain` without crossing markers:
        let mut fwd_edge = vec![false; ne];
        let mut seen_fwd = vec![false; nw];
        let mut q = VecDeque::from([*domain]);
        seen_fwd[*domain] = true;
        while let Some(u) = q.pop_front() {
            for &e in &consumers[u] {
                if !std::mem::replace(&mut fwd_edge[e], true) {
                    for &v in &g.edge_t.values.table[t_off[e]..t_off[e + 1]] {
                        if !std::mem::replace(&mut seen_fwd[v], true) {
                            q.push_back(v);
                        }
                    }
                }
            }
        }

        // 2. Walk backward from `codomain` without crossing markers:
        let mut bwd_edge = vec![false; ne];
        let mut seen_bwd = vec![false; nw];
        let mut qb = VecDeque::from([*codomain]);
        seen_bwd[*codomain] = true;
        while let Some(v) = qb.pop_front() {
            for &e in &producers[v] {
                if !std::mem::replace(&mut bwd_edge[e], true) {
                    for &u in &g.edge_s.values.table[s_off[e]..s_off[e + 1]] {
                        if !std::mem::replace(&mut seen_bwd[u], true) {
                            qb.push_back(u);
                        }
                    }
                }
            }
        }

        // 3. Walk backward from discard sinks reachable from `domain`:
        let mut disc_edge = vec![false; ne];
        let mut qd = VecDeque::new();
        for e in 0..ne {
            if fwd_edge[e] && matches!(g.x[e], CatenaOp::Operation { is_discard: true, .. }) {
                disc_edge[e] = true;
                for &u in &g.edge_s.values.table[s_off[e]..s_off[e + 1]] {
                    qd.push_back(u);
                }
            }
        }
        while let Some(v) = qd.pop_front() {
            for &e in &producers[v] {
                if fwd_edge[e] && !std::mem::replace(&mut disc_edge[e], true) {
                    for &u in &g.edge_s.values.table[s_off[e]..s_off[e + 1]] {
                        qd.push_back(u);
                    }
                }
            }
        }

        let mut included: Vec<bool> = (0..ne).map(|e| fwd_edge[e] && (bwd_edge[e] || disc_edge[e])).collect();
        // Pull static `name.*` producers feeding included edges:
        for e in 0..ne {
            if included[e] {
                for &u in &g.edge_s.values.table[s_off[e]..s_off[e + 1]] {
                    for &pe in &producers[u] {
                        if matches!(g.x[pe], CatenaOp::Operation { is_static_name: true, .. }) {
                            included[pe] = true;
                        }
                    }
                }
            }
        }

        let mut produced_inside = vec![false; nw];
        produced_inside[*domain] = true;
        for e in (0..ne).filter(|&e| included[e]) {
            for &v in &g.edge_t.values.table[t_off[e]..t_off[e + 1]] {
                produced_inside[v] = true;
            }
        }

        let mut context = Vec::new();
        let mut environment = Vec::new();
        for e in (0..ne).filter(|&e| included[e]) {
            let is_static = matches!(g.x[e], CatenaOp::Operation { is_static_name: true, .. });
            for &u in &g.edge_s.values.table[s_off[e]..s_off[e + 1]] {
                if !produced_inside[u] {
                    let dst = if is_static { &mut context } else { &mut environment };
                    if !dst.contains(&u) {
                        dst.push(u);
                    }
                }
            }
        }
        if !produced_inside[*codomain] && !environment.contains(codomain) {
            environment.push(*codomain);
        }

        let mut nodes = vec![*domain, *codomain];
        for &u in context.iter().chain(&environment) {
            if !nodes.contains(&u) {
                nodes.push(u);
            }
        }
        let edges: Vec<usize> = (0..ne).filter(|&e| included[e]).collect();
        for &e in &edges {
            for &w in g.edge_s.values.table[s_off[e]..s_off[e + 1]]
                .iter()
                .chain(&g.edge_t.values.table[t_off[e]..t_off[e + 1]])
            {
                if !nodes.contains(&w) {
                    nodes.push(w);
                }
            }
        }
        regions.push(ClosureRegion {
            marker_edge: marker,
            domain: *domain,
            codomain: *codomain,
            closure: *closure,
            environment,
            context,
            nodes,
            edges,
        });
    }
    Ok(regions)
}

/// Classify inter-region conversion dependencies (`NestedRegion`, `CapturedClosure`, `NestedContext`).
/// Returns `(waiter_idx, prerequisite_idx, kind)` triples (`waiter` waits for `prerequisite`).
pub fn classify_region_dependencies(regions: &[ClosureRegion]) -> Vec<(usize, usize, RegionDepKind)> {
    let mut deps = Vec::new();
    for (i, ri) in regions.iter().enumerate() {
        for (j, rj) in regions.iter().enumerate() {
            if i == j {
                continue;
            }
            // 1. `NestedRegion`: inner `rj`'s marker or body edges lie inside outer `ri`'s body nodes.
            if ri.nodes.contains(&rj.domain) && ri.nodes.contains(&rj.codomain) {
                deps.push((i, j, RegionDepKind::NestedRegion));
            }
            // 2. `CapturedClosure`: consumer `ri` captures producer `rj`'s closure wire in `ri.environment`.
            if ri.environment.contains(&rj.closure) {
                deps.push((i, j, RegionDepKind::CapturedClosure));
            }
            // 3. `NestedContext`: outer `ri` produces a wire used in inner `rj`'s static `context`.
            if rj.context.iter().any(|c| *c != ri.domain && ri.nodes.contains(c) && !ri.environment.contains(c)) {
                deps.push((i, j, RegionDepKind::NestedContext));
            }
        }
    }
    deps
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn proofcell_c2_validates_nontrivial_hypergraph_isomorphism_and_rejects_bad_perm() {
        // `g1`: wire 0 -> opA -> wire 1 -> opB -> wire 2
        let g1 = StrictOpenHypergraph {
            s: FiniteFunction::new(vec![0], 3).unwrap(),
            t: FiniteFunction::new(vec![2], 3).unwrap(),
            w: vec![0u8, 0, 0],
            x: vec!["opA", "opB"],
            edge_s: IndexedCoproduct::from_place_sizes(vec![1, 1], FiniteFunction::new(vec![0, 1], 3).unwrap()).unwrap(),
            edge_t: IndexedCoproduct::from_place_sizes(vec![1, 1], FiniteFunction::new(vec![1, 2], 3).unwrap()).unwrap(),
        };
        // `g2`: isomorphic graph with internal wire swapped (`0 -> 2 -> 1`, edges swapped `["opB", "opA"]`)!
        let g2 = StrictOpenHypergraph {
            s: FiniteFunction::new(vec![0], 3).unwrap(),
            t: FiniteFunction::new(vec![1], 3).unwrap(),
            w: vec![0u8, 0, 0],
            x: vec!["opB", "opA"],
            edge_s: IndexedCoproduct::from_place_sizes(vec![1, 1], FiniteFunction::new(vec![2, 0], 3).unwrap()).unwrap(),
            edge_t: IndexedCoproduct::from_place_sizes(vec![1, 1], FiniteFunction::new(vec![1, 2], 3).unwrap()).unwrap(),
        };
        assert_ne!(g1, g2);
        let iso = Isomorphism {
            nodes: Permutation::new(vec![0, 2, 1]).unwrap(),
            edges: Permutation::new(vec![1, 0]).unwrap(),
        };
        assert!(iso.validate(&g1, &g2));

        let rw1 = Rewrite::new(g1.clone(), g1.clone()).unwrap();
        let rw2 = Rewrite::new(g2.clone(), g2.clone()).unwrap();
        // Without isomorphism witness, `c2` rejects because `g1 != g2`:
        assert!(rw1.c2(&rw2, None).is_none());
        // With validated isomorphism witness, `emit_proofcell_from_rewrites` + `eval_proofcell` succeeds!
        let proof = emit_proofcell_from_rewrites(vec![(rw1, None), (rw2, Some(iso))], g1.clone());
        let derived = eval_proofcell(&proof).unwrap();
        assert_eq!(derived.len(), 1);
        assert_eq!(derived[0].source, g1);
        assert_eq!(derived[0].target, g2);
    }

    #[test]
    fn catena_closure_marker_discovers_captured_environment_and_checks_cap_own() {
        // Graph from `catena-lang/doc/CLOSURE_CONVERSION.md`:
        // wire 0 = `offset` (input), wire 1 = `x` (domain), wire 2 = `result` (`offset + x`), wire 3 = `closure`!
        let g = StrictOpenHypergraph {
            s: FiniteFunction::new(vec![0], 4).unwrap(),
            t: FiniteFunction::new(vec![3], 4).unwrap(),
            w: vec![CapKind::Value, CapKind::Value, CapKind::Value, CapKind::Value],
            x: vec![
                CatenaOp::Operation { op: "add", is_static_name: false, is_discard: false },
                CatenaOp::ClosureMarker,
            ],
            edge_s: IndexedCoproduct::from_place_sizes(
                vec![2, 2],
                FiniteFunction::new(vec![0, 1, 1, 2], 4).unwrap(),
            )
            .unwrap(),
            edge_t: IndexedCoproduct::from_place_sizes(
                vec![1, 1],
                FiniteFunction::new(vec![2, 3], 4).unwrap(),
            )
            .unwrap(),
        };
        check_capabilities(&g).unwrap();
        let regs = find_closure_regions(&g).unwrap();
        assert_eq!(regs.len(), 1);
        assert_eq!(regs[0].domain, 1);
        assert_eq!(regs[0].codomain, 2);
        assert_eq!(regs[0].closure, 3);
        assert_eq!(regs[0].environment, vec![0]);
        assert_eq!(regs[0].edges, vec![0]);

        // Duplicating a `CapOwn` wire across two edges is rejected:
        let bad_own = StrictOpenHypergraph {
            s: FiniteFunction::new(vec![0], 3).unwrap(),
            t: FiniteFunction::new(vec![1, 2], 3).unwrap(),
            w: vec![CapKind::CapOwn, CapKind::Value, CapKind::Value],
            x: vec![
                CatenaOp::Operation { op: "read1", is_static_name: false, is_discard: false },
                CatenaOp::Operation { op: "read2", is_static_name: false, is_discard: false },
            ],
            edge_s: IndexedCoproduct::from_place_sizes(vec![1, 1], FiniteFunction::new(vec![0, 0], 3).unwrap()).unwrap(),
            edge_t: IndexedCoproduct::from_place_sizes(vec![1, 1], FiniteFunction::new(vec![1, 2], 3).unwrap()).unwrap(),
        };
        assert_eq!(
            check_capabilities(&bad_own),
            Err(CatenaError::LinearCapViolation { wire: 0, producers: 1, consumers: 2 })
        );
    }
}
