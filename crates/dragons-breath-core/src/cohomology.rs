//! Two-dimensional cochain complexes over `M31` and the cosystolic encoding they carry.
//!
//! A [`Complex`] is a set of vertices, oriented edges and oriented triangles. Cochains live in
//! `C^0 -d0-> C^1 -d1-> C^2`; chains in `C_2 -del2-> C_1 -del1-> C_0`. The coboundaries are the
//! transposes of the boundaries, and `d1 . d0 = 0` ([`Complex::verify_d1_d0_zero`]).
//!
//! The cosystolic encoding of a secret is
//!
//! ```text
//! alpha~ = alpha_harm + d0 phi + e
//! ```
//!
//! with `alpha_harm` a combination of harmonic cocycles (the secret is its coordinates), `phi` an
//! arbitrary gauge 0-cochain and `e` sparse noise. For a closed 1-cycle `gamma` (`del1 gamma = 0`),
//! discrete Stokes gives `<gamma, d0 phi> = <del1 gamma, phi> = 0`, so the period `<gamma, alpha~>`
//! sees the harmonic part and the noise only. The `d1` syndrome of `alpha~` is `d1 e`: a local,
//! weight-3 check per triangle.
//!
//! What this module establishes by exact computation over `M31`: `d1 . d0 = 0`; the cycle basis
//! is closed; the harmonic space has dimension `b1 = dim ker d1 - rank d0`; with zero noise the
//! readout returns the secret exactly for any gauge; every single-edge corruption of a cocycle is
//! flagged by exactly the triangles containing that edge. Nothing here says anything about the
//! hardness of recovering the secret from noisy samples; that is an assumption of the scheme using
//! the encoding.

use alloc::collections::BTreeMap;
use alloc::vec;
use alloc::vec::Vec;

use crate::field::{fadd, fmul, fneg, fsub, lift, finv, Xof};

/// Dense linear algebra over `M31`.
pub mod linalg {
    use super::*;

    /// Reduce `m` (rows of length `cols`) to reduced row echelon form in place; returns the pivot
    /// column of each nonzero row, in row order.
    pub fn rref(m: &mut [Vec<u32>], cols: usize) -> Vec<usize> {
        let mut pivots = Vec::new();
        let mut r = 0;
        for c in 0..cols {
            if r == m.len() {
                break;
            }
            let Some(p) = (r..m.len()).find(|&i| m[i][c] != 0) else { continue };
            m.swap(r, p);
            let inv = finv(m[r][c]);
            for v in m[r][c..].iter_mut() {
                *v = fmul(*v, inv);
            }
            let pivot_row = m[r].clone();
            for (i, row) in m.iter_mut().enumerate() {
                let f = row[c];
                if i == r || f == 0 {
                    continue;
                }
                for (x, &y) in row[c..].iter_mut().zip(&pivot_row[c..]) {
                    *x = fsub(*x, fmul(f, y));
                }
            }
            pivots.push(c);
            r += 1;
        }
        pivots
    }

    pub fn rank(rows: &[Vec<u32>], cols: usize) -> usize {
        let mut m = rows.to_vec();
        rref(&mut m, cols).len()
    }

    /// Basis of `{x : M x = 0}`.
    pub fn nullspace(rows: &[Vec<u32>], cols: usize) -> Vec<Vec<u32>> {
        let mut m = rows.to_vec();
        let pivots = rref(&mut m, cols);
        let mut is_pivot = vec![false; cols];
        for &p in &pivots {
            is_pivot[p] = true;
        }
        let mut out = Vec::new();
        for f in (0..cols).filter(|&c| !is_pivot[c]) {
            let mut x = vec![0u32; cols];
            x[f] = 1;
            for (i, &p) in pivots.iter().enumerate() {
                x[p] = fneg(m[i][f]);
            }
            out.push(x);
        }
        out
    }

    /// Inverse of a square matrix, or `None` if singular.
    pub fn invert(a: &[Vec<u32>]) -> Option<Vec<Vec<u32>>> {
        let n = a.len();
        let mut m: Vec<Vec<u32>> = (0..n)
            .map(|i| {
                let mut r = a[i].clone();
                r.extend((0..n).map(|j| (i == j) as u32));
                r
            })
            .collect();
        let piv = rref(&mut m, 2 * n);
        if piv.len() < n || piv[n - 1] >= n {
            return None;
        }
        Some(m.into_iter().map(|r| r[n..].to_vec()).collect())
    }

    /// Incremental row space: `insert` reports whether a vector was linearly independent of
    /// those inserted before.
    pub struct RowSpace {
        cols: usize,
        rows: Vec<(usize, Vec<u32>)>,
    }

    impl RowSpace {
        pub fn new(cols: usize) -> Self {
            RowSpace { cols, rows: Vec::new() }
        }
        pub fn rank(&self) -> usize {
            self.rows.len()
        }
        pub fn insert(&mut self, mut v: Vec<u32>) -> bool {
            debug_assert_eq!(v.len(), self.cols);
            for (p, row) in &self.rows {
                let f = v[*p];
                if f != 0 {
                    for (x, &y) in v.iter_mut().zip(row) {
                        *x = fsub(*x, fmul(f, y));
                    }
                }
            }
            let Some(p) = v.iter().position(|&x| x != 0) else { return false };
            let inv = finv(v[p]);
            for x in v.iter_mut() {
                *x = fmul(*x, inv);
            }
            self.rows.push((p, v));
            true
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ComplexError {
    /// A triangle uses a vertex pair that is not an edge.
    MissingEdge,
    DuplicateEdge,
    VertexOutOfRange,
    /// The harmonic space did not have the dimension of `H^1` (a characteristic-`p` degeneracy).
    DegenerateHarmonicSpace,
    /// The readout cycles do not separate the harmonic basis.
    DegenerateReadout,
}

/// A closed or open 1-chain with integer coefficients, as `(edge index, +-1)` pairs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cycle {
    pub terms: Vec<(usize, i8)>,
}

impl Cycle {
    pub fn len(&self) -> usize {
        self.terms.len()
    }
    pub fn is_empty(&self) -> bool {
        self.terms.is_empty()
    }
    /// Dense field-valued chain over `num_edges` edges.
    pub fn to_chain(&self, num_edges: usize) -> Vec<u32> {
        let mut c = vec![0u32; num_edges];
        for &(e, s) in &self.terms {
            c[e] = lift(s as i64);
        }
        c
    }
    /// `<gamma, alpha>`.
    pub fn pair(&self, alpha: &[u32]) -> u32 {
        let mut acc = 0;
        for &(e, s) in &self.terms {
            acc = if s > 0 { fadd(acc, alpha[e]) } else { fsub(acc, alpha[e]) };
        }
        acc
    }
}

/// Oriented triangle complex: vertices `0..nv`, edges `tail -> head`, triangles `[v0, v1, v2]`
/// with boundary `[v1,v2] - [v0,v2] + [v0,v1]`.
#[derive(Clone, Debug)]
pub struct Complex {
    pub nv: usize,
    pub edges: Vec<(u32, u32)>,
    pub tris: Vec<[u32; 3]>,
    /// Boundary of each triangle as `(edge, sign)`, in the order `[v1,v2], [v0,v2], [v0,v1]`.
    pub tri_edges: Vec<[(usize, i8); 3]>,
}

impl Complex {
    pub fn new(nv: usize, edges: Vec<(u32, u32)>, tris: Vec<[u32; 3]>) -> Result<Self, ComplexError> {
        let mut index: BTreeMap<(u32, u32), (usize, i8)> = BTreeMap::new();
        for (i, &(u, v)) in edges.iter().enumerate() {
            if u as usize >= nv || v as usize >= nv || u == v {
                return Err(ComplexError::VertexOutOfRange);
            }
            if index.insert((u, v), (i, 1)).is_some() || index.insert((v, u), (i, -1)).is_some() {
                return Err(ComplexError::DuplicateEdge);
            }
        }
        let mut tri_edges = Vec::with_capacity(tris.len());
        for &[a, b, c] in &tris {
            let find = |x: u32, y: u32| index.get(&(x, y)).copied().ok_or(ComplexError::MissingEdge);
            let (e0, s0) = find(b, c)?;
            let (e1, s1) = find(a, c)?;
            let (e2, s2) = find(a, b)?;
            tri_edges.push([(e0, s0), (e1, -s1), (e2, s2)]);
        }
        Ok(Complex { nv, edges, tris, tri_edges })
    }

    pub fn num_edges(&self) -> usize {
        self.edges.len()
    }
    pub fn num_tris(&self) -> usize {
        self.tris.len()
    }

    /// `(d0 phi)(u -> v) = phi(v) - phi(u)`.
    pub fn d0(&self, phi: &[u32]) -> Vec<u32> {
        assert_eq!(phi.len(), self.nv);
        self.edges.iter().map(|&(u, v)| fsub(phi[v as usize], phi[u as usize])).collect()
    }

    /// `(d1 alpha)(t) = sum of signed alpha over the boundary edges of t`.
    pub fn d1(&self, alpha: &[u32]) -> Vec<u32> {
        assert_eq!(alpha.len(), self.edges.len());
        self.tri_edges
            .iter()
            .map(|te| {
                te.iter().fold(0, |acc, &(e, s)| {
                    if s > 0 { fadd(acc, alpha[e]) } else { fsub(acc, alpha[e]) }
                })
            })
            .collect()
    }

    /// `del1 gamma = sum_e gamma_e (head - tail)`, a 0-chain.
    pub fn del1(&self, gamma: &[u32]) -> Vec<u32> {
        assert_eq!(gamma.len(), self.edges.len());
        let mut out = vec![0u32; self.nv];
        for (&(u, v), &g) in self.edges.iter().zip(gamma) {
            out[v as usize] = fadd(out[v as usize], g);
            out[u as usize] = fsub(out[u as usize], g);
        }
        out
    }

    /// `del2 tau = sum_t tau_t * boundary(t)`, a 1-chain.
    pub fn del2(&self, tau: &[u32]) -> Vec<u32> {
        assert_eq!(tau.len(), self.tris.len());
        let mut out = vec![0u32; self.edges.len()];
        for (te, &c) in self.tri_edges.iter().zip(tau) {
            for &(e, s) in te {
                out[e] = if s > 0 { fadd(out[e], c) } else { fsub(out[e], c) };
            }
        }
        out
    }

    /// `d1 . d0 = 0` on every vertex basis cochain (hence as a matrix identity), and
    /// `del1 . del2 = 0` on every triangle basis chain.
    pub fn verify_d1_d0_zero(&self) -> bool {
        let mut phi = vec![0u32; self.nv];
        for v in 0..self.nv {
            phi[v] = 1;
            let ok = self.d1(&self.d0(&phi)).iter().all(|&x| x == 0);
            phi[v] = 0;
            if !ok {
                return false;
            }
        }
        let mut tau = vec![0u32; self.tris.len()];
        for t in 0..self.tris.len() {
            tau[t] = 1;
            let ok = self.del1(&self.del2(&tau)).iter().all(|&x| x == 0);
            tau[t] = 0;
            if !ok {
                return false;
            }
        }
        true
    }

    /// Rows of the `d1` matrix (one per triangle, `num_edges` columns).
    pub fn d1_rows(&self) -> Vec<Vec<u32>> {
        self.tri_edges
            .iter()
            .map(|te| {
                let mut r = vec![0u32; self.edges.len()];
                for &(e, s) in te {
                    r[e] = lift(s as i64);
                }
                r
            })
            .collect()
    }

    /// Rows of the `d0^T = del1` matrix (one per vertex, `num_edges` columns).
    pub fn del1_rows(&self) -> Vec<Vec<u32>> {
        let mut rows = vec![vec![0u32; self.edges.len()]; self.nv];
        for (e, &(u, v)) in self.edges.iter().enumerate() {
            rows[v as usize][e] = 1;
            rows[u as usize][e] = fneg(1);
        }
        rows
    }

    /// Rows of the `d0` matrix (one per edge, `nv` columns).
    fn d0_rows(&self) -> Vec<Vec<u32>> {
        self.edges
            .iter()
            .map(|&(u, v)| {
                let mut r = vec![0u32; self.nv];
                r[v as usize] = 1;
                r[u as usize] = fneg(1);
                r
            })
            .collect()
    }

    pub fn rank_d0(&self) -> usize {
        linalg::rank(&self.d0_rows(), self.nv)
    }
    pub fn rank_d1(&self) -> usize {
        linalg::rank(&self.d1_rows(), self.edges.len())
    }
    /// Number of connected components.
    pub fn components(&self) -> usize {
        self.spanning_forest().1
    }
    /// First Betti number over `M31`: `dim ker d1 - rank d0`.
    pub fn betti1(&self) -> usize {
        self.edges.len() - self.rank_d1() - self.rank_d0()
    }

    /// `(parent edge and direction per vertex, number of components)`; roots have no parent.
    /// A parent entry `(e, up)` means the tree edge `e` joins this vertex to its parent.
    fn spanning_forest(&self) -> (Vec<Option<(usize, u32)>>, usize) {
        let mut adj: Vec<Vec<(usize, u32)>> = vec![Vec::new(); self.nv];
        for (e, &(u, v)) in self.edges.iter().enumerate() {
            adj[u as usize].push((e, v));
            adj[v as usize].push((e, u));
        }
        let mut parent: Vec<Option<(usize, u32)>> = vec![None; self.nv];
        let mut seen = vec![false; self.nv];
        let mut comps = 0;
        for root in 0..self.nv {
            if seen[root] {
                continue;
            }
            comps += 1;
            seen[root] = true;
            let mut queue = vec![root as u32];
            let mut head = 0;
            while head < queue.len() {
                let u = queue[head] as usize;
                head += 1;
                for &(e, v) in &adj[u] {
                    if !seen[v as usize] {
                        seen[v as usize] = true;
                        parent[v as usize] = Some((e, u as u32));
                        queue.push(v);
                    }
                }
            }
        }
        (parent, comps)
    }

    /// Fundamental closed cycles of a BFS spanning forest: one per non-tree edge, so
    /// `E - V + components` cycles forming a basis of `ker del1`.
    pub fn cycle_basis(&self) -> Vec<Cycle> {
        let (parent, _) = self.spanning_forest();
        let mut is_tree = vec![false; self.edges.len()];
        for p in parent.iter().flatten() {
            is_tree[p.0] = true;
        }
        let mut depth = vec![0usize; self.nv];
        for v in 0..self.nv {
            let mut d = 0;
            let mut x = v;
            while let Some((_, p)) = parent[x] {
                d += 1;
                x = p as usize;
            }
            depth[v] = d;
        }
        // Signed tree edge traversed from `v` up to its parent: +1 if stored orientation agrees.
        let up_sign = |v: usize| -> (usize, i8) {
            let (e, p) = parent[v].unwrap();
            let s = if self.edges[e] == (v as u32, p) { 1 } else { -1 };
            (e, s)
        };
        let mut cycles = Vec::new();
        for (e, &(u, v)) in self.edges.iter().enumerate() {
            if is_tree[e] {
                continue;
            }
            // Cycle: e (u -> v), then the tree path from v back to u.
            let mut terms = vec![(e, 1i8)];
            let (mut a, mut b) = (v as usize, u as usize);
            let mut down_from_b: Vec<(usize, i8)> = Vec::new();
            while depth[a] > depth[b] {
                terms.push(up_sign(a));
                a = parent[a].unwrap().1 as usize;
            }
            while depth[b] > depth[a] {
                let (te, s) = up_sign(b);
                down_from_b.push((te, -s));
                b = parent[b].unwrap().1 as usize;
            }
            while a != b {
                terms.push(up_sign(a));
                a = parent[a].unwrap().1 as usize;
                let (te, s) = up_sign(b);
                down_from_b.push((te, -s));
                b = parent[b].unwrap().1 as usize;
            }
            terms.extend(down_from_b.into_iter().rev());
            cycles.push(Cycle { terms });
        }
        cycles
    }

    /// `<gamma, d0 phi>` and `<del1 gamma, phi>` for a chain; they agree for every chain
    /// (discrete Stokes) and both vanish when the chain is closed.
    pub fn stokes_pair(&self, gamma: &Cycle, phi: &[u32]) -> (u32, u32) {
        let lhs = gamma.pair(&self.d0(phi));
        let boundary = self.del1(&gamma.to_chain(self.edges.len()));
        let rhs = boundary.iter().zip(phi).fold(0, |acc, (&b, &p)| fadd(acc, fmul(b, p)));
        (lhs, rhs)
    }

    /// Every closed-cycle basis element has `del1 gamma = 0`.
    pub fn cycles_are_closed(&self, cycles: &[Cycle]) -> bool {
        cycles
            .iter()
            .all(|c| self.del1(&c.to_chain(self.edges.len())).iter().all(|&x| x == 0))
    }
}

/// Triangulated `m x m` torus (`m >= 3`): vertex `(i, j)` has index `i + m j`; per square one
/// horizontal, one vertical and one diagonal edge and two triangles. The horizontal loops
/// `row j` and vertical loops `column i` are edge-disjoint families of homologous cycles.
#[derive(Clone, Debug)]
pub struct Torus {
    pub m: usize,
    pub complex: Complex,
    pub loops_h: Vec<Cycle>,
    pub loops_v: Vec<Cycle>,
}

pub fn torus(m: usize) -> Torus {
    assert!(m >= 3, "torus needs m >= 3 for a simplicial complex");
    let vid = |i: usize, j: usize| ((i % m) + m * (j % m)) as u32;
    let mut edges = Vec::with_capacity(3 * m * m);
    for j in 0..m {
        for i in 0..m {
            edges.push((vid(i, j), vid(i + 1, j)));
            edges.push((vid(i, j), vid(i, j + 1)));
            edges.push((vid(i, j), vid(i + 1, j + 1)));
        }
    }
    let mut tris = Vec::with_capacity(2 * m * m);
    for j in 0..m {
        for i in 0..m {
            tris.push([vid(i, j), vid(i + 1, j), vid(i + 1, j + 1)]);
            tris.push([vid(i, j), vid(i + 1, j + 1), vid(i, j + 1)]);
        }
    }
    let complex = Complex::new(m * m, edges, tris).expect("torus is a valid complex");
    let eid = |i: usize, j: usize, k: usize| 3 * ((i % m) + m * (j % m)) + k;
    let loops_h = (0..m)
        .map(|j| Cycle { terms: (0..m).map(|i| (eid(i, j, 0), 1)).collect() })
        .collect();
    let loops_v = (0..m)
        .map(|i| Cycle { terms: (0..m).map(|j| (eid(i, j, 1), 1)).collect() })
        .collect();
    Torus { m, complex, loops_h, loops_v }
}

/// Cycle graph `C_n` (`n >= 3`) as a complex with no triangles: the one-dimensional analogue.
pub fn cycle_graph(n: usize) -> Complex {
    assert!(n >= 3);
    let edges = (0..n).map(|i| (i as u32, ((i + 1) % n) as u32)).collect();
    Complex::new(n, edges, Vec::new()).expect("cycle graph is a valid complex")
}

/// The cosystolic encoder/decoder for a complex.
#[derive(Clone, Debug)]
pub struct Cosystolic {
    pub complex: Complex,
    /// Basis of `ker d1 cap ker del1`, `b1` vectors of length `num_edges`.
    pub harmonic: Vec<Vec<u32>>,
    pub cycle_basis: Vec<Cycle>,
    /// `b1` cycles from the basis whose period matrix against `harmonic` is invertible.
    pub readout: Vec<Cycle>,
    period_inv: Vec<Vec<u32>>,
}

impl Cosystolic {
    pub fn new(complex: Complex) -> Result<Self, ComplexError> {
        let ne = complex.num_edges();
        let b1 = complex.betti1();
        let mut rows = complex.d1_rows();
        rows.extend(complex.del1_rows());
        let harmonic = linalg::nullspace(&rows, ne);
        if harmonic.len() != b1 {
            return Err(ComplexError::DegenerateHarmonicSpace);
        }
        let cycle_basis = complex.cycle_basis();
        // Choose b1 cycles whose period vectors (against the harmonic basis) are independent.
        let mut space = linalg::RowSpace::new(b1);
        let mut readout = Vec::new();
        let mut p_rows: Vec<Vec<u32>> = Vec::new();
        for c in &cycle_basis {
            if readout.len() == b1 {
                break;
            }
            let row: Vec<u32> = harmonic.iter().map(|h| c.pair(h)).collect();
            if space.insert(row.clone()) {
                readout.push(c.clone());
                p_rows.push(row);
            }
        }
        if readout.len() != b1 {
            return Err(ComplexError::DegenerateReadout);
        }
        let period_inv = if b1 == 0 { Vec::new() } else { linalg::invert(&p_rows).ok_or(ComplexError::DegenerateReadout)? };
        Ok(Cosystolic { complex, harmonic, cycle_basis, readout, period_inv })
    }

    pub fn betti1(&self) -> usize {
        self.harmonic.len()
    }

    /// `alpha~ = sum_j secret_j h_j + d0 phi + e`, with `noise` as `(edge, value)` pairs.
    pub fn encode(&self, secret: &[u32], phi: &[u32], noise: &[(usize, u32)]) -> Vec<u32> {
        assert_eq!(secret.len(), self.betti1());
        let mut a = self.complex.d0(phi);
        for (h, &s) in self.harmonic.iter().zip(secret) {
            for (x, &y) in a.iter_mut().zip(h) {
                *x = fadd(*x, fmul(s, y));
            }
        }
        for &(e, v) in noise {
            a[e] = fadd(a[e], v);
        }
        a
    }

    /// Periods `<gamma_i, alpha>` over the readout cycles.
    pub fn periods(&self, alpha: &[u32]) -> Vec<u32> {
        self.readout.iter().map(|c| c.pair(alpha)).collect()
    }

    /// Harmonic coordinates from per-readout-cycle periods: `s = P^{-1} periods`.
    pub fn solve_periods(&self, periods: &[u32]) -> Vec<u32> {
        self.period_inv
            .iter()
            .map(|row| row.iter().zip(periods).fold(0, |acc, (&a, &b)| fadd(acc, fmul(a, b))))
            .collect()
    }

    /// Exact secret readout when `alpha~` has no noise, for any gauge `phi`.
    pub fn decode(&self, alpha: &[u32]) -> Vec<u32> {
        self.solve_periods(&self.periods(alpha))
    }

    /// `d1 alpha`: the triangle syndrome.
    pub fn syndrome(&self, alpha: &[u32]) -> Vec<u32> {
        self.complex.d1(alpha)
    }
}

/// Decoding by repeated homologous loops (torus): each family reads the same period through
/// edge-disjoint loops, and the most frequent value wins.
impl Torus {
    pub fn cosystolic(&self) -> Result<Cosystolic, ComplexError> {
        Cosystolic::new(self.complex.clone())
    }

    /// `(secret, smallest vote margin)`. The margin is the number of loops agreeing with the
    /// winner minus the runner-up, minimized over the two families; a margin `> 0` means no tie.
    pub fn decode_majority(&self, code: &Cosystolic, alpha: &[u32]) -> (Vec<u32>, usize) {
        assert_eq!(code.betti1(), 2);
        let mut winners = [0u32; 2];
        let mut margin = usize::MAX;
        for (k, family) in [&self.loops_h, &self.loops_v].into_iter().enumerate() {
            let mut tally: Vec<(u32, usize)> = Vec::new();
            for c in family {
                let p = c.pair(alpha);
                match tally.iter_mut().find(|(v, _)| *v == p) {
                    Some(t) => t.1 += 1,
                    None => tally.push((p, 1)),
                }
            }
            tally.sort_by(|a, b| b.1.cmp(&a.1));
            winners[k] = tally[0].0;
            margin = margin.min(tally[0].1 - tally.get(1).map_or(0, |t| t.1));
        }
        // The two reference loops give the period matrix of the harmonic basis.
        let p_rows: Vec<Vec<u32>> = [&self.loops_h[0], &self.loops_v[0]]
            .iter()
            .map(|c| code.harmonic.iter().map(|h| c.pair(h)).collect())
            .collect();
        let inv = linalg::invert(&p_rows).expect("loop period matrix is invertible");
        let secret = inv
            .iter()
            .map(|row| row.iter().zip(&winners).fold(0, |acc, (&a, &b)| fadd(acc, fmul(a, b))))
            .collect();
        (secret, margin)
    }
}

/// Exact detection counts for single-edge corruption of a cocycle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocalTestReport {
    pub edges_tested: usize,
    pub triangles: usize,
    /// Every single-edge corruption produced a nonzero syndrome.
    pub all_detected: bool,
    pub min_detecting_checks: usize,
    pub max_detecting_checks: usize,
    /// Sum over edges of the number of detecting checks; equals `3 * triangles` when every
    /// triangle has three distinct boundary edges.
    pub total_detections: usize,
    /// Triangle/edge incidences where the single triangle's own check flagged the corruption.
    pub triangle_edge_pairs_flagged: usize,
    pub triangle_edge_pairs_tested: usize,
}

/// Corrupt each edge of a random cocycle (random gauge, random harmonic part) by a random nonzero
/// value and count the triangles whose `d1` check fires. Over a field, `d1 e` at a triangle
/// containing the edge is `+-delta`, nonzero for every `delta != 0`.
pub fn local_test_report(code: &Cosystolic, seed: &[u8]) -> LocalTestReport {
    let cx = &code.complex;
    let mut x = Xof::new(&[b"dragons-breath/cohomology/local-test", seed]);
    let secret: Vec<u32> = (0..code.betti1()).map(|_| x.m31()).collect();
    let phi: Vec<u32> = (0..cx.nv).map(|_| x.m31()).collect();
    let base = code.encode(&secret, &phi, &[]);
    assert!(cx.d1(&base).iter().all(|&s| s == 0));
    let (mut min_c, mut max_c, mut total) = (usize::MAX, 0usize, 0usize);
    let mut all = true;
    for e in 0..cx.num_edges() {
        let delta = x.m31_nonzero();
        let mut a = base.clone();
        a[e] = fadd(a[e], delta);
        let flagged = cx.d1(&a).iter().filter(|&&s| s != 0).count();
        all &= flagged > 0;
        min_c = min_c.min(flagged);
        max_c = max_c.max(flagged);
        total += flagged;
    }
    let (mut flagged_pairs, mut tested_pairs) = (0, 0);
    for te in &cx.tri_edges {
        for &(e, _) in te {
            let delta = x.m31_nonzero();
            let mut a = base.clone();
            a[e] = fadd(a[e], delta);
            tested_pairs += 1;
            // The single triangle check at `t` only reads the three boundary edges.
            let s = te.iter().fold(0, |acc, &(f, sg)| if sg > 0 { fadd(acc, a[f]) } else { fsub(acc, a[f]) });
            flagged_pairs += (s != 0) as usize;
        }
    }
    LocalTestReport {
        edges_tested: cx.num_edges(),
        triangles: cx.num_tris(),
        all_detected: all,
        min_detecting_checks: if min_c == usize::MAX { 0 } else { min_c },
        max_detecting_checks: max_c,
        total_detections: total,
        triangle_edge_pairs_flagged: flagged_pairs,
        triangle_edge_pairs_tested: tested_pairs,
    }
}

/// Outcome of random sparse-noise trials on a torus code.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NoiseStudy {
    pub trials: usize,
    pub noise_weight: usize,
    /// The basis readout cycles alone returned the exact secret.
    pub single_cycle_exact: usize,
    /// Majority over the homologous loop families returned the exact secret.
    pub majority_exact: usize,
    /// Trials in which the `d1` syndrome was nonzero.
    pub syndrome_nonzero: usize,
    /// Largest syndrome weight seen (at most `2 * noise_weight`: each edge lies in two triangles
    /// of a closed surface).
    pub max_syndrome_weight: usize,
}

pub fn noise_study(torus: &Torus, code: &Cosystolic, noise_weight: usize, trials: usize, seed: &[u8]) -> NoiseStudy {
    let cx = &code.complex;
    let mut x = Xof::new(&[b"dragons-breath/cohomology/noise-study", seed]);
    let mut out = NoiseStudy {
        trials,
        noise_weight,
        single_cycle_exact: 0,
        majority_exact: 0,
        syndrome_nonzero: 0,
        max_syndrome_weight: 0,
    };
    for _ in 0..trials {
        let secret: Vec<u32> = (0..code.betti1()).map(|_| x.m31()).collect();
        let phi: Vec<u32> = (0..cx.nv).map(|_| x.m31()).collect();
        let mut support: Vec<usize> = Vec::new();
        while support.len() < noise_weight {
            let e = x.below(cx.num_edges() as u64) as usize;
            if !support.contains(&e) {
                support.push(e);
            }
        }
        let noise: Vec<(usize, u32)> = support.iter().map(|&e| (e, x.m31_nonzero())).collect();
        let alpha = code.encode(&secret, &phi, &noise);
        out.single_cycle_exact += (code.decode(&alpha) == secret) as usize;
        out.majority_exact += (torus.decode_majority(code, &alpha).0 == secret) as usize;
        let w = code.syndrome(&alpha).iter().filter(|&&s| s != 0).count();
        out.syndrome_nonzero += (w > 0) as usize;
        out.max_syndrome_weight = out.max_syndrome_weight.max(w);
    }
    out
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ComplexKind {
    Cycle1D,
    Torus2D,
}

/// Syndrome structure of the cocycle code `ker d1 <= C^1` on one concrete complex.
#[derive(Clone, Debug, PartialEq)]
pub struct SyndromeProfile {
    pub kind: ComplexKind,
    /// Torus side `m`, or the cycle length `n`.
    pub size: usize,
    pub vertices: usize,
    pub edges: usize,
    pub triangles: usize,
    /// `dim C^1`: length of the encoded word.
    pub cochain_dim: usize,
    /// `dim ker d1`: dimension of the cocycle code.
    pub code_dim: usize,
    /// `rank d1`: number of independent syndrome bits.
    pub syndrome_dim: usize,
    /// Local checks: one per triangle (zero in one dimension).
    pub num_checks: usize,
    pub min_check_weight: usize,
    pub max_check_weight: usize,
    /// Largest number of checks any single edge participates in.
    pub max_checks_per_edge: usize,
    /// `rank d0`: gauge freedom `d0 phi`.
    pub gauge_dim: usize,
    /// `b1`: harmonic (secret) dimension.
    pub harmonic_dim: usize,
    /// `code_dim / cochain_dim`.
    pub rate: f64,
    /// Length of the shortest loop used to read the harmonic part.
    pub readout_len: usize,
    /// Fewest checks detecting any single-edge corruption (0 means some corruption is invisible).
    pub single_edge_detecting_checks_min: usize,
}

pub fn profile(kind: ComplexKind, size: usize, code: &Cosystolic, readout_len: usize) -> SyndromeProfile {
    let cx = &code.complex;
    let ne = cx.num_edges();
    let rank_d1 = cx.rank_d1();
    let mut per_edge = vec![0usize; ne];
    for te in &cx.tri_edges {
        for &(e, _) in te {
            per_edge[e] += 1;
        }
    }
    SyndromeProfile {
        kind,
        size,
        vertices: cx.nv,
        edges: ne,
        triangles: cx.num_tris(),
        cochain_dim: ne,
        code_dim: ne - rank_d1,
        syndrome_dim: rank_d1,
        num_checks: cx.num_tris(),
        min_check_weight: if cx.num_tris() == 0 { 0 } else { 3 },
        max_check_weight: if cx.num_tris() == 0 { 0 } else { 3 },
        max_checks_per_edge: per_edge.iter().copied().max().unwrap_or(0),
        gauge_dim: cx.rank_d0(),
        harmonic_dim: code.betti1(),
        rate: (ne - rank_d1) as f64 / ne as f64,
        readout_len,
        single_edge_detecting_checks_min: per_edge.iter().copied().min().unwrap_or(0),
    }
}

/// For each torus side `m`: the `m x m` torus profile and the profile of the cycle graph with the
/// same number of edges (`3 m^2`), as `(1D, 2D)`.
pub fn compare_1d_2d(sides: &[usize]) -> Vec<(SyndromeProfile, SyndromeProfile)> {
    sides
        .iter()
        .map(|&m| {
            let t = torus(m);
            let code2 = t.cosystolic().expect("torus code");
            let p2 = profile(ComplexKind::Torus2D, m, &code2, m);
            let n = t.complex.num_edges();
            let code1 = Cosystolic::new(cycle_graph(n)).expect("cycle code");
            let p1 = profile(ComplexKind::Cycle1D, n, &code1, n);
            (p1, p2)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;
    use std::println;

    fn rand_vec(x: &mut Xof, n: usize) -> Vec<u32> {
        (0..n).map(|_| x.m31()).collect()
    }

    #[test]
    fn complex_identities_on_tori_and_cycles() {
        for m in [3usize, 4, 5, 8] {
            let t = torus(m);
            let c = &t.complex;
            assert_eq!((c.nv, c.num_edges(), c.num_tris()), (m * m, 3 * m * m, 2 * m * m));
            assert!(c.verify_d1_d0_zero(), "m={m}");
            // Euler characteristic of the torus
            assert_eq!(c.nv as i64 - c.num_edges() as i64 + c.num_tris() as i64, 0);
            assert_eq!(c.components(), 1);
            assert_eq!(c.betti1(), 2, "b1 of the torus, m={m}");
        }
        let c = cycle_graph(7);
        assert!(c.verify_d1_d0_zero());
        assert_eq!(c.betti1(), 1);
    }

    #[test]
    fn cycle_basis_is_closed_and_complete() {
        for m in [3usize, 6] {
            let t = torus(m);
            let c = &t.complex;
            let basis = c.cycle_basis();
            assert_eq!(basis.len(), c.num_edges() - c.nv + 1);
            assert!(c.cycles_are_closed(&basis));
            assert!(c.cycles_are_closed(&t.loops_h) && c.cycles_are_closed(&t.loops_v));
            // independence: the chains span a space of the full cycle-space dimension
            let rows: Vec<Vec<u32>> = basis.iter().map(|g| g.to_chain(c.num_edges())).collect();
            assert_eq!(linalg::rank(&rows, c.num_edges()), basis.len());
        }
    }

    #[test]
    fn stokes_gauge_cancellation() {
        let t = torus(6);
        let c = &t.complex;
        let mut x = Xof::new(&[b"stokes"]);
        let phi = rand_vec(&mut x, c.nv);
        for g in c.cycle_basis().iter().chain(t.loops_h.iter()).chain(t.loops_v.iter()) {
            let (lhs, rhs) = c.stokes_pair(g, &phi);
            assert_eq!(lhs, rhs);
            assert_eq!(lhs, 0);
        }
        // The adjoint identity holds for open chains too, where it is not zero.
        let open = Cycle { terms: vec![(0, 1)] };
        let (l, r) = c.stokes_pair(&open, &phi);
        assert_eq!(l, r);
        assert_ne!(l, 0);
    }

    #[test]
    fn zero_noise_readout_is_exact_for_any_gauge() {
        for m in [4usize, 6, 8] {
            let t = torus(m);
            let code = t.cosystolic().unwrap();
            let mut x = Xof::new(&[b"readout", &[m as u8]]);
            for _ in 0..20 {
                let secret = rand_vec(&mut x, 2);
                let phi = rand_vec(&mut x, t.complex.nv);
                let a = code.encode(&secret, &phi, &[]);
                assert!(code.syndrome(&a).iter().all(|&s| s == 0));
                assert_eq!(code.decode(&a), secret);
                assert_eq!(t.decode_majority(&code, &a), (secret.clone(), m));
                // gauge changes nothing
                let phi2 = rand_vec(&mut x, t.complex.nv);
                assert_eq!(code.periods(&code.encode(&secret, &phi2, &[])), code.periods(&a));
            }
        }
        // 1D: same story on the cycle graph, with b1 = 1.
        let code = Cosystolic::new(cycle_graph(11)).unwrap();
        let a = code.encode(&[12345], &rand_vec(&mut Xof::new(&[b"c"]), 11), &[]);
        assert_eq!(code.decode(&a), vec![12345]);
    }

    #[test]
    fn single_edge_corruption_detection_counts() {
        for m in [3usize, 4, 8] {
            let t = torus(m);
            let code = t.cosystolic().unwrap();
            let r = local_test_report(&code, b"seed");
            println!("m={m}: {r:?}");
            assert!(r.all_detected);
            assert_eq!((r.min_detecting_checks, r.max_detecting_checks), (2, 2));
            assert_eq!(r.total_detections, 3 * r.triangles);
            assert_eq!(r.triangle_edge_pairs_flagged, r.triangle_edge_pairs_tested);
            assert_eq!(r.triangle_edge_pairs_tested, 3 * r.triangles);
        }
        // 1D has nothing to detect with.
        let code = Cosystolic::new(cycle_graph(9)).unwrap();
        let r = local_test_report(&code, b"seed");
        assert!(!r.all_detected);
        assert_eq!(r.max_detecting_checks, 0);
    }

    #[test]
    fn noise_quantification_majority_beats_single_cycle() {
        let m = 12;
        let t = torus(m);
        let code = t.cosystolic().unwrap();
        for w in [1usize, 3, 5] {
            let s = noise_study(&t, &code, w, 300, b"noise");
            println!("{s:?}");
            // loops in a family are edge-disjoint, so w < m/2 noise edges cannot flip the vote
            assert_eq!(s.majority_exact, s.trials, "w={w}");
            assert!(s.max_syndrome_weight <= 2 * w);
            assert!(s.syndrome_nonzero >= s.trials - s.trials / 20);
            assert!(s.single_cycle_exact <= s.majority_exact);
        }
        let s = noise_study(&t, &code, 5, 300, b"noise");
        assert!(s.single_cycle_exact < s.trials, "a single loop is hit by 5 random edges sometimes");
    }

    #[test]
    fn syndrome_comparison_table() {
        let rows = compare_1d_2d(&[4, 6, 8, 12]);
        for (p1, p2) in &rows {
            println!("{p1:?}\n{p2:?}");
            assert_eq!(p1.edges, p2.edges);
            assert_eq!((p1.syndrome_dim, p1.num_checks, p1.max_check_weight), (0, 0, 0));
            assert_eq!(p1.single_edge_detecting_checks_min, 0);
            assert!((p1.rate - 1.0).abs() < 1e-12);
            // torus: T - 1 independent checks (H^2 = M31), weight-3 triangle checks, edge degree 2
            assert_eq!(p2.num_checks, 2 * p2.size * p2.size);
            assert_eq!(p2.syndrome_dim, p2.num_checks - 1);
            assert_eq!((p2.min_check_weight, p2.max_check_weight), (3, 3));
            assert_eq!((p2.max_checks_per_edge, p2.single_edge_detecting_checks_min), (2, 2));
            assert_eq!(p2.code_dim, p2.gauge_dim + p2.harmonic_dim);
            assert_eq!(p2.harmonic_dim, 2);
            assert!(p2.rate < 1.0);
            assert!(p2.readout_len < p1.readout_len);
        }
    }

    #[test]
    fn rejects_bad_complexes() {
        assert_eq!(Complex::new(3, vec![(0, 1), (1, 2)], vec![[0, 1, 2]]).unwrap_err(), ComplexError::MissingEdge);
        assert_eq!(Complex::new(3, vec![(0, 1), (1, 0)], vec![]).unwrap_err(), ComplexError::DuplicateEdge);
    }

    #[test]
    fn linalg_roundtrips() {
        let mut x = Xof::new(&[b"la"]);
        let a: Vec<Vec<u32>> = (0..6).map(|_| rand_vec(&mut x, 6)).collect();
        let inv = linalg::invert(&a).unwrap();
        for i in 0..6 {
            for j in 0..6 {
                let v = (0..6).fold(0, |acc, k| fadd(acc, fmul(a[i][k], inv[k][j])));
                assert_eq!(v, (i == j) as u32);
            }
        }
        let rows = vec![vec![1, 2, 3], vec![2, 4, 6]];
        assert_eq!(linalg::rank(&rows, 3), 1);
        assert_eq!(linalg::nullspace(&rows, 3).len(), 2);
    }
}
