//! Exact shortest-path cost, proved in zero knowledge from a potential certificate.
//!
//! **Certificate** (`Dsig.Kripke.checkTropicalDualCert`, sound by
//! `tropicalDualCert_exact_min_cost`): potentials with `potential src = 0`, `potential dst <=
//! potential src + weight` on every edge, and a path from `src` to `goal` costing `potential
//! goal`. [`crate::atl_tropical::synthesize_tropical`] produces one.
//!
//! **Proof** ([`TropicalDualCircuit`]): the Lean generator
//! `Dsig.Emit.Certs.compileTropicalDualDescriptor` compiles that check into a `dsig-piop`
//! descriptor. The graph, `src`, `goal` and the claimed cost are public; the potentials and the
//! path stay private. Integers are field elements read in `[-half, half)`, `half =
//! 2^(range_bits - 1)`, and every slack `pot src + w - pot dst` must be below `2^range_bits`.

use crate::atl_tropical::{DualCert, Edge, synthesize_tropical};
use crate::pinned;
use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
use dsig_piop::{PiopDescriptor, PublicInputs, Witness, ZkPiopProof, ZkVerifyError, prove_zk, verify_zk_closed};

pub const PROTOCOL: &[u8] = b"dsig-certs/tropical-dual";

/// The field encoding of an integer.
pub fn int_fp(x: i128) -> Fp {
    let m = Fp::new((x.unsigned_abs() % dsig_field::fp::P as u128) as u64);
    if x < 0 { Fp::ZERO - m } else { m }
}

/// The public statement: the shortest walk from `src` to `goal` in `graph` costs exactly `cost`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TropicalStatement {
    pub graph: Vec<Edge>,
    pub src: usize,
    pub goal: usize,
    pub cost: i128,
}

/// The committed certificate as the descriptor sees it: one potential per node row and the
/// path's edge set as one bit per edge row. Need not be honest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TropicalAssignment {
    pub potential: Vec<i128>,
    pub on: Vec<bool>,
}

/// A pinned tropical-dual descriptor and its dimensions.
pub struct TropicalDualCircuit {
    desc: PiopDescriptor,
    edges: usize,
    nodes: usize,
    range_bits: u32,
}

impl TropicalDualCircuit {
    /// `compileTropicalDualDescriptor 4 3 10`.
    pub fn e16_v8() -> Self {
        Self::load(pinned::Pinned::TropicalDualE16V8.load(), 10)
    }

    fn load(desc: PiopDescriptor, range_bits: u32) -> Self {
        let rows = |name: &str| desc.table(name).expect("table").1.rows();
        let (edges, nodes) = (rows("edge"), rows("node"));
        assert_eq!(rows("rng"), 1 << range_bits, "range table matches range_bits");
        Self { desc, edges, nodes, range_bits }
    }

    pub fn descriptor(&self) -> &PiopDescriptor {
        &self.desc
    }

    pub fn edge_capacity(&self) -> usize {
        self.edges
    }

    pub fn node_capacity(&self) -> usize {
        self.nodes
    }

    /// Integers are read in `[-half, half)`.
    pub fn half(&self) -> i128 {
        1 << (self.range_bits - 1)
    }

    fn in_window(&self, x: i128) -> bool {
        -self.half() <= x && x < self.half()
    }

    /// The graph as the descriptor's edge rows: padded with zero-weight self-loops at node 0,
    /// which change no walk cost. `None` when the graph does not fit.
    pub fn padded_graph(&self, s: &TropicalStatement) -> Option<Vec<Edge>> {
        let fits = s.graph.len() <= self.edges
            && self.in_window(s.cost)
            && s.src < self.nodes
            && s.goal < self.nodes
            && s.graph.iter().all(|e| e.src < self.nodes && e.dst < self.nodes && self.in_window(e.weight));
        fits.then(|| {
            let mut g = s.graph.clone();
            g.resize(self.edges, Edge { src: 0, dst: 0, weight: 0 });
            g
        })
    }

    /// The statement and assignment for the shortest `src -> goal` walk, from
    /// [`synthesize_tropical`]. `None` when no certificate exists or it does not fit the window.
    pub fn synthesize(&self, graph: &[Edge], src: usize, goal: usize) -> Option<(TropicalStatement, TropicalAssignment)> {
        let cert = synthesize_tropical(graph, src, goal)?;
        let stmt = TropicalStatement { graph: graph.to_vec(), src, goal, cost: cert.potential[goal] };
        let asg = self.assignment(&stmt, &cert)?;
        Some((stmt, asg))
    }

    /// The descriptor assignment of a `DualCert` (potentials of absent nodes are 0). `None`
    /// when the path repeats an edge, or a potential or slack leaves the window.
    pub fn assignment(&self, s: &TropicalStatement, c: &DualCert) -> Option<TropicalAssignment> {
        let g = self.padded_graph(s)?;
        let mut potential = vec![0i128; self.nodes];
        for (v, &p) in c.potential.iter().enumerate() {
            if v < self.nodes {
                potential[v] = p;
            } else if p != 0 {
                return None;
            }
        }
        let mut on = vec![false; self.edges];
        for &i in &c.path {
            if i >= s.graph.len() || std::mem::replace(&mut on[i], true) {
                return None;
            }
        }
        let fits = potential.iter().all(|&p| self.in_window(p))
            && g.iter().all(|e| {
                let slack = potential[e.src] + e.weight - potential[e.dst];
                (0..1 << self.range_bits).contains(&slack)
            });
        fits.then_some(TropicalAssignment { potential, on })
    }

    fn public_columns(&self, s: &TropicalStatement, g: &[Edge]) -> Vec<(&'static str, &'static str, Vec<Fp>)> {
        vec![
            ("edge", "src", g.iter().map(|e| Fp::new(e.src as u64)).collect()),
            ("edge", "dst", g.iter().map(|e| Fp::new(e.dst as u64)).collect()),
            ("edge", "w", g.iter().map(|e| int_fp(e.weight)).collect()),
            ("bnd", "node", vec![Fp::new(s.src as u64), Fp::new(s.goal as u64)]),
            ("bnd", "val", vec![Fp::ZERO, int_fp(s.cost)]),
        ]
    }

    /// Fill every committed column from `a`; multiplicities count only in-range values, so a
    /// dishonest assignment still yields a complete witness.
    pub fn witness(&self, s: &TropicalStatement, a: &TropicalAssignment) -> Witness<'_> {
        let g = self.padded_graph(s).expect("statement fits the descriptor");
        let mut w = Witness::new(&self.desc);
        for (t, c, v) in self.public_columns(s, &g) {
            w.set(t, c, v).expect("public column");
        }
        let pot = |v: usize| a.potential[v];
        let range = 1usize << self.range_bits;
        let half = self.half();
        let mut m_src = vec![0u64; self.nodes];
        let mut m_dst = vec![0u64; self.nodes];
        let mut m_end = vec![0u64; self.nodes];
        let (mut m_pot, mut m_w, mut m_edge) = (vec![0u64; range], vec![0u64; range], vec![0u64; range]);
        let bump = |m: &mut Vec<u64>, x: i128| {
            if (0..range as i128).contains(&x) {
                m[x as usize] += 1;
            }
        };
        for e in &g {
            m_src[e.src] += 1;
            m_dst[e.dst] += 1;
            bump(&mut m_w, e.weight + half);
            bump(&mut m_edge, pot(e.src) + e.weight - pot(e.dst));
        }
        for v in 0..self.nodes {
            bump(&mut m_pot, pot(v) + half);
        }
        m_end[s.src] += 1;
        m_end[s.goal] += 1;
        let fps = |v: Vec<u64>| v.into_iter().map(Fp::new).collect::<Vec<_>>();
        let cols: Vec<(&str, &str, Vec<Fp>)> = vec![
            ("edge", "ps", g.iter().map(|e| int_fp(pot(e.src))).collect()),
            ("edge", "pd", g.iter().map(|e| int_fp(pot(e.dst))).collect()),
            ("edge", "on", a.on.iter().map(|&b| Fp::from(b)).collect()),
            ("node", "pot", (0..self.nodes).map(|v| int_fp(pot(v))).collect()),
            ("node", "m_src", fps(m_src)),
            ("node", "m_dst", fps(m_dst)),
            ("node", "m_end", fps(m_end)),
            ("rng", "m_pot", fps(m_pot)),
            ("rng", "m_w", fps(m_w)),
            ("rng", "m_edge", fps(m_edge)),
        ];
        for (t, c, v) in cols {
            w.set(t, c, v).expect("committed column");
        }
        w
    }

    /// HVZK proof of `stmt` from the (possibly dishonest) assignment `a`.
    pub fn prove(&self, s: &TropicalStatement, a: &TropicalAssignment, rng: &mut XofRng) -> ZkPiopProof {
        let (proof, keccak) =
            prove_zk(&self.witness(s, a), rng, &mut Transcript::new(PROTOCOL)).expect("complete witness");
        debug_assert!(keccak.is_empty());
        proof
    }

    pub fn verify(&self, s: &TropicalStatement, proof: &ZkPiopProof) -> Result<(), ZkVerifyError> {
        let g = self.padded_graph(s).ok_or(ZkVerifyError::Shape)?;
        let mut p = PublicInputs::new(&self.desc);
        for (t, c, v) in self.public_columns(s, &g) {
            p.set(t, c, v).map_err(ZkVerifyError::PublicInputs)?;
        }
        verify_zk_closed(&p, proof, &mut Transcript::new(PROTOCOL))
    }
}
