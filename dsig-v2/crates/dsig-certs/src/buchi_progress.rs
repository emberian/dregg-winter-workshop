//! Packed-word 2-player Büchi / max-parity (`d = 3`) progress-measure liveness certificates.
//!
//! **Soundness** (`Dsig.Emit.Certs.Sound.compileBuchiProgressDescriptor_sound`, composed directly
//! with `Dsig.Kripke.ParityProgress.prog_iff_word` and `progressMeasure_winning`):
//! a satisfying witness certifies that the public initial vertex `v0` lies in `Even`'s winning
//! region of the public 2-player Büchi game, yielding a memoryless strategy `σ` under which every
//! consistent play visits an accepting vertex within every window of `R = 2^logR` steps
//! (`□◇_{< R} F`, hence `□◇ F`), and every consistent cycle visits an accepting vertex.
//!
//! The public statement is the game `(owner, accepting, edges, start)`. The winning region,
//! memoryless strategy `next(v)`, and packed Jurdziński progress measure `rank(v) < R` stay
//! private in the HVZK proof.

use crate::pinned;
use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
use dsig_piop::{PiopDescriptor, PublicInputs, Witness, ZkPiopProof, ZkVerifyError, prove_zk, verify_zk_closed};

pub const PROTOCOL: &[u8] = b"dsig-certs/buchi-progress";

/// Owner of a game vertex (`Dsig.Kripke.ParityProgress.Player`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Player {
    /// Existential / controlled vertex: witness picks one progressing successor `next(v)`.
    Even,
    /// Universal / adversarial vertex: every outgoing edge must stay winning and progress.
    Odd,
}

/// A finite 2-player Büchi game (`max-parity` `d = 3`: accepting = priority `2`, non-accepting = `1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BuchiGame {
    pub num_vertices: usize,
    pub owner: Vec<Player>,
    pub accepting: Vec<bool>,
    pub edges: Vec<(usize, usize)>,
    pub start: usize,
}

/// Private witness: winning region `win`, packed progress measure `rank < R`, and strategy `next`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BuchiWitness {
    pub win: Vec<bool>,
    pub rank: Vec<usize>,
    pub next: Vec<usize>,
}

/// Direct Rust mirror of the Büchi progress-measure validity check.
pub fn check_buchi_progress(game: &BuchiGame, wit: &BuchiWitness, rank_bound: usize) -> bool {
    let n = game.num_vertices;
    if n == 0
        || game.owner.len() != n
        || game.accepting.len() != n
        || game.start >= n
        || wit.win.len() != n
        || wit.rank.len() != n
        || wit.next.len() != n
    {
        return false;
    }
    if !wit.win[game.start] || wit.rank.iter().any(|&r| r >= rank_bound) {
        return false;
    }
    if game.edges.iter().any(|&(u, v)| u >= n || v >= n) {
        return false;
    }
    for v in 0..n {
        if wit.win[v] && game.owner[v] == Player::Even {
            let u = wit.next[v];
            if u >= n || !wit.win[u] || !game.edges.contains(&(v, u)) {
                return false;
            }
            if !game.accepting[v] && !(wit.rank[u] < wit.rank[v]) {
                return false;
            }
        }
    }
    for &(u, v) in &game.edges {
        if wit.win[u] && game.owner[u] == Player::Odd {
            if !wit.win[v] {
                return false;
            }
            if !game.accepting[u] && !(wit.rank[v] < wit.rank[u]) {
                return false;
            }
        }
    }
    true
}

/// Jurdziński small progress-measure lifting synthesizer for 2-player Büchi games.
/// Returns `None` iff `Even` cannot force `□◇ accepting` from `game.start` (or rank exceeds
/// `rank_bound`).
pub fn synthesize(game: &BuchiGame, rank_bound: usize) -> Option<BuchiWitness> {
    let n = game.num_vertices;
    if n == 0 || game.owner.len() != n || game.accepting.len() != n || game.start >= n || rank_bound == 0 {
        return None;
    }
    if game.edges.iter().any(|&(u, v)| u >= n || v >= n) {
        return None;
    }
    let top = rank_bound;
    let mut succ = vec![Vec::new(); n];
    for &(u, v) in &game.edges {
        succ[u].push(v);
    }
    let lift = |acc: bool, r: usize| -> usize {
        if r >= top {
            top
        } else if acc {
            0
        } else {
            (r + 1).min(top)
        }
    };

    let mut rho = vec![0usize; n];
    loop {
        let mut changed = false;
        for v in 0..n {
            if rho[v] >= top {
                continue;
            }
            let target = match game.owner[v] {
                Player::Even => succ[v].iter().map(|&u| lift(game.accepting[v], rho[u])).min().unwrap_or(top),
                Player::Odd => succ[v].iter().map(|&u| lift(game.accepting[v], rho[u])).max().unwrap_or(0),
            };
            if target > rho[v] {
                rho[v] = target;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    if rho[game.start] >= top {
        return None;
    }

    let win: Vec<bool> = rho.iter().map(|&r| r < top).collect();
    let rank: Vec<usize> = rho.iter().map(|&r| if r < top { r } else { 0 }).collect();
    let mut next = vec![0usize; n];
    for v in 0..n {
        if win[v] && game.owner[v] == Player::Even {
            let best = succ[v]
                .iter()
                .copied()
                .find(|&u| win[u] && (game.accepting[v] || rank[u] < rank[v]))?;
            next[v] = best;
        }
    }
    let wit = BuchiWitness { win, rank, next };
    check_buchi_progress(game, &wit, rank_bound).then_some(wit)
}

/// Pinned Büchi progress-measure descriptor (`compileBuchiProgressDescriptor`).
pub struct BuchiProgressCircuit {
    desc: PiopDescriptor,
    nodes: usize,
    edges: usize,
    rank_bound: usize,
}

impl BuchiProgressCircuit {
    /// `compileBuchiProgressDescriptor 4 5 6` (`16` vertices, `32` edges, rank bound `64`).
    pub fn v16_e32_r64() -> Self {
        Self::load(pinned::Pinned::BuchiProgress.load())
    }

    fn load(desc: PiopDescriptor) -> Self {
        let rows = |name: &str| desc.table(name).expect("table").1.rows();
        let (nodes, edges, rank_bound) = (rows("node"), rows("edge"), rows("rng"));
        Self { desc, nodes, edges, rank_bound }
    }

    pub fn descriptor(&self) -> &PiopDescriptor {
        &self.desc
    }

    pub fn vertex_capacity(&self) -> usize {
        self.nodes
    }

    pub fn edge_capacity(&self) -> usize {
        self.edges
    }

    pub fn rank_bound(&self) -> usize {
        self.rank_bound
    }

    /// Pad vertices to `self.nodes` (unused vertices are accepting Even vertices) and edges to
    /// `self.edges` (by repeating the last edge, which leaves `G.succ` unchanged).
    fn pad_game(&self, game: &BuchiGame) -> Option<(Vec<bool>, Vec<bool>, Vec<(usize, usize)>)> {
        if game.num_vertices == 0
            || game.num_vertices > self.nodes
            || game.owner.len() != game.num_vertices
            || game.accepting.len() != game.num_vertices
            || game.start >= game.num_vertices
            || game.edges.is_empty()
            || game.edges.len() > self.edges
            || game.edges.iter().any(|&(u, v)| u >= game.num_vertices || v >= game.num_vertices)
        {
            return None;
        }
        let mut acc = game.accepting.clone();
        acc.resize(self.nodes, true);
        let mut is_odd: Vec<bool> = game.owner.iter().map(|&p| p == Player::Odd).collect();
        is_odd.resize(self.nodes, false);
        let mut edges = game.edges.clone();
        let last = *edges.last()?;
        edges.resize(self.edges, last);
        Some((acc, is_odd, edges))
    }

    /// Synthesize a witness fitting this circuit, or `None` if `Even` has no winning strategy.
    pub fn synthesize(&self, game: &BuchiGame) -> Option<BuchiWitness> {
        let _ = self.pad_game(game)?;
        synthesize(game, self.rank_bound)
    }

    fn public_columns(&self, game: &BuchiGame) -> Option<Vec<(&'static str, &'static str, Vec<Fp>)>> {
        let (acc, is_odd, edges) = self.pad_game(game)?;
        Some(vec![
            ("node", "acc", acc.iter().map(|&b| Fp::from(b)).collect()),
            ("node", "owner", is_odd.iter().map(|&b| Fp::from(b)).collect()),
            ("edge", "src", edges.iter().map(|&(u, _)| Fp::new(u as u64)).collect()),
            ("edge", "dst", edges.iter().map(|&(_, v)| Fp::new(v as u64)).collect()),
            ("start", "v0", vec![Fp::new(game.start as u64), Fp::ZERO]),
        ])
    }

    /// Fill every public and committed column from `(game, wit)` (need not be honest, so falsifier
    /// tests can feed forged witnesses to the prover and verify the verifier rejects them).
    pub fn witness(&self, game: &BuchiGame, wit: &BuchiWitness) -> Witness<'_> {
        let (acc, is_odd, edges) = self.pad_game(game).expect("game fits circuit");
        let mut win = wit.win.clone();
        win.resize(self.nodes, false);
        let mut rank = wit.rank.clone();
        rank.resize(self.nodes, 0);
        let mut next = wit.next.clone();
        next.resize(self.nodes, 0);

        let mut w = Witness::new(&self.desc);
        for (t, c, v) in self.public_columns(game).expect("game fits circuit") {
            w.set(t, c, v).expect("public column");
        }

        let mut even_win = vec![false; self.nodes];
        let mut even_dec = vec![false; self.nodes];
        let mut nxt_rank = vec![0usize; self.nodes];
        let mut m_start = vec![0u64; self.nodes];
        let mut m_nxt = vec![0u64; self.nodes];
        let mut m_esrc = vec![0u64; self.nodes];
        let mut m_edst = vec![0u64; self.nodes];
        let mut m_eve = vec![0u64; self.edges];
        let mut m_rank = vec![0u64; self.rank_bound];
        let mut m_edec = vec![0u64; self.rank_bound];
        let mut m_odec = vec![0u64; self.rank_bound];

        if game.start < self.nodes {
            m_start[game.start] += 1;
        }
        for v in 0..self.nodes {
            if rank[v] < self.rank_bound {
                m_rank[rank[v]] += 1;
            }
            even_win[v] = win[v] && !is_odd[v];
            even_dec[v] = even_win[v] && !acc[v];
            let u = next[v];
            nxt_rank[v] = if u < self.nodes { rank[u] } else { 0 };
            if even_win[v] {
                if u < self.nodes {
                    m_nxt[u] += 1;
                }
                if let Some(e_idx) = edges.iter().position(|&e| e == (v, u)) {
                    m_eve[e_idx] += 1;
                }
            }
            if even_dec[v] && rank[v] > nxt_rank[v] {
                let gap = rank[v] - nxt_rank[v] - 1;
                if gap < self.rank_bound {
                    m_edec[gap] += 1;
                }
            }
        }

        let mut s_win = Vec::with_capacity(self.edges);
        let mut s_acc = Vec::with_capacity(self.edges);
        let mut s_owner = Vec::with_capacity(self.edges);
        let mut s_rank = Vec::with_capacity(self.edges);
        let mut d_win = Vec::with_capacity(self.edges);
        let mut d_rank = Vec::with_capacity(self.edges);
        let mut odd_act = Vec::with_capacity(self.edges);
        let mut odd_dec = Vec::with_capacity(self.edges);

        for &(u, v) in &edges {
            m_esrc[u] += 1;
            m_edst[v] += 1;
            let sw = win[u];
            let sa = acc[u];
            let so = is_odd[u];
            let sr = rank[u];
            let dw = win[v];
            let dr = rank[v];
            let oa = sw && so;
            let od = oa && !sa;
            s_win.push(Fp::from(sw));
            s_acc.push(Fp::from(sa));
            s_owner.push(Fp::from(so));
            s_rank.push(Fp::new(sr as u64));
            d_win.push(Fp::from(dw));
            d_rank.push(Fp::new(dr as u64));
            odd_act.push(Fp::from(oa));
            odd_dec.push(Fp::from(od));
            if od && sr > dr {
                let gap = sr - dr - 1;
                if gap < self.rank_bound {
                    m_odec[gap] += 1;
                }
            }
        }

        let fps = |v: Vec<u64>| v.into_iter().map(Fp::new).collect::<Vec<_>>();
        let fps_usize = |v: &[usize]| v.iter().map(|&x| Fp::new(x as u64)).collect::<Vec<_>>();
        let fps_bool = |v: &[bool]| v.iter().map(|&b| Fp::from(b)).collect::<Vec<_>>();

        let cols: Vec<(&str, &str, Vec<Fp>)> = vec![
            ("node", "win", fps_bool(&win)),
            ("node", "rank", fps_usize(&rank)),
            ("node", "nxt", fps_usize(&next)),
            ("node", "nxt_rank", fps_usize(&nxt_rank)),
            ("node", "even_win", fps_bool(&even_win)),
            ("node", "even_dec", fps_bool(&even_dec)),
            ("node", "m_start", fps(m_start)),
            ("node", "m_nxt", fps(m_nxt)),
            ("node", "m_esrc", fps(m_esrc)),
            ("node", "m_edst", fps(m_edst)),
            ("edge", "s_win", s_win),
            ("edge", "s_acc", s_acc),
            ("edge", "s_owner", s_owner),
            ("edge", "s_rank", s_rank),
            ("edge", "d_win", d_win),
            ("edge", "d_rank", d_rank),
            ("edge", "odd_act", odd_act),
            ("edge", "odd_dec", odd_dec),
            ("edge", "m_eve", fps(m_eve)),
            ("start", "r0", vec![Fp::new(rank[game.start] as u64), Fp::ZERO]),
            ("rng", "m_rank", fps(m_rank)),
            ("rng", "m_edec", fps(m_edec)),
            ("rng", "m_odec", fps(m_odec)),
        ];
        for (t, c, v) in cols {
            w.set(t, c, v).expect("committed column");
        }
        w
    }

    /// HVZK proof of Büchi liveness from `(game, wit)`.
    pub fn prove(&self, game: &BuchiGame, wit: &BuchiWitness, rng: &mut XofRng) -> ZkPiopProof {
        let (proof, keccak) =
            prove_zk(&self.witness(game, wit), rng, &mut Transcript::new(PROTOCOL)).expect("complete witness");
        debug_assert!(keccak.is_empty());
        proof
    }

    /// Verify a Büchi liveness proof against the public `game`.
    pub fn verify(&self, game: &BuchiGame, proof: &ZkPiopProof) -> Result<(), ZkVerifyError> {
        let mut p = PublicInputs::new(&self.desc);
        for (t, c, v) in self.public_columns(game).ok_or(ZkVerifyError::Shape)? {
            p.set(t, c, v).map_err(ZkVerifyError::PublicInputs)?;
        }
        verify_zk_closed(&p, proof, &mut Transcript::new(PROTOCOL))
    }
}
