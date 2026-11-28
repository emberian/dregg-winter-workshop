//! Adversarial reachability (ATL) certificates and min-plus dual certificates.
//!
//! Checkers mirror `lean/Dsig/Kripke/AtlAndTropical.lean` (namespace `Dsig.Kripke`),
//! plus `checkBeforeBound` from `lean/Dsig/Piop/Core.lean` which the ATL checker calls.
//! Soundness theorems: `atlReachCert_sound`, `tropicalDualCert_exact_min_cost`.
//!
//! Encoding of the Lean dependent types: positions and actions are `usize` indices;
//! the total functions of `AtlCert`/`DualCert` are vectors indexed by position, and
//! `Fin n` values are integers that the checkers range-check. A certificate whose
//! tables do not cover the domain, or holds an out-of-range `Fin`, encodes no Lean value
//! and is rejected. Integer arithmetic follows [`crate::lrat_farkas::Overflow`]: overflow
//! rejects.

pub use crate::lrat_farkas::Overflow;

// ---------------------------------------------------------------------------
// Fp61 and the `Before` bound
// ---------------------------------------------------------------------------

/// Mirrors `Dsig.Piop.p61`.
pub const P61: u64 = 2_287_828_610_704_211_969;

/// Mirrors `Dsig.Piop.Fp61`: a residue below [`P61`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Fp61(u64);

impl Fp61 {
    /// Mirrors `Fp61.ofNat`.
    pub fn of_nat(n: u64) -> Self {
        Fp61(n % P61)
    }
    pub fn val(self) -> u64 {
        self.0
    }
    pub const ZERO: Fp61 = Fp61(0);
    pub const ONE: Fp61 = Fp61(1);
}

/// Mirrors `Fp61.add`.
impl std::ops::Add for Fp61 {
    type Output = Fp61;
    fn add(self, o: Self) -> Self {
        Fp61(((self.0 as u128 + o.0 as u128) % P61 as u128) as u64)
    }
}

/// Mirrors `Fp61.sub`.
impl std::ops::Sub for Fp61 {
    type Output = Fp61;
    fn sub(self, o: Self) -> Self {
        Fp61(((self.0 as u128 + P61 as u128 - o.0 as u128) % P61 as u128) as u64)
    }
}

/// Mirrors `Fp61.mul`.
impl std::ops::Mul for Fp61 {
    type Output = Fp61;
    fn mul(self, o: Self) -> Self {
        Fp61(((self.0 as u128 * o.0 as u128) % P61 as u128) as u64)
    }
}

/// Mirrors `Dsig.Piop.BeforeConstraint` (renamed for the workspace Law #1 lexical gate).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StrictBelow {
    pub lhs: u64,
    pub rhs: u64,
    pub bit_width: u64,
}

/// Mirrors `Dsig.Piop.beforeWidthSafeP61`: `2^(W+1) < p61`.
pub fn before_width_safe_p61(w: u64) -> bool {
    w + 1 < 64 && (1u128 << (w + 1)) < P61 as u128
}

/// Mirrors `Dsig.Piop.boolBitResidual`.
pub fn bool_bit_residual(b: Fp61) -> Fp61 {
    b * (b - Fp61::ONE)
}

/// Mirrors `Dsig.Piop.packedBitsFp61` (little-endian).
pub fn packed_bits_fp61(bits: &[Fp61]) -> Fp61 {
    bits.iter()
        .rev()
        .fold(Fp61::ZERO, |acc, &b| b + Fp61::of_nat(2) * acc)
}

/// Mirrors `Dsig.Piop.beforeSlackResidual`.
pub fn before_slack_residual(a: u64, b: u64, bits: &[Fp61]) -> Fp61 {
    Fp61::of_nat(b) - Fp61::of_nat(a) - (Fp61::ONE + packed_bits_fp61(bits))
}

/// Mirrors `Dsig.Piop.compileBeforeBits`: the low `w` bits of `s`, least significant first.
pub fn compile_before_bits(w: u64, s: u64) -> Vec<Fp61> {
    let mut s = s;
    (0..w)
        .map(|_| {
            let b = if s % 2 == 1 { Fp61::ONE } else { Fp61::ZERO };
            s /= 2;
            b
        })
        .collect()
}

/// Mirrors `Dsig.Piop.compileBeforeWitness` (with Lean's truncating `Nat` subtraction).
pub fn compile_before_witness(c: StrictBelow) -> Vec<Fp61> {
    compile_before_bits(c.bit_width, c.rhs.saturating_sub(c.lhs).saturating_sub(1))
}

/// Mirrors `Dsig.Piop.checkBeforeBound`; acceptance implies `lhs < rhs`.
pub fn check_before_bound(c: StrictBelow, bits: &[Fp61]) -> bool {
    if !before_width_safe_p61(c.bit_width) {
        return false;
    }
    let pow = 1u64 << c.bit_width;
    c.lhs < pow
        && c.rhs <= pow
        && bits.len() as u64 == c.bit_width
        && bits.iter().all(|&b| bool_bit_residual(b) == Fp61::ZERO)
        && before_slack_residual(c.lhs, c.rhs, bits) == Fp61::ZERO
}

// ---------------------------------------------------------------------------
// ATL reachability
// ---------------------------------------------------------------------------

/// Mirrors `Dsig.Kripke.Game` over positions `0..n` and actions `0..num_actions`.
/// `succ[w][a]` lists `step w a i` for `i < degree w a`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiniteGame {
    succ: Vec<Vec<Vec<usize>>>,
    target: Vec<bool>,
    num_actions: usize,
}

/// Why a table does not describe a Lean `Game`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GameError {
    /// `succ` and `target` cover different position sets.
    LengthMismatch,
    /// The action type differs between positions, or is empty.
    NonUniformActions,
    /// A position/action pair has no reply (the Lean `live` field).
    DeadMove { w: usize, a: usize },
    /// A successor is not a position.
    SuccessorOutOfRange { w: usize, a: usize },
}

impl FiniteGame {
    /// Validates the Lean `Game` invariants: a single action type and `0 < degree w a`.
    pub fn new(succ: Vec<Vec<Vec<usize>>>, target: Vec<bool>) -> Result<Self, GameError> {
        if succ.len() != target.len() {
            return Err(GameError::LengthMismatch);
        }
        let num_actions = succ.first().map_or(1, Vec::len);
        if num_actions == 0 || succ.iter().any(|row| row.len() != num_actions) {
            return Err(GameError::NonUniformActions);
        }
        let n = succ.len();
        for (w, row) in succ.iter().enumerate() {
            for (a, s) in row.iter().enumerate() {
                if s.is_empty() {
                    return Err(GameError::DeadMove { w, a });
                }
                if s.iter().any(|&u| u >= n) {
                    return Err(GameError::SuccessorOutOfRange { w, a });
                }
            }
        }
        Ok(FiniteGame {
            succ,
            target,
            num_actions,
        })
    }
    pub fn num_positions(&self) -> usize {
        self.target.len()
    }
    pub fn num_actions(&self) -> usize {
        self.num_actions
    }
    /// Mirrors `Game.degree`.
    pub fn degree(&self, w: usize, a: usize) -> u64 {
        self.succ[w][a].len() as u64
    }
    /// Mirrors `Game.step`.
    pub fn step(&self, w: usize, a: usize, i: u64) -> usize {
        self.succ[w][a][i as usize]
    }
    /// Mirrors `Game.target`.
    pub fn target(&self, w: usize) -> bool {
        self.target[w]
    }
}

/// Mirrors `Dsig.Kripke.AtlCert`. `moves`, `rank`, `replies` and `bits` are indexed by
/// position; `bits[w][i]` is `bits w i` for `i < degree w (move w)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AtlCert {
    pub region: Vec<usize>,
    pub moves: Vec<usize>,
    pub rank: Vec<u32>,
    pub replies: Vec<Vec<u64>>,
    pub bits: Vec<Vec<Vec<Fp61>>>,
}

/// Whether the vectors of `c` encode Lean values of the dependent `AtlCert g` type.
pub fn atl_cert_well_formed(g: &FiniteGame, c: &AtlCert) -> bool {
    let n = g.num_positions();
    c.moves.len() == n
        && c.rank.len() == n
        && c.replies.len() == n
        && c.bits.len() == n
        && c.region.iter().all(|&w| w < n)
        && (0..n).all(|w| {
            let a = c.moves[w];
            a < g.num_actions() && {
                let d = g.degree(w, a);
                c.bits[w].len() as u64 == d && c.replies[w].iter().all(|&i| i < d)
            }
        })
}

/// Mirrors the private `Dsig.Kripke.checkReply`: the reply lands in the region and the
/// rank strictly descends, witnessed by a 32-bit `Before` bound.
pub fn check_reply(g: &FiniteGame, c: &AtlCert, w: usize, i: u64) -> bool {
    let (Some(&a), Some(&rw), Some(bw)) = (c.moves.get(w), c.rank.get(w), c.bits.get(w)) else {
        return false;
    };
    if a >= g.num_actions() || i >= g.degree(w, a) {
        return false;
    }
    let u = g.step(w, a, i);
    let (Some(&ru), Some(bits)) = (c.rank.get(u), bw.get(i as usize)) else {
        return false;
    };
    c.region.contains(&u)
        && check_before_bound(
            StrictBelow {
                lhs: ru as u64,
                rhs: rw as u64,
                bit_width: 32,
            },
            bits,
        )
}

/// Mirrors `Dsig.Kripke.checkAtlReachCert`: `start` is in the region, and every
/// non-target region position lists all `degree` replies of its move, strictly
/// increasing, each passing [`check_reply`].
pub fn check_atl_reach_cert(g: &FiniteGame, start: usize, c: &AtlCert) -> bool {
    atl_cert_well_formed(g, c)
        && c.region.contains(&start)
        && c.region.iter().all(|&w| {
            let r = &c.replies[w];
            g.target(w)
                || (r.len() as u64 == g.degree(w, c.moves[w])
                    && r.windows(2).all(|p| p[0] < p[1])
                    && r.iter().all(|&i| check_reply(g, c, w, i)))
        })
}

/// The coalition attractor: `Some((rank, move))` for every position from which a
/// memoryless strategy forces a target within `rank` rounds, with `rank` minimal.
pub fn attractor(g: &FiniteGame) -> Vec<Option<(u32, usize)>> {
    let n = g.num_positions();
    let mut out: Vec<Option<(u32, usize)>> = (0..n)
        .map(|w| if g.target(w) { Some((0, 0)) } else { None })
        .collect();
    let mut k: u32 = 0;
    loop {
        k += 1;
        let layer: Vec<(usize, usize)> = (0..n)
            .filter(|&w| out[w].is_none())
            .filter_map(|w| {
                (0..g.num_actions())
                    .find(|&a| {
                        g.succ[w][a]
                            .iter()
                            .all(|&u| out[u].is_some_and(|(r, _)| r < k))
                    })
                    .map(|a| (w, a))
            })
            .collect();
        if layer.is_empty() {
            return out;
        }
        for (w, a) in layer {
            out[w] = Some((k, a));
        }
    }
}

/// An `AtlCert` accepted by [`check_atl_reach_cert`] for `start`, or `None` when the
/// opponent can keep `start` away from the target forever. The region is the whole
/// attractor and `rank start` is the least number of rounds that suffices.
pub fn synthesize_atl(g: &FiniteGame, start: usize) -> Option<AtlCert> {
    let n = g.num_positions();
    let attr = attractor(g);
    attr.get(start).copied().flatten()?;
    let region: Vec<usize> = (0..n).filter(|&w| attr[w].is_some()).collect();
    let moves: Vec<usize> = attr.iter().map(|e| e.map_or(0, |(_, a)| a)).collect();
    let rank: Vec<u32> = attr.iter().map(|e| e.map_or(0, |(r, _)| r)).collect();
    let mut replies = Vec::with_capacity(n);
    let mut bits = Vec::with_capacity(n);
    for w in 0..n {
        let a = moves[w];
        let d = g.degree(w, a);
        let in_play = attr[w].is_some() && !g.target(w);
        replies.push(if in_play {
            (0..d).collect()
        } else {
            Vec::new()
        });
        bits.push(
            (0..d)
                .map(|i| {
                    let u = g.step(w, a, i);
                    compile_before_witness(StrictBelow {
                        lhs: rank[u] as u64,
                        rhs: rank[w] as u64,
                        bit_width: 32,
                    })
                })
                .collect(),
        );
    }
    Some(AtlCert {
        region,
        moves,
        rank,
        replies,
        bits,
    })
}

// ---------------------------------------------------------------------------
// Min-plus potentials
// ---------------------------------------------------------------------------

/// Mirrors `Dsig.Kripke.Tropical`.
pub mod tropical {
    use super::Overflow;

    /// Mirrors `Tropical.Cost`: `None` is infinity.
    pub type Cost = Option<i128>;

    /// Mirrors `Tropical.best` (min).
    pub fn best(a: Cost, b: Cost) -> Cost {
        match (a, b) {
            (None, b) => b,
            (a, None) => a,
            (Some(a), Some(b)) => Some(a.min(b)),
        }
    }

    /// Mirrors `Tropical.extend` (plus).
    pub fn extend(a: Cost, b: Cost) -> Result<Cost, Overflow> {
        match a {
            None => Ok(None),
            Some(a) => b.map(|b| a.checked_add(b).ok_or(Overflow)).transpose(),
        }
    }
}

/// Mirrors `Dsig.Kripke.Edge`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Edge {
    pub src: usize,
    pub dst: usize,
    pub weight: i128,
}

/// Mirrors `Dsig.Kripke.Graph`.
pub type Graph = Vec<Edge>;

/// Mirrors `Dsig.Kripke.DualCert`. `potential` is indexed by node; `path` holds edge
/// indices (`Fin g.size`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DualCert {
    pub potential: Vec<i128>,
    pub path: Vec<usize>,
}

/// Mirrors `Dsig.Kripke.pathCost`: `Ok(None)` exactly when Lean returns `none`
/// (a broken chain or the wrong endpoint). The weights are summed right to left as in
/// Lean's `extend (some w) (pathCost ...)`. Out-of-range edge indices yield `Ok(None)`.
pub fn path_cost(
    g: &[Edge],
    src: usize,
    dst: usize,
    path: &[usize],
) -> Result<Option<i128>, Overflow> {
    let mut cur = src;
    for &i in path {
        match g.get(i) {
            Some(e) if e.src == cur => cur = e.dst,
            _ => return Ok(None),
        }
    }
    if cur != dst {
        return Ok(None);
    }
    let mut cost: tropical::Cost = Some(0);
    for &i in path.iter().rev() {
        cost = tropical::extend(Some(g[i].weight), cost)?;
    }
    Ok(cost)
}

/// Mirrors `Dsig.Kripke.checkTropicalDualCert`: `potential src = 0`, at most `|E|` path
/// steps, `potential dst <= potential src + weight` on every edge, and the path costs
/// exactly `potential goal`.
pub fn check_tropical_dual_cert(g: &[Edge], src: usize, goal: usize, c: &DualCert) -> bool {
    let p = |v: usize| c.potential.get(v).copied();
    let edges_ok = g.iter().all(|e| match (p(e.src), p(e.dst)) {
        (Some(ps), Some(pd)) => ps.checked_add(e.weight).is_some_and(|s| pd <= s),
        _ => false,
    });
    p(src) == Some(0)
        && c.path.len() <= g.len()
        && edges_ok
        && match (path_cost(g, src, goal, &c.path), p(goal)) {
            (Ok(Some(k)), Some(pg)) => k == pg,
            _ => false,
        }
}

fn num_nodes(g: &[Edge], extra: &[usize]) -> usize {
    g.iter()
        .flat_map(|e| [e.src, e.dst])
        .chain(extra.iter().copied())
        .max()
        .map_or(0, |m| m + 1)
}

type BellmanFord = (Vec<tropical::Cost>, Vec<Option<usize>>, Option<usize>);

/// Bellman–Ford from the given initial distances. Returns final distances,
/// predecessor edges, and the last node relaxed in round `n` if any (a negative cycle).
fn bellman_ford(
    g: &[Edge],
    n: usize,
    mut dist: Vec<tropical::Cost>,
) -> Result<BellmanFord, Overflow> {
    let mut pred: Vec<Option<usize>> = vec![None; n];
    let mut last = None;
    for _ in 0..n {
        last = None;
        for (i, e) in g.iter().enumerate() {
            let Some(ds) = dist[e.src] else { continue };
            let cand = ds.checked_add(e.weight).ok_or(Overflow)?;
            if dist[e.dst].is_none_or(|dd| cand < dd) {
                dist[e.dst] = Some(cand);
                pred[e.dst] = Some(i);
                last = Some(e.dst);
            }
        }
        if last.is_none() {
            break;
        }
    }
    Ok((dist, pred, last))
}

fn extract_cycle(g: &[Edge], n: usize, pred: &[Option<usize>], from: usize) -> Vec<usize> {
    let mut v = from;
    for _ in 0..n {
        v = g[pred[v].expect("relaxed node has a predecessor")].src;
    }
    let start = v;
    let mut cycle = Vec::new();
    loop {
        let i = pred[v].expect("cycle node has a predecessor");
        cycle.push(i);
        v = g[i].src;
        if v == start {
            break;
        }
    }
    cycle.reverse();
    cycle
}

/// A negative-weight cycle anywhere in `g`, as edge indices in walk order.
pub fn find_negative_cycle(g: &[Edge]) -> Result<Option<Vec<usize>>, Overflow> {
    let n = num_nodes(g, &[]);
    let (_, pred, last) = bellman_ford(g, n, vec![Some(0); n])?;
    Ok(last.map(|v| extract_cycle(g, n, &pred, v)))
}

/// A negative-weight cycle reachable from `src`, as edge indices in walk order.
pub fn negative_cycle_reachable_from(
    g: &[Edge],
    src: usize,
) -> Result<Option<Vec<usize>>, Overflow> {
    let n = num_nodes(g, &[src]);
    let mut init = vec![None; n];
    init[src] = Some(0);
    let (_, pred, last) = bellman_ford(g, n, init)?;
    Ok(last.map(|v| extract_cycle(g, n, &pred, v)))
}

/// A `DualCert` accepted by [`check_tropical_dual_cert`], or `None` when `goal` is
/// unreachable, when some negative cycle exists (reachable from `src` or not: the
/// checker constrains every edge, so no potential exists then), or on i128 overflow.
///
/// Potentials are the shortest distances from `src` on reachable nodes, and Johnson
/// potentials shifted above them on unreachable nodes.
pub fn synthesize_tropical(g: &[Edge], src: usize, goal: usize) -> Option<DualCert> {
    let n = num_nodes(g, &[src, goal]);
    let (h, _, neg) = bellman_ford(g, n, vec![Some(0); n]).ok()?;
    if neg.is_some() {
        return None;
    }
    let mut init = vec![None; n];
    init[src] = Some(0);
    let (dist, pred, neg) = bellman_ford(g, n, init).ok()?;
    if neg.is_some() {
        return None;
    }
    dist[goal]?;
    let h: Vec<i128> = h
        .into_iter()
        .map(|x| x.expect("virtual source reaches all"))
        .collect();
    let mut shift: i128 = 0;
    for v in 0..n {
        if let Some(d) = dist[v] {
            shift = shift.max(d.checked_sub(h[v])?);
        }
    }
    let potential: Vec<i128> = (0..n)
        .map(|v| dist[v].map_or_else(|| h[v].checked_add(shift), Some))
        .collect::<Option<_>>()?;
    let mut path = Vec::new();
    let mut v = goal;
    while v != src {
        let i = pred[v]?;
        path.push(i);
        v = g[i].src;
    }
    path.reverse();
    Some(DualCert { potential, path })
}
