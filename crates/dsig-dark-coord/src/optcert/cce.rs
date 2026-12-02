//! A mediator for coarse correlated equilibria (and correlated equilibria) of polymatrix games,
//! with an exact check that mirrors Lean's `Dsig.CertCheckers.Cce.checkCce`.
//!
//! **Game.** `n` agents, `m` actions each, utilities
//! `u_i(a) = pref_i(a_i) − Σ_{j≠i} pen_ij(a_i, a_j)` in integers ([`Polymatrix`]).
//!
//! **Equilibrium.** A distribution `μ` over joint profiles, here a list of profiles with natural
//! weights and positive total ([`Weights`]; the inequalities are invariant under positive
//! scaling). It is a *coarse* correlated equilibrium when for every agent `i` and action `a'`
//! `Σ_s μ(s) u_i(a', s_{−i}) ≤ Σ_s μ(s) u_i(s)` (the `n·m` rows of [`check_cce`]), and a
//! correlated equilibrium when the same holds restricted to the profiles with `s_i = a`, for every
//! `a ≠ a'` (the `n·m·(m−1)` rows of [`check_ce`]).
//!
//! **Pipeline.**
//! 1. [`make_game`]: the conjunction-avoidance generator of the probe
//!    (`scripts/probe_optcert/cce_polymatrix.py`), same kinds and distributions, drawn from
//!    [`XofRng`] instead of numpy (so the instances are not numerically the probe's).
//! 2. [`build_pool`]: the support candidates. `T` rounds of Hedge over product strategies, one
//!    profile sampled per round, plus pure Nash equilibria found by best response; duplicates merged.
//! 3. [`margin_lp`]: maximize welfare over distributions on the pool subject to every equilibrium
//!    row holding with slack `≥ δ`. `δ = 0` is the welfare-maximizing equilibrium over the pool,
//!    solved by the dual simplex to an exact vertex (large denominators); `δ > 0` leaves room for
//!    [`round_to_passing_dyadic`] to round `μ` to small natural weights with total `2^k`.
//! 4. [`check_cce`] / [`check_ce`]: the exact check on natural weights.
//! 5. [`Mediator`]: private sampling of one profile and one message per party.
//!
//! What is certified is that `μ` is an exact equilibrium of the game. Welfare optimality holds
//! only relative to the pool (the simplex certificate proves it over the pool, not over all `m^n`
//! profiles).

use super::lp::{Lp, Q, Row, Sense, bits, q};
use super::lp::GapBound;
use super::simplex::SimplexError;
use super::solver::{self, Backend, Certified, SolveError, Warm};
use dsig_field::rng::XofRng;
use num_bigint::{BigInt, BigUint, Sign};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::collections::HashSet;

/// A pure joint profile: one action per agent (Lean `Profile n m`).
pub type Profile = Vec<u16>;

/// A finitely supported `μ` with natural weights (Lean `List (Profile n m × Nat)`).
pub type Weights = Vec<(Profile, BigUint)>;

/// The conjunction game kinds of the probe.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GameKind {
    /// Symmetric penalties `pen_ji = pen_ijᵀ`: an exact potential game, so a pure Nash
    /// equilibrium exists.
    Potential,
    /// Each side's penalty weight drawn independently, and 30% of interacting pairs with the
    /// second side's sign flipped (it gains from co-location: a pursuit or jamming pair).
    General,
}

/// A polymatrix game (Lean `Polymatrix n m`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Polymatrix {
    n: usize,
    m: usize,
    pref: Vec<i64>,
    pen: Vec<i64>,
}

impl Polymatrix {
    /// `pref` is `n × m` row-major, `pen` is `n × n × m × m` (`pen[i][j][a][b]`). The diagonal
    /// blocks `pen[i][i]` are never read. Entries are any `i64`; every payoff below is computed in
    /// `i128`, which holds it exactly: `|u_i| ≤ n·2^63` and `|W| ≤ n²·2^63 < 2^127` for
    /// `n ≤ 2^16` (Lean's `Int` arithmetic, on every game this constructor accepts).
    pub fn new(n: usize, m: usize, pref: Vec<i64>, pen: Vec<i64>) -> Option<Self> {
        let ok = (1..=1usize << 16).contains(&n) && (1..=1usize << 16).contains(&m) && pref.len() == n * m && pen.len() == n * n * m * m;
        ok.then_some(Self { n, m, pref, pen })
    }

    pub fn agents(&self) -> usize {
        self.n
    }

    pub fn actions(&self) -> usize {
        self.m
    }

    pub fn pref(&self, i: usize, a: u16) -> i64 {
        self.pref[i * self.m + a as usize]
    }

    pub fn pen(&self, i: usize, j: usize, a: u16, b: u16) -> i64 {
        self.pen[((i * self.n + j) * self.m + a as usize) * self.m + b as usize]
    }

    /// `u_i(s) = pref_i(s_i) − Σ_{j≠i} pen_ij(s_i, s_j)` (Lean `Polymatrix.util`).
    pub fn util(&self, i: usize, s: &[u16]) -> i128 {
        self.pref(i, s[i]) as i128 - (0..self.n).filter(|&j| j != i).map(|j| self.pen(i, j, s[i], s[j]) as i128).sum::<i128>()
    }

    /// `u_i(a', s_{−i})` read from the tables (Lean `devPay`).
    pub fn dev_pay(&self, i: usize, a2: u16, s: &[u16]) -> i128 {
        self.pref(i, a2) as i128 - (0..self.n).filter(|&j| j != i).map(|j| self.pen(i, j, a2, s[j]) as i128).sum::<i128>()
    }

    pub fn welfare(&self, s: &[u16]) -> i128 {
        (0..self.n).map(|i| self.util(i, s)).sum()
    }

    pub fn is_profile(&self, s: &[u16]) -> bool {
        s.len() == self.n && s.iter().all(|&a| (a as usize) < self.m)
    }

    /// Every profile, in lexicographic order. Only for small games (`m^n` of them).
    pub fn all_profiles(&self) -> Vec<Profile> {
        let total = (0..self.n).fold(1usize, |acc, _| acc * self.m);
        (0..total)
            .map(|mut k| {
                let mut s = vec![0u16; self.n];
                for slot in s.iter_mut().rev() {
                    *slot = (k % self.m) as u16;
                    k /= self.m;
                }
                s
            })
            .collect()
    }
}

/// Agent `i` switches to `a'`; everyone else keeps their action (Lean `deviate`).
pub fn deviate(s: &[u16], i: usize, a2: u16) -> Profile {
    let mut d = s.to_vec();
    d[i] = a2;
    d
}

fn seeded(tag: &[u8], seed: u64) -> XofRng {
    let mut s = [0u8; 32];
    s[..tag.len()].copy_from_slice(tag);
    s[24..].copy_from_slice(&seed.to_le_bytes());
    XofRng::from_seed(s)
}

/// Uniform in `0..k` by rejection.
fn below(rng: &mut XofRng, k: u64) -> u64 {
    let zone = u64::MAX - u64::MAX % k;
    loop {
        let v = rng.next_u64();
        if v < zone {
            return v % k;
        }
    }
}


/// The probe's conjunction game. `pref_i(a)` uniform in `0..50`; each pair `i < j` gets a
/// weight `w ∈ 0..4` (`0`: the pair never interacts) and the base penalty `100` for the same
/// slot, `20` for adjacent slots. `Potential`: `pen_ij = w·base`, `pen_ji = w·baseᵀ`.
/// `General`: `pen_ij = w·base`, `pen_ji = ±w_j·baseᵀ` with `w_j ∈ 0..4` and the minus sign
/// with probability `3/10`.
pub fn make_game(seed: u64, kind: GameKind, n: usize, m: usize) -> Polymatrix {
    let mut rng = seeded(b"dsig-dark-coord cce game", seed);
    let pref: Vec<i64> = (0..n * m).map(|_| below(&mut rng, 50) as i64).collect();
    let mut pen = vec![0i64; n * n * m * m];
    let idx = |i: usize, j: usize, a: usize, b: usize| ((i * n + j) * m + a) * m + b;
    let base = |a: usize, b: usize| match a.abs_diff(b) {
        0 => 100,
        1 => 20,
        _ => 0,
    };
    for i in 0..n {
        for j in i + 1..n {
            let w = below(&mut rng, 4) as i64;
            if w == 0 {
                continue;
            }
            let (wj, sign) = match kind {
                GameKind::Potential => (w, 1),
                GameKind::General => {
                    let wj = below(&mut rng, 4) as i64;
                    let sign = if below(&mut rng, 10) < 3 { -1 } else { 1 };
                    (wj, sign)
                }
            };
            for a in 0..m {
                for b in 0..m {
                    pen[idx(i, j, a, b)] = w * base(a, b);
                    pen[idx(j, i, a, b)] = sign * wj * base(b, a);
                }
            }
        }
    }
    Polymatrix::new(n, m, pref, pen).expect("generator shapes")
}

/// An exact sample from the dyadic quantization of a probability vector: integer weights
/// `⌊p_a·2^32⌉` and a uniform draw below their total, so each action is drawn with probability
/// exactly its weight over the total, with no remainder assigned anywhere. The quantization
/// error (`≤ 2^-33` per action) only perturbs which profiles the pool collects; nothing checked
/// depends on the pool's sampling law (the exact check reads the profiles, not how they were
/// drawn).
fn sample_index(p: &[f64], rng: &mut XofRng) -> u16 {
    let w: Vec<u64> = p.iter().map(|&pa| (pa * (1u64 << 32) as f64).round() as u64).collect();
    let total: u64 = w.iter().sum();
    assert!(total > 0, "a normalized strategy has an entry of at least 1/m");
    let mut r = below(rng, total);
    for (a, &wa) in w.iter().enumerate() {
        if r < wa {
            return a as u16;
        }
        r -= wa;
    }
    unreachable!("r < Σ w")
}

/// `rounds` rounds of Hedge (multiplicative weights on cumulative losses, learning rate
/// `√(8 ln m / T) / 400`, the probe's), every agent against the others' mixed strategies; one
/// profile sampled from the product strategy per round.
pub fn hedge_pool(g: &Polymatrix, rounds: usize, rng: &mut XofRng) -> Vec<Profile> {
    let (n, m) = (g.n, g.m);
    let lr = (8.0 * (m as f64).ln() / rounds.max(1) as f64).sqrt() / 400.0;
    let mut loss = vec![0.0f64; n * m];
    let mut sig = vec![0.0f64; n * m];
    let mut pool = Vec::with_capacity(rounds);
    for _ in 0..rounds {
        for i in 0..n {
            let row = &loss[i * m..(i + 1) * m];
            let lmin = row.iter().copied().fold(f64::INFINITY, f64::min);
            let mut z = 0.0;
            for a in 0..m {
                let e = (-lr * (row[a] - lmin)).exp();
                sig[i * m + a] = e;
                z += e;
            }
            for a in 0..m {
                sig[i * m + a] /= z;
            }
        }
        pool.push((0..n).map(|i| sample_index(&sig[i * m..(i + 1) * m], rng)).collect());
        for i in 0..n {
            for a in 0..m {
                let mut pay = g.pref(i, a as u16) as f64;
                for j in (0..n).filter(|&j| j != i) {
                    for b in 0..m {
                        pay -= g.pen(i, j, a as u16, b as u16) as f64 * sig[j * m + b];
                    }
                }
                loss[i * m + a] -= pay;
            }
        }
    }
    pool
}

/// Best-response dynamics from a uniformly random start: each agent in turn moves to its first
/// strictly best deviation. A pure Nash equilibrium if a full sweep moves nobody within `rounds`.
pub fn best_response_ne(g: &Polymatrix, rng: &mut XofRng, rounds: usize) -> Option<Profile> {
    let mut s: Profile = (0..g.n).map(|_| below(rng, g.m as u64) as u16).collect();
    for _ in 0..rounds {
        let mut moved = false;
        for i in 0..g.n {
            let cur = g.util(i, &s);
            let (best_a, best) = (0..g.m as u16).map(|a| (a, g.dev_pay(i, a, &s))).fold((0, i128::MIN), |acc, x| if x.1 > acc.1 { x } else { acc });
            if best > cur {
                s[i] = best_a;
                moved = true;
            }
        }
        if !moved {
            return Some(s);
        }
    }
    None
}

/// Distinct candidate profiles, in first-seen order.
#[derive(Clone, Debug)]
pub struct Pool {
    pub profiles: Vec<Profile>,
    /// Hedge rounds (one sampled profile each).
    pub rounds: usize,
    /// Distinct pure Nash equilibria among the best-response runs.
    pub pure_ne: Vec<Profile>,
}

/// Hedge for `rounds` rounds plus best response from `ne_starts` random starts (200 sweeps
/// each), both seeded from `seed`.
pub fn build_pool(g: &Polymatrix, seed: u64, rounds: usize, ne_starts: usize) -> Pool {
    let mut hedge_rng = seeded(b"dsig-dark-coord cce hedge", seed);
    let mut ne_rng = seeded(b"dsig-dark-coord cce ne", seed);
    let sampled = hedge_pool(g, rounds, &mut hedge_rng);
    let mut seen = HashSet::new();
    let mut pure_ne = Vec::new();
    for _ in 0..ne_starts {
        if let Some(s) = best_response_ne(g, &mut ne_rng, 200)
            && seen.insert(s.clone())
        {
            pure_ne.push(s);
        }
    }
    let mut seen = HashSet::new();
    let profiles = sampled.into_iter().chain(pure_ne.iter().cloned()).filter(|s| seen.insert(s.clone())).collect();
    Pool { profiles, rounds, pure_ne }
}

/// Which equilibrium rows apply.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Equilibrium {
    /// `n·m` rows: commit to `a'` before seeing the recommendation.
    Cce,
    /// `n·m·(m−1)` rows: switch from a recommended `a` to `a'` after seeing it.
    Ce,
}

/// One equilibrium row: agent `agent` deviating to `to`, either always (`from = None`, CCE) or
/// when recommended `from` (CE).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeviationRow {
    pub agent: usize,
    pub from: Option<u16>,
    pub to: u16,
}

/// The rows in a fixed order: CCE `(i, a')`; CE `(i, a, a')` with `a ≠ a'`.
pub fn constraints(n: usize, m: usize, eq: Equilibrium) -> Vec<DeviationRow> {
    let mut out = Vec::new();
    for agent in 0..n {
        for a in 0..m as u16 {
            match eq {
                Equilibrium::Cce => out.push(DeviationRow { agent, from: None, to: a }),
                Equilibrium::Ce => out.extend((0..m as u16).filter(|&b| b != a).map(|to| DeviationRow { agent, from: Some(a), to })),
            }
        }
    }
    out
}

/// What the deviation of `c` gains at `s`: `u_i(a', s_{−i}) − u_i(s)` if the row applies to `s`,
/// else `0`.
pub fn gain(g: &Polymatrix, c: &DeviationRow, s: &[u16]) -> i128 {
    if c.from.is_some_and(|a| s[c.agent] != a) {
        return 0;
    }
    g.dev_pay(c.agent, c.to, s) - g.util(c.agent, s)
}

#[derive(Clone, Debug, PartialEq)]
pub enum CceError {
    EmptyPool,
    /// Pool entry `k` is not a profile of the game.
    BadProfile(usize),
    NegativeMargin,
    /// This row is `0` on every pool profile, so with `δ > 0` it reads `0 ≤ −δ`: no
    /// distribution on the pool meets it with the margin.
    MarginOnZeroRow(DeviationRow),
    /// No distribution on the pool meets every row with the margin.
    Infeasible,
    Solve(SolveError),
}

/// The welfare LP over the pool, as an [`Lp`] for [`solver::solve`].
#[derive(Clone, Debug)]
pub struct MarginLp {
    pub lp: Lp,
    /// The deviation row of LP row `r + 1` (row `0` is `Σ μ = 1`).
    pub rows: Vec<DeviationRow>,
    /// Rows whose coefficient is `0` on every pool profile. Only at `δ = 0`, where they read
    /// `0 ≤ 0` at every `μ` and are kept out of the LP; at `δ > 0` such a row is refused
    /// ([`CceError::MarginOnZeroRow`]).
    pub exempt: usize,
    pub welfare: Vec<i128>,
}

/// `min −Σ_s W(s) μ_s` over `μ ∈ [0, 1]^pool` with `Σ μ = 1` and, for every equilibrium row,
/// `Σ_s gain(s) μ_s ≤ −δ`. A row that is `0` on every pool profile is `0 ≤ −δ`: dropped (it
/// holds) at `δ = 0`, refused at `δ > 0`, so a solution meets every row with slack `≥ δ`.
pub fn margin_lp(g: &Polymatrix, pool: &[Profile], eq: Equilibrium, delta: &Q) -> Result<MarginLp, CceError> {
    if pool.is_empty() {
        return Err(CceError::EmptyPool);
    }
    if let Some(k) = pool.iter().position(|s| !g.is_profile(s)) {
        return Err(CceError::BadProfile(k));
    }
    if delta.is_negative() {
        return Err(CceError::NegativeMargin);
    }
    let welfare: Vec<i128> = pool.iter().map(|s| g.welfare(s)).collect();
    let mut lp_rows = vec![Row { coeffs: (0..pool.len()).map(|k| (k, q(1))).collect(), sense: Sense::Eq, rhs: q(1) }];
    let mut rows = Vec::new();
    let mut exempt = 0;
    for c in constraints(g.n, g.m, eq) {
        let coeffs: Vec<(usize, Q)> = pool.iter().enumerate().filter_map(|(k, s)| Some(gain(g, &c, s)).filter(|&v| v != 0).map(|v| (k, Q::from_integer(BigInt::from(v))))).collect();
        if coeffs.is_empty() {
            if delta.is_positive() {
                return Err(CceError::MarginOnZeroRow(c));
            }
            exempt += 1;
            continue;
        }
        lp_rows.push(Row { coeffs, sense: Sense::Le, rhs: -delta.clone() });
        rows.push(c);
    }
    let lp = Lp {
        c: welfare.iter().map(|&w| Q::from_integer(BigInt::from(-w))).collect(),
        lo: vec![q(0); pool.len()],
        hi: vec![q(1); pool.len()],
        rows: lp_rows,
    };
    Ok(MarginLp { lp, rows, exempt, welfare })
}

/// Solve the margin LP with any [`solver::Backend`]. The returned certificate passed the exact
/// LP check against the margin LP with `gap`: its `x` is a distribution on the pool meeting every
/// row with slack `≥ δ`, and its welfare is within `gap` of the pool optimum. The dual simplex
/// gives the exact optimal vertex (gap `0`); PDHG gives a repaired dyadic point (run it with
/// [`solver::Tighten::None`]: the margin `δ` is already in the rows; a small `row_margin` on
/// top leaves the repair room to land inside them).
pub fn solve_margin(mlp: &MarginLp, backend: &Backend, gap: &GapBound) -> Result<Certified, CceError> {
    solver::solve(&mlp.lp, backend, gap, &Warm::default()).map_err(|e| match e {
        SolveError::Simplex(SimplexError::RowInfeasibleOnBox(_) | SimplexError::Infeasible) => CceError::Infeasible,
        e => CceError::Solve(e),
    })
}

/// [`solve_margin`] by the dual simplex: the exact optimal vertex.
pub fn solve_margin_exact(mlp: &MarginLp, pivot_cap: usize) -> Result<Certified, CceError> {
    solve_margin(mlp, &Backend::DualSimplex { pivot_cap }, &GapBound::Absolute(q(0)))
}

/// The exact weights `μ_s · lcm(denominators)` of a rational distribution on the pool, zero
/// entries dropped.
pub fn exact_weights(pool: &[Profile], x: &[Q]) -> Weights {
    let den = x.iter().fold(BigInt::one(), |l, v| l.lcm(v.denom()));
    let dq = Q::from_integer(den);
    pool.iter()
        .zip(x)
        .filter(|(_, v)| v.is_positive())
        .map(|(s, v)| (s.clone(), (v * &dq).to_integer().to_biguint().expect("positive")))
        .collect()
}

/// `⌊μ_s 2^k⌋` on every pool profile, the deficit `2^k − Σ` added to the largest entry, so the
/// total is exactly `2^k`. Requires `μ ≥ 0`, `Σ μ = 1`.
pub fn dyadic_weights(pool: &[Profile], x: &[Q], k: u32) -> Weights {
    let scale = Q::from_integer(BigInt::one() << k);
    let mut w: Vec<BigInt> = x.iter().map(|v| (v * &scale).floor().to_integer()).collect();
    let total: BigInt = w.iter().sum();
    let top = (0..x.len()).max_by(|&a, &b| x[a].cmp(&x[b]).then(b.cmp(&a))).expect("nonempty pool");
    w[top] += (BigInt::one() << k) - total;
    pool.iter().zip(w).filter(|(_, v)| v.is_positive()).map(|(s, v)| (s.clone(), v.to_biguint().expect("positive"))).collect()
}

/// The smallest `k ≤ kmax` whose dyadic rounding passes the exact check.
pub fn round_to_passing_dyadic(g: &Polymatrix, pool: &[Profile], x: &[Q], eq: Equilibrium, kmax: u32) -> Option<(u32, Weights)> {
    (0..=kmax).map(|k| (k, dyadic_weights(pool, x, k))).find(|(_, w)| check(g, w, eq).is_ok())
}

/// Why a weighting is not an equilibrium.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Reject {
    /// Entry `k` is not a profile of the game.
    BadProfile(usize),
    /// The weights sum to zero: not a distribution.
    ZeroTotal,
    /// The deviation of this row gains `gain > 0` (in weight units).
    Deviation { constraint: DeviationRow, gain: BigInt },
}

/// `Σ_s μ(s) f(s)` (Lean `wsum`).
fn wsum(mu: &Weights, f: impl Fn(&[u16]) -> i128) -> BigInt {
    mu.iter().map(|(s, w)| BigInt::from_biguint(Sign::Plus, w.clone()) * f(s)).sum()
}

fn total(mu: &Weights) -> BigUint {
    mu.iter().map(|(_, w)| w).sum()
}

fn shape(g: &Polymatrix, mu: &Weights) -> Result<(), Reject> {
    mu.iter().position(|(s, _)| !g.is_profile(s)).map_or(Ok(()), |k| Err(Reject::BadProfile(k)))
}

/// Lean `checkCce`, definition for definition: positive total, and for every `(i, a')`
/// `wsum μ (devPay i a') ≤ wsum μ (util i)`. `Ok` exactly when Lean's `checkCce` is `true`
/// (on well-formed profiles; Lean's types rule out the others).
pub fn check_cce(g: &Polymatrix, mu: &Weights) -> Result<(), Reject> {
    check_cce_by(g, mu, Polymatrix::dev_pay)
}

fn check_cce_by(g: &Polymatrix, mu: &Weights, dev_pay: impl Fn(&Polymatrix, usize, u16, &[u16]) -> i128) -> Result<(), Reject> {
    shape(g, mu)?;
    if total(mu).is_zero() {
        return Err(Reject::ZeroTotal);
    }
    for i in 0..g.n {
        let follow = wsum(mu, |s| g.util(i, s));
        for a2 in 0..g.m as u16 {
            let dev = wsum(mu, |s| dev_pay(g, i, a2, s));
            if dev > follow {
                return Err(Reject::Deviation { constraint: DeviationRow { agent: i, from: None, to: a2 }, gain: dev - &follow });
            }
        }
    }
    Ok(())
}

/// The correlated-equilibrium check: positive total, and for every `(i, a, a' ≠ a)`, over the
/// profiles with `s_i = a`, `wsum (devPay i a') ≤ wsum (util i)`.
pub fn check_ce(g: &Polymatrix, mu: &Weights) -> Result<(), Reject> {
    shape(g, mu)?;
    if total(mu).is_zero() {
        return Err(Reject::ZeroTotal);
    }
    for i in 0..g.n {
        for a in 0..g.m as u16 {
            let given: Weights = mu.iter().filter(|(s, _)| s[i] == a).cloned().collect();
            let follow = wsum(&given, |s| g.util(i, s));
            for a2 in (0..g.m as u16).filter(|&b| b != a) {
                let dev = wsum(&given, |s| g.dev_pay(i, a2, s));
                if dev > follow {
                    return Err(Reject::Deviation { constraint: DeviationRow { agent: i, from: Some(a), to: a2 }, gain: dev - &follow });
                }
            }
        }
    }
    Ok(())
}

pub fn check(g: &Polymatrix, mu: &Weights, eq: Equilibrium) -> Result<(), Reject> {
    match eq {
        Equilibrium::Cce => check_cce(g, mu),
        Equilibrium::Ce => check_ce(g, mu),
    }
}

/// `−Σ_s μ(s) gain(s)` for every row: the slacks the check compares with zero, the integers a
/// lock range-checks.
pub fn slacks(g: &Polymatrix, mu: &Weights, eq: Equilibrium) -> Vec<BigInt> {
    constraints(g.n, g.m, eq).iter().map(|c| -wsum(mu, |s| gain(g, c, s))).collect()
}

/// `Σ_s μ(s) W(s) / Σ_s μ(s)`.
pub fn expected_welfare(g: &Polymatrix, mu: &Weights) -> Q {
    Q::new(wsum(mu, |s| g.welfare(s)), BigInt::from_biguint(Sign::Plus, total(mu)))
}

/// Largest bit size of a weight.
pub fn weight_bits(mu: &Weights) -> u64 {
    mu.iter().map(|(_, w)| w.bits()).max().unwrap_or(0)
}

/// Largest bit size of a slack.
pub fn slack_bits(g: &Polymatrix, mu: &Weights, eq: Equilibrium) -> u64 {
    slacks(g, mu, eq).iter().map(|v| bits(&Q::from_integer(v.clone()))).max().unwrap_or(0)
}

/// Uniform in `0..bound` by rejection on `bound.bits()` random bits.
fn below_big(rng: &mut XofRng, bound: &BigUint) -> BigUint {
    let nbits = bound.bits();
    let mut buf = vec![0u8; nbits.div_ceil(8) as usize];
    loop {
        rng.fill(&mut buf);
        if nbits % 8 != 0 {
            let last = buf.len() - 1;
            buf[last] &= (1u8 << (nbits % 8)) - 1;
        }
        let v = BigUint::from_bytes_le(&buf);
        if &v < bound {
            return v;
        }
    }
}

/// The profile at position `r` of the weights laid end to end: entry `k` owns the `w_k`
/// integers starting at `Σ_{j<k} w_j`. `None` when `r ≥ Σ w`.
pub fn pick<'a>(mu: &'a Weights, r: &BigUint) -> Option<&'a Profile> {
    let mut r = r.clone();
    for (s, w) in mu {
        if &r < w {
            return Some(s);
        }
        r -= w;
    }
    None
}

/// One profile drawn with probability `μ(s) / Σ μ`, exactly: [`pick`] at a uniform position
/// below the total. `None` for a zero total.
pub fn sample<'a>(mu: &'a Weights, rng: &mut XofRng) -> Option<&'a Profile> {
    let t = total(mu);
    if t.is_zero() {
        return None;
    }
    pick(mu, &below_big(rng, &t))
}

/// A party's commitment, made before any recommendation is drawn.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Commit {
    /// Play whatever is recommended.
    Follow,
    /// Opt out and play this fixed action (the CCE deviation).
    Fixed(u16),
}

/// The message to one party.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Message {
    pub party: usize,
    /// The recommended `a_i` for a party that committed to follow; the party's own fixed action
    /// (an echo, independent of the draw) for one that opted out.
    pub action: u16,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MediatorError {
    NotAnEquilibrium(Reject),
    BadParty(usize),
    BadAction(u16),
    AlreadyCommitted(usize),
    /// CCE obedience is ex ante: no recommendation leaves before every party has committed.
    NotAllCommitted,
}

/// The mediator: holds a checked `μ`, collects the commitments, draws one profile, and returns
/// `n` separate messages.
///
/// **What each party learns.** Party `i` receives one [`Message`] carrying `s_i`, the `i`-th
/// coordinate of the drawn profile, and nothing else of the draw: not `μ`, not `s_j` for `j ≠ i`,
/// not the other parties' tables or commitments. Public: `n`, `m`, the equilibrium kind and that
/// `μ` passed the exact check (the mediator refuses one that does not). `s_i` is correlated with
/// `s_{−i}` under `μ`, so a party that knew `μ` would infer a posterior on the others' actions;
/// that is inherent to any correlated recommendation, and `μ` itself depends on everyone's
/// tables. A party that opted out ([`Commit::Fixed`]) receives only the echo of its own action.
///
/// **Commitment.** In [`Equilibrium::Cce`] mode every party must commit before
/// [`Mediator::recommend`]: CCE rows compare following against a fixed action chosen *before*
/// seeing the recommendation, so a party that sees `s_i` first may profit from deviating.
/// In [`Equilibrium::Ce`] mode the rows already cover deviation after seeing `s_i`; commitment
/// is optional and an uncommitted party follows.
pub struct Mediator {
    game: Polymatrix,
    mu: Weights,
    eq: Equilibrium,
    commits: Vec<Option<Commit>>,
}

impl Mediator {
    pub fn new(game: Polymatrix, mu: Weights, eq: Equilibrium) -> Result<Self, MediatorError> {
        check(&game, &mu, eq).map_err(MediatorError::NotAnEquilibrium)?;
        let commits = vec![None; game.n];
        Ok(Self { game, mu, eq, commits })
    }

    pub fn commit(&mut self, party: usize, c: Commit) -> Result<(), MediatorError> {
        let slot = self.commits.get_mut(party).ok_or(MediatorError::BadParty(party))?;
        if let Commit::Fixed(a) = c
            && a as usize >= self.game.m
        {
            return Err(MediatorError::BadAction(a));
        }
        if slot.is_some() {
            return Err(MediatorError::AlreadyCommitted(party));
        }
        *slot = Some(c);
        Ok(())
    }

    /// Draw `s ~ μ` and return one message per party, in party order.
    pub fn recommend(&self, rng: &mut XofRng) -> Result<Vec<Message>, MediatorError> {
        if self.eq == Equilibrium::Cce && self.commits.iter().any(Option::is_none) {
            return Err(MediatorError::NotAllCommitted);
        }
        let s = sample(&self.mu, rng).expect("a checked μ has positive total");
        Ok((0..self.game.n)
            .map(|party| {
                let action = match self.commits[party] {
                    Some(Commit::Fixed(a)) => a,
                    Some(Commit::Follow) | None => s[party],
                };
                Message { party, action }
            })
            .collect())
    }
}

/// Secret-by-secret products (and the other secret operations) of the pipeline in a 3PC over
/// secret-shared tables, counted from the dimensions. `pool` profiles are secret, so every
/// table read at a profile is a secret-index lookup, and the check and PDHG run dense over the
/// pool (which entries vanish depends on secret actions).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SecretCounts {
    /// Hedge: `T·n·(n−1)·m²` (every `pen_ij σ_j` is an `m × m` matrix–vector product, both secret).
    pub hedge_products: u128,
    /// Hedge: `T·n·m` exponentials of secret losses.
    pub hedge_exps: u128,
    /// Hedge: `T·n·m` comparisons to sample each round's profile from the secret strategies.
    pub hedge_sample_comparisons: u128,
    /// The gain matrix: `pool·rows·(n−1)` penalty lookups at secret actions (CCE; CE reads the
    /// same `pool·n·m·(n−1)` entries and selects by the secret `s_i`).
    pub table_lookups: u128,
    /// PDHG: `iters·2·rows·pool` (`Aμ` and `Aᵀy` per iteration, both factors secret).
    pub pdhg_products: u128,
    /// The exact check: `rows·pool` products of secret gains by secret weights.
    pub check_products: u128,
    /// The exact check: one range check per row.
    pub check_range_checks: u128,
    /// Private sampling: `pool` comparisons of a secret uniform against secret prefix sums.
    pub sample_comparisons: u128,
}

pub fn secret_counts(n: usize, m: usize, rounds: usize, pool: usize, pdhg_iters: usize, eq: Equilibrium) -> SecretCounts {
    let (n, m, t, p, it) = (n as u128, m as u128, rounds as u128, pool as u128, pdhg_iters as u128);
    let rows = match eq {
        Equilibrium::Cce => n * m,
        Equilibrium::Ce => n * m * (m - 1),
    };
    SecretCounts {
        hedge_products: t * n * (n - 1) * m * m,
        hedge_exps: t * n * m,
        hedge_sample_comparisons: t * n * m,
        table_lookups: p * n * m * (n - 1),
        pdhg_products: it * 2 * rows * p,
        check_products: rows * p,
        check_range_checks: rows,
        sample_comparisons: p,
    }
}

#[cfg(test)]
#[path = "cce_tests.rs"]
mod tests;
