//! The n×n assignment problem as an exact [`Lp`], a deterministic instance generator, and an
//! exact shortest-augmenting-path solver that also serves as the polish step.
//!
//! **Arithmetic.** Costs and warm-start potentials are `i64`; potentials, reduced costs and sums
//! are `i128` ([`Pot`]). Initially `|v| = |min_i(c − u0)| < 2^64` and `|u| < 2^65`. During the
//! searches `u` only increases, `v` only decreases, a column's `v` changes only while it is
//! matched or the search root, and every search ends at a column that was never matched, so
//! `u_i ≤ c_ij − v_j(initial) < 2^65` for that column and `v_j = c_ij − u_i` on matched pairs:
//! every potential stays below `2^66` and every reduced cost below `2^68`, for any `n`. Claimed
//! bounds are summed in `Q`.
//!
//! **Program.** Variables `x_ij ∈ [0, 1]` (index `i·n + j`), cost `c_ij`, `n` row rows
//! `Σ_j x_ij = 1` followed by `n` column rows `Σ_i x_ij = 1`, all equalities.
//!
//! **Duals.** The textbook dual is `max Σu + Σv` subject to `u_i + v_j ≤ c_ij`. In the sign
//! convention of [`super::lp`] (`r = c + Aᵀy`, `D(y) = −bᵀy + Σ min(r·lo, r·hi)`) it is
//! `y_i = −u_i` on row `i` and `y_{n+j} = −v_j` on column `j`: then `r_ij = c_ij − u_i − v_j`
//! and `D(y) = Σu + Σv + Σ_ij min(0, r_ij)`. A feasible dual (`r ≥ 0`) has `D = Σu + Σv`; an
//! infeasible one is charged `|r_ij|` per violated pair by the box, so `D(y)` is always a valid
//! lower bound and what a dual *claims* (`Σu + Σv`) is checked against it by
//! [`check_dual_claim`].
//!
//! **Solver** ([`solve_from`]). Potentials `u, v` with `u_i + v_j ≤ c_ij` and a partial matching
//! on tight pairs (`u_i + v_j = c_ij`); each free row is matched by one Dijkstra-like search over
//! reduced costs (the Hungarian / Jonker–Volgenant augmentation), which keeps both invariants.
//! At the end the matching is perfect and every matched pair is tight, so `Σu + Σv` equals the
//! matching's cost: an exact optimal primal–dual pair. A cold start ([`solve`]) uses column
//! reduction; a warm start takes any row potentials (e.g. rounded Sinkhorn potentials).

use super::lp::{CertError, GapBound, Lp, LpCertificate, Q, Row, Sense, Verified, q};
use dsig_field::rng::XofRng;
use num_bigint::BigInt;

/// Potentials, reduced costs and cost sums.
pub type Pot = i128;

/// The exact rational of a [`Pot`].
pub fn qp(v: Pot) -> Q {
    Q::from_integer(BigInt::from(v))
}
use num_traits::{One, Zero};

/// An n×n assignment instance with integer costs, row-major.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Assignment {
    pub n: usize,
    pub c: Vec<i64>,
}

/// Instance families of the measurement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Family {
    /// Costs uniform in `[0, C]`.
    Uniform { c_max: i64 },
    /// Costs uniform over `levels` values `{0, step, 2·step, …}`: many ties, a non-vertex
    /// optimal face, many optimal permutations.
    Tied { levels: i64, step: i64 },
}

impl Family {
    pub fn label(&self) -> String {
        match self {
            Family::Uniform { c_max } => format!("uniform-{c_max}"),
            Family::Tied { levels, step } => format!("tied-{levels}x{step}"),
        }
    }

    pub fn c_max(&self) -> i64 {
        match self {
            Family::Uniform { c_max } => *c_max,
            Family::Tied { levels, step } => (levels - 1) * step,
        }
    }

    fn tag(&self) -> [u8; 9] {
        let (k, a, b) = match self {
            Family::Uniform { c_max } => (0u8, *c_max, 0),
            Family::Tied { levels, step } => (1u8, *levels, *step),
        };
        let mut t = [0u8; 9];
        t[0] = k;
        t[1..5].copy_from_slice(&(a as u32).to_le_bytes());
        t[5..9].copy_from_slice(&(b as u32).to_le_bytes());
        t
    }
}

/// A uniform integer in `[0, m)` by rejection (no modulo bias).
fn below(rng: &mut XofRng, m: u64) -> u64 {
    let zone = u64::MAX - u64::MAX % m;
    loop {
        let v = rng.next_u64();
        if v < zone {
            return v % m;
        }
    }
}

fn rng_for(domain: &[u8], n: usize, tag: &[u8], seed: u64) -> XofRng {
    let mut s = [0u8; 32];
    let d = domain.len().min(8);
    s[..d].copy_from_slice(&domain[..d]);
    s[8..12].copy_from_slice(&(n as u32).to_le_bytes());
    s[12..12 + tag.len()].copy_from_slice(tag);
    s[24..32].copy_from_slice(&seed.to_le_bytes());
    XofRng::from_seed(s)
}

impl Assignment {
    pub fn new(n: usize, c: Vec<i64>) -> Self {
        assert_eq!(c.len(), n * n, "cost matrix must be n×n");
        Self { n, c }
    }

    /// The deterministic instance `(n, family, seed)`.
    pub fn generate(n: usize, family: Family, seed: u64) -> Self {
        let mut rng = rng_for(b"asg-inst", n, &family.tag(), seed);
        let c = (0..n * n)
            .map(|_| match family {
                Family::Uniform { c_max } => below(&mut rng, c_max as u64 + 1) as i64,
                Family::Tied { levels, step } => below(&mut rng, levels as u64) as i64 * step,
            })
            .collect();
        Self { n, c }
    }

    pub fn cost(&self, i: usize, j: usize) -> i64 {
        self.c[i * self.n + j]
    }

    pub fn c_max(&self) -> i64 {
        self.c.iter().copied().max().unwrap_or(0)
    }

    /// Cost of `perm` (row `i` → column `perm[i]`).
    pub fn perm_cost(&self, perm: &[usize]) -> Pot {
        perm.iter().enumerate().map(|(i, &j)| self.cost(i, j) as Pot).sum()
    }

    pub fn to_lp(&self) -> Lp {
        let n = self.n;
        let mut rows = Vec::with_capacity(2 * n);
        for i in 0..n {
            rows.push(Row { coeffs: (0..n).map(|j| (i * n + j, Q::one())).collect(), sense: Sense::Eq, rhs: Q::one() });
        }
        for j in 0..n {
            rows.push(Row { coeffs: (0..n).map(|i| (i * n + j, Q::one())).collect(), sense: Sense::Eq, rhs: Q::one() });
        }
        Lp { c: self.c.iter().map(|&v| q(v)).collect(), lo: vec![Q::zero(); n * n], hi: vec![Q::one(); n * n], rows }
    }

    /// The assignment instance whose [`Assignment::to_lp`] is exactly `lp` (same variable
    /// order, rows, boxes, and integer costs that fit `i64`), or `None`. A backend that takes
    /// this path certifies against `lp` itself, since the two programs are identical.
    pub fn from_lp(lp: &Lp) -> Option<Self> {
        use num_traits::ToPrimitive;
        let nn = lp.vars();
        let n = (nn as f64).sqrt().round() as usize;
        if n * n != nn || lp.rows.len() != 2 * n {
            return None;
        }
        let c = lp.c.iter().map(|v| v.is_integer().then(|| v.to_integer().to_i64()).flatten()).collect::<Option<Vec<i64>>>()?;
        let a = Self { n, c };
        let same_rows = lp.rows.iter().zip(&a.to_lp().rows).all(|(r, s)| r.sense == s.sense && r.rhs == s.rhs && r.coeffs == s.coeffs);
        let boxes = lp.lo.iter().all(Q::is_zero) && lp.hi.iter().all(Q::is_one) && lp.lo.len() == nn && lp.hi.len() == nn;
        (same_rows && boxes).then_some(a)
    }

    /// `v_j = min_i (c_ij − u_i)`: the largest column potentials feasible with `u`.
    pub fn column_min(&self, u: &[Pot]) -> Vec<Pot> {
        let n = self.n;
        let mut v = vec![Pot::MAX; n];
        for i in 0..n {
            let row = &self.c[i * n..(i + 1) * n];
            for (vj, &c) in v.iter_mut().zip(row) {
                *vj = (*vj).min(c as Pot - u[i]);
            }
        }
        v
    }

    /// `u_i = min_j (c_ij − v_j)`.
    pub fn row_min(&self, v: &[Pot]) -> Vec<Pot> {
        let n = self.n;
        (0..n).map(|i| self.c[i * n..(i + 1) * n].iter().zip(v).map(|(&c, &vj)| c as Pot - vj).min().unwrap()).collect()
    }
}

/// The LP certificate of a permutation `perm` and integer duals `(u, v)`.
pub fn certificate(n: usize, perm: &[usize], u: &[Pot], v: &[Pot]) -> LpCertificate {
    let mut x = vec![Q::zero(); n * n];
    for (i, &j) in perm.iter().enumerate() {
        x[i * n + j] = Q::one();
    }
    let y = u.iter().chain(v).map(|&p| -qp(p)).collect();
    LpCertificate { x, y }
}

/// The certificate check with gap `0`: `x` is a feasible point of the assignment LP whose cost
/// equals the dual bound. When it passes, `primal` is the exact optimum.
pub fn check_optimal(lp: &Lp, cert: &LpCertificate) -> Result<Verified, CertError> {
    cert.check(lp, &GapBound::Absolute(Q::zero()))
}

#[derive(Clone, Debug, PartialEq)]
pub enum DualClaimError {
    Shape,
    /// The exact bound `D(y)` is below the claimed `Σu + Σv`: some `u_i + v_j > c_ij`.
    BelowClaim { claimed: Q, bound: Q },
}

/// A claimed lower bound `Σu + Σv` from duals `(u, v)`: accepted only when the exact dual bound
/// `D(y)` of [`Lp::dual_bound`] reaches it.
pub fn check_dual_claim(lp: &Lp, u: &[Pot], v: &[Pot]) -> Result<Q, DualClaimError> {
    if u.len() + v.len() != lp.rows.len() {
        return Err(DualClaimError::Shape);
    }
    let y: Vec<Q> = u.iter().chain(v).map(|&p| -qp(p)).collect();
    let claimed = u.iter().chain(v).fold(Q::zero(), |acc, &p| acc + qp(p));
    let bound = lp.dual_bound(&y);
    if bound < claimed {
        return Err(DualClaimError::BelowClaim { claimed, bound });
    }
    Ok(claimed)
}

/// An exact optimal assignment with its duals and how much search it took.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Solution {
    /// Row `i` → column `perm[i]`.
    pub perm: Vec<usize>,
    pub cost: Pot,
    pub u: Vec<Pot>,
    pub v: Vec<Pot>,
    /// Rows left free by the initial tight matching, each matched by one augmenting search.
    pub augmentations: usize,
    /// Dual updates with a positive step inside the searches (each is one `O(n)` pass).
    pub dual_steps: usize,
    /// Columns scanned over all searches (each scan is `O(n)` reduced-cost evaluations).
    pub scans: usize,
}

const FREE: usize = usize::MAX;

/// Cold start: `u = 0`, column reduction.
pub fn solve(a: &Assignment) -> Solution {
    solve_from(a, &vec![0; a.n])
}

/// Warm start from row potentials `u0` (any integers): `v = column_min(u0)`, then `u` is raised
/// to `row_min(v)` (both keep feasibility, neither lowers `Σu + Σv`), a greedy matching on tight
/// pairs, and one augmenting search per row it leaves free.
pub fn solve_from(a: &Assignment, u0: &[i64]) -> Solution {
    solve_guided(a, u0, None)
}

/// [`solve_from`] whose initial matching takes tight pairs in decreasing `score` (row-major
/// `n²`, e.g. a Sinkhorn log-plan; ties by index) instead of row order with the first tight
/// column. The score only orders the greedy step; the result is optimal for any score.
pub fn solve_guided(a: &Assignment, u0: &[i64], score: Option<&[f64]>) -> Solution {
    let n = a.n;
    assert_eq!(u0.len(), n);
    let u0: Vec<Pot> = u0.iter().map(|&x| x as Pot).collect();
    let mut v = a.column_min(&u0);
    let mut u = a.row_min(&v);
    // p[j] = row matched to column j; slot n is the search root
    let mut p = vec![FREE; n + 1];
    let mut row_of = vec![FREE; n];
    match score {
        None => {
            for i in 0..n {
                if let Some(j) = (0..n).find(|&j| p[j] == FREE && a.cost(i, j) as Pot - u[i] - v[j] == 0) {
                    p[j] = i;
                    row_of[i] = j;
                }
            }
        }
        Some(score) => {
            assert_eq!(score.len(), n * n);
            let mut tight: Vec<usize> = (0..n * n).filter(|&k| a.c[k] as Pot - u[k / n] - v[k % n] == 0).collect();
            tight.sort_by(|&x, &y| score[y].total_cmp(&score[x]).then(x.cmp(&y)));
            for k in tight {
                let (i, j) = (k / n, k % n);
                if row_of[i] == FREE && p[j] == FREE {
                    p[j] = i;
                    row_of[i] = j;
                }
            }
        }
    }
    let free: Vec<usize> = (0..n).filter(|&i| row_of[i] == FREE).collect();
    let mut sol_steps = 0;
    let mut scans = 0;
    let mut v_ext = v.clone();
    v_ext.push(0);
    let mut minv = vec![Pot::MAX; n + 1];
    let mut used = vec![false; n + 1];
    let mut way = vec![n; n + 1];
    for &root in &free {
        p[n] = root;
        v_ext[n] = 0;
        let mut j0 = n;
        minv.fill(Pot::MAX);
        used.fill(false);
        loop {
            used[j0] = true;
            scans += 1;
            let i0 = p[j0];
            let mut delta = Pot::MAX;
            let mut j1 = FREE;
            for j in 0..n {
                if used[j] {
                    continue;
                }
                let cur = a.cost(i0, j) as Pot - u[i0] - v_ext[j];
                if cur < minv[j] {
                    minv[j] = cur;
                    way[j] = j0;
                }
                if minv[j] < delta {
                    delta = minv[j];
                    j1 = j;
                }
            }
            debug_assert!(delta >= 0 && j1 != FREE);
            if delta > 0 {
                sol_steps += 1;
            }
            for j in 0..=n {
                if used[j] {
                    u[p[j]] += delta;
                    v_ext[j] -= delta;
                } else {
                    minv[j] -= delta;
                }
            }
            j0 = j1;
            if p[j0] == FREE {
                break;
            }
        }
        loop {
            let j1 = way[j0];
            p[j0] = p[j1];
            j0 = j1;
            if j0 == n {
                break;
            }
        }
    }
    v_ext.truncate(n);
    v = v_ext;
    let mut perm = vec![FREE; n];
    for j in 0..n {
        perm[p[j]] = j;
    }
    let cost = a.perm_cost(&perm);
    Solution { perm, cost, u, v, augmentations: free.len(), dual_steps: sol_steps, scans }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::optcert::simplex;

    fn brute_force(a: &Assignment) -> Pot {
        fn go(a: &Assignment, i: usize, taken: &mut Vec<bool>, acc: Pot, best: &mut Pot) {
            if i == a.n {
                *best = (*best).min(acc);
                return;
            }
            for j in 0..a.n {
                if !taken[j] {
                    taken[j] = true;
                    go(a, i + 1, taken, acc + a.cost(i, j) as Pot, best);
                    taken[j] = false;
                }
            }
        }
        let mut best = Pot::MAX;
        go(a, 0, &mut vec![false; a.n], 0, &mut best);
        best
    }

    fn is_permutation(perm: &[usize]) -> bool {
        let mut seen = vec![false; perm.len()];
        perm.iter().all(|&j| j < perm.len() && !std::mem::replace(&mut seen[j], true))
    }

    #[test]
    fn solver_matches_exhaustive_search_on_small_instances() {
        for n in 1..=7 {
            for (k, fam) in [Family::Uniform { c_max: 100 }, Family::Tied { levels: 3, step: 5 }].into_iter().enumerate() {
                for seed in 0..6 {
                    let a = Assignment::generate(n, fam, seed);
                    let s = solve(&a);
                    assert!(is_permutation(&s.perm), "n={n} fam={k} seed={seed}");
                    assert_eq!(s.cost, brute_force(&a), "n={n} fam={k} seed={seed}");
                    assert_eq!(s.u.iter().sum::<Pot>() + s.v.iter().sum::<Pot>(), s.cost);
                }
            }
        }
    }

    #[test]
    fn solver_matches_the_dual_simplex_on_the_lp() {
        for seed in 0..4 {
            let a = Assignment::generate(6, Family::Uniform { c_max: 1000 }, seed);
            let lp = a.to_lp();
            let r = simplex::solve(&lp, None, 10_000).unwrap();
            assert_eq!(lp.objective(&r.certificate.x), qp(solve(&a).cost), "seed={seed}");
        }
    }

    #[test]
    fn solver_certificate_passes_the_exact_check() {
        for fam in [Family::Uniform { c_max: 10_000 }, Family::Tied { levels: 4, step: 1 }] {
            let a = Assignment::generate(24, fam, 3);
            let s = solve(&a);
            let lp = a.to_lp();
            let v = check_optimal(&lp, &certificate(a.n, &s.perm, &s.u, &s.v)).unwrap();
            assert_eq!(v.primal, qp(s.cost));
        }
    }

    #[test]
    fn warm_start_from_optimal_duals_needs_no_dual_step() {
        let a = Assignment::generate(32, Family::Uniform { c_max: 1000 }, 9);
        let cold = solve(&a);
        let warm = solve_from(&a, &cold.u.iter().map(|&x| i64::try_from(x).unwrap()).collect::<Vec<_>>());
        assert_eq!(warm.cost, cold.cost);
        assert_eq!(warm.dual_steps, 0);
        // a far-off start still ends optimal
        let far: Vec<i64> = (0..a.n as i64).map(|i| 5000 - 300 * i).collect();
        assert_eq!(solve_from(&a, &far).cost, cold.cost);
    }

    #[test]
    fn guided_matching_stays_optimal_under_an_adversarial_score() {
        let a = Assignment::generate(40, Family::Tied { levels: 4, step: 3 }, 1);
        let cold = solve(&a);
        // a score that prefers the most expensive pairs
        let score: Vec<f64> = a.c.iter().map(|&c| c as f64).collect();
        let g = solve_guided(&a, &vec![0; a.n], Some(&score));
        assert_eq!(g.cost, cold.cost);
        assert!(is_permutation(&g.perm));
        assert_eq!(g.u.iter().sum::<Pot>() + g.v.iter().sum::<Pot>(), g.cost);
    }

    #[test]
    fn generator_is_deterministic_and_seed_sensitive() {
        let f = Family::Uniform { c_max: 100 };
        assert_eq!(Assignment::generate(16, f, 1), Assignment::generate(16, f, 1));
        assert_ne!(Assignment::generate(16, f, 1), Assignment::generate(16, f, 2));
        assert_ne!(Assignment::generate(16, f, 1).c, Assignment::generate(16, Family::Uniform { c_max: 1000 }, 1).c);
        let t = Assignment::generate(64, Family::Tied { levels: 3, step: 7 }, 0);
        assert!(t.c.iter().all(|&c| c == 0 || c == 7 || c == 14));
    }

    #[test]
    fn from_lp_recovers_the_instance_and_refuses_a_changed_program() {
        let a = Assignment::generate(9, Family::Uniform { c_max: 1000 }, 2);
        let lp = a.to_lp();
        assert_eq!(Assignment::from_lp(&lp), Some(a.clone()));
        let mut rhs = lp.clone();
        rhs.rows[4].rhs = q(2);
        assert_eq!(Assignment::from_lp(&rhs), None);
        let mut frac = lp.clone();
        frac.c[3] = crate::optcert::lp::q_frac(1, 2);
        assert_eq!(Assignment::from_lp(&frac), None);
        let mut boxed = lp.clone();
        boxed.hi[0] = q(2);
        assert_eq!(Assignment::from_lp(&boxed), None);
        let mut le = lp;
        le.rows[11].sense = Sense::Le;
        assert_eq!(Assignment::from_lp(&le), None);
    }

    #[test]
    fn warm_start_from_potentials_at_the_end_of_i64_still_returns_the_optimum() {
        let a = Assignment::new(2, vec![16, 21, 11, 24]);
        let s = solve_from(&a, &[-40, i64::MAX]);
        assert_eq!((s.perm, s.cost), (vec![1, 0], 32));
        assert_eq!(s.u.iter().sum::<Pot>() + s.v.iter().sum::<Pot>(), 32);
    }

    #[test]
    fn cost_of_a_permutation_of_i64_max_costs_is_exact() {
        let a = Assignment::new(2, vec![i64::MAX; 4]);
        let s = solve(&a);
        assert_eq!(s.cost, 2 * i64::MAX as Pot);
        assert_eq!(check_optimal(&a.to_lp(), &certificate(2, &s.perm, &s.u, &s.v)).unwrap().primal, qp(2 * i64::MAX as Pot));
    }

    // ---- negative tests: each certificate below is wrong in one named way ----

    #[test]
    fn rejects_a_dual_claim_whose_sum_leaves_i64() {
        let a = Assignment::new(1, vec![0]);
        let err = check_dual_claim(&a.to_lp(), &[i64::MAX as Pot], &[1]).unwrap_err();
        assert_eq!(err, DualClaimError::BelowClaim { claimed: qp(1 << 63), bound: q(0) });
    }

    /// Row 0 has two tight pairs at the optimal duals `u = v = 0`.
    fn two_tight() -> Assignment {
        Assignment::new(3, vec![0, 0, 5, 5, 0, 5, 5, 5, 0])
    }

    #[test]
    fn rejects_a_dual_claim_with_one_row_potential_raised_by_one() {
        let a = Assignment::generate(20, Family::Uniform { c_max: 1000 }, 4);
        let s = solve(&a);
        let lp = a.to_lp();
        assert_eq!(check_dual_claim(&lp, &s.u, &s.v), Ok(qp(s.cost)));
        for i in [0, 7, 19] {
            let mut u = s.u.clone();
            u[i] += 1;
            let err = check_dual_claim(&lp, &u, &s.v).unwrap_err();
            assert!(matches!(err, DualClaimError::BelowClaim { ref claimed, .. } if *claimed == qp(s.cost + 1)), "{err:?}");
        }
    }

    #[test]
    fn rejects_an_optimal_permutation_whose_raised_dual_drops_the_bound_below_it() {
        let a = two_tight();
        let lp = a.to_lp();
        let (perm, v) = (vec![0, 1, 2], vec![0, 0, 0]);
        assert!(check_optimal(&lp, &certificate(3, &perm, &[0, 0, 0], &v)).is_ok());
        let err = check_optimal(&lp, &certificate(3, &perm, &[1, 0, 0], &v)).unwrap_err();
        assert_eq!(err, CertError::Gap { primal: q(0), dual: q(-1) });
    }

    #[test]
    fn rejects_a_valid_but_suboptimal_permutation_claimed_at_gap_zero() {
        let a = Assignment::generate(16, Family::Uniform { c_max: 100 }, 5);
        let s = solve(&a);
        let lp = a.to_lp();
        // the first transposition of the optimum that strictly costs more
        let worse = (0..a.n)
            .flat_map(|i| (i + 1..a.n).map(move |k| (i, k)))
            .map(|(i, k)| {
                let mut p = s.perm.clone();
                p.swap(i, k);
                p
            })
            .find(|p| a.perm_cost(p) > s.cost)
            .unwrap();
        assert!(is_permutation(&worse));
        let err = check_optimal(&lp, &certificate(a.n, &worse, &s.u, &s.v)).unwrap_err();
        assert_eq!(err, CertError::Gap { primal: qp(a.perm_cost(&worse)), dual: qp(s.cost) });
    }

    #[test]
    fn rejects_a_map_that_sends_two_rows_to_one_column() {
        let a = Assignment::generate(12, Family::Uniform { c_max: 100 }, 6);
        let s = solve(&a);
        let lp = a.to_lp();
        let mut p = s.perm.clone();
        p[1] = p[0];
        let err = check_optimal(&lp, &certificate(a.n, &p, &s.u, &s.v)).unwrap_err();
        let n = a.n;
        // column `perm[0]` now sums to 2 and column `perm[1]` to 0; the check scans rows in order,
        // so it names whichever of the two column rows comes first
        assert_eq!(err, CertError::RowViolated(n + s.perm[0].min(s.perm[1])));
    }

    #[test]
    fn rejects_a_point_that_assigns_one_row_twice() {
        let a = Assignment::generate(12, Family::Uniform { c_max: 100 }, 7);
        let s = solve(&a);
        let lp = a.to_lp();
        let mut cert = certificate(a.n, &s.perm, &s.u, &s.v);
        let other = (s.perm[0] + 1) % a.n;
        cert.x[other] = Q::one();
        assert_eq!(check_optimal(&lp, &cert), Err(CertError::RowViolated(0)));
    }
}
