//! LRAT refutations and Farkas infeasibility certificates.
//!
//! Checkers mirror `lean/Dsig/CertCheckers/LratAndFarkas.lean` (namespace
//! `Dsig.CertCheckers`) definition for definition; the soundness theorems there are
//! `lratUnsat_implies_unsatisfiable` and `farkasUnsat_implies_infeasible`.
//! Synthesizers ([`synthesize_lrat`], [`synthesize_farkas`]) produce certificates.
//!
//! Number policy: Lean `Nat` becomes `u64` and Lean `Int` becomes `i128`. Arithmetic
//! that would leave the machine range returns [`Overflow`], and every checker maps
//! `Overflow` to rejection, so the Rust checkers accept a subset of what the Lean
//! checkers accept.

use std::collections::{BTreeMap, HashMap};

/// An intermediate value left the machine integer range where Lean's unbounded
/// `Int`/`Nat` would have continued. Checkers reject on it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Overflow;

// ---------------------------------------------------------------------------
// LRAT
// ---------------------------------------------------------------------------

/// Mirrors `Dsig.CertCheckers.Literal`: a variable and its satisfying polarity.
pub type Literal = (u64, bool);
/// Mirrors `Dsig.CertCheckers.Clause`.
pub type Clause = Vec<Literal>;
/// Mirrors `Dsig.CertCheckers.Cnf`.
pub type Cnf = Vec<Clause>;
/// Mirrors `Dsig.CertCheckers.Table`. Index 0 is the head of the Lean list.
pub type Table = Vec<(u64, Clause)>;

/// Mirrors `Dsig.CertCheckers.flip`.
pub fn flip(l: Literal) -> Literal {
    (l.0, !l.1)
}

/// Mirrors `Dsig.CertCheckers.Holds`.
pub fn holds(a: &impl Fn(u64) -> bool, l: Literal) -> bool {
    a(l.0) == l.1
}

/// Mirrors `Dsig.CertCheckers.Satisfies`.
pub fn satisfies(a: &impl Fn(u64) -> bool, f: &[Clause]) -> bool {
    f.iter().all(|c| c.iter().any(|&l| holds(a, l)))
}

/// Mirrors `Dsig.CertCheckers.propagate`, with the table lookup abstracted so the
/// head-first public [`Table`] and the newest-last internal table share one body.
fn propagate_by<'a>(
    lookup: impl Fn(u64) -> Option<&'a Clause>,
    falses: &[Literal],
    hints: &[u64],
) -> bool {
    let mut falses = falses.to_vec();
    let mut hints = hints;
    loop {
        let Some((&i, rest)) = hints.split_first() else {
            return false;
        };
        let Some(c) = lookup(i) else {
            return false;
        };
        let mut remaining = c.iter().filter(|l| !falses.contains(l));
        match (remaining.next(), remaining.next()) {
            (None, _) => return rest.is_empty(),
            (Some(&u), None) => {
                falses.push(flip(u));
                hints = rest;
            }
            (Some(_), Some(_)) => return false,
        }
    }
}

/// Mirrors the private `Dsig.CertCheckers.lookup`: the first entry from the head.
fn lookup(i: u64, t: &[(u64, Clause)]) -> Option<&Clause> {
    t.iter().find(|(j, _)| *j == i).map(|(_, c)| c)
}

/// Mirrors `Dsig.CertCheckers.propagate`. `falses` are literals assumed false; each
/// hint in order must look up a live clause that reduces to one forced literal, except
/// the last, which must reduce to a conflict. An empty hint list is rejected.
pub fn propagate(t: &[(u64, Clause)], falses: &[Literal], hints: &[u64]) -> bool {
    propagate_by(|i| lookup(i, t), falses, hints)
}

/// Mirrors `Dsig.CertCheckers.rupCheck`.
pub fn rup_check(t: &[(u64, Clause)], c: &[Literal], hints: &[u64]) -> bool {
    propagate(t, c, hints)
}

/// Mirrors `Dsig.CertCheckers.LratStep`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LratStep {
    Add {
        id: u64,
        clause: Clause,
        hints: Vec<u64>,
    },
    Del {
        ids: Vec<u64>,
    },
}

/// Mirrors `Dsig.CertCheckers.replay`.
///
/// An empty step list is rejected, an empty clause must be the last step, every added
/// id satisfies `next_id <= id` and the next bound becomes `id + 1`, and deletions
/// filter the table. An added id of `u64::MAX` with a non-empty clause is rejected at
/// once: Lean would continue with `nextId = 2^64`, after which no `u64` id can be added,
/// so the outcome is the same.
pub fn replay(next_id: u64, t: Table, steps: &[LratStep]) -> bool {
    // Newest entry last, so the Lean head is the back of this vector.
    let mut table: Vec<(u64, Clause)> = t.into_iter().rev().collect();
    let mut next = next_id;
    let mut steps = steps;
    loop {
        let Some((step, rest)) = steps.split_first() else {
            return false;
        };
        match step {
            LratStep::Del { ids } => table.retain(|e| !ids.contains(&e.0)),
            LratStep::Add { id, clause, hints } => {
                let rup = propagate_by(
                    |i| table.iter().rev().find(|(j, _)| *j == i).map(|(_, c)| c),
                    clause,
                    hints,
                );
                if !(next <= *id && rup) {
                    return false;
                }
                if clause.is_empty() {
                    return rest.is_empty();
                }
                let Some(n) = id.checked_add(1) else {
                    return false;
                };
                next = n;
                table.push((*id, clause.clone()));
            }
        }
        steps = rest;
    }
}

/// Mirrors `Dsig.CertCheckers.indexClauses`.
pub fn index_clauses(n: u64, f: &[Clause]) -> Table {
    f.iter()
        .enumerate()
        .map(|(k, c)| (n + k as u64, c.clone()))
        .collect()
}

/// Mirrors `Dsig.CertCheckers.checkLratUnsat`.
pub fn check_lrat_unsat(f: &[Clause], p: &[LratStep]) -> bool {
    replay(f.len() as u64 + 1, index_clauses(1, f), p)
}

/// Result of [`solve_cnf`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SatOutcome {
    /// An LRAT refutation accepted by [`check_lrat_unsat`].
    Unsat(Vec<LratStep>),
    /// A model: every variable occurring in the CNF with its value.
    Sat(Vec<(u64, bool)>),
}

/// CDCL with first-UIP learning. Every learned clause is emitted as an LRAT addition
/// whose hints are, in order: the unit clauses of the level-0 variables involved, the
/// reasons of the resolved current-level literals in trail order, and the conflict
/// clause. That is exactly the order in which `propagate` turns each hint unit.
struct Solver {
    names: Vec<u64>,
    clauses: Vec<Vec<(usize, bool)>>,
    ids: Vec<u64>,
    assign: Vec<Option<bool>>,
    level: Vec<usize>,
    reason: Vec<Option<usize>>,
    unit_id: Vec<Option<u64>>,
    trail: Vec<usize>,
    trail_lim: Vec<usize>,
    steps: Vec<LratStep>,
    next_id: u64,
}

enum Prop {
    Ok,
    Conflict(usize),
}

impl Solver {
    fn decision_level(&self) -> usize {
        self.trail_lim.len()
    }

    fn lit_value(&self, (v, pol): (usize, bool)) -> Option<bool> {
        self.assign[v].map(|a| a == pol)
    }

    fn external(&self, c: &[(usize, bool)]) -> Clause {
        c.iter().map(|&(v, p)| (self.names[v], p)).collect()
    }

    fn add_step(&mut self, clause: Clause, hints: Vec<u64>) -> u64 {
        let id = self.next_id;
        self.next_id += 1;
        self.steps.push(LratStep::Add { id, clause, hints });
        id
    }

    fn assign_lit(&mut self, (v, pol): (usize, bool), reason: usize) {
        self.assign[v] = Some(pol);
        self.level[v] = self.decision_level();
        self.reason[v] = Some(reason);
        self.trail.push(v);
        if self.decision_level() == 0 {
            let r = &self.clauses[reason];
            if r.len() == 1 {
                self.unit_id[v] = Some(self.ids[reason]);
            } else {
                let mut hints: Vec<u64> = r
                    .iter()
                    .filter(|&&(u, _)| u != v)
                    .map(|&(u, _)| self.unit_id[u].expect("level-0 unit"))
                    .collect();
                hints.push(self.ids[reason]);
                let id = self.add_step(vec![(self.names[v], pol)], hints);
                self.unit_id[v] = Some(id);
            }
        }
    }

    fn propagate(&mut self) -> Prop {
        loop {
            let mut changed = false;
            for ci in 0..self.clauses.len() {
                let mut unassigned = None;
                let mut count = 0;
                let mut sat = false;
                for &l in &self.clauses[ci] {
                    match self.lit_value(l) {
                        Some(true) => {
                            sat = true;
                            break;
                        }
                        Some(false) => {}
                        None => {
                            count += 1;
                            unassigned = Some(l);
                        }
                    }
                }
                if sat {
                    continue;
                }
                match count {
                    0 => return Prop::Conflict(ci),
                    1 => {
                        self.assign_lit(unassigned.expect("unit literal"), ci);
                        changed = true;
                    }
                    _ => {}
                }
            }
            if !changed {
                return Prop::Ok;
            }
        }
    }

    fn backtrack(&mut self, lvl: usize) {
        if self.decision_level() <= lvl {
            return;
        }
        let start = self.trail_lim[lvl];
        for &v in &self.trail[start..] {
            self.assign[v] = None;
            self.reason[v] = None;
        }
        self.trail.truncate(start);
        self.trail_lim.truncate(lvl);
    }

    fn final_conflict(&mut self, ci: usize) -> Vec<LratStep> {
        let mut hints: Vec<u64> = self.clauses[ci]
            .iter()
            .map(|&(u, _)| self.unit_id[u].expect("level-0 unit"))
            .collect();
        hints.push(self.ids[ci]);
        self.add_step(Vec::new(), hints);
        std::mem::take(&mut self.steps)
    }

    /// Learns and asserts a first-UIP clause, or returns the refutation on a level-0 conflict.
    fn analyze(&mut self, conflict: usize) -> Result<(), Vec<LratStep>> {
        let d = self.clauses[conflict]
            .iter()
            .map(|&(u, _)| self.level[u])
            .max()
            .unwrap_or(0);
        if d == 0 {
            return Err(self.final_conflict(conflict));
        }
        self.backtrack(d);
        let n = self.assign.len();
        let mut seen = vec![false; n];
        let mut level0: Vec<usize> = Vec::new();
        let mut learnt: Vec<(usize, bool)> = Vec::new();
        let mut resolved: Vec<usize> = Vec::new();
        let mut counter = 0usize;
        let mut process = |clause: &[(usize, bool)],
                           skip: Option<usize>,
                           seen: &mut Vec<bool>,
                           counter: &mut usize,
                           level: &[usize]| {
            for &(u, p) in clause {
                if Some(u) == skip || seen[u] {
                    continue;
                }
                seen[u] = true;
                if level[u] == 0 {
                    level0.push(u);
                } else if level[u] == d {
                    *counter += 1;
                } else {
                    learnt.push((u, p));
                }
            }
        };
        process(
            &self.clauses[conflict],
            None,
            &mut seen,
            &mut counter,
            &self.level,
        );
        let mut idx = self.trail.len();
        let uip = loop {
            idx -= 1;
            while !seen[self.trail[idx]] {
                idx -= 1;
            }
            let v = self.trail[idx];
            counter -= 1;
            if counter == 0 {
                break v;
            }
            let r = self.reason[v].expect("resolved literal has a reason");
            resolved.push(r);
            process(
                &self.clauses[r],
                Some(v),
                &mut seen,
                &mut counter,
                &self.level,
            );
        };
        let uip_lit = (uip, !self.assign[uip].expect("uip assigned"));
        let mut hints: Vec<u64> = level0
            .iter()
            .map(|&u| self.unit_id[u].expect("level-0 unit"))
            .collect();
        hints.extend(resolved.iter().rev().map(|&r| self.ids[r]));
        hints.push(self.ids[conflict]);
        let back = learnt
            .iter()
            .map(|&(u, _)| self.level[u])
            .max()
            .unwrap_or(0);
        let mut clause = vec![uip_lit];
        clause.extend(learnt);
        let ext = self.external(&clause);
        let id = self.add_step(ext, hints);
        self.clauses.push(clause);
        self.ids.push(id);
        self.backtrack(back);
        self.assign_lit(uip_lit, self.clauses.len() - 1);
        Ok(())
    }
}

/// Decides a CNF. Unsatisfiable instances yield an LRAT refutation accepted by
/// [`check_lrat_unsat`]; satisfiable ones yield a model checked against every clause.
///
/// Input clauses with repeated literals are first re-added in deduplicated form (one
/// RUP step hinting the original), since `propagate` counts repeated copies of the
/// forced literal as distinct survivors. Tautologies are never used as hints.
pub fn solve_cnf(cnf: &Cnf) -> SatOutcome {
    let mut index: BTreeMap<u64, usize> = BTreeMap::new();
    for c in cnf {
        for &(v, _) in c {
            let k = index.len();
            index.entry(v).or_insert(k);
        }
    }
    let mut names = vec![0u64; index.len()];
    for (&name, &k) in &index {
        names[k] = name;
    }
    let n = names.len();
    let mut s = Solver {
        names,
        clauses: Vec::new(),
        ids: Vec::new(),
        assign: vec![None; n],
        level: vec![0; n],
        reason: vec![None; n],
        unit_id: vec![None; n],
        trail: Vec::new(),
        trail_lim: Vec::new(),
        steps: Vec::new(),
        next_id: cnf.len() as u64 + 1,
    };
    for (k, c) in cnf.iter().enumerate() {
        let id = k as u64 + 1;
        if c.is_empty() {
            return SatOutcome::Unsat(vec![LratStep::Add {
                id: s.next_id,
                clause: Vec::new(),
                hints: vec![id],
            }]);
        }
        let mut lits: Vec<(usize, bool)> = Vec::new();
        for &(v, p) in c {
            let l = (index[&v], p);
            if !lits.contains(&l) {
                lits.push(l);
            }
        }
        if lits.iter().any(|&(u, p)| lits.contains(&(u, !p))) {
            continue;
        }
        let cid = if lits.len() == c.len() {
            id
        } else {
            let ext = s.external(&lits);
            s.add_step(ext, vec![id])
        };
        s.clauses.push(lits);
        s.ids.push(cid);
    }
    loop {
        match s.propagate() {
            Prop::Conflict(ci) => {
                if let Err(steps) = s.analyze(ci) {
                    return SatOutcome::Unsat(steps);
                }
            }
            Prop::Ok => match s.assign.iter().position(Option::is_none) {
                Some(v) => {
                    s.trail_lim.push(s.trail.len());
                    s.assign[v] = Some(false);
                    s.level[v] = s.decision_level();
                    s.reason[v] = None;
                    s.trail.push(v);
                }
                None => {
                    let model: Vec<(u64, bool)> = (0..n)
                        .map(|v| (s.names[v], s.assign[v].expect("total")))
                        .collect();
                    return SatOutcome::Sat(model);
                }
            },
        }
    }
}

/// An LRAT refutation of `cnf` accepted by [`check_lrat_unsat`], or `None` when the
/// CNF is satisfiable.
pub fn synthesize_lrat(cnf: &Cnf) -> Option<Vec<LratStep>> {
    match solve_cnf(cnf) {
        SatOutcome::Unsat(p) => Some(p),
        SatOutcome::Sat(_) => None,
    }
}

// ---------------------------------------------------------------------------
// Farkas
// ---------------------------------------------------------------------------

/// Mirrors `Dsig.CertCheckers.Inequality`: the row `dot coeff x <= bound`, with
/// coordinates beyond the end of `coeff` read as zero.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Inequality {
    pub coeff: Vec<i128>,
    pub bound: i128,
}

/// Mirrors `Dsig.CertCheckers.dot`: pairs up to the shorter length.
pub fn dot(a: &[i128], x: &[i128]) -> Result<i128, Overflow> {
    a.iter().zip(x).try_fold(0i128, |acc, (&ai, &xi)| {
        ai.checked_mul(xi)
            .and_then(|p| acc.checked_add(p))
            .ok_or(Overflow)
    })
}

/// Mirrors the private `Dsig.CertCheckers.plus`: pointwise sum, padding the shorter.
pub fn plus(a: &[i128], b: &[i128]) -> Result<Vec<i128>, Overflow> {
    (0..a.len().max(b.len()))
        .map(|k| {
            let x = a.get(k).copied().unwrap_or(0);
            let y = b.get(k).copied().unwrap_or(0);
            x.checked_add(y).ok_or(Overflow)
        })
        .collect()
}

/// Mirrors the private `Dsig.CertCheckers.addScaled`: `n * r + s`.
pub fn add_scaled(n: i128, r: &Inequality, s: &Inequality) -> Result<Inequality, Overflow> {
    let scaled: Vec<i128> = r
        .coeff
        .iter()
        .map(|&c| n.checked_mul(c).ok_or(Overflow))
        .collect::<Result<_, _>>()?;
    let coeff = plus(&scaled, &s.coeff)?;
    let bound = n
        .checked_mul(r.bound)
        .and_then(|b| b.checked_add(s.bound))
        .ok_or(Overflow)?;
    Ok(Inequality { coeff, bound })
}

/// Mirrors `Dsig.CertCheckers.combine`: `Ok(None)` exactly when the Lean definition
/// returns `none` (length mismatch or a negative multiplier), folding from the right.
pub fn combine(rows: &[Inequality], ns: &[i128]) -> Result<Option<Inequality>, Overflow> {
    if rows.len() != ns.len() || ns.iter().any(|&n| n < 0) {
        return Ok(None);
    }
    let mut acc = Inequality {
        coeff: Vec::new(),
        bound: 0,
    };
    for (r, &n) in rows.iter().zip(ns).rev() {
        acc = add_scaled(n, r, &acc)?;
    }
    Ok(Some(acc))
}

/// Mirrors `Dsig.CertCheckers.checkFarkasUnsat`: the combination has every coefficient
/// zero and a strictly negative bound.
pub fn check_farkas_unsat(rows: &[Inequality], multipliers: &[i128]) -> bool {
    match combine(rows, multipliers) {
        Ok(Some(s)) => s.coeff.iter().all(|&c| c == 0) && s.bound < 0,
        Ok(None) | Err(Overflow) => false,
    }
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// An exact rational with positive denominator in lowest terms.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rational {
    num: i128,
    den: i128,
}

impl Rational {
    pub fn new(num: i128, den: i128) -> Result<Self, Overflow> {
        assert!(den != 0, "zero denominator");
        let g = gcd(num, den);
        let (mut n, mut d) = (num / g, den / g);
        if d < 0 {
            n = n.checked_neg().ok_or(Overflow)?;
            d = d.checked_neg().ok_or(Overflow)?;
        }
        Ok(Rational { num: n, den: d })
    }
    pub fn integer(n: i128) -> Self {
        Rational { num: n, den: 1 }
    }
    pub fn num(self) -> i128 {
        self.num
    }
    pub fn den(self) -> i128 {
        self.den
    }
    fn add(self, o: Self) -> Result<Self, Overflow> {
        let n = self
            .num
            .checked_mul(o.den)
            .and_then(|a| o.num.checked_mul(self.den).and_then(|b| a.checked_add(b)))
            .ok_or(Overflow)?;
        Rational::new(n, self.den.checked_mul(o.den).ok_or(Overflow)?)
    }
    fn mul(self, o: Self) -> Result<Self, Overflow> {
        let g1 = gcd(self.num, o.den).max(1);
        let g2 = gcd(o.num, self.den).max(1);
        let n = (self.num / g1).checked_mul(o.num / g2).ok_or(Overflow)?;
        let d = (self.den / g2).checked_mul(o.den / g1).ok_or(Overflow)?;
        Rational::new(n, d)
    }
    fn neg(self) -> Result<Self, Overflow> {
        Ok(Rational {
            num: self.num.checked_neg().ok_or(Overflow)?,
            den: self.den,
        })
    }
    fn le(self, o: Self) -> Result<bool, Overflow> {
        let a = self.num.checked_mul(o.den).ok_or(Overflow)?;
        let b = o.num.checked_mul(self.den).ok_or(Overflow)?;
        Ok(a <= b)
    }
    fn floor(self) -> i128 {
        self.num.div_euclid(self.den)
    }
    fn ceil(self) -> i128 {
        -((-self.num).div_euclid(self.den))
    }
}

/// Result of [`solve_farkas`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FarkasOutcome {
    /// Multipliers accepted by [`check_farkas_unsat`].
    Infeasible(Vec<i128>),
    /// A rational point satisfying every row (integral whenever back-substitution
    /// found an integer in each interval). The system may still have no integer point.
    Feasible(Vec<Rational>),
    /// i128 overflow or the row budget was exceeded.
    Exhausted,
}

#[derive(Clone)]
struct FmRow {
    coeff: Vec<i128>,
    bound: i128,
    mult: Vec<i128>,
}

const FM_ROW_BUDGET: usize = 50_000;

fn normalize(mut r: FmRow) -> FmRow {
    let mut g = gcd(r.bound, 0);
    for &c in r.coeff.iter().chain(&r.mult) {
        g = gcd(g, c);
    }
    if g > 1 {
        for c in r.coeff.iter_mut().chain(r.mult.iter_mut()) {
            *c /= g;
        }
        r.bound /= g;
    }
    r
}

/// Keeps, per coefficient vector, the row with the least bound; drops `0 <= b` rows with
/// `b >= 0`; returns the multipliers of a `0 <= b < 0` row if one appears.
fn prune(rows: Vec<FmRow>) -> Result<Vec<FmRow>, Vec<i128>> {
    let mut best: HashMap<Vec<i128>, FmRow> = HashMap::new();
    let mut order: Vec<Vec<i128>> = Vec::new();
    for r in rows {
        if r.coeff.iter().all(|&c| c == 0) {
            if r.bound < 0 {
                return Err(r.mult);
            }
            continue;
        }
        match best.get_mut(&r.coeff) {
            Some(e) => {
                if r.bound < e.bound {
                    *e = r;
                }
            }
            None => {
                order.push(r.coeff.clone());
                best.insert(r.coeff.clone(), r);
            }
        }
    }
    Ok(order
        .into_iter()
        .map(|k| best.remove(&k).expect("present"))
        .collect())
}

fn fm_combine(p: &FmRow, n: &FmRow, k: usize) -> Result<FmRow, Overflow> {
    let a = p.coeff[k];
    let b = n.coeff[k].checked_neg().ok_or(Overflow)?;
    let lin = |x: i128, y: i128| -> Result<i128, Overflow> {
        b.checked_mul(x)
            .and_then(|s| a.checked_mul(y).and_then(|t| s.checked_add(t)))
            .ok_or(Overflow)
    };
    let coeff = p
        .coeff
        .iter()
        .zip(&n.coeff)
        .map(|(&x, &y)| lin(x, y))
        .collect::<Result<_, _>>()?;
    let mult = p
        .mult
        .iter()
        .zip(&n.mult)
        .map(|(&x, &y)| lin(x, y))
        .collect::<Result<_, _>>()?;
    Ok(normalize(FmRow {
        coeff,
        bound: lin(p.bound, n.bound)?,
        mult,
    }))
}

enum FmStep {
    Infeasible(Vec<i128>),
    Stages(Vec<Vec<FmRow>>),
}

fn fourier_motzkin(rows: &[Inequality]) -> Result<FmStep, Overflow> {
    let m = rows.iter().map(|r| r.coeff.len()).max().unwrap_or(0);
    let initial: Vec<FmRow> = rows
        .iter()
        .enumerate()
        .map(|(i, r)| {
            let mut coeff = r.coeff.clone();
            coeff.resize(m, 0);
            let mut mult = vec![0; rows.len()];
            mult[i] = 1;
            normalize(FmRow {
                coeff,
                bound: r.bound,
                mult,
            })
        })
        .collect();
    let mut stages: Vec<Vec<FmRow>> = Vec::new();
    let mut cur = match prune(initial) {
        Ok(c) => c,
        Err(mult) => return Ok(FmStep::Infeasible(mult)),
    };
    for k in 0..m {
        let (mut next, mut active): (Vec<FmRow>, Vec<FmRow>) =
            cur.into_iter().partition(|r| r.coeff[k] == 0);

        let pos: Vec<_> = active.iter()
            .filter(|r| r.coeff[k] > 0)
            .collect();
        let neg: Vec<_> = active.iter()
            .filter(|r| r.coeff[k] < 0)
            .collect();

        if pos.len().checked_mul(neg.len())
            .and_then(|n| n.checked_add(next.len()))
            .is_none_or(|n| n > FM_ROW_BUDGET)
        {
            return Err(Overflow);
        }

        for p in &pos {
            for n in &neg {
                next.push(fm_combine(p, n, k)?);
            }
        }

        // Back-substitution needs only pivot rows and never reads certificate multipliers.
        for row in &mut active {
            row.mult = Vec::new();
        }
        stages.push(active);
        cur = match prune(next) {
            Ok(c) => c,
            Err(mult) => return Ok(FmStep::Infeasible(mult)),
        };
    }
    Ok(FmStep::Stages(stages))
}

fn back_substitute(stages: &[Vec<FmRow>], m: usize) -> Result<Vec<Rational>, Overflow> {
    let mut x = vec![Rational::integer(0); m];
    for k in (0..m).rev() {
        let mut lo: Option<Rational> = None;
        let mut hi: Option<Rational> = None;
        for r in &stages[k] {
            let a = r.coeff[k];
            if a == 0 {
                continue;
            }
            let mut rest = Rational::integer(r.bound);
            for j in k + 1..m {
                let term = Rational::integer(r.coeff[j]).mul(x[j])?;
                rest = rest.add(term.neg()?)?;
            }
            let v = rest.mul(Rational::new(1, a)?)?;
            if a > 0 {
                hi = Some(match hi {
                    Some(h) if h.le(v)? => h,
                    _ => v,
                });
            } else {
                lo = Some(match lo {
                    Some(l) if v.le(l)? => l,
                    _ => v,
                });
            }
        }
        x[k] = match (lo, hi) {
            (None, None) => Rational::integer(0),
            (Some(l), None) => Rational::integer(l.ceil()),
            (None, Some(h)) => Rational::integer(h.floor()),
            (Some(l), Some(h)) => {
                let c = Rational::integer(l.ceil());
                if c.le(h)? { c } else { l }
            }
        };
    }
    Ok(x)
}

/// Fourier–Motzkin elimination over exact integers, carrying for every derived row the
/// non-negative integer multipliers that produce it from the input rows (normalised by
/// the gcd of coefficients, bound and multipliers together, which keeps the derivation
/// exact). A derived `0 <= b` with `b < 0` gives the certificate; otherwise
/// back-substitution yields a rational feasible point.
pub fn solve_farkas(rows: &[Inequality]) -> FarkasOutcome {
    let m = rows.iter().map(|r| r.coeff.len()).max().unwrap_or(0);
    match fourier_motzkin(rows) {
        Err(Overflow) => FarkasOutcome::Exhausted,
        Ok(FmStep::Infeasible(mult)) => {
            if check_farkas_unsat(rows, &mult) {
                FarkasOutcome::Infeasible(mult)
            } else {
                FarkasOutcome::Exhausted
            }
        }
        Ok(FmStep::Stages(stages)) => match back_substitute(&stages, m) {
            Ok(x) => FarkasOutcome::Feasible(x),
            Err(Overflow) => FarkasOutcome::Exhausted,
        },
    }
}

/// Non-negative integer multipliers accepted by [`check_farkas_unsat`], or `None` when
/// the system is rationally feasible (or the search was exhausted; see [`solve_farkas`]).
pub fn synthesize_farkas(rows: &[Inequality]) -> Option<Vec<i128>> {
    match solve_farkas(rows) {
        FarkasOutcome::Infeasible(m) => Some(m),
        FarkasOutcome::Feasible(_) | FarkasOutcome::Exhausted => None,
    }
}

/// Whether a rational point satisfies `dot coeff x <= bound` for every row, computed
/// exactly over the common denominator.
pub fn rational_point_satisfies(rows: &[Inequality], x: &[Rational]) -> Result<bool, Overflow> {
    let mut d: i128 = 1;
    for q in x {
        d = (d / gcd(d, q.den)).checked_mul(q.den).ok_or(Overflow)?;
    }
    let scaled: Vec<i128> = x
        .iter()
        .map(|q| q.num.checked_mul(d / q.den).ok_or(Overflow))
        .collect::<Result<_, _>>()?;
    for r in rows {
        let lhs = dot(&r.coeff, &scaled)?;
        let rhs = r.bound.checked_mul(d).ok_or(Overflow)?;
        if lhs > rhs {
            return Ok(false);
        }
    }
    Ok(true)
}
