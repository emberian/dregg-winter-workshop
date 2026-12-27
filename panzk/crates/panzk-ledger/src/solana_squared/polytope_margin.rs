// SPDX-License-Identifier: AGPL-3.0-or-later
//! One collateral under a portfolio of several markets (Lean `PanZk.Zkvm.PolytopePortfolioVault`).
//!
//! [`super::portfolio::Prog::plan`] puts whole sets under each market by itself. Markets that read the same feeds cannot all come to their worst at once, and here the money is for the
//! worst that they can come to together: one history of the chains, by which each market has its rule's number **or fails**, any of them by itself (Lean `JointAttainable`). So a long leg
//! of one market stands against a short leg of another only with what it is paid when its own market fails.
//!
//! * [`Book::solve`] finds the least money and a [`PolytopeMarginCert`] for it. Markets that share an atom (a path or a median) are one group and checked over all cells of its atoms.
//!   A group of one atom is a sum of thresholds, and the least of all those groups together is a minimum cut over the thresholds that follow from each other; the flow is the
//!   certificate's Farkas multipliers. That is exact, but for groups of more atoms, which are bounded each by itself.
//! * [`Book::check`] is Lean `checkPolytopeMarginCert`: the cells of each group once, and each row of the linear system once. Everything is in whole numbers, and one that does not fit is
//!   refused.
//! * [`Book::farkas_run`] and [`Book::check_shown`]: the same with the multipliers shown by a run of `R_farkas_lia` (Lean `farkas_lia_covers`).
//! * [`bands`]: a ladder whose sizes stay hidden, by a circuit from Lean.

use super::market_rule::{Path, Rule, Stat, cell};
use super::partition_key::{Basis, MarketKey, Outcome};
use crate::reflective_tactics::{PreparedReflectiveRun, ReflectiveProblem, build_farkas_lia_run, verify_reflective_zk};
use crate::sem_vm::{SemVmStatement, SemVmZkProof};
use dsig_binfield::BinZkProfile;

pub mod settlement;

/// Exact cash flows at the joint outcome, in lamports.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Settlement {
    pub liability_owed: u64,
    pub excess_collateral_refund: u64,
}

/// Evaluate Lean `rowAt` for every market before taking the net shortfall.
/// Prompt changes the collateral bound, never the final value. Failure is a
/// resolved outcome with its own integer row, while an absent outcome blocks.
pub fn settle(posted: u64, coef: &[Vec<i64>], markets: &[(&MarketKey, Option<Outcome>)]) -> Result<Settlement, Why> {
    if markets.is_empty() || coef.len() != markets.len() || markets.len() > super::portfolio::MOST_MARKETS {
        return Err("portfolio market count mismatch");
    }
    let mut net = 0i128;
    for (row, (key, outcome)) in coef.iter().zip(markets) {
        let outcome = outcome.ok_or("unresolved polytope market")?;
        let pays = key.pays(&outcome).ok_or("invalid polytope payout row")?;
        if row.len() != pays.len() || pays.is_empty() {
            return Err("portfolio leg count mismatch");
        }
        for (&c, pay) in row.iter().zip(pays) {
            let term = i128::from(c).checked_mul(i128::from(pay)).ok_or(TOO_LARGE)?;
            net = net.checked_add(term).ok_or(TOO_LARGE)?;
        }
    }
    let owed = net.min(0).checked_neg().ok_or(TOO_LARGE)?;
    let locked = i128::from(posted);
    let refund = locked.checked_sub(owed).ok_or(TOO_LARGE)?;
    if !(0..=locked).contains(&owed) || owed.checked_add(refund) != Some(locked) {
        return Err("polytope liability exceeds collateral");
    }
    Ok(Settlement {
        liability_owed: u64::try_from(owed).map_err(|_| TOO_LARGE)?,
        excess_collateral_refund: u64::try_from(refund).map_err(|_| TOO_LARGE)?,
    })
}

/// Cells of a group that a receiver goes through.
pub const MOST_CELLS: usize = 1 << 16;
/// Thresholds of a certificate, and pairs of them.
pub const MOST_LITS: usize = 1 << 10;
pub const MOST_LINKS: usize = 1 << 12;
/// What the multipliers of `R_farkas_lia` are under, and the size of its coefficients.
const MOST_WEIGHT: u64 = 1 << 30;
const MOST_COEF: i128 = (1 << 31) - 1;

/// A number that a rule takes from the chains (Lean `Atom`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Atom {
    Path(Path),
    Median(Vec<Path>),
}

/// That an atom has reached a level (Lean `Lit`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lit {
    pub atom: Atom,
    pub level: u64,
}

/// When `s` has reached `u`, `t` has reached `v`, of any samples (Lean `statFollows`).
fn stat_follows(s: Stat, u: u64, t: Stat, v: u64) -> bool {
    use Stat::{Last, Least, Mean, Most, Touches};
    match (s, t) {
        (Touches { up, level }, Touches { up: other, level: at }) => up == other && if up { at <= level } else { level <= at } && 1 <= u && v <= 1,
        (Touches { up: true, level }, Most) => 1 <= u && v <= level,
        (Last | Mean | Least | Most, Touches { up: true, level }) => level <= u && 1 <= u && v <= 1,
        (Least, Last | Mean | Most) | (Last | Mean, Most) => v <= u,
        _ => false,
    }
}

impl Lit {
    /// Whether `other` is reached whenever this is, on every history (Lean `follows`).
    pub fn implies(&self, other: &Lit) -> bool {
        (self.atom == other.atom && other.level <= self.level)
            || match (&self.atom, &other.atom) {
                (Atom::Path(p), Atom::Path(q)) => p.feed == q.feed && p.read == q.read && p.window == q.window && stat_follows(p.stat, self.level, q.stat, other.level),
                _ => false,
            }
    }
}

/// What each leg of a market is paid while its number is in a cell of `cuts`: from `lo` to `hi` (Lean `Envelope`).
#[derive(Clone, Debug, PartialEq, Eq)]
struct Envelope {
    cuts: Vec<u64>,
    lo: Vec<Vec<u64>>,
    hi: Vec<Vec<u64>>,
}

/// What a vault knows of a market: its rule, what its legs are paid in each cell, and what when nobody could say.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Terms {
    rule: Rule,
    pays: Envelope,
    failure: Vec<u64>,
}

impl Terms {
    /// Of a market under `basis` that pays `failure` when nobody could say. Ranges are known exactly, a spline by which of its legs are paid at all in a cell, and of any other basis that a
    /// leg is paid from nothing to all (Lean `Envelope.ofRanges`, `ofSpline`, `ofAny`). `None` for terms that are not of a market.
    pub fn new(basis: &Basis, q: u64, rule: &Rule, failure: Vec<u64>) -> Option<Self> {
        let k = basis.legs();
        let whole = failure.iter().try_fold(0u64, |s, x| s.checked_add(*x)) == Some(q);
        if q == 0 || !basis.sound(q) || !rule.sound() || failure.len() != k || !whole {
            return None;
        }
        let exact = |cuts: Vec<u64>| {
            let row: Vec<Vec<u64>> = (0..=cuts.len()).map(|c| (0..k).map(|i| if i == c { q } else { 0 }).collect()).collect();
            Envelope { cuts, lo: row.clone(), hi: row }
        };
        let pays = match basis {
            Basis::Ranges { cuts } => exact(cuts.clone()),
            Basis::Escrow => exact(vec![1]),
            Basis::Spline { cells, width, degree } => {
                let cuts = (1..u64::from(*cells)).map(|c| c.checked_mul(*width)).collect::<Option<Vec<_>>>()?;
                let hi = (0..=cuts.len()).map(|c| (0..k).map(|i| if (c..=c + *degree as usize).contains(&i) { q } else { 0 }).collect()).collect();
                Envelope { lo: vec![vec![0; k]; cuts.len() + 1], cuts, hi }
            }
            _ => Envelope { cuts: vec![], lo: vec![vec![0; k]], hi: vec![vec![q; k]] },
        };
        Some(Terms { rule: rule.clone(), pays, failure })
    }

    /// Of a market of the ledger, whose failure pays its legs evenly.
    pub fn of(key: &MarketKey) -> Option<Self> {
        Self::new(&key.basis, key.q, &key.rule, key.pays(&Outcome::Failure)?)
    }

    /// Number of legs of this market.
    pub fn legs(&self) -> usize {
        self.failure.len()
    }

    /// Total set payout `q` of this market.
    pub fn q(&self) -> u64 {
        self.failure.iter().copied().sum()
    }

    /// Lean `floorAt`: the least that so many of each leg are paid in a cell, or when the market fails; and for prompt payment, or before it has come to anything.
    fn floor(&self, coef: &[i64], at: usize, prompt: bool) -> Option<i128> {
        let sum = |of: &dyn Fn(usize) -> u64| coef.iter().enumerate().try_fold(0i128, |s, (i, c)| s.checked_add(i128::from(*c) * i128::from(of(i))));
        let low = sum(&|i| if coef[i] >= 0 { self.pays.lo[at][i] } else { self.pays.hi[at][i] })?;
        let least = low.min(sum(&|i| self.failure[i])?);
        Some(if prompt { least.min(0) } else { least })
    }
}

/// A rule over the atoms of a group, by their places.
enum Tree {
    Atom(usize),
    Joint(Box<Tree>, Vec<u64>, Box<Tree>, Vec<u64>),
    Given(Box<Tree>, Vec<u64>, u64, Box<Tree>, Vec<u64>),
}

impl Tree {
    /// `atoms` and `cuts` get what is not in them yet.
    fn of(rule: &Rule, atoms: &mut Vec<Atom>, cuts: &mut Vec<u64>) -> Option<Tree> {
        let mut pair = |a: &Rule, b: &Rule, c: &[u64], d: &[u64]| {
            cuts.extend(c.iter().chain(d));
            Some((Box::new(Tree::of(a, atoms, cuts)?), Box::new(Tree::of(b, atoms, cuts)?)))
        };
        #[allow(unreachable_patterns)]
        Some(match rule {
            Rule::Path(p) => Tree::Atom(place(atoms, Atom::Path(p.clone()))),
            Rule::Median(l) => Tree::Atom(place(atoms, Atom::Median(l.clone()))),
            Rule::Joint { a, cuts: c, b, then } => {
                let (a, b) = pair(a, b, c, then)?;
                Tree::Joint(a, c.clone(), b, then.clone())
            }
            Rule::Given { a, cuts: c, row, b, then } => {
                let (a, b) = pair(a, b, c, then)?;
                Tree::Given(a, c.clone(), (*row).into(), b, then.clone())
            }
            _ => return None,
        })
    }

    /// Lean `valueAt`.
    fn at(&self, a: &[u64]) -> Option<u64> {
        match self {
            Tree::Atom(i) => Some(a[*i]),
            Tree::Joint(x, cuts, y, then) => {
                let lhs = u128::from(cell(cuts, x.at(a)?));
                let stride = u128::from(then.len() as u64) + 1;
                let rhs = u128::from(cell(then, y.at(a)?));
                u64::try_from(lhs.checked_mul(stride)?.checked_add(rhs)?).ok()
            }
            Tree::Given(x, cuts, row, y, then) => match cell(cuts, x.at(a)?) == *row {
                true => Some(cell(then, y.at(a)?)),
                false => (then.len() as u64).checked_add(1),
            },
        }
    }
}

fn place<T: PartialEq>(l: &mut Vec<T>, x: T) -> usize {
    l.iter().position(|y| *y == x).unwrap_or_else(|| {
        l.push(x);
        l.len() - 1
    })
}

/// Markets that are checked together: over the cells of their atoms they come to `base` at least, and `pot[k]` where threshold `k` is reached, in units.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Group {
    pub markets: Vec<usize>,
    pub base: i64,
    pub pot: Vec<i64>,
}

/// Lean `Cert`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PolytopeMarginCert {
    /// What the numbers are counted in.
    pub unit: u64,
    pub lits: Vec<Lit>,
    pub groups: Vec<Group>,
    /// Pairs of thresholds of which the second follows from the first.
    pub links: Vec<(usize, usize)>,
    /// Farkas multipliers, one a row of [`Self::rows`].
    pub weights: Vec<u64>,
}

type Why = &'static str;
const TOO_LARGE: Why = "a number that does not fit";

impl PolytopeMarginCert {
    /// `sum pot[k]` over the groups for each threshold, and the sum of their bases.
    fn sums(&self) -> Result<(Vec<i128>, i128), Why> {
        let mut w = vec![0i128; self.lits.len()];
        let mut base = 0i128;
        for g in &self.groups {
            base += i128::from(g.base);
            for (w, p) in w.iter_mut().zip(&g.pot) {
                *w += i128::from(*p);
            }
        }
        Ok((w, base))
    }

    /// Lean `marginSystem`, for `posted` units: rows `a · z <= b` that no thresholds keep all of. First that they come to less than is posted, then that each is at most 1, that each is at
    /// least 0, and that each is at most what follows from it.
    pub fn rows(&self, posted: u64) -> Result<Vec<(Vec<i64>, i64)>, Why> {
        let n = self.lits.len();
        let (w, base) = self.sums()?;
        let small = |x: i128| i64::try_from(x).ok().filter(|_| x.abs() <= MOST_COEF).ok_or(TOO_LARGE);
        let unit = |c: i64, k: usize| (0..n).map(|j| if j == k { c } else { 0 }).collect::<Vec<i64>>();
        let mut rows = vec![(w.into_iter().map(small).collect::<Result<Vec<_>, _>>()?, small(-(i128::from(posted) + base) - 1)?)];
        rows.extend((0..n).map(|k| (unit(1, k), 1)));
        rows.extend((0..n).map(|k| (unit(-1, k), 0)));
        rows.extend(self.links.iter().map(|(i, j)| ((0..n).map(|k| i64::from(k == *i) - i64::from(k == *j)).collect(), 0)));
        Ok(rows)
    }

    /// Lean `farkasOk` on `marginSystem`, by its rows' entries alone: weighted, the rows are `0 <= ` a number below 0.
    fn farkas(&self, posted: u64) -> Result<(), Why> {
        let n = self.lits.len();
        if self.weights.len() != 1 + 2 * n + self.links.len() {
            return Err("not one multiplier a row");
        }
        let w = |i: usize| i128::from(self.weights[i]);
        let mul = |a: i128, b: i128| a.checked_mul(b).ok_or(TOO_LARGE);
        let (sums, base) = self.sums()?;
        let mut columns = sums.into_iter().enumerate().map(|(k, s)| mul(w(0), s)?.checked_add(w(1 + k) - w(1 + n + k)).ok_or(TOO_LARGE)).collect::<Result<Vec<_>, _>>()?;
        for (e, (i, j)) in self.links.iter().enumerate() {
            let x = w(1 + 2 * n + e);
            columns[*i] = columns[*i].checked_add(x).ok_or(TOO_LARGE)?;
            columns[*j] = columns[*j].checked_sub(x).ok_or(TOO_LARGE)?;
        }
        let right = (0..n).try_fold(mul(w(0), -(i128::from(posted) + base) - 1)?, |s, k| s.checked_add(w(1 + k))).ok_or(TOO_LARGE)?;
        if columns.iter().any(|c| *c != 0) {
            return Err("the multipliers leave a threshold");
        }
        if right >= 0 { Err("not enough is posted") } else { Ok(()) }
    }

    /// Canonical binary serialization for cross-market margin certificates.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.unit.to_le_bytes());
        out.extend_from_slice(&(self.lits.len() as u32).to_le_bytes());
        for lit in &self.lits {
            match &lit.atom {
                Atom::Path(p) => Rule::Path(p.clone()).write(&mut out),
                Atom::Median(ps) => Rule::Median(ps.clone()).write(&mut out),
            }
            out.extend_from_slice(&lit.level.to_le_bytes());
        }
        out.extend_from_slice(&(self.groups.len() as u32).to_le_bytes());
        for g in &self.groups {
            out.extend_from_slice(&(g.markets.len() as u32).to_le_bytes());
            for &m in &g.markets {
                out.extend_from_slice(&(m as u32).to_le_bytes());
            }
            out.extend_from_slice(&g.base.to_le_bytes());
            out.extend_from_slice(&(g.pot.len() as u32).to_le_bytes());
            for &p in &g.pot {
                out.extend_from_slice(&p.to_le_bytes());
            }
        }
        out.extend_from_slice(&(self.links.len() as u32).to_le_bytes());
        for &(i, j) in &self.links {
            out.extend_from_slice(&(i as u32).to_le_bytes());
            out.extend_from_slice(&(j as u32).to_le_bytes());
        }
        out.extend_from_slice(&(self.weights.len() as u32).to_le_bytes());
        for &w in &self.weights {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out
    }

    /// Decode [`Self::to_bytes`] with strict bounds matching [`MOST_LITS`] and [`MOST_LINKS`].
    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        let take_u32 = |b: &mut &[u8]| -> Option<u32> {
            let (h, rest) = b.split_first_chunk::<4>()?;
            *b = rest;
            Some(u32::from_le_bytes(*h))
        };
        let take_u64 = |b: &mut &[u8]| -> Option<u64> {
            let (h, rest) = b.split_first_chunk::<8>()?;
            *b = rest;
            Some(u64::from_le_bytes(*h))
        };
        let take_i64 = |b: &mut &[u8]| -> Option<i64> {
            let (h, rest) = b.split_first_chunk::<8>()?;
            *b = rest;
            Some(i64::from_le_bytes(*h))
        };
        let unit = take_u64(&mut b)?;
        if unit == 0 {
            return None;
        }
        let n_lits = take_u32(&mut b)? as usize;
        if n_lits > MOST_LITS {
            return None;
        }
        let mut lits = Vec::with_capacity(n_lits);
        for _ in 0..n_lits {
            let atom = match Rule::read(&mut b)? {
                Rule::Path(p) => Atom::Path(p),
                Rule::Median(ps) => Atom::Median(ps),
                _ => return None,
            };
            let level = take_u64(&mut b)?;
            lits.push(Lit { atom, level });
        }
        let n_groups = take_u32(&mut b)? as usize;
        if n_groups > 64 {
            return None;
        }
        let mut groups = Vec::with_capacity(n_groups);
        for _ in 0..n_groups {
            let nm = take_u32(&mut b)? as usize;
            if nm > 64 {
                return None;
            }
            let markets = (0..nm).map(|_| Some(take_u32(&mut b)? as usize)).collect::<Option<Vec<_>>>()?;
            let base = take_i64(&mut b)?;
            let np = take_u32(&mut b)? as usize;
            if np != n_lits {
                return None;
            }
            let pot = (0..np).map(|_| take_i64(&mut b)).collect::<Option<Vec<_>>>()?;
            groups.push(Group { markets, base, pot });
        }
        let n_links = take_u32(&mut b)? as usize;
        if n_links > MOST_LINKS {
            return None;
        }
        let links = (0..n_links)
            .map(|_| Some((take_u32(&mut b)? as usize, take_u32(&mut b)? as usize)))
            .collect::<Option<Vec<_>>>()?;
        let n_weights = take_u32(&mut b)? as usize;
        if n_weights > 1 + 2 * MOST_LITS + MOST_LINKS {
            return None;
        }
        let weights = (0..n_weights).map(|_| take_u64(&mut b)).collect::<Option<Vec<_>>>()?;
        b.is_empty().then_some(Self { unit, lits, groups, links, weights })
    }
}

/// Markets, how many of each of their legs a vault has (or owes, below 0), and whether a claim is paid as soon as its own market has an outcome.
#[derive(Clone, Debug)]
pub struct Book {
    markets: Vec<Terms>,
    coef: Vec<Vec<i64>>,
    prompt: bool,
}

/// The atoms of a group, its rules over them, and the levels that tell them apart.
struct Grid {
    atoms: Vec<Atom>,
    trees: Vec<Tree>,
    cuts: Vec<u64>,
}

impl Grid {
    /// `k` at every cell, by a number of each atom in it.
    fn each(&self, mut k: impl FnMut(&[u64]) -> Result<(), Why>) -> Result<(), Why> {
        let sides = u32::try_from(self.atoms.len()).map_err(|_| "more cells than a receiver takes")?;
        if self.cuts.len().checked_pow(sides).is_none_or(|n| n > MOST_CELLS) {
            return Err("more cells than a receiver takes");
        }
        let mut at = vec![0usize; self.atoms.len()];
        let mut values = vec![self.cuts[0]; self.atoms.len()];
        loop {
            k(&values)?;
            let Some(i) = at.iter().position(|i| i + 1 < self.cuts.len()) else { return Ok(()) };
            at[i] += 1;
            values[i] = self.cuts[at[i]];
            at[..i].fill(0);
            values[..i].fill(self.cuts[0]);
        }
    }
}

impl Book {
    /// `None` where `coef` is not a number for each leg of each market.
    pub fn new(markets: Vec<Terms>, coef: Vec<Vec<i64>>, prompt: bool) -> Option<Self> {
        let fits = markets.len() == coef.len() && markets.iter().zip(&coef).all(|(m, c)| m.failure.len() == c.len());
        (fits && !markets.is_empty()).then_some(Book { markets, coef, prompt })
    }

    fn grid(&self, markets: &[usize], lits: &[&Lit]) -> Result<Grid, Why> {
        let (mut atoms, mut cuts) = (vec![], vec![0]);
        let mut trees = vec![];
        for m in markets {
            let m = &self.markets[*m];
            cuts.extend(&m.pays.cuts);
            trees.push(Tree::of(&m.rule, &mut atoms, &mut cuts).ok_or("a rule that is of no state")?);
        }
        for l in lits {
            place(&mut atoms, l.atom.clone());
            cuts.push(l.level);
        }
        cuts.sort_unstable();
        cuts.dedup();
        Ok(Grid { atoms, trees, cuts })
    }

    /// Lean `groupFloor`.
    fn floor(&self, markets: &[usize], grid: &Grid, a: &[u64]) -> Result<i128, Why> {
        markets.iter().zip(&grid.trees).try_fold(0i128, |s, (m, t)| {
            let terms = &self.markets[*m];
            let at = cell(&terms.pays.cuts, t.at(a)?) as usize;
            s.checked_add(terms.floor(&self.coef[*m], at, self.prompt)?)
        }).ok_or(TOO_LARGE)
    }

    /// Lean `certShape`: every market is in one group, each group keeps its bound in every cell, and each link follows.
    fn shape(&self, c: &PolytopeMarginCert) -> Result<(), Why> {
        let n = c.lits.len();
        if n > MOST_LITS || c.links.len() > MOST_LINKS {
            return Err("more thresholds than a receiver takes");
        }
        let mut seen = vec![false; self.markets.len()];
        for m in c.groups.iter().flat_map(|g| &g.markets) {
            if std::mem::replace(seen.get_mut(*m).ok_or("a market that is none")?, true) {
                return Err("a market in two groups");
            }
        }
        if seen.contains(&false) {
            return Err("a market in no group");
        }
        for (i, j) in &c.links {
            let (a, b) = c.lits.get(*i).zip(c.lits.get(*j)).ok_or("a link of no threshold")?;
            if !a.implies(b) {
                return Err("a threshold that does not follow");
            }
        }
        for g in &c.groups {
            if g.pot.len() != n {
                return Err("not one number a threshold");
            }
            let used: Vec<(&Lit, i64)> = c.lits.iter().zip(g.pot.iter().copied()).filter(|x| x.1 != 0).collect();
            let grid = self.grid(&g.markets, &used.iter().map(|x| x.0).collect::<Vec<_>>())?;
            let at: Vec<(usize, u64, i64)> = used.iter().map(|(l, p)| (grid.atoms.iter().position(|a| *a == l.atom).expect("placed"), l.level, *p)).collect();
            grid.each(|a| {
                let bound = at.iter().filter(|(i, level, _)| *level <= a[*i]).fold(i128::from(g.base), |s, x| s + i128::from(x.2));
                match bound.checked_mul(c.unit.into()).ok_or(TOO_LARGE)? <= self.floor(&g.markets, &grid, a)? {
                    true => Ok(()),
                    false => Err("a group that can come to less than its bound"),
                }
            })?;
        }
        Ok(())
    }

    /// Whether `posted` is enough at every joint outcome, by the certificate (Lean `checkPolytopeMarginCert`, `check_sound`).
    pub fn check(&self, posted: u64, c: &PolytopeMarginCert) -> Result<(), Why> {
        self.shape(c)?;
        c.farkas(posted.checked_div(c.unit).unwrap_or(0))
    }

    /// The least money under the book that a certificate accepts here, and one that does.
    pub fn solve(&self) -> Result<(u64, PolytopeMarginCert), Why> {
        // Markets that share an atom are together.
        let mut clusters: Vec<(Vec<usize>, Vec<Atom>)> = vec![];
        for m in 0..self.markets.len() {
            let mut one = (vec![m], self.grid(&[m], &[])?.atoms);
            clusters.retain(|c| {
                let apart = !c.1.iter().any(|a| one.1.contains(a));
                if !apart {
                    one.0.extend(&c.0);
                    c.1.iter().for_each(|a| { place(&mut one.1, a.clone()); });
                }
                apart
            });
            one.0.sort_unstable();
            clusters.push(one);
        }
        // What each comes to, and as thresholds where it is of one atom.
        let (mut lits, mut steps, mut bases) = (vec![], vec![], vec![]);
        for (g, (markets, atoms)) in clusters.iter().enumerate() {
            let grid = self.grid(markets, &[])?;
            if let [atom] = &atoms[..] {
                let mut previous = None;
                grid.each(|a| {
                    let value = self.floor(markets, &grid, a)?;
                    match previous {
                        None => bases.push(value),
                        Some(old) if old != value => {
                            steps.push((g, value.checked_sub(old).ok_or(TOO_LARGE)?));
                            lits.push(Lit { atom: atom.clone(), level: a[0] });
                        }
                        Some(_) => {}
                    }
                    previous = Some(value);
                    Ok(())
                })?;
            } else {
                let mut minimum = i128::MAX;
                grid.each(|a| {
                    minimum = minimum.min(self.floor(markets, &grid, a)?);
                    Ok(())
                })?;
                bases.push(minimum);
            }
        }
        if lits.len() > MOST_LITS {
            return Err("more thresholds than a receiver takes");
        }
        let unit = steps.iter().map(|s| s.1).chain(bases.iter().copied()).fold(0u128, |a, b| gcd(a, b.unsigned_abs())).max(1);
        let small = |x: i128| i64::try_from(x / i128::try_from(unit).map_err(|_| TOO_LARGE)?).map_err(|_| TOO_LARGE);
        let gain = steps.iter().map(|s| small(s.1)).collect::<Result<Vec<_>, _>>()?;
        // Of one atom the threshold under it is enough; between atoms the highest that follows, which has those under it.
        let n = lits.len();
        let mut runs = vec![];
        let mut lo = 0;
        while lo < n {
            let mut hi = lo + 1;
            while hi < n && lits[hi].atom == lits[lo].atom {
                hi += 1;
            }
            runs.push(lo..hi);
            lo = hi;
        }
        let mut links = vec![];
        for i in 0..n {
            for run in &runs {
                // Levels increase within a run, so implied levels form a prefix.
                let count = if run.contains(&i) {
                    i - run.start
                } else {
                    lits[run.clone()].partition_point(|other| lits[i].implies(other))
                };
                if count > 0 {
                    links.push((i, run.start + count - 1));
                }
            }
        }
        if links.len() > MOST_LINKS {
            return Err("more thresholds than a receiver takes");
        }
        let (weights, low) = least(&gain, &links)?;
        let groups = clusters.into_iter().enumerate().map(|(g, (markets, _))| {
            Ok(Group { markets, base: small(bases[g])?, pot: steps.iter().zip(&gain).map(|(s, x)| if s.0 == g { *x } else { 0 }).collect() })
        }).collect::<Result<Vec<_>, Why>>()?;
        let units = groups.iter().fold(low, |s, g| s + i128::from(g.base)).min(0).unsigned_abs();
        let posted = units.checked_mul(unit).and_then(|x| u64::try_from(x).ok()).ok_or(TOO_LARGE)?;
        let cert = PolytopeMarginCert { unit: unit.try_into().map_err(|_| TOO_LARGE)?, lits, groups, links, weights };
        Ok((posted, cert))
    }

    /// What a run of `R_farkas_lia` is asked, for a receiver of `cert`, whose multipliers it does not look at.
    fn problem(cert: &PolytopeMarginCert, posted: u64) -> Result<ReflectiveProblem, Why> {
        Ok(ReflectiveProblem::Linear { n_vars: cert.lits.len(), rows: cert.rows(posted.checked_div(cert.unit).unwrap_or(0))? })
    }

    /// The run that shows a certificate's multipliers, to prove.
    pub fn farkas_run(&self, posted: u64, cert: &PolytopeMarginCert) -> Result<PreparedReflectiveRun, Why> {
        self.check(posted, cert)?;
        let ReflectiveProblem::Linear { n_vars, rows } = Self::problem(cert, posted)? else { unreachable!("a linear problem") };
        let weights = cert.weights.iter().map(|w| u32::try_from(*w).ok().filter(|_| *w < MOST_WEIGHT).ok_or(TOO_LARGE)).collect::<Result<Vec<_>, _>>()?;
        Ok(build_farkas_lia_run(n_vars, &rows, &weights, None))
    }

    /// [`Self::check`] of a certificate whose multipliers a proof has instead (Lean `farkas_lia_covers`).
    pub fn check_shown(&self, posted: u64, cert: &PolytopeMarginCert, statement: &SemVmStatement, profile: BinZkProfile, proof: &SemVmZkProof) -> Result<(), Why> {
        self.shape(cert)?;
        verify_reflective_zk(&Self::problem(cert, posted)?, statement, profile, proof).map_err(|_| "a proof of something else")
    }
}

/// Lean `checkPolytopeMarginCert`.
pub fn check_polytope_margin_cert(book: &Book, posted: u64, cert: &PolytopeMarginCert) -> bool {
    book.check(posted, cert).is_ok()
}

fn gcd(a: u128, b: u128) -> u128 {
    if b == 0 { a } else { gcd(b, a % b) }
}

/// The least of `sum gain[k] z[k]` over thresholds `z` of 0 and 1 with `z[i] <= z[j]` for each link, and multipliers that say so: a minimum cut between the thresholds that lose and those
/// that gain. What loses and finds nothing that gains under it is the least; what gains and is not used up is held down by nothing but 0.
fn least(gain: &[i64], links: &[(usize, usize)]) -> Result<(Vec<u64>, i128), Why> {
    let n = gain.len();
    let mut over: Vec<u64> = gain.iter().map(|g| g.min(&0).unsigned_abs()).collect();
    let mut room: Vec<u64> = gain.iter().map(|g| (*g).max(0) as u64).collect();
    let mut flow = vec![0u64; links.len()];
    let mut out: Vec<Vec<(usize, usize, bool)>> = vec![vec![]; n];
    for (e, (i, j)) in links.iter().enumerate() {
        out[*i].push((*j, e, true));
        out[*j].push((*i, e, false));
    }
    loop {
        // The shortest way from one that still loses to one that still gains.
        let mut from: Vec<Option<(usize, usize, bool)>> = vec![None; n];
        let mut queue: Vec<usize> = (0..n).filter(|i| over[*i] != 0).collect();
        let mut seen: Vec<bool> = over.iter().map(|x| *x != 0).collect();
        let mut head = 0;
        let end = loop {
            let Some(&i) = queue.get(head) else { break None };
            head += 1;
            if room[i] != 0 {
                break Some(i);
            }
            for &(j, e, along) in &out[i] {
                if !seen[j] && (along || flow[e] != 0) {
                    seen[j] = true;
                    from[j] = Some((i, e, along));
                    queue.push(j);
                }
            }
        };
        let Some(end) = end else { break };
        let (mut at, mut most) = (end, room[end]);
        while let Some((i, e, along)) = from[at] {
            most = if along { most } else { most.min(flow[e]) };
            at = i;
        }
        most = most.min(over[at]);
        over[at] -= most;
        room[end] -= most;
        at = end;
        while let Some((i, e, along)) = from[at] {
            flow[e] = if along { flow[e].checked_add(most).ok_or(TOO_LARGE)? } else { flow[e] - most };
            at = i;
        }
    }
    let low = -over.iter().map(|x| i128::from(*x)).sum::<i128>();
    Ok(([&[1], &over[..], &room, &flow].concat(), low))
}

/// Four neighbouring bands of one price, each sold in its own market.
/// The registered commitment identifies the four sizes without disclosing them.
/// A hidden position uses a private salt and only its registered digest is passed
/// to the verifier. The node's portfolio path already has the coefficients and
/// recomputes the digest itself. See Lean `registered_bands_covered`.
pub mod bands {
    use std::sync::OnceLock;

    use dsig_binfield::BinZkProfile;
    use dsig_binfield::pcs_plan::Destination;
    use dsig_field::rng::XofRng;
    use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};

    pub const BANDS: usize = 4;
    const SLRN: &[u8] = include_bytes!("../../../panzk-zkvm/artifacts/polytope_margin/bands4.slrn");

    // PolytopeMarginKernel.bandCircuit: the set count, then the first four words
    // of the last hash state. Neither the four sizes nor the salt is public.
    const PUBLIC: [usize; 5] = [0, 307, 308, 309, 310];

    fn circuit() -> Result<&'static LoadedSlabCircuit, String> {
        static C: OnceLock<LoadedSlabCircuit> = OnceLock::new();
        let c = C.get_or_init(|| LoadedSlabCircuit::from_slbc_bytes(include_bytes!("../../../panzk-zkvm/artifacts/polytope_margin/bands4.slbc")).expect("the circuit that Lean emits"));
        if c.pub_io_words() != PUBLIC {
            return Err(format!("bands4 public words {:?}, expected {PUBLIC:?} (scripts/emit-all panzk/polytope-margin)", c.pub_io_words()));
        }
        Ok(c)
    }

    pub type Commitment = [u64; 4];
    pub type Salt = [u64; 2];

    fn context(binding: &[u8]) -> Vec<u8> {
        [b"SSQ/MARGIN/BANDS/v2", binding].concat()
    }

    fn statement(sets: u64, digest: &Commitment) -> [u64; 5] {
        let &[a, b, c, d] = digest;
        [sets, a, b, c, d]
    }

    /// The emitted circuit computes the digest and enforces the four comparisons.
    fn witness(circuit: &LoadedSlabCircuit, sets: u64, sizes: &[u64; BANDS], salt: &Salt) -> Result<(Vec<u64>, Commitment), String> {
        let &[a, b, c, d] = sizes;
        let w = circuit.run(SLRN, &[sets, a, b, c, d, salt[0], salt[1]]).map_err(|e| format!("{e:?}"))?;
        let [_, i, j, k, l] = PUBLIC;
        let digest = [w[i], w[j], w[k], w[l]];
        circuit.check_witness(&statement(sets, &digest), &w).map_err(|e| format!("band cover refused: {e:?}"))?;
        Ok((w, digest))
    }

    /// Lean `bandCommit` depends only on the four sizes and two salt words.
    /// Every input is covered at the maximum set count.
    pub fn commit(sizes: &[u64; BANDS], salt: &Salt) -> Result<Commitment, String> {
        witness(circuit()?, u64::MAX, sizes, salt).map(|(_, digest)| digest)
    }

    pub fn prove(
        sets: u64,
        sizes: &[u64; BANDS],
        salt: &Salt,
        binding: &[u8],
        profile: BinZkProfile,
        rng: &mut XofRng,
    ) -> Result<(Commitment, SlabCircuitProof), String> {
        let circuit = circuit()?;
        let (w, digest) = witness(circuit, sets, sizes, salt)?;
        let proof = prove_slab_circuit(circuit, &statement(sets, &digest), &w, &context(binding), profile, Destination::Offchain, rng)
            .map_err(|e| format!("{e:?}"))?;
        Ok((digest, proof))
    }

    pub fn verify(sets: u64, registered: &Commitment, binding: &[u8], profile: BinZkProfile, proof: &SlabCircuitProof) -> Result<(), String> {
        verify_slab_circuit(circuit()?, &statement(sets, registered), &context(binding), profile, Destination::Offchain, proof)
            .map_err(|e| format!("{e:?}"))
    }

    #[cfg(test)]
    pub(super) fn covered(sets: u64, sizes: &[u64; BANDS]) -> bool {
        witness(circuit().unwrap(), sets, sizes, &[0, 0]).is_ok()
    }
}

#[cfg(test)]
mod tests {
    use super::super::market_rule::{Bits, Block, Feed, Read, Window};
    use super::super::partition_key::even;
    use super::super::portfolio::Prog;
    use super::*;
    use dsig_field::rng::XofRng;

    fn eth() -> Feed {
        Feed::Evm { chain: 1, account: [7; 20], slot: [3; 32] }
    }

    fn sol() -> Feed {
        Feed::Solana { chain: [0; 32], address: [9; 32], offset: 64 }
    }

    fn seen(feed: Feed, stat: Stat) -> Rule {
        Rule::Path(Path { feed, read: Read::Whole(Bits::word(0)), window: Window { start: 100, every: 1, count: 3 }, stat })
    }

    fn all_to(k: usize, leg: usize) -> Vec<u64> {
        (0..k).map(|i| if i == leg { 100 } else { 0 }).collect()
    }

    fn ranges(cuts: &[u64], rule: Rule, failure: Vec<u64>) -> Terms {
        Terms::new(&Basis::Ranges { cuts: cuts.to_vec() }, 100, &rule, failure).unwrap()
    }

    fn ladder(failure: &[u64]) -> Vec<Terms> {
        (0..4).map(|m| ranges(&[1000 + 100 * m, 1100 + 100 * m], seen(eth(), Stat::Last), failure.to_vec())).collect()
    }

    /// Solved, accepted, and neither with a unit less nor with any one multiplier or bound changed for the better.
    fn solved(markets: Vec<Terms>, coef: Vec<Vec<i64>>, prompt: bool) -> u64 {
        let book = Book::new(markets, coef, prompt).unwrap();
        let (posted, cert) = book.solve().unwrap();
        assert_eq!(book.check(posted, &cert), Ok(()));
        assert!(posted == 0 || !check_polytope_margin_cert(&book, posted - 1, &cert));
        for g in 0..cert.groups.len() {
            let mut more = cert.clone();
            more.groups[g].base += 1;
            assert!(book.check(posted, &more).is_err());
        }
        // The rows that a proof is of have the same multipliers.
        let rows = cert.rows(posted / cert.unit).unwrap();
        let weigh = |f: &dyn Fn(&(Vec<i64>, i64)) -> i64| rows.iter().zip(&cert.weights).map(|(r, w)| i128::from(f(r)) * i128::from(*w)).sum::<i128>();
        assert!((0..cert.lits.len()).all(|k| weigh(&|r| r.0[k]) == 0) && weigh(&|r| r.1) < 0);
        posted
    }

    /// Lean `polytope_strictly_beats_separable_cover`, `even_failure_costs`.
    #[test]
    fn four_bands_need_one_set() {
        let sold = vec![vec![0, -1, 0]; 4];
        let claim = |market| Box::new(Prog::Claim { market, leg: 1 });
        let all = Prog::Both(Box::new(Prog::Both(claim(0), claim(1))), Box::new(Prog::Both(claim(2), claim(3))));
        let less = Prog::Less(Box::new(Prog::Times(0, claim(0))), Box::new(all));
        assert_eq!(less.coef(&[3; 4]).unwrap(), sold);
        assert_eq!(less.plan(&[3; 4]).unwrap().cover.iter().sum::<u64>() * 100, 400);
        for prompt in [false, true] {
            assert_eq!(solved(ladder(&all_to(3, 0)), sold.clone(), prompt), 100);
            assert_eq!(solved(ladder(&even(3, 100)), sold.clone(), prompt), 199);
        }
        // Lean `ladderCert`: each band by itself, and all thresholds but the outer two cancel.
        let book = Book::new(ladder(&all_to(3, 0)), sold, true).unwrap();
        let Rule::Path(last) = seen(eth(), Stat::Last) else { unreachable!() };
        let group = |m: usize| Group { markets: vec![m], base: 0, pot: (0..5).map(|k| if k == m { -1 } else { i64::from(k == m + 1) }).collect() };
        let mut cert = PolytopeMarginCert {
            unit: 100,
            lits: (0..5).map(|k| Lit { atom: Atom::Path(last.clone()), level: 1000 + 100 * k }).collect(),
            groups: (0..4).map(group).collect(),
            links: vec![],
            weights: vec![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
        };
        assert!(check_polytope_margin_cert(&book, 100, &cert));
        assert_eq!(book.check(99, &cert), Err("not enough is posted"));
        for i in 0..cert.weights.len() {
            cert.weights[i] ^= 1;
            assert!(book.check(100, &cert).is_err());
            cert.weights[i] ^= 1;
        }
        for (change, why) in [
            (&(|c: &mut PolytopeMarginCert| c.groups[1].markets[0] = 0) as &dyn Fn(&mut PolytopeMarginCert), "a market in two groups"),
            (&|c| c.groups[1].markets.clear(), "a market in no group"),
            (&|c| c.groups[1].markets[0] = 4, "a market that is none"),
            (&|c| c.lits[1].level = 1150, "a group that can come to less than its bound"),
            (&|c| c.lits[0].atom = Atom::Median(vec![last.clone()]), "a group that can come to less than its bound"),
            (&|c| (c.links, c.weights) = (vec![(0, 1)], [&c.weights[..], &[0]].concat()), "a threshold that does not follow"),
            (&|c| (c.links, c.weights) = (vec![(9, 1)], [&c.weights[..], &[0]].concat()), "a link of no threshold"),
        ] {
            let mut bad = cert.clone();
            change(&mut bad);
            assert_eq!(book.check(100, &bad), Err(why));
        }
    }

    /// Lean `tooth_cross_feed_mismatch_is_refused`, `tooth_same_rule_hedge_needs_collateral`, `failure_row_nets`.
    #[test]
    fn a_long_leg_counts_for_what_failure_pays_it() {
        let hedge = vec![vec![0, 1, 0], vec![0, -1, 0]];
        let pair = |other: Feed, to: usize| {
            vec![ranges(&[1000, 1100], seen(eth(), Stat::Last), all_to(3, to)), ranges(&[1000, 1100], seen(other, Stat::Last), all_to(3, 0))]
        };
        for prompt in [false, true] {
            assert_eq!(solved(pair(sol(), 0), hedge.clone(), prompt), 100);
            assert_eq!(solved(pair(sol(), 1), hedge.clone(), prompt), 100);
            assert_eq!(solved(pair(eth(), 0), hedge.clone(), prompt), 100);
        }
        // It is paid all when its market fails. The money may come late.
        assert_eq!(solved(pair(eth(), 1), hedge.clone(), false), 0);
        assert_eq!(solved(pair(eth(), 1), hedge.clone(), true), 100);
        // The one feed has its number and the other has none: the certificate for one feed is not one for two.
        let one = Book::new(pair(eth(), 1), hedge.clone(), false).unwrap().solve().unwrap().1;
        let two = Book::new(pair(sol(), 1), hedge, false).unwrap();
        assert_eq!(two.check(0, &one), Err("a group that can come to less than its bound"));
    }

    fn conditional() -> Vec<Terms> {
        let given = Rule::Given { a: Box::new(seen(eth(), Stat::Last)), cuts: vec![1000], row: 1, b: Box::new(seen(sol(), Stat::Last)), then: vec![50] };
        vec![ranges(&[1, 2], given, all_to(3, 0)), ranges(&[1000], seen(eth(), Stat::Last), all_to(2, 1))]
    }

    fn barrier() -> Vec<Terms> {
        vec![ranges(&[1], seen(eth(), Stat::Touches { up: true, level: 1100 }), all_to(2, 0)), ranges(&[1100], seen(eth(), Stat::Most), all_to(2, 1))]
    }

    /// Lean `conditional_legs_net`, `barrier_nets_early`, `far_bumps_net`.
    #[test]
    fn legs_that_exclude_each_other_net() {
        assert_eq!(solved(conditional(), vec![vec![0, -1, 0], vec![-1, 0]], true), 100);
        assert_eq!(solved(conditional(), vec![vec![0, -1, 0], vec![0, -1]], true), 200);
        let coef = vec![vec![0, -1], vec![-1, 0]];
        assert_eq!(solved(barrier(), coef.clone(), true), 100);
        let book = Book::new(barrier(), coef, true).unwrap();
        let mut cert = book.solve().unwrap().1;
        // Each threshold follows from the other.
        assert_eq!(cert.links, [(0, 1), (1, 0)]);
        cert.links.clear();
        cert.weights.truncate(1 + 2 * cert.lits.len());
        assert!(book.check(100, &cert).is_err());
        let bumps = Terms::new(&Basis::Spline { cells: 4, width: 10, degree: 2 }, 100, &seen(eth(), Stat::Mean), all_to(6, 3)).unwrap();
        let leg = |i: usize| (0..6).map(|j| -i64::from(i == j)).collect::<Vec<_>>();
        assert_eq!(solved(vec![bumps.clone(), bumps.clone()], vec![leg(0), leg(5)], true), 100);
        assert_eq!(solved(vec![bumps.clone(), bumps], vec![leg(1), leg(2)], true), 200);
    }

    /// Against the rules themselves: every history of two feeds over a few numbers, with samples missing, and every market failing or not. The solver's money is never less than the worst, and
    /// it is the worst where the links between thresholds are all there is between the paths.
    #[test]
    fn no_history_owes_more_than_is_posted() {
        let mut rng = XofRng::from_seed([4; 32]);
        let numbers = [0u64, 6, 12, 17, 25];
        let window = Window { start: 100, every: 1, count: 2 };
        let mut some = 0;
        for round in 0..240 {
            let mut pick = |n: u64| rng.next_u64() % n;
            let two = round % 3 == 0;
            let mut path = || {
                let level = [5, 10, 20][pick(3) as usize];
                let stat = [Stat::Last, Stat::Least, Stat::Most, Stat::Mean, Stat::Touches { up: true, level }, Stat::Touches { up: false, level }][pick(6) as usize];
                Rule::Path(Path { feed: if pick(4) == 0 { sol() } else { eth() }, read: Read::Whole(Bits::word(0)), window, stat })
            };
            let touch = |r: &Rule| matches!(r, Rule::Path(Path { stat: Stat::Touches { .. }, .. }));
            let mut markets = vec![];
            for _ in 0..3 {
                let a = path();
                let own = if touch(&a) { vec![1] } else { vec![5, 15] };
                markets.push(if two && markets.is_empty() {
                    let b = path();
                    let then = if touch(&b) { vec![1] } else { vec![10] };
                    (Rule::Given { a: Box::new(a), cuts: own, row: 1, b: Box::new(b), then }, vec![1, 2])
                } else {
                    (a, own)
                });
            }
            let prompt = rng.next_u64() % 2 == 0;
            let coef: Vec<Vec<i64>> = markets.iter().map(|m| (0..=m.1.len()).map(|_| (rng.next_u64() % 7) as i64 - 4).collect()).collect();
            let failure: Vec<Vec<u64>> = markets.iter().map(|m| if rng.next_u64() % 2 == 0 { even(m.1.len() + 1, 100) } else { all_to(m.1.len() + 1, 0) }).collect();
            let terms = markets.iter().zip(&failure).map(|(m, f)| ranges(&m.1, m.0.clone(), f.clone())).collect();
            let posted = solved(terms, coef.clone(), prompt);
            let mut worst = 0i128;
            // The samples of both feeds at both times, or none.
            for h in 0..6usize.pow(4) {
                let at = |f: &Feed, t: u64| -> Option<Block> {
                    let i = h / 6usize.pow(((t - 100) * 2) as u32 + u32::from(*f == sol())) % 6;
                    numbers.get(i).map(|n| [*n, 0, 0, 0])
                };
                let owed: i128 = markets.iter().zip(&coef).zip(&failure).map(|((m, c), f)| {
                    let row = |p: &[u64]| c.iter().zip(p).map(|(c, p)| i128::from(*c) * i128::from(*p)).sum::<i128>();
                    let mut low = row(f);
                    if let Some(x) = m.0.eval(&at) {
                        low = low.min(row(&Basis::Ranges { cuts: m.1.clone() }.pays(100, x).unwrap()));
                    }
                    if prompt { low.min(0) } else { low }
                }).sum();
                worst = worst.min(owed);
            }
            assert!(i128::from(posted) >= -worst, "round {round}");
            // Two samples can be any least and any most, and every touch from below is a level of the most.
            let free = |m: &(Rule, Vec<u64>)| matches!(&m.0, Rule::Path(Path { stat: Stat::Least | Stat::Most | Stat::Touches { up: true, .. }, .. }));
            if markets.iter().all(free) {
                assert_eq!(i128::from(posted), -worst, "round {round}");
                some += 1;
            }
        }
        assert!(some > 5, "{some}");
    }

    #[test]
    fn settlement_uses_the_whole_signed_book_and_exact_failure_rows() {
        let k = MarketKey { basis: Basis::Ranges { cuts: vec![10, 20] }, q: 101, rule: seen(eth(), Stat::Last), opens: 0, deadline: 9, epoch_slots: 1, hall: None };
        let row = vec![vec![-2, -1, 1], vec![0, 1, 0]];
        let resolve = |a, b| settle(202, &row, &[(&k, a), (&k, b)]);
        let at = |x| Some(Outcome::Valid(x));
        assert!(resolve(at(0), None).is_err());
        assert_eq!(resolve(at(0), at(0)), Ok(Settlement { liability_owed: 202, excess_collateral_refund: 0 }));
        assert_eq!(resolve(at(0), at(10)), Ok(Settlement { liability_owed: 101, excess_collateral_refund: 101 }));
        assert_eq!(resolve(at(20), at(0)), Ok(Settlement { liability_owed: 0, excess_collateral_refund: 202 }));
        // The thirds are 33, 34, 34. The failed long offsets 34.
        assert_eq!(resolve(at(10), Some(Outcome::Failure)), Ok(Settlement { liability_owed: 67, excess_collateral_refund: 135 }));
        assert_eq!(resolve(Some(Outcome::Failure), at(0)), Ok(Settlement { liability_owed: 66, excess_collateral_refund: 136 }));
        assert!(settle(201, &row, &[(&k, at(0)), (&k, at(0))]).is_err());
        assert!(settle(202, &row, &[(&k, at(0))]).is_err());
        assert!(settle(202, &[vec![-1]], &[(&k, at(0))]).is_err());
        let huge = MarketKey { q: u64::MAX, ..k };
        assert!(settle(0, &[], &[]).is_err());
        assert_eq!(settle(0, &vec![vec![i64::MAX; 3]; 2], &[(&huge, at(0)); 2]), Err(TOO_LARGE));
    }

    /// Terms from a market of the ledger, whose failure is even; and what is not a book.
    #[test]
    fn a_market_of_the_ledger_has_terms() {
        let key = |basis| MarketKey { basis, q: 100, rule: seen(eth(), Stat::Last), opens: 0, deadline: 9, epoch_slots: 1, hall: None };
        let loan = Terms::of(&key(Basis::Waterfall { unit: 10, owed: vec![50] })).unwrap();
        // Of a loan it is not known how much its legs are paid, and no more than all.
        assert_eq!(solved(vec![loan.clone()], vec![vec![-3, 0]], true), 300);
        assert_eq!(solved(vec![Terms::of(&key(Basis::Escrow)).unwrap()], vec![vec![2, 1]], false), 0);
        assert!(Terms::of(&key(Basis::Ranges { cuts: vec![3, 2] })).is_none());
        assert!(Terms::new(&Basis::Escrow, 100, &seen(eth(), Stat::Last), vec![50, 49]).is_none());
        assert!(Book::new(vec![loan.clone()], vec![vec![1]], true).is_none() && Book::new(vec![], vec![], true).is_none());
        // Numbers that do not fit are refused.
        let huge = Terms::new(&Basis::Escrow, u64::MAX, &seen(eth(), Stat::Last), vec![u64::MAX, 0]).unwrap();
        assert_eq!(Book::new(vec![huge], vec![vec![i64::MIN, 0]], true).unwrap().solve(), Err(TOO_LARGE));
    }

    /// The multipliers of the barrier's certificate stay with the prover (Lean `farkas_lia_covers`).
    #[test]
    fn the_multipliers_are_shown_by_a_proof() {
        let book = Book::new(barrier(), vec![vec![0, -1], vec![-1, 0]], true).unwrap();
        let (posted, cert) = book.solve().unwrap();
        assert!(book.farkas_run(posted - 1, &cert).is_err());
        let profile = BinZkProfile::Everyday80;
        let (run, proof) = book.farkas_run(posted, &cert).unwrap().prove_zk(4096, profile, [7; 32]).unwrap();
        let open = PolytopeMarginCert { weights: vec![], ..cert.clone() };
        assert_eq!(book.check_shown(posted, &open, &run.statement, profile, &proof), Ok(()));
        assert_eq!(book.check_shown(posted - 1, &open, &run.statement, profile, &proof), Err("a proof of something else"));
        let mut other = open;
        other.groups[0].pot[0] -= 1;
        assert!(book.check_shown(posted, &other, &run.statement, profile, &proof).is_err());
    }

    /// A proof must match the registered sale as well as the posted sets.
    #[test]
    fn hidden_bands_are_under_the_sets() {
        for (sets, sizes, enough) in [(5, [5, 0, 3, 5], true), (5, [5, 6, 3, 5], false), (0, [0; 4], true), (u64::MAX, [u64::MAX; 4], true), (u64::MAX - 1, [0, 0, 0, u64::MAX], false), (1 << 63, [1, 2, 3, 4], true)] {
            assert_eq!(bands::covered(sets, &sizes), enough);
            // The same as the solver says of so many sold.
            if sets < 100 {
                let book = Book::new(ladder(&all_to(3, 0)), sizes.iter().map(|q| vec![0, -(*q as i64), 0]).collect(), true).unwrap();
                assert_eq!(book.solve().unwrap().0 <= sets * 100, enough);
            }
        }
        let (profile, mut rng) = (BinZkProfile::Everyday80, XofRng::from_seed([5; 32]));
        let sizes = [5, 0, 3, 5];
        let salt = [123, 456];
        assert!(bands::prove(5, &[5, 6, 3, 5], &salt, b"vault", profile, &mut rng).is_err());
        let (digest, proof) = bands::prove(5, &sizes, &salt, b"vault", profile, &mut rng).unwrap();
        assert_eq!(digest, bands::commit(&sizes, &salt).unwrap());
        // Check the public digest against Lean bandCommit independently of the circuit's witness.
        let mut hash = dsig_field::keccak::TurboShake256::new(0x1f);
        hash.absorb(b"SSQBANDS1");
        for word in sizes.into_iter().chain(salt) {
            hash.absorb(&word.to_le_bytes());
        }
        let mut expected = [0; 32];
        hash.squeeze(&mut expected);
        assert_eq!(digest.map(u64::to_le_bytes).as_flattened(), &expected);
        bands::verify(5, &digest, b"vault", profile, &proof).unwrap();
        assert!(bands::verify(4, &digest, b"vault", profile, &proof).is_err());
        assert!(bands::verify(5, &digest, b"another", profile, &proof).is_err());
        for other in [bands::commit(&[5, 0, 4, 5], &salt).unwrap(), bands::commit(&sizes, &[123, 457]).unwrap()] {
            assert_ne!(digest, other);
            assert!(bands::verify(5, &other, b"vault", profile, &proof).is_err());
        }
    }
}
