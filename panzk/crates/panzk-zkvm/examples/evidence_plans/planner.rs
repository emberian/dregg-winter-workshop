//! Exhaustive planning for small trusted catalogs of reusable evidence.
//! An output key must encode every distinction a consumer cares about.
//! A rule is an admitted inference or production option, never a proposal
//! for the planner to infer validity from matching labels or prices.
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cost {
    pub bytes: u64,
    pub produce_us: Option<u64>,
    pub verify_us: Option<u64>,
}

impl Cost {
    pub const ZERO: Self = Self {
        bytes: 0,
        produce_us: Some(0),
        verify_us: Some(0),
    };

    fn add(self, other: Self) -> Option<Self> {
        let sum = |a: Option<u64>, b: Option<u64>| match a.zip(b) {
            Some((x, y)) => x.checked_add(y).map(Some),
            None => Some(None),
        };
        Some(Self {
            bytes: self.bytes.checked_add(other.bytes)?,
            produce_us: sum(self.produce_us, other.produce_us)?,
            verify_us: sum(self.verify_us, other.verify_us)?,
        })
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Objective {
    Bytes,
    SerialNs { checks: u64, ns_per_byte: u64 },
}

impl Objective {
    fn score<G>(self, cost: Cost) -> Result<u128, Refusal<G>> {
        let bytes = u128::from(cost.bytes);
        match self {
            Self::Bytes => Ok(bytes),
            Self::SerialNs {
                checks,
                ns_per_byte,
            } => {
                let produce = u128::from(cost.produce_us.ok_or(Refusal::Unmeasured)?) * 1000;
                if checks == 0 {
                    return Ok(produce);
                }
                let verify = u128::from(cost.verify_us.ok_or(Refusal::Unmeasured)?) * 1000;
                (bytes * u128::from(ns_per_byte))
                    .checked_add(verify)
                    .and_then(|n| n.checked_mul(u128::from(checks)))
                    .and_then(|n| n.checked_add(produce))
                    .ok_or(Refusal::Overflow)
            }
        }
    }
}

#[derive(Debug)]
pub struct Rule<G, C> {
    pub name: &'static str,
    pub output: G,
    pub inputs: Vec<G>,
    pub requires: Vec<C>,
    pub cost: Cost,
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Refusal<G> {
    EmptyRequest,
    NoProducer(G),
    Denied(usize),
    Cycle(G),
    OverBudget,
    Unmeasured,
    Overflow,
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Clone)]
pub struct Step {
    /// Index in the caller's trusted catalog.
    pub rule: usize,
    /// Earlier ranks, preserving the rule's input order and multiplicity.
    pub imports: Vec<usize>,
}

#[derive(Debug)]
pub struct Plan {
    pub steps: Vec<Step>,
    pub roots: Vec<usize>,
    pub cost: Cost,
    pub score: u128,
}

#[derive(Debug)]
pub struct Search<G> {
    pub ranked: Vec<Plan>,
    /// Branch diagnostics. A blocked alternative need not block the request.
    pub refused: BTreeSet<Refusal<G>>,
}

#[derive(Clone)]
enum Task<G> {
    Need(G),
    Emit(usize),
}

#[derive(Clone)]
struct Partial<G> {
    todo: Vec<Task<G>>,
    // None marks an ancestor currently being expanded.
    ranks: BTreeMap<G, Option<usize>>,
    steps: Vec<Step>,
    cost: Cost,
}

/// Select one producer per distinct output across *all* roots. Keep even
/// locally dominated partial choices: a sibling may need their dependencies.
/// Costs are incremental, for one audience receiving the whole closure.
pub fn search<G: Ord + Copy, C: Eq>(
    rules: &[Rule<G, C>],
    roots: &[G],
    available: &[C],
    objective: Objective,
    max_bytes: u64,
) -> Search<G> {
    let mut ranked = vec![];
    let mut refused = BTreeSet::new();
    if roots.is_empty() {
        refused.insert(Refusal::EmptyRequest);
        return Search { ranked, refused };
    }
    let mut producers: BTreeMap<G, Vec<usize>> = BTreeMap::new();
    for (i, rule) in rules.iter().enumerate() {
        producers.entry(rule.output).or_default().push(i);
    }
    let mut work = vec![Partial {
        todo: roots.iter().rev().copied().map(Task::Need).collect(),
        ranks: BTreeMap::new(),
        steps: vec![],
        cost: Cost::ZERO,
    }];

    'branch: while let Some(mut p) = work.pop() {
        while let Some(task) = p.todo.pop() {
            let goal = match task {
                Task::Emit(i) => {
                    let r = &rules[i];
                    let imports = r.inputs.iter().map(|g| p.ranks[g].unwrap()).collect();
                    p.ranks.insert(r.output, Some(p.steps.len()));
                    p.steps.push(Step { rule: i, imports });
                    continue;
                }
                Task::Need(g) => g,
            };
            match p.ranks.get(&goal) {
                Some(Some(_)) => continue,
                Some(None) => {
                    refused.insert(Refusal::Cycle(goal));
                    continue 'branch;
                }
                None => {}
            }
            let Some(options) = producers.get(&goal) else {
                refused.insert(Refusal::NoProducer(goal));
                continue 'branch;
            };
            for &i in options {
                let r = &rules[i];
                if !r.requires.iter().all(|c| available.contains(c)) {
                    refused.insert(Refusal::Denied(i));
                    continue;
                }
                let Some(cost) = p.cost.add(r.cost) else {
                    refused.insert(Refusal::Overflow);
                    continue;
                };
                if cost.bytes > max_bytes {
                    refused.insert(Refusal::OverBudget);
                    continue;
                }
                let mut next = p.clone();
                next.cost = cost;
                next.ranks.insert(goal, None);
                next.todo.push(Task::Emit(i));
                next.todo
                    .extend(r.inputs.iter().rev().copied().map(Task::Need));
                work.push(next);
            }
            continue 'branch;
        }
        match objective.score(p.cost) {
            Ok(score) => ranked.push(Plan {
                steps: p.steps,
                roots: roots.iter().map(|g| p.ranks[g].unwrap()).collect(),
                cost: p.cost,
                score,
            }),
            Err(e) => {
                refused.insert(e);
            }
        }
    }
    ranked
        .sort_by(|a, b| (a.score, a.cost.bytes, &a.steps).cmp(&(b.score, b.cost.bytes, &b.steps)));
    Search { ranked, refused }
}

/// Structural replay against the caller's rules, policy, and request. A
/// successful return still requires executing each actual checker in order.
pub fn replay<G: Ord + Copy, C: Eq>(
    plan: &Plan,
    rules: &[Rule<G, C>],
    roots: &[G],
    available: &[C],
    objective: Objective,
    max_bytes: u64,
) -> Result<(), &'static str> {
    if roots.is_empty() || roots.len() != plan.roots.len() {
        return Err("bad root count");
    }
    let mut outputs = Vec::new();
    let mut used = vec![false; plan.steps.len()];
    let mut distinct = BTreeSet::new();
    let mut cost = Cost::ZERO;
    for step in &plan.steps {
        let rule = rules.get(step.rule).ok_or("unknown rule")?;
        if !rule.requires.iter().all(|c| available.contains(c)) {
            return Err("capability missing");
        }
        if !distinct.insert(rule.output) || rule.inputs.len() != step.imports.len() {
            return Err("duplicate output or wrong arity");
        }
        for (&rank, goal) in step.imports.iter().zip(&rule.inputs) {
            if outputs.get(rank) != Some(goal) {
                return Err("wrong or forward import");
            }
            used[rank] = true;
        }
        outputs.push(rule.output);
        cost = cost.add(rule.cost).ok_or("cost overflow")?;
    }
    for (&rank, goal) in plan.roots.iter().zip(roots) {
        if outputs.get(rank) != Some(goal) {
            return Err("wrong requested result");
        }
        used[rank] = true;
    }
    if used.contains(&false) {
        return Err("irrelevant work");
    }
    if cost.bytes > max_bytes || cost != plan.cost || objective.score::<G>(cost) != Ok(plan.score) {
        return Err("bad accounting");
    }
    Ok(())
}
