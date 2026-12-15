//! Static checks on a replayed evidence plan. Treat every import as a use,
//! while retaining shared ranks for the bytes delivered to the recipient.
use super::planner::{self, Objective, Plan, Rule};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Refusal<R, S> {
    Structure(&'static str),
    Missing(R),
    Reused(R),
    Lossy(S),
}

/// Check the n-way lossless join for an explicit, finite policy relation.
/// Each row is (common key, ordered projections of one legal history).
/// Inside a key fiber the observed tuples are a subset of the product of
/// their marginals. Equality of cardinalities therefore proves equality.
/// No enumeration of the (possibly exponential) cross product is needed.
pub fn lossless<K: Ord, V: Ord + Copy>(rows: impl IntoIterator<Item = (K, Vec<V>)>) -> bool {
    let mut fibers = BTreeMap::<_, BTreeSet<_>>::new();
    let mut arity = None;
    for (key, tuple) in rows {
        if tuple.is_empty() || *arity.get_or_insert(tuple.len()) != tuple.len() {
            return false;
        }
        fibers.entry(key).or_default().insert(tuple);
    }
    // An empty policy cannot produce evidence, even if vacuously rectangular.
    let Some(n) = arity else { return false };
    fibers.values().all(|tuples| {
        (0..n).try_fold(1usize, |size, i| {
            let values: BTreeSet<_> = tuples.iter().map(|t| t[i]).collect();
            size.checked_mul(values.len())
        }) == Some(tuples.len())
    })
}

/// Obligations come from the receiver's catalog, never the submitted plan.
/// S identifies one private history, P describes one independently proved
/// projection of it. R identifies a resource in its issuer's spend domain.
pub struct Obligations<R, S, P> {
    pub spends: Vec<R>,
    pub views: Vec<(S, P)>,
}

pub struct Catalog<G, C, R, S, P> {
    rules: Vec<Rule<G, C>>,
    obligations: Vec<Obligations<R, S, P>>,
}

impl<G: Copy + Ord, C: Eq, R: Copy + Ord, S: Copy + Ord, P: Copy> Catalog<G, C, R, S, P> {
    pub fn new() -> Self {
        Self {
            rules: vec![],
            obligations: vec![],
        }
    }

    pub fn add(&mut self, rule: Rule<G, C>, obligations: Obligations<R, S, P>) {
        self.rules.push(rule);
        self.obligations.push(obligations);
    }

    pub fn rules(&self) -> &[Rule<G, C>] {
        &self.rules
    }

    /// Re-derive the requested spends from scratch. The set is a prediction
    /// for a single snapshot. This has no ledger or execution interface.
    pub fn inspect(
        &self,
        plan: &Plan,
        roots: &[G],
        available: &[C],
        inventory: &BTreeSet<R>,
        compatible: impl Fn(S, &[P]) -> bool,
    ) -> Result<BTreeSet<R>, Refusal<R, S>> {
        planner::replay(
            plan,
            &self.rules,
            roots,
            available,
            Objective::Bytes,
            u64::MAX,
        )
        .map_err(Refusal::Structure)?;

        // Reverse topological order. Count paths including duplicate edges
        // and roots, saturating at two because every spend is single-use.
        let mut uses = vec![0u8; plan.steps.len()];
        for &rank in &plan.roots {
            uses[rank] = (uses[rank] + 1).min(2);
        }
        let mut needed = BTreeSet::new();
        let mut cuts = BTreeMap::<_, Vec<_>>::new();
        for (rank, step) in plan.steps.iter().enumerate().rev() {
            let guard = &self.obligations[step.rule];
            for &right in &guard.spends {
                if !inventory.contains(&right) {
                    return Err(Refusal::Missing(right));
                }
                if uses[rank] > 1 || !needed.insert(right) {
                    return Err(Refusal::Reused(right));
                }
            }
            // A single sealed artifact referenced twice is one projection.
            for &(scope, projection) in &guard.views {
                cuts.entry(scope).or_default().push(projection);
            }
            for &parent in &step.imports {
                uses[parent] = (uses[parent] + uses[rank]).min(2);
            }
        }
        for (scope, views) in cuts {
            if !compatible(scope, &views) {
                return Err(Refusal::Lossy(scope));
            }
        }
        Ok(needed)
    }
}
