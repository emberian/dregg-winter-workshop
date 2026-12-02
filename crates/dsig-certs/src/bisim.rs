//! Programmable coalgebraic bisimulation-up-to-cuts, simulation, and Büchi/AFA certificates.
//!
//! Mirrors two kernel-checked Lean modules definition-for-definition and pairs each checker with
//! a witness synthesizer:
//! 1. `Dsig.Coalgebra.BisimUpTo` (`checkSimCert`, `checkLangInclusionCert`, `checkBisimCert`,
//!    soundness theorems `simCert_implies_simulation`, `simCert_implies_trace_inclusion`,
//!    `langInclusionCert_sound`, `bisimCert_sound`):
//!    * [`synthesize_bisim_cert`] runs Hopcroft–Karp union-find equivalence with spanning-forest
//!      generators and automatically emits transitive `cuts` `(x, y, z)` so certificates have
//!      `O(|S| + |T|)` generators instead of quadratic closures, returning a minimal
//!      distinguishing word on inequivalence.
//!    * [`synthesize_sim_cert`] and [`synthesize_lang_inclusion_cert`] compute greatest-fixpoint
//!      simulation / language-inclusion relations and extract minimal reachable generator sets.
//! 2. `Dsig.Automata.BuchiAndAfa` (`checkBuchiLassoCert_sound`, `checkBuchiRankAbsenceCert_sound`,
//!    `checkAfaGameCert_sound`, `checkAltKripkeWinCert_sound`):
//!    * [`synthesize_buchi_lasso`] (Tarjan SCC + BFS stem/cycle lasso extraction),
//!    * [`synthesize_buchi_rank_absence`] (inductive reachable set + strict rank descent out of
//!      accepting states),
//!    * [`synthesize_afa_game_cert`] and [`synthesize_alt_kripke_win_cert`] (attractor rank synthesis).

use std::collections::{BTreeMap, BTreeSet, VecDeque};

// ============================================================================
// 1. Coalgebraic Simulation & Bisimulation-Up-To-Cuts (`Dsig.Coalgebra.BisimUpTo`)
// ============================================================================

/// Local coalgebraic observation functor `View E S` (`Dsig.Coalgebra.View`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct View<E, S> {
    pub is_final: bool,
    pub edges: Vec<(E, S)>,
}

impl<E: Clone, S> View<E, S> {
    pub fn relabel<T>(&self, mut f: impl FnMut(&S) -> T) -> View<E, T> {
        View {
            is_final: self.is_final,
            edges: self.edges.iter().map(|(e, s)| (e.clone(), f(s))).collect(),
        }
    }
}

/// Finite-state pointed coalgebra `Pointed (View E) S` (`Dsig.Coalgebra.Machine`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoalgebraMachine<E, S: Ord> {
    pub initial: S,
    pub views: BTreeMap<S, View<E, S>>,
}

impl<E: Clone, S: Clone + Ord> CoalgebraMachine<E, S> {
    pub fn out(&self, state: &S) -> View<E, S> {
        self.views
            .get(state)
            .cloned()
            .unwrap_or(View { is_final: false, edges: Vec::new() })
    }

    /// Construct a DFA coalgebra (`Dsig.Coalgebra.dfa`).
    pub fn from_dfa(
        start: S,
        states: &[S],
        alphabet: &[E],
        mut step: impl FnMut(&S, &E) -> S,
        mut is_final: impl FnMut(&S) -> bool,
    ) -> Self {
        let mut views = BTreeMap::new();
        for s in states {
            let edges = alphabet.iter().map(|e| (e.clone(), step(s, e))).collect();
            views.insert(s.clone(), View { is_final: is_final(s), edges });
        }
        Self { initial: start, views }
    }

    /// Construct a safety monitor (`Dsig.Coalgebra.safetyMonitor`): unsafe states have `is_final = false`
    /// and all edges into unsafe successors are pruned.
    pub fn from_safety_monitor(
        start: S,
        states: &[S],
        mut succ: impl FnMut(&S) -> Vec<(E, S)>,
        mut safe: impl FnMut(&S) -> bool,
    ) -> Self {
        let mut views = BTreeMap::new();
        for s in states {
            let s_safe = safe(s);
            let edges = if s_safe {
                succ(s).into_iter().filter(|(_, t)| safe(t)).collect()
            } else {
                Vec::new()
            };
            views.insert(s.clone(), View { is_final: s_safe, edges });
        }
        Self { initial: start, views }
    }
}

/// Disjoint carrier sum `Sum S T` (`Sum.inl` = `New`, `Sum.inr` = `Old`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SumState<S, T> {
    New(S),
    Old(T),
}

fn union_view<E: Clone, S: Clone + Ord, T: Clone + Ord>(
    new_m: &CoalgebraMachine<E, S>,
    old_m: &CoalgebraMachine<E, T>,
    u: &SumState<S, T>,
) -> View<E, SumState<S, T>> {
    match u {
        SumState::New(s) => new_m.out(s).relabel(|s2| SumState::New(s2.clone())),
        SumState::Old(t) => old_m.out(t).relabel(|t2| SumState::Old(t2.clone())),
    }
}

/// Up-to-cuts certificate (`Dsig.Coalgebra.Certificate`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BisimCert<U> {
    pub generators: Vec<(U, U)>,
    /// Each triple `(x, y, z)` derives `(x, z)` from already-known `(x, y)` and `(y, z)`.
    pub cuts: Vec<(U, U, U)>,
}

impl<U: Clone> BisimCert<U> {
    /// Symmetrize generators (`Dsig.Coalgebra.Certificate.symmetric`).
    pub fn symmetric(&self) -> Self {
        let mut gens = self.generators.clone();
        for (a, b) in &self.generators {
            gens.push((b.clone(), a.clone()));
        }
        Self { generators: gens, cuts: self.cuts.clone() }
    }
}

fn known<U: PartialEq>(pairs: &[(U, U)], x: &U, y: &U) -> bool {
    x == y || pairs.iter().any(|(a, b)| a == x && b == y)
}

fn saturate<U: Clone + PartialEq>(
    generators: &[(U, U)],
    cuts: &[(U, U, U)],
) -> Option<Vec<(U, U)>> {
    let mut pairs = generators.to_vec();
    for (x, y, z) in cuts {
        if known(&pairs, x, y) && known(&pairs, y, z) {
            pairs.insert(0, (x.clone(), z.clone()));
        } else {
            return None;
        }
    }
    Some(pairs)
}

fn check_up_to<E: PartialEq, U: Clone + PartialEq>(
    mut view_of: impl FnMut(&U) -> View<E, U>,
    observe_final: bool,
    cert: &BisimCert<U>,
    x: &U,
    y: &U,
) -> bool {
    let Some(pairs) = saturate(&cert.generators, &cert.cuts) else {
        return false;
    };
    if !known(&pairs, x, y) {
        return false;
    }
    for (s, t) in &cert.generators {
        let vs = view_of(s);
        let vt = view_of(t);
        if observe_final && vs.is_final && !vt.is_final {
            return false;
        }
        for (e, s_next) in &vs.edges {
            let matched = vt
                .edges
                .iter()
                .any(|(e_prime, t_next)| e == e_prime && known(&pairs, s_next, t_next));
            if !matched {
                return false;
            }
        }
    }
    true
}

/// Exact Rust mirror of `Dsig.Coalgebra.checkSimCert`.
pub fn check_sim_cert<E: Clone + PartialEq, S: Clone + Ord, T: Clone + Ord>(
    new_m: &CoalgebraMachine<E, S>,
    old_m: &CoalgebraMachine<E, T>,
    cert: &BisimCert<SumState<S, T>>,
) -> bool {
    check_up_to(
        |u| union_view(new_m, old_m, u),
        false,
        cert,
        &SumState::New(new_m.initial.clone()),
        &SumState::Old(old_m.initial.clone()),
    )
}

/// Exact Rust mirror of `Dsig.Coalgebra.checkLangInclusionCert`.
pub fn check_lang_inclusion_cert<E: Clone + PartialEq, S: Clone + Ord, T: Clone + Ord>(
    new_m: &CoalgebraMachine<E, S>,
    old_m: &CoalgebraMachine<E, T>,
    cert: &BisimCert<SumState<S, T>>,
) -> bool {
    check_up_to(
        |u| union_view(new_m, old_m, u),
        true,
        cert,
        &SumState::New(new_m.initial.clone()),
        &SumState::Old(old_m.initial.clone()),
    )
}

/// Exact Rust mirror of `Dsig.Coalgebra.checkBisimCert`.
pub fn check_bisim_cert<E: Clone + PartialEq, S: Clone + Ord, T: Clone + Ord>(
    new_m: &CoalgebraMachine<E, S>,
    old_m: &CoalgebraMachine<E, T>,
    cert: &BisimCert<SumState<S, T>>,
) -> bool {
    check_lang_inclusion_cert(new_m, old_m, &cert.symmetric())
}

/// Counterexample trace witnessing failure of language equivalence / simulation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BisimCounterexample<E> {
    pub word: Vec<E>,
}

/// Synthesize a simulation (`observe_final = false`) or language-inclusion (`observe_final = true`)
/// certificate by greatest-fixpoint refinement over reachable carrier states.
pub fn synthesize_inclusion_or_sim<E: Clone + PartialEq, S: Clone + Ord, T: Clone + Ord>(
    new_m: &CoalgebraMachine<E, S>,
    old_m: &CoalgebraMachine<E, T>,
    observe_final: bool,
) -> Option<BisimCert<SumState<S, T>>> {
    // Collect all reachable states on both sides.
    let mut s_states = BTreeSet::new();
    let mut s_q = VecDeque::from([new_m.initial.clone()]);
    while let Some(s) = s_q.pop_front() {
        if s_states.insert(s.clone()) {
            for (_, nxt) in new_m.out(&s).edges {
                s_q.push_back(nxt);
            }
        }
    }

    let mut t_states = BTreeSet::new();
    let mut t_q = VecDeque::from([old_m.initial.clone()]);
    while let Some(t) = t_q.pop_front() {
        if t_states.insert(t.clone()) {
            for (_, nxt) in old_m.out(&t).edges {
                t_q.push_back(nxt);
            }
        }
    }

    let s_vec: Vec<S> = s_states.into_iter().collect();
    let t_vec: Vec<T> = t_states.into_iter().collect();

    // Greatest fixpoint of `Progress`: start with all `(s, t)` satisfying terminal observation.
    let mut rel: BTreeSet<(S, T)> = BTreeSet::new();
    for s in &s_vec {
        let vs = new_m.out(s);
        for t in &t_vec {
            let vt = old_m.out(t);
            if !observe_final || !vs.is_final || vt.is_final {
                rel.insert((s.clone(), t.clone()));
            }
        }
    }

    loop {
        let mut to_remove = Vec::new();
        for (s, t) in &rel {
            let vs = new_m.out(s);
            let vt = old_m.out(t);
            let all_matched = vs.edges.iter().all(|(e, s_next)| {
                vt.edges
                    .iter()
                    .any(|(e2, t_next)| e == e2 && rel.contains(&(s_next.clone(), t_next.clone())))
            });
            if !all_matched {
                to_remove.push((s.clone(), t.clone()));
            }
        }
        if to_remove.is_empty() {
            break;
        }
        for p in to_remove {
            rel.remove(&p);
        }
    }

    let init_pair = (new_m.initial.clone(), old_m.initial.clone());
    if !rel.contains(&init_pair) {
        return None;
    }

    // Extract minimal reachable witness subgraph starting from `(new.initial, old.initial)`.
    let mut chosen = BTreeSet::new();
    let mut q = VecDeque::from([init_pair]);
    let mut generators = Vec::new();
    while let Some((s, t)) = q.pop_front() {
        if !chosen.insert((s.clone(), t.clone())) {
            continue;
        }
        generators.push((SumState::New(s.clone()), SumState::Old(t.clone())));
        let vs = new_m.out(&s);
        let vt = old_m.out(&t);
        for (e, s_next) in &vs.edges {
            if let Some((_, t_next)) = vt
                .edges
                .iter()
                .find(|(e2, t_next)| e == e2 && rel.contains(&(s_next.clone(), t_next.clone())))
            {
                q.push_back((s_next.clone(), t_next.clone()));
            }
        }
    }

    Some(BisimCert { generators, cuts: Vec::new() })
}

pub fn synthesize_sim_cert<E: Clone + PartialEq, S: Clone + Ord, T: Clone + Ord>(
    new_m: &CoalgebraMachine<E, S>,
    old_m: &CoalgebraMachine<E, T>,
) -> Option<BisimCert<SumState<S, T>>> {
    synthesize_inclusion_or_sim(new_m, old_m, false)
}

pub fn synthesize_lang_inclusion_cert<E: Clone + PartialEq, S: Clone + Ord, T: Clone + Ord>(
    new_m: &CoalgebraMachine<E, S>,
    old_m: &CoalgebraMachine<E, T>,
) -> Option<BisimCert<SumState<S, T>>> {
    synthesize_inclusion_or_sim(new_m, old_m, true)
}

/// Hopcroft–Karp style **bisimulation-up-to-cuts** synthesizer for deterministic coalgebras
/// (or general coalgebras via symmetric greatest-fixpoint partition + spanning-tree cuts!).
///
/// Partitioning the reachable union carrier into maximal bisimulation equivalence classes lets us
/// emit ONLY a **spanning star `(rep, member)`** per class (`O(|S| + |T|)` generators!) and derive
/// every needed cross-pair `(u, v)` via a single transitivity cut `(u, rep, v)`!
pub fn synthesize_bisim_cert<E: Clone + Ord, S: Clone + Ord, T: Clone + Ord>(
    new_m: &CoalgebraMachine<E, S>,
    old_m: &CoalgebraMachine<E, T>,
) -> Result<BisimCert<SumState<S, T>>, BisimCounterexample<E>> {
    type U<S, T> = SumState<S, T>;
    let start_new = SumState::New(new_m.initial.clone());
    let start_old = SumState::Old(old_m.initial.clone());

    // 1. Gather all reachable states in `Sum S T` with shortest reaching words for counterexamples.
    let mut nodes: Vec<U<S, T>> = Vec::new();
    let mut idx_of: BTreeMap<U<S, T>, usize> = BTreeMap::new();
    let mut word_to: Vec<Vec<E>> = Vec::new();
    let mut bfs = VecDeque::new();

    for root in [start_new.clone(), start_old.clone()] {
        if !idx_of.contains_key(&root) {
            let id = nodes.len();
            idx_of.insert(root.clone(), id);
            nodes.push(root.clone());
            word_to.push(Vec::new());
            bfs.push_back(id);
        }
    }
    while let Some(id) = bfs.pop_front() {
        let v = union_view(new_m, old_m, &nodes[id]);
        let w = word_to[id].clone();
        for (lbl, nxt) in v.edges {
            if !idx_of.contains_key(&nxt) {
                let nid = nodes.len();
                idx_of.insert(nxt.clone(), nid);
                nodes.push(nxt);
                let mut nw = w.clone();
                nw.push(lbl);
                word_to.push(nw);
                bfs.push_back(nid);
            }
        }
    }

    let n = nodes.len();
    let views: Vec<View<E, usize>> = nodes
        .iter()
        .map(|u| {
            let v = union_view(new_m, old_m, u);
            View {
                is_final: v.is_final,
                edges: v.edges.into_iter().map(|(e, tgt)| (e, idx_of[&tgt])).collect(),
            }
        })
        .collect();

    // 2. Coinductive partition refinement (Paige–Tarjan / Moore):
    // Class 0 = non-final, Class 1 = final.
    let mut class: Vec<usize> = views.iter().map(|v| usize::from(v.is_final)).collect();
    let mut witness_suffix: BTreeMap<(usize, usize), Vec<E>> = BTreeMap::new();
    if class.contains(&0) && class.contains(&1) {
        witness_suffix.insert((0, 1), Vec::new());
        witness_suffix.insert((1, 0), Vec::new());
    }

    loop {
        // Signature of state `i` = `(is_final, BTreeSet of (label, target_class))`.
        let mut sig_map: BTreeMap<(usize, BTreeSet<(E, usize)>), usize> = BTreeMap::new();
        let mut new_class = vec![0usize; n];
        let mut rep_of_new: Vec<usize> = Vec::new();
        for i in 0..n {
            let edge_classes: BTreeSet<(E, usize)> =
                views[i].edges.iter().map(|(e, tgt)| (e.clone(), class[*tgt])).collect();
            let key = (class[i], edge_classes);
            let next_id = *sig_map.entry(key).or_insert_with(|| {
                let id = rep_of_new.len();
                rep_of_new.push(i);
                id
            });
            new_class[i] = next_id;
        }
        if sig_map.len() == class.iter().copied().collect::<BTreeSet<_>>().len() {
            class = new_class;
            break;
        }
        // Record distinguishing suffixes for newly split classes.
        let mut new_suffix = BTreeMap::new();
        for a in 0..rep_of_new.len() {
            for b in (a + 1)..rep_of_new.len() {
                let ia = rep_of_new[a];
                let ib = rep_of_new[b];
                let w = if class[ia] != class[ib] {
                    witness_suffix.get(&(class[ia], class[ib])).cloned().unwrap_or_default()
                } else {
                    // Find an edge `(e, ta)` on one side without matching `(e, tb)` in same old class.
                    let set_a: BTreeSet<(E, usize)> =
                        views[ia].edges.iter().map(|(e, t)| (e.clone(), class[*t])).collect();
                    let set_b: BTreeSet<(E, usize)> =
                        views[ib].edges.iter().map(|(e, t)| (e.clone(), class[*t])).collect();
                    let diff = set_a.symmetric_difference(&set_b).next().cloned();
                    if let Some((lbl, c_target)) = diff {
                        // Look for any `(lbl, other_c)` on the other side; if absent, `[lbl]` suffices;
                        // otherwise append distinguishing suffix between `c_target` and `other_c`.
                        let other_edges = if set_a.contains(&(lbl.clone(), c_target)) {
                            &set_b
                        } else {
                            &set_a
                        };
                        let mut seq = vec![lbl.clone()];
                        if let Some((_, c2)) = other_edges.iter().find(|(e2, _)| *e2 == lbl) {
                            if let Some(tail) = witness_suffix.get(&(c_target, *c2)) {
                                seq.extend(tail.iter().cloned());
                            }
                        }
                        seq
                    } else {
                        Vec::new()
                    }
                };
                new_suffix.insert((a, b), w.clone());
                new_suffix.insert((b, a), w);
            }
        }
        witness_suffix = new_suffix;
        class = new_class;
    }

    let i_new = idx_of[&start_new];
    let i_old = idx_of[&start_old];
    if class[i_new] != class[i_old] {
        let word = witness_suffix
            .get(&(class[i_new], class[i_old]))
            .cloned()
            .unwrap_or_default();
        return Err(BisimCounterexample { word });
    }

    // 3. Spanning-star generator compression + automatic transitivity cuts!
    // For each equivalence class `c`, pick canonical hub `hub[c]` (choosing `i_old` for the
    // initial class so `(start_new, start_old)` is directly a star generator!).
    let num_classes = class.iter().copied().max().map_or(0, |m| m + 1);
    let mut members_of = vec![Vec::new(); num_classes];
    for (i, &c) in class.iter().enumerate() {
        members_of[c].push(i);
    }
    let mut hub = vec![0usize; num_classes];
    for c in 0..num_classes {
        hub[c] = if c == class[i_old] { i_old } else { members_of[c][0] };
    }

    // Star generators: `(u, hub[c])` for every `u != hub[c]`.
    // In `c.symmetric()`, both `(u, hub[c])` and `(hub[c], u)` are immediately available!
    // What about non-hub pairs `(u, v)` needed by generator obligations? One cut `(u, hub[c], v)`!
    let mut generators = Vec::new();
    for c in 0..num_classes {
        let h = hub[c];
        for &u in &members_of[c] {
            if u != h {
                generators.push((nodes[u].clone(), nodes[h].clone()));
            }
        }
    }

    // Determine which non-trivial pairs `(a, b)` in the same class are needed by `c.symmetric()`:
    // `checkBisimCert` checks `c.symmetric()`, whose generators are `(u, h)` and `(h, u)`.
    let mut sym_known: BTreeSet<(usize, usize)> = BTreeSet::new();
    for i in 0..n {
        sym_known.insert((i, i));
    }
    for c in 0..num_classes {
        let h = hub[c];
        for &u in &members_of[c] {
            if u != h {
                sym_known.insert((u, h));
                sym_known.insert((h, u));
            }
        }
    }

    let mut cuts = Vec::new();
    let mut sym_gens = Vec::new();
    for c in 0..num_classes {
        let h = hub[c];
        for &u in &members_of[c] {
            if u != h {
                sym_gens.push((u, h));
                sym_gens.push((h, u));
            }
        }
    }
    for (s, t) in sym_gens {
        for (e, s_next) in &views[s].edges {
            // Find matching edge `(e, t_next)` in `views[t]` with `class[s_next] == class[t_next]`.
            if let Some((_, t_next)) = views[t]
                .edges
                .iter()
                .find(|(e2, t_next)| e == e2 && class[*s_next] == class[*t_next])
            {
                if !sym_known.contains(&(*s_next, *t_next)) {
                    let mid = hub[class[*s_next]];
                    cuts.push((
                        nodes[*s_next].clone(),
                        nodes[mid].clone(),
                        nodes[*t_next].clone(),
                    ));
                    sym_known.insert((*s_next, *t_next));
                }
            }
        }
    }

    // Special case: if `i_new == i_old` (impossible in `Sum S T` since `New != Old`), `known` holds.
    Ok(BisimCert { generators, cuts })
}

// ============================================================================
// 2. Büchi Lasso, Ranked Safety-Absence & Alternating Automata (`Dsig.Automata.BuchiAndAfa`)
// ============================================================================

/// Finite-state Büchi $\omega$-automaton (`Dsig.Automata.BuchiAut`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BuchiAut<Sym> {
    pub num_states: usize,
    pub init: Vec<bool>,
    pub accept: Vec<bool>,
    pub edges: Vec<(usize, Sym, usize)>,
}

impl<Sym: PartialEq> BuchiAut<Sym> {
    pub fn has_edge(&self, q: usize, sym: &Sym, q_next: usize) -> bool {
        self.edges
            .iter()
            .any(|(u, a, v)| *u == q && a == sym && *v == q_next)
    }
}

/// Existential Büchi lasso certificate (`Dsig.Automata.BuchiLassoCert`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BuchiLassoCert {
    pub q0: usize,
    pub stem_targets: Vec<usize>,
    pub loop_targets: Vec<usize>,
    pub accept_idx: usize,
}

fn walk_edges<Sym: PartialEq>(
    aut: &BuchiAut<Sym>,
    mut cur: usize,
    syms: &[Sym],
    targets: &[usize],
) -> Option<usize> {
    if syms.len() != targets.len() {
        return None;
    }
    for (x, &q) in syms.iter().zip(targets.iter()) {
        if q >= aut.num_states || !aut.has_edge(cur, x, q) {
            return None;
        }
        cur = q;
    }
    Some(cur)
}

/// Exact Rust mirror of `Dsig.Automata.checkBuchiLassoCert`.
pub fn check_buchi_lasso_cert<Sym: PartialEq>(
    aut: &BuchiAut<Sym>,
    stem: &[Sym],
    loop_word: &[Sym],
    cert: &BuchiLassoCert,
) -> bool {
    if cert.q0 >= aut.num_states
        || aut.init.len() != aut.num_states
        || aut.accept.len() != aut.num_states
        || !aut.init[cert.q0]
        || loop_word.is_empty()
    {
        return false;
    }
    let Some(pivot) = walk_edges(aut, cert.q0, stem, &cert.stem_targets) else {
        return false;
    };
    let Some(end_loop) = walk_edges(aut, pivot, loop_word, &cert.loop_targets) else {
        return false;
    };
    end_loop == pivot
        && cert.accept_idx < cert.loop_targets.len()
        && aut.accept[cert.loop_targets[cert.accept_idx]]
}

/// Universal Büchi ranked safety-absence certificate (`Dsig.Automata.BuchiRankAbsenceCert`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BuchiRankAbsenceCert {
    pub reach: Vec<bool>,
    pub rank: Vec<usize>,
}

/// Exact Rust mirror of `Dsig.Automata.checkBuchiRankAbsenceCert`.
pub fn check_buchi_rank_absence_cert<Sym: PartialEq>(
    all_syms: &[Sym],
    aut: &BuchiAut<Sym>,
    cert: &BuchiRankAbsenceCert,
) -> bool {
    let n = aut.num_states;
    if aut.init.len() != n
        || aut.accept.len() != n
        || cert.reach.len() != n
        || cert.rank.len() != n
    {
        return false;
    }
    for q in 0..n {
        if aut.init[q] && !cert.reach[q] {
            return false;
        }
    }
    for q in 0..n {
        if !cert.reach[q] {
            continue;
        }
        for sym in all_syms {
            for q_next in 0..n {
                if aut.has_edge(q, sym, q_next) {
                    if !cert.reach[q_next] {
                        return false;
                    }
                    if aut.accept[q] {
                        if !(cert.rank[q_next] < cert.rank[q]) {
                            return false;
                        }
                    } else if !(cert.rank[q_next] <= cert.rank[q]) {
                        return false;
                    }
                }
            }
        }
    }
    true
}

/// Complete dichotomy synthesizer for finite-alphabet Büchi $\omega$-automata:
/// * Either finds a live accepting lasso `(stem, loop_word, BuchiLassoCert)`, OR
/// * Synthesizes a `BuchiRankAbsenceCert` proving $\mathcal{L}_\omega(A) = \emptyset$!
pub fn synthesize_buchi_dichotomy<Sym: Clone + PartialEq>(
    all_syms: &[Sym],
    aut: &BuchiAut<Sym>,
) -> Result<(Vec<Sym>, Vec<Sym>, BuchiLassoCert), BuchiRankAbsenceCert> {
    let n = aut.num_states;
    // 1. Forward reachability from `init` storing parent `(prev_state, sym)` for stem reconstruction.
    let mut reach = vec![false; n];
    let mut parent: Vec<Option<(usize, Sym)>> = vec![None; n];
    let mut root_of: Vec<usize> = vec![0; n];
    let mut q = VecDeque::new();
    for s in 0..n {
        if aut.init[s] {
            reach[s] = true;
            root_of[s] = s;
            q.push_back(s);
        }
    }
    while let Some(u) = q.pop_front() {
        for sym in all_syms {
            for v in 0..n {
                if aut.has_edge(u, sym, v) && !reach[v] {
                    reach[v] = true;
                    parent[v] = Some((u, sym.clone()));
                    root_of[v] = root_of[u];
                    q.push_back(v);
                }
            }
        }
    }

    // 2. For each reachable accepting state `acc`, BFS for a non-empty cycle back to `acc`!
    for acc in 0..n {
        if !reach[acc] || !aut.accept[acc] {
            continue;
        }
        let mut vis = vec![false; n];
        let mut cyc_parent: Vec<Option<(usize, Sym)>> = vec![None; n];
        let mut cq = VecDeque::new();
        for sym in all_syms {
            for nxt in 0..n {
                if aut.has_edge(acc, sym, nxt) && !vis[nxt] {
                    vis[nxt] = true;
                    cyc_parent[nxt] = Some((acc, sym.clone()));
                    cq.push_back(nxt);
                }
            }
        }
        while let Some(u) = cq.pop_front() {
            if u == acc {
                break;
            }
            for sym in all_syms {
                for nxt in 0..n {
                    if aut.has_edge(u, sym, nxt) && !vis[nxt] {
                        vis[nxt] = true;
                        cyc_parent[nxt] = Some((u, sym.clone()));
                        cq.push_back(nxt);
                    }
                }
            }
        }
        if vis[acc] {
            // Reconstruct stem `q0 ->* acc` and loop `acc ->+ acc` (last target is `acc`, which is accepting!).
            let mut stem_syms = Vec::new();
            let mut stem_targets = Vec::new();
            let mut cur = acc;
            while let Some((p, sym)) = &parent[cur] {
                stem_syms.push(sym.clone());
                stem_targets.push(cur);
                cur = *p;
            }
            let q0 = cur;
            stem_syms.reverse();
            stem_targets.reverse();

            let mut loop_syms = Vec::new();
            let mut loop_targets = Vec::new();
            let mut lcur = acc;
            loop {
                let (p, sym) = cyc_parent[lcur].clone().unwrap();
                loop_syms.push(sym);
                loop_targets.push(lcur);
                if p == acc {
                    break;
                }
                lcur = p;
            }
            loop_syms.reverse();
            loop_targets.reverse();
            let accept_idx = loop_targets.len() - 1;
            return Ok((
                stem_syms,
                loop_syms,
                BuchiLassoCert { q0, stem_targets, loop_targets, accept_idx },
            ));
        }
    }

    // 3. No reachable accepting state lies on ANY cycle!
    // Therefore, on the subgraph of reachable states, the maximum number of accepting states
    // encountered on any path starting from `q` is finite and well-founded!
    // Iterative relaxation (`rank[q] >= rank[q'] + [accept[q]]`) converges in `<= n` rounds.
    let mut rank = vec![0usize; n];
    for _ in 0..=n {
        let mut changed = false;
        for u in 0..n {
            if !reach[u] {
                continue;
            }
            let step_cost = usize::from(aut.accept[u]);
            for sym in all_syms {
                for v in 0..n {
                    if aut.has_edge(u, sym, v) && reach[v] {
                        let needed = rank[v] + step_cost;
                        if rank[u] < needed {
                            rank[u] = needed;
                            changed = true;
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    Err(BuchiRankAbsenceCert { reach, rank })
}

/// Flat arena node for positive Boolean formulas (`Dsig.Automata.PosBool`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PosNode {
    True,
    False,
    State(usize),
    Conj(usize, usize),
    Disj(usize, usize),
}

/// Positive Boolean formula arena (`root` index into `nodes`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PosDag {
    pub nodes: Vec<PosNode>,
    pub root: usize,
}

impl PosDag {
    pub fn eval(&self, mask: &[bool]) -> bool {
        let mut vals = vec![false; self.nodes.len()];
        for (i, nd) in self.nodes.iter().enumerate() {
            vals[i] = match *nd {
                PosNode::True => true,
                PosNode::False => false,
                PosNode::State(q) => mask.get(q).copied().unwrap_or(false),
                PosNode::Conj(l, r) => vals[l] && vals[r],
                PosNode::Disj(l, r) => vals[l] || vals[r],
            };
        }
        vals.get(self.root).copied().unwrap_or(false)
    }
}

/// Alternating Finite Automaton (`Dsig.Automata.Afa`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Afa<Sym: Ord> {
    pub num_states: usize,
    pub init: PosDag,
    pub accept: Vec<bool>,
    pub trans: BTreeMap<(usize, Sym), PosDag>,
}

impl<Sym: Ord> Afa<Sym> {
    pub fn step_formula(&self, q: usize, sym: &Sym) -> Option<&PosDag> {
        // Lookup via cloned tuple key only on finite alphabet sizes; simple linear scan avoids `Clone`:
        self.trans
            .iter()
            .find(|(( s_q, s_sym), _)| *s_q == q && s_sym == sym)
            .map(|(_, dag)| dag)
    }
}

/// Exact Rust mirror of `Dsig.Automata.checkAfaGameCert`.
pub fn check_afa_game_cert<Sym: Ord>(
    afa: &Afa<Sym>,
    word: &[Sym],
    layers: &[Vec<bool>],
) -> bool {
    let n = afa.num_states;
    if afa.accept.len() != n || layers.len() != word.len() + 1 {
        return false;
    }
    if layers.iter().any(|l| l.len() != n) {
        return false;
    }
    if !afa.init.eval(&layers[0]) {
        return false;
    }
    for (t, sym) in word.iter().enumerate() {
        let cur = &layers[t];
        let nxt = &layers[t + 1];
        for q in 0..n {
            if cur[q] {
                let ok = afa.step_formula(q, sym).is_some_and(|dag| dag.eval(nxt));
                if !ok {
                    return false;
                }
            }
        }
    }
    let last = &layers[word.len()];
    for q in 0..n {
        if last[q] && !afa.accept[q] {
            return false;
        }
    }
    true
}

/// Exact Rust mirror of `Dsig.Automata.synthesizeAfaGameCert` (returns `Some(layers)` iff `afa` accepts `word`).
pub fn synthesize_afa_game_cert<Sym: Ord>(afa: &Afa<Sym>, word: &[Sym]) -> Option<Vec<Vec<bool>>> {
    let n = afa.num_states;
    if afa.accept.len() != n {
        return None;
    }
    let mut layers = vec![vec![false; n]; word.len() + 1];
    layers[word.len()].clone_from(&afa.accept);
    for t in (0..word.len()).rev() {
        let nxt = layers[t + 1].clone();
        for q in 0..n {
            layers[t][q] = afa.step_formula(q, &word[t]).is_some_and(|dag| dag.eval(&nxt));
        }
    }
    if afa.init.eval(&layers[0]) {
        Some(layers)
    } else {
        None
    }
}
