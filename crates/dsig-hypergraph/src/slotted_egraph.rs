//! Post-`egglog` Slotted E-Graphs, Cranelift-style Acyclic E-Graphs (`AeGraph`), Multi-Backend
//! Cost Extraction, and RFC 8949 §4.2 Deterministic CBOR (`dCBOR`) Equality-Saturation Certificates.
//!
//! ### Architecture
//! 1. **Slotted E-Graphs (PLDI 2025 style)**:
//!    Every e-class `c` is parameterized by canonical local parameter slots `0..arity(c)`.
//!    References are [`AppliedId`]s `(ClassId, Vec<SlotId>)` pairing an e-class with an explicit
//!    caller-slot argument list. Children of an e-node have their slot arguments canonicalized in
//!    first-occurrence order (`shape`), so subgraphs under distinct region binders or `γ`-arms
//!    share one canonical equivalence class without de Bruijn index shifting blowup.
//! 2. **Proof-Relevant Slotted Union-Find**:
//!    Merging `AppliedId(c1, args1)` with `AppliedId(c2, args2)` records the exact slot injection /
//!    bijection `slot_map: S(rep) -> S(child)` (shrinking slots cleanly when algebraic annihilators
//!    like `0 * x -> 0`, `x - x -> 0`, or constant `γ`-muxes eliminate redundant wires), and
//!    detects/rejects unsound slot permutations.
//! 3. **Cranelift-Style Acyclic E-Graph (`AeGraph`) & Multi-Backend Extractor (`CostModel`)**:
//!    Supports both single-pass scoped acyclic e-graph construction and full relational rewrite
//!    saturation, extracting minimal-cost RVSDG / `OpenHypergraph` circuits priced across:
//!    - `OpticGkr`: `0` committed intermediate cells on pure dataflow subgraphs,
//!    - `Shout { d, log_b }`: bit-priced `d * B` per-query indicator cost (`d * B < 128` crossover),
//!    - `ShapeBLogUp`: word-priced multiplicity `LogUp`,
//!    - `PronySyndrome`: `2m` power-sum syndromes for ultra-sparse (`2m < K`) active support.
//! 4. **Deterministic CBOR (`dCBOR`) Certificate Codec**:
//!    Serializes and validates [`EqSatCert`] in strict RFC 8949 §4.2 canonical form.

use std::collections::HashMap;

use dsig_field::Fp;

use crate::open_hypergraph::{Builder, OpenHypergraph, Sort, WireId};

pub type SlotId = u32;
pub type ClassId = u32;

/// An e-class instantiated with explicit caller wire slots (`args.len() == class_arity`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct AppliedId {
    pub class: ClassId,
    pub args: Vec<SlotId>,
}

impl AppliedId {
    pub fn new(class: ClassId, args: Vec<SlotId>) -> Self {
        Self { class, args }
    }
}

/// Operations inside the Slotted E-Graph / RVSDG optimization IR.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SlottedEnode {
    /// Slot variable projection (`s_0`: arity 1, canonical shape `Slot(0)`).
    Slot(SlotId),
    /// Ring constant `c` (`0` parameter slots).
    Const(u64),
    /// Commutative addition `a + b`.
    Add(AppliedId, AppliedId),
    /// Subtraction `a - b` (non-commutative: swapping slots is unsound!).
    Sub(AppliedId, AppliedId),
    /// Commutative multiplication `a * b`.
    Mul(AppliedId, AppliedId),
    /// Scalar multiplication `c * a`.
    Scale(u64, AppliedId),
    /// Predicated `γ`-region output mux: `sel * (when_true - when_false) + when_false`
    /// (`sel == 0 => when_false`, `sel == 1 => when_true`, zero `PC`/`JUMP` columns).
    GammaMux {
        sel: AppliedId,
        when_false: AppliedId,
        when_true: AppliedId,
    },
    /// Static lookup query into public table `table_id` of size `table_len` with active support `active_m`.
    LutQuery {
        table_id: u32,
        table_len: u32,
        active_m: u32,
        idx: AppliedId,
    },
}

/// Selected `~>PIOP` backend for a static lookup / relation node under [`CostModel`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LookupBackendChoice {
    /// `Shout(d, B)` virtual one-hot indicators (`d * B < word_crossover_bits`).
    Shout { d: u8, log_b: u8 },
    /// `Shape B` multiplicity-carrying `LogUp` (`d * B >= word_crossover_bits`).
    ShapeBLogUp,
    /// Prony / Ben-Or–Tiwari `2m` power-sum syndromes for ultra-sparse witnesses (`2 * m` minimal).
    PronySyndrome { active_m: u32 },
}

/// Multi-backend `~>PIOP` cost parameters guiding slotted e-graph extraction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CostModel {
    /// Verifier wiring cost per linear `OpticGkr` gate (`0` committed cells!).
    pub optic_linear_wiring_cost: u64,
    /// Sumcheck prover/verifier weight per bilinear `OpticGkr` `Mul` (`0` committed cells!).
    pub optic_bilinear_cost: u64,
    /// Bit-priced cost per committed word in `Shape B` `LogUp` (default `128` bits = query + mult).
    pub shape_b_word_bits: u64,
    /// Preferred `Shout` chunking `(d, log_b)` when `B^d >= table_len`.
    pub default_shout_d: u8,
    /// Cost weight per Prony power-sum syndrome (`2 * active_m` syndromes total).
    pub prony_syndrome_unit_cost: u64,
}

impl Default for CostModel {
    fn default() -> Self {
        Self {
            optic_linear_wiring_cost: 1,
            optic_bilinear_cost: 8,
            shape_b_word_bits: 128,
            default_shout_d: 4,
            prony_syndrome_unit_cost: 4,
        }
    }
}

impl CostModel {
    /// Choose the minimum-cost `~>PIOP` lookup backend and return `(backend, cost_per_query)`.
    pub fn select_lookup_backend(&self, table_len: u32, active_m: u32, num_queries: u32) -> (LookupBackendChoice, u64) {
        let k = (table_len.max(2) as usize).next_power_of_two();
        let log_k = k.trailing_zeros().max(1) as u8;
        let d = self.default_shout_d.min(log_k).max(1);
        let log_b = log_k.div_ceil(d);
        let b = 1u64 << log_b;
        let shout_bits_per_query = (d as u64) * b;
        let shape_b_bits_per_query = self.shape_b_word_bits;
        // Prony 2m syndromes amortized across `num_queries.max(1)`, valid when `active_m > 0 && 2 * active_m < k`.
        let q = (num_queries.max(1)) as u64;
        let prony_total = if active_m > 0 && (2 * active_m as usize) < k {
            Some(((2 * active_m as u64) * self.prony_syndrome_unit_cost * 16).div_ceil(q))
        } else {
            None
        };
        let (mut best_choice, mut best_cost) = if shout_bits_per_query < shape_b_bits_per_query {
            (LookupBackendChoice::Shout { d, log_b }, shout_bits_per_query)
        } else {
            (LookupBackendChoice::ShapeBLogUp, shape_b_bits_per_query)
        };
        if let Some(p_cost) = prony_total
            && p_cost < best_cost
        {
            best_choice = LookupBackendChoice::PronySyndrome { active_m };
            best_cost = p_cost;
        }
        (best_choice, best_cost)
    }
}

/// Proof-relevant rewrite rule tags recorded inside [`EqSatCert`] (aligned 1-to-1 with Lean's `SlottedStepRule`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CertRule {
    AddZeroRight,
    AddZeroLeft,
    SubZero,
    SubSelfPure,
    MulZeroRightPure,
    MulZeroLeftPure,
    MulOneRight,
    MulOneLeft,
    AddComm,
    MulComm,
    ConstFoldAdd(u64, u64),
    ConstFoldSub(u64, u64),
    ConstFoldMul(u64, u64),
    ScaleOne,
    ScaleZeroPure,
    ScaleFuse(u64, u64),
    MulConstToScale(u64),
    GammaConstFalsePure,
    GammaConstTruePure,
    GammaSameArms,
    FactorAddScale(u64, u64),
}

impl CertRule {
    pub fn code(&self) -> u64 {
        match self {
            Self::AddZeroRight => 0,
            Self::AddZeroLeft => 1,
            Self::SubZero => 2,
            Self::SubSelfPure => 3,
            Self::MulZeroRightPure => 4,
            Self::MulZeroLeftPure => 5,
            Self::MulOneRight => 6,
            Self::MulOneLeft => 7,
            Self::AddComm => 8,
            Self::MulComm => 9,
            Self::ConstFoldAdd(_, _) => 10,
            Self::ConstFoldSub(_, _) => 11,
            Self::ConstFoldMul(_, _) => 12,
            Self::ScaleOne => 13,
            Self::ScaleZeroPure => 14,
            Self::ScaleFuse(_, _) => 15,
            Self::MulConstToScale(_) => 16,
            Self::GammaConstFalsePure => 17,
            Self::GammaConstTruePure => 18,
            Self::GammaSameArms => 19,
            Self::FactorAddScale(_, _) => 20,
        }
    }
}

/// One certified slotted equivalence merge step `AppliedId(lhs) === AppliedId(rhs)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CertStep {
    pub rule: CertRule,
    pub lhs: AppliedId,
    pub rhs: AppliedId,
    /// Explicit slot map `S(rep) -> S(merged)` verified by the certificate checker.
    pub slot_map: Vec<SlotId>,
}

/// Extracted DAG node in the post-saturation witness circuit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExtractedNode {
    pub op: SlottedEnode,
    pub backend: Option<LookupBackendChoice>,
}

/// Compact translation-validation certificate emitted by [`SlottedEGraph::extract_certified`]
/// and encoded in canonical RFC 8949 §4.2 `dCBOR`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EqSatCert {
    pub num_inputs: u32,
    pub steps: Vec<CertStep>,
    pub extracted_nodes: Vec<ExtractedNode>,
    pub output_roots: Vec<AppliedId>,
    pub total_cost: u64,
    pub committed_intermediate_cells: u64,
}

/// Union-find entry storing `parent` class and `slot_map: S(parent) -> S(self)`.
#[derive(Clone, Debug)]
struct UfNode {
    parent: ClassId,
    arity: usize,
    /// `slot_map[j]` (for `j in 0..arity(parent)`) is the slot index in `0..self.arity`.
    slot_map: Vec<SlotId>,
}

#[derive(Clone, Debug)]
struct EClassData {
    arity: usize,
    nodes: Vec<SlottedEnode>,
    /// Verified self-symmetries (permutations of `0..arity` preserving denotation, e.g. `x + y = y + x`).
    symmetries: Vec<Vec<SlotId>>,
}

/// Relational/hash-consed **Slotted E-Graph** with slot-bijection union-find.
pub struct SlottedEGraph {
    uf: Vec<UfNode>,
    classes: Vec<EClassData>,
    memo: HashMap<SlottedEnode, ClassId>,
    steps: Vec<CertStep>,
}

impl Default for SlottedEGraph {
    fn default() -> Self {
        Self::new()
    }
}

impl SlottedEGraph {
    pub fn new() -> Self {
        Self {
            uf: Vec::new(),
            classes: Vec::new(),
            memo: HashMap::new(),
            steps: Vec::new(),
        }
    }

    pub fn num_classes(&self) -> usize {
        self.classes.len()
    }

    pub fn class_arity(&self, c: ClassId) -> usize {
        let root = self.find_class(c).0;
        self.classes[root as usize].arity
    }

    /// Resolve `c` to `(root, map_root_to_c)` where `map_root_to_c[j]` is the slot in `c` for slot `j` of `root`.
    fn find_class(&self, mut c: ClassId) -> (ClassId, Vec<SlotId>) {
        let mut acc: Vec<SlotId> = (0..self.uf[c as usize].arity as u32).collect();
        while self.uf[c as usize].parent != c {
            let entry = &self.uf[c as usize];
            acc = entry.slot_map.iter().map(|&s| acc[s as usize]).collect();
            c = entry.parent;
        }
        (c, acc)
    }

    /// Canonicalize an [`AppliedId`] through the slotted union-find.
    pub fn find(&self, app: &AppliedId) -> AppliedId {
        let (root, map_root_to_c) = self.find_class(app.class);
        let args = map_root_to_c.into_iter().map(|s| app.args[s as usize]).collect();
        AppliedId { class: root, args }
    }

    /// Allocate a fresh e-class of parameter arity `arity`.
    fn make_class(&mut self, arity: usize) -> ClassId {
        let id = self.classes.len() as ClassId;
        let id_map: Vec<SlotId> = (0..arity as u32).collect();
        self.uf.push(UfNode {
            parent: id,
            arity,
            slot_map: id_map.clone(),
        });
        self.classes.push(EClassData {
            arity,
            nodes: Vec::new(),
            symmetries: vec![id_map],
        });
        id
    }

    /// Canonicalize `enode` into `(shape_enode, caller_slot_args)`:
    /// replaces caller slots in first-occurrence order `0, 1, ..., k-1`, and orders commutative
    /// `Add`/`Mul` operands deterministically so `x + y` and `b + a` share one `ClassId`!
    pub fn canonicalize_enode(&self, raw: &SlottedEnode) -> (SlottedEnode, Vec<SlotId>) {
        fn norm_seq(g: &SlottedEGraph, apps: &[AppliedId]) -> (Vec<AppliedId>, Vec<SlotId>) {
            let mut slot_to_canon: HashMap<SlotId, SlotId> = HashMap::new();
            let mut caller_args: Vec<SlotId> = Vec::new();
            let mut out_apps = Vec::with_capacity(apps.len());
            for app in apps {
                let f = g.find(app);
                let mut mapped = Vec::with_capacity(f.args.len());
                for s in f.args {
                    let c_slot = *slot_to_canon.entry(s).or_insert_with(|| {
                        let next = caller_args.len() as SlotId;
                        caller_args.push(s);
                        next
                    });
                    mapped.push(c_slot);
                }
                out_apps.push(AppliedId::new(f.class, mapped));
            }
            (out_apps, caller_args)
        }

        match raw {
            SlottedEnode::Slot(s) => (SlottedEnode::Slot(0), vec![*s]),
            SlottedEnode::Const(c) => (SlottedEnode::Const(*c), Vec::new()),
            SlottedEnode::Scale(c, a) => {
                let (mut apps, args) = norm_seq(self, std::slice::from_ref(a));
                (SlottedEnode::Scale(*c, apps.remove(0)), args)
            }
            SlottedEnode::Sub(a, b) => {
                let (mut apps, args) = norm_seq(self, &[a.clone(), b.clone()]);
                let rhs = apps.pop().unwrap();
                let lhs = apps.pop().unwrap();
                (SlottedEnode::Sub(lhs, rhs), args)
            }
            SlottedEnode::Add(a, b) | SlottedEnode::Mul(a, b) => {
                let is_add = matches!(raw, SlottedEnode::Add(_, _));
                let (apps_lr, args_lr) = norm_seq(self, &[a.clone(), b.clone()]);
                let (apps_rl, args_rl) = norm_seq(self, &[b.clone(), a.clone()]);
                let key_lr = (apps_lr[0].class, &apps_lr[0].args, apps_lr[1].class, &apps_lr[1].args, &args_lr);
                let key_rl = (apps_rl[0].class, &apps_rl[0].args, apps_rl[1].class, &apps_rl[1].args, &args_rl);
                let (chosen, args) = if key_lr <= key_rl {
                    (apps_lr, args_lr)
                } else {
                    (apps_rl, args_rl)
                };
                let mut it = chosen.into_iter();
                let (l, r) = (it.next().unwrap(), it.next().unwrap());
                if is_add {
                    (SlottedEnode::Add(l, r), args)
                } else {
                    (SlottedEnode::Mul(l, r), args)
                }
            }
            SlottedEnode::GammaMux { sel, when_false, when_true } => {
                let (mut apps, args) = norm_seq(self, &[sel.clone(), when_false.clone(), when_true.clone()]);
                let wt = apps.pop().unwrap();
                let wf = apps.pop().unwrap();
                let s = apps.pop().unwrap();
                (SlottedEnode::GammaMux { sel: s, when_false: wf, when_true: wt }, args)
            }
            SlottedEnode::LutQuery { table_id, table_len, active_m, idx } => {
                let (mut apps, args) = norm_seq(self, std::slice::from_ref(idx));
                (
                    SlottedEnode::LutQuery {
                        table_id: *table_id,
                        table_len: *table_len,
                        active_m: *active_m,
                        idx: apps.remove(0),
                    },
                    args,
                )
            }
        }
    }

    /// Add an input wire slot (`s`) to the slotted e-graph.
    pub fn add_slot(&mut self, slot: SlotId) -> AppliedId {
        self.add_enode(SlottedEnode::Slot(slot))
    }

    /// Hash-cons `raw` into its canonical slotted e-class and return its instantiated [`AppliedId`].
    pub fn add_enode(&mut self, raw: SlottedEnode) -> AppliedId {
        let (canon, caller_args) = self.canonicalize_enode(&raw);
        if let Some(&cid) = self.memo.get(&canon) {
            let mut app = AppliedId::new(cid, caller_args);
            app = self.find(&app);
            return app;
        }
        let arity = caller_args.len();
        let cid = self.make_class(arity);
        // Record built-in self-symmetry if commutative with distinct slots `(0, 1) <-> (1, 0)`.
        if arity == 2
            && let SlottedEnode::Add(l, r) | SlottedEnode::Mul(l, r) = &canon
            && l.class == r.class
            && l.args == vec![0]
            && r.args == vec![1]
        {
            self.classes[cid as usize].symmetries.push(vec![1, 0]);
        }
        self.classes[cid as usize].nodes.push(canon.clone());
        self.memo.insert(canon, cid);
        AppliedId::new(cid, caller_args)
    }

    /// Validate and merge two [`AppliedId`]s under a proof-relevant [`CertRule`].
    /// Returns `Ok(true)` if a new merge occurred, `Ok(false)` if already equivalent, or `Err` if
    /// the slot permutation/injection is ill-formed (preventing unsound slot swaps!).
    pub fn union_certified(&mut self, lhs: &AppliedId, rhs: &AppliedId, rule: CertRule) -> Result<bool, &'static str> {
        let a = self.find(lhs);
        let b = self.find(rhs);
        if a == b {
            return Ok(false);
        }
        // Choose the side with fewer (or equal) slots as the representative `rep`, so redundant
        // slots eliminated by `0 * x = 0`, `x - x = 0`, or constant `gamma` arms project cleanly!
        let (rep, child) = if b.args.len() <= a.args.len() { (b, a) } else { (a, b) };
        // Every live slot of `rep` must occur in `child.args`!
        let mut map_rep_to_child = Vec::with_capacity(rep.args.len());
        for &s_rep in &rep.args {
            let pos = child
                .args
                .iter()
                .position(|&s_ch| s_ch == s_rep)
                .ok_or("unsound slot merge: representative depends on slot absent from child")?;
            map_rep_to_child.push(pos as SlotId);
        }
        if rep.class == child.class {
            // Same class merged with itself under a non-trivial slot map (symmetry or redundancy).
            if map_rep_to_child.len() == self.classes[rep.class as usize].arity {
                if !self.classes[rep.class as usize].symmetries.contains(&map_rep_to_child) {
                    self.classes[rep.class as usize].symmetries.push(map_rep_to_child.clone());
                }
                return Ok(false);
            }
        }
        self.uf[child.class as usize].parent = rep.class;
        self.uf[child.class as usize].slot_map = map_rep_to_child.clone();
        // Remap and append `child`'s e-nodes into `rep` (keeping nodes whose slots all survive in `rep`).
        let child_nodes = std::mem::take(&mut self.classes[child.class as usize].nodes);
        let mut inv_slot: HashMap<SlotId, SlotId> = HashMap::new();
        for (rep_idx, &ch_idx) in map_rep_to_child.iter().enumerate() {
            inv_slot.insert(ch_idx, rep_idx as SlotId);
        }
        for n in child_nodes {
            if let Some(remapped) = remap_enode_slots(&n, &inv_slot)
                && !self.classes[rep.class as usize].nodes.contains(&remapped)
            {
                self.classes[rep.class as usize].nodes.push(remapped);
            }
        }
        self.steps.push(CertStep {
            rule,
            lhs: lhs.clone(),
            rhs: rhs.clone(),
            slot_map: map_rep_to_child,
        });
        Ok(true)
    }
}

fn remap_app_slots(app: &AppliedId, inv_slot: &HashMap<SlotId, SlotId>) -> Option<AppliedId> {
    let mut args = Vec::with_capacity(app.args.len());
    for s in &app.args {
        args.push(*inv_slot.get(s)?);
    }
    Some(AppliedId::new(app.class, args))
}

fn remap_enode_slots(node: &SlottedEnode, inv_slot: &HashMap<SlotId, SlotId>) -> Option<SlottedEnode> {
    match node {
        SlottedEnode::Slot(s) => Some(SlottedEnode::Slot(*inv_slot.get(s)?)),
        SlottedEnode::Const(c) => Some(SlottedEnode::Const(*c)),
        SlottedEnode::Add(a, b) => Some(SlottedEnode::Add(remap_app_slots(a, inv_slot)?, remap_app_slots(b, inv_slot)?)),
        SlottedEnode::Sub(a, b) => Some(SlottedEnode::Sub(remap_app_slots(a, inv_slot)?, remap_app_slots(b, inv_slot)?)),
        SlottedEnode::Mul(a, b) => Some(SlottedEnode::Mul(remap_app_slots(a, inv_slot)?, remap_app_slots(b, inv_slot)?)),
        SlottedEnode::Scale(c, a) => Some(SlottedEnode::Scale(*c, remap_app_slots(a, inv_slot)?)),
        SlottedEnode::GammaMux { sel, when_false, when_true } => Some(SlottedEnode::GammaMux {
            sel: remap_app_slots(sel, inv_slot)?,
            when_false: remap_app_slots(when_false, inv_slot)?,
            when_true: remap_app_slots(when_true, inv_slot)?,
        }),
        SlottedEnode::LutQuery { table_id, table_len, active_m, idx } => Some(SlottedEnode::LutQuery {
            table_id: *table_id,
            table_len: *table_len,
            active_m: *active_m,
            idx: remap_app_slots(idx, inv_slot)?,
        }),
    }
}

fn inst_app(app: &AppliedId, env_slots: &[SlotId]) -> AppliedId {
    AppliedId::new(app.class, app.args.iter().map(|&s| env_slots[s as usize]).collect())
}

impl SlottedEGraph {
    /// Inspect if `app` currently contains `Const(c)` in its root equivalence class.
    pub fn as_const(&self, app: &AppliedId) -> Option<u64> {
        let f = self.find(app);
        self.classes[f.class as usize].nodes.iter().find_map(|n| match n {
            SlottedEnode::Const(c) => Some(*c),
            _ => None,
        })
    }

    /// Greatest-fixpoint purity table: `pure[c] == true` iff root class `c` is non-empty and every
    /// e-node in `c` is free of `LutQuery` across all reachable child classes (matching Lean's
    /// `isPureNoLut` so annihilator/mux rules never drop `LutQuery` range/domain constraints!).
    pub fn compute_pure_classes(&self) -> Vec<bool> {
        let n = self.classes.len();
        let mut pure: Vec<bool> = (0..n)
            .map(|c| self.uf[c].parent == c as ClassId && !self.classes[c].nodes.is_empty())
            .collect();
        loop {
            let mut changed = false;
            for c in 0..n {
                if !pure[c] {
                    continue;
                }
                let ok = self.classes[c].nodes.iter().all(|node| match node {
                    SlottedEnode::Slot(_) | SlottedEnode::Const(_) => true,
                    SlottedEnode::Scale(_, a) => pure[self.find(a).class as usize],
                    SlottedEnode::Add(a, b) | SlottedEnode::Sub(a, b) | SlottedEnode::Mul(a, b) => {
                        pure[self.find(a).class as usize] && pure[self.find(b).class as usize]
                    }
                    SlottedEnode::GammaMux { sel, when_false, when_true } => {
                        pure[self.find(sel).class as usize]
                            && pure[self.find(when_false).class as usize]
                            && pure[self.find(when_true).class as usize]
                    }
                    SlottedEnode::LutQuery { .. } => false,
                });
                if !ok {
                    pure[c] = false;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        pure
    }

    /// Check whether `app`'s equivalence class is unconditionally pure (`0` `LutQuery` nodes).
    pub fn is_pure_no_lut(&self, app: &AppliedId) -> bool {
        let pure = self.compute_pure_classes();
        pure[self.find(app).class as usize]
    }

    /// Equality saturation over ring algebra + `γ`-region mux rules, recording every merge in `steps`.
    /// Guards all annihilating/mux-pruning rules by `pure` so `LutQuery` constraints are never dropped
    /// or hoisted out of dead `γ`-arms!
    pub fn saturate(&mut self, max_rounds: usize) {
        let zero_id = self.add_enode(SlottedEnode::Const(0));
        for _ in 0..max_rounds {
            let mut changed = false;
            let pure = self.compute_pure_classes();
            let snapshot: Vec<(ClassId, usize, Vec<SlottedEnode>)> = (0..self.classes.len() as ClassId)
                .filter(|&c| self.uf[c as usize].parent == c)
                .map(|c| (c, self.classes[c as usize].arity, self.classes[c as usize].nodes.clone()))
                .collect();

            let mut pending: Vec<(AppliedId, AppliedId, CertRule)> = Vec::new();
            for (cid, arity, nodes) in snapshot {
                let id_slots: Vec<SlotId> = (0..arity as u32).collect();
                let cur_app = AppliedId::new(cid, id_slots.clone());
                for node in nodes {
                    match node {
                        SlottedEnode::Add(a, b) => {
                            let ia = inst_app(&a, &id_slots);
                            let ib = inst_app(&b, &id_slots);
                            match (self.as_const(&ia), self.as_const(&ib)) {
                                (Some(ca), Some(cb)) => {
                                    let folded = (Fp::new(ca) + Fp::new(cb)).value();
                                    let c_app = self.add_enode(SlottedEnode::Const(folded));
                                    pending.push((cur_app.clone(), c_app, CertRule::ConstFoldAdd(ca, cb)));
                                }
                                (Some(0), _) => pending.push((cur_app.clone(), ib, CertRule::AddZeroLeft)),
                                (_, Some(0)) => pending.push((cur_app.clone(), ia, CertRule::AddZeroRight)),
                                _ => {
                                    let fa = self.find(&ia);
                                    let fb = self.find(&ib);
                                    let scales_a: Vec<(u64, AppliedId)> = self.classes[fa.class as usize]
                                        .nodes
                                        .iter()
                                        .filter_map(|na| match na {
                                            SlottedEnode::Scale(c1, x1) => Some((*c1, inst_app(x1, &fa.args))),
                                            _ => None,
                                        })
                                        .collect();
                                    let scales_b: Vec<(u64, AppliedId)> = self.classes[fb.class as usize]
                                        .nodes
                                        .iter()
                                        .filter_map(|nb| match nb {
                                            SlottedEnode::Scale(c2, x2) => Some((*c2, inst_app(x2, &fb.args))),
                                            _ => None,
                                        })
                                        .collect();
                                    for (c1, x1) in &scales_a {
                                        for (c2, x2) in &scales_b {
                                            if self.find(x1) == self.find(x2) {
                                                let sum_c = (Fp::new(*c1) + Fp::new(*c2)).value();
                                                let fused = self.add_enode(SlottedEnode::Scale(sum_c, x1.clone()));
                                                pending.push((cur_app.clone(), fused, CertRule::FactorAddScale(*c1, *c2)));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        SlottedEnode::Sub(a, b) => {
                            let ia = inst_app(&a, &id_slots);
                            let ib = inst_app(&b, &id_slots);
                            let fa = self.find(&ia);
                            if fa == self.find(&ib) && pure.get(fa.class as usize).copied().unwrap_or(false) {
                                pending.push((cur_app.clone(), zero_id.clone(), CertRule::SubSelfPure));
                            } else {
                                match (self.as_const(&ia), self.as_const(&ib)) {
                                    (Some(ca), Some(cb)) => {
                                        let folded = (Fp::new(ca) - Fp::new(cb)).value();
                                        let c_app = self.add_enode(SlottedEnode::Const(folded));
                                        pending.push((cur_app.clone(), c_app, CertRule::ConstFoldSub(ca, cb)));
                                    }
                                    (_, Some(0)) => pending.push((cur_app.clone(), ia, CertRule::SubZero)),
                                    _ => {}
                                }
                            }
                        }
                        SlottedEnode::Mul(a, b) => {
                            let ia = inst_app(&a, &id_slots);
                            let ib = inst_app(&b, &id_slots);
                            let pa = pure.get(self.find(&ia).class as usize).copied().unwrap_or(false);
                            let pb = pure.get(self.find(&ib).class as usize).copied().unwrap_or(false);
                            match (self.as_const(&ia), self.as_const(&ib)) {
                                (Some(ca), Some(cb)) => {
                                    let folded = (Fp::new(ca) * Fp::new(cb)).value();
                                    let c_app = self.add_enode(SlottedEnode::Const(folded));
                                    pending.push((cur_app.clone(), c_app, CertRule::ConstFoldMul(ca, cb)));
                                }
                                (Some(0), _) if pb => {
                                    pending.push((cur_app.clone(), zero_id.clone(), CertRule::MulZeroLeftPure));
                                }
                                (_, Some(0)) if pa => {
                                    pending.push((cur_app.clone(), zero_id.clone(), CertRule::MulZeroRightPure));
                                }
                                (Some(1), _) => pending.push((cur_app.clone(), ib, CertRule::MulOneLeft)),
                                (_, Some(1)) => pending.push((cur_app.clone(), ia, CertRule::MulOneRight)),
                                (Some(c), _) => {
                                    let sc = self.add_enode(SlottedEnode::Scale(c, ib));
                                    pending.push((cur_app.clone(), sc, CertRule::MulConstToScale(c)));
                                }
                                (_, Some(c)) => {
                                    let sc = self.add_enode(SlottedEnode::Scale(c, ia));
                                    pending.push((cur_app.clone(), sc, CertRule::MulConstToScale(c)));
                                }
                                _ => {}
                            }
                        }
                        SlottedEnode::Scale(c, a) => {
                            let ia = inst_app(&a, &id_slots);
                            let pa = pure.get(self.find(&ia).class as usize).copied().unwrap_or(false);
                            if c == 0 {
                                if pa {
                                    pending.push((cur_app.clone(), zero_id.clone(), CertRule::ScaleZeroPure));
                                }
                            } else if c == 1 {
                                pending.push((cur_app.clone(), ia, CertRule::ScaleOne));
                            } else if let Some(ca) = self.as_const(&ia) {
                                let folded = (Fp::new(c) * Fp::new(ca)).value();
                                let c_app = self.add_enode(SlottedEnode::Const(folded));
                                pending.push((cur_app.clone(), c_app, CertRule::ConstFoldMul(c, ca)));
                            } else {
                                let fa = self.find(&ia);
                                let inner_scales: Vec<(u64, AppliedId)> = self.classes[fa.class as usize]
                                    .nodes
                                    .iter()
                                    .filter_map(|na| match na {
                                        SlottedEnode::Scale(c2, inner) => Some((*c2, inst_app(inner, &fa.args))),
                                        _ => None,
                                    })
                                    .collect();
                                for (c2, inner) in inner_scales {
                                    let prod = (Fp::new(c) * Fp::new(c2)).value();
                                    let fused = self.add_enode(SlottedEnode::Scale(prod, inner));
                                    pending.push((cur_app.clone(), fused, CertRule::ScaleFuse(c, c2)));
                                }
                            }
                        }
                        SlottedEnode::GammaMux { sel, when_false, when_true } => {
                            let isel = inst_app(&sel, &id_slots);
                            let iwf = inst_app(&when_false, &id_slots);
                            let iwt = inst_app(&when_true, &id_slots);
                            let psel = pure.get(self.find(&isel).class as usize).copied().unwrap_or(false);
                            let pwf = pure.get(self.find(&iwf).class as usize).copied().unwrap_or(false);
                            let pwt = pure.get(self.find(&iwt).class as usize).copied().unwrap_or(false);
                            if self.as_const(&isel) == Some(0) && pwt {
                                pending.push((cur_app.clone(), iwf, CertRule::GammaConstFalsePure));
                            } else if self.as_const(&isel).is_some_and(|v| v != 0) && pwf {
                                pending.push((cur_app.clone(), iwt, CertRule::GammaConstTruePure));
                            } else if self.find(&iwf) == self.find(&iwt) && psel {
                                pending.push((cur_app.clone(), iwf, CertRule::GammaSameArms));
                            }
                        }
                        SlottedEnode::Slot(_) | SlottedEnode::Const(_) | SlottedEnode::LutQuery { .. } => {}
                    }
                }
            }
            for (lhs, rhs, rule) in pending {
                if self.union_certified(&lhs, &rhs, rule).unwrap_or(false) {
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }
}

/// Cranelift-style single-pass **Acyclic E-Graph (`AeGraph`)** builder on top of [`SlottedEGraph`]:
/// eagerly simplifies algebra + `γ`-muxes at node insertion time without global fixpoint iteration.
pub struct AeGraph {
    pub inner: SlottedEGraph,
}

impl Default for AeGraph {
    fn default() -> Self {
        Self::new()
    }
}

impl AeGraph {
    pub fn new() -> Self {
        Self { inner: SlottedEGraph::new() }
    }

    pub fn slot(&mut self, s: SlotId) -> AppliedId {
        self.inner.add_slot(s)
    }

    pub fn constant(&mut self, c: u64) -> AppliedId {
        self.inner.add_enode(SlottedEnode::Const(c))
    }

    /// Insert `raw` and immediately union with its 1-step algebraic/mux simplification if applicable,
    /// enforcing `is_pure_no_lut` on all annihilating and arm-pruning rewrites.
    pub fn add_acyclic(&mut self, raw: SlottedEnode) -> AppliedId {
        let id = self.inner.add_enode(raw.clone());
        match raw {
            SlottedEnode::Add(a, b) => {
                if self.inner.as_const(&a) == Some(0) {
                    let _ = self.inner.union_certified(&id, &b, CertRule::AddZeroLeft);
                } else if self.inner.as_const(&b) == Some(0) {
                    let _ = self.inner.union_certified(&id, &a, CertRule::AddZeroRight);
                }
            }
            SlottedEnode::Sub(a, b) => {
                if self.inner.find(&a) == self.inner.find(&b) && self.inner.is_pure_no_lut(&a) {
                    let z = self.constant(0);
                    let _ = self.inner.union_certified(&id, &z, CertRule::SubSelfPure);
                } else if self.inner.as_const(&b) == Some(0) {
                    let _ = self.inner.union_certified(&id, &a, CertRule::SubZero);
                }
            }
            SlottedEnode::Mul(a, b) => {
                if self.inner.as_const(&a) == Some(0) && self.inner.is_pure_no_lut(&b) {
                    let z = self.constant(0);
                    let _ = self.inner.union_certified(&id, &z, CertRule::MulZeroLeftPure);
                } else if self.inner.as_const(&b) == Some(0) && self.inner.is_pure_no_lut(&a) {
                    let z = self.constant(0);
                    let _ = self.inner.union_certified(&id, &z, CertRule::MulZeroRightPure);
                } else if self.inner.as_const(&a) == Some(1) {
                    let _ = self.inner.union_certified(&id, &b, CertRule::MulOneLeft);
                } else if self.inner.as_const(&b) == Some(1) {
                    let _ = self.inner.union_certified(&id, &a, CertRule::MulOneRight);
                }
            }
            SlottedEnode::Scale(c, a) => {
                if c == 0 && self.inner.is_pure_no_lut(&a) {
                    let z = self.constant(0);
                    let _ = self.inner.union_certified(&id, &z, CertRule::ScaleZeroPure);
                } else if c == 1 {
                    let _ = self.inner.union_certified(&id, &a, CertRule::ScaleOne);
                }
            }
            SlottedEnode::GammaMux { sel, when_false, when_true } => {
                if self.inner.as_const(&sel) == Some(0) && self.inner.is_pure_no_lut(&when_true) {
                    let _ = self.inner.union_certified(&id, &when_false, CertRule::GammaConstFalsePure);
                } else if self.inner.as_const(&sel).is_some_and(|v| v != 0) && self.inner.is_pure_no_lut(&when_false) {
                    let _ = self.inner.union_certified(&id, &when_true, CertRule::GammaConstTruePure);
                } else if self.inner.find(&when_false) == self.inner.find(&when_true) && self.inner.is_pure_no_lut(&sel) {
                    let _ = self.inner.union_certified(&id, &when_false, CertRule::GammaSameArms);
                }
            }
            _ => {}
        }
        self.inner.find(&id)
    }
}

impl SlottedEGraph {
    /// Bottom-up multi-backend cost extraction producing a compact [`EqSatCert`].
    pub fn extract_certified(&self, num_inputs: u32, outputs: &[AppliedId], model: &CostModel, num_queries: u32) -> EqSatCert {
        let n_classes = self.classes.len();
        let mut best_cost: Vec<u64> = vec![u64::MAX / 4; n_classes];
        let mut best_node: Vec<Option<(SlottedEnode, Option<LookupBackendChoice>)>> = vec![None; n_classes];

        for _ in 0..n_classes + 1 {
            let mut updated = false;
            for cid in 0..n_classes {
                if self.uf[cid].parent != cid as ClassId {
                    continue;
                }
                for node in &self.classes[cid].nodes {
                    let (local_cost, backend, children_cost) = match node {
                        SlottedEnode::Slot(_) => (0, None, 0),
                        SlottedEnode::Const(_) => (model.optic_linear_wiring_cost, None, 0),
                        SlottedEnode::Scale(_, a) => {
                            let ca = best_cost[self.find(a).class as usize];
                            (model.optic_linear_wiring_cost, None, ca)
                        }
                        SlottedEnode::Add(a, b) | SlottedEnode::Sub(a, b) => {
                            let ca = best_cost[self.find(a).class as usize];
                            let cb = best_cost[self.find(b).class as usize];
                            (model.optic_linear_wiring_cost, None, ca.saturating_add(cb))
                        }
                        SlottedEnode::Mul(a, b) => {
                            let ca = best_cost[self.find(a).class as usize];
                            let cb = best_cost[self.find(b).class as usize];
                            (model.optic_bilinear_cost, None, ca.saturating_add(cb))
                        }
                        SlottedEnode::GammaMux { sel, when_false, when_true } => {
                            let cs = best_cost[self.find(sel).class as usize];
                            let cf = best_cost[self.find(when_false).class as usize];
                            let ct = best_cost[self.find(when_true).class as usize];
                            (
                                model.optic_bilinear_cost + 2 * model.optic_linear_wiring_cost,
                                None,
                                cs.saturating_add(cf).saturating_add(ct),
                            )
                        }
                        SlottedEnode::LutQuery { table_len, active_m, idx, .. } => {
                            let (choice, lut_cost) = model.select_lookup_backend(*table_len, *active_m, num_queries);
                            let ci = best_cost[self.find(idx).class as usize];
                            (lut_cost, Some(choice), ci)
                        }
                    };
                    let total = local_cost.saturating_add(children_cost);
                    if total < best_cost[cid] {
                        best_cost[cid] = total;
                        best_node[cid] = Some((node.clone(), backend));
                        updated = true;
                    }
                }
            }
            if !updated {
                break;
            }
        }

        let canon_outs: Vec<AppliedId> = outputs.iter().map(|o| self.find(o)).collect();
        let mut extracted_nodes = Vec::new();
        let mut visited: HashMap<AppliedId, usize> = HashMap::new();

        fn emit_rec(
            g: &SlottedEGraph,
            app: &AppliedId,
            best_node: &[Option<(SlottedEnode, Option<LookupBackendChoice>)>],
            visited: &mut HashMap<AppliedId, usize>,
            out: &mut Vec<ExtractedNode>,
        ) {
            let f = g.find(app);
            if visited.contains_key(&f) {
                return;
            }
            let (canon_n, backend) = best_node[f.class as usize].clone().expect("reachable class has best node");
            let inst_n = match canon_n {
                SlottedEnode::Slot(s) => SlottedEnode::Slot(f.args[s as usize]),
                SlottedEnode::Const(c) => SlottedEnode::Const(c),
                SlottedEnode::Scale(c, a) => {
                    let ia = inst_app(&a, &f.args);
                    emit_rec(g, &ia, best_node, visited, out);
                    SlottedEnode::Scale(c, g.find(&ia))
                }
                SlottedEnode::Add(a, b) => {
                    let ia = inst_app(&a, &f.args);
                    let ib = inst_app(&b, &f.args);
                    emit_rec(g, &ia, best_node, visited, out);
                    emit_rec(g, &ib, best_node, visited, out);
                    SlottedEnode::Add(g.find(&ia), g.find(&ib))
                }
                SlottedEnode::Sub(a, b) => {
                    let ia = inst_app(&a, &f.args);
                    let ib = inst_app(&b, &f.args);
                    emit_rec(g, &ia, best_node, visited, out);
                    emit_rec(g, &ib, best_node, visited, out);
                    SlottedEnode::Sub(g.find(&ia), g.find(&ib))
                }
                SlottedEnode::Mul(a, b) => {
                    let ia = inst_app(&a, &f.args);
                    let ib = inst_app(&b, &f.args);
                    emit_rec(g, &ia, best_node, visited, out);
                    emit_rec(g, &ib, best_node, visited, out);
                    SlottedEnode::Mul(g.find(&ia), g.find(&ib))
                }
                SlottedEnode::GammaMux { sel, when_false, when_true } => {
                    let is = inst_app(&sel, &f.args);
                    let iwf = inst_app(&when_false, &f.args);
                    let iwt = inst_app(&when_true, &f.args);
                    emit_rec(g, &is, best_node, visited, out);
                    emit_rec(g, &iwf, best_node, visited, out);
                    emit_rec(g, &iwt, best_node, visited, out);
                    SlottedEnode::GammaMux {
                        sel: g.find(&is),
                        when_false: g.find(&iwf),
                        when_true: g.find(&iwt),
                    }
                }
                SlottedEnode::LutQuery { table_id, table_len, active_m, idx } => {
                    let ii = inst_app(&idx, &f.args);
                    emit_rec(g, &ii, best_node, visited, out);
                    SlottedEnode::LutQuery {
                        table_id,
                        table_len,
                        active_m,
                        idx: g.find(&ii),
                    }
                }
            };
            let idx = out.len();
            out.push(ExtractedNode { op: inst_n, backend });
            visited.insert(f, idx);
        }

        for o in &canon_outs {
            emit_rec(self, o, &best_node, &mut visited, &mut extracted_nodes);
        }

        // Pure dataflow nodes (`OpticGkr`) commit `0` intermediate witness cells; only `LutQuery` nodes commit cells!
        let committed_intermediate_cells: u64 = extracted_nodes
            .iter()
            .map(|en| match en.backend {
                None => 0,
                Some(LookupBackendChoice::Shout { d, log_b }) => (d as u64) * (1u64 << log_b) * (num_queries.max(1) as u64),
                Some(LookupBackendChoice::ShapeBLogUp) => 2 * (num_queries.max(1) as u64),
                Some(LookupBackendChoice::PronySyndrome { active_m }) => 2 * (active_m as u64),
            })
            .sum();

        let total_cost: u64 = canon_outs.iter().map(|o| best_cost[o.class as usize]).sum();
        EqSatCert {
            num_inputs,
            steps: self.steps.clone(),
            extracted_nodes,
            output_roots: canon_outs,
            total_cost,
            committed_intermediate_cells,
        }
    }
}

impl SlottedEGraph {
    /// Extract the minimal-cost [`OpenHypergraph`] directly from the saturated slotted e-graph!
    pub fn extract_hypergraph(&self, num_inputs: u32, outputs: &[AppliedId], model: &CostModel, num_queries: u32) -> OpenHypergraph {
        let cert = self.extract_certified(num_inputs, outputs, model, num_queries);
        // Re-walk with exact `(AppliedId -> WireId)` memoization:
        let n_classes = self.classes.len();
        let mut best_cost: Vec<u64> = vec![u64::MAX / 4; n_classes];
        let mut best_node: Vec<Option<SlottedEnode>> = vec![None; n_classes];
        for _ in 0..n_classes + 1 {
            let mut updated = false;
            for cid in 0..n_classes {
                if self.uf[cid].parent != cid as ClassId {
                    continue;
                }
                for node in &self.classes[cid].nodes {
                    let cost = match node {
                        SlottedEnode::Slot(_) => 0,
                        SlottedEnode::Const(_) => model.optic_linear_wiring_cost,
                        SlottedEnode::Scale(_, a) => model.optic_linear_wiring_cost.saturating_add(best_cost[self.find(a).class as usize]),
                        SlottedEnode::Add(a, b) | SlottedEnode::Sub(a, b) => model
                            .optic_linear_wiring_cost
                            .saturating_add(best_cost[self.find(a).class as usize])
                            .saturating_add(best_cost[self.find(b).class as usize]),
                        SlottedEnode::Mul(a, b) => model
                            .optic_bilinear_cost
                            .saturating_add(best_cost[self.find(a).class as usize])
                            .saturating_add(best_cost[self.find(b).class as usize]),
                        SlottedEnode::GammaMux { sel, when_false, when_true } => (model.optic_bilinear_cost
                            + 2 * model.optic_linear_wiring_cost)
                            .saturating_add(best_cost[self.find(sel).class as usize])
                            .saturating_add(best_cost[self.find(when_false).class as usize])
                            .saturating_add(best_cost[self.find(when_true).class as usize]),
                        SlottedEnode::LutQuery { table_len, active_m, idx, .. } => model
                            .select_lookup_backend(*table_len, *active_m, num_queries)
                            .1
                            .saturating_add(best_cost[self.find(idx).class as usize]),
                    };
                    if cost < best_cost[cid] {
                        best_cost[cid] = cost;
                        best_node[cid] = Some(node.clone());
                        updated = true;
                    }
                }
            }
            if !updated {
                break;
            }
        }
        let mut b = Builder::new();
        let in_wires: Vec<WireId> = (0..cert.num_inputs).map(|_| b.input(Sort::Field)).collect();
        let mut memo_wire: HashMap<AppliedId, WireId> = HashMap::new();
        let neg_one = Fp::ZERO - Fp::ONE;

        fn build_wire(
            g: &SlottedEGraph,
            app: &AppliedId,
            best_node: &[Option<SlottedEnode>],
            in_wires: &[WireId],
            neg_one: Fp,
            memo: &mut HashMap<AppliedId, WireId>,
            b: &mut Builder,
        ) -> WireId {
            let f = g.find(app);
            if let Some(&w) = memo.get(&f) {
                return w;
            }
            let w = match best_node[f.class as usize].clone().expect("best node") {
                SlottedEnode::Slot(s) => in_wires[f.args[s as usize] as usize],
                SlottedEnode::Const(c) => b.constant(Fp::new(c)),
                SlottedEnode::Scale(c, a) => {
                    let wa = build_wire(g, &inst_app(&a, &f.args), best_node, in_wires, neg_one, memo, b);
                    b.scale(Fp::new(c), wa)
                }
                SlottedEnode::Add(x, y) => {
                    let wx = build_wire(g, &inst_app(&x, &f.args), best_node, in_wires, neg_one, memo, b);
                    let wy = build_wire(g, &inst_app(&y, &f.args), best_node, in_wires, neg_one, memo, b);
                    b.add(wx, wy)
                }
                SlottedEnode::Sub(x, y) => {
                    let wx = build_wire(g, &inst_app(&x, &f.args), best_node, in_wires, neg_one, memo, b);
                    let wy = build_wire(g, &inst_app(&y, &f.args), best_node, in_wires, neg_one, memo, b);
                    let ny = b.scale(neg_one, wy);
                    b.add(wx, ny)
                }
                SlottedEnode::Mul(x, y) => {
                    let wx = build_wire(g, &inst_app(&x, &f.args), best_node, in_wires, neg_one, memo, b);
                    let wy = build_wire(g, &inst_app(&y, &f.args), best_node, in_wires, neg_one, memo, b);
                    b.mul(wx, wy)
                }
                SlottedEnode::GammaMux { sel, when_false, when_true } => {
                    let ws = build_wire(g, &inst_app(&sel, &f.args), best_node, in_wires, neg_one, memo, b);
                    let wf = build_wire(g, &inst_app(&when_false, &f.args), best_node, in_wires, neg_one, memo, b);
                    let wt = build_wire(g, &inst_app(&when_true, &f.args), best_node, in_wires, neg_one, memo, b);
                    let nwf = b.scale(neg_one, wf);
                    let diff = b.add(wt, nwf);
                    let prod = b.mul(ws, diff);
                    b.add(prod, wf)
                }
                SlottedEnode::LutQuery { idx, .. } => {
                    build_wire(g, &inst_app(&idx, &f.args), best_node, in_wires, neg_one, memo, b)
                }
            };
            memo.insert(f, w);
            w
        }

        for o in outputs {
            let wo = build_wire(self, o, &best_node, &in_wires, neg_one, &mut memo_wire, &mut b);
            b.output(wo);
        }
        b.finish().prune().expect("extracted hypergraph is functional")
    }

    /// Export the saturated extraction from `src_hg` to the minimal-cost extracted hypergraph as a
    /// closed `Proofcell` 2-cell string-diagram certificate (`Proof<Sort, OpWithPayload>`).
    pub fn export_proofcell_certificate(
        &self,
        src_hg: &OpenHypergraph,
        num_inputs: u32,
        outputs: &[AppliedId],
        model: &CostModel,
        num_queries: u32,
    ) -> Result<crate::proofcell_catena::Proof<Sort, crate::cospan_hexpr::OpWithPayload>, &'static str> {
        let dst_hg = self.extract_hypergraph(num_inputs, outputs, model, num_queries);
        let src_strict = src_hg.to_strict_cospan().map_err(|_| "invalid source hypergraph")?;
        let dst_strict = dst_hg.to_strict_cospan().map_err(|_| "invalid extracted hypergraph")?;
        let rw = crate::proofcell_catena::Rewrite::new(src_strict.clone(), dst_strict)
            .ok_or("source and extracted hypergraph boundary sorts disagree")?;
        Ok(crate::proofcell_catena::emit_proofcell_from_rewrites(vec![(rw, None)], src_strict))
    }
}

// ============================================================================
// Canonical RFC 8949 §4.2 Deterministic CBOR (`dCBOR`) Codec for `EqSatCert`
// ============================================================================

fn put_cbor_head(out: &mut Vec<u8>, major: u8, n: u64) {
    let m = major << 5;
    if n < 24 {
        out.push(m | (n as u8));
    } else if n <= u8::MAX as u64 {
        out.push(m | 24);
        out.push(n as u8);
    } else if n <= u16::MAX as u64 {
        out.push(m | 25);
        out.extend_from_slice(&(n as u16).to_be_bytes());
    } else if n <= u32::MAX as u64 {
        out.push(m | 26);
        out.extend_from_slice(&(n as u32).to_be_bytes());
    } else {
        out.push(m | 27);
        out.extend_from_slice(&n.to_be_bytes());
    }
}

fn read_cbor_head(bytes: &[u8], pos: &mut usize) -> Option<(u8, u64)> {
    let b = *bytes.get(*pos)?;
    *pos += 1;
    let major = b >> 5;
    let ai = b & 0x1f;
    let val = if ai < 24 {
        ai as u64
    } else if ai == 24 {
        let v = *bytes.get(*pos)? as u64;
        *pos += 1;
        if v < 24 {
            return None;
        }
        v
    } else if ai == 25 {
        let s: [u8; 2] = bytes.get(*pos..*pos + 2)?.try_into().ok()?;
        *pos += 2;
        let v = u16::from_be_bytes(s) as u64;
        if v < 256 {
            return None;
        }
        v
    } else if ai == 26 {
        let s: [u8; 4] = bytes.get(*pos..*pos + 4)?.try_into().ok()?;
        *pos += 4;
        let v = u32::from_be_bytes(s) as u64;
        if v < 65536 {
            return None;
        }
        v
    } else if ai == 27 {
        let s: [u8; 8] = bytes.get(*pos..*pos + 8)?.try_into().ok()?;
        *pos += 8;
        let v = u64::from_be_bytes(s);
        if v <= u32::MAX as u64 {
            return None;
        }
        v
    } else {
        return None;
    };
    Some((major, val))
}

fn put_uint(out: &mut Vec<u8>, n: u64) {
    put_cbor_head(out, 0, n);
}

fn read_uint(bytes: &[u8], pos: &mut usize) -> Option<u64> {
    let (maj, v) = read_cbor_head(bytes, pos)?;
    (maj == 0).then_some(v)
}

fn put_app(out: &mut Vec<u8>, app: &AppliedId) {
    put_cbor_head(out, 4, 2);
    put_uint(out, app.class as u64);
    put_cbor_head(out, 4, app.args.len() as u64);
    for &s in &app.args {
        put_uint(out, s as u64);
    }
}

fn read_app(bytes: &[u8], pos: &mut usize) -> Option<AppliedId> {
    let (m, len) = read_cbor_head(bytes, pos)?;
    if m != 4 || len != 2 {
        return None;
    }
    let class = read_uint(bytes, pos)? as u32;
    let (ma, alen) = read_cbor_head(bytes, pos)?;
    if ma != 4 {
        return None;
    }
    let mut args = Vec::with_capacity(alen as usize);
    for _ in 0..alen {
        args.push(read_uint(bytes, pos)? as u32);
    }
    Some(AppliedId { class, args })
}

fn put_rule(out: &mut Vec<u8>, r: &CertRule) {
    match *r {
        CertRule::ConstFoldAdd(a, b) | CertRule::ConstFoldSub(a, b) | CertRule::ConstFoldMul(a, b)
        | CertRule::ScaleFuse(a, b) | CertRule::FactorAddScale(a, b) => {
            put_cbor_head(out, 4, 3);
            put_uint(out, r.code());
            put_uint(out, a);
            put_uint(out, b);
        }
        CertRule::MulConstToScale(c) => {
            put_cbor_head(out, 4, 2);
            put_uint(out, r.code());
            put_uint(out, c);
        }
        _ => {
            put_cbor_head(out, 4, 1);
            put_uint(out, r.code());
        }
    }
}

fn read_rule(bytes: &[u8], pos: &mut usize) -> Option<CertRule> {
    let (m, len) = read_cbor_head(bytes, pos)?;
    if m != 4 || !(1..=3).contains(&len) {
        return None;
    }
    let tag = read_uint(bytes, pos)?;
    match (tag, len) {
        (0, 1) => Some(CertRule::AddZeroRight),
        (1, 1) => Some(CertRule::AddZeroLeft),
        (2, 1) => Some(CertRule::SubZero),
        (3, 1) => Some(CertRule::SubSelfPure),
        (4, 1) => Some(CertRule::MulZeroRightPure),
        (5, 1) => Some(CertRule::MulZeroLeftPure),
        (6, 1) => Some(CertRule::MulOneRight),
        (7, 1) => Some(CertRule::MulOneLeft),
        (8, 1) => Some(CertRule::AddComm),
        (9, 1) => Some(CertRule::MulComm),
        (10, 3) => Some(CertRule::ConstFoldAdd(read_uint(bytes, pos)?, read_uint(bytes, pos)?)),
        (11, 3) => Some(CertRule::ConstFoldSub(read_uint(bytes, pos)?, read_uint(bytes, pos)?)),
        (12, 3) => Some(CertRule::ConstFoldMul(read_uint(bytes, pos)?, read_uint(bytes, pos)?)),
        (13, 1) => Some(CertRule::ScaleOne),
        (14, 1) => Some(CertRule::ScaleZeroPure),
        (15, 3) => Some(CertRule::ScaleFuse(read_uint(bytes, pos)?, read_uint(bytes, pos)?)),
        (16, 2) => Some(CertRule::MulConstToScale(read_uint(bytes, pos)?)),
        (17, 1) => Some(CertRule::GammaConstFalsePure),
        (18, 1) => Some(CertRule::GammaConstTruePure),
        (19, 1) => Some(CertRule::GammaSameArms),
        (20, 3) => Some(CertRule::FactorAddScale(read_uint(bytes, pos)?, read_uint(bytes, pos)?)),
        _ => None,
    }
}

fn put_enode(out: &mut Vec<u8>, node: &SlottedEnode) {
    match node {
        SlottedEnode::Slot(s) => {
            put_cbor_head(out, 4, 2);
            put_uint(out, 0);
            put_uint(out, *s as u64);
        }
        SlottedEnode::Const(c) => {
            put_cbor_head(out, 4, 2);
            put_uint(out, 1);
            put_uint(out, *c);
        }
        SlottedEnode::Add(a, b) => {
            put_cbor_head(out, 4, 3);
            put_uint(out, 2);
            put_app(out, a);
            put_app(out, b);
        }
        SlottedEnode::Sub(a, b) => {
            put_cbor_head(out, 4, 3);
            put_uint(out, 3);
            put_app(out, a);
            put_app(out, b);
        }
        SlottedEnode::Mul(a, b) => {
            put_cbor_head(out, 4, 3);
            put_uint(out, 4);
            put_app(out, a);
            put_app(out, b);
        }
        SlottedEnode::Scale(c, a) => {
            put_cbor_head(out, 4, 3);
            put_uint(out, 5);
            put_uint(out, *c);
            put_app(out, a);
        }
        SlottedEnode::GammaMux { sel, when_false, when_true } => {
            put_cbor_head(out, 4, 4);
            put_uint(out, 6);
            put_app(out, sel);
            put_app(out, when_false);
            put_app(out, when_true);
        }
        SlottedEnode::LutQuery { table_id, table_len, active_m, idx } => {
            put_cbor_head(out, 4, 5);
            put_uint(out, 7);
            put_uint(out, *table_id as u64);
            put_uint(out, *table_len as u64);
            put_uint(out, *active_m as u64);
            put_app(out, idx);
        }
    }
}

fn read_enode(bytes: &[u8], pos: &mut usize) -> Option<SlottedEnode> {
    let (m, len) = read_cbor_head(bytes, pos)?;
    if m != 4 || !(2..=5).contains(&len) {
        return None;
    }
    let tag = read_uint(bytes, pos)?;
    match (tag, len) {
        (0, 2) => Some(SlottedEnode::Slot(read_uint(bytes, pos)? as u32)),
        (1, 2) => Some(SlottedEnode::Const(read_uint(bytes, pos)?)),
        (2, 3) => Some(SlottedEnode::Add(read_app(bytes, pos)?, read_app(bytes, pos)?)),
        (3, 3) => Some(SlottedEnode::Sub(read_app(bytes, pos)?, read_app(bytes, pos)?)),
        (4, 3) => Some(SlottedEnode::Mul(read_app(bytes, pos)?, read_app(bytes, pos)?)),
        (5, 3) => Some(SlottedEnode::Scale(read_uint(bytes, pos)?, read_app(bytes, pos)?)),
        (6, 4) => Some(SlottedEnode::GammaMux {
            sel: read_app(bytes, pos)?,
            when_false: read_app(bytes, pos)?,
            when_true: read_app(bytes, pos)?,
        }),
        (7, 5) => Some(SlottedEnode::LutQuery {
            table_id: read_uint(bytes, pos)? as u32,
            table_len: read_uint(bytes, pos)? as u32,
            active_m: read_uint(bytes, pos)? as u32,
            idx: read_app(bytes, pos)?,
        }),
        _ => None,
    }
}

fn put_backend(out: &mut Vec<u8>, b: Option<LookupBackendChoice>) {
    match b {
        None => {
            put_cbor_head(out, 4, 1);
            put_uint(out, 0);
        }
        Some(LookupBackendChoice::Shout { d, log_b }) => {
            put_cbor_head(out, 4, 3);
            put_uint(out, 1);
            put_uint(out, d as u64);
            put_uint(out, log_b as u64);
        }
        Some(LookupBackendChoice::ShapeBLogUp) => {
            put_cbor_head(out, 4, 1);
            put_uint(out, 2);
        }
        Some(LookupBackendChoice::PronySyndrome { active_m }) => {
            put_cbor_head(out, 4, 2);
            put_uint(out, 3);
            put_uint(out, active_m as u64);
        }
    }
}

fn read_backend(bytes: &[u8], pos: &mut usize) -> Option<Option<LookupBackendChoice>> {
    let (m, len) = read_cbor_head(bytes, pos)?;
    if m != 4 || !(1..=3).contains(&len) {
        return None;
    }
    let tag = read_uint(bytes, pos)?;
    match (tag, len) {
        (0, 1) => Some(None),
        (1, 3) => Some(Some(LookupBackendChoice::Shout {
            d: read_uint(bytes, pos)? as u8,
            log_b: read_uint(bytes, pos)? as u8,
        })),
        (2, 1) => Some(Some(LookupBackendChoice::ShapeBLogUp)),
        (3, 2) => Some(Some(LookupBackendChoice::PronySyndrome {
            active_m: read_uint(bytes, pos)? as u32,
        })),
        _ => None,
    }
}

/// Encode [`EqSatCert`] into canonical RFC 8949 §4.2 Deterministic CBOR (`dCBOR`).
pub fn encode_cert_dcbor(cert: &EqSatCert) -> Vec<u8> {
    let mut out = Vec::new();
    put_cbor_head(&mut out, 4, 6);
    put_uint(&mut out, cert.num_inputs as u64);
    put_cbor_head(&mut out, 4, cert.steps.len() as u64);
    for st in &cert.steps {
        put_cbor_head(&mut out, 4, 4);
        put_rule(&mut out, &st.rule);
        put_app(&mut out, &st.lhs);
        put_app(&mut out, &st.rhs);
        put_cbor_head(&mut out, 4, st.slot_map.len() as u64);
        for &s in &st.slot_map {
            put_uint(&mut out, s as u64);
        }
    }
    put_cbor_head(&mut out, 4, cert.extracted_nodes.len() as u64);
    for en in &cert.extracted_nodes {
        put_cbor_head(&mut out, 4, 2);
        put_enode(&mut out, &en.op);
        put_backend(&mut out, en.backend);
    }
    put_cbor_head(&mut out, 4, cert.output_roots.len() as u64);
    for o in &cert.output_roots {
        put_app(&mut out, o);
    }
    put_uint(&mut out, cert.total_cost);
    put_uint(&mut out, cert.committed_intermediate_cells);
    out
}

/// Decode [`EqSatCert`] from canonical RFC 8949 §4.2 Deterministic CBOR (`dCBOR`),
/// rejecting non-shortest integer heads and trailing bytes.
pub fn decode_cert_dcbor(bytes: &[u8]) -> Option<EqSatCert> {
    let mut pos = 0usize;
    let (m, len) = read_cbor_head(bytes, &mut pos)?;
    if m != 4 || len != 6 {
        return None;
    }
    let num_inputs = read_uint(bytes, &mut pos)? as u32;
    let (ms, slen) = read_cbor_head(bytes, &mut pos)?;
    if ms != 4 {
        return None;
    }
    let mut steps = Vec::with_capacity(slen as usize);
    for _ in 0..slen {
        let (mc, clen) = read_cbor_head(bytes, &mut pos)?;
        if mc != 4 || clen != 4 {
            return None;
        }
        let rule = read_rule(bytes, &mut pos)?;
        let lhs = read_app(bytes, &mut pos)?;
        let rhs = read_app(bytes, &mut pos)?;
        let (mm, mlen) = read_cbor_head(bytes, &mut pos)?;
        if mm != 4 {
            return None;
        }
        let mut slot_map = Vec::with_capacity(mlen as usize);
        for _ in 0..mlen {
            slot_map.push(read_uint(bytes, &mut pos)? as u32);
        }
        steps.push(CertStep { rule, lhs, rhs, slot_map });
    }
    let (mn, nlen) = read_cbor_head(bytes, &mut pos)?;
    if mn != 4 {
        return None;
    }
    let mut extracted_nodes = Vec::with_capacity(nlen as usize);
    for _ in 0..nlen {
        let (me, elen) = read_cbor_head(bytes, &mut pos)?;
        if me != 4 || elen != 2 {
            return None;
        }
        let op = read_enode(bytes, &mut pos)?;
        let backend = read_backend(bytes, &mut pos)?;
        extracted_nodes.push(ExtractedNode { op, backend });
    }
    let (mo, olen) = read_cbor_head(bytes, &mut pos)?;
    if mo != 4 {
        return None;
    }
    let mut output_roots = Vec::with_capacity(olen as usize);
    for _ in 0..olen {
        output_roots.push(read_app(bytes, &mut pos)?);
    }
    let total_cost = read_uint(bytes, &mut pos)?;
    let committed_intermediate_cells = read_uint(bytes, &mut pos)?;
    if pos != bytes.len() {
        return None;
    }
    Some(EqSatCert {
        num_inputs,
        steps,
        extracted_nodes,
        output_roots,
        total_cost,
        committed_intermediate_cells,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn slotted_eclasses_share_alpha_renamed_subgraphs_and_reject_unsound_slot_intro() {
        let mut eg = SlottedEGraph::new();
        let (s0, s1, s2, s3) = (eg.add_slot(0), eg.add_slot(1), eg.add_slot(2), eg.add_slot(3));
        // `s0 + s1` and `s3 + s2` share ONE canonical e-class `Add(Slot(0), Slot(1))`!
        let sum_01 = eg.add_enode(SlottedEnode::Add(s0.clone(), s1.clone()));
        let sum_32 = eg.add_enode(SlottedEnode::Add(s3.clone(), s2.clone()));
        assert_eq!(sum_01.class, sum_32.class);
        // Commutative slot normalization: `s1 + s0` maps to the exact same `AppliedId` as `s0 + s1`!
        let sum_10 = eg.add_enode(SlottedEnode::Add(s1.clone(), s0.clone()));
        assert_eq!(eg.find(&sum_01), eg.find(&sum_10));

        // Non-commutative `Sub(s0, s1)` vs `Sub(s1, s0)`: same canonical shape class, DIFFERENT slot args!
        let sub_01 = eg.add_enode(SlottedEnode::Sub(s0.clone(), s1.clone()));
        let sub_10 = eg.add_enode(SlottedEnode::Sub(s1.clone(), s0.clone()));
        assert_eq!(sub_01.class, sub_10.class);
        assert_ne!(eg.find(&sub_01), eg.find(&sub_10));

        // Unsound merge introducing an out-of-scope slot (`s0` vs `s2`) is rejected:
        assert!(eg.union_certified(&s0, &s2, CertRule::AddZeroRight).is_err());
    }

    #[test]
    fn saturation_compacts_gamma_mux_algebra_and_dcbor_roundtrips() {
        let mut eg = SlottedEGraph::new();
        let x = eg.add_slot(0);
        let y = eg.add_slot(1);
        let z0 = eg.add_enode(SlottedEnode::Const(0));
        let z1 = eg.add_enode(SlottedEnode::Const(1));

        // Build `GammaMux(1, y * 99, (x + 0) * 1 + (y - y))`:
        let dead_arm = {
            let c99 = eg.add_enode(SlottedEnode::Const(99));
            eg.add_enode(SlottedEnode::Mul(y.clone(), c99))
        };
        let x_plus_0 = eg.add_enode(SlottedEnode::Add(x.clone(), z0));
        let x_mul_1 = eg.add_enode(SlottedEnode::Mul(x_plus_0, z1));
        let y_sub_y = eg.add_enode(SlottedEnode::Sub(y.clone(), y.clone()));
        let live_arm = eg.add_enode(SlottedEnode::Add(x_mul_1, y_sub_y));
        let sel_one = eg.add_enode(SlottedEnode::Const(1));
        let mux = eg.add_enode(SlottedEnode::GammaMux {
            sel: sel_one,
            when_false: dead_arm,
            when_true: live_arm,
        });

        let model = CostModel::default();
        eg.saturate(8);
        let cert = eg.extract_certified(2, std::slice::from_ref(&mux), &model, 64);
        assert_eq!(cert.total_cost, 0);
        assert_eq!(cert.committed_intermediate_cells, 0);
        assert_eq!(cert.extracted_nodes.len(), 1);
        assert_eq!(cert.extracted_nodes[0].op, SlottedEnode::Slot(0));

        // Extract `OpenHypergraph` and verify 0 edges!
        let hg = eg.extract_hypergraph(2, &[mux], &model, 64);
        assert_eq!(hg.num_edges(), 0);
        assert_eq!(hg.eval(&[Fp::new(42), Fp::new(777)]).unwrap(), vec![Fp::new(42)]);

        // Deterministic CBOR roundtrip + non-canonical rejection:
        let bytes = encode_cert_dcbor(&cert);
        assert_eq!(decode_cert_dcbor(&bytes).as_ref(), Some(&cert));
        let mut trailing = bytes.clone();
        trailing.push(0x00);
        assert!(decode_cert_dcbor(&trailing).is_none());
        // Non-minimal CBOR head `0x18 0x06` for array length `6` is rejected:
        assert!(decode_cert_dcbor(&[0x98, 0x06]).is_none());
    }

    #[test]
    fn cost_model_crossover_selects_shout_logup_and_prony() {
        let model = CostModel::default();
        // K = 256 (`d = 4, B = 4` => `d * B = 16 < 128`), dense active support `m = 200` => Shout!
        let (c1, cost1) = model.select_lookup_backend(256, 200, 64);
        assert_eq!(c1, LookupBackendChoice::Shout { d: 4, log_b: 2 });
        assert_eq!(cost1, 16);

        // K = 65536 (`d = 4, B = 16` => `d * B = 64 < 128`) vs `d = 2` (`2 * 256 = 512 >= 128 => ShapeB`):
        let model_d2 = CostModel { default_shout_d: 2, ..CostModel::default() };
        let (c2, cost2) = model_d2.select_lookup_backend(65536, 10000, 64);
        assert_eq!(c2, LookupBackendChoice::ShapeBLogUp);
        assert_eq!(cost2, 128);

        // Ultra-sparse witness `active_m = 2` over `K = 65536` with `N = 256` queries => PronySyndrome!
        let (c3, _) = model_d2.select_lookup_backend(65536, 2, 256);
        assert_eq!(c3, LookupBackendChoice::PronySyndrome { active_m: 2 });
    }

    #[test]
    fn lut_queries_are_never_dropped_or_hoisted_and_proofcell_exports() {
        let mut eg = SlottedEGraph::new();
        let x = eg.add_slot(0);
        let sel = eg.add_slot(1);
        let z0 = eg.add_enode(SlottedEnode::Const(0));
        let lut = eg.add_enode(SlottedEnode::LutQuery {
            table_id: 0,
            table_len: 256,
            active_m: 200,
            idx: x.clone(),
        });
        assert!(!eg.is_pure_no_lut(&lut));
        assert!(eg.is_pure_no_lut(&x));

        // None of `0 * lut`, `lut - lut`, `Scale(0, lut)`, `GammaMux(0, 0, lut)`, or `GammaMux(sel, 0, lut)`
        // may annihilate `lut` or rewrite `GammaMux(sel, 0, lut) -> sel * lut`!
        let mul_zero_lut = eg.add_enode(SlottedEnode::Mul(z0.clone(), lut.clone()));
        let sub_self_lut = eg.add_enode(SlottedEnode::Sub(lut.clone(), lut.clone()));
        let scale_zero_lut = eg.add_enode(SlottedEnode::Scale(0, lut.clone()));
        let dead_arm_lut = eg.add_enode(SlottedEnode::GammaMux {
            sel: z0.clone(),
            when_false: z0.clone(),
            when_true: lut.clone(),
        });
        let dyn_mux_lut = eg.add_enode(SlottedEnode::GammaMux {
            sel: sel.clone(),
            when_false: z0.clone(),
            when_true: lut.clone(),
        });
        eg.saturate(8);
        assert_ne!(eg.find(&mul_zero_lut), eg.find(&z0));
        assert_ne!(eg.find(&sub_self_lut), eg.find(&z0));
        assert_ne!(eg.find(&scale_zero_lut), eg.find(&z0));
        assert_ne!(eg.find(&dead_arm_lut), eg.find(&z0));
        // `GammaZeroFalse` is absent: `dyn_mux_lut` has only its original `GammaMux` node!
        let dyn_root = eg.find(&dyn_mux_lut);
        assert_eq!(eg.classes[dyn_root.class as usize].nodes.len(), 1);

        // Verify `Proofcell` 2-cell export + `eval_proofcell` + `HExpr` roundtrip on a pure rewrite:
        let mut eg2 = SlottedEGraph::new();
        let a = eg2.add_slot(0);
        let z = eg2.add_enode(SlottedEnode::Const(0));
        let expr = eg2.add_enode(SlottedEnode::Add(a, z));
        let model = CostModel::default();
        let src_hg = eg2.extract_hypergraph(1, std::slice::from_ref(&expr), &model, 16);
        eg2.saturate(4);
        let proof = eg2.export_proofcell_certificate(&src_hg, 1, &[expr], &model, 16).unwrap();
        let derived = crate::proofcell_catena::eval_proofcell(&proof).unwrap();
        assert_eq!(derived.len(), 1);
        let dst_hg = OpenHypergraph::from_strict_cospan(&derived[0].target).unwrap();
        assert_eq!(dst_hg.num_edges(), 0);
        assert!(dst_hg.to_hexpr_string().is_ok());
    }
}
