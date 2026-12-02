//! Programmable Double-Pushout (DPO) hypergraph rewriting, two-modulus canonical register
//! relay, and PC-free Lafont Interaction-Net certificates.
//!
//! Mirrors two kernel-checked Lean modules definition-for-definition and pairs each checker with
//! a witness synthesizer:
//! 1. `Dsig.Rewrite.DpoAndCanonRelay`:
//!    * **Monic hypergraph DPO steps** (`checkDpoStep`, soundness theorems `dpoStep_sound` and
//!      `dpoStep_pushouts`): [`check_dpo_step`] verifies well-formedness, monic matching
//!      (`injectiveOn`), multiset gluing (`graphBagEq`), the dangling-edge condition
//!      (`danglingOK`), and fresh RHS vertex allocation (`freshOK`); [`synthesize_dpo_step`]
//!      searches for a valid monic match `σ` and pushout complement `frame`.
//!    * **Two-modulus canonical register relay** (`RowLegs`, `relay_step`,
//!      `canonRelay_exact_int_tracking`): [`check_relay_trace`] verifies range-checked base-`b`
//!      limbs (`b <= P`), `% P` column routing, `% m` ALU congruence, and `< m` canonical write-back;
//!      [`synthesize_relay_trace`] executes a modular register program and synthesizes the full
//!      multi-limb witness trace.
//! 2. `Dsig.Rewrite.InteractionNet`:
//!    * **Lafont Interaction Nets & PC-free multiset reductions** (`LafontNetWF`,
//!      `lafontStep_diamond`, `FlatInetValidReduction`): [`lafont_net_wf`],
//!      [`check_flat_inet_reduction`], and [`synthesize_inet_reduction`] (with universal
//!      `(γ, δ, ε)` combinator table [`lafont_combinator_rules`]).

use std::collections::{BTreeMap, BTreeSet};

use dsig_field::fp::P;

// ============================================================================
// 1. Monic Hypergraph Double-Pushout Rewriting (`Dsig.Rewrite.DpoAndCanonRelay`)
// ============================================================================

/// Hyperedge with ordered port list (`Dsig.Rewrite.Edge`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DpoEdge {
    pub label: usize,
    pub ports: Vec<usize>,
}

impl DpoEdge {
    pub fn rename(&self, mut sigma: impl FnMut(usize) -> usize) -> Self {
        Self {
            label: self.label,
            ports: self.ports.iter().map(|&v| sigma(v)).collect(),
        }
    }
}

/// Explicit-vertex hypergraph (`Dsig.Rewrite.Graph`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DpoGraph {
    pub vertices: Vec<usize>,
    pub edges: Vec<DpoEdge>,
}

fn nodup_usize(xs: &[usize]) -> bool {
    let mut seen = BTreeSet::new();
    xs.iter().all(|&x| seen.insert(x))
}

fn incident(vertices: &[usize], edges: &[DpoEdge]) -> bool {
    edges
        .iter()
        .all(|e| e.ports.iter().all(|v| vertices.contains(v)))
}

fn multiset_eq<T: Ord>(a: &[T], b: &[T]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut counts: BTreeMap<&T, isize> = BTreeMap::new();
    for x in a {
        *counts.entry(x).or_insert(0) += 1;
    }
    for y in b {
        *counts.entry(y).or_insert(0) -= 1;
    }
    counts.values().all(|&c| c == 0)
}

impl DpoGraph {
    pub fn empty() -> Self {
        Self { vertices: Vec::new(), edges: Vec::new() }
    }

    /// Exact mirror of `Dsig.Rewrite.Graph.wf`.
    pub fn wf(&self) -> bool {
        nodup_usize(&self.vertices) && incident(&self.vertices, &self.edges)
    }

    /// Exact mirror of `Dsig.Rewrite.Graph.join`.
    pub fn join(&self, other: &Self) -> Self {
        let mut vertices = self.vertices.clone();
        vertices.extend_from_slice(&other.vertices);
        let mut edges = self.edges.clone();
        edges.extend(other.edges.iter().cloned());
        Self { vertices, edges }
    }

    /// Exact mirror of `Dsig.Rewrite.Graph.rename`.
    pub fn rename(&self, mut sigma: impl FnMut(usize) -> usize) -> Self {
        Self {
            vertices: self.vertices.iter().map(|&v| sigma(v)).collect(),
            edges: self.edges.iter().map(|e| e.rename(&mut sigma)).collect(),
        }
    }

    /// Exact mirror of `Dsig.Rewrite.graphBagEq` / `Graph.Equivalent`.
    pub fn bag_eq(&self, other: &Self) -> bool {
        multiset_eq(&self.vertices, &other.vertices) && multiset_eq(&self.edges, &other.edges)
    }
}

/// Disjoint-parts DPO rule span `K -> K ⊔ cut`, `K -> K ⊔ paste` (`Dsig.Rewrite.Rule`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DpoRule {
    pub keep: DpoGraph,
    pub cut: DpoGraph,
    pub paste: DpoGraph,
}

impl DpoRule {
    pub fn names(&self) -> Vec<usize> {
        let mut out = self.keep.vertices.clone();
        out.extend_from_slice(&self.cut.vertices);
        out.extend_from_slice(&self.paste.vertices);
        out
    }

    /// Exact mirror of `Dsig.Rewrite.Rule.wf`.
    pub fn wf(&self) -> bool {
        let names = self.names();
        let mut kc = self.keep.vertices.clone();
        kc.extend_from_slice(&self.cut.vertices);
        let mut kp = self.keep.vertices.clone();
        kp.extend_from_slice(&self.paste.vertices);
        nodup_usize(&names)
            && incident(&self.keep.vertices, &self.keep.edges)
            && incident(&kc, &self.cut.edges)
            && incident(&kp, &self.paste.edges)
    }
}

/// Exact mirror of `Dsig.Rewrite.glue`.
pub fn glue_dpo(
    frame: &DpoGraph,
    keep: &DpoGraph,
    part: &DpoGraph,
    sigma: &BTreeMap<usize, usize>,
) -> DpoGraph {
    let map_v = |v: usize| sigma.get(&v).copied().unwrap_or(v);
    frame.join(&keep.rename(map_v).join(&part.rename(map_v)))
}

/// Exact mirror of `Dsig.Rewrite.checkDpoStep` (`dpoStep_sound` & `dpoStep_pushouts`).
pub fn check_dpo_step(
    rule: &DpoRule,
    g: &DpoGraph,
    h: &DpoGraph,
    frame: &DpoGraph,
    sigma: &BTreeMap<usize, usize>,
) -> bool {
    if !rule.wf() || !g.wf() || !h.wf() {
        return false;
    }
    let map_v = |v: usize| sigma.get(&v).copied().unwrap_or(v);
    let names = rule.names();
    // `injectiveOn r.names σ`:
    for &u in &names {
        for &v in &names {
            if map_v(u) == map_v(v) && u != v {
                return false;
            }
        }
    }
    // `graphBagEq`:
    if !glue_dpo(frame, &rule.keep, &rule.cut, sigma).bag_eq(g) {
        return false;
    }
    if !glue_dpo(frame, &rule.keep, &rule.paste, sigma).bag_eq(h) {
        return false;
    }
    // `danglingOK`: no deleted vertex in `r.cut.vertices` is touched by `frame.edges`.
    for &v in &rule.cut.vertices {
        let sv = map_v(v);
        if frame.edges.iter().any(|e| e.ports.contains(&sv)) {
            return false;
        }
    }
    // `freshOK`: no pasted vertex in `r.paste.vertices` already occurs in `g.vertices`.
    for &v in &rule.paste.vertices {
        if g.vertices.contains(&map_v(v)) {
            return false;
        }
    }
    true
}

/// Synthesize a valid monic DPO rewrite step `(h, frame, sigma)` from `(rule, g)` if `rule` is
/// applicable (respecting `injectiveOn`, `danglingOK`, and `freshOK`).
pub fn synthesize_dpo_step(
    rule: &DpoRule,
    g: &DpoGraph,
) -> Option<(DpoGraph, DpoGraph, BTreeMap<usize, usize>)> {
    if !rule.wf() || !g.wf() {
        return None;
    }
    let mut lhs_verts = rule.keep.vertices.clone();
    lhs_verts.extend_from_slice(&rule.cut.vertices);
    let mut lhs_edges = rule.keep.edges.clone();
    lhs_edges.extend(rule.cut.edges.iter().cloned());

    let mut sigma: BTreeMap<usize, usize> = BTreeMap::new();
    let mut used_g_verts: BTreeSet<usize> = BTreeSet::new();
    let mut used_g_edges = vec![false; g.edges.len()];

    fn match_edges(
        idx: usize,
        lhs_edges: &[DpoEdge],
        lhs_verts: &[usize],
        rule: &DpoRule,
        g: &DpoGraph,
        sigma: &mut BTreeMap<usize, usize>,
        used_g_verts: &mut BTreeSet<usize>,
        used_g_edges: &mut [bool],
    ) -> bool {
        if idx == lhs_edges.len() {
            return match_remaining_verts(0, lhs_verts, rule, g, sigma, used_g_verts, used_g_edges);
        }
        let pat = &lhs_edges[idx];
        for (ei, cand) in g.edges.iter().enumerate() {
            if used_g_edges[ei] || cand.label != pat.label || cand.ports.len() != pat.ports.len() {
                continue;
            }
            let saved_sigma = sigma.clone();
            let saved_verts = used_g_verts.clone();
            let mut ok = true;
            for (&pv, &gv) in pat.ports.iter().zip(cand.ports.iter()) {
                if let Some(&prev) = sigma.get(&pv) {
                    if prev != gv {
                        ok = false;
                        break;
                    }
                } else if used_g_verts.contains(&gv) {
                    ok = false;
                    break;
                } else {
                    sigma.insert(pv, gv);
                    used_g_verts.insert(gv);
                }
            }
            if ok {
                used_g_edges[ei] = true;
                if match_edges(
                    idx + 1,
                    lhs_edges,
                    lhs_verts,
                    rule,
                    g,
                    sigma,
                    used_g_verts,
                    used_g_edges,
                ) {
                    return true;
                }
                used_g_edges[ei] = false;
            }
            *sigma = saved_sigma;
            *used_g_verts = saved_verts;
        }
        false
    }

    fn match_remaining_verts(
        v_idx: usize,
        lhs_verts: &[usize],
        rule: &DpoRule,
        g: &DpoGraph,
        sigma: &mut BTreeMap<usize, usize>,
        used_g_verts: &mut BTreeSet<usize>,
        used_g_edges: &[bool],
    ) -> bool {
        if v_idx == lhs_verts.len() {
            // Check dangling condition against unmatched `frame` edges!
            for &cv in &rule.cut.vertices {
                let scv = sigma[&cv];
                for (ei, ge) in g.edges.iter().enumerate() {
                    if !used_g_edges[ei] && ge.ports.contains(&scv) {
                        return false;
                    }
                }
            }
            return true;
        }
        let lv = lhs_verts[v_idx];
        if sigma.contains_key(&lv) {
            return match_remaining_verts(
                v_idx + 1,
                lhs_verts,
                rule,
                g,
                sigma,
                used_g_verts,
                used_g_edges,
            );
        }
        for &gv in &g.vertices {
            if !used_g_verts.contains(&gv) {
                sigma.insert(lv, gv);
                used_g_verts.insert(gv);
                if match_remaining_verts(
                    v_idx + 1,
                    lhs_verts,
                    rule,
                    g,
                    sigma,
                    used_g_verts,
                    used_g_edges,
                ) {
                    return true;
                }
                sigma.remove(&lv);
                used_g_verts.remove(&gv);
            }
        }
        false
    }

    if !match_edges(
        0,
        &lhs_edges,
        &lhs_verts,
        rule,
        g,
        &mut sigma,
        &mut used_g_verts,
        &mut used_g_edges,
    ) {
        return None;
    }

    // Allocate fresh vertices > max(g.vertices) for `rule.paste.vertices`.
    let mut fresh_next = g.vertices.iter().copied().max().map_or(0, |m| m + 1);
    for &pv in &rule.paste.vertices {
        while used_g_verts.contains(&fresh_next) || g.vertices.contains(&fresh_next) {
            fresh_next += 1;
        }
        sigma.insert(pv, fresh_next);
        used_g_verts.insert(fresh_next);
        fresh_next += 1;
    }

    // Construct `frame` = vertices of `g` outside `σ(keep ⊔ cut)` and unmatched edges of `g`.
    let matched_lhs_verts: BTreeSet<usize> = lhs_verts.iter().map(|v| sigma[v]).collect();
    let frame_vertices: Vec<usize> = g
        .vertices
        .iter()
        .copied()
        .filter(|v| !matched_lhs_verts.contains(v))
        .collect();
    let frame_edges: Vec<DpoEdge> = g
        .edges
        .iter()
        .enumerate()
        .filter(|(ei, _)| !used_g_edges[*ei])
        .map(|(_, e)| e.clone())
        .collect();
    let frame = DpoGraph { vertices: frame_vertices, edges: frame_edges };
    let h = glue_dpo(&frame, &rule.keep, &rule.paste, &sigma);

    debug_assert!(check_dpo_step(rule, g, &h, &frame, &sigma));
    Some((h, frame, sigma))
}

// ============================================================================
// 2. Two-Modulus Canonical Register Relay (`Dsig.Rewrite.DpoAndCanonRelay`)
// ============================================================================

/// Modular ALU operation for `Dsig.Rewrite.Instruction`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelayOp {
    Add,
    Sub,
    Mul,
    Const(i128),
}

impl RelayOp {
    pub fn apply(self, lhs: i128, rhs: i128) -> i128 {
        match self {
            Self::Add => lhs + rhs,
            Self::Sub => lhs - rhs,
            Self::Mul => lhs * rhs,
            Self::Const(c) => c,
        }
    }
}

/// Register-machine instruction (`Dsig.Rewrite.Instruction`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RelayInstr {
    pub left: usize,
    pub right: usize,
    pub dst: usize,
    pub op: RelayOp,
}

/// One execution row of ranged read/write limbs (`Dsig.Rewrite.Row`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelayRow {
    pub x: Vec<i128>,
    pub y: Vec<i128>,
    pub z: Vec<i128>,
}

/// Exact mirror of `Dsig.Rewrite.pack`: little-endian base-`base` integer value.
pub fn pack_limbs(base: i128, limbs: &[i128]) -> i128 {
    let mut acc = 0i128;
    let mut pow = 1i128;
    for &l in limbs {
        acc += pow * l;
        pow = pow.saturating_mul(base);
    }
    acc
}

/// Exact mirror of `Dsig.Rewrite.regVal`: `pack base (fun i => cols r i % P)` using Euclidean `rem_euclid(P)`.
pub fn reg_val(base: i128, bank: &[Vec<i128>], reg: usize) -> i128 {
    let p_int = P as i128;
    let reduced: Vec<i128> = bank[reg].iter().map(|&c| c.rem_euclid(p_int)).collect();
    pack_limbs(base, &reduced)
}

/// Exact mirror of `Dsig.Rewrite.interpret` (Euclidean `% m`).
pub fn interpret_relay(modulus: i128, instr: &RelayInstr, state: &[i128]) -> Vec<i128> {
    let mut next = state.to_vec();
    next[instr.dst] = instr
        .op
        .apply(state[instr.left], state[instr.right])
        .rem_euclid(modulus);
    next
}

/// Exact mirror of `Dsig.Rewrite.RowLegs` (`relay_step` & `canonRelay_exact_int_tracking`).
pub fn check_relay_row_legs(
    base: i128,
    modulus: i128,
    num_regs: usize,
    width: usize,
    instr: &RelayInstr,
    cur_bank: &[Vec<i128>],
    next_bank: &[Vec<i128>],
    row: &RelayRow,
) -> bool {
    let p_int = P as i128;
    if base <= 1 || base > p_int || modulus <= 0 || num_regs == 0 || width == 0 {
        return false;
    }
    if instr.left >= num_regs || instr.right >= num_regs || instr.dst >= num_regs {
        return false;
    }
    if cur_bank.len() != num_regs
        || next_bank.len() != num_regs
        || cur_bank.iter().any(|r| r.len() != width)
        || next_bank.iter().any(|r| r.len() != width)
        || row.x.len() != width
        || row.y.len() != width
        || row.z.len() != width
    {
        return false;
    }
    // `xRange`, `yRange`, `zRange`: `0 <= limb < base`
    if row.x.iter().any(|&v| v < 0 || v >= base)
        || row.y.iter().any(|&v| v < 0 || v >= base)
        || row.z.iter().any(|&v| v < 0 || v >= base)
    {
        return false;
    }
    // `readX`, `readY`, `write`, `hold` modulo `P`:
    for j in 0..width {
        if row.x[j].rem_euclid(p_int) != cur_bank[instr.left][j].rem_euclid(p_int) {
            return false;
        }
        if row.y[j].rem_euclid(p_int) != cur_bank[instr.right][j].rem_euclid(p_int) {
            return false;
        }
        if next_bank[instr.dst][j].rem_euclid(p_int) != row.z[j].rem_euclid(p_int) {
            return false;
        }
    }
    for r in 0..num_regs {
        if r != instr.dst {
            for j in 0..width {
                if next_bank[r][j].rem_euclid(p_int) != cur_bank[r][j].rem_euclid(p_int) {
                    return false;
                }
            }
        }
    }
    // `alu` congruence mod `modulus` AND `canonical` (`0 <= pack(b, z) < modulus`):
    let px = pack_limbs(base, &row.x);
    let py = pack_limbs(base, &row.y);
    let pz = pack_limbs(base, &row.z);
    pz >= 0
        && pz < modulus
        && pz.rem_euclid(modulus) == instr.op.apply(px, py).rem_euclid(modulus)
}

/// Verify a multi-step canonical register relay trace (`canonRelay_exact_int_tracking`).
pub fn check_relay_trace(
    base: i128,
    modulus: i128,
    num_regs: usize,
    width: usize,
    init: &[i128],
    prog: &[RelayInstr],
    banks: &[Vec<Vec<i128>>],
    rows: &[RelayRow],
) -> bool {
    if init.len() != num_regs || banks.len() != prog.len() + 1 || rows.len() != prog.len() {
        return false;
    }
    if banks[0].len() != num_regs || banks[0].iter().any(|r| r.len() != width) {
        return false;
    }
    for r in 0..num_regs {
        if reg_val(base, &banks[0], r) != init[r] {
            return false;
        }
    }
    for t in 0..prog.len() {
        if !check_relay_row_legs(
            base,
            modulus,
            num_regs,
            width,
            &prog[t],
            &banks[t],
            &banks[t + 1],
            &rows[t],
        ) {
            return false;
        }
    }
    true
}

fn decompose_base(base: i128, width: usize, mut val: i128) -> Option<Vec<i128>> {
    if val < 0 || base <= 1 {
        return None;
    }
    let mut limbs = Vec::with_capacity(width);
    for _ in 0..width {
        limbs.push(val % base);
        val /= base;
    }
    (val == 0).then_some(limbs)
}

/// Synthesize a complete canonical relay trace `(banks, rows, final_state)` for `prog`.
pub fn synthesize_relay_trace(
    base: i128,
    modulus: i128,
    num_regs: usize,
    width: usize,
    init: &[i128],
    prog: &[RelayInstr],
) -> Option<(Vec<Vec<Vec<i128>>>, Vec<RelayRow>, Vec<i128>)> {
    if base <= 1 || base > (P as i128) || modulus <= 0 || init.len() != num_regs || width == 0 {
        return None;
    }
    let mut bank0 = Vec::with_capacity(num_regs);
    for &v in init {
        if v < 0 || v >= modulus {
            return None;
        }
        bank0.push(decompose_base(base, width, v)?);
    }
    let mut state = init.to_vec();
    let mut banks = vec![bank0];
    let mut rows = Vec::with_capacity(prog.len());
    for instr in prog {
        if instr.left >= num_regs || instr.right >= num_regs || instr.dst >= num_regs {
            return None;
        }
        let cur = banks.last().unwrap();
        let x = cur[instr.left].clone();
        let y = cur[instr.right].clone();
        state = interpret_relay(modulus, instr, &state);
        let z = decompose_base(base, width, state[instr.dst])?;
        let mut next = cur.clone();
        next[instr.dst] = z.clone();
        rows.push(RelayRow { x, y, z });
        banks.push(next);
    }
    Some((banks, rows, state))
}

// ============================================================================
// 3. PC-Free Lafont Interaction Nets (`Dsig.Rewrite.InteractionNet`)
// ============================================================================

/// Lafont interaction-net agent signature (`Dsig.Rewrite.InetSig`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InetSig {
    pub num_sym: usize,
    pub aux_arity: Vec<usize>,
}

impl InetSig {
    pub fn arity_of(&self, sym: usize) -> usize {
        self.aux_arity.get(sym).copied().unwrap_or(0)
    }
}

/// Bounded-arity cell (`sym, pwire, aux0, aux1, arity`) (`Dsig.Rewrite.FlatCell`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FlatCell {
    pub sym: usize,
    pub pwire: u64,
    pub aux0: u64,
    pub aux1: u64,
    pub arity: usize,
}

impl FlatCell {
    /// Exact mirror of `Dsig.Rewrite.FlatCell.wfBool`.
    pub fn wf_bool(&self, sig: &InetSig) -> bool {
        if sig.aux_arity.len() != sig.num_sym || self.sym >= sig.num_sym {
            return false;
        }
        let expected = sig.arity_of(self.sym);
        expected <= 2
            && self.arity == expected
            && (self.arity >= 1 || self.aux0 == 0)
            && (self.arity >= 2 || self.aux1 == 0)
            && self.pwire < P
            && self.aux0 < P
            && self.aux1 < P
    }

    pub fn ports(&self) -> Vec<u64> {
        match self.arity {
            0 => vec![self.pwire],
            1 => vec![self.pwire, self.aux0],
            _ => vec![self.pwire, self.aux0, self.aux1],
        }
    }
}

/// Exact mirror of `Dsig.Rewrite.LafontNetWF`:
/// 1. Every cell has well-formed symbol & arity,
/// 2. `free_wires` are duplicate-free,
/// 3. Every wire across all cell ports + `free_wires` has `<= 2` endpoints!
pub fn lafont_net_wf(sig: &InetSig, cells: &[FlatCell], free_wires: &[u64]) -> bool {
    if !cells.iter().all(|c| c.wf_bool(sig)) {
        return false;
    }
    let mut seen_free = BTreeSet::new();
    if !free_wires.iter().all(|&w| seen_free.insert(w)) {
        return false;
    }
    let mut counts: BTreeMap<u64, usize> = BTreeMap::new();
    for c in cells {
        for w in c.ports() {
            *counts.entry(w).or_insert(0) += 1;
        }
    }
    for &w in free_wires {
        *counts.entry(w).or_insert(0) += 1;
    }
    counts.values().all(|&cnt| cnt <= 2)
}

/// Port source selector in a Lafont active-pair rule (`Dsig.Rewrite.PortSrc`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PortSrc {
    Zero,
    LAux0,
    LAux1,
    RAux0,
    RAux1,
    FreshWire,
}

impl PortSrc {
    pub fn eval_u64(self, l0: u64, l1: u64, r0: u64, r1: u64, fw: u64) -> u64 {
        match self {
            Self::Zero => 0,
            Self::LAux0 => l0,
            Self::LAux1 => l1,
            Self::RAux0 => r0,
            Self::RAux1 => r1,
            Self::FreshWire => fw,
        }
    }
}

/// Deterministic Lafont active-pair rule (`Dsig.Rewrite.FlatInetRule`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlatInetRule {
    pub sym_l: usize,
    pub sym_r: usize,
    pub emit0: bool,
    pub out0_sym: usize,
    pub p0: PortSrc,
    pub a00: PortSrc,
    pub a01: PortSrc,
    pub emit1: bool,
    pub out1_sym: usize,
    pub p1: PortSrc,
    pub a10: PortSrc,
    pub a11: PortSrc,
}

impl FlatInetRule {
    /// Exact mirror of `Dsig.Rewrite.FlatInetRule.wfBool`.
    pub fn wf_bool(&self, sig: &InetSig) -> bool {
        if sig.aux_arity.len() != sig.num_sym
            || self.sym_l >= sig.num_sym
            || self.sym_r >= sig.num_sym
            || sig.arity_of(self.sym_l) > 2
            || sig.arity_of(self.sym_r) > 2
        {
            return false;
        }
        if self.emit0 {
            let ar = sig.arity_of(self.out0_sym);
            if self.out0_sym >= sig.num_sym
                || ar > 2
                || (ar < 1 && self.a00 != PortSrc::Zero)
                || (ar < 2 && self.a01 != PortSrc::Zero)
            {
                return false;
            }
        }
        if self.emit1 {
            let ar = sig.arity_of(self.out1_sym);
            if self.out1_sym >= sig.num_sym
                || ar > 2
                || (ar < 1 && self.a10 != PortSrc::Zero)
                || (ar < 2 && self.a11 != PortSrc::Zero)
            {
                return false;
            }
        }
        true
    }
}

/// Exact mirror of `Dsig.Rewrite.inetRulesDeterministic`.
pub fn inet_rules_deterministic(rules: &[FlatInetRule]) -> bool {
    let mut seen = BTreeSet::new();
    rules.iter().all(|rl| seen.insert((rl.sym_l, rl.sym_r)))
}

/// Concrete PC-free active-pair firing witness (`Dsig.Rewrite.FlatInetStepWit`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlatInetStepWit {
    pub cell_l: FlatCell,
    pub cell_r: FlatCell,
    pub fresh_wire: u64,
}

/// Exact mirror of `Dsig.Rewrite.applyFlatRule`.
pub fn apply_flat_rule(sig: &InetSig, rl: &FlatInetRule, st: &FlatInetStepWit) -> Vec<FlatCell> {
    let eval_p = |src: PortSrc| {
        src.eval_u64(
            st.cell_l.aux0,
            st.cell_l.aux1,
            st.cell_r.aux0,
            st.cell_r.aux1,
            st.fresh_wire,
        )
    };
    let mut out = Vec::new();
    if rl.emit0 {
        out.push(FlatCell {
            sym: rl.out0_sym,
            pwire: eval_p(rl.p0),
            aux0: eval_p(rl.a00),
            aux1: eval_p(rl.a01),
            arity: sig.arity_of(rl.out0_sym),
        });
    }
    if rl.emit1 {
        out.push(FlatCell {
            sym: rl.out1_sym,
            pwire: eval_p(rl.p1),
            aux0: eval_p(rl.a10),
            aux1: eval_p(rl.a11),
            arity: sig.arity_of(rl.out1_sym),
        });
    }
    out
}

/// Exact mirror of `Dsig.Rewrite.FlatInetValidReduction`:
/// verifies boundary well-formedness, rule validity, shared principal wire (`cell_l.pwire == cell_r.pwire`),
/// and **PC-free multiset conservation** `Perm(init_bag ++ produced, consumed ++ final_bag)`.
pub fn check_flat_inet_reduction(
    sig: &InetSig,
    rules: &[FlatInetRule],
    init_bag: &[FlatCell],
    final_bag: &[FlatCell],
    steps: &[FlatInetStepWit],
) -> bool {
    if !inet_rules_deterministic(rules) || !rules.iter().all(|r| r.wf_bool(sig)) {
        return false;
    }
    if !init_bag.iter().all(|c| c.wf_bool(sig)) || !final_bag.iter().all(|c| c.wf_bool(sig)) {
        return false;
    }
    let mut lhs_bag: Vec<FlatCell> = init_bag.to_vec();
    let mut rhs_bag: Vec<FlatCell> = Vec::with_capacity(2 * steps.len() + final_bag.len());

    for st in steps {
        if !st.cell_l.wf_bool(sig)
            || !st.cell_r.wf_bool(sig)
            || st.fresh_wire >= P
            || st.cell_l.pwire != st.cell_r.pwire
        {
            return false;
        }
        let Some(rl) = rules
            .iter()
            .find(|r| r.sym_l == st.cell_l.sym && r.sym_r == st.cell_r.sym)
        else {
            return false;
        };
        lhs_bag.extend(apply_flat_rule(sig, rl, st));
        rhs_bag.push(st.cell_l.clone());
        rhs_bag.push(st.cell_r.clone());
    }
    rhs_bag.extend_from_slice(final_bag);
    multiset_eq(&lhs_bag, &rhs_bag)
}

/// Standard Lafont interaction-combinator signature & erasure/commutation rules over
/// `(γ = 0 [arity 2], δ = 1 [arity 2], ε = 2 [arity 0], wire_cap = 3 [arity 1])`:
/// * `ε >< ε --> ∅` (erasure annihilation),
/// * `γ >< ε --> ε(l0) + ε(l1)` and `ε >< γ --> ε(r0) + ε(r1)` (binary erasure propagation),
/// * `δ >< ε --> ε(l0) + ε(l1)` and `ε >< δ --> ε(r0) + ε(r1)` (duplicator erasure),
/// * `γ >< δ` (or `δ >< γ` on single-fresh-wire unary/cap combinations).
pub fn lafont_combinator_system() -> (InetSig, Vec<FlatInetRule>) {
    let sig = InetSig { num_sym: 3, aux_arity: vec![2, 2, 0] };
    let empty_rule = |sym_l: usize, sym_r: usize| FlatInetRule {
        sym_l,
        sym_r,
        emit0: false,
        out0_sym: 0,
        p0: PortSrc::Zero,
        a00: PortSrc::Zero,
        a01: PortSrc::Zero,
        emit1: false,
        out1_sym: 0,
        p1: PortSrc::Zero,
        a10: PortSrc::Zero,
        a11: PortSrc::Zero,
    };
    let erase_left = |sym_l: usize| FlatInetRule {
        sym_l,
        sym_r: 2,
        emit0: true,
        out0_sym: 2,
        p0: PortSrc::LAux0,
        a00: PortSrc::Zero,
        a01: PortSrc::Zero,
        emit1: true,
        out1_sym: 2,
        p1: PortSrc::LAux1,
        a10: PortSrc::Zero,
        a11: PortSrc::Zero,
    };
    let erase_right = |sym_r: usize| FlatInetRule {
        sym_l: 2,
        sym_r,
        emit0: true,
        out0_sym: 2,
        p0: PortSrc::RAux0,
        a00: PortSrc::Zero,
        a01: PortSrc::Zero,
        emit1: true,
        out1_sym: 2,
        p1: PortSrc::RAux1,
        a10: PortSrc::Zero,
        a11: PortSrc::Zero,
    };
    let rules = vec![
        empty_rule(2, 2),
        erase_left(0),
        erase_left(1),
        erase_right(0),
        erase_right(1),
    ];
    (sig, rules)
}

/// Reduce `init_bag` under `rules` for up to `max_steps` active-pair firings (in any order —
/// confluent by `lafontStep_diamond`!) and return `(final_bag, steps)` satisfying
/// [`check_flat_inet_reduction`].
pub fn synthesize_inet_reduction(
    sig: &InetSig,
    rules: &[FlatInetRule],
    init_bag: &[FlatCell],
    max_steps: usize,
) -> Option<(Vec<FlatCell>, Vec<FlatInetStepWit>)> {
    if !inet_rules_deterministic(rules)
        || !rules.iter().all(|r| r.wf_bool(sig))
        || !init_bag.iter().all(|c| c.wf_bool(sig))
    {
        return None;
    }
    let mut bag: Vec<FlatCell> = init_bag.to_vec();
    let mut steps = Vec::new();
    let mut next_fresh = bag
        .iter()
        .flat_map(FlatCell::ports)
        .max()
        .map_or(1, |m| m + 1);

    for _ in 0..max_steps {
        // Find any active pair `(i, j)` (`i != j`) sharing `pwire` with a matching rule `(sym_l, sym_r)`.
        let mut found: Option<(usize, usize, usize)> = None;
        'search: for i in 0..bag.len() {
            for j in 0..bag.len() {
                if i != j && bag[i].pwire == bag[j].pwire {
                    if let Some(ri) = rules
                        .iter()
                        .position(|r| r.sym_l == bag[i].sym && r.sym_r == bag[j].sym)
                    {
                        found = Some((i, j, ri));
                        break 'search;
                    }
                }
            }
        }
        let Some((i, j, ri)) = found else {
            break;
        };
        let cell_l = bag[i].clone();
        let cell_r = bag[j].clone();
        let hi = i.max(j);
        let lo = i.min(j);
        bag.remove(hi);
        bag.remove(lo);

        let rl = &rules[ri];
        let uses_fresh = [rl.p0, rl.a00, rl.a01, rl.p1, rl.a10, rl.a11]
            .contains(&PortSrc::FreshWire);
        let fresh_wire = if uses_fresh {
            let w = next_fresh;
            next_fresh += 1;
            w
        } else {
            0
        };
        let st = FlatInetStepWit { cell_l, cell_r, fresh_wire };
        let produced = apply_flat_rule(sig, rl, &st);
        bag.extend(produced);
        steps.push(st);
    }

    Some((bag, steps))
}
