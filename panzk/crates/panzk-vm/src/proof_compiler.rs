//! Two-half Lean 4 proof compiler & First-Futamura `.zolean` linking bridge for `PanZk.ZkLean`.
//!
//! Single-source mechanized semantics, soundness, and relative completeness theorems live in
//! `panzk/lean/PanZk/ZkLean/ProofCompiler.lean`:
//! * **Half B ([`ProofCompiler`])**: Private-proof shrinking & reflection cut compiler over
//!   [`ZoleanWitness`] under the **fixed universal `book_digest`** (`zklean_semvm.sembook`):
//!   1. Bottom-up structural universe-level & expression DAG hash-consing + reflexive
//!      `TyConv` / `Symm` / `Trans` / `CongApp` scaffolding elimination;
//!   2. `CertCut` computational reflection: collapses multi-step `Nat.add` / `Nat.mul` conversion
//!      chains whose left side has a typing row into 1-row `R_14` (`ZoleanFactRule::NatArith`) steps and replaces closed decidable
//!      sub-proofs matching registered [`CertCutRule`]s with constant-size authenticated citations;
//!   3. `Prop`-irrelevant minimum-cost sub-DAG quotienting (`quotientPropDag`) across non-dependent
//!      `TyApp` (`ModusPonens`) and `CloseEmptyCtx` proof arguments;
//!   4. Backward reachability dead-row pruning across facts, expressions, and universe levels with
//!      topological `rank` compaction.
//! * **Half A ([`OneTimeFutamuraBridge`] & [`futamura_upgrade_policy_program`])**:
//!   Public-predicate First-Futamura specialization to `PanZk.Zkvm.SemDsl` (`upgradePolicySemBook`,
//!   `20` `WordAnd` rows `< 50`, `0` `IntMul` rows) + one-time hiding `.zolean` meta-implication
//!   `(FastCheckOk -> Goal)` linked via [`ZoleanCert::prove_modus_ponens_link`] over
//!   `DRGLINK/BUS/v1` (`ZKU1`).

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::OnceLock;

use dsig_binfield::{BinDigest, BinTarget, BinZkProfile};

use crate::sem_vm::{
    SemExecution, SemOutcome, SemVmError, SemVmProgram, SemVmStatement, SemVmZkProof,
    SemHidingPolicy, SemProveOptions,
};
use crate::zolean::{
    BusPortDir, DOM_EXPR_NODE, DOM_LVL_NODE, EMPTY_CTX_SENTINEL, HolographicEnv, IMPORT_FVAR_BASE, UpgradeCode,
    ZOLEAN_PROP_BUS_SCHEMA, ZoleanBusWitness, ZoleanCert, ZoleanDeclKind, ZoleanEnvEntry,
    ZoleanError, ZoleanExprKind, ZoleanFactRule, ZoleanFactStep, ZoleanLevelKind, ZoleanWitness,
    ts12, verify_linked_modus_ponens_chain,
};

/// Embedded Lean-emitted First-Futamura specialized `UpgradeFloor` policy `SemBook`
/// (`PanZk.ZkLean.ProofCompiler.upgradePolicySemBook`, `20` `WordAnd` rows `< 50`, `0` `IntMul` rows).
pub const FUTAMURA_UPGRADE_POLICY_SEMBOOK: &[u8] =
    include_bytes!("../../panzk-zkvm/artifacts/zolean/futamura_upgrade_policy.sembook");

/// Canonical 48-byte `SemVmBookDigest` hex of `futamura_upgrade_policy.sembook`.
pub const FUTAMURA_UPGRADE_POLICY_BOOK_DIGEST_HEX: &str =
    "896ff1e4cb15ea03583aa9b09b6aa12879ab4adf00162ef783414f5b0c98e833c0bc89cbd360791f41d42a1fa864b2b3";

/// Cached specialized First-Futamura `SemVmProgram` (`futamura_upgrade_policy.sembook`).
pub fn futamura_upgrade_policy_program() -> &'static SemVmProgram {
    static PROG: OnceLock<SemVmProgram> = OnceLock::new();
    PROG.get_or_init(|| {
        SemVmProgram::from_lean_book_bytes(FUTAMURA_UPGRADE_POLICY_SEMBOOK)
            .expect("valid Lean-emitted futamura_upgrade_policy.sembook")
    })
}

// ================================================================================================
// Half B — Verified Private-Proof Shrinking & Reflection Compiler (`ProofCompiler`, Fixed `book_digest`)
// ================================================================================================

/// Before/after witness row & sub-DAG metrics recorded by [`ProofCompiler::compile`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProofCompileStats {
    pub levels_before: usize,
    pub levels_after: usize,
    pub exprs_before: usize,
    pub exprs_after: usize,
    pub facts_before: usize,
    pub facts_after: usize,
    pub scaffolding_elims: usize,
    /// Premise and root redirects, rule rewrites and newly emitted replacements.
    pub prop_dag_merges: usize,
    pub cert_cuts_applied: usize,
}

impl ProofCompileStats {
    /// Total `(levels + exprs + facts)` witness rows before compilation.
    pub const fn total_rows_before(&self) -> usize {
        self.levels_before + self.exprs_before + self.facts_before
    }

    /// Total `(levels + exprs + facts)` witness rows after compilation.
    pub const fn total_rows_after(&self) -> usize {
        self.levels_after + self.exprs_after + self.facts_after
    }
}

/// Authenticated target replacing a closed `cls == 1` (`[] ⊢ pf : Q`) sub-proof during Pass 4 (`CertCut`).
#[derive(Clone, Debug)]
pub enum CertCutTarget {
    /// Cite an already-proved monomorphic theorem/axiom declaration in [`HolographicEnv`]:
    /// emits 2 rows (`CiteEnv` + `TyAxUse`) instead of an `O(N)` sub-derivation.
    EnvTheorem {
        const_id: u64,
        decl_kind: ZoleanDeclKind,
        env_idx: usize,
    },
    /// Import a verified external `.zolean` hypothesis from `bus_ports[port_idx]` (`R_8 sub = 3`):
    /// emits 1 row (`BusImportHyp`) instead of an `O(N)` sub-derivation.
    BusHyp {
        port_idx: usize,
        schema: u64,
    },
}

/// Registered computational reflection cut rule (`PanZk.ZkLean.ProofCompiler.ReflectionCutTable`).
pub struct CertCutRule {
    /// Fast off-circuit boolean checker inspecting `(witness, goal_expr_idx, goal_expr_hash256)`.
    pub fast_check: Box<dyn Fn(&ZoleanWitness, u32, [u64; 4]) -> bool + Send + Sync>,
    /// Authenticated constant-size certificate replacement in `ZkLeanSemVm`.
    pub target: CertCutTarget,
}

/// Four-pass private-proof optimizer over [`ZoleanWitness`] preserving the public `book_digest`,
/// 48-byte `env_root`, and 48-byte `goal_expr_hash`.
#[derive(Default)]
pub struct ProofCompiler {
    cert_cuts: Vec<CertCutRule>,
}

#[derive(Clone, Copy)]
struct MiniExprMeta {
    mword: u64,
    expr_hash: [u64; 4],
}

impl ProofCompiler {
    pub fn new() -> Self {
        Self { cert_cuts: Vec::new() }
    }

    /// Register an authenticated computational reflection cut rule (`Pass 4: CertCut`).
    pub fn with_cert_cut(
        mut self,
        fast_check: impl Fn(&ZoleanWitness, u32, [u64; 4]) -> bool + Send + Sync + 'static,
        target: CertCutTarget,
    ) -> Self {
        self.cert_cuts.push(CertCutRule {
            fast_check: Box::new(fast_check),
            target,
        });
        self
    }

    /// Register an authenticated `DRGLINK/BUS/v1` reflective-tactic cut (`R_lrat_rup`,
    /// `R_farkas_lia`, `R_pac_grobner`, or `R_cc_node`, matching
    /// `PanZk.ZkLean.AgileVerifierShards.reflectiveCutTable_of_tactic`): replaces any closed
    /// `cls == 1` (`[] ⊢ pf : Q`) derivation whose 256-bit `expr_hash` matches `goal_hash256`
    /// with a single `R_8 sub = 3` (`BusImportHyp`) citation of `bus_ports[port_idx]`.
    pub fn with_reflective_tactic_cut(
        self,
        goal_hash256: [u64; 4],
        port_idx: usize,
    ) -> Self {
        self.with_cert_cut(
            move |_wit, _q_expr, q_hash| q_hash == goal_hash256,
            CertCutTarget::BusHyp {
                port_idx,
                schema: ZOLEAN_PROP_BUS_SCHEMA,
            },
        )
    }

    /// Share and prune a [`ZoleanWitness`] using premise citation costs under
    /// the identical universal `zklean_semvm.sembook` `book_digest`.
    pub fn compile(
        &self,
        env: &HolographicEnv,
        wit: &ZoleanWitness,
    ) -> Result<(ZoleanWitness, ProofCompileStats), ZoleanError> {
        self.compile_input(env, std::borrow::Cow::Borrowed(wit))
    }

    /// Keep an owned witness in its original buffers through the start of the compiler passes.
    pub(crate) fn compile_owned(
        &self,
        env: &HolographicEnv,
        wit: ZoleanWitness,
    ) -> Result<(ZoleanWitness, ProofCompileStats), ZoleanError> {
        self.compile_input(env, std::borrow::Cow::Owned(wit))
    }

    fn compile_input(
        &self,
        env: &HolographicEnv,
        wit: std::borrow::Cow<'_, ZoleanWitness>,
    ) -> Result<(ZoleanWitness, ProofCompileStats), ZoleanError> {
        let levels_before = wit.levels.len();
        let exprs_before = wit.exprs.len();
        let facts_before = wit.facts.len();

        if wit.goal_fact_idx >= facts_before {
            return Err(ZoleanError::InvalidWitness("goal_fact_idx out of bounds".into()));
        }
        let mut work = wit.into_owned();
        // Validate the exact slots the passes will index, including context ids
        // and optional premises, before any cut can append a new fact at that id.
        for fact in &mut work.facts {
            let mut valid = true;
            remap_fact_premise_refs(fact, |p| {
                valid &= p < facts_before;
                p
            });
            if !valid {
                return Err(ZoleanError::InvalidWitness("fact premise out of bounds".into()));
            }
        }
        let mut scaffolding_elims = 0usize;
        let mut cert_cuts_applied = 0usize;
        let mut prop_dag_merges = 0usize;

        // ----------------------------------------------------------------------------------------
        // Step 1: Structural hash-consing of `levels` and `exprs`
        // ----------------------------------------------------------------------------------------
        let mut expr_ids = hash_cons_levels_and_exprs(&mut work);

        // ----------------------------------------------------------------------------------------
        // Step 2 (Pass 4): `CertCut` computational reflection (`R_14: NatArith` + `CertCutRule`s)
        // ----------------------------------------------------------------------------------------
        // Hash-consing has fixed all existing IDs. Cuts and Prop rewriting
        // only append nodes until pruning, so hash each node at most once.
        let mut meta = CompilerMeta::default();
        extend_meta(&mut meta, &work.levels, &work.exprs)?;
        cert_cuts_applied += self.apply_cert_cuts(env, &mut work, &meta.exprs, &mut expr_ids)?;

        // ----------------------------------------------------------------------------------------
        // Step 3 (Pass 1): Eliminate reflexive `TyConv`, `Trans`, `Symm(Symm)`, `CongApp(Refl, Refl)`
        // ----------------------------------------------------------------------------------------
        scaffolding_elims += eliminate_fact_scaffolding(&mut work);

        // ----------------------------------------------------------------------------------------
        // Step 4 (Pass 2): quotient Prop derivations and exact duplicates.
        // Stop at a fixed point or when the four-round optimization budget is exhausted.
        // ----------------------------------------------------------------------------------------
        for _ in 0..4 {
            extend_meta(&mut meta, &work.levels, &work.exprs)?;
            let progress = quotient_prop_and_duplicate_facts(&mut work, &meta.exprs, &mut expr_ids);
            if !progress.changed() {
                break;
            }
            prop_dag_merges += progress.total();
            scaffolding_elims += eliminate_fact_scaffolding(&mut work);
        }

        // ----------------------------------------------------------------------------------------
        // Step 5: Backward reachability pruning across `facts`, `exprs`, and `levels`
        // ----------------------------------------------------------------------------------------
        drop(expr_ids);
        drop(meta);
        prune_unreachable_dag(&mut work)?;

        let stats = ProofCompileStats {
            levels_before,
            levels_after: work.levels.len(),
            exprs_before,
            exprs_after: work.exprs.len(),
            facts_before,
            facts_after: work.facts.len(),
            scaffolding_elims,
            prop_dag_merges,
            cert_cuts_applied,
        };
        Ok((work, stats))
    }

    fn apply_cert_cuts(
        &self,
        env: &HolographicEnv,
        wit: &mut ZoleanWitness,
        expr_meta: &[MiniExprMeta],
        expr_ids: &mut ExprIds,
    ) -> Result<usize, ZoleanError> {
        let mut cuts = 0usize;

        // 4A. Built-in `R_14: NatArith` reflection for `DefEq` (`cls == 0`) facts proving
        // `Nat.add (LitNat a) (LitNat b) ≡ LitNat (a + b) : Nat` or `Nat.mul` when `nat_env_idx` is active!
        if let Some((_, nat_cfg)) = wit.nat_env_idx {
            let nat_id = nat_cfg[0];
            let add_id = nat_cfg[3];
            let mul_id = nat_cfg[4];
            let typings = Typings::new(&wit.facts);
            for fi in 0..wit.facts.len() {
                let f = &wit.facts[fi];
                if f.cls != 0 || matches!(f.rule, ZoleanFactRule::NatArith { .. }) {
                    continue;
                }
                let is_nat_ty = matches!(
                    wit.exprs.get(f.c_field as usize),
                    Some(ZoleanExprKind::Const { const_id, ulst, .. })
                        if *const_id == nat_id
                            && matches!(wit.levels.get(*ulst as usize), Some(ZoleanLevelKind::ListNil))
                );
                if !is_nat_ty {
                    continue;
                }
                if let Some((is_mul, ok)) =
                    match_nat_arith_eq(&wit.levels, &wit.exprs, add_id, mul_id, f.a_expr, f.b_expr)
                {
                    if ok {
                        let Some(t) = typings.left_side(f, fi) else { continue };
                        wit.facts[fi].rule = ZoleanFactRule::NatArith { is_mul, lhs_ty: Some(t) };
                        cuts += 1;
                    }
                }
            }
        }

        // 4B. Registered `CertCutRule`s on closed `cls == 1` (`EMPTY_CTX_SENTINEL ⊢ pf : Q`) facts:
        if self.cert_cuts.is_empty() {
            return Ok(cuts);
        }

        let nil_ulst = intern_level(&mut wit.levels, ZoleanLevelKind::ListNil);
        let orig_len = wit.facts.len();
        let mut emitted_cuts: BTreeMap<u32, usize> = BTreeMap::new();
        for fi in 0..orig_len {
            if wit.facts[fi].cls != 1 || wit.facts[fi].g_ctx != EMPTY_CTX_SENTINEL {
                continue;
            }
            if matches!(
                wit.facts[fi].rule,
                ZoleanFactRule::BusImportHyp { .. }
                    | ZoleanFactRule::EqStruct { sub: 6, .. }
            ) {
                continue;
            }
            let q_expr = wit.facts[fi].b_expr;
            if let Some(&cut_fact_idx) = emitted_cuts.get(&q_expr) {
                if wit.goal_fact_idx == fi && wit.reflect.is_none() {
                    wit.goal_fact_idx = cut_fact_idx;
                }
                continue;
            }
            let q_hash = expr_meta.get(q_expr as usize)
                .ok_or_else(|| ZoleanError::InvalidWitness("cut goal expression out of bounds".into()))?
                .expr_hash;
            let mut matched_target: Option<CertCutTarget> = None;
            for rule in &self.cert_cuts {
                if (rule.fast_check)(wit, q_expr, q_hash) {
                    matched_target = Some(rule.target.clone());
                    break;
                }
            }
            let Some(target) = matched_target else {
                continue;
            };
            let cut_fact_idx = match target {
                CertCutTarget::EnvTheorem { const_id, decl_kind, env_idx } => {
                    let expected = ZoleanEnvEntry::DeclTyping {
                        const_id, num_us: 0, decl_kind, raw_hash: q_hash,
                    };
                    if env.entries.get(env_idx) != Some(&expected) {
                        return Err(ZoleanError::InvalidWitness("certificate cut does not match environment declaration".into()));
                    }
                    let c_expr = intern_expr(
                        &mut wit.exprs,
                        expr_ids,
                        ZoleanExprKind::Const {
                            const_id,
                            ulst: nil_ulst,
                            is_ctor_nf: false,
                            ctor_env_idx: None,
                        },
                    );
                    let cite_idx = wit.facts.len();
                    wit.facts.push(ZoleanFactStep {
                        rank: 1,
                        cls: 8,
                        n3_or_cut: 0,
                        op_tag: 0,
                        g_ctx: EMPTY_CTX_SENTINEL,
                        c_field: 0,
                        a_expr: c_expr,
                        b_expr: q_expr,
                        f3_lo: 0,
                        f3_hi: 0,
                        force_cut: false,
                        rule: ZoleanFactRule::CiteEnv {
                            sub: 0,
                            decl_kind,
                            env_idx,
                            raw_hash: q_hash,
                            poly_prem: None,
                        },
                    });
                    let use_idx = wit.facts.len();
                    wit.facts.push(ZoleanFactStep {
                        rank: 2,
                        cls: 1,
                        n3_or_cut: 0,
                        op_tag: 0,
                        g_ctx: EMPTY_CTX_SENTINEL,
                        c_field: 0,
                        a_expr: c_expr,
                        b_expr: q_expr,
                        f3_lo: 0,
                        f3_hi: 0,
                        force_cut: false,
                        rule: ZoleanFactRule::EqStruct {
                            sub: 6,
                            p1: Some(cite_idx),
                            p2: None,
                        },
                    });
                    use_idx
                }
                CertCutTarget::BusHyp { port_idx, schema } => {
                    let port = wit.bus_ports.get(port_idx)
                        .ok_or_else(|| ZoleanError::InvalidWitness("certificate cut port out of bounds".into()))?;
                    if port.direction != BusPortDir::ImportHyp || port.schema != schema
                        || schema >> 48 != 0 || port.payload_words != q_hash {
                        return Err(ZoleanError::InvalidWitness("certificate cut does not match import".into()));
                    }
                    let h_expr = intern_expr(
                        &mut wit.exprs,
                        expr_ids,
                        ZoleanExprKind::Fvar(u64::from(IMPORT_FVAR_BASE) + port_idx as u64),
                    );
                    let use_idx = wit.facts.len();
                    wit.facts.push(ZoleanFactStep {
                        rank: 1,
                        cls: 1,
                        n3_or_cut: 0,
                        op_tag: 0,
                        g_ctx: EMPTY_CTX_SENTINEL,
                        c_field: 0,
                        a_expr: h_expr,
                        b_expr: q_expr,
                        f3_lo: 0,
                        f3_hi: 0,
                        force_cut: false,
                        rule: ZoleanFactRule::BusImportHyp { port_idx, schema },
                    });
                    use_idx
                }
            };
            emitted_cuts.insert(q_expr, cut_fact_idx);
            if wit.goal_fact_idx == fi && wit.reflect.is_none() {
                wit.goal_fact_idx = cut_fact_idx;
            }
            cuts += 1;
        }
        Ok(cuts)
    }
}

fn intern_level(levels: &mut Vec<ZoleanLevelKind>, k: ZoleanLevelKind) -> u32 {
    if let Some(pos) = levels.iter().position(|x| *x == k) {
        pos as u32
    } else {
        let id = levels.len() as u32;
        levels.push(k);
        id
    }
}

type ExprIds = HashMap<ZoleanExprKind, u32>;

fn index_exprs(exprs: &[ZoleanExprKind]) -> ExprIds {
    let mut ids = ExprIds::with_capacity(exprs.len());
    for (i, &k) in exprs.iter().enumerate() {
        ids.entry(k).or_insert(i as u32);
    }
    ids
}

fn intern_expr(exprs: &mut Vec<ZoleanExprKind>, ids: &mut ExprIds, k: ZoleanExprKind) -> u32 {
    *ids.entry(k).or_insert_with(|| {
        let id = exprs.len() as u32;
        exprs.push(k);
        id
    })
}

fn level_key(k: ZoleanLevelKind) -> (u8, u64, u64) {
    match k {
        ZoleanLevelKind::Zero => (0, 0, 0),
        ZoleanLevelKind::Succ(u) => (1, u as u64, 0),
        ZoleanLevelKind::Max(a, b) => (2, a as u64, b as u64),
        ZoleanLevelKind::Imax(a, b) => (3, a as u64, b as u64),
        ZoleanLevelKind::Param(p) => (4, p as u64, 0),
        ZoleanLevelKind::ListNil => (5, 0, 0),
        ZoleanLevelKind::ListCons(h, t) => (6, h as u64, t as u64),
    }
}

/// Bottom-up structural hash-consing of `wit.levels` and `wit.exprs`, remapping all handles.
fn hash_cons_levels_and_exprs(wit: &mut ZoleanWitness) -> ExprIds {
    let mut new_levels: Vec<ZoleanLevelKind> = Vec::with_capacity(wit.levels.len());
    let mut lvl_memo: BTreeMap<(u8, u64, u64), u32> = BTreeMap::new();
    let mut l_map: Vec<u32> = vec![0; wit.levels.len()];
    for (i, &lk) in wit.levels.iter().enumerate() {
        let mapped = match lk {
            ZoleanLevelKind::Zero => ZoleanLevelKind::Zero,
            ZoleanLevelKind::Succ(u) => ZoleanLevelKind::Succ(l_map[u as usize]),
            ZoleanLevelKind::Max(a, b) => {
                ZoleanLevelKind::Max(l_map[a as usize], l_map[b as usize])
            }
            ZoleanLevelKind::Imax(a, b) => {
                ZoleanLevelKind::Imax(l_map[a as usize], l_map[b as usize])
            }
            ZoleanLevelKind::Param(p) => ZoleanLevelKind::Param(p),
            ZoleanLevelKind::ListNil => ZoleanLevelKind::ListNil,
            ZoleanLevelKind::ListCons(h, t) => {
                ZoleanLevelKind::ListCons(l_map[h as usize], l_map[t as usize])
            }
        };
        let key = level_key(mapped);
        let id = *lvl_memo.entry(key).or_insert_with(|| {
            let id = new_levels.len() as u32;
            new_levels.push(mapped);
            id
        });
        l_map[i] = id;
    }
    wit.levels = new_levels;

    let mut new_exprs: Vec<ZoleanExprKind> = Vec::with_capacity(wit.exprs.len());
    let mut expr_memo = ExprIds::with_capacity(wit.exprs.len());
    let mut e_map: Vec<u32> = vec![0; wit.exprs.len()];
    for (i, &ek) in wit.exprs.iter().enumerate() {
        let mapped = match ek {
            ZoleanExprKind::Bvar(v) => ZoleanExprKind::Bvar(v),
            ZoleanExprKind::Fvar(x) => ZoleanExprKind::Fvar(x),
            ZoleanExprKind::Sort(u) => ZoleanExprKind::Sort(l_map[u as usize]),
            ZoleanExprKind::Const { const_id, ulst, is_ctor_nf, ctor_env_idx } => {
                ZoleanExprKind::Const {
                    const_id,
                    ulst: l_map[ulst as usize],
                    is_ctor_nf,
                    ctor_env_idx,
                }
            }
            ZoleanExprKind::App(f, a) => {
                ZoleanExprKind::App(e_map[f as usize], e_map[a as usize])
            }
            ZoleanExprKind::Lam(d, b) => {
                ZoleanExprKind::Lam(e_map[d as usize], e_map[b as usize])
            }
            ZoleanExprKind::ForallE(d, b) => {
                ZoleanExprKind::ForallE(e_map[d as usize], e_map[b as usize])
            }
            ZoleanExprKind::LetE(t, v, b) => {
                ZoleanExprKind::LetE(e_map[t as usize], e_map[v as usize], e_map[b as usize])
            }
            ZoleanExprKind::LitNat(n) => ZoleanExprKind::LitNat(n),
            ZoleanExprKind::Proj { struct_id, field_idx, expr } => ZoleanExprKind::Proj {
                struct_id,
                field_idx,
                expr: e_map[expr as usize],
            },
            ZoleanExprKind::OpaqueSubterm {
                has_fvar,
                has_lparam,
                is_ctor_nf,
                bvar_range,
                fvb,
                expr_hash,
                env_idx,
            } => ZoleanExprKind::OpaqueSubterm {
                has_fvar,
                has_lparam,
                is_ctor_nf,
                bvar_range,
                fvb,
                expr_hash,
                env_idx,
            },
        };
        e_map[i] = intern_expr(&mut new_exprs, &mut expr_memo, mapped);
    }
    wit.exprs = new_exprs;
    remap_witness_expr_and_lvl_handles(wit, &l_map, &e_map);
    expr_memo
}

/// Whether a fact's `c_field` is an expression handle (its type in class 0). In class 4 the argument
/// slot of a lift or an abstraction holds 0.
fn c_is_expr(f: &ZoleanFactStep) -> bool {
    matches!(f.cls, 0 | 4..=6)
}

fn remap_witness_expr_and_lvl_handles(wit: &mut ZoleanWitness, l_map: &[u32], e_map: &[u32]) {
    let me = |idx: u32| -> u32 { e_map.get(idx as usize).copied().unwrap_or(0) };
    let ml = |idx: u32| -> u32 { l_map.get(idx as usize).copied().unwrap_or(0) };

    wit.goal_expr_idx = me(wit.goal_expr_idx);
    for f in &mut wit.facts {
        f.a_expr = me(f.a_expr);
        f.b_expr = me(f.b_expr);
        if c_is_expr(f) {
            f.c_field = me(f.c_field);
        }
        match &mut f.rule {
            ZoleanFactRule::CiteEnvCanon { canon_ulst, .. } => *canon_ulst = ml(*canon_ulst),
            ZoleanFactRule::CongSubstApp { e1, e2, e3, l1, l2, .. } => {
                *e1 = me(*e1);
                if let Some(x) = e2 {
                    *x = me(*x);
                }
                if let Some(x) = e3 {
                    *x = me(*x);
                }
                if let Some(x) = l1 {
                    *x = ml(*x);
                }
                if let Some(x) = l2 {
                    *x = ml(*x);
                }
            }
            ZoleanFactRule::BindIota { step_arg_expr, e1, e2, e3, l_or_e4, imax_lvl, .. } => {
                if let Some(x) = step_arg_expr {
                    *x = me(*x);
                }
                if let Some(x) = e1 {
                    *x = me(*x);
                }
                if let Some(x) = e2 {
                    *x = me(*x);
                }
                if let Some(x) = e3 {
                    *x = me(*x);
                }
                if let Some((idx, is_lvl)) = l_or_e4 {
                    *idx = if *is_lvl { ml(*idx) } else { me(*idx) };
                }
                if let Some(x) = imax_lvl {
                    *x = ml(*x);
                }
            }
            _ => {}
        }
    }
}

fn match_nat_arith_eq(
    levels: &[ZoleanLevelKind],
    exprs: &[ZoleanExprKind],
    add_id: u64,
    mul_id: u64,
    lhs_idx: u32,
    rhs_idx: u32,
) -> Option<(bool, bool)> {
    let ZoleanExprKind::LitNat(expected) = *exprs.get(rhs_idx as usize)? else {
        return None;
    };
    let ZoleanExprKind::App(app1, b_idx) = *exprs.get(lhs_idx as usize)? else {
        return None;
    };
    let ZoleanExprKind::LitNat(b) = *exprs.get(b_idx as usize)? else {
        return None;
    };
    let ZoleanExprKind::App(fn_idx, a_idx) = *exprs.get(app1 as usize)? else {
        return None;
    };
    let ZoleanExprKind::LitNat(a) = *exprs.get(a_idx as usize)? else {
        return None;
    };
    let ZoleanExprKind::Const { const_id, ulst, .. } = *exprs.get(fn_idx as usize)? else {
        return None;
    };
    if !matches!(levels.get(ulst as usize), Some(ZoleanLevelKind::ListNil)) {
        return None;
    }
    if const_id == add_id {
        let sum = a.checked_add(b)?;
        Some((false, sum == expected))
    } else if const_id == mul_id {
        let prod = a.checked_mul(b)?;
        Some((true, prod == expected))
    } else {
        None
    }
}

/// Compute `mword` (including `bvarRange`) and 256-bit `expr_hash` matching `R_6` / `R_7` bit-for-bit.
fn compute_expr_meta(
    levels: &[ZoleanLevelKind],
    exprs: &[ZoleanExprKind],
) -> Result<Vec<MiniExprMeta>, ZoleanError> {
    let mut meta = CompilerMeta::default();
    extend_meta(&mut meta, levels, exprs)?;
    Ok(meta.exprs)
}

#[derive(Default)]
struct CompilerMeta {
    levels: Vec<(u64, u64, [u64; 4])>,
    exprs: Vec<MiniExprMeta>,
}

// Private to a single compilation. The prefix already visited must be unchanged.
fn extend_meta(
    cache: &mut CompilerMeta,
    levels: &[ZoleanLevelKind],
    exprs: &[ZoleanExprKind],
) -> Result<(), ZoleanError> {
    let lvl_info = &mut cache.levels;
    let new_levels = &levels[lvl_info.len()..];
    lvl_info.reserve(new_levels.len());
    for &k in new_levels {
        let item = match k {
            ZoleanLevelKind::Zero => (0, 0, ts12([DOM_LVL_NODE, 0, 0, 0, 0, 0, 0, 0])),
            ZoleanLevelKind::Succ(u) => {
                let (hp, lv, h0) = *lvl_info
                    .get(u as usize)
                    .ok_or_else(|| ZoleanError::InvalidWitness("level succ".into()))?;
                (hp, lv + 1, ts12([DOM_LVL_NODE, 1, h0[0], h0[1], h0[2], h0[3], 0, 0]))
            }
            ZoleanLevelKind::Max(a, b) => {
                let (hp1, lv1, h1) = *lvl_info
                    .get(a as usize)
                    .ok_or_else(|| ZoleanError::InvalidWitness("level max a".into()))?;
                let (hp2, lv2, h2) = *lvl_info
                    .get(b as usize)
                    .ok_or_else(|| ZoleanError::InvalidWitness("level max b".into()))?;
                let p = ts12([h1[0], h1[1], h1[2], h1[3], h2[0], h2[1], h2[2], h2[3]]);
                (hp1 | hp2, lv1.max(lv2), ts12([DOM_LVL_NODE, 2, p[0], p[1], p[2], p[3], 0, 0]))
            }
            ZoleanLevelKind::Imax(a, b) => {
                let (hp1, lv1, h1) = *lvl_info
                    .get(a as usize)
                    .ok_or_else(|| ZoleanError::InvalidWitness("level imax a".into()))?;
                let (hp2, lv2, h2) = *lvl_info
                    .get(b as usize)
                    .ok_or_else(|| ZoleanError::InvalidWitness("level imax b".into()))?;
                let p = ts12([h1[0], h1[1], h1[2], h1[3], h2[0], h2[1], h2[2], h2[3]]);
                let v = if lv2 == 0 && hp2 == 0 { 0 } else { lv1.max(lv2) };
                (hp1 | hp2, v, ts12([DOM_LVL_NODE, 3, p[0], p[1], p[2], p[3], 0, 0]))
            }
            ZoleanLevelKind::Param(p) => {
                (1, p as u64, ts12([DOM_LVL_NODE, 4, p as u64, 0, 0, 0, 0, 0]))
            }
            ZoleanLevelKind::ListNil => (0, 0, ts12([DOM_LVL_NODE, 5, 0, 0, 0, 0, 0, 0])),
            ZoleanLevelKind::ListCons(hd, tl) => {
                let (hp1, _, h1) = *lvl_info
                    .get(hd as usize)
                    .ok_or_else(|| ZoleanError::InvalidWitness("level cons hd".into()))?;
                let (hp2, lv2, h2) = *lvl_info
                    .get(tl as usize)
                    .ok_or_else(|| ZoleanError::InvalidWitness("level cons tl".into()))?;
                let p = ts12([h1[0], h1[1], h1[2], h1[3], h2[0], h2[1], h2[2], h2[3]]);
                (hp1 | hp2, lv2 + 1, ts12([DOM_LVL_NODE, 6, p[0], p[1], p[2], p[3], 0, 0]))
            }
        };
        lvl_info.push(item);
    }

    let out = &mut cache.exprs;
    let new_exprs = &exprs[out.len()..];
    out.reserve(new_exprs.len());
    for &k in new_exprs {
        let meta = match k {
            ZoleanExprKind::Bvar(i) => {
                let mword = (i + 1) << 16;
                let eh = ts12([DOM_EXPR_NODE, mword & 0xFFFF_FFFF, i, 0, 0, 0, 0, 0]);
                MiniExprMeta { mword, expr_hash: eh }
            }
            ZoleanExprKind::Fvar(x) => {
                let mword = 1 | (1 << 8) | ((x + 1) << 32);
                let eh = ts12([DOM_EXPR_NODE, mword & 0xFFFF_FFFF, x, 0, 0, 0, 0, 0]);
                MiniExprMeta { mword, expr_hash: eh }
            }
            ZoleanExprKind::Sort(u) => {
                let (hp, _, lh) = *lvl_info
                    .get(u as usize)
                    .ok_or_else(|| ZoleanError::InvalidWitness("sort lvl".into()))?;
                let mword = 2 | (hp << 9);
                let eh = ts12([
                    DOM_EXPR_NODE,
                    mword & 0xFFFF_FFFF,
                    lh[0],
                    lh[1],
                    lh[2],
                    lh[3],
                    0,
                    0,
                ]);
                MiniExprMeta { mword, expr_hash: eh }
            }
            ZoleanExprKind::Const { const_id, ulst, is_ctor_nf, .. } => {
                let (hp, lv, lh) = *lvl_info
                    .get(ulst as usize)
                    .ok_or_else(|| ZoleanError::InvalidWitness("const ulst".into()))?;
                let mword = 3 | (hp << 9) | (u64::from(is_ctor_nf) << 10);
                let eh = ts12([
                    DOM_EXPR_NODE,
                    mword & 0xFFFF_FFFF,
                    const_id,
                    lv,
                    lh[0],
                    lh[1],
                    lh[2],
                    lh[3],
                ]);
                MiniExprMeta { mword, expr_hash: eh }
            }
            ZoleanExprKind::LitNat(n) => {
                let mword = 8u64;
                let eh = ts12([DOM_EXPR_NODE, mword, n, 0, 0, 0, 0, 0]);
                MiniExprMeta { mword, expr_hash: eh }
            }
            ZoleanExprKind::OpaqueSubterm {
                has_fvar,
                has_lparam,
                is_ctor_nf,
                bvar_range,
                fvb,
                expr_hash,
                ..
            } => {
                let mword = 10
                    | (u64::from(has_fvar) << 8)
                    | (u64::from(has_lparam) << 9)
                    | (u64::from(is_ctor_nf) << 10)
                    | ((bvar_range as u64) << 16)
                    | ((fvb as u64) << 32);
                MiniExprMeta { mword, expr_hash }
            }
            ZoleanExprKind::App(f, a)
            | ZoleanExprKind::Lam(f, a)
            | ZoleanExprKind::ForallE(f, a) => {
                let etag = match k {
                    ZoleanExprKind::App(..) => 4u64,
                    ZoleanExprKind::Lam(..) => 5u64,
                    _ => 6u64,
                };
                let c1 = *out
                    .get(f as usize)
                    .ok_or_else(|| ZoleanError::InvalidWitness("expr child 1".into()))?;
                let c2 = *out
                    .get(a as usize)
                    .ok_or_else(|| ZoleanError::InvalidWitness("expr child 2".into()))?;
                let r1 = (c1.mword >> 16) & 0xFFFF;
                let r2 = (c2.mword >> 16) & 0xFFFF;
                let rng = if etag == 4 { r1.max(r2) } else { r1.max(r2.saturating_sub(1)) };
                let fvb = (c1.mword >> 32).max(c2.mword >> 32);
                let fv = ((c1.mword >> 8) & 1) | ((c2.mword >> 8) & 1);
                let lp = ((c1.mword >> 9) & 1) | ((c2.mword >> 9) & 1);
                let nf = if etag == 4 {
                    ((c1.mword >> 10) & 1) & ((c2.mword >> 10) & 1)
                } else {
                    0
                };
                let mword =
                    etag | (fv << 8) | (lp << 9) | (nf << 10) | (rng << 16) | (fvb << 32);
                let p12 = ts12([
                    c1.expr_hash[0],
                    c1.expr_hash[1],
                    c1.expr_hash[2],
                    c1.expr_hash[3],
                    c2.expr_hash[0],
                    c2.expr_hash[1],
                    c2.expr_hash[2],
                    c2.expr_hash[3],
                ]);
                let eh =
                    ts12([DOM_EXPR_NODE, mword & 0xFFFF_FFFF, p12[0], p12[1], p12[2], p12[3], 0, 0]);
                MiniExprMeta { mword, expr_hash: eh }
            }
            ZoleanExprKind::LetE(t, v, b) => {
                let c1 = *out
                    .get(t as usize)
                    .ok_or_else(|| ZoleanError::InvalidWitness("let t".into()))?;
                let c2 = *out
                    .get(v as usize)
                    .ok_or_else(|| ZoleanError::InvalidWitness("let v".into()))?;
                let c3 = *out
                    .get(b as usize)
                    .ok_or_else(|| ZoleanError::InvalidWitness("let b".into()))?;
                let rng = ((c1.mword >> 16) & 0xFFFF)
                    .max((c2.mword >> 16) & 0xFFFF)
                    .max(((c3.mword >> 16) & 0xFFFF).saturating_sub(1));
                let fvb = (c1.mword >> 32).max(c2.mword >> 32).max(c3.mword >> 32);
                let fv = ((c1.mword >> 8) & 1) | ((c2.mword >> 8) & 1) | ((c3.mword >> 8) & 1);
                let lp = ((c1.mword >> 9) & 1) | ((c2.mword >> 9) & 1) | ((c3.mword >> 9) & 1);
                let mword = 7 | (fv << 8) | (lp << 9) | (rng << 16) | (fvb << 32);
                let p12 = ts12([
                    c1.expr_hash[0],
                    c1.expr_hash[1],
                    c1.expr_hash[2],
                    c1.expr_hash[3],
                    c2.expr_hash[0],
                    c2.expr_hash[1],
                    c2.expr_hash[2],
                    c2.expr_hash[3],
                ]);
                let p123 = ts12([
                    p12[0],
                    p12[1],
                    p12[2],
                    p12[3],
                    c3.expr_hash[0],
                    c3.expr_hash[1],
                    c3.expr_hash[2],
                    c3.expr_hash[3],
                ]);
                let eh = ts12([
                    DOM_EXPR_NODE,
                    mword & 0xFFFF_FFFF,
                    p123[0],
                    p123[1],
                    p123[2],
                    p123[3],
                    0,
                    0,
                ]);
                MiniExprMeta { mword, expr_hash: eh }
            }
            ZoleanExprKind::Proj { struct_id, field_idx, expr } => {
                let c1 = *out
                    .get(expr as usize)
                    .ok_or_else(|| ZoleanError::InvalidWitness("proj expr".into()))?;
                let fv = (c1.mword >> 8) & 1;
                let lp = (c1.mword >> 9) & 1;
                let rng = (c1.mword >> 16) & 0xFFFF;
                let fvb = c1.mword >> 32;
                let mword = 9 | (fv << 8) | (lp << 9) | (rng << 16) | (fvb << 32);
                let eh = ts12([
                    DOM_EXPR_NODE,
                    mword & 0xFFFF_FFFF,
                    struct_id,
                    field_idx,
                    c1.expr_hash[0],
                    c1.expr_hash[1],
                    c1.expr_hash[2],
                    c1.expr_hash[3],
                ]);
                MiniExprMeta { mword, expr_hash: eh }
            }
        };
        out.push(meta);
    }
    Ok(())
}

/// The context of a fact, then its premises.
fn fact_premises(f: &ZoleanFactStep) -> impl Iterator<Item = usize> + use<> {
    let ctx = (f.g_ctx != EMPTY_CTX_SENTINEL).then_some(f.g_ctx as usize);
    ctx.into_iter().chain(f.referenced_premises())
}

/// Typing facts `g ⊢ e : A` by `(g, e, A)`, for rules that take a typing of a conversion's left side.
struct Typings {
    cheapest: BTreeMap<(u32, u32, u32), usize>,
    costs: Vec<usize>,
}

impl Typings {
    fn new(facts: &[ZoleanFactStep]) -> Self {
        let costs = compute_fact_subdag_costs(facts);
        let mut cheapest: BTreeMap<(u32, u32, u32), usize> = BTreeMap::new();
        for (i, f) in facts.iter().enumerate().filter(|(_, f)| f.cls == 1) {
            let best = cheapest.entry((f.g_ctx, f.a_expr, f.b_expr)).or_insert(i);
            if costs[i] < costs[*best] {
                *best = i;
            }
        }
        Self { cheapest, costs }
    }

    /// A fact `g ⊢ a : c` for the conversion `f = facts[i]`, `g ⊢ a ≡ b : c`. It costs strictly less
    /// than `f`, so it does not depend on `f`, and rewriting any number of conversions onto such
    /// facts makes no cycle.
    fn left_side(&self, f: &ZoleanFactStep, i: usize) -> Option<usize> {
        let t = *self.cheapest.get(&(f.g_ctx, f.a_expr, f.c_field))?;
        (self.costs[t] < self.costs[i]).then_some(t)
    }
}

/// Replace the context and every premise of `f` by its image.
pub(crate) fn remap_fact_premise_refs(f: &mut ZoleanFactStep, mut resolve: impl FnMut(usize) -> usize) {
    if f.g_ctx != EMPTY_CTX_SENTINEL {
        f.g_ctx = resolve(f.g_ctx as usize) as u32;
    }
    match &mut f.rule {
        ZoleanFactRule::CiteEnv { poly_prem, .. } => {
            if let Some(p) = poly_prem {
                *p = resolve(*p);
            }
        }
        ZoleanFactRule::CiteEnvCanon { .. }
        | ZoleanFactRule::BusImportHyp { .. }
        | ZoleanFactRule::CtxNil => {}
        ZoleanFactRule::CtxDecl { parent_fact } => *parent_fact = resolve(*parent_fact),
        ZoleanFactRule::MemHere { ctx_fact } => *ctx_fact = resolve(*ctx_fact),
        ZoleanFactRule::MemThere { ctx_fact, prev_mem } => {
            *ctx_fact = resolve(*ctx_fact);
            *prev_mem = resolve(*prev_mem);
        }
        ZoleanFactRule::EqStruct { p1, p2, .. } => {
            if let Some(p) = p1 {
                *p = resolve(*p);
            }
            if let Some(p) = p2 {
                *p = resolve(*p);
            }
        }
        ZoleanFactRule::CongSubstApp { p1, p2, p3, .. } => {
            if let Some(p) = p1 {
                *p = resolve(*p);
            }
            if let Some(p) = p2 {
                *p = resolve(*p);
            }
            if let Some(p) = p3 {
                *p = resolve(*p);
            }
        }
        ZoleanFactRule::BindIota { prems, .. } => {
            for slot in prems.iter_mut() {
                if let Some(p) = slot {
                    *p = resolve(*p);
                }
            }
        }
        ZoleanFactRule::NatArith { lhs_ty, .. } => {
            if let Some(p) = lhs_ty {
                *p = resolve(*p);
            }
        }
    }
}

/// Pass 1 over `ZoleanFactStep`: eliminate reflexive `TyConv`, `Trans(Refl, x)`, `Trans(x, Refl)`,
/// `Symm(Refl)`, `Symm(Symm(x))`, and collapse any reflexive `DefEq` (`cls == 0, a_expr == b_expr`)
/// whose term has a cheaper typing row to `Refl` (`R_9 sub = 0`) over that row. A fact is replaced
/// only by one of the same statement, the type of a conversion included.
fn eliminate_fact_scaffolding(wit: &mut ZoleanWitness) -> usize {
    let nf = wit.facts.len();
    let mut redirect: Vec<usize> = (0..nf).collect();
    let resolve = |redirect: &[usize], mut idx: usize| -> usize {
        let mut hops = 0;
        while redirect[idx] != idx && hops < nf {
            idx = redirect[idx];
            hops += 1;
        }
        idx
    };
    let mut elims = 0usize;
    let typings = Typings::new(&wit.facts);

    for i in 0..nf {
        // Rewrite premises through `redirect` first:
        remap_fact_premise_refs(&mut wit.facts[i], |p| resolve(&redirect, p));

        // 1. Any `DefEq` (`cls == 0`) with `a_expr == b_expr` that isn't already `Refl` collapses to `Refl`!
        if wit.facts[i].cls == 0
            && wit.facts[i].a_expr == wit.facts[i].b_expr
            && !matches!(wit.facts[i].rule, ZoleanFactRule::EqStruct { sub: 0, .. })
        {
            if let Some(t) = typings.left_side(&wit.facts[i], i) {
                let t = resolve(&redirect, t);
                wit.facts[i].rule = ZoleanFactRule::EqStruct { sub: 0, p1: Some(t), p2: None };
                elims += 1;
                continue;
            }
        }

        // 2. Algebraic shortcuts on `R_9: EqStruct`:
        match wit.facts[i].rule.clone() {
            // `Symm(Symm(x)) -> x`:
            ZoleanFactRule::EqStruct { sub: 1, p1: Some(p1), .. } => {
                let p1 = resolve(&redirect, p1);
                if wit.facts[p1].g_ctx == wit.facts[i].g_ctx {
                    if let ZoleanFactRule::EqStruct { sub: 1, p1: Some(inner), .. } =
                        wit.facts[p1].rule
                    {
                        let inner = resolve(&redirect, inner);
                        if wit.facts[inner].cls == 0
                            && wit.facts[inner].c_field == wit.facts[i].c_field
                            && wit.facts[inner].g_ctx == wit.facts[i].g_ctx
                            && wit.facts[inner].a_expr == wit.facts[i].a_expr
                            && wit.facts[inner].b_expr == wit.facts[i].b_expr
                        {
                            redirect[i] = inner;
                            elims += 1;
                        }
                    }
                }
            }
            // `Trans(Refl, p2) -> p2` and `Trans(p1, Refl) -> p1`:
            ZoleanFactRule::EqStruct { sub: 2, p1: Some(p1), p2: Some(p2) } => {
                let p1 = resolve(&redirect, p1);
                let p2 = resolve(&redirect, p2);
                if wit.facts[p1].a_expr == wit.facts[p1].b_expr
                    && wit.facts[p2].c_field == wit.facts[i].c_field
                    && wit.facts[p2].g_ctx == wit.facts[i].g_ctx
                    && wit.facts[p2].a_expr == wit.facts[i].a_expr
                    && wit.facts[p2].b_expr == wit.facts[i].b_expr
                {
                    redirect[i] = p2;
                    elims += 1;
                } else if wit.facts[p2].a_expr == wit.facts[p2].b_expr
                    && wit.facts[p1].c_field == wit.facts[i].c_field
                    && wit.facts[p1].g_ctx == wit.facts[i].g_ctx
                    && wit.facts[p1].a_expr == wit.facts[i].a_expr
                    && wit.facts[p1].b_expr == wit.facts[i].b_expr
                {
                    redirect[i] = p1;
                    elims += 1;
                }
            }
            // Reflexive `TyConv(p1 : (g, e, A), p2 : A ≡ A) -> p1`:
            ZoleanFactRule::EqStruct { sub: 3, p1: Some(p1), .. } => {
                let p1 = resolve(&redirect, p1);
                if wit.facts[p1].cls == 1
                    && wit.facts[p1].g_ctx == wit.facts[i].g_ctx
                    && wit.facts[p1].a_expr == wit.facts[i].a_expr
                    && wit.facts[p1].b_expr == wit.facts[i].b_expr
                {
                    redirect[i] = p1;
                    elims += 1;
                }
            }
            _ => {}
        }
    }

    for i in 0..nf {
        remap_fact_premise_refs(&mut wit.facts[i], |p| resolve(&redirect, p));
    }
    wit.goal_fact_idx = resolve(&redirect, wit.goal_fact_idx);
    elims
}

/// Compute sub-DAG cost of every fact in topological/memoized order. Reductions give dependency
/// chains thousands of facts long, so the walk keeps its own stack.
fn compute_fact_subdag_costs(facts: &[ZoleanFactStep]) -> Vec<usize> {
    let nf = facts.len();
    let mut memo: Vec<Option<usize>> = vec![None; nf];
    let mut open = vec![false; nf];
    let mut stack = Vec::new();
    for root in 0..nf {
        stack.push(root);
        while let Some(&i) = stack.last() {
            if memo[i].is_some() {
                stack.pop();
            } else if !open[i] {
                open[i] = true;
                // A premise that is open here closes a cycle; it counts 1 and is rejected by pruning.
                stack.extend(fact_premises(&facts[i]).filter(|&p| p < nf && memo[p].is_none() && !open[p]));
            } else {
                let total = fact_premises(&facts[i])
                    .filter(|&p| p < nf)
                    .fold(1usize, |acc, p| acc.saturating_add(memo[p].unwrap_or(1)));
                memo[i] = Some(total);
                stack.pop();
            }
        }
    }
    memo.into_iter().map(|c| c.unwrap_or(1)).collect()
}

#[derive(Default)]
struct QuotientProgress {
    redirects: usize,
    rewrites: usize,
    emitted: usize,
}

impl QuotientProgress {
    fn total(&self) -> usize {
        self.redirects + self.rewrites + self.emitted
    }

    fn changed(&self) -> bool {
        self.total() != 0
    }
}

/// Pass 2:
/// 1. Deduplicate identical fact tuples `(cls, n3_or_cut, op_tag, g_ctx, c_field, a_expr, b_expr, f3_lo, f3_hi)`
///    (excluding `cls == 2` `CTX` declaration identity nodes only when distinct, though identical `CTX`
///    tuples `(2, n3, 0, parent, 0, a, b, lo, hi)` ARE identical contexts!) to their minimum-cost representative!
/// 2. Quotient `Prop`-irrelevant `cls == 1` derivations `(g_ctx, pf_1, Q)` and `(g_ctx, pf_2, Q)`
///    whenever `Q` is certified `: Prop` (`Sort(Zero)`), selecting the minimum-cost representative
///    `p_min : Q` and propagating `pf_min` upward through non-dependent `TyApp` (`ModusPonens`),
///    `TyConv`, and `CloseEmptyCtx` proof spines!
fn quotient_prop_and_duplicate_facts(
    wit: &mut ZoleanWitness,
    expr_meta: &[MiniExprMeta],
    expr_ids: &mut ExprIds,
) -> QuotientProgress {
    let nf = wit.facts.len();
    let mut progress = QuotientProgress::default();
    if nf == 0 {
        return progress;
    }
    let costs = compute_fact_subdag_costs(&wit.facts);
    let old_goal = wit.goal_fact_idx;

    // 2A. Keep context identity and the first cheapest derivation of each exact statement.
    let exact_key = |f: &ZoleanFactStep, term: u32| {
        (f.cls, f.n3_or_cut, f.op_tag, f.g_ctx, f.c_field, term, f.b_expr, f.f3_lo, f.f3_hi)
    };
    let mut exact_best = HashMap::with_capacity(nf);
    let mut has_duplicates = false;
    for (i, f) in wit.facts.iter().enumerate() {
        if f.cls != 2 {
            let best = exact_best.entry(exact_key(f, f.a_expr)).or_insert(i);
            has_duplicates |= *best != i;
            if costs[i] < costs[*best] {
                *best = i;
            }
        }
    }
    if has_duplicates {
        let exact_rep: Vec<_> = wit.facts.iter().enumerate().map(|(i, f)| {
            if f.cls == 2 { i } else { exact_best[&exact_key(f, f.a_expr)] }
        }).collect();
        // Duplicates stay in the table until pruning. Only a changed reference is progress.
        for fact in &mut wit.facts {
            remap_fact_premise_refs(fact, |p| {
                progress.redirects += usize::from(exact_rep[p] != p);
                exact_rep[p]
            });
        }
        wit.goal_fact_idx = exact_rep[old_goal];
    }

    // 2B. Identify certified `Prop` expressions (`HasType g_ctx Q (.sort .zero)` — NEVER `Sort(0)` itself!):
    let prop_sorts: BTreeSet<u32> = wit
        .exprs
        .iter()
        .enumerate()
        .filter_map(|(ei, ek)| match *ek {
            ZoleanExprKind::Sort(u)
                if matches!(wit.levels.get(u as usize), Some(ZoleanLevelKind::Zero)) =>
            {
                Some(ei as u32)
            }
            _ => None,
        })
        .collect();

    let mut certified_props: BTreeSet<(u32, u32)> = BTreeSet::new();
    let mut global_props: BTreeSet<u32> = BTreeSet::new();
    for f in &wit.facts {
        if f.cls == 1 && prop_sorts.contains(&f.b_expr) {
            // `f.a_expr` has type `f.b_expr = Sort(0)`, so `f.a_expr` is a certified proposition!
            certified_props.insert((f.g_ctx, f.a_expr));
            if f.g_ctx == EMPTY_CTX_SENTINEL {
                global_props.insert(f.a_expr);
            }
        }
    }
    // Closure under non-dependent implication into `Prop` (`imax u 0 = 0`):
    for (ei, ek) in wit.exprs.iter().enumerate() {
        if let ZoleanExprKind::ForallE(_, body) = *ek {
            let body_closed = ((expr_meta[body as usize].mword >> 16) & 0xFFFF) == 0;
            if body_closed && global_props.contains(&body) {
                global_props.insert(ei as u32);
            }
        }
    }

    let is_cert_prop = |g_ctx: u32, ty_expr: u32| -> bool {
        global_props.contains(&ty_expr) || certified_props.contains(&(g_ctx, ty_expr))
    };

    // Select minimum-cost `cls == 1` representative `p_min : Q` for every certified `(g_ctx, Q : Prop)`:
    let mut costs = if progress.redirects == 0 {
        costs
    } else {
        compute_fact_subdag_costs(&wit.facts)
    };
    let mut prop_best: BTreeMap<(u32, u32), (usize, usize)> = BTreeMap::new();
    for (i, f) in wit.facts.iter().enumerate() {
        if f.cls == 1 && is_cert_prop(f.g_ctx, f.b_expr) {
            let key = (f.g_ctx, f.b_expr);
            let c = costs[i];
            match prop_best.get(&key) {
                None => {
                    prop_best.insert(key, (i, c));
                }
                Some(&(_, best_c)) if c < best_c => {
                    prop_best.insert(key, (i, c));
                }
                _ => {}
            }
        }
    }

    // Copy-on-write bottom-up `Prop` quotienting: never mutate an existing fact's `a_expr` in-place
    // (preserving concrete subterms for any `TyLam` / `TyLet` / dependent `TyApp` / `Op*` consumer);
    // reuse or append the changed statement and propagate it through non-dependent uses.
    let mut nondep_rep: Vec<usize> = (0..nf).collect();
    let map_nondep = |rep_tbl: &[usize], idx: usize| -> usize {
        rep_tbl.get(idx).copied().unwrap_or(idx)
    };
    for i in 0..nf {
        let (term, rule) = match wit.facts[i].rule.clone() {
            ZoleanFactRule::CongSubstApp {
                sub: 6,
                lift_on_inst_eq,
                p1: Some(p1_fn),
                p2: Some(p2_arg),
                p3,
                e2,
                e3,
                l1,
                l2,
                ..
            } => {
                let pi_expr = wit.facts[p1_fn].b_expr;
                let ZoleanExprKind::ForallE(dom_e, body_e) = wit.exprs[pi_expr as usize] else {
                    continue;
                };
                let body_rng = (expr_meta[body_e as usize].mword >> 16) & 0xFFFF;
                if body_rng != 0 || wit.facts[i].b_expr != body_e {
                    continue;
                }
                let p1_cand = map_nondep(&nondep_rep, p1_fn);
                let new_p1 = prop_best
                    .get(&(wit.facts[p1_fn].g_ctx, wit.facts[p1_fn].b_expr))
                    .map_or(p1_cand, |&(rep, bc)| {
                        if bc <= costs[p1_cand] { rep } else { p1_cand }
                    });
                let p2_cand = map_nondep(&nondep_rep, p2_arg);
                let new_p2 = if wit.facts[p2_arg].b_expr == dom_e {
                    prop_best
                        .get(&(wit.facts[p2_arg].g_ctx, dom_e))
                        .map_or(p2_cand, |&(rep, bc)| {
                            if bc <= costs[p2_cand] { rep } else { p2_cand }
                        })
                } else {
                    p2_arg
                };
                if new_p1 == p1_fn && new_p2 == p2_arg && p3.is_none() {
                    continue;
                }
                let fn_term = wit.facts[new_p1].a_expr;
                let arg_term = wit.facts[new_p2].a_expr;
                let new_app_idx =
                    intern_expr(&mut wit.exprs, expr_ids, ZoleanExprKind::App(fn_term, arg_term));
                let new_rule = ZoleanFactRule::CongSubstApp {
                    sub: 6,
                    lift_on_inst_eq,
                    p1: Some(new_p1),
                    p2: Some(new_p2),
                    p3: None,
                    e1: new_app_idx,
                    e2: e2.or(Some(body_e)),
                    e3: e3.or(Some(pi_expr)),
                    l1,
                    l2,
                };
                (new_app_idx, new_rule)
            }
            ZoleanFactRule::EqStruct { sub: 4, p1: Some(p1), p2 } => {
                let p1_cand = map_nondep(&nondep_rep, p1);
                let new_p1 = prop_best
                    .get(&(wit.facts[p1].g_ctx, wit.facts[p1].b_expr))
                    .map_or(p1_cand, |&(rep, bc)| {
                        if bc <= costs[p1_cand] { rep } else { p1_cand }
                    });
                if new_p1 == p1 {
                    continue;
                }
                let p1_term = wit.facts[new_p1].a_expr;
                (p1_term, ZoleanFactRule::EqStruct { sub: 4, p1: Some(new_p1), p2 })
            }
            _ => continue,
        };
        // Charge the same citations as the next round, including a conversion's
        // second premise and the context. Otherwise a copy can look cheaper every round.
        let candidate = ZoleanFactStep { a_expr: term, rule, ..wit.facts[i].clone() };
        let new_cost = fact_premises(&candidate).fold(1usize, |sum, p| sum.saturating_add(costs[p]));
        let key = exact_key(&candidate, term);
        let target = if term == wit.facts[i].a_expr {
            // Both match arms skip unchanged premises above.
            wit.facts[i].rule = candidate.rule;
            costs[i] = new_cost;
            progress.rewrites += 1;
            i
        } else if let Some(&idx) = exact_best.get(&key).filter(|&&idx| costs[idx] <= new_cost) {
            // Reuse even across rounds: the original may still feed a dependent use.
            idx
        } else {
            let idx = wit.facts.len();
            wit.facts.push(candidate);
            costs.push(new_cost);
            exact_best.insert(key, idx);
            progress.emitted += 1;
            idx
        };
        if wit.goal_fact_idx == i && wit.reflect.is_none() {
            wit.goal_fact_idx = target;
        }
        nondep_rep[i] = target;
        let f = &wit.facts[target];
        let key = (f.g_ctx, f.b_expr);
        if is_cert_prop(f.g_ctx, f.b_expr) && prop_best.get(&key).is_none_or(|&(_, bc)| costs[target] < bc) {
            prop_best.insert(key, (target, costs[target]));
        }
    }

    // Redirect `goal_fact_idx` itself if a cheaper closed derivation proves `(EMPTY, goal_expr_idx)`:
    let gf = wit.goal_fact_idx;
    if wit.reflect.is_none()
        && wit.facts[gf].cls == 1
        && wit.facts[gf].g_ctx == EMPTY_CTX_SENTINEL
    {
        if let Some(&(rep, _)) = prop_best.get(&(EMPTY_CTX_SENTINEL, wit.goal_expr_idx)) {
            wit.goal_fact_idx = rep;
        }
    }

    progress.redirects += usize::from(wit.goal_fact_idx != old_goal);
    progress
}

/// Post-order reachable compaction across `facts`, `exprs`, and `levels`:
/// - Emits only facts reachable from `goal_fact_idx` in strict topological order (`prem < me`,
///   `rank = (idx + 1) as u32`), rejecting cycles if any;
/// - Emits only expressions reachable from live facts, `goal_expr_idx`, and `reflect` in strict
///   bottom-up child-before-parent order;
/// - Emits only universe levels reachable from live facts and expressions in strict bottom-up order.
fn prune_unreachable_dag(wit: &mut ZoleanWitness) -> Result<(), ZoleanError> {
    let nf = wit.facts.len();
    if wit.goal_fact_idx >= nf {
        return Err(ZoleanError::InvalidWitness("goal_fact_idx out of bounds".into()));
    }

    // 1. Topological post-order walk over `facts` from `goal_fact_idx`, with its own stack:
    #[derive(Clone, Copy, PartialEq)]
    enum Mark {
        New,
        Open,
        Emitted,
    }
    let mut state_f = vec![Mark::New; nf];
    let mut f_remap = vec![usize::MAX; nf];
    let mut new_facts: Vec<ZoleanFactStep> = Vec::new();
    let mut stack = vec![wit.goal_fact_idx];
    while let Some(&i) = stack.last() {
        match state_f[i] {
            Mark::Emitted => {
                stack.pop();
            }
            Mark::New => {
                state_f[i] = Mark::Open;
                let first = stack.len();
                for p in fact_premises(&wit.facts[i]) {
                    if p >= nf {
                        return Err(ZoleanError::InvalidWitness("fact premise out of bounds".into()));
                    }
                    match state_f[p] {
                        Mark::New => stack.push(p),
                        Mark::Emitted => {}
                        Mark::Open => {
                            return Err(ZoleanError::InvalidWitness(
                                "cyclic fact dependency in ProofCompiler".into(),
                            ));
                        }
                    }
                }
                // The first premise is emitted first.
                stack[first..].reverse();
            }
            Mark::Open => {
                let mut step = wit.facts[i].clone();
                remap_fact_premise_refs(&mut step, |p| f_remap[p]);
                f_remap[i] = new_facts.len();
                step.rank = (new_facts.len() + 1) as u32;
                new_facts.push(step);
                state_f[i] = Mark::Emitted;
                stack.pop();
            }
        }
    }
    let new_goal_fact = f_remap[wit.goal_fact_idx];
    wit.facts = new_facts;
    wit.goal_fact_idx = new_goal_fact;

    // 2. Collect root expression indices referenced by live `facts` and `goal_expr_idx`:
    let ne = wit.exprs.len();
    let mut root_exprs: Vec<u32> = vec![wit.goal_expr_idx];
    for f in &wit.facts {
        root_exprs.push(f.a_expr);
        root_exprs.push(f.b_expr);
        if c_is_expr(f) {
            root_exprs.push(f.c_field);
        }
        match &f.rule {
            ZoleanFactRule::CiteEnv { sub, poly_prem, .. } => {
                if let Some(pp) = *poly_prem {
                    root_exprs.push(wit.facts[pp].a_expr);
                }
                if *sub == 2 {
                    root_exprs.push(f.c_field);
                }
            }
            ZoleanFactRule::CongSubstApp { e1, e2, e3, .. } => {
                root_exprs.push(*e1);
                if let Some(x) = *e2 {
                    root_exprs.push(x);
                }
                if let Some(x) = *e3 {
                    root_exprs.push(x);
                }
            }
            ZoleanFactRule::BindIota { step_arg_expr, e1, e2, e3, l_or_e4, .. } => {
                if let Some(x) = *step_arg_expr {
                    root_exprs.push(x);
                }
                for x in [*e1, *e2, *e3].into_iter().flatten() {
                    root_exprs.push(x);
                }
                if let Some((idx, false)) = *l_or_e4 {
                    root_exprs.push(idx);
                }
            }
            _ => {}
        }
    }

    let mut state_e = vec![0u8; ne];
    let mut e_remap = vec![0u32; ne];
    let mut new_exprs: Vec<ZoleanExprKind> = Vec::new();

    fn emit_expr(
        idx: u32,
        old_exprs: &[ZoleanExprKind],
        state_e: &mut [u8],
        e_remap: &mut [u32],
        new_exprs: &mut Vec<ZoleanExprKind>,
    ) -> Result<u32, ZoleanError> {
        let i = idx as usize;
        if i >= old_exprs.len() {
            return Err(ZoleanError::InvalidWitness("expr handle out of bounds".into()));
        }
        if state_e[i] == 2 {
            return Ok(e_remap[i]);
        }
        if state_e[i] == 1 {
            return Err(ZoleanError::InvalidWitness("cyclic expr DAG".into()));
        }
        state_e[i] = 1;
        let mapped = match old_exprs[i] {
            ZoleanExprKind::App(f, a) => {
                let nf = emit_expr(f, old_exprs, state_e, e_remap, new_exprs)?;
                let na = emit_expr(a, old_exprs, state_e, e_remap, new_exprs)?;
                ZoleanExprKind::App(nf, na)
            }
            ZoleanExprKind::Lam(d, b) => {
                let nd = emit_expr(d, old_exprs, state_e, e_remap, new_exprs)?;
                let nb = emit_expr(b, old_exprs, state_e, e_remap, new_exprs)?;
                ZoleanExprKind::Lam(nd, nb)
            }
            ZoleanExprKind::ForallE(d, b) => {
                let nd = emit_expr(d, old_exprs, state_e, e_remap, new_exprs)?;
                let nb = emit_expr(b, old_exprs, state_e, e_remap, new_exprs)?;
                ZoleanExprKind::ForallE(nd, nb)
            }
            ZoleanExprKind::LetE(t, v, b) => {
                let nt = emit_expr(t, old_exprs, state_e, e_remap, new_exprs)?;
                let nv = emit_expr(v, old_exprs, state_e, e_remap, new_exprs)?;
                let nb = emit_expr(b, old_exprs, state_e, e_remap, new_exprs)?;
                ZoleanExprKind::LetE(nt, nv, nb)
            }
            ZoleanExprKind::Proj { struct_id, field_idx, expr } => {
                let ne = emit_expr(expr, old_exprs, state_e, e_remap, new_exprs)?;
                ZoleanExprKind::Proj { struct_id, field_idx, expr: ne }
            }
            leaf => leaf,
        };
        let new_id = new_exprs.len() as u32;
        new_exprs.push(mapped);
        e_remap[i] = new_id;
        state_e[i] = 2;
        Ok(new_id)
    }

    for r in root_exprs {
        emit_expr(r, &wit.exprs, &mut state_e, &mut e_remap, &mut new_exprs)?;
    }

    // 3. Collect root universe levels referenced by `new_exprs` and live `facts`:
    let nl = wit.levels.len();
    let mut root_lvls: Vec<u32> = Vec::new();
    for ek in &new_exprs {
        match *ek {
            ZoleanExprKind::Sort(u) => root_lvls.push(u),
            ZoleanExprKind::Const { ulst, .. } => root_lvls.push(ulst),
            _ => {}
        }
    }
    for f in &wit.facts {
        match &f.rule {
            ZoleanFactRule::CiteEnvCanon { canon_ulst, .. } => root_lvls.push(*canon_ulst),
            ZoleanFactRule::CongSubstApp { l1, l2, .. } => {
                for x in [*l1, *l2].into_iter().flatten() {
                    root_lvls.push(x);
                }
            }
            ZoleanFactRule::BindIota { l_or_e4, imax_lvl, .. } => {
                if let Some((idx, true)) = *l_or_e4 {
                    root_lvls.push(idx);
                }
                if let Some(x) = *imax_lvl {
                    root_lvls.push(x);
                }
            }
            _ => {}
        }
    }

    let mut state_l = vec![0u8; nl];
    let mut l_remap = vec![0u32; nl];
    let mut new_levels: Vec<ZoleanLevelKind> = Vec::new();

    fn emit_lvl(
        idx: u32,
        old_lvls: &[ZoleanLevelKind],
        state_l: &mut [u8],
        l_remap: &mut [u32],
        new_lvls: &mut Vec<ZoleanLevelKind>,
    ) -> Result<u32, ZoleanError> {
        let i = idx as usize;
        if i >= old_lvls.len() {
            return Err(ZoleanError::InvalidWitness("level handle out of bounds".into()));
        }
        if state_l[i] == 2 {
            return Ok(l_remap[i]);
        }
        if state_l[i] == 1 {
            return Err(ZoleanError::InvalidWitness("cyclic level DAG".into()));
        }
        state_l[i] = 1;
        let mapped = match old_lvls[i] {
            ZoleanLevelKind::Succ(u) => {
                ZoleanLevelKind::Succ(emit_lvl(u, old_lvls, state_l, l_remap, new_lvls)?)
            }
            ZoleanLevelKind::Max(a, b) => {
                let na = emit_lvl(a, old_lvls, state_l, l_remap, new_lvls)?;
                let nb = emit_lvl(b, old_lvls, state_l, l_remap, new_lvls)?;
                ZoleanLevelKind::Max(na, nb)
            }
            ZoleanLevelKind::Imax(a, b) => {
                let na = emit_lvl(a, old_lvls, state_l, l_remap, new_lvls)?;
                let nb = emit_lvl(b, old_lvls, state_l, l_remap, new_lvls)?;
                ZoleanLevelKind::Imax(na, nb)
            }
            ZoleanLevelKind::ListCons(h, t) => {
                let nh = emit_lvl(h, old_lvls, state_l, l_remap, new_lvls)?;
                let nt = emit_lvl(t, old_lvls, state_l, l_remap, new_lvls)?;
                ZoleanLevelKind::ListCons(nh, nt)
            }
            leaf => leaf,
        };
        let new_id = new_lvls.len() as u32;
        new_lvls.push(mapped);
        l_remap[i] = new_id;
        state_l[i] = 2;
        Ok(new_id)
    }

    for l in root_lvls {
        emit_lvl(l, &wit.levels, &mut state_l, &mut l_remap, &mut new_levels)?;
    }
    if new_levels.is_empty() {
        new_levels.push(ZoleanLevelKind::ListNil);
    }

    // Update level handles inside `new_exprs` before installing:
    for ek in &mut new_exprs {
        match ek {
            ZoleanExprKind::Sort(u) => *u = l_remap[*u as usize],
            ZoleanExprKind::Const { ulst, .. } => *ulst = l_remap[*ulst as usize],
            _ => {}
        }
    }
    wit.levels = new_levels;
    wit.exprs = new_exprs;
    remap_witness_expr_and_lvl_handles(wit, &l_remap, &e_remap);
    Ok(())
}

// ================================================================================================
// Half A — Public-Predicate First-Futamura Lowering (`SemDsl`) + One-Time `.zolean` Bridge
// ================================================================================================

/// Public 64-bit packed `UpgradeFloor` policy word matching `PanZk.ZkLean.ProofCompiler.UpgradePolicyPub`:
/// `on_spend: 8 | on_expire: 8 | on_spend_n: 8 | on_expired: 8 | max_batch: 16 | reserved: 16`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UpgradePolicyPubInput {
    pub code: UpgradeCode,
    pub max_batch: u16,
}

impl UpgradePolicyPubInput {
    /// Pack into the canonical 64-bit `arg0` word (`reserved` high 16 bits = `0`).
    pub const fn pack_word(self) -> u64 {
        (self.code.on_spend as u64)
            | ((self.code.on_expire as u64) << 8)
            | ((self.code.on_spend_n as u64) << 16)
            | ((self.code.on_expired as u64) << 24)
            | ((self.max_batch as u64) << 32)
    }
}

/// Zero-knowledge `sem_vm` proof of the specialized First-Futamura `SemDsl` predicate
/// `futamura_upgrade_policy.sembook` (`20` `WordAnd` rows `< 50`, `ZKU1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecializedPolicyZkCert {
    pub book_digest: BinDigest,
    pub statement: SemVmStatement,
    pub proof: SemVmZkProof,
}

impl SpecializedPolicyZkCert {
    /// Execute `futamura_upgrade_policy_program()` natively on `(pub_word, secret_batch)` (`< 50` rows)
    /// and prove satisfaction in hiding zero-knowledge (`ZKU1`).
    pub fn prove_raw_word_zk(
        pub_word: u64,
        secret_batch: u64,
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<(Self, SemExecution), ZoleanError> {
        let prog = futamura_upgrade_policy_program();
        let exec = prog.execute(0, pub_word, secret_batch, 10, [0; 4], Vec::new())?;
        if exec.statement.outcome != SemOutcome::Ok || exec.statement.ret0 != 1 {
            return Err(ZoleanError::ExecutionTrapped(exec.statement.outcome));
        }
        let pf = prog.prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), seed))?;
        Ok((
            Self {
                book_digest: *prog.book_digest(),
                statement: exec.statement.clone(),
                proof: pf,
            },
            exec,
        ))
    }

    pub fn prove_zk(
        input: UpgradePolicyPubInput,
        secret_batch: u64,
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<(Self, SemExecution), ZoleanError> {
        Self::prove_raw_word_zk(input.pack_word(), secret_batch, profile, seed)
    }

    /// Verify this specialized First-Futamura ZK proof against `futamura_upgrade_policy_program()`,
    /// enforcing `book_digest` equality, `SemOutcome::Ok`, and `ret0 == 1`.
    pub fn verify(&self, expected_pub_word: u64, profile: BinZkProfile) -> Result<(), ZoleanError> {
        let prog = futamura_upgrade_policy_program();
        if self.book_digest != *prog.book_digest() {
            return Err(ZoleanError::BookDigestMismatch);
        }
        if self.statement.entry_region != 0
            || self.statement.arg0 != expected_pub_word
            || self.statement.outcome != SemOutcome::Ok
            || self.statement.ret0 != 1
            || self.statement.settled_root != [1, 0, 0, 0]
        {
            return Err(ZoleanError::SemVm(SemVmError::InvalidStatement(
                "specialized First-Futamura statement mismatch".into(),
            )));
        }
        prog.verify(&self.statement, &self.proof, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain))?;
        Ok(())
    }
}

/// Complete verification bundle emitted per instance by [`OneTimeFutamuraBridge::prove_instance`]:
/// * `specialized_zk`: native 20-row `sem_vm` hiding ZK proof of `src_P(pub_i, batch_i) = 1`;
/// * `cert_fast_ok`: a `.zolean` that cites the axiom `FastCheckOk(code_i)` and exports it;
/// * `cert_goal`: the linked hiding `.zolean` certificate of `FloorStatement(code_i)` from the bridge's axioms.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinkedFutamuraBundle {
    pub specialized_zk: SpecializedPolicyZkCert,
    pub cert_fast_ok: ZoleanCert,
    pub cert_goal: ZoleanCert,
}

/// **One-Time `.zolean` First-Futamura Bridge** (`PanZk.ZkLean.ProofCompiler.futamura_modusPonens_zolean_bridge_sound`),
/// a demonstration of the link. Its environment *assumes*, as four axioms, `FastCheckOk c -> FloorStatement c` and
/// `FastCheckOk c` for `NEW_CODE` and `FLOOR_CODE`. The specialized circuit runs beside them and nothing ties
/// `FastCheckOk` to it, so the linked goal is worth those axioms and no more.
/// 1. Cites the assumed implication **once** per code in a reusable hiding [`ZoleanCert`] (`ZKU1`) exporting on
///    `DRGLINK/BUS/v1`;
/// 2. For arbitrarily many dynamic policy instances `(pub_i, secret_batch_i)`, runs & proves the
///    20-row specialized `SemDsl` circuit `futamura_upgrade_policy.sembook` at native word speed and
///    links the assumed `FastCheckOk` via [`ZoleanCert::prove_modus_ponens_link`] into a `.zolean` certificate of the goal.
pub struct OneTimeFutamuraBridge {
    pub env: HolographicEnv,
    pub shared_levels: Vec<ZoleanLevelKind>,
    pub shared_exprs: Vec<ZoleanExprKind>,
    /// Reusable `.zolean` certificates of the assumed implications (`⊢ FastCheckOk(code) -> FloorStatement(code)`).
    pub meta_certs: BTreeMap<UpgradeCode, (ZoleanCert, u32, u32, [u64; 4])>,
    fast_ok_ax_info: BTreeMap<UpgradeCode, (u64, usize, [u64; 4])>,
}

const FAST_CHECK_HEAD_ID: u64 = 80;
const META_IMP_NEW_AX_ID: u64 = 81;
const META_IMP_FLOOR_AX_ID: u64 = 82;
const FAST_OK_NEW_AX_ID: u64 = 83;
const FAST_OK_FLOOR_AX_ID: u64 = 84;

impl OneTimeFutamuraBridge {
    /// Set up the axioms and the **one-time** reusable certificates of the assumed implications
    /// (`⊢ FastCheckOk(code) -> FloorStatement(code)`) in hiding ZK (`ZKU1`).
    pub fn setup_once(profile: BinZkProfile, seed_base: u8) -> Result<Self, ZoleanError> {
        use crate::zolean::{
            UPGRADE_ACT_IDS, UPGRADE_CODE_MK_ID, UPGRADE_FLOOR_HEAD_ID,
        };

        let levels = vec![ZoleanLevelKind::Zero, ZoleanLevelKind::ListNil];
        let mut exprs = vec![
            ZoleanExprKind::Sort(0), // E[0] = Prop
            ZoleanExprKind::Const {
                const_id: UPGRADE_CODE_MK_ID,
                ulst: 1,
                is_ctor_nf: true,
                ctor_env_idx: Some(0),
            }, // E[1] = Code.mk
            ZoleanExprKind::Const {
                const_id: UPGRADE_FLOOR_HEAD_ID,
                ulst: 1,
                is_ctor_nf: false,
                ctor_env_idx: None,
            }, // E[2] = FloorStatement
            ZoleanExprKind::Const {
                const_id: FAST_CHECK_HEAD_ID,
                ulst: 1,
                is_ctor_nf: false,
                ctor_env_idx: None,
            }, // E[3] = FastCheckOk
        ];
        // E[4..9] = Act constructors `0..5`:
        let mut act_exprs = [0u32; 5];
        for (k, &cid) in UPGRADE_ACT_IDS.iter().enumerate() {
            act_exprs[k] = exprs.len() as u32;
            exprs.push(ZoleanExprKind::Const {
                const_id: cid,
                ulst: 1,
                is_ctor_nf: true,
                ctor_env_idx: Some(1 + k),
            });
        }

        let mut ids = index_exprs(&exprs);
        let mut build_code_ast = |exprs: &mut Vec<ZoleanExprKind>, c: UpgradeCode| -> (u32, u32, u32, u32) {
            let s = act_exprs[c.on_spend as usize];
            let e = act_exprs[c.on_expire as usize];
            let n = act_exprs[c.on_spend_n as usize];
            let x = act_exprs[c.on_expired as usize];
            let a1 = intern_expr(exprs, &mut ids, ZoleanExprKind::App(1, s));
            let a2 = intern_expr(exprs, &mut ids, ZoleanExprKind::App(a1, e));
            let a3 = intern_expr(exprs, &mut ids, ZoleanExprKind::App(a2, n));
            let code_e = intern_expr(exprs, &mut ids, ZoleanExprKind::App(a3, x));
            let fast_e = intern_expr(exprs, &mut ids, ZoleanExprKind::App(3, code_e));
            let goal_e = intern_expr(exprs, &mut ids, ZoleanExprKind::App(2, code_e));
            let imp_e = intern_expr(exprs, &mut ids, ZoleanExprKind::ForallE(fast_e, goal_e));
            (code_e, fast_e, goal_e, imp_e)
        };

        let (_, fast_new, goal_new, imp_new) = build_code_ast(&mut exprs, UpgradeCode::NEW_CODE);
        let (_, fast_flr, goal_flr, imp_flr) = build_code_ast(&mut exprs, UpgradeCode::FLOOR_CODE);

        let meta = compute_expr_meta(&levels, &exprs)?;
        let mut env_entries = vec![ZoleanEnvEntry::DeclTyping {
            const_id: UPGRADE_CODE_MK_ID,
            num_us: 0,
            decl_kind: ZoleanDeclKind::Ctor,
            raw_hash: [0; 4],
        }];
        for &cid in &UPGRADE_ACT_IDS {
            env_entries.push(ZoleanEnvEntry::DeclTyping {
                const_id: cid,
                num_us: 0,
                decl_kind: ZoleanDeclKind::Ctor,
                raw_hash: [0; 4],
            });
        }
        // Index 6: assumed, `FastCheckOk NEW_CODE -> FloorStatement NEW_CODE`
        let idx_meta_new = env_entries.len();
        env_entries.push(ZoleanEnvEntry::DeclTyping {
            const_id: META_IMP_NEW_AX_ID,
            num_us: 0,
            decl_kind: ZoleanDeclKind::Axiom,
            raw_hash: meta[imp_new as usize].expr_hash,
        });
        // Index 7: assumed, `FastCheckOk FLOOR_CODE -> FloorStatement FLOOR_CODE`
        let idx_meta_flr = env_entries.len();
        env_entries.push(ZoleanEnvEntry::DeclTyping {
            const_id: META_IMP_FLOOR_AX_ID,
            num_us: 0,
            decl_kind: ZoleanDeclKind::Axiom,
            raw_hash: meta[imp_flr as usize].expr_hash,
        });
        // Index 8: assumed, `FastCheckOk NEW_CODE`
        let idx_fast_new = env_entries.len();
        env_entries.push(ZoleanEnvEntry::DeclTyping {
            const_id: FAST_OK_NEW_AX_ID,
            num_us: 0,
            decl_kind: ZoleanDeclKind::Axiom,
            raw_hash: meta[fast_new as usize].expr_hash,
        });
        // Index 9: assumed, `FastCheckOk FLOOR_CODE`
        let idx_fast_flr = env_entries.len();
        env_entries.push(ZoleanEnvEntry::DeclTyping {
            const_id: FAST_OK_FLOOR_AX_ID,
            num_us: 0,
            decl_kind: ZoleanDeclKind::Axiom,
            raw_hash: meta[fast_flr as usize].expr_hash,
        });

        let env = HolographicEnv::build(env_entries);

        let prove_one_meta = |ax_id: u64,
                              env_idx: usize,
                              imp_e: u32,
                              salt: [u64; 4],
                              seed_tag: u8|
         -> Result<ZoleanCert, ZoleanError> {
            let mut e_loc = exprs.clone();
            let mut local_ids = index_exprs(&e_loc);
            let ax_e = intern_expr(
                &mut e_loc,
                &mut local_ids,
                ZoleanExprKind::Const {
                    const_id: ax_id,
                    ulst: 1,
                    is_ctor_nf: false,
                    ctor_env_idx: None,
                },
            );
            let imp_hash = meta[imp_e as usize].expr_hash;
            let wit = ZoleanWitness {
                levels: levels.clone(),
                exprs: e_loc,
                facts: vec![
                    ZoleanFactStep {
                        rank: 1,
                        cls: 8,
                        n3_or_cut: 0,
                        op_tag: 0,
                        g_ctx: EMPTY_CTX_SENTINEL,
                        c_field: 0,
                        a_expr: ax_e,
                        b_expr: imp_e,
                        f3_lo: 0,
                        f3_hi: 0,
                        force_cut: false,
                        rule: ZoleanFactRule::CiteEnv {
                            sub: 0,
                            decl_kind: ZoleanDeclKind::Axiom,
                            env_idx,
                            raw_hash: imp_hash,
                            poly_prem: None,
                        },
                    },
                    ZoleanFactStep {
                        rank: 2,
                        cls: 1,
                        n3_or_cut: 0,
                        op_tag: 0,
                        g_ctx: EMPTY_CTX_SENTINEL,
                        c_field: 0,
                        a_expr: ax_e,
                        b_expr: imp_e,
                        f3_lo: 0,
                        f3_hi: 0,
                        force_cut: false,
                        rule: ZoleanFactRule::EqStruct { sub: 6, p1: Some(0), p2: None },
                    },
                ],
                goal_fact_idx: 1,
                goal_expr_idx: imp_e,
                bus_ports: vec![ZoleanBusWitness {
                    direction: BusPortDir::Export,
                    schema: ZOLEAN_PROP_BUS_SCHEMA,
                    payload_words: imp_hash,
                    salt,
                }],
                nat_env_idx: None,
                reflect: None,
            };
            ZoleanCert::prove_zklean_zk(&env, &wit, profile, [seed_tag; 32])
        };

        let salt_meta_new = [0xF07A_0001, 0xF07A_0002, 0xF07A_0003, 0xF07A_0004];
        let salt_meta_flr = [0xF07A_1001, 0xF07A_1002, 0xF07A_1003, 0xF07A_1004];
        let cert_meta_new = prove_one_meta(
            META_IMP_NEW_AX_ID,
            idx_meta_new,
            imp_new,
            salt_meta_new,
            seed_base,
        )?;
        let cert_meta_flr = prove_one_meta(
            META_IMP_FLOOR_AX_ID,
            idx_meta_flr,
            imp_flr,
            salt_meta_flr,
            seed_base.wrapping_add(1),
        )?;

        let mut meta_certs = BTreeMap::new();
        meta_certs.insert(UpgradeCode::NEW_CODE, (cert_meta_new, fast_new, goal_new, salt_meta_new));
        meta_certs.insert(
            UpgradeCode::FLOOR_CODE,
            (cert_meta_flr, fast_flr, goal_flr, salt_meta_flr),
        );

        let mut fast_ok_ax_info = BTreeMap::new();
        fast_ok_ax_info.insert(
            UpgradeCode::NEW_CODE,
            (FAST_OK_NEW_AX_ID, idx_fast_new, meta[fast_new as usize].expr_hash),
        );
        fast_ok_ax_info.insert(
            UpgradeCode::FLOOR_CODE,
            (FAST_OK_FLOOR_AX_ID, idx_fast_flr, meta[fast_flr as usize].expr_hash),
        );

        Ok(Self {
            env,
            shared_levels: levels,
            shared_exprs: exprs,
            meta_certs,
            fast_ok_ax_info,
        })
    }

    /// Prove a policy instance `(input, secret_batch)` via the First-Futamura specialized 20-row
    /// `SemDsl` circuit + **reusing** the pre-proved `meta_certs[code]` `.zolean` via
    /// [`ZoleanCert::prove_modus_ponens_link`]!
    pub fn prove_instance(
        &self,
        input: UpgradePolicyPubInput,
        secret_batch: u64,
        salt_hyp: [u64; 4],
        profile: BinZkProfile,
        target: BinTarget,
        seed_tag: u8,
    ) -> Result<(LinkedFutamuraBundle, SemExecution), ZoleanError> {
        // 1. Run & prove the 20-row specialized First-Futamura `SemDsl` book (`ZKU1`)!
        //    Any invalid policy (`DEAD_CODE`, `BAD_CODE`, `max_batch == 0`, `secret_batch == 0`,
        //    `secret_batch > max_batch`) traps right here in 20 rows!
        let (specialized_zk, sem_exec) =
            SpecializedPolicyZkCert::prove_zk(input, secret_batch, profile, [seed_tag; 32])?;

        // 2. Emit compact 2-step `⊢ FastCheckOk(input.code)` `.zolean` exporting on `DRGLINK/BUS/v1`:
        let (cert_meta, fast_e, goal_e, salt_meta) = self
            .meta_certs
            .get(&input.code)
            .ok_or(ZoleanError::UpgradeRefused("code not inhabited by FastCheckOk"))?;
        let &(fast_ax_id, fast_env_idx, fast_hash) = self
            .fast_ok_ax_info
            .get(&input.code)
            .ok_or(ZoleanError::UpgradeRefused("missing FastCheckOk env entry"))?;

        let mut hyp_exprs = self.shared_exprs.clone();
        let mut local_ids = index_exprs(&hyp_exprs);
        let ax_e = intern_expr(
            &mut hyp_exprs,
            &mut local_ids,
            ZoleanExprKind::Const {
                const_id: fast_ax_id,
                ulst: 1,
                is_ctor_nf: false,
                ctor_env_idx: None,
            },
        );
        let hyp_wit = ZoleanWitness {
            levels: self.shared_levels.clone(),
            exprs: hyp_exprs,
            facts: vec![
                ZoleanFactStep {
                    rank: 1,
                    cls: 8,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: 0,
                    a_expr: ax_e,
                    b_expr: *fast_e,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::CiteEnv {
                        sub: 0,
                        decl_kind: ZoleanDeclKind::Axiom,
                        env_idx: fast_env_idx,
                        raw_hash: fast_hash,
                        poly_prem: None,
                    },
                },
                ZoleanFactStep {
                    rank: 2,
                    cls: 1,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: 0,
                    a_expr: ax_e,
                    b_expr: *fast_e,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::EqStruct { sub: 6, p1: Some(0), p2: None },
                },
            ],
            goal_fact_idx: 1,
            goal_expr_idx: *fast_e,
            bus_ports: vec![ZoleanBusWitness {
                direction: BusPortDir::Export,
                schema: ZOLEAN_PROP_BUS_SCHEMA,
                payload_words: fast_hash,
                salt: salt_hyp,
            }],
            nat_env_idx: None,
            reflect: None,
        };
        let cert_fast_ok = ZoleanCert::prove_zklean_zk(
            &self.env,
            &hyp_wit,
            profile,
            [seed_tag.wrapping_add(0x20); 32],
        )?;

        // 3. Link the reusable ONE-TIME `cert_meta` (`⊢ FastCheckOk -> FloorStatement`) with
        //    `cert_fast_ok` (`⊢ FastCheckOk`) via `ZoleanCert::prove_modus_ponens_link`!
        let cert_goal = ZoleanCert::prove_modus_ponens_link(
            &self.env,
            cert_meta,
            &cert_fast_ok,
            self.shared_levels.clone(),
            self.shared_exprs.clone(),
            *fast_e,
            *goal_e,
            *salt_meta,
            salt_hyp,
            profile,
            [seed_tag.wrapping_add(0x40); 32],
        )?;
        let goal_hash = self.shared_expr_hash(*goal_e)?;
        verify_linked_modus_ponens_chain(
            cert_meta,
            &cert_fast_ok,
            &cert_goal,
            &self.env.env_root,
            &goal_hash,
            profile,
            target,
        )?;

        Ok((
            LinkedFutamuraBundle {
                specialized_zk,
                cert_fast_ok,
                cert_goal,
            },
            sem_exec,
        ))
    }

    /// Verify a complete [`LinkedFutamuraBundle`] for `expected_input` against both
    /// `futamura_upgrade_policy.sembook` and `zklean_semvm.sembook` (`DRGLINK/BUS/v1`).
    pub fn verify_bundle(
        &self,
        expected_input: UpgradePolicyPubInput,
        bundle: &LinkedFutamuraBundle,
        profile: BinZkProfile,
        target: BinTarget,
    ) -> Result<BinDigest, ZoleanError> {
        bundle
            .specialized_zk
            .verify(expected_input.pack_word(), profile)?;
        let (cert_meta, _, goal_e, _) = self
            .meta_certs
            .get(&expected_input.code)
            .ok_or(ZoleanError::UpgradeRefused("unregistered UpgradeCode"))?;
        let goal_hash = self.shared_expr_hash(*goal_e)?;
        verify_linked_modus_ponens_chain(
            cert_meta,
            &bundle.cert_fast_ok,
            &bundle.cert_goal,
            &self.env.env_root,
            &goal_hash,
            profile,
            target,
        )?;
        Ok(goal_hash)
    }

    /// The 48-byte hash of row `idx` of this linker's own shared expression table: the goal a
    /// verifier expects, computed without reading any certificate.
    fn shared_expr_hash(&self, idx: u32) -> Result<BinDigest, ZoleanError> {
        ZoleanWitness {
            levels: self.shared_levels.clone(),
            exprs: self.shared_exprs.clone(),
            facts: Vec::new(),
            goal_fact_idx: 0,
            goal_expr_idx: idx,
            bus_ports: Vec::new(),
            nat_env_idx: None,
            reflect: None,
        }
        .compute_goal_hash()
    }
}

/// Format a 48-byte [`BinDigest`] as lowercase hex (matching `zolean_book_digests.txt`).
pub fn digest48_hex(d: &BinDigest) -> String {
    let mut s = String::with_capacity(d.len() * 2);
    for b in d {
        use core::fmt::Write;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

#[cfg(test)]
mod tests {
    use std::time::Instant;

    use super::*;
    use crate::zklean::ZkLeanTables;
    use crate::zolean::{ZoleanProof, upgrade_ctor_set, zklean_semvm_program};

    const UPGRADE_WIT: &str = include_str!("../../panzk-zkvm/artifacts/zklean_upgrade.zlwit");

    /// Build a realistic unoptimized multi-branch + Nat arithmetic + scaffolding `.zolean`
    /// witness proving `And (And Q Q) (And Q Q)` (`Q := EqNat (Nat.add 5 5) 10`).
    fn build_multibranch_unoptimized_witness() -> (HolographicEnv, ZoleanWitness, u32) {
        build_clean_multibranch_witness()
    }

    fn build_clean_multibranch_witness() -> (HolographicEnv, ZoleanWitness, u32) {
        let nat_cfg = [1u64, 2, 3, 4, 5];
        // Include duplicate level entries (`L[3]`, `L[4]`) to exercise level hash-consing + pruning:
        let levels = vec![
            ZoleanLevelKind::Zero,    // L[0] = 0
            ZoleanLevelKind::Succ(0), // L[1] = 1
            ZoleanLevelKind::ListNil, // L[2] = []
            ZoleanLevelKind::Zero,    // L[3] = duplicate 0
            ZoleanLevelKind::ListNil, // L[4] = duplicate []
        ];
        let mut exprs = vec![
            ZoleanExprKind::Sort(0), // E[0] = Prop
            ZoleanExprKind::Sort(1), // E[1] = Type
            ZoleanExprKind::Const {
                const_id: 1,
                ulst: 2,
                is_ctor_nf: false,
                ctor_env_idx: None,
            }, // E[2] = Nat
            ZoleanExprKind::Const {
                const_id: 4,
                ulst: 2,
                is_ctor_nf: false,
                ctor_env_idx: None,
            }, // E[3] = Nat.add
            ZoleanExprKind::LitNat(5),  // E[4] = 5
            ZoleanExprKind::LitNat(10), // E[5] = 10
            ZoleanExprKind::App(3, 4),  // E[6] = Nat.add 5
            ZoleanExprKind::App(6, 4),  // E[7] = Nat.add 5 5
            ZoleanExprKind::Const {
                const_id: 10,
                ulst: 2,
                is_ctor_nf: false,
                ctor_env_idx: None,
            }, // E[8] = EqNat : Nat -> Nat -> Prop
            ZoleanExprKind::App(8, 7),  // E[9] = EqNat (Nat.add 5 5)
            ZoleanExprKind::App(9, 5),  // E[10] = Q := EqNat (Nat.add 5 5) 10
            ZoleanExprKind::App(8, 5),  // E[11] = EqNat 10
            ZoleanExprKind::App(11, 5), // E[12] = Q_ten := EqNat 10 10
            ZoleanExprKind::Const {
                const_id: 11,
                ulst: 2,
                is_ctor_nf: false,
                ctor_env_idx: None,
            }, // E[13] = refl10 : EqNat 10 10
            ZoleanExprKind::Const {
                const_id: 20,
                ulst: 2,
                is_ctor_nf: false,
                ctor_env_idx: None,
            }, // E[14] = And : Prop -> Prop -> Prop
            ZoleanExprKind::App(14, 10), // E[15] = And Q
            ZoleanExprKind::App(15, 10), // E[16] = And Q Q
            ZoleanExprKind::App(14, 16), // E[17] = And (And Q Q)
            ZoleanExprKind::App(17, 16), // E[18] = Goal := And (And Q Q) (And Q Q)
            // Function types:
            ZoleanExprKind::ForallE(2, 2),  // E[19] = Nat -> Nat
            ZoleanExprKind::ForallE(2, 19), // E[20] = Nat -> Nat -> Nat
            ZoleanExprKind::ForallE(2, 0),  // E[21] = Nat -> Prop
            ZoleanExprKind::ForallE(2, 21), // E[22] = Nat -> Nat -> Prop
            ZoleanExprKind::ForallE(0, 0),  // E[23] = Prop -> Prop
            ZoleanExprKind::ForallE(0, 23), // E[24] = Prop -> Prop -> Prop
            ZoleanExprKind::ForallE(10, 16), // E[25] = Q -> And Q Q
            ZoleanExprKind::ForallE(10, 25), // E[26] = Q -> Q -> And Q Q
            ZoleanExprKind::ForallE(16, 18), // E[27] = And Q Q -> Goal
            ZoleanExprKind::ForallE(16, 27), // E[28] = And Q Q -> And Q Q -> Goal
            ZoleanExprKind::Const {
                const_id: 21,
                ulst: 2,
                is_ctor_nf: false,
                ctor_env_idx: None,
            }, // E[29] = and_intro_q : Q -> Q -> And Q Q
            ZoleanExprKind::Const {
                const_id: 22,
                ulst: 2,
                is_ctor_nf: false,
                ctor_env_idx: None,
            }, // E[30] = and_intro_pair : And Q Q -> And Q Q -> Goal
        ];

        // Add 24 dead elaborator scratch expressions + duplicate ASTs (`Sort(L[3])`, unused literals):
        exprs.push(ZoleanExprKind::Sort(3));
        for k in 0..24u64 {
            let lit = exprs.len() as u32;
            exprs.push(ZoleanExprKind::LitNat(500 + k));
            exprs.push(ZoleanExprKind::App(6, lit));
        }

        let meta = compute_expr_meta(&levels, &exprs).unwrap();
        let env = HolographicEnv::build(vec![
            ZoleanEnvEntry::NatConfig {
                nat_id: 1,
                zero_id: 2,
                succ_id: 3,
                add_id: 4,
                mul_id: 5,
            }, // env[0]
            ZoleanEnvEntry::DeclTyping {
                const_id: 4,
                num_us: 0,
                decl_kind: ZoleanDeclKind::Defn,
                raw_hash: meta[20].expr_hash, // `Nat.add : Nat -> Nat -> Nat`
            }, // env[1]
            ZoleanEnvEntry::DeclTyping {
                const_id: 10,
                num_us: 0,
                decl_kind: ZoleanDeclKind::Inductive,
                raw_hash: meta[22].expr_hash, // `EqNat : Nat -> Nat -> Prop`
            }, // env[2]
            ZoleanEnvEntry::DeclTyping {
                const_id: 11,
                num_us: 0,
                decl_kind: ZoleanDeclKind::Axiom,
                raw_hash: meta[12].expr_hash, // `refl10 : EqNat 10 10`
            }, // env[3]
            ZoleanEnvEntry::DeclTyping {
                const_id: 20,
                num_us: 0,
                decl_kind: ZoleanDeclKind::Inductive,
                raw_hash: meta[24].expr_hash, // `And : Prop -> Prop -> Prop`
            }, // env[4]
            ZoleanEnvEntry::DeclTyping {
                const_id: 21,
                num_us: 0,
                decl_kind: ZoleanDeclKind::Axiom,
                raw_hash: meta[26].expr_hash, // `and_intro_q : Q -> Q -> And Q Q`
            }, // env[5]
            ZoleanEnvEntry::DeclTyping {
                const_id: 22,
                num_us: 0,
                decl_kind: ZoleanDeclKind::Axiom,
                raw_hash: meta[28].expr_hash, // `and_intro_pair : And Q Q -> And Q Q -> Goal`
            }, // env[6]
            ZoleanEnvEntry::DeclTyping {
                const_id: 25,
                num_us: 0,
                decl_kind: ZoleanDeclKind::Axiom,
                raw_hash: meta[10].expr_hash, // `fast_q_thm : Q` (authenticated reflection theorem!)
            }, // env[7]
        ]);

        let mut facts: Vec<ZoleanFactStep> = Vec::new();
        let push = |facts: &mut Vec<ZoleanFactStep>, mut f: ZoleanFactStep| -> usize {
            let idx = facts.len();
            f.rank = (idx + 1) as u32;
            facts.push(f);
            idx
        };

        // --- Genuine kernel derivation of `[] ⊢ Q : Prop` (`E[10] : E[0]`) and `[] ⊢ And Q Q : Prop` (`E[16] : E[0]`) ---
        let f_lit5 = push(
            &mut facts,
            ZoleanFactStep {
                rank: 0,
                cls: 1,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: 4,
                b_expr: 2,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::CongSubstApp {
                    sub: 5,
                    lift_on_inst_eq: false,
                    p1: None,
                    p2: None,
                    p3: None,
                    e1: 4,
                    e2: Some(2),
                    e3: None,
                    l1: Some(2),
                    l2: None,
                },
            },
        );
        let f_lit10 = push(
            &mut facts,
            ZoleanFactStep {
                rank: 0,
                cls: 1,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: 5,
                b_expr: 2,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::CongSubstApp {
                    sub: 5,
                    lift_on_inst_eq: false,
                    p1: None,
                    p2: None,
                    p3: None,
                    e1: 5,
                    e2: Some(2),
                    e3: None,
                    l1: Some(2),
                    l2: None,
                },
            },
        );
        let f_c_add = push(
            &mut facts,
            ZoleanFactStep {
                rank: 0,
                cls: 8,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: 3,
                b_expr: 20,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::CiteEnv {
                    sub: 0,
                    decl_kind: ZoleanDeclKind::Defn,
                    env_idx: 1,
                    raw_hash: meta[20].expr_hash,
                    poly_prem: None,
                },
            },
        );
        let f_t_add = push(
            &mut facts,
            ZoleanFactStep {
                rank: 0,
                cls: 1,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: 3,
                b_expr: 20,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::EqStruct { sub: 6, p1: Some(f_c_add), p2: None },
            },
        );
        let f_t_add5 = push(
            &mut facts,
            ZoleanFactStep {
                rank: 0,
                cls: 1,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: 6,
                b_expr: 19,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::CongSubstApp {
                    sub: 6,
                    lift_on_inst_eq: false,
                    p1: Some(f_t_add),
                    p2: Some(f_lit5),
                    p3: None,
                    e1: 6,
                    e2: Some(19),
                    e3: Some(20),
                    l1: None,
                    l2: None,
                },
            },
        );
        let f_t_add55 = push(
            &mut facts,
            ZoleanFactStep {
                rank: 0,
                cls: 1,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: 7,
                b_expr: 2,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::CongSubstApp {
                    sub: 6,
                    lift_on_inst_eq: false,
                    p1: Some(f_t_add5),
                    p2: Some(f_lit5),
                    p3: None,
                    e1: 7,
                    e2: Some(2),
                    e3: Some(19),
                    l1: None,
                    l2: None,
                },
            },
        );
        let f_c_eq = push(
            &mut facts,
            ZoleanFactStep {
                rank: 0,
                cls: 8,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: 8,
                b_expr: 22,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::CiteEnv {
                    sub: 0,
                    decl_kind: ZoleanDeclKind::Inductive,
                    env_idx: 2,
                    raw_hash: meta[22].expr_hash,
                    poly_prem: None,
                },
            },
        );
        let f_t_eq = push(
            &mut facts,
            ZoleanFactStep {
                rank: 0,
                cls: 1,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: 8,
                b_expr: 22,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::EqStruct { sub: 6, p1: Some(f_c_eq), p2: None },
            },
        );
        let f_t_eq_lhs = push(
            &mut facts,
            ZoleanFactStep {
                rank: 0,
                cls: 1,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: 9,
                b_expr: 21,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::CongSubstApp {
                    sub: 6,
                    lift_on_inst_eq: false,
                    p1: Some(f_t_eq),
                    p2: Some(f_t_add55),
                    p3: None,
                    e1: 9,
                    e2: Some(21),
                    e3: Some(22),
                    l1: None,
                    l2: None,
                },
            },
        );
        // `[] ⊢ Q : Prop`!
        let f_q_is_prop = push(
            &mut facts,
            ZoleanFactStep {
                rank: 0,
                cls: 1,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: 10,
                b_expr: 0,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::CongSubstApp {
                    sub: 6,
                    lift_on_inst_eq: false,
                    p1: Some(f_t_eq_lhs),
                    p2: Some(f_lit10),
                    p3: None,
                    e1: 10,
                    e2: Some(0),
                    e3: Some(21),
                    l1: None,
                    l2: None,
                },
            },
        );
        // `[] ⊢ And Q Q : Prop`!
        let f_c_and = push(
            &mut facts,
            ZoleanFactStep {
                rank: 0,
                cls: 8,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: 14,
                b_expr: 24,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::CiteEnv {
                    sub: 0,
                    decl_kind: ZoleanDeclKind::Inductive,
                    env_idx: 4,
                    raw_hash: meta[24].expr_hash,
                    poly_prem: None,
                },
            },
        );
        let f_t_and = push(
            &mut facts,
            ZoleanFactStep {
                rank: 0,
                cls: 1,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: 14,
                b_expr: 24,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::EqStruct { sub: 6, p1: Some(f_c_and), p2: None },
            },
        );
        let f_t_and_q = push(
            &mut facts,
            ZoleanFactStep {
                rank: 0,
                cls: 1,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: 15,
                b_expr: 23,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::CongSubstApp {
                    sub: 6,
                    lift_on_inst_eq: false,
                    p1: Some(f_t_and),
                    p2: Some(f_q_is_prop),
                    p3: None,
                    e1: 15,
                    e2: Some(23),
                    e3: Some(24),
                    l1: None,
                    l2: None,
                },
            },
        );
        let _f_pair_is_prop = push(
            &mut facts,
            ZoleanFactStep {
                rank: 0,
                cls: 1,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: 16,
                b_expr: 0,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::CongSubstApp {
                    sub: 6,
                    lift_on_inst_eq: false,
                    p1: Some(f_t_and_q),
                    p2: Some(f_q_is_prop),
                    p3: None,
                    e1: 16,
                    e2: Some(0),
                    e3: Some(23),
                    l1: None,
                    l2: None,
                },
            },
        );

        // --- 4 separate bloated tactic sub-derivations of `Q := EqNat (Nat.add 5 5) 10` ---
        // Branch `b` (`0..4`) independently cites `refl10 : EqNat 10 10`, proves `10 ≡ Nat.add 5 5`,
        // builds `EqNat 10 10 ≡ EqNat (Nat.add 5 5) 10`, and wraps it in `(3 + 2*b)` redundant
        // `Refl` / `Symm(Symm)` / `Trans` / `TyConv` scaffolding layers!
        let mut branch_facts = Vec::with_capacity(4);
        for b in 0..4usize {
            let f_nat_add = push(
                &mut facts,
                ZoleanFactStep {
                    rank: 0,
                    cls: 0,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: 2,
                    a_expr: 7,
                    b_expr: 5,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::NatArith { is_mul: false, lhs_ty: Some(f_t_add55) },
                },
            );
            let mut f_eq_sym = push(
                &mut facts,
                ZoleanFactStep {
                    rank: 0,
                    cls: 0,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: 2,
                    a_expr: 5,
                    b_expr: 7,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::EqStruct { sub: 1, p1: Some(f_nat_add), p2: None },
                },
            );
            // Add `b + 2` redundant `Symm(Symm)` + `Trans(Refl, _)` conversion scaffolding steps:
            for _ in 0..(b + 2) {
                let s1 = push(
                    &mut facts,
                    ZoleanFactStep {
                        rank: 0,
                        cls: 0,
                        n3_or_cut: 0,
                        op_tag: 0,
                        g_ctx: EMPTY_CTX_SENTINEL,
                        c_field: 2,
                        a_expr: 7,
                        b_expr: 5,
                        f3_lo: 0,
                        f3_hi: 0,
                        force_cut: false,
                        rule: ZoleanFactRule::EqStruct { sub: 1, p1: Some(f_eq_sym), p2: None },
                    },
                );
                let s2 = push(
                    &mut facts,
                    ZoleanFactStep {
                        rank: 0,
                        cls: 0,
                        n3_or_cut: 0,
                        op_tag: 0,
                        g_ctx: EMPTY_CTX_SENTINEL,
                        c_field: 2,
                        a_expr: 5,
                        b_expr: 7,
                        f3_lo: 0,
                        f3_hi: 0,
                        force_cut: false,
                        rule: ZoleanFactRule::EqStruct { sub: 1, p1: Some(s1), p2: None },
                    },
                );
                let r5 = push(
                    &mut facts,
                    ZoleanFactStep {
                        rank: 0,
                        cls: 0,
                        n3_or_cut: 0,
                        op_tag: 0,
                        g_ctx: EMPTY_CTX_SENTINEL,
                        c_field: 2,
                        a_expr: 5,
                        b_expr: 5,
                        f3_lo: 0,
                        f3_hi: 0,
                        force_cut: false,
                        rule: ZoleanFactRule::EqStruct { sub: 0, p1: Some(f_lit10), p2: None },
                    },
                );
                f_eq_sym = push(
                    &mut facts,
                    ZoleanFactStep {
                        rank: 0,
                        cls: 0,
                        n3_or_cut: 0,
                        op_tag: 0,
                        g_ctx: EMPTY_CTX_SENTINEL,
                        c_field: 2,
                        a_expr: 5,
                        b_expr: 7,
                        f3_lo: 0,
                        f3_hi: 0,
                        force_cut: false,
                        rule: ZoleanFactRule::EqStruct {
                            sub: 2,
                            p1: Some(r5),
                            p2: Some(s2),
                        },
                    },
                );
            }
            let f_refl_eq = push(
                &mut facts,
                ZoleanFactStep {
                    rank: 0,
                    cls: 0,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: 22,
                    a_expr: 8,
                    b_expr: 8,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::EqStruct { sub: 0, p1: Some(f_t_eq), p2: None },
                },
            );
            let f_cong1 = push(
                &mut facts,
                ZoleanFactStep {
                    rank: 0,
                    cls: 0,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: 21,
                    a_expr: 11,
                    b_expr: 9,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::CongSubstApp {
                        sub: 0,
                        lift_on_inst_eq: false,
                        p1: Some(f_refl_eq),
                        p2: Some(f_eq_sym),
                        p3: None,
                        e1: 11,
                        e2: Some(9),
                        e3: None,
                        l1: None,
                        l2: None,
                    },
                },
            );
            let f_refl_10 = push(
                &mut facts,
                ZoleanFactStep {
                    rank: 0,
                    cls: 0,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: 2,
                    a_expr: 5,
                    b_expr: 5,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::EqStruct { sub: 0, p1: Some(f_lit10), p2: None },
                },
            );
            let f_cong2 = push(
                &mut facts,
                ZoleanFactStep {
                    rank: 0,
                    cls: 0,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: 0,
                    a_expr: 12,
                    b_expr: 10,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::CongSubstApp {
                        sub: 0,
                        lift_on_inst_eq: false,
                        p1: Some(f_cong1),
                        p2: Some(f_refl_10),
                        p3: None,
                        e1: 12,
                        e2: Some(10),
                        e3: None,
                        l1: None,
                        l2: None,
                    },
                },
            );
            let f_cite_r10 = push(
                &mut facts,
                ZoleanFactStep {
                    rank: 0,
                    cls: 8,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: 0,
                    a_expr: 13,
                    b_expr: 12,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::CiteEnv {
                        sub: 0,
                        decl_kind: ZoleanDeclKind::Axiom,
                        env_idx: 3,
                        raw_hash: meta[12].expr_hash,
                        poly_prem: None,
                    },
                },
            );
            let f_ty_r10 = push(
                &mut facts,
                ZoleanFactStep {
                    rank: 0,
                    cls: 1,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: 0,
                    a_expr: 13,
                    b_expr: 12,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::EqStruct { sub: 6, p1: Some(f_cite_r10), p2: None },
                },
            );
            let mut f_q = push(
                &mut facts,
                ZoleanFactStep {
                    rank: 0,
                    cls: 1,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: 0,
                    a_expr: 13,
                    b_expr: 10,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::EqStruct {
                        sub: 3,
                        p1: Some(f_ty_r10),
                        p2: Some(f_cong2),
                    },
                },
            );
            // Wrap in 2 reflexive `TyConv` wrappers (`Q ≡ Q`):
            for _ in 0..2 {
                let rq = push(
                    &mut facts,
                    ZoleanFactStep {
                        rank: 0,
                        cls: 0,
                        n3_or_cut: 0,
                        op_tag: 0,
                        g_ctx: EMPTY_CTX_SENTINEL,
                        c_field: 0,
                        a_expr: 10,
                        b_expr: 10,
                        f3_lo: 0,
                        f3_hi: 0,
                        force_cut: false,
                        rule: ZoleanFactRule::EqStruct { sub: 0, p1: Some(f_q_is_prop), p2: None },
                    },
                );
                f_q = push(
                    &mut facts,
                    ZoleanFactStep {
                        rank: 0,
                        cls: 1,
                        n3_or_cut: 0,
                        op_tag: 0,
                        g_ctx: EMPTY_CTX_SENTINEL,
                        c_field: 0,
                        a_expr: 13,
                        b_expr: 10,
                        f3_lo: 0,
                        f3_hi: 0,
                        force_cut: false,
                        rule: ZoleanFactRule::EqStruct {
                            sub: 3,
                            p1: Some(f_q),
                            p2: Some(rq),
                        },
                    },
                );
            }
            branch_facts.push(f_q);
        }

        // Add 12 dead elaborator `Refl` facts (never referenced by goal):
        for _ in 0..12 {
            push(
                &mut facts,
                ZoleanFactStep {
                    rank: 0,
                    cls: 0,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: 2,
                    a_expr: 4,
                    b_expr: 4,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::EqStruct { sub: 0, p1: Some(f_lit5), p2: None },
                },
            );
        }

        // Assemble left pair `And.intro_q branch0 branch1 : And Q Q` and right pair `And.intro_q branch2 branch3 : And Q Q`:
        let mut ids = index_exprs(&exprs);
        let app_iq_1 = intern_expr(&mut exprs, &mut ids, ZoleanExprKind::App(29, 13));
        let app_iq_2 = intern_expr(&mut exprs, &mut ids, ZoleanExprKind::App(app_iq_1, 13));
        let app_ip_1 = intern_expr(&mut exprs, &mut ids, ZoleanExprKind::App(30, app_iq_2));
        let app_ip_2 = intern_expr(&mut exprs, &mut ids, ZoleanExprKind::App(app_ip_1, app_iq_2));

        let build_pair = |facts: &mut Vec<ZoleanFactStep>, b_left: usize, b_right: usize| -> usize {
            let fc = push(
                facts,
                ZoleanFactStep {
                    rank: 0,
                    cls: 8,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: 0,
                    a_expr: 29,
                    b_expr: 26,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::CiteEnv {
                        sub: 0,
                        decl_kind: ZoleanDeclKind::Axiom,
                        env_idx: 5,
                        raw_hash: meta[26].expr_hash,
                        poly_prem: None,
                    },
                },
            );
            let ft = push(
                facts,
                ZoleanFactStep {
                    rank: 0,
                    cls: 1,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: 0,
                    a_expr: 29,
                    b_expr: 26,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::EqStruct { sub: 6, p1: Some(fc), p2: None },
                },
            );
            let fa1 = push(
                facts,
                ZoleanFactStep {
                    rank: 0,
                    cls: 1,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: 0,
                    a_expr: app_iq_1,
                    b_expr: 25,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::CongSubstApp {
                        sub: 6,
                        lift_on_inst_eq: false,
                        p1: Some(ft),
                        p2: Some(b_left),
                        p3: None,
                        e1: app_iq_1,
                        e2: Some(25),
                        e3: Some(26),
                        l1: None,
                        l2: None,
                    },
                },
            );
            push(
                facts,
                ZoleanFactStep {
                    rank: 0,
                    cls: 1,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: 0,
                    a_expr: app_iq_2,
                    b_expr: 16,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::CongSubstApp {
                        sub: 6,
                        lift_on_inst_eq: false,
                        p1: Some(fa1),
                        p2: Some(b_right),
                        p3: None,
                        e1: app_iq_2,
                        e2: Some(16),
                        e3: Some(25),
                        l1: None,
                        l2: None,
                    },
                },
            )
        };

        let left_pair = build_pair(&mut facts, branch_facts[0], branch_facts[1]);
        let right_pair = build_pair(&mut facts, branch_facts[2], branch_facts[3]);

        let fc_top = push(
            &mut facts,
            ZoleanFactStep {
                rank: 0,
                cls: 8,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: 30,
                b_expr: 28,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::CiteEnv {
                    sub: 0,
                    decl_kind: ZoleanDeclKind::Axiom,
                    env_idx: 6,
                    raw_hash: meta[28].expr_hash,
                    poly_prem: None,
                },
            },
        );
        let ft_top = push(
            &mut facts,
            ZoleanFactStep {
                rank: 0,
                cls: 1,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: 30,
                b_expr: 28,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::EqStruct { sub: 6, p1: Some(fc_top), p2: None },
            },
        );
        let fa_top1 = push(
            &mut facts,
            ZoleanFactStep {
                rank: 0,
                cls: 1,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: app_ip_1,
                b_expr: 27,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::CongSubstApp {
                    sub: 6,
                    lift_on_inst_eq: false,
                    p1: Some(ft_top),
                    p2: Some(left_pair),
                    p3: None,
                    e1: app_ip_1,
                    e2: Some(27),
                    e3: Some(28),
                    l1: None,
                    l2: None,
                },
            },
        );
        let goal_fact = push(
            &mut facts,
            ZoleanFactStep {
                rank: 0,
                cls: 1,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: app_ip_2,
                b_expr: 18,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::CongSubstApp {
                    sub: 6,
                    lift_on_inst_eq: false,
                    p1: Some(fa_top1),
                    p2: Some(right_pair),
                    p3: None,
                    e1: app_ip_2,
                    e2: Some(18),
                    e3: Some(27),
                    l1: None,
                    l2: None,
                },
            },
        );

        let wit = ZoleanWitness {
            levels,
            exprs,
            facts,
            goal_fact_idx: goal_fact,
            goal_expr_idx: 18,
            bus_ports: Vec::new(),
            nat_env_idx: Some((0, nat_cfg)),
            reflect: None,
        };
        (env, wit, 10)
    }

    #[test]
    fn proof_compiler_checks_fact_handles_before_rewriting() {
        let (env, mut wit, _) = build_multibranch_unoptimized_witness();
        let compiler = ProofCompiler::new();
        wit.goal_fact_idx = wit.facts.len();
        assert!(matches!(compiler.compile(&env, &wit), Err(ZoleanError::InvalidWitness(_))));
        wit.goal_fact_idx = 0;
        wit.facts.truncate(1);
        wit.facts[0].rule = ZoleanFactRule::EqStruct { sub: 0, p1: Some(1), p2: None };
        assert!(matches!(compiler.compile(&env, &wit), Err(ZoleanError::InvalidWitness(_))));
    }

    #[test]
    fn proof_compiler_reuses_copy_on_write_facts() {
        let (env, mut wit, q) = build_multibranch_unoptimized_witness();
        let hash = compute_expr_meta(&wit.levels, &wit.exprs).unwrap()[q as usize].expr_hash;
        let compiler = ProofCompiler::new().with_cert_cut(
            move |_, _, h| h == hash,
            CertCutTarget::EnvTheorem { const_id: 25, decl_kind: ZoleanDeclKind::Axiom, env_idx: 7 },
        );
        let mut ids = hash_cons_levels_and_exprs(&mut wit);
        let mut meta = CompilerMeta::default();
        extend_meta(&mut meta, &wit.levels, &wit.exprs).unwrap();
        compiler.apply_cert_cuts(&env, &mut wit, &meta.exprs, &mut ids).unwrap();
        eliminate_fact_scaffolding(&mut wit);
        let mut emitted = 0;
        for _ in 0..4 {
            extend_meta(&mut meta, &wit.levels, &wit.exprs).unwrap();
            let progress = quotient_prop_and_duplicate_facts(&mut wit, &meta.exprs, &mut ids);
            emitted += progress.emitted;
            if !progress.changed() {
                break;
            }
            eliminate_fact_scaffolding(&mut wit);
        }
        assert!(emitted > 0, "the cut must change a non-dependent application");
        let before = (wit.facts.len(), wit.exprs.len(), wit.goal_fact_idx);
        extend_meta(&mut meta, &wit.levels, &wit.exprs).unwrap();
        assert!(!quotient_prop_and_duplicate_facts(&mut wit, &meta.exprs, &mut ids).changed());
        assert_eq!(before, (wit.facts.len(), wit.exprs.len(), wit.goal_fact_idx));
    }

    #[test]
    fn proof_compiler_duplicate_goal_stops_at_fixed_point() {
        let (_, mut wit, _) = build_multibranch_unoptimized_witness();
        wit.facts.truncate(1);
        wit.facts.push(wit.facts[0].clone());
        wit.goal_expr_idx = wit.facts[0].b_expr;
        wit.goal_fact_idx = 1;
        let mut ids = hash_cons_levels_and_exprs(&mut wit);
        let meta = compute_expr_meta(&wit.levels, &wit.exprs).unwrap();
        assert_eq!(quotient_prop_and_duplicate_facts(&mut wit, &meta, &mut ids).total(), 1);
        assert_eq!(wit.goal_fact_idx, 0);
        assert!(!quotient_prop_and_duplicate_facts(&mut wit, &meta, &mut ids).changed());
        assert_eq!(wit.facts.len(), 2);
        let before = wit.exprs.len();
        for i in 0..before {
            let expr = wit.exprs[i];
            assert_eq!(intern_expr(&mut wit.exprs, &mut ids, expr) as usize, i);
        }
        assert_eq!(wit.exprs.len(), before);
    }

    #[test]
    fn proof_compiler_incremental_meta_matches_fresh_hashes() {
        let (_, mut wit, _) = build_multibranch_unoptimized_witness();
        hash_cons_levels_and_exprs(&mut wit);
        let mut cache = CompilerMeta::default();
        extend_meta(&mut cache, &wit.levels, &wit.exprs).unwrap();
        // Cuts can append levels and constants. The next Prop round can
        // reference both an existing expression and a fresh child.
        let u = wit.levels.len() as u32;
        wit.levels.push(ZoleanLevelKind::Succ(0));
        let child = wit.exprs.len() as u32;
        wit.exprs.push(ZoleanExprKind::Sort(u));
        extend_meta(&mut cache, &wit.levels, &wit.exprs).unwrap();
        wit.exprs.push(ZoleanExprKind::App(child, 0));
        extend_meta(&mut cache, &wit.levels, &wit.exprs).unwrap();
        let fresh = compute_expr_meta(&wit.levels, &wit.exprs).unwrap();
        assert_eq!(cache.exprs.len(), fresh.len());
        for (a, b) in cache.exprs.iter().zip(fresh) {
            assert_eq!(a.mword, b.mword);
            assert_eq!(a.expr_hash, b.expr_hash);
        }
    }

    #[test]
    fn runtime_compiler_checks_reflection_targets() {
        let (env, mut wit, q) = build_multibranch_unoptimized_witness();
        let hash = compute_expr_meta(&wit.levels, &wit.exprs).unwrap()[q as usize].expr_hash;
        let compiler = |target| ProofCompiler::new().with_cert_cut(move |_, _, h| h == hash, target);
        let env_cut = |id, kind, index| CertCutTarget::EnvTheorem {
            const_id: id, decl_kind: kind, env_idx: index,
        };
        let port_idx = wit.bus_ports.len();
        let schema = ZOLEAN_PROP_BUS_SCHEMA;
        let bus_cut = CertCutTarget::BusHyp { port_idx, schema };
        let before = (wit.goal_fact_idx, wit.facts.len(), wit.exprs.len());
        for bad in [
            env_cut(26, ZoleanDeclKind::Axiom, 7),
            env_cut(25, ZoleanDeclKind::Defn, 7),
            env_cut(25, ZoleanDeclKind::Axiom, usize::MAX),
            bus_cut.clone(),
        ] {
            assert!(matches!(compiler(bad).compile(&env, &wit), Err(ZoleanError::InvalidWitness(_))));
        }
        assert_eq!(before, (wit.goal_fact_idx, wit.facts.len(), wit.exprs.len()));
        for (direction, schema, payload_words) in [
            (BusPortDir::Export, schema, hash),
            (BusPortDir::ImportHyp, schema ^ 1, hash),
            (BusPortDir::ImportHyp, schema, [0; 4]),
        ] {
            wit.bus_ports.push(ZoleanBusWitness { direction, schema, payload_words, salt: [3; 4] });
            assert!(matches!(compiler(bus_cut.clone()).compile(&env, &wit), Err(ZoleanError::InvalidWitness(_))));
            wit.bus_ports.pop();
        }
        let (good, _) = compiler(env_cut(25, ZoleanDeclKind::Axiom, 7)).compile(&env, &wit).unwrap();
        good.execute(&env).unwrap();
    }

    #[test]
    fn half_b_proof_compiler_shrinks_zolean_witness_and_preserves_fixed_book_digest_in_zk() {
        let (env, raw_wit, q_orig_idx) = build_multibranch_unoptimized_witness();
        let q_expected_hash = compute_expr_meta(&raw_wit.levels, &raw_wit.exprs).unwrap()
            [q_orig_idx as usize]
            .expr_hash;

        // Baseline uncompiled execution & hiding ZK `.zolean` proof (`ZKU1`):
        let t_raw_exec = Instant::now();
        let (exec_raw, goal_hash_raw) = raw_wit.execute(&env).expect("raw witness executes");
        let raw_exec_ms = t_raw_exec.elapsed().as_secs_f64() * 1000.0;

        let t_raw_zk = Instant::now();
        let cert_raw = ZoleanCert::prove_zklean_zk(
            &env,
            &raw_wit,
            BinZkProfile::Standard128,
            [0x11; 32],
        )
        .expect("prove raw witness in ZK");
        let raw_zk_ms = t_raw_zk.elapsed().as_secs_f64() * 1000.0;
        cert_raw
            .verify_closed(&env.env_root, &goal_hash_raw, BinZkProfile::Standard128, BinTarget::Qrom128)
            .expect("verify raw ZK .zolean");

        // 1. Pure CIC 3-pass `ProofCompiler` (NO `CertCut`, fixed universal `book_digest`):
        let pure_compiler = ProofCompiler::new();
        let (pure_wit, pure_stats) = pure_compiler
            .compile(&env, &raw_wit)
            .expect("compile pure 3-pass");
        let (exec_pure, goal_hash_pure) = pure_wit.execute(&env).expect("pure compiled executes");
        assert_eq!(goal_hash_pure, goal_hash_raw, "48B goal_expr_hash preserved");
        assert!(
            pure_stats.total_rows_before() >= 3 * pure_stats.total_rows_after(),
            "expected >= 3x total row reduction even without CertCut: {pure_stats:?}"
        );

        // 2. Full 4-pass `ProofCompiler` (+ `CertCut` fast reflection checker for `Q := EqNat (Nat.add 5 5) 10`):
        let full_compiler = ProofCompiler::new().with_cert_cut(
            move |_w, _e_idx, e_hash| e_hash == q_expected_hash,
            CertCutTarget::EnvTheorem {
                const_id: 25,
                decl_kind: ZoleanDeclKind::Axiom,
                env_idx: 7,
            },
        );
        let (opt_wit, opt_stats) = full_compiler
            .compile(&env, &raw_wit)
            .expect("compile full 4-pass");

        let t_opt_exec = Instant::now();
        let (exec_opt, goal_hash_opt) = opt_wit.execute(&env).expect("4-pass compiled executes");
        let opt_exec_ms = t_opt_exec.elapsed().as_secs_f64() * 1000.0;

        let t_opt_zk = Instant::now();
        let cert_opt = ZoleanCert::prove_zklean_zk(
            &env,
            &opt_wit,
            BinZkProfile::Standard128,
            [0x22; 32],
        )
        .expect("prove 4-pass compiled witness in ZK");
        let opt_zk_ms = t_opt_zk.elapsed().as_secs_f64() * 1000.0;

        // Verify cryptographic invariance: identical `book_digest`, `env_root`, `goal_expr_hash`, and `ZKU1`!
        assert_eq!(cert_opt.book_digest, cert_raw.book_digest);
        assert_eq!(cert_opt.book_digest, *zklean_semvm_program().book_digest());
        assert_eq!(cert_opt.env_root, cert_raw.env_root);
        assert_eq!(cert_opt.goal_expr_hash, cert_raw.goal_expr_hash);
        assert_eq!(goal_hash_opt, goal_hash_raw);
        assert!(matches!(
            &cert_opt.proof,
            ZoleanProof::Zk(pf) if matches!(pf.opening, dsig_slab::zk::ZkSlabOpening::Uniform(_))
        ));
        cert_opt
            .verify_closed(&env.env_root, &goal_hash_raw, BinZkProfile::Standard128, BinTarget::Qrom128)
            .expect("verify 4-pass compiled ZK .zolean");

        let raw_acts: usize = exec_raw.activation_counts.iter().sum();
        let pure_acts: usize = exec_pure.activation_counts.iter().sum();
        let opt_acts: usize = exec_opt.activation_counts.iter().sum();

        println!(
            "[Half B Benchmark] Raw witness: levels={}, exprs={}, facts={}, total_rows={}, sem_vm_acts={}, exec={raw_exec_ms:.2}ms, zk_prove={raw_zk_ms:.2}ms",
            opt_stats.levels_before,
            opt_stats.exprs_before,
            opt_stats.facts_before,
            opt_stats.total_rows_before(),
            raw_acts,
        );
        println!(
            "[Half B Benchmark] Pure 3-Pass CIC: levels={}, exprs={}, facts={}, total_rows={}, sem_vm_acts={}",
            pure_stats.levels_after,
            pure_stats.exprs_after,
            pure_stats.facts_after,
            pure_stats.total_rows_after(),
            pure_acts,
        );
        println!(
            "[Half B Benchmark] Full 4-Pass (+CertCut): levels={}, exprs={}, facts={}, total_rows={}, sem_vm_acts={}, exec={opt_exec_ms:.2}ms, zk_prove={opt_zk_ms:.2}ms (row shrink = {:.2}x, fact shrink = {:.2}x)",
            opt_stats.levels_after,
            opt_stats.exprs_after,
            opt_stats.facts_after,
            opt_stats.total_rows_after(),
            opt_acts,
            opt_stats.total_rows_before() as f64 / opt_stats.total_rows_after() as f64,
            opt_stats.facts_before as f64 / opt_stats.facts_after as f64,
        );

        assert!(
            opt_stats.facts_before >= 8 * opt_stats.facts_after,
            "expected >= 8x fact row reduction on 4-branch arithmetic proof: {opt_stats:?}"
        );
        assert!(
            opt_stats.total_rows_before() >= 5 * opt_stats.total_rows_after(),
            "expected >= 5x total witness row reduction: {opt_stats:?}"
        );
        assert!(opt_acts < raw_acts, "sem_vm activations must strictly shrink");

        // 3. Also verify `ProofCompiler` on the real Lean-exported `zklean_upgrade.zlwit` witness!
        let ctors = upgrade_ctor_set();
        let parsed_upg = ZkLeanTables::parse(UPGRADE_WIT).expect("parse zklean_upgrade.zlwit");
        let (env_upg, wit_upg) =
            ZoleanWitness::from_zlwit(&parsed_upg, &ctors).expect("convert zklean_upgrade.zlwit");
        let (upg_opt, upg_stats) = pure_compiler
            .compile(&env_upg, &wit_upg)
            .expect("compile real zklean_upgrade.zlwit");
        let (_, upg_hash_before) = wit_upg.execute(&env_upg).expect("raw upgrade executes");
        let (upg_exec_after, upg_hash_after) =
            upg_opt.execute(&env_upg).expect("compiled upgrade executes");
        assert_eq!(upg_hash_before, upg_hash_after);
        assert!(upg_stats.total_rows_after() <= upg_stats.total_rows_before());
        println!(
            "[Half B Real ZLWIT] zklean_upgrade.zlwit: rows {} -> {} (facts {} -> {}, exprs {} -> {}, levels {} -> {}, sem_vm_acts = {})",
            upg_stats.total_rows_before(),
            upg_stats.total_rows_after(),
            upg_stats.facts_before,
            upg_stats.facts_after,
            upg_stats.exprs_before,
            upg_stats.exprs_after,
            upg_stats.levels_before,
            upg_stats.levels_after,
            upg_exec_after.activation_counts.iter().sum::<usize>(),
        );
    }

    #[test]
    fn half_a_first_futamura_44_row_semdsl_and_one_time_zolean_bridge_benchmark_and_teeth() {
        let prog = futamura_upgrade_policy_program();
        assert_eq!(
            digest48_hex(prog.book_digest()),
            FUTAMURA_UPGRADE_POLICY_BOOK_DIGEST_HEX,
            "Lean SemVmBookDigest must match Rust book_digest bit-for-bit"
        );
        assert_eq!(prog.regions().len(), 1);
        let and_rows = prog.regions()[0].system.consts.len();
        let mul_rows = prog.regions()[0].muls.len();
        assert_eq!(and_rows, 20, "Lean-compiled SemDsl UpgradePolicy circuit has exactly 20 WordAnd rows");
        assert!(and_rows < 50, "First-Futamura specialized region must be < 50 rows");
        assert_eq!(mul_rows, 0, "0 IntMul rows");

        // Compare against full CIC `zklean_upgrade.zlwit` (`UpgradeFloor` universal proof checking):
        let ctors = upgrade_ctor_set();
        let parsed_upg = ZkLeanTables::parse(UPGRADE_WIT).expect("parse zklean_upgrade.zlwit");
        let (env_upg, wit_upg) =
            ZoleanWitness::from_zlwit(&parsed_upg, &ctors).expect("convert zklean_upgrade.zlwit");
        let t_cic = Instant::now();
        let cert_full_cic = ZoleanCert::prove_zklean_zk(
            &env_upg,
            &wit_upg,
            BinZkProfile::Standard128,
            [0x31; 32],
        )
        .expect("prove full CIC UpgradeFloor");
        let full_cic_ms = t_cic.elapsed().as_secs_f64() * 1000.0;
        let goal_upg = wit_upg.compute_goal_hash().expect("goal hash");
        cert_full_cic
            .verify_closed(&env_upg.env_root, &goal_upg, BinZkProfile::Standard128, BinTarget::Qrom128)
            .expect("verify full CIC UpgradeFloor");
        let full_cic_rows = wit_upg.levels.len() + wit_upg.exprs.len() + wit_upg.facts.len();

        // 1. Setup ONE-TIME `.zolean` First-Futamura bridge (`⊢ FastCheckOk(code) -> FloorStatement(code)`):
        let t_setup = Instant::now();
        let bridge =
            OneTimeFutamuraBridge::setup_once(BinZkProfile::Standard128, 0x40).expect("setup once");
        let setup_once_ms = t_setup.elapsed().as_secs_f64() * 1000.0;

        // 2. Prove specialized `futamura_upgrade_policy.sembook` (`20` rows!) standalone & linked across
        //    multiple distinct policy instances (`NEW_CODE` and `FLOOR_CODE`) reusing the one-time meta-ZKP!
        let inst_new = UpgradePolicyPubInput {
            code: UpgradeCode::NEW_CODE,
            max_batch: 64,
        };
        let t_spec_only = Instant::now();
        let (spec_cert, spec_exec) = SpecializedPolicyZkCert::prove_zk(
            inst_new,
            32,
            BinZkProfile::Standard128,
            [0x51; 32],
        )
        .expect("prove 20-row specialized SemDsl in ZK");
        let spec_zk_ms = t_spec_only.elapsed().as_secs_f64() * 1000.0;
        assert!(matches!(
            &spec_cert.proof.opening,
            dsig_slab::zk::ZkSlabOpening::Uniform(_)
        ));
        assert_eq!(spec_exec.activation_counts, vec![1], "1 lane activation of 20-row region");
        spec_cert
            .verify(inst_new.pack_word(), BinZkProfile::Standard128)
            .expect("verify 20-row specialized ZK proof");

        let t_link1 = Instant::now();
        let (bundle_new, _) = bridge
            .prove_instance(
                inst_new,
                32,
                [0xAA01, 0xAA02, 0xAA03, 0xAA04],
                BinZkProfile::Standard128,
                BinTarget::Qrom128,
                0x60,
            )
            .expect("prove & link instance 1 (NEW_CODE)");
        let link1_ms = t_link1.elapsed().as_secs_f64() * 1000.0;
        let goal_digest_new = bridge
            .verify_bundle(
                inst_new,
                &bundle_new,
                BinZkProfile::Standard128,
                BinTarget::Qrom128,
            )
            .expect("verify linked Futamura bundle 1");
        assert_eq!(goal_digest_new, bundle_new.cert_goal.goal_expr_hash);

        let inst_floor = UpgradePolicyPubInput {
            code: UpgradeCode::FLOOR_CODE,
            max_batch: 128,
        };
        let (bundle_floor, _) = bridge
            .prove_instance(
                inst_floor,
                16,
                [0xBB01, 0xBB02, 0xBB03, 0xBB04],
                BinZkProfile::Standard128,
                BinTarget::Qrom128,
                0x70,
            )
            .expect("prove & link instance 2 (FLOOR_CODE)");
        let goal_digest_floor = bridge
            .verify_bundle(
                inst_floor,
                &bundle_floor,
                BinZkProfile::Standard128,
                BinTarget::Qrom128,
            )
            .expect("verify linked Futamura bundle 2");
        assert_ne!(
            goal_digest_new, goal_digest_floor,
            "FloorStatement(NEW_CODE) and FloorStatement(FLOOR_CODE) have distinct 48B goal digests"
        );

        println!(
            "[Half A Benchmark] Universal CIC UpgradeFloor: witness_rows={full_cic_rows}, zk_prove={full_cic_ms:.2}ms vs Specialized SemDsl: circuit_rows={and_rows} (< 50, {:.1}x fewer rows!), spec_zk_prove={spec_zk_ms:.2}ms ({:.2}x faster!), one_time_meta_setup={setup_once_ms:.2}ms, full_linked_instance={link1_ms:.2}ms",
            full_cic_rows as f64 / and_rows as f64,
            full_cic_ms / spec_zk_ms,
        );

        // 3. Negative Soundness Teeth (matching `ProofCompiler.lean` teeth 1:1):
        // Tooth #1: `DEAD_CODE` (all four acts `Refuse`) traps in 20 rows!
        let dead_in = UpgradePolicyPubInput {
            code: UpgradeCode::DEAD_CODE,
            max_batch: 64,
        };
        assert_eq!(
            SpecializedPolicyZkCert::prove_zk(dead_in, 1, BinZkProfile::Standard128, [0x81; 32])
                .err(),
            Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
            "DEAD_CODE must trap in specialized SemDsl circuit"
        );

        // Tooth #2: `BAD_CODE` (`on_expired = SpendOne`, dropping expiry guard) traps in 20 rows!
        let bad_in = UpgradePolicyPubInput {
            code: UpgradeCode::BAD_CODE,
            max_batch: 64,
        };
        assert_eq!(
            SpecializedPolicyZkCert::prove_zk(bad_in, 1, BinZkProfile::Standard128, [0x82; 32])
                .err(),
            Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
            "BAD_CODE must trap in specialized SemDsl circuit"
        );

        // Tooth #3: Non-zero high reserved padding bits (`bit 48 = 1`) trap in `UpgradePolicyPub.unpackW`!
        let bad_pad_word = inst_new.pack_word() | (1u64 << 48);
        assert_eq!(
            SpecializedPolicyZkCert::prove_raw_word_zk(
                bad_pad_word,
                1,
                BinZkProfile::Standard128,
                [0x83; 32],
            )
            .err(),
            Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
            "non-zero reserved padding bit must trap"
        );

        // Tooth #4: Out-of-range batch (`secret_batch == 0` or `secret_batch > max_batch`) traps!
        assert_eq!(
            SpecializedPolicyZkCert::prove_zk(inst_new, 0, BinZkProfile::Standard128, [0x84; 32])
                .err(),
            Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
            "batch == 0 must trap"
        );
        assert_eq!(
            SpecializedPolicyZkCert::prove_zk(inst_new, 65, BinZkProfile::Standard128, [0x85; 32])
                .err(),
            Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
            "batch > max_batch must trap"
        );

        // Tooth #5: Cross-instance `DRGLINK/BUS/v1` splicing (`FLOOR_CODE` bundle verified against `NEW_CODE`) is rejected!
        assert!(
            bridge
                .verify_bundle(
                    inst_new,
                    &bundle_floor,
                    BinZkProfile::Standard128,
                    BinTarget::Qrom128,
                )
                .is_err(),
            "cross-instance bundle splice must be rejected"
        );
    }
}
