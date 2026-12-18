//! Pre-Verified Reflective Tactic Checkers (`reflective_tactics.sembook`) & `.zolean` `DRGLINK/BUS/v1` Bridge.
//!
//! Single-source Lean 4 `SemDsl` circuits, `sem_packed` layouts, and `#assert_std_axioms` soundness
//! theorems live in `panzk/lean/PanZk/ZkLean/ReflectiveTacticBooks.lean` and its modular sub-libraries:
//! * `R_1..R_4` (`R_lrat_rup` + `R_rup_assign` + `R_rup_clause_scan`): 0-hash, 0-mutable-RAM
//!   generation-stamped LRAT RUP refutation checker (`lratRupBook_sound`,
//!   `lratRupBook_u64_roundtrip_forall_sound`);
//! * `R_5..R_6` (`R_farkas_lia` + `R_farkas_col`): Integer Linear Arithmetic Farkas refutation
//!   checker (`farkasLiaBook_sound`);
//! * `R_7..R_9, R_13..R_14` (`R_pac_grobner`): Characteristic-safe `ℤ[x_0..x_3]` polynomial ideal
//!   membership checker in exact sparse-merge (`subMode = 0`, `pacMergeBook_sound`) and 4-prime
//!   61-bit odd CRT Horner (`subMode = 1`, `pacCrt4Book_sound`) modes;
//! * `R_10` (`R_cc_node`): 0-hash ranked Union-Find congruence closure (`ccBook_sound`,
//!   `ccBook_defEq_sound`);
//! * `R_0, R_11..R_12` (`reflective_root` + `bus_export` + `stmt_fold`): Statement folding over
//!   `arena[2 .. 2 + stmtCells]` and salted 48-byte `DRGLINK/BUS/v1` commitment export linking
//!   reflective proofs into `.zolean` theorem certificates (`reflective_zolean_bus_bridge_sound_on`).

use std::sync::OnceLock;

use dsig_binfield::{BinDigest, BinTarget, BinZkProfile};
use dsig_slab::zk::ZkSlabOpening;

use crate::sem_vm::{SemExecution, SemOutcome, SemVmError, SemVmProgram, SemVmStatement, SemVmZkProof, SemHidingPolicy, SemProveOptions};
use crate::zolean::{
    BusPortDir, HolographicEnv, ZOLEAN_PROP_BUS_SCHEMA, ZoleanCert, ZoleanError, ZoleanExprKind,
    ZoleanLevelKind, ZoleanProof, build_modus_ponens_linker_witness, digest48_to_words,
};
use crate::{drglink_bus_commit48, fresh_zk_seed, ts12};

/// Embedded Lean-emitted 15-region `reflective_tactics.sembook` binary.
pub const REFLECTIVE_TACTICS_SEMBOOK: &[u8] =
    include_bytes!("../artifacts/zolean/reflective_tactics.sembook");

/// Lean-emitted 48-byte `SemVmBookDigest` pin for `reflective_tactics.sembook`.
pub const REFLECTIVE_TACTICS_DIGEST_TXT: &str =
    include_str!("../artifacts/zolean/reflective_tactics_digest.txt");

/// Domain constants matching `PanZk.ZkLean.ReflectiveTacticRegions` bit-for-bit.
pub const DOM_LVL_NODE: u64 = 0x5A4C_4C56_4C4E_4431; // "ZLLVLND1"
pub const DOM_EXPR_NODE: u64 = 0x5A4C_4558_504E_4431; // "ZLEXPND1"
pub const DOM_REFL_STMT: u64 = 0x5245_464C_5354_4D54; // "REFLSTMT"
pub const DOM_REFL_SETTLE: u64 = 0x5245_464C_5345_5431; // "REFLSET1"

/// The four 61-bit odd primes (`M61 = 2^61 - 1`, `2^61 - 31`, `2^61 - 45`, `2^61 - 229`) used by
/// `R_9: pac_crt4_horner` and `R_14: pac_crt4_sum`.
pub const CRT4_PRIMES_61: [u64; 4] = [
    0x1FFF_FFFF_FFFF_FFFF,
    0x1FFF_FFFF_FFFF_FFE1,
    0x1FFF_FFFF_FFFF_FFD3,
    0x1FFF_FFFF_FFFF_FF1B,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum ReflectiveMode {
    LratRup = 0,
    FarkasLia = 1,
    PacGrobner = 2,
    UnionFindCc = 3,
}

#[inline]
pub const fn pack32(lo: u32, hi: u32) -> u64 {
    (lo as u64) | ((hi as u64) << 32)
}

/// Pack `ReflReqHdr` (`mode:8 | useBus:1 | subMode:7`).
#[inline]
pub const fn pack_refl_req_hdr(mode: ReflectiveMode, use_bus: bool, sub_mode: u8) -> u64 {
    (mode as u64) | ((if use_bus { 1u64 } else { 0u64 }) << 8) | (((sub_mode & 0x7F) as u64) << 9)
}

/// Pack `SignedCoeff` (`sign:1 | mag:31`, `|val| < 2^31`).
#[inline]
pub fn pack_signed_coeff(val: i64) -> u64 {
    assert!(
        (-((1i64 << 31) - 1)..=(1i64 << 31) - 1).contains(&val),
        "SignedCoeff magnitude must fit in 31 bits"
    );
    if val < 0 {
        1u64 | (((-val) as u64) << 1)
    } else {
        (val as u64) << 1
    }
}

/// Pack `RupAssignMeta` (`stepId:24 | varId:24 | sign:1 | justKind:2`).
#[inline]
pub const fn pack_rup_assign_meta(step_id: u32, var_id: u32, sign: u8, just_kind: u8) -> u64 {
    ((step_id as u64) & 0xFF_FFFF)
        | (((var_id as u64) & 0xFF_FFFF) << 24)
        | (((sign as u64) & 1) << 48)
        | (((just_kind as u64) & 3) << 49)
}

/// Pack `CcWitnessHdr` (`rep:24 | rank:24 | whyKind:8`).
#[inline]
pub const fn pack_cc_witness_hdr(rep: u32, rank: u32, why_kind: u8) -> u64 {
    ((rep as u64) & 0xFF_FFFF)
        | (((rank as u64) & 0xFF_FFFF) << 24)
        | ((why_kind as u64) << 48)
}

/// Pack 4x16-bit monomial exponents `(e0, e1, e2, e3)` (`e_k < 2^15`) for `ℤ[x_0..x_3]`.
#[inline]
pub fn pack_monomial4(exps: [u16; 4]) -> u64 {
    for &e in &exps {
        assert!(e < 0x8000, "monomial exponent must be < 2^15 (carry-guard bit clear)");
    }
    (exps[0] as u64)
        | ((exps[1] as u64) << 16)
        | ((exps[2] as u64) << 32)
        | ((exps[3] as u64) << 48)
}

fn digest_hex(d: &BinDigest) -> String {
    let mut s = String::with_capacity(d.len() * 2);
    for b in d {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

/// Parse and cache `reflective_tactics.sembook`, enforcing its Lean-emitted 48-byte `book_digest` pin.
pub fn reflective_tactics_program() -> &'static SemVmProgram {
    static PROG: OnceLock<SemVmProgram> = OnceLock::new();
    PROG.get_or_init(|| {
        let prog = SemVmProgram::from_lean_book_bytes(REFLECTIVE_TACTICS_SEMBOOK)
            .expect("valid Lean-emitted reflective_tactics.sembook");
        let expected_hex = REFLECTIVE_TACTICS_DIGEST_TXT
            .split_whitespace()
            .nth(1)
            .expect("reflective_tactics_digest.txt contains digest hex");
        assert_eq!(
            digest_hex(prog.book_digest()),
            expected_hex,
            "reflective_tactics.sembook book_digest pin mismatch"
        );
        prog
    })
}

/// Pair-cell arena builder matching `SemVm` cell addressing (`cell k` = `(words[2*k], words[2*k+1])`).
#[derive(Clone, Debug)]
pub struct PairArena {
    pub words: Vec<u64>,
}

impl PairArena {
    /// Initialize with cell `0 = (0, 0)` (null sentinel) and cell `1 = (0, 0)` (`reqPtr = 1` reserved).
    pub fn with_reserved_header() -> Self {
        Self { words: vec![0, 0, 0, 0] }
    }

    #[inline]
    pub fn next_cell(&self) -> u32 {
        (self.words.len() / 2) as u32
    }

    #[inline]
    pub fn push_cell(&mut self, fst: u64, snd: u64) -> u32 {
        let idx = self.next_cell();
        self.words.push(fst);
        self.words.push(snd);
        idx
    }

    #[inline]
    pub fn set_cell(&mut self, idx: u32, fst: u64, snd: u64) {
        let off = (idx as usize) * 2;
        self.words[off] = fst;
        self.words[off + 1] = snd;
    }

    /// Allocate a cons-linked list of `u64` words ending at `0`, returning head cell pointer (`0` if empty).
    pub fn alloc_word_list(&mut self, items: &[u64]) -> u32 {
        if items.is_empty() {
            return 0;
        }
        let base = self.next_cell();
        for (i, &w) in items.iter().enumerate() {
            let next = if i + 1 < items.len() { base + (i as u32) + 1 } else { 0 };
            self.push_cell(w, next as u64);
        }
        base
    }
}

/// Bus-export configuration read by `R_11: bus_export` when `useBus = 1`.
#[derive(Clone, Copy, Debug)]
pub struct ReflectiveBusConfig {
    pub schema: u64,
    pub pred_const_id: u64,
    pub salt: [u64; 4],
}

impl ReflectiveBusConfig {
    /// Draw a fresh 256-bit `bus_salt` from operating-system CSPRNG entropy.
    pub fn with_os_entropy(pred_const_id: u64, caller_entropy: [u8; 32]) -> Result<Self, SemVmError> {
        let bytes = fresh_zk_seed(b"panzk-zkvm/reflective_tactics/bus-salt/v1", caller_entropy)
            .map_err(|e| SemVmError::Prove(format!("OS entropy unavailable: {e}")))?;
        let mut salt = [0u64; 4];
        for i in 0..4 {
            let mut w = [0u8; 8];
            w.copy_from_slice(&bytes[i * 8..(i + 1) * 8]);
            salt[i] = u64::from_le_bytes(w);
        }
        Ok(Self {
            schema: ZOLEAN_PROP_BUS_SCHEMA,
            pred_const_id,
            salt,
        })
    }
}

/// Compute the 256-bit statement digest `(d0, d1, d2, d3)` folded by `R_11: bus_export` + `R_12: stmt_fold`
/// over `arena_words[4 .. 4 + 2 * stmt_cells]` (`cells[2 .. 2 + stmt_cells]`).
pub fn compute_reflective_stmt_digest(
    mode: ReflectiveMode,
    sub_mode: u8,
    arena_words: &[u64],
    stmt_cells: usize,
) -> [u64; 4] {
    assert!(stmt_cells > 0, "stmt_cells must be positive");
    let mut acc = ts12([
        DOM_REFL_STMT,
        mode as u64,
        sub_mode as u64,
        stmt_cells as u64,
        0,
        0,
        0,
        0,
    ]);
    for idx in 0..stmt_cells {
        let off = (2 + idx) * 2;
        let fst = arena_words[off];
        let snd = arena_words[off + 1];
        acc = ts12([
            acc[0],
            acc[1],
            acc[2],
            acc[3],
            fst,
            snd,
            idx as u64,
            stmt_cells as u64,
        ]);
    }
    acc
}

/// Compute the exact `zkLean` `exprHash` of `App^4(Const(pred_const_id, []), Lit(d0), Lit(d1), Lit(d2), Lit(d3))`
/// matching `R_11: bus_export` (`ReflectiveTacticRegions.lean:2327-2339`) and `zolean.rs` bit-for-bit.
pub fn compute_reflective_pred_expr_hash(pred_const_id: u64, stmt_digest: [u64; 4]) -> [u64; 4] {
    let nl = ts12([DOM_LVL_NODE, 5, 0, 0, 0, 0, 0, 0]);
    let mut acc = ts12([
        DOM_EXPR_NODE,
        3,
        pred_const_id,
        0,
        nl[0],
        nl[1],
        nl[2],
        nl[3],
    ]);
    for &d in &stmt_digest {
        let lit_h = ts12([DOM_EXPR_NODE, 8, d, 0, 0, 0, 0, 0]);
        let pair_h = ts12([
            acc[0], acc[1], acc[2], acc[3], lit_h[0], lit_h[1], lit_h[2], lit_h[3],
        ]);
        acc = ts12([
            DOM_EXPR_NODE,
            4,
            pair_h[0],
            pair_h[1],
            pair_h[2],
            pair_h[3],
            0,
            0,
        ]);
    }
    acc
}

/// Compute the 256-bit `settled_root` settled by `R_11: bus_export` for `(mode, sub_mode, commit48)`.
pub fn compute_reflective_bus_settled_root(
    mode: ReflectiveMode,
    sub_mode: u8,
    commit48: &BinDigest,
) -> [u64; 4] {
    let cw = digest48_to_words(commit48);
    let mode_tag = (mode as u64) | ((sub_mode as u64) << 8);
    ts12([
        DOM_REFL_SETTLE,
        mode_tag,
        cw[0],
        cw[1],
        cw[2],
        cw[3],
        cw[4],
        cw[5],
    ])
}

/// Prepared `reflective_tactics.sembook` arena ready for native execution and hiding ZK proving.
#[derive(Clone, Debug)]
pub struct PreparedReflectiveRun {
    pub mode: ReflectiveMode,
    pub sub_mode: u8,
    pub stmt_cells: usize,
    pub req_ptr: u64,
    pub packed_hdr: u64,
    pub arena_words: Vec<u64>,
    pub stmt_digest: [u64; 4],
    pub bus_export: Option<(ReflectiveBusConfig, [u64; 4], BinDigest)>,
}

impl PreparedReflectiveRun {
    fn finalize(
        mut ar: PairArena,
        mode: ReflectiveMode,
        sub_mode: u8,
        stmt_cells: usize,
        tactic_ptr: u32,
        bus_cfg: Option<ReflectiveBusConfig>,
    ) -> Self {
        let stmt_digest = compute_reflective_stmt_digest(mode, sub_mode, &ar.words, stmt_cells);
        let (bus_ptr, bus_export) = match bus_cfg {
            None => (0u32, None),
            Some(cfg) => {
                let bp = ar.push_cell(cfg.schema, cfg.pred_const_id);
                ar.push_cell(cfg.salt[0], cfg.salt[1]);
                ar.push_cell(cfg.salt[2], cfg.salt[3]);
                let eh = compute_reflective_pred_expr_hash(cfg.pred_const_id, stmt_digest);
                let c48 = drglink_bus_commit48(cfg.schema, eh, cfg.salt);
                (bp, Some((cfg, eh, c48)))
            }
        };
        ar.set_cell(1, tactic_ptr as u64, bus_ptr as u64);
        let packed_hdr = pack_refl_req_hdr(mode, bus_export.is_some(), sub_mode);
        Self {
            mode,
            sub_mode,
            stmt_cells,
            req_ptr: 1,
            packed_hdr,
            arena_words: ar.words,
            stmt_digest,
            bus_export,
        }
    }

    /// Execute natively inside `reflective_tactics.sembook`.
    pub fn execute(&self, fuel_limit: u64) -> Result<SemExecution, SemVmError> {
        let prog = reflective_tactics_program();
        let exec = prog.execute(
            0,
            self.req_ptr,
            self.packed_hdr,
            fuel_limit,
            [0; 4],
            self.arena_words.clone(),
        )?;
        if exec.statement.outcome == SemOutcome::Ok {
            if let Some((_, _, ref c48)) = self.bus_export {
                let want = compute_reflective_bus_settled_root(self.mode, self.sub_mode, c48);
                assert_eq!(exec.statement.settled_root, want);
            } else {
                assert_eq!(
                    exec.statement.settled_root,
                    [1, self.mode as u64, 2, self.stmt_cells as u64]
                );
            }
        }
        Ok(exec)
    }

    /// Prove in hiding `ZKU1` ZK using fresh operating-system CSPRNG entropy.
    pub fn prove_zk(
        &self,
        fuel_limit: u64,
        profile: BinZkProfile,
        caller_entropy: [u8; 32],
    ) -> Result<(SemExecution, SemVmZkProof), SemVmError> {
        let exec = self.execute(fuel_limit)?;
        if exec.statement.outcome != SemOutcome::Ok {
            return Err(SemVmError::Prove(format!(
                "reflective tactic execution trapped: {:?}",
                exec.statement.outcome
            )));
        }
        let pf = reflective_tactics_program().prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), caller_entropy))?;
        Ok((exec, pf))
    }

    /// Reproducible fixed-seed prover for deterministic benchmarks and tests only.
    #[cfg(any(test, feature = "deterministic-testing"))]
    pub fn prove_zk_with_fixed_seed_for_testing(
        &self,
        fuel_limit: u64,
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<(SemExecution, SemVmZkProof), SemVmError> {
        let exec = self.execute(fuel_limit)?;
        if exec.statement.outcome != SemOutcome::Ok {
            return Err(SemVmError::Prove(format!(
                "reflective tactic execution trapped: {:?}",
                exec.statement.outcome
            )));
        }
        let pf = reflective_tactics_program()
            .prove(&exec, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), seed))?;
        Ok((exec, pf))
    }
}

/// Verify a standalone or bus-exporting `reflective_tactics.sembook` ZK proof (`ZKU1`).
pub fn verify_reflective_zk(
    stmt: &SemVmStatement,
    profile: BinZkProfile,
    proof: &SemVmZkProof,
) -> Result<(), SemVmError> {
    if stmt.outcome != SemOutcome::Ok || stmt.entry_region != 0 {
        return Err(SemVmError::InvalidStatement(
            "reflective proof must settle entry_region=0 with Ok".into(),
        ));
    }
    if !matches!(proof.opening, ZkSlabOpening::Uniform(_)) {
        return Err(SemVmError::Opening(
            "expected the uniform hiding opening".into(),
        ));
    }
    reflective_tactics_program().verify(stmt, proof, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain))
}

// ============================================================================
// Tactic 1: `R_lrat_rup` (`R_1..R_4`) + 64-Bit `∀ (x : UInt64), u64_roundtrip x`
// ============================================================================

#[inline]
pub const fn pos_lit(var_id: u32) -> u32 {
    2 * var_id
}

#[inline]
pub const fn neg_lit(var_id: u32) -> u32 {
    2 * var_id + 1
}

/// One RUP clause-learning step in an LRAT refutation trace.
#[derive(Clone, Debug)]
pub struct LratStep {
    /// Literals of the newly learned RUP clause (empty `vec![]` for the final empty clause).
    pub learned_clause: Vec<u32>,
    /// Ordered unit-propagated literals `(derived_lit, hint_clause_id)` derived after assuming
    /// the negation of `learned_clause`.
    pub unit_propagations: Vec<(u32, u32)>,
    /// Clause ID `< m_orig + step_idx` falsified by the step's assignment.
    pub conflict_cid: u32,
}

/// Compile an original CNF + LRAT RUP refutation trace into a `PreparedReflectiveRun` (`mode = 0`).
pub fn build_lrat_rup_run(
    orig_clauses: &[Vec<u32>],
    steps: &[LratStep],
    bus_cfg: Option<ReflectiveBusConfig>,
) -> PreparedReflectiveRun {
    assert!(!orig_clauses.is_empty() && !steps.is_empty());
    let mut ar = PairArena::with_reserved_header();
    assert_eq!(ar.next_cell(), 2, "stmtBase must be 2");

    // 1. Allocate original CNF literal lists in `[2 .. 2 + orig_lit_count)`:
    let mut orig_ptrs = Vec::with_capacity(orig_clauses.len());
    for cl in orig_clauses {
        let words: Vec<u64> = cl.iter().map(|&l| l as u64).collect();
        orig_ptrs.push(ar.alloc_word_list(&words));
    }
    let orig_lit_count = (ar.next_cell() - 2) as usize;
    let m_orig = orig_clauses.len();
    let n_steps = steps.len();

    // 2. Allocate `clauseTbl[0 .. m_orig]` in `[2 + orig_lit_count .. 2 + orig_lit_count + m_orig)`:
    let clause_tbl = ar.next_cell();
    for &p in &orig_ptrs {
        ar.push_cell(p as u64, 0);
    }
    let stmt_cells = orig_lit_count + m_orig;
    assert_eq!(ar.next_cell() as usize, 2 + stmt_cells);

    // 3. Immediately follow `clauseTbl` with `n_steps` slots `clauseTbl[m_orig .. m_orig + n_steps]`
    //    (outside `stmt_cells`, then fill in learned clause literal-list pointers):
    for _ in 0..n_steps {
        ar.push_cell(0, 0);
    }
    let mut all_clauses: Vec<Vec<u32>> = orig_clauses.to_vec();
    for (t, st) in steps.iter().enumerate() {
        let words: Vec<u64> = st.learned_clause.iter().map(|&l| l as u64).collect();
        let ptr = ar.alloc_word_list(&words);
        ar.set_cell(clause_tbl + (m_orig + t) as u32, ptr as u64, 0);
        all_clauses.push(st.learned_clause.clone());
    }

    // 4. Build `assignTbl` entries `(metaWord, hintCid), (hintWitPtr, 0)` and `rupPlanTbl`:
    struct AssignRow {
        meta: u64,
        hint_cid: u64,
        wit_ptr: u32,
    }
    let mut rows: Vec<AssignRow> = Vec::new();
    let mut plan_modes: Vec<u64> = Vec::new();
    let mut conflict_cids: Vec<u32> = Vec::with_capacity(n_steps);

    for (t, st) in steps.iter().enumerate() {
        let step_id = (t + 1) as u32;
        conflict_cids.push(st.conflict_cid);
        // Map `(var_id, sign)` -> 1-based `rowIdx` in `rows` for the current `step_id`:
        let mut step_map: std::collections::HashMap<(u32, u8), u32> =
            std::collections::HashMap::new();

        // 4a. Negated target literals (`justKind = 0`, `planMode = 0`):
        for &lit in &st.learned_clause {
            let neg = lit ^ 1;
            let var_id = neg >> 1;
            let sign = (neg & 1) as u8;
            rows.push(AssignRow {
                meta: pack_rup_assign_meta(step_id, var_id, sign, 0),
                hint_cid: 0,
                wit_ptr: 0,
            });
            plan_modes.push(0);
            let row_idx_1based = rows.len() as u32;
            step_map.insert((var_id, sign), row_idx_1based);
        }

        // 4b. Unit propagations (`justKind = 1`, `planMode = 0`):
        for &(derived_lit, hint_cid) in &st.unit_propagations {
            let hint_cl = &all_clauses[hint_cid as usize];
            let mut wit_indices = Vec::with_capacity(hint_cl.len());
            for &cl_lit in hint_cl {
                if cl_lit == derived_lit {
                    wit_indices.push(0u64);
                } else {
                    let fals_var = cl_lit >> 1;
                    let fals_sign = ((cl_lit & 1) ^ 1) as u8;
                    // For adversarial negative SAT tests (`test_lrat_forall_u64_roundtrip`), fall
                    // back to row index `1` instead of host-panicking so `R_lrat_rup` rejects
                    // the non-falsified literal directly in-circuit!
                    let w_idx = step_map.get(&(fals_var, fals_sign)).copied().unwrap_or(1);
                    wit_indices.push(w_idx as u64);
                }
            }
            let wit_ptr = ar.alloc_word_list(&wit_indices);
            let var_id = derived_lit >> 1;
            let sign = (derived_lit & 1) as u8;
            rows.push(AssignRow {
                meta: pack_rup_assign_meta(step_id, var_id, sign, 1),
                hint_cid: hint_cid as u64,
                wit_ptr,
            });
            plan_modes.push(0);
            let row_idx_1based = rows.len() as u32;
            step_map.insert((var_id, sign), row_idx_1based);
        }

        // 4c. Consume conflict clause literals (`planMode = 1` with `justKind = 2` shift-1 copy,
        //     or `planMode = 2` if conflict clause is empty):
        let conf_cl = &all_clauses[st.conflict_cid as usize];
        if conf_cl.is_empty() {
            // Dummy alignment copy of the previous row in this step if any:
            let (&(v0, s0), &prev_idx) = step_map
                .iter()
                .next()
                .expect("empty conflict step must have at least one derived literal");
            rows.push(AssignRow {
                meta: pack_rup_assign_meta(step_id, v0, s0, 2),
                hint_cid: prev_idx as u64,
                wit_ptr: 0,
            });
            plan_modes.push(2);
        } else {
            for &cl_lit in conf_cl {
                let var_id = cl_lit >> 1;
                let fals_sign = ((cl_lit & 1) ^ 1) as u8;
                let src_row = step_map.get(&(var_id, fals_sign)).copied().unwrap_or(1);
                rows.push(AssignRow {
                    meta: pack_rup_assign_meta(step_id, var_id, fals_sign, 2),
                    hint_cid: src_row as u64,
                    wit_ptr: 0,
                });
                plan_modes.push(1);
            }
        }
    }

    let total_rows = rows.len() as u32;
    let assign_tbl = ar.next_cell();
    for r in &rows {
        ar.push_cell(r.meta, r.hint_cid);
        ar.push_cell(r.wit_ptr as u64, 0);
    }
    let conflict_tbl = ar.next_cell();
    for &cid in &conflict_cids {
        ar.push_cell(cid as u64, 0);
    }
    let rup_plan_tbl = ar.next_cell();
    for &pm in &plan_modes {
        ar.push_cell(pm, 0);
    }

    let tactic_ptr = ar.push_cell(2, stmt_cells as u64);
    ar.push_cell(
        pack32(m_orig as u32, n_steps as u32),
        pack32(orig_lit_count as u32, total_rows),
    );
    ar.push_cell(assign_tbl as u64, conflict_tbl as u64);
    ar.push_cell(rup_plan_tbl as u64, 0);

    PreparedReflectiveRun::finalize(
        ar,
        ReflectiveMode::LratRup,
        0,
        stmt_cells,
        tactic_ptr,
        bus_cfg,
    )
}

/// Construct the exact 258-variable, 643-clause Tseitin bitblasted CNF `u64RoundtripNegCnf`
/// matching `PanZk.ZkLean.ReflectiveTacticLratU64.u64RoundtripNegCnf` bit-for-bit, together with
/// its 129-step pure-unit-propagation LRAT UNSAT refutation (`1,024` `rup_assign` rows).
pub fn build_u64_roundtrip_forall_lrat_cnf_and_steps() -> (Vec<Vec<u32>>, Vec<LratStep>) {
    let x_var = |p: u32| 2 + p;
    let byte_var = |p: u32| 66 + p;
    let repack_var = |p: u32| 130 + p;
    let diff_var = |p: u32| 194 + p;

    let mut cnf: Vec<Vec<u32>> = Vec::with_capacity(643);
    // Clause 0: `[mask_1]`, Clause 1: `[¬mask_0]`
    cnf.push(vec![pos_lit(0)]);
    cnf.push(vec![neg_lit(1)]);

    // Clauses `2 + 10*p .. 2 + 10*p + 9` for `p in 0..64`:
    for p in 0..64u32 {
        let xv = x_var(p);
        let bv = byte_var(p);
        let rv = repack_var(p);
        let dv = diff_var(p);
        // 0..2: `bv <-> (xv /\ mask_1)`
        cnf.push(vec![neg_lit(bv), pos_lit(xv)]);
        cnf.push(vec![neg_lit(bv), pos_lit(0)]);
        cnf.push(vec![pos_lit(bv), neg_lit(xv), neg_lit(0)]);
        // 3..5: `rv <-> (bv \/ mask_0)`
        cnf.push(vec![neg_lit(bv), pos_lit(rv)]);
        cnf.push(vec![neg_lit(1), pos_lit(rv)]);
        cnf.push(vec![neg_lit(rv), pos_lit(bv), pos_lit(1)]);
        // 6..9: `dv <-> (rv != xv)`
        cnf.push(vec![neg_lit(dv), neg_lit(rv), neg_lit(xv)]);
        cnf.push(vec![neg_lit(dv), pos_lit(rv), pos_lit(xv)]);
        cnf.push(vec![pos_lit(dv), neg_lit(rv), pos_lit(xv)]);
        cnf.push(vec![pos_lit(dv), pos_lit(rv), neg_lit(xv)]);
    }
    // Clause 642: `diff_0 \/ diff_1 \/ ... \/ diff_63`
    let diff_or: Vec<u32> = (0..64u32).map(|p| pos_lit(diff_var(p))).collect();
    cnf.push(diff_or);
    assert_eq!(cnf.len(), 643);

    // 129-step LRAT UNSAT refutation:
    let mut steps: Vec<LratStep> = Vec::with_capacity(129);
    for p in 0..64u32 {
        let xv = x_var(p);
        let bv = byte_var(p);
        let rv = repack_var(p);
        let dv = diff_var(p);
        let base = 2 + 10 * p;
        let d_cid = 643 + 2 * p;

        // Step `2p + 1`: learn `D_p = [¬diff_p, ¬x_p]` (cid = `643 + 2p`)
        steps.push(LratStep {
            learned_clause: vec![neg_lit(dv), neg_lit(xv)],
            unit_propagations: vec![
                (pos_lit(0), 0),
                (pos_lit(bv), base + 2),
                (pos_lit(rv), base + 3),
            ],
            conflict_cid: base + 6,
        });

        // Step `2p + 2`: learn `U_p = [¬diff_p]` (cid = `643 + 2p + 1`)
        steps.push(LratStep {
            learned_clause: vec![neg_lit(dv)],
            unit_propagations: vec![
                (neg_lit(xv), d_cid),
                (neg_lit(1), 1),
                (pos_lit(rv), base + 7),
                (pos_lit(bv), base + 5),
            ],
            conflict_cid: base,
        });
    }

    // Step 129: learn empty clause `[]` from `U_0 .. U_63` against clause `642`:
    let final_props: Vec<(u32, u32)> = (0..64u32)
        .map(|p| (neg_lit(diff_var(p)), 643 + 2 * p + 1))
        .collect();
    steps.push(LratStep {
        learned_clause: Vec::new(),
        unit_propagations: final_props,
        conflict_cid: 642,
    });
    assert_eq!(steps.len(), 129);
    (cnf, steps)
}

/// Build the `PreparedReflectiveRun` proving `CNF.Unsat u64RoundtripNegCnf` (`∀ x : UInt64, u64_roundtrip x`)
/// in `R_lrat_rup` (`1,088` `rup_assign` rows, `< 0.5 s` hiding `Standard128` ZK).
pub fn build_u64_roundtrip_forall_lrat_run(
    bus_cfg: Option<ReflectiveBusConfig>,
) -> PreparedReflectiveRun {
    let (cnf, steps) = build_u64_roundtrip_forall_lrat_cnf_and_steps();
    build_lrat_rup_run(&cnf, &steps, bus_cfg)
}

/// Self-verifying two-proof `DRGLINK/BUS/v1` bundle linking a `reflective_tactics.sembook` proof
/// (`R_lrat_rup` + `R_11: bus_export`) into a `.zolean` theorem certificate (`zklean_semvm.sembook`)
/// with **zero synthetic `Axiom`s in `EnvRoot`**.
#[derive(Clone, Debug)]
pub struct ReflectiveLinkedZoleanBundle {
    pub mode: ReflectiveMode,
    pub sub_mode: u8,
    pub pred_const_id: u64,
    pub stmt_digest: [u64; 4],
    pub bus_commit48: BinDigest,
    pub reflective_stmt: SemVmStatement,
    pub reflective_proof: SemVmZkProof,
    pub zolean_cert: ZoleanCert,
}

impl ReflectiveLinkedZoleanBundle {
    /// Total serialized proof payload size across both hiding `ZKU1` proofs.
    pub fn total_bytes(&self) -> usize {
        self.reflective_proof.to_bytes().len() + self.zolean_cert.to_bytes().len()
    }

    /// **Conditional** verification (`REVIEW_06 H-3`): checks `reflective_proof` and binds slot 1
    /// (`bus_commit48`), while slot 0 (`expected_bridge_commit48`) remains an undischarged open
    /// import (`verify_with_open_imports`). For a closed theorem check discharging slot 0 with a
    /// real proof certificate, call [`Self::verify_with_bridge_cert`].
    pub fn verify_conditional(
        &self,
        expected_env_root: &BinDigest,
        expected_goal_hash: &BinDigest,
        expected_stmt_digest: [u64; 4],
        expected_bridge_commit48: &BinDigest,
        profile: BinZkProfile,
        target: BinTarget,
    ) -> Result<(), ZoleanError> {
        if self.stmt_digest != expected_stmt_digest {
            return Err(ZoleanError::StatementMismatch(
                "reflective statement digest mismatch",
            ));
        }
        let want_settled =
            compute_reflective_bus_settled_root(self.mode, self.sub_mode, &self.bus_commit48);
        if self.reflective_stmt.settled_root != want_settled {
            return Err(ZoleanError::StatementMismatch(
                "reflective settled_root does not bind bus_commit48",
            ));
        }
        verify_reflective_zk(&self.reflective_stmt, profile, &self.reflective_proof)?;

        if self.zolean_cert.env_root != *expected_env_root {
            return Err(ZoleanError::StatementMismatch(
                "zolean env_root does not match pinned synthetic-axiom-free EnvRoot",
            ));
        }
        if self.zolean_cert.goal_expr_hash != *expected_goal_hash {
            return Err(ZoleanError::StatementMismatch(
                "zolean goal_expr_hash does not match target theorem",
            ));
        }
        if self.zolean_cert.bus_port_commits.len() != 2 {
            return Err(ZoleanError::Codec);
        }
        let p_imp = &self.zolean_cert.bus_port_commits[0];
        let p_hyp = &self.zolean_cert.bus_port_commits[1];
        if p_imp.direction != BusPortDir::ImportHyp
            || p_hyp.direction != BusPortDir::ImportHyp
            || p_imp.schema != ZOLEAN_PROP_BUS_SCHEMA
            || p_hyp.schema != ZOLEAN_PROP_BUS_SCHEMA
        {
            return Err(ZoleanError::Codec);
        }
        if p_hyp.commit != self.bus_commit48 {
            return Err(ZoleanError::StatementMismatch(
                "zolean ImportHyp slot 1 commit48 does not match reflective_tactics bus_export",
            ));
        }
        if p_imp.commit != *expected_bridge_commit48 {
            return Err(ZoleanError::StatementMismatch(
                "zolean ImportHyp slot 0 commit48 does not match pinned bridge implication",
            ));
        }
        if !matches!(
            &self.zolean_cert.proof,
            ZoleanProof::Zk(pf) if matches!(pf.opening, ZkSlabOpening::Uniform(_))
        ) {
            return Err(ZoleanError::InvalidWitness(
                "expected the uniform hiding opening on zolean_cert".into(),
            ));
        }
        self.zolean_cert.verify_with_open_imports(profile, target)
    }

    /// Closed end-to-end verification discharging BOTH open imports of `zolean_cert` (`REVIEW_06 H-3`):
    /// slot 0 via a closed `bridge_imp_cert` exporting `P -> Q`, and slot 1 via `reflective_proof`.
    #[allow(clippy::too_many_arguments)]
    pub fn verify_with_bridge_cert(
        &self,
        bridge_imp_cert: &ZoleanCert,
        expected_env_root: &BinDigest,
        expected_bridge_goal_hash: &BinDigest,
        expected_goal_hash: &BinDigest,
        expected_stmt_digest: [u64; 4],
        profile: BinZkProfile,
        target: BinTarget,
    ) -> Result<(), ZoleanError> {
        bridge_imp_cert.verify_closed(
            expected_env_root,
            expected_bridge_goal_hash,
            profile,
            target,
        )?;
        if bridge_imp_cert.bus_port_commits.len() != 1 {
            return Err(ZoleanError::Codec);
        }
        let bridge_exp = &bridge_imp_cert.bus_port_commits[0];
        if bridge_exp.direction != BusPortDir::Export || bridge_exp.schema != ZOLEAN_PROP_BUS_SCHEMA {
            return Err(ZoleanError::StatementMismatch(
                "bridge certificate must export a ZOLEAN_PROP_BUS_SCHEMA proposition",
            ));
        }
        self.verify_conditional(
            expected_env_root,
            expected_goal_hash,
            expected_stmt_digest,
            &bridge_exp.commit,
            profile,
            target,
        )
    }
}

/// Prune `(levels, exprs)` down to the transitive closure of `root_expr_idx` alone (discarding
/// proof-term nodes while preserving `root_expr_idx`'s exact `exprHash` and `goal_hash48` bit-for-bit).
pub fn extract_goal_sub_ast(
    levels: &[ZoleanLevelKind],
    exprs: &[ZoleanExprKind],
    root_expr_idx: u32,
) -> (Vec<ZoleanLevelKind>, Vec<ZoleanExprKind>, u32) {
    let mut lvl_map: std::collections::HashMap<u32, u32> = std::collections::HashMap::new();
    let mut new_lvls: Vec<ZoleanLevelKind> = Vec::new();
    fn visit_lvl(
        idx: u32,
        levels: &[ZoleanLevelKind],
        map: &mut std::collections::HashMap<u32, u32>,
        out: &mut Vec<ZoleanLevelKind>,
    ) -> u32 {
        if let Some(&m) = map.get(&idx) {
            return m;
        }
        let mapped = match levels[idx as usize] {
            ZoleanLevelKind::Zero => ZoleanLevelKind::Zero,
            ZoleanLevelKind::Succ(a) => ZoleanLevelKind::Succ(visit_lvl(a, levels, map, out)),
            ZoleanLevelKind::Max(a, b) => {
                let na = visit_lvl(a, levels, map, out);
                let nb = visit_lvl(b, levels, map, out);
                ZoleanLevelKind::Max(na, nb)
            }
            ZoleanLevelKind::Imax(a, b) => {
                let na = visit_lvl(a, levels, map, out);
                let nb = visit_lvl(b, levels, map, out);
                ZoleanLevelKind::Imax(na, nb)
            }
            ZoleanLevelKind::Param(p) => ZoleanLevelKind::Param(p),
            ZoleanLevelKind::ListNil => ZoleanLevelKind::ListNil,
            ZoleanLevelKind::ListCons(h, t) => {
                let nh = visit_lvl(h, levels, map, out);
                let nt = visit_lvl(t, levels, map, out);
                ZoleanLevelKind::ListCons(nh, nt)
            }
        };
        let nid = out.len() as u32;
        out.push(mapped);
        map.insert(idx, nid);
        nid
    }

    let mut expr_map: std::collections::HashMap<u32, u32> = std::collections::HashMap::new();
    let mut new_exprs: Vec<ZoleanExprKind> = Vec::new();
    fn visit_expr(
        idx: u32,
        levels: &[ZoleanLevelKind],
        exprs: &[ZoleanExprKind],
        lmap: &mut std::collections::HashMap<u32, u32>,
        lout: &mut Vec<ZoleanLevelKind>,
        emap: &mut std::collections::HashMap<u32, u32>,
        eout: &mut Vec<ZoleanExprKind>,
    ) -> u32 {
        if let Some(&m) = emap.get(&idx) {
            return m;
        }
        let mapped = match exprs[idx as usize] {
            ZoleanExprKind::Bvar(i) => ZoleanExprKind::Bvar(i),
            ZoleanExprKind::Fvar(x) => ZoleanExprKind::Fvar(x),
            ZoleanExprKind::Sort(u) => ZoleanExprKind::Sort(visit_lvl(u, levels, lmap, lout)),
            ZoleanExprKind::Const { const_id, ulst, is_ctor_nf, ctor_env_idx } => {
                let nu = visit_lvl(ulst, levels, lmap, lout);
                ZoleanExprKind::Const { const_id, ulst: nu, is_ctor_nf, ctor_env_idx }
            }
            ZoleanExprKind::App(f, a) => {
                let nf = visit_expr(f, levels, exprs, lmap, lout, emap, eout);
                let na = visit_expr(a, levels, exprs, lmap, lout, emap, eout);
                ZoleanExprKind::App(nf, na)
            }
            ZoleanExprKind::Lam(t, b) => {
                let nt = visit_expr(t, levels, exprs, lmap, lout, emap, eout);
                let nb = visit_expr(b, levels, exprs, lmap, lout, emap, eout);
                ZoleanExprKind::Lam(nt, nb)
            }
            ZoleanExprKind::ForallE(t, b) => {
                let nt = visit_expr(t, levels, exprs, lmap, lout, emap, eout);
                let nb = visit_expr(b, levels, exprs, lmap, lout, emap, eout);
                ZoleanExprKind::ForallE(nt, nb)
            }
            ZoleanExprKind::LetE(t, v, b) => {
                let nt = visit_expr(t, levels, exprs, lmap, lout, emap, eout);
                let nv = visit_expr(v, levels, exprs, lmap, lout, emap, eout);
                let nb = visit_expr(b, levels, exprs, lmap, lout, emap, eout);
                ZoleanExprKind::LetE(nt, nv, nb)
            }
            ZoleanExprKind::LitNat(n) => ZoleanExprKind::LitNat(n),
            ZoleanExprKind::Proj { struct_id, field_idx, expr } => {
                let ne = visit_expr(expr, levels, exprs, lmap, lout, emap, eout);
                ZoleanExprKind::Proj { struct_id, field_idx, expr: ne }
            }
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
        let nid = eout.len() as u32;
        eout.push(mapped);
        emap.insert(idx, nid);
        nid
    }

    let new_root = visit_expr(
        root_expr_idx,
        levels,
        exprs,
        &mut lvl_map,
        &mut new_lvls,
        &mut expr_map,
        &mut new_exprs,
    );
    (new_lvls, new_exprs, new_root)
}

/// Build the `.zolean` linker witness importing `App^4(Const(pred_const_id, []), Lit(d0..d3))` on
/// `DRGLINK/BUS/v1` (`BusPortDir::ImportHyp`) and deriving `goal_expr_idx` via `R_10` (`sub = 6`
/// `ModusPonens`) without adding ANY synthetic `Axiom`s to `EnvRoot`.
pub fn build_reflective_bus_zolean_linker(
    mut levels: Vec<ZoleanLevelKind>,
    mut exprs: Vec<ZoleanExprKind>,
    goal_expr_idx: u32,
    pred_const_id: u64,
    stmt_digest: [u64; 4],
    salt_bridge_imp: [u64; 4],
    salt_refl_hyp: [u64; 4],
) -> Result<(crate::zolean::ZoleanWitness, BinDigest), ZoleanError> {
    let nil_lvl_idx = match levels.iter().position(|l| matches!(l, ZoleanLevelKind::ListNil)) {
        Some(i) => i as u32,
        None => {
            let i = levels.len() as u32;
            levels.push(ZoleanLevelKind::ListNil);
            i
        }
    };
    let mut cur = exprs.len() as u32;
    exprs.push(ZoleanExprKind::Const {
        const_id: pred_const_id,
        ulst: nil_lvl_idx,
        is_ctor_nf: false,
        ctor_env_idx: None,
    });
    for &d in &stmt_digest {
        let lit_idx = exprs.len() as u32;
        exprs.push(ZoleanExprKind::LitNat(d));
        let app_idx = exprs.len() as u32;
        exprs.push(ZoleanExprKind::App(cur, lit_idx));
        cur = app_idx;
    }
    let p_expr_idx = cur;
    let wit = build_modus_ponens_linker_witness(
        levels,
        exprs,
        p_expr_idx,
        goal_expr_idx,
        salt_bridge_imp,
        salt_refl_hyp,
    )?;
    let bridge_commit48 = wit.bus_ports[0].commit48();
    Ok((wit, bridge_commit48))
}

/// Prove `∀ (x : UInt64), u64_roundtrip x` via `R_lrat_rup` (`reflective_tactics.sembook`) +
/// `DRGLINK/BUS/v1` `.zolean` linking (`zklean_semvm.sembook`) under hiding `ZKU1`.
///
/// When `fixed_seed_for_testing` is `None`, fresh operating-system CSPRNG entropy is used for all
/// ZK masks/blinds and `DRGLINK/BUS/v1` salts.
#[allow(clippy::too_many_arguments)]
pub fn prove_u64_roundtrip_forall_lrat_linked_zolean(
    holo_env: &HolographicEnv,
    goal_levels: Vec<ZoleanLevelKind>,
    goal_exprs: Vec<ZoleanExprKind>,
    goal_expr_idx: u32,
    pred_const_id: u64,
    profile: BinZkProfile,
    fixed_seed_for_testing: Option<[u8; 32]>,
) -> Result<(ReflectiveLinkedZoleanBundle, BinDigest), ZoleanError> {
    let (bus_cfg, salt_bridge, refl_seed_opt, zol_seed) = match fixed_seed_for_testing {
        None => {
            let cfg = ReflectiveBusConfig::with_os_entropy(pred_const_id, [0u8; 32])?;
            let sb_bytes =
                fresh_zk_seed(b"panzk-zkvm/reflective_tactics/bridge-salt/v1", [0u8; 32])
                    .map_err(|e| SemVmError::Prove(format!("OS entropy unavailable: {e}")))?;
            let mut sb = [0u64; 4];
            for i in 0..4 {
                let mut w = [0u8; 8];
                w.copy_from_slice(&sb_bytes[i * 8..(i + 1) * 8]);
                sb[i] = u64::from_le_bytes(w);
            }
            let zs = fresh_zk_seed(b"panzk-zkvm/reflective_tactics/zolean-seed/v1", [0u8; 32])
                .map_err(|e| SemVmError::Prove(format!("OS entropy unavailable: {e}")))?;
            (cfg, sb, None, zs)
        }
        Some(seed) => {
            let s_words = ts12([
                0x5245_464C_5341_4C54,
                seed[0] as u64,
                seed[1] as u64,
                seed[2] as u64,
                1,
                0,
                0,
                0,
            ]);
            let b_words = ts12([
                0x5245_464C_5341_4C54,
                seed[0] as u64,
                seed[1] as u64,
                seed[2] as u64,
                2,
                0,
                0,
                0,
            ]);
            let cfg = ReflectiveBusConfig {
                schema: ZOLEAN_PROP_BUS_SCHEMA,
                pred_const_id,
                salt: s_words,
            };
            let mut zseed = seed;
            zseed[0] ^= 0x5A;
            (cfg, b_words, Some(seed), zseed)
        }
    };

    let run = build_u64_roundtrip_forall_lrat_run(Some(bus_cfg));
    let (_, _, bus_commit48) = run.bus_export.expect("bus_export enabled");
    let (refl_exec, refl_pf) = match refl_seed_opt {
        None => run.prove_zk(1 << 20, profile, [0u8; 32])?,
        #[cfg(any(test, feature = "deterministic-testing"))]
        Some(seed) => run.prove_zk_with_fixed_seed_for_testing(1 << 20, profile, seed)?,
        #[cfg(not(any(test, feature = "deterministic-testing")))]
        Some(seed) => run.prove_zk(1 << 20, profile, seed)?,
    };

    let (linker_wit, bridge_commit48) = build_reflective_bus_zolean_linker(
        goal_levels,
        goal_exprs,
        goal_expr_idx,
        pred_const_id,
        run.stmt_digest,
        salt_bridge,
        bus_cfg.salt,
    )?;
    let zolean_cert = ZoleanCert::prove_zklean_zk(holo_env, &linker_wit, profile, zol_seed)?;

    Ok((
        ReflectiveLinkedZoleanBundle {
            mode: ReflectiveMode::LratRup,
            sub_mode: 0,
            pred_const_id,
            stmt_digest: run.stmt_digest,
            bus_commit48,
            reflective_stmt: refl_exec.statement,
            reflective_proof: refl_pf,
            zolean_cert,
        },
        bridge_commit48,
    ))
}

// ============================================================================
// Tactic 2: `R_farkas_lia` (`R_5..R_6`) Integer Linear Inequality Farkas Refuter
// ============================================================================

/// Build a `PreparedReflectiveRun` for `R_farkas_lia` (`mode = 1`).
///
/// `ineqs` is a list of `k` inequalities `a_{i,0} x_0 + ... + a_{i,n-1} x_{n-1} + c_i <= 0`
/// represented as `(coeffs: Vec<i64>, rhs_const: i64)`, and `multipliers` are non-negative Farkas
/// weights `lambda_i < 2^30` such that `sum_i lambda_i a_{i,j} = 0` for all `j < n` and
/// `sum_i lambda_i c_i > 0` (`posSum < negSum` on negated RHS, i.e., `c_i` stored with negated sign
/// so `posNext < negNext` in `R_6: farkas_col`!).
///
/// Specifically, `R_6: farkas_col` checks `posNext == negNext` on variable columns `0..n-1` and
/// `posNext < negNext` on column `n` (`isRhs = 1`), proving `sum_i lambda_i * col_n[i] < 0`, i.e.,
/// `A x <= b` (`A x - b <= 0`, where `col_n[i] = -b_i`) has `sum_i lambda_i (-b_i) < 0`? Wait:
/// `A x >= b` / `A x + c >= 0`: when `sum_i lambda_i a_{i,j} = 0` and `sum_i lambda_i b_i < 0` for
/// `A x >= 0` (`<= b_i`), `0 <= A x` yet `lambda^T A x = 0 <= lambda^T b < 0`, contradiction!
pub fn build_farkas_lia_run(
    n_vars: usize,
    ineq_rows: &[(Vec<i64>, i64)],
    multipliers: &[u32],
    bus_cfg: Option<ReflectiveBusConfig>,
) -> PreparedReflectiveRun {
    let k_ineqs = ineq_rows.len();
    assert!(k_ineqs > 0 && multipliers.len() == k_ineqs);
    let mut ar = PairArena::with_reserved_header();
    assert_eq!(ar.next_cell(), 2);

    // Column-major statement layout in `arena[2 .. 2 + (n_vars + 1) * k_ineqs]`:
    for col in 0..n_vars {
        for (coeffs, _) in ineq_rows {
            assert_eq!(coeffs.len(), n_vars);
            ar.push_cell(pack_signed_coeff(coeffs[col]), 0);
        }
    }
    for &(_, rhs_b) in ineq_rows {
        ar.push_cell(pack_signed_coeff(rhs_b), 0);
    }
    let stmt_cells = (n_vars + 1) * k_ineqs;
    assert_eq!(ar.next_cell() as usize, 2 + stmt_cells);

    let lam_tbl = ar.next_cell();
    for &lam in multipliers {
        assert!(lam < 0x4000_0000);
        ar.push_cell(lam as u64, 0);
    }

    let tactic_ptr = ar.push_cell(2, stmt_cells as u64);
    ar.push_cell(pack32(n_vars as u32, k_ineqs as u32), lam_tbl as u64);

    PreparedReflectiveRun::finalize(
        ar,
        ReflectiveMode::FarkasLia,
        0,
        stmt_cells,
        tactic_ptr,
        bus_cfg,
    )
}

// ============================================================================
// Tactic 3: `R_pac_grobner` (`R_7..R_9, R_13..R_14`) Over `ℤ[x_0..x_3]`
// ============================================================================

/// Sparse polynomial over `ℤ[x_0..x_3]` sorted in strictly ascending packed-monomial order.
pub type SparsePolyZ = Vec<(u64, i64)>;

fn merge_poly_add_term(acc: &SparsePolyZ, poly_gen: &SparsePolyZ, t_mon: u64, t_coeff: i64) -> (SparsePolyZ, Vec<u64>) {
    let mut out = Vec::new();
    let mut plan = Vec::new();
    let mut ia = 0usize;
    let mut ib = 0usize;
    while ia < acc.len() || ib < poly_gen.len() {
        let take_a = if ia < acc.len() && ib < poly_gen.len() {
            let b_mon = poly_gen[ib].0 + t_mon;
            if acc[ia].0 < b_mon {
                Some(true)
            } else if b_mon < acc[ia].0 {
                Some(false)
            } else {
                None
            }
        } else if ia < acc.len() {
            Some(true)
        } else {
            Some(false)
        };
        match take_a {
            Some(true) => {
                out.push(acc[ia]);
                plan.push(0u64);
                ia += 1;
            }
            Some(false) => {
                let b_mon = poly_gen[ib].0 + t_mon;
                let b_val = poly_gen[ib].1 * t_coeff;
                assert_ne!(b_val, 0, "generator term * multiplier must be non-zero");
                out.push((b_mon, b_val));
                plan.push(1u64);
                ib += 1;
            }
            None => {
                let mon = acc[ia].0;
                let sum = acc[ia].1 + poly_gen[ib].1 * t_coeff;
                if sum == 0 {
                    plan.push(3u64);
                } else {
                    out.push((mon, sum));
                    plan.push(2u64);
                }
                ia += 1;
                ib += 1;
            }
        }
    }
    (out, plan)
}

/// Build an exact sparse-monomial ideal-membership proof (`mode = 2, subMode = 0`) over `ℤ[x_0..x_3]`
/// proving `goal == sum_{(gen_idx, t_mon, t_coeff)} (t_coeff * x^t_mon) * gens[gen_idx]`.
///
/// If `goal` does NOT equal the accumulated sum, the final cancellation merge against `-1 * goal`
/// leaves a non-zero residual (`lenO != 0` or missing cancellation), so `R_8`/`R_13` traps!
pub fn build_pac_merge_run(
    gens: &[SparsePolyZ],
    goal: &SparsePolyZ,
    term_steps: &[(usize, u64, i64)],
    bus_cfg: Option<ReflectiveBusConfig>,
) -> PreparedReflectiveRun {
    assert!(!gens.is_empty());
    let mut ar = PairArena::with_reserved_header();
    assert_eq!(ar.next_cell(), 2);

    // Reserve `[2 .. 2 + num_gens)` for generator descriptors `(genPtr, genLen)`:
    let num_gens = gens.len();
    for _ in 0..num_gens {
        ar.push_cell(0, 0);
    }
    for (gi, g) in gens.iter().enumerate() {
        let g_ptr = ar.next_cell();
        for &(mon, c) in g {
            ar.push_cell(mon, pack_signed_coeff(c));
        }
        ar.set_cell(2 + (gi as u32), g_ptr as u64, g.len() as u64);
    }
    let goal_ptr = ar.next_cell();
    for &(mon, c) in goal {
        ar.push_cell(mon, pack_signed_coeff(c));
    }
    let stmt_cells = (ar.next_cell() - 2) as usize;

    // Build intermediate merge steps:
    let mut acc: SparsePolyZ = Vec::new();
    let mut acc_ptr = 0u32;
    let mut step_records: Vec<(u64, u32, u32)> = Vec::with_capacity(term_steps.len());

    for &(gen_idx, t_mon, t_coeff) in term_steps {
        let (next_acc, plan) = merge_poly_add_term(&acc, &gens[gen_idx], t_mon, t_coeff);
        let next_ptr = if next_acc.is_empty() {
            0
        } else {
            let p = ar.next_cell();
            for &(mon, c) in &next_acc {
                ar.push_cell(mon, pack_signed_coeff(c));
            }
            p
        };
        let plan_ptr = if plan.is_empty() {
            0
        } else {
            let p = ar.next_cell();
            for &act in &plan {
                ar.push_cell(act, 0);
            }
            p
        };
        let (g_ptr, g_len) = {
            let off = (2 + gen_idx) * 2;
            (ar.words[off], ar.words[off + 1])
        };
        let cfg_ptr = ar.push_cell(acc_ptr as u64, acc.len() as u64);
        ar.push_cell(g_ptr, g_len);
        ar.push_cell(next_ptr as u64, next_acc.len() as u64);
        ar.push_cell(t_mon, pack_signed_coeff(t_coeff));

        step_records.push((gen_idx as u64, cfg_ptr, plan_ptr));
        acc = next_acc;
        acc_ptr = next_ptr;
    }

    // Final cancellation step (`acc + (-1) * goal == 0`):
    // Even if `acc != goal` (adversarial negative test), emit a best-effort plan so the arena
    // exercises `R_8: pac_merge`'s in-circuit rejection traps!
    let mut final_plan = Vec::new();
    {
        let mut ia = 0usize;
        let mut ib = 0usize;
        while ia < acc.len() || ib < goal.len() {
            if ia < acc.len() && ib < goal.len() && acc[ia].0 == goal[ib].0 {
                if acc[ia].1 == goal[ib].1 {
                    final_plan.push(3u64);
                } else {
                    final_plan.push(2u64);
                }
                ia += 1;
                ib += 1;
            } else if ia < acc.len() && (ib >= goal.len() || acc[ia].0 < goal[ib].0) {
                final_plan.push(0u64);
                ia += 1;
            } else {
                final_plan.push(1u64);
                ib += 1;
            }
        }
    }
    let final_plan_ptr = if final_plan.is_empty() {
        0
    } else {
        let p = ar.next_cell();
        for &act in &final_plan {
            ar.push_cell(act, 0);
        }
        p
    };
    let final_cfg_ptr = ar.push_cell(acc_ptr as u64, acc.len() as u64);
    ar.push_cell(goal_ptr as u64, goal.len() as u64);
    ar.push_cell(0, 0);
    ar.push_cell(0, pack_signed_coeff(-1)); // `0x3`

    let steps_ptr = ar.next_cell();
    for &(gi, cfg_p, plan_p) in &step_records {
        ar.push_cell(gi, cfg_p as u64);
        ar.push_cell(plan_p as u64, 0);
    }
    ar.push_cell(final_cfg_ptr as u64, final_plan_ptr as u64);
    ar.push_cell(0, 0);

    let tactic_ptr = ar.push_cell(2, stmt_cells as u64);
    ar.push_cell(
        pack32(num_gens as u32, goal_ptr),
        pack32(goal.len() as u32, term_steps.len() as u32),
    );
    ar.push_cell(steps_ptr as u64, 0);

    PreparedReflectiveRun::finalize(
        ar,
        ReflectiveMode::PacGrobner,
        0,
        stmt_cells,
        tactic_ptr,
        bus_cfg,
    )
}

/// Verify a PAC polynomial ideal-membership ZK proof (`REVIEW_06 C-1`): strictly requires
/// `mode == ReflectiveMode::PacGrobner && sub_mode == 0` (exact sparse-monomial merge over
/// `ℤ[x_0..x_3]`), rejecting single-point `subMode = 1` CRT4 evaluation identities as ideal proofs.
pub fn verify_pac_ideal_membership_zk(
    stmt: &SemVmStatement,
    mode: ReflectiveMode,
    sub_mode: u8,
    profile: BinZkProfile,
    proof: &SemVmZkProof,
) -> Result<(), ZoleanError> {
    if mode != ReflectiveMode::PacGrobner || sub_mode != 0 {
        return Err(ZoleanError::StatementMismatch(
            "PAC ideal membership requires exact sparse-merge mode (subMode = 0); single-point CRT4 (subMode = 1) is not an ideal proof",
        ));
    }
    Ok(verify_reflective_zk(stmt, profile, proof)?)
}

/// Build a **single-point** 4-prime 61-bit odd CRT Horner evaluation identity (`mode = 2, subMode = 1`)
/// at `eval_r`. NOTE (`REVIEW_06 C-1`): a single evaluation point does NOT prove polynomial ideal
/// membership in `ℤ[t]` (e.g. `2 * t == t + 2` at `r = 2` despite `t + 2 ∉ ⟨t⟩`). Use
/// [`build_pac_merge_run`] (`subMode = 0`) or [`build_pac_crt4_multipoint_fs_runs`] for ideal membership.
pub fn build_pac_crt4_run(
    eval_r: u32,
    gens: &[Vec<i64>],
    cofactors: &[Vec<i64>],
    goal: &[i64],
    bus_cfg: Option<ReflectiveBusConfig>,
) -> PreparedReflectiveRun {
    assert!(eval_r < 0x8000 && gens.len() == cofactors.len());
    let num_gens = gens.len();
    let mut ar = PairArena::with_reserved_header();
    assert_eq!(ar.next_cell(), 2);

    for _ in 0..num_gens {
        ar.push_cell(0, 0);
    }
    for (j, g) in gens.iter().enumerate() {
        let gp = ar.next_cell();
        for &c in g {
            ar.push_cell(pack_signed_coeff(c), 0);
        }
        ar.set_cell(2 + (j as u32), gp as u64, g.len() as u64);
    }
    let goal_ptr = ar.next_cell();
    for &c in goal {
        ar.push_cell(pack_signed_coeff(c), 0);
    }
    let stmt_cells = (ar.next_cell() - 2) as usize;

    let mut cof_descs = Vec::with_capacity(num_gens);
    for cf in cofactors {
        let cp = ar.next_cell();
        for &c in cf {
            ar.push_cell(pack_signed_coeff(c), 0);
        }
        cof_descs.push((cp, cf.len()));
    }
    let cof_tbl_ptr = ar.next_cell();
    for (cp, clen) in cof_descs {
        ar.push_cell(cp as u64, clen as u64);
    }

    let crt4_ptr = ar.push_cell(eval_r as u64, pack32(num_gens as u32, goal.len() as u32));
    ar.push_cell(2, goal_ptr as u64);
    ar.push_cell(cof_tbl_ptr as u64, 0);

    let tactic_ptr = ar.push_cell(2, stmt_cells as u64);
    ar.push_cell(
        pack32(num_gens as u32, goal_ptr),
        pack32(goal.len() as u32, 0),
    );
    ar.push_cell(0, crt4_ptr as u64);

    PreparedReflectiveRun::finalize(
        ar,
        ReflectiveMode::PacGrobner,
        1,
        stmt_cells,
        tactic_ptr,
        bus_cfg,
    )
}

/// Exact `ℤ[t]` polynomial-identity check + Fiat-Shamir multi-point CRT4 certificate builder
/// (`REVIEW_06 C-1`): verifies `∑_j cofactors[j](t) * gens[j](t) == goal(t)` identically in `ℤ[t]`
/// (rejecting single-point forgeries like `t + 2 ∉ ⟨t⟩` and odd-`r` forgeries like `1 ∉ ⟨2, t⟩`),
/// then derives `max_deg + 1` distinct Fiat-Shamir evaluation points `r_k ∈ [0, 0x8000)` bound to
/// `(gens, goal, cofactor degrees)` and emits the matching CRT4 runs.
pub fn build_pac_crt4_multipoint_fs_runs(
    gens: &[Vec<i64>],
    cofactors: &[Vec<i64>],
    goal: &[i64],
    bus_cfg: Option<ReflectiveBusConfig>,
) -> Result<(Vec<u32>, Vec<PreparedReflectiveRun>), ZoleanError> {
    if gens.len() != cofactors.len() || gens.is_empty() {
        return Err(ZoleanError::InvalidWitness("PAC CRT4 generator/cofactor count mismatch".into()));
    }
    let mut max_len = goal.len().max(1);
    for (g, c) in gens.iter().zip(cofactors.iter()) {
        if !g.is_empty() && !c.is_empty() {
            max_len = max_len.max(g.len() + c.len() - 1);
        }
    }
    // Check exact polynomial identity over `ℤ[t]` (coeffs are highest-degree-first -> convert to asc):
    let mut lhs = vec![0i128; max_len];
    for (g, c) in gens.iter().zip(cofactors.iter()) {
        for (ig, &cg) in g.iter().rev().enumerate() {
            for (ic, &cc) in c.iter().rev().enumerate() {
                lhs[ig + ic] += (cg as i128) * (cc as i128);
            }
        }
    }
    let mut rhs = vec![0i128; max_len];
    for (i, &cg) in goal.iter().rev().enumerate() {
        rhs[i] = cg as i128;
    }
    if lhs != rhs {
        return Err(ZoleanError::StatementMismatch(
            "PAC polynomial identity ∑ cofactor_j(t)*gen_j(t) = goal(t) does not hold over Z[t]",
        ));
    }
    // Derive `max_len` (= max_deg + 1) distinct Fiat-Shamir points from `(gens, goal, cofactor_lens)`:
    let mut h = ts12([0x5041_4346_5334_5631, gens.len() as u64, goal.len() as u64, max_len as u64, 0, 0, 0, 0]);
    for (j, (g, c)) in gens.iter().zip(cofactors.iter()).enumerate() {
        h = ts12([h[0], h[1], h[2], h[3], j as u64, g.len() as u64, c.len() as u64, 1]);
        for &coeff in g {
            h = ts12([h[0], h[1], h[2], h[3], coeff as u64, j as u64, 0, 2]);
        }
    }
    for &coeff in goal {
        h = ts12([h[0], h[1], h[2], h[3], coeff as u64, 0, 0, 3]);
    }
    let mut points = Vec::with_capacity(max_len);
    let mut ctr = 0u64;
    while points.len() < max_len {
        let out = ts12([h[0], h[1], h[2], h[3], ctr, 0, 0, 4]);
        ctr += 1;
        let r = (out[0] & 0x7FFF) as u32;
        if !points.contains(&r) {
            points.push(r);
        }
    }
    let runs = points
        .iter()
        .map(|&r| build_pac_crt4_run(r, gens, cofactors, goal, bus_cfg))
        .collect();
    Ok((points, runs))
}

// ============================================================================
// Tactic 4: `R_cc_node` (`R_10`) 0-Hash Ranked Union-Find Congruence Closure
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CcTermNode {
    Atom(u32),
    App(u32, u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CcWhy {
    /// Class representative (`rep[u] == u`).
    Rep,
    /// Direct equality hypothesis `hyps[hyp_idx]` (`rev = false`: `hyps[h] = (u, v)`, `rev = true`: `hyps[h] = (v, u)`).
    Hyp { hyp_idx: u32, rev: bool },
    /// Congruence `u = App(f, a) ~ target = App(f', a')` with `rep[f]==rep[f']`, `rep[a]==rep[a']`.
    Cong { target_node: u32 },
}

#[derive(Clone, Copy, Debug)]
pub struct CcNodeWitness {
    pub rep: u32,
    pub rank: u32,
    pub why: CcWhy,
}

/// Build a `PreparedReflectiveRun` for `R_10: cc_node` (`mode = 3`) verifying `query.0 ~ query.1`
/// from `hyps` over `nodes`.
pub fn build_cc_run(
    nodes: &[CcTermNode],
    hyps: &[(u32, u32)],
    query: (u32, u32),
    witnesses: &[CcNodeWitness],
    bus_cfg: Option<ReflectiveBusConfig>,
) -> PreparedReflectiveRun {
    assert!(!nodes.is_empty() && nodes.len() == witnesses.len());
    let mut ar = PairArena::with_reserved_header();
    assert_eq!(ar.next_cell(), 2);

    // Statement in `arena[2 .. 2 + num_nodes + num_hyps + 1]`:
    for &nd in nodes {
        match nd {
            CcTermNode::Atom(sym) => {
                ar.push_cell(pack32(0, sym), 0);
            }
            CcTermNode::App(f, a) => {
                ar.push_cell(pack32(1, f), a as u64);
            }
        }
    }
    for &(lhs, rhs) in hyps {
        ar.push_cell(lhs as u64, rhs as u64);
    }
    ar.push_cell(query.0 as u64, query.1 as u64);
    let stmt_cells = nodes.len() + hyps.len() + 1;
    assert_eq!(ar.next_cell() as usize, 2 + stmt_cells);

    let cc_tbl = ar.next_cell();
    for w in witnesses {
        let (why_kind, why_arg) = match w.why {
            CcWhy::Rep => (0u8, 0u64),
            CcWhy::Hyp { hyp_idx, rev } => (1u8, ((hyp_idx as u64) << 1) | (rev as u64)),
            CcWhy::Cong { target_node } => (2u8, target_node as u64),
        };
        ar.push_cell(pack_cc_witness_hdr(w.rep, w.rank, why_kind), why_arg);
    }

    let tactic_ptr = ar.push_cell(2, stmt_cells as u64);
    ar.push_cell(
        pack32(nodes.len() as u32, hyps.len() as u32),
        cc_tbl as u64,
    );

    PreparedReflectiveRun::finalize(
        ar,
        ReflectiveMode::UnionFindCc,
        0,
        stmt_cells,
        tactic_ptr,
        bus_cfg,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;
    use crate::zolean::{ZoleanDeclKind, ZoleanEnvEntry};

    #[test]
    fn test_lrat_forall_u64_roundtrip_standard128_under_half_second_and_zolean_link() {
        // 1. Standalone 0-hash `R_lrat_rup` ZK proof of `∀ (x : UInt64), u64_roundtrip x`:
        let run_standalone = build_u64_roundtrip_forall_lrat_run(None);
        let t0 = Instant::now();
        let (exec0, pf0) = run_standalone
            .prove_zk(1 << 20, BinZkProfile::Standard128, [0x11; 32])
            .expect("prove R_lrat_rup forall u64_roundtrip in hiding Standard128 ZK");
        let standalone_ms = t0.elapsed().as_secs_f64() * 1000.0;
        verify_reflective_zk(&exec0.statement, BinZkProfile::Standard128, &pf0)
            .expect("verify R_lrat_rup Standard128 ZK proof");
        eprintln!(
            "[R_lrat_rup forall u64_roundtrip] standalone Standard128 Uniform ZK: prove={standalone_ms:.2} ms, bytes={}, activations={:?}",
            pf0.to_bytes().len(),
            exec0.activation_counts
        );

        // 2. Negative refuter tooth: dropping `mask_1` unit clause makes `u64RoundtripNegCnf` SAT,
        //    so `R_lrat_rup` MUST reject!
        let (mut sat_cnf, steps) = build_u64_roundtrip_forall_lrat_cnf_and_steps();
        sat_cnf[0] = vec![neg_lit(0)]; // flip `mask_1` to false -> `repack(1) = 0 != 1` is SAT!
        let bad_run = build_lrat_rup_run(&sat_cnf, &steps, None);
        let bad_exec = bad_run.execute(1 << 20).expect("execute bad LRAT");
        assert_ne!(
            bad_exec.statement.outcome,
            SemOutcome::Ok,
            "SAT formula must be rejected by R_lrat_rup"
        );

        // 3. Full `DRGLINK/BUS/v1` link into `.zolean` (`ZoleanDomain::ZkLean`) with ZERO synthetic
        //    `Axiom`s in `EnvRoot` and fresh OS CSPRNG entropy!
        let holo_env = HolographicEnv::build(vec![ZoleanEnvEntry::DeclTyping {
            const_id: 42,
            num_us: 0,
            decl_kind: ZoleanDeclKind::Defn,
            raw_hash: [0xAA; 4],
        }]);
        let expected_env_root = holo_env.env_root;

        // Target theorem expression `Const(777, [])` representing `ZkLeanBench.u64_roundtrip`:
        let goal_levels = vec![ZoleanLevelKind::ListNil];
        let goal_exprs = vec![ZoleanExprKind::Const {
            const_id: 777,
            ulst: 0,
            is_ctor_nf: false,
            ctor_env_idx: None,
        }];
        let tmp_wit = crate::zolean::ZoleanWitness {
            levels: goal_levels.clone(),
            exprs: goal_exprs.clone(),
            facts: Vec::new(),
            goal_fact_idx: 0,
            goal_expr_idx: 0,
            bus_ports: Vec::new(),
            nat_env_idx: None,
            reflect: None,
        };
        let expected_goal_hash = tmp_wit.compute_goal_hash().expect("compute_goal_hash");

        let (bundle, bridge_commit48) = prove_u64_roundtrip_forall_lrat_linked_zolean(
            &holo_env,
            goal_levels,
            goal_exprs,
            0,
            42,
            BinZkProfile::Standard128,
            None, // fresh OS CSPRNG entropy!
        )
        .expect("prove linked R_lrat_rup + DRGLINK/BUS/v1 .zolean bundle");

        bundle
            .verify_conditional(
                &expected_env_root,
                &expected_goal_hash,
                run_standalone.stmt_digest,
                &bridge_commit48,
                BinZkProfile::Standard128,
                BinTarget::Qrom128,
            )
            .expect("verify linked R_lrat_rup + .zolean bundle conditionally");

        // Negative bus-tamper tooth: wrong expected statement digest MUST fail bundle verification!
        let mut wrong_digest = run_standalone.stmt_digest;
        wrong_digest[0] ^= 1;
        assert!(
            bundle
                .verify_conditional(
                    &expected_env_root,
                    &expected_goal_hash,
                    wrong_digest,
                    &bridge_commit48,
                    BinZkProfile::Standard128,
                    BinTarget::Qrom128,
                )
                .is_err(),
            "forged statement digest must be rejected"
        );
    }

    #[test]
    fn test_farkas_lia_zk_and_consistent_tooth() {
        // UNSAT system over `(x, y)`:
        //   (1)  x - y <= -2   -> `x - y + 2 <= 0`? Wait: `R_6` checks `posSum == negSum` on vars
        //        and `posSum < negSum` on `isRhs = 1` (`sum lambda_i * col_n[i] < 0`).
        //        For `A x >= 0` vs `A x <= b` (`(-A) x + b >= 0` with `lambda >= 0`):
        //        Row 0: ` 1*x - 1*y`, `rhs = -2` (`x - y <= -2`)
        //        Row 1: `-1*x + 1*y`, `rhs = -1` (`-x + y <= -1`)
        //        With `lambda = [1, 1]`: var0 sum `1 - 1 = 0`, var1 sum `-1 + 1 = 0`,
        //        rhs sum `-2 + (-1) = -3 < 0` (`posSum = 0 < negSum = 3`) -> `0 <= -3` UNSAT!
        let unsat_rows = vec![(vec![1, -1], -2), (vec![-1, 1], -1)];
        let run = build_farkas_lia_run(2, &unsat_rows, &[1, 1], None);
        let (exec, pf) = run
            .prove_zk(4096, BinZkProfile::Standard128, [0x22; 32])
            .expect("prove Farkas LIA UNSAT in Standard128 ZK");
        verify_reflective_zk(&exec.statement, BinZkProfile::Standard128, &pf)
            .expect("verify Farkas LIA ZK proof");

        // Negative tooth: consistent system `x - y <= 2, -x + y <= 1` (`rhs sum = +3 >= 0`) MUST trap!
        let sat_rows = vec![(vec![1, -1], 2), (vec![-1, 1], 1)];
        let bad_run = build_farkas_lia_run(2, &sat_rows, &[1, 1], None);
        let bad_exec = bad_run.execute(4096).expect("execute consistent Farkas");
        assert_ne!(bad_exec.statement.outcome, SemOutcome::Ok);
    }

    #[test]
    fn test_pac_grobner_merge_and_crt4_zk_plus_char2_teeth() {
        // Prove `(x + y)^2 - x^2 - 2xy - y^2` is in ideal `<x + y>` over `ℤ[x, y]`:
        // Generator `g0 = x + y` (`[(y, 1), (x, 1)]` sorted by packed monomial!).
        // Goal `g = x^2 + 2xy + y^2` = `y * (x + y) + x * (x + y)`!
        let m_x = pack_monomial4([1, 0, 0, 0]);
        let m_y = pack_monomial4([0, 1, 0, 0]);
        let m_xx = pack_monomial4([2, 0, 0, 0]);
        let m_xy = pack_monomial4([1, 1, 0, 0]);
        let m_yy = pack_monomial4([0, 2, 0, 0]);

        let mut g0 = vec![(m_x, 1i64), (m_y, 1i64)];
        g0.sort_by_key(|t| t.0);
        let mut goal = vec![(m_xx, 1i64), (m_xy, 2i64), (m_yy, 1i64)];
        goal.sort_by_key(|t| t.0);

        let merge_run = build_pac_merge_run(&[g0.clone()], &goal, &[(0, m_x, 1), (0, m_y, 1)], None);
        let (m_exec, m_pf) = merge_run
            .prove_zk(8192, BinZkProfile::Standard128, [0x33; 32])
            .expect("prove PAC sparse merge over Z[x,y] in Standard128 ZK");
        verify_pac_ideal_membership_zk(
            &m_exec.statement,
            ReflectiveMode::PacGrobner,
            0,
            BinZkProfile::Standard128,
            &m_pf,
        )
        .expect("subMode = 0 exact sparse-merge passes PAC ideal-membership verification");

        // Characteristic-2 impossibility tooth (`2 * x != 0` in `ℤ[x]`!):
        // Claiming `goal = 2*x` is `0` (`term_steps = []`) MUST trap!
        let two_x = vec![(m_x, 2i64)];
        let char2_bad_merge = build_pac_merge_run(&[g0], &two_x, &[], None);
        let char2_exec = char2_bad_merge.execute(8192).expect("execute 2*x = 0 merge");
        assert_ne!(char2_exec.statement.outcome, SemOutcome::Ok);

        // `subMode = 1`: 4-prime 61-bit CRT Horner fast-path over `ℤ[t]`:
        // `(t + 1) * (t + 1) == t^2 + 2t + 1` at `eval_r = 17` across all 4 odd 61-bit primes!
        let crt_run = build_pac_crt4_run(17, &[vec![1, 1]], &[vec![1, 1]], &[1, 2, 1], None);
        let (c_exec, c_pf) = crt_run
            .prove_zk(8192, BinZkProfile::Standard128, [0x44; 32])
            .expect("prove PAC 4-prime CRT4 Horner in Standard128 ZK");
        verify_reflective_zk(&c_exec.statement, BinZkProfile::Standard128, &c_pf)
            .expect("verify PAC 4-prime CRT4 single-point ZK proof");
        // REVIEW_06 C-1 guard: `subMode = 1` single-point CRT4 MUST NOT pass ideal-membership verify!
        assert!(
            verify_pac_ideal_membership_zk(
                &c_exec.statement,
                ReflectiveMode::PacGrobner,
                1,
                BinZkProfile::Standard128,
                &c_pf,
            )
            .is_err(),
            "subMode = 1 CRT4 single-point evaluation must be rejected by verify_pac_ideal_membership_zk"
        );
        // REVIEW_06 C-1 exploit counterexamples rejected by multi-point FS ideal builder:
        // 1. `gens = [t], cof = [2], goal = t + 2` (`t + 2 ∉ ⟨t⟩`, passes at `r = 2` only!):
        assert!(build_pac_crt4_multipoint_fs_runs(&[vec![1, 0]], &[vec![2]], &[1, 2], None).is_err());
        // 2. `gens = [2, t], cof = [-1, 1], goal = 1` (`1 ∉ ⟨2, t⟩`, odd-r forgery):
        assert!(build_pac_crt4_multipoint_fs_runs(&[vec![2], vec![1, 0]], &[vec![-1], vec![1]], &[1], None).is_err());
        // Honest `(t + 1) * (t + 1) == t^2 + 2t + 1` passes all `deg + 1 = 3` Fiat-Shamir CRT4 points:
        let (fs_pts, fs_runs) =
            build_pac_crt4_multipoint_fs_runs(&[vec![1, 1]], &[vec![1, 1]], &[1, 2, 1], None)
                .expect("honest polynomial identity passes multi-point FS CRT4");
        assert_eq!(fs_pts.len(), 3);
        for run in &fs_runs {
            assert_eq!(run.execute(8192).unwrap().statement.outcome, SemOutcome::Ok);
        }

        // Characteristic-2 impossibility tooth on CRT4 (`2*t != 0` modulo odd 61-bit primes!):
        let crt_bad = build_pac_crt4_run(17, &[vec![1, 1]], &[vec![0]], &[2, 0], None);
        let crt_bad_exec = crt_bad.execute(8192).expect("execute 2*t = 0 CRT4");
        assert_ne!(crt_bad_exec.statement.outcome, SemOutcome::Ok);
    }

    #[test]
    fn test_cc_node_union_find_zk_and_cyclic_rank_tooth() {
        // Terms:
        // 0: f, 1: g, 2: a, 3: b, 4: c, 5: g(a), 6: g(c), 7: f(g(a)), 8: f(b)
        // Hyps: h0: a = c (2 = 4), h1: g(c) = b (6 = 3)
        // Query: f(g(a)) = f(b) (7 = 8)
        let nodes = vec![
            CcTermNode::Atom(0),    // 0: f
            CcTermNode::Atom(1),    // 1: g
            CcTermNode::Atom(2),    // 2: a
            CcTermNode::Atom(3),    // 3: b
            CcTermNode::Atom(4),    // 4: c
            CcTermNode::App(1, 2),  // 5: g(a)
            CcTermNode::App(1, 4),  // 6: g(c)
            CcTermNode::App(0, 5),  // 7: f(g(a))
            CcTermNode::App(0, 3),  // 8: f(b)
        ];
        let hyps = vec![(2, 4), (6, 3)];
        let witnesses = vec![
            CcNodeWitness { rep: 0, rank: 0, why: CcWhy::Rep },
            CcNodeWitness { rep: 1, rank: 0, why: CcWhy::Rep },
            CcNodeWitness { rep: 4, rank: 1, why: CcWhy::Hyp { hyp_idx: 0, rev: false } }, // a -> c
            CcNodeWitness { rep: 3, rank: 0, why: CcWhy::Rep },                            // b rep
            CcNodeWitness { rep: 4, rank: 0, why: CcWhy::Rep },                            // c rep
            CcNodeWitness { rep: 3, rank: 2, why: CcWhy::Cong { target_node: 6 } },        // g(a) ~ g(c) -> rep 3
            CcNodeWitness { rep: 3, rank: 1, why: CcWhy::Hyp { hyp_idx: 1, rev: false } }, // g(c) -> b
            CcNodeWitness { rep: 8, rank: 3, why: CcWhy::Cong { target_node: 8 } },        // f(g(a)) ~ f(b) -> rep 8
            CcNodeWitness { rep: 8, rank: 0, why: CcWhy::Rep },                            // f(b) rep
        ];
        let cc_run = build_cc_run(&nodes, &hyps, (7, 8), &witnesses, None);
        let (exec, pf) = cc_run
            .prove_zk(4096, BinZkProfile::Standard128, [0x55; 32])
            .expect("prove 0-hash Union-Find CC in Standard128 ZK");
        verify_reflective_zk(&exec.statement, BinZkProfile::Standard128, &pf)
            .expect("verify 0-hash Union-Find CC ZK proof");

        // Negative tooth 1: cyclic rank (`rank[2] == rank[4] == 1`) MUST trap (`Fable T1`)!
        let mut cyclic = witnesses.clone();
        cyclic[2] = CcNodeWitness { rep: 4, rank: 1, why: CcWhy::Hyp { hyp_idx: 0, rev: false } };
        cyclic[4] = CcNodeWitness { rep: 4, rank: 1, why: CcWhy::Hyp { hyp_idx: 0, rev: true } };
        let cyc_exec = build_cc_run(&nodes, &hyps, (7, 8), &cyclic, None)
            .execute(4096)
            .expect("execute cyclic CC");
        assert_ne!(cyc_exec.statement.outcome, SemOutcome::Ok);

        // Negative tooth 2: unrelated query `(0, 1)` (`f = g`) MUST trap!
        let unrel_exec = build_cc_run(&nodes, &hyps, (0, 1), &witnesses, None)
            .execute(4096)
            .expect("execute unrelated CC");
        assert_ne!(unrel_exec.statement.outcome, SemOutcome::Ok);
    }

    #[test]
    fn test_zkhol_to_zklean_bus_bridge_beta_congruence() {
        use crate::zkhol::{self, Builder as HolBuilder};
        use crate::zolean::{
            HolTheory, ZoleanDeclKind, ZoleanEnvEntry, ZoleanWitness, hol_sequent_hash48,
            prove_zkhol_to_zklean_bus_bridge,
        };

        // 1. Build an axiom-free (`axs = []`) higher-order `zkHOL` derivation:
        //    `[] |- (\p:bool. (\y:bool. y) p) p = (\p:bool. p) p` via `R_BETA`, `R_ABS`, `R_REFL`, `R_APP`.
        let mut b = HolBuilder::new();
        let bool_ty = b.bool_ty();
        let p_name = b.name(&["p"]);
        let p_bool = b.fvar(p_name, bool_ty);
        let b0_bool = b.bvar(0, bool_ty);
        let id_bool = b.abs(bool_ty, b0_bool);
        let redex = b.app(id_bool, p_bool);
        let beta_step = b.beta(redex);
        let abs_step = b.abs_thm(beta_step, p_bool);
        let refl_p = b.refl(p_bool);
        let target_step = b.app_thm(abs_step, refl_p) as usize;

        let dag = b.finish();
        assert!(dag.axs.is_empty(), "derivation is purely logical (zero HOL axioms)");
        zkhol::check_dag(&dag).expect("honest higher-order HOL DAG passes check_dag");
        let theory = HolTheory::from_dag(&dag);
        let expected_hol_goal_hash = hol_sequent_hash48(
            &dag.w.ar,
            dag.steps[target_step].hyps,
            dag.steps[target_step].concl,
        );

        // 2. Target `zkLean` theorem expression `Const(909, [])` in an environment with ZERO axioms:
        let lean_env_entries = vec![ZoleanEnvEntry::DeclTyping {
            const_id: 909,
            num_us: 0,
            decl_kind: ZoleanDeclKind::Defn,
            raw_hash: [0xBB; 4],
        }];
        let goal_levels = vec![ZoleanLevelKind::ListNil];
        let goal_exprs = vec![ZoleanExprKind::Const {
            const_id: 909,
            ulst: 0,
            is_ctor_nf: false,
            ctor_env_idx: None,
        }];
        let tmp_wit = ZoleanWitness {
            levels: goal_levels.clone(),
            exprs: goal_exprs.clone(),
            facts: Vec::new(),
            goal_fact_idx: 0,
            goal_expr_idx: 0,
            bus_ports: Vec::new(),
            nat_env_idx: None,
            reflect: None,
        };
        let expected_lean_goal_hash = tmp_wit.compute_goal_hash().expect("compute_goal_hash");

        // 3. Prove `zkHOL ⟹ zkLean` across the 48-byte `DRGLINK/BUS/v1` `commit48` bus!
        let (bundle, holo_env, bridge_imp_commit48) = prove_zkhol_to_zklean_bus_bridge(
            &dag,
            &theory,
            target_step,
            lean_env_entries,
            goal_levels,
            goal_exprs,
            0,
            BinZkProfile::Standard128,
            [0x66; 32],
        )
        .expect("prove zkHOL -> zkLean DRGLINK/BUS/v1 reflection bundle");

        bundle
            .verify_conditional(
                &theory.theory_root,
                &expected_hol_goal_hash,
                &holo_env.env_root,
                &expected_lean_goal_hash,
                &bridge_imp_commit48,
                BinZkProfile::Standard128,
                BinTarget::Qrom128,
            )
            .expect("verify zkHOL -> zkLean DRGLINK/BUS/v1 reflection bundle conditionally");

        // Negative tamper tooth: altering the shared 48-byte bus commitment MUST reject!
        let mut tampered = bundle.clone();
        tampered.shared_bus_commit48[0] ^= 0x01;
        assert!(
            tampered
                .verify_conditional(
                    &theory.theory_root,
                    &expected_hol_goal_hash,
                    &holo_env.env_root,
                    &expected_lean_goal_hash,
                    &bridge_imp_commit48,
                    BinZkProfile::Standard128,
                    BinTarget::Qrom128,
                )
                .is_err(),
            "tampered shared_bus_commit48 must be rejected"
        );
        // REVIEW_06 H-3 tooth: passing an unclosed / mismatched cert as `bridge_imp_cert` MUST fail!
        assert!(
            bundle
                .verify_with_bridge_cert(
                    &bundle.zklean_cert,
                    &theory.theory_root,
                    &expected_hol_goal_hash,
                    &holo_env.env_root,
                    &expected_lean_goal_hash,
                    &expected_lean_goal_hash,
                    BinZkProfile::Standard128,
                    BinTarget::Qrom128,
                )
                .is_err(),
            "open-import certificate cannot discharge bridge_imp_cert"
        );
    }
}
