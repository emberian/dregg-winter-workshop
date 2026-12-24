// SPDX-License-Identifier: AGPL-3.0-or-later
//! `POST /v1/lab/zolean/prove`: reflective tactic checkers and an in-circuit custom inductive,
//! each executed on the SemVm, proved in hiding zero knowledge and verified.
//!
//! Tactics:
//! - `u64_lrat_forall`, `farkas_lia`, `pac_grobner_z`, `union_find_cc` run on
//!   `reflective_tactics.sembook` (`panzk_zkvm::reflective_tactics`): `R_lrat_rup` (`R_1..R_4`),
//!   `R_farkas_lia` (`R_5..R_6`), `R_pac_grobner` (`R_7..R_9`, `R_13..R_14`) and `R_cc_node` (`R_10`).
//! - `swar_custom_inductive` compiles a user `#IND/#CTOR/#REC` block plus a theorem against the
//!   bundled Lean 4 corpus environment and checks it with `R_17..R_23` (and the theorem with `R_0`)
//!   of `zklean_semvm.sembook` (`panzk_zkvm::zolean_export::compile_custom_inductive_and_theorem`).
//!
//! Body: `{"tactic": "...", "trap": null | "<trap>", "profile": "standard128" | "everyday80"}`.
//! Each trap is a certificate the checker must refuse, mapped onto the code path that refuses it.
//! `"tamper_proof"` (every tactic) flips one byte of an honest proof before verification.

use std::time::Instant;

use dsig_binfield::{BinTarget, BinZkProfile};
use panzk_zkvm::reflective_tactics::{
    build_cc_run, build_farkas_lia_run, build_lrat_rup_run, build_pac_crt4_run, build_pac_merge_run,
    build_u64_roundtrip_forall_lrat_cnf_and_steps, neg_lit, pack_monomial4, reflective_tactics_program,
    verify_pac_ideal_membership_zk, verify_reflective_zk, CcNodeWitness, CcTermNode, CcWhy,
    PreparedReflectiveRun, ReflectiveProblem, SparsePolyZ,
};
use panzk_zkvm::sem_vm::{SemExecution, SemOutcome, SemVmProgram, SemVmZkProof};
use panzk_zkvm::zolean::{
    zklean_semvm_program, ZoleanCert, ZoleanDeclKind, ZoleanEnvEntry, ZoleanProof,
};
use panzk_zkvm::zolean_export::{
    compile_custom_inductive_and_theorem, HolographicExportEnv, LeanExportFile,
};
use base64::{engine::general_purpose::STANDARD as BASE64, Engine};
use serde_json::{json, Map, Value};

use super::{bad_request, hex, ms_since, str_field};

/// The Lean 4 kernel `.export` corpus the custom inductive is checked against (the same file the
/// crate's own custom-inductive tests use as their base environment).
const LEAN4_CORPUS_EXPORT: &str =
    include_str!("../../../../../panzk/crates/panzk-zkvm/src/zolean_corpus.export");

/// Tactic names accepted in `tactic`.
pub const TACTICS: &[&str] = &[
    "u64_lrat_forall",
    "farkas_lia",
    "pac_grobner_z",
    "union_find_cc",
    "swar_custom_inductive",
];

/// Traps accepted for `tactic`.
pub fn traps_for(tactic: &str) -> &'static [&'static str] {
    match tactic {
        "u64_lrat_forall" => &["sat", "tamper_proof"],
        "farkas_lia" => &["sat", "nonpositive", "tamper_proof"],
        "pac_grobner_z" => &["char2", "single_point", "tamper_proof"],
        "union_find_cc" => &["cyclic_rank", "unrelated_query", "tamper_proof"],
        "swar_custom_inductive" => &[
            "nonpositive",
            "forged_iota",
            "smuggled_axiom",
            "shadow_const_id",
            "tamper_proof",
        ],
        _ => &[],
    }
}

pub fn handle_prove(body: &Value) -> (u16, Value) {
    let Some(tactic) = str_field(body, "tactic") else {
        return bad_request(format!("missing \"tactic\"; one of {TACTICS:?}"));
    };
    if !TACTICS.contains(&tactic) {
        return bad_request(format!("unknown tactic {tactic:?}; one of {TACTICS:?}"));
    }
    let trap = match body.get("trap") {
        None | Some(Value::Null) => None,
        Some(Value::String(s)) => {
            if !traps_for(tactic).contains(&s.as_str()) {
                return bad_request(format!(
                    "trap {s:?} does not apply to {tactic}; traps for it: {:?}",
                    traps_for(tactic)
                ));
            }
            Some(s.as_str())
        }
        Some(_) => return bad_request("\"trap\" must be a string or null"),
    };
    let (profile, profile_name) = match str_field(body, "profile").unwrap_or("standard128") {
        "standard128" => (BinZkProfile::Standard128, "standard128"),
        "everyday80" => (BinZkProfile::Everyday80, "everyday80"),
        other => {
            return bad_request(format!(
                "unknown profile {other:?}; one of [\"standard128\", \"everyday80\"]"
            ))
        }
    };
    let artifacts = super::bool_field(body, "include_artifacts");
    let mut resp = if tactic == "swar_custom_inductive" {
        run_custom_inductive(trap, profile, artifacts)
    } else {
        run_reflective(reflective_instance(tactic, trap), trap, profile, artifacts)
    };
    resp.insert("tactic".into(), json!(tactic));
    resp.insert("trap".into(), json!(trap));
    resp.insert("profile".into(), json!(profile_name));
    resp.insert("traps_available".into(), json!(traps_for(tactic)));
    (200, Value::Object(resp))
}

// ------------------------------------------------------------------------------------------------
// Reflective tactics (`reflective_tactics.sembook`)
// ------------------------------------------------------------------------------------------------

/// Which verifier the honest proof goes to. Both check it against the instance's own problem.
#[derive(Clone)]
enum ReflectiveVerifier {
    /// `verify_reflective_zk`.
    Plain,
    /// `verify_pac_ideal_membership_zk`, for the claim that `goal` is in the ideal of `gens`.
    PacIdeal { gens: Vec<SparsePolyZ>, goal: SparsePolyZ },
}

impl ReflectiveVerifier {
    /// The membership claim of a sparse-merge run.
    fn ideal_of(run: &PreparedReflectiveRun) -> Self {
        let ReflectiveProblem::PolyIdeal { gens, goal } = &run.problem else {
            unreachable!("a sparse-merge run is about ideal membership")
        };
        Self::PacIdeal { gens: gens.clone(), goal: goal.clone() }
    }
}

struct ReflectiveInstance {
    statement: String,
    rule: &'static str,
    run: PreparedReflectiveRun,
    fuel: u64,
    verifier: ReflectiveVerifier,
    notes: Vec<String>,
}

/// The fixed demo certificates. Each honest instance and refuter mirrors the corresponding
/// `panzk_zkvm::reflective_tactics::tests` case.
fn reflective_instance(tactic: &str, trap: Option<&str>) -> ReflectiveInstance {
    match tactic {
        "u64_lrat_forall" => {
            let (mut cnf, steps) = build_u64_roundtrip_forall_lrat_cnf_and_steps();
            let shape = format!(
                "258 vars, {} clauses, {} RUP steps",
                cnf.len(),
                steps.len()
            );
            let statement = if trap == Some("sat") {
                // Unit clause `[mask_1]` replaced by `[¬mask_1]`: `repack(1) = 0 != 1` is now a
                // model, so the CNF is satisfiable and no refutation of it exists.
                cnf[0] = vec![neg_lit(0)];
                format!(
                    "CNF.Unsat of u64RoundtripNegCnf with unit clause 0 flipped to ¬mask_1 \
                     (satisfiable; {shape}, same LRAT trace)"
                )
            } else {
                format!("∀ x : UInt64, u64_roundtrip x  (CNF.Unsat u64RoundtripNegCnf: {shape})")
            };
            ReflectiveInstance {
                statement,
                rule: "R_lrat_rup (R_1..R_4)",
                run: build_lrat_rup_run(&cnf, &steps, None),
                fuel: 1 << 20,
                verifier: ReflectiveVerifier::Plain,
                notes: vec![
                    "standalone R_lrat_rup proof of the Tseitin bitblast refutation; the \
                     DRGLINK/BUS/v1 link into a .zolean theorem certificate is not run here"
                        .into(),
                ],
            }
        }
        "farkas_lia" => {
            // Rows are `a · (x, y) <= b`.
            let (rows, lambda, statement): (Vec<(Vec<i64>, i64)>, [u32; 2], String) = match trap {
                Some("sat") => (
                    vec![(vec![1, -1], 2), (vec![-1, 1], 1)],
                    [1, 1],
                    "{x - y ≤ 2, -x + y ≤ 1} has no integer solution, λ = (1, 1) \
                     (false: the system is satisfiable, λ·b = 3 ≥ 0)"
                        .into(),
                ),
                Some("nonpositive") => (
                    vec![(vec![1, -1], -2), (vec![-1, 1], -1)],
                    [0, 0],
                    "{x - y ≤ -2, -x + y ≤ -1} has no integer solution, λ = (0, 0) \
                     (all multipliers zero: λ·b = 0 is not negative)"
                        .into(),
                ),
                _ => (
                    vec![(vec![1, -1], -2), (vec![-1, 1], -1)],
                    [1, 1],
                    "{x - y ≤ -2, -x + y ≤ -1} has no integer solution, λ = (1, 1): \
                     λ·A = 0 and λ·b = -3 < 0"
                        .into(),
                ),
            };
            ReflectiveInstance {
                statement,
                rule: "R_farkas_lia + R_farkas_col (R_5..R_6)",
                run: build_farkas_lia_run(2, &rows, &lambda, None),
                fuel: 4096,
                verifier: ReflectiveVerifier::Plain,
                notes: vec![
                    "multipliers are unsigned 30-bit words in the arena layout, so a negative \
                     multiplier is unrepresentable; the nonpositive trap uses all-zero multipliers"
                        .into(),
                ],
            }
        }
        "pac_grobner_z" => {
            let m_x = pack_monomial4([1, 0, 0, 0]);
            let m_y = pack_monomial4([0, 1, 0, 0]);
            let m_xx = pack_monomial4([2, 0, 0, 0]);
            let m_xy = pack_monomial4([1, 1, 0, 0]);
            let m_yy = pack_monomial4([0, 2, 0, 0]);
            let mut g0 = vec![(m_x, 1i64), (m_y, 1i64)];
            g0.sort_by_key(|t| t.0);
            match trap {
                Some("single_point") => ReflectiveInstance {
                    // `2 · t = t + 2` holds at `t = 2` only; `t + 2 ∉ ⟨t⟩` in `ℤ[t]`.
                    statement: "t + 2 ∈ ⟨t⟩ in ℤ[t] via cofactor 2, checked at the single \
                                point t = 2 (CRT4 subMode 1; false over ℤ[t])"
                        .into(),
                    rule: "R_pac_grobner subMode 1 (R_9, R_14 CRT4 Horner)",
                    run: build_pac_crt4_run(2, &[vec![1, 0]], &[vec![2]], &[1, 2], None),
                    fuel: 8192,
                    verifier: ReflectiveVerifier::PacIdeal {
                        gens: vec![vec![(m_x, 1)]],
                        goal: vec![(pack_monomial4([0; 4]), 2), (m_x, 1)],
                    },
                    notes: vec![
                        "the single-point evaluation identity proves and verifies as a plain \
                         reflective proof of that identity (plain_verify_accepted); the \
                         ideal-membership verifier refuses it"
                            .into(),
                    ],
                },
                Some("char2") => {
                    // `(x + y)·x + (x + y)·y = x² + 2xy + y²`, which equals `x² + y²` only mod 2.
                    let mut goal = vec![(m_xx, 1i64), (m_yy, 1i64)];
                    goal.sort_by_key(|t| t.0);
                    let run = build_pac_merge_run(&[g0], &goal, &[(0, m_x, 1), (0, m_y, 1)], None);
                    ReflectiveInstance {
                        statement: "x² + y² ∈ ⟨x + y⟩ in ℤ[x, y] via cofactors (x, y) \
                                    (holds only in characteristic 2: the 2xy residual survives over ℤ)"
                            .into(),
                        rule: "R_pac_grobner subMode 0 (R_7..R_8, R_13 exact sparse merge)",
                        verifier: ReflectiveVerifier::ideal_of(&run),
                        run,
                        fuel: 8192,
                        notes: Vec::new(),
                    }
                }
                _ => {
                    let mut goal = vec![(m_xx, 1i64), (m_xy, 2i64), (m_yy, 1i64)];
                    goal.sort_by_key(|t| t.0);
                    let run = build_pac_merge_run(&[g0], &goal, &[(0, m_x, 1), (0, m_y, 1)], None);
                    ReflectiveInstance {
                        statement: "x² + 2xy + y² ∈ ⟨x + y⟩ in ℤ[x, y] via cofactors (x, y)".into(),
                        rule: "R_pac_grobner subMode 0 (R_7..R_8, R_13 exact sparse merge)",
                        verifier: ReflectiveVerifier::ideal_of(&run),
                        run,
                        fuel: 8192,
                        notes: Vec::new(),
                    }
                }
            }
        }
        "union_find_cc" => {
            // 0: f, 1: g, 2: a, 3: b, 4: c, 5: g(a), 6: g(c), 7: f(g(a)), 8: f(b).
            let nodes = vec![
                CcTermNode::Atom(0),
                CcTermNode::Atom(1),
                CcTermNode::Atom(2),
                CcTermNode::Atom(3),
                CcTermNode::Atom(4),
                CcTermNode::App(1, 2),
                CcTermNode::App(1, 4),
                CcTermNode::App(0, 5),
                CcTermNode::App(0, 3),
            ];
            let hyps = vec![(2, 4), (6, 3)];
            let w = |rep, rank, why| CcNodeWitness { rep, rank, why };
            let mut witnesses = vec![
                w(0, 0, CcWhy::Rep),
                w(1, 0, CcWhy::Rep),
                w(4, 1, CcWhy::Hyp { hyp_idx: 0, rev: false }),
                w(3, 0, CcWhy::Rep),
                w(4, 0, CcWhy::Rep),
                w(3, 2, CcWhy::Cong { target_node: 6 }),
                w(3, 1, CcWhy::Hyp { hyp_idx: 1, rev: false }),
                w(8, 3, CcWhy::Cong { target_node: 8 }),
                w(8, 0, CcWhy::Rep),
            ];
            let mut query = (7, 8);
            let statement = match trap {
                Some("cyclic_rank") => {
                    witnesses[2] = w(4, 1, CcWhy::Hyp { hyp_idx: 0, rev: false });
                    witnesses[4] = w(4, 1, CcWhy::Hyp { hyp_idx: 0, rev: true });
                    "a = c, g(c) = b ⊢ f(g(a)) = f(b), with a cyclic union-find witness \
                     (rank[a] = rank[c] = 1, each justified by the other)"
                }
                Some("unrelated_query") => {
                    query = (0, 1);
                    "a = c, g(c) = b ⊢ f = g (not entailed)"
                }
                _ => "a = c, g(c) = b ⊢ f(g(a)) = f(b)",
            };
            ReflectiveInstance {
                statement: statement.into(),
                rule: "R_cc_node (R_10)",
                run: build_cc_run(&nodes, &hyps, query, &witnesses, None),
                fuel: 4096,
                verifier: ReflectiveVerifier::Plain,
                notes: Vec::new(),
            }
        }
        _ => unreachable!("tactic validated by handle_prove"),
    }
}

fn outcome_str(o: SemOutcome) -> &'static str {
    match o {
        SemOutcome::Ok => "Ok",
        SemOutcome::OutOfFuel => "OutOfFuel",
        SemOutcome::Trap => "Trap",
    }
}

fn words_hex(words: &[u64]) -> String {
    let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    hex(&bytes)
}

/// `{region_name: activations}` for every region that ran, keyed by the book's own region names.
fn region_histogram(prog: &SemVmProgram, exec: &SemExecution) -> Map<String, Value> {
    let mut hist = Map::new();
    for (region, &count) in prog.regions().iter().zip(&exec.activation_counts) {
        if count > 0 {
            hist.insert(region.name.clone(), json!(count));
        }
    }
    hist
}

/// Execution summary fields shared by both books.
fn exec_fields(out: &mut Map<String, Value>, prog: &SemVmProgram, exec: &SemExecution) {
    let total: usize = exec.activation_counts.iter().sum();
    out.insert("semvm_activations".into(), json!(total));
    out.insert("region_histogram".into(), Value::Object(region_histogram(prog, exec)));
    out.insert("regions_total".into(), json!(prog.regions().len()));
    out.insert(
        "active_regions".into(),
        json!(exec.activation_counts.iter().filter(|&&c| c > 0).count()),
    );
    out.insert("hash_ops".into(), json!(exec.hash_ops.len()));
    out.insert("arena_cells".into(), json!(exec.arena_words.len() / 2));
    out.insert("outcome".into(), json!(outcome_str(exec.statement.outcome)));
    out.insert("fuel_limit".into(), json!(exec.statement.fuel_limit));
    out.insert(
        "fuel_used".into(),
        json!(exec.statement.fuel_limit.saturating_sub(exec.statement.fuel_out)),
    );
}

/// Fields of a run that produced no SemVm execution.
fn no_exec_fields(out: &mut Map<String, Value>) {
    out.insert("semvm_activations".into(), json!(0));
    out.insert("region_histogram".into(), json!({}));
    out.insert("outcome".into(), Value::Null);
}

fn set_verdict(
    out: &mut Map<String, Value>,
    accepted: bool,
    refusal: Option<String>,
    stage: Option<&str>,
) {
    out.insert("accepted".into(), json!(accepted));
    out.insert("refusal".into(), json!(refusal));
    out.insert("refusal_stage".into(), json!(stage));
}

/// Flips one bit of the middle byte, returning `(offset, before, after)`.
fn flip_middle_byte(bytes: &mut [u8]) -> (usize, u8, u8) {
    let off = bytes.len() / 2;
    let before = bytes[off];
    bytes[off] ^= 0x01;
    (off, before, bytes[off])
}

fn run_reflective(
    inst: ReflectiveInstance,
    trap: Option<&str>,
    profile: BinZkProfile,
    artifacts: bool,
) -> Map<String, Value> {
    let prog = reflective_tactics_program();
    let mut out = Map::new();
    out.insert("statement".into(), json!(inst.statement));
    out.insert("rule".into(), json!(inst.rule));
    out.insert("sembook".into(), json!("reflective_tactics.sembook"));
    out.insert("book_digest".into(), json!(hex(prog.book_digest())));
    out.insert("stmt_digest".into(), json!(words_hex(&inst.run.stmt_digest)));
    out.insert("stmt_cells".into(), json!(inst.run.stmt_cells));
    out.insert("notes".into(), json!(inst.notes));
    out.insert("prove_ms".into(), Value::Null);
    out.insert("verify_ms".into(), Value::Null);
    out.insert("proof_bytes".into(), Value::Null);

    let t_exec = Instant::now();
    let exec = match inst.run.execute(inst.fuel) {
        Ok(e) => e,
        Err(e) => {
            out.insert("exec_ms".into(), json!(ms_since(t_exec)));
            no_exec_fields(&mut out);
            set_verdict(&mut out, false, Some(format!("{e:?}")), Some("execute"));
            return out;
        }
    };
    out.insert("exec_ms".into(), json!(ms_since(t_exec)));
    exec_fields(&mut out, prog, &exec);

    // The prover re-executes and refuses a trapped run itself.
    let t_prove = Instant::now();
    let proved = inst.run.prove_zk(inst.fuel, profile, [0u8; 32]);
    out.insert("prove_ms".into(), json!(ms_since(t_prove)));
    let (exec_p, pf) = match proved {
        Ok(v) => v,
        Err(e) => {
            set_verdict(&mut out, false, Some(format!("{e:?}")), Some("prove"));
            return out;
        }
    };
    let mut bytes = pf.to_bytes();
    out.insert("proof_bytes".into(), json!(bytes.len()));

    let verify = |stmt, pf: &SemVmZkProof| match &inst.verifier {
        ReflectiveVerifier::Plain => verify_reflective_zk(&inst.run.problem, stmt, profile, pf),
        ReflectiveVerifier::PacIdeal { gens, goal } => {
            verify_pac_ideal_membership_zk(gens, goal, stmt, profile, pf)
        }
    }
    .map_err(|e| format!("{e:?}"));

    if trap == Some("single_point") {
        let plain = verify_reflective_zk(&inst.run.problem, &exec_p.statement, profile, &pf);
        out.insert("plain_verify_accepted".into(), json!(plain.is_ok()));
    }

    let t_verify = Instant::now();
    let verdict = if trap == Some("tamper_proof") {
        let (off, before, after) = flip_middle_byte(&mut bytes);
        out.insert(
            "tamper".into(),
            json!({"offset": off, "byte_before": before, "byte_after": after}),
        );
        match SemVmZkProof::from_bytes(&bytes) {
            None => Err(("SemVmZkProof::from_bytes rejected the tampered encoding".to_string(), "decode")),
            Some(tampered) => verify(&exec_p.statement, &tampered).map_err(|e| (e, "verify")),
        }
    } else {
        verify(&exec_p.statement, &pf).map_err(|e| (e, "verify"))
    };
    out.insert("verify_ms".into(), json!(ms_since(t_verify)));
    if artifacts {
        // Export the exact candidate, including the bit flip on a tamper run.
        out.insert("proof_b64".into(), Value::String(BASE64.encode(bytes)));
        let stmt = &exec_p.statement;
        out.insert("public_statement".into(), json!({
            "entry_region": stmt.entry_region.to_string(),
            "arg0": stmt.arg0.to_string(), "arg1": stmt.arg1.to_string(),
            "fuel_limit": stmt.fuel_limit.to_string(), "fuel_out": stmt.fuel_out.to_string(),
            "pre_root_hex": words_hex(&stmt.pre_root),
            "ret0": stmt.ret0.to_string(), "outcome": outcome_str(stmt.outcome),
            "settled_root_hex": words_hex(&stmt.settled_root),
        }));
    }
    match verdict {
        Ok(()) => set_verdict(&mut out, true, None, None),
        Err((msg, stage)) => set_verdict(&mut out, false, Some(msg), Some(stage)),
    }
    out
}

// ------------------------------------------------------------------------------------------------
// Custom inductive (`zklean_semvm.sembook` `R_17..R_23`)
// ------------------------------------------------------------------------------------------------

/// `.export` line builder allocating fresh ids from 10 000 (disjoint from the corpus ids).
/// Copied from `ExportSnippetBuilder` in `panzk_zkvm::zolean_export::tests`.
struct ExportSnippet {
    buf: String,
    next_n: u32,
    next_e: u32,
    next_rr: u32,
}

impl ExportSnippet {
    fn new(prefix: &str) -> Self {
        let mut buf = String::from(prefix);
        if !buf.ends_with('\n') {
            buf.push('\n');
        }
        Self { buf, next_n: 10_000, next_e: 10_000, next_rr: 10_000 }
    }

    fn ns(&mut self, parent: u32, s: &str) -> u32 {
        let id = self.next_n;
        self.next_n += 1;
        self.buf.push_str(&format!("{id} #NS {parent} {s}\n"));
        id
    }

    fn expr(&mut self, body: String) -> u32 {
        let id = self.next_e;
        self.next_e += 1;
        self.buf.push_str(&format!("{id} {body}\n"));
        id
    }

    fn bvar(&mut self, i: u64) -> u32 {
        self.expr(format!("#EV {i}"))
    }

    fn cnst(&mut self, name: u32, us: &[u32]) -> u32 {
        let mut s = format!("#EC {name}");
        for u in us {
            s.push_str(&format!(" {u}"));
        }
        self.expr(s)
    }

    fn app(&mut self, f: u32, a: u32) -> u32 {
        self.expr(format!("#EA {f} {a}"))
    }

    fn apps(&mut self, mut f: u32, args: &[u32]) -> u32 {
        for &a in args {
            f = self.app(f, a);
        }
        f
    }

    fn lam(&mut self, bname: u32, ty: u32, body: u32) -> u32 {
        self.expr(format!("#EL #BD {bname} {ty} {body}"))
    }

    fn pi(&mut self, bname: u32, ty: u32, body: u32) -> u32 {
        self.expr(format!("#EP #BD {bname} {ty} {body}"))
    }

    fn lit_nat(&mut self, n: u64) -> u32 {
        self.expr(format!("#ELN {n}"))
    }

    fn rr(&mut self, ctor: u32, nfields: u16, rhs: u32) -> u32 {
        let id = self.next_rr;
        self.next_rr += 1;
        self.buf.push_str(&format!("{id} #RR {ctor} {nfields} {rhs}\n"));
        id
    }

    #[allow(clippy::too_many_arguments)]
    fn ind(&mut self, name: u32, ty: u32, np: u16, ni: u16, ctors: &[u32], is_rec: bool) {
        self.buf.push_str(&format!("#IND {name} {ty} {np} {ni} 1 {name} {}", ctors.len()));
        for c in ctors {
            self.buf.push_str(&format!(" {c}"));
        }
        self.buf.push_str(&format!(" {} 0 0 0\n", u8::from(is_rec)));
    }

    fn ctor(&mut self, name: u32, ty: u32, ind: u32, cidx: u16, np: u16, nf: u16) {
        self.buf.push_str(&format!("#CTOR {name} {ty} {ind} {cidx} {np} {nf}\n"));
    }

    #[allow(clippy::too_many_arguments)]
    fn rec(&mut self, name: u32, ty: u32, ind: u32, np: u16, ni: u16, nminors: u16, rrs: &[u32], lps: &[u32]) {
        self.buf.push_str(&format!("#REC {name} {ty} 1 {ind} {np} {ni} 1 {nminors} {}", rrs.len()));
        for r in rrs {
            self.buf.push_str(&format!(" {r}"));
        }
        self.buf.push_str(" 0");
        for lp in lps {
            self.buf.push_str(&format!(" {lp}"));
        }
        self.buf.push('\n');
    }

    fn thm(&mut self, name: u32, ty: u32, val: u32) {
        self.buf.push_str(&format!("#THM {name} {ty} {val}\n"));
    }
}

// Corpus ids used below: names `Eq = 20`, `Eq.refl = 26`, binder names `x = 5`, `motive = 28`,
// `t = 29`, `α = 4`; levels `5 = 1`, `1 = u`; expressions `29 = Prop`, `64 = Type`,
// `0 = Sort u`, `65 = Nat`.

/// `inductive CustomBox (α : Type) : Type | mk (x : α)` with its recursor and
/// `thm_box_get : CustomBox.rec (fun _ => Nat) (fun x => x) (CustomBox.mk Nat 7) = 7`.
/// Mirrors "HONEST #3" of `zolean_custom_inductive_escrow_mynat_box_propunit_zk_e2e`.
fn custom_box_export() -> String {
    let mut bx = ExportSnippet::new(LEAN4_CORPUS_EXPORT);
    let n_box = bx.ns(0, "CustomBox");
    let n_bmk = bx.ns(n_box, "mk");
    let n_brec = bx.ns(n_box, "rec");
    let n_bthm = bx.ns(0, "thm_box_get");
    let e_box = bx.cnst(n_box, &[]);
    let e_bmk = bx.cnst(n_bmk, &[]);
    let xb0 = bx.bvar(0);
    let xb1 = bx.bvar(1);
    let xb2 = bx.bvar(2);
    let ty_box = bx.pi(4, 64, 64);
    let box_b1 = bx.app(e_box, xb1);
    let ty_bmk_1 = bx.pi(5, xb0, box_b1);
    let ty_bmk = bx.pi(4, 64, ty_bmk_1);
    bx.ind(n_box, ty_box, 1, 0, &[n_bmk], false);
    bx.ctor(n_bmk, ty_bmk, n_box, 0, 1, 1);
    let box_b0 = bx.app(e_box, xb0);
    let bx_mot = bx.pi(29, box_b0, 0);
    let bmk_a_x = bx.apps(e_bmk, &[xb2, xb0]);
    let bx_m0_ret = bx.app(xb1, bmk_a_x);
    let bx_m0 = bx.pi(5, xb1, bx_m0_ret);
    let box_b2 = bx.app(e_box, xb2);
    let bx_fin = bx.app(xb2, xb0);
    let bx_rt0 = bx.pi(29, box_b2, bx_fin);
    let bx_rt1 = bx.pi(5, bx_m0, bx_rt0);
    let bx_rt2 = bx.pi(28, bx_mot, bx_rt1);
    let bx_rt = bx.pi(4, 64, bx_rt2);
    let bx_rhs_b = bx.app(xb1, xb0);
    let bx_rhs_1 = bx.lam(5, xb2, bx_rhs_b);
    let bx_rhs_2 = bx.lam(5, bx_m0, bx_rhs_1);
    let bx_rhs_3 = bx.lam(28, bx_mot, bx_rhs_2);
    let bx_rhs = bx.lam(4, 64, bx_rhs_3);
    let bx_rr = bx.rr(n_bmk, 1, bx_rhs);
    bx.rec(n_brec, bx_rt, n_box, 1, 0, 1, &[bx_rr], &[1]);
    let bx_rec_1 = bx.cnst(n_brec, &[5]);
    let box_nat = bx.app(e_box, 65);
    let bx_mot_nat = bx.lam(29, box_nat, 65);
    let bx_id_nat = bx.lam(5, 65, xb0);
    let lit7 = bx.lit_nat(7);
    let bmk_nat_7 = bx.apps(e_bmk, &[65, lit7]);
    let bx_lhs = bx.apps(bx_rec_1, &[65, bx_mot_nat, bx_id_nat, bmk_nat_7]);
    let eq1 = bx.cnst(20, &[5]);
    let rfl1 = bx.cnst(26, &[5]);
    let thm_ty = bx.apps(eq1, &[65, bx_lhs, lit7]);
    let thm_pf = bx.apps(rfl1, &[65, lit7]);
    bx.thm(n_bthm, thm_ty, thm_pf);
    bx.buf
}

/// `inductive Bad : Type | mk : (Bad → Nat) → Bad` (negative occurrence) with a dummy theorem.
/// Follows "REFUTER #1a" of `zolean_custom_inductive_adversarial_soundness_kill_refuters`.
fn nonpositive_bad_export() -> String {
    let mut r = ExportSnippet::new(LEAN4_CORPUS_EXPORT);
    let n_bad = r.ns(0, "Bad");
    let n_bmk = r.ns(n_bad, "mk");
    let n_brec = r.ns(n_bad, "rec");
    let n_bthm = r.ns(0, "thm_bad_dummy");
    let e_bad = r.cnst(n_bad, &[]);
    let e_bmk = r.cnst(n_bmk, &[]);
    let b0 = r.bvar(0);
    let b1 = r.bvar(1);
    let b2 = r.bvar(2);
    let bad_to_nat = r.pi(5, e_bad, 65);
    let ty_bad_mk = r.pi(5, bad_to_nat, e_bad);
    r.ind(n_bad, 64, 0, 0, &[n_bmk], true);
    r.ctor(n_bmk, ty_bad_mk, n_bad, 0, 0, 1);
    let bad_mot = r.pi(29, e_bad, 0);
    let bad_mk_b0 = r.app(e_bmk, b0);
    let bad_m0_ret = r.app(b1, bad_mk_b0);
    let bad_m0 = r.pi(5, bad_to_nat, bad_m0_ret);
    let bad_fin = r.app(b2, b0);
    let bad_rt0 = r.pi(29, e_bad, bad_fin);
    let bad_rt1 = r.pi(5, bad_m0, bad_rt0);
    let bad_rt = r.pi(28, bad_mot, bad_rt1);
    let bad_rhs_b = r.app(b1, b0);
    let bad_rhs_1 = r.lam(5, bad_to_nat, bad_rhs_b);
    let bad_rhs_2 = r.lam(5, bad_m0, bad_rhs_1);
    let bad_rhs = r.lam(28, bad_mot, bad_rhs_2);
    let bad_rr = r.rr(n_bmk, 1, bad_rhs);
    r.rec(n_brec, bad_rt, n_bad, 0, 0, 1, &[bad_rr], &[1]);
    let lit0 = r.lit_nat(0);
    let eq1 = r.cnst(20, &[5]);
    let rfl1 = r.cnst(26, &[5]);
    let dummy_ty = r.apps(eq1, &[65, lit0, lit0]);
    let dummy_pf = r.apps(rfl1, &[65, lit0]);
    r.thm(n_bthm, dummy_ty, dummy_pf);
    r.buf
}

fn run_custom_inductive(trap: Option<&str>, profile: BinZkProfile, artifacts: bool) -> Map<String, Value> {
    let prog = zklean_semvm_program();
    let mut out = Map::new();
    out.insert("rule".into(), json!("R_17..R_23 (custom_ind_root) + R_0 (theorem)"));
    out.insert("sembook".into(), json!("zklean_semvm.sembook"));
    out.insert("book_digest".into(), json!(hex(prog.book_digest())));
    out.insert("prove_ms".into(), Value::Null);
    out.insert("verify_ms".into(), Value::Null);
    out.insert("proof_bytes".into(), Value::Null);
    out.insert(
        "notes".into(),
        json!([
            "the base environment is the bundled Lean 4 corpus .export with zero entries for the \
             custom inductive; the verifier pins its env_root and the theorem's goal hash",
            "nonpositive is refused by compile_custom_inductive_and_theorem before any SemVm run; \
             forging that witness past the compiler needs the crate's test-only unchecked compiler"
        ]),
    );

    let (ind, rec, thm, export) = if trap == Some("nonpositive") {
        out.insert(
            "statement".into(),
            json!("inductive Bad : Type | mk : (Bad → Nat) → Bad  (Bad occurs negatively)"),
        );
        ("Bad", "Bad.rec", "thm_bad_dummy", nonpositive_bad_export())
    } else {
        let mut s = String::from(
            "inductive CustomBox (α : Type) : Type | mk (x : α);  \
             theorem thm_box_get : CustomBox.rec (fun _ => Nat) (fun x => x) (CustomBox.mk Nat 7) = 7",
        );
        match trap {
            Some("forged_iota") => s.push_str("  [ι-rule RHS of CustomBox.mk replaced by the inductive's type]"),
            Some("smuggled_axiom") => s.push_str("  [extra Axiom leaf appended to the environment delta]"),
            Some("shadow_const_id") => s.push_str("  [ind_id set to 31, shadowing a base constant]"),
            _ => {}
        }
        out.insert("statement".into(), json!(s));
        ("CustomBox", "CustomBox.rec", "thm_box_get", custom_box_export())
    };

    let t_setup = Instant::now();
    let base = LeanExportFile::parse(LEAN4_CORPUS_EXPORT)
        .and_then(|f| HolographicExportEnv::from_trusted_lean_export(&f));
    let file = LeanExportFile::parse(&export);
    out.insert("setup_ms".into(), json!(ms_since(t_setup)));
    let (base_env, file) = match (base, file) {
        (Ok(b), Ok(f)) => (b, f),
        (Err(e), _) | (_, Err(e)) => {
            no_exec_fields(&mut out);
            set_verdict(&mut out, false, Some(format!("{e:?}")), Some("parse"));
            return out;
        }
    };
    let base_root = base_env.env_root();
    out.insert("base_env_root".into(), json!(hex(&base_root)));

    let t_compile = Instant::now();
    let compiled = compile_custom_inductive_and_theorem(&base_env, &file, ind, rec, &[1], thm, None);
    out.insert("compile_ms".into(), json!(ms_since(t_compile)));
    let compiled = match compiled {
        Ok(c) => c,
        Err(e) => {
            no_exec_fields(&mut out);
            set_verdict(&mut out, false, Some(format!("{e:?}")), Some("compile"));
            return out;
        }
    };
    out.insert("ind_id".into(), json!(compiled.ind_id));
    out.insert("rec_id".into(), json!(compiled.rec_id));
    out.insert("ctor_ids".into(), json!(compiled.ctor_ids));
    out.insert("ext_env_root".into(), json!(hex(&compiled.ext_env_root)));
    out.insert("goal_expr_hash".into(), json!(hex(&compiled.goal_expr_hash)));

    let mut wit = compiled.witness.clone();
    match trap {
        Some("forged_iota") => wit.rec_insts[0].rhs_exprs[0] = wit.ind_type_expr,
        Some("smuggled_axiom") => wit.delta_entries.push(ZoleanEnvEntry::DeclTyping {
            const_id: 999_999,
            num_us: 0,
            decl_kind: ZoleanDeclKind::Axiom,
            raw_hash: [7; 4],
        }),
        Some("shadow_const_id") => wit.ind_id = 31,
        _ => {}
    }

    let t_exec = Instant::now();
    let executed = wit.execute_on(prog, &base_env.holo);
    out.insert("exec_ms".into(), json!(ms_since(t_exec)));
    match executed {
        Ok((exec, _)) => exec_fields(&mut out, prog, &exec),
        Err(e) => {
            no_exec_fields(&mut out);
            set_verdict(&mut out, false, Some(format!("{e:?}")), Some("execute"));
            return out;
        }
    }

    // The prover re-executes and refuses a trapped run itself.
    let t_prove = Instant::now();
    let proved = ZoleanCert::prove_zklean_custom_inductive_zk(&base_env.holo, &wit, profile, [0u8; 32]);
    out.insert("prove_ms".into(), json!(ms_since(t_prove)));
    let cert = match proved {
        Ok(c) => c,
        Err(e) => {
            set_verdict(&mut out, false, Some(format!("{e:?}")), Some("prove"));
            return out;
        }
    };
    let proof_len = match &cert.proof {
        ZoleanProof::Zk(pf) => pf.to_bytes().len(),
        ZoleanProof::BinPcs(pf) => pf.to_bytes().len(),
    };
    let mut cert_bytes = cert.to_bytes();
    out.insert("proof_bytes".into(), json!(proof_len));
    out.insert("cert_bytes".into(), json!(cert_bytes.len()));

    let t_verify = Instant::now();
    let verdict = if trap == Some("tamper_proof") {
        let (off, before, after) = flip_middle_byte(&mut cert_bytes);
        out.insert(
            "tamper".into(),
            json!({"offset": off, "byte_before": before, "byte_after": after, "of": "certificate encoding"}),
        );
        match ZoleanCert::from_bytes(&cert_bytes) {
            None => Err(("ZoleanCert::from_bytes rejected the tampered encoding".to_string(), "decode")),
            Some(t) => t
                .verify_with_declared_inductive(&base_root, &compiled.goal_expr_hash, profile, BinTarget::Qrom128)
                .map_err(|e| (format!("{e:?}"), "verify")),
        }
    } else {
        cert.verify_with_declared_inductive(&base_root, &compiled.goal_expr_hash, profile, BinTarget::Qrom128)
            .map_err(|e| (format!("{e:?}"), "verify"))
    };
    out.insert("verify_ms".into(), json!(ms_since(t_verify)));
    if artifacts {
        // ZoleanCert::to_bytes appends the encoded proof as the final length-prefixed field.
        // Include it once, with its offset so readers can extract the exact candidate.
        out.insert("proof_offset".into(), json!(cert_bytes.len() - proof_len));
        out.insert("cert_b64".into(), Value::String(BASE64.encode(cert_bytes)));
    }
    match verdict {
        Ok(()) => set_verdict(&mut out, true, None, None),
        Err((msg, stage)) => set_verdict(&mut out, false, Some(msg), Some(stage)),
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn prove(body: Value) -> Value {
        let (status, v) = handle_prove(&body);
        assert_eq!(status, 200, "{v}");
        if !super::super::bool_field(&body, "include_artifacts") || v["proof_bytes"].is_null() {
            assert!(v.get("proof_b64").is_none() && v.get("cert_b64").is_none());
        }
        for key in [
            "tactic", "trap", "accepted", "refusal", "semvm_activations", "region_histogram",
            "proof_bytes", "prove_ms", "verify_ms", "statement", "rule",
        ] {
            assert!(v.get(key).is_some(), "missing {key} in {v}");
        }
        v
    }

    fn assert_accepted(v: &Value) {
        assert_eq!(v["accepted"], json!(true), "{v}");
        assert!(v["refusal"].is_null());
        assert!(v["proof_bytes"].as_u64().unwrap() > 0);
        assert!(v["semvm_activations"].as_u64().unwrap() > 0);
        assert!(!v["region_histogram"].as_object().unwrap().is_empty());
    }

    fn assert_refused(v: &Value, stage: &str) {
        assert_eq!(v["accepted"], json!(false), "{v}");
        assert!(v["refusal"].as_str().is_some_and(|s| !s.is_empty()), "{v}");
        assert_eq!(v["refusal_stage"], json!(stage), "{v}");
    }

    #[test]
    fn lrat_forall_proves_and_sat_and_tamper_refuse() {
        let v = prove(json!({"tactic": "u64_lrat_forall"}));
        assert_accepted(&v);
        assert!(v["statement"].as_str().unwrap().starts_with("∀ x : UInt64"));
        let v = prove(json!({"tactic": "u64_lrat_forall", "trap": "sat"}));
        assert_refused(&v, "prove");
        assert_eq!(v["outcome"], json!("Trap"));
        let v = prove(json!({"tactic": "u64_lrat_forall", "trap": "tamper_proof"}));
        assert!(v["tamper"].is_object());
        assert_eq!(v["accepted"], json!(false), "{v}");
    }

    #[test]
    fn farkas_proves_and_traps_refuse() {
        let v = prove(json!({"tactic": "farkas_lia", "include_artifacts": true}));
        assert_accepted(&v);
        let wire = BASE64.decode(v["proof_b64"].as_str().unwrap()).unwrap();
        assert_eq!(wire.len(), v["proof_bytes"].as_u64().unwrap() as usize);
        let proof = SemVmZkProof::from_bytes(&wire).unwrap();
        let inst = reflective_instance("farkas_lia", None);
        let statement = inst.run.execute(inst.fuel).unwrap().statement;
        verify_reflective_zk(&inst.run.problem, &statement, BinZkProfile::Standard128, &proof).unwrap();
        for trap in ["sat", "nonpositive"] {
            let v = prove(json!({"tactic": "farkas_lia", "trap": trap, "include_artifacts": true}));
            assert_refused(&v, "prove");
        }
        let v = prove(json!({"tactic": "farkas_lia", "trap": "tamper_proof", "include_artifacts": true}));
        let wire = BASE64.decode(v["proof_b64"].as_str().unwrap()).unwrap();
        assert_eq!(wire[v["tamper"]["offset"].as_u64().unwrap() as usize], v["tamper"]["byte_after"].as_u64().unwrap() as u8);
        assert_eq!(v["accepted"], json!(false), "{v}");
    }

    #[test]
    fn pac_proves_and_char2_single_point_refuse() {
        assert_accepted(&prove(json!({"tactic": "pac_grobner_z", "profile": "everyday80"})));
        assert_refused(&prove(json!({"tactic": "pac_grobner_z", "trap": "char2"})), "prove");
        let v = prove(json!({"tactic": "pac_grobner_z", "trap": "single_point"}));
        assert_refused(&v, "verify");
        assert_eq!(v["plain_verify_accepted"], json!(true));
        let v = prove(json!({"tactic": "pac_grobner_z", "trap": "tamper_proof"}));
        assert_eq!(v["accepted"], json!(false), "{v}");
    }

    #[test]
    fn cc_proves_and_traps_refuse() {
        assert_accepted(&prove(json!({"tactic": "union_find_cc"})));
        for trap in ["cyclic_rank", "unrelated_query"] {
            assert_refused(&prove(json!({"tactic": "union_find_cc", "trap": trap})), "prove");
        }
        let v = prove(json!({"tactic": "union_find_cc", "trap": "tamper_proof"}));
        assert_eq!(v["accepted"], json!(false), "{v}");
    }

    #[test]
    fn custom_inductive_proves_and_traps_refuse() {
        let v = prove(json!({"tactic": "swar_custom_inductive", "include_artifacts": true}));
        let cert = BASE64.decode(v["cert_b64"].as_str().unwrap()).unwrap();
        let parsed = ZoleanCert::from_bytes(&cert).unwrap();
        let ZoleanProof::Zk(proof) = parsed.proof else { panic!("expected a ZK proof") };
        assert_eq!(&cert[v["proof_offset"].as_u64().unwrap() as usize..], proof.to_bytes());
        assert_accepted(&v);
        assert!(v["region_histogram"].as_object().unwrap().len() >= 2);
        assert_refused(&prove(json!({"tactic": "swar_custom_inductive", "trap": "nonpositive"})), "compile");
        for trap in ["forged_iota", "smuggled_axiom", "shadow_const_id"] {
            let v = prove(json!({"tactic": "swar_custom_inductive", "trap": trap}));
            assert_refused(&v, "prove");
            assert_eq!(v["outcome"], json!("Trap"));
        }
        let v = prove(json!({"tactic": "swar_custom_inductive", "trap": "tamper_proof"}));
        assert_eq!(v["accepted"], json!(false), "{v}");
    }

    #[test]
    fn bad_inputs_are_400() {
        assert_eq!(handle_prove(&json!({})).0, 400);
        assert_eq!(handle_prove(&json!({"tactic": "nope"})).0, 400);
        assert_eq!(handle_prove(&json!({"tactic": "farkas_lia", "trap": "char2"})).0, 400);
        assert_eq!(handle_prove(&json!({"tactic": "farkas_lia", "trap": 3})).0, 400);
        assert_eq!(handle_prove(&json!({"tactic": "farkas_lia", "profile": "x"})).0, 400);
    }

    #[test]
    fn routed_through_lab_router() {
        let (status, v) = super::super::route_waiting(
            "POST",
            "/v1/lab/zolean/prove",
            br#"{"tactic": "union_find_cc", "trap": null}"#,
        );
        assert_eq!(status, 200, "{v}");
        assert_eq!(v["accepted"], json!(true));
        assert_eq!(v["route"], json!("/v1/lab/zolean/prove"));
        let (status, _) = super::super::route_waiting(
            "POST",
            "/v1/lab/zolean/prove",
            br#"{"tactic": "union_find_cc", "trap": "sat"}"#,
        );
        assert_eq!(status, 400);
    }
}
