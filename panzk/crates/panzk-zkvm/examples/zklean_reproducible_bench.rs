//! Reproducible `zkLean` benchmark (`one_add_one` + `u64_roundtrip`) over Lean 4 kernel `.export`
//! files, timing hiding proofs (`ZKU1`, `Standard128` / `Everyday80`, `Qrom128`).
//!
//! Every row prints what its proof establishes and what it takes on trust. In short:
//!
//! * Regime 1 checks the Lean proof term of the theorem (for `u64_roundtrip`, the term of the
//!   `forall x : UInt64` statement) inside the universal `zklean_semvm` book. Every `Init`
//!   declaration before the benchmark theorems is an environment entry taken on trust by type.
//! * Regime 2 proves one run of a 75-row book on public inputs. The `forall x : UInt64` statement
//!   follows from that run only through a Lean theorem checked by Lean itself, outside any proof.
//! * Regime 3A checks each `#DEF`/`#THM` body of `one_add_one`'s cone against the declarations
//!   before it. `#IND`/`#CTOR`/`#REC` headers are environment entries taken on trust.
//! * Regime 3B compiles and executes the whole cone natively and proves a sample (or all of it).
//!
//! All proofs here use fixed seeds so runs are comparable. Nothing in these statements is secret;
//! a proof of a private witness needs a fresh secret seed.
//!
//! Usage:
//!   cargo run --release -p panzk-zkvm --example zklean_reproducible_bench -- [flags]
//!
//! Flags:
//!   --export <path>          `.export` file (default: `panzk/benchmarks/zklean_reproducible/bench_theorems.export`)
//!   --one-export <path>      `one_add_one.export` (default: beside it)
//!   --regime <1|2|3|3a|3b|all>  Which regime(s) to run (default: `all`)
//!   --skip-prove             Compile and execute natively only: no proof is produced or checked
//!   --no-e80                 `Standard128` only (skip `Everyday80`)
//!   --m1                     Enable the `PureM1Optimizer` pass inside `ZoleanDerivationCompiler`
//!   --cold-prove-all         Regime 3B: prove every declaration (default: a stratified sample)
//!   --cold-prove-sample <N>  Regime 3B: size of that sample (default 32; 0 = native execution only)
//!   --cold-limit <N>         Regime 3B: only the first N `#DEF`/`#THM` declarations
//!   --dump-certs <dir>       Write Regime 1 certificates there
//!   `DSIG_THREADS=<N>` pins the worker count.

use std::env;
use std::fs;
use std::path::PathBuf;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use dsig_binfield::{BinDigest, BinTarget, BinZkProfile};
use dsig_slab::zk::ZkSlabOpening;
use panzk_zkvm::proof_compiler::{ProofCompiler, digest48_hex};
use panzk_zkvm::reflective_tactics::{
    REFLECTIVE_TACTICS_SEMBOOK, build_lrat_rup_run, build_u64_roundtrip_forall_lrat_cnf_and_steps,
    build_u64_roundtrip_forall_lrat_run, extract_goal_sub_ast,
    prove_u64_roundtrip_forall_lrat_linked_zolean, reflective_tactics_program,
    verify_reflective_zk,
};
use panzk_zkvm::sem_vm::{SemExecution, SemOutcome, SemVmProgram, SemHidingPolicy, SemProveOptions};
use panzk_zkvm::zolean::{ZoleanCert, ZoleanProof, ZoleanWitness, zklean_semvm_program};
use panzk_zkvm::zolean_export::{
    CompiledZoleanDecl, ExportDecl, HolographicExportEnv, LeanExportFile, ZoleanDerivationCompiler,
};

const U64_ROUNDTRIP_FORALL_SEMBOOK: &[u8] =
    include_bytes!("../../../benchmarks/zklean_reproducible/u64_roundtrip_forall_symbolic.sembook");

const U64_ROUNDTRIP_BOOK_DIGEST_HEX: &str =
    "61a15fbf962a57b132dbc11ea2f3d706fe16dd906d09c0210af9fbd50e65f38a6027ad95a03b93278fc97fd630d06a9b";

const CANON_MASK_WORD: u64 = 0x00FF_00FF_00FF_00FF;

struct Cli {
    export_path: PathBuf,
    one_export_path: PathBuf,
    regime: String,
    skip_prove: bool,
    cold_limit: Option<usize>,
    cold_prove_all: bool,
    cold_prove_sample: usize,
    everyday80: bool,
    enable_m1: bool,
    dump_certs_dir: Option<PathBuf>,
}

fn parse_cli() -> Cli {
    let bench_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../benchmarks/zklean_reproducible");
    let mut cli = Cli {
        export_path: bench_dir.join("bench_theorems.export"),
        one_export_path: bench_dir.join("one_add_one.export"),
        regime: "all".to_owned(),
        skip_prove: false,
        cold_limit: None,
        cold_prove_all: false,
        cold_prove_sample: 32,
        everyday80: true,
        enable_m1: false,
        dump_certs_dir: None,
    };
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--export" => {
                if let Some(p) = args.next() {
                    cli.export_path = PathBuf::from(p);
                }
            }
            "--one-export" => {
                if let Some(p) = args.next() {
                    cli.one_export_path = PathBuf::from(p);
                }
            }
            "--regime" => {
                if let Some(r) = args.next() {
                    cli.regime = r;
                }
            }
            "--skip-prove" => cli.skip_prove = true,
            "--no-e80" => cli.everyday80 = false,
            "--m1" => cli.enable_m1 = true,
            "--cold-prove-all" => cli.cold_prove_all = true,
            "--cold-prove-sample" => {
                if let Some(n) = args.next() {
                    if let Ok(v) = n.parse() {
                        cli.cold_prove_sample = v;
                    }
                }
            }
            "--dump-certs" => {
                if let Some(p) = args.next() {
                    cli.dump_certs_dir = Some(PathBuf::from(p));
                }
            }
            "--cold-limit" => {
                if let Some(n) = args.next() {
                    cli.cold_limit = n.parse().ok();
                }
            }
            other => {
                eprintln!("unknown flag: {other}");
                std::process::exit(2);
            }
        }
    }
    cli
}

fn assert_uniform_zk(cert: &ZoleanCert) {
    assert!(
        matches!(
            &cert.proof,
            ZoleanProof::Zk(pf) if matches!(pf.opening, ZkSlabOpening::Uniform(_))
        ),
        "expected a proof with the uniform hiding opening"
    );
}

/// Print what a regime's proofs establish and what they rest on.
fn print_trust(proves: &str, trusted: &[&str]) {
    println!("  proves         : {proves}");
    for (i, t) in trusted.iter().enumerate() {
        let head = if i == 0 { "  trusted        :" } else { "                  " };
        println!("{head} - {t}");
    }
}

/// The goal a verifier of `decl_name` expects, and where it came from.
///
/// For a declaration without universe parameters it is the hash of the type as the `.export`
/// file states it, lowered directly and independently of the derivation compiler; the compiled
/// goal must equal it. A universe-polymorphic declaration is checked at the closed levels the
/// compiler was given, so the goal is that instance's hash as the compiler reports it.
fn expected_goal(
    env: &HolographicExportEnv,
    file: &LeanExportFile,
    decl_name: &str,
    compiled: &CompiledZoleanDecl,
) -> (BinDigest, &'static str) {
    match env.decl_type_hash_in_file(file, decl_name) {
        Ok(h) => {
            assert_eq!(
                h, compiled.goal_expr_hash,
                "{decl_name}: compiled goal is not the type stated in the .export"
            );
            (h, "type as stated in the .export")
        }
        Err(_) => (compiled.goal_expr_hash, "level-0 instance, hash from the compiler"),
    }
}

/// The environment `decl_name` is checked in: every declaration strictly before it and nothing
/// else. In particular the declaration is not an entry of its own environment, so no certificate
/// against this root can cite the statement it claims to prove.
fn prefix_env(file: &LeanExportFile, decl_name: &str, lvls: &[u64]) -> HolographicExportEnv {
    let env = HolographicExportEnv::from_trusted_lean_export_prefix_for_target(file, decl_name, lvls)
        .unwrap_or_else(|e| panic!("prefix environment before {decl_name} failed: {e:?}"));
    assert!(
        env.const_id(decl_name).is_none(),
        "{decl_name} must not be an entry of the environment it is checked in"
    );
    env
}

fn format_exec_summary(exec: &SemExecution) -> (usize, usize, usize, usize) {
    let total_acts: usize = exec.activation_counts.iter().sum();
    let active_regions = exec.activation_counts.iter().filter(|&&c| c > 0).count();
    let hash_calls = exec.hash_ops.len();
    let arena_cells = exec.arena_words.len() / 2;
    (total_acts, active_regions, hash_calls, arena_cells)
}

fn run_regime1_theorem(
    env: &HolographicExportEnv,
    file: &LeanExportFile,
    thm_name: &str,
    skip_prove: bool,
    run_e80: bool,
    enable_m1: bool,
    seed_tag: u8,
    dump_certs_dir: Option<&PathBuf>,
) {
    println!("\n--- Regime 1: {thm_name} (universal zklean_semvm book, Init prefix environment) ---");

    let tc0 = Instant::now();
    let compiled = ZoleanDerivationCompiler::compile_poly_theorem_with_options(
        env, file, thm_name, &[], None, enable_m1,
    )
    .unwrap_or_else(|e| panic!("compile_theorem({thm_name}) failed: {e:?}"));
    let compile_ms = tc0.elapsed().as_secs_f64() * 1e3;

    let to0 = Instant::now();
    let compiler = ProofCompiler::new();
    let (opt_wit, opt_stats) = compiler
        .compile(&env.holo, &compiled.witness)
        .unwrap_or_else(|e| panic!("ProofCompiler::compile({thm_name}) failed: {e:?}"));
    let opt_ms = to0.elapsed().as_secs_f64() * 1e3;

    let te0 = Instant::now();
    let (exec, goal_hash) = opt_wit
        .execute(&env.holo)
        .unwrap_or_else(|e| panic!("execute({thm_name}) failed: {e:?}"));
    let exec_ms = te0.elapsed().as_secs_f64() * 1e3;
    assert_eq!(exec.statement.outcome, SemOutcome::Ok);
    assert_eq!(goal_hash, compiled.goal_expr_hash);
    let env_root = env.env_root();
    let (want_goal, goal_src) = expected_goal(env, file, thm_name, &compiled);
    assert_eq!(goal_hash, want_goal);

    let (total_acts, active_regions, hash_calls, arena_cells) = format_exec_summary(&exec);
    let region_hist: Vec<String> = exec
        .activation_counts
        .iter()
        .enumerate()
        .filter(|&(_, &c)| c > 0)
        .map(|(i, &c)| format!("R{i}={c}"))
        .collect();

    println!("  goal_expr_hash : {} ({goal_src})", digest48_hex(&goal_hash));
    print_trust(
        "the Lean proof term of this theorem type-checks against the environment below (the \
         statement as written, every bound variable universal)",
        &[
            "soundness of the zklean_semvm book as a CIC checker",
            "every declaration of the environment root, by its stated type: definitions, \
             inductive types, recursors, and the Init lemmas the proof cites are NOT re-checked here",
            "the .export file is what Lean's kernel exported",
            "the verifier holds the environment root and the goal hash from its own copy of the .export",
        ],
    );
    println!(
        "  derivation     : lvls={} exprs={} facts={} (raw {}) cuts={} | beta={} delta={} zeta={} iota={} nat_arith={} eta={} pi={} | compile={:.2} ms",
        compiled.stats.levels,
        compiled.stats.exprs,
        compiled.stats.facts_pruned,
        compiled.stats.facts_emitted_raw,
        compiled.stats.cuts,
        compiled.stats.beta_steps,
        compiled.stats.delta_steps,
        compiled.stats.zeta_steps,
        compiled.stats.iota_steps,
        compiled.stats.nat_arith_steps,
        compiled.stats.eta_steps,
        compiled.stats.proof_irrel_steps,
        compile_ms,
    );
    println!(
        "  ProofCompiler  : rows {} -> {} (lvls {}->{}, exprs {}->{}, facts {}->{}, elim={}, merges={}, cuts={}) | opt={:.2} ms",
        opt_stats.total_rows_before(),
        opt_stats.total_rows_after(),
        opt_stats.levels_before,
        opt_stats.levels_after,
        opt_stats.exprs_before,
        opt_stats.exprs_after,
        opt_stats.facts_before,
        opt_stats.facts_after,
        opt_stats.scaffolding_elims,
        opt_stats.prop_dag_merges,
        opt_stats.cert_cuts_applied,
        opt_ms,
    );
    println!(
        "  sem_vm exec    : activations={} active_regions={}/{} hash_calls={} arena_cells={} fuel_used={} | exec={:.2} ms",
        total_acts,
        active_regions,
        exec.activation_counts.len(),
        hash_calls,
        arena_cells,
        exec.statement.fuel_limit - exec.statement.fuel_out,
        exec_ms,
    );
    println!("  region hist    : {}", region_hist.join(" "));

    if skip_prove {
        return;
    }

    let profiles: Vec<(&str, BinZkProfile, u8)> = if run_e80 {
        vec![
            ("Everyday80", BinZkProfile::Everyday80, seed_tag),
            ("Standard128", BinZkProfile::Standard128, seed_tag.wrapping_add(1)),
        ]
    } else {
        vec![("Standard128", BinZkProfile::Standard128, seed_tag.wrapping_add(1))]
    };

    for (label, profile, tag) in profiles {
        let tp0 = Instant::now();
        let cert = ZoleanCert::prove_zklean_zk(&env.holo, &opt_wit, profile, [tag; 32])
            .unwrap_or_else(|e| panic!("prove_zklean_zk({thm_name}, {label}) failed: {e:?}"));
        let prove_ms = tp0.elapsed().as_secs_f64() * 1e3;
        assert_uniform_zk(&cert);

        let bytes = cert.to_bytes();
        if let Some(dir) = dump_certs_dir {
            let _ = fs::create_dir_all(dir);
            let short = thm_name.rsplit('.').next().unwrap_or(thm_name);
            let fname = format!("{short}_{}.zolean", label.to_lowercase());
            let _ = fs::write(dir.join(fname), &bytes);
        }
        let dec = ZoleanCert::from_bytes(&bytes).expect("roundtrip decode .zolean");
        assert_eq!(dec, cert);

        let tv0 = Instant::now();
        dec.verify_closed(&env_root, &want_goal, profile, BinTarget::Qrom128)
            .unwrap_or_else(|e| panic!("verify_closed({thm_name}, {label}) failed: {e:?}"));
        let verify_ms = tv0.elapsed().as_secs_f64() * 1e3;

        println!(
            "  [{label:11}] Uniform ZK (Qrom128): prove={prove_ms:.2} ms | verify={verify_ms:.2} ms | proof={} B ({:.2} KiB)",
            bytes.len(),
            bytes.len() as f64 / 1024.0,
        );
    }
}

/// Regime 1B: universally quantified `forall x : UInt64, u64_roundtrip x` proved via
/// `R_lrat_rup` (`reflective_tactics.sembook`, 258-variable / 643-clause Tseitin bitblast +
/// 129-step LRAT UNSAT refutation) and linked across a salted 48-byte `DRGLINK/BUS/v1`
/// `BusPortDir::ImportHyp` commitment into `ZkLeanBench.u64_roundtrip`'s exact `goal_expr_hash`
/// against the unmodified `Init` prefix `EnvRoot` (zero synthetic axioms in `EnvRoot`).
fn run_regime1b_reflective_lrat(
    env: &HolographicExportEnv,
    file: &LeanExportFile,
    skip_prove: bool,
    run_e80: bool,
) {
    println!("\n======================================================================");
    println!("REGIME 1B — Reflective LRAT ∀ x : UInt64, u64_roundtrip x (R_lrat_rup + DRGLINK/BUS/v1 .zolean)");
    println!("======================================================================");

    let refl_prog = reflective_tactics_program();
    let bd_hex = digest48_hex(refl_prog.book_digest());
    let (cnf, steps) = build_u64_roundtrip_forall_lrat_cnf_and_steps();
    let standalone_run = build_u64_roundtrip_forall_lrat_run(None);

    let te0 = Instant::now();
    let exec_ok = standalone_run
        .execute(1 << 20)
        .expect("execute R_lrat_rup on u64RoundtripNegCnf");
    let exec_ms = te0.elapsed().as_secs_f64() * 1e3;
    assert_eq!(exec_ok.statement.outcome, SemOutcome::Ok);

    // Negative tooth: flipping `mask_1` makes the bitblasted formula SAT -> R_lrat_rup must reject.
    let mut sat_cnf = cnf.clone();
    sat_cnf[0] = vec![1];
    let bad_exec = build_lrat_rup_run(&sat_cnf, &steps, None)
        .execute(1 << 20)
        .expect("execute SAT tooth on R_lrat_rup");
    assert_ne!(bad_exec.statement.outcome, SemOutcome::Ok);

    let (total_acts, active_regions, hash_calls, arena_cells) = format_exec_summary(&exec_ok);
    let env_root = env.env_root();
    let want_goal = env
        .decl_type_hash_in_file(file, "ZkLeanBench.u64_roundtrip")
        .expect("ZkLeanBench.u64_roundtrip statement hash from .export");

    // Extract ONLY the closed statement AST of `ZkLeanBench.u64_roundtrip` (`∀ x : UInt64, ...`):
    let compiled = ZoleanDerivationCompiler::compile_poly_theorem_with_options(
        env,
        file,
        "ZkLeanBench.u64_roundtrip",
        &[],
        None,
        false,
    )
    .expect("lower ZkLeanBench.u64_roundtrip statement");
    let (goal_lvls, goal_exprs, goal_idx) = extract_goal_sub_ast(
        &compiled.witness.levels,
        &compiled.witness.exprs,
        compiled.witness.goal_expr_idx,
    );

    println!(
        "  sembook        : reflective_tactics.sembook ({} B, 15 regions) -> zklean_semvm.sembook",
        REFLECTIVE_TACTICS_SEMBOOK.len(),
    );
    println!("  book_digest    : {bd_hex}");
    println!("  env_root       : {} (0 synthetic axioms)", digest48_hex(&env_root));
    println!("  goal_expr_hash : {} (∀ x : UInt64, u64_roundtrip x)", digest48_hex(&want_goal));
    print_trust(
        "R_lrat_rup verifies a 129-step LRAT UNSAT refutation of the 258-variable, 643-clause \
         Tseitin bitblasting of (exists x : BitVec 64, repack (unpack x) != x), folds all \
         statement cells in-circuit into a salted 48-byte DRGLINK/BUS/v1 commitment, and links it \
         via BusPortDir::ImportHyp + ModusPonens into ZkLeanBench.u64_roundtrip against the \
         unmodified Init prefix EnvRoot",
        &[
            "soundness of reflective_tactics.sembook R_1..R_4 (lratRupBook_sound) and zklean_semvm.sembook",
            "the Lean theorem lratRupBook_u64_roundtrip_forall_sound (#assert_std_axioms, zero native_decide) \
             proving CNF.Unsat u64RoundtripNegCnf -> forall x : UInt64, u64_roundtrip x, represented on \
             ImportHyp slot 0 by its pinned bridge implication commitment",
            "the verifier checks the reflective statement digest against u64RoundtripNegCnf, the \
             pinned bridge commitment, the unmodified Init prefix EnvRoot, and goal_expr_hash",
        ],
    );
    println!(
        "  lrat trace     : vars=258 orig_clauses={} rup_steps={} | activations={total_acts} (active_regions={active_regions}, hashes={hash_calls}, arena_cells={arena_cells}) | goal_ast_exprs={} | native_exec={exec_ms:.2} ms | sat_tooth={:?}",
        cnf.len(),
        steps.len(),
        goal_exprs.len(),
        bad_exec.statement.outcome,
    );

    if skip_prove {
        return;
    }

    let profiles: Vec<(&str, BinZkProfile, u8)> = if run_e80 {
        vec![
            ("Everyday80", BinZkProfile::Everyday80, 0x41),
            ("Standard128", BinZkProfile::Standard128, 0x51),
        ]
    } else {
        vec![("Standard128", BinZkProfile::Standard128, 0x51)]
    };

    let refl_pred_const_id = 0x5245_464C_4C52_4154u64; // "REFLLRAT"
    for (label, profile, seed_tag) in profiles {
        // 1. Standalone 0-hash `R_lrat_rup` hiding Uniform ZK proof:
        let ts0 = Instant::now();
        let (_, standalone_pf) = standalone_run
            .prove_zk_with_fixed_seed_for_testing(1 << 20, profile, [seed_tag; 32])
            .expect("prove standalone R_lrat_rup");
        let standalone_prove_ms = ts0.elapsed().as_secs_f64() * 1e3;
        let standalone_bytes = standalone_pf.to_bytes();
        let tsv0 = Instant::now();
        verify_reflective_zk(&exec_ok.statement, profile, &standalone_pf)
            .expect("verify standalone R_lrat_rup");
        let standalone_ver_ms = tsv0.elapsed().as_secs_f64() * 1e3;

        // 2. Full `R_lrat_rup` (useBus=1) + `DRGLINK/BUS/v1` `.zolean` linked bundle:
        let tl0 = Instant::now();
        let (bundle, bridge_commit48) = prove_u64_roundtrip_forall_lrat_linked_zolean(
            &env.holo,
            goal_lvls.clone(),
            goal_exprs.clone(),
            goal_idx,
            refl_pred_const_id,
            profile,
            Some([seed_tag.wrapping_add(1); 32]),
        )
        .expect("prove linked R_lrat_rup + DRGLINK/BUS/v1 .zolean bundle");
        let linked_prove_ms = tl0.elapsed().as_secs_f64() * 1e3;

        let tlv0 = Instant::now();
        bundle
            .verify_conditional(
                &env_root,
                &want_goal,
                standalone_run.stmt_digest,
                &bridge_commit48,
                profile,
                BinTarget::Qrom128,
            )
            .expect("verify linked R_lrat_rup + DRGLINK/BUS/v1 .zolean bundle");
        let linked_ver_ms = tlv0.elapsed().as_secs_f64() * 1e3;
        let linked_bytes = bundle.total_bytes();

        println!(
            "  [{label:11}] R_lrat_rup standalone : prove={standalone_prove_ms:.2} ms | verify={standalone_ver_ms:.2} ms | proof={} B ({:.2} KiB)",
            standalone_bytes.len(),
            standalone_bytes.len() as f64 / 1024.0,
        );
        println!(
            "  [{label:11}] R_lrat_rup + .zolean  : prove={linked_prove_ms:.2} ms | verify={linked_ver_ms:.2} ms | bundle={} B ({:.2} KiB)",
            linked_bytes,
            linked_bytes as f64 / 1024.0,
        );
    }
}

/// Regime 2: one run of the 75-row `u64_roundtrip_forall_symbolic` book on the public canonical
/// byte-lane masks. The book checks that the eight lane masks tile the 64 wire positions exactly.
///
/// The proof is of that single run and nothing more. `forall x : UInt64, repack (unpack x) = x`
/// follows from the run's success by `u64ForallSymbolic_implies_u64_roundtrip`
/// (`PanZk.ZkLean.U64RoundtripFutamura`), a theorem Lean's own kernel checks on the machine that
/// builds it. That theorem is not inside any proof produced here, and no `.zolean` certificate
/// links the two: an earlier version of this regime "linked" them through two axioms it had put
/// in its own environment, which proved nothing and has been removed.
fn run_regime2_futamura(skip_prove: bool, run_e80: bool) {
    println!("\n======================================================================");
    println!("REGIME 2 — one run of the 75-row symbolic lane-partition book (public inputs)");
    println!("======================================================================");

    let fut_prog = SemVmProgram::from_lean_book_bytes(U64_ROUNDTRIP_FORALL_SEMBOOK)
        .expect("parse Lean-emitted u64_roundtrip_forall_symbolic.sembook");
    let bd_hex = digest48_hex(fut_prog.book_digest());
    assert_eq!(
        bd_hex, U64_ROUNDTRIP_BOOK_DIGEST_HEX,
        "u64_roundtrip_forall_symbolic.sembook book_digest pin mismatch"
    );
    let r0 = &fut_prog.regions()[0];
    println!(
        "  sembook        : u64_roundtrip_forall_symbolic.sembook ({} B)",
        U64_ROUNDTRIP_FORALL_SEMBOOK.len()
    );
    println!("  book_digest    : {bd_hex}");
    println!(
        "  circuit shape  : regions={} words={} and_rows={} mul_rows=0",
        fut_prog.regions().len(),
        r0.system.word_count,
        r0.system.row_offs.len() / 3,
    );
    print_trust(
        "the book, run on the two PUBLIC mask words 0x00FF00FF00FF00FF, returns 1. Both inputs \
         are in the public statement, so the proof hides nothing and a verifier could run the \
         75 rows itself",
        &[
            "for the universal statement: the Lean theorem u64ForallSymbolic_implies_u64_roundtrip, \
             checked by Lean's kernel natively and NOT inside this proof",
            "that the emitted book refines the Lean evaluator the theorem is stated over (SemReg.compile)",
            "the pinned book digest is the digest of the book that theorem is about",
            "so this row is not a proof check of the theorem: compare it with a kernel check in a \
             zkVM only through Regime 1",
        ],
    );

    // The honest canonical partition, and three inputs the book must refuse.
    let exec_ok = fut_prog
        .execute(0, CANON_MASK_WORD, CANON_MASK_WORD, 10, [0; 4], Vec::new())
        .expect("execute the canonical lane partition");
    assert_eq!(exec_ok.statement.outcome, SemOutcome::Ok);
    assert_eq!(exec_ok.statement.ret0, 1);

    let tooth_missing_bit = fut_prog
        .execute(0, 0x00FF_00FF_00FF_00FE, CANON_MASK_WORD, 10, [0; 4], Vec::new())
        .expect("tooth 1: missing bit 0");
    assert_ne!(tooth_missing_bit.statement.outcome, SemOutcome::Ok);

    let tooth_overlap = fut_prog
        .execute(0, 0x00FF_00FF_00FF_01FF, CANON_MASK_WORD, 10, [0; 4], Vec::new())
        .expect("tooth 2: overlapping lane 0/1");
    assert_ne!(tooth_overlap.statement.outcome, SemOutcome::Ok);

    let tooth_overflow7 = fut_prog
        .execute(0, CANON_MASK_WORD, 0x01FF_00FF_00FF_00FF, 10, [0; 4], Vec::new())
        .expect("tooth 3: lane 7 bit-64 overflow");
    assert_ne!(tooth_overflow7.statement.outcome, SemOutcome::Ok);
    println!(
        "  native exec    : canonical partition -> Ok(ret=1) | refused: missing_bit={:?} overlap={:?} overflow7={:?}",
        tooth_missing_bit.statement.outcome,
        tooth_overlap.statement.outcome,
        tooth_overflow7.statement.outcome,
    );

    if skip_prove {
        return;
    }

    let profiles: Vec<(&str, BinZkProfile, u8)> = if run_e80 {
        vec![
            ("Everyday80", BinZkProfile::Everyday80, 0x61),
            ("Standard128", BinZkProfile::Standard128, 0x71),
        ]
    } else {
        vec![("Standard128", BinZkProfile::Standard128, 0x71)]
    };

    for (label, profile, seed_base) in profiles {
        let ts0 = Instant::now();
        let sem_pf = fut_prog
            .prove(&exec_ok, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), [seed_base; 32]))
            .expect("prove the lane-partition run");
        let sem_prove_ms = ts0.elapsed().as_secs_f64() * 1e3;
        assert!(matches!(sem_pf.opening, ZkSlabOpening::Uniform(_)));
        let sem_bytes = sem_pf.to_bytes();
        let tsv0 = Instant::now();
        fut_prog
            .verify(&exec_ok.statement, &sem_pf, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain))
            .expect("verify the lane-partition run");
        let sem_ver_ms = tsv0.elapsed().as_secs_f64() * 1e3;

        println!(
            "  [{label:11}] one 75-row run  : prove={sem_prove_ms:.2} ms | verify={sem_ver_ms:.2} ms | proof={} B ({:.2} KiB)",
            sem_bytes.len(),
            sem_bytes.len() as f64 / 1024.0,
        );
    }
}

/// One `#DEF`/`#THM` of a cold cone, compiled against the declarations before it.
struct ColdDecl {
    name: String,
    env_root: BinDigest,
    goal: BinDigest,
    env: HolographicExportEnv,
    witness: ZoleanWitness,
}

/// Regime 3A: every `#DEF`/`#THM` of `one_add_one`'s transitive cone, each checked against the
/// environment of the declarations strictly before it.
fn run_regime3a_one_add_one_cold(
    one_export_path: &PathBuf,
    skip_prove: bool,
    run_e80: bool,
) {
    println!("\n======================================================================");
    println!("REGIME 3A — cold cone of one_add_one: each #DEF/#THM against its own prefix");
    println!("======================================================================");
    let t0 = Instant::now();
    let src = fs::read_to_string(one_export_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", one_export_path.display()));
    let file = LeanExportFile::parse(&src).expect("parse one_add_one.export");
    let parse_ms = t0.elapsed().as_secs_f64() * 1e3;

    let mut targets: Vec<(String, Vec<u64>)> = Vec::new();
    let (mut n_ind, mut n_ctor, mut n_rec, mut n_ax, mut n_other) = (0usize, 0usize, 0usize, 0usize, 0usize);
    for d in &file.decls {
        match d {
            ExportDecl::Def { name, lparams, .. } | ExportDecl::Thm { name, lparams, .. } => {
                let s = file.name_str(*name).expect("declaration name").to_owned();
                targets.push((s, vec![0u64; lparams.len()]));
            }
            ExportDecl::Inductive { .. } => n_ind += 1,
            ExportDecl::Ctor { .. } => n_ctor += 1,
            ExportDecl::Recursor { .. } => n_rec += 1,
            ExportDecl::Axiom { .. } => n_ax += 1,
            _ => n_other += 1,
        }
    }
    let n_poly = targets.iter().filter(|(_, l)| !l.is_empty()).count();
    println!(
        "  export         : {} ({} B, parse={parse_ms:.2} ms)",
        one_export_path.display(),
        src.len(),
    );
    println!(
        "  total decls    : {} = {} #DEF/#THM bodies checked + {n_ind} #IND + {n_ctor} #CTOR + {n_rec} #REC + {n_ax} #AX + {n_other} other, taken as given",
        file.decls.len(),
        targets.len(),
    );
    print_trust(
        "for each #DEF/#THM: its body has its stated type in the environment of the \
         declarations strictly before it (the declaration itself is not an entry of that \
         environment). One certificate per declaration, each under its own environment root; \
         nothing here chains those roots or aggregates the proofs",
        &[
            "soundness of the zklean_semvm book as a CIC checker",
            "every #IND/#CTOR/#REC header and recursor rule: copied from the .export into the \
             environment with no positivity, universe or recursor check",
            "any #AX in the file, by its stated type",
            "the .export file is what Lean's kernel exported",
            "a universe-polymorphic declaration is checked at all-zero levels only: an instance, \
             not the polymorphic statement",
        ],
    );
    if n_poly > 0 {
        println!("  level-0 only   : {n_poly} of {} targets are universe-polymorphic", targets.len());
    }

    let compiler = ProofCompiler::new();
    let mut cold: Vec<ColdDecl> = Vec::with_capacity(targets.len());
    let tc0 = Instant::now();
    let mut total_rows = 0usize;
    let mut total_acts = 0usize;
    let mut total_hashes = 0usize;

    // Any declaration that does not compile and execute stops the run: a skipped declaration
    // would be an unchecked one behind a label that says the cone was checked.
    for (name, lvls) in &targets {
        let env = prefix_env(&file, name, lvls);
        let comp = ZoleanDerivationCompiler::compile_poly_theorem_with_options(
            &env, &file, name, lvls, None, false,
        )
        .unwrap_or_else(|e| panic!("3A {name} (lvls={lvls:?}) does not compile against its prefix: {e:?}"));
        let (goal, _) = expected_goal(&env, &file, name, &comp);
        let (opt_wit, opt_stats) = compiler
            .compile(&env.holo, &comp.witness)
            .unwrap_or_else(|e| panic!("3A {name}: ProofCompiler failed: {e:?}"));
        let (exec, exec_goal) = opt_wit
            .execute(&env.holo)
            .unwrap_or_else(|e| panic!("3A {name} (lvls={lvls:?}) does not execute: {e:?}"));
        assert_eq!(exec.statement.outcome, SemOutcome::Ok, "3A {name}");
        assert_eq!(exec_goal, goal, "3A {name}: executed goal is not the expected goal");
        let (acts, _, hc, _) = format_exec_summary(&exec);
        total_rows += opt_stats.total_rows_after();
        total_acts += acts;
        total_hashes += hc;
        println!(
            "  [3A ok  ] {name} (lvls={lvls:?}): env_entries={} rows={} acts={acts} hashes={hc}",
            env.holo.entries.len(),
            opt_stats.total_rows_after(),
        );
        cold.push(ColdDecl { name: name.clone(), env_root: env.env_root(), goal, env, witness: opt_wit });
    }
    assert_eq!(cold.len(), targets.len());
    let compile_exec_ms = tc0.elapsed().as_secs_f64() * 1e3;
    println!(
        "  compile+exec   : {}/{} decls OK in {compile_exec_ms:.2} ms (prefix environments included) | total_rows={total_rows} total_acts={total_acts} total_hashes={total_hashes}",
        cold.len(),
        targets.len(),
    );

    if skip_prove {
        println!("  (--skip-prove: native compile and execute only; no proof was produced)");
        return;
    }

    let profiles: Vec<(&str, BinZkProfile, u8)> = if run_e80 {
        vec![
            ("Everyday80", BinZkProfile::Everyday80, 0x80),
            ("Standard128", BinZkProfile::Standard128, 0xA0),
        ]
    } else {
        vec![("Standard128", BinZkProfile::Standard128, 0xA0)]
    };

    for (label, profile, tag_base) in profiles {
        let tp0 = Instant::now();
        let mut total_proof_bytes = 0usize;
        let mut verify_ms_sum = 0.0f64;
        for (idx, d) in cold.iter().enumerate() {
            let cert = ZoleanCert::prove_zklean_zk(
                &d.env.holo,
                &d.witness,
                profile,
                [tag_base.wrapping_add(idx as u8); 32],
            )
            .unwrap_or_else(|e| panic!("cold 3A prove({}, {label}) failed: {e:?}", d.name));
            assert_uniform_zk(&cert);
            let bytes = cert.to_bytes();
            total_proof_bytes += bytes.len();
            let dec = ZoleanCert::from_bytes(&bytes).expect("decode cold 3A cert");
            let tv0 = Instant::now();
            dec.verify_closed(&d.env_root, &d.goal, profile, BinTarget::Qrom128)
                .unwrap_or_else(|e| panic!("cold 3A verify({}, {label}) failed: {e:?}", d.name));
            verify_ms_sum += tv0.elapsed().as_secs_f64() * 1e3;
        }
        let prove_and_ver_ms = tp0.elapsed().as_secs_f64() * 1e3;
        let prove_ms = prove_and_ver_ms - verify_ms_sum;
        println!(
            "  [{label:11}] {} separate #DEF/#THM proofs (of {} decls; sum of times, no aggregation): prove={prove_ms:.2} ms ({:.2} s) | verify={verify_ms_sum:.2} ms | total_proofs={} B ({:.2} MiB)",
            cold.len(),
            file.decls.len(),
            prove_ms / 1000.0,
            total_proof_bytes,
            total_proof_bytes as f64 / (1024.0 * 1024.0),
        );
    }
}

/// Regime 3B: the whole transitive `Init` cone of `u64_roundtrip`.
///
/// Every `#DEF`/`#THM` is compiled and executed NATIVELY, each against the environment of the
/// declarations strictly before it: that pass is a Rust interpreter run, not a proof. Proofs are
/// produced only for a stratified sample (`--cold-prove-sample`, default 32) or for all of them
/// (`--cold-prove-all`), against the same per-declaration environments.
fn run_regime3b_full_cone(
    file: &LeanExportFile,
    skip_prove: bool,
    cold_limit: Option<usize>,
    cold_prove_all: bool,
    cold_prove_sample: usize,
) {
    println!("\n======================================================================");
    let proving = if skip_prove || (!cold_prove_all && cold_prove_sample == 0) {
        "native execute only, no proofs".to_owned()
    } else if cold_prove_all {
        "native execute, then a proof of every declaration".to_owned()
    } else {
        format!("native execute, then proofs of a sample of about {cold_prove_sample}")
    };
    println!(
        "REGIME 3B — cold Init cone of u64_roundtrip ({} decls): {proving}",
        file.decls.len()
    );
    println!("======================================================================");

    let mut n_ind = 0usize;
    let mut n_ctor = 0usize;
    let mut n_rec = 0usize;
    let mut n_ax = 0usize;
    let mut n_quot = 0usize;
    let mut n_opaque = 0usize;
    let mut checkable: Vec<(String, Vec<u64>, bool)> = Vec::new();
    for d in &file.decls {
        match d {
            ExportDecl::Inductive { .. } => n_ind += 1,
            ExportDecl::Ctor { .. } => n_ctor += 1,
            ExportDecl::Recursor { .. } => n_rec += 1,
            ExportDecl::Axiom { .. } => n_ax += 1,
            ExportDecl::QuotPrim { .. } | ExportDecl::QuotBundle => n_quot += 1,
            ExportDecl::Opaque { .. } => n_opaque += 1,
            ExportDecl::Thm { name, lparams, .. } => {
                if let Ok(s) = file.name_str(*name) {
                    checkable.push((s.to_owned(), vec![0u64; lparams.len()], true));
                }
            }
            ExportDecl::Def { name, lparams, .. } => {
                if let Ok(s) = file.name_str(*name) {
                    checkable.push((s.to_owned(), vec![0u64; lparams.len()], false));
                }
            }
        }
    }
    let total_thms = file.decls.iter().filter(|d| matches!(d, ExportDecl::Thm { .. })).count();
    let total_defs = file.decls.iter().filter(|d| matches!(d, ExportDecl::Def { .. })).count();
    println!(
        "  total decls    : {} (#IND={} #CTOR={} #REC={} #DEF={} #THM={} #AX={} #QUOT={} #OPAQUE={})",
        file.decls.len(),
        n_ind,
        n_ctor,
        n_rec,
        total_defs,
        total_thms,
        n_ax,
        n_quot,
        n_opaque,
    );
    println!(
        "  #DEF+#THM total: {} (limit={:?})",
        checkable.len(),
        cold_limit
    );

    print_trust(
        "native pass: each #DEF/#THM compiles to a derivation the book accepts when run by the \
         Rust interpreter against the declarations strictly before it. That shows the cone is \
         covered; it is not a proof. Proved declarations: as in Regime 3A, one certificate each, \
         under its own prefix environment root",
        &[
            "as Regime 3A: the book's soundness, every #IND/#CTOR/#REC header, any #AX, the \
             .export file, and all-zero levels for polymorphic declarations",
            "for every declaration that is only executed natively: this program",
        ],
    );
    let t_env0 = Instant::now();
    let full_env = HolographicExportEnv::from_trusted_lean_export(file).expect("build full HolographicExportEnv");
    let full_env_ms = t_env0.elapsed().as_secs_f64() * 1e3;
    println!(
        "  whole-file env : entries={} build={full_env_ms:.2} ms (for scale only: each declaration below gets its own prefix environment)",
        full_env.holo.entries.len(),
    );
    drop(full_env);

    let to_check = match cold_limit {
        Some(lim) => &checkable[..checkable.len().min(lim)],
        None => &checkable[..],
    };

    let n_workers = env::var("DSIG_THREADS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|&n| n > 0)
        .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, |n| n.get()).min(12));

    let t_all = Instant::now();
    let next_idx = AtomicUsize::new(0);
    let done_cnt = AtomicUsize::new(0);
    let results_mutex: Mutex<Vec<(usize, String, Result<(usize, usize, usize, f64, bool), String>)>> =
        Mutex::new(Vec::with_capacity(to_check.len()));

    // Deterministic stride for stratified cold-cone ZK proving sample when `!cold_prove_all`.
    let sample_stride = if cold_prove_all || cold_prove_sample == 0 {
        1
    } else {
        (to_check.len() / cold_prove_sample).max(1)
    };

    std::thread::scope(|scope| {
        for _ in 0..n_workers {
            std::thread::Builder::new()
                .stack_size(64 * 1024 * 1024)
                .spawn_scoped(scope, || {
                let mut local = Vec::new();
                loop {
                    let i = next_idx.fetch_add(1, Ordering::Relaxed);
                    if i >= to_check.len() {
                        break;
                    }
                    let (ref name, ref lvls, _) = to_check[i];
                    let td = Instant::now();
                    let selected = !skip_prove
                        && (cold_prove_all
                            || (cold_prove_sample > 0 && (i % sample_stride == 0 || i + 1 == to_check.len())));
                    let res = match HolographicExportEnv::from_trusted_lean_export_prefix_for_target(file, name, lvls)
                        .and_then(|env| {
                            ZoleanDerivationCompiler::compile_poly_theorem_with_options(
                                &env, file, name, lvls, None, false,
                            )
                            .map(|comp| (env, comp))
                        }) {
                        Ok((env, comp)) => match comp.witness.execute(&env.holo) {
                            Ok((exec, _)) if exec.statement.outcome == SemOutcome::Ok => {
                                let (acts, _, hc, _) = format_exec_summary(&exec);
                                let dt = td.elapsed().as_secs_f64() * 1e3;
                                Ok((
                                    comp.stats.facts_pruned,
                                    acts,
                                    hc,
                                    dt,
                                    selected,
                                ))
                            }
                            Ok((exec, _)) => Err(format!("exec outcome {:?}", exec.statement.outcome)),
                            Err(e) => Err(format!("exec err {e:?}")),
                        },
                        Err(e) => Err(format!("prefix environment or compile err {e:?}")),
                    };
                    local.push((i, name.clone(), res));
                    let d = done_cnt.fetch_add(1, Ordering::Relaxed) + 1;
                    if d % 300 == 0 || d == to_check.len() {
                        println!(
                            "  [3B parallel ({n_workers}T) {d}/{}] elapsed={:.2}s",
                            to_check.len(),
                            t_all.elapsed().as_secs_f64(),
                        );
                    }
                }
                results_mutex.lock().unwrap().extend(local);
            })
            .expect("spawn 3B worker");
        }
    });

    let mut all_res = results_mutex.into_inner().unwrap();
    all_res.sort_by_key(|(i, _, _)| *i);

    let mut exec_ok = 0usize;
    let mut failed: Vec<(String, String)> = Vec::new();
    let mut total_facts = 0usize;
    let mut total_acts = 0usize;
    let mut total_hashes = 0usize;
    let mut slowest: Vec<(f64, usize, String)> = Vec::new();
    let mut prove_queue: Vec<(String, Vec<u64>)> = Vec::new();

    for (i, name, res) in all_res {
        match res {
            Ok((facts, acts, hc, dt, selected)) => {
                exec_ok += 1;
                total_facts += facts;
                total_acts += acts;
                total_hashes += hc;
                if dt > 200.0 || acts > 50_000 {
                    slowest.push((dt, acts, name.clone()));
                }
                if selected {
                    prove_queue.push((name, to_check[i].1.clone()));
                }
            }
            Err(e) => failed.push((name, e)),
        }
    }

    let elapsed_ms = t_all.elapsed().as_secs_f64() * 1e3;
    println!(
        "  NATIVE prefix-env+compile+exec ({n_workers}T, not a proof): {exec_ok}/{} passed ({} failed) in {elapsed_ms:.2} ms ({:.2} s) | total_facts={total_facts} total_acts={total_acts} total_hashes={total_hashes}",
        to_check.len(),
        failed.len(),
        elapsed_ms / 1000.0,
    );
    slowest.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    if !slowest.is_empty() {
        println!("  top slow decls :");
        for (dt, acts, nm) in slowest.iter().take(10) {
            println!("    {nm}: {dt:.1} ms ({acts} acts)");
        }
    }
    // Every failure is listed, grouped by reason: an unchecked declaration is never left out of
    // the count above or hidden behind a truncated list.
    let mut by_reason: std::collections::BTreeMap<&str, Vec<&str>> = std::collections::BTreeMap::new();
    for (nm, err) in &failed {
        by_reason.entry(err.as_str()).or_default().push(nm.as_str());
    }
    for (reason, names) in &by_reason {
        println!("    [fail x{}] {reason}", names.len());
        println!("      {}", names.join(", "));
    }

    if skip_prove || prove_queue.is_empty() {
        println!("  proofs         : none (native execution only)");
        return;
    }

    let mode_lbl = if cold_prove_all { "ALL" } else { "STRATIFIED SAMPLE" };
    let tp0 = Instant::now();
    let mut ver_ms = 0.0f64;
    let mut recompile_ms = 0.0f64;
    let mut total_bytes = 0usize;
    let mut sample_acts = 0usize;
    for (idx, (nm, lvls)) in prove_queue.iter().enumerate() {
        // Rebuild the prefix environment and the derivation (the native pass keeps neither), so
        // the certificate cannot rest on an environment entry for `nm` itself.
        let tr0 = Instant::now();
        let env = prefix_env(file, nm, lvls);
        let comp = ZoleanDerivationCompiler::compile_poly_theorem_with_options(
            &env, file, nm, lvls, None, false,
        )
        .unwrap_or_else(|e| panic!("cold 3B {nm} does not compile against its prefix: {e:?}"));
        let (goal, _) = expected_goal(&env, file, nm, &comp);
        let (exec, exec_goal) = comp
            .witness
            .execute(&env.holo)
            .unwrap_or_else(|e| panic!("cold 3B {nm} does not execute against its prefix: {e:?}"));
        assert_eq!(exec_goal, goal);
        let (acts, _, _, _) = format_exec_summary(&exec);
        recompile_ms += tr0.elapsed().as_secs_f64() * 1e3;

        let cert = ZoleanCert::prove_zklean_zk(
            &env.holo,
            &comp.witness,
            BinZkProfile::Standard128,
            [(idx & 0xFF) as u8; 32],
        )
        .unwrap_or_else(|e| panic!("cold 3B prove({nm}) failed: {e:?}"));
        assert_uniform_zk(&cert);
        let bytes = cert.to_bytes();
        total_bytes += bytes.len();
        sample_acts += acts;
        let tv0 = Instant::now();
        cert.verify_closed(&env.env_root(), &goal, BinZkProfile::Standard128, BinTarget::Qrom128)
            .unwrap_or_else(|e| panic!("cold 3B verify({nm}) failed: {e:?}"));
        ver_ms += tv0.elapsed().as_secs_f64() * 1e3;
        if (idx + 1) % 25 == 0 || idx + 1 == prove_queue.len() {
            println!(
                "  [3B S128 {mode_lbl} {}/{}] acts={sample_acts} elapsed={:.2}s ver={:.2}s bytes={:.2} MiB",
                idx + 1,
                prove_queue.len(),
                tp0.elapsed().as_secs_f64(),
                ver_ms / 1000.0,
                total_bytes as f64 / (1024.0 * 1024.0),
            );
        }
    }
    let total_ms = tp0.elapsed().as_secs_f64() * 1e3;
    let prove_s = (total_ms - ver_ms - recompile_ms) / 1000.0;
    let acts_per_s = if prove_s > 0.0 { sample_acts as f64 / prove_s } else { 0.0 };
    println!(
        "  [Standard128] COLD 3B {mode_lbl}: {} of {} #DEF/#THM proved ({sample_acts} acts; sum of separate proofs): prove={prove_s:.2} s ({acts_per_s:.0} acts/s) | verify={:.2} s | prefix env+recompile={:.2} s | proofs={:.2} MiB",
        prove_queue.len(),
        to_check.len(),
        ver_ms / 1000.0,
        recompile_ms / 1000.0,
        total_bytes as f64 / (1024.0 * 1024.0),
    );
}

fn main() {
    let cli = parse_cli();
    let prog = zklean_semvm_program();
    let threads_env = env::var("DSIG_THREADS").unwrap_or_else(|_| "default (all cores)".into());
    println!("======================================================================");
    println!("zkLean Reproducible Post-Quantum ZK Benchmark (Standard128 / Qrom128)");
    println!("======================================================================");
    println!("  export file  : {}", cli.export_path.display());
    println!("  book_digest  : {}", digest48_hex(prog.book_digest()));
    println!("  book regions : {}", prog.regions().len());
    println!("  DSIG_THREADS : {threads_env}");

    let t_read = Instant::now();
    let src = fs::read_to_string(&cli.export_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", cli.export_path.display()));
    let file = LeanExportFile::parse(&src).expect("parse authentic Lean 4 .export");
    let parse_ms = t_read.elapsed().as_secs_f64() * 1e3;
    println!(
        "  parsed .export: format={:?} bytes={} decls={} names={} lvls={} exprs={} rec_rules={} ({parse_ms:.2} ms)",
        file.format_version,
        src.len(),
        file.decls.len(),
        file.names.len(),
        file.levels.len(),
        file.exprs.len(),
        file.rec_rules.len(),
    );

    if cli.regime == "all" || cli.regime == "1" || cli.regime == "1b" {
        let t_env = Instant::now();
        let env = prefix_env(&file, "ZkLeanBench.one_add_one", &[]);
        let env_ms = t_env.elapsed().as_secs_f64() * 1e3;

        // Neither benchmark theorem may be an entry of the environment it is checked in.
        assert!(env.const_id("ZkLeanBench.u64_roundtrip").is_none());
        let env_root: BinDigest = env.env_root();
        println!(
            "\n[EnvRoot] Init prefix environment ({} declarations before the benchmark theorems, all taken by type):",
            file.decl_index("ZkLeanBench.one_add_one").unwrap(),
        );
        println!("  env_root     : {}", digest48_hex(&env_root));
        println!(
            "  env_entries  : {} Merkle leaves (depth={}) | 1-time build={env_ms:.2} ms",
            env.holo.entries.len(),
            env.holo.entries.len().next_power_of_two().trailing_zeros(),
        );

        if cli.regime == "all" || cli.regime == "1" {
            run_regime1_theorem(
                &env,
                &file,
                "ZkLeanBench.one_add_one",
                cli.skip_prove,
                cli.everyday80,
                cli.enable_m1,
                0x11,
                cli.dump_certs_dir.as_ref(),
            );
            run_regime1_theorem(
                &env,
                &file,
                "ZkLeanBench.u64_roundtrip",
                cli.skip_prove,
                cli.everyday80,
                cli.enable_m1,
                0x21,
                cli.dump_certs_dir.as_ref(),
            );
        }
        run_regime1b_reflective_lrat(&env, &file, cli.skip_prove, cli.everyday80);
    }

    if cli.regime == "all" || cli.regime == "2" {
        run_regime2_futamura(cli.skip_prove, cli.everyday80);
    }

    if cli.regime == "all" || cli.regime == "3" || cli.regime == "3a" {
        run_regime3a_one_add_one_cold(&cli.one_export_path, cli.skip_prove, cli.everyday80);
    }

    if cli.regime == "all" || cli.regime == "3" || cli.regime == "3b" {
        run_regime3b_full_cone(
            &file,
            cli.skip_prove,
            cli.cold_limit,
            cli.cold_prove_all,
            cli.cold_prove_sample,
        );
    }
}
