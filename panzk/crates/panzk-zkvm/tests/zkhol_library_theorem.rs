//! A HOL4 library theorem's whole derivation, checked by the zkHOL kernel book on SemVM.
//!
//! The vendored OpenTheory articles of HOL4's core theories (`panzk/articles/hol4`) are replayed
//! in theory order, so a theorem's derivation runs back through every lemma those articles
//! prove, down to the sequents they import or define. One theorem's derivation is sliced out,
//! checked natively by `check_dag`, executed by `zkhol_semvm.sembook`, proved, and verified as a
//! closed certificate.
//!
//! What the receiver checks. `verify_closed` takes two values the receiver holds independently
//! of the certificate:
//!
//! * the theory root, pinned below per theorem. It commits to the whole name and string tables
//!   and to the ordered list of axiom sequents the derivation may use: the sequents the articles
//!   import from theories that are not vendored (mostly `boolTheory`) and the defining sequents
//!   of the constants involved;
//! * the goal hash, computed here from the statement written out by constant name and type in
//!   a builder that has seen nothing but the theory's tables.
//!
//! An accepted proof then says that some DAG the book accepts ends in that sequent using only
//! axioms under that root (`PanZk.ZkLean.SemVmBookSound.zkHolSemBook_regions_sound` is the Lean
//! statement about the book). It does not say the axioms hold, or that the definitions among
//! them are conservative. The derivation stays private except for its size: the proof shows
//! which regions ran, the size classes of the tables, and the fuel spent, which is the number
//! of activations.
//!
//! ```sh
//! DSIG_THREADS=4 cargo test --locked --profile test -p panzk-zkvm --test zkhol_library_theorem -- --nocapture
//! DSIG_THREADS=4 cargo test --locked --profile test -p panzk-zkvm --test zkhol_library_theorem -- --nocapture --ignored sum_equiv
//! ```

use std::time::Instant;

use dsig_binfield::{BinDigest, BinTarget, BinZkProfile};
use panzk_zkvm::zkhol::article::{Article, slice};
use panzk_zkvm::zkhol::{Builder, Dag, Tables, Witness, check_dag};
use panzk_zkvm::zolean::hol_to_lean::{LeanNames, Translated, admit_hol_theorem, base_axioms_of, base_env, base_theory, translate};
use panzk_zkvm::zolean::{
    EMPTY_CTX_SENTINEL, HolTheory, HolographicEnv, ZoleanCert, ZoleanEnvEntry, ZoleanError, ZoleanExprKind, ZoleanFactRule,
    ZoleanFactStep, ZoleanProof, ZoleanWitness, execute_hol_semvm, hol_sequent_hash48, zkhol_semvm_program,
};

/// HOL4's core theories in dependency order. Each article's imports that an earlier article
/// exports are answered by that export's derivation.
const ARTICLES: [&str; 9] =
    ["bool_defs", "prove_base_assums", "marker", "combin", "num", "one", "sum", "option", "pair"];

fn read_articles(upto: &str) -> Article {
    let mut article = Article::new();
    for name in ARTICLES {
        let path = format!("{}/../../articles/hol4/{name}.ot.art", env!("CARGO_MANIFEST_DIR"));
        article.read(&std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}")));
        if name == upto {
            return article;
        }
    }
    panic!("unknown article {upto}")
}

// ------------------------------------------------------------------------------------------------
// The statements, by constant name and type
// ------------------------------------------------------------------------------------------------

fn konst(b: &mut Builder, name: &[&str], ty: u32) -> u32 {
    let n = b.name(name);
    b.konst(n, ty)
}

fn var(b: &mut Builder, name: &str, ty: u32) -> u32 {
    let n = b.name(&[name]);
    b.fvar(n, ty)
}

fn binary(b: &mut Builder, name: &[&str], l: u32, r: u32) -> u32 {
    let bo = b.bool_ty();
    let bb = b.arrow(bo, bo);
    let ty = b.arrow(bo, bb);
    let op = konst(b, name, ty);
    let partial = b.app(op, l);
    b.app(partial, r)
}

fn implies(b: &mut Builder, l: u32, r: u32) -> u32 {
    binary(b, &["HOL4", "min", "==>"], l, r)
}

fn and(b: &mut Builder, l: u32, r: u32) -> u32 {
    binary(b, &["HOL4", "bool", "/\\"], l, r)
}

/// `∀x:ty. body`, with `x` as bound variable 0 of `body`.
fn forall(b: &mut Builder, ty: u32, body: u32) -> u32 {
    let bo = b.bool_ty();
    let pred = b.arrow(ty, bo);
    let quant_ty = b.arrow(pred, bo);
    let quant = konst(b, &["HOL4", "bool", "!"], quant_ty);
    let abs = b.abs(ty, body);
    b.app(quant, abs)
}

/// `α → α → bool`.
fn relation(b: &mut Builder, ty: u32) -> u32 {
    let bo = b.bool_ty();
    let pred = b.arrow(ty, bo);
    b.arrow(ty, pred)
}

/// The property `name` of a relation on `ty`, applied to `r`.
fn property(b: &mut Builder, name: &[&str], ty: u32, r: u32) -> u32 {
    let bo = b.bool_ty();
    let rel = relation(b, ty);
    let prop_ty = b.arrow(rel, bo);
    let prop = konst(b, name, prop_ty);
    b.app(prop, r)
}

/// `op r1 r2 : (α op β) → (α op β) → bool` for a binary type operator and its relation lifting.
fn lifted(b: &mut Builder, ty_op: &[&str], lift: &[&str], r1: u32, r2: u32) -> (u32, u32) {
    let (a, z) = (b.ty_var("A"), b.ty_var("B"));
    let op = b.name(ty_op);
    let both = b.ty_op2(op, a, z);
    let (ra, rz, rboth) = (relation(b, a), relation(b, z), relation(b, both));
    let inner = b.arrow(rz, rboth);
    let lift_ty = b.arrow(ra, inner);
    let lift = konst(b, lift, lift_ty);
    let partial = b.app(lift, r1);
    (both, b.app(partial, r2))
}

/// `boolTheory.IMP_ANTISYM_AX`: `∀t1 t2. (t1 ⇒ t2) ⇒ (t2 ⇒ t1) ⇒ (t1 ⇔ t2)`.
fn imp_antisym_ax(b: &mut Builder) -> u32 {
    let bo = b.bool_ty();
    let (t1, t2) = (b.bvar(1, bo), b.bvar(0, bo));
    let forward = implies(b, t1, t2);
    let backward = implies(b, t2, t1);
    let same = b.eq(t1, t2);
    let rest = implies(b, backward, same);
    let body = implies(b, forward, rest);
    let inner = forall(b, bo, body);
    forall(b, bo, inner)
}

/// `optionTheory.OPTREL_eq`: `OPTREL (=) = (=)`: lifting equality to options gives equality.
fn optrel_eq(b: &mut Builder) -> u32 {
    let a = b.ty_var("A");
    let option = b.name(&["HOL4", "option", "option"]);
    let opt = b.ty_op1(option, a);
    let (ra, ro) = (relation(b, a), relation(b, opt));
    let (eq_a, eq_opt) = (konst(b, &["="], ra), konst(b, &["="], ro));
    let optrel_ty = b.arrow(ra, ro);
    let optrel = konst(b, &["HOL4", "option", "OPTREL"], optrel_ty);
    let lifted = b.app(optrel, eq_a);
    b.eq(lifted, eq_opt)
}

/// `sumTheory.SUM_EQUIV`: `∀R1 R2. EQUIV R1 ⇒ EQUIV R2 ⇒ EQUIV (R1 +++ R2)`: the sum of two
/// equivalence relations is an equivalence relation on the sum type.
fn sum_equiv(b: &mut Builder) -> u32 {
    const EQUIV: [&str; 3] = ["HOL4", "quotient", "EQUIV"];
    let (a, z) = (b.ty_var("A"), b.ty_var("B"));
    let (ra, rz) = (relation(b, a), relation(b, z));
    let (r1, r2) = (b.bvar(1, ra), b.bvar(0, rz));
    let (sum, rel) = lifted(b, &["HOL4", "sum", "sum"], &["HOL4", "sum", "SUM_REL"], r1, r2);
    let (e1, e2, e) = (property(b, &EQUIV, a, r1), property(b, &EQUIV, z, r2), property(b, &EQUIV, sum, rel));
    let rest = implies(b, e2, e);
    let body = implies(b, e1, rest);
    let inner = forall(b, rz, body);
    forall(b, ra, inner)
}

/// `pairTheory.transitive_LEX`: `transitive R1 ∧ transitive R2 ⇒ transitive (R1 LEX R2)`.
fn transitive_lex(b: &mut Builder) -> u32 {
    const TRANSITIVE: [&str; 3] = ["HOL4", "relation", "transitive"];
    let (a, z) = (b.ty_var("A"), b.ty_var("B"));
    let (ra, rz) = (relation(b, a), relation(b, z));
    let (r1, r2) = (var(b, "R1", ra), var(b, "R2", rz));
    let (prod, lex) = lifted(b, &["HOL4", "pair", "prod"], &["HOL4", "pair", "LEX"], r1, r2);
    let (t1, t2) = (property(b, &TRANSITIVE, a, r1), property(b, &TRANSITIVE, z, r2));
    let both = and(b, t1, t2);
    let t = property(b, &TRANSITIVE, prod, lex);
    implies(b, both, t)
}

/// `pairTheory.WF_LEX`: `∀R Q. WF R ∧ WF Q ⇒ WF (R LEX Q)`: the lexicographic product of two
/// well-founded relations is well-founded.
fn wf_lex(b: &mut Builder) -> u32 {
    const WF: [&str; 3] = ["HOL4", "relation", "WF"];
    let (a, z) = (b.ty_var("A"), b.ty_var("B"));
    let (ra, rz) = (relation(b, a), relation(b, z));
    let (r, q) = (b.bvar(1, ra), b.bvar(0, rz));
    let (prod, lex) = lifted(b, &["HOL4", "pair", "prod"], &["HOL4", "pair", "LEX"], r, q);
    let (w1, w2) = (property(b, &WF, a, r), property(b, &WF, z, q));
    let both = and(b, w1, w2);
    let w = property(b, &WF, prod, lex);
    let body = implies(b, both, w);
    let inner = forall(b, rz, body);
    forall(b, ra, inner)
}

// ------------------------------------------------------------------------------------------------
// Prover and receiver
// ------------------------------------------------------------------------------------------------

/// The derivation of the export whose sequent is `⊢ statement`, alone.
fn derivation(upto: &str, statement: fn(&mut Builder) -> u32) -> Dag {
    let mut article = read_articles(upto);
    let concl = statement(&mut article.b);
    let export = *article
        .exports
        .iter()
        .find(|&&p| article.b.seq(p).hyps.is_empty() && article.b.seq(p).concl == concl)
        .expect("the articles export the theorem");
    let all = article.b.finish();
    check_dag(&all).expect("the replayed articles check");
    slice(&all, export)
}

/// `⊢ statement` written down from the theory's tables and nothing else of the prover's: its arena, the empty list of
/// hypotheses and the conclusion.
fn receiver_statement(tables: &Tables, statement: fn(&mut Builder) -> u32) -> (Witness, u32, u32) {
    let mut b = Builder::new();
    for name in &tables.names {
        b.name(&name.iter().map(String::as_str).collect::<Vec<_>>());
    }
    for s in &tables.strs {
        b.str_handle(s);
    }
    let concl = statement(&mut b);
    let hyps = b.hlist(&[]);
    let w = b.peek();
    assert_eq!(&w.tb, tables, "the statement uses only names and type variables of the theory");
    (w, hyps, concl)
}

/// Its goal hash.
fn receiver_goal(tables: &Tables, statement: fn(&mut Builder) -> u32) -> BinDigest {
    let (w, hyps, concl) = receiver_statement(tables, statement);
    hol_sequent_hash48(&w.ar, hyps, concl)
}

/// A certificate of the CIC book that the constant `thm`, the last entry of `env`, proves its declared type `stmt`.
fn cite(env: &HolographicEnv, thm: u64, stmt: &Translated) -> (ZoleanCert, BinDigest) {
    let mut exprs = stmt.exprs.clone();
    let a_expr = exprs.len() as u32;
    exprs.push(ZoleanExprKind::Const { const_id: thm, ulst: 0, is_ctor_nf: false, ctor_env_idx: None });
    let env_idx = env.entries.len() - 1;
    let ZoleanEnvEntry::DeclTyping { decl_kind, raw_hash, .. } = env.entries[env_idx] else { panic!("a typing") };
    let fact = |rank, cls, rule| ZoleanFactStep {
        rank, cls, n3_or_cut: 0, op_tag: 0, g_ctx: EMPTY_CTX_SENTINEL, c_field: 0, a_expr, b_expr: stmt.root, f3_lo: 0,
        f3_hi: 0, force_cut: false, rule,
    };
    let wit = ZoleanWitness {
        levels: stmt.levels.clone(),
        exprs,
        facts: vec![
            fact(1, 8, ZoleanFactRule::CiteEnv { sub: 0, decl_kind, env_idx, raw_hash, poly_prem: None }),
            fact(2, 1, ZoleanFactRule::EqStruct { sub: 6, p1: Some(0), p2: None }),
        ],
        goal_fact_idx: 1,
        goal_expr_idx: stmt.root,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };
    let goal = wit.compute_goal_hash().expect("a closed statement");
    (ZoleanCert::prove_zklean_zk(env, &wit, PROFILE, [0x32; 32]).expect("proves"), goal)
}

/// The HOL4 theorem of `cert` as a declaration of the CIC book's environment over HOL4's base, and a closed certificate of that
/// book that cites it.
fn cross_to_lean(cert: &ZoleanCert, upto: &str, statement: fn(&mut Builder) -> u32) {
    const THM: u64 = 1_000;
    let theory = HolTheory::from_dag(&derivation(upto, statement));
    let (stmt, hyps, concl) = receiver_statement(&theory.tables, statement);
    let axioms = base_axioms_of(&theory, &stmt).expect("every axiom is one of HOL4's base");
    println!("  axioms of HOL4's base, by slot: {axioms:?}");
    let names = LeanNames::default();
    let entry = admit_hol_theorem(cert, &stmt, hyps, concl, &axioms, &names, THM, PROFILE, TARGET).expect("admits");
    let env = HolographicEnv::build(base_env().unwrap().into_iter().chain([entry]).collect());
    let (lean, goal) = cite(&env, THM, &translate(&stmt, hyps, concl, &names).unwrap());
    lean.verify_closed(&env.env_root, &goal, PROFILE, TARGET).expect("verifies");

    // The theory counts: without its axioms, or with one replaced, the certificate is of another root.
    let mut others = vec![Vec::new(), axioms.clone()];
    others[1][0] = (0..).find(|i| *i != axioms[0] && base_theory(&stmt, &[*i]).is_ok()).unwrap();
    for other in others {
        assert!(admit_hol_theorem(cert, &stmt, hyps, concl, &other, &names, THM, PROFILE, TARGET).is_err());
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn digest(hex: &str) -> BinDigest {
    let bytes: Vec<u8> = (0..hex.len()).step_by(2).map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap()).collect();
    bytes.try_into().expect("a 48-byte digest")
}

const PROFILE: BinZkProfile = BinZkProfile::Standard128;
const TARGET: BinTarget = BinTarget::Qrom128;

/// Prove `⊢ statement` from its derivation in the articles and verify the certificate against
/// the pinned theory root and the receiver's own goal hash.
fn prove_and_verify(theorem: &str, upto: &str, statement: fn(&mut Builder) -> u32, theory_root: &str) -> ZoleanCert {
    let t = Instant::now();
    let dag = derivation(upto, statement);
    let replay = t.elapsed();
    let theory = HolTheory::from_dag(&dag);
    assert_eq!(hex(&theory.theory_root), theory_root, "{theorem}: the articles no longer give the pinned theory");
    let target = dag.steps.len() - 1;
    let distinct: std::collections::BTreeSet<_> = theory.axiom_seq_hashes.iter().collect();
    println!("theorem {theorem}");
    println!(
        "  derivation: {} primitive steps, {} arena rows, {} memo rows, {} environment bindings; replayed and checked natively in {replay:?}",
        dag.steps.len(),
        dag.w.ar.len(),
        dag.w.memo.len(),
        dag.w.ty_envs.iter().chain(&dag.w.fv_envs).map(Vec::len).sum::<usize>(),
    );
    println!(
        "  theory: {} axiom slots ({} distinct sequents), {} names, root {}",
        dag.axs.len(),
        distinct.len(),
        theory.tables.names.len(),
        hex(&theory.theory_root)
    );

    let t = Instant::now();
    let (exec, _) = execute_hol_semvm(&dag, &theory, target).expect("the book accepts the derivation");
    let execute = t.elapsed();
    let book = zkhol_semvm_program();
    let activations: Vec<String> = book
        .regions()
        .iter()
        .zip(&exec.activation_counts)
        .map(|(r, n)| format!("{}={n}", r.name))
        .collect();
    println!(
        "  semvm: {} activations ({}), {} arena words, {} sponge blocks, fuel {}; executed in {execute:?}",
        exec.activation_counts.iter().sum::<usize>(),
        activations.join(" "),
        exec.arena_words.len(),
        exec.hash_ops.len(),
        exec.statement.fuel_limit - exec.statement.fuel_out,
    );
    drop(exec);

    let t = Instant::now();
    let cert = ZoleanCert::prove_zkhol_zk(&dag, &theory, target, PROFILE, [0x5a; 32]).expect("proves");
    let prove = t.elapsed();
    let bytes = cert.to_bytes();
    let ZoleanProof::Zk(proof) = &cert.proof else { unreachable!() };
    let proof_bytes = proof.to_bytes().len();

    // The receiver: the pinned root, its own goal, and the bytes.
    let root = digest(theory_root);
    let goal = receiver_goal(&theory.tables, statement);
    let t = Instant::now();
    let received = ZoleanCert::from_bytes(&bytes).expect("decodes");
    received.verify_closed(&root, &goal, PROFILE, TARGET).expect("verifies");
    let verify = t.elapsed();
    println!(
        "  proof ({PROFILE:?}): {proof_bytes} bytes, certificate {} bytes; execute and prove {prove:?}, decode and verify {verify:?}",
        bytes.len()
    );
    received
}

/// The same proof labelled with another statement, whatever the label says of itself.
fn assert_bound_to_statement(cert: &ZoleanCert, other_goal: BinDigest) {
    assert_ne!(cert.goal_expr_hash, other_goal);
    let mut relabelled = cert.clone();
    relabelled.goal_expr_hash = other_goal;
    let root = relabelled.env_root;
    assert!(matches!(
        relabelled.verify_closed(&root, &other_goal, PROFILE, TARGET),
        Err(ZoleanError::SemVm(_))
    ));
    let mut retheoried = cert.clone();
    retheoried.env_root[0] ^= 1;
    let (root, goal) = (retheoried.env_root, retheoried.goal_expr_hash);
    assert!(matches!(retheoried.verify_closed(&root, &goal, PROFILE, TARGET), Err(ZoleanError::SemVm(_))));
}

#[test]
fn imp_antisym_ax_from_the_base_articles() {
    let cert = prove_and_verify(
        "boolTheory.IMP_ANTISYM_AX",
        "prove_base_assums",
        imp_antisym_ax,
        "17681f59571b68b0ef71b1ff1d0915f07edd6170e4626e6b787e4ed0f676ae4d6e378e2afcb1ad5e04c156286375634c",
    );
    cross_to_lean(&cert, "prove_base_assums", imp_antisym_ax);
    // The converse-free statement `∀t1 t2. (t1 ⇒ t2) ⇒ (t1 ⇔ t2)` is a different goal.
    let theory = HolTheory::from_dag(&derivation("prove_base_assums", imp_antisym_ax));
    let weaker = receiver_goal(&theory.tables, |b| {
        let bo = b.bool_ty();
        let (t1, t2) = (b.bvar(1, bo), b.bvar(0, bo));
        let forward = implies(b, t1, t2);
        let same = b.eq(t1, t2);
        let body = implies(b, forward, same);
        let inner = forall(b, bo, body);
        forall(b, bo, inner)
    });
    assert_bound_to_statement(&cert, weaker);
}

#[test]
#[ignore = "several gigabytes: run it by name"]
fn optrel_eq_from_the_core_theories() {
    prove_and_verify(
        "optionTheory.OPTREL_eq",
        "option",
        optrel_eq,
        "c7fb9ab9c8c6770a4060cbde3b84f06cbd397887111090ff986dea49f3cf4f90e86c1dc8c535813b065afd72162d37e5",
    );
}

#[test]
#[ignore = "about ten gigabytes and a minute: run it by name"]
fn sum_equiv_from_the_core_theories() {
    prove_and_verify(
        "sumTheory.SUM_EQUIV",
        "sum",
        sum_equiv,
        "59437c4904971c9fe4e617e3140cb7f60b7b9042f8507a0b65a418573c2ad7b7f20faaa6de7510aa06ee385fe08e78ec",
    );
}

#[test]
#[ignore = "several gigabytes: run it by name"]
fn transitive_lex_from_the_core_theories() {
    prove_and_verify(
        "pairTheory.transitive_LEX",
        "pair",
        transitive_lex,
        "30146bab731b89fb49d6d31d0af358b759c6d6dc55e53ba9d4f144e5e30e19b57cb13942176914a806e151c2824a5dbd",
    );
}

/// The book takes the whole derivation of `WF_LEX`, every row checked, without a proof.
#[test]
fn wf_lex_runs_in_the_book() {
    let dag = derivation("pair", wf_lex);
    let theory = HolTheory::from_dag(&dag);
    assert!(dag.w.memo.len() > usize::from(u16::MAX));
    println!(
        "theorem pairTheory.WF_LEX: {} primitive steps, {} arena rows, {} memo rows, {} axiom slots, root {}",
        dag.steps.len(), dag.w.ar.len(), dag.w.memo.len(), dag.axs.len(), hex(&theory.theory_root)
    );
    execute_hol_semvm(&dag, &theory, dag.steps.len() - 1).expect("the book accepts the derivation");
}
