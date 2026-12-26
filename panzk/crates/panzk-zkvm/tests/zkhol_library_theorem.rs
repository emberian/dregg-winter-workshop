//! HOL4 library theorems, from HOL's axioms to a declaration of the Lean book.
//!
//! The vendored OpenTheory articles of HOL4's first theories (`panzk/articles/pancake`, from `min` to `option`) are replayed
//! in theory order, so a theorem's derivation runs back through every lemma that those articles
//! prove, down to HOL's axioms and to definitions. One theorem's derivation is sliced out,
//! checked natively by `check_dag`, executed by `zkhol_semvm.sembook`, proved, and verified as a
//! closed certificate; `zolean::hol_to_lean` then declares its Lean translation, and a certificate of the Lean book cites the declaration.
//!
//! What the receiver checks. `verify_closed` takes two values the receiver holds independently
//! of the certificate:
//!
//! * the theory root. It commits to the whole name and string tables
//!   and to the ordered list of axiom sequents the derivation may use. The receiver computes it (`theory_of`) from the axioms, each of which is one of
//!   `PanZk.ZkHol.HolBase.axioms`, which are theorems in Lean, or a definition `c = t`, which the translation unfolds;
//! * the goal hash, computed here from the statement written out by constant name and type in
//!   a builder that has seen nothing but the theory's tables.
//!
//! An accepted proof then says that some DAG the book accepts ends in that sequent using only
//! axioms under that root (`PanZk.ZkLean.SemVmBookSound.zkHolSemBook_regions_sound` is the Lean
//! statement about the book), and `PanZk.ZkHol.HolToLeanBridge.hol4Run_admits` that the translated sequent has a proof in the Lean kernel. The derivation stays private
//! except for its size: the proof shows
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
use panzk_zkvm::zolean::hol_to_lean::{HolAxiom, LeanNames, Translated, admit_hol_theorem, axioms_of, base_axiom_count, base_env, definitions_of, theory_of, translate};
use panzk_zkvm::zolean::{
    EMPTY_CTX_SENTINEL, HolTheory, HolographicEnv, ZoleanCert, ZoleanEnvEntry, ZoleanError, ZoleanExprKind, ZoleanFactRule,
    ZoleanFactStep, ZoleanProof, ZoleanWitness, execute_hol_semvm, hol_sequent_hash48, zkhol_semvm_program,
};

/// HOL4's first theories in dependency order. Each article's imports that an earlier article
/// exports are answered by that export's derivation.
const ARTICLES: [&str; 14] = [
    "min", "bool", "marker", "num", "normalForms", "sat", "combin", "relation", "prim_rec", "quotient", "pair", "sum", "one", "option",
];

/// The articles up to and including `upto`. They are vendored compressed, and `xz` unpacks them as it does for `articles/pancake/check.sh`.
fn read_articles(upto: &str) -> Article {
    let mut article = Article::new();
    for name in ARTICLES {
        let path = format!("{}/../../articles/pancake/{name}.ot.art.xz", env!("CARGO_MANIFEST_DIR"));
        let out = std::process::Command::new("xz").args(["-dc", &path]).output().expect("the program xz");
        assert!(out.status.success(), "{path}: {}", String::from_utf8_lossy(&out.stderr));
        article.read(std::str::from_utf8(&out.stdout).expect("an article is text"));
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
fn receiver_statement(tables: &Tables, statement: fn(&mut Builder) -> u32) -> (Builder, u32, u32) {
    let mut b = Builder::new();
    for name in &tables.names {
        b.name(&name.iter().map(String::as_str).collect::<Vec<_>>());
    }
    for s in &tables.strs {
        b.str_handle(s);
    }
    let concl = statement(&mut b);
    let hyps = b.hlist(&[]);
    assert_eq!(&b.peek().tb, tables, "the statement uses only names and type variables of the theory");
    (b, hyps, concl)
}

/// Its goal hash.
fn receiver_goal(tables: &Tables, statement: fn(&mut Builder) -> u32) -> BinDigest {
    let (b, hyps, concl) = receiver_statement(tables, statement);
    hol_sequent_hash48(&b.peek().ar, hyps, concl)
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

/// The Lean numbers of the type variables that the statements have, of an element of each, and of the relations that are free in `transitive_LEX`.
fn names(b: &mut Builder) -> LeanNames {
    let mut names = LeanNames::default();
    for (i, v) in ["A", "B", "C", "D"].into_iter().enumerate() {
        names.ty_vars.insert(v.into(), 900 + i as u64);
        names.ty_var_elems.insert(v.into(), 910 + i as u64);
    }
    for (i, (r, on)) in [("R1", "A"), ("R2", "B")].into_iter().enumerate() {
        let on = b.ty_var(on);
        names.fvars.insert((vec![r.into()], relation(b, on)), 920 + i as u64);
    }
    names
}

/// The HOL4 theorem of `cert` as a declaration of the CIC book's environment over HOL4's base, and a closed certificate of that
/// book that cites it.
fn cross_to_lean(cert: &ZoleanCert, dag: &Dag, statement: fn(&mut Builder) -> u32) {
    const THM: u64 = 1_000;
    let (mut b, hyps, concl) = receiver_statement(&dag.w.tb, statement);
    let axioms = axioms_of(dag, &mut b).expect("every axiom is one of HOL4's base or a definition");
    let names = names(&mut b);
    let stmt = b.peek();
    let definitions = axioms.iter().filter(|a| matches!(a, HolAxiom::Definition(_))).count();
    println!("  axioms: {} of HOL4's base, {definitions} definitions", axioms.len() - definitions);
    let entry = admit_hol_theorem(cert, &stmt, hyps, concl, &axioms, &names, THM, PROFILE, TARGET).expect("admits");
    let env = HolographicEnv::build(base_env().unwrap().into_iter().chain([entry]).collect());
    let translated = translated(&stmt, &axioms, hyps, concl, &names);
    let (lean, goal) = cite(&env, THM, &translated);
    lean.verify_closed(&env.env_root, &goal, PROFILE, TARGET).expect("verifies");
    println!("  in Lean: a proposition of {} rows", translated.exprs.len());

    // The theory counts: without its axioms, or with one replaced, the certificate is of another root.
    let base = axioms.iter().position(|a| matches!(a, HolAxiom::Base(_))).expect("some axiom is the base's");
    let mut others = vec![axioms.clone(), axioms.clone()];
    others[0].remove(base);
    others[1][base] = (0..base_axiom_count() as u8).map(HolAxiom::Base)
        .find(|a| *a != axioms[base] && theory_of(&stmt, &[*a]).is_ok()).unwrap();
    for other in others {
        assert!(admit_hol_theorem(cert, &stmt, hyps, concl, &other, &names, THM, PROFILE, TARGET).is_err());
    }
}

fn translated(stmt: &Witness, axioms: &[HolAxiom], hyps: u32, concl: u32, names: &LeanNames) -> Translated {
    translate(stmt, &definitions_of(axioms), hyps, concl, names).unwrap()
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

const PROFILE: BinZkProfile = BinZkProfile::Standard128;
const TARGET: BinTarget = BinTarget::Qrom128;

/// Prove `⊢ statement` from its derivation in the articles, verify the certificate against the receiver's own goal hash and theory root, and take the theorem to Lean.
fn prove_and_cross(theorem: &str, upto: &str, statement: fn(&mut Builder) -> u32) -> ZoleanCert {
    let t = Instant::now();
    let dag = derivation(upto, statement);
    let replay = t.elapsed();
    let theory = HolTheory::from_dag(&dag);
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
    let root = theory.theory_root;
    let goal = receiver_goal(&theory.tables, statement);
    let t = Instant::now();
    let received = ZoleanCert::from_bytes(&bytes).expect("decodes");
    received.verify_closed(&root, &goal, PROFILE, TARGET).expect("verifies");
    let verify = t.elapsed();
    println!(
        "  proof ({PROFILE:?}): {proof_bytes} bytes, certificate {} bytes; execute and prove {prove:?}, decode and verify {verify:?}",
        bytes.len()
    );
    cross_to_lean(&received, &dag, statement);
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

/// Every theorem that the articles from `bool` to `option` export rests on axioms that are theorems of the Lean kernel (`HolBase.base_holds`) and on definitions.
#[test]
fn the_first_theories_rest_on_the_base_and_on_definitions() {
    let article = read_articles("option");
    let exports = article.exports.len();
    let dag = article.b.finish();
    let mut b = Builder::new();
    for name in &dag.w.tb.names {
        b.name(&name.iter().map(String::as_str).collect::<Vec<_>>());
    }
    for s in &dag.w.tb.strs {
        b.str_handle(s);
    }
    let axioms = axioms_of(&dag, &mut b).expect("every axiom is one of the base or a definition");
    let used: std::collections::BTreeSet<_> = axioms.iter().filter_map(|a| if let HolAxiom::Base(i) = a { Some(*i) } else { None }).collect();
    println!("{exports} theorems, {} axioms, {} of them in the base", axioms.len(), used.len());
    assert_eq!(used.len(), base_axiom_count(), "the base has an axiom that no article takes");
    // The definitions can be made one after the other: each constant of them has a reading.
    let (none, bo) = (b.hlist(&[]), b.bool_ty());
    let truth = konst(&mut b, &["HOL4", "bool", "T"], bo);
    let names = names(&mut b);
    translate(&b.peek(), &definitions_of(&axioms), none, truth, &names).expect("every definition is one");
    assert!(exports > 900);
}

#[test]
fn imp_antisym_ax_from_the_base() {
    let cert = prove_and_cross("boolTheory.IMP_ANTISYM_AX", "bool", imp_antisym_ax);
    // The converse-free statement `∀t1 t2. (t1 ⇒ t2) ⇒ (t1 ⇔ t2)` is a different goal.
    let theory = HolTheory::from_dag(&derivation("bool", imp_antisym_ax));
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
#[ignore = "13 GB: run it by name"]
fn optrel_eq_from_the_base() {
    prove_and_cross("optionTheory.OPTREL_eq", "option", optrel_eq);
}

#[test]
#[ignore = "25 GB: run it by name"]
fn sum_equiv_from_the_base() {
    prove_and_cross("sumTheory.SUM_EQUIV", "sum", sum_equiv);
}

#[test]
#[ignore = "19 GB: run it by name"]
fn transitive_lex_from_the_base() {
    prove_and_cross("pairTheory.transitive_LEX", "pair", transitive_lex);
}

#[test]
#[ignore = "25 GB: run it by name"]
fn wf_lex_from_the_base() {
    prove_and_cross("pairTheory.WF_LEX", "pair", wf_lex);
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
    let book = zkhol_semvm_program();
    let memo = &book.regions()[6];
    assert_eq!(memo.name, "hol_memo");
    let (exec, _) = execute_hol_semvm(&dag, &theory, dag.steps.len() - 1)
        .expect("the book accepts the derivation");
    assert_eq!(exec.activation_counts[6], dag.w.memo.len());
    println!(
        "WF_LEX hol_memo: {} activations, {} live words each, {} total live words",
        exec.activation_counts[6],
        memo.system.word_count,
        exec.activation_counts[6] * memo.system.word_count,
    );
    assert!(memo.system.word_count <= 340, "hol_memo exceeded its word budget");
}
