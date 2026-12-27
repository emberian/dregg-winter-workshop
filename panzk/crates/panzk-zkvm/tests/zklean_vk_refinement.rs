//! Verifier keys admitted by proof ([`panzk_zkvm::vk_registry`]).
//!
//! Stage 1: a hiding `.zolean` proof (`ZKU1`, smooth-bucket padded, on `zklean_semvm.sembook`) of
//! the Lean statement `PanZk.ZkLean.VkRefinement.VkAdmits (Claim.mk prog vk)` admits the circuit
//! `vk` for the canonical program `prog`. The registry holds the interface alone (one 48-byte
//! environment root and the constructors' ids) and reads the program and the circuit off the
//! statement's public words.
//!
//! Stage 2: executions `(input, output)` are proved and checked with the admitted circuit
//! ([`panzk_zkvm::vk_refine`]): the six-gate square-root circuit against a search loop of `input`
//! steps, and the two-gate batch-debit circuit against the same loop unrolled into `k` rows.
//!
//! The artifacts are written by `scripts/emit-all panzk/zklean-vkrefine`.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant};

use dsig_binfield::{BinTarget, BinZkProfile, Destination};
use dsig_field::rng::XofRng;
use panzk_zkvm::floor_checker::{CodeTerm, ZkLeanFace};
use panzk_zkvm::sem_vm::SemHidingPolicy;
use panzk_zkvm::zolean_statement::goal_hash;
use panzk_zkvm::vk_refine::{VkNames, compile_vk, exec_canon};
use panzk_zkvm::vk_registry::{AdmittedVkRegistry, VkAdmitError, VkInterface};
use panzk_zkvm::zklean::{ZkLeanTables, parse_zlpub};
use panzk_zkvm::zolean::{
    BusPortDir, HolographicEnv, ZOLEAN_PROP_BUS_SCHEMA, ZoleanBusPort, ZoleanCert, ZoleanCertDag, ZoleanEntryMode, ZoleanSmoothBucket,
    ZoleanWitness, kept, zklean_semvm_program,
};

// The provers' tables on huge pages, all from one pool (`dsig_field::huge_alloc`).
dsig_field::huge_pages_allocator!();

const E80: BinZkProfile = BinZkProfile::Everyday80;
const S128: BinZkProfile = BinZkProfile::Standard128;
const ISQRT: &str = "zklean_vkrefine_isqrt";
const UNDER_WEAK: &str = "zklean_vkrefine_under_weak";
/// The amount of every emitted debit statement (`debitAmount` of `ZkLeanVkRefineEmit`).
const AMOUNT: u64 = 3;

fn debit(k: u64) -> String {
    format!("zklean_vkrefine_debit{k}")
}

fn debit_naive(k: u64) -> String {
    format!("zklean_vkrefine_debitnaive{k}")
}

/// The emitted artifacts: the crate's `artifacts` directory, or `VKREFINE_ARTIFACTS` when the test
/// binary runs on another machine than the one that built it.
fn artifact_path(name: &str) -> String {
    match std::env::var("VKREFINE_ARTIFACTS") {
        Ok(dir) => format!("{dir}/{name}"),
        Err(_) => format!("{}/artifacts/{name}", env!("CARGO_MANIFEST_DIR")),
    }
}

fn have(stem: &str) -> bool {
    std::path::Path::new(&artifact_path(&format!("{stem}.zlwit"))).exists()
}

fn text(name: &str) -> String {
    let path = artifact_path(name);
    String::from_utf8(std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e} (run scripts/emit-all panzk/zklean-vkrefine)")))
        .unwrap()
}

fn interface() -> VkInterface {
    VkInterface::new(&text("zklean_vkrefine.zlface"), &text("zklean_vkrefine.zlnames")).expect("the interface")
}

fn pub_io(stem: &str) -> Vec<u64> {
    parse_zlpub(&text(&format!("{stem}.zlpub"))).unwrap()
}

/// What a prover of a statement holds: the witness of the private Lean proof, in the interface's
/// environment.
fn witness(env: &HolographicEnv, stem: &str) -> ZoleanWitness {
    let tab = ZkLeanTables::parse(&text(&format!("{stem}.zlwit"))).unwrap();
    assert_eq!(tab.pub_io, pub_io(stem), "the tables prove the published statement");
    ZoleanWitness::from_zlwit_in_env(&tab, env, &BTreeSet::new()).expect("a witness over the interface")
}

struct Admission {
    bytes: Vec<u8>,
    prove: Duration,
    facts: usize,
}

/// The admission proof of a statement at a profile, once per test run. The square root's is proved in every run, which is what tests the
/// prover on statements of this size; the others are kept once made, where `SSQ_ADMISSIONS` names a directory.
fn admission(env: &HolographicEnv, stem: &str, profile: BinZkProfile) -> std::sync::Arc<Admission> {
    static CACHE: OnceLock<Mutex<BTreeMap<(String, bool), std::sync::Arc<Admission>>>> = OnceLock::new();
    let key = (stem.to_string(), profile == S128);
    let cache = CACHE.get_or_init(Default::default);
    if let Some(a) = cache.lock().unwrap().get(&key) {
        return a.clone();
    }
    let facts = witness(env, stem).facts.len();
    let dir = kept::dir().filter(|_| stem != ISQRT);
    let (bytes, prove) =
        kept::certificate(dir.as_deref(), stem, &text(&format!("{stem}.zlwit")), env, profile, padded(), [0x5a; 32]).expect("the admission proof");
    let a = std::sync::Arc::new(Admission { bytes, prove: prove.unwrap_or_default(), facts });
    println!(
        "{stem} admission proof {profile:?}{}: {} facts, {} B, prove {:?}",
        if padded() { ", padded" } else { ", not padded" },
        a.facts,
        a.bytes.len(),
        a.prove
    );
    cache.lock().unwrap().insert(key, a.clone());
    a
}

/// Admission proofs are smooth-bucket padded unless `VKREFINE_UNPADDED` is set: a padded proof of
/// these statements commits `2^34` or `2^35` bits.
fn padded() -> bool {
    std::env::var_os("VKREFINE_UNPADDED").is_none()
}

/// A registry that requires padded proofs, whatever the run's mode.
fn strict_registry(profile: BinZkProfile) -> AdmittedVkRegistry {
    if profile == S128 {
        AdmittedVkRegistry::new(interface())
    } else {
        AdmittedVkRegistry::with_profile_for_testing(interface(), profile)
    }
}

fn registry(profile: BinZkProfile) -> AdmittedVkRegistry {
    if padded() { strict_registry(profile) } else { strict_registry(profile).without_padding_for_testing() }
}

/// Admit `stem`'s circuit; returns the digests of its program and circuit.
fn admit(reg: &mut AdmittedVkRegistry, stem: &str) -> ([u8; 50], [u8; 50]) {
    let profile = reg.profile();
    let a = admission(reg.interface().env(), stem, profile);
    let t = Instant::now();
    let admitted = reg.admit_statement(&pub_io(stem), &a.bytes).unwrap_or_else(|e| panic!("{stem}: {e:?}"));
    println!(
        "{stem} admitted at {profile:?}: decode+verify+compile {:?}; circuit of {} row(s), {} gate(s) a row, {} constraints, {} words",
        t.elapsed(),
        admitted.cost.rows,
        admitted.cost.gates_per_row,
        admitted.cost.constraints(),
        admitted.cost.words
    );
    (admitted.prog_digest, admitted.vk_digest)
}

/// The program term and the circuit term of a claim.
fn claim_terms(claim: &CodeTerm) -> (CodeTerm, CodeTerm) {
    let (_, args) = claim.spine();
    assert_eq!(args.len(), 2, "Claim.mk prog vk");
    (args[0].clone(), args[1].clone())
}

fn isqrt(x: u64) -> u64 {
    (0..=x).take_while(|y| y * y <= x).last().unwrap()
}

/// Prove the execution of `prog` on `input` under its admitted circuit `vk` and check it with the
/// registry. Returns (output, proof bytes, prove time, verify time).
fn execute(reg: &AdmittedVkRegistry, prog: &[u8; 50], vk: &[u8; 50], input: u64, seed: u8) -> (u64, usize, Duration, Duration) {
    let a = reg.key(prog, vk).expect("an admitted circuit");
    let output = exec_canon(&a.prog, input).unwrap().expect("the program has an output");
    let w = a.vk.solve(input, output).expect("the circuit has a witness for the program's output");
    let t = Instant::now();
    let proof = a.key().prove(input, output, &w, reg.profile(), &mut XofRng::from_seed([seed; 32])).expect("proves");
    let prove = t.elapsed();
    let t = Instant::now();
    reg.verify_execution(prog, vk, input, output, &proof).expect("the registry accepts the execution");
    let verify = t.elapsed();
    // The proof is about this input and this output.
    assert!(reg.verify_execution(prog, vk, input, output + 1, &proof).is_err(), "another output");
    assert!(reg.verify_execution(prog, vk, input + 1, output, &proof).is_err(), "another input");
    (output, proof.to_bytes().len(), prove, verify)
}

/// The whole flow at one profile: admissions, executions, and everything that must be refused.
fn flow(profile: BinZkProfile) {
    let mut reg = registry(profile);
    let env_root = *reg.interface().env_root();

    // ---- Stage 1: admission by proof -----------------------------------------------------------
    let (isqrt_prog, isqrt_vk) = admit(&mut reg, ISQRT);
    let (debit_prog, debit_vk) = admit(&mut reg, &debit(64));
    let (debit_prog2, naive_vk) = admit(&mut reg, &debit_naive(64));
    assert_eq!(debit_prog, debit_prog2, "two circuits for one program");
    assert_ne!(debit_vk, naive_vk);
    assert_ne!(isqrt_prog, debit_prog);
    assert_eq!(reg.keys_for(&debit_prog).count(), 2);
    assert_eq!(reg.keys_for(&isqrt_prog).count(), 1);
    // Admitting the same statement again changes nothing.
    admit(&mut reg, ISQRT);
    assert_eq!(reg.keys_for(&isqrt_prog).count(), 1);
    // Two keys for one program; the one-row circuit has the fewest constraints.
    let cheapest = reg.fewest_constraints(&debit_prog).unwrap();
    assert_eq!(cheapest.vk_digest, debit_vk);
    let (debit_p, debit_cost) = (cheapest.prog.clone(), cheapest.cost);
    let naive_cost = reg.key(&debit_prog, &naive_vk).unwrap().cost;
    assert_eq!((naive_cost.rows, debit_cost.rows), (64, 1));
    assert!(debit_cost.constraints() * 8 < naive_cost.constraints());
    // The registry read the programs off the statements: they compute what the Lean terms say.
    let (sq_prog, sq_vk, sq_cost) = {
        let a = reg.key(&isqrt_prog, &isqrt_vk).unwrap();
        (a.prog.clone(), a.vk.clone(), a.cost)
    };
    assert_eq!((sq_cost.rows, sq_cost.gates_per_row, sq_cost.mul_gates), (1, 6, 2));
    for x in [0, 1, 2, 3, 4, 8, 9, 15, 16, 99, 100] {
        assert_eq!(exec_canon(&sq_prog, x).unwrap(), Some(isqrt(x)));
    }
    assert_eq!(exec_canon(&debit_p, 64 * AMOUNT + 5).unwrap(), Some(5));
    assert_eq!(exec_canon(&debit_p, 64 * AMOUNT - 1).unwrap(), None, "a short balance stops the loop");

    // ---- Stage 2: executions under the admitted circuits ---------------------------------------
    for (i, x) in [0u64, 1, 9, 10, 1_000_000, (1 << 31) - 1].into_iter().enumerate() {
        let (y, bytes, prove, verify) = execute(&reg, &isqrt_prog, &isqrt_vk, x, i as u8);
        assert_eq!(y, isqrt(x));
        let steps = if x <= 1_000_000 { sq_prog.step_count(x).unwrap() } else { x };
        println!("isqrt({x}) = {y} at {profile:?}: canonical loop {steps} steps; circuit {} constraints; proof {bytes} B, prove {prove:?}, verify {verify:?}", sq_cost.constraints());
    }
    // A wrong root has no witness: the circuit's own gates refuse it before any proving.
    for wrong in [0, 2, 4] {
        assert!(sq_vk.solve(9, wrong).is_err(), "{wrong} is not the root of 9");
    }
    let balance = 64 * AMOUNT + 5;
    for (name, vk) in [("one row", debit_vk), ("unrolled", naive_vk)] {
        let (out, bytes, prove, verify) = execute(&reg, &debit_prog, &vk, balance, 9);
        assert_eq!(out, 5);
        let c = reg.key(&debit_prog, &vk).unwrap().cost;
        println!("debit 64 x {AMOUNT} from {balance}, {name} at {profile:?}: {} constraints, {} words; proof {bytes} B, prove {prove:?}, verify {verify:?}", c.constraints(), c.words);
    }

    // ---- What must be refused ------------------------------------------------------------------
    let isqrt_cert = admission(reg.interface().env(), ISQRT, profile);
    let isqrt_claim = reg.interface().claim_of_statement(&pub_io(ISQRT)).unwrap();
    let (isqrt_prog_t, isqrt_vk_t) = claim_terms(&isqrt_claim);
    let (debit_prog_t, debit_vk_t) = claim_terms(&reg.interface().claim_of_statement(&pub_io(&debit(64))).unwrap());

    // 1. A genuine proof of the weakened statement (completeness alone) about the square-root
    //    circuit without its upper bound, over the weakened interface.
    let weak_face = ZkLeanFace::parse(&text("zklean_vkrefine_weak.zlface")).unwrap();
    let weak_env = weak_face.holographic_env(&BTreeSet::new()).unwrap();
    assert_ne!(weak_env.env_root, env_root, "the weakened interface is another interface");
    let weak_pub = pub_io(UNDER_WEAK);
    let weak_claim = weak_face.statement_code_pub(&weak_pub).unwrap();
    let weak_goal = goal_hash(weak_face.head, &weak_claim, &BTreeSet::new());
    let weak_cert = admission(&weak_env, UNDER_WEAK, profile);
    ZoleanCert::from_bytes(&weak_cert.bytes)
        .unwrap()
        .verify_closed(&weak_env.env_root, &weak_goal, profile, BinTarget::Qrom128)
        .expect("the weak proof is a genuine proof of the weak statement");
    // No registry can be built over the weakened interface: its head is not `VkAdmits`.
    assert!(matches!(
        VkInterface::new(&text("zklean_vkrefine_weak.zlface"), &text("zklean_vkrefine_weak.zlnames")),
        Err(VkAdmitError::Interface(_))
    ));
    // Its statement is not a statement over the interface.
    assert!(matches!(reg.admit_statement(&weak_pub, &weak_cert.bytes), Err(VkAdmitError::Statement(_))));
    // Its circuit, named as a claim over the interface, is not what the weak proof proves.
    let weak_names = VkNames::parse(&text("zklean_vkrefine_weak.zlnames")).unwrap();
    let (under_prog, under_vk) = weak_names.decode_claim(&weak_claim).unwrap();
    assert_eq!(under_prog.digest(), isqrt_prog, "the weak statement is about the square-root program");
    assert_eq!(under_vk.gates.len(), 2);
    // That circuit does accept a wrong root, `0` for `9`: Lean's `under_not_sound`.
    let forged = under_vk.solve(9, 0).expect("0 passes for the root of 9");
    under_vk.check(9, 0, &forged).unwrap();
    let (_, under_vk_t) = claim_terms(&reg.interface().names().encode_claim(&under_prog, &under_vk));
    assert!(reg.admit_vk(&isqrt_prog_t, &under_vk_t, &weak_cert.bytes).is_err_and(|e| e.is_no_proof()));
    assert!(reg.admit_vk(&isqrt_prog_t, &under_vk_t, &isqrt_cert.bytes).is_err_and(|e| e.is_no_proof()));
    assert!(reg.key(&isqrt_prog, &under_vk.digest()).is_none());

    // 2. A dead circuit (`1 + 0 = 0`) has no proof; nobody else's proof admits it. Public words
    //    moved to another goal are no statement.
    let dead = {
        use panzk_zkvm::vk_refine::{CircuitDesc, Gate, Wire};
        CircuitDesc { rows: 1, gates: vec![Gate::Add(Wire::Lit(1), Wire::Lit(0), Wire::Lit(0))] }
    };
    assert!(dead.solve(0, 0).is_err(), "nothing satisfies it");
    let (_, dead_vk_t) = claim_terms(&reg.interface().names().encode_claim(&sq_prog, &dead));
    assert!(reg.admit_vk(&isqrt_prog_t, &dead_vk_t, &isqrt_cert.bytes).is_err_and(|e| e.is_no_proof()));
    let mut moved = pub_io(ISQRT);
    let g = moved.len() - 1;
    moved[g] -= 1;
    assert!(reg.admit_statement(&moved, &isqrt_cert.bytes).is_err(), "a goal moved to a subterm");
    moved[g] = 1;
    assert!(matches!(reg.admit_statement(&moved, &isqrt_cert.bytes), Err(VkAdmitError::Statement(_))), "a goal moved into the interface");

    // 3. A circuit admitted for one program is no circuit for another.
    let (_, bytes, ..) = execute(&reg, &isqrt_prog, &isqrt_vk, 49, 3);
    assert!(bytes > 0);
    let w = sq_vk.solve(49, 7).unwrap();
    let proof = reg.key(&isqrt_prog, &isqrt_vk).unwrap().key().prove(49, 7, &w, profile, &mut XofRng::from_seed([4; 32])).unwrap();
    assert!(matches!(reg.verify_execution(&debit_prog, &isqrt_vk, 49, 7, &proof), Err(VkAdmitError::NotAdmitted)));
    assert!(matches!(reg.verify_execution(&isqrt_prog, &debit_vk, 49, 7, &proof), Err(VkAdmitError::NotAdmitted)));
    assert!(matches!(reg.verify_execution(&debit_prog, &debit_vk, 49, 7, &proof), Err(VkAdmitError::Execution(_))));
    // Even the same circuit compiled for the other program refuses the proof: a key names its program.
    let crossed = compile_vk(&debit_p, &sq_vk).unwrap();
    assert!(crossed.verify(49, 7, profile, &proof).is_err());
    // And the admission proof of one pair does not admit the crossed pairs.
    assert!(reg.admit_vk(&debit_prog_t, &isqrt_vk_t, &isqrt_cert.bytes).is_err_and(|e| e.is_no_proof()));
    assert!(reg.admit_vk(&isqrt_prog_t, &debit_vk_t, &isqrt_cert.bytes).is_err_and(|e| e.is_no_proof()));
    let debit_cert = admission(reg.interface().env(), &debit(64), profile);
    assert!(reg.admit_statement(&pub_io(ISQRT), &debit_cert.bytes).is_err_and(|e| e.is_no_proof()));

    // 4. Damaged and re-labelled certificates, checked by a registry that has admitted nothing.
    let mut fresh = registry(profile);
    let stmt = pub_io(ISQRT);
    let mut damaged = isqrt_cert.bytes.clone();
    let mid = damaged.len() / 2;
    damaged[mid] ^= 1;
    assert!(fresh.admit_statement(&stmt, &damaged).is_err(), "a damaged proof");
    assert!(fresh.admit_statement(&stmt, &isqrt_cert.bytes[..isqrt_cert.bytes.len() - 1]).is_err(), "a truncated certificate");
    let cert = ZoleanCert::from_bytes(&isqrt_cert.bytes).unwrap();
    let mut reflected = cert.clone();
    reflected.entry_mode = ZoleanEntryMode::Reflected;
    assert!(fresh.admit_statement(&stmt, &reflected.to_bytes()).is_err_and(|e| e.is_no_certificate()), "relabelled as reflecting its goal");
    let mut imported = cert.clone();
    imported.bus_port_commits.push(ZoleanBusPort { direction: BusPortDir::ImportHyp, schema: ZOLEAN_PROP_BUS_SCHEMA, commit: cert.goal_expr_hash });
    let import_err = fresh.admit_statement(&stmt, &imported.to_bytes()).err().expect("an imported hypothesis");
    assert!(import_err.is_no_proof() && format!("{import_err:?}").contains("unresolved theorem import"), "{import_err:?}");
    // Both wire formats must reject the port list before the node proof
    // is checked. A generic proof failure would not exercise that rule.
    let export = ZoleanBusPort { direction: BusPortDir::Export, schema: ZOLEAN_PROP_BUS_SCHEMA, commit: cert.goal_expr_hash };
    let self_import = ZoleanBusPort { direction: BusPortDir::ImportHyp, schema: ZOLEAN_PROP_BUS_SCHEMA, commit: cert.goal_expr_hash };
    for (ports, reason) in [
        (vec![ZoleanBusPort { schema: ZOLEAN_PROP_BUS_SCHEMA ^ 1, ..export.clone() }], "expected a proposition port"),
        (vec![export.clone(), export.clone()], "duplicate theorem export"),
        (vec![export.clone(), self_import], "unresolved theorem import"),
    ] {
        let mut changed = cert.clone();
        changed.bus_port_commits = ports;
        for wire in [changed.to_bytes(), ZoleanCertDag { shards: vec![changed] }.to_bytes()] {
            let err = fresh.admit_statement(&stmt, &wire).err().expect("invalid port list");
            assert!(err.is_no_proof() && format!("{err:?}").contains(reason), "{err:?}");
        }
    }
    let mut unpadded = cert.clone();
    unpadded.smooth_bucket = None;
    assert!(strict_registry(profile).admit_statement(&stmt, &unpadded.to_bytes()).is_err_and(|e| e.is_no_certificate()), "no padding");
    if padded() {
        assert!(fresh.admit_statement(&stmt, &unpadded.to_bytes()).is_err(), "padding stripped from a padded proof");
    }
    let mut rerooted = cert.clone();
    rerooted.env_root = weak_env.env_root;
    assert!(fresh.admit_statement(&stmt, &rerooted.to_bytes()).is_err_and(|e| e.is_no_proof()), "another environment root");
    assert_eq!(fresh.keys_for(&isqrt_prog).count(), 0, "refusals admit nothing");
    // The undamaged certificate is still good.
    fresh.admit_statement(&stmt, &isqrt_cert.bytes).expect("the genuine certificate");
}

/// The size of each statement's witness as the hiding prover sees it: fact rows, the region
/// activations of the run on `zklean_semvm.sembook`, and the padded bucket a proof is made in.
/// Nothing is proved here.
#[test]
fn vk_admission_witness_shapes() {
    let iface = interface();
    let prog = zklean_semvm_program();
    println!("book {}: {} regions", hex(prog.book_digest()), prog.regions().len());
    let widths: Vec<(usize, usize)> = prog.regions().iter().map(|r| (r.system.word_count, r.system.consts.len())).collect();
    println!("region (words, rows) per activation: {widths:?}");
    let mut stems = vec![ISQRT.to_string(), debit(64), debit_naive(64), debit(256), debit(1024)];
    stems.retain(|s| have(s));
    for stem in stems {
        let t = Instant::now();
        let wit = witness(iface.env(), &stem);
        let (exec, _) = wit.execute(iface.env()).unwrap();
        let bucket = ZoleanSmoothBucket::for_execution(prog, &exec);
        println!(
            "{stem}: {} levels, {} expressions, {} facts; {} arena words, {} arena queries, {} hash ops; convert+execute {:?}",
            wit.levels.len(),
            wit.exprs.len(),
            wit.facts.len(),
            exec.arena_words.len(),
            exec.arena_queries.len(),
            exec.hash_ops.len(),
            t.elapsed()
        );
        println!("{stem}: activations {:?}", exec.activation_counts);
        println!(
            "{stem}: bucket lane bits {:?}, arena 2^{}, hash 2^{}, fuel {}",
            bucket.region_lane_vars, bucket.arena_log_k, bucket.hash_log_instances, bucket.fuel_bucket
        );
        let exact: usize = widths.iter().zip(&exec.activation_counts).map(|(w, n)| w.0 * n).sum();
        let padded: usize = widths.iter().zip(&bucket.region_lane_vars).map(|(w, lv)| w.0 << lv).sum();
        println!("{stem}: region words {exact} as run, {padded} in the padded bucket ({:.1}x)", padded as f64 / exact as f64);
        let pointers: usize = prog
            .regions()
            .iter()
            .zip(&bucket.region_lane_vars)
            .map(|(r, lv)| (r.exec_ports.len() + r.arena_ports.len() + r.hash_ports.len()) << lv)
            .sum();
        let envelope = bucket.to_envelope();
        let policy = SemHidingPolicy::oblivious(E80, Destination::Offchain, &envelope);
        let opening = prog.zk_opening_shape(&exec, &policy).unwrap();
        println!(
            "{stem}: {pointers} pointer words; the certificate commits 2^{} bits, {} of its {} words",
            opening.params.bit_vars, opening.data_words, opening.caller_words
        );
    }
}

/// One admission proof, made and checked: `VKREFINE_STEM` (default the square root) at
/// `VKREFINE_PROFILE` (`e80`, default, or `s128`). For measuring one proof's time and memory.
#[test]
fn vk_admission_one() {
    let stem = std::env::var("VKREFINE_STEM").unwrap_or_else(|_| ISQRT.into());
    let profile = if std::env::var("VKREFINE_PROFILE").as_deref() == Ok("s128") { S128 } else { E80 };
    let iface = interface();
    let goal = iface.goal_hash(&iface.claim_of_statement(&pub_io(&stem)).unwrap()).unwrap();
    let a = admission(iface.env(), &stem, profile);
    let t = Instant::now();
    ZoleanCert::from_bytes(&a.bytes).unwrap().verify_closed(iface.env_root(), &goal, profile, BinTarget::Qrom128).unwrap();
    println!("{stem} {profile:?}: decode+verify {:?}", t.elapsed());
}

#[test]
fn vk_registry_admits_by_proof_and_refuses_everything_else_everyday80() {
    flow(E80);
}

/// The production profile. A registry at one profile refuses a certificate of the other.
#[test]
fn vk_registry_admits_by_proof_and_refuses_everything_else_standard128() {
    flow(S128);
    let weak = admission(interface().env(), ISQRT, E80);
    let strong = admission(interface().env(), ISQRT, S128);
    let stmt = pub_io(ISQRT);
    assert!(registry(S128).admit_statement(&stmt, &weak.bytes).is_err_and(|e| e.is_no_proof()));
    assert!(registry(E80).admit_statement(&stmt, &strong.bytes).is_err_and(|e| e.is_no_proof()));
}

/// The numbers: one-time admission (prove, verify, bytes at both profiles) and per-execution cost
/// of the one-row circuits against the unrolled loop at `k = 64, 256, 1024`.
#[test]
fn vk_refinement_costs() {
    let iface = interface();
    println!("interface: env_root {}, digest {}", hex(iface.env_root()), hex(&iface.digest()));
    println!("| statement | profile | facts | proof bytes | prove | verify |");
    // The statements at k = 256 and 1024 are the same proof at another numeral (two fact rows a
    // unit); `VKREFINE_ALL` proves them too.
    let mut stems = vec![ISQRT.to_string(), debit(64), debit_naive(64)];
    if std::env::var_os("VKREFINE_ALL").is_some() {
        stems.extend([debit(256), debit_naive(256), debit(1024), debit_naive(1024)]);
    }
    for stem in stems.iter().filter(|s| have(s)) {
        let claim = iface.claim_of_statement(&pub_io(stem)).unwrap();
        let goal = iface.goal_hash(&claim).unwrap();
        for profile in [E80, S128] {
            let a = admission(iface.env(), stem, profile);
            let t = Instant::now();
            ZoleanCert::from_bytes(&a.bytes).unwrap().verify_closed(iface.env_root(), &goal, profile, BinTarget::Qrom128).unwrap();
            println!("| {stem} | {profile:?} | {} | {} | {:?} | {:?} |", a.facts, a.bytes.len(), a.prove, t.elapsed());
        }
    }
    // Per execution: the circuits are read off the statements' public words (no admission proof is
    // needed to cost a circuit), each proved and verified on one execution of its program.
    println!("| program | circuit | profile | canonical steps | rows | constraints | words | proof bytes | prove | verify |");
    let names = iface.names();
    let mut rows: Vec<(String, String, u64)> = vec![(ISQRT.into(), "isqrt, six gates".into(), 1_000_000)];
    for k in [64, 256, 1024] {
        rows.push((debit(k), format!("debit {k}, one row"), k * AMOUNT + 5));
        rows.push((debit_naive(k), format!("debit {k}, unrolled"), k * AMOUNT + 5));
    }
    for (stem, what, input) in rows.iter().filter(|r| std::path::Path::new(&artifact_path(&format!("{}.zlpub", r.0))).exists()) {
        let (prog, vk) = names.decode_claim(&iface.claim_of_statement(&pub_io(stem)).unwrap()).unwrap();
        let key = compile_vk(&prog, &vk).unwrap();
        let run = prog.run(*input).unwrap();
        let output = run.output.unwrap();
        let w = vk.solve(*input, output).unwrap();
        let c = vk.cost();
        for profile in [E80, S128] {
            let mut best = (Duration::MAX, Duration::MAX, 0);
            for rep in 0..3u8 {
                let t = Instant::now();
                let proof = key.prove(*input, output, &w, profile, &mut XofRng::from_seed([rep; 32])).unwrap();
                let prove = t.elapsed();
                let t = Instant::now();
                key.verify(*input, output, profile, &proof).unwrap();
                best = (best.0.min(prove), best.1.min(t.elapsed()), proof.to_bytes().len());
            }
            println!("| {stem} | {what} | {profile:?} | {} | {} | {} | {} | {} | {:?} | {:?} |", run.steps, c.rows, c.constraints(), c.words, best.2, best.0, best.1);
        }
    }
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
