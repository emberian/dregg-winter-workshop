//! `BushelHost` upgrades gated by floor checkers that verify hiding zero-knowledge `.zolean`
//! proofs (`ZKU1`): ZkLean proofs of `PanZk.ZkLean.UpgradeFloor.FloorStatement code`
//! on `zklean_semvm.sembook` + `UpgradeFloorGate` (`R_15: reflect_goal`), and universal
//! rule-hiding zkHOL proofs of the same gate's case table on `zkhol_semvm.sembook`.

use dsig_binfield::BinZkProfile;
use dsig_field::rng::XofRng;
use dsig_hypergraph::kernel_receipt::{pinned, prove_compute};
use dsig_hypergraph::pancake_catena_weld::Val;
use panzk_zkvm::agent_continuation::{AgentPendingForm, ToolCallSpec, ToolEvidence, UmemBoundary, resume_message};
use panzk_zkvm::bushel_host::*;
use panzk_zkvm::co_receipt::HolePredicate;
use panzk_zkvm::floor_checker::*;
use panzk_zkvm::floor_hol::{GateStep, HolGateStatement, upgrade_gate_dag};
use panzk_zkvm::prefix_umem::BitPrefix;
use panzk_zkvm::spined::SpinedGenesis;
use panzk_zkvm::zkhol::sample_dag;
use panzk_zkvm::zklean::{self, ZkLeanTables, parse_zlpub};
use panzk_zkvm::zolean::{
    UpgradeCode, ZoleanProof, ZoleanWitness, ZKHOL_SEMVM_SEMBOOK, ZKLEAN_SEMVM_SEMBOOK,
    attach_upgrade_reflection, upgrade_ctor_set, UPGRADE_FLOOR_HEAD_ID,
};
use std::time::Instant;

const ADMIN: PrincipalId = 10;
const PAYER: PrincipalId = 1;
const PAYEE: PrincipalId = 2;
const TAB_BUSHEL: BushelId = 7;
const METHODS: &[MethodShape] = &[(0, false, false), (1, true, false), (2, false, true)];

fn artifact(name: &str) -> Vec<u8> {
    std::fs::read(format!("{}/artifacts/{name}", env!("CARGO_MANIFEST_DIR"))).expect("artifact")
}

fn text(name: &str) -> String {
    String::from_utf8(artifact(name)).unwrap()
}

fn statement_tables(stem: &str) -> (Vec<u64>, ZkLeanTables) {
    let pub_io = parse_zlpub(&text(&format!("{stem}.zlpub"))).unwrap();
    let tab = ZkLeanTables::parse(&text(&format!("{stem}.zlwit"))).unwrap();
    assert_eq!(tab.pub_io, pub_io);
    (pub_io, tab)
}

/// The weakened floor (`WeakFloorStatement`: the expiry guard dropped), admitting the statement
/// about the regression `badCode`, with the tables of its genuine proof.
fn weak_floor() -> (ZkLeanFloor, ZkLeanTables) {
    let mut f = ZkLeanFloor::new(&text("zklean_floor_weak.zlface")).unwrap();
    let (pub_io, tab) = statement_tables("zklean_upgrade_weak");
    f.admit_pub_io(pub_io).unwrap();
    (f, tab)
}

/// The commitments of the floor's two statements: the new code's and the floor's own code's.
fn codes(floor: &ZkLeanFloor) -> (Digest50, Digest50) {
    let up = parse_zlpub(zklean::UPGRADE_PUB).unwrap();
    let fr = parse_zlpub(zklean::FLOORREF_PUB).unwrap();
    let find = |p: &[u64]| floor.statements().iter().find(|s| s.pub_io == p).unwrap().commitment;
    (find(&up), find(&fr))
}

/// `Code.mk` applied to four acts, all `refuse`: the dead code, from the new code's term.
fn dead_code(floor: &ZkLeanFloor, new: &Digest50) -> CodeTerm {
    let code = &floor.statement(new).unwrap().code;
    let (head, args) = code.spine();
    assert_eq!(args.len(), 4, "Code.mk takes four acts");
    let refuse = args[3].clone();
    (0..4).fold(head.clone(), |f, _| CodeTerm::App(Box::new(f), Box::new(refuse.clone())))
}

fn assert_uniform_zk(cert: &FloorCert) {
    assert!(
        cert.proof.smooth_bucket.is_some(),
        "floor cert must carry smooth_bucket padding so rule histograms do not leak (M-01)"
    );
    let ZoleanProof::Zk(ref pf) = cert.proof.proof else {
        panic!("expected hiding Zk proof in FloorCert");
    };
    assert!(
        pf.trace_shape.region_lane_vars.iter().all(Option::is_some),
        "padded floor cert must activate every region so rule presence never leaks"
    );
}

fn keyring() -> MacKeyring {
    let mut k = MacKeyring::new();
    for p in [ADMIN, PAYER, PAYEE] {
        k.enroll(p, [p as u8; 32]);
    }
    k
}

fn signed(k: &MacKeyring, caller: PrincipalId, target: (BushelId, InstanceId), seq: u64, op: HostOp) -> SignedCall {
    let mut c = SignedCall {
        caller,
        root: caller,
        authority: CallAuthority::Chain(Vec::new()),
        evidence: CallEvidence::default(),
        bushel_id: target.0,
        instance_id: target.1,
        seq,
        op,
        tag: Vec::new(),
    };
    c.tag = k.tag(caller, &host_bound_message(&DEFAULT_LOCAL_HOST_ID, &c.message())).unwrap();
    c
}

fn upgrade_call(k: &MacKeyring, seq: u64, table: &[MethodEntry], cert: Vec<u8>) -> SignedCall {
    signed(k, ADMIN, (META_BUSHEL_ID, TAB_BUSHEL), seq, HostOp::Meta(MetaOp::UpgradeVk { new_table: table.to_vec(), new_layout: LAYOUT, cert }))
}

/// The layout of the class's instances; no upgrade here changes it.
const LAYOUT: Digest50 = [1; 50];

/// A valid floor proof can still strand a live call. Keep one call pinned
/// to the old circuit while a verified Catena answer waits for the new one.
fn pending_upgrade<F: FloorChecker>(
    host: &mut BushelHost<MacKeyring, F>,
    keys: &MacKeyring,
    class: &MetaState,
    upgrade: &FloorCert,
    call: &SignedCall,
) -> (AgentPendingForm, ToolEvidence, Vec<u8>) {
    let sign = |who, digest: Digest50| keys.tag(who, &host_bound_message(&DEFAULT_LOCAL_HOST_ID, &digest)).unwrap();
    let boundary = UmemBoundary::genesis([0x39; 50]);
    let open = sign(PAYER, agent_open_message(PAYER, TAB_BUSHEL, 2, &boundary));
    host.open_agent_instance(PAYER, TAB_BUSHEL, 2, boundary.clone(), &open).unwrap();
    let kernel = pinned::catena_group_delta().unwrap();
    let digest = host.register_region_kernel(kernel.clone());
    let args = [7, 3, 5, 77, 210, 220, 17, 29, 31, 41, 2, 3, 11, 13, 19, 23, 128, 64];
    let form = |id: u8, expiry| AgentPendingForm {
        owner: PAYER,
        bushel_id: TAB_BUSHEL,
        instance_id: 2,
        pre_boundary: boundary.clone(),
        tool_use_id: vec![id],
        spec: ToolCallSpec::Kernel { kernel: digest, args: args.to_vec() },
        result_cell: BitPrefix::from_bits([true, false, id == 2]),
        membrane_vk: None,
        hole_predicate: HolePredicate::default(),
        bounds: None,
        expiry_era: Some(expiry),
        parent: None,
        profile: FLOOR_PROFILE,
    };
    let old = form(1, 1);
    let future = form(2, 100);
    let old_method = &class.method_table[1];
    assert_eq!(old_method.selector, upgrade.table[1].selector);
    assert_ne!(old_method.circuit, upgrade.table[1].circuit);
    for (pending, method) in [(&old, old_method), (&future, &upgrade.table[2])] {
        let message = agent_handler_message(pending, method);
        let owner = sign(PAYER, message);
        let controller = sign(ADMIN, message);
        assert!(host.suspend_agent_for_method(pending, method, &owner, &owner).is_err());
        assert!(host.suspend_agent_for_method(pending, method, &controller, &controller).is_err());
        let different = MethodEntry { reads_era: !method.reads_era, ..*method };
        assert!(host.suspend_agent_for_method(pending, &different, &owner, &controller).is_err());
        let id = host.suspend_agent_for_method(pending, method, &owner, &controller).unwrap();
        assert_eq!(id, pending.digest());
    }
    let id = future.digest();
    let proof = prove_compute(&kernel, &args.map(Val::W), &id, &mut XofRng::from_seed([42; 32])).unwrap();
    let evidence = ToolEvidence::Kernel(Box::new(proof));
    host.park_agent_reply(TAB_BUSHEL, 2, &id, &evidence).unwrap();
    let tag = sign(PAYER, resume_message(&future, &evidence, None));
    assert!(host.resume_parked_agent(TAB_BUSHEL, 2, &id, None, &tag).is_err());
    let rejected = host.upgrade_bushel_vk(call).unwrap();
    assert_eq!(rejected.refusal(), Some(Refusal::Meta(MetaRefusal::PendingHandler)));
    assert_eq!(host.class(TAB_BUSHEL), Some(class));
    assert_eq!(host.class_seq(TAB_BUSHEL), Some(1));
    assert_eq!(host.agent_pending_holes(TAB_BUSHEL, 2).unwrap().len(), 2);
    assert_eq!(host.agent_boundary(TAB_BUSHEL, 2), Some(&boundary));
    assert_eq!(host.agent_parked_reply(TAB_BUSHEL, 2, &id), Some(&evidence));
    host.set_anchor(AnchorView { root_era: 2, now_era: 2 });
    assert_eq!(host.evict_expired_agent_holes(TAB_BUSHEL, 2, 0), vec![old.digest()]);
    assert_eq!(host.agent_pending(TAB_BUSHEL, 2), Some(&future));
    (future, evidence, tag)
}

/// Register a class certified by `genesis`, open an escrow, refuse every certificate of `refused`,
/// then accept `upgrade`: same bushel, same instance, same asset id.
fn upgrade_flow<F: FloorChecker>(checker: F, floor_spec: Digest50, genesis: &FloorCert, upgrade: &FloorCert, refused: &[(&str, FloorCert)]) {
    let k = keyring();
    let meta = MetaState {
        vk: [0; 50],
        floor_spec,
        controller: ADMIN,
        default_domain: Some(OrderingDomain::LocalPeer),
        min_conservation_grade: panzk_zkvm::bushel_host::CertGrade::ImmediateZk,
        transfer_hook: None,
        method_table: Vec::new(),
        layout: LAYOUT,
        layout_epoch: 0,
        ratchet_min_drop: None,
        current_measure: 0,
    };
    let mut h = BushelHost::new(k.clone(), checker, meta, AnchorView { root_era: 0, now_era: 0 });

    // Registration is gated by the same floor.
    let class0 = MetaState {
        vk: table_digest(&genesis.table),
        floor_spec,
        controller: ADMIN,
        default_domain: Some(OrderingDomain::LocalPeer),
        min_conservation_grade: panzk_zkvm::bushel_host::CertGrade::ImmediateZk,
        transfer_hook: None,
        method_table: genesis.table.clone(),
        layout: LAYOUT,
        layout_epoch: 0,
        ratchet_min_drop: None,
        current_measure: 0,
    };
    let mut bad_genesis = class0.clone();
    bad_genesis.method_table = table_naming([9; 50], METHODS);
    bad_genesis.vk = table_digest(&bad_genesis.method_table);
    let reg = signed(&k, ADMIN, (META_BUSHEL_ID, TAB_BUSHEL), 0, HostOp::Register { genesis: bad_genesis, cert: genesis.to_bytes() });
    assert_eq!(h.register_bushel(&reg).unwrap().refusal(), Some(Refusal::Register(RegisterRefusal::FloorRegression)));
    let reg = signed(&k, ADMIN, (META_BUSHEL_ID, TAB_BUSHEL), 0, HostOp::Register { genesis: class0.clone(), cert: genesis.to_bytes() });
    assert!(h.register_bushel(&reg).unwrap().accepted().is_some());
    let params = TabParams { asset: TAB_BUSHEL, budget: 1000, grace: 10, expiry: 100, payer: PAYER, payee: PAYEE };
    assert!(h.submit(&signed(&k, PAYER, (TAB_BUSHEL, 1), 0, HostOp::OpenTab(params))).unwrap().accepted().is_some());
    let escrow = *h.tab(TAB_BUSHEL, 1).unwrap();

    for (what, c) in refused {
        let r = h.upgrade_bushel_vk(&upgrade_call(&k, 1, &c.table, c.to_bytes())).unwrap();
        assert_eq!(r.refusal(), Some(Refusal::Meta(MetaRefusal::FloorRegression)), "{what}");
    }
    // A valid proof with a table naming other code.
    let mut forged = upgrade.table.clone();
    forged[1].circuit = [7; 50];
    let r = h.upgrade_bushel_vk(&upgrade_call(&k, 1, &forged, FloorCert { table: forged.clone(), proof: upgrade.proof.clone() }.to_bytes()));
    assert_eq!(r.unwrap().refusal(), Some(Refusal::Meta(MetaRefusal::FloorRegression)), "a table naming other code");
    // A valid table with a damaged proof.
    let mut damaged = upgrade.to_bytes();
    let mid = damaged.len() / 2;
    damaged[mid] ^= 1;
    let r = h.upgrade_bushel_vk(&upgrade_call(&k, 1, &upgrade.table, damaged)).unwrap();
    assert_eq!(r.refusal(), Some(Refusal::Meta(MetaRefusal::FloorRegression)), "a damaged proof");
    // The genesis certificate (a proof about other code) offered for the new table.
    if genesis.table != upgrade.table {
        let r = h.upgrade_bushel_vk(&upgrade_call(&k, 1, &upgrade.table, genesis.to_bytes())).unwrap();
        assert_eq!(r.refusal(), Some(Refusal::Meta(MetaRefusal::FloorRegression)), "a certificate of another table");
        let swapped = FloorCert { table: upgrade.table.clone(), proof: genesis.proof.clone() };
        let r = h.upgrade_bushel_vk(&upgrade_call(&k, 1, &upgrade.table, swapped.to_bytes())).unwrap();
        assert_eq!(r.refusal(), Some(Refusal::Meta(MetaRefusal::FloorRegression)), "a proof about other code");
    }
    // Refusals changed nothing.
    assert_eq!(h.class(TAB_BUSHEL), Some(&class0));
    assert_eq!(h.class_seq(TAB_BUSHEL), Some(1));

    // The ZkLean example changes the installed circuit. Retry the identical
    // signed call after the only incompatible obligation has expired.
    let call = upgrade_call(&k, 1, &upgrade.table, upgrade.to_bytes());
    let pending = (genesis.table != upgrade.table).then(|| pending_upgrade(&mut h, &k, &class0, upgrade, &call));
    let r = h.upgrade_bushel_vk(&call).unwrap();
    assert!(r.accepted().is_some());
    let class = h.class(TAB_BUSHEL).unwrap();
    assert_eq!(class.vk, table_digest(&upgrade.table));
    assert_eq!(class.vk != class0.vk, genesis.table != upgrade.table);
    assert_eq!(class.floor_spec, floor_spec);
    assert_eq!(h.class_seq(TAB_BUSHEL), Some(2));
    assert_eq!(h.tab(TAB_BUSHEL, 1), Some(&escrow));
    assert_eq!(h.tab(TAB_BUSHEL, 1).unwrap().asset, TAB_BUSHEL);
    if let Some((future, evidence, tag)) = pending {
        let id = future.digest();
        assert_eq!(h.agent_parked_reply(TAB_BUSHEL, 2, &id), Some(&evidence));
        let post = future.pre_boundary.write(&future.result_cell, &future.spec, &evidence.output_digest()).unwrap();
        let submitted = h.resume_parked_agent(TAB_BUSHEL, 2, &id, None, &tag).unwrap();
        assert_eq!(submitted.accepted().unwrap().next_commit, post.root());
        assert_eq!(h.agent_boundary(TAB_BUSHEL, 2), Some(&post));
        assert_eq!(h.agent_parked_reply(TAB_BUSHEL, 2, &id), None);
        assert!(h.resume_parked_agent(TAB_BUSHEL, 2, &id, None, &tag).is_err());
    }
    assert!(h.verify_log());
}

/// The floor's two statements execute cleanly on universal `zklean_semvm.sembook` under ONE shared
/// 48-byte `HolographicEnv` root (`R_15: reflect_goal` + `UpgradeFloorGate`); the regression's
/// tables satisfy only the weakened floor; statements over another interface and damaged witnesses
/// are refused.
#[test]
fn zklean_upgrade_gate_trace_satisfies_pinned_circuit() {
    let floor = ZkLeanFloor::upgrade_gate().expect("pinned upgrade gate");
    let (new, own) = codes(&floor);
    assert_ne!(new, own, "the floor's own code is other code");
    assert_eq!(code_commitment(&floor.statement(&new).unwrap().code), new, "the commitment is the code's");
    assert_ne!(floor.circuit_for(&new), floor.circuit_for(&own));
    assert_eq!(floor.statement(&new).unwrap().upgrade_code, Some(UpgradeCode::NEW_CODE));
    assert_eq!(floor.statement(&own).unwrap().upgrade_code, Some(UpgradeCode::FLOOR_CODE));
    // Any code has a statement here. The dead code's is false in Lean (`dead_not_floor`), so it has no proof.
    let dead = code_commitment(&dead_code(&floor, &new));
    assert_eq!(floor.statement(&dead).unwrap().upgrade_code, Some(UpgradeCode::DEAD_CODE));
    assert_eq!(floor.statements().len(), 625);
    for s in floor.statements() {
        let code = s.upgrade_code.expect("a code of the language");
        assert_eq!(s.goal_hash, code.statement(UPGRADE_FLOOR_HEAD_ID).goal_hash(), "{code:?}");
    }

    let tab = ZkLeanTables::parse(&text("zklean_upgrade.zlwit")).unwrap();
    let s = floor.statement(&new).unwrap();
    assert_eq!(tab.pub_io, s.pub_io, "the witness proves the pinned statement");
    let t0 = Instant::now();
    let (matched, wit) = floor.witness_for(&tab).unwrap();
    assert_eq!(matched.commitment, new);
    let (exec, goal_hash) = wit.execute(&floor.env).unwrap();
    assert_eq!(goal_hash, s.goal_hash);
    println!(
        "zklean upgrade gate (zolean sem_vm): {} arena words, {} hash ops, 48B env_root, sembook {} B, zlwit {} B, convert+exec {:?}",
        exec.arena_words.len(),
        exec.hash_ops.len(),
        ZKLEAN_SEMVM_SEMBOOK.len(),
        text("zklean_upgrade.zlwit").len(),
        t0.elapsed()
    );

    let (_, own_tab) = statement_tables("zklean_upgrade_floorref");
    let (matched_own, mut own_wit) = floor.witness_for(&own_tab).unwrap();
    assert_eq!(matched_own.commitment, own);
    let (_, own_goal_hash) = own_wit.execute(&floor.env).unwrap();
    assert_eq!(own_goal_hash, floor.statement(&own).unwrap().goal_hash);
    assert_ne!(own_goal_hash, s.goal_hash);
    // Attempting to reflect `NEW_CODE` against `FLOOR_CODE`'s proof traps in `R_15`.
    attach_upgrade_reflection(&mut own_wit, UpgradeCode::NEW_CODE.pack_cmd(false), UPGRADE_FLOOR_HEAD_ID).unwrap();
    assert!(
        own_wit.execute(&floor.env).is_err(),
        "a proof about the floor's code cannot reflect the new code"
    );

    let (weak, weak_tab) = weak_floor();
    let (ws, weak_wit) = weak.witness_for(&weak_tab).unwrap();
    let (_, weak_goal_hash) = weak_wit.execute(&weak.env).unwrap();
    assert_eq!(weak_goal_hash, ws.goal_hash);
    assert_ne!(weak.digest, floor.digest);
    assert_ne!(weak.env.env_root, floor.env.env_root);
    // The regression's witness, offered to the real floor: refused!
    assert!(floor.witness_for(&weak_tab).is_err());
    assert!(floor.certify(&weak_tab, METHODS, [4; 32]).is_err());
    // A statement over the weakened interface is not one over the floor.
    let mut f2 = ZkLeanFloor::new(zklean::FLOOR_FACE).unwrap();
    let (wp, _) = statement_tables("zklean_upgrade_weak");
    assert!(f2.admit_pub_io(wp).is_err());
    // A goal moved to an interface expression, and a goal moved to the code term itself.
    let (mut p, _) = statement_tables("zklean_upgrade");
    let g = p.len() - 1;
    p[g] = 1;
    assert!(f2.admit_pub_io(p).is_err());
    let (mut p, _) = statement_tables("zklean_upgrade");
    p[g] -= 1;
    assert!(f2.admit_pub_io(p).is_err());

    // Negative soundness teeth on tampered proof witnesses:
    // 1. Goal row claiming the goal of another expression traps in `zklean_semvm.sembook`.
    let cap = tab.tables[2].len();
    let mut bad = tab.clone();
    bad.tables[2][cap - 1].1[10] = bad.tables[2][cap - 1].1[9];
    let bad_wit = ZoleanWitness::from_zlwit_in_env(&bad, &floor.env, &upgrade_ctor_set()).unwrap();
    assert!(bad_wit.execute(&floor.env).is_err(), "forged goal row must trap");
    // 2. Private application-typing row whose conclusion is rewritten traps.
    let r = (0..cap).rev().find(|&r| tab.tables[2][r].0 == Some(18)).expect("an application typing row");
    let mut bad = tab.clone();
    bad.tables[2][r].1[10] = bad.tables[2][r].1[9];
    let bad_wit = ZoleanWitness::from_zlwit_in_env(&bad, &floor.env, &upgrade_ctor_set()).unwrap();
    assert!(bad_wit.execute(&floor.env).is_err(), "forged TyApp conclusion must trap");
    // 3. Keep row whose expression has a loose bound variable at or above its cutoff traps.
    let mut bad_wit = wit.clone();
    let keep_idx = bad_wit
        .facts
        .iter()
        .position(|f| {
            f.op_tag <= 1
                && matches!(f.rule, panzk_zkvm::zolean::ZoleanFactRule::CongSubstApp { sub: 7, .. })
        })
        .expect("an Inst/Lift OpKeep row");
    let bvar_expr = bad_wit.exprs.len() as u32;
    let cut = bad_wit.facts[keep_idx].n3_or_cut as u64;
    bad_wit.exprs.push(panzk_zkvm::zolean::ZoleanExprKind::Bvar(cut));
    bad_wit.facts[keep_idx].a_expr = bvar_expr;
    bad_wit.facts[keep_idx].b_expr = bvar_expr;
    bad_wit.facts[keep_idx].force_cut = true;
    if let panzk_zkvm::zolean::ZoleanFactRule::CongSubstApp { ref mut e1, .. } = bad_wit.facts[keep_idx].rule {
        *e1 = bvar_expr;
    }
    assert!(bad_wit.execute(&floor.env).is_err(), "OpKeep with loose bvar at cutoff must trap");
}

/// A daemon does not start with an interface that none of its registrations could be checked against.
#[test]
fn a_daemon_takes_the_interface_it_can_check_and_no_other() {
    let mut genesis = SpinedGenesis::new([0x51; 32], ADMIN);
    genesis.zklean_faces = vec![zklean::FLOOR_FACE.into()];
    let floor = ZkLeanFloor::upgrade_gate().unwrap();
    let known = genesis.floor_checker().unwrap();
    assert_eq!(known.floor(&floor.digest).unwrap().statements(), floor.statements());
    assert!(genesis.build_host().is_ok());
    genesis.zklean_faces.push(text("zklean_floor_weak.zlface"));
    assert!(genesis.build_host().is_err());
}

/// The full upgrade flow on the real ZkLean gate (`zklean_semvm.sembook` + `UpgradeFloorGate` on
/// `ZKU1`): a class registered with the floor's own code, upgraded to the new code.
#[test]
fn zklean_floor_gates_bushel_upgrades() {
    let floor = ZkLeanFloor::upgrade_gate().unwrap();
    let floor_spec = floor.digest;
    let (new, own) = codes(&floor);
    let tab = ZkLeanTables::parse(&text("zklean_upgrade.zlwit")).unwrap();
    let (_, own_tab) = statement_tables("zklean_upgrade_floorref");
    let t0 = Instant::now();
    let genesis = floor.certify(&own_tab, METHODS, [1; 32]).unwrap();
    assert_uniform_zk(&genesis);
    println!("zklean floor proof (floor code, Uniform): {} B, prove {:?}", genesis.proof.to_bytes().len(), t0.elapsed());
    assert_eq!(genesis.table, table_naming(floor.circuit_for(&own), METHODS), "the table names the code, not the proof");
    let t0 = Instant::now();
    let upgrade = floor.certify(&tab, METHODS, [2; 32]).unwrap();
    assert_uniform_zk(&upgrade);
    println!("zklean floor proof (new code, Uniform): {} B, prove {:?}", upgrade.proof.to_bytes().len(), t0.elapsed());
    assert_eq!(upgrade.table, table_naming(floor.circuit_for(&new), METHODS));
    let (weak, weak_tab) = weak_floor();
    let weak_cert = weak.certify(&weak_tab, METHODS, [3; 32]).unwrap();
    assert_uniform_zk(&weak_cert);
    let rebound = FloorCert { table: upgrade.table.clone(), proof: weak_cert.proof.clone() };
    let dead = table_naming(floor.circuit_for(&code_commitment(&dead_code(&floor, &new))), METHODS);
    let dead_cert = FloorCert { table: dead, proof: upgrade.proof.clone() };
    // The checker of a `panzk-spined` started with `--zklean-face artifacts/zklean_floor.zlface`.
    let mut daemon = SpinedGenesis::new([0x51; 32], ADMIN);
    daemon.zklean_faces = vec![zklean::FLOOR_FACE.into()];
    let checker = daemon.floor_checker().unwrap();
    let bytes = upgrade.to_bytes();
    let t1 = Instant::now();
    assert!(checker.check(&table_digest(&upgrade.table), &floor_spec, &bytes));
    println!("zklean floor cert (Uniform): {} B, decode+verify {:?}", bytes.len(), t1.elapsed());
    upgrade_flow(
        checker,
        floor_spec,
        &genesis,
        &upgrade,
        &[
            ("the regression's proof", weak_cert),
            ("the regression's proof, rebound to the new code", rebound),
            ("the new code's proof for a table naming the dead code", dead_cert),
        ],
    );
}

/// The ZkLean checker end to end on a statement small enough for any host: the default ZkLean
/// statement (`∀ n, Nat.rec … n = n`) stands in as a floor.
#[test]
fn zklean_floor_checker_verifies_and_binds() {
    let tab = ZkLeanTables::parse(zklean::DEFAULT_WIT).unwrap();
    let floor = ZkLeanFloor::single(&tab).unwrap();
    let digest = floor.digest;
    let t0 = Instant::now();
    let cert = floor.certify(&tab, METHODS, [5; 32]).unwrap();
    let tp = t0.elapsed();
    assert_uniform_zk(&cert);
    let bytes = cert.to_bytes();
    assert_eq!(FloorCert::from_bytes(&bytes).as_ref(), Some(&cert));
    let mut checker = ZkLeanFloorChecker::new();
    checker.add(floor);
    let vk = table_digest(&cert.table);
    let t1 = Instant::now();
    assert!(checker.check(&vk, &digest, &bytes));
    println!("zklean floor cert (default, Uniform): {} B, prove {tp:?}, decode+verify {:?}", bytes.len(), t1.elapsed());
    assert!(!checker.check(&vk, &[0; 50], &bytes), "an unknown floor");
    assert!(!checker.check(&[0; 50], &digest, &bytes), "another vk");
    assert!(!checker.check(&vk, &digest, &bytes[..bytes.len() - 1]), "a truncated certificate");
    let mut trailing = bytes.clone();
    trailing.push(0);
    assert!(!checker.check(&vk, &digest, &trailing), "trailing bytes");
}

/// A checker verifies at its own profile, `Standard128` unless built otherwise: a certificate
/// proved at `Everyday80` is refused by the default checker and taken only by one built at
/// `Everyday80`, which in turn refuses a `Standard128` certificate.
#[test]
fn zklean_floor_checker_refuses_a_certificate_of_another_profile() {
    let tab = ZkLeanTables::parse(zklean::DEFAULT_WIT).unwrap();
    let floor = || ZkLeanFloor::single(&tab).unwrap();
    let digest = floor().digest;
    let weak = floor().certify_with_profile(BinZkProfile::Everyday80, &tab, METHODS, [6; 32]).unwrap();
    let strong = floor().certify(&tab, METHODS, [7; 32]).unwrap();
    assert_uniform_zk(&weak);
    assert_uniform_zk(&strong);
    assert_eq!(weak.table, strong.table);
    let vk = table_digest(&weak.table);

    let mut standard = ZkLeanFloorChecker::new();
    assert_eq!(standard.profile(), BinZkProfile::Standard128);
    standard.add(floor());
    assert!(standard.check(&vk, &digest, &strong.to_bytes()));
    assert!(!standard.check(&vk, &digest, &weak.to_bytes()), "an Everyday80 certificate at a Standard128 checker");

    let mut everyday = ZkLeanFloorChecker::with_profile_for_testing(BinZkProfile::Everyday80);
    everyday.add(floor());
    assert!(everyday.check(&vk, &digest, &weak.to_bytes()));
    assert!(!everyday.check(&vk, &digest, &strong.to_bytes()), "a Standard128 certificate at an Everyday80 checker");
}

/// The full upgrade flow with universal rule-hiding zkHOL proofs (`zkhol_semvm.sembook` on
/// `ZKU1`) of the gate's case table.
#[test]
fn zkhol_floor_gates_bushel_upgrades() {
    let floor = ZkHolFloor::upgrade_gate().expect("universal zkHOL gate");
    let floor_spec = floor.digest;
    let (d, target) = upgrade_gate_dag(GateStep::New).unwrap();
    assert!(upgrade_gate_dag(GateStep::Regression).is_err(), "the regression has no derivation");
    assert!(upgrade_gate_dag(GateStep::Dead).is_err(), "the dead step has no derivation");
    println!(
        "zkhol upgrade gate (universal sembook): {} steps, {} arena rows, {} memo rows, sembook {} B",
        d.steps.len(),
        d.w.ar.len(),
        d.w.memo.len(),
        ZKHOL_SEMVM_SEMBOOK.len()
    );
    let t0 = Instant::now();
    let genesis = floor.certify(&d, target, METHODS, [1; 32]).unwrap();
    let tp = t0.elapsed();
    assert_uniform_zk(&genesis);
    let mut checker = ZkHolFloorChecker::new();
    checker.add(ZkHolFloor::upgrade_gate().unwrap());
    let t1 = Instant::now();
    assert!(checker.check(&table_digest(&genesis.table), &floor_spec, &genesis.to_bytes()));
    println!("zkhol floor proof (Uniform): {} B, prove {tp:?}, decode+verify {:?}", genesis.proof.to_bytes().len(), t1.elapsed());
    let upgrade = floor.certify(&d, target, METHODS, [2; 32]).unwrap();
    assert_uniform_zk(&upgrade);
    // A genuine proof of another sequent (the sample derivation), bound to this floor's name.
    let (sd, last) = sample_dag();
    let other = HolGateStatement::from_dag(&sd, last).unwrap();
    let proof = other.prove(&sd, last, FLOOR_PROFILE, [3; 32]).unwrap();
    let rebound = FloorCert { table: table_naming(floor.circuit_name(), METHODS), proof };
    upgrade_flow(checker, floor_spec, &genesis, &upgrade, &[("a proof of another sequent", rebound)]);
}

/// `[C-02]` & `[M-01]` adversarial refuter: a 1-step `G ⊢ G` `BusPortDir::ImportHyp` circular ZK
/// certificate AND an unpadded histogram-leaking ZK certificate are both rejected by
/// `ZkLeanFloorChecker` and `UpgradeFloorGate`.
#[test]
fn zklean_floor_checker_rejects_circular_import_hyp_and_unpadded_proofs() {
    use panzk_zkvm::zolean::{
        BusPortDir, ZoleanBusWitness, ZoleanCert, ZoleanExprKind, ZoleanFactRule, ZoleanFactStep,
        EMPTY_CTX_SENTINEL, IMPORT_FVAR_BASE, ZOLEAN_PROP_BUS_SCHEMA,
    };

    let floor = ZkLeanFloor::upgrade_gate().unwrap();
    let floor_spec = floor.digest;
    let (new, _) = codes(&floor);
    let tab = ZkLeanTables::parse(&text("zklean_upgrade.zlwit")).unwrap();
    let (_, mut wit) = floor.witness_for(&tab).unwrap();

    // 1. Unpadded (`smooth_bucket = None`) proof of the real statement is rejected by `ZkLeanFloorChecker` (`M-01`):
    let unpadded_proof =
        ZoleanCert::prove_zklean_zk(&floor.env, &wit, BinZkProfile::Everyday80, [0xA1; 32]).unwrap();
    let unpadded_cert = FloorCert {
        table: table_naming(floor.circuit_for(&new), METHODS),
        proof: unpadded_proof,
    };
    let vk = table_digest(&unpadded_cert.table);
    let mut checker = ZkLeanFloorChecker::with_profile_for_testing(BinZkProfile::Everyday80);
    checker.add(ZkLeanFloor::upgrade_gate().unwrap());
    assert!(
        !checker.check(&vk, &floor_spec, &unpadded_cert.to_bytes()),
        "[M-01] ZkLeanFloorChecker must reject unpadded histogram-leaking proofs"
    );

    // 2. 1-step circular `G ⊢ G` `BusPortDir::ImportHyp` padded ZK proof (`C-02`) is rejected by BOTH
    //    `UpgradeFloorGate` and `ZkLeanFloorChecker`:
    let goal_idx = wit.goal_expr_idx;
    let goal_hash = wit.compute_goal_hash().unwrap();
    let gw = panzk_zkvm::zolean::digest48_to_words(&goal_hash);
    let goal_eh = [gw[0], gw[1], gw[2], gw[3]];
    let fake_pf = wit.exprs.len() as u32;
    wit.exprs.push(ZoleanExprKind::Fvar(u64::from(IMPORT_FVAR_BASE)));
    wit.facts = vec![ZoleanFactStep {
        rank: 1,
        cls: 1,
        n3_or_cut: 0,
        op_tag: 0,
        g_ctx: EMPTY_CTX_SENTINEL,
        c_field: 0,
        a_expr: fake_pf,
        b_expr: goal_idx,
        f3_lo: 0,
        f3_hi: 0,
        force_cut: false,
        rule: ZoleanFactRule::BusImportHyp { port_idx: 0, schema: ZOLEAN_PROP_BUS_SCHEMA },
    }];
    wit.goal_fact_idx = 0;
    wit.bus_ports = vec![ZoleanBusWitness {
        direction: BusPortDir::ImportHyp,
        schema: ZOLEAN_PROP_BUS_SCHEMA,
        payload_words: goal_eh,
        salt: [0xC201, 0xC202, 0xC203, 0xC204],
    }];
    let circular_proof =
        ZoleanCert::prove_zklean_zk_padded(&floor.env, &wit, BinZkProfile::Everyday80, [0xC2; 32])
            .expect("open-assumption proving succeeds");
    assert!(
        floor
            .upgrade_floor_gate()
            .unwrap()
            .verify_and_install(&circular_proof, BinZkProfile::Everyday80, dsig_binfield::BinTarget::Qrom128)
            .is_err(),
        "[C-02] UpgradeFloorGate must reject circular ImportHyp proof"
    );
    let circular_cert = FloorCert {
        table: table_naming(floor.circuit_for(&new), METHODS),
        proof: circular_proof,
    };
    assert!(
        !checker.check(&vk, &floor_spec, &circular_cert.to_bytes()),
        "[C-02] ZkLeanFloorChecker must reject circular ImportHyp proof"
    );
}
