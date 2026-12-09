//! `BushelHost` upgrades gated by floor checkers that verify zero-knowledge proofs: ZkLean proofs
//! of `PanZk.ZkLean.UpgradeFloor.FloorStatement code` (the code refines the floor and keeps every
//! tab live), and zkHOL proofs of the same gate's case table.

use dsig_binfield::BinZkProfile;
use dsig_realcrypto::sha256::sha256;
use panzk_zkvm::bushel_host::*;
use panzk_zkvm::floor_checker::*;
use panzk_zkvm::floor_hol::{GateStep, upgrade_gate_dag};
use panzk_zkvm::zkhol::sample_dag;
use panzk_zkvm::zkhol_circuit::ZkHolCircuit;
use panzk_zkvm::zklean::{self, ZkLeanCircuit, ZkLeanTables, parse_zlpub};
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

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn pinned(stem: &str) -> (ZkLeanCircuit, Vec<u64>, ZkLeanTables) {
    let slbc = artifact(&format!("{stem}.slbc"));
    let prog = text(&format!("{stem}.zlprog"));
    let c = ZkLeanCircuit::pinned(&slbc, &prog, &hex(&sha256(&slbc)), &hex(&sha256(prog.as_bytes()))).unwrap();
    let pub_io = parse_zlpub(&text(&format!("{stem}.zlpub"))).unwrap();
    let tab = ZkLeanTables::parse(&text(&format!("{stem}.zlwit"))).unwrap();
    assert_eq!(tab.pub_io, pub_io);
    (c, pub_io, tab)
}

/// The weakened floor (`WeakFloorStatement`: the expiry guard dropped), admitting the statement
/// about the regression `badCode`, with the tables of its genuine proof.
fn weak_floor() -> (ZkLeanFloor, ZkLeanTables) {
    let mut f = ZkLeanFloor::new(&text("zklean_floor_weak.zlface")).unwrap();
    let (c, pub_io, tab) = pinned("zklean_upgrade_weak");
    f.admit(c, pub_io).unwrap();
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

/// Register a class certified by `genesis`, open an escrow, refuse every certificate of `refused`,
/// then accept `upgrade`: same bushel, same instance, same asset id.
fn upgrade_flow<F: FloorChecker>(checker: F, floor_spec: Digest50, genesis: &FloorCert, upgrade: &FloorCert, refused: &[(&str, FloorCert)]) {
    let k = keyring();
    let meta = MetaState {
        vk: [0; 50],
        floor_spec,
        controller: ADMIN,
        anchor_domain: OrderingDomain::LocalPeer,
        method_table: Vec::new(),
        layout: LAYOUT,
        layout_epoch: 0,
    };
    let mut h = BushelHost::new(k.clone(), checker, meta, AnchorView { root_era: 0, now_era: 0 });

    // Registration is gated by the same floor.
    let class0 = MetaState {
        vk: table_digest(&genesis.table),
        floor_spec,
        controller: ADMIN,
        anchor_domain: OrderingDomain::LocalPeer,
        method_table: genesis.table.clone(),
        layout: LAYOUT,
        layout_epoch: 0,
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

    // The honest upgrade.
    let r = h.upgrade_bushel_vk(&upgrade_call(&k, 1, &upgrade.table, upgrade.to_bytes())).unwrap();
    assert!(r.accepted().is_some());
    let class = h.class(TAB_BUSHEL).unwrap();
    assert_eq!(class.vk, table_digest(&upgrade.table));
    assert_eq!(class.vk != class0.vk, genesis.table != upgrade.table);
    assert_eq!(class.floor_spec, floor_spec);
    assert_eq!(h.class_seq(TAB_BUSHEL), Some(2));
    assert_eq!(h.tab(TAB_BUSHEL, 1), Some(&escrow));
    assert_eq!(h.tab(TAB_BUSHEL, 1).unwrap().asset, TAB_BUSHEL);
    assert!(h.verify_log());
}

/// The floor's two statements fill traces that satisfy their pinned circuits and name two
/// different codes; the regression's tables satisfy only the weakened floor's circuit; statements
/// over another interface, and damaged tables, are refused.
#[test]
fn zklean_upgrade_gate_trace_satisfies_pinned_circuit() {
    let floor = ZkLeanFloor::upgrade_gate().expect("pinned upgrade gate");
    let (new, own) = codes(&floor);
    assert_ne!(new, own, "the floor's own code is other code");
    assert_eq!(code_commitment(&floor.statement(&new).unwrap().code), new, "the commitment is the code's");
    assert_ne!(floor.circuit_for(&new), floor.circuit_for(&own));
    let dead = code_commitment(&dead_code(&floor, &new));
    assert!(floor.statement(&dead).is_none(), "dead code has no statement");
    let tab = ZkLeanTables::parse(&text("zklean_upgrade.zlwit")).unwrap();
    let s = floor.statement(&new).unwrap();
    assert_eq!(tab.pub_io, s.pub_io, "the witness proves the pinned statement");
    let t0 = Instant::now();
    let words = s.circuit.witness(&tab).unwrap();
    s.circuit.check(&s.pub_io, &words).unwrap();
    println!(
        "zklean upgrade gate: {} words, {} public words, slbc {} B, zlwit {} B, fill+check {:?}",
        words.len(),
        s.pub_io.len(),
        zklean::UPGRADE_SLBC.len(),
        text("zklean_upgrade.zlwit").len(),
        t0.elapsed()
    );
    let (_, _, own_tab) = pinned("zklean_upgrade_floorref");
    let so = floor.statement(&own).unwrap();
    let own_words = so.circuit.witness(&own_tab).unwrap();
    so.circuit.check(&so.pub_io, &own_words).unwrap();
    assert!(s.circuit.check(&s.pub_io, &own_words).is_err(), "a proof about the floor's code is not one about the new code");

    let (weak, weak_tab) = weak_floor();
    let ws = &weak.statements()[0];
    let weak_words = ws.circuit.witness(&weak_tab).unwrap();
    ws.circuit.check(&ws.pub_io, &weak_words).unwrap();
    assert_ne!(weak.digest, floor.digest);
    // The regression's trace, offered as the floor's: the public words differ.
    assert!(s.circuit.check(&s.pub_io, &weak_words).is_err());
    assert!(floor.certify(&weak_tab, METHODS, [4; 32]).is_err());
    // A statement over the weakened interface is not one over the floor.
    let mut f2 = ZkLeanFloor::new(zklean::FLOOR_FACE).unwrap();
    let (wc, wp, _) = pinned("zklean_upgrade_weak");
    assert!(f2.admit(wc, wp).is_err());
    // A goal moved to an interface expression, and a goal moved to the code term itself.
    let (c, mut p, _) = pinned("zklean_upgrade");
    let g = p.len() - 1;
    p[g] = 1;
    assert!(f2.admit(c, p).is_err());
    let (c, mut p, _) = pinned("zklean_upgrade");
    p[g] -= 1;
    assert!(f2.admit(c, p).is_err());
    // The goal row claiming the goal of another public expression, and a private fact row whose
    // conclusion is rewritten.
    let cap = tab.tables[2].len();
    let mut bad = tab.clone();
    bad.tables[2][cap - 1].1[10] = bad.tables[2][cap - 1].1[9];
    assert!(s.circuit.witness(&bad).is_ok_and(|w| s.circuit.check(&s.pub_io, &w).is_err()));
    let r = (0..cap).rev().find(|&r| bad.tables[2][r].0 == Some(18)).expect("an application typing row");
    let mut bad = tab.clone();
    bad.tables[2][r].1[10] = bad.tables[2][r].1[9];
    assert!(s.circuit.witness(&bad).is_ok_and(|w| s.circuit.check(&s.pub_io, &w).is_err()));
    // A keep row whose expression has a loose bound variable at its cutoff.
    let keep = 51;
    let rk = (0..cap).find(|&r| tab.tables[2][r].0 == Some(keep)).expect("a keep row");
    let mut bad = tab.clone();
    let h = bad.tables[2][rk].1[9] as usize;
    bad.tables[1][h].1[8] = bad.tables[2][rk].1[15] + 1;
    assert!(s.circuit.witness(&bad).is_ok_and(|w| s.circuit.check(&s.pub_io, &w).is_err()));
}

/// The full upgrade flow on the real ZkLean gate: a class registered with the floor's own code,
/// upgraded to the new code.
#[test]
fn zklean_floor_gates_bushel_upgrades() {
    let floor = ZkLeanFloor::upgrade_gate().unwrap();
    let floor_spec = floor.digest;
    let (new, own) = codes(&floor);
    let tab = ZkLeanTables::parse(&text("zklean_upgrade.zlwit")).unwrap();
    let (_, _, own_tab) = pinned("zklean_upgrade_floorref");
    let t0 = Instant::now();
    let genesis = floor.certify(&own_tab, METHODS, [1; 32]).unwrap();
    println!("zklean floor proof (floor code): {} B, prove {:?}", genesis.proof.byte_len(), t0.elapsed());
    assert_eq!(genesis.table, table_naming(floor.circuit_for(&own), METHODS), "the table names the code, not the proof");
    let t0 = Instant::now();
    let upgrade = floor.certify(&tab, METHODS, [2; 32]).unwrap();
    println!("zklean floor proof (new code): {} B, prove {:?}", upgrade.proof.byte_len(), t0.elapsed());
    assert_eq!(upgrade.table, table_naming(floor.circuit_for(&new), METHODS));
    let (weak, weak_tab) = weak_floor();
    let weak_cert = weak.certify(&weak_tab, METHODS, [3; 32]).unwrap();
    let rebound = FloorCert { table: upgrade.table.clone(), proof: weak_cert.proof.clone() };
    let dead = table_naming(floor.circuit_for(&code_commitment(&dead_code(&floor, &new))), METHODS);
    let dead_cert = FloorCert { table: dead, proof: upgrade.proof.clone() };
    let mut checker = ZkLeanFloorChecker::new();
    checker.add(ZkLeanFloor::upgrade_gate().unwrap());
    let bytes = upgrade.to_bytes();
    let t1 = Instant::now();
    assert!(checker.check(&table_digest(&upgrade.table), &floor_spec, &bytes));
    println!("zklean floor cert: {} B, decode+verify {:?}", bytes.len(), t1.elapsed());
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
    let c = ZkLeanCircuit::default_pinned().unwrap();
    let tab = ZkLeanTables::parse(zklean::DEFAULT_WIT).unwrap();
    let floor = ZkLeanFloor::single(zklean::DEFAULT_SLBC, c, tab.pub_io.clone());
    let digest = floor.digest;
    let t0 = Instant::now();
    let cert = floor.certify(&tab, METHODS, [5; 32]).unwrap();
    let tp = t0.elapsed();
    let bytes = cert.to_bytes();
    assert_eq!(FloorCert::from_bytes(&bytes).as_ref(), Some(&cert));
    let mut checker = ZkLeanFloorChecker::new();
    checker.add(floor);
    let vk = table_digest(&cert.table);
    let t1 = Instant::now();
    assert!(checker.check(&vk, &digest, &bytes));
    println!("zklean floor cert: {} B, prove {tp:?}, decode+verify {:?}", bytes.len(), t1.elapsed());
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
    let floor = || ZkLeanFloor::single(zklean::DEFAULT_SLBC, ZkLeanCircuit::default_pinned().unwrap(), tab.pub_io.clone());
    let digest = floor().digest;
    let weak = floor().certify_with_profile(BinZkProfile::Everyday80, &tab, METHODS, [6; 32]).unwrap();
    let strong = floor().certify(&tab, METHODS, [7; 32]).unwrap();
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

/// The full upgrade flow with zkHOL proofs of the gate's case table.
#[test]
fn zkhol_floor_gates_bushel_upgrades() {
    let floor = ZkHolFloor::upgrade_gate().expect("pinned zkHOL gate");
    let floor_spec = floor.digest;
    let (d, target) = upgrade_gate_dag(GateStep::New).unwrap();
    assert!(upgrade_gate_dag(GateStep::Regression).is_err(), "the regression has no derivation");
    assert!(upgrade_gate_dag(GateStep::Dead).is_err(), "the dead step has no derivation");
    println!(
        "zkhol upgrade gate: {} steps, {} arena rows, {} memo rows, {} words, slbc {} B",
        d.steps.len(),
        d.w.ar.len(),
        d.w.memo.len(),
        floor.circuit.num_words(),
        panzk_zkvm::floor_hol::UPGRADE_SLBC.len()
    );
    let t0 = Instant::now();
    let genesis = floor.certify(&d, target, METHODS, [1; 32]).unwrap();
    let tp = t0.elapsed();
    let mut checker = ZkHolFloorChecker::new();
    checker.add(ZkHolFloor::upgrade_gate().unwrap());
    let t1 = Instant::now();
    assert!(checker.check(&table_digest(&genesis.table), &floor_spec, &genesis.to_bytes()));
    println!("zkhol floor proof: {} B, prove {tp:?}, decode+verify {:?}", genesis.proof.byte_len(), t1.elapsed());
    let upgrade = floor.certify(&d, target, METHODS, [2; 32]).unwrap();
    // A genuine proof of another sequent (the sample derivation), bound to this floor's name.
    let other = ZkHolCircuit::default_pinned().unwrap();
    let (sd, last) = sample_dag();
    let proof = other.prove_with(ZKHOL_FLOOR_CONTEXT, FLOOR_PROFILE, &sd, last, [3; 32]).unwrap();
    let rebound = FloorCert { table: table_naming(floor.circuit_name(), METHODS), proof };
    upgrade_flow(checker, floor_spec, &genesis, &upgrade, &[("a proof of another sequent", rebound)]);
}
