#![cfg(feature = "cap-fold")]

use std::collections::BTreeMap;
use std::time::Instant;

use dsig_binfield::BinZkProfile;
use panzk_zkvm::bushel_cap_fold::{ZkCapFoldAuthenticator, ZkUniformBlindVcAuthenticator};
use panzk_zkvm::bushel_host::{
    AnchorView, BushelHost, BushelId, CallAuthority, CallEvidence, Digest50, FloorChecker, HostOp, InstanceId,
    META_BUSHEL_ID, MetaState, OrderingDomain, PrincipalId, SignedCall, TAB_SETTLE_BIT, TabOp, TabParams,
    table_digest,
};
use panzk_zkvm::uniform_blind_vc::{
    IssuerRootAttestation, QuadMerkleTree, UNIFORM_CRED_DEPTH, UNIFORM_VC_AND_ROWS, UNIFORM_VC_NUM_WORDS,
    UniformBlindVcCircuit, UniformBlindVcError, UniformBlindVcPresentation, UniformBlindVcWitness, UniformBusLink,
    UniformCapRecord, UniformCapRegistry, issuer_pk_digest, vc_held_leaf, vc_hold,
};
use panzk_zkvm::tab::{PqVerifierKey, TabSigner};

const OPS_ALL: u64 = 0b1111;
const OPS_SETTLE: u64 = 0b0011;
const OPS_READ: u64 = 0b0001;

struct AnyFloor;
impl FloorChecker for AnyFloor {
    fn check(&self, _vk: &Digest50, floor: &Digest50, cert: &[u8]) -> bool {
        cert == floor
    }
}

#[test]
fn uniform_blind_vc_e2e_teeth_bushel_host_and_benchmarks() {
    let circuit = UniformBlindVcCircuit::load().expect("load Lean-emitted UniformBlindVC SLBC");
    let mut issuer = TabSigner::mldsa44([0x11; 32]);
    let mut root_signer = TabSigner::mldsa44([0x22; 32]);
    let mut mid_signer = TabSigner::mldsa44([0x33; 32]);
    let mut leaf_signer = TabSigner::mldsa44([0x44; 32]);

    let schema_id = 42u64;
    let issuer_epoch = 7u64;
    let attrs = [25u64, 9001, 100, 777, 1337, 99];
    let holder_blind = [0xA1B2_C3D4_E5F6_0718u64, 0x1122_3344_5566_7788, 0xCAFE_BABE_DEAD_BEEF];
    let pk_dig = issuer_pk_digest(&issuer.verifier_key());
    let attr_leaf = vc_held_leaf(schema_id, issuer_epoch, &pk_dig, &attrs, &vc_hold(&holder_blind));

    let mut cred_tree = QuadMerkleTree::new(UNIFORM_CRED_DEPTH);
    let cred_slot = 137usize;
    cred_tree.set_leaf(cred_slot, attr_leaf).unwrap();
    let attestation = IssuerRootAttestation::sign(&mut issuer, issuer_epoch, cred_tree.root()).unwrap();

    let mut registry = UniformCapRegistry::new();
    let root_cap = UniformCapRecord::root(root_signer.party_id(), 0, 10_000, 1_000, OPS_ALL, [1, 2]);
    registry.add_root(root_cap);
    let mid_cap = UniformCapRecord::child_of(&root_cap, mid_signer.party_id(), 100, 5_000, 900, OPS_SETTLE, [3, 4]);
    let sig_mid = UniformCapRegistry::sign_grant(&mut root_signer, &mid_cap).unwrap();
    registry.admit(&root_cap, &mid_cap, &root_signer.verifier_key(), &sig_mid).unwrap();

    let leaf_cap = UniformCapRecord::child_of(&mid_cap, leaf_signer.party_id(), 200, 2_500, 800, OPS_READ, [5, 6]);
    let sig_leaf = UniformCapRegistry::sign_grant(&mut mid_signer, &leaf_cap).unwrap();
    registry.admit(&mid_cap, &leaf_cap, &mid_signer.verifier_key(), &sig_leaf).unwrap();

    // 1. Direct 0-, 1-, and 2-hop witness checks + zero-hop-leak + DRGLINK/BUS/v1 parity!
    let make_wit = |hops: Vec<UniformCapRecord>, with_scope: bool, with_bus: bool| UniformBlindVcWitness {
        schema_id,
        issuer_epoch,
        issuer_pk_digest: pk_dig,
        attrs,
        holder_blind,
        cred_leaf_idx: cred_slot as u64,
        cred_path: cred_tree.path(cred_slot).unwrap(),
        cred_root: cred_tree.root(),
        disclose_mask: 0b010101,
        range_lo: 18,
        range_hi: 65,
        scope: with_scope.then_some([0x5Cu8; 32]),
        root_cap,
        cap_hops: hops,
        bus_link: with_bus.then_some(UniformBusLink { bus_schema: 0xD001, bus_salt: [0x9Au8; 32] }),
    };

    for hops in [vec![], vec![mid_cap], vec![mid_cap, leaf_cap]] {
        let (tr, st) = circuit.witness(&make_wit(hops, true, true), &registry).unwrap();
        circuit.check(&st, &tr).unwrap();
        assert_eq!(st.disclosed_attrs, [25, 0, 100, 0, 1337, 0]);
    }
    let (tr_fresh, st_fresh) = circuit.witness(&make_wit(vec![mid_cap, leaf_cap], false, false), &registry).unwrap();
    circuit.check(&st_fresh, &tr_fresh).unwrap();
    assert_eq!(st_fresh.scope_tag, [0u8; 32]);
    assert_eq!(st_fresh.bus_port_commit, [0u8; 32]);

    // Zero-hop-leak: 1-hop direct grant has identical 47-word public statement to 2-hop chain!
    let direct_leaf = UniformCapRecord::child_of(
        &root_cap,
        leaf_signer.party_id(),
        leaf_cap.offset,
        leaf_cap.budget,
        leaf_cap.expiry,
        leaf_cap.ops,
        [77, 88],
    );
    let sig_dir = UniformCapRegistry::sign_grant(&mut root_signer, &direct_leaf).unwrap();
    registry.admit(&root_cap, &direct_leaf, &root_signer.verifier_key(), &sig_dir).unwrap();
    let (_, st_2hop) = circuit.witness(&make_wit(vec![mid_cap, leaf_cap], true, true), &registry).unwrap();
    let (tr_1hop, st_1hop) = circuit.witness(&make_wit(vec![direct_leaf], true, true), &registry).unwrap();
    circuit.check(&st_1hop, &tr_1hop).unwrap();
    assert_eq!(st_1hop.pub_io(), st_2hop.pub_io());

    // DRGLINK/BUS/v1 byte-exact parity with dreggference_wire::coreceipt_flash::bus_port_commitment!
    let mut payload80 = [0u8; 80];
    payload80[0..32].copy_from_slice(&attr_leaf);
    payload80[32..64].copy_from_slice(&leaf_cap.holder);
    payload80[64..72].copy_from_slice(&leaf_cap.budget.to_le_bytes());
    payload80[72..80].copy_from_slice(&leaf_cap.ops.to_le_bytes());
    let wire_cm = dreggference_wire::coreceipt_flash::bus_port_commitment(0xD001, &payload80, &[0x9Au8; 32]).unwrap();
    assert_eq!(st_2hop.bus_port_commit, wire_cm);

    // 2. Negative teeth: caveat escalation + range violation + revocation!
    let bad_budget = UniformCapRecord::child_of(&mid_cap, leaf_signer.party_id(), 200, 5_001, 800, OPS_READ, [9, 9]);
    let sig_b = UniformCapRegistry::sign_grant(&mut mid_signer, &bad_budget).unwrap();
    assert_eq!(
        registry.admit(&mid_cap, &bad_budget, &mid_signer.verifier_key(), &sig_b),
        Err(UniformBlindVcError::NotAttenuation(0))
    );
    let wit = make_wit(vec![mid_cap, leaf_cap], true, true);
    let (trace, mut st_bad) = circuit.witness(&wit, &registry).unwrap();
    st_bad.eff_budget += 1;
    assert!(circuit.check(&st_bad, &trace).is_err());
    let mut wit_range = make_wit(vec![mid_cap, leaf_cap], false, false);
    wit_range.range_lo = 30;
    assert_eq!(circuit.witness(&wit_range, &registry).unwrap_err(), UniformBlindVcError::RangeViolated);

    // 3. Live UniformPlan (`run_hidden` + `ZKU1`) proof size & verify ms benchmarks!
    let cap_root = root_cap.cap_id();
    let cred_root = cred_tree.root();
    let reg_root = registry.root();
    let issuer_vk = issuer.verifier_key();
    let ctx = b"dregg-blindvc-challenge-2026-12-12";
    let current_slot = 500u64;

    for (profile, label, seed_b) in [
        (BinZkProfile::Everyday80, "Everyday80", 0xE8u8),
        (BinZkProfile::Standard128, "Standard128 (Qrom128)", 0x51u8),
    ] {
        let t_prove = Instant::now();
        let pres = circuit
            .present(&wit, &registry, attestation.clone(), &mut leaf_signer, ctx, profile, [seed_b; 32])
            .unwrap();
        let prove_ms = t_prove.elapsed().as_secs_f64() * 1e3;

        // Warm verify + timed verify (average of 5 runs for clean measurement).
        let verified = circuit
            .verify(&pres, &issuer_vk, &cred_root, issuer_epoch, &cap_root, &reg_root, current_slot, ctx, profile)
            .unwrap();
        assert_eq!(verified.eff_budget, 2_500);
        assert_eq!(verified.eff_ops, OPS_READ);

        let reps = 5usize;
        let t_plan = Instant::now();
        let pub_io = pres.statement.pub_io();
        for _ in 0..reps {
            let p = circuit.circuit().build_plan(&pub_io).unwrap();
            std::hint::black_box(&p);
        }
        let plan_ms = t_plan.elapsed().as_secs_f64() * 1e3 / reps as f64;

        let t_ver = Instant::now();
        for _ in 0..reps {
            let v = circuit
                .verify(&pres, &issuer_vk, &cred_root, issuer_epoch, &cap_root, &reg_root, current_slot, ctx, profile)
                .unwrap();
            std::hint::black_box(v);
        }
        let verify_ms = t_ver.elapsed().as_secs_f64() * 1e3 / reps as f64;
        eprintln!("  [{label}] breakdown: build_plan={plan_ms:.2} ms, total_verify={verify_ms:.2} ms");

        // Negative verification rejections.
        assert!(
            circuit
                .verify(&pres, &issuer_vk, &cred_root, issuer_epoch, &cap_root, &reg_root, current_slot, b"wrong-ctx", profile)
                .is_err()
        );
        let other = if profile == BinZkProfile::Everyday80 {
            BinZkProfile::Standard128
        } else {
            BinZkProfile::Everyday80
        };
        assert!(
            circuit
                .verify(&pres, &issuer_vk, &cred_root, issuer_epoch, &cap_root, &reg_root, current_slot, ctx, other)
                .is_err()
        );

        let proof_bytes = pres.zk_proof_bytes();
        let proof_kb = proof_bytes as f64 / 1024.0;
        eprintln!(
            "UniformBlindVC + CapFold [{label}]: words={UNIFORM_VC_NUM_WORDS} andRows={UNIFORM_VC_AND_ROWS} | zk_proof={proof_bytes} B ({proof_kb:.2} KiB) | prove={prove_ms:.2} ms | verify={verify_ms:.2} ms | vs the Poseidon2 presentation (9.9-23.2 MB): {:.1}x-{:.1}x smaller",
            (9.9 * 1024.0 * 1024.0) / proof_bytes as f64,
            (23.2 * 1024.0 * 1024.0) / proof_bytes as f64,
        );
        assert!(proof_bytes < 280 * 1024, "{label} proof size {proof_bytes} B exceeded 280 KiB!");
    }

    // 4. BushelHost live folded call authenticated via `ZkUniformBlindVcAuthenticator`!
    const ADMIN: PrincipalId = 10;
    const PAYER: PrincipalId = 1;
    const MID_P: PrincipalId = 3;
    const PAYEE: PrincipalId = 2;
    const TAB_BUSHEL: BushelId = 7;
    const SETTLE: u64 = 1 << TAB_SETTLE_BIT;

    // Each principal is the index its key names.
    let id_of = |s: &TabSigner| {
        let PqVerifierKey::MlDsa44 { public_key } = s.verifier_key() else { unreachable!("an ML-DSA-44 signer") };
        dregg_authmesh::PrincipalGenesis::of_key(&public_key).id()
    };
    let mut signers: BTreeMap<PrincipalId, TabSigner> = [ADMIN, PAYER, MID_P, PAYEE]
        .into_iter()
        .map(|p| TabSigner::mldsa44([p as u8 + 10; 32]))
        .map(|s| (id_of(&s), s))
        .collect();
    let [admin, payer, mid_p, payee] = [ADMIN, PAYER, MID_P, PAYEE].map(|p| id_of(&TabSigner::mldsa44([p as u8 + 10; 32])));
    let bh_root = UniformCapRecord::root(signers[&payer].party_id(), 0, 1_000, 1_000, u64::MAX, [1, 2]);
    let mut bh_reg = UniformCapRegistry::new();
    bh_reg.add_root(bh_root);
    let bh_mid = UniformCapRecord::child_of(&bh_root, signers[&mid_p].party_id(), 0, 800, 900, SETTLE | 0b110, [3, 4]);
    let bh_leaf = UniformCapRecord::child_of(&bh_mid, signers[&payee].party_id(), 0, 500, 900, SETTLE, [5, 6]);
    for (grantor, parent, child) in [(payer, bh_root, bh_mid), (mid_p, bh_mid, bh_leaf)] {
        let s = signers.get_mut(&grantor).unwrap();
        let sig = UniformCapRegistry::sign_grant(s, &child).unwrap();
        bh_reg.admit(&parent, &child, &s.verifier_key(), &sig).unwrap();
    }
    let mut auth = ZkUniformBlindVcAuthenticator::new(issuer_vk, bh_reg.root(), BinZkProfile::Standard128).unwrap();
    auth.pin_issuer_snapshot(cred_root, issuer_epoch);
    for s in signers.values() {
        auth.enroll(s.verifier_key()).unwrap();
    }
    auth.pin_root(payer, &bh_root, panzk_zkvm::bushel_host::GrantScope::Object(TAB_BUSHEL, dregg_authmesh::ObjectName::index(1))).unwrap();
    let genesis = MetaState {
        vk: table_digest(&[]),
        floor_spec: [3u8; 50],
        controller: admin,
        default_domain: Some(OrderingDomain::LocalPeer),
        min_conservation_grade: panzk_zkvm::bushel_host::CertGrade::ImmediateZk,
        transfer_hook: None,
        method_table: Vec::new(),
        layout: [1u8; 50],
        layout_epoch: 0,
        ratchet_min_drop: None,
        current_measure: 0,
    };
    let mut host = BushelHost::new(auth, AnyFloor, genesis.clone(), AnchorView { root_era: 0, now_era: 0 });
    let make_own = |host: &BushelHost<ZkUniformBlindVcAuthenticator, AnyFloor>,
                    signers: &mut BTreeMap<PrincipalId, TabSigner>,
                    caller: PrincipalId,
                    target: (BushelId, InstanceId),
                    seq: u64,
                    op: HostOp| {
        let mut c = SignedCall::<UniformBlindVcPresentation> {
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
        let msg = host.signing_message(&c.message());
        c.tag = ZkCapFoldAuthenticator::tag(signers.get_mut(&caller).unwrap(), &msg).unwrap();
        c
    };
    let reg_call = make_own(&host, &mut signers, admin, (META_BUSHEL_ID, TAB_BUSHEL), 0, HostOp::Register { genesis, cert: vec![3u8; 50] });
    assert!(host.register_bushel(&reg_call).unwrap().accepted().is_some());
    let params = TabParams { asset: TAB_BUSHEL, budget: 1000, grace: 10, expiry: 100, payer, payee };
    let open = make_own(&host, &mut signers, payer, (TAB_BUSHEL, 1), 0, HostOp::OpenTab(params));
    assert!(host.submit(&open).unwrap().accepted().is_some());

    let draft = SignedCall {
        caller: payee,
        root: payer,
        authority: CallAuthority::<()>::Folded(()),
        evidence: CallEvidence::default(),
        bushel_id: TAB_BUSHEL,
        instance_id: 1,
        seq: 1,
        op: HostOp::Tab(TabOp::Settle { tick: 350 }),
        tag: Vec::new(),
    };
    let msg = host.signing_message(&draft.message());
    let bh_wit = UniformBlindVcWitness {
        schema_id,
        issuer_epoch,
        issuer_pk_digest: pk_dig,
        attrs,
        holder_blind,
        cred_leaf_idx: cred_slot as u64,
        cred_path: cred_tree.path(cred_slot).unwrap(),
        cred_root: cred_tree.root(),
        disclose_mask: 0b000001,
        range_lo: 18,
        range_hi: 65,
        scope: Some([0x55; 32]),
        root_cap: bh_root,
        cap_hops: vec![bh_mid, bh_leaf],
        bus_link: Some(UniformBusLink { bus_schema: 0xB005, bus_salt: [0xAB; 32] }),
    };
    let pres = circuit
        .present(&bh_wit, &bh_reg, attestation, signers.get_mut(&payee).unwrap(), &msg, BinZkProfile::Standard128, [0x42; 32])
        .unwrap();
    let mut call = draft.with_authority(CallAuthority::Folded(pres));
    call.tag = ZkCapFoldAuthenticator::tag(signers.get_mut(&payee).unwrap(), &msg).unwrap();
    assert!(host.submit(&call).unwrap().accepted().is_some());
    assert_eq!(host.tab(TAB_BUSHEL, 1).unwrap().settled, 350);
    assert!(host.verify_log());

    // 5. Revocation check at end.
    let (slot, _) = registry.slot_of(&leaf_cap).unwrap();
    let rev_sig = registry.sign_revoke(&mut mid_signer, slot).unwrap();
    registry.revoke(slot, &mid_signer.verifier_key(), &rev_sig).unwrap();
    assert_eq!(circuit.witness(&wit, &registry).unwrap_err(), UniformBlindVcError::Revoked(1));
}
