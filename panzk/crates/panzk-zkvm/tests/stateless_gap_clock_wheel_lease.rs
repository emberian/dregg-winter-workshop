//! End-to-end integration tests for:
//! 1. Stateless `48 B` root + `4,096`-Delta-Ring (`StatelessGapAccumulator`), client witness
//!    fast-forward, stale-snapshot acceptance, and `nf[0..b]` prefix-sharded gap roots;
//! 2. George Varghese 4-level × 64-slot `HierarchicalClockWheel` & `MortalClockWheel` (`O(1)`
//!    XOR-MSB routing, cross-epoch safety, `48 B` `ClockWheelCommit` + slot proofs, `0`-byte
//!    whole-bucket eviction);
//! 3. `UniformBlindVC` 32-byte positive issuer era lease heartbeats (100% offline P2P within era,
//!    non-amplification) and 1-era Wheel-0 `MortalGapBucket` emergency revocation (`0` bytes after
//!    era rollover, zero resurrection);
//! 4. `StatelessSpineNullifierValidator` lockstep parity with `SortedGapTree` and
//!    `MortalNullifierRing`.

use dsig_binfield::{BIN_DIGEST_BYTES, BinZkProfile};
use panzk_zkvm::clock_wheel::{
    CLOCK_WHEEL_SPAN, CoReceiptIntentTimeout, HierarchicalClockWheel, MortalClockWheel,
    PendingHoleTimeout, select_wheel_level_and_slot,
};
use panzk_zkvm::layerless_spine::{
    DEFAULT_MORTAL_BUCKET_STRIDE, DEFAULT_MORTAL_WINDOW_ERAS, MortalNullifierRing,
    StatelessSpineNullifierValidator,
};
use panzk_zkvm::sorted_gap_nft::{
    DELTA_RING_CAPACITY, Digest50, GapLeaf, GapWitness, PrefixShardedGapAccumulator,
    PrefixShardedGapForest, SortedGapTree, StatelessGapAccumulator, StatelessGapError,
    VerifiedNonMembership, cmp_digest50, digest50_from_u64,
};
use panzk_zkvm::uniform_blind_vc::{
    DEFAULT_EMERGENCY_REVOCATION_DEPTH, EmergencyRevocationTicket, EmergencyRevocationWheel,
    EraLeaseVerificationPolicy, IssuerEraHeartbeat, IssuerRootAttestation, QuadMerkleTree,
    UNIFORM_CRED_DEPTH, UniformBlindVcCircuit, UniformBlindVcError, UniformBlindVcWitness,
    UniformBusLink, UniformCapRecord, UniformCapRegistry, issuer_pk_digest, vc_held_leaf, vc_hold,
};
use panzk_zkvm::tab::TabSigner;

#[test]
fn stateless_gap_accumulator_concurrent_split_fast_forward_wraparound_and_sharding() {
    let depth = 13; // 8,192 slots (> 4,096 ring wraparound)
    let mut tree = SortedGapTree::new(depth).unwrap();
    let mut acc = StatelessGapAccumulator::new(depth).unwrap();
    let initial_ram = acc.fixed_ram_bytes();
    assert_eq!(acc.committed_gap_root().len(), BIN_DIGEST_BYTES);
    assert_eq!(
        StatelessGapAccumulator::compact_digest_ring_bytes(),
        BIN_DIGEST_BYTES + DELTA_RING_CAPACITY * BIN_DIGEST_BYTES
    );

    // Concurrent users Alice (200), Bob (350), Carol (150) all capture witnesses against genesis root_0.
    let nf_alice = digest50_from_u64(200);
    let nf_bob = digest50_from_u64(350);
    let nf_carol = digest50_from_u64(150);
    let nf_late = digest50_from_u64(999_999);
    let wit_alice = GapWitness::from_tree(&tree, &nf_alice, 0).unwrap();
    let mut wit_bob = GapWitness::from_tree(&tree, &nf_bob, 0).unwrap();
    let wit_carol = GapWitness::from_tree(&tree, &nf_carol, 0).unwrap();
    let wit_late = GapWitness::from_tree(&tree, &nf_late, 0).unwrap();

    // Alice spends first -> splits the single genesis gap `(0, MAX)`!
    let bw1 = tree.apply_batch(&[nf_alice]).unwrap();
    let delta1 = acc.apply_batch_witness(&bw1).unwrap();
    assert_eq!(acc.seq(), 1);

    // Bob and Carol suffer ZERO concurrent witness invalidation via stale-snapshot acceptance!
    assert_eq!(
        acc.verify_non_membership(&nf_bob, &wit_bob).unwrap(),
        VerifiedNonMembership { staleness_deltas: 1, delta_checks: 1 }
    );
    assert_eq!(
        acc.verify_non_membership(&nf_carol, &wit_carol).unwrap(),
        VerifiedNonMembership { staleness_deltas: 1, delta_checks: 1 }
    );
    // Double-spending Alice with her stale genesis witness is unconditionally rejected!
    assert_eq!(
        acc.verify_non_membership(&nf_alice, &wit_alice),
        Err(StatelessGapError::AlreadySpentInDeltaRing { at_seq: 0 })
    );

    // Client local fast-forward migrates Bob into `(200, MAX)` at `j = 0`!
    wit_bob.fast_forward_batch(&nf_bob, &delta1).unwrap();
    assert_eq!(wit_bob.leaf.lo, nf_alice);
    assert_eq!(
        acc.verify_non_membership(&nf_bob, &wit_bob).unwrap(),
        VerifiedNonMembership { staleness_deltas: 0, delta_checks: 0 }
    );

    // Push 4,095 more nullifiers (total 4,096 = exact ring capacity); RAM stays strictly constant!
    let mut cur = 1_000u64;
    for chunk in 0..64 {
        let count = if chunk == 63 { 63 } else { 64 };
        let nfs: Vec<Digest50> = (0..count).map(|k| digest50_from_u64(cur + k)).collect();
        cur += count;
        let bw = tree.apply_batch(&nfs).unwrap();
        acc.apply_batch_witness(&bw).unwrap();
    }
    assert_eq!(acc.seq(), 4_096);
    assert_eq!(acc.fixed_ram_bytes(), initial_ram);
    // Exact boundary `j = 4096` still accepted!
    assert_eq!(acc.verify_non_membership(&nf_late, &wit_late).unwrap().staleness_deltas, 4_096);

    // Push 1 more (`seq = 4097`): genesis rolls off ring -> SnapshotTooOld!
    let bw_over = tree.apply_batch(&[digest50_from_u64(cur)]).unwrap();
    acc.apply_batch_witness(&bw_over).unwrap();
    assert_eq!(acc.fixed_ram_bytes(), initial_ram);
    assert_eq!(
        acc.verify_non_membership(&nf_late, &wit_late),
        Err(StatelessGapError::SnapshotTooOld { snapshot_seq: 0, oldest_retained_seq: 1 })
    );

    // Prefix-sharded gap roots (`b = 4`, `16` independent `48 B` shard roots):
    let mut forest = PrefixShardedGapForest::new(4, 6).unwrap();
    let mut sharded = PrefixShardedGapAccumulator::new(4, 6).unwrap();
    let nf_s5 = digest50_from_u64(0x2005); // shard 5
    let (s5, wit_s5) = forest.witness_non_membership(&nf_s5).unwrap();
    assert_eq!(s5, 5);
    let parallel = forest
        .apply_parallel_batches(&[digest50_from_u64(0x0015), digest50_from_u64(0x0019)])
        .unwrap();
    for (&shard, bw) in &parallel {
        sharded.apply_shard_batch(shard, bw).unwrap();
    }
    let (got_s5, res5) = sharded.verify_non_membership(&nf_s5, &wit_s5).unwrap();
    assert_eq!(got_s5, 5);
    assert_eq!(res5.staleness_deltas, 1);
    assert_eq!(sharded.shard_roots().len(), 16);
}

#[test]
fn hierarchical_clock_wheel_and_stateless_spine_lockstep() {
    // 1. General 4x64 HierarchicalClockWheel with CoReceiptIntentTimeout + PendingHoleTimeout:
    let mut hole_wheel = HierarchicalClockWheel::<PendingHoleTimeout>::new(CLOCK_WHEEL_SPAN - 2);
    let h_cross = PendingHoleTimeout {
        hole_id: [0xAB; BIN_DIGEST_BYTES],
        bushel_id: 9,
        fallback_digest: [0xCD; BIN_DIGEST_BYTES],
    };
    let (lvl, slot) = hole_wheel.schedule(CLOCK_WHEEL_SPAN, h_cross).unwrap();
    assert_eq!((lvl, slot), (3, 0));
    let commit = hole_wheel.commit();
    assert!(hole_wheel.slot_proof(lvl, slot).unwrap().verify(&commit));
    assert!(hole_wheel.tick().unwrap().evicted.is_empty());
    let tick_exp = hole_wheel.tick().unwrap();
    assert_eq!(tick_exp.new_cursor, CLOCK_WHEEL_SPAN);
    assert_eq!(tick_exp.evicted.len(), 1);
    assert_eq!(hole_wheel.live_payload_bytes(), 0);
    assert_eq!(hole_wheel.expired_retained_bytes(), 0);

    let mut intent_wheel = HierarchicalClockWheel::<CoReceiptIntentTimeout>::new(0);
    let intent = CoReceiptIntentTimeout {
        intent_id: digest50_from_u64(777),
        port_ticket_digest: [0x33; BIN_DIGEST_BYTES],
        maker_bushel: 42,
    };
    assert_eq!(select_wheel_level_and_slot(0, 4_100).unwrap(), (2, 1));
    intent_wheel.schedule(4_100, intent).unwrap();
    assert!(intent_wheel.advance_to(4_099).unwrap().is_empty());
    assert_eq!(intent_wheel.live_items(), 1);
    let ev = intent_wheel.tick().unwrap();
    assert_eq!(ev.evicted.len(), 1);
    assert_eq!(intent_wheel.live_items(), 0);

    // 2. StatelessSpineNullifierValidator lockstep parity with SortedGapTree & MortalNullifierRing:
    let mut full_tree = SortedGapTree::new(6).unwrap();
    let mut legacy_mortal =
        MortalNullifierRing::new(16, DEFAULT_MORTAL_WINDOW_ERAS, DEFAULT_MORTAL_BUCKET_STRIDE, 6)
            .unwrap();
    let mut stateless = StatelessSpineNullifierValidator::new(
        16,
        DEFAULT_MORTAL_WINDOW_ERAS,
        DEFAULT_MORTAL_BUCKET_STRIDE,
        6,
    )
    .unwrap();

    let nf1 = digest50_from_u64(101);
    let nf2 = digest50_from_u64(202);
    let mut wit2 = GapWitness::from_tree(&full_tree, &nf2, 0).unwrap();
    let bw = full_tree.apply_batch(&[nf1]).unwrap();
    let delta = stateless.apply_eternal_batch(&bw).unwrap();
    assert_eq!(stateless.eternal_gap().committed_merkle_root(), full_tree.root());
    assert_eq!(stateless.verify_eternal_non_membership(&nf2, &wit2).unwrap().staleness_deltas, 1);
    wit2.fast_forward_batch(&nf2, &delta).unwrap();
    assert_eq!(wit2.leaf, GapLeaf { lo: nf1, hi: [0xFF; 50] });
    assert_eq!(stateless.verify_eternal_non_membership(&nf2, &wit2).unwrap().staleness_deltas, 0);

    let mut m_nfs = vec![digest50_from_u64(501), digest50_from_u64(502)];
    m_nfs.sort_by(cmp_digest50);
    let w_leg = legacy_mortal.insert_mortal(16, &m_nfs).unwrap();
    let w_whl = stateless.insert_mortal(16, &m_nfs).unwrap();
    assert_eq!(w_leg.post_root, w_whl.post_root);
    assert_eq!(legacy_mortal.advance_era(17).unwrap(), 1);
    assert_eq!(stateless.advance_era(17).unwrap(), 1);
    assert_eq!(stateless.mortal_wheel().live_payload_bytes(), 0);
    assert_eq!(stateless.mortal_wheel().expired_retained_bytes(), 0);

    // 3. Direct MortalClockWheel multi-level test:
    let mut mw = MortalClockWheel::new(1, 5).unwrap();
    mw.insert_mortal(200, &[digest50_from_u64(88)]).unwrap();
    assert!(mw.contains_nullifier(200, &digest50_from_u64(88)));
    assert_eq!(mw.advance_era(200).unwrap().len(), 1);
    assert_eq!(mw.live_payload_bytes(), 0);
}

#[test]
fn uniform_blind_vc_positive_era_lease_and_wheel_evicted_emergency_revocation_e2e() {
    const OPS_ALL: u64 = 0b1111;
    const OPS_SETTLE: u64 = 0b0011;
    const OPS_READ: u64 = 0b0001;

    let circuit = UniformBlindVcCircuit::load().expect("load Lean-emitted UniformBlindVC SLBC");
    let mut issuer = TabSigner::mldsa44([0x11; 32]);
    let mut root_signer = TabSigner::mldsa44([0x22; 32]);
    let mut mid_signer = TabSigner::mldsa44([0x33; 32]);
    let mut leaf_signer = TabSigner::mldsa44([0x44; 32]);
    let issuer_vk = issuer.verifier_key();

    let schema_id = 42u64;
    let era = 7u64;
    let attrs = [25u64, 9001, 100, 777, 1337, 99];
    let holder_blind = [0xA1B2_C3D4_E5F6_0718u64, 0x1122_3344_5566_7788, 0xCAFE_BABE_DEAD_BEEF];
    let pk_dig = issuer_pk_digest(&issuer_vk);
    let attr_leaf = vc_held_leaf(schema_id, era, &pk_dig, &attrs, &vc_hold(&holder_blind));

    let mut cred_tree = QuadMerkleTree::new(UNIFORM_CRED_DEPTH);
    let cred_slot = 137usize;
    cred_tree.set_leaf(cred_slot, attr_leaf).unwrap();
    let attestation = IssuerRootAttestation::sign(&mut issuer, era, cred_tree.root()).unwrap();

    let mut registry = UniformCapRegistry::new();
    let root_cap = UniformCapRecord::root(root_signer.party_id(), 0, 10_000, 1_000, OPS_ALL, [1, 2]);
    registry.add_root(root_cap);
    let mid_cap = UniformCapRecord::child_of(&root_cap, mid_signer.party_id(), 100, 5_000, 900, OPS_SETTLE, [3, 4]);
    let sig_mid = UniformCapRegistry::sign_grant(&mut root_signer, &mid_cap).unwrap();
    registry.admit(&root_cap, &mid_cap, &root_signer.verifier_key(), &sig_mid).unwrap();
    let leaf_cap = UniformCapRecord::child_of(&mid_cap, leaf_signer.party_id(), 200, 2_500, 800, OPS_READ, [5, 6]);
    let sig_leaf = UniformCapRegistry::sign_grant(&mut mid_signer, &leaf_cap).unwrap();
    registry.admit(&mid_cap, &leaf_cap, &mid_signer.verifier_key(), &sig_leaf).unwrap();

    let wit = UniformBlindVcWitness {
        schema_id,
        issuer_epoch: era,
        issuer_pk_digest: pk_dig,
        attrs,
        holder_blind,
        cred_leaf_idx: cred_slot as u64,
        cred_path: cred_tree.path(cred_slot).unwrap(),
        cred_root: cred_tree.root(),
        disclose_mask: 0b010101,
        range_lo: 18,
        range_hi: 65,
        scope: Some([0x5Cu8; 32]),
        root_cap,
        cap_hops: vec![mid_cap, leaf_cap],
        bus_link: Some(UniformBusLink { bus_schema: 0xD001, bus_salt: [0x9Au8; 32] }),
    };

    let ctx = b"dregg-blindvc-positive-lease-e2e";
    let cap_root = root_cap.cap_id();
    let pres = circuit
        .present(&wit, &registry, attestation, &mut leaf_signer, ctx, BinZkProfile::Everyday80, [0xA7; 32])
        .unwrap();

    // 1. 32-byte positive issuer era heartbeat -> 100% offline P2P verification (0 revocation list)!
    let hb_era7 = IssuerEraHeartbeat::issue(&mut issuer, era, era, cred_tree.root(), registry.root()).unwrap();
    assert_eq!(hb_era7.heartbeat_digest.len(), 32);
    let bounds = hb_era7.effective_lease_bounds(leaf_cap.expiry);
    assert_eq!(bounds.slot_expiry, leaf_cap.expiry);
    assert_eq!(bounds.era_expiry, era);

    let verified = circuit
        .verify_with_era_lease(
            &pres,
            &EraLeaseVerificationPolicy {
                expected_issuer_vk: &issuer_vk,
                heartbeat: &hb_era7,
                pinned_heartbeat_digest: Some(&hb_era7.heartbeat_digest),
                expected_cap_root_digest: &cap_root,
                current_era: era,
                current_slot: 500,
                emergency_wheel: None,
                context: ctx,
                expected_profile: BinZkProfile::Everyday80,
            },
        )
        .unwrap();
    assert_eq!(verified.heartbeat_digest, hb_era7.heartbeat_digest);

    // 2. Positive-lease non-amplification: eff_expiry = 800 cannot survive past lease_expiry_era = 7!
    assert_eq!(
        circuit.verify_with_era_lease(
            &pres,
            &EraLeaseVerificationPolicy {
                expected_issuer_vk: &issuer_vk,
                heartbeat: &hb_era7,
                pinned_heartbeat_digest: Some(&hb_era7.heartbeat_digest),
                expected_cap_root_digest: &cap_root,
                current_era: era + 1,
                current_slot: 500,
                emergency_wheel: None,
                context: ctx,
                expected_profile: BinZkProfile::Everyday80,
            },
        ),
        Err(UniformBlindVcError::LeaseExpired {
            current_era: era + 1,
            lease_expiry_era: era,
        })
    );

    // 3. Mid-era emergency revocation in Wheel-0 `MortalGapBucket`: immediately blocks in era 7,
    //    auto-evicts to `0` bytes at era 8, and never resurrects under era-8 positive heartbeat!
    let mut wheel =
        EmergencyRevocationWheel::new(&issuer_vk, era, DEFAULT_EMERGENCY_REVOCATION_DEPTH).unwrap();
    let ticket = EmergencyRevocationTicket::sign(&mut issuer, era, leaf_signer.party_id()).unwrap();
    wheel.admit_emergency_revoke(&ticket, &issuer_vk).unwrap();
    assert!(wheel.live_payload_bytes() > 0);
    assert!(wheel.witness_not_revoked(&[0xEE; 32]).unwrap().is_some());

    assert_eq!(
        circuit.verify_with_era_lease(
            &pres,
            &EraLeaseVerificationPolicy {
                expected_issuer_vk: &issuer_vk,
                heartbeat: &hb_era7,
                pinned_heartbeat_digest: Some(&hb_era7.heartbeat_digest),
                expected_cap_root_digest: &cap_root,
                current_era: era,
                current_slot: 500,
                emergency_wheel: Some(&wheel),
                context: ctx,
                expected_profile: BinZkProfile::Everyday80,
            },
        ),
        Err(UniformBlindVcError::EmergencyRevoked { era })
    );

    assert_eq!(wheel.advance_era(era + 1).unwrap(), 1);
    assert_eq!(wheel.live_payload_bytes(), 0);
    assert_eq!(wheel.expired_retained_bytes(), 0);

    let mut era8_tree = cred_tree.clone();
    era8_tree.set_leaf(cred_slot, [0u8; 32]).unwrap();
    let hb_era8 =
        IssuerEraHeartbeat::issue(&mut issuer, era + 1, era + 1, era8_tree.root(), registry.root()).unwrap();
    assert_eq!(
        circuit.verify_with_era_lease(
            &pres,
            &EraLeaseVerificationPolicy {
                expected_issuer_vk: &issuer_vk,
                heartbeat: &hb_era8,
                pinned_heartbeat_digest: Some(&hb_era8.heartbeat_digest),
                expected_cap_root_digest: &cap_root,
                current_era: era + 1,
                current_slot: 500,
                emergency_wheel: Some(&wheel),
                context: ctx,
                expected_profile: BinZkProfile::Everyday80,
            },
        ),
        Err(UniformBlindVcError::StaleIssuerEpoch {
            got: era,
            min_expected: era + 1,
        })
    );

    // 4. Exact `[7, 8]` era-7-revoke -> era-8-replay negative test:
    //    Multi-era heartbeat `[7, 8]` is rejected at issuance AND at verification, blocking
    //    resurrection of the wheel-evicted era-7 revocation at era 8!
    assert_eq!(
        IssuerEraHeartbeat::issue(&mut issuer, era, era + 1, cred_tree.root(), registry.root()),
        Err(UniformBlindVcError::InvalidLeaseWindow {
            era,
            lease_expiry_era: era + 1,
        })
    );
    let forged_hb = IssuerEraHeartbeat {
        issuer_vk: issuer_vk.clone(),
        era,
        lease_expiry_era: era + 1,
        cred_root: cred_tree.root(),
        reg_root: registry.root(),
        heartbeat_digest: hb_era7.heartbeat_digest,
        signature: hb_era7.signature.clone(),
    };
    assert_eq!(
        circuit.verify_with_era_lease(
            &pres,
            &EraLeaseVerificationPolicy {
                expected_issuer_vk: &issuer_vk,
                heartbeat: &forged_hb,
                pinned_heartbeat_digest: None,
                expected_cap_root_digest: &cap_root,
                current_era: era + 1,
                current_slot: 500,
                emergency_wheel: Some(&wheel),
                context: ctx,
                expected_profile: BinZkProfile::Everyday80,
            },
        ),
        Err(UniformBlindVcError::InvalidLeaseWindow {
            era,
            lease_expiry_era: era + 1,
        })
    );
}
