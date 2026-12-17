use super::*;
#[test]
fn cust06_staging_pool_isolates_unauthenticated_spam_and_enforces_self_mac() {
    let recipient = QsagAddress::from_pubkey_cshake256(
        "qsp",
        WitnessSuiteTag::MlDsa65,
        qsag_addr::KeyIdentityKind::SingleOrThreshold,
        b"cust06-recipient",
    )
    .unwrap();
    let policy = TransactionPolicy {
        chain_id: 1,
        pinned_suite: WitnessSuiteTag::MlDsa65,
        recipient_allowlist: alloc::vec![recipient.commitment_256],
        max_single_tx_amount: 100,
        velocity_window_cap: 10_000,
        valid_not_before_secs: 1,
        valid_not_after_secs: 1_000,
        forbid_initiator_self_approval: false,
        hardware_guardian_party: Some(2),
        quorum_tiers: alloc::vec![QuorumTierRule {
            max_amount_units: 100,
            min_approvers: 2,
            require_hardware_guardian: true,
        }],
    };
    let guards = trusted_dealer_setup_for_testing([0x77; 32], &[1, 2]);
    let mut pool = PendingIntentStagingPool::new(4);

    // 1. Unauthenticated spammer spoofing `initiator_party == 1` directly against guard 1
    //    (even when `forbid_initiator_self_approval == false`) is rejected with `UnauthenticatedInitiator`
    //    and consumes ZERO staging slots and ZERO committed replay slots!
    for i in 0..500u32 {
        let mut forged_nonce = [0u8; 32];
        forged_nonce[..4].copy_from_slice(&i.to_be_bytes());
        let forged_intent = TransactionIntent {
            chain_id: 1,
            suite: WitnessSuiteTag::MlDsa65,
            recipient: recipient.clone(),
            amount_units: 10,
            rolling_window_spent: 0,
            window_id: 0,
            nonce: forged_nonce,
            timestamp_secs: 10,
            initiator_party: 1,
            initiator_macs: Vec::new(),
            approver_parties: alloc::vec![1, 2],
            payload_digest: [0x11; 32],
            guard_authority_pk: [0x22; 32],
            rolling_window_accumulator: [0x33; 32],
            signing_key_id: [0x44; 32],
            policy_revision: 1,
            message_digest: [0; 32],
            signing_context_digest: [0x55; 32],
            session_id: forged_nonce,
            quorum_ids: alloc::vec![1, 2],
        };
        assert_eq!(
            pool.stage_authenticated_intent(&policy, &guards[0], &forged_intent, 10, 30),
            Err(PolicyViolation::UnauthenticatedInitiator)
        );
    }
    assert!(pool.is_empty());

    // 2. Authenticated pending proposals stage cleanly, expire after TTL without burning committed
    //    replay slots, and never evict committed replay nonces!
    for i in 0..4u8 {
        let mut valid_intent = TransactionIntent {
            chain_id: 1,
            suite: WitnessSuiteTag::MlDsa65,
            recipient: recipient.clone(),
            amount_units: 10,
            rolling_window_spent: 0,
            window_id: 0,
            nonce: [i + 1; 32],
            timestamp_secs: 10,
            initiator_party: 1,
            initiator_macs: Vec::new(),
            approver_parties: alloc::vec![1, 2],
            payload_digest: [0x11; 32],
            guard_authority_pk: [0x22; 32],
            rolling_window_accumulator: [0x33; 32],
            signing_key_id: [0x44; 32],
            policy_revision: 1,
            message_digest: [0; 32],
            signing_context_digest: [0x55; 32],
            session_id: [i + 0x81; 32],
            quorum_ids: alloc::vec![1, 2],
        };
        guards[0]
            .authenticate_initiated_intent(&policy, &mut valid_intent)
            .unwrap();
        pool.stage_authenticated_intent(&policy, &guards[0], &valid_intent, 10, 30)
            .unwrap();
        pool.complete_intent(&valid_intent.nonce, &valid_intent.session_id);
        pool.stage_authenticated_intent(&policy, &guards[1], &valid_intent, 10, 30)
            .unwrap();
    }
    assert_eq!(pool.len(), 4);
    // Advance past `10 + 30 = 40`: all 4 abandoned pending proposals expire without touching `guards[1]`.
    assert_eq!(pool.evict_expired(40), 4);
    assert!(pool.is_empty());
    assert!(!guards[1].is_nonce_burned(&[1; 32]));
}

#[test]
fn cust06_monotone_replay_floor_compacts_without_unburning_and_survives_checkpoint() {
    let mut guards = trusted_dealer_setup_for_testing([0x99; 32], &[1, 2]);
    let guard = &mut guards[0];

    // Fill all 256 slots with monotone nonces `1..=256`, plus keep a high random nonce `[0xFF; 32]`.
    for i in 1..=255u32 {
        let mut n = [0u8; 32];
        n[..4].copy_from_slice(&i.to_be_bytes());
        guard
            .record_approved_intent(100_000, i as u128, n, n)
            .unwrap();
    }
    guard
        .record_approved_intent(100_000, 256, [0xFF; 32], [0xFF; 32])
        .unwrap();

    // Compact monotone floor up to `200`: nonces `<= 200` remain permanently burned via floor,
    // nonces `201..=255` and `[0xFF; 32]` remain explicitly retained, and 200 slots are freed!
    let mut floor200 = [0u8; 32];
    floor200[..4].copy_from_slice(&200u32.to_be_bytes());
    guard
        .compact_monotone_replay_floor(floor200, floor200)
        .unwrap();

    // Regressing the floor is rejected.
    let mut floor199 = [0u8; 32];
    floor199[..4].copy_from_slice(&199u32.to_be_bytes());
    assert_eq!(
        guard.compact_monotone_replay_floor(floor199, floor199),
        Err(PolicyViolation::IntentBindingMismatch)
    );

    // Floored nonces (`1`, `200`) AND retained high nonces (`[0xFF; 32]`) CANNOT replay!
    let mut n1 = [0u8; 32];
    n1[..4].copy_from_slice(&1u32.to_be_bytes());
    assert!(guard.is_nonce_burned(&n1));
    assert!(guard.is_nonce_burned(&floor200));
    assert!(guard.is_nonce_burned(&[0xFF; 32]));
    assert_eq!(
        guard.record_approved_intent(100_000, 257, n1, n1),
        Err(PolicyViolation::DuplicateIntentNonce)
    );

    // Subsequent new intents (> 256 total in the same window!) succeed AND preserve `min_nonce_watermark`.
    for i in 256..=320u32 {
        let mut n = [0u8; 32];
        n[..4].copy_from_slice(&i.to_be_bytes());
        guard
            .record_approved_intent(100_000, (i + 10) as u128, n, n)
            .unwrap();
    }
    assert!(guard.is_nonce_burned(&n1));

    // Durable checkpoint export + restore preserves the monotone floor and blocks floored replays.
    let snap = guard.export_durable_checkpoint(&[0xAB; 32], 11);
    let mut fresh_guards = trusted_dealer_setup_for_testing([0x99; 32], &[1, 2]);
    fresh_guards[0]
        .restore_from_durable_checkpoint(&snap, &[0xAB; 32], 11)
        .unwrap();
    assert!(fresh_guards[0].is_nonce_burned(&n1));
    assert!(fresh_guards[0].is_nonce_burned(&floor200));
    assert!(fresh_guards[0].is_nonce_burned(&[0xFF; 32]));
}

#[test]
fn capability_binding_distinguishes_complete_intents() {
    let (policy, intent) = crate::tests::phase_fixture(&[1, 2]);
    for field in 0..4 {
        let mut changed = intent.clone();
        match field {
            0 => changed.nonce[0] ^= 1,
            1 => changed.session_id[0] ^= 1,
            2 => changed.payload_digest[0] ^= 1,
            _ => changed.amount_units ^= 1,
        }
        assert_ne!(intent.canonical_digest(), changed.canonical_digest());
        assert_ne!(
            capability_action(&intent),
            capability_action(&changed),
            "intent field {field} omitted"
        );
        assert_eq!(capability_target(&policy, &intent), capability_target(&policy, &changed));
    }
    for k in 0..32 {
        let mut other = intent.clone();
        other.recipient.commitment_256[k] ^= 1;
        assert_ne!(capability_target(&policy, &intent), capability_target(&policy, &other), "recipient byte {k}");
    }
}
