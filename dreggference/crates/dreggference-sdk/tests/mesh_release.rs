//! A role and a threshold claimant recover the same payer-tagged link.
//! Only the designated payee can turn that link into a settlement.
use dsig_dark_coord::sec_gated_release::{
    combine_and_decrypt_witness_kem, encrypt_witness_kem_os, extract_blinded_partial_os,
    run_wibe_dealer_free_dkg_os, unblind_partial_decryption, verify_blinded_partial_signature,
    GateCondition, GatePredicateWitness, GateReleaseError, SecAccessPolicy, SecGatedProfile,
    WitnessKemCiphertext, WitnessKemParams,
};
use dsig_field::keccak::sha3_256;
use panzk_passkey::prf_custody::{
    compute_authmesh_policy_id, derive_wibe_ephemeral_kem_tree, open_authmesh_rabe1,
    open_authmesh_rabe1_with_fallback_secret, seal_authmesh_rabe1, AuthmeshRabe1Envelope,
    FaceIdPrfCustody, WibeEphemeralKemTree,
};
use panzk_zkvm::{
    bushel_host::{
        link_message, table_digest, AnchorView, AuthFailure, AuthGrant, BushelHost, CallAuthority,
        CertGrade, DelegationLink, Digest50, FloorChecker, GrantScope, HostOp, MacKeyring,
        MetaState, OrderingDomain, Refusal, SignedCall, TabOp, TabParams, TabRefusal, Target,
        META_BUSHEL_ID, TAB_SETTLE_BIT,
    },
    prefix_umem::{BitPrefix, RegionScope},
    spined::{decode_signed_call, encode_signed_call},
};

const PAYER: u64 = 1;
const PAYEE: u64 = 2;
const AUDITOR: u64 = 3;
const TAB: Target = (71, 42);
const OPS: u64 = 1 << TAB_SETTLE_BIT;
const EXPIRY: u64 = 50;
const PAYEE_PRF: [u8; 32] = [0xA2; 32];

#[test]
fn vm_and_role_keys_agree_on_canonical_scopes() {
    let mut ids = std::collections::HashSet::new();
    for scope in [
        RegionScope::Any,
        RegionScope::Bushel(TAB.0),
        RegionScope::Object(TAB.0, TAB.1),
        RegionScope::Region {
            bushel_id: TAB.0,
            instance_id: TAB.1,
            prefix: BitPrefix::from_bits([true, false, true]),
        },
    ] {
        let id = scope.authmesh_policy_id(PAYER, OPS, EXPIRY);
        assert!(ids.insert(id));
        assert_eq!(
            id,
            compute_authmesh_policy_id(PAYER, &scope.canonical_bytes(), OPS, EXPIRY)
        );
    }
}

// Local tab fixture. Only the empty method table is trusted here.
struct FixedFloor;
impl FloorChecker for FixedFloor {
    fn check(&self, vk: &Digest50, floor: &Digest50, cert: &[u8]) -> bool {
        *vk == table_digest(&[]) && cert == floor
    }
}
type Host = BushelHost<MacKeyring, FixedFloor>;

fn tag(host: &Host, keys: &MacKeyring, call: &mut SignedCall) {
    call.tag = keys
        .tag(call.caller, &host.signing_message(&call.message()))
        .unwrap();
}

fn open_tab() -> (Host, MacKeyring) {
    let mut keys = MacKeyring::new();
    for id in [PAYER, PAYEE, AUDITOR] {
        keys.enroll(id, [id as u8; 32]);
    }
    let class = MetaState {
        vk: table_digest(&[]),
        floor_spec: [3; 50],
        controller: PAYER,
        default_domain: Some(OrderingDomain::LocalPeer),
        min_conservation_grade: CertGrade::ImmediateZk,
        transfer_hook: None,
        method_table: vec![],
        layout: [1; 50],
        layout_epoch: 0,
        ratchet_min_drop: None,
        current_measure: 0,
    };
    let mut host = BushelHost::new(
        keys.clone(),
        FixedFloor,
        class.clone(),
        AnchorView {
            root_era: EXPIRY,
            now_era: EXPIRY,
        },
    );
    let register = HostOp::Register {
        cert: class.floor_spec.to_vec(),
        genesis: class,
    };
    let open = HostOp::OpenTab(TabParams {
        asset: TAB.0,
        budget: 1000,
        grace: 10,
        expiry: 100,
        payer: PAYER,
        payee: PAYEE,
    });
    for ((bushel_id, instance_id), op) in [((META_BUSHEL_ID, TAB.0), register), (TAB, open)] {
        let mut call = SignedCall {
            caller: PAYER,
            root: PAYER,
            authority: CallAuthority::Chain(vec![]),
            evidence: Default::default(),
            bushel_id,
            instance_id,
            seq: 0,
            op,
            tag: vec![],
        };
        tag(&host, &keys, &mut call);
        assert!(host.submit(&call).unwrap().accepted().is_some());
    }
    (host, keys)
}

#[test]
fn role_and_two_seats_deliver_one_bounded_delegation() {
    let (mut host, keys) = open_tab();
    let scope = RegionScope::Object(TAB.0, TAB.1);
    let grant = AuthGrant {
        root: PAYER,
        holder: PAYEE,
        scope: GrantScope::Object(TAB.0, TAB.1),
        ops_mask: OPS,
        offset: 0,
        cap: 500,
        expiry_era: EXPIRY,
        caveats: vec![],
    };
    let policy_id = scope.authmesh_policy_id(grant.root, grant.ops_mask, grant.expiry_era);
    let link = host.signing_message(&link_message(&AuthGrant::own(PAYER), &grant));
    // The payer authorizes the grant. The payee still needs to sign the call.
    let draft = SignedCall {
        caller: PAYEE,
        root: PAYER,
        bushel_id: TAB.0,
        instance_id: TAB.1,
        seq: host.tab_seq(TAB.0, TAB.1).unwrap(),
        authority: CallAuthority::Chain(vec![DelegationLink {
            grant,
            tag: keys.tag(PAYER, &link).unwrap(),
        }]),
        evidence: Default::default(),
        op: HostOp::Tab(TabOp::Settle { tick: 350 }),
        tag: vec![],
    };
    let auditor = FaceIdPrfCustody::from_prf_secret([0xA3; 32])
        .unwrap()
        .derive_authmesh_role_key(b"audit");
    let (envelope, fallback) = seal_authmesh_rabe1(
        &policy_id,
        &[auditor.public_key()],
        &encode_signed_call(&draft).unwrap(),
        true,
    )
    .unwrap();
    let wire = envelope.encode().unwrap();
    let envelope = AuthmeshRabe1Envelope::decode(&wire).unwrap();
    assert_eq!(
        envelope.policy_id,
        compute_authmesh_policy_id(PAYER, &scope.canonical_bytes(), OPS, EXPIRY)
    );
    let mut read = decode_signed_call(&open_authmesh_rabe1(&auditor, &envelope).unwrap()).unwrap();
    assert_eq!(read, draft);
    read.caller = AUDITOR;
    tag(&host, &keys, &mut read);
    assert_eq!(
        host.submit(&read).unwrap().refusal(),
        Some(Refusal::Auth(AuthFailure::BadLinkTag))
    );

    let payee = FaceIdPrfCustody::from_prf_secret(PAYEE_PRF).unwrap();
    assert!(open_authmesh_rabe1(&payee.derive_authmesh_role_key(b"audit"), &envelope).is_err());
    let tree = derive_wibe_ephemeral_kem_tree(&PAYEE_PRF, &[9; 32], 3).unwrap();
    let params = WitnessKemParams::setup(
        SecGatedProfile::Standard128,
        SecAccessPolicy::ExactThreshold {
            threshold: 2,
            num_seats: 3,
        },
        [7; 32],
    )
    .unwrap();
    let (mpk, seats) = run_wibe_dealer_free_dkg_os(&params).unwrap();
    // Fixture convention for WIBE's separate region hash. The sender pins
    // this exact ciphertext digest and claimant tree in advance. This is
    // the exact-anchor path, with no ZK proof or live Bushel verifier.
    let region_scope_hash = sha3_256(&scope.canonical_bytes());
    let proof_bytes = sha3_256(&wire).to_vec();
    let auth_vk_anchor = GatePredicateWitness::authmesh_policy_proof_digest(
        PAYER,
        &region_scope_hash,
        OPS,
        EXPIRY,
        true,
        &tree.eph_root,
        &proof_bytes,
    );
    let gate = GateCondition::AuthmeshPolicy {
        root: PAYER,
        region_scope_hash,
        required_ops: OPS,
        max_era: EXPIRY,
        auth_vk_anchor,
    };
    let witness = GatePredicateWitness::AuthmeshPolicyProof {
        root: PAYER,
        region_scope_hash,
        granted_ops: OPS,
        verified_era: EXPIRY,
        discharges_fresh: true,
        eph_root: tree.eph_root,
        proof_bytes,
        vk_attestation: None,
    };
    // The RABE secret is the WIBE plaintext. WIBE draws independent coins.
    let encrypted = encrypt_witness_kem_os(&params, &mpk, &gate, fallback.as_slice()).unwrap();
    drop(fallback);
    let ct = WitnessKemCiphertext::decode(&encrypted.encode_checked().unwrap()).unwrap();
    let extract = |i: usize, recipient: &WibeEphemeralKemTree| {
        extract_blinded_partial_os(
            &params,
            &seats[i],
            &gate,
            &witness,
            &ct,
            &recipient.eph_root,
            recipient.encapsulation_key(i).unwrap(),
            &recipient.merkle_path(i).unwrap(),
        )
    };
    let other = derive_wibe_ephemeral_kem_tree(&PAYEE_PRF, &[8; 32], 3).unwrap();
    assert_eq!(
        extract(0, &other),
        Err(GateReleaseError::PredicateUnsatisfied)
    );
    let shares = [0, 2].map(|i| {
        let partial = extract(i, &tree).unwrap();
        verify_blinded_partial_signature(&params, &mpk, &partial).unwrap();
        (
            i,
            unblind_partial_decryption(tree.decapsulation_key(i).unwrap(), &partial).unwrap(),
        )
    });
    assert!(matches!(
        combine_and_decrypt_witness_kem(&params, &mpk, &ct, &shares[..1]),
        Err(GateReleaseError::InsufficientOrInvalidQuorum)
    ));
    let opened = combine_and_decrypt_witness_kem(&params, &mpk, &ct, &shares).unwrap();
    let recovered = open_authmesh_rabe1_with_fallback_secret(
        opened.plaintext.as_slice().try_into().unwrap(),
        &envelope,
    )
    .unwrap();
    let mut call = decode_signed_call(&recovered).unwrap();
    assert_eq!(call, draft);
    assert_eq!(
        host.submit(&call).unwrap().refusal(),
        Some(Refusal::Auth(AuthFailure::BadCallTag))
    );
    let mut excess = call.clone();
    excess.op = HostOp::Tab(TabOp::Settle { tick: 501 });
    tag(&host, &keys, &mut excess);
    assert_eq!(
        host.submit(&excess).unwrap().refusal(),
        Some(Refusal::Tab(TabRefusal::BudgetExceeded))
    );
    tag(&host, &keys, &mut call);
    let (ctx, _) = host.authenticate_call(&call).unwrap();
    assert_eq!(ctx.acts_for_self(TAB, TAB_SETTLE_BIT), PAYER);
    assert_eq!(ctx.acts_for_on((TAB.0, TAB.1 + 1), TAB_SETTLE_BIT), PAYEE);
    assert_eq!(ctx.acts_for(TabOp::Expire.bit()), PAYEE);
    assert!(host.submit(&call).unwrap().accepted().is_some());
    assert_eq!(host.tab(TAB.0, TAB.1).unwrap().settled, 350);
    assert_eq!(
        host.submit(&call).unwrap().refusal(),
        Some(Refusal::Auth(AuthFailure::WrongSequence))
    );

    // The previously pinned witness still verifies. It cannot extend the grant.
    host.set_anchor(AnchorView {
        root_era: EXPIRY + 1,
        now_era: EXPIRY + 1,
    });
    assert!(witness.verify_for_wibe(&params, &gate));
    call.seq = host.tab_seq(TAB.0, TAB.1).unwrap();
    call.op = HostOp::Tab(TabOp::Settle { tick: 400 });
    tag(&host, &keys, &mut call);
    assert_eq!(
        host.submit(&call).unwrap().refusal(),
        Some(Refusal::Auth(AuthFailure::GrantExpired))
    );
    assert_eq!(host.tab(TAB.0, TAB.1).unwrap().settled, 350);
    assert!(host.verify_log());
}
