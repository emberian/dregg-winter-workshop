//! A role and a threshold claimant recover the same payer instruction.
//! The committee releases it only to a holder of the payer's grant, and only
//! the designated payee can turn the call into a settlement.
use dsig_dark_coord::authmesh_gate::{
    AuthmeshClaim, AuthmeshGate, AuthmeshRefusal, CallEvidence as ClaimEvidence, ReleaseRequest,
    MLDSA44_PK_LEN,
};
use dsig_dark_coord::sec_gated_release::{
    combine_and_decrypt_witness_kem, encrypt_witness_kem_os, extract_blinded_partial_os,
    run_wibe_dealer_free_dkg_os, unblind_partial_decryption, verify_blinded_partial_signature,
    GateCondition, GatePredicateWitness, GateReleaseError, SecAccessPolicy, SecGatedProfile,
    WitnessKemCiphertext, WitnessKemParams, WitnessKemSeatShare,
};
use panzk_passkey::prf_custody::{
    compute_authmesh_policy_id, derive_wibe_ephemeral_kem_tree, open_authmesh_rabe1,
    open_authmesh_rabe1_with_fallback_secret, seal_authmesh_rabe1, AuthmeshRabe1Envelope,
    FaceIdPrfCustody, WibeEphemeralKemTree,
};
use panzk_zkvm::{
    bushel_host::{
        link_message, table_digest, AnchorView, AuthFailure, AuthGrant, BushelHost, CallAuthority,
        CertGrade, DelegationLink, Digest50, FloorChecker, GrantScope, HostId, HostOp, MetaState,
        OrderingDomain, PrincipalId, Refusal, SignedCall, TabOp, TabParams, TabRefusal, Target,
        META_BUSHEL_ID, TAB_SETTLE_BIT,
    },
    prefix_umem::{BitPrefix, RegionScope},
    spined::{decode_signed_call, encode_signed_call, Mldsa44Keyring, MLDSA44_AUTH_CONTEXT},
};
use qsag_cred::{ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic, MlDsaLevel, MlDsaSigningKey};

const TAB: Target = (71, 42);
const OPS: u64 = 1 << TAB_SETTLE_BIT;
const EXPIRY: u64 = 50;
const PAYEE_PRF: [u8; 32] = [0xA2; 32];
const HOST: HostId = [0x4D; 32];

#[test]
fn vm_and_role_keys_agree_on_canonical_scopes() {
    const ROOT: PrincipalId = 1;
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
        let id = scope.authmesh_policy_id(ROOT, OPS, EXPIRY);
        assert!(ids.insert(id));
        assert_eq!(
            id,
            compute_authmesh_policy_id(ROOT, &scope.canonical_bytes(), OPS, EXPIRY)
        );
    }
}

/// A principal: an ML-DSA-44 key, named by its bytes.
struct Principal {
    key: MlDsaSigningKey,
    public: [u8; MLDSA44_PK_LEN],
    id: PrincipalId,
}

impl Principal {
    fn new(seed: u8) -> Self {
        let (public, key) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[seed; 32]);
        let public: [u8; MLDSA44_PK_LEN] = public.try_into().unwrap();
        let mut ring = Mldsa44Keyring::new();
        let id = ring.enroll_key(public).unwrap();
        Self { key, public, id }
    }

    /// The tag on bytes already bound to a deployment.
    fn sign(&self, bound: &Digest50) -> Vec<u8> {
        ml_dsa_sign_deterministic(&self.key, bound, MLDSA44_AUTH_CONTEXT).unwrap()
    }
}

// Local tab fixture. Only the empty method table is trusted here.
struct FixedFloor;
impl FloorChecker for FixedFloor {
    fn check(&self, vk: &Digest50, floor: &Digest50, cert: &[u8]) -> bool {
        *vk == table_digest(&[]) && cert == floor
    }
}
type Host = BushelHost<Mldsa44Keyring, FixedFloor>;

struct Parties {
    payer: Principal,
    payee: Principal,
    auditor: Principal,
}

fn tag(host: &Host, signer: &Principal, call: &mut SignedCall) {
    call.tag = signer.sign(&host.signing_message(&call.message()));
}

fn open_tab() -> (Host, Parties) {
    let p = Parties {
        payer: Principal::new(1),
        payee: Principal::new(2),
        auditor: Principal::new(3),
    };
    let mut keys = Mldsa44Keyring::new();
    for who in [&p.payer, &p.payee, &p.auditor] {
        keys.enroll_key(who.public).unwrap();
    }
    let class = MetaState {
        vk: table_digest(&[]),
        floor_spec: [3; 50],
        controller: p.payer.id,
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
        keys,
        FixedFloor,
        class.clone(),
        AnchorView {
            root_era: EXPIRY,
            now_era: EXPIRY,
        },
    )
    .with_host_id(HOST);
    let register = HostOp::Register {
        cert: class.floor_spec.to_vec(),
        genesis: class,
    };
    let open = HostOp::OpenTab(TabParams {
        asset: TAB.0,
        budget: 1000,
        grace: 10,
        expiry: 100,
        payer: p.payer.id,
        payee: p.payee.id,
    });
    for ((bushel_id, instance_id), op) in [((META_BUSHEL_ID, TAB.0), register), (TAB, open)] {
        let mut call = SignedCall {
            caller: p.payer.id,
            root: p.payer.id,
            authority: CallAuthority::Chain(vec![]),
            evidence: Default::default(),
            bushel_id,
            instance_id,
            seq: 0,
            op,
            tag: vec![],
        };
        tag(&host, &p.payer, &mut call);
        assert!(host.submit(&call).unwrap().accepted().is_some());
    }
    (host, p)
}

/// The payer's grant to `holder` of `ops` on the tab, and the payer's tag on it for this host.
fn link(host: &Host, p: &Parties, holder: PrincipalId, ops: u64) -> DelegationLink {
    let grant = AuthGrant {
        root: p.payer.id,
        holder,
        scope: GrantScope::Object(TAB.0, TAB.1),
        ops_mask: ops,
        offset: 0,
        cap: 500,
        expiry_era: EXPIRY,
        caveats: vec![],
    };
    let tag = p
        .payer
        .sign(&host.signing_message(&link_message(&AuthGrant::own(p.payer.id), &grant)));
    DelegationLink { grant, tag }
}

/// A claim on `gate` by `caller` with `link`, tagged by `signer` for a share of `ct` sealed to
/// `eph_root`. The witness shows the keys of the payer and the caller.
fn presentation(
    gate: &AuthmeshGate,
    p: &Parties,
    caller: &Principal,
    signer: &Principal,
    link: DelegationLink,
    ct: &WitnessKemCiphertext,
    eph_root: &[u8; 32],
) -> GatePredicateWitness {
    let mut claim = AuthmeshClaim {
        caller: caller.id,
        target: TAB,
        authority: CallAuthority::Chain(vec![link]),
        evidence: ClaimEvidence::default(),
        tag: vec![],
    };
    let request = ReleaseRequest::BlindedShare {
        eph_root,
        ciphertext: &ct.wibe_memo_hash(),
    };
    let gate_id = GateCondition::AuthmeshPolicy(*gate).gate_id();
    claim.tag = signer.sign(&gate.signing_message(&gate_id, &claim, request));
    GatePredicateWitness::AuthmeshPresentation {
        keys: vec![p.payer.public, caller.public],
        claim,
    }
}

#[test]
fn role_and_two_seats_deliver_one_bounded_delegation() {
    let (mut host, p) = open_tab();
    let scope = RegionScope::Object(TAB.0, TAB.1);
    let settle_link = link(&host, &p, p.payee.id, OPS);
    let policy_id = scope.authmesh_policy_id(p.payer.id, OPS, EXPIRY);
    // The payer's instruction: the call for tick 350, without its authority or the caller's
    // tag. The payee holds the payer's tagged link (`settle_link`), which is also what entitles
    // it to claim below; a 2,420-byte ML-DSA-44 link tag beside the call would not fit the
    // envelope's 4,096-byte cap.
    let draft = SignedCall {
        caller: p.payee.id,
        root: p.payer.id,
        bushel_id: TAB.0,
        instance_id: TAB.1,
        seq: host.tab_seq(TAB.0, TAB.1).unwrap(),
        authority: CallAuthority::Chain(vec![]),
        evidence: Default::default(),
        op: HostOp::Tab(TabOp::Settle { tick: 350 }),
        tag: vec![],
    };
    let auditor_role = FaceIdPrfCustody::from_prf_secret([0xA3; 32])
        .unwrap()
        .derive_authmesh_role_key(b"audit");
    let (envelope, fallback) = seal_authmesh_rabe1(
        &policy_id,
        &[auditor_role.public_key()],
        &encode_signed_call(&draft).unwrap(),
        true,
    )
    .unwrap();
    let wire = envelope.encode().unwrap();
    let envelope = AuthmeshRabe1Envelope::decode(&wire).unwrap();
    assert_eq!(
        envelope.policy_id,
        compute_authmesh_policy_id(p.payer.id, &scope.canonical_bytes(), OPS, EXPIRY)
    );
    let mut read =
        decode_signed_call(&open_authmesh_rabe1(&auditor_role, &envelope).unwrap()).unwrap();
    assert_eq!(read, draft);
    read.caller = p.auditor.id;
    tag(&host, &p.auditor, &mut read);
    assert_eq!(
        host.submit(&read).unwrap().refusal(),
        Some(Refusal::Auth(AuthFailure::BadLinkTag))
    );

    // The fallback secret goes to a committee gate any holder of the payer's settle grant on
    // this tab can claim, for this host, until era EXPIRY of the seats' own clock.
    let payee = FaceIdPrfCustody::from_prf_secret(PAYEE_PRF).unwrap();
    assert!(open_authmesh_rabe1(&payee.derive_authmesh_role_key(b"audit"), &envelope).is_err());
    let tree = derive_wibe_ephemeral_kem_tree(&PAYEE_PRF, &[9; 32], 3).unwrap();
    let other = derive_wibe_ephemeral_kem_tree(&PAYEE_PRF, &[8; 32], 3).unwrap();
    let params = WitnessKemParams::setup(
        SecGatedProfile::Standard128,
        SecAccessPolicy::ExactThreshold {
            threshold: 2,
            num_seats: 3,
        },
        [7; 32],
    )
    .unwrap()
    .with_era(EXPIRY);
    let (mpk, seats) = run_wibe_dealer_free_dkg_os(&params).unwrap();
    let gate = AuthmeshGate::of_root_key(
        *host.host_id(),
        &p.payer.public,
        GrantScope::Object(TAB.0, TAB.1),
        OPS,
        EXPIRY,
    );
    assert_eq!(gate.root(), p.payer.id);
    let condition = GateCondition::AuthmeshPolicy(gate);
    // The RABE secret is the WIBE plaintext. WIBE draws independent coins.
    let encrypted = encrypt_witness_kem_os(&params, &mpk, &condition, fallback.as_slice()).unwrap();
    drop(fallback);
    let ct = WitnessKemCiphertext::decode(&encrypted.encode_checked().unwrap()).unwrap();
    let extract = |params: &WitnessKemParams,
                   seat: &WitnessKemSeatShare,
                   witness: &GatePredicateWitness,
                   recipient: &WibeEphemeralKemTree| {
        let i = seat.seat_idx;
        extract_blinded_partial_os(
            params,
            seat,
            &condition,
            witness,
            &ct,
            &recipient.eph_root,
            recipient.encapsulation_key(i).unwrap(),
            &recipient.merkle_path(i).unwrap(),
        )
    };
    let refused =
        |r: AuthmeshRefusal| Err::<_, GateReleaseError>(GateReleaseError::Authmesh(r));
    let claim = |caller: &Principal, signer: &Principal, link: DelegationLink, root: &[u8; 32]| {
        presentation(&gate, &p, caller, signer, link, &ct, root)
    };
    let payee_claim = claim(&p.payee, &p.payee, settle_link.clone(), &tree.eph_root);

    // Each of these is refused by a seat, and none of them uses up its query.
    let by_auditor = claim(&p.auditor, &p.auditor, settle_link.clone(), &tree.eph_root);
    assert_eq!(
        extract(&params, &seats[0], &by_auditor, &tree).map(|_| ()),
        refused(AuthmeshRefusal::Auth(AuthFailure::BadLinkTag))
    );
    let audit_link = link(&host, &p, p.auditor.id, OPS);
    let foreign_link = claim(&p.payee, &p.payee, audit_link, &tree.eph_root);
    assert_eq!(
        extract(&params, &seats[0], &foreign_link, &tree).map(|_| ()),
        refused(AuthmeshRefusal::Auth(AuthFailure::BadLinkTag))
    );
    assert_eq!(
        extract(&params, &seats[0], &payee_claim, &other).map(|_| ()),
        refused(AuthmeshRefusal::Auth(AuthFailure::BadCallTag))
    );
    let expire_only = link(&host, &p, p.payee.id, 1 << TabOp::Expire.bit());
    let no_settle = claim(&p.payee, &p.payee, expire_only, &tree.eph_root);
    assert_eq!(
        extract(&params, &seats[0], &no_settle, &tree).map(|_| ()),
        refused(AuthmeshRefusal::PolicyNotSatisfied)
    );
    let later = params.clone().with_era(EXPIRY + 1);
    assert_eq!(
        extract(&later, &seats[0], &payee_claim, &tree).map(|_| ()),
        refused(AuthmeshRefusal::Auth(AuthFailure::GrantExpired))
    );
    let mut unclocked = params.clone();
    unclocked.era = None;
    assert_eq!(
        extract(&unclocked, &seats[0], &payee_claim, &tree).map(|_| ()),
        refused(AuthmeshRefusal::NoEra)
    );

    let shares = [0, 2].map(|i| {
        let partial = extract(&params, &seats[i], &payee_claim, &tree).unwrap();
        verify_blinded_partial_signature(&params, &mpk, &partial).unwrap();
        (
            i,
            unblind_partial_decryption(tree.decapsulation_key(i).unwrap(), &partial).unwrap(),
        )
    });
    assert_eq!(
        extract(&params, &seats[0], &payee_claim, &tree).map(|_| ()),
        Err(GateReleaseError::ReplayOrDuplicateQuery)
    );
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
    call.authority = CallAuthority::Chain(vec![settle_link.clone()]);
    assert_eq!(
        host.submit(&call).unwrap().refusal(),
        Some(Refusal::Auth(AuthFailure::BadCallTag))
    );
    let mut excess = call.clone();
    excess.op = HostOp::Tab(TabOp::Settle { tick: 501 });
    tag(&host, &p.payee, &mut excess);
    assert_eq!(
        host.submit(&excess).unwrap().refusal(),
        Some(Refusal::Tab(TabRefusal::BudgetExceeded))
    );
    tag(&host, &p.payee, &mut call);
    let (ctx, _) = host.authenticate_call(&call).unwrap();
    assert_eq!(ctx.acts_for_self(TAB, TAB_SETTLE_BIT), p.payer.id);
    assert_eq!(ctx.acts_for_on((TAB.0, TAB.1 + 1), TAB_SETTLE_BIT), p.payee.id);
    assert_eq!(ctx.acts_for(TabOp::Expire.bit()), p.payee.id);
    assert!(host.submit(&call).unwrap().accepted().is_some());
    assert_eq!(host.tab(TAB.0, TAB.1).unwrap().settled, 350);
    assert_eq!(
        host.submit(&call).unwrap().refusal(),
        Some(Refusal::Auth(AuthFailure::WrongSequence))
    );

    // Past era EXPIRY the host refuses the grant, as the seats did above.
    host.set_anchor(AnchorView {
        root_era: EXPIRY + 1,
        now_era: EXPIRY + 1,
    });
    call.seq = host.tab_seq(TAB.0, TAB.1).unwrap();
    call.op = HostOp::Tab(TabOp::Settle { tick: 400 });
    tag(&host, &p.payee, &mut call);
    assert_eq!(
        host.submit(&call).unwrap().refusal(),
        Some(Refusal::Auth(AuthFailure::GrantExpired))
    );
    assert_eq!(host.tab(TAB.0, TAB.1).unwrap().settled, 350);
    assert!(host.verify_log());
}
