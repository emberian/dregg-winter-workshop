//! A role and a threshold claimant recover the same payer instruction.
//! The committee releases it only to a holder of the payer's grant, and only
//! the designated payee can turn the call into a settlement. A holder may show
//! the committee its grant as a chain of tagged links or as a folded proof that
//! shows no chain.
use std::sync::Arc;

use dsig_dark_coord::authmesh_gate::{
    discharge_message, AuthmeshClaim, AuthmeshGate, AuthmeshRefusal,
    CallEvidence as ClaimEvidence, DischargeToken, PrincipalGenesis, ReleaseRequest,
    SignedDischarge, MLDSA44_PK_LEN,
};
use dsig_dark_coord::gate_slot::{
    EphemeralKey, GateSeat, GateSlot, Kind, Master, SeatPolicy, Slot, Tag,
};
use dsig_dark_coord::pq_adaptor_sig::{PqAdaptorParams, PqSecretKey};
use dsig_dark_coord::sec_gated_release::{
    GateCondition, GatePredicateWitness, GateReleaseError, SecGatedProfile,
};
use dsig_field::rng::XofRng;
use panzk_passkey::prf_custody::{
    compute_authmesh_policy_id, derive_wibe_ephemeral_kem_tree, open_authmesh_rabe1,
    open_authmesh_rabe1_with_fallback_secret, seal_authmesh_rabe1, AuthmeshRabe1Envelope,
    FaceIdPrfCustody, WibeEphemeralKemTree,
};
use panzk_zkvm::{
    bushel_cap_fold::ZkCapFoldAuthenticator,
    bushel_host::{
        link_message, table_digest, AnchorView, AuthFailure, AuthGrant, BushelHost, CallAuthority,
        CertGrade, DelegationLink, Digest50, FloorChecker, GrantScope, HostId, HostOp, MetaState,
        OrderingDomain, PrincipalId, Refusal, SignedCall, TabOp, TabParams, TabRefusal, Target,
        META_BUSHEL_ID, TAB_SETTLE_BIT,
    },
    prefix_umem::{BitPrefix, RegionScope},
    spined::{decode_signed_call, encode_signed_call, Mldsa44Keyring, MLDSA44_AUTH_CONTEXT},
};
use panzk_zkvm::cap_fold::{CapChain, CapFoldCircuit, CapPresentation, CapRecord, CapRegistry};
use panzk_zkvm::tab::{PqVerifierKey, TabSigner};
use dsig_mldsa::{ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic, MlDsaLevel, MlDsaSigningKey};

const TAB_BUSHEL: u64 = 71;
const TAB_INSTANCE: u64 = 42;
const TAB: Target = Target::index(TAB_BUSHEL, TAB_INSTANCE);
const OPS: u64 = 1 << TAB_SETTLE_BIT;
const EXPIRY: u64 = 50;
const PAYEE_PRF: [u8; 32] = [0xA2; 32];
const HOST: HostId = [0x4D; 32];
const SLOT: Tag = Tag::new(Kind::Packets, Slot { chain_id: 1, epoch: 0, round: 9, outcome: 0 });

/// Three seats, and `SLOT` assigned by all of them to `condition`, any two of which release it.
fn committee(condition: &GateCondition, rng: &mut XofRng) -> (Vec<GateSeat>, GateSlot) {
    let tier = SecGatedProfile::Standard128.security_tier();
    let seats: Vec<GateSeat> = (0..3)
        .map(|i| {
            let keys = PqSecretKey::keygen_with_rng(PqAdaptorParams::new(tier), rng).unwrap();
            GateSeat::new(i, 3, Master::generate().unwrap(), &[SLOT], keys).unwrap()
        })
        .collect();
    let assigned = seats
        .iter()
        .map(|s| (s.record(), s.publish(SLOT).unwrap(), s.assign(SLOT, condition, rng).unwrap()))
        .collect();
    let slot = GateSlot::new(condition, SLOT, 2, assigned).unwrap();
    (seats, slot)
}

#[test]
fn policy_ids_differ_by_scope_and_a_policy_requires_an_operation() {
    const ROOT: PrincipalId = 1;
    let mut ids = std::collections::HashSet::new();
    for scope in [
        RegionScope::Any,
        RegionScope::Bushel(TAB_BUSHEL),
        RegionScope::Object(TAB.bushel, TAB.instance),
        RegionScope::Region {
            bushel_id: TAB.bushel,
            instance_id: TAB.instance,
            prefix: BitPrefix::from_bits([true, false, true]),
        },
    ] {
        let id = compute_authmesh_policy_id(ROOT, &scope.canonical_bytes(), OPS, EXPIRY).unwrap();
        assert!(ids.insert(id));
        assert_eq!(
            compute_authmesh_policy_id(ROOT, &scope.canonical_bytes(), 0, EXPIRY),
            None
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
        asset: TAB_BUSHEL,
        budget: 1000,
        grace: 10,
        expiry: 100,
        payer: p.payer.id,
        payee: p.payee.id,
    });
    for ((bushel_id, instance_id), op) in [((META_BUSHEL_ID, TAB_BUSHEL), register), ((TAB_BUSHEL, TAB_INSTANCE), open)] {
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
        scope: GrantScope::on(TAB),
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

/// A claim on `gate` by `caller` with `link`, tagged by `signer` for a release of `SLOT` sealed to
/// `eph_root`. The witness shows the keys of the payer and the caller.
fn presentation(
    gate: &AuthmeshGate,
    p: &Parties,
    caller: &Principal,
    signer: &Principal,
    link: DelegationLink,
    eph_root: &[u8; 32],
) -> GatePredicateWitness {
    let mut claim = AuthmeshClaim {
        caller: caller.id,
        target: TAB,
        authority: CallAuthority::Chain(vec![link]),
        evidence: ClaimEvidence::default(),
        tag: vec![],
    };
    let slot = SLOT.encode();
    let request = ReleaseRequest::Slot { eph_root, slot: &slot };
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
    let scope = RegionScope::Object(TAB.bushel, TAB.instance);
    let settle_link = link(&host, &p, p.payee.id, OPS);
    let policy_id =
        compute_authmesh_policy_id(p.payer.id, &scope.canonical_bytes(), OPS, EXPIRY).unwrap();
    // The payer's instruction: the call for tick 350, without its authority or the caller's
    // tag. The payee holds the payer's tagged link (`settle_link`), which is also what entitles
    // it to claim below; a 2,420-byte ML-DSA-44 link tag beside the call would not fit the
    // envelope's 4,096-byte cap.
    let draft = SignedCall {
        caller: p.payee.id,
        root: p.payer.id,
        bushel_id: TAB_BUSHEL,
        instance_id: TAB_INSTANCE,
        seq: host.tab_seq(TAB_BUSHEL, TAB_INSTANCE).unwrap(),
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
    assert_eq!(envelope.policy_id, policy_id);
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
    let gate = AuthmeshGate::of_root_key(
        *host.host_id(),
        &p.payer.public,
        GrantScope::on(TAB),
        OPS,
        EXPIRY,
    );
    assert_eq!(gate.root(), p.payer.id);
    let condition = GateCondition::AuthmeshPolicy(gate);
    // The RABE secret is what the committee escrows.
    let mut rng = XofRng::from_seed([0x16; 32]);
    let (seats, slot) = committee(&condition, &mut rng);
    let ct = slot.seal(fallback.as_slice()).unwrap();
    drop(fallback);
    let now = SeatPolicy::at_era(EXPIRY);
    let mut extract = |policy: &SeatPolicy,
                       seat: &GateSeat,
                       witness: &GatePredicateWitness,
                       recipient: &WibeEphemeralKemTree| {
        let i = seat.index();
        let to = EphemeralKey {
            eph_root: &recipient.eph_root,
            ek: recipient.encapsulation_key(i).unwrap(),
            path: &recipient.merkle_path(i).unwrap(),
        };
        seat.release(policy, &condition, witness, SLOT, to, &mut rng)
    };
    let refused =
        |r: AuthmeshRefusal| Err::<_, GateReleaseError>(GateReleaseError::Authmesh(r));
    let claim = |caller: &Principal, signer: &Principal, link: DelegationLink, root: &[u8; 32]| {
        presentation(&gate, &p, caller, signer, link, root)
    };
    let payee_claim = claim(&p.payee, &p.payee, settle_link.clone(), &tree.eph_root);

    // Each of these is refused by a seat, and none of them uses up its query.
    let by_auditor = claim(&p.auditor, &p.auditor, settle_link.clone(), &tree.eph_root);
    assert_eq!(
        extract(&now, &seats[0], &by_auditor, &tree).map(|_| ()),
        refused(AuthmeshRefusal::Auth(AuthFailure::BadLinkTag))
    );
    let audit_link = link(&host, &p, p.auditor.id, OPS);
    let foreign_link = claim(&p.payee, &p.payee, audit_link, &tree.eph_root);
    assert_eq!(
        extract(&now, &seats[0], &foreign_link, &tree).map(|_| ()),
        refused(AuthmeshRefusal::Auth(AuthFailure::BadLinkTag))
    );
    assert_eq!(
        extract(&now, &seats[0], &payee_claim, &other).map(|_| ()),
        refused(AuthmeshRefusal::Auth(AuthFailure::BadCallTag))
    );
    let expire_only = link(&host, &p, p.payee.id, 1 << TabOp::Expire.bit());
    let no_settle = claim(&p.payee, &p.payee, expire_only, &tree.eph_root);
    assert_eq!(
        extract(&now, &seats[0], &no_settle, &tree).map(|_| ()),
        refused(AuthmeshRefusal::PolicyNotSatisfied)
    );
    let later = SeatPolicy::at_era(EXPIRY + 1);
    assert_eq!(
        extract(&later, &seats[0], &payee_claim, &tree).map(|_| ()),
        refused(AuthmeshRefusal::Auth(AuthFailure::GrantExpired))
    );
    let unclocked = SeatPolicy::default();
    assert_eq!(
        extract(&unclocked, &seats[0], &payee_claim, &tree).map(|_| ()),
        refused(AuthmeshRefusal::NoEra)
    );

    let releases = [0, 2].map(|i| {
        let sealed = extract(&now, &seats[i], &payee_claim, &tree).unwrap();
        sealed.open(&slot, tree.decapsulation_key(i).unwrap()).unwrap()
    });
    assert_eq!(
        extract(&now, &seats[0], &payee_claim, &tree).map(|_| ()),
        Err(GateReleaseError::ReplayOrDuplicateQuery)
    );
    assert_eq!(
        slot.open(&ct, &releases[..1]),
        Err(GateReleaseError::InsufficientOrInvalidQuorum)
    );
    let opened = slot.open(&ct, &releases).unwrap();
    let recovered = open_authmesh_rabe1_with_fallback_secret(
        opened.as_slice().try_into().unwrap(),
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
    assert_eq!(ctx.acts_for_on(Target::index(TAB_BUSHEL, TAB_INSTANCE + 1), TAB_SETTLE_BIT), p.payee.id);
    assert_eq!(ctx.acts_for(TabOp::Expire.bit()), p.payee.id);
    assert!(host.submit(&call).unwrap().accepted().is_some());
    assert_eq!(host.tab(TAB_BUSHEL, TAB_INSTANCE).unwrap().settled, 350);
    assert_eq!(
        host.submit(&call).unwrap().refusal(),
        Some(Refusal::Auth(AuthFailure::WrongSequence))
    );

    // Past era EXPIRY the host refuses the grant, as the seats did above.
    host.set_anchor(AnchorView {
        root_era: EXPIRY + 1,
        now_era: EXPIRY + 1,
    });
    call.seq = host.tab_seq(TAB_BUSHEL, TAB_INSTANCE).unwrap();
    call.op = HostOp::Tab(TabOp::Settle { tick: 400 });
    tag(&host, &p.payee, &mut call);
    assert_eq!(
        host.submit(&call).unwrap().refusal(),
        Some(Refusal::Auth(AuthFailure::GrantExpired))
    );
    assert_eq!(host.tab(TAB_BUSHEL, TAB_INSTANCE).unwrap().settled, 350);
    assert!(host.verify_log());
}

/// The principal a seat enrolls `signer`'s key as: the index its bytes name.
fn principal_of(signer: &TabSigner) -> PrincipalId {
    let PqVerifierKey::MlDsa44 { public_key } = signer.verifier_key() else {
        unreachable!("an ML-DSA-44 signer")
    };
    PrincipalGenesis::of_key(&public_key).id()
}

/// Admit `child` of `parent` to the registry on `grantor`'s signature.
fn admit(registry: &mut CapRegistry, grantor: &mut TabSigner, parent: &CapRecord, child: &CapRecord) {
    let signature = CapRegistry::sign_grant(grantor, child).unwrap();
    registry
        .admit(parent, child, &grantor.verifier_key(), &signature)
        .unwrap();
}

/// A gate on the payer's key, the registry of the payer's capabilities, and the grants the
/// claims present.
struct FoldedMesh {
    gate: AuthmeshGate,
    circuit: CapFoldCircuit,
    registry: CapRegistry,
    root: CapRecord,
    hop: CapRecord,
}

impl FoldedMesh {
    /// What `caller` tags to claim a release of `SLOT` sealed to `eph_root` with a folded
    /// proof and `evidence`. The message commits to the folded mode, not to the proof.
    fn message(&self, caller: PrincipalId, evidence: &ClaimEvidence, eph_root: &[u8; 32]) -> Digest50 {
        let draft = AuthmeshClaim {
            caller,
            target: TAB,
            authority: CallAuthority::Folded(()),
            evidence: evidence.clone(),
            tag: vec![],
        };
        let slot = SLOT.encode();
        let request = ReleaseRequest::Slot { eph_root, slot: &slot };
        let gate_id = GateCondition::AuthmeshPolicy(self.gate).gate_id();
        self.gate.signing_message(&gate_id, &draft, request)
    }

    /// `holder`'s folded proof that the payer's root reaches `leaf` through the intermediate
    /// grant, made over the message `caller` tags for `eph_root`. It reaches the seats in its
    /// wire form.
    fn prove(
        &self,
        holder: &mut TabSigner,
        caller: PrincipalId,
        leaf: CapRecord,
        evidence: &ClaimEvidence,
        eph_root: &[u8; 32],
    ) -> CapPresentation {
        let message = self.message(caller, evidence, eph_root);
        let chain = CapChain {
            root: self.root,
            hops: vec![self.hop, leaf],
        };
        let seed: [u8; 32] = message[..32].try_into().unwrap();
        let proof = self
            .circuit
            .present(&chain, &self.registry, holder, &message, seed)
            .unwrap();
        CapPresentation::from_wire_bytes(&proof.to_wire_bytes()).unwrap()
    }

    /// `caller`'s claim with `proof` and `evidence`, tagged for a share sealed to `eph_root`.
    fn claim(
        &self,
        caller: &mut TabSigner,
        proof: CapPresentation,
        evidence: ClaimEvidence,
        eph_root: &[u8; 32],
    ) -> AuthmeshClaim<CapPresentation> {
        let id = principal_of(caller);
        let tag =
            ZkCapFoldAuthenticator::tag(caller, &self.message(id, &evidence, eph_root)).unwrap();
        AuthmeshClaim {
            caller: id,
            target: TAB,
            authority: CallAuthority::Folded(proof),
            evidence,
            tag,
        }
    }
}

/// A claim on the payer's gate that shows no delegation chain: a folded proof that the
/// payer's pinned root capability reaches, through registered, unrevoked, attenuating grants,
/// a leaf held by the claimant. Each seat checks it with its own folded authenticator (the
/// payer's key and root capability, the registry root it currently accepts) at its own era,
/// learns the payer, the claimant and the leaf's caveats, and not the intermediate holder.
#[test]
fn a_folded_claim_releases_through_two_seats_without_showing_its_chain() {
    let mut payer = TabSigner::mldsa44([0x31; 32]);
    let mut mid = TabSigner::mldsa44([0x32; 32]);
    let mut payee = TabSigner::mldsa44([0x33; 32]);
    let mut auditor = TabSigner::mldsa44([0x34; 32]);
    let expire = 1 << TabOp::Expire.bit();
    let scope = GrantScope::on(TAB);

    // The payer's root capability, its grant to an intermediate holder, and that holder's two
    // grants to the payee on this tab: one to settle, one only to expire.
    let root = CapRecord::root(&payer.party_id(), 0, 1_000, 1_000, u64::MAX, [1, 2]);
    let hop = CapRecord::child_of(&root, &mid.party_id(), 0, 800, 900, OPS | expire, [3, 4]);
    let settle_leaf = CapRecord::child_of(&hop, &payee.party_id(), 0, 500, EXPIRY, OPS, [5, 6]);
    let expire_leaf = CapRecord::child_of(&hop, &payee.party_id(), 0, 500, EXPIRY, expire, [7, 8]);
    let mut registry = CapRegistry::new();
    registry.add_root(root);
    admit(&mut registry, &mut payer, &root, &hop);
    admit(&mut registry, &mut mid, &hop, &settle_leaf);
    admit(&mut registry, &mut mid, &hop, &expire_leaf);

    let PqVerifierKey::MlDsa44 { public_key } = payer.verifier_key() else {
        unreachable!("an ML-DSA-44 signer")
    };
    let gate = AuthmeshGate::of_root_key(HOST, &public_key, scope, OPS, EXPIRY);
    // The seats' folded authenticator: the payer's key at the index it names, the payer's root
    // capability, the registry root. The claimant's key is the one its presentation shows; a
    // seat may enroll any key it is shown, since a key only ever stands at its own index.
    let mut auth = ZkCapFoldAuthenticator::new(registry.root()).unwrap();
    let payer_id = auth.enroll(payer.verifier_key()).unwrap();
    assert_eq!(gate.root(), payer_id);
    auth.pin_root(payer_id, &root, scope).unwrap();
    let payee_id = auth.enroll(payee.verifier_key()).unwrap();
    let auditor_id = auth.enroll(auditor.verifier_key()).unwrap();

    let condition = GateCondition::AuthmeshPolicy(gate);
    let mut rng = XofRng::from_seed([0x18; 32]);
    let (seats, slot) = committee(&condition, &mut rng);
    let ct = slot.seal(b"settle tick 350 for the payer").unwrap();
    let tree = derive_wibe_ephemeral_kem_tree(&PAYEE_PRF, &[9; 32], 3).unwrap();
    let other = derive_wibe_ephemeral_kem_tree(&PAYEE_PRF, &[8; 32], 3).unwrap();
    let m = FoldedMesh {
        gate,
        circuit: CapFoldCircuit::load().unwrap(),
        registry,
        root,
        hop,
    };
    let now = SeatPolicy::at_era(EXPIRY);
    let mut extract = |policy: &SeatPolicy,
                       auth: &ZkCapFoldAuthenticator,
                       seat: &GateSeat,
                       claim: &AuthmeshClaim<CapPresentation>,
                       recipient: &WibeEphemeralKemTree| {
        let i = seat.index();
        let to = EphemeralKey {
            eph_root: &recipient.eph_root,
            ek: recipient.encapsulation_key(i).unwrap(),
            path: &recipient.merkle_path(i).unwrap(),
        };
        seat.release_presented(policy, &gate, auth, claim, SLOT, to, &mut rng)
    };
    let refused =
        |r: AuthmeshRefusal| Err::<(), GateReleaseError>(GateReleaseError::Authmesh(r));
    let none = ClaimEvidence::default();

    let proof = m.prove(&mut payee, payee_id, settle_leaf, &none, &tree.eph_root);
    let good = m.claim(&mut payee, proof.clone(), none.clone(), &tree.eph_root);
    // The presentation states the payer's root capability, the leaf holder and the leaf's
    // caveats; the intermediate holder is not in it.
    assert_eq!(proof.statement.root_digest, root.digest50());
    assert_eq!(proof.statement.leaf_holder, payee.party_id());
    assert_eq!(
        (proof.statement.budget, proof.statement.ops_mask),
        (500, OPS)
    );
    assert!(!proof
        .to_wire_bytes()
        .windows(32)
        .any(|w| w == mid.party_id().as_slice()));

    // Each of these is refused by a seat, and none of them uses up its query.
    // The auditor shows a proof of the payee's leaf: the leaf is not the auditor's.
    let not_held = m.prove(&mut payee, auditor_id, settle_leaf, &none, &tree.eph_root);
    let by_auditor = m.claim(&mut auditor, not_held, none.clone(), &tree.eph_root);
    assert_eq!(
        extract(&now, &auth, &seats[0], &by_auditor, &tree).map(|_| ()),
        refused(AuthmeshRefusal::Auth(AuthFailure::BadAuthorityProof))
    );
    // The payee's tag is for another recipient's keys.
    let retagged = m.claim(&mut payee, proof.clone(), none.clone(), &other.eph_root);
    assert_eq!(
        extract(&now, &auth, &seats[0], &retagged, &tree).map(|_| ()),
        refused(AuthmeshRefusal::Auth(AuthFailure::BadCallTag))
    );
    // Tag and request agree, and the proof was made over the other request's message.
    assert_eq!(
        extract(&now, &auth, &seats[0], &retagged, &other).map(|_| ()),
        refused(AuthmeshRefusal::Auth(AuthFailure::BadAuthorityProof))
    );
    // A leaf without the settle operation verifies and does not satisfy the gate.
    let expire_only = m.prove(&mut payee, payee_id, expire_leaf, &none, &tree.eph_root);
    let no_settle = m.claim(&mut payee, expire_only, none.clone(), &tree.eph_root);
    assert_eq!(
        extract(&now, &auth, &seats[0], &no_settle, &tree).map(|_| ()),
        refused(AuthmeshRefusal::PolicyNotSatisfied)
    );
    // A folded grant carries no third-party caveat, so a discharge presented beside it is one
    // the claim does not use, and the gate does not admit the claim.
    let token = DischargeToken {
        verifier: auditor_id,
        caveat_id: 4,
        subject: payee_id,
        target_scope: scope,
        discharge_nonce: 1,
        call_bind: None,
        expiry_era: EXPIRY,
    };
    let notary_tag = ZkCapFoldAuthenticator::tag(
        &mut auditor,
        &dregg_authmesh::host_bound_message(&HOST, &discharge_message(&token)),
    )
    .unwrap();
    let discharged = ClaimEvidence {
        amplifier: None,
        discharges: vec![SignedDischarge {
            token,
            tag: notary_tag,
            transcript: None,
        }],
    };
    let with_discharge = m.prove(&mut payee, payee_id, settle_leaf, &discharged, &tree.eph_root);
    let unused = m.claim(&mut payee, with_discharge, discharged, &tree.eph_root);
    assert_eq!(
        extract(&now, &auth, &seats[0], &unused, &tree).map(|_| ()),
        refused(AuthmeshRefusal::PolicyNotSatisfied)
    );
    // Past the leaf's expiry era, and at a seat without a clock.
    let later = SeatPolicy::at_era(EXPIRY + 1);
    assert_eq!(
        extract(&later, &auth, &seats[0], &good, &tree).map(|_| ()),
        refused(AuthmeshRefusal::Auth(AuthFailure::GrantExpired))
    );
    let unclocked = SeatPolicy::default();
    assert_eq!(
        extract(&unclocked, &auth, &seats[0], &good, &tree).map(|_| ()),
        refused(AuthmeshRefusal::NoEra)
    );
    // A seat whose authenticator does not hold the payer's key at the gate's root index.
    let mut unpinned = ZkCapFoldAuthenticator::new(m.registry.root()).unwrap();
    unpinned.enroll(payee.verifier_key()).unwrap();
    assert_eq!(
        extract(&now, &unpinned, &seats[0], &good, &tree).map(|_| ()),
        refused(AuthmeshRefusal::RootKeyNotPinned)
    );
    // A seat with a predicate hook releases only through witnesses the hook sees.
    let hooked = SeatPolicy {
        predicate_verifier: Some(Arc::new(|_, _| true)),
        ..now.clone()
    };
    assert_eq!(
        extract(&hooked, &auth, &seats[0], &good, &tree).map(|_| ()),
        refused(AuthmeshRefusal::HookNotConsulted)
    );

    let releases = [0, 2].map(|i| {
        let sealed = extract(&now, &auth, &seats[i], &good, &tree).unwrap();
        sealed.open(&slot, tree.decapsulation_key(i).unwrap()).unwrap()
    });
    assert_eq!(
        extract(&now, &auth, &seats[0], &good, &tree).map(|_| ()),
        Err(GateReleaseError::ReplayOrDuplicateQuery)
    );
    assert_eq!(slot.open(&ct, &releases).unwrap(), b"settle tick 350 for the payer");

    // The intermediate holder revokes the payee's grant and the seats move to the new registry
    // root: the proof made against the old root no longer releases, and no new one can be made.
    let mut m = m;
    let slot = m.registry.slot_of(&settle_leaf).unwrap();
    let signature = m.registry.sign_revoke(&mut mid, slot).unwrap();
    m.registry
        .revoke(slot, &mid.verifier_key(), &signature)
        .unwrap();
    auth.set_registry_root(m.registry.root());
    assert_eq!(
        extract(&now, &auth, &seats[1], &good, &tree).map(|_| ()),
        refused(AuthmeshRefusal::Auth(AuthFailure::BadAuthorityProof))
    );
    let chain = CapChain {
        root,
        hops: vec![hop, settle_leaf],
    };
    assert!(m.circuit.witness(&chain, &m.registry).is_err());
}
