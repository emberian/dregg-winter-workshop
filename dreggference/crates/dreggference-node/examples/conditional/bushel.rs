//! Bushel installation shared by live and recorded R1 purchases.
//! The workshop's bootstrap pins one empty local class and its layout.
//! The registration floor check does not certify the encrypted arithmetic.
use dreggference_node::receipt_pq::ReceiptPqKey;
use dreggference_wire::mldsa44::MLDSA44_PK_LEN;
use dsig_binfield::BinZkProfile;
use panzk_zkvm::{
    agent_continuation::{ActionBounds, AgentPendingForm, ToolCallSpec, UmemBoundary},
    bushel_host::{
        agent_open_message, table_digest, AnchorView, AuthGrant, BushelHost, CallAuthority,
        CallEvidence, CapTable, CertGrade, Digest50, FloorChecker, GrantScope, HostOp, MetaState,
        OrderingDomain, SignedCall, Target, META_BUSHEL_ID,
    },
    co_receipt::HolePredicate,
    prefix_umem::BitPrefix,
    residual_membrane::{
        canonical_dark_fba_clearing_spec, capture_membrane, CapturedMembrane, MembraneFillStatement,
    },
    spined::{Mldsa44Keyring, MLDSA44_AUTH_CONTEXT},
};

pub(super) const CLASS: u64 = 9;
pub(super) const OWNER: u64 = 101;
pub(super) const CHECKER: u64 = 202;
pub(super) const ASSET: u64 = 0xA55E_0001;
pub(super) const TARGET: Target = Target::index(CLASS, 1);

#[derive(Clone)]
pub(super) struct LocalClass;
impl FloorChecker for LocalClass {
    fn check(&self, vk: &Digest50, floor: &Digest50, cert: &[u8]) -> bool {
        *vk == table_digest(&[]) && *floor == [3; 50] && cert == floor
    }
}
pub(super) type Host = BushelHost<Mldsa44Keyring, LocalClass>;

pub(super) fn installation(
    owner: [u8; MLDSA44_PK_LEN],
    checker: [u8; MLDSA44_PK_LEN],
    domain: [u8; 32],
) -> (Host, MetaState) {
    let mut keys = Mldsa44Keyring::new();
    keys.enroll(OWNER, owner);
    keys.enroll(CHECKER, checker);
    let meta = MetaState {
        vk: table_digest(&[]),
        floor_spec: [3; 50],
        controller: OWNER,
        default_domain: Some(OrderingDomain::LocalPeer),
        min_conservation_grade: CertGrade::ImmediateZk,
        transfer_hook: None,
        method_table: vec![],
        layout: [1; 50],
        layout_epoch: 0,
        ratchet_min_drop: None,
        current_measure: 0,
    };
    let mut host = Host::new(
        keys,
        LocalClass,
        meta.clone(),
        AnchorView {
            root_era: 1,
            now_era: 1,
        },
    )
    .with_zk_profile(BinZkProfile::Everyday80)
    .with_host_id(domain);
    assert!(host.bind_pay_vaults(*host.host_id()));
    (host, meta)
}

pub(super) fn tag(key: &ReceiptPqKey, host: &Host, message: &Digest50) -> Vec<u8> {
    key.sign_message(&host.signing_message(message), MLDSA44_AUTH_CONTEXT)
        .unwrap()
        .to_vec()
}

pub(super) fn holes(price: u64, form: &AgentPendingForm) -> [u64; 10] {
    let ToolCallSpec::ModelReceipt { channel: id, .. } = &form.spec else {
        unreachable!()
    };
    let mut h = [0; 10];
    h[..3].copy_from_slice(&[price, 1, 1]);
    for (dst, chunk) in h[3..].iter_mut().zip(id.chunks_exact(8)) {
        *dst = u64::from_le_bytes(chunk.try_into().unwrap());
    }
    h
}

pub(super) fn statement(form: &AgentPendingForm, price: u64) -> MembraneFillStatement {
    MembraneFillStatement {
        vk_digest: form
            .membrane_vk
            .as_ref()
            .expect("model charge membrane")
            .vk_digest,
        c_membrane: form.pre_boundary.c_membrane,
        counterparty_holes: holes(price, form).to_vec(),
        outputs: vec![1, price],
    }
}

pub(super) fn open_purchase(
    host: &mut Host,
    meta: MetaState,
    owner: &ReceiptPqKey,
    tool_use_id: Vec<u8>,
    model: ToolCallSpec,
) -> (AgentPendingForm, Digest50, CapturedMembrane) {
    let mut register = SignedCall {
        caller: OWNER,
        root: OWNER,
        authority: CallAuthority::Chain(vec![]),
        evidence: CallEvidence::default(),
        bushel_id: META_BUSHEL_ID,
        instance_id: CLASS,
        seq: 0,
        op: HostOp::Register {
            genesis: meta,
            cert: vec![3; 50],
        },
        tag: vec![],
    };
    register.tag = tag(owner, host, &register.message());
    assert!(host
        .register_bushel(&register)
        .unwrap()
        .accepted()
        .is_some());
    let grant = AuthGrant {
        root: 77,
        holder: OWNER,
        scope: GrantScope::Object(7, dregg_authmesh::ObjectName::index(1)),
        ops_mask: 1,
        offset: 0,
        cap: 4,
        expiry_era: 10,
        caveats: vec![],
    };
    assert!(host.install_cap_genesis(CapTable::genesis(&[(OWNER, 0, grant)]).unwrap()));
    let (tables, spec) = canonical_dark_fba_clearing_spec();
    let cap = capture_membrane(&tables, &spec, &[256], &[0, 5], [1, 7, 8, 9]).unwrap();
    let pre = UmemBoundary::genesis(cap.c_membrane);
    let open = tag(owner, host, &agent_open_message(OWNER, CLASS, 1, &pre));
    host.open_agent_instance(OWNER, CLASS, 1, pre.clone(), &open)
        .unwrap();

    let form = AgentPendingForm {
        owner: OWNER,
        bushel_id: CLASS,
        instance_id: 1,
        pre_boundary: pre,
        tool_use_id,
        spec: model,
        result_cell: BitPrefix::from_bits([true, false, true]),
        membrane_vk: Some(cap.vk_residual.clone()),
        hole_predicate: HolePredicate {
            port_amount_hole_idx: None,
            ..Default::default()
        },
        bounds: Some(ActionBounds {
            cap_slot: 0,
            target: Target::index(7, 1),
            op_bit: 0,
            asset: ASSET,
            max_spend: 4,
        }),
        expiry_era: Some(5),
        parent: None,
        profile: host.zk_profile(),
    };
    let suspension = tag(owner, host, &form.digest());
    let id = host.suspend_agent_turn(&form, &suspension).unwrap();

    (form, id, cap)
}
