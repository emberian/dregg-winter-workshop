//! A scoped refund authorization survives a Bushel restart, independent
//! Authmesh delivery and a second restart with the answer parked.
//! The charge is an agent asset delta. No external payment API is contacted.
//!
//! Standalone runs use local issuer attestations, fresh keys, a real
//! redaction proof and real signed Bushel transitions. The paid integration
//! additionally uses a previously completed local compact withdrawal:
//!
//!     export DSIG_THREADS=2 RAYON_NUM_THREADS=2
//!     export MARKET_NODE="$PWD/target/debug/market-node"
//!     export DREGG_NETWORK_RUN=/private/path/to/completed/run
//!     export DREGG_INFERENCE_PROFILE=signed-replay
//!     export DREGG_FUNDED_PIN=... DREGG_CONFIRMED_TICKS=...
//!     cargo test --locked -j2 -p dreggference-sdk --test calltree -- \
//!       --ignored daemon::checked_purchase_reaches_the_observer --nocapture
//!
//! Keep the pin and accepted tick count independently. Use the original
//! inference profile, wallet and auction tier when rechecking the bill.
//! No operator, model, live transfer or external webhook is required.
#[path = "calltree/courier.rs"]
mod courier;
#[path = "calltree/daemon.rs"]
mod daemon;
#[path = "calltree/producer.rs"]
mod producer;
#[path = "calltree/roles.rs"]
mod roles;

use dreggference_sdk::dreggfi_router::draw_os_bytes;
use dreggference_wire::{mldsa44::MLDSA44_PK_LEN, receipt::sha256};
use dsig_binfield::BinZkProfile;
use dsig_calltree::{policy, ActionKind, PublicAction, TranscriptSigner, TrustedPins};
use dsig_slab::zk::ZkPcsMode;
use panzk_zkvm::{
    agent_continuation::{
        resume_message, ActionBounds, AgentPendingForm, CallTreeSpec, ResumeAction, ToolCallSpec,
        ToolEvidence, UmemBoundary,
    },
    bushel_host::{
        agent_open_message, cap_turn_message, table_digest, AnchorView, AssetDelta, AuthGrant,
        BushelHost, CapTable, CapTurn, CertGrade, Digest50, FloorChecker, GrantScope, MetaState,
        OrderingDomain, META_BUSHEL_ID,
    },
    co_receipt::HolePredicate,
    prefix_umem::BitPrefix,
    residual_membrane::{
        canonical_vault_caveat_spec, capture_membrane, prove_membrane_fill_with_mode,
    },
    spined::{Mldsa44Keyring, MLDSA44_AUTH_CONTEXT},
};
use qsag_cred::{ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic, MlDsaLevel, MlDsaSigningKey};

const ADMIN: u64 = 1;
const AGENT: u64 = 7;
const ERA: u64 = 20;
const PROFILE: BinZkProfile = BinZkProfile::Everyday80;
const MODE: ZkPcsMode = ZkPcsMode::Uniform;
const INSTANCE: u64 = 17;
const ASSET: u64 = 0xA55E_0001;
const LIMIT: u64 = 12;
const AMOUNT: u64 = 3;
const TARGET: (u64, u64) = (ASSET, 1);
type PublicKey = [u8; MLDSA44_PK_LEN];

fn calltree_spec(
    signer: &TranscriptSigner,
    recipient: Vec<u8>,
) -> (ToolCallSpec, PublicAction, Vec<u8>) {
    let manifest = policy::encode_manifest(LIMIT, &[ActionKind::Refund]);
    let pins = TrustedPins::lean_emitted(policy::manifest_digest(&manifest));
    let action = PublicAction {
        kind: ActionKind::Refund,
        amount: AMOUNT,
        recipient,
        charge: dsig_calltree::calltree::hex(&draw_os_bytes::<16>().unwrap()),
    };
    let spec = CallTreeSpec::new(pins, signer.public_key(), action.clone()).unwrap();
    (ToolCallSpec::CallTree(Box::new(spec)), action, manifest)
}

// The agent occupies an instance of the genesis class. No new classes
// or upgrades are admitted by this host.
#[derive(Clone)]
struct ClosedFloor;
impl FloorChecker for ClosedFloor {
    fn check(&self, _: &Digest50, _: &Digest50, _: &[u8]) -> bool {
        false
    }
}
type Host = BushelHost<Mldsa44Keyring, ClosedFloor>;

fn key() -> (PublicKey, MlDsaSigningKey) {
    let (pk, sk) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &draw_os_bytes::<32>().unwrap());
    (pk.try_into().unwrap(), sk)
}

fn tag(host: &Host, sk: &MlDsaSigningKey, message: &Digest50) -> Vec<u8> {
    ml_dsa_sign_deterministic(sk, &host.signing_message(message), MLDSA44_AUTH_CONTEXT).unwrap()
}

fn base(admin: PublicKey, agent: PublicKey, domain: [u8; 32]) -> Host {
    let mut ring = Mldsa44Keyring::new();
    ring.enroll(ADMIN, admin);
    ring.enroll(AGENT, agent);
    let genesis = MetaState {
        vk: table_digest(&[]),
        floor_spec: [0; 50],
        controller: ADMIN,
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
        ring,
        ClosedFloor,
        genesis,
        AnchorView {
            root_era: ERA,
            now_era: ERA,
        },
    )
    .with_host_id(domain)
    .with_zk_profile(PROFILE)
    .with_zk_pcs_mode(MODE);
    assert!(host.bind_pay_vaults(domain));
    host
}

fn endow(host: &mut Host, issuer: &MlDsaSigningKey) {
    let grant = AuthGrant {
        root: ADMIN,
        holder: ADMIN,
        scope: GrantScope::Object(TARGET.0, TARGET.1),
        ops_mask: 1,
        offset: 0,
        cap: LIMIT,
        expiry_era: ERA + 1,
        caveats: vec![],
    };
    let route = AuthGrant {
        holder: ADMIN,
        ops_mask: 0,
        cap: 0,
        ..AuthGrant::own(AGENT)
    };
    assert!(host.install_cap_genesis(
        CapTable::genesis(&[(ADMIN, 0, grant.clone()), (ADMIN, 1, route)]).unwrap()
    ));
    let turn = CapTurn::Delegate {
        cap_slot: 0,
        via_slot: 1,
        child: AuthGrant {
            holder: AGENT,
            cap: AMOUNT,
            ..grant
        },
        dst_slot: 0,
    };
    let signature = tag(host, issuer, &cap_turn_message(ADMIN, 0, &turn));
    host.cap_turn_logged(ADMIN, 0, &turn, &signature).unwrap();
}

#[test]
fn refund_crosses_role_delivery_and_cold_resume() {
    let (admin_pk, admin) = key();
    let (agent_pk, agent) = key();
    let domain = draw_os_bytes().unwrap();
    let fresh = || base(admin_pk, agent_pk, domain);
    let restart = |host: Host| {
        let (image, pin) = host.export_checkpoint().unwrap();
        drop(host);
        Host::restore_checkpoint(&fresh(), &image, &pin).unwrap()
    };
    let mut host = fresh();
    endow(&mut host, &admin);
    drop(admin);
    let roles = roles::Roles::new(sha256(&[&agent_pk]));
    let mut signer = TranscriptSigner::new(draw_os_bytes().unwrap());
    let (spec, action, manifest) = calltree_spec(&signer, roles.role());
    let (tables, rules) = canonical_vault_caveat_spec();
    // The pinned vault membrane computes the tier-two charge for one unit.
    let membrane = capture_membrane(
        &tables,
        &rules,
        &[0, 3, 100],
        &[1000, 2],
        std::array::from_fn(|_| u64::from_le_bytes(draw_os_bytes().unwrap())),
    )
    .unwrap();
    let genesis = UmemBoundary::genesis(membrane.c_membrane);
    let opening = agent_open_message(AGENT, META_BUSHEL_ID, INSTANCE, &genesis);
    host.open_agent_instance(
        AGENT,
        META_BUSHEL_ID,
        INSTANCE,
        genesis.clone(),
        &tag(&host, &agent, &opening),
    )
    .unwrap();
    let form = AgentPendingForm {
        owner: AGENT,
        bushel_id: META_BUSHEL_ID,
        instance_id: INSTANCE,
        pre_boundary: genesis.clone(),
        tool_use_id: action.charge.clone(),
        spec,
        result_cell: BitPrefix::from_bits([true, false, true]),
        membrane_vk: Some(membrane.vk_residual.clone()),
        hole_predicate: HolePredicate {
            require_accept_word: 1,
            max_secondary_output: Some(LIMIT),
            port_amount_hole_idx: None,
        },
        bounds: Some(ActionBounds {
            cap_slot: 0,
            target: TARGET,
            op_bit: 0,
            asset: ASSET,
            max_spend: LIMIT,
        }),
        expiry_era: Some(ERA + 1),
        parent: None,
        profile: PROFILE,
        mode: MODE,
    };
    let encoded = form.to_wire_bytes().unwrap();
    let pending = AgentPendingForm::from_wire_bytes(&encoded).unwrap();
    assert_eq!(pending, form);
    let hole = host
        .suspend_agent_turn(&pending, &tag(&host, &agent, &form.digest()))
        .unwrap();
    let mut host = restart(host);
    let frozen = host
        .agent_pending_hole(META_BUSHEL_ID, INSTANCE, &hole)
        .unwrap()
        .clone();
    assert_eq!(frozen.digest(), hole);
    let bytes = producer::issue(&mut signer, &hole, &action, &manifest);
    drop(signer);
    let evidence = ToolEvidence::CallTree(roles.deliver(&frozen, &bytes));
    drop(roles);
    let wire = evidence.to_wire_bytes().unwrap();
    let delivered = ToolEvidence::from_wire_bytes(&wire).unwrap();
    assert!(delivered == evidence);
    let output = host
        .park_agent_reply(META_BUSHEL_ID, INSTANCE, &hole, &delivered)
        .unwrap();
    assert_eq!(
        host.agent_boundary(META_BUSHEL_ID, INSTANCE),
        Some(&genesis)
    );
    let mut host = restart(host);
    let parked = host
        .agent_parked_reply(META_BUSHEL_ID, INSTANCE, &hole)
        .unwrap();
    assert_eq!(parked.output_digest(), output);
    let (fill_stmt, fill_proof) = prove_membrane_fill_with_mode(
        &membrane,
        &[1, 0, 0],
        PROFILE,
        MODE,
        draw_os_bytes().unwrap(),
    )
    .unwrap();
    assert_eq!(fill_stmt.outputs, vec![1, action.amount]);
    let fill = ResumeAction {
        fill_stmt,
        fill_proof,
        cap_handoff: None,
    };
    let signature = tag(&host, &agent, &resume_message(&frozen, parked, Some(&fill)));
    let accepted = host
        .resume_parked_agent(META_BUSHEL_ID, INSTANCE, &hole, Some(fill), &signature)
        .unwrap();
    let receipt = accepted.accepted().unwrap();
    let post = genesis
        .write(&frozen.result_cell, &frozen.spec, &output)
        .unwrap()
        .debited(action.amount)
        .unwrap();
    assert_eq!(receipt.nullifier, genesis.root());
    assert_eq!(receipt.next_commit, post.root());
    assert_eq!(
        receipt.deltas,
        vec![AssetDelta {
            asset: ASSET,
            delta: 0u64.wrapping_sub(action.amount)
        }]
    );
    let log = host.log_head();
    let host = restart(host);
    assert_eq!(host.agent_boundary(META_BUSHEL_ID, INSTANCE), Some(&post));
    assert_eq!(host.agent_pending(META_BUSHEL_ID, INSTANCE), None);
    assert_eq!(host.log_head(), log);
    assert!(host.verify_log());
    eprintln!(
        "{} B receipt, {} B form, {} B evidence, {} asset units debited",
        bytes.len(),
        encoded.len(),
        wire.len(),
        post.spent
    );
}
