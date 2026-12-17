//! A real R1 projection crosses a suspended Bushel and consumes one
//! owner-approved charge. Three processes separate approval, verification
//! and exercise. This checks the Bushel meter and journal. A separate
//! settlement system must redeem the resulting asset delta.
use dreggference_node::receipt_pq::ReceiptPqKey;
use dreggference_wire::{pq_receipt::PqAttestation, receipt::WorkerStreamReceiptBody as Body};
use dsig_binfield::BinZkProfile;
use panzk_zkvm::{
    agent_continuation::{
        verify_resume, ActionBounds, AgentPendingForm, ResumeAction, ToolCallSpec, ToolEvidence,
        ToolFill, UmemBoundary,
    },
    bushel_host::{
        agent_open_message, cap_turn_message, table_digest, AnchorView, AssetDelta, AuthGrant,
        BushelHost, CallAuthority, CallEvidence, CapTable, CapTurn, CertGrade, Digest50,
        FloorChecker, GrantScope, HostOp, MetaState, OrderingDomain, SignedCall, META_BUSHEL_ID,
    },
    co_receipt::HolePredicate,
    prefix_umem::BitPrefix,
    residual_membrane::{
        canonical_dark_fba_clearing_spec, capture_membrane, prove_membrane_fill_with_mode,
        MembraneFillProof, MembraneFillStatement,
    },
    spined::{Mldsa44Keyring, MLDSA44_AUTH_CONTEXT},
};
use rand_core::{OsRng, RngCore};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    io::{Read, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

const CLASS: u64 = 9;
const OWNER: u64 = 101;
const CHECKER: u64 = 202;
const ASSET: u64 = 0xA55E_0001;
const PRICE: u64 = 2;
const TARGET: (u64, u64) = (CLASS, 1);
const CHILD: &str = "DWW_R1_CHARGE_CHILD";
const STAGE: &str = "DWW_R1_CHARGE_STAGE";
const TRUSTED: &str = "DWW_R1_CHARGE_TRUSTED";

// The fixture assumes trusted host storage for the verification roots
// and current checkpoint pin. The backup alone cannot authenticate them.
fn trusted() -> PathBuf {
    env::var_os(TRUSTED).unwrap().into()
}

#[derive(Clone)]
struct Fixture;
impl FloorChecker for Fixture {
    fn check(&self, vk: &Digest50, floor: &Digest50, cert: &[u8]) -> bool {
        *vk == table_digest(&[]) && *floor == [3; 50] && cert == floor
    }
}
type Host = BushelHost<Mldsa44Keyring, Fixture>;

fn read<const N: usize>(root: &Path, name: &str) -> [u8; N] {
    fs::read(root.join(name))
        .unwrap()
        .try_into()
        .expect("test record length")
}

fn bytes<const N: usize>(value: &Value) -> [u8; N] {
    let s = value.as_str().unwrap();
    assert_eq!(s.len(), 2 * N);
    std::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
}

fn base() -> (Host, MetaState) {
    let dir = &trusted();
    let mut keys = Mldsa44Keyring::new();
    keys.enroll(OWNER, read(dir, "owner.pk"));
    keys.enroll(CHECKER, read(dir, "checker.pk"));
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
        Fixture,
        meta.clone(),
        AnchorView {
            root_era: 1,
            now_era: 1,
        },
    )
    .with_zk_profile(BinZkProfile::Everyday80)
    .with_host_id(read(dir, "domain"));
    assert!(host.bind_pay_vaults(*host.host_id()));
    (host, meta)
}

fn tag(key: &ReceiptPqKey, host: &Host, message: &Digest50) -> Vec<u8> {
    key.sign_message(&host.signing_message(message), MLDSA44_AUTH_CONTEXT)
        .unwrap()
        .to_vec()
}

fn checkpoint(host: &Host, dir: &Path, name: &str) {
    let (state, pin) = host.export_checkpoint().unwrap();
    fs::write(dir.join(name), &state).unwrap();
    fs::write(trusted().join("tip"), pin).unwrap();
    eprintln!(
        "{name}: {} B, spent {}",
        state.len(),
        host.agent_boundary(CLASS, 1).unwrap().spent
    );
}

fn cold(dir: &Path, name: &str) -> Host {
    let (base, _) = base();
    Host::restore_checkpoint(
        &base,
        &fs::read(dir.join(name)).unwrap(),
        &read(&trusted(), "tip"),
    )
    .unwrap()
}

fn holes(price: u64, form: &AgentPendingForm) -> [u64; 10] {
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

fn action(dir: &Path, form: &AgentPendingForm, price: u64) -> ResumeAction {
    let proof = fs::read(dir.join(format!("proof-{price}"))).unwrap();
    ResumeAction {
        fill_stmt: MembraneFillStatement {
            vk_digest: form.membrane_vk.as_ref().unwrap().vk_digest,
            c_membrane: form.pre_boundary.c_membrane,
            counterparty_holes: holes(price, form).to_vec(),
            outputs: vec![1, price],
        },
        fill_proof: MembraneFillProof::from_wire_bytes(&proof).unwrap(),
        cap_handoff: None,
    }
}

fn approve(dir: &Path) {
    let mut seed = [0; 32];
    OsRng.fill_bytes(&mut seed);
    let owner = ReceiptPqKey::from_xi(&seed);
    fs::write(trusted().join("owner.pk"), owner.pk()).unwrap();
    let (mut host, meta) = base();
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
    register.tag = tag(&owner, &host, &register.message());
    assert!(host
        .register_bushel(&register)
        .unwrap()
        .accepted()
        .is_some());
    let grant = AuthGrant {
        root: 77,
        holder: OWNER,
        scope: GrantScope::Object(7, 1),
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
    let open = tag(&owner, &host, &agent_open_message(OWNER, CLASS, 1, &pre));
    host.open_agent_instance(OWNER, CLASS, 1, pre.clone(), &open)
        .unwrap();
    let pins = fs::read(dir.join("pins.json")).unwrap();
    let p: Value = serde_json::from_slice(&pins).unwrap();
    let input: Value =
        serde_json::from_slice(&fs::read(dir.join("request.json")).unwrap()).unwrap();
    let qauth = bytes::<291>(&input["qauth_wire_hex"]);
    let request = bytes::<32>(&p["request_sha256"]);
    assert_eq!(p["seq"], 24);
    let form = AgentPendingForm {
        owner: OWNER,
        bushel_id: CLASS,
        instance_id: 1,
        pre_boundary: pre,
        tool_use_id: [request.as_slice(), Sha256::digest(&pins).as_slice()].concat(),
        spec: ToolCallSpec::ModelReceipt {
            channel: bytes(&p["channel"]),
            model_id: 1,
            seq: 24,
            query_root: qauth[40..72].try_into().unwrap(),
            mldsa44_pk_hash: bytes(&p["mldsa44_pin"]),
        },
        result_cell: BitPrefix::from_bits([true, false, true]),
        membrane_vk: Some(cap.vk_residual.clone()),
        hole_predicate: HolePredicate {
            port_amount_hole_idx: None,
            ..Default::default()
        },
        bounds: Some(ActionBounds {
            cap_slot: 0,
            target: (7, 1),
            op_bit: 0,
            asset: ASSET,
            max_spend: 4,
        }),
        expiry_era: Some(5),
        parent: None,
        profile: host.zk_profile(),
        mode: host.zk_pcs_mode(),
    };
    let suspension = tag(&owner, &host, &form.digest());
    let id = host.suspend_agent_turn(&form, &suspension).unwrap();
    fs::write(dir.join("id"), id).unwrap();
    // A separate, receipt-only sibling shares this grant. The owner's
    // quote for that cell must not apply to the arithmetic service.
    let prior = fs::read(dir.join("request-23.json")).unwrap();
    let old: Value = serde_json::from_slice(&prior).unwrap();
    let mut sibling = form.clone();
    sibling.result_cell = BitPrefix::from_bits([true, false, false]);
    sibling.tool_use_id = [
        b"receipt only".as_slice(),
        Sha256::digest(&prior).as_slice(),
    ]
    .concat();
    if let ToolCallSpec::ModelReceipt {
        seq, query_root, ..
    } = &mut sibling.spec
    {
        *seq = 23;
        *query_root = bytes::<291>(&old["qauth_wire_hex"])[40..72]
            .try_into()
            .unwrap();
    }
    let sibling_tag = tag(&owner, &host, &sibling.digest());
    let sibling_id = host.suspend_agent_turn(&sibling, &sibling_tag).unwrap();
    fs::write(dir.join("sibling"), sibling_id).unwrap();
    // Independent control branch: the owner can still retire this
    // capability after suspension. Never carry its signing key forward.
    let drop = cap_turn_message(OWNER, 0, &CapTurn::Drop { slot: 0 });
    fs::write(dir.join("drop.tag"), tag(&owner, &host, &drop)).unwrap();
    // Both quotes have genuine proofs and fit the grant. Approve only one.
    for price in [PRICE, PRICE + 1] {
        let (stmt, proof) = prove_membrane_fill_with_mode(
            &cap,
            &holes(price, &form),
            form.profile,
            form.mode,
            [price as u8; 32],
        )
        .unwrap();
        fs::write(dir.join(format!("proof-{price}")), proof.to_wire_bytes()).unwrap();
        assert_eq!(action(dir, &form, price).fill_stmt, stmt);
        if price == PRICE {
            let approval = host
                .model_charge_message(TARGET, &id, CHECKER, &stmt)
                .unwrap();
            fs::write(dir.join("approval"), tag(&owner, &host, &approval)).unwrap();
        } else {
            let sibling_approval = host
                .model_charge_message(TARGET, &sibling_id, CHECKER, &stmt)
                .unwrap();
            fs::write(
                dir.join("sibling.tag"),
                tag(&owner, &host, &sibling_approval),
            )
            .unwrap();
        }
    }
    checkpoint(&host, dir, "suspended");
}

fn check_reply(dir: &Path) {
    let mut seed = [0; 32];
    std::io::stdin().read_exact(&mut seed).unwrap();
    let checker = ReceiptPqKey::from_xi(&seed);
    let mut host = cold(dir, "suspended");
    let id = read(dir, "id");
    let form = host.agent_pending_hole(CLASS, 1, &id).unwrap().clone();
    let capture = env::var_os("DWW_R1_CAPTURE").unwrap();
    // The designated checker, not the departed owner, supplies the
    // original observation time. Freeze the approved fields for replay.
    let original = fs::read(dir.join("pins.json")).unwrap();
    assert_eq!(
        Sha256::digest(&original).as_slice(),
        &form.tool_use_id[32..]
    );
    let mut p: Value = serde_json::from_slice(&original).unwrap();
    assert!(p.get("observed_slot").is_none());
    let observed: Value =
        serde_json::from_slice(&fs::read(Path::new(&capture).join("pins.json")).unwrap()).unwrap();
    p["observed_slot"] = observed["observed_slot"].clone();
    fs::write(dir.join("replay.json"), serde_json::to_vec(&p).unwrap()).unwrap();
    let replay = |reply: &Path| {
        Command::new(env::var_os("DWW_R1_VERIFIER").unwrap())
            .arg("verify")
            .arg(dir.join("request.json"))
            .arg(reply)
            .arg(dir.join("replay.json"))
            .arg(env::var_os("DREGG_BONSAI_2B_GGUF").unwrap())
            .output()
            .unwrap()
    };
    let reply = Path::new(&capture).join("receipt.json");
    assert!(!replay(&Path::new(&capture).join("receipt-23.json"))
        .status
        .success());
    let prior: Value =
        serde_json::from_slice(&fs::read(Path::new(&capture).join("receipt-23.json")).unwrap())
            .unwrap();
    let wire = bytes::<{ Body::LEN + 114 + PqAttestation::LEN }>(&prior["receipt_wire_hex"]);
    let old = ToolEvidence::ModelReceipt {
        body: Box::new(Body::decode(&wire[..Body::LEN]).unwrap()),
        attestation: Box::new(PqAttestation::read(&wire[Body::LEN + 114..]).unwrap()),
    };
    assert!(host.park_agent_reply(CLASS, 1, &id, &old).is_err());
    let sibling = read(dir, "sibling");
    host.park_agent_reply(CLASS, 1, &sibling, &old).unwrap();
    let approval = host
        .model_charge_message(
            TARGET,
            &sibling,
            CHECKER,
            &action(dir, &form, PRICE + 1).fill_stmt,
        )
        .unwrap();
    let message = Host::model_completion_message(&approval, &old).unwrap();
    fs::write(dir.join("sibling.checked"), tag(&checker, &host, &message)).unwrap();
    let verified = replay(&reply);
    assert!(
        verified.status.success(),
        "{}",
        String::from_utf8_lossy(&verified.stderr)
    );
    let report: Value = serde_json::from_slice(&verified.stdout).unwrap();
    assert_eq!(report["valid"], true);
    assert_eq!(
        bytes::<32>(&report["request_sha256"]).as_slice(),
        &form.tool_use_id[..32]
    );
    let receipt: Value = serde_json::from_slice(&fs::read(reply).unwrap()).unwrap();
    let wire = bytes::<{ Body::LEN + 114 + PqAttestation::LEN }>(&receipt["receipt_wire_hex"]);
    let body = Body::decode(&wire[..Body::LEN]).unwrap();
    assert_eq!(
        body.digest(dreggference_wire::receipt::sha256),
        bytes(&report["receipt_digest"])
    );
    let evidence = ToolEvidence::ModelReceipt {
        body: Box::new(body),
        attestation: Box::new(PqAttestation::read(&wire[Body::LEN + 114..]).unwrap()),
    };
    host.park_agent_reply(CLASS, 1, &id, &evidence).unwrap();
    for price in [PRICE, PRICE + 1] {
        let approval = host
            .model_charge_message(TARGET, &id, CHECKER, &action(dir, &form, price).fill_stmt)
            .unwrap();
        let message = Host::model_completion_message(&approval, &evidence).unwrap();
        fs::write(
            dir.join(format!("checker-{price}")),
            tag(&checker, &host, &message),
        )
        .unwrap();
    }
    checkpoint(&host, dir, "parked");
}

fn exercise(dir: &Path) {
    let mut host = cold(dir, "parked");
    let id = read(dir, "id");
    let form = host.agent_pending_hole(CLASS, 1, &id).unwrap().clone();
    let owner = fs::read(dir.join("approval")).unwrap();
    let delivery = fs::read(dir.join(format!("checker-{PRICE}"))).unwrap();
    let other = fs::read(dir.join(format!("checker-{}", PRICE + 1))).unwrap();
    let initial = host.export_checkpoint().unwrap();
    let sibling = read(dir, "sibling");
    let sibling_tag = fs::read(dir.join("sibling.tag")).unwrap();
    let sibling_checked = fs::read(dir.join("sibling.checked")).unwrap();
    let mut competing = cold(dir, "parked");
    competing
        .resume_charged_model(
            TARGET,
            &sibling,
            action(dir, &form, PRICE + 1),
            CHECKER,
            &sibling_tag,
            &sibling_checked,
        )
        .unwrap();
    assert_eq!(competing.agent_boundary(CLASS, 1).unwrap().spent, PRICE + 1);
    let snapshot = competing.export_checkpoint().unwrap();
    let mut competing = Host::restore_checkpoint(&base().0, &snapshot.0, &snapshot.1).unwrap();
    assert!(competing
        .resume_charged_model(
            TARGET,
            &id,
            action(dir, &form, PRICE),
            CHECKER,
            &owner,
            &delivery
        )
        .is_err());
    assert_eq!(competing.export_checkpoint().unwrap(), snapshot);
    assert!(host
        .resume_charged_model(
            TARGET,
            &id,
            action(dir, &form, PRICE + 1),
            CHECKER,
            &sibling_tag,
            &sibling_checked
        )
        .is_err());
    assert_eq!(host.export_checkpoint().unwrap(), initial);
    let evidence = host.agent_parked_reply(CLASS, 1, &id).unwrap().clone();
    // A different price really does pass the inner membrane and
    // capability rules. It is refused by the owner's binding.
    let other_fill = ToolFill {
        evidence: evidence.clone(),
        action: Some(action(dir, &form, PRICE + 1)),
        resume_tag: Vec::new(),
    };
    assert_eq!(
        verify_resume(&form, &other_fill, host.tool_kernels(), host.caps(), 1)
            .unwrap()
            .debit,
        PRICE + 1
    );
    for expired in [false, true] {
        let mut branch = cold(dir, "parked");
        if expired {
            branch.set_anchor(AnchorView {
                root_era: 6,
                now_era: 6,
            });
        } else {
            let drop = fs::read(dir.join("drop.tag")).unwrap();
            branch
                .cap_turn(OWNER, 0, &CapTurn::Drop { slot: 0 }, &drop)
                .unwrap();
        }
        let before = branch.export_checkpoint().unwrap();
        let mut restored = Host::restore_checkpoint(&base().0, &before.0, &before.1).unwrap();
        assert!(restored
            .resume_charged_model(
                TARGET,
                &id,
                action(dir, &form, PRICE),
                CHECKER,
                &owner,
                &delivery
            )
            .is_err());
        assert_eq!(restored.export_checkpoint().unwrap(), before);
    }
    for (price, checker, signature) in [
        (PRICE + 1, CHECKER, other.as_slice()),
        (PRICE, CHECKER, other.as_slice()),
        (PRICE, CHECKER + 1, delivery.as_slice()),
        (PRICE, CHECKER, &[]),
    ] {
        assert!(host
            .resume_charged_model(
                TARGET,
                &id,
                action(dir, &form, price),
                checker,
                &owner,
                signature
            )
            .is_err());
        assert_eq!(host.export_checkpoint().unwrap(), initial);
    }
    let result = host
        .resume_charged_model(
            TARGET,
            &id,
            action(dir, &form, PRICE),
            CHECKER,
            &owner,
            &delivery,
        )
        .unwrap();
    assert_eq!(
        result.accepted().unwrap().deltas,
        vec![AssetDelta {
            asset: ASSET,
            delta: 0u64.wrapping_sub(PRICE)
        }]
    );
    let boundary = host.agent_boundary(CLASS, 1).unwrap();
    let written = form
        .pre_boundary
        .write(&form.result_cell, &form.spec, &evidence.output_digest())
        .unwrap();
    assert_eq!(boundary.spent, PRICE);
    assert_eq!(boundary.store, written.store);
    checkpoint(&host, dir, "committed");
    let mut fresh = cold(dir, "committed");
    assert!(fresh.agent_parked_reply(CLASS, 1, &sibling).is_some());
    assert!(fresh
        .resume_charged_model(
            TARGET,
            &sibling,
            action(dir, &form, PRICE + 1),
            CHECKER,
            &sibling_tag,
            &sibling_checked
        )
        .is_err());
    assert!(fresh
        .resume_charged_model(
            TARGET,
            &id,
            action(dir, &form, PRICE),
            CHECKER,
            &owner,
            &delivery
        )
        .is_err());
    assert_eq!(fresh.agent_boundary(CLASS, 1), Some(boundary));
    assert!(Host::restore_checkpoint(&base().0, &initial.0, &read(&trusted(), "tip")).is_err());
}

#[test]
#[ignore = "requires pinned private R1 capture, model and native verifier"]
fn charged_r1() {
    if let Some(path) = env::var_os(CHILD) {
        let dir = Path::new(&path);
        match env::var(STAGE).unwrap().as_str() {
            "owner" => approve(dir),
            "checker" => check_reply(dir),
            "finish" => exercise(dir),
            _ => panic!("unknown stage"),
        }
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let trust = tempfile::tempdir().unwrap();
    let mut seed = [0; 32];
    let mut domain = [0; 32];
    OsRng.fill_bytes(&mut seed);
    OsRng.fill_bytes(&mut domain);
    fs::write(trust.path().join("domain"), domain).unwrap();
    fs::write(
        trust.path().join("checker.pk"),
        ReceiptPqKey::from_xi(&seed).pk(),
    )
    .unwrap();
    let capture = env::var_os("DWW_R1_CAPTURE").expect("private projection24 capture");
    fs::copy(
        Path::new(&capture).join("request.json"),
        dir.join("request.json"),
    )
    .unwrap();
    fs::copy(
        Path::new(&capture).join("request-23.json"),
        dir.join("request-23.json"),
    )
    .unwrap();
    let mut p: Value =
        serde_json::from_slice(&fs::read(Path::new(&capture).join("pins.json")).unwrap()).unwrap();
    p.as_object_mut().unwrap().remove("observed_slot").unwrap();
    fs::write(dir.join("pins.json"), serde_json::to_vec(&p).unwrap()).unwrap();
    for stage in ["owner", "checker", "finish"] {
        let mut cmd = Command::new(env::current_exe().unwrap());
        cmd.args(["--exact", "charged_r1", "--ignored", "--nocapture"])
            .env(CHILD, dir)
            .env(TRUSTED, trust.path())
            .env(STAGE, stage)
            .stdin(Stdio::piped());
        if stage != "checker" {
            for name in ["DWW_R1_CAPTURE", "DWW_R1_VERIFIER", "DREGG_BONSAI_2B_GGUF"] {
                cmd.env_remove(name);
            }
        }
        let mut child = cmd.spawn().unwrap();
        if stage == "checker" {
            child.stdin.take().unwrap().write_all(&seed).unwrap();
        }
        assert!(child.wait().unwrap().success(), "{stage} failed");
    }
}
