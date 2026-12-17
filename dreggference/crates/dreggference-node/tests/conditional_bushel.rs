//! Cold test of a real encrypted projection as a native Bushel observation.
//! The approved conditional_replay binary checks arithmetic and both signatures.
//! Bushel verifies the ML-DSA evidence and consumes an owner-approved resume.
//! The fixture does not issue a voucher or grant the host decryption authority.
use dreggference_wire::{pq_receipt::PqAttestation, receipt::WorkerStreamReceiptBody as Body};
use dsig_binfield::BinZkProfile;
use panzk_zkvm::{
    agent_continuation::{
        resume_message, AgentPendingForm, ToolCallSpec, ToolEvidence, UmemBoundary,
    },
    bushel_host::{
        agent_open_message, table_digest, AnchorView, BushelHost, CallAuthority, CallEvidence,
        CertGrade, Digest50, FloorChecker, HostOp, MacKeyring, MetaState, OrderingDomain,
        SignedCall, META_BUSHEL_ID,
    },
    co_receipt::HolePredicate,
    prefix_umem::BitPrefix,
};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{env, fs, path::Path, process::Command};

const CLASS: u64 = 9;
const OWNER: u64 = 101;
const ADMIN: u64 = 1;

#[derive(Clone)]
struct Fixture;
impl FloorChecker for Fixture {
    fn check(&self, vk: &Digest50, floor: &Digest50, cert: &[u8]) -> bool {
        *vk == table_digest(&[]) && *floor == [3; 50] && cert == floor
    }
}
type Host = BushelHost<MacKeyring, Fixture>;

fn base() -> (Host, MacKeyring, MetaState) {
    let mut keys = MacKeyring::new();
    for actor in [ADMIN, OWNER] {
        keys.enroll(actor, [actor as u8; 32]);
    }
    let meta = MetaState {
        vk: table_digest(&[]),
        floor_spec: [3; 50],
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
    let mut host = Host::new(
        keys.clone(),
        Fixture,
        meta.clone(),
        AnchorView {
            root_era: 1,
            now_era: 1,
        },
    )
    .with_zk_profile(BinZkProfile::Everyday80);
    assert!(host.bind_pay_vaults(*host.host_id()));
    (host, keys, meta)
}

fn json(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

fn bytes<const N: usize>(value: &Value) -> [u8; N] {
    let text = value.as_str().unwrap();
    assert_eq!(text.len(), 2 * N);
    assert!(text.is_ascii());
    std::array::from_fn(|i| u8::from_str_radix(&text[2 * i..2 * i + 2], 16).unwrap())
}

fn hash(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    for part in parts {
        h.update(part);
    }
    h.finalize().into()
}

fn signed(path: &Path) -> (Body, PqAttestation) {
    // WorkerStreamReceipt = canonical court body, Ed448 signature, full PQ attestation.
    let wire = bytes::<{ Body::LEN + 114 + PqAttestation::LEN }>(&json(path)["receipt_wire_hex"]);
    let body = Body::decode(&wire[..Body::LEN]).unwrap();
    let pq = PqAttestation::read(&wire[Body::LEN + 114..]).unwrap();
    assert!(pq.verify(&body.digest(hash)));
    (body, pq)
}

fn evidence(body: Body, pq: PqAttestation) -> ToolEvidence {
    ToolEvidence::ModelReceipt {
        body: Box::new(body),
        attestation: Box::new(pq),
    }
}

fn park(dir: &Path, capture: &Path) {
    let (mut host, keys, meta) = base();
    let mut register = SignedCall {
        caller: ADMIN,
        root: ADMIN,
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
    register.tag = keys
        .tag(ADMIN, &host.signing_message(&register.message()))
        .unwrap();
    assert!(host
        .register_bushel(&register)
        .unwrap()
        .accepted()
        .is_some());
    let pre = UmemBoundary::genesis([5; 50]);
    let tag = keys
        .tag(
            OWNER,
            &host.signing_message(&agent_open_message(OWNER, CLASS, 1, &pre)),
        )
        .unwrap();
    host.open_agent_instance(OWNER, CLASS, 1, pre.clone(), &tag)
        .unwrap();

    // Suspend from the request and the independently supplied test pins
    // before opening either response. query_root occupies QAUTH bytes 40..72.
    let request = capture.join("request.json");
    let pins = capture.join("pins.json");
    let p = json(&pins);
    let query = bytes::<291>(&json(&request)["qauth_wire_hex"]);
    let request_id = bytes::<32>(&p["request_sha256"]);
    assert_eq!(p["seq"], 24);
    let form = AgentPendingForm {
        owner: OWNER,
        bushel_id: CLASS,
        instance_id: 1,
        pre_boundary: pre.clone(),
        tool_use_id: request_id.to_vec(),
        spec: ToolCallSpec::ModelReceipt {
            channel: bytes(&p["channel"]),
            model_id: p["model_id"].as_u64().unwrap(),
            seq: 24,
            query_root: query[40..72].try_into().unwrap(),
            mldsa44_pk_hash: bytes(&p["mldsa44_pin"]),
        },
        result_cell: BitPrefix::from_bits([true, false, true]),
        membrane_vk: None,
        hole_predicate: HolePredicate::default(),
        bounds: None,
        expiry_era: Some(5),
        parent: None,
        profile: host.zk_profile(),
        mode: host.zk_pcs_mode(),
    };
    let tag = keys
        .tag(OWNER, &host.signing_message(&form.digest()))
        .unwrap();
    let id = host.suspend_agent_turn(&form, &tag).unwrap();
    let pending = host.export_checkpoint().unwrap().0;
    let (old, old_sig) = signed(&capture.join("receipt-23.json"));
    assert_eq!(old.seq, 23);
    assert!(host
        .park_agent_reply(CLASS, 1, &id, &evidence(old, old_sig))
        .is_err());
    let reply = capture.join("receipt.json");
    let (body, pq) = signed(&reply);
    let mut changed = body;
    changed.y_root[0] ^= 1;
    assert!(host
        .park_agent_reply(CLASS, 1, &id, &evidence(changed, pq.clone()))
        .is_err());
    assert_eq!(host.export_checkpoint().unwrap().0, pending);

    let replay = |response: &Path| {
        Command::new(env::var_os("DWW_R1_VERIFIER").expect("approved conditional_replay path"))
            .arg("verify")
            .arg(&request)
            .arg(response)
            .arg(&pins)
            .arg(env::var_os("DREGG_BONSAI_2B_GGUF").expect("pinned GGUF path"))
            .output()
            .unwrap()
    };
    // The very same authentic receipt can be accompanied by the wrong
    // ciphertext. The signer check alone would see identical evidence.
    let mut corrupt = json(&reply);
    let mut hex = corrupt["response_wire_hex"].as_str().unwrap().to_owned();
    let last = hex.pop().unwrap();
    hex.push(if last == '0' { '1' } else { '0' });
    corrupt["response_wire_hex"] = Value::String(hex);
    let wrong = dir.join("wrong.json");
    fs::write(&wrong, serde_json::to_vec(&corrupt).unwrap()).unwrap();
    assert!(!replay(&wrong).status.success());
    fs::remove_file(wrong).unwrap();
    assert_eq!(host.export_checkpoint().unwrap().0, pending);
    let out = replay(&reply);
    assert!(out.status.success(), "native replay refused");
    let checked: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(checked["valid"], true);
    assert_eq!(checked["seq"], 24);
    assert_eq!(checked["matrix"], 23);
    assert_eq!(bytes::<32>(&checked["request_sha256"]), request_id);
    assert_eq!(bytes::<32>(&checked["receipt_digest"]), body.digest(hash));
    let verified = evidence(body, pq);
    host.park_agent_reply(CLASS, 1, &id, &verified).unwrap();
    assert_eq!(host.agent_boundary(CLASS, 1), Some(&pre));
    let resume = keys
        .tag(
            OWNER,
            &host.signing_message(&resume_message(&form, &verified, None)),
        )
        .unwrap();
    let (image, pin) = host.export_checkpoint().unwrap();
    fs::write(dir.join("pending"), pending).unwrap();
    fs::write(dir.join("image"), &image).unwrap();
    fs::write(dir.join("id"), id).unwrap();
    fs::write(dir.join("resume"), resume).unwrap();
    fs::write(dir.join("pin"), pin).unwrap();
    eprintln!(
        "R1 24 replayed and parked in {} B, prior receipt and changed root refused",
        image.len()
    );
}

fn finish(dir: &Path) {
    let (base, _, _) = base();
    let pin: Digest50 = fs::read(dir.join("pin")).unwrap().try_into().unwrap();
    let id: Digest50 = fs::read(dir.join("id")).unwrap().try_into().unwrap();
    let tag = fs::read(dir.join("resume")).unwrap();
    let stale = fs::read(dir.join("pending")).unwrap();
    assert!(Host::restore_checkpoint(&base, &stale, &pin).is_err());
    let image = fs::read(dir.join("image")).unwrap();
    let mut host = Host::restore_checkpoint(&base, &image, &pin).unwrap();
    let form = host.agent_pending_hole(CLASS, 1, &id).unwrap();
    let reply = host.agent_parked_reply(CLASS, 1, &id).unwrap();
    let post = form
        .pre_boundary
        .write(&form.result_cell, &form.spec, &reply.output_digest())
        .unwrap();
    assert!(host.resume_parked_agent(CLASS, 1, &id, None, &[]).is_err());
    let result = host.resume_parked_agent(CLASS, 1, &id, None, &tag).unwrap();
    assert!(result.accepted().unwrap().deltas.is_empty());
    assert_eq!(host.agent_boundary(CLASS, 1), Some(&post));
    let (bytes, next) = host.export_checkpoint().unwrap();
    let mut fresh = Host::restore_checkpoint(&base, &bytes, &next).unwrap();
    assert!(fresh
        .resume_parked_agent(CLASS, 1, &id, None, &tag)
        .is_err());
    assert_eq!(fresh.agent_boundary(CLASS, 1), Some(&post));
    eprintln!(
        "cold result committed once, no debit, {} B after delivery",
        bytes.len()
    );
}

#[test]
#[ignore = "requires private R1 capture 24, pinned 2B and approved native verifier"]
fn r1_bushel() {
    const ROOT: &str = "DWW_R1_BUSHEL_CHILD";
    if let Some(path) = env::var_os(ROOT) {
        if let Some(capture) = env::var_os("DWW_R1_CAPTURE") {
            park(Path::new(&path), Path::new(&capture));
            std::process::exit(72);
        }
        finish(Path::new(&path));
        std::process::exit(73);
    }
    let dir = tempfile::tempdir().unwrap();
    for code in [72, 73] {
        let mut child = Command::new(env::current_exe().unwrap());
        child
            .args(["--ignored", "--exact", "r1_bushel", "--nocapture"])
            .env(ROOT, dir.path());
        if code == 73 {
            for key in ["DWW_R1_CAPTURE", "DWW_R1_VERIFIER", "DREGG_BONSAI_2B_GGUF"] {
                child.env_remove(key);
            }
        }
        assert_eq!(child.status().unwrap().code(), Some(code));
    }
}
