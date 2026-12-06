//! Ed448 broker receipts in the real admission and audit flow: the broker
//! signs every `audit.log` record, `Begin` as an agent admission, under the
//! identity it publishes in `status`.

mod common;

use common::*;
use dregg_id::node::{NodeDescriptor, OperatorId};
use keygate_broker::{Broker, BrokerOptions};
use keygate_core::audit::verify_receipts;
use keygate_core::config::Config;
use keygate_core::receipt::{agent_subject, BrokerEd448Receipt, ReceiptKind};
use keygate_core::Namespace;

const S: Namespace = Namespace::Service;

fn records(state: &std::path::Path) -> Vec<serde_json::Value> {
    std::fs::read_to_string(state.join("audit.log"))
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect()
}

fn receipt_of(record: &serde_json::Value) -> BrokerEd448Receipt {
    BrokerEd448Receipt::from_hex(record["receipt"].as_str().expect("record is signed")).unwrap()
}

/// #tooth: a forwarded call leaves an admission receipt for its `Begin`
/// (bound to the seat and the agent's uid) chained before the outcome's
/// audit receipt; every record verifies under the descriptor `status`
/// publishes; a restart keeps the identity and continues the chain.
#[tokio::test]
async fn tooth_broker_signs_admission_and_audit_receipts() {
    let up = Upstream::start(|_| Reply::ok("{}")).await;
    let rig = Rig::new(&config(&up.origin));
    let token = rig.token("seat-a");

    let desc = rig.broker.receipt_descriptor();
    desc.verify_descriptor().unwrap();
    assert_eq!(
        desc.operator_id,
        OperatorId::derive(&desc.ed448_pk, &desc.pq_root)
    );
    let published = hex::decode(rig.broker.status().receipt_descriptor).unwrap();
    let published: [u8; NodeDescriptor::WIRE_LEN] = published.try_into().unwrap();
    assert_eq!(NodeDescriptor::from_bytes(&published).unwrap(), desc);

    let reply = rig
        .forward(S, call(&token, "api", "POST", "/repos/o/r/issues", b"{}"))
        .await
        .unwrap();
    assert_eq!(up.hits(), 1);

    let log = std::fs::read(rig.state().join("audit.log")).unwrap();
    let summary = verify_receipts(&log, &desc).unwrap();
    assert_eq!(summary.unsigned_prefix, 0, "every record is signed");
    assert_eq!(summary.admissions, 1);

    let recs = records(rig.state());
    let begin = recs
        .iter()
        .find(|r| r["event"] == "begin")
        .expect("Begin was audited");
    assert_eq!(begin["ticket"], reply.ticket.to_string());
    let admission = receipt_of(begin);
    assert_eq!(admission.body.kind, ReceiptKind::Admission);
    assert_eq!(admission.body.operator_id, desc.operator_id);
    assert_eq!(
        admission.body.agent,
        agent_subject(&[b"seat", b"seat-a", &AGENT.uid.unwrap().to_le_bytes()])
    );
    admission.verify(&desc).unwrap();
    let end = recs.iter().find(|r| r["event"] == "end").unwrap();
    let outcome = receipt_of(end);
    assert_eq!(outcome.body.kind, ReceiptKind::Audit);
    assert_eq!(
        outcome.body.agent,
        agent_subject(&[b"ticket", reply.ticket.to_string().as_bytes()])
    );
    assert!(admission.body.seq < outcome.body.seq);
    // Operator `set`s before the call are signed audit records too.
    assert_eq!(receipt_of(&recs[0]).body.kind, ReceiptKind::Audit);
    assert_eq!(receipt_of(&recs[0]).body.seq, 0);

    let head = summary.head.unwrap();
    let rig = rig.reopen(BrokerOptions::default());
    assert_eq!(rig.broker.receipt_descriptor(), desc, "identity is stable");
    rig.forward(
        S,
        call(&token, "api", "POST", "/repos/o/r/issues", b"{\"n\":2}"),
    )
    .await
    .unwrap();
    let log = std::fs::read(rig.state().join("audit.log")).unwrap();
    let after = verify_receipts(&log, &desc).unwrap();
    assert_eq!(after.admissions, 2);
    assert!(after.head.unwrap().body.seq > head.body.seq);
}

/// #tooth: a broker refuses to boot on an `audit.log` whose receipt chain
/// was altered, and another state directory's broker is another operator
/// whose descriptor does not verify this log.
#[tokio::test]
async fn tooth_tampered_receipt_chain_refuses_boot_and_other_brokers_do_not_verify() {
    let up = Upstream::start(|_| Reply::ok("{}")).await;
    let rig = Rig::new(&config(&up.origin));
    let token = rig.token("seat-a");
    rig.forward(S, call(&token, "api", "POST", "/repos/o/r/issues", b"{}"))
        .await
        .unwrap();
    let desc = rig.broker.receipt_descriptor();
    let path = rig.state().join("audit.log");
    let good = std::fs::read_to_string(&path).unwrap();

    let other = Rig::new(&config(&up.origin));
    let other_desc = other.broker.receipt_descriptor();
    assert_ne!(other_desc.operator_id, desc.operator_id);
    assert!(verify_receipts(good.as_bytes(), &other_desc).is_err());
    drop(other);

    let state = rig.state().to_owned();
    let Rig { dir, broker, .. } = rig;
    drop(broker);
    let deadline = std::time::Instant::now() + WAIT;
    while keygate_broker::harden::state_is_locked(&state) && std::time::Instant::now() < deadline {
        std::thread::sleep(std::time::Duration::from_millis(2));
    }
    let tampered = good.replacen(r#""seat":"seat-a""#, r#""seat":"seat-b""#, 1);
    assert_ne!(tampered, good);
    std::fs::write(&path, &tampered).unwrap();
    let cfg = Config::parse(&development(&config(&up.origin))).unwrap();
    assert!(Broker::open(&state, cfg, BrokerOptions::default()).is_err());
    assert!(verify_receipts(tampered.as_bytes(), &desc).is_err());

    std::fs::write(&path, &good).unwrap();
    let cfg = Config::parse(&development(&config(&up.origin))).unwrap();
    Broker::open(&state, cfg, BrokerOptions::default()).unwrap();
    drop(dir);
}
