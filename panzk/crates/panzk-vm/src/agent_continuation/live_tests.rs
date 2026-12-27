use crate::bushel_host::{CapTurn, MetaOp, MethodEntry, agent_handler_message, cap_turn_message};

#[test]
fn live_agent_restarts() {
    use std::{fs, process::Command};
    const IMAGE: &str = "PANZK_TEST_LIVE_IMAGE";
    let Some(path) = std::env::var_os(IMAGE) else {
        let path = std::env::temp_dir().join(format!("panzk-live-{}", std::process::id()));
        fs::create_dir(&path).unwrap();
        let file = path.join("image");
        for phase in ["suspend", "upgrade", "finish"] {
            let status = Command::new(std::env::current_exe().unwrap())
                .args([
                    "agent_continuation::tests::live_agent_restarts",
                    "--nocapture",
                ])
                .env(IMAGE, &file)
                .env("PANZK_TEST_PHASE", phase)
                .status()
                .unwrap();
            assert!(status.success(), "{phase}");
            assert!(file.is_file());
            eprintln!(
                "live {phase} checkpoint {} bytes",
                fs::metadata(&file).unwrap().len()
            );
        }
        fs::remove_file(file).unwrap();
        fs::remove_dir(path).unwrap();
        return;
    };
    let phase = std::env::var("PANZK_TEST_PHASE").unwrap();
    let cap = membrane(1000);
    let k = keyring();
    let method = MethodEntry {
        selector: 7,
        circuit: [8; 50],
        confluent: false,
        reads_era: true,
    };
    let mut h = if phase == "suspend" {
        let (mut h, _, genesis) = world(&cap);
        let first = form(
            genesis.framed(&[result_cell()]).unwrap(),
            kernel_spec(),
            b"first",
            Some((&cap, bounds(500))),
        );
        let mut other = form(
            genesis.clone(),
            kernel_spec(),
            b"other",
            Some((&cap, bounds(500))),
        );
        other.result_cell = BitPrefix::from_bits([false, false, true]);
        other.pre_boundary = genesis.framed(&[other.result_cell.clone()]).unwrap();
        let msg = agent_handler_message(&first, &method);
        let id = h
            .suspend_agent_for_method(
                &first,
                &method,
                &tag(&k, &h, AGENT, &msg),
                &tag(&k, &h, ADMIN, &msg),
            )
            .unwrap();
        h.suspend_agent_turn(&other, &tag(&k, &h, AGENT, &other.digest()))
            .unwrap();
        let e = kernel_evidence(&first, 9);
        for _ in 0..2 {
            h.park_agent_reply(AGENT_BUSHEL, 1, &id, &e).unwrap();
        }
        let fill = tagged(&k, &h, &first, e, None);
        assert_eq!(
            what(h.resume_agent_hole(AGENT_BUSHEL, 1, &id, &fill)),
            "pending handler unavailable"
        );
        assert_eq!(h.agent_boundary(AGENT_BUSHEL, 1), Some(&genesis));
        h
    } else {
        let bytes = fs::read(&path).unwrap();
        let h = Host::from_snapshot_bytes(&bare_host(&k).0, &bytes).unwrap();
        assert_eq!(h.snapshot_bytes().unwrap(), bytes);
        h
    };
    if phase == "upgrade" {
        let (_, id, required) = h.missing_agent_handler(AGENT_BUSHEL, &[]).unwrap();
        assert_eq!(required, method);
        let status = h.agent_call_status(AGENT_BUSHEL, 1, &id).unwrap();
        assert_eq!(status.handler, Some(method));
        assert!(!status.handler_available && status.parked_output.is_some());
        assert_eq!(status.grant_headroom, Some(500));
        assert!(
            h.missing_agent_handler(AGENT_BUSHEL, &[method, method])
                .is_some()
        );
        let mut call = SignedCall {
            caller: ADMIN,
            root: ADMIN,
            authority: CallAuthority::Chain(vec![]),
            evidence: CallEvidence::default(),
            bushel_id: META_BUSHEL_ID,
            instance_id: AGENT_BUSHEL,
            seq: 1,
            op: HostOp::Meta(MetaOp::UpgradeVk {
                new_table: vec![method],
                new_layout: [1; 50],
                cert: vec![3; 50],
            }),
            tag: vec![],
        };
        call.tag = tag(&k, &h, ADMIN, &call.message());
        assert!(h.upgrade_bushel_vk(&call).unwrap().accepted().is_some());
        let f = h.agent_pending_hole(AGENT_BUSHEL, 1, &id).unwrap().clone();
        let e = h.agent_parked_reply(AGENT_BUSHEL, 1, &id).unwrap().clone();
        let fill = tagged(&k, &h, &f, e.clone(), Some(action(&cap, 40, 11)));
        h.resume_parked_agent(AGENT_BUSHEL, 1, &id, fill.action, &fill.resume_tag)
            .unwrap();
        let expected = UmemBoundary::genesis(cap.c_membrane)
            .write(&f.result_cell, &f.spec, &e.output_digest())
            .unwrap()
            .debited(120)
            .unwrap();
        assert_eq!(h.agent_boundary(AGENT_BUSHEL, 1), Some(&expected));
        assert_eq!(
            h.agent_pending(AGENT_BUSHEL, 1).unwrap().tool_use_id,
            b"other"
        );
    } else if phase == "finish" {
        let f = h.agent_pending(AGENT_BUSHEL, 1).unwrap().clone();
        let id = f.digest();
        let status = h.agent_call_status(AGENT_BUSHEL, 1, &id).unwrap();
        assert_eq!((status.spent, status.grant_headroom), (120, Some(380)));
        let e = kernel_evidence(&f, 13);
        let before = h.snapshot_bytes().unwrap();
        let large = tagged(&k, &h, &f, e.clone(), Some(action(&cap, 150, 14)));
        assert_eq!(
            what(h.resume_agent_hole(AGENT_BUSHEL, 1, &id, &large)),
            "resume action exceeds the capability"
        );
        assert_eq!(h.snapshot_bytes().unwrap(), before);
        let fill = tagged(&k, &h, &f, e.clone(), Some(action(&cap, 30, 15)));
        let mut dropped = Host::from_snapshot_bytes(&bare_host(&k).0, &before).unwrap();
        let turn = CapTurn::Drop { slot: 0 };
        dropped
            .cap_turn(
                AGENT,
                0,
                &turn,
                &tag(&k, &dropped, AGENT, &cap_turn_message(AGENT, 0, &turn)),
            )
            .unwrap();
        let after = dropped.snapshot_bytes().unwrap();
        let mut dropped = Host::from_snapshot_bytes(&bare_host(&k).0, &after).unwrap();
        assert!(
            dropped
                .resume_agent_hole(AGENT_BUSHEL, 1, &id, &fill)
                .is_err()
        );
        assert_eq!(dropped.snapshot_bytes().unwrap(), after);
        let expected = h
            .agent_boundary(AGENT_BUSHEL, 1)
            .unwrap()
            .write(&f.result_cell, &f.spec, &e.output_digest())
            .unwrap()
            .debited(90)
            .unwrap();
        h.resume_agent_hole(AGENT_BUSHEL, 1, &id, &fill).unwrap();
        assert_eq!(h.agent_boundary(AGENT_BUSHEL, 1), Some(&expected));
        assert_eq!(expected.spent, 210);
        assert!(h.agent_pending(AGENT_BUSHEL, 1).is_none());
        let mut restored =
            Host::from_snapshot_bytes(&bare_host(&k).0, &h.snapshot_bytes().unwrap()).unwrap();
        assert!(
            restored
                .resume_agent_hole(AGENT_BUSHEL, 1, &id, &fill)
                .is_err()
        );
        assert_eq!(
            what(restored.suspend_agent_turn(&f, &tag(&k, &restored, AGENT, &id))),
            "pending hole already resumed"
        );
    }
    assert!(h.verify_log());
    fs::write(&path, h.snapshot_bytes().unwrap()).unwrap();
}

#[test]
fn live_agent_domain_migration_advances_the_checkpointed_epoch() {
    let (mut h, k, _) = world(&membrane(1000));
    let mut call = SignedCall {
        caller: ADMIN,
        root: ADMIN,
        authority: CallAuthority::Chain(Vec::new()),
        evidence: CallEvidence::default(),
        bushel_id: AGENT_BUSHEL,
        instance_id: 1,
        seq: 0,
        op: HostOp::MigrateCell { to: OrderingDomain::CheckpointSpine { domain_id: [8; 50] } },
        tag: Vec::new(),
    };
    call.tag = tag(&k, &h, ADMIN, &call.message());
    let before = h.target_commit(AGENT_BUSHEL, 1);
    let sub = h.submit(&call).unwrap();
    let receipt = sub.accepted().unwrap();
    assert_eq!(before, receipt.nullifier);
    assert_ne!(before, receipt.next_commit);
    let mut h = Host::from_snapshot_bytes(&bare_host(&k).0, &h.snapshot_bytes().unwrap()).unwrap();
    assert_eq!(receipt.next_commit, h.target_commit(AGENT_BUSHEL, 1));
    assert_eq!(h.anchor_epoch(AGENT_BUSHEL, 1), 1);
    use crate::bushel_host::{AuthFailure, Refusal};
    assert_eq!(h.submit(&call).unwrap().refusal(), Some(Refusal::Auth(AuthFailure::WrongSequence)));
}

#[test]
fn live_agent_bounded_policy_and_expiry_agree_with_status() {
    let cap = membrane(1000);
    let (mut h, k, genesis) = world(&cap);
    let mut f = form(genesis, kernel_spec(), b"bounded", Some((&cap, bounds(500))));
    let before = h.snapshot_bytes().unwrap();
    f.profile = BinZkProfile::Standard128;
    assert_eq!(
        what(h.suspend_agent_turn(&f, &tag(&k, &h, AGENT, &f.digest()))),
        "pending form proof profile"
    );
    assert_eq!(before, h.snapshot_bytes().unwrap());

    f.profile = PROFILE;
    let id = h.suspend_agent_turn(&f, &tag(&k, &h, AGENT, &f.digest())).unwrap();
    let image = h.snapshot_bytes().unwrap();
    let mut h = Host::from_snapshot_bytes(&bare_host(&k).0, &image).unwrap();
    let end = f.expiry_era.unwrap();
    for (era, headroom) in [(end, 500), (end + 1, 0)] {
        h.set_anchor(AnchorView { root_era: era, now_era: era });
        let status = h.agent_call_status(AGENT_BUSHEL, 1, &id).unwrap();
        assert_eq!(status.expired, era > end);
        assert_eq!(status.grant_headroom, Some(headroom));
    }
}

#[test]
fn live_agent_overlapping_writes_are_refused() {
    let cap = membrane(1000);
    let (mut h, k, b) = world(&cap);
    let make = |id| form(b.clone(), kernel_spec(), &[id], None);
    let forms = [make(1), make(2)];
    for f in &forms {
        h.suspend_agent_turn(f, &tag(&k, &h, AGENT, &f.digest()))
            .unwrap();
    }
    let deliver = |h: &mut Host, f: &AgentPendingForm| {
        let fill = tagged(&k, h, f, kernel_evidence(f, 42), None);
        h.resume_agent_hole(AGENT_BUSHEL, 1, &f.digest(), &fill)
    };
    deliver(&mut h, &forms[0]).unwrap();
    let before = h.snapshot_bytes().unwrap();
    assert_eq!(
        what(deliver(&mut h, &forms[1])),
        "agent result cell changed"
    );
    assert_eq!(before, h.snapshot_bytes().unwrap());
}

#[test]
fn live_agent_wire_preserves_view() {
    let cap = membrane(1000);
    let full = UmemBoundary::genesis(cap.c_membrane).debited(7).unwrap();
    let framed = full.framed(&[result_cell()]).unwrap();
    assert_eq!(full.root(), framed.root());
    assert_ne!(
        full.to_wire_bytes().unwrap(),
        framed.to_wire_bytes().unwrap()
    );
    for b in [full, framed] {
        assert_eq!(
            UmemBoundary::from_wire_bytes(&b.to_wire_bytes().unwrap()).unwrap(),
            b
        );
        let mut f = form(b, kernel_spec(), b"test", Some((&cap, bounds(400))));
        f.parent = Some([15; 50]);
        for p in [PROFILE, BinZkProfile::Standard128, BinZkProfile::Qrom148] {
            f.profile = p;
            let mut bytes = f.to_wire_bytes().unwrap();
            let restored = AgentPendingForm::from_wire_bytes(&bytes).unwrap();
            assert_eq!(f, restored);
            assert_eq!(f.digest(), restored.digest());
            assert!(AgentPendingForm::from_wire_bytes(&bytes[..bytes.len() - 1]).is_err());
            bytes.push(0);
            assert!(AgentPendingForm::from_wire_bytes(&bytes).is_err());
        }
    }
}

#[path = "res_bushel.rs"]
mod res_bushel;
