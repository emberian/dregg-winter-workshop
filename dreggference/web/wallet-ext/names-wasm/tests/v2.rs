// SPDX-License-Identifier: AGPL-3.0-or-later
use dsig_realcrypto::sha256::sha256;
use oblivious_naming::{
    ledger,
    living::{LivingPrincipalRecord, RoutedCapSlot::*},
    remote::active::RecordServer,
    toprf::{RateIssuer, RateTokenAdmission, ToprfBlindRequest, ToprfCommitteeSetup},
};
use serde_json::{Value, json};
use solana2_names::Desk;

fn call(d: &mut Desk, op: Value, blob: &[u8]) -> Result<(Value, Vec<u8>), String> {
    d.call(&serde_json::to_vec(&json!({ "v2": op })).unwrap(), blob)
}

fn record() -> Vec<u8> {
    LivingPrincipalRecord {
        record_seq: u64::MAX,
        principal_pin: [2; 32],
        edge_label: Some("private".into()),
        slots: vec![
            ShieldedPay { mlkem1024_ek_digest: [11; 32], fmd_detect_tag: [12; 32], pool_home: [13; 32] },
            WalletAuthority { charter_home: [3; 32], charter_digest: [4; 32] },
            ExternalChainVoucher { chain_id: 1, scheme_tag: 2, external_addr: [5; 32], vk_digest: [6; 32] },
            ExternalChainVoucher { chain_id: 501, scheme_tag: 1, external_addr: [7; 32], vk_digest: [8; 32] },
            AgentSoonPort { agent_home: [9; 32], constraint_book_vk: [10; 50], ops_mask: 7 },
            AnonymousGuardianSchedule { commitment_bytes: [15; 56] },
            SubDirectoryMount { segment: "shop".into(), child_owner_root: [16; 32], attenuated_ops_mask: 5 },
        ],
    }
    .to_canonical_bytes()
    .unwrap()
}

fn seal(d: &mut Desk) -> Vec<u8> {
    call(d, json!({"seal":{"slot":"0", "expiry":"90", "nonce":"33".repeat(24)}}), &record()).unwrap().1
}

fn local() -> Value {
    json!({"begin": {"instance":"00".repeat(32), "random":"01".repeat(32),
        "locator":{"kind":"ScopedSecret", "salt":"45".repeat(32), "path":"private/desk"}}})
}

#[test]
fn local_scopes_routes_and_authentication() {
    for locator in [local()["begin"]["locator"].clone(), json!({"kind":"ScopedPublic","owner":"02".repeat(32),"path":"desk"})] {
        let mut d = Desk::default();
        let mut op = local();
        op["begin"]["locator"] = locator;
        call(&mut d, op.clone(), &[]).unwrap();
        let mut sealed = seal(&mut d);
        assert!(sealed.len() > 340);
        for route in ["pay", "custody", "chain:1:2", "chain:501:1", "guard", "agent", "sub/shop"] {
            op["begin"]["route"] = json!(route);
            call(&mut d, op.clone(), &[]).unwrap();
            let (result, plain) = call(&mut d, json!("open"), &sealed).unwrap();
            assert!(plain.is_empty() && result["endpoint"].is_object());
            assert_eq!(result["sequence"], u64::MAX.to_string());
            assert!(!result.to_string().contains("private"));
            assert!(call(&mut d, json!("open"), &sealed).is_err());
        }
        for i in [1, 12, 62, 70, 78, 110, 142, 167, 340] {
            call(&mut d, op.clone(), &[]).unwrap();
            sealed[i] ^= 1;
            assert!(call(&mut d, json!("open"), &sealed).is_err());
            sealed[i] ^= 1;
        }
    }
}

#[test]
fn blind_unblind_checks_real_seats_and_consumes_state() {
    let setup = ToprfCommitteeSetup::deal_deterministic(7, 2, 3, &[42; 32]).unwrap();
    let params = setup.public.to_bytes();
    let mut d = Desk::default();
    for locator in
        [json!({"kind":"GlobalHandle","handle":"alice"}), json!({"kind":"WebAttested","origin":"github.com","handle":"alice"})]
    {
        let mut sealed = vec![];
        for n in 1..=4u8 {
            let issuer = RateIssuer::new([99; 32]);
            let admission = RateTokenAdmission::new(7, issuer.issuer_pin());
            let token = issuer.issue(7, &[0, 1], [n; 32]).unwrap();
            let op = json!({"begin":{"instance":"00".repeat(32), "locator":locator,
                "random":hex::encode([n; 32]),"committee":hex::encode(setup.public.key_commit()),
                "token":hex::encode(&token.to_bytes()[..])}});
            let server = if n == 4 {
                Some(RecordServer::new(ledger::scope(&[0; 32]), 7, Some(&setup.public), &[sealed.clone()]).unwrap())
            } else {
                None
            };
            let mut op = op;
            let descriptor = if let Some(s) = &server {
                op["begin"].as_object_mut().unwrap().remove("committee");
                op["begin"]["pin"] = json!(hex::encode(sha256(&s.descriptor)));
                &s.descriptor
            } else {
                &params
            };
            let (_, wire) = call(&mut d, op, descriptor).unwrap();
            let req = ToprfBlindRequest::from_bytes(&wire).unwrap();
            let mut reply = vec![];
            for seat in &setup.seats[..2] {
                // Each independent seat consumes its own copy of the issued ticket.
                let share =
                    seat.evaluate_blind(&setup.public, &req, &[0, 1], &mut admission.clone()).unwrap();
                reply.extend(share.to_bytes());
            }
            if n == 3 {
                reply[5] ^= 1;
                assert!(call(&mut d, json!("unblind"), &reply).is_err());
                reply[5] ^= 1;
                assert!(call(&mut d, json!("unblind"), &reply).is_err());
            } else {
                let (r, b) = call(&mut d, json!("unblind"), &reply).unwrap();
                assert_eq!(r, json!({"step":"ready"}));
                assert!(b.is_empty());
                if let Some(server) = server {
                    let (_, query) = call(&mut d, json!({"ask":{"random":"88".repeat(32)}}), &[]).unwrap();
                    let answer = server.answer(&query).unwrap();
                    let (result, _) = call(&mut d, json!("finish"), &answer).unwrap();
                    assert_eq!(result["pinned"], true);
                    assert_eq!(result["sequence"], u64::MAX.to_string());
                } else if n == 1 {
                    sealed = seal(&mut d);
                } else {
                    assert!(call(&mut d, json!("open"), &sealed).is_ok());
                }
            }
        }
    }
}

#[test]
fn active_table_checks_pin_and_reply_before_opening_record() {
    let mut d = Desk::default();
    call(&mut d, local(), &[]).unwrap();
    let record = seal(&mut d);
    let server = RecordServer::new(ledger::scope(&[0; 32]), 8, None, &[record]).unwrap();
    let mut begin = local();
    begin["begin"]["pin"] = json!("00".repeat(32));
    assert!(call(&mut d, begin.clone(), &server.descriptor).is_err());
    begin["begin"]["pin"] = json!(hex::encode(sha256(&server.descriptor)));
    for n in [1u8, 2, 3] {
        if n == 3 {
            begin["begin"]["locator"]["path"] = json!("absent");
        }
        call(&mut d, begin.clone(), &server.descriptor).unwrap();
        let (_, q) = call(&mut d, json!({"ask":{"random":hex::encode([n; 32])}}), &[]).unwrap();
        let mut reply = server.answer(&q).unwrap();
        if n == 3 {
            assert_eq!(call(&mut d, json!("finish"), &reply).unwrap().0["step"], "absent");
        } else if n == 1 {
            let (r, _) = call(&mut d, json!("finish"), &reply).unwrap();
            assert_eq!(r["pinned"], true);
            assert_eq!(r["principal"], "02".repeat(32));
        } else {
            reply[0] ^= 1;
            assert!(call(&mut d, json!("finish"), &reply).is_err());
            reply[0] ^= 1;
            assert!(call(&mut d, json!("finish"), &reply).is_err());
        }
    }
}

#[test]
fn begin_ignores_unknown_node_fields_while_locator_and_commands_stay_strict() {
    let mut d = Desk::default();
    let mut op = local();
    op["begin"]["proofMode"] = json!("l1_proof");
    op["begin"]["l1Proved"] = json!(true);
    op["begin"]["futureMeta"] = json!({ "epoch": 9, "nested": [1, -0.5] });
    assert_eq!(call(&mut d, op.clone(), &[]).unwrap().0, json!({ "step": "ready" }));
    let sealed = seal(&mut d);

    // `begin` with node-supplied `pin` + extra future fields parses cleanly past JSON
    // (failing only at snapshot blob verification on an empty blob, not "Not a request:").
    op["begin"]["pin"] = json!("ab".repeat(32));
    let err = call(&mut d, op.clone(), &[]).unwrap_err();
    assert_eq!(err, "The naming data does not check.");

    // `begin` without `pin` + extra future fields opens the sealed record identically.
    op["begin"].as_object_mut().unwrap().remove("pin");
    assert_eq!(call(&mut d, op.clone(), &[]).unwrap().0, json!({ "step": "ready" }));
    let (opened, _) = call(&mut d, json!("open"), &sealed).unwrap();
    assert_eq!(opened["step"], "opened");
    assert_eq!(opened["principal"], "02".repeat(32));

    // Missing required fields in `begin` still fail.
    for missing in ["locator", "instance", "random"] {
        let mut bad = local();
        bad["begin"].as_object_mut().unwrap().remove(missing);
        let err = call(&mut d, bad, &[]).unwrap_err();
        assert!(err.starts_with("Not a request:"), "missing {missing}: {err}");
    }

    // Nested `locator` stays strictly `deny_unknown_fields`.
    let mut bad_loc = local();
    bad_loc["begin"]["locator"]["extra"] = json!("nope");
    assert!(call(&mut d, bad_loc, &[]).unwrap_err().starts_with("Not a request:"));

    // Other v2 command envelopes stay strictly `deny_unknown_fields`.
    for bad_cmd in [
        json!({ "seal": { "slot": "0", "expiry": "90", "nonce": "33".repeat(24), "extra": 1 } }),
        json!({ "ask": { "random": "88".repeat(32), "extra": 1 } }),
        json!({ "unknownV2Op": {} }),
    ] {
        let err = call(&mut d, bad_cmd.clone(), &[]).unwrap_err();
        assert!(err.starts_with("Not a request:"), "command {bad_cmd} should fail parse, got {err}");
    }
}
