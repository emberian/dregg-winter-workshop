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
        for n in 1..=5u8 {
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
            if n == 5 {
                let (_,owner) = call(&mut d,json!({"ticket":{"random":"31".repeat(32),"seats":[0,1]}}),&[]).unwrap();
                let grant = issuer.lease(7,&[0,1],&owner,[9;32]).unwrap();
                op["begin"].as_object_mut().unwrap().remove("token");
                op["begin"]["grant"] = json!(hex::encode(grant));
            }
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
                let (r, b) = if n == 5 && locator["kind"] == "GlobalHandle" {
                    let (_, proof) = call(&mut d,json!({"issue":{"random":"44".repeat(32)}}),&reply).unwrap();
                    let replies = setup.seats[..2].iter().flat_map(|s| s.certify(&setup.public,&proof).unwrap()).collect::<Vec<_>>();
                    call(&mut d,json!("certified"),&replies).unwrap()
                } else { call(&mut d, json!("unblind"), &reply).unwrap() };
                assert_eq!(r, json!({"step":"ready"}));
                assert!(b.is_empty());
                if let Some(server) = server {
                    let (_, query) = call(&mut d, json!({"ask":{"random":"88".repeat(32)}}), &[]).unwrap();
                    let answer = server.answer(&query).unwrap();
                    let (result, _) = call(&mut d, json!("finish"), &answer).unwrap();
                    assert_eq!(result["pinned"], true);
                    assert_eq!(result["sequence"], u64::MAX.to_string());
                } else if n == 5 {
                    let global = locator["kind"] == "GlobalHandle";
                    let meta = serde_json::to_vec(&json!({
                        "mode": if global { "global_handle" } else { "web_attested" },
                        "slot":"0", "expiry":"200", "toprfKeyCommit":hex::encode(setup.public.key_commit()),
                    })).unwrap();
                    let j = oblivious_naming::job::Job {
                        secret:[3;32], random:[4;32], scope:ledger::scope(&[0;32]), guardians:[0;32],
                        replaces:None, account:[5;32], solana:[6;32], payment:[7;1584], name:"alice".into(),
                    };
                    let mut job = b"DRGNV2J1".to_vec();
                    job.extend((meta.len() as u32).to_le_bytes());
                    job.extend(meta);
                    job.extend(j.to_bytes());
                    let (_, signed) = call(&mut d, json!("register"), &job).unwrap();
                    let v: Value = serde_json::from_slice(&signed).unwrap();
                    assert!(v["encKey"].is_null() && v["rounded"].is_null());
                    if global {
                        let parts = v["leaseUpload"]["parts"].as_array().unwrap();
                        assert!(parts.len() > 1 && v["webTag"].is_null());
                        let mut raw = vec![];
                        for part in &parts[1..] {
                            let b = hex::decode(part.as_str().unwrap()).unwrap();
                            raw.extend_from_slice(&b[42..]);
                        }
                        let op: Value = serde_json::from_slice(raw.strip_prefix(b"DRGNAM02").unwrap()).unwrap();
                        let field = |k: &str| hex::decode(v[k].as_str().unwrap()).unwrap().try_into().unwrap();
                        assert!(oblivious_naming::toprf::GlobalToken::verify(&setup.public, &field("nameKey"),
                            &field("locatorMessage"), &hex::decode(op["attestation"].as_str().unwrap()).unwrap()));
                    } else {
                        assert!(v["leaseUpload"].is_null() && v["webTag"].is_string() && v["webChallenge"].is_string());
                    }
                    assert!(call(&mut d, json!("register"), &job).is_err());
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

#[test]
fn v2_register_job_seals_and_signs_owner_mldsa44_and_updates() {
    use dreggference_wire::mldsa44::{MLDSA44_PK_LEN, MLDSA44_SIG_LEN, mldsa44_verify};
    use dsig_field::keccak::{digest50_framed, turboshake256};
    use oblivious_naming::job::Job;
    use oblivious_naming::vpir::{COMPACT_RECORD_ROW_BYTES, CompactRecordHeaderRow};

    let scope = ledger::scope(&[0x07; 32]);
    let job = Job {
        secret: [0x11; 32],
        random: [0x22; 32],
        scope,
        guardians: [0; 32],
        replaces: None,
        account: [0x33; 32],
        solana: [0x44; 32],
        payment: [0x55; 1584],
        name: "alice".into(),
    };
    let wrap = |meta: Value, j: &Job| {
        let m = serde_json::to_vec(&meta).unwrap();
        let jb = j.to_bytes();
        let mut out = Vec::with_capacity(12 + m.len() + jb.len());
        out.extend_from_slice(b"DRGNV2J1");
        out.extend_from_slice(&(m.len() as u32).to_le_bytes());
        out.extend_from_slice(&m);
        out.extend_from_slice(&jb);
        out
    };

    // 1. Initial registration under the owner and its path commitment.
    let top = [0x99; 50];
    let meta = json!({
        "slot": "3",
        "expiry": "500",
        "toprfKeyCommit": hex::encode(top),
        "poolHome": hex::encode([0x66; 32]),
    });
    let raw_out = solana2_names::prove(&wrap(meta, &job)).unwrap();
    let out: Value = serde_json::from_slice(&raw_out).unwrap();
    let sealed = hex::decode(out["record"].as_str().unwrap()).unwrap();
    let sig_wire = hex::decode(out["signature"].as_str().unwrap()).unwrap();
    let pin = hex::decode(out["principalPin"].as_str().unwrap()).unwrap();
    let name_key = hex::decode(out["nameKey"].as_str().unwrap()).unwrap();
    let (pk, rest) = sig_wire.split_at(MLDSA44_PK_LEN);
    let (sig, scope_proof) = rest.split_at(MLDSA44_SIG_LEN);
    assert_eq!(sig.len(), MLDSA44_SIG_LEN);
    assert_eq!(oblivious_naming::principal_pin(pk).as_slice(), pin.as_slice());

    // Verify exact registration_message(scope, &sealed, None) under OWNER_CONTEXT.
    let reg_msg = digest50_framed(b"solana-squared.living-record/v2", &[&scope, &sealed, &[]]);
    assert!(mldsa44_verify(pk, &reg_msg, b"solana-squared.directory-owner/v3", sig));

    // No remote attestation. The public namespace is bound to the signer.
    let scoped = |mode, owner, proof: &[u8]| oblivious_naming::living::ScopeOpening::verify(
        mode, &owner, &name_key.as_slice().try_into().unwrap(), &reg_msg, proof);
    assert!(scoped(1, pin.as_slice().try_into().unwrap(), scope_proof));
    assert!(!scoped(1, [0; 32], scope_proof));
    assert!(!scoped(0, pin.as_slice().try_into().unwrap(), scope_proof));
    assert!(out["locatorMessage"].is_null());
    let (hdr_b, _) = sealed.split_at(COMPACT_RECORD_ROW_BYTES);
    let hdr = CompactRecordHeaderRow::from_bytes(hdr_b).unwrap();
    assert_eq!(hdr.slot_idx, 3);
    assert_eq!(hdr.lease_expiry, 500);
    assert_eq!(hdr.record_seq, 1);
    assert_eq!(hdr.mode_tag, 1);
    assert_eq!(hdr.owner_principal_commit.as_slice(), pin.as_slice());
    let home = digest50_framed(b"solana-squared.directory-home/v3", &[&scope]);
    // Sealed record opens cleanly through Desk v2 reader!
    let mut d = Desk::default();
    let open_begin = json!({
        "begin": {
            "instance": hex::encode([0x07; 32]),
            "random": "01".repeat(32),
            "route": "pay",
            "locator": { "kind": "ScopedPublic", "owner": hex::encode(&pin), "path": "alice" },
        }
    });
    assert_eq!(call(&mut d, open_begin, &[]).unwrap().0, json!({ "step": "ready" }));
    let (opened, _) = call(&mut d, json!("open"), &sealed).unwrap();
    assert_eq!(opened["step"], "opened");
    assert_eq!(opened["principal"], hex::encode(&pin));
    assert_eq!(opened["endpoint"]["pool"], hex::encode([0x66; 32]));

    // 2. Replacement update (record_seq = 2, UPDATE_CONTEXT)
    let upd_meta = json!({ "slot": "3", "expiry": "900", "recordSeq": "2" });
    let upd_out: Value = serde_json::from_slice(&solana2_names::prove(&wrap(upd_meta, &job)).unwrap()).unwrap();
    assert!(upd_out["locatorMessage"].is_null());
    let upd_sealed = hex::decode(upd_out["record"].as_str().unwrap()).unwrap();
    let upd_sig_wire = hex::decode(upd_out["signature"].as_str().unwrap()).unwrap();
    let (upk, usig) = upd_sig_wire.split_at(MLDSA44_PK_LEN);
    assert_eq!(upk, pk, "deterministic owner key must match initial registration");
    let (uh_b, ub_b) = upd_sealed.split_at(COMPACT_RECORD_ROW_BYTES);
    let uh = CompactRecordHeaderRow::from_bytes(uh_b).unwrap();
    let uct = uh.living_ciphertext_digest(ub_b).unwrap();
    let mut expected_upd = [0u8; 50];
    turboshake256(
        &[
            b"DRGDIR/UPDATE/v3".as_slice(), &home, &name_key, &2u64.to_le_bytes(), &pin, &uct,
            &uh.blob_digest, &900u64.to_le_bytes(),
        ].concat(),
        0x1f,
        &mut expected_upd,
    );
    assert!(mldsa44_verify(upk, &expected_upd, b"DRGDIR/UPDATE/v3", usig));
}

#[test]
fn v2_register_supports_multisegment_scoped_paths_and_dotted_web_handles() {
    use oblivious_naming::job::Job;
    let scope = ledger::scope(&[0x09; 32]);
    let wrap = |meta: Value, name: &str| {
        let j = Job {
            secret: [0x11; 32], random: [0x22; 32], scope, guardians: [0; 32],
            replaces: None, account: [0x33; 32], solana: [0x44; 32], payment: [0x55; 1584], name: name.into(),
        };
        let m = serde_json::to_vec(&meta).unwrap();
        let jb = j.to_bytes();
        let mut out = Vec::with_capacity(12 + m.len() + jb.len());
        out.extend_from_slice(b"DRGNV2J1");
        out.extend_from_slice(&(m.len() as u32).to_le_bytes());
        out.extend_from_slice(&m);
        out.extend_from_slice(&jb);
        out
    };

    // 1. Multi-segment SDSI public paths (`org/pay`, `org/agent`) seal, sign, and open in Desk.
    for path in ["org/pay", "org/agent"] {
        let raw = solana2_names::prove(&wrap(json!({ "slot": "1", "expiry": "500", "mode": "scoped_public" }), path)).unwrap();
        let out: Value = serde_json::from_slice(&raw).unwrap();
        let sealed = hex::decode(out["record"].as_str().unwrap()).unwrap();
        let mut d = Desk::default();
        call(&mut d, json!({
            "begin": {
                "instance": hex::encode([0x09; 32]), "random": "01".repeat(32), "route": "pay",
                "locator": { "kind": "ScopedPublic", "owner": out["principalPin"], "path": path },
            }
        }), &[]).unwrap();
        let (opened, _) = call(&mut d, json!("open"), &sealed).unwrap();
        assert_eq!(opened["step"], "opened");
        assert_eq!(opened["principal"], out["principalPin"]);
    }

    // 2. Dotted Bluesky handles and web domains register through real 2-of-3 blind TOPRF.
    let setup = ToprfCommitteeSetup::deal_deterministic(9, 2, 3, &[77; 32]).unwrap();
    let params = setup.public.to_bytes();
    let issuer = RateIssuer::new([88; 32]);
    let admission = RateTokenAdmission::new(9, issuer.issuer_pin());
    for (idx, (origin, handle)) in [("bsky.network", "alice.bsky.social"), ("ember.software", "ember.software"), ("github.com", "ember_arlynx")].into_iter().enumerate() {
        let mut d = Desk::default();
        let token = issuer.issue(9, &[0, 1], [idx as u8 + 1; 32]).unwrap();
        let (_, wire) = call(&mut d, json!({
            "begin": {
                "instance": hex::encode([0x09; 32]), "random": hex::encode([idx as u8 + 10; 32]),
                "locator": { "kind": "WebAttested", "origin": origin, "handle": handle },
                "committee": hex::encode(setup.public.key_commit()),
                "token": hex::encode(&token.to_bytes()[..]),
            }
        }), &params).unwrap();
        let req = ToprfBlindRequest::from_bytes(&wire).unwrap();
        let mut reply = vec![];
        for seat in &setup.seats[..2] {
            reply.extend(seat.evaluate_blind(&setup.public, &req, &[0, 1], &mut admission.clone()).unwrap().to_bytes());
        }
        assert_eq!(call(&mut d, json!("unblind"), &reply).unwrap().0, json!({ "step": "ready" }));
        let job = wrap(json!({
            "mode": "web_attested", "slot": "2", "expiry": "900",
            "toprfKeyCommit": hex::encode(setup.public.key_commit()),
        }), handle);
        let (_, signed) = call(&mut d, json!("register"), &job).unwrap();
        let v: Value = serde_json::from_slice(&signed).unwrap();
        assert!(v["webChallenge"].is_string() && v["webTag"].is_string() && v["leaseUpload"].is_null());
    }

    // 3. Fallback global_handle/web_attested paths still reject malformed names.
    assert!(solana2_names::prove(&wrap(json!({
        "mode": "global_handle", "slot": "1", "expiry": "500",
        "nameKey": "11".repeat(50), "encKey": "22".repeat(32),
    }), "org/pay")).is_err());
    assert!(solana2_names::prove(&wrap(json!({
        "mode": "web_attested", "slot": "1", "expiry": "500",
        "nameKey": "11".repeat(50), "encKey": "22".repeat(32),
    }), "org/pay")).is_err());
}
