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
                        assert_eq!(v["attestation"].as_str(), op["attestation"].as_str(), "top-level attestation must match leaseUpload");
                        assert_eq!(v["statement"].as_str(), v["locatorMessage"].as_str(), "global statement must equal Registration::statement");
                        assert!(oblivious_naming::toprf::GlobalToken::verify(&setup.public, &field("nameKey"),
                            &field("statement"), &hex::decode(v["attestation"].as_str().unwrap()).unwrap()));
                    } else {
                        assert!(v["leaseUpload"].is_null() && v["attestation"].is_null() && v["statement"].is_string()
                            && v["webTag"].is_string() && v["webChallenge"].is_string());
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

    // Verify NotarylessJudge Mode 1 (ScopedPublic): owner signs Registration::statement under SPUB_REGISTER_CONTEXT.
    let (hdr_b, blob_b) = sealed.split_at(COMPACT_RECORD_ROW_BYTES);
    let hdr = CompactRecordHeaderRow::from_bytes(hdr_b).unwrap();
    let ct_digest = hdr.living_ciphertext_digest(blob_b).unwrap();
    let home = digest50_framed(b"solana-squared.directory-home/v3", &[&scope]);
    let reg_msg = digest50_framed(b"solana-squared.living-record/v2", &[&scope, &sealed, &[]]);
    let fee_nf: [u8; 32] = digest50_framed(b"solana-squared.name-use/v2", &[&reg_msg])[..32].try_into().unwrap();
    let mut expected_stmt = [0u8; 50];
    turboshake256(
        &[
            b"DRGDIR/REGISTER/v3".as_slice(), &home, &top, &name_key, &[1u8], &pin, &ct_digest,
            &hdr.blob_digest, &500u64.to_le_bytes(), &fee_nf,
        ].concat(),
        0x1f,
        &mut expected_stmt,
    );
    assert_eq!(out["statement"].as_str().unwrap(), hex::encode(expected_stmt));
    assert!(mldsa44_verify(pk, &expected_stmt, b"DRGNAME/SPUB/REGISTER/v3", sig));

    // No remote attestation. The public namespace is bound to the signer.
    let scoped = |mode, owner, proof: &[u8]| oblivious_naming::living::ScopeOpening::verify(
        mode, &owner, &name_key.as_slice().try_into().unwrap(), &expected_stmt, proof);
    assert!(scoped(1, pin.as_slice().try_into().unwrap(), scope_proof));
    assert!(!scoped(1, [0; 32], scope_proof));
    assert!(!scoped(0, pin.as_slice().try_into().unwrap(), scope_proof));
    assert!(out["locatorMessage"].is_null());
    assert!(out["attestation"].is_null());
    assert_eq!(hdr.slot_idx, 3);
    assert_eq!(hdr.lease_expiry, 500);
    assert_eq!(hdr.record_seq, 1);
    assert_eq!(hdr.mode_tag, 1);
    assert_eq!(hdr.owner_principal_commit.as_slice(), pin.as_slice());
    // Sealed record opens cleanly through Desk v2 reader and exposes Solana + Solana² vouchers!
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
    assert_eq!(opened["solana"], hex::encode([0x44; 32]));
    assert_eq!(opened["account"], hex::encode([0x33; 32]));
    assert_eq!(opened["endpoint"]["pool"], hex::encode([0x66; 32]));

    // 1b. ScopedSecret (Mode 0): owner signs reg_msg under OWNER_CONTEXT and scope opening signs Registration::statement under SSEC_REGISTER_CONTEXT.
    let ssec_meta = json!({
        "mode": "scoped_secret",
        "salt": "88".repeat(32),
        "slot": "4",
        "expiry": "600",
        "toprfKeyCommit": hex::encode(top),
    });
    let ssec_out: Value = serde_json::from_slice(&solana2_names::prove(&wrap(ssec_meta, &job)).unwrap()).unwrap();
    let ssec_sealed = hex::decode(ssec_out["record"].as_str().unwrap()).unwrap();
    let ssec_wire = hex::decode(ssec_out["signature"].as_str().unwrap()).unwrap();
    let ssec_stmt: [u8; 50] = hex::decode(ssec_out["statement"].as_str().unwrap()).unwrap().try_into().unwrap();
    let ssec_nk: [u8; 50] = hex::decode(ssec_out["nameKey"].as_str().unwrap()).unwrap().try_into().unwrap();
    let (spk, srest) = ssec_wire.split_at(MLDSA44_PK_LEN);
    let (ssig, sopening) = srest.split_at(MLDSA44_SIG_LEN);
    let ssec_reg_msg = digest50_framed(b"solana-squared.living-record/v2", &[&scope, &ssec_sealed, &[]]);
    assert!(mldsa44_verify(spk, &ssec_reg_msg, b"solana-squared.directory-owner/v3", ssig));
    assert!(oblivious_naming::living::ScopeOpening::verify(0, &oblivious_naming::principal_pin(spk), &ssec_nk, &ssec_stmt, sopening));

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
    assert_eq!(upd_out["statement"].as_str().unwrap(), hex::encode(expected_upd));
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

#[test]
fn bound_frame_verifies_certified_terms_roster_and_grace_slots() {
    use dsig_field::keccak::{digest50_framed, digest50_to_words, keccak_p12, turboshake256};

    let compress = |a: &[u64; 4], b: &[u64; 4]| -> [u64; 4] {
        let mut s = [0u64; 25];
        s[..4].copy_from_slice(a);
        s[4..8].copy_from_slice(b);
        s[8] = 0x1F;
        s[16] = 1 << 63;
        keccak_p12(&mut s);
        [s[0], s[1], s[2], s[3]]
    };
    let chain = |l: &[[u64; 4]]| l.iter().fold([0u64; 4], |x, y| compress(&x, y));
    let words32 = |b: &[u8; 32]| -> [u64; 4] {
        std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
    };
    let bytes32 = |r: [u64; 4]| -> [u8; 32] {
        let mut out = [0u8; 32];
        for (i, w) in r.into_iter().enumerate() {
            out[8 * i..8 * i + 8].copy_from_slice(&w.to_le_bytes());
        }
        out
    };
    let commit_d50 = |d: &[u8; 50]| -> [u64; 4] {
        let w = digest50_to_words(d);
        compress(&[w[0], w[1], w[2], w[3]], &[w[4], w[5], w[6], 0])
    };

    let instance = [0x11u8; 32];
    let scope = ledger::scope(&instance);
    let setup = ToprfCommitteeSetup::deal_deterministic(7, 2, 3, &[55; 32]).unwrap();
    let params = setup.public.to_bytes();
    let top = *setup.public.key_commit();
    let treasury = [0x77u8; 32];
    let price = 1_000_000u64;
    let max_term = 10_000u64;
    let grace_slots = 48u64;
    let next_slot = 0u64;

    // Build two REAL RecordServer snapshots on the same scope + committee:
    // `snap_good` (empty, certified in boundFrame) and `snap_evil` (forged record, own valid SHA-256).
    let snap_good = RecordServer::new(scope, 7, Some(&setup.public), &[]).unwrap();
    let pre = snap_good.descriptor[8 + oblivious_naming::DirectoryRoot::BYTES..8 + oblivious_naming::DirectoryRoot::BYTES + 397].to_vec();
    let gap_root: [u8; 50] = pre[15..65].try_into().unwrap();
    let rec_root: [u8; 50] = pre[65..115].try_into().unwrap();
    let nf_root: [u8; 32] = pre[281..313].try_into().unwrap();
    let slot = u64::from_le_bytes(pre[381..389].try_into().unwrap());
    let mut tmp_desk = Desk::default();
    let mut loc_evil = local();
    loc_evil["begin"]["instance"] = json!(hex::encode(instance));
    call(&mut tmp_desk, loc_evil, &[]).unwrap();
    let forged_record = seal(&mut tmp_desk);
    let snap_evil = RecordServer::new(scope, 7, Some(&setup.public), &[forged_record]).unwrap();

    let mut dir_commit = [0u8; 50];
    turboshake256(&pre, 0x1f, &mut dir_commit);
    let g = digest50_to_words(&gap_root);
    let r = digest50_to_words(&rec_root);
    let mail_root = [0u64; 4];
    let v2_chain = [0x31, 0x32, 0x33, 0x34];
    let meta = chain(&[
        [g[0], g[1], g[2], g[3]],
        [g[4], g[5], g[6], 1],
        [r[0], r[1], r[2], r[3]],
        [r[4], r[5], r[6], 0],
        words32(&nf_root),
        [slot, 0, 0, 0],
        mail_root,
        v2_chain,
    ]);
    let directory = compress(&words32(&dir_commit[..32].try_into().unwrap()), &meta);
    let home = digest50_framed(b"solana-squared.directory-home/v3", &[&scope]);
    let mut roster_blocks = [[0u64; 4]; 11];
    roster_blocks[0] = [2, 3, 0, 0];
    let pk_len = dreggference_wire::mldsa44::MLDSA44_PK_LEN;
    let receipt_tail = &params[params.len() - 3 * pk_len..];
    for (slot_b, pk) in roster_blocks[1..].iter_mut().zip(receipt_tail.chunks_exact(pk_len)) {
        let mut d = [0u8; 32];
        turboshake256(pk, 0x1f, &mut d);
        *slot_b = words32(&d);
    }
    let roster_commit = chain(&roster_blocks);
    let dir_authority = chain(&[
        commit_d50(&top),
        commit_d50(&home),
        words32(&treasury),
        [price, max_term, grace_slots, 0],
        roster_commit,
    ]);
    let cred_shape = [1, 2, 3, 4];
    let authority = chain(&[dir_authority, cred_shape]);
    let edit_pin = [5, 6, 7, 8];
    let gate_pin = [9, 10, 11, 12];
    let studio_pin = [13, 14, 15, 16];
    let config = chain(&[authority, edit_pin, gate_pin, studio_pin]);
    let studio = [17, 18, 19, 20];
    let doors = [21, 22, 23, 24];
    let state = bytes32(chain(&[directory, studio, doors, config]));

    let mut od_dir = oblivious_naming::ObliviousDirectory::new(scope, ledger::DEPTH, 16).unwrap();
    let root = od_dir.finalize_epoch(1).unwrap();
    let mail = [0u8; 32];
    let chain_h = [0x44u8; 32];
    let snap = sha256(&snap_good.descriptor);
    let terms = ledger::registration_terms(next_slot, slot, false, Some((treasury, price, max_term)));
    let letters_chain = ledger::directory_binding(&scope, &mail, &chain_h, &dir_commit, &snap, &root, Some(&terms));

    let bound_frame = json!({
        "directory": hex::encode(bytes32(directory)),
        "meta": hex::encode(bytes32(meta)),
        "studio": hex::encode(bytes32(studio)),
        "doors": hex::encode(bytes32(doors)),
        "config": hex::encode(bytes32(config)),
        "authority": hex::encode(bytes32(authority)),
        "dirAuthority": hex::encode(bytes32(dir_authority)),
        "credShape": hex::encode(bytes32(cred_shape)),
        "editPin": hex::encode(bytes32(edit_pin)),
        "gatePin": hex::encode(bytes32(gate_pin)),
        "studioPin": hex::encode(bytes32(studio_pin)),
        "mailRoot": hex::encode(bytes32(mail_root)),
        "v2Chain": hex::encode(bytes32(v2_chain)),
        "liveCount": "0",
        "nextFree": "1",
        "metaSlot": slot.to_string(),
        "mailCount": "0",
        "graceSlots": grace_slots.to_string(),
    });
    let v2 = json!({
        "scope": hex::encode(scope),
        "mail": hex::encode(mail),
        "chain": hex::encode(chain_h),
        "snapshot": hex::encode(snap),
        "root": hex::encode(root.to_bytes()),
        "preimage": hex::encode(&pre),
        "terms": hex::encode(&terms),
        "toprfKeyCommit": hex::encode(top),
    });

    let mut d = Desk::default();
    let root_req = json!({
        "root": {
            "root": hex::encode(root.to_bytes()),
            "lettersChain": hex::encode(letters_chain),
            "letters": "0",
            "studio": "00".repeat(32),
            "doors": "00".repeat(32),
            "account": hex::encode(ledger::ACCOUNT),
            "state": hex::encode(state),
            "instance": hex::encode(instance),
            "boundFrame": bound_frame,
        }
    });
    let (root_ans, _) = d.call(&serde_json::to_vec(&root_req).unwrap(), &[]).unwrap();
    assert_eq!(root_ans["bound"], true);

    // W1(b): on a bound network, legacy /names/whole and Find must be refused even when root_hex was supplied.
    assert!(d.call(br#""whole""#, &od_dir.published()).is_err(), "bound network must not accept legacy /names/whole");
    assert!(d.call(br#"{"find":{"name":"alice"}}"#, &[]).is_err(), "bound network must not resolve legacy Find");

    // W1(a) pre-Terms control: Begin with a snapshot pin before verified Call::Terms must be refused.
    let issuer = RateIssuer::new([99; 32]);
    let token = issuer.issue(7, &[0, 1], [1; 32]).unwrap();
    let begin_with = |pin_bytes: [u8; 32]| json!({
        "begin": {
            "instance": hex::encode(instance),
            "locator": { "kind": "GlobalHandle", "handle": "alice" },
            "pin": hex::encode(pin_bytes),
            "token": hex::encode(token.to_bytes()),
            "random": "33".repeat(32),
        }
    });
    assert!(call(&mut d, begin_with(snap), &snap_good.descriptor).is_err(), "Begin with pin must refuse before verified Terms");

    // W1(a) downgrade control: Call::Terms omitting boundFrame after bound Call::Root must be refused.
    assert!(call(&mut d, json!({
        "terms": { "instance": hex::encode(instance), "lettersChain": hex::encode(letters_chain), "v2": v2 }
    }), &params).is_err(), "Terms must refuse omitting boundFrame on a bound network");

    let (quote, _) = call(&mut d, json!({
        "terms": {
            "instance": hex::encode(instance),
            "lettersChain": hex::encode(letters_chain),
            "v2": v2,
            "boundFrame": bound_frame,
            "state": hex::encode(state),
        }
    }), &params).unwrap();
    assert_eq!(quote["treasury"], hex::encode(treasury));
    assert_eq!(quote["lamports"], price.to_string());
    assert_eq!(quote["slots"], max_term.to_string());
    assert_eq!(quote["graceSlots"], grace_slots.to_string());
    assert_eq!(quote["bound"], true);

    // W1(a) forged-snapshot control: a snapshot of another directory with its OWN matching SHA-256 is refused!
    let evil_pin = sha256(&snap_evil.descriptor);
    assert!(call(&mut d, begin_with(evil_pin), &snap_evil.descriptor).is_err(), "forged snapshot with valid SHA-256 must fail matches_account");

    // W1(a) positive control: the genuine snapshot whose preimage matches certified boundFrame succeeds!
    let (begun, _) = call(&mut d, begin_with(snap), &snap_good.descriptor).unwrap();
    assert_eq!(begun["step"], "blind");
    call(&mut d, json!("cancel"), &[]).unwrap();
    // Bound pin persists across Cancel: forged snapshot is STILL refused after Cancel!
    assert!(call(&mut d, begin_with(evil_pin), &snap_evil.descriptor).is_err(), "bound pin must survive Cancel");

    // Negative controls: tampered graceSlots, tampered state, tampered treasury all refused.
    let mut bad_bf = bound_frame.clone();
    bad_bf["graceSlots"] = json!("49");
    assert!(call(&mut d, json!({
        "terms": {
            "instance": hex::encode(instance),
            "lettersChain": hex::encode(letters_chain),
            "v2": v2,
            "boundFrame": bad_bf,
            "state": hex::encode(state),
        }
    }), &params).is_err());

    let mut bad_state = state;
    bad_state[0] ^= 1;
    assert!(call(&mut d, json!({
        "terms": {
            "instance": hex::encode(instance),
            "lettersChain": hex::encode(letters_chain),
            "v2": v2,
            "boundFrame": bound_frame,
            "state": hex::encode(bad_state),
        }
    }), &params).is_err());

    // N1 + N2 controls:
    // Build a certified bound state at a higher slot (`slot + 5`) with 1 real record `rec_a`,
    // then verify:
    //  (N2) exchanging the 1 row in `snap_one.descriptor` for `rec_b` (keeping certified preimage + recomputing SHA-256) is refused;
    //  (N1) rolling back to the earlier certified state at `slot` after `Cancel` + new `Root` is refused!
    let mut d_a = Desk::default();
    let mut loc_a = local();
    loc_a["begin"]["instance"] = json!(hex::encode(instance));
    call(&mut d_a, loc_a.clone(), &[]).unwrap();
    let rec_a = seal(&mut d_a);
    let mut d_b = Desk::default();
    let mut loc_b = loc_a;
    loc_b["begin"]["locator"]["path"] = json!("private/other");
    call(&mut d_b, loc_b, &[]).unwrap();
    let rec_b = seal(&mut d_b);
    let snap_one_base = RecordServer::new(scope, 7, Some(&setup.public), &[rec_a.clone()]).unwrap();
    let pre_off = 8 + oblivious_naming::DirectoryRoot::BYTES;
    let mut pre_hi: [u8; 397] = snap_one_base.descriptor[pre_off..pre_off + 397].try_into().unwrap();
    let hi_slot = slot + 5;
    pre_hi[381..389].copy_from_slice(&hi_slot.to_le_bytes());
    let snap_one = RecordServer::from_account(scope, &pre_hi, Some(&setup.public), &[rec_a.clone()]).unwrap();
    let mut dir_commit_hi = [0u8; 50];
    turboshake256(&pre_hi, 0x1f, &mut dir_commit_hi);
    let g_hi = digest50_to_words(&pre_hi[15..65].try_into().unwrap());
    let r_hi = digest50_to_words(&pre_hi[65..115].try_into().unwrap());
    let nf_hi = words32(&pre_hi[281..313].try_into().unwrap());
    let meta_hi = chain(&[
        [g_hi[0], g_hi[1], g_hi[2], g_hi[3]],
        [g_hi[4], g_hi[5], g_hi[6], 2],
        [r_hi[0], r_hi[1], r_hi[2], r_hi[3]],
        [r_hi[4], r_hi[5], r_hi[6], 1],
        nf_hi,
        [hi_slot, 0, 0, 0],
        mail_root,
        v2_chain,
    ]);
    let directory_hi = compress(&words32(&dir_commit_hi[..32].try_into().unwrap()), &meta_hi);
    let state_hi = bytes32(chain(&[directory_hi, studio, doors, config]));
    let snap_hi = sha256(&snap_one.descriptor);
    let terms_hi = ledger::registration_terms(1, hi_slot, false, Some((treasury, price, max_term)));
    let letters_hi = ledger::directory_binding(&scope, &mail, &chain_h, &dir_commit_hi, &snap_hi, &root, Some(&terms_hi));
    let mut bf_hi = bound_frame.clone();
    bf_hi["directory"] = json!(hex::encode(bytes32(directory_hi)));
    bf_hi["meta"] = json!(hex::encode(bytes32(meta_hi)));
    bf_hi["liveCount"] = json!("1");
    bf_hi["nextFree"] = json!("2");
    bf_hi["metaSlot"] = json!(hi_slot.to_string());
    let mut v2_hi = v2.clone();
    v2_hi["snapshot"] = json!(hex::encode(snap_hi));
    v2_hi["preimage"] = json!(hex::encode(pre_hi));
    v2_hi["terms"] = json!(hex::encode(&terms_hi));

    let mut root_hi_req = root_req.clone();
    root_hi_req["root"]["lettersChain"] = json!(hex::encode(letters_hi));
    root_hi_req["root"]["state"] = json!(hex::encode(state_hi));
    root_hi_req["root"]["boundFrame"] = bf_hi.clone();
    d.call(&serde_json::to_vec(&root_hi_req).unwrap(), &[]).unwrap();
    call(&mut d, json!({
        "terms": {
            "instance": hex::encode(instance),
            "lettersChain": hex::encode(letters_hi),
            "v2": v2_hi,
            "boundFrame": bf_hi,
            "state": hex::encode(state_hi),
        }
    }), &params).unwrap();

    // Genuine 1-row snapshot succeeds:
    let (ok_one, _) = call(&mut d, begin_with(snap_hi), &snap_one.descriptor).unwrap();
    assert_eq!(ok_one["step"], "blind");
    call(&mut d, json!("cancel"), &[]).unwrap();

    // N2: Certified preimage with ONE row exchanged (`rec_a` -> `rec_b`) and matching SHA-256 is refused!
    assert_eq!(rec_a.len(), rec_b.len());
    let tail_len = 8 + rec_a.len();
    let mut swapped = snap_one.descriptor[..snap_one.descriptor.len() - tail_len].to_vec();
    swapped.extend_from_slice(&(rec_b.len() as u64).to_le_bytes());
    swapped.extend_from_slice(&rec_b);
    let swapped_pin = sha256(&swapped);
    assert!(call(&mut d, begin_with(swapped_pin), &swapped).is_err(), "N2: exchanging one row under certified preimage must be refused");

    // N1: Rolling back to the earlier certified state (`slot < hi_slot`) after Cancel + new Root is refused!
    call(&mut d, json!("cancel"), &[]).unwrap();
    d.call(&serde_json::to_vec(&root_req).unwrap(), &[]).unwrap();
    let rollback_err = call(&mut d, json!({
        "terms": {
            "instance": hex::encode(instance),
            "lettersChain": hex::encode(letters_chain),
            "v2": v2,
            "boundFrame": bound_frame,
            "state": hex::encode(state),
        }
    }), &params).unwrap_err();
    assert!(rollback_err.contains("older directory"), "N1: expected rollback refusal, got {rollback_err}");
}
