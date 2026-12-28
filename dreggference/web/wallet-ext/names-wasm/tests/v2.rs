// SPDX-License-Identifier: AGPL-3.0-or-later
mod shown;
use dsig_realcrypto::sha256::sha256;
use oblivious_naming::{
    ledger,
    living::{LivingPrincipalRecord, RoutedCapSlot::*},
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
            ShieldedPay { address: Box::new(oblivious_naming::PaymentAddress([11; 1584])), fmd_detect_tag: [12; 32], pool_home: [13; 32] },
            WalletAuthority { charter_home: [3; 32], charter_digest: [4; 32] },
            ExternalChainVoucher { chain_id: 1, scheme_tag: 2, external_addr: [5; 32], vk_digest: [6; 32] },
            ExternalChainVoucher { chain_id: 501, scheme_tag: 1, external_addr: [7; 32], vk_digest: [8; 32] },
            AgentSoonPort { agent_home: [9; 32], constraint_book_vk: [10; 50], ops_mask: 7 },
            AnonymousGuardianSchedule { commitment_bytes: [15; 56] },
            SubDirectoryMount { segment: "shop".into(), child_owner_root: [16; 32], child_path: "shop".into(), attenuated_ops_mask: 5 },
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
            assert!(!result.to_string().contains("private"), "a label is no page's to show before its owner is known");
            assert_eq!(result["payment"], "0b".repeat(1584));
            if route == "pay" { assert_eq!(result["endpoint"]["address"], "0b".repeat(1584)); }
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
        for n in [1u8, 2, 3, 5] {
            let issuer = RateIssuer::new([99; 32]);
            let admission = RateTokenAdmission::new(7, issuer.issuer_pin());
            let token = issuer.issue(7, &[0, 1], [n; 32]).unwrap();
            let mut op = json!({"begin":{"instance":"00".repeat(32), "locator":locator,
                "random":hex::encode([n; 32]),"committee":hex::encode(setup.public.key_commit()),
                "token":hex::encode(&token.to_bytes()[..])}});
            if n == 5 {
                let (_,owner) = call(&mut d,json!({"ticket":{"random":"31".repeat(32),"seats":[0,1]}}),&[]).unwrap();
                let grant = issuer.lease(7,&[0,1],&owner,[9;32]).unwrap();
                op["begin"].as_object_mut().unwrap().remove("token");
                op["begin"]["grant"] = json!(hex::encode(grant));
            }
            let (_, wire) = call(&mut d, op, &params).unwrap();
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
                if n == 5 {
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
                        assert!(v["webTag"].is_null());
                        let field = |k: &str| hex::decode(v[k].as_str().unwrap()).unwrap().try_into().unwrap();
                        assert_eq!(v["statement"].as_str(), v["locatorMessage"].as_str(), "global statement must equal Registration::statement");
                        assert!(oblivious_naming::toprf::GlobalToken::verify(&setup.public, &field("nameKey"),
                            &field("statement"), &hex::decode(v["attestation"].as_str().unwrap()).unwrap()));
                    } else {
                        assert!(v["attestation"].is_null() && v["statement"].is_string()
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
        assert!(v["webChallenge"].is_string() && v["webTag"].is_string());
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

/// A snapshot is read only as the directory that the account's own state opens to, and what a lease costs only as the account's key has it.
#[test]
fn a_snapshot_is_of_the_directory_that_the_account_commits_to() {
    let n = shown::Network::new();
    let (alice, bob, other) = (n.record("alice", 1, 1, 1), n.record("bob", 2, 2, 1), n.record("alice", 1, 9, 1));
    let s = n.shows(&[alice.clone(), bob], 0);
    let mut d = Desk::default();
    let begins = |d: &mut Desk, pin: &[u8; 32], b: &[u8]| call(d, n.begin("alice", pin), b).map(|(v, _)| v["step"].clone());
    let snapshot = &s.server.descriptor;
    d.call(&serde_json::to_vec(&json!({ "root": s.root })).unwrap(), &[]).unwrap();
    assert!(begins(&mut d, &s.pin, snapshot).is_err(), "before the terms");

    // What a lease costs, in every part, and what the frame says of the directory's own state.
    for at in ["treasury", "lamports", "slots", "graceSlots", "meta", "mailRoot", "v2Chain", "metaSlot", "mailCount", "liveCount"] {
        let mut t = s.terms.clone();
        let v = &mut t["boundFrame"][at];
        *v = if v.as_str().unwrap().len() == 64 { json!("0a".repeat(32)) } else { json!((v.as_str().unwrap().parse::<u64>().unwrap() + 1).to_string()) };
        assert!(call(&mut d, json!({ "terms": t }), &n.params).is_err(), "{at}");
    }
    let mut t = s.terms.clone();
    // A byte that nothing but the digest of the whole is of.
    let mut pre = hex::decode(t["v2"]["preimage"].as_str().unwrap()).unwrap();
    pre[120] ^= 1;
    t["v2"]["preimage"] = json!(hex::encode(pre));
    assert!(call(&mut d, json!({ "terms": t }), &n.params).is_err(), "another preimage");
    assert!(begins(&mut d, &s.pin, snapshot).is_err(), "no terms were good");
    call(&mut d, json!({ "terms": s.terms }), &n.params).unwrap();

    assert_eq!(begins(&mut d, &s.pin, snapshot).unwrap(), "blind");
    call(&mut d, json!("cancel"), &[]).unwrap();
    // Another directory of the same committee under its own good digest, before and after a look-up was given up; and this one with one record exchanged.
    let forged = n.shows(&[other.clone()], 0);
    let at = snapshot.windows(alice.len()).position(|w| w == alice).unwrap();
    let mut swapped = snapshot.clone();
    swapped[at..at + other.len()].copy_from_slice(&other);
    for bad in [&forged.server.descriptor, &swapped] {
        assert!(begins(&mut d, &sha256(bad), bad).is_err());
    }
    assert!(begins(&mut d, &forged.pin, snapshot).is_err(), "a digest of something else");
    let found = n.finds(&mut d, &s, "alice").unwrap();
    assert_eq!((&found["account"], &found["sequence"]), (&json!("01".repeat(32)), &json!("1")));

    // Down from a name in the pinned snapshot: nothing goes out, and the look-up leaves a receipt.
    let walk = |path: Value, slot: &str| json!({ "walk": { "path": path, "slot": slot, "batch": "9", "opening": "" } });
    let (_, blind) = call(&mut d, n.begin("alice", &s.pin), snapshot).unwrap();
    call(&mut d, json!("unblind"), &n.evaluates(&blind)).unwrap();
    let (got, receipt) = call(&mut d, walk(json!([]), "pay"), &[]).unwrap();
    let first = receipt.clone();
    assert_eq!((&got["place"]["sequence"], &got["end"]["slot"]), (&json!("1"), &json!("pay")));
    assert_eq!(got["end"]["address"], got["place"]["payment"]);
    assert_eq!(call(&mut d, walk(json!(["shop"]), ""), &[]).unwrap().0["ended"], json!({ "at": 1, "why": "noMount" }));
    // A receipt without the header it is under shows nothing.
    let nothing = "00".repeat(dsig_solana_wire::bridge_vault::HEADER_BYTES);
    assert!(call(&mut d, json!({ "check": { "header": nothing } }), &receipt).unwrap_err().contains("another batch"));
    // A secret name's receipt does not have the name in it.
    let begin = json!({ "begin": { "instance": n.begin("alice", &s.pin)["begin"]["instance"], "random": "44".repeat(32), "pin": hex::encode(s.pin),
        "locator": { "kind": "ScopedSecret", "salt": "45".repeat(32), "path": "private/desk" } } });
    assert_eq!(call(&mut d, begin, snapshot).unwrap().0["step"], "ready");
    let (none, receipt) = call(&mut d, walk(json!([]), ""), &[]).unwrap();
    assert_eq!(none["ended"]["why"], "absent");
    assert!(!receipt.windows(7).any(|w| w == b"private"));
    call(&mut d, json!("cancel"), &[]).unwrap();

    // The committee is asked once for a handle. The next look is ready at once, in a later directory too, and shows the same with a receipt that checks as the first did.
    let recall = |name: &str, pin: &[u8; 32]| { let b = n.begin(name, pin); json!({ "recall": b["begin"] }) };
    assert_eq!(call(&mut d, recall("bob", &s.pin), snapshot).unwrap().0["step"], "unknown");
    assert!(call(&mut d, walk(json!([]), ""), &[]).is_err(), "nothing is ready after that");
    assert_eq!(call(&mut d, recall("alice", &s.pin), snapshot).unwrap().0["step"], "ready");
    let (again, shown) = call(&mut d, walk(json!([]), "pay"), &[]).unwrap();
    assert_eq!((&again["place"], &again["end"], &shown), (&got["place"], &got["end"], &first));
    assert!(call(&mut d, recall("alice", &[7; 32]), snapshot).is_err(), "another snapshot than the pinned one");
    call(&mut d, json!("cancel"), &[]).unwrap();
    let edited = n.shows(&[alice.clone()], 1);
    let mut e = Desk::default();
    n.takes(&mut e, &edited);
    assert_eq!(call(&mut e, recall("alice", &edited.pin), &edited.server.descriptor).unwrap().0["step"], "unknown", "another reader's look is not this one's");

    // An answer that was altered opens nothing, and spends the question.
    let (_, blind) = call(&mut d, n.begin("alice", &s.pin), snapshot).unwrap();
    call(&mut d, json!("unblind"), &n.evaluates(&blind)).unwrap();
    let (_, q) = call(&mut d, json!({"ask":{"random":"02".repeat(32)}}), &[]).unwrap();
    let mut reply = s.server.answer(&q).unwrap();
    reply[0] ^= 1;
    assert!(call(&mut d, json!("finish"), &reply).is_err());
    reply[0] ^= 1;
    assert!(call(&mut d, json!("finish"), &reply).is_err());

    // A later state, and then the one of before, which had a good certificate too.
    let ahead = n.shows_edited(&[alice.clone()], 5, 6);
    call(&mut d, json!("cancel"), &[]).unwrap();
    d.call(&serde_json::to_vec(&json!({ "root": ahead.root })).unwrap(), &[]).unwrap();
    assert!(call(&mut d, json!({ "terms": ahead.terms }), &n.params).is_err(), "an edit after the directory's own slot");
    let late = n.shows(&[alice], 5);
    n.takes(&mut d, &late);
    assert!(begins(&mut d, &s.pin, snapshot).is_err(), "the snapshot of before");
    call(&mut d, json!("cancel"), &[]).unwrap();
    d.call(&serde_json::to_vec(&json!({ "root": s.root })).unwrap(), &[]).unwrap();
    assert!(call(&mut d, json!({ "terms": s.terms }), &n.params).unwrap_err().contains("older directory"));
}
