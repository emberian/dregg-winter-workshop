//! Restore in another process with public deployment pins only. The test harness
//! stands in for an authenticated checkpoint source and a trusted configuration.
use super::*;
use crate::spined::{
    SpineRpcClient, Spined, SpinedGenesis, TurnVerdict,
    delegation::{Deployment, request_id},
};
use crate::{
    bushel_host::ThirdPartyCaveat,
    uniform_blind_vc::{
        UniformBlindVcPresentation, UniformCapRecord, decode_folded_call, encode_folded_call,
    },
    wire::{MAX_WIRE_BYTES, WireReader, WireWriter},
    zktls_oracle::tests::pqtlsn::{quote_template, quote_terms},
};
use dsig_binfield::BinZkProfile;
use panzk_zktls::{PqSeatPin, PqSeatScheme, PqTlsnCommittee};
use std::io::{Read, Write};
use std::process::{Command, Stdio};

const RESULT: &str = "COLD_FOLDED_CALL_CHECKED";

pub(super) fn check(
    deployment: &[u8],
    before: &(Vec<u8>, Digest50),
    call: &SignedCall<UniformBlindVcPresentation>,
    after: &(Vec<u8>, Digest50),
    replay: bool,
) {
    let packet = encode_folded_call(call).unwrap();
    eprintln!(
        "Everyday80 cold host, replay {replay}, deployment {} B, snapshot {} -> {} B, call {} B",
        deployment.len(),
        before.0.len(),
        after.0.len(),
        packet.len()
    );
    let mut w = WireWriter::new();
    w.blob(deployment);
    w.blob(&before.0);
    w.blob(&packet);
    w.raw(&before.1);
    w.raw(&after.1);
    w.flag(replay);
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "bushel_cap_fold::tests::cold::consume",
            "--ignored",
            "--nocapture",
            "--test-threads=1",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(&w.finish()).unwrap();
    let output = child.wait_with_output().unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success() && stdout.contains(RESULT),
        "{stdout}"
    );
}

fn deployment(bytes: &[u8], initial: Digest50) -> Deployment {
    let profile = BinZkProfile::Everyday80;
    let mut r = WireReader::new(bytes).unwrap();
    let [issuer, admin, payer, payee]: [[u8; 1312]; 4] =
        std::array::from_fn(|_| r.blob(1312).unwrap().try_into().unwrap());
    let mut genesis = SpinedGenesis::new(crate::bushel_host::DEFAULT_LOCAL_HOST_ID, ADMIN);
    genesis.principals = vec![(ADMIN, admin), (PAYER, payer), (PAYEE, payee)];
    genesis.nft_depth = 6;
    genesis.tct_log2_capacity = 8;
    let holder = PqVerifierKey::mldsa44(payer.to_vec()).unwrap().party_id();
    let root = UniformCapRecord::root(holder, 0, 1000, 1000, u64::MAX, [1, 2]);
    let registry = r.arr().unwrap();
    let credentials = r.arr().unwrap();
    let pins = (0..4)
        .map(|_| PqSeatPin {
            scheme: PqSeatScheme::MlDsa87,
            key_hash: r.arr().unwrap(),
        })
        .collect();
    let committee = PqTlsnCommittee::new(2, pins).unwrap();
    let condition = ThirdPartyCaveat {
        verifier: ADMIN,
        caveat_id: 191,
    };
    let terms = quote_terms(
        ADMIN,
        condition.caveat_id,
        committee,
        Some(quote_template()),
        profile,
    );
    let registration = r.blob(4096).unwrap().to_vec();
    r.end().unwrap();
    Deployment {
        genesis,
        issuer,
        registry,
        credentials,
        min_epoch: 7,
        owner: PAYER,
        root,
        object: (TAB_BUSHEL, 1),
        terms,
        registration,
        initial,
    }
}

fn base(bytes: &[u8]) -> BushelHost<ZkUniformBlindVcAuthenticator, AnyFloor> {
    let d = deployment(bytes, [0; 50]);
    let profile = d.terms.profile;
    let issuer = PqVerifierKey::mldsa44(d.issuer.to_vec()).unwrap();
    let mut auth = ZkUniformBlindVcAuthenticator::new(issuer, d.registry, profile).unwrap();
    auth.pin_issuer_snapshot(d.credentials, d.min_epoch);
    for (id, key) in d.genesis.principals {
        auth.enroll(id, PqVerifierKey::mldsa44(key.to_vec()).unwrap())
            .unwrap();
    }
    auth.pin_root(PAYER, &d.root, GrantScope::Object(TAB_BUSHEL, 1))
        .unwrap();
    let mut base = BushelHost::new(
        auth,
        AnyFloor,
        class(),
        AnchorView {
            root_era: 0,
            now_era: 0,
        },
    )
    .with_zk_profile(profile);
    assert!(base.bind_pay_vaults(*base.host_id()));
    let condition = ThirdPartyCaveat {
        verifier: ADMIN,
        caveat_id: 191,
    };
    let digest = d.terms.digest();
    base.register_pqtlsn_oracle_caveat(d.terms, &d.registration)
        .unwrap();
    base.require_delegated_oracle(PAYER, (TAB_BUSHEL, 1), condition, &digest)
        .unwrap();
    base
}

#[test]
#[ignore = "subprocess driven by everyday80_folded_delegation_and_private_api_evidence_settle_one_tab_action"]
fn consume() {
    let mut input = Vec::new();
    std::io::stdin()
        .lock()
        .take(MAX_WIRE_BYTES as u64 + 1)
        .read_to_end(&mut input)
        .unwrap();
    let mut r = WireReader::new(&input).unwrap();
    let configured = base(r.blob(MAX_WIRE_BYTES).unwrap());
    let before = r.blob(MAX_WIRE_BYTES).unwrap();
    let packet = r.blob(MAX_WIRE_BYTES).unwrap();
    let latest = r.arr::<50>().unwrap();
    let expected = r.arr::<50>().unwrap();
    let replay = r.flag().unwrap();
    r.end().unwrap();

    let mut host = BushelHost::restore_checkpoint(&configured, before, &latest).unwrap();
    assert_eq!(host.snapshot_bytes().unwrap(), before);
    assert_eq!(host.discharge_consumed(ADMIN, 73), replay);
    let call = decode_folded_call(packet).unwrap();
    assert_eq!(encode_folded_call(&call).unwrap(), packet);
    if !replay {
        // Restoring state cannot revive a delegation the new verifier no
        // longer accepts. Keep the saved oracle rules and rotate the root.
        let mut rotated = configured.clone();
        rotated.authenticator_mut().set_registry_root([0x66; 32]);
        let mut fresh = BushelHost::restore_checkpoint(&rotated, before, &latest).unwrap();
        assert_eq!(
            fresh.submit(&call).unwrap().refusal(),
            Some(Refusal::Auth(AuthFailure::BadAuthorityProof))
        );
        assert!(!fresh.discharge_consumed(ADMIN, 73));
        assert_eq!(fresh.tab(TAB_BUSHEL, 1).unwrap().settled, 0);
    }
    let result = host.submit(&call).unwrap();
    if replay {
        assert_eq!(
            result.refusal(),
            Some(Refusal::Auth(AuthFailure::DischargeReplayed))
        );
    } else {
        assert!(result.accepted().is_some());
    }
    assert!(host.discharge_consumed(ADMIN, 73));
    assert_eq!(host.tab(TAB_BUSHEL, 1).unwrap().settled, 350);
    assert_eq!(host.export_checkpoint().unwrap().1, expected);
    println!("{RESULT}");
}

pub(super) fn durable(
    public: &[u8],
    before: &(Vec<u8>, Digest50),
    call: &SignedCall<UniformBlindVcPresentation>,
    reuse: &SignedCall<UniformBlindVcPresentation>,
) {
    let dir = std::env::temp_dir().join(format!(
        "folded-spined-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir(&dir).unwrap();
    // The embedded fixture has already journaled refusals. Compare with
    // that history, not the number of successful tab operations.
    let first = BushelHost::restore_checkpoint(&base(public), &before.0, &before.1)
        .unwrap()
        .log()
        .len() as u64;
    let journal = dir.join("journal");
    let head = deployment(public, before.1)
        .create(&journal, &before.0)
        .unwrap();
    assert!(Spined::open(&journal).is_err());
    std::fs::copy(&journal, dir.join("old")).unwrap();
    std::fs::write(dir.join("head"), head).unwrap();
    for role in ["delegate", "retry", "auditor", "owner"] {
        let mut w = WireWriter::new();
        w.blob(public);
        w.blob(&before.0);
        w.raw(&before.1);
        w.raw(&head);
        w.u64(first);
        if role == "auditor" {
            w.raw(&request_id(call).unwrap());
        }
        if role == "delegate" || role == "retry" {
            w.blob(&encode_folded_call(call).unwrap());
        }
        if role == "retry" {
            w.blob(&encode_folded_call(reuse).unwrap());
        }
        let mut child = Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "bushel_cap_fold::tests::cold::participant",
                "--ignored",
                "--nocapture",
                "--test-threads=1",
            ])
            .env("FOLDED_PARTICIPANT", role)
            .env("FOLDED_DIR", &dir)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(&w.finish()).unwrap();
        let output = child.wait_with_output().unwrap();
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert!(
            output.status.success() && stdout.contains(RESULT),
            "{role}: {stdout}"
        );
    }
    // A synced frame survives an uncertain publication, but no receipt
    // may escape and this writer cannot accept any further requests.
    let d = deployment(public, before.1);
    let latest = std::fs::read(dir.join("head")).unwrap().try_into().unwrap();
    let id = request_id(call).unwrap();
    let current = d.audit(&journal, &before.0, &latest, id).unwrap();
    assert_eq!(current.head, latest);
    let position = current.tab_position().unwrap();
    assert_eq!(
        (position.sequence, position.tab.expiry, position.tab.settled),
        (3, 200, 350)
    );
    // Isolate a crash during the first acceptance on a copy of genesis.
    let copy = dir.join("old");
    let node = d
        .open(&copy, &before.0, &head, |_, _| {
            Err(std::io::Error::other("pin unavailable"))
        })
        .unwrap();
    let mut packet = vec![crate::spined::OP_SUBMIT_FOLDED];
    packet.extend(encode_folded_call(call).unwrap());
    assert!(node.handle(&packet).is_err());
    assert!(node.handle(&packet).is_err());
    assert!(node.handle(&[crate::spined::OP_QUERY_STATE]).is_err());
    drop(node);
    let audit = d.audit(&copy, &before.0, &head, id).unwrap();
    assert_ne!(audit.head, head);
    assert_eq!(
        audit.answer.as_ref().unwrap().receipt,
        current.answer.as_ref().unwrap().receipt
    );
    let interrupted = audit.tab_position().unwrap();
    assert_eq!(interrupted.spent, [(ADMIN, 73)]);
    assert_eq!(interrupted.sequence, 2);
    assert!(
        d.open(&copy, &before.0, &head, |_, _| unreachable!())
            .is_err()
    );
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
#[ignore = "fresh process for each participant in everyday80_folded_delegation"]
fn participant() {
    let dir = std::path::PathBuf::from(std::env::var_os("FOLDED_DIR").unwrap());
    let role = std::env::var("FOLDED_PARTICIPANT").unwrap();
    let path = dir.join("journal");
    let head: Digest50 = std::fs::read(dir.join("head")).unwrap().try_into().unwrap();
    let mut input = Vec::new();
    std::io::stdin()
        .take(MAX_WIRE_BYTES as u64 + 1)
        .read_to_end(&mut input)
        .unwrap();
    let mut r = WireReader::new(&input).unwrap();
    let public = r.blob(MAX_WIRE_BYTES).unwrap();
    let before = r.blob(MAX_WIRE_BYTES).unwrap();
    let initial = r.arr().unwrap();
    let origin = r.arr().unwrap();
    let first = r.u64().unwrap();
    let d = deployment(public, initial);

    if role == "auditor" {
        let bytes = std::fs::read(&path).unwrap();
        let audit = d.audit(&path, before, &origin, r.arr().unwrap()).unwrap();
        assert_eq!(audit.head, head);
        let recovered = audit.answer.as_ref().unwrap();
        assert_eq!(
            (recovered.owner, recovered.delegate, recovered.object),
            (PAYER, PAYEE, (TAB_BUSHEL, 1))
        );
        let st = &recovered.statement;
        assert_eq!(
            (st.eff_ops, st.eff_offset, st.eff_budget, st.eff_expiry),
            (SETTLE, 0, 500, 900)
        );
        assert_eq!(recovered.approvals, [(ADMIN, 73)]);
        let answer = &recovered.receipt;
        assert_eq!(answer.index, first);
        let bushel = audit.host().bushel_host();
        assert!(bushel.verify_log() && bushel.discharge_consumed(ADMIN, 73));
        assert_eq!(bushel.tab(TAB_BUSHEL, 1).unwrap().settled, 350);
        assert_eq!(bushel.log().len() as u64, first + 3);
        let position = audit.tab_position().unwrap();
        assert_eq!(position.spent, [(ADMIN, 73)]);
        assert_eq!(
            (
                position.sequence,
                position.payer_balance,
                position.payee_balance
            ),
            (2, 0, 0)
        );
        let TurnVerdict::Accepted { deltas, .. } = &answer.verdict else {
            panic!()
        };
        assert_eq!(deltas, &[(TAB_BUSHEL, 0u64.wrapping_sub(350))]);
        eprintln!("settlement deltas {deltas:?}, {position:?}");
        assert_eq!(std::fs::read(&path).unwrap(), bytes);
        eprintln!(
            "auditor recovered acceptance {} from {} journal bytes, two refusals, approval spent",
            answer.index,
            bytes.len()
        );
    } else {
        if role == "retry" {
            assert!(
                d.open(&dir.join("old"), before, &head, |_, _| unreachable!())
                    .is_err()
            );
            let mut changed = deployment(public, initial);
            changed.terms.expected_value = b"187420001".to_vec();
            assert!(
                changed
                    .open(&path, before, &head, |_, _| unreachable!())
                    .is_err()
            );
            let mut revoked = deployment(public, initial);
            revoked.registry = [0x66; 32];
            assert!(
                revoked
                    .open(&path, before, &head, |_, _| unreachable!())
                    .is_err()
            );
            assert!(
                d.open(&path, before, &origin, |_, _| unreachable!())
                    .is_err()
            );
        }
        let pin = dir.join("head");
        let node = d
            .open(&path, before, &head, move |prev, next| {
                // Single writer. The harness stands in for independent storage.
                assert_eq!(std::fs::read(&pin)?, prev);
                let tmp = pin.with_extension("new");
                let mut file = std::fs::File::create_new(&tmp)?;
                file.write_all(&next)?;
                file.sync_all()?;
                std::fs::rename(tmp, &pin)?;
                std::fs::File::open(pin.parent().unwrap())?.sync_all()
            })
            .unwrap();
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let server = node.clone();
        std::thread::spawn(move || server.serve(&listener).unwrap());
        let mut client = SpineRpcClient::connect(addr).unwrap();
        match role.as_str() {
            "delegate" => {
                let call = decode_folded_call(r.blob(MAX_WIRE_BYTES).unwrap()).unwrap();
                let outcome = client.submit_folded(&call).unwrap();
                assert!(outcome.accepted(), "{outcome:?}");
                assert_eq!(outcome.index, first);
            }
            "retry" => {
                let call = decode_folded_call(r.blob(MAX_WIRE_BYTES).unwrap()).unwrap();
                assert!(node.host().bushel_host().discharge_consumed(ADMIN, 73));
                let repeat = client.submit_folded(&call).unwrap();
                assert_eq!(
                    repeat.verdict,
                    TurnVerdict::Refused {
                        code: Refusal::Auth(AuthFailure::WrongSequence).code()
                    }
                );
                let reuse = decode_folded_call(r.blob(MAX_WIRE_BYTES).unwrap()).unwrap();
                let verdict = client.submit_folded(&reuse).unwrap().verdict;
                assert_eq!(
                    verdict,
                    TurnVerdict::Refused {
                        code: Refusal::Auth(AuthFailure::DischargeReplayed).code()
                    }
                );
                eprintln!("repeat {:?}, new sequence {verdict:?}", repeat.verdict);
            }
            "owner" => {
                let mut roll = SignedCall {
                    caller: PAYER,
                    root: PAYER,
                    authority: CallAuthority::Chain(vec![]),
                    evidence: CallEvidence::default(),
                    bushel_id: TAB_BUSHEL,
                    instance_id: 1,
                    seq: 2,
                    op: HostOp::Tab(TabOp::Roll { new_expiry: 200 }),
                    tag: vec![],
                };
                let msg = node.host().bushel_host().signing_message(&roll.message());
                // The delegate's own signature cannot stand for the owner.
                let mut delegate = TabSigner::mldsa44([PAYEE as u8 + 10; 32]);
                roll.tag = ZkCapFoldAuthenticator::tag(&mut delegate, &msg).unwrap();
                assert_eq!(
                    client.submit_turn(&roll).unwrap().verdict,
                    TurnVerdict::Refused {
                        code: Refusal::Auth(AuthFailure::BadCallTag).code()
                    }
                );
                let mut signer = TabSigner::mldsa44([PAYER as u8 + 10; 32]);
                roll.tag = ZkCapFoldAuthenticator::tag(&mut signer, &msg).unwrap();
                let outcome = client.submit_turn(&roll).unwrap();
                assert!(outcome.accepted(), "{outcome:?}");
            }
            _ => unreachable!(),
        }
        let tab = client.query_tab(TAB_BUSHEL, 1).unwrap().unwrap();
        assert_eq!(tab.cells[4], 350);
        assert_eq!(tab.cells[3], if role == "owner" { 200 } else { 100 });
        eprintln!("{role} seq {} tab {:?}", tab.seq, tab.cells);
        assert_eq!(
            std::fs::read(dir.join("head")).unwrap(),
            node.journal_head().2
        );
    }
    r.end().unwrap();
    println!("{RESULT}");
}
