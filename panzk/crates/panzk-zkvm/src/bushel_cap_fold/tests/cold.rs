//! Restore in another process with public deployment pins only. The test harness
//! stands in for an authenticated checkpoint source and a trusted configuration.
use super::*;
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

fn base(deployment: &[u8]) -> BushelHost<ZkUniformBlindVcAuthenticator, AnyFloor> {
    let profile = BinZkProfile::Everyday80;
    let mut r = WireReader::new(deployment).unwrap();
    let [issuer, admin, payer, payee] =
        std::array::from_fn(|_| PqVerifierKey::mldsa44(r.blob(1312).unwrap().to_vec()).unwrap());
    let root = UniformCapRecord::root(payer.party_id(), 0, 1000, 1000, u64::MAX, [1, 2]);
    let mut auth = ZkUniformBlindVcAuthenticator::new(issuer, r.arr().unwrap(), profile).unwrap();
    auth.pin_issuer_snapshot(r.arr().unwrap(), 7);
    for (id, key) in [(ADMIN, admin), (PAYER, payer), (PAYEE, payee)] {
        auth.enroll(id, key).unwrap();
    }
    auth.pin_root(PAYER, &root, GrantScope::Object(TAB_BUSHEL, 1))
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
    let digest = terms.digest();
    base.register_pqtlsn_oracle_caveat(terms, r.blob(4096).unwrap())
        .unwrap();
    r.end().unwrap();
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
