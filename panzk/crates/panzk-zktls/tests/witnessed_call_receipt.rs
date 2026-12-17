//! The witnessed-call fixture: a real `pqtlsn-receipt/6` from pqtlsn's two-party authenticated
//! engine against its offline TLS 1.3 test server (`tests/fixtures/pqtlsn/witnessed-call.*`, provenance in
//! `panzk_zktls::pqtlsn_receipt`), checked as a verifier checks it under the pinned seat keys.

use panzk_zktls::pqtlsn_receipt::pqtlsn_wire::receipt::Receipt;
use panzk_zktls::pqtlsn_receipt::pqtlsn_wire::statement::Release;
use panzk_zktls::pqtlsn_receipt::{request_commitment, response_commitment, verify_chain, verify_receipt, witness};

const RECEIPT: &[u8] = include_bytes!("fixtures/pqtlsn/witnessed-call.pqtlsn");
const PINS: &str = include_str!("fixtures/pqtlsn/witnessed-call.pins.hex");
const ROOT: &[u8] = include_bytes!("fixtures/pqtlsn/witnessed-call.root.der");

fn pins() -> Vec<[u8; 32]> {
    PINS.lines()
        .map(|l| {
            let b: Vec<u8> = (0..l.len()).step_by(2).map(|i| u8::from_str_radix(&l[i..i + 2], 16).unwrap()).collect();
            b.try_into().unwrap()
        })
        .collect()
}

#[test]
fn witnessed_call_receipt_verifies_and_its_records_reproduce_the_signed_commitments() {
    let v = verify_receipt(RECEIPT, &pins()).expect("the fixture verifies under its pinned seats");
    assert_eq!(v.server_name, b"api.anthropic.com");
    assert_eq!(v.statement.core.group, 0x11EC);
    assert_eq!(v.statement.core.suite, 0x1303);
    assert_eq!(v.statement.engine, 1, "the authenticated engine");
    assert_eq!(request_commitment(&v.statement.core.sid, &v.receipt.request_records).unwrap(), v.statement.core.req_commit);
    let Release::Relayed { resp_commit } = v.statement.release else { panic!("a relayed release") };
    assert_eq!(response_commitment(&v.statement.core.sid, &v.receipt.response_records).unwrap(), resp_commit);
    assert!(v.receipt.response_records.len() >= 7, "a ticket, at least five data records and the close_notify");

    let response = v.response.as_ref().expect("SATS_0 is disclosed");
    assert!(response.close_notify);
    assert!(response.plaintext.starts_with(b"HTTP/1.1 200 OK\r\n"));
    let request = v.request.as_ref().expect("CATS_0 is disclosed");
    assert!(request.plaintext.starts_with(b"POST /v1/messages HTTP/1.1\r\nHost: api.anthropic.com\r\n"));

    verify_chain(&v, &[ROOT.to_vec()]).expect("the chain validates to the test root at the statement's time");

    let (instance, records) = witness(&v).unwrap();
    assert_eq!(instance.statement, v.statement_bytes);
    assert_eq!(records.response_records, v.receipt.response_records);
    assert_eq!(records.spki_sha256, v.server_key);
}

#[test]
fn a_changed_response_record_byte_no_longer_matches_the_signed_commitment() {
    let mut r = Receipt::from_bytes(RECEIPT).unwrap();
    let rec = &mut r.response_records[2];
    rec[10] ^= 1;
    let changed = r.to_bytes();
    let err = verify_receipt(&changed, &pins()).unwrap_err();
    assert!(format!("{err:?}").contains("response records are not the ones the seats committed to"), "{err:?}");
}

#[test]
fn other_seat_pins_are_not_accepted() {
    let mut p = pins();
    p[0][0] ^= 1;
    assert!(verify_receipt(RECEIPT, &p).is_err());
}
