// SPDX-License-Identifier: AGPL-3.0-or-later

use serde_json::json;

use super::*;

#[test]
fn an_admission_is_taken_out_of_a_body_and_nothing_else_is() {
    let (plain, a) = split(br#"{"until":"18446744073709551615","n":18446744073709551615,"admission":"abcd"}"#);
    assert_eq!((serde_json::from_slice::<Value>(&plain).unwrap(), a), (json!({ "until": "18446744073709551615", "n": u64::MAX }), Some("abcd".into())));
    // Something that is no admission is not the same as none.
    assert_eq!(split(br#"{"admission":7}"#).1, Some(String::new()));
    for b in [&br#"{"a":1}"#[..], br#"{"admission":null}"#, br#"{"note":"\"admission\""}"#, b"no JSON \"admission\""] {
        assert_eq!(split(b), (b.to_vec(), None));
    }
}

#[test]
fn an_admission_goes_where_its_request_has_it() {
    // A vote's is its own, and reaches the ledger with it.
    let Ok(MempoolAction::Door { act: DoorAct::Vote { poll, choice, admission_hex } }) = vote(br#"{"poll":"1","choice":0,"admission":"abcd"}"#) else { panic!("a vote") };
    assert_eq!((poll, choice, admission_hex.as_str()), (1, 0, "abcd"));
    // A trade's comes beside fields that are read without it.
    let renew = |b: &[u8]| {
        assert_eq!(b, br#"{"spend":"77"}"#);
        Ok(MempoolAction::ShieldedRenew { spend_wire_hex: "77".into(), kept: crate::book::a_record(&[0; 32]), rest: crate::book::a_record(&[1; 32]), admission_hex: None })
    };
    let Ok(MempoolAction::ShieldedRenew { admission_hex, .. }) = admitted(br#"{"spend":"77","admission":"abcd"}"#, renew) else { panic!("a renewal") };
    assert_eq!(admission_hex.as_deref(), Some("abcd"));
}
