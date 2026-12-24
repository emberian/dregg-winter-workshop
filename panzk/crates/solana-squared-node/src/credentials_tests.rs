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
