// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;

#[test]
fn a_vote_has_its_admission() {
    let Ok(MempoolAction::Door { act: DoorAct::Vote { poll, choice, admission_hex } }) = vote(br#"{"poll":"1","choice":0,"admission":"abcd"}"#) else { panic!("a vote") };
    assert_eq!((poll, choice, admission_hex.as_str()), (1, 0, "abcd"));
}
