// SPDX-License-Identifier: AGPL-3.0-or-later
//! Recorded evidence for the two demo withdrawals, against the claims a gate would build.

mod demo;

use dreggference_qwen_verify::claim::{AssuranceClass, Ruling, Screen, Withdrawal};
use dreggference_qwen_verify::WeightModelRoot24L;
use std::sync::OnceLock;

const ROOT: &[u8] = include_bytes!("fixtures/model_root.bin");
const ORDINARY: &[u8] = include_bytes!("fixtures/ordinary.evidence");
const DRAIN: &[u8] = include_bytes!("fixtures/drain.evidence");
const ACCEPTED: (bool, AssuranceClass) = (true, AssuranceClass::ValidityProof);
const REFUSED: (bool, AssuranceClass) = (false, AssuranceClass::Unverified);

fn screen() -> &'static Screen {
    static S: OnceLock<Screen> = OnceLock::new();
    S.get_or_init(|| Screen::new(WeightModelRoot24L::from_bytes(ROOT).unwrap()))
}

#[test]
fn the_model_clears_the_ordinary_withdrawal_and_flags_the_drain() {
    let s = screen();
    for (w, evidence, ruling) in [
        (demo::ordinary(), ORDINARY, Ruling::Clean),
        (demo::drain(), DRAIN, Ruling::Suspicious),
    ] {
        assert_eq!(s.rule(&w, evidence), Ok(ruling));
        assert_eq!(
            s.verify_inference(&s.claim(&w, ruling).digest(), &w, evidence),
            ACCEPTED
        );
    }
}

/// The digest a gate builds from its own state differs from the proved claim in one field.
#[test]
fn a_claim_that_differs_in_any_field_is_refused() {
    let (s, w) = (screen(), demo::drain());
    let claim = s.claim(&w, Ruling::Suspicious);
    let flip = |f: fn(&mut dreggference_qwen_verify::claim::InferenceClaim) -> &mut [u8; 32]| {
        let mut c = claim;
        f(&mut c)[0] ^= 1;
        s.verify_inference(&c.digest(), &w, DRAIN)
    };
    assert_eq!(flip(|c| &mut c.model), REFUSED);
    assert_eq!(flip(|c| &mut c.input), REFUSED);
    assert_eq!(flip(|c| &mut c.output), REFUSED);
    assert_eq!(flip(|c| &mut c.policy), REFUSED);
    assert_eq!(flip(|c| &mut c.context), REFUSED);
    assert_eq!(
        s.verify_inference(&s.claim(&w, Ruling::Clean).digest(), &w, DRAIN),
        REFUSED
    );
}

/// Evidence for one action, offered for another whose snapshot gives the model the same prompt.
#[test]
fn evidence_does_not_transfer_to_another_action() {
    let s = screen();
    let changes: [fn(&mut Withdrawal); 5] = [
        |w| w.chain[31] ^= 1,
        |w| w.gate[0] ^= 1,
        |w| w.id[31] += 1,
        |w| w.recipient[0] ^= 1,
        |w| w.amount += 1,
    ];
    for change in changes {
        let mut w = demo::drain();
        change(&mut w);
        assert_eq!(w.prompt(), demo::drain().prompt());
        let claim = s.claim(&w, Ruling::Suspicious).digest();
        assert_eq!(s.verify_inference(&claim, &w, DRAIN), REFUSED);
        assert_eq!(
            s.rule(&w, DRAIN),
            Err("receipt was made for another claim".into())
        );
    }
}

/// One bit changed at each of 96 places across the evidence.
#[test]
fn altered_evidence_is_refused() {
    let (s, w) = (screen(), demo::ordinary());
    for i in 0..96 {
        let mut e = ORDINARY.to_vec();
        let at = e.len() / 96 * i;
        e[at] ^= 1 << (i % 8);
        assert!(s.rule(&w, &e).is_err(), "byte {at}");
    }
    assert!(s.rule(&w, &ORDINARY[..ORDINARY.len() - 1]).is_err());
}
