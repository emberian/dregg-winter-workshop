//! The automaton's XOR-AND circuit decides what the automaton decides.

use panzk_passkey::{artifacts, cdj_xorand};

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex"))
        .collect()
}

/// Every vector's clientDataJSON of `len` bytes.
fn texts(len: usize) -> Vec<(String, Vec<u8>)> {
    let all: serde_json::Value =
        serde_json::from_str(include_str!("../vectors/assertions.json")).expect("json");
    all.as_array()
        .unwrap()
        .iter()
        .map(|v| {
            (
                v["name"].as_str().unwrap().to_string(),
                unhex(v["assertion"]["client_data_json"].as_str().unwrap()),
            )
        })
        .filter(|(_, c)| c.len() == len)
        .collect()
}

#[test]
fn the_circuit_agrees_with_the_automaton_on_the_vectors_and_their_mutations() {
    let dfa = panzk_passkey::json::Automaton::new(artifacts::cdj_dfa()).expect("the automaton");
    let (mut acc, mut rej) = (0, 0);
    for len in [132, 241] {
        let c = cdj_xorand::circuit(len).expect("an emitted circuit");
        assert_eq!(c.inputs(), 8 * len);
        for (name, text) in texts(len) {
            // the text itself, and each single-byte change at a spread of positions and values
            let mut cases = vec![text.clone()];
            for pos in (0..len).step_by(5) {
                for v in [0x00u8, 0x22, 0x2c, 0x5c, 0x7d, 0x61, 0xc3, 0xff] {
                    let mut t = text.clone();
                    t[pos] = v;
                    cases.push(t);
                }
            }
            for t in &cases {
                let want = dfa.accepts(t).expect("a run");
                assert_eq!(
                    cdj_xorand::accepts(c, t),
                    want,
                    "{name}: the circuit and the automaton disagree on {t:02x?}"
                );
                if want { acc += 1 } else { rej += 1 }
            }
        }
    }
    assert!(
        acc > 0 && rej > 0,
        "both outcomes are exercised ({acc} accepted, {rej} rejected)"
    );
}

/// The circuit the prover builds for the bytes after a public prefix gives the output of the
/// Lean-emitted circuit on the whole text, for a valid text of each length, with a byte of each kind at
/// positions through the suffix.
#[test]
fn the_suffix_circuit_agrees_with_the_emitted_circuit() {
    let mut compared = 0;
    for len in [132, 241] {
        let whole = cdj_xorand::circuit(len).expect("an emitted circuit");
        let (_, text) = texts(len).into_iter().find(|(name, _)| name.starts_with("valid")).expect("a valid vector");
        let member = text.windows(14).rposition(|w| w == b"\"crossOrigin\":").expect("the fourth member");
        let prefix = &text[..member - 1];
        let suffix = panzk_passkey::glue_gen::build_cdj_xorand_after_prefix(artifacts::cdj_dfa(), prefix, len).unwrap();
        for pos in (prefix.len()..len).step_by(if len == 132 { 1 } else { 7 }) {
            for v in [0x00u8, 0x09, 0x20, 0x22, 0x2c, 0x2d, 0x30, 0x3a, 0x5b, 0x5c, 0x5d, 0x61, 0x74, 0x7b, 0x7d, 0xc3, 0xff] {
                let mut t = text.clone();
                t[pos] = v;
                assert_eq!(
                    cdj_xorand::accepts(&suffix, &t[prefix.len()..]),
                    cdj_xorand::accepts(whole, &t),
                    "position {pos}, byte {v:#04x}"
                );
                compared += 1;
            }
        }
    }
    assert!(compared > 600, "{compared}");
}

/// A text the automaton rejects, accepted by flipping one row of the last byte: the circuit
/// refuses the assignment because exactly that row fails, so the circuit without that one row
/// accepts it. This shows that row is needed for this text; it does not show every row is.
#[test]
fn accepting_a_rejected_text_needs_a_false_transition_row() {
    let dfa = panzk_passkey::json::Automaton::new(artifacts::cdj_dfa()).expect("the automaton");
    let c = cdj_xorand::circuit(132).expect("the 132-byte circuit");
    let (_, mut text) = texts(132).into_iter().find(|(n, _)| n == "valid").expect("the valid vector");
    // Replace the closing brace: no JSON text ends this way.
    *text.last_mut().unwrap() = b'x';
    assert!(!dfa.accepts(&text).unwrap() && !cdj_xorand::accepts(c, &text), "both reject the text");
    let honest = c.eval(&cdj_xorand::inputs(&text));
    let rows = c.rows();
    // The last byte's pair rows are among the final rows; a flip there changes only the output.
    let found = (rows.len() - 1200..rows.len()).find_map(|k| {
        let mut w = honest.clone();
        let o = rows[k].out as usize;
        w[o] = !w[o];
        let ok_elsewhere = rows.iter().enumerate().all(|(i, r)| i == k || r.holds(&w));
        (ok_elsewhere && c.output_bits(&w)[0]).then_some((k, w))
    });
    let (k, w) = found.expect("one flipped transition row accepts the rejected text");
    assert!(!c.sat(&w), "the real circuit refuses the assignment");
    assert!(!rows[k].holds(&w) && rows.iter().enumerate().all(|(i, r)| i == k || r.holds(&w)), "exactly row {k} fails");
}
