//! The automaton's XOR-AND circuit decides what the automaton decides.

use panzk_passkey::{artifacts, cdj_xorand};

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex")).collect()
}

/// Every vector's clientDataJSON of `len` bytes.
fn texts(len: usize) -> Vec<(String, Vec<u8>)> {
    let all: serde_json::Value = serde_json::from_str(include_str!("../vectors/assertions.json")).expect("json");
    all.as_array()
        .unwrap()
        .iter()
        .map(|v| (v["name"].as_str().unwrap().to_string(), unhex(v["assertion"]["client_data_json"].as_str().unwrap())))
        .filter(|(_, c)| c.len() == len)
        .collect()
}

#[test]
fn the_circuit_agrees_with_the_automaton_on_the_vectors_and_their_mutations() {
    let dfa = panzk_passkey::json::DfaCo::new(artifacts::cdj_dfa(), "cdj").expect("the automaton");
    let c = cdj_xorand::circuit(132).expect("the 132-byte circuit");
    assert_eq!(c.inputs(), 8 * 132);
    let (mut acc, mut rej) = (0, 0);
    for (name, text) in texts(132) {
        // the text itself, and each single-byte change at a spread of positions and values
        let mut cases = vec![text.clone()];
        for pos in (0..132).step_by(5) {
            for v in [0x00u8, 0x22, 0x2c, 0x5c, 0x7d, 0x61, 0xc3, 0xff] {
                let mut t = text.clone();
                t[pos] = v;
                cases.push(t);
            }
        }
        for t in &cases {
            let want = dfa.accepts(t).expect("a run");
            assert_eq!(cdj_xorand::accepts(c, t), want, "{name}: the circuit and the automaton disagree on {t:02x?}");
            if want { acc += 1 } else { rej += 1 }
        }
    }
    assert!(acc > 0 && rej > 0, "both outcomes are exercised ({acc} accepted, {rej} rejected)");
}
