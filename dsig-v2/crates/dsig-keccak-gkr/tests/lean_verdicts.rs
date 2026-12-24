// SPDX-License-Identifier: AGPL-3.0-or-later
//! This crate's verifier and the Lean one that `keccakGkr_sound` is about (`Dsig.Piop.KeccakGkrVerify.verifyT_eq`) say the
//! same of the same bytes: `artifacts/lean_verdicts.txt` has proofs, words of them to change, and what Lean said of each
//! (`scripts/emit-all dsig/keccak-gkr-verdicts`).

use dsig_binfield::{BinExt, BinTranscript, ChallengeField};
use dsig_keccak_gkr::{Boundary, GkrField, GkrProof, verify_in};

const PATH: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/lean_verdicts.txt");

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

/// `no`, or `ok` and the words of the output claim's point and value and of the input claim's.
fn verdict<E: GkrField>(context: &[u8], statement: &[u8], bytes: &[u8]) -> String {
    let proof = GkrProof::<E>::decode(bytes).expect("the shape is untouched");
    let claims = verify_in(proof.variant(), proof.num_instances(), statement, &proof, &mut BinTranscript::new(context));
    let Ok(claims) = claims else { return "no".into() };
    let [output, input] = claims.as_slice() else { panic!("{} claims", claims.len()) };
    assert_eq!((output.table, input.table), (Boundary::Output, Boundary::Input));
    let mut said = String::from("ok");
    for e in output.point.iter().chain([&output.value]).chain(&input.point).chain([&input.value]) {
        ChallengeField::to_bytes(*e).as_ref().chunks_exact(8).for_each(|w| said += &format!(" {:x}", u64::from_le_bytes(w.try_into().unwrap())));
    }
    said
}

#[test]
fn lean_and_rust_say_the_same_of_every_proof() {
    let text = std::fs::read_to_string(PATH).unwrap_or_else(|e| panic!("{PATH}: {e} (scripts/emit-all dsig/keccak-gkr-verdicts)"));
    let (mut case, mut accepted, mut refused) = (None, 0, 0);
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("proof ") {
            let [name, bits, context, statement, proof] = rest.split(' ').collect::<Vec<_>>().try_into().expect("a proof");
            case = Some((name, bits, unhex(context), unhex(statement), unhex(proof)));
            continue;
        }
        let (name, bits, context, statement, proof) = case.as_ref().expect("a proof first");
        let (word, lean) = line.strip_prefix("change ").and_then(|l| l.split_once(' ')).expect("a change and a verdict");
        let mut proof = proof.clone();
        if word != "-" {
            proof[8 * word.parse::<usize>().unwrap()] ^= 1;
        }
        let rust = match *bits {
            "320" => verdict::<BinExt>(context, statement, &proof),
            "192" => verdict::<dsig_binfield::BinExt192>(context, statement, &proof),
            b => panic!("a field of {b} bits"),
        };
        assert_eq!(rust, lean, "{name}, word {word}");
        assert_eq!(lean == "no", word != "-", "{name}, word {word}");
        *(if lean == "no" { &mut refused } else { &mut accepted }) += 1;
    }
    assert!(accepted == 4 && refused >= 40, "{accepted} accepted, {refused} refused");
}
