//! `dsig_agg::qax` against the Lean scheme: every signature `Solana.QAx.sign` makes and every
//! verdict `Solana.QAx.verify` gives in `tests/vectors/qax/qax.vectors` (written by the Lean
//! emitter `qax-vectors-emit`, `scripts/emit-all panzk/qax-vectors`), for `tiny` over both hashes
//! and the `ax192`, `q160` and `q128` presets at a height-3 tree, and the certificate's call layout of
//! each signed vote against `Solana.QAx.qaxCalls` (`panzk/lean/Solana/QAxCert.lean`).

use dsig_agg::qax::{Hash, KeyPair, Kinds, Params, calls, hint_of, message, verify};
use dsig_agg::wiring::encode_calls;
use dsig_field::keccak::keccak256;

fn unhex(s: &str) -> Vec<u8> {
    if s == "-" {
        return Vec::new();
    }
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).expect("hex")).collect()
}

struct Set {
    name: String,
    params: Params,
    kinds: Kinds,
    key: Vec<u8>,
    /// `(kind, slot, payload, signature, Keccak-256 of the Lean call layout)`.
    signs: Vec<(u8, u64, Vec<u8>, Vec<u8>, Vec<u8>)>,
    /// `(ok, key, message, signature)`.
    verdicts: Vec<(bool, Vec<u8>, Vec<u8>, Vec<u8>)>,
}

fn sets() -> Vec<Set> {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/vectors/qax/qax.vectors");
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{path}: {e} (written by `scripts/emit-all panzk/qax-vectors`)"));
    let mut out: Vec<Set> = Vec::new();
    for line in text.lines() {
        let w: Vec<&str> = line.split(' ').collect();
        let num = |i: usize| -> u64 { w[i].parse().expect("number") };
        match w[0] {
            "P" => {
                let hash = match w[2] {
                    "keccak256" => Hash::Keccak256,
                    "turboshake256" => Hash::TurboShake256,
                    h => panic!("hash {h}"),
                };
                let params = Params {
                    hash,
                    n: num(3) as usize,
                    log_w: num(4) as u32,
                    v: num(5) as usize,
                    target: num(6) as usize,
                    height: num(7) as usize,
                    epoch_slots: num(8),
                    keys_per_slot: num(9),
                };
                let kinds = Kinds { zero_bit: num(10) };
                out.push(Set { name: w[1].to_string(), params, kinds, key: Vec::new(), signs: Vec::new(), verdicts: Vec::new() });
            }
            "K" => out.last_mut().expect("a set").key = unhex(w[1]),
            "S" => out.last_mut().expect("a set").signs.push((num(1) as u8, num(2), unhex(w[3]), unhex(w[4]), Vec::new())),
            "L" => out.last_mut().expect("a set").signs.last_mut().expect("a signature").4 = unhex(w[1]),
            "V" => out.last_mut().expect("a set").verdicts.push((w[1] == "1", unhex(w[2]), unhex(w[3]), unhex(w[4]))),
            "#" => panic!("the emitter found no counter: {line}"),
            _ => panic!("line {line}"),
        }
    }
    out
}

#[test]
fn grinding_stops_at_the_first_matching_counter() {
    use dsig_agg::qax::{ax192, digest, digits, q128, q160, tiny};
    for hash in [Hash::Keccak256, Hash::TurboShake256] {
        for p in [Params { hash, ..tiny() }, ax192(hash), q160(hash), q128(hash)] {
            let kp = KeyPair { params: p, kinds: Kinds { zero_bit: 0 }, sk: vec![1; p.n], seed: vec![2; p.n] };
            let root = vec![3; p.n];
            let msg = message(0, 1, &[4; 32]);
            let counter = (0..1 << 22).find(|&c| {
                let d = digest(&p, &kp.seed, &root, &msg, c, &mut ());
                digits(&p, &d).iter().sum::<usize>() == p.target
            }).unwrap();
            assert_eq!(kp.grind(&root, &msg, 0), None);
            assert_eq!(kp.grind(&root, &msg, u64::from(counter)), None);
            assert_eq!(kp.grind(&root, &msg, u64::from(counter) + 1), Some(counter));
        }
    }
}

/// The Rust signer makes the Lean signer's key and signatures, byte for byte.
#[test]
fn rust_signs_as_lean_signs() {
    let sets = sets();
    assert_eq!(sets.len(), 6);
    for s in &sets {
        let kp = KeyPair {
            params: s.params,
            kinds: s.kinds,
            sk: (0..s.params.n as u8).collect(),
            seed: (0..s.params.n as u8).map(|i| i + 100).collect(),
        };
        let (key, _) = kp.key_and_tree();
        assert_eq!(key, s.key, "{}: key", s.name);
        assert!(!s.signs.is_empty());
        for (kind, slot, payload, sig, _) in &s.signs {
            assert_eq!(kp.sign(*kind, *slot, payload, 1 << 22).as_ref(), Some(sig), "{}: kind {kind} slot {slot}", s.name);
        }
    }
}

/// The Rust verifier gives the Lean verifier's verdict on every vector, accepting and not.
#[test]
fn rust_verifies_as_lean_verifies() {
    let (mut accepted, mut refused) = (0, 0);
    for s in &sets() {
        for (ok, key, msg, sig) in &s.verdicts {
            assert_eq!(verify(&s.params, &s.kinds, msg, key, sig), *ok, "{}: msg {msg:02x?}", s.name);
            if *ok {
                accepted += 1;
            } else {
                refused += 1;
            }
        }
    }
    assert_eq!((accepted, refused), (60, 660));
}

/// The certificate lays out each signed vote's verification as the Lean `qaxCalls` does: the
/// encodings of the two call lists hash alike.
#[test]
fn rust_lays_out_calls_as_lean_does() {
    let mut votes = 0;
    for s in &sets() {
        for (kind, slot, payload, sig, lean) in &s.signs {
            let msg = message(*kind, *slot, payload);
            let hint = hint_of(&s.params, &s.kinds, &msg, &s.key, sig).expect("the signature verifies");
            let mut cs = Vec::new();
            calls::append(&mut cs, &s.params, &s.kinds, &msg, &s.key, hint.as_ref()).expect("a layout");
            assert_eq!(keccak256(&encode_calls(&cs)).to_vec(), *lean, "{}: kind {kind} slot {slot}", s.name);
            votes += 1;
        }
    }
    assert_eq!(votes, 60);
}
