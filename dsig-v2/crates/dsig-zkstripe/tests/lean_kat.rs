//! Cross-language vectors: every value in `tests/kat/zkstripe_kat.txt` is computed by the Lean
//! definitions (`Dsig.ZkStripe.CallTree`); this test recomputes each with the Rust code the
//! prover and verifier run, and compares.

use dsig_field::Fp;
use dsig_field::dcbor;
use dsig_zkstripe::commit::{WordSalt, segment_commit};
use dsig_zkstripe::descriptors::{EXFIL_CBOR, EXFIL_PIN, JSON_CBOR, JSON_PIN, POLICY_CBOR, POLICY_PIN};
use dsig_zkstripe::json::byte_class;
use dsig_zkstripe::policy::{self, ActionKind, PolicyRun};
use dsig_zkstripe::{CallTreeDescriptors, TrustedPins};

const KAT: &str = include_str!("kat/zkstripe_kat.txt");

fn lines(tag: &str) -> Vec<Vec<&'static str>> {
    KAT.lines()
        .filter(|l| l.split(' ').next() == Some(tag))
        .map(|l| l.split(' ').skip(1).collect())
        .collect()
}

fn unhex(s: &str) -> Vec<u8> {
    assert_eq!(s.len() % 2, 0);
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

#[test]
fn kat_pins_and_sizes_match_embedded_descriptors() {
    let pins = lines("pin");
    let ours = [
        ("zkstripe_json", JSON_CBOR, JSON_PIN),
        ("zkstripe_policy", POLICY_CBOR, POLICY_PIN),
        ("zkstripe_exfil", EXFIL_CBOR, EXFIL_PIN),
    ];
    assert_eq!(pins.len(), 3);
    for ((name, bytes, pin), kat) in ours.iter().zip(&pins) {
        assert_eq!(kat[0], *name);
        assert_eq!(kat[1].parse::<usize>().unwrap(), bytes.len(), "{name} size");
        assert_eq!(kat[2], *pin, "{name} pin");
    }
    CallTreeDescriptors::load(&TrustedPins::lean_emitted([0; 32])).expect("embedded descriptors load under their pins");
}

#[test]
fn kat_segment_commitments_match_lean() {
    let kat = lines("seg_commit");
    assert!(kat.len() >= 2, "expected single-block and multi-block seg_commit KATs");
    for l in kat {
        let label = l[0];
        let bytes = unhex(l[1]);
        let salt: WordSalt = core::array::from_fn(|k| Fp::new(l[2 + k].parse::<u64>().unwrap()));
        let want: [Fp; 4] = core::array::from_fn(|k| Fp::new(l[6 + k].parse::<u64>().unwrap()));
        let got = segment_commit(&bytes, &salt);
        assert_eq!(got, want, "seg_commit mismatch for {label}");
    }
}

#[test]
fn kat_byte_classes_match_lean() {
    let kat = lines("byteclass");
    assert_eq!(kat.len(), 256);
    for l in kat {
        let (b, c): (u8, u64) = (l[0].parse().unwrap(), l[1].parse().unwrap());
        assert_eq!(byte_class(b), c, "byte {b}");
    }
}

#[test]
fn kat_policy_linearization_and_run_match_lean() {
    let bytes = unhex(lines("policy_cbor")[0][0]);
    assert_eq!(bytes, policy::encode_manifest(5000, &[ActionKind::Refund, ActionKind::Webhook]));
    let v = dcbor::decode(&bytes).expect("canonical");
    let steps = policy::linearize(&v);
    let desc = CallTreeDescriptors::load(&TrustedPins::lean_emitted([0; 32])).unwrap();
    let run = PolicyRun::honest(&desc.policy, steps.clone()).expect("sample manifest accepted");
    let kat = lines("policy_op");
    assert_eq!(kat.len(), steps.len());
    let opt = |s: &str| if s == "-" { None } else { Some(s.parse::<usize>().unwrap()) };
    for (i, l) in kat.iter().enumerate() {
        assert_eq!(l[0].parse::<usize>().unwrap(), i);
        let s = steps[i];
        assert_eq!(
            (s.tag, s.sym, s.in1, s.in2, s.in3),
            (l[1].parse().unwrap(), l[2].parse().unwrap(), opt(l[3]), opt(l[4]), opt(l[5])),
            "step {i}"
        );
        assert_eq!(run.out_val[i], l[6].parse::<u64>().unwrap(), "out {i}");
    }
    assert_eq!(lines("policy_accepts")[0][0], "1");
}
