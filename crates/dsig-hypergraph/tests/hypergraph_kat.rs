//! The Lean-emitted hypergraph fixtures against the Rust evaluator.
//!
//! `tests/kat/hypergraph_kat.txt` holds, for every fixture of the pinned bundle, inputs and the
//! outputs of the Lean evaluator `Dsig.Hypergraph.Hg.eval`; the Rust evaluator must agree on every
//! one. The teeth check that the pin, the canonical form, the structural checks and the KAT each
//! reject what they exist to reject.

mod common;

use dsig_field::Fp;
use dsig_field::keccak::turboshake256;
use dsig_field::rng::SplitMix64;
use dsig_hypergraph::open_hypergraph::loader::{TEST_CIRCUITS_CBOR, TEST_CIRCUITS_PIN};
use dsig_hypergraph::{HgError, LoadError, OpenHypergraph, load_pinned_bundle, test_circuit};

const KAT: &str = include_str!("kat/hypergraph_kat.txt");

fn csv(s: &str) -> Vec<Fp> {
    s.split(',').filter(|x| !x.is_empty()).map(|x| Fp::from_canonical(x.parse().unwrap()).unwrap()).collect()
}

/// `(name, inputs, outputs)` of every `eval` line.
fn kat_evals() -> Vec<(String, Vec<Fp>, Vec<Fp>)> {
    KAT.lines()
        .filter_map(|l| l.strip_prefix("eval "))
        .map(|l| {
            let f: Vec<&str> = l.split(' ').collect();
            assert_eq!(f.len(), 3, "eval line {l}");
            assert_ne!(f[2], "none", "Lean evaluator failed on {}", f[0]);
            (f[0].to_string(), csv(f[1]), csv(f[2]))
        })
        .collect()
}

fn pin_hex(bytes: &[u8]) -> String {
    let mut out = [0u8; 32];
    turboshake256(bytes, 0x21, &mut out);
    out.iter().map(|b| format!("{b:02x}")).collect()
}

fn agree(bundle: &[(String, OpenHypergraph)]) -> bool {
    kat_evals().iter().all(|(name, x, y)| {
        let g = &bundle.iter().find(|(n, _)| n == name).expect("fixture in bundle").1;
        g.eval(x).as_ref() == Ok(y)
    })
}

#[test]
fn pin_line_matches_the_embedded_bundle() {
    let line = KAT.lines().find(|l| l.starts_with("pin ")).unwrap();
    assert_eq!(line, format!("pin test_circuits {} {}", TEST_CIRCUITS_CBOR.len(), TEST_CIRCUITS_PIN));
    assert_eq!(pin_hex(TEST_CIRCUITS_CBOR), TEST_CIRCUITS_PIN);
}

#[test]
fn rust_evaluator_agrees_with_the_lean_evaluator() {
    let bundle = load_pinned_bundle(TEST_CIRCUITS_CBOR, TEST_CIRCUITS_PIN).unwrap();
    let evals = kat_evals();
    assert_eq!(evals.len(), bundle.len());
    for (name, x, y) in &evals {
        let g = test_circuit(name).unwrap();
        assert_eq!(&g.eval(x).unwrap(), y, "{name}");
        // The evaluator over the extension agrees on base-field inputs.
        let xe: Vec<dsig_field::Ext5> = x.iter().map(|v| dsig_field::Ext5::from_base(*v)).collect();
        let ye: Vec<dsig_field::Ext5> = y.iter().map(|v| dsig_field::Ext5::from_base(*v)).collect();
        assert_eq!(g.eval(&xe).unwrap(), ye, "{name} over E");
    }
}

/// The Lean generators mirror the Rust builders draw for draw: same seed, same hypergraph.
#[test]
fn lean_generators_reproduce_the_rust_builders() {
    let pairs = [
        ("random_s1_i6_e40_o4", common::random_circuit(&mut SplitMix64::new(1), 6, 40, 4)),
        ("layered_s2_w8_d6", common::layered_circuit(&mut SplitMix64::new(2), 8, 6)),
        ("recurrence_t4_d3_a5", common::recurrence(4, 3, Fp::new(5), false)),
        ("recurrence_t3_d2_a7_readout", common::recurrence(3, 2, Fp::new(7), true)),
    ];
    for (name, rust) in pairs {
        assert_eq!(test_circuit(name).unwrap(), rust, "{name}");
    }
}

#[test]
fn a_wrong_pin_or_a_flipped_byte_is_rejected_before_parsing() {
    let mut pin = TEST_CIRCUITS_PIN.to_string();
    pin.replace_range(0..1, if pin.starts_with('0') { "1" } else { "0" });
    assert_eq!(load_pinned_bundle(TEST_CIRCUITS_CBOR, &pin).err(), Some(LoadError::Pin));
    let mut bytes = TEST_CIRCUITS_CBOR.to_vec();
    bytes[40] ^= 1;
    assert_eq!(load_pinned_bundle(&bytes, TEST_CIRCUITS_PIN).err(), Some(LoadError::Pin));
    assert_eq!(test_circuit("no_such_fixture").err(), Some(LoadError::Name));
}

#[test]
fn non_canonical_bytes_are_rejected_even_with_a_matching_pin() {
    let mut bytes = TEST_CIRCUITS_CBOR.to_vec();
    bytes.push(0);
    assert_eq!(load_pinned_bundle(&bytes, &pin_hex(&bytes)).err(), Some(LoadError::Cbor));
}

/// Position of the `n`-th occurrence of `pat` in `hay` (`usize::MAX`: the last).
fn find(hay: &[u8], pat: &[u8], n: usize) -> usize {
    let hits: Vec<usize> = (0..=hay.len() - pat.len()).filter(|i| &hay[*i..*i + pat.len()] == pat).collect();
    if n == usize::MAX { *hits.last().unwrap() } else { hits[n] }
}

/// The lookup fixture is the last of the bundle; its `s_wires` are `[0, 2, 1]`
/// (lookup source `i`, mul sources `t`, `x`).
fn with_lookup_sources(srcs: [u8; 3]) -> Result<(), LoadError> {
    let mut bytes = TEST_CIRCUITS_CBOR.to_vec();
    let at = find(&bytes, b"s_wires", usize::MAX) + 7;
    assert_eq!(bytes[at..at + 4], [0x83, 0x00, 0x02, 0x01]);
    bytes[at + 1..at + 4].copy_from_slice(&srcs);
    load_pinned_bundle(&bytes, &pin_hex(&bytes)).map(|_| ())
}

#[test]
fn structurally_bad_graphs_are_rejected_even_with_a_matching_pin() {
    assert!(with_lookup_sources([0x00, 0x02, 0x01]).is_ok());
    // A wire id out of range.
    assert_eq!(with_lookup_sources([0x09, 0x02, 0x01]).err(), Some(LoadError::Graph(HgError::Csr)));
    // A field wire as a table index.
    assert_eq!(with_lookup_sources([0x01, 0x02, 0x01]).err(), Some(LoadError::Graph(HgError::Sort { wire: 1 })));
    // The product reads its own target: a cycle.
    assert_eq!(with_lookup_sources([0x00, 0x03, 0x01]).err(), Some(LoadError::Graph(HgError::Cycle)));
}

/// A re-pinned bundle with one entry of the layered circuit's mixing matrix changed loads, and
/// the KAT catches it (every output of that circuit depends on every matrix entry).
#[test]
fn the_kat_catches_a_changed_coefficient() {
    let bundle = load_pinned_bundle(TEST_CIRCUITS_CBOR, TEST_CIRCUITS_PIN).unwrap();
    assert!(agree(&bundle));
    assert_eq!(bundle[1].0, "layered_s2_w8_d6");
    let first = bundle[1].1.params[0];
    let mut bytes = TEST_CIRCUITS_CBOR.to_vec();
    let at = find(&bytes, b"params", 1) + 6;
    // An array header, then the first entry as a 9-byte unsigned integer.
    let entry = at + if bytes[at] < 0x98 { 1 } else { 2 };
    assert_eq!(bytes[entry], 0x1b);
    assert_eq!(u64::from_be_bytes(bytes[entry + 1..entry + 9].try_into().unwrap()), first.value());
    bytes[entry + 8] ^= 1;
    let tampered = load_pinned_bundle(&bytes, &pin_hex(&bytes)).unwrap();
    assert_ne!(tampered[1].1.params[0], first);
    assert!(!agree(&tampered));
}
