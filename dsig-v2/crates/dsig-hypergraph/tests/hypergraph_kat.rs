//! The Lean-emitted hypergraph fixtures against the Rust evaluator.
//!
//! `tests/kat/hypergraph_kat.txt` holds, for every fixture of the pinned bundle, inputs and the
//! outputs of the Lean evaluator `Dsig.Hypergraph.Hg.eval`; the Rust evaluator must agree on every
//! one. The falsifiers check that the pin, the canonical form, the structural checks and the KAT each
//! reject what they exist to reject. (The Lean generators of `Dsig.Hypergraph.Fixtures` were
//! checked equal to the Rust builders they replace, byte for byte, before those were deleted.)

use dsig_field::Fp;
use dsig_field::keccak::turboshake256;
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

/// The bundle with the bytes `from` right after the last occurrence of `key` replaced by `to`,
/// re-pinned and loaded. The lookup fixture `lookup_table5` is the last fixture whose keys are
/// searched from the end.
fn patched(key: &[u8], from: &[u8], to: &[u8], n: usize) -> Result<(), LoadError> {
    let mut bytes = TEST_CIRCUITS_CBOR.to_vec();
    let at = find(&bytes, key, n) + key.len();
    assert_eq!(&bytes[at..at + from.len()], from, "fixture bytes after {:?}", std::str::from_utf8(key));
    bytes.splice(at..at + from.len(), to.iter().copied());
    load_pinned_bundle(&bytes, &pin_hex(&bytes)).map(|_| ())
}

/// `lookup_table5`: wires `[i, x, t, y]`, edges `t = table[i]` and `y = t x`; so `s_wires` is
/// `[0, 2, 1]`, `t_wires` `[2, 3]`, `s_offsets` `[0, 1, 3]`, the ops `[8, 5, 0]` and `[3]`.
fn lookup_patched(key: &[u8], from: &[u8], to: &[u8]) -> Result<(), LoadError> {
    let at = find(TEST_CIRCUITS_CBOR, b"lookup_table5", 0);
    let n = (0..).find(|k| find(TEST_CIRCUITS_CBOR, key, *k) > at).unwrap();
    patched(key, from, to, n)
}

#[test]
fn structurally_bad_graphs_are_rejected_even_with_a_matching_pin() {
    let s = |srcs: [u8; 3]| lookup_patched(b"s_wires", &[0x83, 0x00, 0x02, 0x01], &[&[0x83][..], &srcs].concat());
    assert!(s([0x00, 0x02, 0x01]).is_ok());
    // A wire id out of range.
    assert_eq!(s([0x09, 0x02, 0x01]).err(), Some(LoadError::Graph(HgError::Csr)));
    // A field wire as a table index.
    assert_eq!(s([0x01, 0x02, 0x01]).err(), Some(LoadError::Graph(HgError::Sort { wire: 1 })));
    // The product reads its own target: a cycle.
    assert_eq!(s([0x00, 0x03, 0x01]).err(), Some(LoadError::Graph(HgError::Cycle)));
    // A wire driven twice, and a wire driven by nothing.
    let t = |tgts: [u8; 2]| lookup_patched(b"t_wires", &[0x82, 0x02, 0x03], &[&[0x82][..], &tgts].concat());
    assert_eq!(t([0x02, 0x02]).err(), Some(LoadError::Graph(HgError::NotFunctional { wire: 2 })));
    // Two sources for the lookup, one for the product.
    let o = |offs: [u8; 3]| lookup_patched(b"s_offsets", &[0x83, 0x00, 0x01, 0x03], &[&[0x83][..], &offs].concat());
    assert_eq!(o([0x00, 0x02, 0x03]).err(), Some(LoadError::Graph(HgError::Arity { edge: 0 })));
}

/// The lookup fixture with its two edges listed in the opposite order: still functional and
/// acyclic, but the product now reads the lookup's target before the lookup is listed.
#[test]
fn an_edge_list_out_of_topological_order_is_rejected() {
    let at = find(TEST_CIRCUITS_CBOR, b"lookup_table5", 0);
    let mut bytes = TEST_CIRCUITS_CBOR.to_vec();
    for (key, from, to) in [
        (&b"ops"[..], &[0x82, 0x83, 0x08, 0x05, 0x00, 0x81, 0x03][..], &[0x82, 0x81, 0x03, 0x83, 0x08, 0x05, 0x00][..]),
        (b"s_wires", &[0x83, 0x00, 0x02, 0x01], &[0x83, 0x02, 0x01, 0x00]),
        (b"t_wires", &[0x82, 0x02, 0x03], &[0x82, 0x03, 0x02]),
        (b"s_offsets", &[0x83, 0x00, 0x01, 0x03], &[0x83, 0x00, 0x02, 0x03]),
    ] {
        let n = (0..).find(|k| find(&bytes, key, *k) > at).unwrap();
        let p = find(&bytes, key, n) + key.len();
        assert_eq!(&bytes[p..p + from.len()], from);
        bytes[p..p + to.len()].copy_from_slice(to);
    }
    assert_eq!(load_pinned_bundle(&bytes, &pin_hex(&bytes)).err(), Some(LoadError::Order { edge: 0 }));
}

#[test]
fn malformed_values_are_shape_errors() {
    // An unknown op tag.
    assert_eq!(lookup_patched(b"ops", &[0x82, 0x83, 0x08], &[0x82, 0x83, 0x09]).err(), Some(LoadError::Shape));
    // A wrong version.
    assert_eq!(lookup_patched(b"version", &[0x01], &[0x02]).err(), Some(LoadError::Shape));
    // A table entry that is not a canonical field element (`u64::MAX >= p`).
    assert_eq!(
        lookup_patched(b"params", &[0x85, 0x0b], &[0x85, 0x1b, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]).err(),
        Some(LoadError::Shape)
    );
    // A sort that is neither `Field` nor `Index`.
    assert_eq!(lookup_patched(b"wires", &[0x84, 0x01], &[0x84, 0x02]).err(), Some(LoadError::Shape));
}

/// A re-pinned bundle with one entry of the layered circuit's mixing matrix changed loads, and
/// the KAT catches it (every output of that circuit depends on every matrix entry).
#[test]
fn the_kat_catches_a_changed_coefficient() {
    let bundle = load_pinned_bundle(TEST_CIRCUITS_CBOR, TEST_CIRCUITS_PIN).unwrap();
    assert!(agree(&bundle));
    assert_eq!(bundle[1].0, "layered_s2_w8_d6");
    let first = bundle[1].1.params()[0];
    let mut bytes = TEST_CIRCUITS_CBOR.to_vec();
    let at = find(&bytes, b"params", 1) + 6;
    // An array header, then the first entry as a 9-byte unsigned integer.
    let entry = at + if bytes[at] < 0x98 { 1 } else { 2 };
    assert_eq!(bytes[entry], 0x1b);
    assert_eq!(u64::from_be_bytes(bytes[entry + 1..entry + 9].try_into().unwrap()), first.value());
    bytes[entry + 8] ^= 1;
    let tampered = load_pinned_bundle(&bytes, &pin_hex(&bytes)).unwrap();
    assert_ne!(tampered[1].1.params()[0], first);
    assert!(!agree(&tampered));
}
