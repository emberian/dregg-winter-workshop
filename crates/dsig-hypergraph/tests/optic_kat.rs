//! The Lean-emitted optics against the Rust evaluator.
//!
//! `tests/kat/optic_kat.txt` holds, for every optic of the pinned bundle, an input `x`, an output
//! cotangent `q` and the reverse leg's outputs as the Lean evaluator computes them; the Rust
//! [`OpticHypergraph::vjp`] (forward leg, then reverse leg on the residuals and `q`) must agree on
//! every one. The falsifiers check that the pin, the leg-shape checks and the KAT each reject what
//! they exist to reject.

use dsig_field::dcbor::{self, Cbor};
use dsig_field::keccak::turboshake256;
use dsig_field::{Ext5, Fp};
use dsig_hypergraph::open_hypergraph::loader::{OPTICS_CBOR, OPTICS_PIN, TEST_CIRCUITS_CBOR, load_pinned_optics};
use dsig_hypergraph::{LoadError, OpticHypergraph, optic_of, test_circuit, test_optic};

mod common;
use common::{bump, patched};

const KAT: &str = include_str!("kat/optic_kat.txt");

fn csv(s: &str) -> Vec<Fp> {
    s.split(',').filter(|x| !x.is_empty()).map(|x| Fp::from_canonical(x.parse().unwrap()).unwrap()).collect()
}

/// `(name, x, q, grad)` of every `vjp` line.
fn kat_vjps() -> Vec<(String, Vec<Fp>, Vec<Fp>, Vec<Fp>)> {
    KAT.lines()
        .filter_map(|l| l.strip_prefix("vjp "))
        .map(|l| {
            let f: Vec<&str> = l.split(' ').collect();
            assert_eq!(f.len(), 4, "vjp line {l}");
            assert_ne!(f[3], "none", "Lean evaluator failed on {}", f[0]);
            (f[0].to_string(), csv(f[1]), csv(f[2]), csv(f[3]))
        })
        .collect()
}

fn pin_hex(bytes: &[u8]) -> String {
    let mut out = [0u8; 32];
    turboshake256(bytes, 0x21, &mut out);
    out.iter().map(|b| format!("{b:02x}")).collect()
}

fn agree(bundle: &[(String, OpticHypergraph)]) -> bool {
    kat_vjps().iter().all(|(name, x, q, grad)| {
        let o = &bundle.iter().find(|(n, _)| n == name).expect("optic in bundle").1;
        o.vjp(x, q).map(|(_, g)| g).as_ref() == Ok(grad)
    })
}

#[test]
fn pin_line_matches_the_embedded_bundle() {
    let line = KAT.lines().find(|l| l.starts_with("pin ")).unwrap();
    assert_eq!(line, format!("pin optics {} {}", OPTICS_CBOR.len(), OPTICS_PIN));
    assert_eq!(pin_hex(OPTICS_CBOR), OPTICS_PIN);
}

#[test]
fn rust_vjp_agrees_with_the_lean_reverse_leg() {
    let bundle = load_pinned_optics(OPTICS_CBOR, OPTICS_PIN).unwrap();
    let vjps = kat_vjps();
    assert_eq!(vjps.len(), bundle.len());
    for (name, x, q, grad) in &vjps {
        let o = test_optic(name).unwrap();
        let (y, g) = o.vjp(x, q).unwrap();
        assert_eq!(&g, grad, "{name}");
        // The forward leg is the source circuit, and `optic_of` finds this optic from it.
        let src = test_circuit(name).unwrap();
        assert_eq!(y, src.eval(x).unwrap(), "{name}");
        assert_eq!(optic_of(&src).unwrap(), o, "{name}");
        // Over the extension on base-field values, the same.
        let up = |v: &[Fp]| v.iter().map(|a| Ext5::from_base(*a)).collect::<Vec<_>>();
        assert_eq!(o.vjp(&up(x), &up(q)).unwrap().1, up(grad), "{name} over E");
    }
}

#[test]
fn a_wrong_pin_or_a_flipped_byte_is_rejected() {
    let mut pin = OPTICS_PIN.to_string();
    pin.replace_range(0..1, if pin.starts_with('0') { "1" } else { "0" });
    assert_eq!(load_pinned_optics(OPTICS_CBOR, &pin).err(), Some(LoadError::Pin));
    let mut bytes = OPTICS_CBOR.to_vec();
    bytes[40] ^= 1;
    assert_eq!(load_pinned_optics(&bytes, OPTICS_PIN).err(), Some(LoadError::Pin));
    assert_eq!(test_optic("no_such_optic").err(), Some(LoadError::Name));
}

/// Unseen hypergraphs (not in `optics.dsig.cbor`) compile dynamically via `dsigc to-optic`
/// and satisfy the adjoint identity `<q, J dx> == <J^T q, dx>`.
#[test]
fn unseen_hypergraphs_compile_optics_dynamically() {
    use dsig_field::rng::SplitMix64;
    use dsig_hypergraph::optic_adjoint::jvp;
    use dsig_hypergraph::to_optic;
    let mut rng = SplitMix64::new(41);
    let check_dynamic = |g: &dsig_hypergraph::OpenHypergraph, rng: &mut SplitMix64| {
        let o = to_optic(g).unwrap();
        let x: Vec<Fp> = (0..g.inputs().len()).map(|_| rng.fp()).collect();
        let dx: Vec<Fp> = (0..g.inputs().len()).map(|_| rng.fp()).collect();
        let q: Vec<Fp> = (0..g.outputs().len()).map(|_| rng.fp()).collect();
        let (y, jdx) = jvp(g, &x, &dx).unwrap();
        let (y2, grad) = o.vjp(&x, &q).unwrap();
        assert_eq!(y, y2);
        let lhs: Fp = q.iter().zip(&jdx).fold(Fp::ZERO, |a, (u, v)| a + *u * *v);
        let rhs: Fp = grad.iter().zip(&dx).fold(Fp::ZERO, |a, (u, v)| a + *u * *v);
        assert_eq!(lhs, rhs);
    };
    let g = test_circuit("open_spec_0").unwrap();
    check_dynamic(&g, &mut rng);
    let h = patched(TEST_CIRCUITS_CBOR, "optic_adjoint_0", "outputs", |v| {
        v.pop();
    });
    check_dynamic(&h, &mut rng);
    let m0 = test_circuit("optic_linear").unwrap();
    let m = patched(TEST_CIRCUITS_CBOR, "optic_linear", "params", bump(0));
    assert_eq!(m.params()[0], m0.params()[0] + Fp::ONE);
    check_dynamic(&m, &mut rng);
}

/// Position of the `n`-th occurrence of `pat` in `hay`.
fn find(hay: &[u8], pat: &[u8], n: usize) -> usize {
    (0..=hay.len() - pat.len()).filter(|i| &hay[*i..*i + pat.len()] == pat).nth(n).unwrap()
}

/// `optic_linear` is linear: no residuals, so its entry ends with the empty array `0x80`; and its
/// reverse leg (`Mᵀ` of a `2 × 4` matrix, then fan-in) has a `MatVec` payload `[1, 5, 2, 6, ..]`.
fn linear_entry() -> usize {
    find(OPTICS_CBOR, b"optic_linear", 0)
}

/// The optic bundle with entry `name` (`[name, fwd, rev, residuals]`) edited by `f`, re-encoded,
/// re-pinned and loaded.
fn edited(name: &str, f: impl FnOnce(&mut Vec<Cbor>)) -> Result<(), LoadError> {
    let mut item = dcbor::decode(OPTICS_CBOR).unwrap();
    let Cbor::Array(entries) = &mut item else { panic!("bundle") };
    let entry = entries
        .iter_mut()
        .find_map(|e| match e {
            Cbor::Array(xs) if xs[0] == Cbor::Text(name.as_bytes().to_vec()) => Some(xs),
            _ => None,
        })
        .unwrap();
    f(entry);
    let bytes = dcbor::encode_to_vec(&item);
    load_pinned_optics(&bytes, &pin_hex(&bytes)).map(|_| ())
}

/// The array under `key` of a hypergraph map.
fn field<'a>(g: &'a mut Cbor, key: &str) -> &'a mut Vec<Cbor> {
    let Cbor::Map(kvs) = g else { panic!("map") };
    match &mut kvs.iter_mut().find(|(k, _)| *k == Cbor::Text(key.as_bytes().to_vec())).unwrap().1 {
        Cbor::Array(xs) => xs,
        _ => panic!("array"),
    }
}

/// Each fit check on its own: every edited bundle is canonical, re-pinned and has two legs that
/// pass the graph checks, and fails exactly one of the conditions `optic_of_entry` requires.
#[test]
fn legs_that_do_not_fit_together_are_rejected_even_with_a_matching_pin() {
    assert_eq!(edited("optic_index", |_| {}), Ok(()));
    // The residual list is not the forward leg's output suffix: `optic_index` saves the table
    // entry and `x`; list them in the other order (counts unchanged).
    assert_eq!(
        edited("optic_index", |e| {
            let Cbor::Array(rs) = &mut e[3] else { panic!() };
            rs.reverse();
        }),
        Err(LoadError::Optic)
    );
    // One reverse input too many: an extra, unused `Field` input wire.
    let extra_input = |e: &mut Vec<Cbor>, sort: u64| {
        let n = field(&mut e[2], "wires").len() as u64;
        field(&mut e[2], "wires").push(Cbor::Uint(sort));
        field(&mut e[2], "inputs").push(Cbor::Uint(n));
    };
    assert_eq!(edited("optic_index", |e| extra_input(e, 0)), Err(LoadError::Optic));
    // One reverse output too many.
    assert_eq!(
        edited("optic_index", |e| {
            let first = field(&mut e[2], "outputs")[0].clone();
            field(&mut e[2], "outputs").push(first);
        }),
        Err(LoadError::Optic)
    );
    // An `Index` wire in the reverse leg, with the counts made to fit: one more residual (the
    // forward leg's input `x`, appended to its outputs) and an extra, unused `Index` input. The
    // same edit with a `Field` wire loads.
    let index_input = |e: &mut Vec<Cbor>, sort: u64| {
        let x = field(&mut e[1], "inputs")[1].clone();
        field(&mut e[1], "outputs").push(x.clone());
        let Cbor::Array(rs) = &mut e[3] else { panic!() };
        rs.push(x);
        extra_input(e, sort);
    };
    assert_eq!(edited("optic_index", |e| index_input(e, 0)), Ok(()));
    assert_eq!(edited("optic_index", |e| index_input(e, 1)), Err(LoadError::Optic));
}

/// A re-pinned bundle with one entry of `optic_linear`'s transposed matrix changed loads, and the
/// KAT catches it.
#[test]
fn the_kat_catches_a_changed_reverse_coefficient() {
    let bundle = load_pinned_optics(OPTICS_CBOR, OPTICS_PIN).unwrap();
    assert!(agree(&bundle));
    let at = linear_entry();
    // The forward leg's payload is `[1, 2, .., 8]` (`0x88 01 02 03 ..`), the reverse leg's the
    // transpose `[1, 5, 2, 6, 3, 7, 4, 8]` (`0x88 01 05 02 06 ..`).
    let p = at + find(&OPTICS_CBOR[at..], &[0x88, 0x01, 0x05, 0x02, 0x06], 0);
    let mut bytes = OPTICS_CBOR.to_vec();
    bytes[p + 2] = 0x04;
    let tampered = load_pinned_optics(&bytes, &pin_hex(&bytes)).unwrap();
    assert!(!agree(&tampered));
}

