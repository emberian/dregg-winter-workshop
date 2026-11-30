//! The weld's test regions as Lean terms, and the Lean-lowered circuits against the Rust builder.
//!
//! `pan_cases()` are the Pancake programs the weld's tests lower (bitwise, composition, loop,
//! gated subtraction, comparisons and shifts, the packet and guardrail programs), through the
//! Rust front end `pan_to_region`. `DSIG_WRITE_WELD_REGIONS=1` writes their regions, rendered by
//! `region_lean_term`, into `lean/Dsig/Hypergraph/WeldRegions.lean`; without it the test checks
//! that file is current. Regions no Pancake program gives (division, a `Gamma` width case,
//! `Box` nodes) are written in Lean (`WeldHandRegions.lean`). The Lean emitter lowers all of
//! them with `lowerChecked` into the pinned `weld_circuits` bundle, and the tests here read
//! every region back from its key and compare the Rust lowering with the pinned circuit.

use dsig_hypergraph::pancake_catena_weld::*;

fn pan_cases() -> Vec<(&'static str, Region, Vec<u32>)> {
    let progs: [(&str, &str, &str, Vec<u32>); 7] = [
        ("bitwise", "fun f(1 a) { var x = (a | 0) ^ 0; x = x & 6; x = x | (a ^ 255); return x; }", "f", vec![8]),
        ("affine", "fun f(1 a) { return (a * 3) + 1; }", "f", vec![16]),
        ("xor_const", "fun g(1 a) { return a ^ 21; }", "g", vec![16]),
        ("loop", "fun h(1 a) { var i = 0; while i < 3 { a = a + i; i = i + 1; } return a; }", "h", vec![16]),
        ("gated_sub", "fun f(1 a, 1 b) { var r = 0; if a <+ b { r = b - a; } else { r = a - b; } return r; }", "f", vec![16, 16]),
        (
            "cmp_shift",
            "fun f(1 a, 1 b) { return (a >> 3) + (a << 2) + (a >>> 1) + (a != b) + (a == b) + (a >= b) + (a < b); }",
            "f",
            vec![12, 12],
        ),
        ("masks", "fun f(1 a, 1 b) { var r = a & 255; var s = 15 & b; if a { r = r + 1; } return r + s; }", "f", vec![12, 12]),
    ];
    let mut cases: Vec<(&str, Region, Vec<u32>)> = progs
        .into_iter()
        .map(|(name, src, entry, bits)| (name, pan_to_region(&parse_pancake(src).unwrap(), entry).unwrap(), bits))
        .collect();
    let prog = parse_pancake(&format!("{PREPROCESS_PACKET_PAN}\n{POST_GUARDRAIL_PAN}")).unwrap();
    for (name, entry, w) in [("preprocess_packet", "preprocess_packet", 8), ("post_guardrail", "post_guardrail", 16)] {
        let r = pan_to_region(&prog, entry).unwrap();
        let n = r.inputs.len();
        cases.push((name, r, vec![w; n]));
    }
    cases
}

fn render(cases: &[(&str, Region, Vec<u32>)]) -> String {
    let mut out = String::from(
        "import Dsig.Hypergraph.WeldRegion\n\n\
         /-! # `Dsig.Hypergraph.WeldRegions`: the weld's test regions (generated)\n\n\
         Written by `crates/dsig-hypergraph/tests/weld_regions.rs` with `DSIG_WRITE_WELD_REGIONS=1`\n\
         from the Rust regions, by `region_lean_term`; do not edit. `WeldEmit.lean` lowers them. -/\n\
         namespace Dsig.Hypergraph.Weld\n\nopen Dsig.Piop\nopen Dsig.Hypergraph\n\n",
    );
    for (i, (name, r, _)) in cases.iter().enumerate() {
        out.push_str(&format!("/-- `{name}` -/\ndef weldRegion{i} : Region :=\n  {}\n\n", region_lean_term(r)));
    }
    out.push_str("/-- `(name, region, input widths)`. -/\ndef weldPanRegions (_u : Unit := ()) : List (String × Region × List Nat) := [\n");
    let entries: Vec<String> =
        cases.iter().enumerate().map(|(i, (name, _, bits))| format!("  (\"{name}\", weldRegion{i}, {bits:?})")).collect();
    out.push_str(&entries.join(",\n"));
    out.push_str("]\n\nend Dsig.Hypergraph.Weld\n");
    out
}

const LEAN_FILE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lean/Dsig/Hypergraph/WeldRegions.lean");

#[test]
fn lean_region_file_is_current() {
    let text = render(&pan_cases());
    if std::env::var_os("DSIG_WRITE_WELD_REGIONS").is_some() {
        std::fs::write(LEAN_FILE, &text).unwrap();
    }
    let on_disk = std::fs::read_to_string(LEAN_FILE).expect("the generated region file exists");
    assert!(on_disk == text, "lean/Dsig/Hypergraph/WeldRegions.lean is stale: rerun with DSIG_WRITE_WELD_REGIONS=1");
}

/// Every pinned region, read back from its key, renders to that key; the Rust lowering of each is
/// the pinned Lean circuit field for field; the Pancake regions are the generated ones.
#[test]
fn pinned_lean_circuits_equal_the_rust_lowering() {
    let pinned = pinned_regions().unwrap();
    for (name, r, spec) in &pinned {
        let key = region_lean_term(r);
        let p = pinned_region_circuits().iter().find(|p| p.name == *name).unwrap();
        assert_eq!(p.key, key, "{name}: the key does not render back");
        let rust = lower_region_to_circuit(r, spec).unwrap();
        assert!(p.circuit == rust, "{name}: the pinned Lean circuit differs from the Rust lowering");
        assert!(std::ptr::eq(pinned_region_circuit(r, spec).unwrap(), &p.circuit));
    }
    let pan = pan_cases();
    for (name, r, bits) in &pan {
        let (_, pr, spec) = pinned.iter().find(|(n, _, _)| n == name).unwrap();
        assert_eq!(region_lean_term(pr), region_lean_term(r), "{name}");
        assert_eq!(spec.input_bits, *bits, "{name}");
    }
    let names: Vec<&str> = pinned.iter().map(|(n, _, _)| n.as_str()).collect();
    for hand in ["divrem", "gamma_width", "box_square", "box_lookup"] {
        assert!(names.contains(&hand), "{hand} is pinned");
    }
    assert_eq!(pinned.len(), pan.len() + 4);
}

/// A region that is not pinned has no circuit; neither has a pinned region at other widths.
#[test]
fn unpinned_regions_are_refused() {
    let (_, r, bits) = &pan_cases()[1];
    let mut wider = bits.clone();
    wider[0] += 1;
    assert!(pinned_region_circuit(r, &ProofSpec { input_bits: wider }).is_err());
    let mut other = r.clone();
    other.outputs.push(Port::In(0));
    assert!(pinned_region_circuit(&other, &ProofSpec { input_bits: bits.clone() }).is_err());
}

/// A changed byte of the bundle fails its pin.
#[test]
fn tooth_weld_bundle_pin() {
    let mut bytes = WELD_CIRCUITS_CBOR.to_vec();
    let last = bytes.len() - 1;
    bytes[last] ^= 1;
    assert!(load_pinned_region_circuits(&bytes, WELD_CIRCUITS_PIN).is_err());
    assert!(load_pinned_region_circuits(WELD_CIRCUITS_CBOR, WELD_CIRCUITS_PIN).is_ok());
}
