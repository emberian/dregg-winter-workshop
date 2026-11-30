//! The weld's test regions as Lean terms, and the pinned Lean-lowered circuits the weld proves with.
//!
//! `pan_cases()` are the Pancake programs the weld's tests lower (bitwise, composition, loop,
//! gated and plain subtraction, comparisons and shifts, `<` and `-` at the 59-bit limit, the packet
//! and guardrail programs), through the Rust front end `pan_to_region`.
//! `DSIG_WRITE_WELD_REGIONS=1` writes their regions, rendered by `region_lean_term`, into
//! `lean/Dsig/Hypergraph/WeldRegions.lean`; without it the test checks that file is current.
//! Regions no Pancake program gives (division, a `Gamma` width case, `Box` nodes, an `Index`
//! output) are written in Lean (`WeldHandRegions.lean`); `dsig-catena` generates the regions it
//! proves (`CatenaWeldRegions.lean`). The Lean emitter lowers all of them with `lowerChecked`
//! into the pinned `weld_circuits` bundle, which is the only source of the weld's circuits
//! (`lower_region_to_circuit`, `prove_region` and `region_witness` look a region up there). Until
//! the Rust lowering was deleted, the tests here also checked each pinned circuit equal to it
//! field for field and each hint-filled witness equal to its witness.

use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
use dsig_hypergraph::LoadError;
use dsig_hypergraph::pancake_catena_weld::*;

fn pan_cases() -> Vec<(&'static str, Region, Vec<u32>)> {
    let progs: [(&str, &str, &str, Vec<u32>); 10] = [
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
        ("sub16", "fun g(1 a, 1 b) { var r = a - b; return r; }", "g", vec![16, 16]),
        ("lt59", "fun lt(1 a, 1 b) { return a <+ b; }", "lt", vec![59, 59]),
        ("sub59", "fun sub(1 a, 1 b) { return a - b; }", "sub", vec![59, 59]),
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

/// Every pinned region, read back from its key, renders to that key and is looked up to its own
/// entry, which is what `lower_region_to_circuit` returns; the Pancake regions are the generated
/// ones.
#[test]
fn pinned_regions_render_back_to_their_keys() {
    let pinned = pinned_regions().unwrap();
    for (name, r, spec) in &pinned {
        let key = region_lean_term(r);
        let p = pinned_region_circuits().iter().find(|p| p.name == *name).unwrap();
        assert_eq!(p.key, key, "{name}: the key does not render back");
        let looked_up = pinned_region(r, spec).unwrap();
        assert!(looked_up.name == p.name && looked_up.circuit == p.circuit, "{name}: the lookup finds another entry");
        assert!(lower_region_to_circuit(r, spec).unwrap() == p.circuit, "{name}");
    }
    let pan = pan_cases();
    for (name, r, bits) in &pan {
        let (_, pr, spec) = pinned.iter().find(|(n, _, _)| n == name).unwrap();
        assert_eq!(region_lean_term(pr), region_lean_term(r), "{name}");
        assert_eq!(spec.input_bits, *bits, "{name}");
    }
    let names: Vec<&str> = pinned.iter().map(|(n, _, _)| n.as_str()).collect();
    let hand = ["divrem", "gamma_width", "box_square", "box_lookup", "index_out", "const_div", "lut16"];
    for h in hand {
        assert!(names.contains(&h), "{h} is pinned");
    }
    // The rest are the regions `dsig-catena` proves (its `tests/weld_pins.rs`).
    let catena = names.iter().filter(|n| n.starts_with("catena_")).count();
    assert!(catena > 0);
    assert_eq!(pinned.len(), pan.len() + hand.len() + catena);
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

/// The pinned index lists every entry of the bundle, in order, and a lookup through it returns
/// the entry the full load decodes.
#[test]
fn weld_index_lists_every_entry() {
    let index = load_weld_index(WELD_INDEX_CBOR, WELD_INDEX_PIN).unwrap();
    let all = pinned_region_circuits();
    assert_eq!(index.len(), all.len());
    for (e, p) in index.iter().zip(all) {
        assert_eq!(e.input_bits, p.circuit.input_bits, "{}", p.name);
        let q = indexed_region(WELD_CIRCUITS_CBOR, &index, &p.key, &p.circuit.input_bits).unwrap();
        assert!(q.name == p.name && q.key == p.key && q.circuit == p.circuit && q.hints == p.hints, "{}", p.name);
    }
}

/// A changed byte inside an entry is refused against the digest the index gives for it, while the
/// other entries still load; a changed byte of the index fails the index's pin.
#[test]
fn tooth_tampered_entry_is_refused_against_the_index() {
    let index = load_weld_index(WELD_INDEX_CBOR, WELD_INDEX_PIN).unwrap();
    let all = pinned_region_circuits();
    let (i, p) = all.iter().enumerate().find(|(_, p)| p.name == "divrem").unwrap();
    let (j, other) = all.iter().enumerate().find(|(_, p)| p.name == "index_out").unwrap();
    let mut bytes = WELD_CIRCUITS_CBOR.to_vec();
    bytes[index[i].offset + index[i].len - 1] ^= 1;
    assert_eq!(
        indexed_region(&bytes, &index, &p.key, &p.circuit.input_bits).unwrap_err(),
        LoadError::Pin,
        "a tampered entry"
    );
    assert!(indexed_region(&bytes, &index, &other.key, &other.circuit.input_bits).is_ok(), "an untouched entry");
    assert!(indexed_region(WELD_CIRCUITS_CBOR, &index, &p.key, &p.circuit.input_bits).is_ok());
    // An index entry pointing at another entry's bytes is refused: their digests differ.
    let mut moved = index.clone();
    (moved[i].offset, moved[i].len) = (index[j].offset, index[j].len);
    assert_eq!(indexed_region(WELD_CIRCUITS_CBOR, &moved, &p.key, &p.circuit.input_bits).unwrap_err(), LoadError::Pin);
    // An entry whose digest matches but whose key is another is refused after decoding.
    let mut relabelled = index.clone();
    relabelled[i] = WeldIndexEntry { key_digest: index[i].key_digest, input_bits: index[i].input_bits.clone(), ..index[j].clone() };
    assert_eq!(
        indexed_region(WELD_CIRCUITS_CBOR, &relabelled, &p.key, &p.circuit.input_bits).unwrap_err(),
        LoadError::Shape
    );
    let mut ix = WELD_INDEX_CBOR.to_vec();
    let last = ix.len() - 1;
    ix[last] ^= 1;
    assert_eq!(load_weld_index(&ix, WELD_INDEX_PIN).unwrap_err(), LoadError::Pin);
}

/// `Region::check` agrees with Lean's `Region.check` (`Dsig.Hypergraph.Weld.weldCheckKatLines`) on
/// every pinned region and on the regions of `weldCheckCases`, each read back from the Lean term
/// the KAT gives; the KAT covers every entry of the bundle.
#[test]
fn region_check_agrees_with_lean() {
    const KAT: &str = include_str!("kat/weld_check_kat.txt");
    let mut lines = Vec::new();
    let mut refused = Vec::new();
    for line in KAT.lines() {
        let [name, verdict, term] = line.splitn(3, '\t').collect::<Vec<_>>()[..] else { panic!("KAT line {line:?}") };
        let r = region_of_lean_term(term).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        assert_eq!(region_lean_term(&r), term, "{name}: the term does not render back");
        let ok = match verdict {
            "ok" => true,
            "refused" => false,
            v => panic!("{name}: verdict {v:?}"),
        };
        assert_eq!(r.check().is_ok(), ok, "{name}: Rust {:?}, Lean {verdict}", r.check());
        if !ok {
            refused.push(name);
        }
        lines.push((name, term));
    }
    // Every pinned entry has its line, with its key as the term.
    for p in pinned_region_circuits() {
        assert!(lines.contains(&(p.name.as_str(), p.key.as_str())), "{} is pinned but has no KAT line with its key", p.name);
    }
    let all_refusals = [
        "box_word_arg",
        "output_out_of_range",
        "used_before_definition",
        "word_op_on_field",
        "shift_by_64",
        "narrow_60",
        "gamma_field_predicate",
        "gamma_arm_inputs",
        "gamma_arm_outputs",
        "gamma_arm_body",
        "theta_carries",
        "theta_body_inputs",
        "box_argument_count",
        "box_index_output",
    ];
    assert_eq!(refused, all_refusals, "the refused regions of the KAT");
}

/// SplitMix64, for sample inputs.
fn mix(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Sample public inputs within the pinned widths. Seeds 0-3 are boundary vectors: all zero, all
/// at their maximum (words `2^bits - 1`, field `15`, index `1`), all equal (`3` within the width,
/// so comparisons see equal operands), and words `0` with field `200` (a `Gamma` on a zero
/// predicate takes the 8-bit arm, and the untaken 4-bit arm sees a value that does not fit, the
/// `fit` fallback of `alloc_ranged`). Other seeds: words below `2^bits`, field elements below 16
/// (the narrowest `Narrow` of the hand regions is 4 bits), table indices `0` or `1`.
fn sample(r: &Region, spec: &ProofSpec, seed: u64) -> Vec<Val> {
    let mut st = seed ^ 0x5eed;
    r.inputs
        .iter()
        .zip(&spec.input_bits)
        .map(|(t, b)| {
            let top = if *b == 0 { 0 } else { (1u64 << b) - 1 };
            match (seed, t) {
                (0, Ty::Field) => Val::F(Fp::ZERO),
                (0, _) => Val::W(0),
                (1, Ty::Word) => Val::W(top),
                (1, Ty::Field) => Val::F(Fp::new(15)),
                (1, Ty::Index) => Val::W(1),
                (2, Ty::Word) => Val::W(3.min(top)),
                (2, Ty::Field) => Val::F(Fp::new(3)),
                (2, Ty::Index) => Val::W(1),
                (3, Ty::Field) => Val::F(Fp::new(200)),
                (3, _) => Val::W(0),
                (_, Ty::Word) => Val::W(if *b == 0 { 0 } else { mix(&mut st) >> (64 - b) }),
                (_, Ty::Field) => Val::F(Fp::new(mix(&mut st) & 0xf)),
                (_, Ty::Index) => Val::W(mix(&mut st) & 1),
            }
        })
        .collect()
}

/// The hint table is complete: on sample inputs with an honest witness (`Region::eval_honest`)
/// the witness it fills satisfies the circuit (every zero check `0`), and the circuit's outputs
/// are the region's semantics.
#[test]
fn hint_table_fills_the_honest_witness() {
    for (name, r, spec) in pinned_regions().unwrap() {
        let p = pinned_region(&r, &spec).unwrap();
        let mut filled = 0;
        for seed in 0..28u64 {
            let ins = sample(&r, &spec, seed);
            if r.eval_honest(&ins).is_err() {
                continue;
            }
            let lean = fill_witness(p, &ins).unwrap_or_else(|e| panic!("{name}: {e:?}"));
            assert_eq!(region_witness(&r, &spec, &ins).unwrap(), lean, "{name}");
            let out = p.circuit.hg.eval(&lean).unwrap();
            assert!(p.circuit.zero_outputs.iter().all(|&z| out[z] == Fp::ZERO), "{name}: a zero check fails");
            let want: Vec<Fp> = r.eval(&ins).unwrap().iter().map(|v| v.as_fp()).collect();
            assert_eq!(&out[..p.circuit.n_outputs], &want[..], "{name}: outputs differ from Region::eval");
            filled += 1;
        }
        // The regions of `dsig-catena` are checked on their own honest samples there
        // (`tests/weld_pins.rs`); random inputs rarely stay in their proof regime.
        assert!(filled >= 4 || name.starts_with("catena_"), "{name}: only {filled} sample inputs have an honest witness");
    }
    // The boundary vectors that must have an honest witness: equal operands of the comparisons,
    // and the untaken arm's overflow.
    let regions = pinned_regions().unwrap();
    for (name, seed) in [("cmp_shift", 2), ("cmp_shift", 1), ("gated_sub", 2), ("gamma_width", 3), ("divrem", 1)] {
        let (_, r, spec) = regions.iter().find(|(n, _, _)| n == name).unwrap();
        let ins = sample(r, spec, seed);
        let w = region_witness(r, spec, &ins).unwrap_or_else(|e| panic!("{name}/{seed}: {e:?}"));
        let out = pinned_region_circuit(r, spec).unwrap().hg.eval(&w).unwrap();
        let p = pinned_region(r, spec).unwrap();
        assert!(p.circuit.zero_outputs.iter().all(|&z| out[z] == Fp::ZERO), "{name}/{seed}");
    }
}

/// A hint that reads a wire created after its witness is refused, not evaluated on a default.
#[test]
fn tooth_hint_reading_a_later_wire_is_refused() {
    use dsig_field::dcbor::Cbor;
    let (_, r, spec) = pinned_regions().unwrap().into_iter().find(|(n, _, _)| n == "divrem").unwrap();
    let mut p = pinned_region(&r, &spec).unwrap().clone();
    let last = p.circuit.hg.num_wires() as u64 - 1;
    p.hints[0].1 = Cbor::Array(vec![Cbor::Uint(0), Cbor::Array(vec![Cbor::Uint(0), Cbor::Uint(last)])]);
    let ins = sample(&r, &spec, 1);
    assert!(fill_witness(&p, &ins).is_err());
}

/// Completeness on an `Index` output (a proving test): `index_out` returns a word input, its
/// `Index` input and the field element it looks up. The honest proof verifies with the outputs `prove_region` returns
/// (the index as `Val::W`, as public `Index` inputs are given); before the circuit carried its
/// output types, the verifier read every width-less output as `Val::F` and refused this one.
/// A wrong index, the index claimed as a field element, and an index at or above `p` are refused.
#[test]
fn index_output_region_proves_and_verifies() {
    let (_, r, spec) = pinned_regions().unwrap().into_iter().find(|(n, _, _)| n == "index_out").unwrap();
    assert_eq!(r.output_tys(), vec![Ty::Word, Ty::Index, Ty::Field]);
    let ins = [Val::W(1), Val::W(5)];
    let (circ, outs, proof) =
        prove_region(&r, &spec, &ins, &mut Transcript::new(b"index out"), &mut XofRng::from_seed([7; 32])).unwrap();
    assert_eq!(outs, vec![Val::W(5), Val::W(1), Val::F(Fp::new(20))]);
    assert_eq!(circ.output_tys, r.output_tys());
    let verify = |o: &[Val]| verify_region(&circ, &ins, o, &proof, &mut Transcript::new(b"index out"));
    verify(&outs).unwrap();
    for bad in [
        [Val::W(5), Val::W(0), Val::F(Fp::new(20))],
        [Val::W(5), Val::F(Fp::new(1)), Val::F(Fp::new(20))],
        [Val::W(5), Val::W(1 + FP_MODULUS), Val::F(Fp::new(20))],
        [Val::W(5), Val::W(1), Val::W(20)],
        [Val::W(5), Val::W(1), Val::F(Fp::new(10))],
        [Val::W(4), Val::W(1), Val::F(Fp::new(20))],
    ] {
        assert!(verify(&bad).is_err(), "{bad:?}");
    }
}

/// A circuit reading two lookup tables (`box_lookup`: its box's table beside the range table of
/// its `Narrow`) is refused by the prover before proving: the Optic + Shout prover proves one
/// shared table. Lean `oneTable` and `tooth_weld_two_tables` mark the pinned ones.
#[test]
fn two_table_circuits_are_refused_by_the_prover() {
    let (_, r, spec) = pinned_regions().unwrap().into_iter().find(|(n, _, _)| n == "box_lookup").unwrap();
    let ins = [Val::W(1), Val::W(5)];
    assert_eq!(r.eval_honest(&ins).unwrap(), vec![Val::W(25)]);
    match prove_region(&r, &spec, &ins, &mut Transcript::new(b"two tables"), &mut XofRng::from_seed([7; 32])) {
        Err(WeldError::Unsupported(m)) => assert_eq!(m, "the circuit reads two lookup tables; the Optic + Shout prover proves one shared table"),
        other => panic!("{:?}", other.map(|(_, o, _)| o)),
    }
}

/// The loader refuses an entry whose output types disagree with its widths or wire sorts: the
/// `index_out` entry re-pinned with its index output typed as a field element (an `Index` wire),
/// or its field output typed as a word (no width). The entry as emitted, re-encoded and
/// re-pinned the same way, loads.
#[test]
fn tooth_output_types_are_shape_checked() {
    use dsig_field::dcbor::{Cbor, decode, encode_to_vec};
    let p = pinned_region_circuits().iter().find(|p| p.name == "index_out").unwrap();
    assert_eq!(p.circuit.output_tys, vec![Ty::Word, Ty::Index, Ty::Field]);
    assert_eq!(p.circuit.output_bits, vec![Some(8), None, None]);
    let pin = |bytes: &[u8]| {
        let mut h = [0u8; 32];
        dsig_field::keccak::turboshake256(bytes, 0x21, &mut h);
        h.iter().map(|b| format!("{b:02x}")).collect::<String>()
    };
    let with_output_tys = |tys: [u64; 3]| {
        let Some(Cbor::Array(mut entries)) = decode(WELD_CIRCUITS_CBOR) else { panic!("bundle") };
        let i = pinned_region_circuits().iter().position(|p| p.name == "index_out").unwrap();
        let Cbor::Array(fields) = &mut entries[i] else { panic!("entry") };
        fields[8] = Cbor::Array(tys.iter().map(|t| Cbor::Uint(*t)).collect());
        let bytes = encode_to_vec(&Cbor::Array(entries));
        load_pinned_region_circuits(&bytes, &pin(&bytes))
    };
    assert!(with_output_tys([0, 2, 1]).is_ok());
    assert!(with_output_tys([0, 1, 1]).is_err(), "an index output typed as a field element");
    assert!(with_output_tys([0, 2, 0]).is_err(), "a width-less output typed as a word");
    assert!(with_output_tys([0, 2, 2]).is_err(), "a field wire typed as an index");
}

/// A circuit whose input types or widths do not cover its public inputs is refused by the
/// public-input check (`check_public`, which `verify_region` runs before reading the proof, and
/// `fill_witness` before filling): the verifier would otherwise read fewer public inputs than
/// the circuit has, leaving the rest to the prover.
#[test]
fn tooth_short_input_types_are_refused() {
    let (_, r, spec) = pinned_regions().unwrap().into_iter().find(|(n, _, _)| n == "divrem").unwrap();
    let ins = [Val::W(9), Val::W(2)];
    let mut p = pinned_region(&r, &spec).unwrap().clone();
    assert!(fill_witness(&p, &ins).is_ok());
    p.circuit.input_tys.pop();
    p.circuit.input_bits.pop();
    for short in [&ins[..], &ins[..1]] {
        match fill_witness(&p, short) {
            Err(WeldError::Port(m)) => assert_eq!(m, "the circuit has the wrong number of input types or widths"),
            other => panic!("{other:?}"),
        }
    }
}
