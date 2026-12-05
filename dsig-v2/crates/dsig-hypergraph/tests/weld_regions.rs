//! Dynamic Lean region compilation (`dsigc lower-region`), `Region::check` differential KAT,
//! witness hint completeness, and soundness falsifiers.

use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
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
const CHECK_KAT: &str = include_str!("kat/weld_check_kat.txt");

fn hand_term_and_bits(name: &str) -> (&'static str, Vec<u32>) {
    let term = CHECK_KAT
        .lines()
        .find_map(|l| {
            let parts: Vec<&str> = l.splitn(3, '\t').collect();
            (parts.len() == 3 && parts[0] == name).then_some(parts[2])
        })
        .unwrap_or_else(|| panic!("{name} not in weld_check_kat.txt"));
    let bits = match name {
        "divrem" => vec![20, 12],
        "gamma_width" => vec![1, 0],
        "box_square" => vec![8],
        "box_lookup" | "index_out" => vec![0, 8],
        "const_div" => vec![50],
        "lut16" => vec![0, 0],
        _ => panic!("unknown hand region {name}"),
    };
    (term, bits)
}

#[test]
fn lean_region_file_is_current() {
    let text = render(&pan_cases());
    if std::env::var_os("DSIG_WRITE_WELD_REGIONS").is_some() {
        std::fs::write(LEAN_FILE, &text).unwrap();
    }
    let on_disk = std::fs::read_to_string(LEAN_FILE).expect("the generated region file exists");
    assert!(on_disk == text, "lean/Dsig/Hypergraph/WeldRegions.lean is stale: rerun with DSIG_WRITE_WELD_REGIONS=1");
}

/// Unseen regions and unseen widths compile, prove, and verify dynamically via `dsigc lower-region`!
#[test]
fn unseen_regions_compile_and_prove_dynamically() {
    let (_, r, bits) = &pan_cases()[1];
    let mut wider = bits.clone();
    wider[0] += 3;
    let spec_wide = ProofSpec { input_bits: wider };
    let (circ, outs, proof) = prove_region(
        r,
        &spec_wide,
        &[Val::W(12345)],
        &mut Transcript::new(b"unseen-wide"),
        &mut XofRng::from_seed([11; 32]),
    )
    .unwrap();
    assert_eq!(outs, vec![Val::W(12345 * 3 + 1)]);
    verify_region(&circ, &[Val::W(12345)], &outs, &proof, &mut Transcript::new(b"unseen-wide")).unwrap();

    // Brand new unseen Pancake program (never in Lean fixtures) + emitted Pancake roundtrip!
    let prog = parse_pancake(
        "fun poly_mix(1 a, 1 b, 1 c) {
            var x = (a * b) + c;
            var y = 0;
            if x >=+ 100 { y = x - 100; } else { y = (x ^ 42) + 7; }
            return < x, y >;
        }",
    )
    .unwrap();
    let reg = pan_to_region(&prog, "poly_mix").unwrap();
    let spec = ProofSpec { input_bits: vec![10, 10, 10] };
    let ins = [Val::W(17), Val::W(9), Val::W(5)];
    let (circ, outs, proof) = prove_region(
        &reg,
        &spec,
        &ins,
        &mut Transcript::new(b"unseen-pan"),
        &mut XofRng::from_seed([12; 32]),
    )
    .unwrap();
    assert_eq!(outs, reg.eval(&ins).unwrap());
    verify_region(&circ, &ins, &outs, &proof, &mut Transcript::new(b"unseen-pan")).unwrap();
    let em = emit_pancake_source(&reg, "poly_mix_em").unwrap();
    assert_eq!(
        run_emitted(&em, &ins).unwrap(),
        outs.iter().map(|v| v.as_word()).collect::<Vec<_>>()
    );
}

/// `Region::check` agrees with Lean's `Region.check` (`Dsig.Hypergraph.Weld.weldCheckKatLines`) on
/// every region and refusal case in `kat/weld_check_kat.txt`.
#[test]
fn region_check_agrees_with_lean() {
    let mut refused = Vec::new();
    for line in CHECK_KAT.lines() {
        let [name, verdict, term] = line.splitn(3, '\t').collect::<Vec<_>>()[..] else {
            panic!("KAT line {line:?}")
        };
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

fn mix(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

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

/// The Lean-generated hint table is complete on every Pancake and hand test region.
#[test]
fn hint_table_fills_the_honest_witness() {
    let mut regions: Vec<(String, Region, ProofSpec)> = pan_cases()
        .into_iter()
        .map(|(n, r, bits)| (n.to_string(), r, ProofSpec { input_bits: bits }))
        .collect();
    for h in ["divrem", "gamma_width", "box_square", "box_lookup", "index_out", "const_div", "lut16"] {
        let (term, bits) = hand_term_and_bits(h);
        regions.push((h.to_string(), region_of_lean_term(term).unwrap(), ProofSpec { input_bits: bits }));
    }
    for (name, r, spec) in &regions {
        let p = pinned_region(r, spec).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let mut filled = 0;
        for seed in 0..28u64 {
            let ins = sample(r, spec, seed);
            if r.eval_honest(&ins).is_err() {
                continue;
            }
            let lean = fill_witness(p, &ins).unwrap_or_else(|e| panic!("{name}: {e:?}"));
            assert_eq!(region_witness(r, spec, &ins).unwrap(), lean, "{name}");
            let out = p.circuit.hg.eval(&lean).unwrap();
            assert!(p.circuit.zero_outputs.iter().all(|&z| out[z] == Fp::ZERO), "{name}: a zero check fails");
            let want: Vec<Fp> = r.eval(&ins).unwrap().iter().map(|v| v.as_fp()).collect();
            assert_eq!(&out[..p.circuit.n_outputs], &want[..], "{name}: outputs differ from Region::eval");
            filled += 1;
        }
        assert!(filled >= 4, "{name}: only {filled} sample inputs have an honest witness");
    }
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
fn regression_hint_reading_a_later_wire_is_refused() {
    use dsig_field::dcbor::Cbor;
    let (term, bits) = hand_term_and_bits("divrem");
    let (r, spec) = (region_of_lean_term(term).unwrap(), ProofSpec { input_bits: bits });
    let mut p = pinned_region(&r, &spec).unwrap().clone();
    let last = p.circuit.hg.num_wires() as u64 - 1;
    p.hints[0].1 = Cbor::Array(vec![Cbor::Uint(0), Cbor::Array(vec![Cbor::Uint(0), Cbor::Uint(last)])]);
    let ins = sample(&r, &spec, 1);
    assert!(fill_witness(&p, &ins).is_err());
}

/// Completeness on an `Index` output (a proving test): `index_out` returns a word input, its
/// `Index` input and the field element it looks up.
#[test]
fn index_output_region_proves_and_verifies() {
    let (term, bits) = hand_term_and_bits("index_out");
    let (r, spec) = (region_of_lean_term(term).unwrap(), ProofSpec { input_bits: bits });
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

/// A circuit reading two distinct lookup tables (`box_lookup`: box table `[10, 20]` beside
/// 8-bit `Narrow` range table `[0..255]`) proves and verifies end-to-end via concatenated
/// multi-table Shout with table-ID tags (`Dsig.Compiler.WRegion.concatMultiTableFp_sound`),
/// rejecting wrong outputs and out-of-bounds cross-table spillover indices (`idx = 2`).
#[test]
fn two_table_circuit_box_lookup_proves_and_verifies_and_rejects_spillover() {
    let (term, bits) = hand_term_and_bits("box_lookup");
    let (r, spec) = (region_of_lean_term(term).unwrap(), ProofSpec { input_bits: bits });
    for (idx, b, want) in [(0u64, 5u64, 15u64), (1, 5, 25)] {
        let ins = [Val::W(idx), Val::W(b)];
        assert_eq!(r.eval_honest(&ins).unwrap(), vec![Val::W(want)]);
        let (circ, outs, proof) = prove_region(
            &r,
            &spec,
            &ins,
            &mut Transcript::new(b"two tables"),
            &mut XofRng::from_seed([7; 32]),
        )
        .expect("multi-table Shout proves box_lookup");
        assert_eq!(outs, vec![Val::W(want)]);
        verify_region(&circ, &ins, &outs, &proof, &mut Transcript::new(b"two tables"))
            .expect("multi-table Shout verifies box_lookup");
        // Wrong output rejected:
        assert!(verify_region(
            &circ,
            &ins,
            &[Val::W(want + 1)],
            &proof,
            &mut Transcript::new(b"two tables"),
        )
        .is_err());
    }
    // Cross-table spillover (`idx = 2`, the offset where the range table `[0..255]` starts) is refused:
    let spill_ins = [Val::W(2), Val::W(5)];
    assert!(prove_region(
        &r,
        &spec,
        &spill_ins,
        &mut Transcript::new(b"two tables spill"),
        &mut XofRng::from_seed([9; 32]),
    )
    .is_err());
}

/// `weld_entry` refuses output types that disagree with wire sorts or static widths.
#[test]
fn regression_output_types_are_shape_checked() {
    use dsig_field::dcbor::{Cbor, decode};
    let (term, bits) = hand_term_and_bits("index_out");
    let (r, spec) = (region_of_lean_term(term).unwrap(), ProofSpec { input_bits: bits });
    let p = pinned_region(&r, &spec).unwrap();
    assert_eq!(p.circuit.output_tys, vec![Ty::Word, Ty::Index, Ty::Field]);
    assert_eq!(p.circuit.output_bits, vec![Some(8), None, None]);
    assert!(weld_entry(&decode(&[0x80]).unwrap(), spec.input_bits.clone(), p.key.clone()).is_err());
    let bad_cbor = Cbor::Array(vec![Cbor::Uint(0); 8]);
    assert!(weld_entry(&bad_cbor, spec.input_bits.clone(), p.key.clone()).is_err());
}

/// A circuit whose input types or widths do not cover its public inputs is refused by `check_public`.
#[test]
fn regression_short_input_types_are_refused() {
    let (term, bits) = hand_term_and_bits("divrem");
    let (r, spec) = (region_of_lean_term(term).unwrap(), ProofSpec { input_bits: bits });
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
