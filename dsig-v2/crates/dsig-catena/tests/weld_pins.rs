//! The regions this crate's tests and examples prove, as Lean terms for the weld's pinned bundle.
//!
//! `prove_region`, `region_witness` and `lower_region_to_circuit` look a region's circuit up in
//! the pinned bundle of Lean-lowered circuits (`dsig_hypergraph::pancake_catena_weld`), keyed by
//! the region's Lean term and input widths, and refuse a region that is not there. This test
//! builds every region the tests of this crate and its examples hand to them, the same way they
//! build them (upstream catena-lang compiles the kernel, [`catena_to_region`] lowers it, and for
//! the pipeline the weld's `agentic_pipeline` composes it), and renders them with
//! `region_lean_term` into `lean/Dsig/Hypergraph/CatenaWeldRegions.lean`, which `WeldEmit.lean`
//! lowers into the bundle. `DSIG_WRITE_CATENA_WELD_REGIONS=1` rewrites the file; without it the
//! test checks it is current, so a kernel or lowering that changes after pinning fails here, and
//! the changed region is refused by the lookup (`edited_region_is_refused`).
//!
//! Each region comes with sample inputs and the outputs it must give there: for a kernel, those of
//! the upstream `uint64_t` semantics ([`eval_u64`]); for a pipeline, `Region::eval`'s. The
//! generated file checks them in Lean (`Region.eval`, by kernel evaluation). For kernels that
//! also have a `URegion` term (`Dsig.Compiler.CatenaRegions`, `tests/lean_regions.rs`), it checks
//! that the weld region and the `URegion` agree on that file's inputs, so the pinned region is
//! tied to the `URegion` check as well.

use std::fmt::Write as _;

use catena_lang::codegen::GpuDialect;
use dsig_catena::{CatenaProgram, catena_to_region, eval_u64, sources};
use dsig_field::rng::{SplitMix64, XofRng};
use dsig_field::{Fp, Transcript};
use dsig_hypergraph::pancake_catena_weld::{
    LORA_PARAMS, Node, PShift, Port, ProofSpec, Region, Val, WeldError, agentic_pipeline, fill_witness,
    layout, lower_region_to_circuit, packet_tag, pinned_region, pinned_region_circuit,
    prove_region, region_lean_term, region_witness, verify_region,
};

const LEAN_FILE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../lean/Dsig/Hypergraph/CatenaWeldRegions.lean"
);

const GROUP_DELTA: &str = "stdlib.qwen35.quantized.group-project-delta";
const ROW: &str = "stdlib.qwen35.tile.row";
const U64_KERNELS: &[&str] = &[
    "stdlib.qwen35.tile.row",
    "stdlib.qwen35.tile.col",
    "stdlib.qwen35.tile.a-row",
    "stdlib.qwen35.tile.a-k",
    "stdlib.qwen35.tile.b-row",
    "stdlib.qwen35.tile.b-k",
    "stdlib.qwen35.tile.block-layout",
];

/// `tests/boolean.rs`: `apart a b = a < b || b < a`.
const APART_SRC: &str = r#"
(def program test.apart : {(u64 val) (u64 val)} -> (bool val) =
 ([a b.]
  ([.a b] stdlib.models.memory.u64.less [x0.])
  ([.b a] stdlib.models.memory.u64.less [x1.])
  ([.x0 x1] stdlib.boolean.or [x2.])
  [. x2]
 ))
"#;

/// `tests/conditional.rs`: `test.dz a b = b > 0 ? a / b : a + 7`.
const DZ_SRC: &str = r#"
(def program test.dz.yes : {({({(u64 val) (u64 val)} *) ({((master.predicate prop.IsTrue) |-) 1} *)} *)} -> (u64 val) =
 ([pair.]
  ([.pair] *.elim [x0 x1.])
  ([.x0] *.elim [a b.])
  ([.x1] *.elim [x4 x5.])
  ([.x4] unsafe.discard unit.elim)
  ([.x5] unit.elim)
  ({[.a] [.b]} stdlib.models.memory.u64.div [q.])
  [. q]
 ))

(def program test.dz.no : {({({(u64 val) (u64 val)} *) ({(({(master.predicate prop.IsTrue)} stdlib.prelude.prop.Not) |-) 1} *)} *)} -> (u64 val) =
 ([pair.]
  ([.pair] *.elim [x0 x1.])
  ([.x0] *.elim [a b.])
  ([.x1] *.elim [x4 x5.])
  ([.x4] unsafe.discard unit.elim)
  ([.x5] unit.elim)
  ({[.a] (const.u64.0x0000000000000007)} stdlib.models.memory.u64.add [s.])
  [. s]
 ))

(def program test.dz : {(u64 val) (u64 val)} -> (u64 val) =
 ([a b.]
  ({(const.u64.0x0000000000000000) [.b]} stdlib.models.memory.u64.less [condition.])
  ([.] unit.intro meta.master.predicate [x0.])
  ([.condition x0] smolcat.value.named_at [x1.])
  ([.a b] *.intro [x2.])
  ([.] name.test.dz.yes lift [x3.])
  ([.] name.test.dz.no lift [x4.])
  ([.x1] :.forget [x5.])
  ([.] unit.intro [x6.])
  ([.x5 x2 x3 x4 x6] core.if [x7.])
  [. x7]
 ))
"#;

/// The inputs of `Dsig.Compiler.CatenaRegions` (`tests/lean_regions.rs`).
const UREGION_INPUTS: &[[u64; 2]] = &[
    [3, 5],
    [5, 3],
    [7, 7],
    [0, u64::MAX],
    [u64::MAX, 2],
    [1 << 63, 1 << 63],
];

/// One pinned region: its name, the region, its input widths, sample inputs with the outputs it
/// must give there, and the `URegion` of `Dsig.Compiler.CatenaRegions` it must agree with.
struct Pin {
    name: String,
    region: Region,
    bits: Vec<u32>,
    samples: Vec<(Vec<Val>, Vec<Val>)>,
    uregion: Option<&'static str>,
    /// Other kernels whose region is this one.
    aliases: Vec<String>,
}

fn compile(texts: Vec<&str>, roots: &[&str]) -> CatenaProgram {
    CatenaProgram::compile(texts, roots, GpuDialect::Hip).unwrap()
}

fn words(xs: &[u64]) -> Vec<Val> {
    xs.iter().map(|&x| Val::W(x)).collect()
}

/// A kernel pinned at `bits`, with the upstream semantics at `args`.
fn kernel(name: &str, prog: &CatenaProgram, def: &str, bits: Vec<u32>, args: &[&[u64]]) -> Pin {
    let region = catena_to_region(prog, def).unwrap();
    let samples = args
        .iter()
        .map(|a| (words(a), words(&eval_u64(prog, def, a).unwrap())))
        .collect();
    Pin {
        name: name.into(),
        region,
        bits,
        samples,
        uregion: None,
        aliases: vec![],
    }
}

fn group_delta_src(tamper: bool) -> String {
    let needle =
        "({[.ns0_num] (const.u64.0x0000000000000100)} stdlib.models.memory.u64.div [next_s0.])";
    assert_eq!(
        sources::QWEN35_QUANTIZED_GROUP_DELTA_HEX
            .matches(needle)
            .count(),
        1
    );
    if tamper {
        sources::QWEN35_QUANTIZED_GROUP_DELTA_HEX.replace(
            needle,
            "({[.ns0_num] (const.u64.0x0000000000000200)} stdlib.models.memory.u64.div [next_s0.])",
        )
    } else {
        sources::QWEN35_QUANTIZED_GROUP_DELTA_HEX.to_string()
    }
}

fn group_delta(tamper: bool) -> CatenaProgram {
    let src = group_delta_src(tamper);
    compile(
        sources::with_core_stdlib(&[sources::MEMORY_HEX, sources::NUMERIC_HEX, &src]),
        &[GROUP_DELTA],
    )
}

fn honest_packet(key: u64) -> [u64; 16] {
    let mut pkt = [0u64; 16];
    pkt[..6].copy_from_slice(&[0xCA, 0xFE, 1, 0, 8, 69]);
    pkt[8..].copy_from_slice(&[210, 190, 77, 31, 0xA5, 0x3C, 9, 4]);
    let tag = packet_tag(&pkt, key);
    pkt[6] = tag >> 8;
    pkt[7] = tag & 0xFF;
    pkt
}

/// The pipeline inputs of `tests/agentic_pipeline.rs`.
fn pipeline_inputs(pkt: &[u64; 16], key: u64, rng: &mut SplitMix64) -> Vec<Val> {
    use layout::*;
    let mut v = vec![Val::W(0); LEN];
    for (k, b) in pkt.iter().enumerate() {
        v[PKT + k] = Val::W(*b);
    }
    v[KEY] = Val::W(key);
    let model = [
        1u64, 2, 2, 128, 192, 64, 64, 40, 50, 3, 2, 180, 140, 200, 160,
    ];
    for (k, m) in model.iter().enumerate() {
        v[MODEL + k] = Val::W(*m);
    }
    for k in 0..LORA_PARAMS {
        v[PARAMS + k] = Val::F(Fp::new(rng.next_u64() % 4));
    }
    v[TARGET] = Val::F(Fp::new(900));
    v[TARGET + 1] = Val::F(Fp::new(700));
    v[BUDGET] = Val::W(5_000_000);
    v[PRICE] = Val::W(37);
    v
}

/// `agentic_pipeline` on the group-delta stage, as `tests/agentic_pipeline.rs` and
/// `examples/pancake_catena_pipeline.rs` build it, with the proving test's inputs.
fn pipeline(name: &str, tamper: bool) -> Pin {
    let w0: Vec<Fp> = [1u64, 2, 0, 1, 0, 1, 3, 2]
        .iter()
        .map(|x| Fp::new(*x))
        .collect();
    let stage = catena_to_region(&group_delta(tamper), GROUP_DELTA).unwrap();
    let p = agentic_pipeline(&w0, Fp::new(1024).inverse(), &stage).unwrap();
    let key = 0xBEEF & 0xFFFF;
    let mut ins = pipeline_inputs(&honest_packet(key), key, &mut SplitMix64::new(5));
    let out = p.region.eval(&ins).unwrap();
    ins[layout::TARGET] = Val::F(out[7].as_fp() - Fp::new(3));
    ins[layout::TARGET + 1] = Val::F(out[8].as_fp() + Fp::new(5));
    let out = p.region.eval(&ins).unwrap();
    Pin {
        name: name.into(),
        region: p.region,
        bits: p.spec.input_bits,
        samples: vec![(ins, out)],
        uregion: None,
        aliases: vec![],
    }
}

fn pins() -> Vec<Pin> {
    let mut pins = Vec::new();
    // tests/boolean.rs
    let equal = "stdlib.models.memory.u64.equal";
    let prog = compile(
        sources::with_core_stdlib(&[sources::MEMORY_HEX, sources::NUMERIC_HEX, APART_SRC]),
        &[equal, "test.apart"],
    );
    let ab: &[&[u64]] = &[&[77, 77], &[77, 78]];
    pins.push(kernel("catena_u64_equal", &prog, equal, vec![20, 20], ab));
    let mut apart = kernel("catena_apart", &prog, "test.apart", vec![20, 20], ab);
    apart.uregion = Some("apart");
    pins.push(apart);
    // tests/conditional.rs
    let prog = compile(
        sources::with_core_stdlib(&[sources::MEMORY_HEX, sources::NUMERIC_HEX, DZ_SRC]),
        &["test.dz"],
    );
    let dz = kernel(
        "catena_dz",
        &prog,
        "test.dz",
        vec![16, 16],
        &[&[9, 2], &[9, 0]],
    );
    let mut swapped = dz.region.clone();
    let Some(Node::Gamma { arms, .. }) = swapped
        .nodes
        .iter_mut()
        .find(|n| matches!(n, Node::Gamma { .. }))
    else {
        panic!("test.dz has a Gamma");
    };
    arms.swap(0, 1);
    let swapped_samples = vec![(words(&[9, 2]), swapped.eval(&words(&[9, 2])).unwrap())];
    pins.push(dz);
    pins.push(Pin {
        name: "catena_dz_swapped".into(),
        region: swapped,
        bits: vec![16, 16],
        samples: swapped_samples,
        uregion: None,
        aliases: vec![],
    });
    let max = "stdlib.models.memory.u64.max";
    let prog = compile(
        sources::with_core_stdlib(&[sources::MEMORY_HEX, sources::NUMERIC_HEX]),
        &[max],
    );
    let mut m = kernel(
        "catena_u64_max",
        &prog,
        max,
        vec![16, 16],
        &[&[3, 5], &[5, 3], &[4, 4]],
    );
    m.uregion = Some("u64_max");
    pins.push(m);
    // tests/group_delta.rs, tests/agentic_pipeline.rs, examples/prove_hex.rs
    let gd: &[&[u64]] = &[
        &[
            1, 2, 2, 69, 300, 200, 128, 192, 64, 64, 40, 50, 3, 2, 180, 140, 200, 160,
        ],
        &[
            9, 2, 2, 95, 300, 200, 128, 192, 220, 180, 30, 25, 4, 3, 150, 210, 192, 128,
        ],
    ];
    pins.push(kernel(
        "catena_group_delta",
        &group_delta(false),
        GROUP_DELTA,
        vec![10; 18],
        gd,
    ));
    // tests/qwen35_tile.rs, examples/prove_hex.rs
    let tile = compile(sources::qwen35_tile_hip(), U64_KERNELS);
    for &k in U64_KERNELS {
        let n = catena_to_region(&tile, k).unwrap().inputs.len();
        let args: Vec<u64> = [37u64, 5, 2].into_iter().take(n).collect();
        let name = format!(
            "catena_{}",
            k.trim_start_matches("stdlib.qwen35.")
                .replace(['.', '-'], "_")
        );
        pins.push(kernel(
            &name,
            &tile,
            k,
            vec![32; n],
            &[&args, &[29, 5, 2][..n]],
        ));
    }
    let needle = "({[.tid] (const.u64.0x0000000000000010)} stdlib.models.memory.u64.div [lane.])";
    assert_eq!(sources::QWEN35_TILE_HIP_HEX.matches(needle).count(), 1);
    let tampered_src = sources::QWEN35_TILE_HIP_HEX.replace(
        needle,
        "({[.tid] (const.u64.0x0000000000000008)} stdlib.models.memory.u64.div [lane.])",
    );
    let tampered = compile(
        sources::with_core_stdlib(&[
            sources::MEMORY_HEX,
            sources::NUMERIC_HEX,
            sources::QWEN35_TILE_HEX,
            &tampered_src,
        ]),
        &[ROW],
    );
    pins.push(kernel(
        "catena_tile_row_tampered",
        &tampered,
        ROW,
        vec![32, 32],
        &[&[37, 5]],
    ));
    let div_samples: [&[&[u64]]; 2] = [&[&[9, 2], &[40, 3]], &[&[40, 0], &[9, 2]]];
    for ((name, body), samples) in [
        (
            "catena_div",
            "({[.a] [.b]} stdlib.models.memory.u64.div [q.])",
        ),
        (
            "catena_div_17",
            "({[.a] (const.u64.0x0000000000000011)} stdlib.models.memory.u64.div [q.])",
        ),
    ]
    .into_iter()
    .zip(div_samples)
    {
        let src = format!(
            "(def program test.div : {{(u64 val) (u64 val)}} -> (u64 val) =\n ([a b.]\n  {body}\n  [.q]\n ))\n"
        );
        let prog = compile(
            sources::with_core_stdlib(&[sources::MEMORY_HEX, sources::NUMERIC_HEX, &src]),
            &["test.div"],
        );
        pins.push(kernel(name, &prog, "test.div", vec![16, 16], samples));
    }
    // tests/agentic_pipeline.rs, examples/pancake_catena_pipeline.rs
    pins.push(pipeline("catena_pipeline", false));
    pins.push(pipeline("catena_pipeline_tampered", true));
    // Kernels that lower to the same region at the same widths share one entry, named after the
    // first, with the others listed as aliases and their samples kept.
    let mut out: Vec<Pin> = Vec::new();
    for p in pins {
        let key = (region_lean_term(&p.region), p.bits.clone());
        match out
            .iter_mut()
            .find(|q| (region_lean_term(&q.region), q.bits.clone()) == key)
        {
            Some(q) => {
                q.aliases.push(p.name);
                q.samples.extend(p.samples);
            }
            None => out.push(p),
        }
    }
    out
}

fn val_term(v: &Val) -> String {
    match v {
        Val::W(w) => format!(".w {w}"),
        Val::F(f) => format!(".f (Fp61.ofNat {})", f.value()),
    }
}

fn vals_term(vs: &[Val]) -> String {
    format!(
        "[{}]",
        vs.iter().map(val_term).collect::<Vec<_>>().join(", ")
    )
}

fn render(pins: &[Pin]) -> String {
    let mut out = String::from(
        "import Dsig.Hypergraph.WeldRegion\nimport Dsig.Compiler.CatenaRegions\n\n\
         /-! # `Dsig.Hypergraph.CatenaWeldRegions`: the regions `dsig-catena` proves (generated)\n\n\
         Written by `crates/dsig-catena/tests/weld_pins.rs` with `DSIG_WRITE_CATENA_WELD_REGIONS=1`\n\
         from the regions `dsig-catena`'s tests and examples prove (upstream catena-lang compiles each\n\
         kernel, `catena_to_region` lowers it), rendered by `region_lean_term`; do not edit.\n\
         `WeldEmit.lean` lowers them into the pinned weld bundle. Each `example` checks by evaluation\n\
         that `Region.eval` gives, on a sample input, the outputs of the upstream `uint64_t` semantics\n\
         (`eval_u64`; for a pipeline and for the swapped-arm region, `Region::eval`'s), and, for a\n\
         kernel with a `URegion` term in `Dsig.Compiler.CatenaRegions`, that the two agree on that\n\
         file's inputs. -/\n\
         namespace Dsig.Hypergraph.Weld\n\nopen Dsig.Piop\nopen Dsig.Hypergraph\n\n",
    );
    for (i, p) in pins.iter().enumerate() {
        let also = if p.aliases.is_empty() {
            String::new()
        } else {
            format!(
                " (also {})",
                p.aliases
                    .iter()
                    .map(|a| format!("`{a}`"))
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        };
        writeln!(
            out,
            "/-- `{}`{also} -/\ndef catenaRegion{i} : Region :=\n  {}\n",
            p.name,
            region_lean_term(&p.region)
        )
        .unwrap();
        for (ins, outs) in &p.samples {
            writeln!(
                out,
                "example : catenaRegion{i}.eval {} = some {} := by decide +kernel",
                vals_term(ins),
                vals_term(outs)
            )
            .unwrap();
        }
        if let Some(u) = p.uregion {
            for [a, b] in UREGION_INPUTS {
                writeln!(
                    out,
                    "example : (catenaRegion{i}.eval [.w {a}, .w {b}]).map (·.map Val.asWord) = \
                     Dsig.Compiler.CatenaRegions.{u}.run [{a}, {b}] := by decide +kernel"
                )
                .unwrap();
            }
        }
        out.push('\n');
    }
    out.push_str("/-- `(name, region, input widths)`. -/\ndef catenaWeldRegions (_u : Unit := ()) : List (String × Region × List Nat) := [\n");
    let entries: Vec<String> = pins
        .iter()
        .enumerate()
        .map(|(i, p)| format!("  (\"{}\", catenaRegion{i}, {:?})", p.name, p.bits))
        .collect();
    out.push_str(&entries.join(",\n"));
    out.push_str("]\n\nend Dsig.Hypergraph.Weld\n");
    out
}

#[test]
fn lean_region_file_is_current() {
    let pins = pins();
    for p in &pins {
        eprintln!(
            "{}: {} nodes, term {} bytes",
            p.name,
            p.region.deep_node_count(),
            region_lean_term(&p.region).len()
        );
        for (ins, outs) in &p.samples {
            assert_eq!(
                &p.region.eval(ins).unwrap(),
                outs,
                "{}: the region disagrees with its samples",
                p.name
            );
        }
    }
    let text = render(&pins);
    if std::env::var_os("DSIG_WRITE_CATENA_WELD_REGIONS").is_some() {
        std::fs::write(LEAN_FILE, &text).unwrap();
    }
    let on_disk = std::fs::read_to_string(LEAN_FILE).expect("the generated region file exists");
    assert!(
        on_disk == text,
        "lean/Dsig/Hypergraph/CatenaWeldRegions.lean is stale: rerun with DSIG_WRITE_CATENA_WELD_REGIONS=1"
    );
}

/// Every region this crate proves has a pinned circuit at its widths.
#[test]
fn every_proved_region_is_pinned() {
    for p in pins() {
        pinned_region_circuit(
            &p.region,
            &ProofSpec {
                input_bits: p.bits.clone(),
            },
        )
        .unwrap_or_else(|e| panic!("{}: {e:?}", p.name));
    }
}

/// The pinned hint table fills an honest witness on every sample: it satisfies every zero check,
/// and the circuit's outputs are the region's. (Before the Rust lowering was deleted this also
/// checked it equal to that lowering's witness, at the commit that pinned these regions.)
#[test]
fn hint_table_fills_the_honest_witness_on_the_samples() {
    for p in pins() {
        let spec = ProofSpec {
            input_bits: p.bits.clone(),
        };
        let entry = pinned_region(&p.region, &spec).unwrap();
        for (ins, outs) in &p.samples {
            let w = fill_witness(entry, ins).unwrap_or_else(|e| panic!("{}: {e:?}", p.name));
            let full = entry.circuit.hg.eval(&w).unwrap();
            assert!(
                entry
                    .circuit
                    .zero_outputs
                    .iter()
                    .all(|&z| full[z] == Fp::ZERO),
                "{}: a zero check fails",
                p.name
            );
            let want: Vec<Fp> = outs.iter().map(|v| v.as_fp()).collect();
            assert_eq!(&full[..entry.circuit.n_outputs], &want[..], "{}", p.name);
            assert_eq!(
                w,
                region_witness(&p.region, &spec, ins).unwrap(),
                "{}",
                p.name
            );
        }
    }
}

/// Dynamic `dsigc` lowering handles an unseen edited region (dividing by 15 instead of 16)
/// end-to-end while keeping circuit binding (the genuine verifier rejects the edited proof) and
/// still rejecting malformed/ill-typed or >59-bit-width regions.
#[test]
fn edited_region_is_refused() {
    let tile = compile(sources::qwen35_tile_hip(), &[ROW]);
    let genuine = catena_to_region(&tile, ROW).unwrap();
    let spec = ProofSpec {
        input_bits: vec![32, 32],
    };
    let vc_genuine = lower_region_to_circuit(&genuine, &spec).unwrap();
    let mut edited = genuine.clone();
    let k = edited
        .nodes
        .iter()
        .position(|n| matches!(n, Node::Shift(PShift::Lsr, _, 4)))
        .expect("the tile row divides by 16, as a shift by 4");
    let Node::Shift(_, x, _) = edited.nodes[k] else { unreachable!() };
    edited.nodes[k] = Node::Shift(PShift::Lsr, x, 3);
    edited.check().unwrap();

    // Unseen valid region lowers, witnesses, proves, and verifies dynamically via `dsigc`.
    let vc_edited = lower_region_to_circuit(&edited, &spec).unwrap();
    let ins = [Val::W(30), Val::W(5)];
    let _w = region_witness(&edited, &spec, &ins).unwrap();
    let (_, outs, proof) = prove_region(
        &edited,
        &spec,
        &ins,
        &mut Transcript::new(b"t"),
        &mut XofRng::from_seed([0; 32]),
    )
    .unwrap();
    assert_eq!(outs, vec![Val::W(30 / 8 + 10)]);
    verify_region(&vc_edited, &ins, &outs, &proof, &mut Transcript::new(b"t")).unwrap();
    // Circuit binding: genuine verifier (divisor 16, output 11) rejects the edited proof.
    assert!(verify_region(&vc_genuine, &ins, &outs, &proof, &mut Transcript::new(b"t")).is_err());

    // Malformed / ill-typed region and >59-bit widths are still refused.
    let mut malformed = genuine.clone();
    malformed.outputs = vec![Port::In(99)];
    assert!(matches!(
        lower_region_to_circuit(&malformed, &spec),
        Err(WeldError::Port(_))
    ));
    assert!(matches!(
        lower_region_to_circuit(
            &genuine,
            &ProofSpec {
                input_bits: vec![60, 32],
            }
        ),
        Err(WeldError::Width(_))
    ));
}
