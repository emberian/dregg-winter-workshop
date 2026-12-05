//! Compile a Catena definition with the upstream catena-lang compiler, lower it to a region,
//! prove and verify it, and print sizes and timings.
//!
//! ```text
//! cargo run --release -p dsig-catena --example prove_hex
//! cargo run --release -p dsig-catena --example prove_hex -- <file.hex> <def> <input bits> [u64 args...]
//! ```
//!
//! With no arguments it proves `stdlib.qwen35.tile.row(29, 5)` from catena-models'
//! `qwen35_tile_hip.hex` and the group-delta kernel. A given file is compiled after the core
//! stdlib and catena-models' `memory.hex` and `numeric.hex`. Timings are only meaningful in a
//! build with `RUSTFLAGS="-C target-cpu=native"`.

use std::time::Instant;

use catena_lang::codegen::GpuDialect;
use dsig_catena::{CatenaProgram, catena_to_region, eval_u64, sources};
use dsig_field::Transcript;
use dsig_field::rng::XofRng;
use dsig_hypergraph::pancake_catena_weld::{
    ProofSpec, Val, lower_region_to_circuit, prove_region, verify_region,
};

fn run(texts: Vec<&str>, def: &str, bits: u32, args: &[u64]) {
    let t = Instant::now();
    let prog = CatenaProgram::compile(texts, &[def], GpuDialect::Hip).expect("catena-lang");
    let region = catena_to_region(&prog, def).expect("lowering");
    let compile = t.elapsed();
    let want = eval_u64(&prog, def, args).expect("upstream-semantics evaluation");
    let spec = ProofSpec {
        input_bits: vec![bits; args.len()],
    };
    let ins: Vec<Val> = args.iter().map(|&v| Val::W(v)).collect();
    let t = Instant::now();
    let (circ, outs, proof) = prove_region(
        &region,
        &spec,
        &ins,
        &mut Transcript::new(b"prove_hex"),
        &mut XofRng::from_seed([0x21; 32]),
    )
    .expect("prove");
    let prove = t.elapsed();
    let got: Vec<u64> = outs.iter().map(|v| v.as_word()).collect();
    assert_eq!(
        got, want,
        "proved outputs differ from the upstream semantics"
    );
    let t = Instant::now();
    let vc = lower_region_to_circuit(&region, &spec).expect("verifier circuit");
    verify_region(&vc, &ins, &outs, &proof, &mut Transcript::new(b"prove_hex")).expect("verify");
    let verify = t.elapsed();
    println!(
        "{def}{args:?} -> {got:?} | region nodes {} | circuit edges {} | proof {:.2} KiB | \
         compile+lower {compile:?} | prove {prove:?} | verify {verify:?}",
        region.deep_node_count(),
        circ.hg.num_edges(),
        proof.size_bytes() as f64 / 1024.0,
    );
}

fn main() {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    if let [path, def, bits, rest @ ..] = argv.as_slice() {
        let raw_text = std::fs::read_to_string(path).expect("read .hex file");
        let text = sources::instantiate_template(&raw_text);
        let bits: u32 = bits.parse().expect("input bits");
        let args: Vec<u64> = rest
            .iter()
            .map(|s| s.parse().expect("u64 argument"))
            .collect();
        run(
            sources::with_core_stdlib(&[sources::MEMORY_HEX, sources::NUMERIC_HEX, &text]),
            def,
            bits,
            &args,
        );
        return;
    }
    assert!(
        argv.is_empty(),
        "usage: prove_hex [<file.hex> <def> <input bits> [u64 args...]]"
    );
    run(
        sources::qwen35_tile_hip(),
        "stdlib.qwen35.tile.row",
        32,
        &[29, 5],
    );
    run(
        sources::with_core_stdlib(&[
            sources::MEMORY_HEX,
            sources::NUMERIC_HEX,
            sources::QWEN35_QUANTIZED_GROUP_DELTA_HEX,
        ]),
        "stdlib.qwen35.quantized.group-project-delta",
        10,
        &[
            1, 2, 2, 69, 300, 200, 128, 192, 64, 64, 40, 50, 3, 2, 180, 140, 200, 160,
        ],
    );
}
