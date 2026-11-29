//! The quantized group-projection + Gated-DeltaNet kernel (written for dsig, compiled by
//! upstream catena-lang): lowered to a region, checked against the upstream-semantics evaluator
//! and a direct Rust transcription of its source, and proved.

use catena_lang::codegen::GpuDialect;
use dsig_catena::{CatenaProgram, catena_to_region, eval_u64, sources};
use dsig_field::rng::XofRng;
use dsig_field::Transcript;
use dsig_hypergraph::pancake_catena_weld::{
    ProofSpec, Val, lower_region_to_circuit, prove_region, verify_region,
};

const DEF: &str = "stdlib.qwen35.quantized.group-project-delta";

fn program() -> CatenaProgram {
    CatenaProgram::compile(
        sources::with_core_stdlib(&[
            sources::MEMORY_HEX,
            sources::NUMERIC_HEX,
            sources::QWEN35_QUANTIZED_GROUP_DELTA_HEX,
        ]),
        &[DEF],
        GpuDialect::Hip,
    )
    .unwrap()
}

/// The kernel source, transcribed by hand (inputs in source order, products flattened).
fn reference(i: &[u64; 18]) -> [u64; 4] {
    let [row, n0, n1, tid, x0, x1, w00, w01, w10, w11, s0, s1, k0, k1, q0, q1, decay, rate] = *i;
    let total = n0 + n1;
    let safe_row = if row < total { row } else { total - 1 };
    let g0 = safe_row < n0;
    let (ws0, ws1) = if g0 { (w00, w01) } else { (w10, w11) };
    let value_q8 = (x0 * ws0 + x1 * ws1) / 256;
    let tag = tid / 32 + tid % 32;
    let predicted = ((s0 * k0 + s1 * k1) * decay) / 256;
    let delta = ((value_q8 - predicted) * rate) / 256;
    let ns0 = (s0 * decay + k0 * delta) / 256;
    let ns1 = (s1 * decay + k1 * delta) / 256;
    let out = (ns0 * q0 + ns1 * q1) / 256;
    [ns0, ns1, out, tag]
}

fn inputs(seed: u64) -> [u64; 18] {
    let mut s = seed;
    let mut next = |m: u64| {
        s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (s >> 33) % m
    };
    let mut i = [0u64; 18];
    i[0] = next(40);
    i[1] = 1 + next(20);
    i[2] = 1 + next(20);
    i[3] = next(1024);
    for v in &mut i[4..16] {
        *v = next(256);
    }
    i[16] = next(256);
    i[17] = next(256);
    // value_q8 >= predicted: make x large and the state small.
    i[4] = 200 + next(56);
    i[5] = 200 + next(56);
    i[10] = next(4);
    i[11] = next(4);
    i
}

#[test]
fn group_delta_agrees_with_source_and_proves() {
    let prog = program();
    let region = catena_to_region(&prog, DEF).unwrap();
    assert_eq!(region.inputs.len(), 18);
    let mut proved = 0;
    for seed in 0..64u64 {
        let ins = inputs(seed);
        let want = reference(&ins);
        if want.iter().any(|&v| v > 1 << 40) {
            continue;
        }
        assert_eq!(eval_u64(&prog, DEF, &ins).unwrap(), want, "seed {seed}");
        let vals: Vec<Val> = ins.iter().map(|&v| Val::W(v)).collect();
        let got: Vec<u64> = region.eval(&vals).unwrap().iter().map(|v| v.as_word()).collect();
        assert_eq!(got, want, "seed {seed}");
        if proved < 2 {
            let spec = ProofSpec {
                input_bits: vec![10; 18],
            };
            let (_, outs, proof) = prove_region(
                &region,
                &spec,
                &vals,
                &mut Transcript::new(b"group delta"),
                &mut XofRng::from_seed([seed as u8; 32]),
            )
            .unwrap();
            assert_eq!(outs.iter().map(|v| v.as_word()).collect::<Vec<_>>(), want);
            let vc = lower_region_to_circuit(&region, &spec).unwrap();
            verify_region(&vc, &vals, &outs, &proof, &mut Transcript::new(b"group delta"))
                .unwrap();
            let mut bad = outs.clone();
            bad[2] = Val::W(bad[2].as_word() ^ 1);
            assert!(
                verify_region(&vc, &vals, &bad, &proof, &mut Transcript::new(b"group delta"))
                    .is_err()
            );
            proved += 1;
        }
    }
    assert_eq!(proved, 2);
}
