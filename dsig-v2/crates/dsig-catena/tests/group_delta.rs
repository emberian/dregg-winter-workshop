//! The quantized group-projection + Gated-DeltaNet kernel (written for dsig, compiled by
//! upstream catena-lang): lowered to a region, checked against the upstream-semantics evaluator
//! and a direct Rust transcription of its source, and proved.

use catena_lang::codegen::GpuDialect;
use dsig_catena::{CatenaProgram, catena_to_region, eval_u64, sources};
use dsig_field::Transcript;
use dsig_field::rng::XofRng;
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

/// The kernel source, transcribed by hand with C `uint64_t` (wrapping) arithmetic (inputs in
/// source order, products flattened). The flag says whether the sample lies in the proof
/// regime: no subtraction wraps and every intermediate stays below `2^40`.
fn reference(i: &[u64; 18]) -> ([u64; 4], bool) {
    let [
        row,
        n0,
        n1,
        tid,
        x0,
        x1,
        w00,
        w01,
        w10,
        w11,
        s0,
        s1,
        k0,
        k1,
        q0,
        q1,
        decay,
        rate,
    ] = *i;
    let small = std::cell::Cell::new(true);
    let chk = |v: u64| {
        small.set(small.get() && v < 1 << 40);
        v
    };
    let total = chk(n0.wrapping_add(n1));
    let safe_row = if row < total {
        row
    } else {
        chk(total.wrapping_sub(1))
    };
    let g0 = safe_row < n0;
    let (ws0, ws1) = if g0 { (w00, w01) } else { (w10, w11) };
    let proj = chk(chk(x0.wrapping_mul(ws0)).wrapping_add(chk(x1.wrapping_mul(ws1))));
    let value_q8 = proj / 256;
    let tag = tid / 32 + tid % 32;
    let dot = chk(chk(s0.wrapping_mul(k0)).wrapping_add(chk(s1.wrapping_mul(k1))));
    let predicted = chk(dot.wrapping_mul(decay)) / 256;
    let no_wrap = value_q8 >= predicted && total >= 1;
    let delta = chk(chk(value_q8.wrapping_sub(predicted)).wrapping_mul(rate)) / 256;
    let ns0 = chk(chk(s0.wrapping_mul(decay)).wrapping_add(chk(k0.wrapping_mul(delta)))) / 256;
    let ns1 = chk(chk(s1.wrapping_mul(decay)).wrapping_add(chk(k1.wrapping_mul(delta)))) / 256;
    let out = chk(chk(ns0.wrapping_mul(q0)).wrapping_add(chk(ns1.wrapping_mul(q1)))) / 256;
    ([ns0, ns1, out, tag], no_wrap && small.get())
}

fn inputs(seed: u64) -> [u64; 18] {
    let mut s = seed;
    let mut next = |m: u64| {
        s = s
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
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
        let (want, in_regime) = reference(&ins);
        assert_eq!(eval_u64(&prog, DEF, &ins).unwrap(), want, "seed {seed}");
        let vals: Vec<Val> = ins.iter().map(|&v| Val::W(v)).collect();
        let got: Vec<u64> = region
            .eval(&vals)
            .unwrap()
            .iter()
            .map(|v| v.as_word())
            .collect();
        assert_eq!(got, want, "seed {seed}");
        if in_regime && proved < 2 {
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
            verify_region(
                &vc,
                &vals,
                &outs,
                &proof,
                &mut Transcript::new(b"group delta"),
            )
            .unwrap();
            let mut bad = outs.clone();
            bad[2] = Val::W(bad[2].as_word() ^ 1);
            assert!(
                verify_region(
                    &vc,
                    &vals,
                    &bad,
                    &proof,
                    &mut Transcript::new(b"group delta")
                )
                .is_err()
            );
            proved += 1;
        }
    }
    assert_eq!(proved, 2);
}
