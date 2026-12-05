//! The Pancake -> Catena + LoRA optic step -> Pancake composite of the weld, with its Catena
//! stage built from the upstream catena-lang compiler's graph of
//! `stdlib.qwen35.quantized.group-project-delta`.

use catena_lang::codegen::GpuDialect;
use dsig_catena::{CatenaProgram, catena_to_region, eval_u64, sources};
use dsig_field::rng::{SplitMix64, XofRng};
use dsig_field::{Fp, Transcript};
use dsig_hypergraph::pancake_catena_weld::{
    LORA_PARAMS, ProofSpec, Ty, Val, agentic_pipeline, emit_pancake_source, layout,
    lower_region_to_circuit, packet_tag, prove_region, run_emitted, verify_region,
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

fn honest_packet(key: u64) -> [u64; 16] {
    let mut pkt = [0u64; 16];
    pkt[..6].copy_from_slice(&[0xCA, 0xFE, 1, 0, 8, 69]);
    pkt[8..].copy_from_slice(&[210, 190, 77, 31, 0xA5, 0x3C, 9, 4]);
    let tag = packet_tag(&pkt, key);
    pkt[6] = tag >> 8;
    pkt[7] = tag & 0xFF;
    pkt
}

/// The Catena region agrees with the upstream-semantics evaluator on the in-group vector
/// (`row = 1`) and the clamp vector (`row = 9 >= n0 + n1`) the former in-tree tests used, and
/// proves both with a tampered `out_q8` rejected.
#[test]
fn catena_stage_matches_upstream_semantics() {
    let prog = program();
    let r = catena_to_region(&prog, DEF).unwrap();
    for args in [
        [
            1u64, 2, 2, 69, 300, 200, 128, 192, 64, 64, 40, 50, 3, 2, 180, 140, 200, 160,
        ],
        [
            9, 2, 2, 95, 300, 200, 128, 192, 220, 180, 30, 25, 4, 3, 150, 210, 192, 128,
        ],
    ] {
        let want = eval_u64(&prog, DEF, &args).unwrap();
        let vals: Vec<Val> = args.iter().map(|w| Val::W(*w)).collect();
        // Proved, and a tampered `out_q8` (output 2) is rejected.
        let spec = ProofSpec {
            input_bits: vec![10; 18],
        };
        let (_, outs, proof) = prove_region(
            &r,
            &spec,
            &vals,
            &mut Transcript::new(b"group delta"),
            &mut XofRng::from_seed([4; 32]),
        )
        .unwrap();
        assert_eq!(outs.iter().map(|v| v.as_word()).collect::<Vec<_>>(), want);
        let vc = lower_region_to_circuit(&r, &spec).unwrap();
        verify_region(
            &vc,
            &vals,
            &outs,
            &proof,
            &mut Transcript::new(b"group delta"),
        )
        .unwrap();
        let mut bad = outs.clone();
        bad[2] = Val::W(outs[2].as_word() + 1);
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
        assert_eq!(
            r.eval(&vals)
                .unwrap()
                .iter()
                .map(|v| v.as_word())
                .collect::<Vec<_>>(),
            want
        );
    }
}

/// A Catena stage of the wrong shape is refused rather than wired in.
#[test]
fn misshapen_catena_stage_is_refused() {
    let mut r = catena_to_region(&program(), DEF).unwrap();
    r.inputs.push(Ty::Word);
    assert!(agentic_pipeline(&w0(), Fp::new(1024).inverse(), &r).is_err());
}

fn pipeline_inputs(pkt: &[u64; 16], key: u64, rng: &mut SplitMix64) -> Vec<Val> {
    use layout::*;
    let mut v = vec![Val::W(0); LEN];
    for (k, b) in pkt.iter().enumerate() {
        v[PKT + k] = Val::W(*b);
    }
    v[KEY] = Val::W(key);
    // row n0 n1 w0_0 w0_1 w1_0 w1_1 s0 s1 k0 k1 q0 q1 decay rate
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

fn w0() -> Vec<Fp> {
    [1u64, 2, 0, 1, 0, 1, 3, 2]
        .iter()
        .map(|x| Fp::new(*x))
        .collect()
}

/// Arrow 2 on the whole composite: emitted Pancake == region semantics, bit for bit.
#[test]
fn emitted_pipeline_matches_region_semantics() {
    let catena = catena_to_region(&program(), DEF).unwrap();
    let p = agentic_pipeline(&w0(), Fp::new(1024).inverse(), &catena).unwrap();
    let em = emit_pancake_source(&p.region, "agent_step").unwrap();
    assert!(
        em.loop_nests >= 6,
        "forward + VJP tensor loop nests: {}",
        em.loop_nests
    );
    let mut rng = SplitMix64::new(21);
    for trial in 0..3 {
        let key = rng.next_u64() & 0xFFFF;
        let mut pkt = honest_packet(key);
        if trial == 2 {
            pkt[3] = 0x80;
        }
        let ins = pipeline_inputs(&pkt, key, &mut rng);
        let want: Vec<u64> = p
            .region
            .eval(&ins)
            .unwrap()
            .iter()
            .map(|v| v.as_word())
            .collect();
        assert_eq!(run_emitted(&em, &ins).unwrap(), want);
    }
}

/// Arrow 1: the composite (Pancake -> Catena + LoRA optic step -> Pancake) is ONE proof whose
/// outputs equal both the region semantics and the emitted Pancake; tampering is rejected.
#[test]
fn composite_pipeline_proves_and_agrees_with_pancake() {
    let catena = catena_to_region(&program(), DEF).unwrap();
    let p = agentic_pipeline(&w0(), Fp::new(1024).inverse(), &catena).unwrap();
    let mut rng = SplitMix64::new(5);
    let key = 0xBEEF & 0xFFFF;
    let mut ins = pipeline_inputs(&honest_packet(key), key, &mut rng);
    // Targets near the model's own forward output, so the loss head passes the guardrail.
    let y = p.region.eval(&ins).unwrap();
    ins[layout::TARGET] = Val::F(y[7].as_fp() - Fp::new(3));
    ins[layout::TARGET + 1] = Val::F(y[8].as_fp() + Fp::new(5));
    let (circ, outs, proof) = prove_region(
        &p.region,
        &p.spec,
        &ins,
        &mut Transcript::new(b"weld"),
        &mut XofRng::from_seed([3; 32]),
    )
    .unwrap();
    assert_eq!(
        outs[0],
        Val::W(1),
        "guardrail accepts the honest step: {outs:?}"
    );
    let vc = lower_region_to_circuit(&p.region, &p.spec).unwrap();
    assert_eq!(vc, circ, "prover and verifier circuits are identical");
    verify_region(&vc, &ins, &outs, &proof, &mut Transcript::new(b"weld")).unwrap();
    let em = emit_pancake_source(&p.region, "agent_step").unwrap();
    assert_eq!(
        run_emitted(&em, &ins).unwrap(),
        outs.iter().map(|v| v.as_word()).collect::<Vec<_>>()
    );
    let mut bad = outs.clone();
    bad[1] = Val::W(outs[1].as_word() + 1);
    assert!(verify_region(&vc, &ins, &bad, &proof, &mut Transcript::new(b"weld")).is_err());
    let mut bad_in = ins.clone();
    bad_in[layout::PRICE] = Val::W(38);
    assert!(verify_region(&vc, &bad_in, &outs, &proof, &mut Transcript::new(b"weld")).is_err());
    let mut bad_w = outs.clone();
    let last = bad_w.len() - 1;
    bad_w[last] = Val::F(outs[last].as_fp() + Fp::ONE);
    assert!(verify_region(&vc, &ins, &bad_w, &proof, &mut Transcript::new(b"weld")).is_err());
}

/// Falsifier (a Catena stage of the right shape but the wrong kernel): the group-delta source with
/// its state-update scale changed from 256 to 512 still compiles, lowers to 18 inputs and 4
/// outputs, and its pipeline proves under its own circuit; the verifier of the pipeline built
/// from the genuine kernel rejects that proof. `agentic_pipeline` checks only the shape: the
/// kernel is bound by the verifier building the pipeline from its own copy.
#[test]
fn same_shape_wrong_kernel_is_rejected() {
    let needle =
        "({[.ns0_num] (const.u64.0x0000000000000100)} stdlib.models.memory.u64.div [next_s0.])";
    assert_eq!(
        sources::QWEN35_QUANTIZED_GROUP_DELTA_HEX
            .matches(needle)
            .count(),
        1
    );
    let tampered_src = sources::QWEN35_QUANTIZED_GROUP_DELTA_HEX.replace(
        needle,
        "({[.ns0_num] (const.u64.0x0000000000000200)} stdlib.models.memory.u64.div [next_s0.])",
    );
    let tampered = CatenaProgram::compile(
        sources::with_core_stdlib(&[sources::MEMORY_HEX, sources::NUMERIC_HEX, &tampered_src]),
        &[DEF],
        GpuDialect::Hip,
    )
    .unwrap();
    let bad_stage = catena_to_region(&tampered, DEF).unwrap();
    let bad = agentic_pipeline(&w0(), Fp::new(1024).inverse(), &bad_stage).unwrap();
    let genuine_stage = catena_to_region(&program(), DEF).unwrap();
    let good = agentic_pipeline(&w0(), Fp::new(1024).inverse(), &genuine_stage).unwrap();

    let mut rng = SplitMix64::new(5);
    let key = 0xBEEF & 0xFFFF;
    let mut ins = pipeline_inputs(&honest_packet(key), key, &mut rng);
    let y = good.region.eval(&ins).unwrap();
    ins[layout::TARGET] = Val::F(y[7].as_fp() - Fp::new(3));
    ins[layout::TARGET + 1] = Val::F(y[8].as_fp() + Fp::new(5));
    assert_ne!(
        bad.region.eval(&ins).unwrap(),
        y,
        "the tampered kernel computes something else here"
    );
    let (_, outs, proof) = prove_region(
        &bad.region,
        &bad.spec,
        &ins,
        &mut Transcript::new(b"weld"),
        &mut XofRng::from_seed([3; 32]),
    )
    .unwrap();
    let bad_vc = lower_region_to_circuit(&bad.region, &bad.spec).unwrap();
    verify_region(&bad_vc, &ins, &outs, &proof, &mut Transcript::new(b"weld"))
        .expect("the tampered pipeline's own circuit accepts (the weakened checker)");
    let vc = lower_region_to_circuit(&good.region, &good.spec).unwrap();
    assert!(
        verify_region(&vc, &ins, &outs, &proof, &mut Transcript::new(b"weld")).is_err(),
        "the genuine pipeline's circuit must reject the tampered kernel's proof"
    );
}
