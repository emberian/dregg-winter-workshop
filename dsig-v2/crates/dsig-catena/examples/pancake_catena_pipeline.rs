//! End-to-end agentic step through the Pancake <-> Catena weld.
//!
//! Pancake packet parser -> Catena `stdlib.qwen35.quantized.group-project-delta` (compiled by the
//! upstream catena-lang compiler, lowered by this crate) + LoRA forward with a `to_optic`
//! reverse-AD SGD step -> Pancake spend guardrail, as ONE region:
//! * Arrow 1: one `Optic + Shout` (WHIR-committed) proof of the whole region, verified;
//! * Arrow 2: the same region emitted as `panLang` source, re-parsed, run, compared bit for bit.
//!
//! `cargo run --release -p dsig-catena --example pancake_catena_pipeline [-- out.pnk]`

use std::time::Instant;

use catena_lang::codegen::GpuDialect;
use dsig_catena::{CatenaProgram, catena_to_region, sources};

use dsig_field::rng::{SplitMix64, XofRng};
use dsig_field::{Fp, Transcript};
use dsig_hypergraph::pancake_catena_weld::{
    LORA_D_OUT, LORA_PARAMS, Val, agentic_pipeline, emit_pancake_source, layout,
    lower_region_to_circuit, packet_tag, prove_region, run_emitted, verify_region,
};

fn main() {
    let out_path = std::env::args().nth(1);
    let w0: Vec<Fp> = [1u64, 2, 0, 1, 0, 1, 3, 2]
        .iter()
        .map(|x| Fp::new(*x))
        .collect();
    let t0 = Instant::now();
    let def = "stdlib.qwen35.quantized.group-project-delta";
    let prog = CatenaProgram::compile(
        sources::with_core_stdlib(&[
            sources::MEMORY_HEX,
            sources::NUMERIC_HEX,
            sources::QWEN35_QUANTIZED_GROUP_DELTA_HEX,
        ]),
        &[def],
        GpuDialect::Hip,
    )
    .expect("catena-lang compiles the kernel");
    let catena = catena_to_region(&prog, def).expect("lowering");
    println!("catena-lang compile + lowering: {:?}", t0.elapsed());
    let t0 = Instant::now();
    let p = agentic_pipeline(&w0, Fp::new(1024).inverse(), &catena).expect("pipeline");
    println!(
        "region: {} nodes (deep), {} inputs, {} outputs  [{:?}]",
        p.region.deep_node_count(),
        p.region.inputs.len(),
        p.region.outputs.len(),
        t0.elapsed()
    );

    let key = 0xBEEF;
    let mut pkt = [0u64; 16];
    pkt[..6].copy_from_slice(&[0xCA, 0xFE, 1, 0, 8, 69]);
    pkt[8..].copy_from_slice(&[210, 190, 77, 31, 0xA5, 0x3C, 9, 4]);
    let tag = packet_tag(&pkt, key);
    pkt[6] = tag >> 8;
    pkt[7] = tag & 0xFF;
    let mut ins = vec![Val::W(0); layout::LEN];
    for (k, b) in pkt.iter().enumerate() {
        ins[layout::PKT + k] = Val::W(*b);
    }
    ins[layout::KEY] = Val::W(key);
    for (k, m) in [
        1u64, 2, 2, 128, 192, 64, 64, 40, 50, 3, 2, 180, 140, 200, 160,
    ]
    .iter()
    .enumerate()
    {
        ins[layout::MODEL + k] = Val::W(*m);
    }
    let mut rng = SplitMix64::new(5);
    for k in 0..LORA_PARAMS {
        ins[layout::PARAMS + k] = Val::F(Fp::new(rng.next_u64() % 4));
    }
    ins[layout::BUDGET] = Val::W(5_000_000);
    ins[layout::PRICE] = Val::W(37);
    let y = p.region.eval(&ins).expect("eval");
    for k in 0..LORA_D_OUT {
        ins[layout::TARGET + k] = Val::F(y[7 + k].as_fp() - Fp::new(3 + 2 * k as u64));
    }

    let t1 = Instant::now();
    let (circ, outs, proof) = prove_region(
        &p.region,
        &p.spec,
        &ins,
        &mut Transcript::new(b"agent-step"),
        &mut XofRng::from_seed([7; 32]),
    )
    .expect("prove");
    let t_prove = t1.elapsed();
    let t2 = Instant::now();
    let vc = lower_region_to_circuit(&p.region, &p.spec).expect("verifier circuit");
    verify_region(
        &vc,
        &ins,
        &outs,
        &proof,
        &mut Transcript::new(b"agent-step"),
    )
    .expect("verify");
    let t_verify = t2.elapsed();
    println!(
        "circuit: {} wires, {} hyperedges, {} committed inputs ({} public), {} zero checks, {} Shout range lookups",
        circ.hg.num_wires(),
        circ.hg.num_edges(),
        circ.hg.inputs().len(),
        circ.n_public,
        circ.zero_outputs.len(),
        circ.range_lookups
    );
    println!(
        "proof: {} bytes, prove {t_prove:?}, verify (incl. circuit rebuild) {t_verify:?}",
        proof.size_bytes()
    );
    let w = |i: usize| outs[i].as_word();
    println!(
        "guardrail: status {} spend {} remaining {}; GDN next_s ({}, {}), thread_tag {}, packet h {:#06x}",
        w(0),
        w(1),
        w(2),
        w(3),
        w(4),
        w(5),
        w(6)
    );
    println!(
        "LoRA step: y = ({}, {}), L = {}",
        outs[7].as_fp().value(),
        outs[8].as_fp().value(),
        outs[9].as_fp().value()
    );

    let t3 = Instant::now();
    let em = emit_pancake_source(&p.region, "agent_step").expect("emit");
    let ran = run_emitted(&em, &ins).expect("run emitted Pancake");
    let want: Vec<u64> = outs.iter().map(|v| v.as_word()).collect();
    assert_eq!(
        ran, want,
        "emitted Pancake disagrees with the proved outputs"
    );
    println!(
        "Pancake: {} lines, {} tensor loop nests, {} memory words; parsed, run, bit-exact with the proof  [{:?}]",
        em.source.lines().count(),
        em.loop_nests,
        em.mem_words,
        t3.elapsed()
    );
    if let Some(path) = out_path {
        std::fs::write(&path, &em.source).expect("write source");
        println!("wrote {path}");
    }
}
