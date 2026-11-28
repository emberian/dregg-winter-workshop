//! Release benchmark of the proved SGD step on a LoRA adapter over a frozen `Ternary Bonsai`
//! layer (`z = W_0 R x + B A R x`, `y = z (*) z`, MSE loss).
//!
//! `cargo run --release -p dsig-hypergraph --example bench_reverse_ad_grad [d_out] [d_in] [rank]`
//! (default `256 1024 16`, Hadamard block 1024).

use std::time::Instant;

use dsig_field::rng::{SplitMix64, XofRng};
use dsig_field::{Fp, Transcript, par};
use dsig_hypergraph::TernaryGroupMatrix;
use dsig_hypergraph::reverse_ad_grad::{LoraBonsaiBlock, prove_training_step, training_step, verify_training_step};

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn main() {
    let arg = |i: usize, d: usize| std::env::args().nth(i).and_then(|s| s.parse().ok()).unwrap_or(d);
    let (d_out, d_in, rank) = (arg(1, 256), arg(2, 1024), arg(3, 16));
    let block = LoraBonsaiBlock { base: TernaryGroupMatrix::sample_bonsai_layer(d_out, d_in, 3), rank, block: d_in.min(1024), square: true };
    let f = block.hypergraph().unwrap();
    let p = block.n_params();
    let t0 = Instant::now();
    let step = training_step(&f, p, Fp::new(1 << 10).inverse()).unwrap();
    let build_ms = ms(t0);
    let depth = step.hg.stratify_parallel_layers().unwrap().depth();
    let (committed, wires) = step.committed_cells();

    let mut rng = SplitMix64::new(1);
    let s = |rng: &mut SplitMix64, n: usize| -> Vec<Fp> { (0..n).map(|_| Fp::new(rng.next_u64() % 4096)).collect() };
    let (w, x, t) = (s(&mut rng, p), s(&mut rng, d_in), s(&mut rng, d_out));

    let t0 = Instant::now();
    let native = step.eval(&w, &x, &t).unwrap();
    let eval_ms = ms(t0);
    let mut prove_ms = Vec::new();
    let mut last = None;
    for _ in 0..3 {
        let t0 = Instant::now();
        last = Some(prove_training_step(&step, &w, &x, &t, &mut Transcript::new(b"bench"), &mut XofRng::from_os().unwrap()).unwrap());
        prove_ms.push(ms(t0));
    }
    let (out, proof) = last.unwrap();
    assert_eq!(out, native);
    let mut verify_ms: Vec<f64> = (0..5)
        .map(|_| {
            let t0 = Instant::now();
            verify_training_step(&step, &out, &proof, &mut Transcript::new(b"bench")).unwrap();
            ms(t0)
        })
        .collect();
    let mut bad = out.clone();
    bad.grad_params[p / 2] += Fp::ONE;
    assert!(verify_training_step(&step, &bad, &proof, &mut Transcript::new(b"bench")).is_err());
    prove_ms.sort_by(f64::total_cmp);
    verify_ms.sort_by(f64::total_cmp);
    println!(
        "[lora-bonsai-sgd-step] threads={} d_out={d_out} d_in={d_in} rank={rank} params={p} edges={} wires={wires} depth={depth} committed_cells={committed} (inputs only) committed_fraction={:.4} build_ms={build_ms:.0} native_eval_ms={eval_ms:.1} prove_ms={:.0} verify_ms={:.0} proof_KiB={:.1} tampered_grad_rejected=true",
        par::threads(),
        step.hg.num_edges(),
        committed as f64 / wires as f64,
        prove_ms[1],
        verify_ms[2],
        proof.size_bytes() as f64 / 1024.0,
    );
}
