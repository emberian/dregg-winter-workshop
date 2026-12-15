//! cargo test -p dragons-breath-condenser --test proved_projection -- --nocapture
//! Public integer MLP up projection. The proof covers the aggregate result,
//! excluding dequantization, the rest of the model and worker attribution.
//! TestFast and deterministic prover coins are for this small public demo only.
use dragons_breath_condenser::{
    backend::SprayConfig,
    hypergraph_bridge::HypergraphBridge,
    net_pool::{LocalWorkers, PoolOptions, TcpStripPool, WorkerFaults},
    tiny_llm::{synthetic_model, Proj},
};
use dragons_breath_core::security::SecurityTier;
use dsig_field::{rng::XofRng, Fp, Transcript};
use dsig_hypergraph::{optic_adjoint::prove_from_trace, verify_optic_adjoint, Op, OpenHypergraph};
use std::{
    path::Path,
    time::{Duration, Instant},
};

fn signed(n: i64) -> Fp {
    let x = Fp::new(n.unsigned_abs());
    if n < 0 {
        -x
    } else {
        x
    }
}

fn projection(rows: usize, cols: usize, weights: &[Fp]) -> OpenHypergraph {
    OpenHypergraph::singleton(
        Op::MatVec {
            rows: rows as u32,
            cols: cols as u32,
            at: 0,
        },
        weights,
    )
    .expose_inputs()
}

#[test]
fn prove_worker_projection() {
    let (_, model) = synthetic_model();
    let m = model.mat(0, Proj::Up);
    let weights: Vec<_> = m.w.iter().map(|&v| signed(v.into())).collect();
    let graph = projection(m.out, m.inp, &weights);
    let activation: Vec<_> = (0..m.inp).map(|i| (i * 17 % 61) as i64 - 30).collect();
    let x: Vec<_> = activation.iter().copied().map(signed).collect();

    let workers = LocalWorkers::spawn(
        Path::new(env!("CARGO_BIN_EXE_dragon_worker")),
        &[WorkerFaults::default(); 6],
    )
    .unwrap();
    let pool = TcpStripPool::connect_pinned(
        &workers.pinned(),
        workers.pool_options(PoolOptions {
            deadline: Duration::from_secs(20),
            grace: Duration::from_millis(30),
            ..PoolOptions::default()
        }),
    )
    .unwrap();
    let mut cfg = SprayConfig::default();
    cfg.tier = SecurityTier::TestFast;
    cfg.loss = 0.0;
    cfg.byzantine = 0.0;
    let mut bridge = HypergraphBridge::with_provider(cfg, Box::new(pool.clone()));
    let start = Instant::now();
    let public = bridge
        .eval_sprayed(&graph, std::slice::from_ref(&x))
        .unwrap()
        .pop()
        .unwrap();
    let execution = start.elapsed();
    let stats = &bridge.engine.stats;
    assert_eq!(bridge.stats.sprayed_matvecs, 1);
    assert!(pool.stats().answers > 0 && stats.droplets_ok > 0);
    let (y, echoed) = public.split_at(m.out);
    assert_eq!(echoed, x);

    // Every wire of this single-edge graph occurs in (y, x). Use the actual
    // worker result directly, without evaluating MatVec in the prover.
    let mut wires = vec![Fp::ZERO; graph.num_wires()];
    for (&wire, &v) in graph.outputs().iter().zip(&public) {
        wires[wire as usize] = v;
    }
    let transcript = || Transcript::new(b"dragons-breath/public/up");
    let prove = |trace: &[Fp]| {
        prove_from_trace(
            &graph,
            trace,
            &mut transcript(),
            &mut XofRng::from_seed([42; 32]),
        )
        .unwrap()
    };
    let start = Instant::now();
    let proof = prove(&wires);
    let proving = start.elapsed();
    let start = Instant::now();
    verify_optic_adjoint(&graph, &public, &proof, &mut transcript()).unwrap();
    let verification = start.elapsed();
    println!("{}x{} M31 TCP {:?}, {} droplets, {} upload + {} return bytes, adjoint proof {} bytes, prove {:?}, verify {:?}",
        m.out, m.inp, execution, stats.droplets_ok, stats.upload_bytes, stats.return_bytes,
        proof.size_bytes(), proving, verification);

    // Independent signed integer oracle outside the measurement.
    for (row, &got) in m.w.chunks_exact(m.inp).zip(y) {
        let dot: i64 = row
            .iter()
            .zip(&activation)
            .map(|(&w, &v)| i64::from(w) * v)
            .sum();
        assert_eq!(got, signed(dot));
    }
    let rejects = |g: &OpenHypergraph, claim: &[Fp]| {
        assert!(verify_optic_adjoint(g, claim, &proof, &mut transcript()).is_err());
    };
    rejects(&projection(m.inp, m.out, &weights), &public);
    let mut changed = weights;
    changed[0] += Fp::ONE;
    rejects(&projection(m.out, m.inp, &changed), &public);
    let mut other_input = public.clone();
    other_input[m.out] += Fp::ONE;
    rejects(&graph, &other_input);
    let mut wrong = public;
    wrong[0] += Fp::ONE;
    rejects(&graph, &wrong);
    // Even a fresh proof built from a wrong returned value must fail.
    wires[graph.outputs()[0] as usize] += Fp::ONE;
    assert!(verify_optic_adjoint(&graph, &wrong, &prove(&wires), &mut transcript()).is_err());
}
