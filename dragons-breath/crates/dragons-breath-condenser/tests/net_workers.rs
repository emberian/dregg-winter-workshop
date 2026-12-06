//! Real `dragon_worker` child processes over TCP, against the clear quantized model.

use std::time::Duration;

use dragons_breath_condenser::backend::{SprayConfig, SprayedBackend};
use dragons_breath_condenser::net_pool::{LocalWorkers, PoolOptions, TcpStripPool, WorkerFaults};
use dragons_breath_condenser::spec_verify::{speculative_sprayed_generate, NgramDrafter, ScriptedDrafter};
use dragons_breath_condenser::tiny_llm::{synthetic_model, ClearBackend, QuantLinear};
use dragons_breath_core::security::SecurityTier;

fn opts() -> PoolOptions {
    PoolOptions { deadline: Duration::from_secs(20), grace: Duration::from_millis(30), ..PoolOptions::default() }
}

fn cfg(loss: f64, byzantine: f64) -> SprayConfig {
    let mut c = SprayConfig::default();
    c.tier = SecurityTier::TestFast;
    c.loss = loss;
    c.byzantine = byzantine;
    c
}

fn spawn(faults: &[WorkerFaults]) -> (LocalWorkers, TcpStripPool) {
    let exe = std::path::PathBuf::from(env!("CARGO_BIN_EXE_dragon_worker"));
    let workers = LocalWorkers::spawn(&exe, faults).expect("spawn workers");
    let pool = TcpStripPool::connect(&workers.addrs, opts()).expect("connect");
    pool.set_known_faulty(faults.iter().enumerate().filter(|(_, f)| f.corrupt_prob > 0.0).map(|(t, _)| t as u32).collect());
    (workers, pool)
}

const PROMPT: [u32; 3] = [3, 9, 14];

#[test]
fn honest_worker_processes_match_clear_token_for_token() {
    let (core, qw) = synthetic_model();
    let (workers, pool) = spawn(&[WorkerFaults::default(); 6]);
    assert_eq!(workers.pids().len(), 6);
    let mut clear = QuantLinear { weights: &qw, backend: ClearBackend::new(&qw) };
    let want = core.generate(&mut clear, &PROMPT, 6, &[], |_, _| {}).unwrap();
    let backend = SprayedBackend::with_provider(&qw, cfg(0.0, 0.0), Box::new(pool.clone()));
    let mut lin = QuantLinear { weights: &qw, backend };
    let got = core.generate(&mut lin, &PROMPT, 6, &[], |_, _| {}).unwrap();
    assert_eq!(got, want);
    let st = lin.backend.stats();
    assert!(st.droplets_ok > 0);
    assert_eq!((st.slash_certs, st.honest_blamed, st.droplets_failed), (0, 0, 0));
    assert_eq!(pool.stats().deadline_hits, 0);
}

#[test]
fn dead_hung_and_byzantine_workers_never_stall_or_corrupt_the_result() {
    let (core, qw) = synthetic_model();
    // Tasks 0..5 honest; 5 will be killed; 6 answers a minute late; 7 signs corrupted answers.
    let mut faults = vec![WorkerFaults::default(); 5];
    faults.push(WorkerFaults::default());
    faults.push(WorkerFaults { delay_ms: 60_000, ..Default::default() });
    faults.push(WorkerFaults { corrupt_prob: 1.0, ..Default::default() });
    let (mut workers, pool) = spawn(&faults);
    workers.kill(5);

    let mut clear = QuantLinear { weights: &qw, backend: ClearBackend::new(&qw) };
    let want = core.generate(&mut clear, &PROMPT, 10, &[], |_, _| {}).unwrap();

    // 2 of 8 silent (dead, hung), 1 of 8 corrupting.
    let backend = SprayedBackend::with_provider(&qw, cfg(0.25, 0.125), Box::new(pool.clone()));
    let mut lin = QuantLinear { weights: &qw, backend };
    let t = std::time::Instant::now();
    let got = core.generate(&mut lin, &PROMPT, 10, &[], |_, _| {}).unwrap();
    assert_eq!(got, want, "token-by-token through the processes");
    assert!(t.elapsed() < Duration::from_secs(60), "stragglers stalled ignition: {:?}", t.elapsed());

    // The same through one B = K batch per layer, with a drafter that is right except for one token.
    let mut script = want.clone();
    script[4] = (want[4] + 1) % core.cfg.vocab as u32;
    let mut drafter = ScriptedDrafter { prompt_len: PROMPT.len(), script };
    let (spec_ids, spec) = speculative_sprayed_generate(&core, &mut lin, &PROMPT, 10, &[], 8, &mut drafter, |_| {}).unwrap();
    assert_eq!(spec_ids, want);
    assert!(spec.rounds < 10, "{spec:?}");
    let mut ng = NgramDrafter { max_ngram: 3 };
    let (ng_ids, _) = speculative_sprayed_generate(&core, &mut lin, &PROMPT, 10, &[], 8, &mut ng, |_| {}).unwrap();
    assert_eq!(ng_ids, want);

    let st = lin.backend.stats();
    assert!(st.slash_certs > 0, "the corruptor was never caught");
    assert_eq!(st.honest_blamed, 0, "an honest worker was blamed");
    assert_eq!(st.droplets_failed, 0);
    assert_eq!(pool.alive().len(), 7, "only the killed worker is gone");
    assert!(!pool.alive().contains(&5));
}
