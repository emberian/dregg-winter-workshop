//! Real `dragon_worker` child processes over pinned Ed25519+X25519+ChaCha20Poly1305 TCP and
//! live 3-relay HORNET `LiveTcpConveyor` (`OnionWorkerPool`), against the clear quantized model.

use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::time::Duration;

use dragons_breath_condenser::backend::{SprayConfig, SprayedBackend};
use dragons_breath_condenser::net_pool::{
    LocalWorkers, OnionPoolConfig, OnionWorkerPool, PoolOptions, TcpStripPool, WorkerConfig,
    WorkerFaults, WorkerPool, MAGIC,
};
use dragons_breath_condenser::spec_verify::{
    speculative_sprayed_generate, NgramDrafter, ScriptedDrafter,
};
use dragons_breath_condenser::tiny_llm::{synthetic_model, ClearBackend, QuantLinear};
use dragons_breath_core::column_fountain::{CertError, SlashCert};
use dragons_breath_core::engine::SprayEngine;
use dragons_breath_core::field::{matmul, Mat, Xof};
use dragons_breath_core::grid::FleetProvider;
use dragons_breath_core::security::SecurityTier;
use dregg_onion::conveyor::{CellClass, CohortSize, ConveyorFaults};
use ed25519_dalek::{Signer, SigningKey};

fn opts() -> PoolOptions {
    PoolOptions {
        deadline: Duration::from_secs(20),
        grace: Duration::from_millis(30),
        ..PoolOptions::default()
    }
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
    let pool = TcpStripPool::connect_pinned(&workers.pinned(), opts()).expect("pinned connect");
    pool.set_known_faulty(
        faults
            .iter()
            .enumerate()
            .filter(|(_, f)| f.corrupt_prob > 0.0)
            .map(|(t, _)| t as u32)
            .collect(),
    );
    (workers, pool)
}

fn read_raw_frame(r: &mut impl Read) -> io::Result<(u8, Vec<u8>)> {
    let mut head = [0u8; 13];
    r.read_exact(&mut head)?;
    assert_eq!(&head[..8], MAGIC);
    let len = u32::from_le_bytes(head[9..13].try_into().unwrap()) as usize;
    let mut payload = vec![0u8; len];
    r.read_exact(&mut payload)?;
    Ok((head[8], payload))
}

fn write_raw_frame(w: &mut impl Write, kind: u8, payload: &[u8]) -> io::Result<()> {
    let mut buf = Vec::with_capacity(13 + payload.len());
    buf.extend_from_slice(MAGIC);
    buf.push(kind);
    buf.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    buf.extend_from_slice(payload);
    w.write_all(&buf)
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
    assert_eq!(pool.aead_auth_failures(), 0);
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
    let pinned_keys = pool.keys();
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
    let (spec_ids, spec) =
        speculative_sprayed_generate(&core, &mut lin, &PROMPT, 10, &[], 8, &mut drafter, |_| {})
            .unwrap();
    assert_eq!(spec_ids, want);
    assert!(spec.rounds < 10, "{spec:?}");
    let mut ng = NgramDrafter { max_ngram: 3 };
    let (ng_ids, _) =
        speculative_sprayed_generate(&core, &mut lin, &PROMPT, 10, &[], 8, &mut ng, |_| {})
            .unwrap();
    assert_eq!(ng_ids, want);

    let st = lin.backend.stats();
    assert!(st.slash_certs > 0, "the corruptor was never caught");
    assert_eq!(st.honest_blamed, 0, "an honest worker was blamed");
    assert_eq!(st.droplets_failed, 0);
    assert_eq!(pool.alive().len(), 7, "only the killed worker is gone");
    assert!(!pool.alive().contains(&5));

    // Independently verify every emitted SlashCert against its public strip and pinned keys.
    assert!(!lin.backend.engine.blame_records().is_empty());
    for rec in lin.backend.engine.blame_records() {
        assert_eq!(rec.cert.accused_task, 7);
        rec.cert
            .verify_against_strip(rec.droplet_id, &rec.query, &rec.strip, &pinned_keys)
            .expect("every emitted SlashCert must verify against its public strip");
    }
}

#[test]
fn pinned_aead_worker_pool_rejects_wrong_pubkey_and_mitm_frame_tamper() {
    let exe = std::path::PathBuf::from(env!("CARGO_BIN_EXE_dragon_worker"));
    let workers = LocalWorkers::spawn(&exe, &[WorkerFaults::default(); 6]).expect("spawn workers");
    let honest_pinned = workers.pinned();

    // (a) Substituting one pinned verifying key in the roster MUST fail closed (PermissionDenied).
    let mut wrong_roster = honest_pinned.clone();
    let attacker_sk = SigningKey::from_bytes(&[0xEEu8; 32]);
    wrong_roster[2].1 = attacker_sk.verifying_key();
    let err = WorkerPool::connect_pinned(&wrong_roster, opts())
        .err()
        .expect("wrong pinned pubkey must fail closed");
    assert_eq!(err.kind(), io::ErrorKind::PermissionDenied);

    // (b) Active MITM substituting SERVER_HELLO with attacker's own keypair + valid signature
    // MUST fail closed against `connect_pinned`!
    let mitm_sub_listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let mitm_sub_addr = mitm_sub_listener.local_addr().unwrap().to_string();
    let attacker_sk_clone = attacker_sk.clone();
    std::thread::spawn(move || {
        let Ok((mut cli, _)) = mitm_sub_listener.accept() else { return };
        let Ok((kind, payload)) = read_raw_frame(&mut cli) else { return };
        assert_eq!(kind, 10); // CLIENT_HELLO
        let client_xpk = &payload[..32];
        let client_nonce = &payload[32..64];
        let fake_server_xpk = [0x42u8; 32];
        let fake_server_nonce = [0x99u8; 32];
        let fake_vk = attacker_sk_clone.verifying_key();
        let mut sign_msg = Vec::new();
        sign_msg.extend_from_slice(b"dragons-breath/worker-handshake/v3");
        sign_msg.extend_from_slice(&0u32.to_le_bytes());
        sign_msg.extend_from_slice(fake_vk.as_bytes());
        sign_msg.extend_from_slice(client_xpk);
        sign_msg.extend_from_slice(client_nonce);
        sign_msg.extend_from_slice(&fake_server_xpk);
        sign_msg.extend_from_slice(&fake_server_nonce);
        let sig = attacker_sk_clone.sign(&sign_msg).to_bytes();
        let mut hello = Vec::new();
        hello.extend_from_slice(&0u32.to_le_bytes());
        hello.extend_from_slice(fake_vk.as_bytes());
        hello.extend_from_slice(&fake_server_xpk);
        hello.extend_from_slice(&fake_server_nonce);
        hello.extend_from_slice(&sig);
        let _ = write_raw_frame(&mut cli, 11, &hello); // SERVER_HELLO
    });
    let mut sub_roster = honest_pinned.clone();
    sub_roster[0].0 = mitm_sub_addr;
    let err = WorkerPool::connect_pinned(&sub_roster, opts())
        .err()
        .expect("MITM HELLO key substitution must fail closed");
    assert_eq!(err.kind(), io::ErrorKind::PermissionDenied);

    // (c) Active MITM sitting in front of worker 0 that lets the pinned handshake + LOAD complete,
    // then flips 1 bit inside worker 0's first encrypted QUERY ANSWER frame:
    // - Client ChaCha20Poly1305 AEAD MUST reject the tampered frame, increment `aead_auth_failures`,
    //   and close worker 0's socket.
    // - Remaining honest workers still let `SprayEngine` recover the exact `X * W`!
    let target_w0 = honest_pinned[0].0.clone();
    let mitm_tamper_listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let mitm_tamper_addr = mitm_tamper_listener.local_addr().unwrap().to_string();
    let tampered = Arc::new(AtomicBool::new(false));
    let tampered_flag = tampered.clone();
    std::thread::spawn(move || {
        let Ok((mut cli, _)) = mitm_tamper_listener.accept() else { return };
        let Ok(mut srv) = TcpStream::connect(&target_w0) else { return };
        let _ = cli.set_nodelay(true);
        let _ = srv.set_nodelay(true);
        // Forward handshake frames unmodified.
        for _ in 0..1 {
            let Ok((k1, p1)) = read_raw_frame(&mut cli) else { return };
            if write_raw_frame(&mut srv, k1, &p1).is_err() {
                return;
            }
            let Ok((k2, p2)) = read_raw_frame(&mut srv) else { return };
            if write_raw_frame(&mut cli, k2, &p2).is_err() {
                return;
            }
        }
        // Forward LOAD + LOADED cleanly, then tamper with the first encrypted ANSWER frame!
        let mut srv_frames = 0usize;
        loop {
            let Ok((ck, cp)) = read_raw_frame(&mut cli) else { return };
            if write_raw_frame(&mut srv, ck, &cp).is_err() {
                return;
            }
            let Ok((sk, mut sp)) = read_raw_frame(&mut srv) else { return };
            srv_frames += 1;
            if srv_frames == 2 && !sp.is_empty() {
                sp[0] ^= 0x01; // 1-bit MITM flip on encrypted ANSWER ciphertext!
                tampered_flag.store(true, Ordering::Release);
            }
            if write_raw_frame(&mut cli, sk, &sp).is_err() {
                return;
            }
        }
    });

    let mut tamper_roster = honest_pinned.clone();
    tamper_roster[0].0 = mitm_tamper_addr;
    let pool = WorkerPool::connect_pinned(&tamper_roster, opts()).expect("connect via proxy");

    let mut rng = Xof::new(&[b"mitm-tamper-e2e"]);
    let w = Mat::rand(16, 16, &mut rng);
    let x = Mat::rand(2, 16, &mut rng);
    let want = matmul(&x, &w);

    let mut scfg = cfg(0.25, 0.0);
    scfg.ramp_t = 2;
    scfg.droplets = 4;
    scfg.weightless_ramp = true;
    let mut eng = SprayEngine::with_provider(scfg, Box::new(pool.clone()));
    let got = eng.product(1, || w.clone(), &x).expect("honest fleet recovers exact X*W");
    assert_eq!(got, want);
    assert!(tampered.load(Ordering::Acquire), "MITM proxy actually tampered with a worker frame");
    assert!(
        pool.aead_auth_failures() >= 1,
        "client AEAD must record authentication failure on MITM bit-flip"
    );
    assert!(!pool.alive().contains(&0), "tampered worker 0 connection must be closed fail-closed");
    assert_eq!(eng.stats.honest_blamed, 0);
}

#[test]
fn live_three_relay_onion_worker_pool_runs_spray_engine_and_blames_corrupt_worker_via_verify_against_strip() {
    // 8 real `dragon_worker` child processes behind a live 3-relay `LiveTcpConveyor` (`R_1 -> R_2
    // Fisher-Yates shuffle + cover -> R_3 -> Exit -> Pinned AEAD Workers -> SURB-AHDR return`):
    // - Tasks 0..6 honest
    // - Task 6 hung (60s delay)
    // - Task 7 Byzantine (`corrupt_prob = 1.0`)
    let mut faults = vec![WorkerFaults::default(); 6];
    faults.push(WorkerFaults { delay_ms: 60_000, ..Default::default() });
    faults.push(WorkerFaults { corrupt_prob: 1.0, ..Default::default() });
    let (_workers, tcp_pool) = spawn(&faults);
    let pinned_keys = tcp_pool.keys();

    let onion_cfg = OnionPoolConfig {
        class: CellClass::Small4KiB,
        batch_size: CohortSize::B32.as_usize(),
        cohort_id: 77,
        t_start: 0,
        t_end: 100_000,
        faults: ConveyorFaults::default(),
    };
    let onion = OnionWorkerPool::over_tcp_pool(tcp_pool, onion_cfg.clone())
        .expect("start live 3-relay OnionWorkerPool");

    // 1. Direct 2D Cauchy-Ramp coded GEMM through `SprayEngine` over the 3-relay onion conveyor.
    let mut rng = Xof::new(&[b"onion-spray-e2e"]);
    let w = Mat::rand(16, 16, &mut rng);
    let x = Mat::rand(2, 16, &mut rng);
    let want_gemm = matmul(&x, &w);

    let mut scfg = cfg(0.125, 0.125);
    scfg.ramp_t = 2;
    scfg.droplets = 4;
    scfg.weightless_ramp = true;
    let mut eng = SprayEngine::with_provider(scfg, Box::new(onion.clone()));
    let got_gemm = eng
        .product(900, || w.clone(), &x)
        .expect("2D Cauchy-Ramp GEMM over live 3-relay HORNET conveyor");
    assert_eq!(got_gemm, want_gemm, "exact X*W over 3-relay onion conveyor");
    assert!(eng.stats.slash_certs > 0, "corrupt worker 7 must be caught");
    assert_eq!(eng.stats.honest_blamed, 0, "0 honest workers may ever be blamed");

    // Verify EVERY emitted SlashCert independently via `SlashCert::verify_against_strip`!
    assert!(!eng.blame_records().is_empty());
    for rec in eng.blame_records() {
        assert_eq!(rec.cert.accused_task, 7, "only corrupt worker 7 may be accused");
        rec.cert
            .verify_against_strip(rec.droplet_id, &rec.query, &rec.strip, &pinned_keys)
            .expect("SlashCert::verify_against_strip must convict corrupt worker 7");
        // Verify accusing any honest worker in the same response set is rejected as NotBlamed.
        for resp in &rec.cert.responses {
            if resp.task != 7 {
                let fake = SlashCert::new(
                    rec.cert.strips as usize,
                    rec.cert.max_errors as usize,
                    rec.cert.context,
                    rec.cert.column as usize,
                    resp.task,
                    rec.cert.responses.clone(),
                );
                let honest_strip = eng
                    .strips(rec.weight_key, x.r)
                    .map(|b| {
                        dragons_breath_core::column_fountain::ColumnFountain::new(w.r, w.c, b)
                            .unwrap()
                            .strip_for(&w, resp.task)
                    })
                    .unwrap();
                assert_eq!(
                    fake.verify_against_strip(rec.droplet_id, &rec.query, &honest_strip, &pinned_keys),
                    Err(CertError::NotBlamed)
                );
            }
        }
    }

    // 2. Full token-for-token `synthetic_model` LLM generation over the same live 3-relay conveyor!
    let (core, qw) = synthetic_model();
    let mut clear = QuantLinear { weights: &qw, backend: ClearBackend::new(&qw) };
    let want_tokens = core.generate(&mut clear, &PROMPT, 4, &[], |_, _| {}).unwrap();
    let backend = SprayedBackend::with_provider(&qw, cfg(0.125, 0.125), Box::new(onion.clone()));
    let mut lin = QuantLinear { weights: &qw, backend };
    let got_tokens = core.generate(&mut lin, &PROMPT, 4, &[], |_, _| {}).unwrap();
    assert_eq!(got_tokens, want_tokens, "token-for-token LLM over 3-relay onion conveyor");
    assert!(lin.backend.stats().slash_certs > 0);
    assert_eq!(lin.backend.stats().honest_blamed, 0);

    // 3. Assert strictly constant-volume uplink traffic (ZERO destination/count leakage!).
    let st = onion.stats();
    assert!(st.ticks > 0);
    assert!(st.real_cells_sent > 0);
    assert!(st.cover_cells_sent > 0, "uplink must emit cover cells to pad every tick to cohort size");
    let expected_fwd = onion_cfg.batch_size * onion_cfg.class.forward_wire_bytes();
    let expected_bwd = 4 + onion_cfg.batch_size * (4 + onion_cfg.class.backward_wire_bytes());
    assert!(
        st.forward_wire_bytes_per_tick.iter().all(|&n| n == expected_fwd),
        "every forward tick must emit identical wire bytes ({expected_fwd}), got {:?}",
        st.forward_wire_bytes_per_tick
    );
    assert!(
        st.backward_wire_bytes_per_tick.iter().all(|&n| n == expected_bwd),
        "every backward tick must emit identical wire bytes ({expected_bwd}), got {:?}",
        st.backward_wire_bytes_per_tick
    );
}

#[test]
fn live_three_relay_onion_pool_survives_r1_active_tamper_and_convicts_corrupt_worker() {
    // 18 in-process workers behind a live 3-relay `LiveTcpConveyor` with active `R_1` bit-flip
    // tampering on slot 0 of every tick (`r1_flip_slot: Some(0)`) + Byzantine worker 17!
    // With 18 workers across 6 disjoint clusters (3 workers/cluster), even if R_1 flips a real
    // query slot in worker 17's cluster, >= 1 honest worker still replies and convicts worker 17.
    let workers: Vec<WorkerConfig> = (0..18u32)
        .map(|task| {
            let mut seed = [0x60u8; 32];
            seed[..4].copy_from_slice(&task.to_le_bytes());
            WorkerConfig {
                task,
                key: SigningKey::from_bytes(&seed),
                drop_prob: 0.0,
                corrupt_prob: if task == 17 { 1.0 } else { 0.0 },
                delay: Duration::ZERO,
            }
        })
        .collect();
    let pinned_keys: BTreeMap<u32, _> =
        workers.iter().map(|w| (w.task, w.key.verifying_key())).collect();

    let onion_cfg = OnionPoolConfig {
        class: CellClass::Stream40KiB,
        batch_size: CohortSize::B32.as_usize(),
        cohort_id: 91,
        t_start: 0,
        t_end: 100_000,
        faults: ConveyorFaults { r1_flip_slot: Some(0), ..Default::default() },
    };
    let onion = OnionWorkerPool::with_workers(workers, onion_cfg.clone())
        .expect("start OnionWorkerPool with R_1 active tamper");
    onion.set_known_faulty(BTreeSet::from([17]));

    let mut rng = Xof::new(&[b"onion-r1-tamper-e2e"]);
    let w = Mat::rand(24, 32, &mut rng);
    let mut scfg = cfg(0.25, 0.10);
    scfg.ramp_t = 2;
    scfg.droplets = 4;
    scfg.weightless_ramp = true;
    let mut eng = SprayEngine::with_provider(scfg, Box::new(onion.clone()));
    for _ in 0..3 {
        let x = Mat::rand(4, 24, &mut rng);
        let want = matmul(&x, &w);
        let got = eng
            .product(42, || w.clone(), &x)
            .expect("SprayEngine must survive R_1 active tamper + corrupt worker over 3-relay conveyor");
        assert_eq!(got, want);
    }
    assert_eq!(eng.stats.honest_blamed, 0);
    assert!(
        onion.r2_tamper_count() > 0,
        "honest middle relay R_2 must detect R_1's active bit-flip tamper"
    );
    assert!(
        onion.r2_cover_injected_count() > 0,
        "R_2 must inject valid cover frames on tamper (0 drop-timing oracle)"
    );
    assert!(
        !eng.blame_records().is_empty(),
        "corrupt worker 17 must be convicted across the 3-relay onion runs"
    );
    for rec in eng.blame_records() {
        assert_eq!(rec.cert.accused_task, 17);
        rec.cert
            .verify_against_strip(rec.droplet_id, &rec.query, &rec.strip, &pinned_keys)
            .expect("SlashCert::verify_against_strip must pass under R_1 active tamper");
    }
    let st = onion.stats();
    let expected_fwd = onion_cfg.batch_size * onion_cfg.class.forward_wire_bytes();
    let expected_bwd = 4 + onion_cfg.batch_size * (4 + onion_cfg.class.backward_wire_bytes());
    assert!(st.forward_wire_bytes_per_tick.iter().all(|&n| n == expected_fwd));
    assert!(st.backward_wire_bytes_per_tick.iter().all(|&n| n == expected_bwd));
}
