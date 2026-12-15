use super::{observer, QUOTE};
use dreggference_node::bonsai_engine::{
    meter::{InferenceMeter, InferencePolicy, VrfServerCommitment, WorkerJournal, WorkerMeter},
    run_stapled_bonsai_pass, synth_bonsai_model, BonsaiRunConfig, ClearFp32Backend,
    StapledBonsaiBackend, StapledReplayModel,
};
use dreggference_wire::{pool5_payword::Pool5PayWordChannelTerms, receipt::sha256};
use panzk_passkey_wasm::pool5::WasmPool5Vault;
use panzk_zkvm::{
    anchor_powercall::{AnchorPortalHost, PowercallStatus},
    captp_vat::MembraneRegistry,
};
use std::{
    io::{Read, Write},
    path::Path,
};

pub const TEMP: u32 = 65536;
pub const SEED: u64 = 0x57A9_1ED1;
// Seven prompt tokens followed by one decode flush the 8-row chunk.
pub const PROMPTS: [&[u32]; 2] = [&[1, 2], &[3, 4, 5, 6, 7, 8, 9]];
pub const CUSTODY: [u8; 32] = [0xC3; 32]; // simulated external wallet secret
pub fn config() -> BonsaiRunConfig {
    BonsaiRunConfig {
        chunk_w: 8,
        ..BonsaiRunConfig::default()
    }
}
pub const RESTART: &str = "DWW_TEST_RETRY_LAST_PAYMENT";
pub type Pin = (u32, [u8; 32]);

// Each worker builds its own model, state and proofs. Only compact response
// bytes cross back. The payer never gets the worker's logits or KV state.
pub fn serve<'a>(
    i: usize,
    mut client: InferenceMeter<'a>,
    mut worker: WorkerMeter,
    committed: &'a StapledReplayModel<'a>,
    scope: [u8; 32],
    leaf: [u8; 32],
    dir: &Path,
    mut pin: Pin,
) -> Pin {
    let model = synth_bonsai_model(false, &mut { SEED });
    let cfg = config();
    let terms = *client.terms();
    let prompt = PROMPTS[i];
    let mut generation = worker.generation(&model, &cfg, prompt, TEMP).unwrap();
    let start = pin.0;
    let now = 400 + start as u64 * 10;
    let mut lair = observer::observer(now);
    assert_eq!(client.released(), start);
    assert_eq!(client.tokens(), worker.accepted_tokens());
    assert!(client.state().state_bit_eq(generation.state(), false));
    assert_eq!(client.chain(), generation.chain());
    let mut registry = MembraneRegistry::new();
    let book = [0x47; 50]; // local policy identifier
    registry.create_membrane(1, lair.lair_id, book).unwrap();
    let mut wrong = MembraneRegistry::new();
    wrong.create_membrane(1, lair.lair_id, [0x48; 50]).unwrap();
    let mut revoked = registry.clone();
    revoked.revoke_membrane(1).unwrap();
    let mut portal = AnchorPortalHost::new([0x61; 32], now, 6, false).unwrap();
    let mut policy = InferencePolicy {
        publication: None,
        portal: &mut portal,
        lair: &mut lair,
        registry: &registry,
        membrane: 1,
        constraint_book: book,
    };
    let mut last: Option<([u8; 108], Vec<u8>)> = None;
    for step in start..start + 2 {
        let commit = worker.offer(now).unwrap();
        let call = policy.request(&mut client, commit).unwrap();
        let nonce = call.nonce();
        assert!(policy.checkpoint(&call).is_err());
        assert!(policy.request(&mut client, commit).is_err());
        if i == 1 && step == 1 {
            // Crash the client after challenge, before response. The original
            // controller and worker are still live. Never allow another draw.
            drop(client);
            let path = dir.join("client1");
            let resume = |pending| {
                InferenceMeter::resume(
                    committed, &cfg, prompt, TEMP, scope, terms, &path, &CUSTODY, pin.0, pin.1,
                    pending,
                )
            };
            assert!(resume(None).is_err());
            assert!(resume(Some([0; 32])).is_err());
            client = resume(Some(nonce)).unwrap();
            assert!(policy.request(&mut client, commit).is_err());
            assert!(client.state().state_bit_eq(generation.state(), false));
        }
        if i == 1 && step == 3 {
            // Crash only the worker. Restore the same offer and compare the
            // rebuilt state with the uninterrupted verifier across the flush.
            drop(worker);
            let path = dir.join("worker1");
            worker = WorkerMeter::open(
                scope,
                leaf,
                QUOTE,
                terms.payee_owner_root,
                2,
                terms,
                &[71; 32],
                [73; 24],
                WorkerJournal::ResumeAt(&path, step),
            )
            .unwrap();
            assert_eq!(worker.pending_offer(), Some(commit));
            assert!(worker.offer(now).is_err());
            let restored = worker.generation(&model, &cfg, prompt, TEMP).unwrap();
            assert!(restored.state().state_bit_eq(generation.state(), false));
            assert!(client.state().state_bit_eq(restored.state(), false));
            assert_eq!(generation.input(), restored.input());
            generation = restored;
            assert!(generation.respond(&mut worker, nonce, 500).is_err());
            assert_eq!(worker.pending_offer(), Some(commit));
        }
        let (expected, bytes) = generation.respond(&mut worker, nonce, now).unwrap();
        assert!(worker.offer(now).is_err());
        assert_eq!(worker.pending_response().unwrap(), bytes);
        // Counterfactual: even correctly proved bytes cannot release a
        // preimage at the exact slot where refund becomes possible.
        if step == 0 {
            let mut expired = policy.portal.clone();
            expired.advance_era(500).unwrap();
            let mut late = InferencePolicy {
                publication: None,
                portal: &mut expired,
                lair: &mut *policy.lair,
                registry: &registry,
                membrane: 1,
                constraint_book: book,
            };
            assert!(late.fulfill(&mut client, &call, bytes.clone()).is_err());
            assert_eq!(client.released(), 0);
        }
        let digest = sha256(&[&bytes]);
        // Same perfectly valid response with the capability revoked.
        // Both callback states and the payment frontier must stay pending.
        policy.registry = &wrong;
        assert!(policy.fulfill(&mut client, &call, bytes.clone()).is_err());
        policy.registry = &revoked;
        assert!(policy.fulfill(&mut client, &call, bytes.clone()).is_err());
        assert_eq!(client.released(), step as u32);
        assert!(!policy.lair.soons.get(call.id()).unwrap().is_resolved());
        assert_eq!(
            policy.portal.async_powercall(call.id()).unwrap().status,
            PowercallStatus::Pending
        );
        policy.registry = &registry;
        if i == 0 && step == 1 {
            // Keep the first payment and the pending challenge, but make
            // atomic replacement of the outbox fail after host confirmation.
            let path = dir.join("client0");
            let saved = dir.join("before-confirmation");
            std::fs::rename(&path, &saved).unwrap();
            std::fs::create_dir(&path).unwrap();
            assert!(policy.fulfill(&mut client, &call, bytes.clone()).is_err());
            assert_eq!(policy.checkpoint(&call).unwrap(), (step + 1, digest));
            assert_eq!(client.released(), step);
            assert!(client.last_payment(&bytes).is_err());
            drop(client);
            std::fs::remove_dir(&path).unwrap();
            std::fs::rename(saved, &path).unwrap();
            // Neither the on-disk outbox nor the worker has advanced.
            assert!(InferenceMeter::recover_payment(&path, scope, terms, &bytes).is_err());
            assert_eq!(worker.voucher().tick, step);
            client = InferenceMeter::resume(
                committed,
                &cfg,
                prompt,
                TEMP,
                scope,
                terms,
                &path,
                &CUSTODY,
                pin.0,
                pin.1,
                Some(nonce),
            )
            .unwrap();
            let mut changed = bytes.clone();
            changed[100] ^= 1;
            assert!(policy.fulfill(&mut client, &call, changed).is_err());
            policy.registry = &revoked;
            assert!(policy.fulfill(&mut client, &call, bytes.clone()).is_err());
            policy.registry = &registry;
            assert_eq!(client.released(), step);
        }
        let (token, frame) = policy.fulfill(&mut client, &call, bytes.clone()).unwrap();
        assert!(policy.lair.soons.get(call.id()).unwrap().is_resolved());
        assert!(matches!(
            policy.portal.async_powercall(call.id()).unwrap().status,
            PowercallStatus::Fulfilled {
                return_amount: 0,
                ..
            }
        ));
        assert_eq!(token, expected);
        assert!(policy.fulfill(&mut client, &call, bytes.clone()).is_err());
        assert_eq!(client.released(), step as u32 + 1);
        let wire = frame.to_wire_bytes();
        let retry = client.last_payment(&bytes).unwrap();
        assert_eq!((retry.0, retry.1.to_wire_bytes()), (token, wire));
        assert_eq!(client.released(), step as u32 + 1);
        let mut bad = wire;
        bad[107] ^= 1;
        assert!(worker.acknowledge(&bad).is_err());
        assert!(worker.offer(now + 1).is_err());
        if let Some((prior, _)) = &last {
            assert!(!worker.acknowledge(prior).unwrap());
            assert_eq!(worker.pending_response().unwrap(), bytes);
        }
        // Drop B's final payment packet. Both endpoints will disappear.
        if !(i == 1 && step == 3) {
            assert!(worker.acknowledge(&wire).unwrap());
            assert!(!worker.acknowledge(&wire).unwrap());
            assert!(worker.pending_response().is_err());
        }
        eprintln!(
            "worker {i} DRGRPLY2 {} B sha256={} token={token} tick={}",
            bytes.len(),
            digest
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect::<String>(),
            frame.tick
        );
        pin = policy.checkpoint(&call).unwrap();
        assert_eq!(pin, (step + 1, digest));
        assert_eq!(client.last_response_digest(), digest);
        assert_eq!(generation.chain(), client.chain());
        assert!(client.state().state_bit_eq(generation.state(), false));
        if i == 1 && step == 0 {
            std::fs::copy(dir.join("worker1"), dir.join("old-worker")).unwrap();
            std::fs::copy(dir.join("client1"), dir.join("old-client")).unwrap();
        }
        last = Some((wire, bytes));
    }
    if i == 1 && start == 0 {
        assert_eq!(client.state().pos, 8);
        // Compare at the flush itself before both parties restart. Comparing
        // only two reconstructed histories would miss shared drift.
        let rebuilt = worker.generation(&model, &cfg, prompt, TEMP).unwrap();
        assert!(rebuilt.state().state_bit_eq(generation.state(), false));
        assert_eq!(rebuilt.chain(), generation.chain());
        assert_eq!(rebuilt.input(), generation.input());
        assert_eq!(worker.accepted_tokens(), client.tokens());
        eprintln!(
            "restart at paid tick 2: client {} bytes, worker {} bytes",
            std::fs::metadata(dir.join("client1")).unwrap().len(),
            std::fs::metadata(dir.join("worker1")).unwrap().len()
        );
        return pin;
    }
    let (_, stale) = last.unwrap();
    // An independent dishonest prover has its own nonce and state. Even a
    // valid proof against the wrong input cannot earn a tick.
    let secret = [0x93; 32];
    let next = VrfServerCommitment::commit(&secret);
    policy.portal.advance_era(now + 2).unwrap();
    let call = policy.request(&mut client, next).unwrap();
    let rejected = if i == 0 {
        let mut input = generation.input().to_vec();
        input[0] ^= 1;
        let mut backend =
            StapledBonsaiBackend::new(ClearFp32Backend::default(), "Bonsai", cfg.act_bits, None);
        run_stapled_bonsai_pass(
            &model,
            &mut backend,
            &mut generation.state().clone(),
            &input,
            generation.chain(),
            TEMP,
            call.nonce(),
            next,
            secret,
            pin.0.into(),
            None,
        )
        .unwrap()
        .bundle
        .into_replay_bytes()
    } else {
        stale
    };
    assert!(policy.fulfill(&mut client, &call, rejected).is_err());
    assert!(policy.checkpoint(&call).is_err());
    assert!(!policy.lair.soons.get(call.id()).unwrap().is_resolved());
    let expired = policy.portal.advance_era(500).unwrap();
    assert_eq!(expired.len(), 1);
    assert_eq!(expired[0].soon_id, call.id());
    assert_eq!(expired[0].refunded_amount, 0);
    policy.lair.tick_era(500, &registry);
    assert!(policy.lair.soons.get(call.id()).unwrap().is_broken());
    assert!(policy.request(&mut client, next).is_err());
    assert_eq!(client.released(), [2, 4][i]);
    assert_eq!(worker.voucher().tick, [2, 3][i]);
    pin
}

// A fresh process starts without the earlier KV state or live payer.
// Test-only terms and slot assignments are fixed apart from three public words.
pub fn restart(dir: &Path) {
    let words = std::fs::read(dir.join("public")).unwrap();
    let scope = words[..32].try_into().unwrap();
    let leaf = words[32..64].try_into().unwrap();
    let terms = Pool5PayWordChannelTerms {
        pay_root: words[64..].try_into().unwrap(),
        max_ticks: 5,
        unit_price: 2,
        expiry_slot: 500,
        payee_owner_root: WasmPool5Vault::open([44; 32], None).unwrap().owner_root(),
        payer_refund_owner_root: WasmPool5Vault::open([42; 32], None).unwrap().owner_root(),
    };
    let path = dir.join("worker1");
    let open = |store| {
        WorkerMeter::open(
            scope,
            leaf,
            QUOTE,
            terms.payee_owner_root,
            2,
            terms,
            &[71; 32],
            [73; 24],
            store,
        )
    };
    // The parent supplies its confirmed checkpoint independently of the
    // disk snapshots. A second child only handles the lost final frame.
    let mut pin = [0; 36];
    std::io::stdin().read_exact(&mut pin).unwrap();
    let tick = u32::from_le_bytes(pin[..4].try_into().unwrap());
    let digest = pin[4..].try_into().unwrap();
    if tick == 2 {
        let cfg = config();
        let model = synth_bonsai_model(false, &mut { SEED });
        let committed = StapledReplayModel::commit(&model).unwrap();
        let client_path = dir.join("client1");
        let resume = |file: &Path, prompt: &[u32], temp, custody: &[u8; 32], d| {
            InferenceMeter::resume(
                &committed, &cfg, prompt, temp, scope, terms, file, custody, tick, d, None,
            )
        };
        assert!(resume(&dir.join("old-client"), PROMPTS[1], TEMP, &CUSTODY, digest).is_err());
        assert!(resume(&client_path, PROMPTS[0], TEMP, &CUSTODY, digest).is_err());
        assert!(resume(&client_path, PROMPTS[1], TEMP + 1, &CUSTODY, digest).is_err());
        assert!(resume(&client_path, PROMPTS[1], TEMP, &[0x45; 32], digest).is_err());
        assert!(resume(&client_path, PROMPTS[1], TEMP, &CUSTODY, [0; 32]).is_err());
        let mut changed = model.clone();
        changed.layers[0].ffn_gate_up.widths[0] += 1;
        changed.layers[0].ffn_gate_up.widths[1] -= 1;
        let other = StapledReplayModel::commit(&changed).unwrap();
        assert_eq!(other.model_commitment(), committed.model_commitment());
        assert!(InferenceMeter::resume(
            &other,
            &cfg,
            PROMPTS[1],
            TEMP,
            scope,
            terms,
            &client_path,
            &CUSTODY,
            tick,
            digest,
            None
        )
        .is_err());
        let client = resume(&client_path, PROMPTS[1], TEMP, &CUSTODY, digest).unwrap();
        let old_worker = dir.join("old-worker");
        assert!(open(WorkerJournal::ResumeAt(&old_worker, tick)).is_err());
        let mut worker = open(WorkerJournal::ResumeAt(&path, tick)).unwrap();
        assert!(worker.generation(&model, &cfg, PROMPTS[0], TEMP).is_err());
        let final_pin = serve(
            1,
            client,
            worker,
            &committed,
            scope,
            leaf,
            dir,
            (tick, digest),
        );
        assert_eq!(final_pin.0, 4);
        println!(
            "\nDWW-CHECKPOINT={}",
            final_pin
                .1
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect::<String>()
        );
        std::io::stdout().flush().unwrap();
        std::process::exit(0);
    }
    assert_eq!(tick, 4);
    let mut worker = open(WorkerJournal::Resume(&path)).unwrap();
    assert_eq!(worker.voucher().tick, 3);
    assert!(worker.offer(430).is_err());
    let mut bytes = worker.pending_response().unwrap();
    let retry = |response: &[u8]| {
        InferenceMeter::recover_payment(&dir.join("client1"), scope, terms, response)
    };
    bytes[100] ^= 1;
    assert!(retry(&bytes).is_err());
    bytes[100] ^= 1;
    assert_eq!(sha256(&[&bytes]), digest);
    let (_, frame) = retry(&bytes).unwrap();
    assert_eq!(frame.tick, 4);
    assert!(worker.acknowledge(&frame.to_wire_bytes()).unwrap());
    assert!(!worker
        .acknowledge(&retry(&bytes).unwrap().1.to_wire_bytes())
        .unwrap());
    assert!(worker.pending_response().is_err());
    // Skip destructors. The parent must be able to collect immediately.
    std::process::exit(0);
}

pub fn restart_in_child(dir: &Path, pin: Pin) -> Option<[u8; 32]> {
    use std::process::{Command, Stdio};
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "auction_change_funds_meter_and_worker_collects_after_client_departure",
            "--nocapture",
        ])
        .env(RESTART, dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut tx = child.stdin.take().unwrap();
    tx.write_all(&pin.0.to_le_bytes()).unwrap();
    tx.write_all(&pin.1).unwrap();
    drop(tx);
    let result = child.wait_with_output().unwrap();
    assert!(result.status.success());
    let stdout = String::from_utf8(result.stdout).unwrap();
    let mut records = stdout
        .lines()
        .filter_map(|line| line.strip_prefix("DWW-CHECKPOINT="));
    let digest = records.next().map(|hex| {
        assert_eq!(hex.len(), 64);
        std::array::from_fn(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap())
    });
    assert!(records.next().is_none());
    digest
}
