//! The parent retains the latest pin separately. Every phase reopens
//! buyer, worker and Lair from scratch, with no surviving Rust objects.
use super::*;
use crate::{
    bonsai_engine::{
        meter::{ControllerHistory, WorkerJournal, WorkerMeter},
        tests::synth_bonsai_model,
    },
    paid_service::{checkpoint::CheckpointStore, PaidModel, PaidVerifier, PaidWorker},
};
use dreggference_wire::receipt::sha256;
use panzk_zkvm::{anchor_powercall::AnchorPortalHost, captp_vat::MembraneRegistry};
use std::{
    env, fs,
    path::PathBuf,
    process::{self, Command},
};
mod observer {
    include!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../dreggference-sdk/tests/support/observer.rs"
    ));
}

const STAGE: &str = "DREGG_COLD_TEST_STAGE";
const SCOPE: Word = [1; 32];
const PAYEE: Word = [2; 32];
const PAYER: Word = [3; 32];
const ASSET: Word = [9; 32];
const CUSTODY: Word = [51; 32];
const TEMP: u32 = 65536;
const START: u64 = 20;

#[test]
fn cold_callback_and_lost_ack() {
    restart("cold_callback_and_lost_ack", false);
}

#[test]
#[ignore = "requires the registered DREGG_BONSAI_2B_GGUF"]
fn cold_registered_2b() {
    restart("cold_registered_2b", true);
}

fn restart(test: &str, real: bool) {
    if let Some(stage) = env::var_os(STAGE) {
        run_phase(stage.into_string().unwrap().parse().unwrap(), real);
        panic!("child returned before its restart boundary");
    }
    let data = tempfile::tempdir().unwrap();
    let trusted = tempfile::tempdir().unwrap();
    let name = format!("{}::{test}", module_path!().split_once("::").unwrap().1);
    for stage in 0..=if real { 2 } else { 3 } {
        let start = std::time::Instant::now();
        let mut cmd = Command::new(env::current_exe().unwrap());
        if real {
            cmd.arg("--ignored");
        }
        let status = cmd
            .args(["--exact", &name, "--nocapture", "--test-threads=1"])
            .env_remove("DREGG_INFERENCE_STATUS")
            .env(STAGE, stage.to_string())
            .env("DREGG_COLD_TEST_DATA", data.path())
            .env("DREGG_COLD_TEST_PIN", trusted.path().join("latest"))
            .env("DSIG_THREADS", "2")
            .status()
            .unwrap();
        // A filter selecting zero tests exits 0. Require explicit exit
        // codes, bypassing destructors and any orderly in-memory handoff.
        assert_eq!(
            status.code(),
            Some(70 + stage),
            "cold restart phase {stage}"
        );
        eprintln!("cold phase {stage} completed in {:?}", start.elapsed());
    }
}

fn lease(root: Word, slot: u64) -> LiveLease {
    let terms = Pool5PayWordChannelTerms {
        pay_root: root,
        max_ticks: 5,
        unit_price: 2,
        expiry_slot: 500,
        payee_owner_root: PAYEE,
        payer_refund_owner_root: PAYER,
    };
    // Fixture bank observation. Both endpoints check the same opening.
    LiveLease::admit_confirmed(SCOPE, ASSET, 1, terms, [7; 32], [8; 24], |_, _, amount| {
        assert_eq!(amount, 10);
        Ok(slot)
    })
    .unwrap()
    .0
}

fn run_phase(stage: u64, real: bool) {
    let dir = PathBuf::from(env::var_os("DREGG_COLD_TEST_DATA").unwrap());
    let latest = PathBuf::from(env::var_os("DREGG_COLD_TEST_PIN").unwrap());
    let payer = dir.join("buyer");
    let provider = dir.join("worker");
    let records = dir.join("records");
    let weights = if real {
        let path = env::var_os("DREGG_BONSAI_2B_GGUF").expect("registered GGUF path");
        PaidModel::load(Path::new(&path)).unwrap()
    } else {
        PaidModel {
            weights: synth_bonsai_model(false, &mut 0x57A9_1ED1),
        }
    };
    let prompt: &[u32] = if real {
        &[760, 6511, 314, 9338, 369]
    } else {
        &[3, 4]
    };
    let model = if real {
        weights.verifier().unwrap()
    } else {
        PaidVerifier(StapledReplayModel::commit(&weights.weights).unwrap())
    };
    let mut lair = observer::observer(START);
    let mut registry = MembraneRegistry::new();
    registry.create_membrane(1, lair.lair_id, [4; 50]).unwrap();
    let mut portal = AnchorPortalHost::new([5; 32], START, 6, false).unwrap();
    let mut policy = InferencePolicy {
        portal: &mut portal,
        lair: &mut lair,
        registry: &registry,
        membrane: 1,
        constraint_book: [4; 50],
        publication: None,
    };
    let slot = START + stage;
    let (mut client, mut history, funded, mut store, receipt) = if stage == 0 {
        let client = if real {
            let mut client = PaidClient::new(
                &model, prompt, TEMP, SCOPE, 5, 2, 500, PAYEE, PAYER, &payer, &CUSTODY,
            )
            .unwrap();
            let grant = client.approval_summary(ASSET).unwrap();
            client.approve(&grant).unwrap();
            client.bind(&lease(grant.terms.pay_root, slot)).unwrap();
            client
        } else {
            // Synthetic weights enter only through this private test fixture.
            let meter = InferenceMeter::new(
                &model.0,
                &config(),
                prompt,
                TEMP,
                SCOPE,
                5,
                2,
                500,
                PAYEE,
                PAYER,
                &payer,
                &CUSTODY,
            )
            .unwrap();
            let funded = lease(meter.terms().pay_root, slot);
            PaidClient {
                heartbeat: None,
                publication_floor: AtomicU64::new(slot),
                meter,
                scope: SCOPE,
                failed: false,
                funding: Funding::Bound(funded.leaf, funded.index),
                policy: None,
                acknowledged: 0,
                last: None,
                pending: None,
            }
        };
        let funded = lease(client.terms().pay_root, slot);
        assert!(*client.terms() == funded.terms);
        let history = ControllerHistory::new(&policy, SCOPE, funded.terms).unwrap();
        let store = CheckpointStore::create(&records, SCOPE, funded.leaf).unwrap();
        (client, history, funded, store, [0; 32])
    } else {
        let trust = fs::read(&latest).unwrap();
        let (root, pin) = trust.split_at(32);
        let funded = lease(root.try_into().unwrap(), slot);
        assert!(CheckpointStore::resume(&records, SCOPE, funded.leaf, [66; 32]).is_err());
        let (store, checkpoint) =
            CheckpointStore::resume(&records, SCOPE, funded.leaf, pin.try_into().unwrap()).unwrap();
        let (inner, bytes) = checkpoint.controller.split_at(32);
        let inner = inner.try_into().unwrap();
        let (client, history) = if real {
            PaidClient::resume_recorded(
                &model,
                prompt,
                TEMP,
                &funded,
                &payer,
                &CUSTODY,
                &mut policy,
                bytes,
                inner,
            )
        } else {
            PaidClient::resume_recorded_inner(
                &model.0,
                prompt,
                TEMP,
                &funded,
                &payer,
                &CUSTODY,
                &mut policy,
                bytes,
                inner,
            )
        }
        .unwrap();
        let receipt: Word = checkpoint.frontier.try_into().unwrap();
        assert_eq!(history.len(), if stage == 3 { 2 } else { 1 });
        (client, history, funded, store, receipt)
    };
    let mut save = |record: Vec<u8>, inner: Word, digest: Word| -> Result<(), String> {
        let pin = store.save(&digest, &[inner.as_slice(), &record].concat())?;
        eprintln!("cold phase {stage}: controller {} bytes", record.len());
        fs::write(&latest, [funded.terms.pay_root, pin].concat()).map_err(|e| e.to_string())
    };
    if stage > 0 {
        let mut worker = PaidWorker::recover(&funded, PAYEE, 2, &provider).unwrap();
        if stage == 1 {
            // The controller resolved the call, but the payment was never
            // issued. Replay only the response recovered from worker disk.
            assert_eq!(worker.voucher().tick, 0);
            assert_eq!(client.meter.released(), 0);
            let resolved = client
                .frontier()
                .unwrap()
                .confirmed_pending(&policy)
                .unwrap();
            assert!(resolved == (1, receipt));
            let response = worker.pending_response().unwrap();
            assert!(sha256(&[&response]) == receipt);
            let (_, frame) = client
                .fulfill_recorded(
                    &mut policy,
                    response,
                    &mut history,
                    &CUSTODY,
                    |bytes, pin| save(bytes, pin, receipt),
                )
                .unwrap();
            assert_eq!(frame.tick, 1);
            assert!(client.awaiting_ack());
            let (record, inner) = client.checkpoint(&policy, &mut history, &CUSTODY).unwrap();
            save(record, inner, sha256(&[&frame.to_wire_bytes()])).unwrap();
            // Worker saves the payment but the ACK never reaches the buyer.
            assert!(worker.acknowledge(&frame.to_wire_bytes()).unwrap());
            process::exit(71);
        }
        let expected = if stage == 2 { 1 } else { 2 };
        assert_eq!(client.awaiting_ack(), stage == 2);
        assert_eq!(worker.voucher().tick, expected);
        assert!(sha256(&[&worker.paid_frame().unwrap().to_wire_bytes()]) == receipt);
        assert!(!client.reconcile_worker(&mut worker).unwrap());
        assert_eq!(client.acknowledged_ticks(), expected);
        assert!(policy
            .portal
            .async_powercall(u64::from(expected) + 1)
            .is_none());
        eprintln!("cold phase {stage}: verified {expected} paid ticks, repeated delivery advanced zero ticks");
        assert_eq!(client.meter.released(), expected);
        assert!(client.tokens() == worker.accepted_tokens());
        assert!(worker.pending_response().is_err());
        if real || stage == 3 {
            process::exit(70 + stage as i32);
        }
    }
    let mut request = |offer| {
        let nonce = client.request(&mut policy, offer).unwrap();
        let (bytes, pin) = client.checkpoint(&policy, &mut history, &CUSTODY).unwrap();
        save(bytes, pin, receipt).unwrap();
        nonce
    };
    let response = if real {
        let mut worker = PaidWorker::open(
            &weights,
            &funded,
            PAYEE,
            2,
            prompt,
            TEMP,
            WorkerJournal::Create(&provider),
            &dir.join("cache"),
        )
        .unwrap();
        let nonce = request(worker.offer(slot).unwrap());
        worker.respond(nonce, slot).unwrap()
    } else {
        let journal = if stage == 0 {
            WorkerJournal::Create(&provider)
        } else {
            WorkerJournal::ResumeAt(&provider, 1)
        };
        let mut worker = WorkerMeter::open(
            SCOPE,
            funded.leaf,
            ASSET,
            PAYEE,
            2,
            funded.terms,
            &funded.secret,
            funded.salt,
            journal,
        )
        .unwrap();
        let mut generation = worker
            .generation(&weights.weights, &config(), prompt, TEMP)
            .unwrap();
        let nonce = request(worker.offer(slot).unwrap());
        generation.respond(&mut worker, nonce, slot).unwrap().1
    };
    eprintln!(
        "cold phase {stage}: proof response {} bytes",
        response.len()
    );
    let digest = sha256(&[&response]);
    let (_, frame) = client
        .fulfill_recorded(
            &mut policy,
            response,
            &mut history,
            &CUSTODY,
            |bytes, pin| {
                save(bytes, pin, digest)?;
                // Stop inside the write-ahead callback before any frame is issued.
                if stage == 0 {
                    process::exit(70);
                }
                Ok(())
            },
        )
        .unwrap();
    assert_eq!(frame.tick, 2);
    let mut worker = PaidWorker::recover(&funded, PAYEE, 2, &provider).unwrap();
    assert!(client.reconcile_worker(&mut worker).unwrap());
    assert_eq!(worker.voucher().tick, 2);
    assert_eq!(history.len(), 2);
    let (bytes, pin) = client.checkpoint(&policy, &mut history, &CUSTODY).unwrap();
    save(bytes, pin, sha256(&[&frame.to_wire_bytes()])).unwrap();
    process::exit(72);
}
