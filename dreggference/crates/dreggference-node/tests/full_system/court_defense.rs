// SPDX-License-Identifier: AGPL-3.0-or-later
//! Worker court defense through the production watcher (review 2026-12-08, section 3, items
//! "Stuck court case", "Defense fallback" and "Packed batch defense").
//!
//! * [`packed_batch_case_defended_from_journal_through_every_case_b_round`]: a worker with a
//!   defense journal and a one-entry RAM ring serves real `m_rows = 4` packed `DRGBIN01` queries, so
//!   the first query's defenses survive only on disk. A challenger proves the worker's `ML-DSA-44`
//!   attestation in a `STEP_MLDSA_RECEIPT_JOB` job and opens `OPEN_BOND_DISPUTE` on that batch
//!   receipt; the worker's `CourtWatcher`, reading the chain only over JSON-RPC, answers the
//!   `Y`, coarse and fine rounds of the Case B bisection from the journal, wins, and collects the
//!   case with `RELEASE_BOND_DISPUTE` and `CLOSE_DISPUTE`.
//! * [`panicking_defense_is_counted_and_retried_by_the_running_watcher`]: a defense source that
//!   panics once, under the real `CaseJob::run`.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

use dark_pouw::stream_reinspire::StreamParams;
use dregg_id::ed448::Ed448SigningKey;
use dreggference_node::bonsai_engine::{
    ptq1_workers_from_bonsai_weights, BonsaiProjectionBackend, BonsaiPtq1Weight, BonsaiRunConfig,
    BonsaiWeightQuant, DrgBinPackedConfig, DrgBinTabPayer, TcpDarkPouwWorkerBackend,
};
use dreggference_node::chain::{ChainClient, LiteSvmChainClient};
use dreggference_node::court_watcher::{CaseDefenseSource, CourtWatcher, CourtWatcherConfig, WorkerCase};
use dreggference_node::http_node::{
    WorkerEd448PersistentConfig, WorkerHttpServer, WorkerServerConfig, STREAM_CRS,
};
use dreggference_node::inference::SecurityTier;
use dreggference_node::stream_dispute::{StreamModelCommitments, StreamWorkerDefense};
use dreggference_sdk::bond_dispute::{
    bond_dispute_record_pda, ix_open_bond_dispute, ix_worker_receipt_client_sig,
};
use dreggference_sdk::pq_receipt::{
    ix_open_mldsa_receipt_job, ix_step_mldsa_receipt_job, ixs_write_mldsa_receipt_job, mldsa_job_pda,
    DEFAULT_STEP_ROWS,
};
use dreggference_sdk::{
    dispute58_program_pda, ix_compute_unit_limit, ix_d58_challenger_pick_chunk, ix_d58_select_case_b,
    ix_register_stream_model,
};
use dreggference_wire::col_dispute::dispute58::{
    off, Dispute58Status, DISPUTE58_MAGIC, DISPUTE58_STATE_LEN,
};
use dreggference_wire::pq_receipt::{job as mldsa_job, job_state as mldsa_job_state};
use dreggference_wire::protocol::{RegisterModelArgs, RegisterStreamModelArgs};
use dreggference_wire::receipt::{sha256, OpenBondDisputeArgs};
use ed25519_dalek::Signer as _;
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

use super::cluster::{Deployment, OPERATOR_ED448_SEED};
use super::rpc_bridge::LiteSvmRpc;

/// The packed stream model the worker serves and the court judges: one `K x N` PTQ1 matrix.
const STREAM_MODEL_ID: u64 = 2;
const DIM_K: usize = 256;
const DIM_N: usize = 128;
const PACKED_ROWS: usize = 4;
/// `STEP_MLDSA_RECEIPT_JOB` verifies all four rows in one transaction under this budget.
const MLDSA_STEP_CU: u32 = 1_400_000;
/// How long the test waits on the watcher (it polls every [`WATCH_POLL`]; the worker's
/// `RpcChainClient` polls the clock every 600 ms).
const COURT_TIMEOUT: Duration = Duration::from_secs(240);
const WATCH_POLL: Duration = Duration::from_millis(200);

fn lcg(s: &mut u64) -> u64 {
    *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *s >> 33
}

/// A synthetic `PTQ1_0` weight: per column, `K / 128` blocks of `26 B` packed trits and an `f16`
/// scale (`0.125`, `0.25` or `0.375`).
fn ptq1_weight(name: &str) -> BonsaiPtq1Weight {
    let mut seed = 0xC0_DE_FE_ED;
    let mut raw = Vec::with_capacity(DIM_N * (DIM_K / 128) * 28);
    for col in 0..DIM_N {
        for _ in 0..DIM_K / 128 {
            raw.extend((0..26).map(|_| (lcg(&mut seed) % 243) as u8));
            raw.extend_from_slice(&[0x3000u16, 0x3400, 0x3600][col % 3].to_le_bytes());
        }
    }
    BonsaiPtq1Weight {
        name: name.into(),
        k: DIM_K,
        n: DIM_N,
        rotated: true,
        quant: BonsaiWeightQuant::Ptq1_0,
        raw_blocks: raw,
    }
}

/// Section 3 #3/#5/#6. Deleting the cache-to-journal fallback in `find_defense_by_y_root` leaves
/// the watcher with "no retained defense" for the evicted query, so the case is never answered
/// and stays at `WaitingWorkerY`; deleting the batch defense (`packed_batch_defense`) does the
/// same for the `m_rows = 4` case. Either way the challenger never sees `WaitingSelectCase` and the
/// test times out at the first assertion of the round loop.
#[test]
fn packed_batch_case_defended_from_journal_through_every_case_b_round() {
    let d = Deployment::boot();
    let w = ptq1_weight("blk.0.ffn_up.weight");
    let params = StreamParams::insecure_test(128);
    let dir = tempfile::tempdir().unwrap();
    let srv = WorkerHttpServer::start(
        "127.0.0.1:0",
        WorkerServerConfig {
            program_id: d.program_id,
            model_id: STREAM_MODEL_ID,
            worker_keypair: d.operator.insecure_clone(),
            weights: ptq1_workers_from_bonsai_weights(&[&w]).unwrap().remove(0),
            extra_matrices: Vec::new(),
            security: SecurityTier::Everyday80,
            stream_params_override: Some(params),
            cluster_genesis: [0u8; 32],
            crs_epoch: 0,
            fee_per_prompt: 250,
            rpc_url: Some(d.rpc.url().to_string()),
            defense_cache_capacity: 4096,
            ed448_signer: Some(WorkerEd448PersistentConfig {
                signing_key: Ed448SigningKey::from_seed(OPERATOR_ED448_SEED),
                epoch: 1,
                pq_root: [0x63; 32],
                journal_path: dir.path().join("worker_ed448.log"),
                max_entries: 256,
            }),
        },
    )
    .unwrap();
    // One RAM entry: every later query pushes the one before it out to the journal.
    srv.set_defense_cache_capacity(1);
    srv.prepare_packed_layers(PACKED_ROWS).unwrap();

    let (tab_payer, tab_verifier) = DrgBinTabPayer::ephemeral_os_seeded(256, 1_000).unwrap();
    srv.register_tab_verifier(tab_verifier, tab_payer.session_payer()).unwrap();
    let ed448_pk = Ed448SigningKey::from_seed(OPERATOR_ED448_SEED).verifying_key().0;
    let mut client = TcpDarkPouwWorkerBackend::connect_drgbin(
        &srv.base_url(),
        BonsaiRunConfig {
            security: SecurityTier::Everyday80,
            stream_params_override: Some(params),
            chunk_w: 8,
            decayed_ef: true,
            act_bits: 10,
            stream_lm_head: false,
            crs_seed: STREAM_CRS,
            max_session_rows: 64,
            packed_batch_rows: PACKED_ROWS,
        },
        ed448_pk,
        d.operator.pubkey().to_bytes(),
        Some(srv.manifest_root()),
        DrgBinPackedConfig {
            channel: [0xCA; 32],
            user_pk: [0xD2; 32],
            deposit_cap: 1_000_000,
            fee_per_query: 1_000,
            court_id: d.court_id,
            client_ed448_sk: Ed448SigningKey::from_seed([0x92; 57]),
            current_slot: d.slot(),
            max_slot_skew: 32,
            // The operator's receipt key: the worker derives it from its Ed448 identity.
            expected_mldsa44_pk_hash: Some(
                dreggference_node::receipt_pq::ReceiptPqKey::from_ed448(&Ed448SigningKey::from_seed(OPERATOR_ED448_SEED))
                    .pk_hash(),
            ),
            retain_honest_evidence: true,
        },
    )
    .unwrap();
    client.enable_drgbin_tab_payer(tab_payer).unwrap();
    client.register_drgbin_weights(&[&w]).unwrap();
    client.prepare_all_parallel(&[&w]).unwrap();
    let mut seed = 0x5EED_0001;
    for _ in 0..2 {
        client.begin_step(PACKED_ROWS).unwrap();
        let x: Vec<f32> = (0..PACKED_ROWS * DIM_K)
            .map(|_| (lcg(&mut seed) % 2_401) as f32 / 1_000.0 - 1.2)
            .collect();
        client.project_rotated(&w, &x, PACKED_ROWS).unwrap();
    }
    let evidence = client.honest_packed_evidence();
    assert!(evidence.len() >= 2, "two packed steps answered {} queries", evidence.len());
    let ev = evidence[0].clone();
    let rc = ev.worker_receipt;
    let last = evidence.last().unwrap().worker_receipt;
    assert_eq!(rc.m_rows as usize, PACKED_ROWS);
    // The case below is opened on a receipt whose defenses are only on disk.
    assert!(srv.packed_defenses(&rc.channel, rc.seq).is_none(), "query #1 left the RAM ring");
    assert!(srv.packed_defenses(&last.channel, last.seq).is_some());

    // Register the packed matrix as a Dispute58 stream model; row slot 0 names its `H'_W` root.
    let commits = client.packed_commitments_for(&w, PACKED_ROWS).unwrap();
    let row_model = commits.row_model_commitments(0).unwrap();
    {
        let mut ledger = d.rpc.lock();
        let reg = ix_register_stream_model(
            &d.program_id,
            &d.authority.pubkey(),
            &RegisterStreamModelArgs {
                base: RegisterModelArgs {
                    model_id: STREAM_MODEL_ID,
                    ptq1_merkle_root: row_model.w_mat_root(),
                    dim_m: 1,
                    dim_k: DIM_K as u32,
                    dim_n: DIM_N as u32,
                    dim_r: 128,
                    num_layers: 1,
                    block_admissible_flag: 1,
                    creator_royalty_pubkey: d.authority.pubkey().to_bytes(),
                    royalty_bps: 0,
                },
                w_mat_root: row_model.w_mat_root(),
                h_mat_root: row_model.h_mat_root(),
                case_a_len: row_model.case_a_len as u32,
                scale_mode: row_model.scale_mode as u8,
                scale_shift_s: row_model.scale_shift_s,
            },
        );
        ledger.chain.send_and_confirm(&[reg], &d.authority, &[&d.authority]).unwrap();
    }

    let watcher = srv
        .spawn_court_watcher(CourtWatcherConfig {
            rpc_url: d.rpc.url().to_string(),
            program_id: d.program_id,
            court_id: d.court_id,
            poll: WATCH_POLL,
        })
        .unwrap();

    // Challenger: the worker's ML-DSA-44 attestation of the batch receipt, then the bond case on
    // its last row's cell 13.
    let challenger = Keypair::new();
    let operator = d.operator.pubkey();
    let digest = rc.digest();
    let (row_t, col_j) = (PACKED_ROWS - 1, 13usize);
    let cell = row_t * ev.response.n_cols + col_j;
    let b_tree = ev.response.dispute58_b_star_tree().unwrap();
    assert_eq!(b_tree.root(), rc.b_star_root);
    let client_sk = ed25519_dalek::SigningKey::from_bytes(&[0x62; 32]);
    let args = OpenBondDisputeArgs::from_worker_receipt(
        rc.court_body(),
        operator.to_bytes(),
        client_sk.verifying_key().to_bytes(),
        rc.issued_slot,
        None,
        None,
        Some((row_t as u32, col_j as u32, ev.response.b_star[cell], b_tree.prove_bytes(cell))),
    );
    assert_eq!(args.receipt_digest(sha256), digest);
    let (pda, _) = dispute58_program_pda(&d.court_id, &d.program_id, &operator, &digest, &challenger.pubkey());
    let record = bond_dispute_record_pda(&d.program_id, &pda);
    {
        let mut ledger = d.rpc.lock();
        let chain = &mut ledger.chain;
        chain.request_airdrop(&challenger.pubkey(), 20_000_000_000).unwrap();
        let send = |chain: &mut LiteSvmChainClient, ixs: &[solana_instruction::Instruction]| {
            chain.send_and_confirm(ixs, &challenger, &[&challenger]).unwrap();
        };
        send(chain, &[ix_open_mldsa_receipt_job(&d.program_id, &challenger.pubkey(), &operator, &digest)]);
        for ix in ixs_write_mldsa_receipt_job(&d.program_id, &challenger.pubkey(), &digest, &rc.pq) {
            send(chain, &[ix]);
        }
        let job = mldsa_job_pda(&d.program_id, &digest, &challenger.pubkey());
        let job_state = |chain: &LiteSvmChainClient| chain.get_account_data(&job).unwrap().unwrap()[mldsa_job::STATE];
        for _ in 0..8 {
            if matches!(job_state(chain), mldsa_job_state::ACCEPTED | mldsa_job_state::REJECTED) {
                break;
            }
            let step = ix_step_mldsa_receipt_job(&d.program_id, &challenger.pubkey(), &operator, &digest, DEFAULT_STEP_ROWS);
            send(chain, &[ix_compute_unit_limit(MLDSA_STEP_CU), step]);
        }
        assert_eq!(job_state(chain), mldsa_job_state::ACCEPTED, "the worker's ML-DSA-44 key signed this receipt");
        let qauth_sig = client_sk.sign(&args.qauth_message()).to_bytes();
        send(
            chain,
            &[
                ix_worker_receipt_client_sig(&args, &qauth_sig),
                ix_open_bond_dispute(&d.program_id, &d.court_id, &challenger.pubkey(), &args),
            ],
        );
        let st = chain.get_account_data(&pda).unwrap().expect("OPEN_BOND_DISPUTE opened the case");
        let case = WorkerCase::from_account(pda, &st).unwrap();
        assert_eq!(case.status, Dispute58Status::WaitingWorkerY);
        assert_eq!(case.source_record, Some(record));
        assert_eq!(st[off::M_ROWS..off::M_ROWS + 4], (PACKED_ROWS as u32).to_le_bytes());
    }

    // The challenger plays Case B; every worker round is the watcher's. An honest worker leaves
    // the challenger no bad fine step, so it concedes the last round by letting it expire.
    let mut seen: Vec<Dispute58Status> = Vec::new();
    let started = Instant::now();
    loop {
        assert!(
            started.elapsed() < COURT_TIMEOUT,
            "case stuck after {seen:?}; watcher defense errors {}",
            watcher.stats().defense_errors.load(Ordering::Relaxed)
        );
        let st = d.rpc.lock().chain.get_account_data(&pda).unwrap();
        let Some(case) = st.as_deref().and_then(|st| WorkerCase::from_account(pda, st)) else {
            break;
        };
        if seen.last() != Some(&case.status) {
            seen.push(case.status);
            let mut ledger = d.rpc.lock();
            match case.status {
                Dispute58Status::WaitingSelectCase => {
                    let select = ix_d58_select_case_b(
                        &d.court_id,
                        &pda,
                        &challenger.pubkey(),
                        &row_model.w_col_trees[col_j].root(),
                        &row_model.w_mat_tree.prove_bytes(col_j),
                    );
                    ledger.chain.send_and_confirm(&[select], &challenger, &[&challenger]).unwrap();
                }
                Dispute58Status::WaitingPickChunk => {
                    let pick = ix_d58_challenger_pick_chunk(&d.court_id, &pda, &challenger.pubkey(), 0);
                    ledger.chain.send_and_confirm(&[pick], &challenger, &[&challenger]).unwrap();
                }
                Dispute58Status::FinePosted => ledger.chain.warp_to_slot(case.deadline_slot + 1),
                _ => {}
            }
        }
        std::thread::sleep(Duration::from_millis(100));
    }
    for round in [
        Dispute58Status::WaitingSelectCase,
        Dispute58Status::WaitingPickChunk,
        Dispute58Status::FinePosted,
    ] {
        assert!(seen.contains(&round), "the worker answered the round before {round:?}: {seen:?}");
    }
    // The case leaves the chain with the watcher's last transaction, which it counts afterwards.
    let stats = watcher.stats();
    while stats.exonerated.load(Ordering::Relaxed) == 0 {
        assert!(started.elapsed() < COURT_TIMEOUT, "the watcher never counted the case it closed");
        std::thread::sleep(Duration::from_millis(20));
    }
    assert_eq!(stats.exonerated.load(Ordering::Relaxed), 1);
    assert_eq!(stats.slashed.load(Ordering::Relaxed), 0);
    // Collected: RELEASE_BOND_DISPUTE closed the bond record and CLOSE_DISPUTE the case.
    let ledger = d.rpc.lock();
    assert!(ledger.chain.get_account_data(&record).unwrap().is_none());
    assert!(ledger.chain.get_account_data(&pda).unwrap().is_none());
}

/// Panics on its first lookup, then retains nothing.
#[derive(Default)]
struct PanicsOnce {
    calls: AtomicUsize,
}

impl CaseDefenseSource for PanicsOnce {
    fn defense_for_case(
        &self,
        _case_state: &[u8],
    ) -> Result<Option<(StreamWorkerDefense, StreamModelCommitments)>, String> {
        if self.calls.fetch_add(1, Ordering::SeqCst) == 0 {
            panic!("injected defense fault");
        }
        Ok(None)
    }
}

/// Section 3 #3. A live case at `WaitingWorkerY` whose first defense attempt panics. Every
/// attempt `CaseJob::run` makes must be counted in `defense_errors` (the panic included, which only
/// `catch_unwind` converts into an error) and must be retried on a later scan (which only the
/// in-flight guard allows). Removing the guard leaves `calls == 1`; removing `catch_unwind` leaves
/// `defense_errors == calls - 1` forever.
#[test]
fn panicking_defense_is_counted_and_retried_by_the_running_watcher() {
    let mut chain = LiteSvmChainClient::new();
    let court = Address::new_unique();
    let worker = Keypair::new();
    let pda = Address::new_unique();
    let mut st = vec![0u8; DISPUTE58_STATE_LEN];
    st[..8].copy_from_slice(&DISPUTE58_MAGIC);
    st[off::STATUS] = Dispute58Status::WaitingWorkerY as u8;
    st[off::RECEIPT_DIGEST..off::RECEIPT_DIGEST + 32].fill(0x5A);
    st[off::WORKER..off::WORKER + 32].copy_from_slice(&worker.pubkey().to_bytes());
    st[off::CHALLENGER..off::CHALLENGER + 32].fill(0xC1);
    st[off::DEADLINE_SLOT..off::DEADLINE_SLOT + 8].copy_from_slice(&10_000u64.to_le_bytes());
    chain.set_raw_account(pda, st, court).unwrap();
    let rpc = LiteSvmRpc::serve(chain);

    let source = Arc::new(PanicsOnce::default());
    let watcher = CourtWatcher::spawn(
        CourtWatcherConfig {
            rpc_url: rpc.url().to_string(),
            program_id: Address::new_unique(),
            court_id: court,
            poll: Duration::from_millis(100),
        },
        Arc::new(worker),
        source.clone(),
    )
    .unwrap();
    let started = Instant::now();
    loop {
        let calls = source.calls.load(Ordering::SeqCst);
        let errors = watcher.stats().defense_errors.load(Ordering::Relaxed) as usize;
        if calls >= 2 && errors == calls {
            break;
        }
        assert!(
            started.elapsed() < Duration::from_secs(30),
            "panicked defense: {calls} attempts, {errors} counted errors"
        );
        std::thread::sleep(Duration::from_millis(20));
    }
    assert_eq!(watcher.stats().exonerated.load(Ordering::Relaxed), 0);
    watcher.stop();
}
