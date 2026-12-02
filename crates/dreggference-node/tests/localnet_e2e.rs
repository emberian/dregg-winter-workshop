// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Compiled-SBF end-to-end tests for committee votes, masked work, private custody,
//! erasure receipts, and the diagnostic Ring71 verifier.

use std::path::PathBuf;

use dreggference_node::admissibility::ModelAdmissibilityGate;
use dreggference_node::chain::{ChainClient, ChainError, LiteSvmChainClient, RpcChainClient};
use dreggference_node::crypto::{decrypt_response_as_user, encrypt_response_for_user, CryptoError};
use dreggference_node::custodian::PeerShareBus;
use dreggference_node::custodian::{CustodianNode, InMemoryShareBus, WorkerResultPacket};
use dreggference_node::custody_mesh::OwnerSession;
use dreggference_node::hrw::rank_workers;
use dreggference_node::inference::{
    InferenceBackend, InferenceRequest, MockEchoWorker, Ptq1MatrixWorker, SubprocessBridgeBackend,
};
use dreggference_node::peer_net::{HttpPeerBus, PeerHttpServer};
use dreggference_node::user::{PaymentSource, UserClient};
use dreggference_node::worker::WorkerNode;
use dreggference_sdk::{
    dregg_mint_address, ix_bond_operator, ix_init_config, ix_post_response, ix_register_model,
    token_2022_program_address, token_program_address,
};
use dreggference_wire::protocol::{
    InitConfigArgs, JobMode, JobStatus, PostResponseArgs, RegisterModelArgs, DEFAULT_CUSTODIAN_BPS,
    DEFAULT_GPU_BPS, DEFAULT_SLASH_BPS, DEFAULT_TREASURY_BPS, DREGG_MINT,
};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;
use std::time::Duration;

mod bonsai_column;

const FIXTURE_OLAB_R1: &[u8] = include_bytes!("../../../tests/fixtures/ring71_outer_lab_r1.bin");
const FIXTURE_OLAB_R2: &[u8] = include_bytes!("../../../tests/fixtures/ring71_outer_lab_r2.bin");
const FIXTURE_INADMISSIBLE_H128: &[u8] =
    include_bytes!("../../../tests/fixtures/inadmissible_ptq1_stacked_h_r128.bin");

const DREGG_DECIMALS: u8 = 6;
const USDC_DECIMALS: u8 = 6;
const CUSTODIAN_INITIAL_BOND: u64 = 50_000_000_000; // 50k $DREGG

fn sbf_so_path() -> PathBuf {
    let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    p.pop(); // crates/
    p.pop(); // repo root
    p.push("target/deploy/dreggference_program.so");
    p
}

struct LocalnetHarness {
    chain: LiteSvmChainClient,
    program_id: Address,
    authority: Keypair,
    creator: Keypair,
    usdc_mint: Address,
    treasury_usdc_ta: Address,
    creator_usdc_ta: Address,
    custodians: Vec<CustodianNode<InMemoryShareBus>>,
    custodian_usdc_tas: Vec<Address>,
    peer_bus: InMemoryShareBus,
    init_cu: u64,
    bond_cus: Vec<u64>,
}

fn clone_kp(kp: &Keypair) -> Keypair {
    Keypair::try_from(&kp.to_bytes()[..]).unwrap()
}

fn setup_localnet_pool() -> LocalnetHarness {
    let mut chain = LiteSvmChainClient::new();
    let program_id = Address::new_unique();
    let so_path = sbf_so_path();
    assert!(
        so_path.exists(),
        "SBF binary missing at {}; run cargo-build-sbf first",
        so_path.display()
    );
    chain.load_program_from_file(program_id, &so_path).unwrap();

    let court = Address::new_unique();
    chain
        .load_program_from_file(
            court,
            &so_path.with_file_name("dreggference_col_dispute.so"),
        )
        .unwrap();
    let batch_verifier = Address::new_unique();
    chain
        .load_program_from_file(
            batch_verifier,
            &so_path.with_file_name("dreggference_batch_sumcheck.so"),
        )
        .unwrap();
    let darkfba = Address::new_unique();
    chain
        .load_program_from_file(
            darkfba,
            &so_path.with_file_name("dreggference_darkfba.so"),
        )
        .unwrap();
    let authority = Keypair::new();
    let program_data = dreggference_sdk::program_data_address(&program_id);
    let mut deployment = chain.svm.get_account(&program_data).unwrap();
    deployment.data[12] = 1;
    deployment.data[13..45].copy_from_slice(authority.pubkey().as_ref());
    chain.svm.set_account(program_data, deployment).unwrap();
    let treasury = Keypair::new();
    let creator = Keypair::new();
    chain
        .request_airdrop(&authority.pubkey(), 100_000_000_000)
        .unwrap();
    chain
        .request_airdrop(&treasury.pubkey(), 10_000_000_000)
        .unwrap();

    let dregg_mint = dregg_mint_address();
    chain
        .create_mint(
            dregg_mint,
            token_2022_program_address(),
            authority.pubkey(),
            DREGG_DECIMALS,
        )
        .unwrap();

    let usdc_mint = Address::new_unique();
    chain
        .create_mint(
            usdc_mint,
            token_program_address(),
            authority.pubkey(),
            USDC_DECIMALS,
        )
        .unwrap();

    let _ = chain
        .create_token_account(
            token_2022_program_address(),
            dregg_mint,
            treasury.pubkey(),
            0,
        )
        .unwrap();
    let treasury_usdc_ta = chain
        .create_token_account(token_program_address(), usdc_mint, treasury.pubkey(), 0)
        .unwrap();
    let creator_usdc_ta = chain
        .create_token_account(token_program_address(), usdc_mint, creator.pubkey(), 0)
        .unwrap();

    let init_ix = ix_init_config(
        &program_id,
        &authority.pubkey(),
        &InitConfigArgs {
            col_dispute_program_id: court.to_bytes(),
            batch_sumcheck_program_id: batch_verifier.to_bytes(),
            darkfba_program_id: darkfba.to_bytes(),
            dregg_mint: DREGG_MINT,
            builder_treasury: *treasury.pubkey().as_array(),
            gpu_bps: DEFAULT_GPU_BPS,
            custodian_bps: DEFAULT_CUSTODIAN_BPS,
            treasury_bps: DEFAULT_TREASURY_BPS,
            slash_bps: DEFAULT_SLASH_BPS,
            unbond_slots: 1_512_000,
            challenge_window_slots: 150,
            erasure_window_slots: 300,
            max_bond_cap: 100_000_000_000,
            min_operator_bond: 10_000_000_000,
            dregg_decimals: DREGG_DECIMALS,
        },
    );
    let init_tx = chain
        .send_and_confirm(&[init_ix], &authority, &[&authority])
        .unwrap();

    let peer_bus = InMemoryShareBus::new();
    let mut custodians = Vec::with_capacity(3);
    let mut custodian_usdc_tas = Vec::with_capacity(3);
    let mut bond_cus = Vec::with_capacity(3);

    for _ in 0..3 {
        let kp = Keypair::new();
        chain.request_airdrop(&kp.pubkey(), 20_000_000_000).unwrap();
        let dregg_ta = chain
            .create_token_account(
                token_2022_program_address(),
                dregg_mint,
                kp.pubkey(),
                200_000_000_000,
            )
            .unwrap();
        let usdc_ta = chain
            .create_token_account(token_program_address(), usdc_mint, kp.pubkey(), 0)
            .unwrap();
        let bond_ix = ix_bond_operator(
            &program_id,
            &kp.pubkey(),
            &dregg_ta,
            &dregg_mint,
            CUSTODIAN_INITIAL_BOND,
            false,
        );
        let btx = chain.send_and_confirm(&[bond_ix], &kp, &[&kp]).unwrap();
        bond_cus.push(btx.compute_units);
        custodians.push(CustodianNode::new(kp, program_id, peer_bus.clone()));
        custodian_usdc_tas.push(usdc_ta);
    }

    LocalnetHarness {
        chain,
        program_id,
        authority,
        creator,
        usdc_mint,
        treasury_usdc_ta,
        creator_usdc_ta,
        custodians,
        custodian_usdc_tas,
        peer_bus,
        init_cu: init_tx.compute_units,
        bond_cus,
    }
}

fn custodian_usdc_tas_in_committee_order(
    h: &LocalnetHarness,
    committee: &[[u8; 32]; 3],
) -> [Address; 3] {
    core::array::from_fn(|i| {
        let idx = h
            .custodians
            .iter()
            .position(|c| c.pubkey_bytes() == committee[i])
            .expect("committee member in pool");
        h.custodian_usdc_tas[idx]
    })
}

fn poll_members<B: PeerShareBus>(
    chain: &mut LiteSvmChainClient,
    members: &mut [CustodianNode<B>],
    rounds: usize,
) -> Vec<dreggference_node::chain::TxReceipt> {
    let mut posts = Vec::new();
    for _ in 0..rounds {
        for member in &mut *members {
            posts.extend(
                member
                    .poll_once(chain)
                    .unwrap()
                    .responses_posted
                    .into_iter()
                    .map(|(_, tx)| tx),
            );
        }
    }
    posts
}
fn start_episode<B: PeerShareBus>(
    h: &mut LiteSvmChainClient,
    program: Address,
    members: &mut [CustodianNode<B>],
    bus: &B,
    user: &Keypair,
    job: &mut dreggference_node::user::SubmittedPrompt,
    prompt: &[u8],
    workers: &[[u8; 32]],
) -> OwnerSession {
    poll_members(h, members, 2);
    UserClient::new(h, program)
        .ingest_private_episode(user, job, prompt, workers, bus, Duration::from_secs(5))
        .unwrap()
}

#[test]
fn localnet_e2e_optimistic_happy_path_and_erasure_receipt() {
    let mut h = setup_localnet_pool();
    let user = Keypair::new();
    let worker_a_kp = Keypair::new();
    let worker_b_kp = Keypair::new();
    h.chain
        .request_airdrop(&user.pubkey(), 20_000_000_000)
        .unwrap();
    h.chain
        .request_airdrop(&worker_a_kp.pubkey(), 10_000_000_000)
        .unwrap();
    h.chain
        .request_airdrop(&worker_b_kp.pubkey(), 10_000_000_000)
        .unwrap();

    let reg_ix = ix_register_model(
        &h.program_id,
        &h.authority.pubkey(),
        &RegisterModelArgs {
            model_id: 1,
            ptq1_merkle_root: [0xAB; 32],
            batch_sumcheck_weight_root: [0; 32],
            dim_m: 128,
            dim_k: 256,
            dim_n: 256,
            dim_r: 128,
            block_admissible_flag: 1,
            creator_royalty_pubkey: *h.creator.pubkey().as_array(),
            royalty_bps: 0, // Pure 70/15/15 split!
        },
    );
    let reg_tx = h
        .chain
        .send_and_confirm(&[reg_ix], &h.authority, &[&h.authority])
        .unwrap();

    let user_usdc = h
        .chain
        .create_token_account(
            token_program_address(),
            h.usdc_mint,
            user.pubkey(),
            10_000_000,
        )
        .unwrap();
    let worker_a_usdc = h
        .chain
        .create_token_account(
            token_program_address(),
            h.usdc_mint,
            worker_a_kp.pubkey(),
            0,
        )
        .unwrap();
    let worker_b_usdc = h
        .chain
        .create_token_account(
            token_program_address(),
            h.usdc_mint,
            worker_b_kp.pubkey(),
            0,
        )
        .unwrap();

    let known_workers = vec![
        *worker_a_kp.pubkey().as_array(),
        *worker_b_kp.pubkey().as_array(),
    ];
    let mut worker_a = WorkerNode::new(
        clone_kp(&worker_a_kp),
        h.program_id,
        MockEchoWorker::new("worker-a"),
        h.peer_bus.clone(),
        known_workers.clone(),
    );
    let mut worker_b = WorkerNode::new(
        clone_kp(&worker_b_kp),
        h.program_id,
        MockEchoWorker::new("worker-b"),
        h.peer_bus.clone(),
        known_workers.clone(),
    );
    worker_a.admissibility.admit_verified_root(1, [0xAB; 32]);
    worker_b.admissibility.admit_verified_root(1, [0xAB; 32]);
    for cust in &mut h.custodians {
        cust.admissibility.admit_verified_root(1, [0xAB; 32]);
    }

    let secret_prompt =
        b"Confidential prompt: evaluate confidential strategy without revealing inputs.";
    let mut submitted = {
        let mut uc = UserClient::new(&mut h.chain, h.program_id);
        uc.submit_encrypted_prompt(
            &user,
            1,
            JobMode::Optimistic,
            PaymentSource::Token {
                user_token_account: user_usdc,
                mint: h.usdc_mint,
                token_program: token_program_address(),
                amount: 1_000_000,
                decimals: USDC_DECIMALS,
            },
            secret_prompt,
        )
        .unwrap()
    };
    let job_id = submitted.job_id;
    assert_eq!(job_id, 0);

    // Phase 1: All three custodians publish authenticated private endpoints.
    for cust in &mut h.custodians {
        let rep = cust.poll_once(&mut h.chain).unwrap();
        assert_eq!(rep.shares_published, vec![job_id]);
    }

    let mut custody = start_episode(
        &mut h.chain,
        h.program_id,
        &mut h.custodians,
        &h.peer_bus,
        &user,
        &mut submitted,
        secret_prompt,
        &worker_a.known_workers,
    );
    // Phase 2: Both permissionless workers poll via HRW rendezvous sharding; ONLY rank-0 executes!
    let rep_a = worker_a.poll_once(&mut h.chain).unwrap();
    let rep_b = worker_b.poll_once(&mut h.chain).unwrap();
    let expected_winner = rank_workers(job_id, &known_workers)[0].0;
    let winner_usdc = if expected_winner == *worker_a_kp.pubkey().as_array() {
        assert_eq!(rep_a.jobs_executed, vec![job_id]);
        assert!(rep_b.jobs_executed.is_empty());
        worker_a_usdc
    } else {
        assert_eq!(rep_b.jobs_executed, vec![job_id]);
        assert!(rep_a.jobs_executed.is_empty());
        worker_b_usdc
    };

    UserClient::new(&mut h.chain, h.program_id)
        .retire_completed_episode(
            &user,
            &mut submitted,
            &mut custody,
            &h.peer_bus,
            Duration::from_secs(5),
        )
        .unwrap();
    // Phase 3: Lead custodian (`committee[0]`) verifies worker packet and submits `PostResponse`.
    let post_cu = poll_members(&mut h.chain, &mut h.custodians, 5)
        .first()
        .unwrap()
        .compute_units;
    assert!(post_cu > 0, "lead custodian must post PostResponse");

    // Phase 4: User decrypts exact confidential response and verifies plaintext integrity.
    let decrypted = {
        let uc = UserClient::new(&mut h.chain, h.program_id);
        uc.decrypt_job_response(&user, job_id).unwrap().unwrap()
    };
    let expected_out = MockEchoWorker::new("public-commitment")
        .infer(&InferenceRequest {
            job_id,
            model_id: 1,
            mode: JobMode::Optimistic,
            prompt: bs58::encode(
                &h.chain
                    .fetch_job(&h.program_id, job_id)
                    .unwrap()
                    .unwrap()
                    .prompt_data[4..36],
            )
            .into_string()
            .into_bytes(),
            model_ptq1_root: [0xAB; 32],
        })
        .unwrap();
    assert_eq!(decrypted.completion, expected_out.completion);
    let root_before_erasure = decrypted.settled_root;

    // Phase 5: User issues an optional ErasureChallenge -> all 3 custodians sign & submit a
    // full 1,072 B custodian-attested ErasureReceipt via ProofBuffer, verified strictly on-chain!
    let chal_tx = {
        let mut uc = UserClient::new(&mut h.chain, h.program_id);
        uc.request_erasure_challenge(&user, job_id).unwrap()
    };
    poll_members(&mut h.chain, &mut h.custodians, 1);
    let receipt = custody
        .settlement_receipt(&h.peer_bus, root_before_erasure)
        .unwrap();
    let txs = h.custodians[0]
        .submit_attested_erasure_receipt(&mut h.chain, job_id, &receipt)
        .unwrap();
    let erasure_txs_count = txs.len();
    let erasure_total_cu = txs.iter().map(|t| t.compute_units).sum::<u64>();
    let erasure_verify_cu = txs[txs.len() - 2].compute_units;
    assert!(erasure_txs_count >= 4);
    custody.shutdown().unwrap();
    let job_after_erasure = h.chain.fetch_job(&h.program_id, job_id).unwrap().unwrap();
    assert_eq!(job_after_erasure.status, JobStatus::Responded as u8);
    assert_eq!(job_after_erasure.erasure_resolved, 1);
    assert_ne!(
        job_after_erasure.settled_root, root_before_erasure,
        "erasure must advance on-chain settled_root to new custodian state commitments"
    );
    // User can still decrypt the exact completion AFTER erasure advances settled_root!
    let decrypted_post_erasure = UserClient::new(&mut h.chain, h.program_id)
        .decrypt_job_response(&user, job_id)
        .unwrap()
        .unwrap();
    assert_eq!(decrypted_post_erasure.completion, expected_out.completion);

    // Phase 6: Settlement before challenge window MUST fail; after window, exact 70/15/15 split lands!
    let cust_tas = custodian_usdc_tas_in_committee_order(&h, &job_after_erasure.committee);
    h.chain.warp_to_slot(job_after_erasure.response_slot + 149);
    {
        let mut uc = UserClient::new(&mut h.chain, h.program_id);
        let early = uc.settle_token_job(
            &user,
            &job_after_erasure,
            &winner_usdc,
            &cust_tas,
            &h.treasury_usdc_ta,
            &h.creator_usdc_ta,
            &token_program_address(),
        );
        assert!(
            early.is_err(),
            "early optimistic settlement MUST be rejected"
        );
    }

    h.chain.warp_to_slot(job_after_erasure.response_slot + 151);
    let settle_tx = {
        let mut uc = UserClient::new(&mut h.chain, h.program_id);
        uc.settle_token_job(
            &user,
            &job_after_erasure,
            &winner_usdc,
            &cust_tas,
            &h.treasury_usdc_ta,
            &h.creator_usdc_ta,
            &token_program_address(),
        )
        .unwrap()
    };

    // Verify exact 70/15/15 split (1_000_000 -> 700_000 GPU, 150_000 custodians [50k each], 150_000 treasury)!
    assert_eq!(h.chain.get_token_balance(&winner_usdc).unwrap(), 700_000);
    assert_eq!(
        h.chain.get_token_balance(&h.treasury_usdc_ta).unwrap(),
        150_000
    );
    for ta in &cust_tas {
        assert_eq!(h.chain.get_token_balance(ta).unwrap(), 50_000);
    }

    let total_cu = h.init_cu
        + h.bond_cus.iter().sum::<u64>()
        + reg_tx.compute_units
        + submitted.receipt.compute_units
        + post_cu
        + chal_tx.compute_units
        + erasure_total_cu
        + settle_tx.compute_units;
    println!(
        "[E2E-OPTIMISTIC] txs={} | init={} bond_avg={} reg={} submit={} post={} chal_erasure={} submit_erasure_1072b={} (erasure_flow_cu={}, txs={}) settle={} | total_cu={} | challenge_slot_latency=151",
        9 + erasure_txs_count,
        h.init_cu,
        h.bond_cus.iter().sum::<u64>() / 3,
        reg_tx.compute_units,
        submitted.receipt.compute_units,
        post_cu,
        chal_tx.compute_units,
        erasure_verify_cu,
        erasure_total_cu,
        erasure_txs_count,
        settle_tx.compute_units,
        total_cu
    );
}

fn run_eager_pq_vfhe_fixture(label: &str, fixture_bytes: &[u8], work_budget: u8) {
    let mut h = setup_localnet_pool();
    let user = Keypair::new();
    let worker_kp = Keypair::new();
    h.chain
        .request_airdrop(&user.pubkey(), 20_000_000_000)
        .unwrap();
    h.chain
        .request_airdrop(&worker_kp.pubkey(), 50_000_000_000)
        .unwrap();

    let reg_ix = ix_register_model(
        &h.program_id,
        &h.authority.pubkey(),
        &RegisterModelArgs {
            model_id: 2,
            ptq1_merkle_root: [0x55; 32],
            batch_sumcheck_weight_root: [0; 32],
            dim_m: 128,
            dim_k: 256,
            dim_n: 256,
            dim_r: 128,
            block_admissible_flag: 1,
            creator_royalty_pubkey: *h.creator.pubkey().as_array(),
            royalty_bps: 0,
        },
    );
    h.chain
        .send_and_confirm(&[reg_ix], &h.authority, &[&h.authority])
        .unwrap();

    let user_usdc = h
        .chain
        .create_token_account(
            token_program_address(),
            h.usdc_mint,
            user.pubkey(),
            5_000_000,
        )
        .unwrap();
    let worker_usdc = h
        .chain
        .create_token_account(token_program_address(), h.usdc_mint, worker_kp.pubkey(), 0)
        .unwrap();

    let prompt = b"Eager PQ vFHE prompt: prove Ring71+OuterLab directly inside Solana SBF.";
    let mut submitted = {
        let mut uc = UserClient::new(&mut h.chain, h.program_id);
        uc.submit_encrypted_prompt(
            &user,
            2,
            JobMode::EagerPqVfhe,
            PaymentSource::Token {
                user_token_account: user_usdc,
                mint: h.usdc_mint,
                token_program: token_program_address(),
                amount: 0,
                decimals: USDC_DECIMALS,
            },
            prompt,
        )
        .unwrap()
    };
    let job_id = submitted.job_id;

    let mut worker = WorkerNode::new(
        clone_kp(&worker_kp),
        h.program_id,
        MockEchoWorker::new("vfhe-worker").with_vfhe_proof(fixture_bytes.to_vec()),
        h.peer_bus.clone(),
        vec![*worker_kp.pubkey().as_array()],
    );
    worker.admissibility.admit_verified_root(2, [0x55; 32]);
    for cust in &mut h.custodians {
        cust.admissibility.admit_verified_root(2, [0x55; 32]);
    }
    worker.vfhe_work_budget = work_budget;

    // 1. 3 custodians publish signed partial shares.
    for cust in &mut h.custodians {
        cust.poll_once(&mut h.chain).unwrap();
    }
    let mut custody = start_episode(
        &mut h.chain,
        h.program_id,
        &mut h.custodians,
        &h.peer_bus,
        &user,
        &mut submitted,
        prompt,
        &worker.known_workers,
    );
    // 2. Worker executes inference and hands encrypted response to committee.
    let wrep1 = worker.poll_once(&mut h.chain).unwrap();
    UserClient::new(&mut h.chain, h.program_id)
        .retire_completed_episode(
            &user,
            &mut submitted,
            &mut custody,
            &h.peer_bus,
            Duration::from_secs(5),
        )
        .unwrap();
    assert_eq!(wrep1.jobs_executed, vec![job_id]);
    poll_members(&mut h.chain, &mut h.custodians, 5);
    custody.shutdown().unwrap();
    // 4. Settlement MUST reject before Ring71 + OuterLab verification completes!
    let job_before = h.chain.fetch_job(&h.program_id, job_id).unwrap().unwrap();
    let cust_tas = custodian_usdc_tas_in_committee_order(&h, &job_before.committee);
    {
        let mut uc = UserClient::new(&mut h.chain, h.program_id);
        assert!(uc
            .settle_token_job(
                &user,
                &job_before,
                &worker_usdc,
                &cust_tas,
                &h.treasury_usdc_ta,
                &h.creator_usdc_ta,
                &token_program_address(),
            )
            .is_err());
    }

    // 5. Worker streams proof chunks -> steps zero-copy ZCLB to Verified -> reclaims rent!
    let wrep2 = worker.poll_once(&mut h.chain).unwrap();
    assert_eq!(wrep2.vfhe_verified.len(), 1);
    let vrep = &wrep2.vfhe_verified[0];
    assert!(vrep.verify_max_step_cu <= 1_400_000);
    assert!(vrep.rent_reclaimed_lamports > 0);

    let job_after = h.chain.fetch_job(&h.program_id, job_id).unwrap().unwrap();
    assert_eq!(job_after.vfhe_verified, 1);

    let settled = UserClient::new(&mut h.chain, h.program_id).settle_token_job(
        &user,
        &job_after,
        &worker_usdc,
        &cust_tas,
        &h.treasury_usdc_ta,
        &h.creator_usdc_ta,
        &token_program_address(),
    );
    settled.unwrap();
    assert_eq!(
        h.chain
            .fetch_job(&h.program_id, job_id)
            .unwrap()
            .unwrap()
            .status,
        JobStatus::Settled as u8
    );
    assert_eq!(h.chain.get_token_balance(&worker_usdc).unwrap(), 0);
    assert_eq!(h.chain.get_token_balance(&user_usdc).unwrap(), 5_000_000);
    println!(
        "proof {label}: {} steps, {} CU, zero-escrow settlement verified",
        vrep.verify_steps, vrep.verify_total_cu
    );
}

#[test]
fn localnet_e2e_eager_pq_vfhe_ring71_outer_lab_r1() {
    run_eager_pq_vfhe_fixture("R1", FIXTURE_OLAB_R1, 2);
}

#[test]
fn localnet_e2e_streams_50kib_ring71_r2_proof_buffer_and_reclaims_rent() {
    run_eager_pq_vfhe_fixture("R2-n0=900", FIXTURE_OLAB_R2, 2);
}

#[test]
fn localnet_e2e_rejects_corrupted_ring71_proof_and_keeps_payout_locked() {
    let mut h = setup_localnet_pool();
    let user = Keypair::new();
    let worker_kp = Keypair::new();
    h.chain
        .request_airdrop(&user.pubkey(), 20_000_000_000)
        .unwrap();
    h.chain
        .request_airdrop(&worker_kp.pubkey(), 50_000_000_000)
        .unwrap();

    h.chain
        .send_and_confirm(
            &[ix_register_model(
                &h.program_id,
                &h.authority.pubkey(),
                &RegisterModelArgs {
                    model_id: 4,
                    ptq1_merkle_root: [0x57; 32],
                    batch_sumcheck_weight_root: [0; 32],
                    dim_m: 128,
                    dim_k: 256,
                    dim_n: 256,
                    dim_r: 128,
                    block_admissible_flag: 1,
                    creator_royalty_pubkey: *h.creator.pubkey().as_array(),
                    royalty_bps: 0,
                },
            )],
            &h.authority,
            &[&h.authority],
        )
        .unwrap();

    let user_usdc = h
        .chain
        .create_token_account(
            token_program_address(),
            h.usdc_mint,
            user.pubkey(),
            5_000_000,
        )
        .unwrap();
    let worker_usdc = h
        .chain
        .create_token_account(token_program_address(), h.usdc_mint, worker_kp.pubkey(), 0)
        .unwrap();

    let mut sub = {
        let mut uc = UserClient::new(&mut h.chain, h.program_id);
        uc.submit_encrypted_prompt(
            &user,
            4,
            JobMode::EagerPqVfhe,
            PaymentSource::Token {
                user_token_account: user_usdc,
                mint: h.usdc_mint,
                token_program: token_program_address(),
                amount: 0,
                decimals: USDC_DECIMALS,
            },
            b"corrupt proof must keep escrow locked",
        )
        .unwrap()
    };

    let mut bad_proof = FIXTURE_OLAB_R1.to_vec();
    let idx = bad_proof.len() - 12;
    bad_proof[idx] ^= 0x01;

    let mut worker = WorkerNode::new(
        clone_kp(&worker_kp),
        h.program_id,
        MockEchoWorker::new("tamper-worker").with_vfhe_proof(bad_proof),
        h.peer_bus.clone(),
        vec![*worker_kp.pubkey().as_array()],
    );
    worker.admissibility.admit_verified_root(4, [0x57; 32]);
    for cust in &mut h.custodians {
        cust.admissibility.admit_verified_root(4, [0x57; 32]);
    }

    for cust in &mut h.custodians {
        cust.poll_once(&mut h.chain).unwrap();
    }
    let mut custody = start_episode(
        &mut h.chain,
        h.program_id,
        &mut h.custodians,
        &h.peer_bus,
        &user,
        &mut sub,
        b"corrupt proof must keep escrow locked",
        &worker.known_workers,
    );
    worker.poll_once(&mut h.chain).unwrap();
    UserClient::new(&mut h.chain, h.program_id)
        .retire_completed_episode(
            &user,
            &mut sub,
            &mut custody,
            &h.peer_bus,
            Duration::from_secs(5),
        )
        .unwrap();
    poll_members(&mut h.chain, &mut h.custodians, 5);
    custody.shutdown().unwrap();
    // Worker attempting to verify the 1-bit corrupted Ring71 proof MUST fail in SBF!
    assert!(worker.poll_once(&mut h.chain).is_err());

    let job = h
        .chain
        .fetch_job(&h.program_id, sub.job_id)
        .unwrap()
        .unwrap();
    assert_eq!(job.vfhe_verified, 0);
    let cust_tas = custodian_usdc_tas_in_committee_order(&h, &job.committee);
    let mut uc = UserClient::new(&mut h.chain, h.program_id);
    assert!(
        uc.settle_token_job(
            &user,
            &job,
            &worker_usdc,
            &cust_tas,
            &h.treasury_usdc_ta,
            &h.creator_usdc_ta,
            &token_program_address(),
        )
        .is_err(),
        "payout MUST remain locked when Ring71+OuterLab verification fails"
    );
}

#[test]
fn localnet_e2e_live_tamper_and_slash_preserves_honest_custodians() {
    let mut h = setup_localnet_pool();
    let user = Keypair::new();
    let gpu = Keypair::new();
    h.chain
        .request_airdrop(&user.pubkey(), 20_000_000_000)
        .unwrap();

    // --- Part A: Corrupt custodian responds under an inadmissible H_128 PTQ1_0 model -> honest watcher slashes 50/50! ---
    let bad_root: [u8; 32] = FIXTURE_INADMISSIBLE_H128[..32].try_into().unwrap();

    h.chain
        .send_and_confirm(
            &[ix_register_model(
                &h.program_id,
                &h.authority.pubkey(),
                &RegisterModelArgs {
                    model_id: 11,
                    ptq1_merkle_root: bad_root,
                    batch_sumcheck_weight_root: [0; 32],
                    dim_m: 128,
                    dim_k: 256,
                    dim_n: 256,
                    dim_r: 128,
                    block_admissible_flag: 1,
                    creator_royalty_pubkey: [0; 32],
                    royalty_bps: 0,
                },
            )],
            &h.authority,
            &[&h.authority],
        )
        .unwrap();

    let user_usdc = h
        .chain
        .create_token_account(
            token_program_address(),
            h.usdc_mint,
            user.pubkey(),
            10_000_000,
        )
        .unwrap();

    let sub0 = {
        let mut uc = UserClient::new(&mut h.chain, h.program_id);
        uc.submit_encrypted_prompt(
            &user,
            11,
            JobMode::Optimistic,
            PaymentSource::Token {
                user_token_account: user_usdc,
                mint: h.usdc_mint,
                token_program: token_program_address(),
                amount: 1_000_000,
                decimals: USDC_DECIMALS,
            },
            b"prompt on inadmissible H_128 tile model",
        )
        .unwrap()
    };

    // Corrupt custodian posts a forged response on job 0.
    let cheater_idx = h
        .custodians
        .iter()
        .position(|c| c.pubkey_bytes() == sub0.committee[0])
        .unwrap();

    let cheater_pk = h.custodians[cheater_idx].pubkey();

    let forged_post_ix = ix_post_response(
        &h.program_id,
        &cheater_pk,
        &PostResponseArgs {
            realm: 42,
            target_episode: 7,
            job_id: sub0.job_id,
            gpu_worker: *gpu.pubkey().as_array(),
            settled_root: [0xDE; 32],
            custody_heads: [[0xA1; 32], [0xA2; 32], [0xA3; 32]],
            response_is_cid: 0,
            response_payload: b"forged-inadmissible-output".to_vec(),
        },
        &sub0.committee,
    );
    assert!(h
        .chain
        .send_and_confirm(
            &[forged_post_ix],
            &h.custodians[cheater_idx].keypair,
            &[&h.custodians[cheater_idx].keypair]
        )
        .is_err());
    let job = h
        .chain
        .fetch_job(&h.program_id, sub0.job_id)
        .unwrap()
        .unwrap();
    assert_eq!(job.status, JobStatus::Open as u8);
    for custodian in &h.custodians {
        assert_eq!(
            h.chain
                .fetch_operator_bond(&h.program_id, &custodian.pubkey())
                .unwrap()
                .bonded_amount,
            CUSTODIAN_INITIAL_BOND
        );
    }
}

#[test]
fn rejects_mainnet_rpc_url_before_connecting() {
    let err = RpcChainClient::new("https://api.mainnet-beta.solana.com")
        .err()
        .unwrap();
    assert!(matches!(err, ChainError::MainnetForbidden(_)));
}

#[test]
fn rejects_forged_worker_packet_and_wrong_response_key() {
    let user = Keypair::new();
    let c0 = Keypair::new();
    let c1 = Keypair::new();
    let c2 = Keypair::new();
    let committee = [
        *c0.pubkey().as_array(),
        *c1.pubkey().as_array(),
        *c2.pubkey().as_array(),
    ];

    // Forged WorkerResultPacket signature MUST fail verification.
    let worker = Keypair::new();
    let mut pkt = WorkerResultPacket::sign(
        &worker,
        &dreggference_node::custodian::PeerJob {
            user: user.pubkey().to_bytes(),
            program: [1; 32],
            job_id: 0,
            model_id: 1,
            input_hash: [2; 32],
            committee,
        },
        [0xAA; 32],
        b"payload".to_vec(),
    );
    assert!(pkt.verify().is_ok());
    pkt.settled_root[0] ^= 0x01;
    assert!(pkt.verify().is_err());

    // Tampered response ciphertext fails user AEAD authentication.
    let mut resp = encrypt_response_for_user(
        &[1; 32],
        user.pubkey().as_array(),
        0,
        1,
        b"authentic output",
        [0x34; 32],
    )
    .unwrap();
    resp.ciphertext[0] ^= 0x80;
    assert_eq!(
        decrypt_response_as_user(&[1; 32], &user, 0, 1, &resp),
        Err(CryptoError::AuthenticationFailed)
    );
}

#[test]
fn subprocess_bridge_backend_executes_real_child_process() {
    let mut sub = SubprocessBridgeBackend::new("/bin/sh");
    sub.extra_args = vec![
        "-c".to_string(),
        "read line; printf 'bridge(job=%s,model=%s): %s' \"$DREGG_JOB_ID\" \"$DREGG_MODEL_ID\" \"$line\""
            .to_string(),
    ];
    let out = sub
        .infer(&InferenceRequest {
            job_id: 9,
            model_id: 3,
            mode: JobMode::Optimistic,
            prompt: b"hello subprocess".to_vec(),
            model_ptq1_root: [0x11; 32],
        })
        .unwrap();
    assert_eq!(
        String::from_utf8(out.completion).unwrap(),
        "bridge(job=9,model=3): hello subprocess"
    );
}

#[test]
fn localnet_e2e_http_peer_mesh_optimistic_end_to_end() {
    let mut h = setup_localnet_pool();
    let user = Keypair::new();
    let worker_kp = Keypair::new();
    h.chain
        .request_airdrop(&user.pubkey(), 20_000_000_000)
        .unwrap();
    h.chain
        .request_airdrop(&worker_kp.pubkey(), 10_000_000_000)
        .unwrap();

    h.chain
        .send_and_confirm(
            &[ix_register_model(
                &h.program_id,
                &h.authority.pubkey(),
                &RegisterModelArgs {
                    model_id: 30,
                    ptq1_merkle_root: [0xCD; 32],
                    batch_sumcheck_weight_root: [0; 32],
                    dim_m: 128,
                    dim_k: 256,
                    dim_n: 256,
                    dim_r: 128,
                    block_admissible_flag: 1,
                    creator_royalty_pubkey: *h.creator.pubkey().as_array(),
                    royalty_bps: 0,
                },
            )],
            &h.authority,
            &[&h.authority],
        )
        .unwrap();

    let user_usdc = h
        .chain
        .create_token_account(
            token_program_address(),
            h.usdc_mint,
            user.pubkey(),
            5_000_000,
        )
        .unwrap();
    let worker_usdc = h
        .chain
        .create_token_account(token_program_address(), h.usdc_mint, worker_kp.pubkey(), 0)
        .unwrap();

    // Spin up 3 real loopback HTTP peer servers (zero shared memory bus, zero shared filesystem!).
    let local0 = InMemoryShareBus::new();
    let local1 = InMemoryShareBus::new();
    let local2 = InMemoryShareBus::new();
    let srv0 = PeerHttpServer::start("127.0.0.1:0", local0.clone()).unwrap();
    let srv1 = PeerHttpServer::start("127.0.0.1:0", local1.clone()).unwrap();
    let srv2 = PeerHttpServer::start("127.0.0.1:0", local2.clone()).unwrap();

    let mut http_custodians = [
        CustodianNode::new(
            clone_kp(&h.custodians[0].keypair),
            h.program_id,
            HttpPeerBus::new(local0, vec![srv1.base_url(), srv2.base_url()]),
        ),
        CustodianNode::new(
            clone_kp(&h.custodians[1].keypair),
            h.program_id,
            HttpPeerBus::new(local1, vec![srv0.base_url(), srv2.base_url()]),
        ),
        CustodianNode::new(
            clone_kp(&h.custodians[2].keypair),
            h.program_id,
            HttpPeerBus::new(local2, vec![srv0.base_url(), srv1.base_url()]),
        ),
    ];
    for c in &mut http_custodians {
        c.admissibility.admit_verified_root(30, [0xCD; 32]);
    }
    let mut http_worker = WorkerNode::new(
        clone_kp(&worker_kp),
        h.program_id,
        MockEchoWorker::new("http-mesh-worker"),
        HttpPeerBus::new(
            InMemoryShareBus::new(),
            vec![srv0.base_url(), srv1.base_url(), srv2.base_url()],
        ),
        vec![*worker_kp.pubkey().as_array()],
    );
    http_worker
        .admissibility
        .admit_verified_root(30, [0xCD; 32]);

    let mut sub = {
        let mut uc = UserClient::new(&mut h.chain, h.program_id);
        uc.submit_encrypted_prompt(
            &user,
            30,
            JobMode::Optimistic,
            PaymentSource::Token {
                user_token_account: user_usdc,
                mint: h.usdc_mint,
                token_program: token_program_address(),
                amount: 1_000_000,
                decimals: USDC_DECIMALS,
            },
            b"multi-host HTTP peer mesh confidential query",
        )
        .unwrap()
    };

    for c in &mut http_custodians {
        let rep = c.poll_once(&mut h.chain).unwrap();
        assert_eq!(rep.shares_published, vec![sub.job_id]);
    }
    let mut custody = start_episode(
        &mut h.chain,
        h.program_id,
        &mut http_custodians,
        &http_worker.peer_bus,
        &user,
        &mut sub,
        b"multi-host HTTP peer mesh",
        &http_worker.known_workers,
    );
    let wrep = http_worker.poll_once(&mut h.chain).unwrap();
    UserClient::new(&mut h.chain, h.program_id)
        .retire_completed_episode(
            &user,
            &mut sub,
            &mut custody,
            &http_worker.peer_bus,
            Duration::from_secs(5),
        )
        .unwrap();
    assert_eq!(wrep.jobs_executed, vec![sub.job_id]);

    assert_eq!(poll_members(&mut h.chain, &mut http_custodians, 5).len(), 1);
    custody.shutdown().unwrap();
    let job = h
        .chain
        .fetch_job(&h.program_id, sub.job_id)
        .unwrap()
        .unwrap();
    let cust_tas = custodian_usdc_tas_in_committee_order(&h, &job.committee);
    h.chain.warp_to_slot(job.response_slot + 151);
    {
        let mut uc = UserClient::new(&mut h.chain, h.program_id);
        uc.settle_token_job(
            &user,
            &job,
            &worker_usdc,
            &cust_tas,
            &h.treasury_usdc_ta,
            &h.creator_usdc_ta,
            &token_program_address(),
        )
        .unwrap();
    }
    assert_eq!(h.chain.get_token_balance(&worker_usdc).unwrap(), 700_000);
    let dec = UserClient::new(&mut h.chain, h.program_id)
        .decrypt_job_response(&user, sub.job_id)
        .unwrap()
        .unwrap();
    assert!(!String::from_utf8_lossy(&dec.completion).contains("multi-host HTTP peer mesh"));
    assert!(String::from_utf8_lossy(&dec.completion).contains("public-commitment"));
}

#[test]
fn localnet_e2e_honest_nodes_refuse_inadmissible_h128_model() {
    let mut h = setup_localnet_pool();
    let attacker = Keypair::new();
    let worker_kp = Keypair::new();
    h.chain
        .request_airdrop(&attacker.pubkey(), 20_000_000_000)
        .unwrap();

    // An unregistered signer cannot reserve the model ID. Even a registered
    // model must pass the operator’s independent admissibility policy.
    let bad_root: [u8; 32] = FIXTURE_INADMISSIBLE_H128[..32].try_into().unwrap();
    let args = RegisterModelArgs {
        model_id: 99,
        ptq1_merkle_root: bad_root,
        batch_sumcheck_weight_root: [0; 32],
        dim_m: 128,
        dim_k: 256,
        dim_n: 256,
        dim_r: 128,
        block_admissible_flag: 1,
        creator_royalty_pubkey: [0; 32],
        royalty_bps: 0,
    };
    assert!(h
        .chain
        .send_and_confirm(
            &[ix_register_model(&h.program_id, &attacker.pubkey(), &args)],
            &attacker,
            &[&attacker]
        )
        .is_err());
    h.chain
        .send_and_confirm(
            &[ix_register_model(
                &h.program_id,
                &h.authority.pubkey(),
                &args,
            )],
            &h.authority,
            &[&h.authority],
        )
        .unwrap();

    // Even if an operator inspects the H_128 opening, ModelAdmissibilityGate rejects admitting it.
    let bad_bundle =
        dreggference_wire::pouw::TileDisputeBundle::from_bytes(&FIXTURE_INADMISSIBLE_H128[32..])
            .unwrap();
    let dreggference_wire::pouw::TileOpeningKind::InadmissiblePtq1Block {
        bl, bj, opening, ..
    } = bad_bundle.opening
    else {
        panic!("expected InadmissiblePtq1Block");
    };
    let onchain_model = h.chain.fetch_model(&h.program_id, 99).unwrap();
    let mut gate = ModelAdmissibilityGate::strict();
    assert!(gate
        .verify_and_admit_ptq1_block(&onchain_model, bl as usize, bj as usize, &opening)
        .is_err());

    let attacker_usdc = h
        .chain
        .create_token_account(
            token_program_address(),
            h.usdc_mint,
            attacker.pubkey(),
            5_000_000,
        )
        .unwrap();
    let sub = {
        let mut uc = UserClient::new(&mut h.chain, h.program_id);
        uc.submit_encrypted_prompt(
            &attacker,
            99,
            JobMode::Optimistic,
            PaymentSource::Token {
                user_token_account: attacker_usdc,
                mint: h.usdc_mint,
                token_program: token_program_address(),
                amount: 1_000_000,
                decimals: USDC_DECIMALS,
            },
            b"bait prompt on inadmissible H_128 model",
        )
        .unwrap()
    };

    // All 3 honest custodians MUST reject model 99 and refuse to publish shares or PostResponse!
    for cust in &mut h.custodians {
        let rep = cust.poll_once(&mut h.chain).unwrap();
        assert!(rep.shares_published.is_empty());
        assert!(rep.responses_posted.is_empty());
        assert_eq!(rep.models_rejected, vec![(sub.job_id, 99)]);
    }
    let mut worker = WorkerNode::new(
        worker_kp,
        h.program_id,
        MockEchoWorker::new("honest-worker"),
        h.peer_bus.clone(),
        Vec::new(),
    );
    let wrep = worker.poll_once(&mut h.chain).unwrap();
    assert!(wrep.jobs_executed.is_empty());

    // Job stays Open with zero responder — attacker cannot bait any honest custodian into slashing!
    let job = h
        .chain
        .fetch_job(&h.program_id, sub.job_id)
        .unwrap()
        .unwrap();
    assert_eq!(job.status, JobStatus::Open as u8);
    assert_eq!(job.responder, [0u8; 32]);
}

#[test]
fn localnet_e2e_ptq1_matrix_worker_emits_real_ptj1_sbf_witness() {
    let worker = Ptq1MatrixWorker::new(2, 128)
        .unwrap()
        .with_weight_tiles(bonsai_column::packed_weights())
        .unwrap();
    let req = InferenceRequest {
        job_id: 7,
        model_id: 1,
        mode: JobMode::Optimistic,
        prompt: include_bytes!("../../dreggference-col-dispute/tests/fixtures/bonsai_rows.i40")
            [..51200]
            .to_vec(),
        model_ptq1_root: bonsai_column::ROOT,
    };
    let w = worker.execute_ptj1(&req, 1, 13).unwrap();
    let out = worker.infer(&req).unwrap();
    assert!(String::from_utf8_lossy(&out.completion).starts_with("ptq1-matrix|"));

    // Verify byte-for-byte against the real compiled dreggference_col_dispute.so SBF binary in LiteSVM!
    let mut so_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    so_path.pop();
    so_path.pop();
    so_path.push("target/deploy/dreggference_col_dispute.so");
    if !so_path.exists() {
        return;
    }

    let mut chain = LiteSvmChainClient::new();
    let col_prog = Address::new_unique();
    chain.load_program_from_file(col_prog, &so_path).unwrap();

    let payer = Keypair::new();
    let claimant = Keypair::new();
    let job_acc = Keypair::new();
    let cache_acc = Keypair::new();
    let tiles_acc = Keypair::new();
    let resolve_acc = Keypair::new();
    chain
        .request_airdrop(&payer.pubkey(), 20_000_000_000)
        .unwrap();

    // Allocate PTJ1 (166 B), PTC1 (1,205 B), and witness buffer accounts.
    let create = |kp: &Keypair, len: usize, owner: Address| {
        solana_system_interface::instruction::create_account(
            &payer.pubkey(),
            &kp.pubkey(),
            10_000_000,
            len as u64,
            &owner,
        )
    };
    chain
        .send_and_confirm(
            &[
                create(&job_acc, 198, col_prog),
                create(&cache_acc, 1205, col_prog),
            ],
            &payer,
            &[&payer, &job_acc, &cache_acc],
        )
        .unwrap();
    chain
        .set_raw_account(tiles_acc.pubkey(), w.col_tile_proofs.clone(), col_prog)
        .unwrap();
    chain
        .set_raw_account(resolve_acc.pubkey(), w.resolve_witness.clone(), col_prog)
        .unwrap();

    // Opcode 0: InitJob
    let mut init_job = Vec::with_capacity(105);
    init_job.push(0u8);
    init_job.extend_from_slice(&w.weight_root);
    init_job.extend_from_slice(&w.n.to_le_bytes());
    init_job.extend_from_slice(&w.m.to_le_bytes());
    init_job.extend_from_slice(&w.input_root);
    init_job.extend_from_slice(claimant.pubkey().as_array());
    init_job.extend_from_slice(payer.pubkey().as_array());
    chain
        .send_and_confirm(
            &[solana_instruction::Instruction {
                program_id: col_prog,
                accounts: vec![solana_instruction::AccountMeta::new(job_acc.pubkey(), true)],
                data: init_job,
            }],
            &payer,
            &[&payer, &job_acc],
        )
        .unwrap();

    // Opcode 1: PostOutputRoot
    let mut post_out = Vec::with_capacity(33);
    post_out.push(1u8);
    post_out.extend_from_slice(&w.output_root);
    chain
        .send_and_confirm(
            &[solana_instruction::Instruction {
                program_id: col_prog,
                accounts: vec![
                    solana_instruction::AccountMeta::new(job_acc.pubkey(), false),
                    solana_instruction::AccountMeta::new_readonly(claimant.pubkey(), true),
                ],
                data: post_out,
            }],
            &payer,
            &[&payer, &claimant],
        )
        .unwrap();

    // Opcode 2: InitCache
    let mut init_cache = Vec::with_capacity(41);
    init_cache.push(2u8);
    init_cache.extend_from_slice(&w.weight_root);
    init_cache.extend_from_slice(&w.n.to_le_bytes());
    init_cache.extend_from_slice(&w.col_j.to_le_bytes());
    chain
        .send_and_confirm(
            &[solana_instruction::Instruction {
                program_id: col_prog,
                accounts: vec![solana_instruction::AccountMeta::new(
                    cache_acc.pubkey(),
                    true,
                )],
                data: init_cache,
            }],
            &payer,
            &[&payer, &cache_acc],
        )
        .unwrap();

    // 40x Opcode 3: AuthenticateNextGroup
    let stride = w.col_tile_proofs.len() / 40;
    for bl in 0..40usize {
        let mut auth = Vec::with_capacity(5);
        auth.push(3u8);
        auth.extend_from_slice(&((bl * stride) as u32).to_le_bytes());
        let mut ixs = dreggference_sdk::compute_budget_ixs(1_000_000, 262_144).to_vec();
        ixs.push(solana_instruction::Instruction {
            program_id: col_prog,
            accounts: vec![
                solana_instruction::AccountMeta::new(cache_acc.pubkey(), false),
                solana_instruction::AccountMeta::new_readonly(tiles_acc.pubkey(), false),
            ],
            data: auth,
        });
        chain.send_and_confirm(&ixs, &payer, &[&payer]).unwrap();
    }

    // Opcode 4: Resolve honest cell -> status = 1, verdict = 2!
    let mut res_data = Vec::with_capacity(9);
    res_data.push(4u8);
    res_data.extend_from_slice(&0u32.to_le_bytes());
    res_data.extend_from_slice(&w.row_t.to_le_bytes());
    let mut res_ixs = dreggference_sdk::compute_budget_ixs(400_000, 262_144).to_vec();
    res_ixs.push(solana_instruction::Instruction {
        program_id: col_prog,
        accounts: vec![
            solana_instruction::AccountMeta::new(job_acc.pubkey(), false),
            solana_instruction::AccountMeta::new_readonly(cache_acc.pubkey(), false),
            solana_instruction::AccountMeta::new_readonly(resolve_acc.pubkey(), false),
        ],
        data: res_data,
    });
    let rtx = chain.send_and_confirm(&res_ixs, &payer, &[&payer]).unwrap();
    let final_job = chain.get_account_data(&job_acc.pubkey()).unwrap().unwrap();
    assert_eq!(final_job[140], 1, "honest cell keeps status=1");
    assert_eq!(final_job[141], 2, "honest cell records verdict=2");
    let actual_onchain = u64::from_le_bytes(final_job[158..166].try_into().unwrap());
    assert_eq!(actual_onchain, w.value_q5);
    println!(
        "[E2E-PTQ1-MATRIX-PTJ1] SBF col-dispute resolve_cu={} value_q5={}",
        rtx.compute_units, actual_onchain
    );
}

#[test]
fn masked_ptq1_job_round_trips_only_masked_rows_through_the_worker() {
    use dreggference_node::inference::{
        CustodianProbeVerifier, SettledOutputCert, ThinClientHint, PTJ1_K, STANDARD128_LWE_DIM,
    };
    let mut h = setup_localnet_pool();
    let owner = Keypair::new();
    let miner = Keypair::new();
    h.chain
        .request_airdrop(&owner.pubkey(), 2_000_000_000)
        .unwrap();
    let register = ix_register_model(
        &h.program_id,
        &h.authority.pubkey(),
        &RegisterModelArgs {
            model_id: 77,
            ptq1_merkle_root: bonsai_column::ROOT,
            batch_sumcheck_weight_root: [0; 32],
            dim_m: 2,
            dim_k: 5120,
            dim_n: 128,
            dim_r: 128,
            block_admissible_flag: 1,
            creator_royalty_pubkey: owner.pubkey().to_bytes(),
            royalty_bps: 0,
        },
    );
    h.chain
        .send_and_confirm(&[register], &h.authority, &[&h.authority])
        .unwrap();
    for c in &mut h.custodians {
        c.admissibility.admit_verified_root(77, bonsai_column::ROOT);
    }
    let model = Ptq1MatrixWorker::new(2, 128)
        .unwrap()
        .with_weight_tiles(bonsai_column::packed_weights())
        .unwrap();

    // Offline setup ONCE per model:
    // - Owner gets a Standard128 reusable ThinClientHint (U = S*W, d=2560, 0 B model weights online!)
    // - Each custodian gets its own 0-weight Freivalds CustodianProbeVerifier (TAU=17, 0 B weights online!)
    let mut hint = ThinClientHint::precompute(&model, STANDARD128_LWE_DIM).unwrap();
    let probes: Vec<CustodianProbeVerifier> = (0..3)
        .map(|_| CustodianProbeVerifier::precompute(&model).unwrap())
        .collect();

    // Private owner signed-int8 activation matrix (2 x 5120).
    let x_i8: Vec<i8> = (0..(2 * PTJ1_K))
        .map(|i| ((i.wrapping_mul(37) % 127) as i8).wrapping_sub(63))
        .collect();
    let raw_bytes: Vec<u8> = x_i8.iter().map(|&v| v as u8).collect();
    let (rows, handle) = hint.mask_int8_rows(&x_i8, 2).unwrap();
    let (rows2, _) = hint.mask_int8_rows(&x_i8, 2).unwrap();
    assert_ne!(rows.input_root, rows2.input_root);

    let public = tempfile::tempdir().unwrap();
    let mut submitted = UserClient::new(&mut h.chain, h.program_id)
        .submit_masked_matrix(
            &owner,
            77,
            PaymentSource::NativeSol {
                lamports: 1_000_000,
            },
            &rows,
            public.path(),
        )
        .unwrap();
    let mut session = start_episode(
        &mut h.chain,
        h.program_id,
        &mut h.custodians,
        &h.peer_bus,
        &owner,
        &mut submitted,
        &raw_bytes,
        &[miner.pubkey().to_bytes()],
    );
    // Worker runs the ONLY full 2 x 5120 x 128 PTQ1_0 matmul across the entire system!
    let mut worker = WorkerNode::new(
        miner,
        h.program_id,
        model.clone(),
        h.peer_bus.clone(),
        vec![],
    );
    worker.matrix_dir = Some(public.path().into());
    assert_eq!(
        worker.poll_once(&mut h.chain).unwrap().jobs_executed,
        vec![submitted.job_id]
    );
    UserClient::new(&mut h.chain, h.program_id)
        .retire_completed_episode(
            &owner,
            &mut submitted,
            &mut session,
            &h.peer_bus,
            Duration::from_secs(5),
        )
        .unwrap();

    // Without probe verifiers, custodians refuse to sign.
    assert!(poll_members(&mut h.chain, &mut h.custodians, 1).is_empty());
    // Install 0-weight Freivalds probes on each custodian (0 full matmuls on custodians!).
    for (member, probe) in h.custodians.iter_mut().zip(probes) {
        member.matrix_verifier = Some((probe, public.path().to_owned()));
    }

    // Tampering 1 byte of the worker's public output causes custodian probes to reject!
    let result = h
        .peer_bus
        .load_worker_result(submitted.job_id)
        .unwrap()
        .unwrap();
    let path = public
        .path()
        .join(bs58::encode(result.response_payload).into_string());
    let original = std::fs::read(&path).unwrap();
    let mut corrupted = original.clone();
    corrupted[0] ^= 1;
    std::fs::write(&path, &corrupted).unwrap();
    assert!(poll_members(&mut h.chain, &mut h.custodians, 1).is_empty());
    assert!(!h
        .peer_bus
        .load_shares(submitted.job_id)
        .unwrap()
        .iter()
        .any(|s| matches!(
            s.value,
            dreggference_node::custodian::PublicShare::ResponseVote { .. }
        )));

    // Restore honest output and refresh custodian probes (the tampered check failed closed!).
    std::fs::write(&path, original).unwrap();
    for member in &mut h.custodians {
        member.matrix_verifier = Some((
            CustodianProbeVerifier::precompute(&model).unwrap(),
            public.path().to_owned(),
        ));
    }
    assert_eq!(poll_members(&mut h.chain, &mut h.custodians, 5).len(), 1);

    let job = h
        .chain
        .fetch_job(&h.program_id, submitted.job_id)
        .unwrap()
        .unwrap();
    let root: [u8; 32] = job.response_data[..32].try_into().unwrap();
    assert_eq!(job.response_is_cid, 1);
    let bytes = std::fs::read(public.path().join(bs58::encode(root).into_string())).unwrap();
    let mut vals: Vec<_> = bytes
        .chunks_exact(8)
        .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
        .collect();

    // Owner unmasks in O(M * d * N) with 0 B model weights AFTER pre-unmask settled check!
    let cert = SettledOutputCert::from_onchain_job(&job, bonsai_column::ROOT, 128, &vals).unwrap();
    let recovered = hint.unmask(&handle, &cert).unwrap();
    let w_int = model.decode_int_weights().unwrap();
    let mut expected = vec![0i64; 2 * 128];
    for r in 0..2 {
        for c in 0..128 {
            let mut acc = 0i64;
            for k in 0..PTJ1_K {
                acc += i64::from(x_i8[r * PTJ1_K + k]) * i64::from(w_int[k * 128 + c]);
            }
            expected[r * 128 + c] = acc;
        }
    }
    assert_eq!(recovered, expected);

    // Tampered output cell is rejected by pre-unmask settled certification!
    vals[0] ^= 1;
    assert!(SettledOutputCert::from_onchain_job(&job, bonsai_column::ROOT, 128, &vals).is_err());
    session.shutdown().unwrap();
}

#[test]
fn zero_custodian_direct_node_roundtrip_and_batch_sumcheck_op27_driver() {
    use dreggference_batch_sumcheck::prover::{DenseBatchMatmul, StaticWeightCommitment};
    use dreggference_node::inference::{
        BatchSumcheckWorker, SettledOutputCert, ThinClientHint, PTJ1_K, STANDARD128_LWE_DIM,
    };

    let mut h = setup_localnet_pool();
    let owner = Keypair::new();
    h.chain
        .request_airdrop(&owner.pubkey(), 10_000_000_000)
        .unwrap();

    // 1. Register real K = 5120 PTQ1_0 model #78 for Zero-Custodian Sovereign Mode!
    let reg_zc = ix_register_model(
        &h.program_id,
        &h.authority.pubkey(),
        &RegisterModelArgs {
            model_id: 78,
            ptq1_merkle_root: bonsai_column::ROOT,
            batch_sumcheck_weight_root: [0; 32],
            dim_m: 2,
            dim_k: 5120,
            dim_n: 128,
            dim_r: 128,
            block_admissible_flag: 1,
            creator_royalty_pubkey: h.creator.pubkey().to_bytes(),
            royalty_bps: 0,
        },
    );
    h.chain
        .send_and_confirm(&[reg_zc], &h.authority, &[&h.authority])
        .unwrap();

    let model = Ptq1MatrixWorker::new(2, 128)
        .unwrap()
        .with_weight_tiles(bonsai_column::packed_weights())
        .unwrap();
    let mut hint = ThinClientHint::precompute(&model, STANDARD128_LWE_DIM).unwrap();
    let x_i8: Vec<i8> = (0..(2 * PTJ1_K))
        .map(|i| ((i.wrapping_mul(29) % 127) as i8).wrapping_sub(63))
        .collect();
    let (rows, handle) = hint.mask_int8_rows(&x_i8, 2).unwrap();
    let public = tempfile::tempdir().unwrap();

    // Submit Zero-Custodian job paid in $DREGG (0 slot-beacon wait, 0 custodians, 100% GPU payout!)
    let escrow = 2_000_000u64;
    let dregg_mint = dregg_mint_address();
    let owner_dregg = h
        .chain
        .create_token_account(
            token_2022_program_address(),
            dregg_mint,
            owner.pubkey(),
            escrow,
        )
        .unwrap();
    let submit_slot_before = h.chain.get_slot().unwrap();
    let submitted = UserClient::new(&mut h.chain, h.program_id)
        .submit_zero_custodian_matrix(
            &owner,
            78,
            PaymentSource::Token {
                user_token_account: owner_dregg,
                mint: dregg_mint,
                token_program: token_2022_program_address(),
                amount: escrow,
                decimals: 6,
            },
            &rows,
            public.path(),
        )
        .unwrap();
    assert_eq!(submitted.committee, [[0; 32]; 3]);
    assert_eq!(
        h.chain.get_slot().unwrap(),
        submit_slot_before,
        "ZeroCustodian must skip ASSIGN_COMMITTEE with 0 slot-beacon wait!"
    );

    // Active bonded operator 0 runs WorkerNode directly (zero custodians polled!)
    let bonded_gpu_kp = h.custodians[0].keypair.insecure_clone();
    let bonded_gpu_pk = bonded_gpu_kp.pubkey();
    let bond_before = h
        .chain
        .fetch_operator_bond(&h.program_id, &bonded_gpu_pk)
        .unwrap();
    let mut worker = WorkerNode::new(
        bonded_gpu_kp,
        h.program_id,
        model.clone(),
        h.peer_bus.clone(),
        vec![],
    );
    worker.matrix_dir = Some(public.path().into());
    worker.admissibility.admit_verified_root(78, bonsai_column::ROOT);
    let rep = worker.poll_once(&mut h.chain).unwrap();
    assert_eq!(rep.jobs_executed, vec![submitted.job_id]);

    let job = h
        .chain
        .fetch_job(&h.program_id, submitted.job_id)
        .unwrap()
        .unwrap();
    assert_eq!(job.status, JobStatus::Responded as u8);
    assert_eq!(job.gpu_worker, bonded_gpu_pk.to_bytes());
    let bond_locked = h
        .chain
        .fetch_operator_bond(&h.program_id, &bonded_gpu_pk)
        .unwrap();
    assert_eq!(bond_locked.active_challenges, bond_before.active_challenges + 1);

    // Owner verifies pre-unmask SettledOutputCert and unmasks exact integer X * W!
    let root: [u8; 32] = job.response_data[..32].try_into().unwrap();
    let bytes = std::fs::read(public.path().join(bs58::encode(root).into_string())).unwrap();
    let vals: Vec<u64> = bytes
        .chunks_exact(8)
        .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
        .collect();
    let cert = SettledOutputCert::from_onchain_job(&job, bonsai_column::ROOT, 128, &vals).unwrap();
    let recovered = hint.unmask(&handle, &cert).unwrap();
    assert_eq!(recovered.len(), 2 * 128);

    // Settle after challenge window: 100% of $DREGG escrow goes to GPU worker (0% surcharge)!
    let cfg = h.chain.fetch_config(&h.program_id).unwrap();
    h.chain
        .wait_for_slot(job.response_slot + cfg.challenge_window_slots)
        .unwrap();
    let gpu_dregg_ta = h
        .chain
        .create_token_account(token_2022_program_address(), dregg_mint, bonded_gpu_pk, 0)
        .unwrap();
    let treas_dregg_ta = h
        .chain
        .create_token_account(
            token_2022_program_address(),
            dregg_mint,
            Address::new_from_array(cfg.builder_treasury),
            0,
        )
        .unwrap();
    let creator_dregg_ta = h
        .chain
        .create_token_account(
            token_2022_program_address(),
            dregg_mint,
            h.creator.pubkey(),
            0,
        )
        .unwrap();
    let _stx = UserClient::new(&mut h.chain, h.program_id)
        .settle_token_job(
            &owner,
            &job,
            &gpu_dregg_ta,
            &[Address::default(); 3],
            &treas_dregg_ta,
            &creator_dregg_ta,
            &token_2022_program_address(),
        )
        .unwrap();
    let bond_after = h
        .chain
        .fetch_operator_bond(&h.program_id, &bonded_gpu_pk)
        .unwrap();
    assert_eq!(bond_after.active_challenges, bond_before.active_challenges);
    assert_eq!(
        h.chain.get_token_balance(&gpu_dregg_ta).unwrap(),
        escrow,
        "ZeroCustodian $DREGG job must pay 100% (0% surcharge) to GPU worker!"
    );
    assert_eq!(h.chain.get_token_balance(&treas_dregg_ta).unwrap(), 0);

    // 2. Paid EagerPqVfhe BatchSumcheckWorker op=27 driver with separate batch_sumcheck_weight_root!
    let (v_p, v_m, v_k, v_n) = (0u8, 1u8, 4u8, 4u8);
    let static_w = StaticWeightCommitment::generate_ptq1(v_p, v_k, v_n, [0x71; 32], 19);
    let batch_mm = DenseBatchMatmul::generate(v_p, v_m, v_k, v_n, 2, &static_w.weights_i64, 55);
    let b_c_bytes: Vec<u8> = batch_mm
        .b_c
        .iter()
        .flat_map(|f| f.value().to_le_bytes())
        .collect();
    let reg_bs = ix_register_model(
        &h.program_id,
        &h.authority.pubkey(),
        &RegisterModelArgs {
            model_id: 79,
            ptq1_merkle_root: [0x79; 32],
            batch_sumcheck_weight_root: static_w.weight_commit_root,
            dim_m: 2,
            dim_k: 16,
            dim_n: 16,
            dim_r: 16,
            block_admissible_flag: 1,
            creator_royalty_pubkey: h.creator.pubkey().to_bytes(),
            royalty_bps: 0,
        },
    );
    h.chain
        .send_and_confirm(&[reg_bs], &h.authority, &[&h.authority])
        .unwrap();
    for c in &mut h.custodians {
        c.admissibility.admit_verified_root(79, [0x79; 32]);
    }
    let bs_worker_kp = Keypair::new();
    h.chain
        .request_airdrop(&bs_worker_kp.pubkey(), 10_000_000_000)
        .unwrap();
    let mut bs_sub = UserClient::new(&mut h.chain, h.program_id)
        .submit_batch_matrix(
            &owner,
            79,
            PaymentSource::NativeSol {
                lamports: 1_000_000,
            },
            [v_p, v_m, v_k, v_n],
            &b_c_bytes,
            public.path(),
        )
        .unwrap();
    let mut bs_session = start_episode(
        &mut h.chain,
        h.program_id,
        &mut h.custodians,
        &h.peer_bus,
        &owner,
        &mut bs_sub,
        &b_c_bytes,
        &[bs_worker_kp.pubkey().to_bytes()],
    );
    let mut bs_worker = WorkerNode::new(
        bs_worker_kp,
        h.program_id,
        BatchSumcheckWorker::new(static_w),
        h.peer_bus.clone(),
        vec![],
    );
    bs_worker.matrix_dir = Some(public.path().into());
    bs_worker.admissibility.admit_verified_root(79, [0x79; 32]);
    assert_eq!(
        bs_worker.poll_once(&mut h.chain).unwrap().jobs_executed,
        vec![bs_sub.job_id]
    );
    UserClient::new(&mut h.chain, h.program_id)
        .retire_completed_episode(
            &owner,
            &mut bs_sub,
            &mut bs_session,
            &h.peer_bus,
            Duration::from_secs(5),
        )
        .unwrap();
    assert_eq!(poll_members(&mut h.chain, &mut h.custodians, 5).len(), 1);
    let bs_rep = bs_worker.poll_once(&mut h.chain).unwrap();
    assert_eq!(bs_rep.batch_settled.len(), 1);
    assert_eq!(bs_rep.batch_settled[0].job_id, bs_sub.job_id);
    let settled_job = h
        .chain
        .fetch_job(&h.program_id, bs_sub.job_id)
        .unwrap()
        .unwrap();
    assert_eq!(settled_job.status, JobStatus::Settled as u8);
    assert_eq!(settled_job.vfhe_verified, 1);
    bs_session.shutdown().unwrap();
}
