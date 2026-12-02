// SPDX-License-Identifier: Apache-2.0 OR MIT
//! End-to-end Agave SBF VM (`LiteSVM`) integration & adversarial test suite driving the REAL
//! compiled `target/deploy/dreggference_program.so` through `UserClient`, 3 independent
//! `CustodianNode` daemons, and HRW-sharded `WorkerNode` daemons across all 3 lifecycles:
//!   1. Optimistic Happy Path (3-of-3 threshold encrypt -> HRW worker -> PostResponse -> ErasureReceipt -> 70/15/15 settle -> exact decrypt)
//!   2. Eager PQ vFHE Path (Ring71 + OuterLab streamed chunks -> multi-tx VerifyRing71Step -> Verified -> instant settle -> rent reclaim)
//!   3. Live Tamper & Slash Path (inadmissible PTQ1_0 H_128 tile fraud + unresponsive/lazy erasure -> 50/50 slash while honest custodians keep 100%)

use std::path::PathBuf;

use dreggference_node::admissibility::ModelAdmissibilityGate;
use dreggference_node::chain::{ChainClient, ChainError, LiteSvmChainClient, RpcChainClient};
use dreggference_node::crypto::{
    combine_custody_shares, decrypt_response_as_user, encrypt_prompt_for_committee,
    encrypt_response_for_user, compute_custody_partial_share, CryptoError,
};
use dreggference_node::custodian::{
    CustodianNode, InMemoryShareBus, WorkerResultPacket,
};
use dreggference_node::erasure_engine::{ErasureFault, ThreeCustodianRealm};
use dreggference_node::hrw::rank_workers;
use dreggference_node::inference::{
    InferenceBackend, InferenceRequest, MockEchoWorker, Ptq1MatrixWorker, SubprocessBridgeBackend,
};
use dreggference_node::peer_net::{HttpPeerBus, PeerHttpServer};
use dreggference_node::user::{PaymentSource, UserClient};
use dreggference_node::worker::WorkerNode;
use dreggference_sdk::{
    build_erasure_receipt_upload_ixs, build_submit_erasure_receipt_precompile_ixs,
    dregg_mint_address, ix_bond_operator, ix_init_config, ix_post_response, ix_register_model,
    ix_slash_erasure_timeout, token_2022_program_address, token_program_address,
};
use dreggference_wire::erasure::settled_commits_root;
use dreggference_wire::protocol::{
    InitConfigArgs, JobMode, JobStatus, PostResponseArgs, RegisterModelArgs,
    DEFAULT_CUSTODIAN_BPS, DEFAULT_GPU_BPS, DEFAULT_SLASH_BPS, DEFAULT_TREASURY_BPS, DREGG_MINT,
};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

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
    dregg_mint: Address,
    usdc_mint: Address,
    treasury_dregg_ta: Address,
    treasury_usdc_ta: Address,
    creator_usdc_ta: Address,
    custodians: Vec<CustodianNode<InMemoryShareBus>>,
    custodian_dregg_tas: Vec<Address>,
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

    let authority = Keypair::new();
    let treasury = Keypair::new();
    let creator = Keypair::new();
    chain.request_airdrop(&authority.pubkey(), 100_000_000_000).unwrap();
    chain.request_airdrop(&treasury.pubkey(), 10_000_000_000).unwrap();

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

    let treasury_dregg_ta = chain
        .create_token_account(token_2022_program_address(), dregg_mint, treasury.pubkey(), 0)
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
    let mut custodian_dregg_tas = Vec::with_capacity(3);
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
        custodian_dregg_tas.push(dregg_ta);
        custodian_usdc_tas.push(usdc_ta);
    }

    LocalnetHarness {
        chain,
        program_id,
        authority,
        creator,
        dregg_mint,
        usdc_mint,
        treasury_dregg_ta,
        treasury_usdc_ta,
        creator_usdc_ta,
        custodians,
        custodian_dregg_tas,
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

#[test]
fn localnet_e2e_optimistic_happy_path_and_erasure_receipt() {
    let mut h = setup_localnet_pool();
    let user = Keypair::new();
    let worker_a_kp = Keypair::new();
    let worker_b_kp = Keypair::new();
    h.chain.request_airdrop(&user.pubkey(), 20_000_000_000).unwrap();
    h.chain.request_airdrop(&worker_a_kp.pubkey(), 10_000_000_000).unwrap();
    h.chain.request_airdrop(&worker_b_kp.pubkey(), 10_000_000_000).unwrap();

    let reg_ix = ix_register_model(
        &h.program_id,
        &h.authority.pubkey(),
        &RegisterModelArgs {
            model_id: 1,
            ptq1_merkle_root: [0xAB; 32],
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
        .create_token_account(token_program_address(), h.usdc_mint, user.pubkey(), 10_000_000)
        .unwrap();
    let worker_a_usdc = h
        .chain
        .create_token_account(token_program_address(), h.usdc_mint, worker_a_kp.pubkey(), 0)
        .unwrap();
    let worker_b_usdc = h
        .chain
        .create_token_account(token_program_address(), h.usdc_mint, worker_b_kp.pubkey(), 0)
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

    let secret_prompt = b"Confidential prompt: evaluate confidential strategy without revealing inputs.";
    let submitted = {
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
            [0x11; 32],
            None,
        )
        .unwrap()
    };
    let job_id = submitted.job_id;
    assert_eq!(job_id, 0);

    // Phase 1: All 3 custodians publish signed partial decryption shares.
    for cust in &mut h.custodians {
        let rep = cust.poll_once(&mut h.chain).unwrap();
        assert_eq!(rep.shares_published, vec![job_id]);
    }

    // Phase 2: Both permissionless workers poll via HRW rendezvous sharding; ONLY rank-0 executes!
    let rep_a = worker_a.poll_once(&mut h.chain).unwrap();
    let rep_b = worker_b.poll_once(&mut h.chain).unwrap();
    let expected_winner = rank_workers(job_id, &known_workers)[0].0;
    let (winner_label, winner_usdc) = if expected_winner == *worker_a_kp.pubkey().as_array() {
        assert_eq!(rep_a.jobs_executed, vec![job_id]);
        assert!(rep_b.jobs_executed.is_empty());
        ("worker-a", worker_a_usdc)
    } else {
        assert_eq!(rep_b.jobs_executed, vec![job_id]);
        assert!(rep_a.jobs_executed.is_empty());
        ("worker-b", worker_b_usdc)
    };

    // Phase 3: Lead custodian (`committee[0]`) verifies worker packet and submits `PostResponse`.
    let mut post_cu = 0u64;
    for cust in &mut h.custodians {
        let rep = cust.poll_once(&mut h.chain).unwrap();
        if let Some((_, tx)) = rep.responses_posted.first() {
            post_cu = tx.compute_units;
        }
    }
    assert!(post_cu > 0, "lead custodian must post PostResponse");

    // Phase 4: User decrypts exact confidential response and verifies plaintext integrity.
    let decrypted = {
        let uc = UserClient::new(&mut h.chain, h.program_id);
        uc.decrypt_job_response(&user, job_id).unwrap().unwrap()
    };
    let expected_out = MockEchoWorker::new(winner_label)
        .infer(&InferenceRequest {
            job_id,
            model_id: 1,
            mode: JobMode::Optimistic,
            prompt: secret_prompt.to_vec(),
            model_ptq1_root: [0xAB; 32],
        })
        .unwrap();
    assert_eq!(decrypted.completion, expected_out.completion);
    let root_before_erasure = decrypted.settled_root;

    // Phase 5: User issues an optional ErasureChallenge -> all 3 custodians sign & submit a
    // full 1,072 B custodian-attested ErasureReceipt via ProofBuffer, verified strictly on-chain!
    let target_op = Address::new_from_array(submitted.committee[0]);
    let chal_tx = {
        let mut uc = UserClient::new(&mut h.chain, h.program_id);
        uc.request_erasure_challenge(&user, job_id, &target_op, 42, job_id)
            .unwrap()
    };
    // All 3 custodians publish their strict Ed25519 erasure attestation shares; once all 3
    // signatures are present, the targeted custodian stages the 1,072 B receipt into ProofBuffer,
    // invokes [Ed25519SigVerify, SubmitErasureReceipt(Instructions sysvar)], and reclaims rent!
    let mut erasure_txs_count = 0usize;
    let mut erasure_verify_cu = 0u64;
    let mut erasure_total_cu = 0u64;
    for _round in 0..2 {
        for cust in &mut h.custodians {
            let rep = cust.poll_once(&mut h.chain).unwrap();
            if let Some((_, txs)) = rep.erasures_answered.first() {
                erasure_txs_count = txs.len();
                erasure_total_cu = txs.iter().map(|t| t.compute_units).sum();
                if txs.len() >= 2 {
                    erasure_verify_cu = txs[txs.len() - 2].compute_units;
                }
            }
        }
    }
    assert!(erasure_txs_count >= 4, "targeted custodian must upload + verify + close 1,072 B attested ErasureReceipt");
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
        assert!(early.is_err(), "early optimistic settlement MUST be rejected");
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
    assert_eq!(h.chain.get_token_balance(&h.treasury_usdc_ta).unwrap(), 150_000);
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
    h.chain.request_airdrop(&user.pubkey(), 20_000_000_000).unwrap();
    h.chain.request_airdrop(&worker_kp.pubkey(), 50_000_000_000).unwrap();

    let reg_ix = ix_register_model(
        &h.program_id,
        &h.authority.pubkey(),
        &RegisterModelArgs {
            model_id: 2,
            ptq1_merkle_root: [0x55; 32],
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
        .create_token_account(token_program_address(), h.usdc_mint, user.pubkey(), 5_000_000)
        .unwrap();
    let worker_usdc = h
        .chain
        .create_token_account(token_program_address(), h.usdc_mint, worker_kp.pubkey(), 0)
        .unwrap();

    let prompt = b"Eager PQ vFHE prompt: prove Ring71+OuterLab directly inside Solana SBF.";
    let submitted = {
        let mut uc = UserClient::new(&mut h.chain, h.program_id);
        uc.submit_encrypted_prompt(
            &user,
            2,
            JobMode::EagerPqVfhe,
            PaymentSource::Token {
                user_token_account: user_usdc,
                mint: h.usdc_mint,
                token_program: token_program_address(),
                amount: 1_000_000,
                decimals: USDC_DECIMALS,
            },
            prompt,
            [0x33; 32],
            None,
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
    // 2. Worker executes inference and hands encrypted response to committee.
    let wrep1 = worker.poll_once(&mut h.chain).unwrap();
    assert_eq!(wrep1.jobs_executed, vec![job_id]);
    // 3. Lead custodian posts PostResponse on-chain.
    for cust in &mut h.custodians {
        cust.poll_once(&mut h.chain).unwrap();
    }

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

    // 5. Worker streams proof chunks -> steps VerifyRing71Step to Verified -> reclaims rent!
    let wrep2 = worker.poll_once(&mut h.chain).unwrap();
    assert_eq!(wrep2.vfhe_verified.len(), 1);
    let vrep = &wrep2.vfhe_verified[0];
    assert!(vrep.verify_max_step_cu <= 1_400_000);
    assert!(vrep.rent_reclaimed_lamports > 0);

    let job_after = h.chain.fetch_job(&h.program_id, job_id).unwrap().unwrap();
    assert_eq!(job_after.vfhe_verified, 1);

    // 6. Payout unlocks IMMEDIATELY with 0 slots of optimistic wait!
    let settle_tx = {
        let mut uc = UserClient::new(&mut h.chain, h.program_id);
        uc.settle_token_job(
            &user,
            &job_after,
            &worker_usdc,
            &cust_tas,
            &h.treasury_usdc_ta,
            &h.creator_usdc_ta,
            &token_program_address(),
        )
        .unwrap()
    };
    assert_eq!(h.chain.get_token_balance(&worker_usdc).unwrap(), 700_000);
    assert_eq!(h.chain.get_token_balance(&h.treasury_usdc_ta).unwrap(), 150_000);
    for ta in &cust_tas {
        assert_eq!(h.chain.get_token_balance(ta).unwrap(), 50_000);
    }

    let decrypted = UserClient::new(&mut h.chain, h.program_id)
        .decrypt_job_response(&user, job_id)
        .unwrap()
        .unwrap();
    assert!(String::from_utf8_lossy(&decrypted.completion).contains("Eager PQ vFHE prompt"));

    println!(
        "[E2E-VFHE-{label}] proof_bytes={} upload_txs={} upload_cu={} verify_steps={} max_step_cu={} verify_total_cu={} close_cu={} settle_cu={} rent_reclaimed={} slot_latency=0",
        vrep.proof_bytes,
        vrep.upload_txs,
        vrep.upload_total_cu,
        vrep.verify_steps,
        vrep.verify_max_step_cu,
        vrep.verify_total_cu,
        vrep.close_cu,
        settle_tx.compute_units,
        vrep.rent_reclaimed_lamports
    );
}

#[test]
fn localnet_e2e_eager_pq_vfhe_ring71_outer_lab_r1() {
    run_eager_pq_vfhe_fixture("R1", FIXTURE_OLAB_R1, 2);
}

#[test]
fn localnet_e2e_streams_50kib_ring71_r2_proof_buffer_and_reclaims_rent() {
    let mut h = setup_localnet_pool();
    let user = Keypair::new();
    let worker_kp = Keypair::new();
    h.chain.request_airdrop(&user.pubkey(), 20_000_000_000).unwrap();
    h.chain.request_airdrop(&worker_kp.pubkey(), 50_000_000_000).unwrap();

    h.chain
        .send_and_confirm(
            &[ix_register_model(
                &h.program_id,
                &h.authority.pubkey(),
                &RegisterModelArgs {
                    model_id: 3,
                    ptq1_merkle_root: [0x56; 32],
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
        .create_token_account(token_program_address(), h.usdc_mint, user.pubkey(), 5_000_000)
        .unwrap();
    let sub = {
        let mut uc = UserClient::new(&mut h.chain, h.program_id);
        uc.submit_encrypted_prompt(
            &user,
            3,
            JobMode::EagerPqVfhe,
            PaymentSource::Token {
                user_token_account: user_usdc,
                mint: h.usdc_mint,
                token_program: token_program_address(),
                amount: 1_000_000,
                decimals: USDC_DECIMALS,
            },
            b"stream 50 KiB Ring71+OuterLab r2 proof buffer test",
            [0x34; 32],
            None,
        )
        .unwrap()
    };

    // Stream the full 50,492 B 2-round Ring71+OuterLab fixture in <= 960 B chunks into SBF ProofBuffer!
    let upload_ixs = dreggference_sdk::build_proof_upload_ixs(
        &h.program_id,
        &worker_kp.pubkey(),
        sub.job_id,
        dreggference_wire::protocol::ProofKind::Ring71OuterLab,
        FIXTURE_OLAB_R2,
    );
    let mut upload_cu = 0u64;
    for ix in &upload_ixs {
        let tx = h
            .chain
            .send_and_confirm(&[ix.clone()], &worker_kp, &[&worker_kp])
            .unwrap();
        upload_cu += tx.compute_units;
    }

    // Read the reassembled 50,492 B proof directly back out of the Solana SBF ProofBuffer PDA
    // and verify bit-exact persistence + full OuterLabVerifyState verification!
    let (buf_pda, _) = dreggference_sdk::proof_buffer_pda(&h.program_id, sub.job_id, &worker_kp.pubkey());
    let raw_acc = h.chain.get_account_data(&buf_pda).unwrap().unwrap();
    let hdr = dreggference_wire::protocol::ProofBufferHeader::unpack(&raw_acc).unwrap();
    assert_eq!(hdr.written_len as usize, FIXTURE_OLAB_R2.len());
    let payload = &raw_acc[dreggference_wire::protocol::ProofBufferHeader::HEADER_LEN
        ..dreggference_wire::protocol::ProofBufferHeader::HEADER_LEN + hdr.total_len as usize];
    assert_eq!(payload, FIXTURE_OLAB_R2);

    let mut st = dreggference_wire::outer_lab::OuterLabVerifyState::init(payload).unwrap();
    while !st.step(payload, 8).unwrap() {}

    // Reclaim 100% of the ~50 KiB ProofBuffer rent lamports cleanly via CloseProofBuffer!
    let bal_before = h.chain.get_lamports(&worker_kp.pubkey()).unwrap();
    let close_tx = h
        .chain
        .send_and_confirm(
            &[dreggference_sdk::ix_close_proof_buffer(
                &h.program_id,
                &worker_kp.pubkey(),
                sub.job_id,
                false,
            )],
            &worker_kp,
            &[&worker_kp],
        )
        .unwrap();
    let bal_after = h.chain.get_lamports(&worker_kp.pubkey()).unwrap();
    assert!(bal_after > bal_before);
    println!(
        "[E2E-VFHE-R2-BUFFER] proof_bytes={} upload_txs={} upload_cu={} close_cu={} rent_reclaimed={}",
        FIXTURE_OLAB_R2.len(),
        upload_ixs.len(),
        upload_cu,
        close_tx.compute_units,
        bal_after - bal_before
    );
}

#[test]
fn localnet_e2e_rejects_corrupted_ring71_proof_and_keeps_payout_locked() {
    let mut h = setup_localnet_pool();
    let user = Keypair::new();
    let worker_kp = Keypair::new();
    h.chain.request_airdrop(&user.pubkey(), 20_000_000_000).unwrap();
    h.chain.request_airdrop(&worker_kp.pubkey(), 50_000_000_000).unwrap();

    h.chain
        .send_and_confirm(
            &[ix_register_model(
                &h.program_id,
                &h.authority.pubkey(),
                &RegisterModelArgs {
                    model_id: 4,
                    ptq1_merkle_root: [0x57; 32],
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
        .create_token_account(token_program_address(), h.usdc_mint, user.pubkey(), 5_000_000)
        .unwrap();
    let worker_usdc = h
        .chain
        .create_token_account(token_program_address(), h.usdc_mint, worker_kp.pubkey(), 0)
        .unwrap();

    let sub = {
        let mut uc = UserClient::new(&mut h.chain, h.program_id);
        uc.submit_encrypted_prompt(
            &user,
            4,
            JobMode::EagerPqVfhe,
            PaymentSource::Token {
                user_token_account: user_usdc,
                mint: h.usdc_mint,
                token_program: token_program_address(),
                amount: 1_000_000,
                decimals: USDC_DECIMALS,
            },
            b"corrupt proof must keep escrow locked",
            [0x35; 32],
            None,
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
    worker.poll_once(&mut h.chain).unwrap();
    for cust in &mut h.custodians {
        cust.poll_once(&mut h.chain).unwrap();
    }

    // Worker attempting to verify the 1-bit corrupted Ring71 proof MUST fail in SBF!
    assert!(worker.poll_once(&mut h.chain).is_err());

    let job = h.chain.fetch_job(&h.program_id, sub.job_id).unwrap().unwrap();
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
    h.chain.request_airdrop(&user.pubkey(), 20_000_000_000).unwrap();

    // --- Part A: Corrupt custodian responds under an inadmissible H_128 PTQ1_0 model -> honest watcher slashes 50/50! ---
    let bad_root: [u8; 32] = FIXTURE_INADMISSIBLE_H128[..32].try_into().unwrap();
    let bad_bundle = &FIXTURE_INADMISSIBLE_H128[32..];

    h.chain
        .send_and_confirm(
            &[ix_register_model(
                &h.program_id,
                &h.authority.pubkey(),
                &RegisterModelArgs {
                    model_id: 11,
                    ptq1_merkle_root: bad_root,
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
        .create_token_account(token_program_address(), h.usdc_mint, user.pubkey(), 10_000_000)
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
            [0x62; 32],
            None,
        )
        .unwrap()
    };

    // Corrupt custodian posts a forged response on job 0.
    let cheater_idx = h
        .custodians
        .iter()
        .position(|c| c.pubkey_bytes() == sub0.committee[0])
        .unwrap();
    let watcher_idx = (cheater_idx + 1) % 3;
    let bystander_idx = (cheater_idx + 2) % 3;

    let cheater_pk = h.custodians[cheater_idx].pubkey();
    let watcher_dregg_ta = h.custodian_dregg_tas[watcher_idx];
    let watcher_dregg_before = h.chain.get_token_balance(&watcher_dregg_ta).unwrap();
    let treasury_dregg_before = h.chain.get_token_balance(&h.treasury_dregg_ta).unwrap();

    let forged_post_ix = ix_post_response(
        &h.program_id,
        &cheater_pk,
        &PostResponseArgs {
            job_id: sub0.job_id,
            gpu_worker: *gpu.pubkey().as_array(),
            settled_root: [0xDE; 32],
            response_is_cid: 0,
            response_payload: b"forged-inadmissible-output".to_vec(),
        },
    );
    h.chain
        .send_and_confirm(
            &[forged_post_ix],
            &h.custodians[cheater_idx].keypair,
            &[&h.custodians[cheater_idx].keypair],
        )
        .unwrap();

    // Honest custodian watcher verifies the H_128 fraud proof and slashes cheater 50/50!
    let dispute_txs = h.custodians[watcher_idx]
        .auto_dispute_inadmissible_tile(
            &mut h.chain,
            sub0.job_id,
            &cheater_pk,
            bad_bundle,
            &watcher_dregg_ta,
            &h.treasury_dregg_ta,
            &h.dregg_mint,
        )
        .unwrap();

    let expected_slash = CUSTODIAN_INITIAL_BOND / 2; // 25k $DREGG
    assert_eq!(
        h.chain.get_token_balance(&watcher_dregg_ta).unwrap(),
        watcher_dregg_before + expected_slash / 2
    );
    assert_eq!(
        h.chain.get_token_balance(&h.treasury_dregg_ta).unwrap(),
        treasury_dregg_before + expected_slash / 2
    );
    assert_eq!(
        h.chain
            .fetch_operator_bond(&h.program_id, &cheater_pk)
            .unwrap()
            .bonded_amount,
        CUSTODIAN_INITIAL_BOND - expected_slash
    );
    // Honest custodians keep 100% of their stake!
    assert_eq!(
        h.chain
            .fetch_operator_bond(&h.program_id, &h.custodians[watcher_idx].pubkey())
            .unwrap()
            .bonded_amount,
        CUSTODIAN_INITIAL_BOND
    );
    assert_eq!(
        h.chain
            .fetch_operator_bond(&h.program_id, &h.custodians[bystander_idx].pubkey())
            .unwrap()
            .bonded_amount,
        CUSTODIAN_INITIAL_BOND
    );
    assert_eq!(
        h.chain
            .fetch_job(&h.program_id, sub0.job_id)
            .unwrap()
            .unwrap()
            .status,
        JobStatus::Slashed as u8
    );

    let tile_dispute_total_cu: u64 = dispute_txs.iter().map(|t| t.compute_units).sum();
    println!(
        "[E2E-SLASH-TILE] txs={} total_cu={} slashed={} bounty={} treasury={}",
        dispute_txs.len(),
        tile_dispute_total_cu,
        expected_slash,
        expected_slash / 2,
        expected_slash / 2
    );

    // --- Part B: Corrupt custodian submits lazy erasure receipt (REJECTED) & times out -> 50/50 slash! ---
    let sub1 = {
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
            b"erasure-timeout-slash-prompt",
            [0x63; 32],
            None,
        )
        .unwrap()
    };

    // Anchor pre-erasure custodian commitments into settled_root on job 1.
    let mut realm = ThreeCustodianRealm::new(99, &sub1.committee, [0x7F; 32]);
    realm.ingest_episode(5, b"sensitive");
    let anchored_root = settled_commits_root(&realm.current_commits());

    // Cheater posts response on job 1, then refuses to provide an honest attested erasure receipt.
    let post1 = ix_post_response(
        &h.program_id,
        &cheater_pk,
        &PostResponseArgs {
            job_id: sub1.job_id,
            gpu_worker: *gpu.pubkey().as_array(),
            settled_root: anchored_root,
            response_is_cid: 0,
            response_payload: b"resp-before-erasure-timeout".to_vec(),
        },
    );
    h.chain
        .send_and_confirm(
            &[post1],
            &h.custodians[cheater_idx].keypair,
            &[&h.custodians[cheater_idx].keypair],
        )
        .unwrap();

    // Non-user third party MUST be rejected from opening ChallengeErasure (AUDIT-5 DoS fix)!
    assert!(
        h.custodians[watcher_idx]
            .open_erasure_challenge(&mut h.chain, sub1.job_id, &cheater_pk, 99, 5)
            .is_err(),
        "non-user caller MUST be rejected from opening erasure challenge"
    );

    // Job user opens the erasure challenge cleanly inside challenge_window_slots!
    h.custodians[cheater_idx].simulate_unresponsive_erasure = true;
    {
        let mut uc = UserClient::new(&mut h.chain, h.program_id);
        uc.request_erasure_challenge(&user, sub1.job_id, &cheater_pk, 99, 5)
            .unwrap();
    }

    // Cheater attempts to stage & submit a lazy-revocation 1,072 B ErasureReceipt -> SBF program MUST reject!
    let committee_kps: [&Keypair; 3] = core::array::from_fn(|i| {
        &h.custodians
            .iter()
            .find(|c| c.pubkey_bytes() == sub1.committee[i])
            .unwrap()
            .keypair
    });
    let lazy_receipt = realm
        .revoke_episode_attested(5, &committee_kps, ErasureFault::LazyRevocation(0))
        .unwrap();
    for ix in build_erasure_receipt_upload_ixs(
        &h.program_id,
        &cheater_pk,
        sub1.job_id,
        &lazy_receipt.to_bytes(),
    ) {
        h.chain
            .send_and_confirm(
                &[ix],
                &h.custodians[cheater_idx].keypair,
                &[&h.custodians[cheater_idx].keypair],
            )
            .unwrap();
    }
    let lazy_verify_ixs = build_submit_erasure_receipt_precompile_ixs(
        &h.program_id,
        &cheater_pk,
        sub1.job_id,
        &lazy_receipt,
    );
    assert!(
        h.chain
            .send_and_confirm(
                &lazy_verify_ixs,
                &h.custodians[cheater_idx].keypair,
                &[&h.custodians[cheater_idx].keypair],
            )
            .is_err(),
        "SBF program MUST reject lazy-revocation ErasureReceipt"
    );

    // Also verify Agave's real Ed25519SigVerify precompile rejects a forged custodian signature!
    let mut forged_sig_receipt = lazy_receipt.clone();
    forged_sig_receipt.signatures[2][0] ^= 0x01;
    let forged_ixs = build_submit_erasure_receipt_precompile_ixs(
        &h.program_id,
        &cheater_pk,
        sub1.job_id,
        &forged_sig_receipt,
    );
    assert!(
        h.chain
            .send_and_confirm(
                &forged_ixs,
                &h.custodians[cheater_idx].keypair,
                &[&h.custodians[cheater_idx].keypair],
            )
            .is_err(),
        "Ed25519SigVerify precompile MUST reject forged custodian signature"
    );

    // Warp past erasure window -> user challenger slashes cheater's remaining bond 50/50!
    let user_dregg_ta = h
        .chain
        .create_token_account(token_2022_program_address(), h.dregg_mint, user.pubkey(), 0)
        .unwrap();
    let job1 = h.chain.fetch_job(&h.program_id, sub1.job_id).unwrap().unwrap();
    h.chain.warp_to_slot(job1.erasure_challenge_slot + 301);
    let cheater_bond_before = h
        .chain
        .fetch_operator_bond(&h.program_id, &cheater_pk)
        .unwrap()
        .bonded_amount;
    let treasury_before_2 = h.chain.get_token_balance(&h.treasury_dregg_ta).unwrap();

    let slash2_ix = ix_slash_erasure_timeout(
        &h.program_id,
        &user.pubkey(),
        sub1.job_id,
        &cheater_pk,
        &user_dregg_ta,
        &h.treasury_dregg_ta,
        &h.dregg_mint,
    );
    let slash2_tx = h
        .chain
        .send_and_confirm(&[slash2_ix], &user, &[&user])
        .unwrap();

    let expected_slash_2 = cheater_bond_before / 2;
    assert_eq!(
        h.chain.get_token_balance(&user_dregg_ta).unwrap(),
        expected_slash_2 / 2
    );
    assert_eq!(
        h.chain.get_token_balance(&h.treasury_dregg_ta).unwrap(),
        treasury_before_2 + (expected_slash_2 - expected_slash_2 / 2)
    );
    // Honest custodians STILL retain 100% of their 50k $DREGG bond!
    assert_eq!(
        h.chain
            .fetch_operator_bond(&h.program_id, &h.custodians[watcher_idx].pubkey())
            .unwrap()
            .bonded_amount,
        CUSTODIAN_INITIAL_BOND
    );
    assert_eq!(
        h.chain
            .fetch_operator_bond(&h.program_id, &h.custodians[bystander_idx].pubkey())
            .unwrap()
            .bonded_amount,
        CUSTODIAN_INITIAL_BOND
    );
    println!(
        "[E2E-SLASH-ERASURE-TIMEOUT] cu={} slashed={} honest_custodian_bonds_intact=true",
        slash2_tx.compute_units, expected_slash_2
    );
}

#[test]
fn rejects_mainnet_rpc_url_before_connecting() {
    let err = RpcChainClient::new("https://api.mainnet-beta.solana.com").err().unwrap();
    assert!(matches!(err, ChainError::MainnetForbidden(_)));
}

#[test]
fn rejects_two_of_three_custodian_collusion_and_forged_worker_packet() {
    let user = Keypair::new();
    let c0 = Keypair::new();
    let c1 = Keypair::new();
    let c2 = Keypair::new();
    let committee = [
        *c0.pubkey().as_array(),
        *c1.pubkey().as_array(),
        *c2.pubkey().as_array(),
    ];

    let env = encrypt_prompt_for_committee(&committee, 1, b"top secret prompt", [0x12; 32]).unwrap();
    let s0 = compute_custody_partial_share(&c0, &committee, 0, 1, &env).unwrap();
    let s1 = compute_custody_partial_share(&c1, &committee, 0, 1, &env).unwrap();

    // 2 colluding custodians cannot decrypt or authenticate the prompt.
    assert_eq!(
        combine_custody_shares(&committee, 0, 1, &env, &[s0.clone(), s1.clone()]),
        Err(CryptoError::InvalidCommitteeShares)
    );
    // Duplicating share 0 to pretend to have 3 shares MUST fail.
    assert_eq!(
        combine_custody_shares(&committee, 0, 1, &env, &[s0.clone(), s1, s0]),
        Err(CryptoError::InvalidCommitteeShares)
    );

    // Forged WorkerResultPacket signature MUST fail verification.
    let worker = Keypair::new();
    let mut pkt = WorkerResultPacket::sign(&worker, 0, 1, [0xAA; 32], b"payload".to_vec());
    assert!(pkt.verify().is_ok());
    pkt.settled_root[0] ^= 0x01;
    assert!(pkt.verify().is_err());

    // Tampered response ciphertext fails user AEAD authentication.
    let mut resp = encrypt_response_for_user(
        user.pubkey().as_array(),
        0,
        1,
        b"authentic output",
        [0x34; 32],
    )
    .unwrap();
    resp.ciphertext[0] ^= 0x80;
    assert_eq!(
        decrypt_response_as_user(&user, 0, 1, &resp),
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
    h.chain.request_airdrop(&user.pubkey(), 20_000_000_000).unwrap();
    h.chain.request_airdrop(&worker_kp.pubkey(), 10_000_000_000).unwrap();

    h.chain
        .send_and_confirm(
            &[ix_register_model(
                &h.program_id,
                &h.authority.pubkey(),
                &RegisterModelArgs {
                    model_id: 30,
                    ptq1_merkle_root: [0xCD; 32],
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
        .create_token_account(token_program_address(), h.usdc_mint, user.pubkey(), 5_000_000)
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
    http_worker.admissibility.admit_verified_root(30, [0xCD; 32]);

    let sub = {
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
            [0x71; 32],
            None,
        )
        .unwrap()
    };

    for c in &mut http_custodians {
        let rep = c.poll_once(&mut h.chain).unwrap();
        assert_eq!(rep.shares_published, vec![sub.job_id]);
    }
    let wrep = http_worker.poll_once(&mut h.chain).unwrap();
    assert_eq!(wrep.jobs_executed, vec![sub.job_id]);

    let mut posted = false;
    for c in &mut http_custodians {
        let rep = c.poll_once(&mut h.chain).unwrap();
        if !rep.responses_posted.is_empty() {
            posted = true;
        }
    }
    assert!(posted, "lead HTTP custodian must post PostResponse");

    let job = h.chain.fetch_job(&h.program_id, sub.job_id).unwrap().unwrap();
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
    assert!(String::from_utf8_lossy(&dec.completion).contains("multi-host HTTP peer mesh"));
}

#[test]
fn localnet_e2e_honest_nodes_refuse_inadmissible_h128_model() {
    let mut h = setup_localnet_pool();
    let attacker = Keypair::new();
    let worker_kp = Keypair::new();
    h.chain.request_airdrop(&attacker.pubkey(), 20_000_000_000).unwrap();

    // Attacker permissionlessly registers an inadmissible Walsh-Hadamard H_128 PTQ1_0 model!
    let bad_root: [u8; 32] = FIXTURE_INADMISSIBLE_H128[..32].try_into().unwrap();
    h.chain
        .send_and_confirm(
            &[ix_register_model(
                &h.program_id,
                &attacker.pubkey(),
                &RegisterModelArgs {
                    model_id: 99,
                    ptq1_merkle_root: bad_root,
                    dim_m: 128,
                    dim_k: 256,
                    dim_n: 256,
                    dim_r: 128,
                    block_admissible_flag: 1,
                    creator_royalty_pubkey: [0; 32],
                    royalty_bps: 0,
                },
            )],
            &attacker,
            &[&attacker],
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
        .create_token_account(token_program_address(), h.usdc_mint, attacker.pubkey(), 5_000_000)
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
            [0x99; 32],
            None,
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
    let job = h.chain.fetch_job(&h.program_id, sub.job_id).unwrap().unwrap();
    assert_eq!(job.status, JobStatus::Open as u8);
    assert_eq!(job.responder, [0u8; 32]);
}

#[test]
fn localnet_e2e_ptq1_matrix_worker_emits_real_ptj1_sbf_witness() {
    let worker = Ptq1MatrixWorker::new(2, 128).unwrap();
    let req = InferenceRequest {
        job_id: 7,
        model_id: 1,
        mode: JobMode::Optimistic,
        prompt: b"ptj1-sbf-live-matrix-verify".to_vec(),
        model_ptq1_root: [0x24; 32],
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
    chain.request_airdrop(&payer.pubkey(), 20_000_000_000).unwrap();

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
                create(&job_acc, 166, col_prog),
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
                accounts: vec![solana_instruction::AccountMeta::new(cache_acc.pubkey(), true)],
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
