// SPDX-License-Identifier: Apache-2.0 OR MIT
//! End-to-end real Agave SBF VM (`LiteSVM`) integration, adversarial, and exact Compute Unit (CU)
//! test suite executing `target/deploy/dreggference_program.so` against real `dsig-v2` and
//! `hfhss` cryptographic proof fixtures and Token-2022 `$DREGG` (`XkeTX`).

use std::path::PathBuf;

use dreggference_sdk::{
    build_proof_upload_ixs, compute_budget_ixs, dregg_mint_address,
    ix_advance_operator_epoch, ix_bond_operator, ix_challenge_erasure, ix_close_proof_buffer,
    ix_dispute_winning_tile, ix_init_config, ix_post_response, ix_register_model,
    ix_request_unbond, ix_settle_job_token, ix_slash_erasure_timeout, ix_submit_erasure_receipt,
    ix_submit_prompt_token, ix_verify_ring71_step, ix_withdraw_unbond, job_pda, operator_bond_pda,
    operator_vault_pda, proof_buffer_pda, token_2022_program_address, token_program_address,
    verify_state_pda,
};
use dreggference_wire::pouw::{
    DigestMode, Dims, Header, Ptq1WeightOpening, TileDisputeBundle, TileOpeningKind,
};
use dreggference_wire::protocol::{
    compute_reputation_weight, InitConfigArgs, JobMode, JobStatus, OperatorBond, PostResponseArgs,
    ProofKind, PromptJob, RegisterModelArgs, SubmitPromptArgs, VerifyStateHeader,
    DEFAULT_CUSTODIAN_BPS, DEFAULT_GPU_BPS, DEFAULT_SLASH_BPS, DEFAULT_TREASURY_BPS, DREGG_MINT,
};
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_message::Message;
use solana_program_option::COption;
use solana_program_pack::Pack;
use solana_signer::Signer;
use solana_transaction::Transaction;
use spl_token_2022_interface::state::{Account as Token2022Account, AccountState, Mint as Token2022Mint};

const FIXTURE_OLAB_R1: &[u8] = include_bytes!("../../../tests/fixtures/ring71_outer_lab_r1.bin");
const FIXTURE_ERASURE: &[u8] = include_bytes!("../../../tests/fixtures/erasure_receipt_688b.bin");
const FIXTURE_TILE_R16: &[u8] = include_bytes!("../../../tests/fixtures/winning_tile_r16.bin");
const FIXTURE_TILE_PTQ1: &[u8] = include_bytes!("../../../tests/fixtures/winning_tile_ptq1_r128.bin");
const FIXTURE_INADMISSIBLE_H128: &[u8] =
    include_bytes!("../../../tests/fixtures/inadmissible_ptq1_stacked_h_r128.bin");

const DREGG_DECIMALS: u8 = 6;
const USDC_DECIMALS: u8 = 6;

struct TestEnv {
    svm: LiteSVM,
    program_id: Address,
    authority: Keypair,
    dregg_mint: Address,
    usdc_mint: Address,
    treasury_dregg_ta: Address,
    treasury_usdc_ta: Address,
    operators: Vec<(Keypair, Address, Address)>, // (kp, dregg_ta, usdc_ta)
}

fn sbf_so_path() -> PathBuf {
    let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    p.pop(); // crates/
    p.pop(); // repo root
    p.push("target/deploy/dreggference_program.so");
    p
}

fn create_mint_account(
    svm: &mut LiteSVM,
    mint_addr: Address,
    token_program: Address,
    mint_authority: Address,
    decimals: u8,
) {
    let mint = Token2022Mint {
        mint_authority: COption::Some(mint_authority),
        supply: 1_000_000_000_000_000,
        decimals,
        is_initialized: true,
        freeze_authority: COption::None,
    };
    let mut data = vec![0u8; Token2022Mint::LEN];
    Token2022Mint::pack(mint, &mut data).unwrap();
    svm.set_account(
        mint_addr,
        Account {
            lamports: 10_000_000,
            data,
            owner: token_program,
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
}

fn create_token_account(
    svm: &mut LiteSVM,
    token_program: Address,
    mint: Address,
    owner: Address,
    amount: u64,
) -> Address {
    let addr = Address::new_unique();
    let acc = Token2022Account {
        mint,
        owner,
        amount,
        delegate: COption::None,
        state: AccountState::Initialized,
        is_native: COption::None,
        delegated_amount: 0,
        close_authority: COption::None,
    };
    let mut data = vec![0u8; Token2022Account::LEN];
    Token2022Account::pack(acc, &mut data).unwrap();
    svm.set_account(
        addr,
        Account {
            lamports: 10_000_000,
            data,
            owner: token_program,
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
    addr
}

fn token_balance(svm: &LiteSVM, ta: &Address) -> u64 {
    let acc = svm.get_account(ta).expect("token account exists");
    Token2022Account::unpack(&acc.data).unwrap().amount
}

fn send_tx(svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair, signers: &[&Keypair]) -> u64 {
    svm.expire_blockhash();
    let bh = svm.latest_blockhash();
    let msg = Message::new_with_blockhash(ixs, Some(&payer.pubkey()), &bh);
    let tx = Transaction::new(signers, msg, bh);
    let meta = svm.send_transaction(tx).unwrap_or_else(|e| {
        panic!("transaction failed: {:?}\nlogs:\n{}", e.err, e.meta.logs.join("\n"));
    });
    meta.compute_units_consumed
}

fn send_tx_err(
    svm: &mut LiteSVM,
    ixs: &[Instruction],
    payer: &Keypair,
    signers: &[&Keypair],
) -> litesvm::types::FailedTransactionMetadata {
    svm.expire_blockhash();
    let bh = svm.latest_blockhash();
    let msg = Message::new_with_blockhash(ixs, Some(&payer.pubkey()), &bh);
    let tx = Transaction::new(signers, msg, bh);
    svm.send_transaction(tx)
        .expect_err("expected transaction to be rejected")
}

fn warp_slot(svm: &mut LiteSVM, slot: u64) {
    let mut clock = svm.get_sysvar::<Clock>();
    clock.slot = slot;
    svm.set_sysvar::<Clock>(&clock);
}

fn setup_env() -> TestEnv {
    let mut svm = LiteSVM::new();
    let program_id = Address::new_unique();
    let so_path = sbf_so_path();
    assert!(
        so_path.exists(),
        "SBF binary not found at {}; run cargo-build-sbf first",
        so_path.display()
    );
    svm.add_program_from_file(program_id, &so_path).unwrap();

    let authority = Keypair::new();
    let treasury = Keypair::new();
    svm.airdrop(&authority.pubkey(), 100_000_000_000).unwrap();
    svm.airdrop(&treasury.pubkey(), 10_000_000_000).unwrap();

    // Instantiate real Token-2022 $DREGG mint AT the exact canonical XkeTX address!
    let dregg_mint = dregg_mint_address();
    create_mint_account(
        &mut svm,
        dregg_mint,
        token_2022_program_address(),
        authority.pubkey(),
        DREGG_DECIMALS,
    );
    let usdc_mint = Address::new_unique();
    create_mint_account(
        &mut svm,
        usdc_mint,
        token_program_address(),
        authority.pubkey(),
        USDC_DECIMALS,
    );

    let treasury_dregg_ta = create_token_account(
        &mut svm,
        token_2022_program_address(),
        dregg_mint,
        treasury.pubkey(),
        0,
    );
    let treasury_usdc_ta = create_token_account(
        &mut svm,
        token_program_address(),
        usdc_mint,
        treasury.pubkey(),
        0,
    );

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
            unbond_slots: 1_512_000, // ~7 days at 400ms/slot
            challenge_window_slots: 150,
            erasure_window_slots: 300,
            max_bond_cap: 100_000_000_000, // 100k $DREGG Sybil cap
            min_operator_bond: 10_000_000_000, // 10k $DREGG min bond
            dregg_decimals: DREGG_DECIMALS,
        },
    );
    let init_cu = send_tx(&mut svm, &[init_ix], &authority, &[&authority]);
    println!("[CU] init_config: {init_cu}");

    let mut operators = Vec::new();
    for i in 0..4 {
        let kp = Keypair::new();
        svm.airdrop(&kp.pubkey(), 20_000_000_000).unwrap();
        let dregg_ta = create_token_account(
            &mut svm,
            token_2022_program_address(),
            dregg_mint,
            kp.pubkey(),
            500_000_000_000, // 500k $DREGG
        );
        let usdc_ta = create_token_account(
            &mut svm,
            token_program_address(),
            usdc_mint,
            kp.pubkey(),
            0,
        );
        let bond_amt = if i == 3 {
            250_000_000_000 // Above 100k Sybil cap!
        } else {
            50_000_000_000
        };
        let auto_compound = i == 0; // Operator 0 enables auto-compound!
        let bond_ix = ix_bond_operator(
            &program_id,
            &kp.pubkey(),
            &dregg_ta,
            &dregg_mint,
            bond_amt,
            auto_compound,
        );
        let cu = send_tx(&mut svm, &[bond_ix], &kp, &[&kp]);
        if i == 0 {
            println!("[CU] bond_operator (init + Token-2022 vault + transfer_checked): {cu}");
        }
        operators.push((kp, dregg_ta, usdc_ta));
    }

    TestEnv {
        svm,
        program_id,
        authority,
        dregg_mint,
        usdc_mint,
        treasury_dregg_ta,
        treasury_usdc_ta,
        operators,
    }
}

fn find_operator_by_pk<'a>(
    operators: &'a [(Keypair, Address, Address)],
    pk: &[u8; 32],
) -> &'a (Keypair, Address, Address) {
    operators
        .iter()
        .find(|(kp, _, _)| kp.pubkey().as_array() == pk)
        .expect("committee member in operators")
}

#[test]
fn e2e_dregg_operator_bonding_sybil_cap_cooldown_and_withdraw() {
    let mut env = setup_env();
    let (whale_kp, whale_dregg_ta, _) = &env.operators[3];
    let whale_pk = whale_kp.pubkey();
    let whale_bond_pda = operator_bond_pda(&env.program_id, &whale_pk).0;
    let whale_vault_pda = operator_vault_pda(&env.program_id, &whale_pk).0;

    // Verify Sybil cap: whale bonded 250k $DREGG, cap is 100k $DREGG -> weight uses 100k!
    let bond = OperatorBond::unpack(&env.svm.get_account(&whale_bond_pda).unwrap().data).unwrap();
    assert_eq!(bond.bonded_amount, 250_000_000_000);
    assert_eq!(
        bond.reputation_weight,
        compute_reputation_weight(250_000_000_000, 100_000_000_000, 0)
    );
    assert_eq!(bond.reputation_weight, 100_000_000_000);
    assert_eq!(token_balance(&env.svm, &whale_vault_pda), 250_000_000_000);

    // Advance 8 clean epochs -> isqrt(8 + 1) = 3 -> weight = 300k!
    let adv_ix = ix_advance_operator_epoch(&env.program_id, &env.authority.pubkey(), &whale_pk, 8);
    let adv_cu = send_tx(&mut env.svm, &[adv_ix], &env.authority, &[&env.authority]);
    println!("[CU] advance_operator_epoch: {adv_cu}");
    let bond = OperatorBond::unpack(&env.svm.get_account(&whale_bond_pda).unwrap().data).unwrap();
    assert_eq!(bond.epochs_clean, 8);
    assert_eq!(bond.reputation_weight, 300_000_000_000);

    // Request unbond of 250k $DREGG (deactivates operator and sets 7-day slot cooldown).
    let req_ix = ix_request_unbond(&env.program_id, &whale_pk, 250_000_000_000);
    let req_cu = send_tx(&mut env.svm, &[req_ix], whale_kp, &[whale_kp]);
    println!("[CU] request_unbond: {req_cu}");
    let bond = OperatorBond::unpack(&env.svm.get_account(&whale_bond_pda).unwrap().data).unwrap();
    assert_eq!(bond.active, 0);
    assert_eq!(bond.unbonding_amount, 250_000_000_000);

    // Premature withdrawal MUST fail!
    warp_slot(&mut env.svm, bond.unbond_ready_slot - 1);
    let w_ix = ix_withdraw_unbond(&env.program_id, &whale_pk, whale_dregg_ta, &env.dregg_mint);
    let _ = send_tx_err(&mut env.svm, &[w_ix.clone()], whale_kp, &[whale_kp]);

    // Warp to exact ready slot -> withdrawal succeeds and returns all 250k $DREGG!
    warp_slot(&mut env.svm, bond.unbond_ready_slot);
    let before = token_balance(&env.svm, whale_dregg_ta);
    let w_cu = send_tx(&mut env.svm, &[w_ix], whale_kp, &[whale_kp]);
    println!("[CU] withdraw_unbond (Token-2022 transfer_checked): {w_cu}");
    assert_eq!(token_balance(&env.svm, whale_dregg_ta), before + 250_000_000_000);
    assert_eq!(token_balance(&env.svm, &whale_vault_pda), 0);
}

#[test]
fn e2e_optimistic_confidential_inference_fee_splits_and_royalty() {
    let mut env = setup_env();
    let creator = Keypair::new();
    let gpu = Keypair::new();
    let user = Keypair::new();
    env.svm.airdrop(&user.pubkey(), 20_000_000_000).unwrap();

    // Register Private-LoRA model with 5% (500 bps) creator royalty.
    let reg_ix = ix_register_model(
        &env.program_id,
        &env.authority.pubkey(),
        &RegisterModelArgs {
            model_id: 1,
            ptq1_merkle_root: [0xAB; 32],
            dim_m: 128,
            dim_k: 256,
            dim_n: 256,
            dim_r: 128,
            block_admissible_flag: 1,
            creator_royalty_pubkey: *creator.pubkey().as_array(),
            royalty_bps: 500, // 5%
        },
    );
    let reg_cu = send_tx(&mut env.svm, &[reg_ix], &env.authority, &[&env.authority]);
    println!("[CU] register_model: {reg_cu}");

    // --- Part A: Non-$DREGG (USDC) Optimistic Job: 5% royalty, then 70% GPU / 15% Custodians / 15% Treasury ---
    let user_usdc = create_token_account(
        &mut env.svm,
        token_program_address(),
        env.usdc_mint,
        user.pubkey(),
        10_000_000,
    );
    let gpu_usdc = create_token_account(
        &mut env.svm,
        token_program_address(),
        env.usdc_mint,
        gpu.pubkey(),
        0,
    );
    let creator_usdc = create_token_account(
        &mut env.svm,
        token_program_address(),
        env.usdc_mint,
        creator.pubkey(),
        0,
    );

    let sub_ix = ix_submit_prompt_token(
        &env.program_id,
        &user.pubkey(),
        0,
        &user_usdc,
        &env.usdc_mint,
        &token_program_address(),
        &SubmitPromptArgs {
            model_id: 1,
            mode: JobMode::Optimistic as u8,
            escrow_amount: 1_000_000, // 1.00 USDC
            payment_decimals: USDC_DECIMALS,
            prompt_is_cid: 0,
            slot_entropy: [0x11; 32],
            prompt_payload: b"encrypted-prompt-ciphertext-bytes".to_vec(),
        },
    );
    let sub_cu = send_tx(&mut env.svm, &[sub_ix], &user, &[&user]);
    println!("[CU] submit_prompt (SPL Token escrow + committee): {sub_cu}");

    let job = PromptJob::unpack(&env.svm.get_account(&job_pda(&env.program_id, 0).0).unwrap().data)
        .unwrap();
    // Committee must be 3 distinct active operators!
    assert_ne!(job.committee[0], job.committee[1]);
    assert_ne!(job.committee[1], job.committee[2]);
    assert_ne!(job.committee[0], job.committee[2]);

    let (m0_kp, _, _) = find_operator_by_pk(&env.operators, &job.committee[0]);
    let post_ix = ix_post_response(
        &env.program_id,
        &m0_kp.pubkey(),
        &PostResponseArgs {
            job_id: 0,
            gpu_worker: *gpu.pubkey().as_array(),
            settled_root: [0x77; 32],
            response_is_cid: 0,
            response_payload: b"encrypted-completion-payload".to_vec(),
        },
    );
    let post_cu = send_tx(&mut env.svm, &[post_ix], m0_kp, &[m0_kp]);
    println!("[CU] post_response: {post_cu}");

    let committee_addrs = [
        Address::new_from_array(job.committee[0]),
        Address::new_from_array(job.committee[1]),
        Address::new_from_array(job.committee[2]),
    ];
    let cust_usdc_tas = [
        find_operator_by_pk(&env.operators, &job.committee[0]).2,
        find_operator_by_pk(&env.operators, &job.committee[1]).2,
        find_operator_by_pk(&env.operators, &job.committee[2]).2,
    ];
    let settle_ix = ix_settle_job_token(
        &env.program_id,
        1,
        0,
        &gpu_usdc,
        &cust_usdc_tas,
        &env.treasury_usdc_ta,
        &creator_usdc,
        &committee_addrs,
        &env.usdc_mint,
        &token_program_address(),
    );

    // Must reject before challenge window expires!
    warp_slot(&mut env.svm, job.submit_slot + 149);
    let _ = send_tx_err(&mut env.svm, &[settle_ix.clone()], &user, &[&user]);

    // Warp past challenge window -> exact 5% royalty + 70/15/15 split!
    warp_slot(&mut env.svm, job.submit_slot + 151);
    let settle_cu = send_tx(&mut env.svm, &[settle_ix], &user, &[&user]);
    println!("[CU] settle_job (USDC 70/15/15 + Private-LoRA royalty): {settle_cu}");

    // 1_000_000 * 5% = 50_000 creator royalty; net = 950_000
    // treasury = 15% of 950_000 = 142_500; custodians = 15% of 950_000 = 142_500 (47_500 each); gpu = 70% = 665_000
    assert_eq!(token_balance(&env.svm, &creator_usdc), 50_000);
    assert_eq!(token_balance(&env.svm, &env.treasury_usdc_ta), 142_500);
    assert_eq!(token_balance(&env.svm, &gpu_usdc), 665_000);
    let c_sum: u64 = cust_usdc_tas.iter().map(|ta| token_balance(&env.svm, ta)).sum();
    assert_eq!(c_sum, 142_500);

    // --- Part B: $DREGG (XkeTX) Payment: 0% Treasury Surcharge + Auto-Compound! ---
    let user_dregg = create_token_account(
        &mut env.svm,
        token_2022_program_address(),
        env.dregg_mint,
        user.pubkey(),
        10_000_000,
    );
    let gpu_dregg = create_token_account(
        &mut env.svm,
        token_2022_program_address(),
        env.dregg_mint,
        gpu.pubkey(),
        0,
    );
    let creator_dregg = create_token_account(
        &mut env.svm,
        token_2022_program_address(),
        env.dregg_mint,
        creator.pubkey(),
        0,
    );
    let sub2_ix = ix_submit_prompt_token(
        &env.program_id,
        &user.pubkey(),
        1,
        &user_dregg,
        &env.dregg_mint,
        &token_2022_program_address(),
        &SubmitPromptArgs {
            model_id: 1,
            mode: JobMode::Optimistic as u8,
            escrow_amount: 1_000_000,
            payment_decimals: DREGG_DECIMALS,
            prompt_is_cid: 1,
            slot_entropy: [0x22; 32],
            prompt_payload: [0xCC; 32].to_vec(),
        },
    );
    send_tx(&mut env.svm, &[sub2_ix], &user, &[&user]);
    let job1 = PromptJob::unpack(&env.svm.get_account(&job_pda(&env.program_id, 1).0).unwrap().data)
        .unwrap();
    let (m1_kp, _, _) = find_operator_by_pk(&env.operators, &job1.committee[0]);
    let post2_ix = ix_post_response(
        &env.program_id,
        &m1_kp.pubkey(),
        &PostResponseArgs {
            job_id: 1,
            gpu_worker: *gpu.pubkey().as_array(),
            settled_root: [0x88; 32],
            response_is_cid: 1,
            response_payload: [0xDD; 32].to_vec(),
        },
    );
    send_tx(&mut env.svm, &[post2_ix], m1_kp, &[m1_kp]);

    // Check which custodians have auto_compound enabled and pass their vault PDA accordingly!
    let c1_addrs = [
        Address::new_from_array(job1.committee[0]),
        Address::new_from_array(job1.committee[1]),
        Address::new_from_array(job1.committee[2]),
    ];
    let mut c1_tas = [Address::default(); 3];
    let mut op0_vault_before = 0u64;
    let mut op0_in_committee = false;
    for i in 0..3 {
        let bond = OperatorBond::unpack(
            &env.svm
                .get_account(&operator_bond_pda(&env.program_id, &c1_addrs[i]).0)
                .unwrap()
                .data,
        )
        .unwrap();
        if bond.auto_compound != 0 {
            c1_tas[i] = Address::new_from_array(bond.vault);
            op0_vault_before = bond.bonded_amount;
            op0_in_committee = true;
        } else {
            c1_tas[i] = find_operator_by_pk(&env.operators, &job1.committee[i]).1;
        }
    }

    warp_slot(&mut env.svm, job1.submit_slot + 200);
    let settle2_ix = ix_settle_job_token(
        &env.program_id,
        1,
        1,
        &gpu_dregg,
        &c1_tas,
        &env.treasury_dregg_ta,
        &creator_dregg,
        &c1_addrs,
        &env.dregg_mint,
        &token_2022_program_address(),
    );
    let settle2_cu = send_tx(&mut env.svm, &[settle2_ix], &user, &[&user]);
    println!("[CU] settle_job ($DREGG 0% surcharge + auto-compound): {settle2_cu}");

    // 0% treasury surcharge when paying in $DREGG!
    assert_eq!(token_balance(&env.svm, &env.treasury_dregg_ta), 0);
    assert_eq!(token_balance(&env.svm, &creator_dregg), 50_000);
    // 85% of 950_000 = 807_500 to GPU!
    assert_eq!(token_balance(&env.svm, &gpu_dregg), 807_500);
    if op0_in_committee {
        let op0_bond = OperatorBond::unpack(
            &env.svm
                .get_account(&operator_bond_pda(&env.program_id, &env.operators[0].0.pubkey()).0)
                .unwrap()
                .data,
        )
        .unwrap();
        assert_eq!(op0_bond.bonded_amount, op0_vault_before + 47_500);
    }
}

#[test]
fn e2e_eager_pq_vfhe_real_ring71_outer_lab_proof_in_sbf() {
    let mut env = setup_env();
    let user = Keypair::new();
    let gpu = Keypair::new();
    let creator = Keypair::new();
    env.svm.airdrop(&user.pubkey(), 50_000_000_000).unwrap();

    let reg_ix = ix_register_model(
        &env.program_id,
        &env.authority.pubkey(),
        &RegisterModelArgs {
            model_id: 2,
            ptq1_merkle_root: [0x55; 32],
            dim_m: 128,
            dim_k: 256,
            dim_n: 256,
            dim_r: 128,
            block_admissible_flag: 1,
            creator_royalty_pubkey: *creator.pubkey().as_array(),
            royalty_bps: 0,
        },
    );
    send_tx(&mut env.svm, &[reg_ix], &env.authority, &[&env.authority]);

    let user_usdc = create_token_account(
        &mut env.svm,
        token_program_address(),
        env.usdc_mint,
        user.pubkey(),
        5_000_000,
    );
    let gpu_usdc = create_token_account(
        &mut env.svm,
        token_program_address(),
        env.usdc_mint,
        gpu.pubkey(),
        0,
    );
    let creator_usdc = create_token_account(
        &mut env.svm,
        token_program_address(),
        env.usdc_mint,
        creator.pubkey(),
        0,
    );

    let sub_ix = ix_submit_prompt_token(
        &env.program_id,
        &user.pubkey(),
        0,
        &user_usdc,
        &env.usdc_mint,
        &token_program_address(),
        &SubmitPromptArgs {
            model_id: 2,
            mode: JobMode::EagerPqVfhe as u8,
            escrow_amount: 1_000_000,
            payment_decimals: USDC_DECIMALS,
            prompt_is_cid: 0,
            slot_entropy: [0x33; 32],
            prompt_payload: b"eager-pq-vfhe-prompt".to_vec(),
        },
    );
    send_tx(&mut env.svm, &[sub_ix], &user, &[&user]);

    let job = PromptJob::unpack(&env.svm.get_account(&job_pda(&env.program_id, 0).0).unwrap().data)
        .unwrap();
    let (m0_kp, _, _) = find_operator_by_pk(&env.operators, &job.committee[0]);
    let post_ix = ix_post_response(
        &env.program_id,
        &m0_kp.pubkey(),
        &PostResponseArgs {
            job_id: 0,
            gpu_worker: *gpu.pubkey().as_array(),
            settled_root: [0x99; 32],
            response_is_cid: 0,
            response_payload: b"eager-pq-vfhe-response".to_vec(),
        },
    );
    send_tx(&mut env.svm, &[post_ix], m0_kp, &[m0_kp]);

    let c_addrs = [
        Address::new_from_array(job.committee[0]),
        Address::new_from_array(job.committee[1]),
        Address::new_from_array(job.committee[2]),
    ];
    let c_usdc = [
        find_operator_by_pk(&env.operators, &job.committee[0]).2,
        find_operator_by_pk(&env.operators, &job.committee[1]).2,
        find_operator_by_pk(&env.operators, &job.committee[2]).2,
    ];
    let settle_ix = ix_settle_job_token(
        &env.program_id,
        2,
        0,
        &gpu_usdc,
        &c_usdc,
        &env.treasury_usdc_ta,
        &creator_usdc,
        &c_addrs,
        &env.usdc_mint,
        &token_program_address(),
    );

    // Cannot settle EagerPqVfhe job BEFORE on-chain Ring71 + OuterLab verification!
    let _ = send_tx_err(&mut env.svm, &[settle_ix.clone()], &user, &[&user]);

    // Upload the REAL 7,776 B Ring71 + OuterLab proof fixture in <= 960 B chunks!
    let uploader = &user;
    let upload_ixs = build_proof_upload_ixs(
        &env.program_id,
        &uploader.pubkey(),
        0,
        ProofKind::Ring71OuterLab,
        FIXTURE_OLAB_R1,
    );
    let mut upload_cus = Vec::new();
    for (idx, ix) in upload_ixs.iter().enumerate() {
        let cu = send_tx(&mut env.svm, &[ix.clone()], uploader, &[uploader]);
        upload_cus.push(cu);
        if idx == 0 {
            println!("[CU] init_proof_buffer ({} B total): {cu}", FIXTURE_OLAB_R1.len());
        } else if idx == 1 {
            println!("[CU] append_proof_chunk (960 B): {cu}");
        }
    }
    println!(
        "[CU] proof upload total: {} txs, {} total CU",
        upload_cus.len(),
        upload_cus.iter().sum::<u64>()
    );

    // Step `verify_ring71_step` inside real Agave SBF until `job.vfhe_verified == 1`!
    let mut step_cus = Vec::new();
    let work_budget = 2u8;
    for step_idx in 0..64 {
        let mut ixs = compute_budget_ixs(1_400_000, 262_144).to_vec();
        ixs.push(ix_verify_ring71_step(
            &env.program_id,
            &uploader.pubkey(),
            0,
            work_budget,
        ));
        let cu = send_tx(&mut env.svm, &ixs, uploader, &[uploader]);
        step_cus.push(cu);
        println!("[CU] verify_ring71_step #{step_idx} (budget={work_budget}): {cu}");
        assert!(
            cu <= 1_400_000,
            "verify_ring71_step #{step_idx} exceeded 1.4M CU: {cu}"
        );
        let st_acc = env
            .svm
            .get_account(&verify_state_pda(&env.program_id, 0, &uploader.pubkey()).0)
            .unwrap();
        let hdr = VerifyStateHeader::unpack(&st_acc.data).unwrap();
        if hdr.verified == 1 {
            break;
        }
    }
    let max_step_cu = *step_cus.iter().max().unwrap();
    let total_verify_cu: u64 = step_cus.iter().sum();
    println!(
        "[CU] Ring71 + OuterLab SBF verification COMPLETE: {} steps, max_step={} CU, total={} CU",
        step_cus.len(),
        max_step_cu,
        total_verify_cu
    );

    let job_after =
        PromptJob::unpack(&env.svm.get_account(&job_pda(&env.program_id, 0).0).unwrap().data)
            .unwrap();
    assert_eq!(job_after.vfhe_verified, 1);

    // Immediately settle WITHOUT waiting for optimistic challenge window!
    let settle_cu = send_tx(&mut env.svm, &[settle_ix], &user, &[&user]);
    println!("[CU] settle_job (EagerPqVfhe immediate): {settle_cu}");
    assert_eq!(token_balance(&env.svm, &gpu_usdc), 700_000);
    assert_eq!(token_balance(&env.svm, &env.treasury_usdc_ta), 150_000);

    // Close ProofBuffer + VerifyState and verify rent reclamation!
    let bal_before = env.svm.get_account(&uploader.pubkey()).unwrap().lamports;
    let close_ix = ix_close_proof_buffer(&env.program_id, &uploader.pubkey(), 0, true);
    let close_cu = send_tx(&mut env.svm, &[close_ix], uploader, &[uploader]);
    println!("[CU] close_proof_buffer (reclaim buffer + state rent): {close_cu}");
    let bal_after = env.svm.get_account(&uploader.pubkey()).unwrap().lamports;
    assert!(bal_after > bal_before, "expected rent lamports to be reclaimed");
    assert_eq!(
        env.svm
            .get_account(&proof_buffer_pda(&env.program_id, 0, &uploader.pubkey()).0)
            .map(|a| a.lamports)
            .unwrap_or(0),
        0
    );
}

#[test]
fn e2e_erasure_receipt_verification_and_timeout_slashing() {
    let mut env = setup_env();
    let user = Keypair::new();
    let challenger = Keypair::new();
    let gpu = Keypair::new();
    env.svm.airdrop(&user.pubkey(), 20_000_000_000).unwrap();
    env.svm.airdrop(&challenger.pubkey(), 20_000_000_000).unwrap();

    let reg_ix = ix_register_model(
        &env.program_id,
        &env.authority.pubkey(),
        &RegisterModelArgs {
            model_id: 3,
            ptq1_merkle_root: [0x66; 32],
            dim_m: 128,
            dim_k: 256,
            dim_n: 256,
            dim_r: 128,
            block_admissible_flag: 1,
            creator_royalty_pubkey: [0; 32],
            royalty_bps: 0,
        },
    );
    send_tx(&mut env.svm, &[reg_ix], &env.authority, &[&env.authority]);

    let user_usdc = create_token_account(
        &mut env.svm,
        token_program_address(),
        env.usdc_mint,
        user.pubkey(),
        5_000_000,
    );
    let challenger_dregg = create_token_account(
        &mut env.svm,
        token_2022_program_address(),
        env.dregg_mint,
        challenger.pubkey(),
        0,
    );

    // Job 0: Challenge erasure -> submit REAL 688 B ErasureReceipt -> verified & cleared!
    let sub0 = ix_submit_prompt_token(
        &env.program_id,
        &user.pubkey(),
        0,
        &user_usdc,
        &env.usdc_mint,
        &token_program_address(),
        &SubmitPromptArgs {
            model_id: 3,
            mode: JobMode::Optimistic as u8,
            escrow_amount: 1_000_000,
            payment_decimals: USDC_DECIMALS,
            prompt_is_cid: 0,
            slot_entropy: [0x44; 32],
            prompt_payload: b"erasure-test-0".to_vec(),
        },
    );
    send_tx(&mut env.svm, &[sub0], &user, &[&user]);
    let job0 = PromptJob::unpack(&env.svm.get_account(&job_pda(&env.program_id, 0).0).unwrap().data)
        .unwrap();
    let (m0_kp, _, _) = find_operator_by_pk(&env.operators, &job0.committee[0]);
    send_tx(
        &mut env.svm,
        &[ix_post_response(
            &env.program_id,
            &m0_kp.pubkey(),
            &PostResponseArgs {
                job_id: 0,
                gpu_worker: *gpu.pubkey().as_array(),
                settled_root: [0x12; 32],
                response_is_cid: 0,
                response_payload: b"resp-0".to_vec(),
            },
        )],
        m0_kp,
        &[m0_kp],
    );

    let target_op = Address::new_from_array(job0.committee[0]);
    let chal_ix = ix_challenge_erasure(
        &env.program_id,
        &challenger.pubkey(),
        0,
        &target_op,
        42,
        7,
    );
    let chal_cu = send_tx(&mut env.svm, &[chal_ix], &challenger, &[&challenger]);
    println!("[CU] challenge_erasure: {chal_cu}");

    let sub_rec_ix = ix_submit_erasure_receipt(
        &env.program_id,
        &m0_kp.pubkey(),
        0,
        FIXTURE_ERASURE,
    );
    let rec_cu = send_tx(&mut env.svm, &[sub_rec_ix], m0_kp, &[m0_kp]);
    println!("[CU] submit_erasure_receipt (real 688 B hfhss receipt): {rec_cu}");

    let job0_after =
        PromptJob::unpack(&env.svm.get_account(&job_pda(&env.program_id, 0).0).unwrap().data)
            .unwrap();
    assert_eq!(job0_after.status, JobStatus::Responded as u8);
    assert_eq!(job0_after.erasure_resolved, 1);

    // Job 1: Challenge erasure -> timeout -> slash offender 50% challenger / 50% treasury!
    let sub1 = ix_submit_prompt_token(
        &env.program_id,
        &user.pubkey(),
        1,
        &user_usdc,
        &env.usdc_mint,
        &token_program_address(),
        &SubmitPromptArgs {
            model_id: 3,
            mode: JobMode::Optimistic as u8,
            escrow_amount: 1_000_000,
            payment_decimals: USDC_DECIMALS,
            prompt_is_cid: 0,
            slot_entropy: [0x55; 32],
            prompt_payload: b"erasure-timeout-test".to_vec(),
        },
    );
    send_tx(&mut env.svm, &[sub1], &user, &[&user]);
    let job1 = PromptJob::unpack(&env.svm.get_account(&job_pda(&env.program_id, 1).0).unwrap().data)
        .unwrap();
    let (m1_kp, _, _) = find_operator_by_pk(&env.operators, &job1.committee[1]);
    send_tx(
        &mut env.svm,
        &[ix_post_response(
            &env.program_id,
            &m1_kp.pubkey(),
            &PostResponseArgs {
                job_id: 1,
                gpu_worker: *gpu.pubkey().as_array(),
                settled_root: [0x34; 32],
                response_is_cid: 0,
                response_payload: b"resp-1".to_vec(),
            },
        )],
        m1_kp,
        &[m1_kp],
    );

    let offender = Address::new_from_array(job1.committee[1]);
    let bond_before = OperatorBond::unpack(
        &env.svm
            .get_account(&operator_bond_pda(&env.program_id, &offender).0)
            .unwrap()
            .data,
    )
    .unwrap();
    send_tx(
        &mut env.svm,
        &[ix_challenge_erasure(
            &env.program_id,
            &challenger.pubkey(),
            1,
            &offender,
            99,
            1,
        )],
        &challenger,
        &[&challenger],
    );

    let slash_ix = ix_slash_erasure_timeout(
        &env.program_id,
        &challenger.pubkey(),
        1,
        &offender,
        &challenger_dregg,
        &env.treasury_dregg_ta,
        &env.dregg_mint,
    );
    // Reject before timeout!
    warp_slot(&mut env.svm, job1.submit_slot + 299);
    let _ = send_tx_err(&mut env.svm, &[slash_ix.clone()], &challenger, &[&challenger]);

    // Warp past erasure window -> 50% of bond slashed (half to challenger, half to treasury)!
    warp_slot(&mut env.svm, job1.submit_slot + 301);
    let slash_cu = send_tx(&mut env.svm, &[slash_ix], &challenger, &[&challenger]);
    println!("[CU] slash_erasure_timeout (50/50 Token-2022 slash): {slash_cu}");

    let expected_slash = bond_before.bonded_amount / 2;
    assert_eq!(token_balance(&env.svm, &challenger_dregg), expected_slash / 2);
    assert_eq!(
        token_balance(&env.svm, &env.treasury_dregg_ta),
        expected_slash - expected_slash / 2
    );
    let bond_after = OperatorBond::unpack(
        &env.svm
            .get_account(&operator_bond_pda(&env.program_id, &offender).0)
            .unwrap()
            .data,
    )
    .unwrap();
    assert_eq!(bond_after.bonded_amount, bond_before.bonded_amount - expected_slash);
    assert_eq!(bond_after.slashed_count, 1);
    assert_eq!(bond_after.epochs_clean, 0);
}

#[test]
fn e2e_winning_tile_r32_verification_and_ptq1_stacked_h_slashing() {
    let mut env = setup_env();
    let user = Keypair::new();
    let challenger = Keypair::new();
    env.svm.airdrop(&user.pubkey(), 20_000_000_000).unwrap();
    env.svm.airdrop(&challenger.pubkey(), 20_000_000_000).unwrap();

    // 1. Register real r=16 model from `winning_tile_r16.bin` and verify valid WinningTileProof on-chain!
    let root16: [u8; 32] = FIXTURE_TILE_R16[..32].try_into().unwrap();
    let bundle16_bytes = &FIXTURE_TILE_R16[32..];
    send_tx(
        &mut env.svm,
        &[ix_register_model(
            &env.program_id,
            &env.authority.pubkey(),
            &RegisterModelArgs {
                model_id: 10,
                ptq1_merkle_root: root16,
                dim_m: 16,
                dim_k: 32,
                dim_n: 32,
                dim_r: 16,
                block_admissible_flag: 1,
                creator_royalty_pubkey: [0; 32],
                royalty_bps: 0,
            },
        )],
        &env.authority,
        &[&env.authority],
    );
    let user_usdc = create_token_account(
        &mut env.svm,
        token_program_address(),
        env.usdc_mint,
        user.pubkey(),
        5_000_000,
    );
    send_tx(
        &mut env.svm,
        &[ix_submit_prompt_token(
            &env.program_id,
            &user.pubkey(),
            0,
            &user_usdc,
            &env.usdc_mint,
            &token_program_address(),
            &SubmitPromptArgs {
                model_id: 10,
                mode: JobMode::Optimistic as u8,
                escrow_amount: 1_000_000,
                payment_decimals: USDC_DECIMALS,
                prompt_is_cid: 0,
                slot_entropy: [0x61; 32],
                prompt_payload: b"tile-r16".to_vec(),
            },
        )],
        &user,
        &[&user],
    );
    for ix in build_proof_upload_ixs(
        &env.program_id,
        &user.pubkey(),
        0,
        ProofKind::WinningTileDispute,
        bundle16_bytes,
    ) {
        send_tx(&mut env.svm, &[ix], &user, &[&user]);
    }
    let mut dispute_ixs = compute_budget_ixs(1_400_000, 262_144).to_vec();
    dispute_ixs.push(ix_dispute_winning_tile(
        &env.program_id,
        &user.pubkey(),
        10,
        0,
        &Address::default(),
        None,
    ));
    let tile_cu = send_tx(&mut env.svm, &dispute_ixs, &user, &[&user]);
    println!("[CU] dispute_winning_tile (real r=16 WinningTileProof + block_admissible): {tile_cu}");

    // 2. Register PTQ1_0 r=128 model committing Walsh-Hadamard H_128 -> objective fraud slash on-chain!
    let bad_root: [u8; 32] = FIXTURE_INADMISSIBLE_H128[..32].try_into().unwrap();
    let bad_bundle_bytes = &FIXTURE_INADMISSIBLE_H128[32..];
    send_tx(
        &mut env.svm,
        &[ix_register_model(
            &env.program_id,
            &env.authority.pubkey(),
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
        &env.authority,
        &[&env.authority],
    );
    send_tx(
        &mut env.svm,
        &[ix_submit_prompt_token(
            &env.program_id,
            &user.pubkey(),
            1,
            &user_usdc,
            &env.usdc_mint,
            &token_program_address(),
            &SubmitPromptArgs {
                model_id: 11,
                mode: JobMode::Optimistic as u8,
                escrow_amount: 1_000_000,
                payment_decimals: USDC_DECIMALS,
                prompt_is_cid: 0,
                slot_entropy: [0x62; 32],
                prompt_payload: b"tile-h128-fraud".to_vec(),
            },
        )],
        &user,
        &[&user],
    );
    let job1 = PromptJob::unpack(&env.svm.get_account(&job_pda(&env.program_id, 1).0).unwrap().data)
        .unwrap();
    let offender = Address::new_from_array(job1.committee[0]);
    let challenger_dregg = create_token_account(
        &mut env.svm,
        token_2022_program_address(),
        env.dregg_mint,
        challenger.pubkey(),
        0,
    );
    for ix in build_proof_upload_ixs(
        &env.program_id,
        &challenger.pubkey(),
        1,
        ProofKind::WinningTileDispute,
        bad_bundle_bytes,
    ) {
        send_tx(&mut env.svm, &[ix], &challenger, &[&challenger]);
    }
    let mut fraud_ixs = compute_budget_ixs(1_400_000, 262_144).to_vec();
    fraud_ixs.push(ix_dispute_winning_tile(
        &env.program_id,
        &challenger.pubkey(),
        11,
        1,
        &offender,
        Some((&challenger_dregg, &env.treasury_dregg_ta, &env.dregg_mint)),
    ));
    let fraud_cu = send_tx(&mut env.svm, &fraud_ixs, &challenger, &[&challenger]);
    println!("[CU] dispute_winning_tile (PTQ1_0 r=128 Walsh-Hadamard H_128 Kronecker fraud slash): {fraud_cu}");
    assert!(token_balance(&env.svm, &challenger_dregg) > 0);
    let job1_after =
        PromptJob::unpack(&env.svm.get_account(&job_pda(&env.program_id, 1).0).unwrap().data)
            .unwrap();
    assert_eq!(job1_after.status, JobStatus::Slashed as u8);
}

// ===============================================================================================
// Descriptive Negative / Adversarial SBF VM Tests
// ===============================================================================================

#[test]
fn rejects_flipped_ring71_proof_byte() {
    let mut env = setup_env();
    let user = Keypair::new();
    env.svm.airdrop(&user.pubkey(), 30_000_000_000).unwrap();
    send_tx(
        &mut env.svm,
        &[ix_register_model(
            &env.program_id,
            &env.authority.pubkey(),
            &RegisterModelArgs {
                model_id: 20,
                ptq1_merkle_root: [0x11; 32],
                dim_m: 128,
                dim_k: 256,
                dim_n: 256,
                dim_r: 128,
                block_admissible_flag: 1,
                creator_royalty_pubkey: [0; 32],
                royalty_bps: 0,
            },
        )],
        &env.authority,
        &[&env.authority],
    );
    let user_usdc = create_token_account(
        &mut env.svm,
        token_program_address(),
        env.usdc_mint,
        user.pubkey(),
        2_000_000,
    );
    send_tx(
        &mut env.svm,
        &[ix_submit_prompt_token(
            &env.program_id,
            &user.pubkey(),
            0,
            &user_usdc,
            &env.usdc_mint,
            &token_program_address(),
            &SubmitPromptArgs {
                model_id: 20,
                mode: JobMode::EagerPqVfhe as u8,
                escrow_amount: 1_000_000,
                payment_decimals: USDC_DECIMALS,
                prompt_is_cid: 0,
                slot_entropy: [0x99; 32],
                prompt_payload: b"tampered-ring71".to_vec(),
            },
        )],
        &user,
        &[&user],
    );

    // Flip 1 bit in the final Golomb-Rice witness of the real Ring71 + OuterLab proof!
    let mut bad_proof = FIXTURE_OLAB_R1.to_vec();
    let last = bad_proof.len() - 10;
    bad_proof[last] ^= 0x01;

    for ix in build_proof_upload_ixs(
        &env.program_id,
        &user.pubkey(),
        0,
        ProofKind::Ring71OuterLab,
        &bad_proof,
    ) {
        send_tx(&mut env.svm, &[ix], &user, &[&user]);
    }

    let mut failed = false;
    for _ in 0..64 {
        env.svm.expire_blockhash();
        let mut ixs = compute_budget_ixs(1_400_000, 262_144).to_vec();
        ixs.push(ix_verify_ring71_step(&env.program_id, &user.pubkey(), 0, 2));
        let bh = env.svm.latest_blockhash();
        let msg = Message::new_with_blockhash(&ixs, Some(&user.pubkey()), &bh);
        let tx = Transaction::new(&[&user], msg, bh);
        if env.svm.send_transaction(tx).is_err() {
            failed = true;
            break;
        }
    }
    assert!(failed, "SBF verifier MUST reject flipped Ring71 proof byte!");
    let job = PromptJob::unpack(&env.svm.get_account(&job_pda(&env.program_id, 0).0).unwrap().data)
        .unwrap();
    assert_eq!(job.vfhe_verified, 0);
}

#[test]
fn rejects_forged_erasure_receipt() {
    let mut env = setup_env();
    let user = Keypair::new();
    let challenger = Keypair::new();
    let gpu = Keypair::new();
    env.svm.airdrop(&user.pubkey(), 10_000_000_000).unwrap();
    env.svm.airdrop(&challenger.pubkey(), 10_000_000_000).unwrap();
    send_tx(
        &mut env.svm,
        &[ix_register_model(
            &env.program_id,
            &env.authority.pubkey(),
            &RegisterModelArgs {
                model_id: 21,
                ptq1_merkle_root: [0x22; 32],
                dim_m: 128,
                dim_k: 256,
                dim_n: 256,
                dim_r: 128,
                block_admissible_flag: 1,
                creator_royalty_pubkey: [0; 32],
                royalty_bps: 0,
            },
        )],
        &env.authority,
        &[&env.authority],
    );
    let user_usdc = create_token_account(
        &mut env.svm,
        token_program_address(),
        env.usdc_mint,
        user.pubkey(),
        2_000_000,
    );
    send_tx(
        &mut env.svm,
        &[ix_submit_prompt_token(
            &env.program_id,
            &user.pubkey(),
            0,
            &user_usdc,
            &env.usdc_mint,
            &token_program_address(),
            &SubmitPromptArgs {
                model_id: 21,
                mode: JobMode::Optimistic as u8,
                escrow_amount: 1_000_000,
                payment_decimals: USDC_DECIMALS,
                prompt_is_cid: 0,
                slot_entropy: [0xAA; 32],
                prompt_payload: b"forged-erasure".to_vec(),
            },
        )],
        &user,
        &[&user],
    );
    let job = PromptJob::unpack(&env.svm.get_account(&job_pda(&env.program_id, 0).0).unwrap().data)
        .unwrap();
    let (m0_kp, _, _) = find_operator_by_pk(&env.operators, &job.committee[0]);
    send_tx(
        &mut env.svm,
        &[ix_post_response(
            &env.program_id,
            &m0_kp.pubkey(),
            &PostResponseArgs {
                job_id: 0,
                gpu_worker: *gpu.pubkey().as_array(),
                settled_root: [0x01; 32],
                response_is_cid: 0,
                response_payload: b"resp".to_vec(),
            },
        )],
        m0_kp,
        &[m0_kp],
    );
    let target_op = Address::new_from_array(job.committee[0]);
    send_tx(
        &mut env.svm,
        &[ix_challenge_erasure(
            &env.program_id,
            &challenger.pubkey(),
            0,
            &target_op,
            42,
            7,
        )],
        &challenger,
        &[&challenger],
    );

    // 1. All-zero forged receipt rejected.
    let zero_ix = ix_submit_erasure_receipt(&env.program_id, &m0_kp.pubkey(), 0, &[0u8; 688]);
    let _ = send_tx_err(&mut env.svm, &[zero_ix], m0_kp, &[m0_kp]);

    // 2. Single-bit flipped real receipt rejected.
    let mut flipped = FIXTURE_ERASURE.to_vec();
    flipped[100] ^= 0x01;
    let flip_ix = ix_submit_erasure_receipt(&env.program_id, &m0_kp.pubkey(), 0, &flipped);
    let _ = send_tx_err(&mut env.svm, &[flip_ix], m0_kp, &[m0_kp]);
}

#[test]
fn rejects_unbonded_operator() {
    let mut env = setup_env();
    let user = Keypair::new();
    let rogue = Keypair::new();
    env.svm.airdrop(&user.pubkey(), 10_000_000_000).unwrap();
    env.svm.airdrop(&rogue.pubkey(), 10_000_000_000).unwrap();

    send_tx(
        &mut env.svm,
        &[ix_register_model(
            &env.program_id,
            &env.authority.pubkey(),
            &RegisterModelArgs {
                model_id: 22,
                ptq1_merkle_root: [0x33; 32],
                dim_m: 128,
                dim_k: 256,
                dim_n: 256,
                dim_r: 128,
                block_admissible_flag: 1,
                creator_royalty_pubkey: [0; 32],
                royalty_bps: 0,
            },
        )],
        &env.authority,
        &[&env.authority],
    );
    let user_usdc = create_token_account(
        &mut env.svm,
        token_program_address(),
        env.usdc_mint,
        user.pubkey(),
        2_000_000,
    );
    send_tx(
        &mut env.svm,
        &[ix_submit_prompt_token(
            &env.program_id,
            &user.pubkey(),
            0,
            &user_usdc,
            &env.usdc_mint,
            &token_program_address(),
            &SubmitPromptArgs {
                model_id: 22,
                mode: JobMode::Optimistic as u8,
                escrow_amount: 1_000_000,
                payment_decimals: USDC_DECIMALS,
                prompt_is_cid: 0,
                slot_entropy: [0xBB; 32],
                prompt_payload: b"unbonded-test".to_vec(),
            },
        )],
        &user,
        &[&user],
    );

    // Unbonded rogue tries to post_response -> rejected!
    let rogue_ix = ix_post_response(
        &env.program_id,
        &rogue.pubkey(),
        &PostResponseArgs {
            job_id: 0,
            gpu_worker: *rogue.pubkey().as_array(),
            settled_root: [0xFF; 32],
            response_is_cid: 0,
            response_payload: b"fake".to_vec(),
        },
    );
    let _ = send_tx_err(&mut env.svm, &[rogue_ix], &rogue, &[&rogue]);
}

#[test]
fn rejects_premature_unbond_withdrawal() {
    let mut env = setup_env();
    let (op_kp, op_dregg_ta, _) = &env.operators[1];
    send_tx(
        &mut env.svm,
        &[ix_request_unbond(&env.program_id, &op_kp.pubkey(), 50_000_000_000)],
        op_kp,
        &[op_kp],
    );
    let bond = OperatorBond::unpack(
        &env.svm
            .get_account(&operator_bond_pda(&env.program_id, &op_kp.pubkey()).0)
            .unwrap()
            .data,
    )
    .unwrap();
    warp_slot(&mut env.svm, bond.unbond_ready_slot - 10);
    let w_ix = ix_withdraw_unbond(&env.program_id, &op_kp.pubkey(), op_dregg_ta, &env.dregg_mint);
    let _ = send_tx_err(&mut env.svm, &[w_ix], op_kp, &[op_kp]);
}

#[test]
fn rejects_early_optimistic_settle() {
    let mut env = setup_env();
    let user = Keypair::new();
    let gpu = Keypair::new();
    let creator = Keypair::new();
    env.svm.airdrop(&user.pubkey(), 10_000_000_000).unwrap();
    send_tx(
        &mut env.svm,
        &[ix_register_model(
            &env.program_id,
            &env.authority.pubkey(),
            &RegisterModelArgs {
                model_id: 23,
                ptq1_merkle_root: [0x44; 32],
                dim_m: 128,
                dim_k: 256,
                dim_n: 256,
                dim_r: 128,
                block_admissible_flag: 1,
                creator_royalty_pubkey: *creator.pubkey().as_array(),
                royalty_bps: 0,
            },
        )],
        &env.authority,
        &[&env.authority],
    );
    let user_usdc = create_token_account(
        &mut env.svm,
        token_program_address(),
        env.usdc_mint,
        user.pubkey(),
        2_000_000,
    );
    let gpu_usdc = create_token_account(
        &mut env.svm,
        token_program_address(),
        env.usdc_mint,
        gpu.pubkey(),
        0,
    );
    let creator_usdc = create_token_account(
        &mut env.svm,
        token_program_address(),
        env.usdc_mint,
        creator.pubkey(),
        0,
    );
    send_tx(
        &mut env.svm,
        &[ix_submit_prompt_token(
            &env.program_id,
            &user.pubkey(),
            0,
            &user_usdc,
            &env.usdc_mint,
            &token_program_address(),
            &SubmitPromptArgs {
                model_id: 23,
                mode: JobMode::Optimistic as u8,
                escrow_amount: 1_000_000,
                payment_decimals: USDC_DECIMALS,
                prompt_is_cid: 0,
                slot_entropy: [0xCC; 32],
                prompt_payload: b"early-settle".to_vec(),
            },
        )],
        &user,
        &[&user],
    );
    let job = PromptJob::unpack(&env.svm.get_account(&job_pda(&env.program_id, 0).0).unwrap().data)
        .unwrap();
    let (m0_kp, _, _) = find_operator_by_pk(&env.operators, &job.committee[0]);
    send_tx(
        &mut env.svm,
        &[ix_post_response(
            &env.program_id,
            &m0_kp.pubkey(),
            &PostResponseArgs {
                job_id: 0,
                gpu_worker: *gpu.pubkey().as_array(),
                settled_root: [0x11; 32],
                response_is_cid: 0,
                response_payload: b"ok".to_vec(),
            },
        )],
        m0_kp,
        &[m0_kp],
    );
    let c_addrs = [
        Address::new_from_array(job.committee[0]),
        Address::new_from_array(job.committee[1]),
        Address::new_from_array(job.committee[2]),
    ];
    let c_usdc = [
        find_operator_by_pk(&env.operators, &job.committee[0]).2,
        find_operator_by_pk(&env.operators, &job.committee[1]).2,
        find_operator_by_pk(&env.operators, &job.committee[2]).2,
    ];
    // Slot still inside challenge window -> MUST reject!
    let settle_ix = ix_settle_job_token(
        &env.program_id,
        23,
        0,
        &gpu_usdc,
        &c_usdc,
        &env.treasury_usdc_ta,
        &creator_usdc,
        &c_addrs,
        &env.usdc_mint,
        &token_program_address(),
    );
    let _ = send_tx_err(&mut env.svm, &[settle_ix], &user, &[&user]);
}

#[test]
fn rejects_stacked_h_zero_weight_tile_dispute() {
    let mut env = setup_env();
    let user = Keypair::new();
    let challenger = Keypair::new();
    env.svm.airdrop(&user.pubkey(), 20_000_000_000).unwrap();
    env.svm.airdrop(&challenger.pubkey(), 20_000_000_000).unwrap();

    // 1. Register an HONEST admissible PTQ1_0 r=128 model (`winning_tile_ptq1_r128.bin`).
    let honest_root: [u8; 32] = FIXTURE_TILE_PTQ1[..32].try_into().unwrap();
    let honest_bundle = TileDisputeBundle::from_bytes(&FIXTURE_TILE_PTQ1[32..]).unwrap();
    let TileOpeningKind::Ptq1(honest_open) = honest_bundle.opening else {
        panic!("expected Ptq1 opening");
    };
    let honest_pf = honest_bundle.proof.unwrap();

    send_tx(
        &mut env.svm,
        &[ix_register_model(
            &env.program_id,
            &env.authority.pubkey(),
            &RegisterModelArgs {
                model_id: 24,
                ptq1_merkle_root: honest_root,
                dim_m: 128,
                dim_k: 256,
                dim_n: 256,
                dim_r: 128,
                block_admissible_flag: 1,
                creator_royalty_pubkey: [0; 32],
                royalty_bps: 0,
            },
        )],
        &env.authority,
        &[&env.authority],
    );
    let user_usdc = create_token_account(
        &mut env.svm,
        token_program_address(),
        env.usdc_mint,
        user.pubkey(),
        2_000_000,
    );
    send_tx(
        &mut env.svm,
        &[ix_submit_prompt_token(
            &env.program_id,
            &user.pubkey(),
            0,
            &user_usdc,
            &env.usdc_mint,
            &token_program_address(),
            &SubmitPromptArgs {
                model_id: 24,
                mode: JobMode::Optimistic as u8,
                escrow_amount: 1_000_000,
                payment_decimals: USDC_DECIMALS,
                prompt_is_cid: 0,
                slot_entropy: [0xDD; 32],
                prompt_payload: b"false-fraud-attempt".to_vec(),
            },
        )],
        &user,
        &[&user],
    );
    let job = PromptJob::unpack(&env.svm.get_account(&job_pda(&env.program_id, 0).0).unwrap().data)
        .unwrap();
    let offender = Address::new_from_array(job.committee[0]);
    let challenger_dregg = create_token_account(
        &mut env.svm,
        token_2022_program_address(),
        env.dregg_mint,
        challenger.pubkey(),
        0,
    );

    // 1a. Malicious challenger tries to falsely accuse an HONEST admissible PTQ1_0 block -> REJECTED!
    let false_fraud = TileDisputeBundle {
        header: Header {
            sigma: [0; 32],
            eta: 0,
            root: [0; 32],
        },
        dims: Dims {
            m: 128,
            k: 256,
            n: 256,
            r: 128,
        },
        num_primes: 1,
        digest_mode: DigestMode::TurboShake256,
        target: u64::MAX,
        proof: None,
        opening: TileOpeningKind::InadmissiblePtq1Block {
            prime_idx: 0,
            bl: honest_pf.l,
            bj: honest_pf.j,
            off_diag_idx: 0,
            opening: Ptq1WeightOpening {
                blocks: honest_open.blocks,
                q: honest_open.q,
                path: honest_open.path,
            },
        },
    };
    for ix in build_proof_upload_ixs(
        &env.program_id,
        &challenger.pubkey(),
        0,
        ProofKind::WinningTileDispute,
        &false_fraud.to_bytes(),
    ) {
        send_tx(&mut env.svm, &[ix], &challenger, &[&challenger]);
    }
    let mut bad_slash_ixs = compute_budget_ixs(1_400_000, 262_144).to_vec();
    bad_slash_ixs.push(ix_dispute_winning_tile(
        &env.program_id,
        &challenger.pubkey(),
        24,
        0,
        &offender,
        Some((&challenger_dregg, &env.treasury_dregg_ta, &env.dregg_mint)),
    ));
    let _ = send_tx_err(&mut env.svm, &bad_slash_ixs, &challenger, &[&challenger]);
    assert_eq!(token_balance(&env.svm, &challenger_dregg), 0);

    // 1b. Submitting a tampered / zero-weight r=16 tile proof -> REJECTED!
    let root16: [u8; 32] = FIXTURE_TILE_R16[..32].try_into().unwrap();
    let mut tampered_r16 = TileDisputeBundle::from_bytes(&FIXTURE_TILE_R16[32..]).unwrap();
    if let TileOpeningKind::Registered(ref mut wo) = tampered_r16.opening {
        for strip in &mut wo.strips {
            for b in strip.iter_mut() {
                *b = 0; // Zero-weight forgery!
            }
        }
    }
    send_tx(
        &mut env.svm,
        &[ix_register_model(
            &env.program_id,
            &env.authority.pubkey(),
            &RegisterModelArgs {
                model_id: 25,
                ptq1_merkle_root: root16,
                dim_m: 16,
                dim_k: 32,
                dim_n: 32,
                dim_r: 16,
                block_admissible_flag: 1,
                creator_royalty_pubkey: [0; 32],
                royalty_bps: 0,
            },
        )],
        &env.authority,
        &[&env.authority],
    );
    send_tx(
        &mut env.svm,
        &[ix_submit_prompt_token(
            &env.program_id,
            &user.pubkey(),
            1,
            &user_usdc,
            &env.usdc_mint,
            &token_program_address(),
            &SubmitPromptArgs {
                model_id: 25,
                mode: JobMode::Optimistic as u8,
                escrow_amount: 1_000_000,
                payment_decimals: USDC_DECIMALS,
                prompt_is_cid: 0,
                slot_entropy: [0xEE; 32],
                prompt_payload: b"zero-weight-tile".to_vec(),
            },
        )],
        &user,
        &[&user],
    );
    for ix in build_proof_upload_ixs(
        &env.program_id,
        &user.pubkey(),
        1,
        ProofKind::WinningTileDispute,
        &tampered_r16.to_bytes(),
    ) {
        send_tx(&mut env.svm, &[ix], &user, &[&user]);
    }
    let mut zero_tile_ixs = compute_budget_ixs(1_400_000, 262_144).to_vec();
    zero_tile_ixs.push(ix_dispute_winning_tile(
        &env.program_id,
        &user.pubkey(),
        25,
        1,
        &Address::default(),
        None,
    ));
    let _ = send_tx_err(&mut env.svm, &zero_tile_ixs, &user, &[&user]);
}
