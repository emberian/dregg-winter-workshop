// SPDX-License-Identifier: Apache-2.0 OR MIT
//! End-to-end real Agave SBF VM (`LiteSVM`) integration, adversarial, and exact Compute Unit (CU)
//! test suite executing `target/deploy/dreggference_program.so` against real `dsig-v2` and
//! `hfhss` cryptographic proof fixtures and Token-2022 `$DREGG` (`XkeTX`).

use std::path::PathBuf;

use dreggference_sdk::{
    build_erasure_receipt_upload_ixs, build_proof_upload_ixs, compute_budget_ixs,
    dregg_mint_address, instructions_sysvar_address, ix_advance_operator_epoch,
    ix_append_proof_chunk, ix_bond_operator, ix_challenge_erasure, ix_close_proof_buffer,
    ix_dispute_winning_tile, ix_init_config, ix_post_response, ix_register_model,
    ix_request_unbond, ix_settle_job_sol, ix_settle_job_token, ix_slash_erasure_timeout,
    ix_submit_erasure_receipt, ix_submit_prompt_sol, ix_submit_prompt_token, ix_verify_ring71_step,
    ix_withdraw_unbond, job_pda, operator_bond_pda, operator_vault_pda, proof_buffer_pda,
    token_2022_program_address, token_program_address, verify_state_pda,
};
use dreggference_wire::erasure::{
    erasure_transcript_tag, settled_commits_root, ErasureReceipt, ERASURE_RECEIPT_BYTES,
};
use dreggference_wire::fp::{Ext5, Fp};
use dreggference_wire::outer_lab::outer_lab_statement_digest;
use dreggference_wire::pouw::{
    DigestMode, Dims, Header, Ptq1WeightOpening, TileDisputeBundle, TileOpeningKind,
};
use dreggference_wire::protocol::{
    compute_reputation_weight, ix as raw_ix, InitConfigArgs, JobMode, JobStatus, OperatorBond,
    PostResponseArgs, PromptJob, ProofBufferHeader, ProofKind, RegisterModelArgs, SubmitPromptArgs,
    VerifyStateHeader, DEFAULT_CUSTODIAN_BPS, DEFAULT_GPU_BPS, DEFAULT_SLASH_BPS,
    DEFAULT_TREASURY_BPS, DREGG_MINT,
};
use ed25519_dalek::SigningKey;
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_program_option::COption;
use solana_program_pack::Pack;
use solana_signer::Signer;
use solana_transaction::Transaction;
use spl_token_2022_interface::state::{
    Account as Token2022Account, AccountState, Mint as Token2022Mint,
};

const FIXTURE_OLAB_R1: &[u8] = include_bytes!("../../../tests/fixtures/ring71_outer_lab_r1.bin");
const FIXTURE_ERASURE: &[u8] = include_bytes!("../../../tests/fixtures/erasure_receipt_688b.bin");
const FIXTURE_TILE_R16: &[u8] = include_bytes!("../../../tests/fixtures/winning_tile_r16.bin");
const FIXTURE_TILE_PTQ1: &[u8] =
    include_bytes!("../../../tests/fixtures/winning_tile_ptq1_r128.bin");
const FIXTURE_INADMISSIBLE_H128: &[u8] =
    include_bytes!("../../../tests/fixtures/inadmissible_ptq1_stacked_h_r128.bin");

const DREGG_DECIMALS: u8 = 6;
const USDC_DECIMALS: u8 = 6;

struct TestEnv {
    svm: LiteSVM,
    program_id: Address,
    court_id: Address,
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
        panic!(
            "transaction failed: {:?}\nlogs:\n{}",
            e.err,
            e.meta.logs.join("\n")
        );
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

fn read_job(env: &TestEnv, id: u64) -> PromptJob {
    PromptJob::unpack(
        &env.svm
            .get_account(&job_pda(&env.program_id, id).0)
            .unwrap()
            .data,
    )
    .unwrap()
}

fn send_and_assign(
    svm: &mut LiteSVM,
    submit: &[Instruction],
    payer: &Keypair,
    signers: &[&Keypair],
) -> u64 {
    let cost = send_tx(svm, submit, payer, signers);
    let ix = submit.last().unwrap();
    let job = PromptJob::unpack(&svm.get_account(&ix.accounts[4].pubkey).unwrap().data).unwrap();
    assert_eq!(job.committee, [[0; 32]; 3]);
    svm.warp_to_slot(job.submit_slot + 3);
    let assign = dreggference_sdk::ix_assign_committee(&ix.program_id, job.job_id);
    cost + send_tx(svm, &[assign], payer, signers)
}

fn attested_response(
    env: &TestEnv,
    responder: &Address,
    args: &PostResponseArgs,
) -> Vec<Instruction> {
    let job = read_job(env, args.job_id);
    let digest = dreggference_wire::protocol::response_digest(
        env.program_id.as_array(),
        &job,
        args,
        &committee_heads(env, &job),
    );
    let signatures = job.committee.map(|key| {
        find_operator_by_pk(&env.operators, &key)
            .0
            .sign_message(&digest)
            .as_ref()
            .try_into()
            .unwrap()
    });
    vec![
        dreggference_sdk::ix_response_attestation(&env.program_id, &job, args, &committee_heads(env, &job), &signatures),
        ix_post_response(&env.program_id, responder, args, &job.committee),
    ]
}

fn setup_env() -> TestEnv {
    let mut svm = dreggference_node::chain::LiteSvmChainClient::new().svm;
    let program_id = Address::new_unique();
    let so_path = sbf_so_path();
    assert!(
        so_path.exists(),
        "SBF binary not found at {}; run cargo-build-sbf first",
        so_path.display()
    );
    svm.add_program_from_file(program_id, &so_path).unwrap();

    let court_id = Address::new_unique();
    svm.add_program_from_file(
        court_id,
        sbf_so_path().with_file_name("dreggference_col_dispute.so"),
    )
    .unwrap();
    let authority = Keypair::new();
    let metadata = dreggference_sdk::program_data_address(&program_id);
    let mut deployed = svm.get_account(&metadata).unwrap();
    deployed.data[12] = 1;
    deployed.data[13..45].copy_from_slice(authority.pubkey().as_ref());
    svm.set_account(metadata, deployed).unwrap();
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
            col_dispute_program_id: *court_id.as_array(),
            dregg_mint: DREGG_MINT,
            builder_treasury: *treasury.pubkey().as_array(),
            gpu_bps: DEFAULT_GPU_BPS,
            custodian_bps: DEFAULT_CUSTODIAN_BPS,
            treasury_bps: DEFAULT_TREASURY_BPS,
            slash_bps: DEFAULT_SLASH_BPS,
            unbond_slots: 1_512_000, // ~7 days at 400ms/slot
            challenge_window_slots: 150,
            erasure_window_slots: 300,
            max_bond_cap: 100_000_000_000,     // 100k $DREGG Sybil cap
            min_operator_bond: 10_000_000_000, // 10k $DREGG min bond
            dregg_decimals: DREGG_DECIMALS,
        },
    );
    let outsider = Keypair::new();
    svm.airdrop(&outsider.pubkey(), 100_000_000).unwrap();
    let mut unauthorized = init_ix.clone();
    unauthorized.accounts[0].pubkey = outsider.pubkey();
    send_tx_err(&mut svm, &[unauthorized], &outsider, &[&outsider]);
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
        let usdc_ta =
            create_token_account(&mut svm, token_program_address(), usdc_mint, kp.pubkey(), 0);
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
        court_id,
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

fn kp_signing_key(kp: &Keypair) -> SigningKey {
    let seed: [u8; 32] = kp.to_bytes()[..32].try_into().unwrap();
    SigningKey::from_bytes(&seed)
}

fn attest_erasure_core_for_committee(
    program: &Address,
    job_id: u64,
    core_bytes: &[u8],
    prev_commits: [[u8; 32]; 3],
    operators: &[(Keypair, Address, Address)],
    committee: &[[u8; 32]; 3],
) -> ErasureReceipt {
    let sk0 = kp_signing_key(&find_operator_by_pk(operators, &committee[0]).0);
    let sk1 = kp_signing_key(&find_operator_by_pk(operators, &committee[1]).0);
    let sk2 = kp_signing_key(&find_operator_by_pk(operators, &committee[2]).0);
    let mut core = ErasureReceipt::from_core_bytes(core_bytes).unwrap();
    core.realm = job_id;
    core.target = job_id;
    core.transcript_tags = core::array::from_fn(|i| {
        erasure_transcript_tag(i, job_id, job_id, &prev_commits, &core.commits, &core.pi)
    });
    core.attest_with_signing_keys(
        program.as_array(),
        job_id,
        prev_commits,
        &[&sk0, &sk1, &sk2],
    )
}

fn certificate_core(prev: [[u8; 32]; 3], realm: u64, target: u64) -> ErasureReceipt {
    let mut r = ErasureReceipt::from_core_bytes(FIXTURE_ERASURE).unwrap();
    r.realm = realm;
    r.target = target;
    r.prev_commits = prev;
    r.transcript_tags =
        core::array::from_fn(|i| erasure_transcript_tag(i, realm, target, &prev, &r.commits, &r.pi));
    r
}
fn member_liveness(
    env: &TestEnv,
    member: &Address,
    job_id: u64,
    heads: &[[u8; 32]; 3],
) -> Vec<Instruction> {
    let job = read_job(env, job_id);
    let r = certificate_core(*heads, job.job_id, job.job_id);
    let r = attest_erasure_core_for_committee(
        &env.program_id, job_id,
        &r.to_core_bytes(),
        *heads,
        &env.operators,
        &job.committee,
    );
    let i = job
        .committee
        .iter()
        .position(|pk| pk == member.as_array())
        .unwrap();
    dreggference_sdk::build_post_liveness(&env.program_id, member, job_id, &r, i)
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
    let mut epoch_clock = env.svm.get_sysvar::<Clock>();
    epoch_clock.epoch = 8;
    env.svm.set_sysvar(&epoch_clock);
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
    let _ = send_tx_err(
        &mut env.svm,
        std::slice::from_ref(&w_ix),
        whale_kp,
        &[whale_kp],
    );

    // Warp to exact ready slot -> withdrawal succeeds and returns all 250k $DREGG!
    warp_slot(&mut env.svm, bond.unbond_ready_slot);
    let before = token_balance(&env.svm, whale_dregg_ta);
    let w_cu = send_tx(&mut env.svm, &[w_ix], whale_kp, &[whale_kp]);
    println!("[CU] withdraw_unbond (Token-2022 transfer_checked): {w_cu}");
    assert_eq!(
        token_balance(&env.svm, whale_dregg_ta),
        before + 250_000_000_000
    );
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

            prompt_payload: b"encrypted-prompt-ciphertext-bytes".to_vec(),
        },
    );
    let sub_cu = {
        let instructions = (&[sub_ix]).to_vec();
        send_and_assign(&mut env.svm, &instructions, &user, &[&user])
    };
    println!("[CU] submit_prompt (SPL Token escrow + committee): {sub_cu}");

    let job = PromptJob::unpack(
        &env.svm
            .get_account(&job_pda(&env.program_id, 0).0)
            .unwrap()
            .data,
    )
    .unwrap();
    // Committee must be 3 distinct active operators!
    assert_ne!(job.committee[0], job.committee[1]);
    assert_ne!(job.committee[1], job.committee[2]);
    assert_ne!(job.committee[0], job.committee[2]);

    let (m0_kp, _, _) = find_operator_by_pk(&env.operators, &job.committee[0]);
    let post_ix = attested_response(
        &env,
        &m0_kp.pubkey(),
        &PostResponseArgs {
            realm: 0,
            target_episode: 0,
            job_id: 0,
            gpu_worker: *gpu.pubkey().as_array(),
            settled_root: [0x77; 32],
            response_is_cid: 0,
            response_payload: b"encrypted-completion-payload".to_vec(),
        },
    );
    let post_cu = send_tx(&mut env.svm, &post_ix, m0_kp, &[m0_kp]);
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
    let _ = send_tx_err(
        &mut env.svm,
        std::slice::from_ref(&settle_ix),
        &user,
        &[&user],
    );

    // Warp past challenge window -> exact 5% royalty + 70/15/15 split!
    warp_slot(&mut env.svm, job.submit_slot + 154);
    let settle_cu = send_tx(&mut env.svm, &[settle_ix], &user, &[&user]);
    println!("[CU] settle_job (USDC 70/15/15 + Private-LoRA royalty): {settle_cu}");

    // 1_000_000 * 5% = 50_000 creator royalty; net = 950_000
    // treasury = 15% of 950_000 = 142_500; custodians = 15% of 950_000 = 142_500 (47_500 each); gpu = 70% = 665_000
    assert_eq!(token_balance(&env.svm, &creator_usdc), 50_000);
    assert_eq!(token_balance(&env.svm, &env.treasury_usdc_ta), 142_500);
    assert_eq!(token_balance(&env.svm, &gpu_usdc), 665_000);
    let c_sum: u64 = cust_usdc_tas
        .iter()
        .map(|ta| token_balance(&env.svm, ta))
        .sum();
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

            prompt_payload: [0xCC; 32].to_vec(),
        },
    );
    {
        let instructions = (&[sub2_ix]).to_vec();
        send_and_assign(&mut env.svm, &instructions, &user, &[&user])
    };
    let job1 = PromptJob::unpack(
        &env.svm
            .get_account(&job_pda(&env.program_id, 1).0)
            .unwrap()
            .data,
    )
    .unwrap();
    let (m1_kp, _, _) = find_operator_by_pk(&env.operators, &job1.committee[0]);
    let post2_ix = attested_response(
        &env,
        &m1_kp.pubkey(),
        &PostResponseArgs {
            realm: 1,
            target_episode: 1,
            job_id: 1,
            gpu_worker: *gpu.pubkey().as_array(),
            settled_root: [0x88; 32],
            response_is_cid: 1,
            response_payload: [0xDD; 32].to_vec(),
        },
    );
    send_tx(&mut env.svm, &post2_ix, m1_kp, &[m1_kp]);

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
    let close = dreggference_sdk::ix_close_job(
        &env.program_id,
        &user.pubkey(),
        1,
        Some((&user_dregg, &env.dregg_mint, &token_2022_program_address())),
    );
    send_tx(
        &mut env.svm,
        &[close],
        &env.authority,
        &[&env.authority, &user],
    );
    for address in [
        job_pda(&env.program_id, 1).0,
        dreggference_sdk::job_escrow_pda(&env.program_id, 1).0,
    ] {
        assert!(env.svm.get_balance(&address).unwrap_or(0) == 0);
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
            escrow_amount: 0,
            payment_decimals: USDC_DECIMALS,
            prompt_is_cid: 0,

            prompt_payload: b"eager-pq-vfhe-prompt".to_vec(),
        },
    );
    {
        let instructions = (&[sub_ix]).to_vec();
        send_and_assign(&mut env.svm, &instructions, &user, &[&user])
    };

    let job = PromptJob::unpack(
        &env.svm
            .get_account(&job_pda(&env.program_id, 0).0)
            .unwrap()
            .data,
    )
    .unwrap();
    let expected_stmt_digest =
        outer_lab_statement_digest(FIXTURE_OLAB_R1).expect("canonical OuterLabStatement digest");
    let (m0_kp, _, _) = find_operator_by_pk(&env.operators, &job.committee[0]);
    let post_ix = attested_response(
        &env,
        &m0_kp.pubkey(),
        &PostResponseArgs {
            realm: 0,
            target_episode: 0,
            job_id: 0,
            gpu_worker: *gpu.pubkey().as_array(),
            settled_root: expected_stmt_digest,
            response_is_cid: 0,
            response_payload: b"eager-pq-vfhe-response".to_vec(),
        },
    );
    send_tx(&mut env.svm, &post_ix, m0_kp, &[m0_kp]);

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
    let _ = send_tx_err(
        &mut env.svm,
        std::slice::from_ref(&settle_ix),
        &user,
        &[&user],
    );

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
        let cu = send_tx(
            &mut env.svm,
            std::slice::from_ref(ix),
            uploader,
            &[uploader],
        );
        upload_cus.push(cu);
        if idx == 0 {
            println!(
                "[CU] init_proof_buffer ({} B total): {cu}",
                FIXTURE_OLAB_R1.len()
            );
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
    let mut phase = "InitLane";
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
        println!("[CU] verify_ring71_step #{step_idx} (budget={work_budget}): {cu} phase={phase}");
        assert!(
            cu <= 1_400_000,
            "verify_ring71_step #{step_idx} exceeded 1.4M CU: {cu}"
        );
        let st_acc = env
            .svm
            .get_account(&verify_state_pda(&env.program_id, 0, &uploader.pubkey()).0)
            .unwrap();
        let hdr = VerifyStateHeader::unpack(&st_acc.data).unwrap();
        use dreggference_wire::outer_lab::{OuterLabVerifyState, VerifyPhase};
        let state = OuterLabVerifyState::from_bytes(&st_acc.data[VerifyStateHeader::HEADER_LEN..VerifyStateHeader::HEADER_LEN + hdr.state_len as usize]).unwrap();
        phase = match &state.phase {
            VerifyPhase::InitLane(_) => "InitLane",
            VerifyPhase::InitAndJl => "InitAndJl",
            VerifyPhase::JlBeta(_) => "JlBeta",
            VerifyPhase::JlCombine(_) => "JlCombine",
            VerifyPhase::RoundFoldInit => "RoundFoldInit",
            VerifyPhase::RoundFoldCols(_) => "RoundFoldCols",
            VerifyPhase::FinalInit => "FinalInit",
            VerifyPhase::FinalUnpack(_) => "FinalUnpack",
            VerifyPhase::FinalCols(_) => "FinalCols",
            VerifyPhase::Verified => "Verified",
        };
        if hdr.verified == 1 {
            break;
        }
    }
    assert!(step_cus.len() <= 64);
    let max_step_cu = *step_cus.iter().max().unwrap();
    let total_verify_cu: u64 = step_cus.iter().sum();
    println!(
        "[CU] Ring71 + OuterLab SBF verification COMPLETE: {} steps, max_step={} CU, total={} CU",
        step_cus.len(),
        max_step_cu,
        total_verify_cu
    );

    let job_after = PromptJob::unpack(
        &env.svm
            .get_account(&job_pda(&env.program_id, 0).0)
            .unwrap()
            .data,
    )
    .unwrap();
    assert_eq!(job_after.vfhe_verified, 1);

    send_tx(&mut env.svm, &[settle_ix], &user, &[&user]);
    assert_eq!(read_job(&env, 0).status, JobStatus::Settled as u8);
    assert_eq!(token_balance(&env.svm, &gpu_usdc), 0);
    assert_eq!(token_balance(&env.svm, &env.treasury_usdc_ta), 0);

    // Close ProofBuffer + VerifyState and verify rent reclamation!
    let bal_before = env.svm.get_account(&uploader.pubkey()).unwrap().lamports;
    let close_ix = ix_close_proof_buffer(&env.program_id, &uploader.pubkey(), 0, true);
    let close_cu = send_tx(&mut env.svm, &[close_ix], uploader, &[uploader]);
    println!("[CU] close_proof_buffer (reclaim buffer + state rent): {close_cu}");
    let bal_after = env.svm.get_account(&uploader.pubkey()).unwrap().lamports;
    assert!(
        bal_after > bal_before,
        "expected rent lamports to be reclaimed"
    );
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
    let gpu = Keypair::new();
    env.svm.airdrop(&user.pubkey(), 20_000_000_000).unwrap();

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
    let user_dregg = create_token_account(
        &mut env.svm,
        token_2022_program_address(),
        env.dregg_mint,
        user.pubkey(),
        0,
    );

    // Job 0: Prompt owner challenges erasure -> submit REAL 1,072 B attested ErasureReceipt -> verified & state root chained!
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

            prompt_payload: b"erasure-test-0".to_vec(),
        },
    );
    {
        let instructions = (&[sub0]).to_vec();
        send_and_assign(&mut env.svm, &instructions, &user, &[&user])
    };
    let job0 = PromptJob::unpack(
        &env.svm
            .get_account(&job_pda(&env.program_id, 0).0)
            .unwrap()
            .data,
    )
    .unwrap();
    let prev_commits = job0.committee;
    let initial_settled_root =
        certificate_core(prev_commits, 0, 0).attestation_digest(env.program_id.as_array(), 0);
    let (m0_kp, _, _) = find_operator_by_pk(&env.operators, &job0.committee[0]);
    {
        let instructions = (&attested_response(
            &env,
            &m0_kp.pubkey(),
            &PostResponseArgs {
                realm: 0,
                target_episode: 0,
                job_id: 0,
                gpu_worker: *gpu.pubkey().as_array(),
                settled_root: initial_settled_root,
                response_is_cid: 0,
                response_payload: b"resp-0".to_vec(),
            },
        ))
            .to_vec();
        send_tx(&mut env.svm, &instructions, m0_kp, &[m0_kp])
    };

    let chal_ix = ix_challenge_erasure(
        &env.program_id,
        &user.pubkey(),
        0,
        &read_job(&env, 0).committee,
    );
    let chal_cu = send_tx(&mut env.svm, &[chal_ix], &user, &[&user]);
    println!("[CU] challenge_erasure: {chal_cu}");

    let attested = attest_erasure_core_for_committee(
        &env.program_id, 0,
        FIXTURE_ERASURE,
        prev_commits,
        &env.operators,
        &job0.committee,
    );
    let attested_bytes = attested.to_bytes();
    assert_eq!(attested_bytes.len(), ERASURE_RECEIPT_BYTES);
    for up_ix in
        build_erasure_receipt_upload_ixs(&env.program_id, &m0_kp.pubkey(), 0, &attested_bytes)
    {
        send_tx(&mut env.svm, &[up_ix], m0_kp, &[m0_kp]);
    }
    let mut sub_rec_ixs = compute_budget_ixs(1_400_000, 262_144).to_vec();
    sub_rec_ixs.push(ix_submit_erasure_receipt(
        &env.program_id,
        &m0_kp.pubkey(),
        0,
        &read_job(&env, 0).committee,
    ));
    let rec_cu = send_tx(&mut env.svm, &sub_rec_ixs, m0_kp, &[m0_kp]);
    println!("[CU] submit_erasure_receipt (real 1,072 B 3-of-3 Ed25519 + chained hfhss receipt): {rec_cu}");
    assert!(rec_cu <= 1_400_000);
    let close_rec_ix = ix_close_proof_buffer(&env.program_id, &m0_kp.pubkey(), 0, false);
    send_tx(&mut env.svm, &[close_rec_ix], m0_kp, &[m0_kp]);

    let job0_after = PromptJob::unpack(
        &env.svm
            .get_account(&job_pda(&env.program_id, 0).0)
            .unwrap()
            .data,
    )
    .unwrap();
    assert_eq!(job0_after.status, JobStatus::Responded as u8);
    assert_eq!(job0_after.erasure_resolved, 1);
    assert_eq!(
        job0_after.settled_root,
        settled_commits_root(&attested.commits)
    );

    // Job 1: Prompt owner challenges erasure -> timeout -> slash offender 50% challenger / 50% treasury!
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

            prompt_payload: b"erasure-timeout-test".to_vec(),
        },
    );
    {
        let instructions = (&[sub1]).to_vec();
        send_and_assign(&mut env.svm, &instructions, &user, &[&user])
    };
    let job1 = PromptJob::unpack(
        &env.svm
            .get_account(&job_pda(&env.program_id, 1).0)
            .unwrap()
            .data,
    )
    .unwrap();
    let (m1_kp, _, _) = find_operator_by_pk(&env.operators, &job1.committee[1]);
    {
        let instructions = (&attested_response(
            &env,
            &m1_kp.pubkey(),
            &PostResponseArgs {
                realm: 1,
                target_episode: 1,
                job_id: 1,
                gpu_worker: *gpu.pubkey().as_array(),
                settled_root: certificate_core(job1.committee, 1, 1)
                    .attestation_digest(env.program_id.as_array(), 1),
                response_is_cid: 0,
                response_payload: b"resp-1".to_vec(),
            },
        ))
            .to_vec();
        send_tx(&mut env.svm, &instructions, m1_kp, &[m1_kp])
    };

    let offender = Address::new_from_array(job1.committee[1]);
    let bond_before = OperatorBond::unpack(
        &env.svm
            .get_account(&operator_bond_pda(&env.program_id, &offender).0)
            .unwrap()
            .data,
    )
    .unwrap();
    {
        let instructions = (&[ix_challenge_erasure(
            &env.program_id,
            &user.pubkey(),
            1,
            &read_job(&env, 1).committee,
        )])
            .to_vec();
        send_tx(&mut env.svm, &instructions, &user, &[&user])
    };

    let slash_ix = ix_slash_erasure_timeout(
        &env.program_id,
        &user.pubkey(),
        1,
        &read_job(&env, 1).committee,
        &user_dregg,
        &env.treasury_dregg_ta,
        &env.dregg_mint,
    );
    for pk in job1
        .committee
        .iter()
        .filter(|pk| *pk != offender.as_array())
    {
        let signer = &find_operator_by_pk(&env.operators, pk).0;
        let live = member_liveness(&env, &signer.pubkey(), 1, &job1.committee);
        send_tx(&mut env.svm, &live, signer, &[signer]);
    }
    // Reject before timeout!
    let challenged_at = read_job(&env, 1).erasure_challenge_slot;
    warp_slot(&mut env.svm, challenged_at + 299);
    let _ = send_tx_err(
        &mut env.svm,
        std::slice::from_ref(&slash_ix),
        &user,
        &[&user],
    );

    // Warp past erasure window -> 50% of bond slashed (half to challenger, half to treasury)!
    warp_slot(&mut env.svm, challenged_at + 300);
    let slash_cu = send_tx(&mut env.svm, &[slash_ix], &user, &[&user]);
    println!("[CU] slash_erasure_timeout (50/50 Token-2022 slash): {slash_cu}");

    let expected_slash = bond_before.bonded_amount / 2;
    assert_eq!(token_balance(&env.svm, &user_dregg), expected_slash / 2);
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
    assert_eq!(
        bond_after.bonded_amount,
        bond_before.bonded_amount - expected_slash
    );
    assert_eq!(bond_after.slashed_count, 1);
    assert_eq!(bond_after.epochs_clean, 0);
    let before = token_balance(&env.svm, &user_usdc);
    let refund = dreggference_sdk::ix_refund_slashed_job(
        &env.program_id,
        &user.pubkey(),
        1,
        Some((&user_usdc, &env.usdc_mint, &token_program_address())),
    );
    send_tx(&mut env.svm, std::slice::from_ref(&refund), &user, &[&user]);
    assert_eq!(
        token_balance(&env.svm, &user_usdc) - before,
        job1.escrow_amount
    );
    send_tx_err(&mut env.svm, &[refund], &user, &[&user]);
}

#[test]
fn e2e_winning_tile_r32_verification_and_ptq1_stacked_h_slashing() {
    let mut env = setup_env();
    let user = Keypair::new();
    let challenger = Keypair::new();
    env.svm.airdrop(&user.pubkey(), 20_000_000_000).unwrap();
    env.svm
        .airdrop(&challenger.pubkey(), 20_000_000_000)
        .unwrap();

    // Register the fixture and reject a noncanonical admissibility flag.
    let root16: [u8; 32] = FIXTURE_TILE_R16[..32].try_into().unwrap();
    let bundle16_bytes = &FIXTURE_TILE_R16[32..];
    let mut registration = RegisterModelArgs {
        model_id: 10,
        ptq1_merkle_root: root16,
        dim_m: 16,
        dim_k: 32,
        dim_n: 32,
        dim_r: 16,
        block_admissible_flag: 2,
        creator_royalty_pubkey: [0; 32],
        royalty_bps: 0,
    };
    let register = |args: &RegisterModelArgs| ix_register_model(&env.program_id, &env.authority.pubkey(), args);
    send_tx_err(
        &mut env.svm,
        &[register(&registration)],
        &env.authority,
        &[&env.authority],
    );
    registration.block_admissible_flag = 1;
    send_tx(
        &mut env.svm,
        &[register(&registration)],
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
    {
        let instructions = (&[ix_submit_prompt_token(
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

                prompt_payload: b"tile-r16".to_vec(),
            },
        )])
            .to_vec();
        send_and_assign(&mut env.svm, &instructions, &user, &[&user])
    };
    let job0 = PromptJob::unpack(
        &env.svm
            .get_account(&job_pda(&env.program_id, 0).0)
            .unwrap()
            .data,
    )
    .unwrap();
    let (m0_kp, _, _) = find_operator_by_pk(&env.operators, &job0.committee[0]);
    {
        let instructions = (&attested_response(
            &env,
            &m0_kp.pubkey(),
            &PostResponseArgs {
                realm: 0,
                target_episode: 0,
                job_id: 0,
                gpu_worker: *m0_kp.pubkey().as_array(),
                settled_root: [0xA1; 32],
                response_is_cid: 0,
                response_payload: b"tile-r16-resp".to_vec(),
            },
        ))
            .to_vec();
        send_tx(&mut env.svm, &instructions, m0_kp, &[m0_kp])
    };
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
    send_tx_err(&mut env.svm, &dispute_ixs, &user, &[&user]);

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
    {
        let instructions = (&[ix_submit_prompt_sol(
            &env.program_id,
            &user.pubkey(),
            1,
            &SubmitPromptArgs {
                model_id: 11,
                mode: JobMode::Optimistic as u8,
                escrow_amount: 1_000_000,
                payment_decimals: USDC_DECIMALS,
                prompt_is_cid: 0,

                prompt_payload: b"tile-h128-fraud".to_vec(),
            },
        )])
            .to_vec();
        send_and_assign(&mut env.svm, &instructions, &user, &[&user])
    };
    let job1 = PromptJob::unpack(
        &env.svm
            .get_account(&job_pda(&env.program_id, 1).0)
            .unwrap()
            .data,
    )
    .unwrap();
    let (offender_kp, _, _) = find_operator_by_pk(&env.operators, &job1.committee[0]);
    let offender = offender_kp.pubkey();
    {
        let instructions = (&attested_response(
            &env,
            &offender,
            &PostResponseArgs {
                realm: 1,
                target_episode: 1,
                job_id: 1,
                gpu_worker: *offender.as_array(),
                settled_root: [0xB2; 32],
                response_is_cid: 0,
                response_payload: b"inadmissible-h128-resp".to_vec(),
            },
        ))
            .to_vec();
        send_tx(&mut env.svm, &instructions, offender_kp, &[offender_kp])
    };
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
    assert!(fraud_cu < 1_000_000);
    assert!(token_balance(&env.svm, &challenger_dregg) > 0);
    let job1_after = PromptJob::unpack(
        &env.svm
            .get_account(&job_pda(&env.program_id, 1).0)
            .unwrap()
            .data,
    )
    .unwrap();
    assert_eq!(job1_after.status, JobStatus::Slashed as u8);
    let model_account = env
        .svm
        .get_account(&dreggference_sdk::model_pda(&env.program_id, 11).0)
        .unwrap();
    let model = dreggference_wire::protocol::ModelRecord::unpack(&model_account.data).unwrap();
    assert_eq!(model.block_admissible_flag, 0);
    let before = env.svm.get_balance(&user.pubkey()).unwrap();
    let refund = dreggference_sdk::ix_refund_slashed_job(&env.program_id, &user.pubkey(), 1, None);
    send_tx(&mut env.svm, &[refund], &challenger, &[&challenger, &user]);
    assert_eq!(
        env.svm.get_balance(&user.pubkey()).unwrap() - before,
        job1_after.escrow_amount
    );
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
    {
        let instructions = (&[ix_submit_prompt_token(
            &env.program_id,
            &user.pubkey(),
            0,
            &user_usdc,
            &env.usdc_mint,
            &token_program_address(),
            &SubmitPromptArgs {
                model_id: 20,
                mode: JobMode::EagerPqVfhe as u8,
                escrow_amount: 0,
                payment_decimals: USDC_DECIMALS,
                prompt_is_cid: 0,

                prompt_payload: b"tampered-ring71".to_vec(),
            },
        )])
            .to_vec();
        send_and_assign(&mut env.svm, &instructions, &user, &[&user])
    };

    let job0 = PromptJob::unpack(
        &env.svm
            .get_account(&job_pda(&env.program_id, 0).0)
            .unwrap()
            .data,
    )
    .unwrap();
    let (m0_kp, _, _) = find_operator_by_pk(&env.operators, &job0.committee[0]);
    {
        let instructions = (&attested_response(
            &env,
            &m0_kp.pubkey(),
            &PostResponseArgs {
                realm: 0,
                target_episode: 0,
                job_id: 0,
                gpu_worker: *m0_kp.pubkey().as_array(),
                settled_root: outer_lab_statement_digest(FIXTURE_OLAB_R1).unwrap(),
                response_is_cid: 0,
                response_payload: b"tampered-ring71-resp".to_vec(),
            },
        ))
            .to_vec();
        send_tx(&mut env.svm, &instructions, m0_kp, &[m0_kp])
    };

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
    assert!(
        failed,
        "SBF verifier MUST reject flipped Ring71 proof byte!"
    );
    let job = PromptJob::unpack(
        &env.svm
            .get_account(&job_pda(&env.program_id, 0).0)
            .unwrap()
            .data,
    )
    .unwrap();
    assert_eq!(job.vfhe_verified, 0);
}

#[test]
fn rejects_forged_erasure_receipt() {
    let mut env = setup_env();
    let user = Keypair::new();
    let gpu = Keypair::new();
    env.svm.airdrop(&user.pubkey(), 10_000_000_000).unwrap();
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
    {
        let instructions = (&[ix_submit_prompt_token(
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

                prompt_payload: b"forged-erasure".to_vec(),
            },
        )])
            .to_vec();
        send_and_assign(&mut env.svm, &instructions, &user, &[&user])
    };
    let job = PromptJob::unpack(
        &env.svm
            .get_account(&job_pda(&env.program_id, 0).0)
            .unwrap()
            .data,
    )
    .unwrap();
    let prev_commits = job.committee;
    let (m0_kp, _, _) = find_operator_by_pk(&env.operators, &job.committee[0]);
    {
        let instructions = (&attested_response(
            &env,
            &m0_kp.pubkey(),
            &PostResponseArgs {
                realm: 0,
                target_episode: 0,
                job_id: 0,
                gpu_worker: *gpu.pubkey().as_array(),
                settled_root: certificate_core(prev_commits, 0, 0).attestation_digest(env.program_id.as_array(), 0),
                response_is_cid: 0,
                response_payload: b"resp".to_vec(),
            },
        ))
            .to_vec();
        send_tx(&mut env.svm, &instructions, m0_kp, &[m0_kp])
    };
    {
        let instructions = (&[ix_challenge_erasure(
            &env.program_id,
            &user.pubkey(),
            0,
            &read_job(&env, 0).committee,
        )])
            .to_vec();
        send_tx(&mut env.svm, &instructions, &user, &[&user])
    };

    // 1. All-zero 1,072 B forged receipt rejected.
    for up_ix in build_erasure_receipt_upload_ixs(
        &env.program_id,
        &m0_kp.pubkey(),
        0,
        &[0u8; ERASURE_RECEIPT_BYTES],
    ) {
        send_tx(&mut env.svm, &[up_ix], m0_kp, &[m0_kp]);
    }
    let mut sub_ixs = compute_budget_ixs(1_400_000, 262_144).to_vec();
    sub_ixs.push(ix_submit_erasure_receipt(
        &env.program_id,
        &m0_kp.pubkey(),
        0,
        &read_job(&env, 0).committee,
    ));
    let _ = send_tx_err(&mut env.svm, &sub_ixs, m0_kp, &[m0_kp]);
    send_tx(
        &mut env.svm,
        &[ix_close_proof_buffer(
            &env.program_id,
            &m0_kp.pubkey(),
            0,
            false,
        )],
        m0_kp,
        &[m0_kp],
    );

    // 2. Single-bit flipped real 1,072 B attested receipt rejected (both core byte & signature byte),
    //    AND passing Instructions sysvar without a matching Ed25519SigVerify precompile ix is ALSO rejected!
    let valid_attested = attest_erasure_core_for_committee(
        &env.program_id, 0,
        FIXTURE_ERASURE,
        prev_commits,
        &env.operators,
        &job.committee,
    );
    for up_ix in build_erasure_receipt_upload_ixs(
        &env.program_id,
        &m0_kp.pubkey(),
        0,
        &valid_attested.to_bytes(),
    ) {
        send_tx(&mut env.svm, &[up_ix], m0_kp, &[m0_kp]);
    }
    let mut missing_precompile_ix = ix_submit_erasure_receipt(
        &env.program_id,
        &m0_kp.pubkey(),
        0,
        &read_job(&env, 0).committee,
    );
    missing_precompile_ix
        .accounts
        .push(AccountMeta::new_readonly(
            instructions_sysvar_address(),
            false,
        ));
    let _ = send_tx_err(&mut env.svm, &[missing_precompile_ix], m0_kp, &[m0_kp]);
    send_tx(
        &mut env.svm,
        &[ix_close_proof_buffer(
            &env.program_id,
            &m0_kp.pubkey(),
            0,
            false,
        )],
        m0_kp,
        &[m0_kp],
    );

    for flip_idx in [100usize, ERASURE_RECEIPT_BYTES - 5] {
        let mut flipped = valid_attested.to_bytes();
        flipped[flip_idx] ^= 0x01;
        for up_ix in build_erasure_receipt_upload_ixs(&env.program_id, &m0_kp.pubkey(), 0, &flipped)
        {
            send_tx(&mut env.svm, &[up_ix], m0_kp, &[m0_kp]);
        }
        let _ = send_tx_err(&mut env.svm, &sub_ixs, m0_kp, &[m0_kp]);
        send_tx(
            &mut env.svm,
            &[ix_close_proof_buffer(
                &env.program_id,
                &m0_kp.pubkey(),
                0,
                false,
            )],
            m0_kp,
            &[m0_kp],
        );
    }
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
    {
        let instructions = (&[ix_submit_prompt_token(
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

                prompt_payload: b"unbonded-test".to_vec(),
            },
        )])
            .to_vec();
        send_and_assign(&mut env.svm, &instructions, &user, &[&user])
    };

    // Unbonded rogue tries to post_response -> rejected!
    let rogue_ix = attested_response(
        &env,
        &rogue.pubkey(),
        &PostResponseArgs {
            realm: 0,
            target_episode: 0,
            job_id: 0,
            gpu_worker: *rogue.pubkey().as_array(),
            settled_root: [0xFF; 32],
            response_is_cid: 0,
            response_payload: b"fake".to_vec(),
        },
    );
    let _ = send_tx_err(&mut env.svm, &rogue_ix, &rogue, &[&rogue]);
}

#[test]
fn rejects_premature_unbond_withdrawal() {
    let mut env = setup_env();
    let (op_kp, op_dregg_ta, _) = &env.operators[1];
    send_tx(
        &mut env.svm,
        &[ix_request_unbond(
            &env.program_id,
            &op_kp.pubkey(),
            50_000_000_000,
        )],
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
    let w_ix = ix_withdraw_unbond(
        &env.program_id,
        &op_kp.pubkey(),
        op_dregg_ta,
        &env.dregg_mint,
    );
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
    {
        let instructions = (&[ix_submit_prompt_token(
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

                prompt_payload: b"early-settle".to_vec(),
            },
        )])
            .to_vec();
        send_and_assign(&mut env.svm, &instructions, &user, &[&user])
    };
    let job = PromptJob::unpack(
        &env.svm
            .get_account(&job_pda(&env.program_id, 0).0)
            .unwrap()
            .data,
    )
    .unwrap();
    let (m0_kp, _, _) = find_operator_by_pk(&env.operators, &job.committee[0]);
    {
        let instructions = (&attested_response(
            &env,
            &m0_kp.pubkey(),
            &PostResponseArgs {
                realm: 0,
                target_episode: 0,
                job_id: 0,
                gpu_worker: *gpu.pubkey().as_array(),
                settled_root: [0x11; 32],
                response_is_cid: 0,
                response_payload: b"ok".to_vec(),
            },
        ))
            .to_vec();
        send_tx(&mut env.svm, &instructions, m0_kp, &[m0_kp])
    };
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
    env.svm
        .airdrop(&challenger.pubkey(), 20_000_000_000)
        .unwrap();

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
    {
        let instructions = (&[ix_submit_prompt_token(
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

                prompt_payload: b"false-fraud-attempt".to_vec(),
            },
        )])
            .to_vec();
        send_and_assign(&mut env.svm, &instructions, &user, &[&user])
    };
    let job = PromptJob::unpack(
        &env.svm
            .get_account(&job_pda(&env.program_id, 0).0)
            .unwrap()
            .data,
    )
    .unwrap();
    let (offender_kp, _, _) = find_operator_by_pk(&env.operators, &job.committee[0]);
    let offender = offender_kp.pubkey();
    {
        let instructions = (&attested_response(
            &env,
            &offender,
            &PostResponseArgs {
                realm: 0,
                target_episode: 0,
                job_id: 0,
                gpu_worker: *offender.as_array(),
                settled_root: [0x51; 32],
                response_is_cid: 0,
                response_payload: b"honest-ptq1-resp".to_vec(),
            },
        ))
            .to_vec();
        send_tx(&mut env.svm, &instructions, offender_kp, &[offender_kp])
    };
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
    {
        let instructions = (&[ix_submit_prompt_token(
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

                prompt_payload: b"zero-weight-tile".to_vec(),
            },
        )])
            .to_vec();
        send_and_assign(&mut env.svm, &instructions, &user, &[&user])
    };
    let job1 = PromptJob::unpack(
        &env.svm
            .get_account(&job_pda(&env.program_id, 1).0)
            .unwrap()
            .data,
    )
    .unwrap();
    let (m1_kp, _, _) = find_operator_by_pk(&env.operators, &job1.committee[0]);
    {
        let instructions = (&attested_response(
            &env,
            &m1_kp.pubkey(),
            &PostResponseArgs {
                realm: 1,
                target_episode: 1,
                job_id: 1,
                gpu_worker: *m1_kp.pubkey().as_array(),
                settled_root: [0x52; 32],
                response_is_cid: 0,
                response_payload: b"zero-tile-resp".to_vec(),
            },
        ))
            .to_vec();
        send_tx(&mut env.svm, &instructions, m1_kp, &[m1_kp])
    };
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

#[test]
fn rejects_dispute_on_open_or_already_slashed_job() {
    let mut env = setup_env();
    let user = Keypair::new();
    let challenger = Keypair::new();
    env.svm.airdrop(&user.pubkey(), 20_000_000_000).unwrap();
    env.svm
        .airdrop(&challenger.pubkey(), 20_000_000_000)
        .unwrap();

    let bad_root: [u8; 32] = FIXTURE_INADMISSIBLE_H128[..32].try_into().unwrap();
    let bad_bundle_bytes = &FIXTURE_INADMISSIBLE_H128[32..];
    send_tx(
        &mut env.svm,
        &[ix_register_model(
            &env.program_id,
            &env.authority.pubkey(),
            &RegisterModelArgs {
                model_id: 31,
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
    let user_usdc = create_token_account(
        &mut env.svm,
        token_program_address(),
        env.usdc_mint,
        user.pubkey(),
        2_000_000,
    );
    let challenger_dregg = create_token_account(
        &mut env.svm,
        token_2022_program_address(),
        env.dregg_mint,
        challenger.pubkey(),
        0,
    );
    {
        let instructions = (&[ix_submit_prompt_token(
            &env.program_id,
            &user.pubkey(),
            0,
            &user_usdc,
            &env.usdc_mint,
            &token_program_address(),
            &SubmitPromptArgs {
                model_id: 31,
                mode: JobMode::Optimistic as u8,
                escrow_amount: 1_000_000,
                payment_decimals: USDC_DECIMALS,
                prompt_is_cid: 0,

                prompt_payload: b"audit1-framing-guard".to_vec(),
            },
        )])
            .to_vec();
        send_and_assign(&mut env.svm, &instructions, &user, &[&user])
    };
    let job = PromptJob::unpack(
        &env.svm
            .get_account(&job_pda(&env.program_id, 0).0)
            .unwrap()
            .data,
    )
    .unwrap();
    let (responder_kp, _, _) = find_operator_by_pk(&env.operators, &job.committee[0]);
    let responder_pk = responder_kp.pubkey();
    let bystander_pk = Address::new_from_array(job.committee[1]);

    for ix in build_proof_upload_ixs(
        &env.program_id,
        &challenger.pubkey(),
        0,
        ProofKind::WinningTileDispute,
        bad_bundle_bytes,
    ) {
        send_tx(&mut env.svm, &[ix], &challenger, &[&challenger]);
    }

    // 1. Framing an Open job BEFORE any operator calls post_response MUST fail!
    let mut open_slash_ixs = compute_budget_ixs(1_400_000, 262_144).to_vec();
    open_slash_ixs.push(ix_dispute_winning_tile(
        &env.program_id,
        &challenger.pubkey(),
        31,
        0,
        &responder_pk,
        Some((&challenger_dregg, &env.treasury_dregg_ta, &env.dregg_mint)),
    ));
    let _ = send_tx_err(&mut env.svm, &open_slash_ixs, &challenger, &[&challenger]);
    assert_eq!(token_balance(&env.svm, &challenger_dregg), 0);

    // 2. Responder posts response; framing innocent bystander `committee[1]` MUST fail!
    {
        let instructions = (&attested_response(
            &env,
            &responder_pk,
            &PostResponseArgs {
                realm: 0,
                target_episode: 0,
                job_id: 0,
                gpu_worker: *responder_pk.as_array(),
                settled_root: [0x72; 32],
                response_is_cid: 0,
                response_payload: b"forged-resp".to_vec(),
            },
        ))
            .to_vec();
        send_tx(&mut env.svm, &instructions, responder_kp, &[responder_kp])
    };
    let bystander_before = OperatorBond::unpack(
        &env.svm
            .get_account(&operator_bond_pda(&env.program_id, &bystander_pk).0)
            .unwrap()
            .data,
    )
    .unwrap()
    .bonded_amount;
    let mut bystander_slash_ixs = compute_budget_ixs(1_400_000, 262_144).to_vec();
    bystander_slash_ixs.push(ix_dispute_winning_tile(
        &env.program_id,
        &challenger.pubkey(),
        31,
        0,
        &bystander_pk,
        Some((&challenger_dregg, &env.treasury_dregg_ta, &env.dregg_mint)),
    ));
    let _ = send_tx_err(
        &mut env.svm,
        &bystander_slash_ixs,
        &challenger,
        &[&challenger],
    );
    let bystander_after = OperatorBond::unpack(
        &env.svm
            .get_account(&operator_bond_pda(&env.program_id, &bystander_pk).0)
            .unwrap()
            .data,
    )
    .unwrap()
    .bonded_amount;
    assert_eq!(bystander_after, bystander_before);

    // 3. Out-of-bounds `(bl, bj)` coordinates MUST fail cleanly!
    let mut oob_bundle = TileDisputeBundle::from_bytes(bad_bundle_bytes).unwrap();
    if let TileOpeningKind::InadmissiblePtq1Block { ref mut bl, .. } = oob_bundle.opening {
        *bl = 99;
    }
    let oob_uploader = Keypair::new();
    env.svm
        .airdrop(&oob_uploader.pubkey(), 5_000_000_000)
        .unwrap();
    for ix in build_proof_upload_ixs(
        &env.program_id,
        &oob_uploader.pubkey(),
        0,
        ProofKind::WinningTileDispute,
        &oob_bundle.to_bytes(),
    ) {
        send_tx(&mut env.svm, &[ix], &oob_uploader, &[&oob_uploader]);
    }
    let mut oob_ixs = compute_budget_ixs(1_400_000, 262_144).to_vec();
    oob_ixs.push(ix_dispute_winning_tile(
        &env.program_id,
        &oob_uploader.pubkey(),
        31,
        0,
        &responder_pk,
        Some((&challenger_dregg, &env.treasury_dregg_ta, &env.dregg_mint)),
    ));
    let _ = send_tx_err(&mut env.svm, &oob_ixs, &oob_uploader, &[&oob_uploader]);

    // 4. Legitimate slash of `job.responder` succeeds ONCE, and replaying on the Slashed job MUST fail!
    send_tx(&mut env.svm, &open_slash_ixs, &challenger, &[&challenger]);
    let bounty_once = token_balance(&env.svm, &challenger_dregg);
    assert!(bounty_once > 0);
    let _ = send_tx_err(&mut env.svm, &open_slash_ixs, &challenger, &[&challenger]);
    assert_eq!(token_balance(&env.svm, &challenger_dregg), bounty_once);
}

#[test]
fn rejects_unbond_slash_evasion() {
    // 1. Verify `init_config` rejects zero slash_bps, zero min_operator_bond, or short unbond_slots!
    {
        let mut svm = dreggference_node::chain::LiteSvmChainClient::new().svm;
        let pid = Address::new_unique();
        svm.add_program_from_file(pid, sbf_so_path()).unwrap();
        let auth = Keypair::new();
        svm.airdrop(&auth.pubkey(), 10_000_000_000).unwrap();
        let court = Address::new_unique();
        svm.add_program_from_file(
            court,
            sbf_so_path().with_file_name("dreggference_col_dispute.so"),
        )
        .unwrap();
        let data = dreggference_sdk::program_data_address(&pid);
        let mut deployment = svm.get_account(&data).unwrap();
        deployment.data[12] = 1;
        deployment.data[13..45].copy_from_slice(auth.pubkey().as_ref());
        svm.set_account(data, deployment).unwrap();
        let valid = InitConfigArgs {
            col_dispute_program_id: court.to_bytes(),
            dregg_mint: DREGG_MINT,
            builder_treasury: [0x11; 32],
            gpu_bps: DEFAULT_GPU_BPS,
            custodian_bps: DEFAULT_CUSTODIAN_BPS,
            treasury_bps: DEFAULT_TREASURY_BPS,
            slash_bps: DEFAULT_SLASH_BPS,
            unbond_slots: 1_000,
            challenge_window_slots: 150,
            erasure_window_slots: 300,
            max_bond_cap: 100_000_000_000,
            min_operator_bond: 10_000_000_000,
            dregg_decimals: DREGG_DECIMALS,
        };
        for bad_args in [
            InitConfigArgs {
                slash_bps: 0,
                ..valid.clone()
            },
            InitConfigArgs {
                unbond_slots: 449,
                ..valid.clone()
            },
            InitConfigArgs {
                min_operator_bond: 0,
                ..valid.clone()
            },
            InitConfigArgs {
                dregg_mint: dreggference_wire::protocol::NATIVE_SOL_MINT,
                ..valid
            },
        ] {
            let ix = ix_init_config(&pid, &auth.pubkey(), &bad_args);
            let _ = send_tx_err(&mut svm, &[ix], &auth, &[&auth]);
        }
    }

    // 2. Verify bundling `[post_response, request_unbond(all)]` shields ZERO tokens from slashing!
    let mut env = setup_env();
    let user = Keypair::new();
    env.svm.airdrop(&user.pubkey(), 20_000_000_000).unwrap();
    send_tx(
        &mut env.svm,
        &[ix_register_model(
            &env.program_id,
            &env.authority.pubkey(),
            &RegisterModelArgs {
                model_id: 32,
                ptq1_merkle_root: [0x82; 32],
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
    let user_dregg = create_token_account(
        &mut env.svm,
        token_2022_program_address(),
        env.dregg_mint,
        user.pubkey(),
        0,
    );
    {
        let instructions = (&[ix_submit_prompt_token(
            &env.program_id,
            &user.pubkey(),
            0,
            &user_usdc,
            &env.usdc_mint,
            &token_program_address(),
            &SubmitPromptArgs {
                model_id: 32,
                mode: JobMode::Optimistic as u8,
                escrow_amount: 1_000_000,
                payment_decimals: USDC_DECIMALS,
                prompt_is_cid: 0,

                prompt_payload: b"audit2-unbond-evasion".to_vec(),
            },
        )])
            .to_vec();
        send_and_assign(&mut env.svm, &instructions, &user, &[&user])
    };
    let job = PromptJob::unpack(
        &env.svm
            .get_account(&job_pda(&env.program_id, 0).0)
            .unwrap()
            .data,
    )
    .unwrap();
    // Pick a 50k-$DREGG non-whale committee member for crisp 50% arithmetic (or read exact initial bond).
    let (evader_kp, evader_dregg_ta, _) = find_operator_by_pk(&env.operators, &job.committee[0]);
    let evader_pk = evader_kp.pubkey();
    let bond_pda = operator_bond_pda(&env.program_id, &evader_pk).0;
    let initial_bond = OperatorBond::unpack(&env.svm.get_account(&bond_pda).unwrap().data)
        .unwrap()
        .bonded_amount;

    // Bundle `[post_response, request_unbond(initial_bond)]` in the exact same transaction!
    let post_ix = attested_response(
        &env,
        &evader_pk,
        &PostResponseArgs {
            realm: 0,
            target_episode: 0,
            job_id: 0,
            gpu_worker: *evader_pk.as_array(),
            settled_root: certificate_core(read_job(&env, 0).committee, 0, 0).attestation_digest(env.program_id.as_array(), 0),
            response_is_cid: 0,
            response_payload: b"hit-and-run".to_vec(),
        },
    );
    let unbond_ix = ix_request_unbond(&env.program_id, &evader_pk, initial_bond);
    send_tx(
        &mut env.svm,
        &[post_ix, vec![unbond_ix]].concat(),
        evader_kp,
        &[evader_kp],
    );

    let mid_bond = OperatorBond::unpack(&env.svm.get_account(&bond_pda).unwrap().data).unwrap();
    assert_eq!(mid_bond.bonded_amount, 0);
    assert_eq!(mid_bond.unbonding_amount, initial_bond);
    assert!(mid_bond.withdraw_locked_until_slot >= 450);

    // Premature withdrawal fails!
    let w_ix = ix_withdraw_unbond(
        &env.program_id,
        &evader_pk,
        evader_dregg_ta,
        &env.dregg_mint,
    );
    let _ = send_tx_err(&mut env.svm, &[w_ix], evader_kp, &[evader_kp]);

    // Prompt owner opens erasure challenge -> operator refuses to answer -> slashed 50% of FULL vault!
    {
        let instructions = (&[ix_challenge_erasure(
            &env.program_id,
            &user.pubkey(),
            0,
            &read_job(&env, 0).committee,
        )])
            .to_vec();
        send_tx(&mut env.svm, &instructions, &user, &[&user])
    };
    for pk in job
        .committee
        .iter()
        .filter(|pk| *pk != evader_pk.as_array())
    {
        let signer = &find_operator_by_pk(&env.operators, pk).0;
        let live = member_liveness(&env, &signer.pubkey(), 0, &read_job(&env, 0).committee);
        send_tx(&mut env.svm, &live, signer, &[signer]);
    }
    warp_slot(&mut env.svm, job.submit_slot + 305);
    let slash_ix = ix_slash_erasure_timeout(
        &env.program_id,
        &user.pubkey(),
        0,
        &read_job(&env, 0).committee,
        &user_dregg,
        &env.treasury_dregg_ta,
        &env.dregg_mint,
    );
    send_tx(&mut env.svm, &[slash_ix], &user, &[&user]);

    let expected_slash = initial_bond / 2;
    let after_bond = OperatorBond::unpack(&env.svm.get_account(&bond_pda).unwrap().data).unwrap();
    assert_eq!(after_bond.bonded_amount, 0);
    assert_eq!(after_bond.unbonding_amount, initial_bond - expected_slash);
    assert_eq!(token_balance(&env.svm, &user_dregg), expected_slash / 2);
    assert_eq!(
        token_balance(&env.svm, &env.treasury_dregg_ta),
        expected_slash - expected_slash / 2
    );
}

#[test]
fn rejects_toctou_buffer_mutation_and_cross_job_replay() {
    let mut env = setup_env();
    let user = Keypair::new();
    env.svm.airdrop(&user.pubkey(), 50_000_000_000).unwrap();

    send_tx(
        &mut env.svm,
        &[ix_register_model(
            &env.program_id,
            &env.authority.pubkey(),
            &RegisterModelArgs {
                model_id: 33,
                ptq1_merkle_root: [0x91; 32],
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
        5_000_000,
    );

    // 1. Cross-job / wrong-statement replay: job 0 commits a different `settled_root` -> REJECTED!
    {
        let instructions = (&[ix_submit_prompt_token(
            &env.program_id,
            &user.pubkey(),
            0,
            &user_usdc,
            &env.usdc_mint,
            &token_program_address(),
            &SubmitPromptArgs {
                model_id: 33,
                mode: JobMode::EagerPqVfhe as u8,
                escrow_amount: 0,
                payment_decimals: USDC_DECIMALS,
                prompt_is_cid: 0,

                prompt_payload: b"wrong-stmt-job".to_vec(),
            },
        )])
            .to_vec();
        send_and_assign(&mut env.svm, &instructions, &user, &[&user])
    };
    let job0 = PromptJob::unpack(
        &env.svm
            .get_account(&job_pda(&env.program_id, 0).0)
            .unwrap()
            .data,
    )
    .unwrap();
    let (m0_kp, _, _) = find_operator_by_pk(&env.operators, &job0.committee[0]);
    {
        let instructions = (&attested_response(
            &env,
            &m0_kp.pubkey(),
            &PostResponseArgs {
                realm: 0,
                target_episode: 0,
                job_id: 0,
                gpu_worker: *m0_kp.pubkey().as_array(),
                settled_root: [0xEE; 32], // Does NOT match FIXTURE_OLAB_R1 statement digest!
                response_is_cid: 0,
                response_payload: b"unverified-claim".to_vec(),
            },
        ))
            .to_vec();
        send_tx(&mut env.svm, &instructions, m0_kp, &[m0_kp])
    };
    for ix in build_proof_upload_ixs(
        &env.program_id,
        &user.pubkey(),
        0,
        ProofKind::Ring71OuterLab,
        FIXTURE_OLAB_R1,
    ) {
        send_tx(&mut env.svm, &[ix], &user, &[&user]);
    }
    let mut step0_wrong = compute_budget_ixs(1_400_000, 262_144).to_vec();
    step0_wrong.push(ix_verify_ring71_step(&env.program_id, &user.pubkey(), 0, 2));
    let _ = send_tx_err(&mut env.svm, &step0_wrong, &user, &[&user]);

    // 2. Job 1 with matching `settled_root`: step 0 freezes ProofBuffer & pins `buffer_digest`!
    {
        let instructions = (&[ix_submit_prompt_token(
            &env.program_id,
            &user.pubkey(),
            1,
            &user_usdc,
            &env.usdc_mint,
            &token_program_address(),
            &SubmitPromptArgs {
                model_id: 33,
                mode: JobMode::EagerPqVfhe as u8,
                escrow_amount: 0,
                payment_decimals: USDC_DECIMALS,
                prompt_is_cid: 0,

                prompt_payload: b"toctou-guard-job".to_vec(),
            },
        )])
            .to_vec();
        send_and_assign(&mut env.svm, &instructions, &user, &[&user])
    };
    let job1 = PromptJob::unpack(
        &env.svm
            .get_account(&job_pda(&env.program_id, 1).0)
            .unwrap()
            .data,
    )
    .unwrap();
    let (m1_kp, _, _) = find_operator_by_pk(&env.operators, &job1.committee[0]);
    {
        let instructions = (&attested_response(
            &env,
            &m1_kp.pubkey(),
            &PostResponseArgs {
                realm: 1,
                target_episode: 1,
                job_id: 1,
                gpu_worker: *m1_kp.pubkey().as_array(),
                settled_root: outer_lab_statement_digest(FIXTURE_OLAB_R1).unwrap(),
                response_is_cid: 0,
                response_payload: b"bound-resp".to_vec(),
            },
        ))
            .to_vec();
        send_tx(&mut env.svm, &instructions, m1_kp, &[m1_kp])
    };
    for ix in build_proof_upload_ixs(
        &env.program_id,
        &user.pubkey(),
        1,
        ProofKind::Ring71OuterLab,
        FIXTURE_OLAB_R1,
    ) {
        send_tx(&mut env.svm, &[ix], &user, &[&user]);
    }

    let mut step_ixs = compute_budget_ixs(1_400_000, 262_144).to_vec();
    step_ixs.push(ix_verify_ring71_step(&env.program_id, &user.pubkey(), 1, 2));
    send_tx(&mut env.svm, &step_ixs, &user, &[&user]);

    let buf_addr = proof_buffer_pda(&env.program_id, 1, &user.pubkey()).0;
    let buf_hdr = ProofBufferHeader::unpack(&env.svm.get_account(&buf_addr).unwrap().data).unwrap();
    assert_eq!(buf_hdr.frozen, 1);

    let sealed = env.svm.get_account(&buf_addr).unwrap();
    let mut legacy = sealed.clone();
    legacy
        .data
        .truncate(ProofBufferHeader::HEADER_LEN + buf_hdr.total_len as usize);
    env.svm.set_account(buf_addr, legacy).unwrap();
    send_tx_err(&mut env.svm, &step_ixs, &user, &[&user]);
    env.svm.set_account(buf_addr, sealed).unwrap();

    // 2a. Appending to a frozen ProofBuffer MUST fail!
    let append_frozen = ix_append_proof_chunk(&env.program_id, &user.pubkey(), 1, 0, &[0xAA]);
    let _ = send_tx_err(&mut env.svm, &[append_frozen], &user, &[&user]);

    // 2b. Closing ProofBuffer while omitting VerifyState PDA (`accounts.len() == 2`) MUST fail!
    let mut bad_close_data = vec![raw_ix::CLOSE_PROOF_BUFFER];
    bad_close_data.extend_from_slice(&1u64.to_le_bytes());
    let bad_close_ix = Instruction {
        program_id: env.program_id,
        accounts: vec![
            AccountMeta::new(user.pubkey(), true),
            AccountMeta::new(buf_addr, false),
        ],
        data: bad_close_data,
    };
    let _ = send_tx_err(&mut env.svm, &[bad_close_ix], &user, &[&user]);

    // 2c. Simulate hypothetical TOCTOU buffer mutation between step 0 and step 1 -> REJECTED by `buffer_digest`!
    let mut mutated_acc = env.svm.get_account(&buf_addr).unwrap();
    let last_idx = ProofBufferHeader::HEADER_LEN + buf_hdr.total_len as usize - 1;
    mutated_acc.data[last_idx] ^= 0x01;
    env.svm.set_account(buf_addr, mutated_acc).unwrap();
    let _ = send_tx_err(&mut env.svm, &step_ixs, &user, &[&user]);
}

#[test]
fn rejects_cross_job_erasure_receipt_replay() {
    let mut env = setup_env();
    let user = Keypair::new();
    let outsider = Keypair::new();
    env.svm.airdrop(&user.pubkey(), 20_000_000_000).unwrap();
    env.svm.airdrop(&outsider.pubkey(), 10_000_000_000).unwrap();

    send_tx(
        &mut env.svm,
        &[ix_register_model(
            &env.program_id,
            &env.authority.pubkey(),
            &RegisterModelArgs {
                model_id: 34,
                ptq1_merkle_root: [0xA4; 32],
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
        5_000_000,
    );

    // Job 0: verify third-party erasure DoS is blocked AND expired challenge window is blocked!
    {
        let instructions = (&[ix_submit_prompt_token(
            &env.program_id,
            &user.pubkey(),
            0,
            &user_usdc,
            &env.usdc_mint,
            &token_program_address(),
            &SubmitPromptArgs {
                model_id: 34,
                mode: JobMode::Optimistic as u8,
                escrow_amount: 1_000_000,
                payment_decimals: USDC_DECIMALS,
                prompt_is_cid: 0,

                prompt_payload: b"erasure-auth-job0".to_vec(),
            },
        )])
            .to_vec();
        send_and_assign(&mut env.svm, &instructions, &user, &[&user])
    };
    let job0 = PromptJob::unpack(
        &env.svm
            .get_account(&job_pda(&env.program_id, 0).0)
            .unwrap()
            .data,
    )
    .unwrap();
    let prev_commits = [[0x21u8; 32], [0x22u8; 32], [0x23u8; 32]];
    let (m0_kp, _, _) = find_operator_by_pk(&env.operators, &job0.committee[0]);
    {
        let instructions = (&attested_response(
            &env,
            &m0_kp.pubkey(),
            &PostResponseArgs {
                realm: 0,
                target_episode: 0,
                job_id: 0,
                gpu_worker: *m0_kp.pubkey().as_array(),
                settled_root: certificate_core(prev_commits, 0, 0).attestation_digest(env.program_id.as_array(), 0),
                response_is_cid: 0,
                response_payload: b"resp0".to_vec(),
            },
        ))
            .to_vec();
        send_tx(&mut env.svm, &instructions, m0_kp, &[m0_kp])
    };

    // 1. Third-party `outsider` != `job.user` cannot open an erasure challenge!
    let outsider_chal = ix_challenge_erasure(
        &env.program_id,
        &outsider.pubkey(),
        0,
        &read_job(&env, 0).committee,
    );
    let _ = send_tx_err(&mut env.svm, &[outsider_chal], &outsider, &[&outsider]);

    // 2. Prompt owner cannot open an erasure challenge AFTER `challenge_window_slots`!
    let job0_resp = PromptJob::unpack(
        &env.svm
            .get_account(&job_pda(&env.program_id, 0).0)
            .unwrap()
            .data,
    )
    .unwrap();
    warp_slot(&mut env.svm, job0_resp.response_slot + 150);
    let late_chal = ix_challenge_erasure(
        &env.program_id,
        &user.pubkey(),
        0,
        &read_job(&env, 0).committee,
    );
    let _ = send_tx_err(&mut env.svm, &[late_chal], &user, &[&user]);

    // Rewind within window & open legitimate challenge on Job 0:
    warp_slot(&mut env.svm, job0_resp.response_slot + 10);
    let ok_chal = ix_challenge_erasure(
        &env.program_id,
        &user.pubkey(),
        0,
        &read_job(&env, 0).committee,
    );
    send_tx(&mut env.svm, &[ok_chal], &user, &[&user]);

    // 3a. Synthetic linear forgery `pi[2][k] = -(pi[0][k] + pi[1][k])` signed by rogue keys -> REJECTED!
    let rogue0 = SigningKey::from_bytes(&[0xD1u8; 32]);
    let rogue1 = SigningKey::from_bytes(&[0xD2u8; 32]);
    let rogue2 = SigningKey::from_bytes(&[0xD3u8; 32]);
    let syn_commits = [[0x31u8; 32], [0x32u8; 32], [0x33u8; 32]];
    let one = Ext5([Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ZERO]);
    let two = one + one;
    let neg_three = Ext5::ZERO - (one + two);
    let syn_pi = [
        [one, two, one, one],
        [two, one, one, two],
        [neg_three, neg_three, one, neg_three],
    ];
    let syn_tags = [
        erasure_transcript_tag(0, 42, 7, &[[0; 32]; 3], &syn_commits, &syn_pi),
        erasure_transcript_tag(1, 42, 7, &[[0; 32]; 3], &syn_commits, &syn_pi),
        erasure_transcript_tag(2, 42, 7, &[[0; 32]; 3], &syn_commits, &syn_pi),
    ];
    let syn_core = ErasureReceipt {
        realm: 42,
        target: 7,
        prev_commits: [[0u8; 32]; 3],
        commits: syn_commits,
        pi: syn_pi,
        transcript_tags: syn_tags,
        custodian_pks: [[0u8; 32]; 3],
        signatures: [[0u8; 64]; 3],
    };
    assert!(syn_core.verify_algebraic_core_only().is_ok());
    let syn_rogue = syn_core.attest_with_signing_keys(
        env.program_id.as_array(),
        0,
        prev_commits,
        &[&rogue0, &rogue1, &rogue2],
    );
    for up_ix in
        build_erasure_receipt_upload_ixs(&env.program_id, &m0_kp.pubkey(), 0, &syn_rogue.to_bytes())
    {
        send_tx(&mut env.svm, &[up_ix], m0_kp, &[m0_kp]);
    }
    let mut sub_rec_ixs = compute_budget_ixs(1_400_000, 262_144).to_vec();
    sub_rec_ixs.push(ix_submit_erasure_receipt(
        &env.program_id,
        &m0_kp.pubkey(),
        0,
        &read_job(&env, 0).committee,
    ));
    let _ = send_tx_err(&mut env.svm, &sub_rec_ixs, m0_kp, &[m0_kp]);
    send_tx(
        &mut env.svm,
        &[ix_close_proof_buffer(
            &env.program_id,
            &m0_kp.pubkey(),
            0,
            false,
        )],
        m0_kp,
        &[m0_kp],
    );

    // 3b. Real 3-committee-signed receipt with mismatched `prev_commits` vs `job.settled_root` -> REJECTED!
    let wrong_prev = [[0x71; 32], [0x72; 32], [0x73; 32]];
    let wrong_prev_rec = attest_erasure_core_for_committee(
        &env.program_id, 0,
        FIXTURE_ERASURE,
        wrong_prev,
        &env.operators,
        &job0.committee,
    );
    for up_ix in build_erasure_receipt_upload_ixs(
        &env.program_id,
        &m0_kp.pubkey(),
        0,
        &wrong_prev_rec.to_bytes(),
    ) {
        send_tx(&mut env.svm, &[up_ix], m0_kp, &[m0_kp]);
    }
    let _ = send_tx_err(&mut env.svm, &sub_rec_ixs, m0_kp, &[m0_kp]);
    send_tx(
        &mut env.svm,
        &[ix_close_proof_buffer(
            &env.program_id,
            &m0_kp.pubkey(),
            0,
            false,
        )],
        m0_kp,
        &[m0_kp],
    );

    warp_slot(&mut env.svm, job0_resp.response_slot + 400);
    let previous_job = attest_erasure_core_for_committee(
        &env.program_id,
        0,
        FIXTURE_ERASURE,
        job0.committee,
        &env.operators,
        &job0.committee,
    );
    // 3c. Stale state replay (`commits[0] == prev_commits[0]` even when anchored & signed by all 3!) -> REJECTED!
    let core_parsed = ErasureReceipt::from_core_bytes(FIXTURE_ERASURE).unwrap();
    let stale_prev = [core_parsed.commits[0], [0x52u8; 32], [0x53u8; 32]];
    {
        let instructions = (&[ix_submit_prompt_token(
            &env.program_id,
            &user.pubkey(),
            1,
            &user_usdc,
            &env.usdc_mint,
            &token_program_address(),
            &SubmitPromptArgs {
                model_id: 34,
                mode: JobMode::Optimistic as u8,
                escrow_amount: 1_000_000,
                payment_decimals: USDC_DECIMALS,
                prompt_is_cid: 0,

                prompt_payload: b"stale-replay-job1".to_vec(),
            },
        )])
            .to_vec();
        send_and_assign(&mut env.svm, &instructions, &user, &[&user])
    };
    let job1 = PromptJob::unpack(
        &env.svm
            .get_account(&job_pda(&env.program_id, 1).0)
            .unwrap()
            .data,
    )
    .unwrap();
    let (m1_kp, _, _) = find_operator_by_pk(&env.operators, &job1.committee[0]);
    {
        let instructions = (&attested_response(
            &env,
            &m1_kp.pubkey(),
            &PostResponseArgs {
                realm: 1,
                target_episode: 1,
                job_id: 1,
                gpu_worker: *m1_kp.pubkey().as_array(),
                settled_root: previous_job.attestation_digest(env.program_id.as_array(), 0),
                response_is_cid: 0,
                response_payload: b"resp1".to_vec(),
            },
        ))
            .to_vec();
        send_tx(&mut env.svm, &instructions, m1_kp, &[m1_kp])
    };
    {
        let instructions = (&[ix_challenge_erasure(
            &env.program_id,
            &user.pubkey(),
            1,
            &read_job(&env, 1).committee,
        )])
            .to_vec();
        send_tx(&mut env.svm, &instructions, &user, &[&user])
    };
    let stale_rec = attest_erasure_core_for_committee(
        &env.program_id, 1,
        FIXTURE_ERASURE,
        stale_prev,
        &env.operators,
        &job1.committee,
    );
    for up_ix in
        build_erasure_receipt_upload_ixs(&env.program_id, &m1_kp.pubkey(), 1, &stale_rec.to_bytes())
    {
        send_tx(&mut env.svm, &[up_ix], m1_kp, &[m1_kp]);
    }
    let mut sub_rec1 = compute_budget_ixs(1_400_000, 262_144).to_vec();
    sub_rec1.push(ix_submit_erasure_receipt(
        &env.program_id,
        &m1_kp.pubkey(),
        1,
        &read_job(&env, 1).committee,
    ));
    let _ = send_tx_err(&mut env.svm, &sub_rec1, m1_kp, &[m1_kp]);
    send_tx(
        &mut env.svm,
        &[ix_close_proof_buffer(
            &env.program_id,
            &m1_kp.pubkey(),
            1,
            false,
        )],
        m1_kp,
        &[m1_kp],
    );
    for upload in build_erasure_receipt_upload_ixs(
        &env.program_id,
        &m1_kp.pubkey(),
        1,
        &previous_job.to_bytes(),
    ) {
        send_tx(&mut env.svm, &[upload], m1_kp, &[m1_kp]);
    }
    let before = read_job(&env, 1);
    send_tx_err(&mut env.svm, &sub_rec1, m1_kp, &[m1_kp]);
    let after = read_job(&env, 1);
    assert_eq!(after.erasure_resolved, 0);
    assert_eq!(after.settled_root, before.settled_root);
}

#[test]
fn rejects_native_sol_self_aliasing_in_settle_job() {
    let mut env = setup_env();
    let user = Keypair::new();
    env.svm.airdrop(&user.pubkey(), 20_000_000_000).unwrap();

    send_tx(
        &mut env.svm,
        &[ix_register_model(
            &env.program_id,
            &env.authority.pubkey(),
            &RegisterModelArgs {
                model_id: 35,
                ptq1_merkle_root: [0xB5; 32],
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
    {
        let instructions = (&[ix_submit_prompt_sol(
            &env.program_id,
            &user.pubkey(),
            0,
            &SubmitPromptArgs {
                model_id: 35,
                mode: JobMode::Optimistic as u8,
                escrow_amount: 1_000_000_000,
                payment_decimals: 9,
                prompt_is_cid: 0,

                prompt_payload: b"sol-self-alias-guard".to_vec(),
            },
        )])
            .to_vec();
        send_and_assign(&mut env.svm, &instructions, &user, &[&user])
    };

    let job_addr = job_pda(&env.program_id, 0).0;
    let job = PromptJob::unpack(&env.svm.get_account(&job_addr).unwrap().data).unwrap();
    let (m0_kp, _, _) = find_operator_by_pk(&env.operators, &job.committee[0]);

    // Malicious responder sets `gpu_worker = job_pda` to attempt lamport self-aliasing at settlement!
    {
        let instructions = (&attested_response(
            &env,
            &m0_kp.pubkey(),
            &PostResponseArgs {
                realm: 0,
                target_episode: 0,
                job_id: 0,
                gpu_worker: *job_addr.as_array(),
                settled_root: [0xB7; 32],
                response_is_cid: 0,
                response_payload: b"self-alias".to_vec(),
            },
        ))
            .to_vec();
        send_tx_err(&mut env.svm, &instructions, m0_kp, &[m0_kp]);
    }
    assert_eq!(read_job(&env, 0).status, JobStatus::Open as u8);
}

fn open_sol_job(env: &mut TestEnv, user: &Keypair) -> PromptJob {
    let register = ix_register_model(
        &env.program_id,
        &env.authority.pubkey(),
        &RegisterModelArgs {
            model_id: 9,
            ptq1_merkle_root: [9; 32],
            dim_m: 1,
            dim_k: 5120,
            dim_n: 128,
            dim_r: 128,
            creator_royalty_pubkey: *user.pubkey().as_array(),
            royalty_bps: 0,
            block_admissible_flag: 1,
        },
    );
    send_tx(&mut env.svm, &[register], &env.authority, &[&env.authority]);
    env.svm.airdrop(&user.pubkey(), 1_000_000_000).unwrap();
    let submit = ix_submit_prompt_sol(
        &env.program_id,
        &user.pubkey(),
        0,
        &SubmitPromptArgs {
            model_id: 9,
            mode: 0,
            escrow_amount: 1_234_567,
            payment_decimals: 9,
            prompt_is_cid: 1,
            prompt_payload: vec![4; 32],
        },
    );
    send_tx(&mut env.svm, &[submit], user, &[user]);
    read_job(env, 0)
}

fn assign(env: &mut TestEnv, user: &Keypair, job: &PromptJob) -> PromptJob {
    env.svm.warp_to_slot(job.submit_slot + 3);
    let ix = dreggference_sdk::ix_assign_committee(&env.program_id, job.job_id);
    send_tx(&mut env.svm, &[ix], user, &[user]);
    read_job(env, job.job_id)
}

fn committee_heads(env: &TestEnv, job: &PromptJob) -> [[u8; 32]; 3] {
    job.committee
        .map(|pk| read_member(env, &pk).last_custody_commit)
}
fn response_args(env: &TestEnv, job: &PromptJob) -> PostResponseArgs {
    PostResponseArgs {
        job_id: job.job_id,
        gpu_worker: job.committee[0],
        settled_root: certificate_core(committee_heads(env, job), job.job_id, job.job_id)
            .attestation_digest(env.program_id.as_array(), job.job_id),
        response_is_cid: 1,
        response_payload: vec![5; 32],
        realm: job.job_id,
        target_episode: job.job_id,
    }
}

#[test]
fn funded_eager_submission_is_rejected_before_funds_move() {
    let mut env = setup_env();
    let user = Keypair::new();
    open_sol_job(&mut env, &user);
    let before = env.svm.get_balance(&user.pubkey()).unwrap();
    let ix = ix_submit_prompt_sol(
        &env.program_id,
        &user.pubkey(),
        1,
        &SubmitPromptArgs {
            model_id: 9,
            mode: JobMode::EagerPqVfhe as u8,
            escrow_amount: 123,
            payment_decimals: 9,
            prompt_is_cid: 0,
            prompt_payload: vec![1; 4],
        },
    );
    send_tx_err(
        &mut env.svm,
        &[ix],
        &env.authority,
        &[&env.authority, &user],
    );
    assert_eq!(env.svm.get_balance(&user.pubkey()).unwrap(), before);
}

#[test]
fn rejects_grinded_committee_selection() {
    let mut env = setup_env();
    let user = Keypair::new();
    let job = open_sol_job(&mut env, &user);
    assert_eq!(job.committee, [[0; 32]; 3]);
    let ix = dreggference_sdk::ix_assign_committee(&env.program_id, 0);
    send_tx_err(&mut env.svm, std::slice::from_ref(&ix), &user, &[&user]);
    env.svm.warp_to_slot(job.submit_slot + 3);
    let mut extra = ix.clone();
    extra.data.extend_from_slice(&[1; 32]);
    send_tx_err(&mut env.svm, &[extra], &user, &[&user]);
    let mut substituted = ix.clone();
    substituted.accounts[1].pubkey = user.pubkey();
    send_tx_err(&mut env.svm, &[substituted], &user, &[&user]);
    send_tx(&mut env.svm, std::slice::from_ref(&ix), &user, &[&user]);
    let chosen = read_job(&env, 0).committee;
    send_tx_err(&mut env.svm, &[ix], &user, &[&user]);
    assert_eq!(read_job(&env, 0).committee, chosen);
}

#[test]
fn rejects_mismatched_response_cid_bypassing_column_court() {
    let mut env = setup_env();
    let user = Keypair::new();
    let open = open_sol_job(&mut env, &user);
    let job = assign(&mut env, &user, &open);
    assert_eq!(job.prompt_is_cid, 1);
    let member = &find_operator_by_pk(&env.operators, &job.committee[0]).0;
    let mut args = response_args(&env, &job);
    args.response_is_cid = 0;
    let instructions = attested_response(&env, &member.pubkey(), &args);
    send_tx_err(&mut env.svm, &instructions, member, &[member]);
    assert_eq!(read_job(&env, job.job_id).status, JobStatus::Open as u8);
}

#[test]
fn rejects_single_custodian_post_response() {
    let mut env = setup_env();
    let user = Keypair::new();
    let open = open_sol_job(&mut env, &user);
    let job = assign(&mut env, &user, &open);
    let member = &find_operator_by_pk(&env.operators, &job.committee[0]).0;
    let args = response_args(&env, &job);
    let pair = attested_response(&env, &member.pubkey(), &args);
    send_tx_err(&mut env.svm, &pair[1..], member, &[member]);
    let mut other = args.clone();
    other.realm += 1;
    let different = ix_post_response(&env.program_id, &member.pubkey(), &other, &job.committee);
    send_tx_err(
        &mut env.svm,
        &[pair[0].clone(), different],
        member,
        &[member],
    );
    assert_eq!(read_job(&env, 0).status, JobStatus::Open as u8);
    send_tx(&mut env.svm, &pair, member, &[member]);
}

fn challenged_job(env: &mut TestEnv, user: &Keypair) -> PromptJob {
    let open = open_sol_job(env, user);
    let job = assign(env, user, &open);
    let member = &find_operator_by_pk(&env.operators, &job.committee[0]).0;
    let pair = attested_response(env, &member.pubkey(), &response_args(&env, &job));
    send_tx(&mut env.svm, &pair, member, &[member]);
    let ch = ix_challenge_erasure(&env.program_id, &user.pubkey(), 0, &job.committee);
    send_tx(&mut env.svm, &[ch], user, &[user]);
    read_job(env, 0)
}

fn read_member(env: &TestEnv, pk: &[u8; 32]) -> OperatorBond {
    OperatorBond::unpack(
        &env.svm
            .get_account(&operator_bond_pda(&env.program_id, &Address::new_from_array(*pk)).0)
            .unwrap()
            .data,
    )
    .unwrap()
}

#[test]
fn locks_all_three_committee_bonds_during_challenge() {
    let mut env = setup_env();
    let user = Keypair::new();
    let job = challenged_job(&mut env, &user);
    for pk in &job.committee {
        let bond = read_member(&env, pk);
        assert_eq!(bond.active_challenges, 1);
        assert!(bond.withdraw_locked_until_slot >= job.erasure_challenge_slot + 300);
    }
}

#[test]
fn honest_custodian_self_exonerates_when_peer_withholds() {
    let mut env = setup_env();
    let user = Keypair::new();
    let job = challenged_job(&mut env, &user);
    let before = job.committee.map(|pk| read_member(&env, &pk).bonded_amount);
    for pk in &job.committee[..2] {
        let member = &find_operator_by_pk(&env.operators, pk).0;
        let wrong = member_liveness(&env, &member.pubkey(), 0, &[[8; 32]; 3]);
        send_tx_err(&mut env.svm, &wrong, member, &[member]);
        let live = member_liveness(&env, &member.pubkey(), 0, &read_job(&env, 0).committee);
        send_tx(&mut env.svm, &live, member, &[member]);
        send_tx_err(&mut env.svm, &live, member, &[member]);
    }
    let bounty = create_token_account(
        &mut env.svm,
        token_2022_program_address(),
        env.dregg_mint,
        user.pubkey(),
        0,
    );
    env.svm.warp_to_slot(job.erasure_challenge_slot + 300);
    let timeout = ix_slash_erasure_timeout(
        &env.program_id,
        &user.pubkey(),
        0,
        &job.committee,
        &bounty,
        &env.treasury_dregg_ta,
        &env.dregg_mint,
    );
    send_tx(&mut env.svm, &[timeout], &env.authority, &[&env.authority]);
    for (i, pk) in job.committee.iter().enumerate() {
        let bond = read_member(&env, pk);
        assert_eq!(bond.active_challenges, 0);
        assert_eq!(
            bond.bonded_amount,
            if i == 2 {
                before[i] - before[i] / 2
            } else {
                before[i]
            }
        );
    }
    assert_eq!(read_job(&env, 0).status, JobStatus::Slashed as u8);
}

#[test]
fn empty_bond_timeout_refunds_and_three_individual_signatures_finalize() {
    for all_answered in [false, true] {
        let mut env = setup_env();
        let user = Keypair::new();
        let job = challenged_job(&mut env, &user);
        let last = Address::new_from_array(job.committee[2]);
        if !all_answered {
            // Another liability on an overlapping job exhausted this operator's vault.
            let address = operator_bond_pda(&env.program_id, &last).0;
            let mut account = env.svm.get_account(&address).unwrap();
            let mut bond = OperatorBond::unpack(&account.data).unwrap();
            let vault = Address::new_from_array(bond.vault);
            let mut token = env.svm.get_account(&vault).unwrap();
            token.data[64..72].copy_from_slice(&0u64.to_le_bytes());
            env.svm.set_account(vault, token).unwrap();
            bond.bonded_amount = 0;
            bond.unbonding_amount = 0;
            bond.active = 0;
            bond.reputation_weight = 0;
            bond.pack(&mut account.data).unwrap();
            env.svm.set_account(address, account).unwrap();
        }
        for pk in job.committee.iter().take(if all_answered { 3 } else { 2 }) {
            let member = &find_operator_by_pk(&env.operators, pk).0;
            let ix = member_liveness(
                &env,
                &member.pubkey(),
                job.job_id,
                &job.committee,
            );
            send_tx(&mut env.svm, &ix, member, &[member]);
        }
        let bounty = create_token_account(
            &mut env.svm,
            token_2022_program_address(),
            env.dregg_mint,
            user.pubkey(),
            0,
        );
        env.svm.warp_to_slot(job.erasure_challenge_slot + 300);
        let timeout = ix_slash_erasure_timeout(
            &env.program_id,
            &user.pubkey(),
            job.job_id,
            &job.committee,
            &bounty,
            &env.treasury_dregg_ta,
            &env.dregg_mint,
        );
        if all_answered {
            let j = read_job(&env, 0);
            assert_eq!(j.status, JobStatus::Responded as u8);
            assert_eq!(j.erasure_resolved, 1);
            assert_eq!(
                j.settled_root,
                settled_commits_root(&certificate_core([[1; 32], [2; 32], [3; 32]], 0, 0).commits)
            );
            send_tx_err(&mut env.svm, &[timeout], &env.authority, &[&env.authority]);
            continue;
        }
        send_tx(&mut env.svm, &[timeout], &env.authority, &[&env.authority]);
        let before = env.svm.get_balance(&user.pubkey()).unwrap();
        let refund = dreggference_sdk::ix_refund_slashed_job(
            &env.program_id,
            &user.pubkey(),
            job.job_id,
            None,
        );
        send_tx(
            &mut env.svm,
            &[refund],
            &env.authority,
            &[&env.authority, &user],
        );
        assert_eq!(
            env.svm.get_balance(&user.pubkey()).unwrap() - before,
            job.escrow_amount
        );
        assert_eq!(token_balance(&env.svm, &bounty), 0);
        assert!(job
            .committee
            .iter()
            .all(|pk| read_member(&env, pk).active_challenges == 0));
    }
}

#[test]
fn expired_open_job_returns_full_principal_once() {
    let mut env = setup_env();
    let user = Keypair::new();
    let job = open_sol_job(&mut env, &user);
    let cancel = dreggference_sdk::ix_cancel_expired_job(&env.program_id, &user.pubkey(), 0, None);
    env.svm
        .warp_to_slot(job.submit_slot + dreggference_wire::protocol::JOB_EXPIRY_SLOTS);
    send_tx_err(
        &mut env.svm,
        std::slice::from_ref(&cancel),
        &env.authority,
        &[&env.authority, &user],
    );
    env.svm
        .warp_to_slot(job.submit_slot + dreggference_wire::protocol::JOB_EXPIRY_SLOTS + 1);
    let before = env.svm.get_balance(&user.pubkey()).unwrap();
    send_tx(
        &mut env.svm,
        std::slice::from_ref(&cancel),
        &env.authority,
        &[&env.authority, &user],
    );
    assert_eq!(
        env.svm.get_balance(&user.pubkey()).unwrap() - before,
        job.escrow_amount
    );
    send_tx_err(
        &mut env.svm,
        &[cancel],
        &env.authority,
        &[&env.authority, &user],
    );
    let addr = job_pda(&env.program_id, 0).0;
    let rent = env.svm.get_balance(&addr).unwrap();
    let before = env.svm.get_balance(&user.pubkey()).unwrap();
    let close = dreggference_sdk::ix_close_job(&env.program_id, &user.pubkey(), 0, None);
    send_tx(
        &mut env.svm,
        &[close],
        &env.authority,
        &[&env.authority, &user],
    );
    assert_eq!(env.svm.get_balance(&user.pubkey()).unwrap() - before, rent);
    assert_eq!(env.svm.get_balance(&addr).unwrap_or(0), 0);
}

/// Import all 40 openings in the column court, adjudicate a disputed cell, and
/// consume the resulting court-owned account in the payment program.
#[test]
fn consumes_matching_column_court_verdict_once() {
    fn hex(s: &str) -> Vec<u8> {
        s.as_bytes()
            .chunks_exact(2)
            .map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap())
            .collect()
    }
    let mut env = setup_env();
    let court = env.court_id;

    let user = Keypair::new();
    env.svm.airdrop(&user.pubkey(), 5_000_000_000).unwrap();
    let model_root: [u8; 32] =
        hex("65a1a2f622f67a59390dcce1e8a7c9ea99f8ef1e7983b6af1988aa50ee3c7f3c")
            .try_into()
            .unwrap();
    let fixture: serde_json::Value = serde_json::from_str(include_str!(
        "../../dreggference-col-dispute/tests/fixtures/bonsai_matrix.json"
    ))
    .unwrap();
    let input = hex(fixture["input_root"].as_str().unwrap());
    let output = hex(fixture["forged"]["root"].as_str().unwrap());
    let register = ix_register_model(
        &env.program_id,
        &env.authority.pubkey(),
        &RegisterModelArgs {
            model_id: 9,
            ptq1_merkle_root: model_root,
            dim_m: 4,
            dim_k: 5120,
            dim_n: 34816,
            dim_r: 128,
            creator_royalty_pubkey: *user.pubkey().as_array(),
            royalty_bps: 0,
            block_admissible_flag: 1,
        },
    );
    send_tx(&mut env.svm, &[register], &env.authority, &[&env.authority]);
    let submit = ix_submit_prompt_sol(
        &env.program_id,
        &user.pubkey(),
        0,
        &SubmitPromptArgs {
            model_id: 9,
            mode: 0,
            escrow_amount: 2_000_000,
            payment_decimals: 9,
            prompt_is_cid: 1,
            prompt_payload: input.clone(),
        },
    );
    send_and_assign(&mut env.svm, &[submit], &user, &[&user]);
    let job = read_job(&env, 0);
    let member = find_operator_by_pk(&env.operators, &job.committee[0])
        .0
        .insecure_clone();
    let mut args = response_args(&env, &job);
    args.response_payload = output.clone();
    let post = attested_response(&env, &member.pubkey(), &args);
    send_tx(&mut env.svm, &post, &member, &[&member]);

    let case = Keypair::new();
    let cache = Keypair::new();
    for (key, len) in [(&case, 198), (&cache, 1205)] {
        let create = solana_system_interface::instruction::create_account(
            &user.pubkey(),
            &key.pubkey(),
            50_000_000,
            len,
            &court,
        );
        send_tx(&mut env.svm, &[create], &user, &[&user, key]);
    }
    let rw = |key, sign| AccountMeta::new(key, sign);
    let ro = |key, sign| AccountMeta::new_readonly(key, sign);
    let ix = |accounts, data| Instruction {
        program_id: court,
        accounts,
        data,
    };
    let open_case = dreggference_sdk::ix_open_column_case(
        &env.program_id,
        &court,
        &job,
        &case.pubkey(),
        &user.pubkey(),
    );
    send_tx(&mut env.svm, &[open_case], &user, &[&user, &case]);
    let job = read_job(&env, 0);
    assert!(job
        .committee
        .iter()
        .all(|pk| read_member(&env, pk).active_challenges == 1));
    env.svm.warp_to_slot(job.column_deadline + 1);
    let cfg = dreggference_wire::protocol::ProtocolConfig::unpack(
        &env.svm
            .get_account(&dreggference_sdk::config_pda(&env.program_id).0)
            .unwrap()
            .data,
    )
    .unwrap();
    let close = ix(
        vec![
            rw(case.pubkey(), true),
            rw(user.pubkey(), false),
            ro(job_pda(&env.program_id, 0).0, false),
        ],
        vec![5],
    );
    send_tx_err(
        &mut env.svm,
        std::slice::from_ref(&close),
        &user,
        &[&user, &case],
    );
    let mut abandoned = env.svm.clone();
    let release = dreggference_sdk::ix_release_column_case(&env.program_id, &job);
    send_tx(&mut abandoned, &[release], &user, &[&user]);
    for member in &job.committee {
        let bond = operator_bond_pda(&env.program_id, &Address::new_from_array(*member)).0;
        assert_eq!(
            OperatorBond::unpack(&abandoned.get_account(&bond).unwrap().data)
                .unwrap()
                .active_challenges,
            0
        );
    }
    let settlement = ix_settle_job_sol(
        &env.program_id,
        job.model_id,
        job.job_id,
        &Address::new_from_array(job.gpu_worker),
        &job.committee.map(Address::new_from_array),
        &Address::new_from_array(cfg.builder_treasury),
        &user.pubkey(),
    );
    send_tx_err(&mut env.svm, &[settlement], &user, &[&user]);
    let data = [
        &[2][..],
        &model_root,
        &34816u32.to_le_bytes(),
        &30592u32.to_le_bytes(),
    ]
    .concat();
    send_tx(
        &mut env.svm,
        &[ix(vec![rw(cache.pubkey(), true)], data)],
        &user,
        &[&user, &cache],
    );
    let tiles =
        include_bytes!("../../dreggference-col-dispute/tests/fixtures/bonsai_tiles.bin").to_vec();
    let mut witness =
        include_bytes!("../../dreggference-col-dispute/tests/fixtures/bonsai_rows.i40")[..25600]
            .to_vec();
    witness.extend(
        fixture["forged"]["cells"][0]["value"]
            .as_u64()
            .unwrap()
            .to_le_bytes(),
    );
    witness.extend(hex(fixture["rows"][0].as_str().unwrap()));
    witness.extend(hex(fixture["forged"]["cells"][0]["path"].as_str().unwrap()));
    let [tile_buffer, cell_buffer] = [tiles, witness].map(|data| {
        let key = Address::new_unique();
        env.svm
            .set_account(
                key,
                Account {
                    lamports: 2_000_000_000,
                    data,
                    owner: Address::default(),
                    executable: false,
                    rent_epoch: 0,
                },
            )
            .unwrap();
        key
    });
    for group in 0..40u32 {
        let data = [&[3][..], &(group * 4160).to_le_bytes()].concat();
        let mut verify = compute_budget_ixs(500_000, 32768).to_vec();
        verify.push(ix(
            vec![rw(cache.pubkey(), false), ro(tile_buffer, false)],
            data,
        ));
        send_tx(&mut env.svm, &verify, &user, &[&user]);
    }
    let bounty = create_token_account(
        &mut env.svm,
        token_2022_program_address(),
        env.dregg_mint,
        user.pubkey(),
        0,
    );
    let consume = dreggference_sdk::ix_slash_from_col_dispute(
        &env.program_id,
        &job,
        &case.pubkey(),
        &user.pubkey(),
        &bounty,
        &env.treasury_dregg_ta,
        &env.dregg_mint,
    );
    send_tx_err(
        &mut env.svm,
        std::slice::from_ref(&consume),
        &user,
        &[&user],
    );
    send_tx(
        &mut env.svm,
        &[ix(
            vec![
                rw(case.pubkey(), false),
                ro(cache.pubkey(), false),
                ro(cell_buffer, false),
            ],
            vec![4, 0, 0, 0, 0, 0, 0, 0, 0],
        )],
        &user,
        &[&user],
    );
    let release = dreggference_sdk::ix_release_column_case(&env.program_id, &job);
    send_tx_err(&mut env.svm, &[release], &user, &[&user]);
    let judged = env.svm.get_account(&case.pubkey()).unwrap();
    assert_eq!(judged.data[141], 3);
    let fake = Address::new_unique();
    for (owner, other_job) in [(Address::default(), false), (court, true)] {
        let mut unrelated = judged.clone();
        unrelated.owner = owner;
        if other_job {
            unrelated.data[166] ^= 1;
        }
        env.svm.set_account(fake, unrelated).unwrap();
        let mut wrong = consume.clone();
        wrong.accounts[11].pubkey = fake;
        send_tx_err(&mut env.svm, &[wrong], &user, &[&user]);
    }
    // Exercise a column verdict on a job whose first signer was already penalized.
    let mut previous = read_job(&env, 0);
    previous.slashed_mask = 1;
    let job_address = job_pda(&env.program_id, 0).0;
    let mut old_job = env.svm.get_account(&job_address).unwrap();
    previous.pack(&mut old_job.data).unwrap();
    let mut overlap = env.svm.clone();
    overlap.set_account(job_address, old_job).unwrap();
    send_tx(&mut overlap, &[consume.clone()], &user, &[&user]);
    for (i, pk) in job.committee.iter().enumerate() {
        let addr = operator_bond_pda(&env.program_id, &Address::new_from_array(*pk)).0;
        let old = read_member(&env, pk);
        let current = OperatorBond::unpack(&overlap.get_account(&addr).unwrap().data).unwrap();
        assert_eq!(current.active_challenges, 0);
        assert_eq!(current.slashed_count - old.slashed_count, u32::from(i != 0));
        if i == 0 {
            assert_eq!(current.bonded_amount, old.bonded_amount);
        }
    }
    assert_eq!(
        PromptJob::unpack(&overlap.get_account(&job_address).unwrap().data)
            .unwrap()
            .slashed_mask,
        7
    );
    // A third party can relay the verdict; the opener retains both deposit and bounty.
    let mut relayed = consume.clone();
    relayed.accounts[0].pubkey = env.authority.pubkey();
    send_tx(&mut env.svm, &[relayed], &env.authority, &[&env.authority]);
    assert_eq!(read_job(&env, 0).status, JobStatus::Slashed as u8);
    assert!(job.committee.iter().all(|pk| {
        let b = read_member(&env, pk);
        b.active_challenges == 0 && b.slashed_count == 1
    }));
    send_tx(&mut env.svm, &[close], &user, &[&user, &case]);
    assert_eq!(env.svm.get_balance(&case.pubkey()).unwrap_or(0), 0);
    assert!(token_balance(&env.svm, &bounty) > 0);
    send_tx_err(&mut env.svm, &[consume], &user, &[&user]);
}

#[test]
fn migrates_legacy_bonds_and_job_snapshots_idempotently() {
    let mut env = setup_env();
    let user = Keypair::new();
    let job = open_sol_job(&mut env, &user);
    let job_addr = job_pda(&env.program_id, job.job_id).0;
    let bond_addr = operator_bond_pda(&env.program_id, &env.operators[0].0.pubkey()).0;
    for (address, tag, size) in [
        (bond_addr, *b"DRGOPBD2", 148),
        (job_addr, *b"DRGJOB02", 1741),
    ] {
        let mut account = env.svm.get_account(&address).unwrap();
        let expected = account.data.clone();
        account.data[..8].copy_from_slice(&tag);
        if address == job_addr {
            account.data.remove(size);
        } else {
            account.data.truncate(size);
        }
        env.svm.set_account(address, account).unwrap();
        let migrate =
            dreggference_sdk::ix_migrate_account(&env.program_id, &user.pubkey(), &address);
        for _ in 0..2 {
            send_tx(
                &mut env.svm,
                std::slice::from_ref(&migrate),
                &user,
                &[&user],
            );
            assert_eq!(env.svm.get_account(&address).unwrap().data, expected);
        }
    }
}

#[test]
fn overlapping_jobs_keep_independent_erasure_liabilities() {
    let mut env = setup_env();
    let user = Keypair::new();
    let first = challenged_job(&mut env, &user);
    let open = ix_submit_prompt_sol(
        &env.program_id,
        &user.pubkey(),
        1,
        &SubmitPromptArgs {
            model_id: 9,
            mode: JobMode::Optimistic as u8,
            escrow_amount: 1234567,
            payment_decimals: 9,
            prompt_is_cid: 1,
            prompt_payload: vec![7; 32],
        },
    );
    send_and_assign(&mut env.svm, &[open], &user, &[&user]);
    let second = read_job(&env, 1);
    let ingest = committee_heads(&env, &second);
    let member = &find_operator_by_pk(&env.operators, &second.committee[0]).0;
    let votes = attested_response(&env, &member.pubkey(), &response_args(&env, &second));
    send_tx(&mut env.svm, &votes, member, &[member]);
    let ix = ix_challenge_erasure(&env.program_id, &user.pubkey(), 1, &second.committee);
    send_tx(&mut env.svm, &[ix], &user, &[&user]);
    let heads = committee_heads(&env, &first);
    assert!(first
        .committee
        .iter()
        .any(|pk| read_member(&env, pk).active_challenges == 2));
    for (job, prev) in [(&second, ingest), (&first, first.committee)] {
        for pk in &job.committee {
            let key = &find_operator_by_pk(&env.operators, pk).0;
            let live = member_liveness(&env, &key.pubkey(), job.job_id, &prev);
            send_tx(&mut env.svm, &live, key, &[key]);
        }
        assert_eq!(read_job(&env, job.job_id).erasure_resolved, 1);
    }
    assert_eq!(committee_heads(&env, &first), heads);
    for pk in first.committee.iter().chain(&second.committee) {
        assert_eq!(read_member(&env, pk).active_challenges, 0);
    }
}
