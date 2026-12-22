// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compiled-SBF end-to-end LiteSVM suite for the zero-alloc (`0 B` heap) programs:
//! `dreggference_program.so` and `dreggference_col_dispute.so` (`Dispute58`).

use std::path::PathBuf;

use dreggference_sdk::bond_dispute::{
    bond_dispute_record_pda, ix_open_bond_dispute, ix_release_bond_dispute, ix_settle_bond_slash,
    ix_stream_receipt_sig, ix_worker_receipt_client_sig, opslash_pda,
};
use dreggference_sdk::pool_tab::{
    ix_open_anon_pool_tab, ix_zk_freeze_stage, ix_zk_freeze_vk, ix_zk_grow_stage, ix_zk_init_stage,
    ix_zk_init_vk, ix_zk_verify_crank, ixs_zk_write_stage, ixs_zk_write_vk, pool_payword_chain,
    pool_spend_stage_len, pool_tab_address, zk_stage_pda, zk_stage_verified, zk_vk_frozen,
    zk_vk_pda,
};
use dreggference_wire::pool_spend::{
    pool_note, pool_spend_vk_payload, pool_spend_witness, QuadStep, SparseQuadPoolTree,
    POOL_QUAD_DEPTH, POOL_SPEND_ROWS, POOL_SPEND_STAGE_TAIL_BYTES, POOL_SPEND_VK_DIGEST,
    POOL_SPEND_WORDS,
};
use dreggference_sdk::pq_receipt::{
    fraud_stmt_job_digest, ix_close_mldsa_receipt_job, ix_open_mldsa_fraud_stmt_job,
    ix_crank_mldsa_receipt_job, ix_open_mldsa_receipt_job, ix_step_mldsa_receipt_job,
    ixs_write_mldsa_receipt_job, mldsa_job_pda, DEFAULT_STEP_ROWS, FALLBACK_STEP_ROWS,
};
use dreggference_sdk::pq_tab::{
    compounding_worker_payee, ix_claim_pq_tab_ticks, ix_finalize_tab_expiry,
    ix_initiate_tab_expiry, ix_open_pq_tab, pq_tab_chain_id, pq_tab_claim_checkpoints, pq_tab_pda,
    pq_tab_vault_pda, tab_token, TabPayees, TabToken,
};
use dreggference_sdk::{
    anon_pool_pda, anon_pool_vault_pda, d58_open_statement_message,
    d58_standalone_pda, dispute58_program_pda, dregg_mint_address, ix_advance_operator_epoch,
    ix_bond_operator,
    ix_compute_unit_limit, ix_d58_challenger_pick_chunk, ix_d58_close_dispute, ix_d58_open_dispute,
    ix_d58_open_statement_sig, ix_d58_resolve_case_b_step, ix_d58_select_case_b,
    ix_d58_worker_open_y, ix_d58_worker_post_coarse, ix_d58_worker_post_fine,
    ix_deposit_anon_pool_leaf, ix_dispute_winning_tile, ix_init_config, ix_register_model,
    ix_register_stream_model, ix_request_unbond, ix_update_config, ix_update_model_record,
    ix_withdraw_unbond,
    ix_init_anon_pool, loader_program_address, model_pda, operator_bond_pda, operator_vault_pda,
    pool_nullifier_pda, program_data_address, token_2022_program_address,
    token_program_address, D58OpenDisputeArgs,
};
use dreggference_wire::anon_pool::{
    spend_ticket_nonce, AnonPoolState, InitAnonPoolArgs, OpenAnonPoolTabArgs, PoolOpenClaim,
    PoolSpendGate, PoolVaultState,
};
use dreggference_wire::col_dispute::dispute58::host::{
    build_b58_tree, build_prefix_coarse_q58, build_q58_tree, build_w_mat_tree, build_y58_tree,
    extract_fine_slice_q58, find_first_bad_fine_step, read_onchain_fine_sums, MerkleTree58,
};
use dreggference_wire::col_dispute::dispute58::{
    addq58, center_q58, eval_case_b_sub16, off as d58_off, reduce_q58_i128, Dispute58Status,
    FaultKind, ScaleMode, CHALLENGER_BOND_LAMPORTS as DISPUTE58_BOND_LAMPORTS,
    DISPUTE58_CLOSED_MAGIC, DISPUTE58_STATE_LEN, DISPUTE58_TOMBSTONE_LEN, FINE_STEPS, Q_STREAM,
    SUB_CHUNK,
};
use dreggference_wire::col_dispute::{ptq1_0_encode, ptq1_block_leaf_hash, PTQ1_BLOCK_BYTES, TILE};
use dreggference_wire::pouw::{TileDisputeBundle, TileOpeningKind};
use dreggference_wire::protocol::{
    compute_reputation_weight, DisputeWinningTileArgs, DreggError, InitConfigArgs, ModelRecord,
    OperatorBond, ProtocolConfig, RegisterModelArgs, RegisterStreamModelArgs, UpdateConfigArgs,
    UpdateModelRecordArgs, COURT_WINDOW_SLOTS, DEFAULT_SLASH_BPS, DEFAULT_TREASURY_BPS, ED448_FRAUD_FINDER_BPS,
    NATIVE_SOL_MINT,
};
use dreggference_wire::receipt::{
    manifest_tree, qauth_message, sha256, stream_attest_message, ManifestEntry, ManifestProof,
    OpenBondDisputeArgs, StreamReceipt, WorkerReceiptBinding, WorkerStreamReceiptBody,
};
use dreggference_wire::tab_escrow::{
    ClaimPqTabArgs, OpenPqTabArgs, PoolTabTerms, TabEscrow, TabEscrowStatus, MAX_CLAIM_STEP_TICKS,
    MAX_TAB_HORIZON_SLOTS, MIN_CLAIM_GRACE_SLOTS, MIN_TAB_TERM_SLOTS,
};
use dreggference_wire::mldsa44::{derive_mldsa44_seed, WORKER_MLDSA44_SEED_DOMAIN};
use dreggference_wire::pq_receipt::{
    job as mldsa_job, job_state as mldsa_job_state, MldsaJobKind, PqAttestation,
};
use dreggference_wire::tab_voucher::{payword_iterate, CheckpointedTabPayer, TabTickVerifier};
use dreggference_sdk::pay_channel::{
    ix_close_pay_channel, ix_close_vault, ix_open_pay_channel, ix_open_vault,
    ix_request_channel_close, ix_settle_pay_channel, ix_top_up_vault, ix_withdraw_vault_free,
    pay_channel_pda, user_vault_pda, vault_token_pda, ChannelPayees,
};
use dreggference_wire::pay_channel::{
    channel_payer, channel_verifier, release_commitment, split_payout, ChannelTerms, OpenVaultArgs,
    PayChannel, SettleChannelArgs, UserVault, CHANNEL_CLOSE_GRACE_SLOTS,
};
use dreggference_wire::tab_voucher::merkle::{
    keccak256_block104, merkle_capacity, merkle_tick_position, MERKLE_TICK_MAX_WIRE_BYTES,
};
use ed25519_dalek::{Signer as EdSigner, SigningKey};
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_program_option::COption;
use solana_program_pack::Pack;
use solana_signer::Signer;
use spl_token_2022_interface::state::{
    Account as TokenAccountState, AccountState, Mint as TokenMintState,
};

#[path = "../../dreggference-node/tests/bonsai_column/mod.rs"]
mod bonsai_column;

const FIXTURE_BAD_H128: &[u8] =
    include_bytes!("../../../tests/fixtures/inadmissible_ptq1_stacked_h_r128.bin");
const FIXTURE_HONEST_PTQ1: &[u8] =
    include_bytes!("../../../tests/fixtures/winning_tile_ptq1_r128.bin");

fn deploy_so(name: &str) -> PathBuf {
    let env_key = match name {
        "dreggference_program.so" => Some("DREGG_PROGRAM_SO"),
        "dreggference_col_dispute.so" => Some("DISPUTE58_SO"),
        "dsig_solana_sbf.so" => Some("DSIG_SOLANA_SBF_SO"),
        _ => None,
    };
    if let Some(k) = env_key {
        if let Some(p) = std::env::var_os(k) {
            let pb = PathBuf::from(p);
            assert!(pb.exists(), "env {k} points to missing {}", pb.display());
            return pb;
        }
    }
    let deploy_dir = if name == "dsig_solana_sbf.so" {
        "../../../dsig-v2/crates/dsig-solana-sbf/target/deploy"
    } else {
        "../../target/deploy"
    };
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(deploy_dir).join(name);
    assert!(
        p.exists(),
        "missing compiled SBF binary {}; build with cargo-build-sbf first",
        p.display()
    );
    p
}

struct TestEnv {
    svm: LiteSVM,
    program_id: Address,
    court_id: Address,
    authority: Keypair,
    treasury_pk: Address,
    treasury_dregg: Address,
    operators: Vec<(Keypair, Address)>,
    /// `Ed448` seed whose derived `ML-DSA-44` key each registered operator pinned.
    pq_seeds: std::collections::HashMap<Address, [u8; 57]>,
}

fn kp_signing_key(kp: &Keypair) -> SigningKey {
    let seed: [u8; 32] = kp.to_bytes()[..32].try_into().unwrap();
    SigningKey::from_bytes(&seed)
}

fn send_tx(svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair, signers: &[&Keypair]) -> u64 {
    svm.expire_blockhash();
    let bh = svm.latest_blockhash();
    let tx = dreggference_sdk::pool_tab::build_zk_tx_auto(ixs, &payer.pubkey(), signers, bh, None)
        .expect("build_zk_tx_auto");
    let meta = svm
        .send_transaction(tx)
        .unwrap_or_else(|e| panic!("tx failed: {:?}\nlogs:\n{}", e.err, e.meta.logs.join("\n")));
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
    let tx = dreggference_sdk::pool_tab::build_zk_tx_auto(ixs, &payer.pubkey(), signers, bh, None)
        .expect("build_zk_tx_auto");
    svm.send_transaction(tx)
        .expect_err("expected transaction to fail")
}

fn expect_custom(failed: &litesvm::types::FailedTransactionMetadata, error: DreggError) {
    let shown = format!("{:?}", failed.err);
    assert!(
        shown.contains(&format!("Custom({})", error as u32)),
        "expected {error:?} (Custom({})), got {shown}\n{}",
        error as u32,
        failed.meta.logs.join("\n")
    );
}

fn set_token_mint(
    svm: &mut LiteSVM,
    mint: Address,
    decimals: u8,
    freeze_authority: COption<Address>,
) {
    set_token_mint_in(svm, token_2022_program_address(), mint, decimals, freeze_authority);
}

/// Install `mint` as an initialized mint of `token_program` (SPL Token or Token-2022).
fn set_token_mint_in(
    svm: &mut LiteSVM,
    token_program: Address,
    mint: Address,
    decimals: u8,
    freeze_authority: COption<Address>,
) {
    let state = TokenMintState {
        mint_authority: COption::Some(Address::new_unique()),
        supply: 1_000_000_000_000_000,
        decimals,
        is_initialized: true,
        freeze_authority,
    };
    let mut data = vec![0u8; TokenMintState::LEN];
    TokenMintState::pack(state, &mut data).unwrap();
    svm.set_account(
        mint,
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

fn create_token_account(svm: &mut LiteSVM, mint: Address, owner: Address, amount: u64) -> Address {
    create_token_account_in(svm, token_2022_program_address(), mint, owner, amount)
}

/// Install a token account of `token_program` (SPL Token or Token-2022) holding `amount`.
fn create_token_account_in(
    svm: &mut LiteSVM,
    token_program: Address,
    mint: Address,
    owner: Address,
    amount: u64,
) -> Address {
    let addr = Address::new_unique();
    let state = TokenAccountState {
        mint,
        owner,
        amount,
        delegate: COption::None,
        state: AccountState::Initialized,
        is_native: COption::None,
        delegated_amount: 0,
        close_authority: COption::None,
    };
    let mut data = vec![0u8; TokenAccountState::LEN];
    TokenAccountState::pack(state, &mut data).unwrap();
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

fn token_balance(svm: &LiteSVM, addr: &Address) -> u64 {
    let acc = svm.get_account(addr).expect("token account exists");
    TokenAccountState::unpack(&acc.data[..TokenAccountState::LEN])
        .unwrap()
        .amount
}

fn warp_slot(svm: &mut LiteSVM, slot: u64) {
    let mut c = svm.get_sysvar::<Clock>();
    c.slot = slot;
    svm.set_sysvar::<Clock>(&c);
}

fn warp_epoch(svm: &mut LiteSVM, epoch: u64) {
    let mut c = svm.get_sysvar::<Clock>();
    c.epoch = epoch;
    svm.set_sysvar::<Clock>(&c);
}

fn setup_env() -> TestEnv {
    let mut svm = LiteSVM::new();
    dreggference_node::channel::install_full_ed25519_precompile(&mut svm);

    let program_id = Address::new_unique();
    let court_id = Address::new_unique();
    svm.add_program_from_file(program_id, deploy_so("dreggference_program.so"))
        .unwrap();
    svm.add_program_from_file(court_id, deploy_so("dreggference_col_dispute.so"))
        .unwrap();

    let authority = Keypair::new();
    svm.airdrop(&authority.pubkey(), 100_000_000_000).unwrap();

    // Install BPFLoaderUpgradeab1e ProgramData account naming `authority`.
    let pdata = program_data_address(&program_id);
    let mut pdata_bytes = vec![0u8; 45];
    pdata_bytes[..4].copy_from_slice(&3u32.to_le_bytes());
    pdata_bytes[12] = 1;
    pdata_bytes[13..45].copy_from_slice(authority.pubkey().as_ref());
    svm.set_account(
        pdata,
        Account {
            lamports: 10_000_000,
            data: pdata_bytes,
            owner: loader_program_address(),
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();

    let dregg_mint = dregg_mint_address();
    set_token_mint(&mut svm, dregg_mint, 6, COption::None);

    let treasury_pk = Address::new_unique();
    svm.airdrop(&treasury_pk, 1_000_000).unwrap();
    let treasury_dregg = create_token_account(&mut svm, dregg_mint, treasury_pk, 0);

    let init_cu = send_tx(
        &mut svm,
        &[ix_init_config(
            &program_id,
            &authority.pubkey(),
            &InitConfigArgs {
                col_dispute_program_id: court_id.to_bytes(),
                dregg_mint: dregg_mint.to_bytes(),
                builder_treasury: treasury_pk.to_bytes(),
                treasury_bps: DEFAULT_TREASURY_BPS,
                slash_bps: DEFAULT_SLASH_BPS,
                unbond_slots: ProtocolConfig::min_required_unbond_slots(16).unwrap(),
                challenge_window_slots: 16,
                max_bond_cap: 100_000_000_000,
                min_operator_bond: 1_000_000_000,
                dregg_decimals: 6,
            },
        )],
        &authority,
        &[&authority],
    );
    println!("CU[init_config]: {init_cu}");

    let mut operators = Vec::new();
    for i in 0..2 {
        let op = Keypair::new();
        svm.airdrop(&op.pubkey(), 10_000_000_000).unwrap();
        let ata = create_token_account(&mut svm, dregg_mint, op.pubkey(), 100_000_000_000);
        let bond_cu = send_tx(
            &mut svm,
            &[ix_bond_operator(
                &program_id,
                &op.pubkey(),
                &ata,
                &dregg_mint,
                50_000_000_000,
                i == 0,
            )],
            &op,
            &[&op],
        );
        if i == 0 {
            println!("CU[bond_operator]: {bond_cu}");
        }
        operators.push((op, ata));
    }

    TestEnv {
        svm,
        program_id,
        court_id,
        authority,
        treasury_pk,
        treasury_dregg,
        operators,
        pq_seeds: std::collections::HashMap::new(),
    }
}

fn register_model(env: &mut TestEnv, model_id: u64, k: u32, n: u32, root: [u8; 32]) -> u64 {
    send_tx(
        &mut env.svm,
        &[ix_register_stream_model(
            &env.program_id,
            &env.authority.pubkey(),
            &RegisterStreamModelArgs {
                base: RegisterModelArgs {
                    model_id,
                    ptq1_merkle_root: root,
                    dim_m: 1,
                    dim_k: k,
                    dim_n: n,
                    dim_r: 128,
                    num_layers: 1,
                    block_admissible_flag: 1,
                    creator_royalty_pubkey: env.treasury_pk.to_bytes(),
                    royalty_bps: 0,
                },
                w_mat_root: root,
                h_mat_root: [0u8; 32],
                case_a_len: 0,
                scale_mode: 0,
                scale_shift_s: 0,
            },
        )],
        &env.authority,
        &[&env.authority],
    )
}

fn install_witness_account(svm: &mut LiteSVM, payload: &[u8]) -> Address {
    let addr = Address::new_unique();
    let mut data = vec![0u8; 37 + payload.len()];
    data[37..].copy_from_slice(payload);
    svm.set_account(
        addr,
        Account {
            lamports: svm.minimum_balance_for_rent_exemption(data.len()).max(1),
            data,
            owner: loader_program_address(),
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
    addr
}

/// The `ML-DSA-44` receipt key of an operator whose `Ed448` seed is `ed448_seed`, derived as the
/// worker derives it.
fn operator_mldsa44(ed448_seed: &[u8; 57]) -> (Vec<u8>, qsag_cred::MlDsaSigningKey) {
    let xi = derive_mldsa44_seed(WORKER_MLDSA44_SEED_DOMAIN, ed448_seed);
    qsag_cred::ml_dsa_keygen_from_seed(qsag_cred::MlDsaLevel::MlDsa44, &xi)
}

/// The `SHA-256` an operator pins at registration.
fn mldsa44_pk_hash(ed448_seed: &[u8; 57]) -> [u8; 32] {
    sha256(&[&operator_mldsa44(ed448_seed).0])
}

/// The operator's `ML-DSA-44` signature over the attestation of `receipt_digest`.
fn pq_attestation(ed448_seed: &[u8; 57], receipt_digest: &[u8; 32]) -> PqAttestation {
    pq_attestation_kind(ed448_seed, MldsaJobKind::StreamReceipt, receipt_digest)
}

/// The operator's `ML-DSA-44` signature over the attestation of `digest` of a job of `kind`.
fn pq_attestation_kind(ed448_seed: &[u8; 57], kind: MldsaJobKind, digest: &[u8; 32]) -> PqAttestation {
    let (pk, sk) = operator_mldsa44(ed448_seed);
    let sig = qsag_cred::ml_dsa_sign_deterministic(&sk, &kind.attest_message(digest), kind.ctx()).unwrap();
    PqAttestation {
        pk: pk.try_into().unwrap(),
        signature: sig.try_into().unwrap(),
    }
}

/// `failed` failed with the built-in `ProgramError` named `name` (e.g. `MissingRequiredSignature`).
fn expect_program_error(failed: &litesvm::types::FailedTransactionMetadata, name: &str) {
    let shown = format!("{:?}", failed.err);
    assert!(shown.contains(name), "expected {name}, got {shown}\n{}", failed.meta.logs.join("\n"));
}

/// `ML-DSA-44` rows per `STEP_MLDSA_RECEIPT_JOB` transaction (all `4` rows in 1 tx).
const PQ_ROWS_PER_STEP: u8 = DEFAULT_STEP_ROWS;

/// Open `challenger`'s `ML-DSA-44` job for `(operator, receipt_digest)` and stage `att` in it.
fn stage_receipt_pq(
    svm: &mut LiteSVM,
    program: &Address,
    challenger: &Keypair,
    operator: &Address,
    receipt_digest: &[u8; 32],
    att: &PqAttestation,
) {
    stage_pq(svm, program, challenger, operator, MldsaJobKind::StreamReceipt, receipt_digest, att);
}

/// Open `challenger`'s `ML-DSA-44` job of `kind` for `(operator, digest)` and stage `att` in it.
fn stage_pq(
    svm: &mut LiteSVM,
    program: &Address,
    challenger: &Keypair,
    operator: &Address,
    kind: MldsaJobKind,
    receipt_digest: &[u8; 32],
    att: &PqAttestation,
) {
    let owner = challenger.pubkey();
    let open = match kind {
        MldsaJobKind::StreamReceipt => ix_open_mldsa_receipt_job(program, &owner, operator, receipt_digest),
        MldsaJobKind::FraudStatement => ix_open_mldsa_fraud_stmt_job(program, &owner, operator, receipt_digest),
        MldsaJobKind::Ledger => panic!("ledger jobs are deployment-bound: pool5_ledger_litesvm opens them"),
        MldsaJobKind::LayerReceipt => panic!("layer jobs are deployment-bound: the program's hop_slash_litesvm opens them"),
    };
    send_tx(svm, &[open], challenger, &[challenger]);
    for ix in ixs_write_mldsa_receipt_job(program, &owner, receipt_digest, att) {
        send_tx(svm, &[ix], challenger, &[challenger]);
    }
}

/// Stage `att` and crank the job to a verdict. Returns the final state and the CU of every step.
fn prove_receipt_pq(
    svm: &mut LiteSVM,
    program: &Address,
    challenger: &Keypair,
    operator: &Address,
    receipt_digest: &[u8; 32],
    att: &PqAttestation,
) -> (u8, Vec<u64>) {
    prove_pq(svm, program, challenger, operator, MldsaJobKind::StreamReceipt, receipt_digest, att)
}

/// Stage `att` in a job of `kind` and crank it to a verdict. Returns the final state and the CU
/// of every step.
fn prove_pq(
    svm: &mut LiteSVM,
    program: &Address,
    challenger: &Keypair,
    operator: &Address,
    kind: MldsaJobKind,
    receipt_digest: &[u8; 32],
    att: &PqAttestation,
) -> (u8, Vec<u64>) {
    stage_pq(svm, program, challenger, operator, kind, receipt_digest, att);
    let job = mldsa_job_pda(program, receipt_digest, &challenger.pubkey());
    let mut cus = Vec::new();
    for _ in 0..8 {
        let state = svm.get_account(&job).unwrap().data[mldsa_job::STATE];
        if state == mldsa_job_state::ACCEPTED || state == mldsa_job_state::REJECTED {
            return (state, cus);
        }
        let step = ix_step_mldsa_receipt_job(program, &challenger.pubkey(), operator, receipt_digest, PQ_ROWS_PER_STEP);
        let cu = send_tx(svm, &[ix_compute_unit_limit(1_400_000), step], challenger, &[challenger]);
        assert!(
            cu <= 1_300_000,
            "ML-DSA-44 single-tx step used {cu} CU (> 1.30M CU budget with overflow-checks = true)"
        );
        cus.push(cu);
    }
    panic!("ML-DSA-44 job did not finish");
}

/// [`prove_receipt_pq`] with the operator's honest attestation; asserts `ACCEPTED`.
fn prove_honest_receipt_pq(
    svm: &mut LiteSVM,
    program: &Address,
    challenger: &Keypair,
    operator: &Address,
    ed448_seed: &[u8; 57],
    receipt_digest: &[u8; 32],
) {
    let att = pq_attestation(ed448_seed, receipt_digest);
    let (state, cus) = prove_receipt_pq(svm, program, challenger, operator, receipt_digest, &att);
    assert_eq!(state, mldsa_job_state::ACCEPTED);
    assert_eq!(cus.len(), 1, "expected 1-tx ML-DSA-44 STEP(rows=4) verification, got {cus:?}");
    println!("CU[ML-DSA-44 receipt job steps, {PQ_ROWS_PER_STEP} row(s)/tx]: {cus:?}");
}

/// Register `op`'s `OperatorNodeIdentity` and verify its proof of possession on chain. Returns
/// the `OperatorId` an escrow paying `op` names as `worker_ed448_id`. The identity pins the
/// `ML-DSA-44` key derived from the `Ed448` seed `[seed; 57]`.
fn verified_node_id(env: &mut TestEnv, op: &Keypair, seed: u8) -> [u8; 32] {
    use dreggference_wire::dregg_id::ed448::Ed448SigningKey;
    use dreggference_wire::dregg_id::node::OperatorId;
    use dreggference_wire::ed448_slash::job_state;
    let sk = Ed448SigningKey::from_seed([seed; 57]);
    let pq_root = [seed; 32];
    let mut log = ed448_slash_e2e::CuLog::new("register_node_id");
    assert_eq!(
        ed448_slash_e2e::register(env, op, &sk, &sk, pq_root, &mut log),
        job_state::ACCEPTED
    );
    OperatorId::derive(&sk.verifying_key(), &pq_root).0
}

/// One `DRGTAB01` escrow's off-chain parties: the payer's `PayWord` chain and the worker's
/// verifier pinned to the same `(tab, chain_id, pay_root)`.
struct TabSession {
    tab: Address,
    args: OpenPqTabArgs,
    chain_id: [u8; 32],
    payer: CheckpointedTabPayer,
    worker: TabTickVerifier,
}

impl TabSession {
    /// Terms and chain of an escrow from `payer` to `worker`, expiring `expiry_in` slots from
    /// now. `tag` separates the nonce, allowance, and seed of escrows opened by one payer.
    #[allow(clippy::too_many_arguments)]
    fn new(
        env: &TestEnv,
        payer: &Address,
        worker: &Address,
        worker_ed448_id: [u8; 32],
        tag: u8,
        model_id: u64,
        max_ticks: u32,
        unit_price: u64,
        payment_decimals: u8,
        expiry_in: u64,
    ) -> Self {
        let mut args = OpenPqTabArgs {
            nonce: sha256(&[b"tab-nonce", &[tag]]),
            allowance_id: sha256(&[b"tab-allowance", &[tag]]),
            pay_root: [0; 32],
            max_ticks,
            unit_price,
            expiry_slot: env.svm.get_sysvar::<Clock>().slot + expiry_in,
            claim_grace_slots: MIN_CLAIM_GRACE_SLOTS,
            payer_pq_root: sha256(&[b"tab-payer-pq-root", &[tag]]),
            worker_ed448_id,
            model_id,
            payment_decimals,
        };
        let tab = pq_tab_pda(&env.program_id, payer, &args.nonce).0;
        let chain_id = pq_tab_chain_id(
            &tab,
            &args.allowance_id,
            &args.payer_pq_root,
            worker,
            &args.worker_ed448_id,
        );
        let (payer, pay_root) = CheckpointedTabPayer::new(
            tab.to_bytes(),
            args.allowance_id,
            chain_id,
            max_ticks,
            sha256(&[b"tab-pay-seed", &[tag]]),
        )
        .unwrap();
        args.pay_root = pay_root;
        let worker = TabTickVerifier::new(
            tab.to_bytes(),
            args.allowance_id,
            chain_id,
            pay_root,
            max_ticks,
            unit_price,
            MAX_CLAIM_STEP_TICKS,
        )
        .unwrap();
        Self {
            tab,
            args,
            chain_id,
            payer,
            worker,
        }
    }

    /// The payer releases `n` more ticks as `108 B` wire frames; the worker verifies each.
    fn stream(&mut self, n: u32) {
        for _ in 0..n {
            let tick = self.payer.next_tick().unwrap();
            assert_eq!(self.worker.verify_wire_tick(&tick.to_wire_bytes()), Ok(1));
        }
    }

    /// The claims landing the worker's highest voucher on an escrow settled up to `settled_tick`.
    fn checkpoints(&self, settled_tick: u32) -> Vec<ClaimPqTabArgs> {
        pq_tab_claim_checkpoints(&self.chain_id, settled_tick, &self.worker.current_voucher())
    }

    /// The genuine preimage of `tick`, at or below the worker's highest verified tick.
    fn preimage_at(&self, tick: u32) -> [u8; 32] {
        let top = self.worker.current_voucher();
        payword_iterate(&top.tab_id, &self.chain_id, top.preimage, top.tick - tick)
    }
}

fn tab_escrow(svm: &LiteSVM, tab: &Address) -> TabEscrow {
    TabEscrow::unpack(&svm.get_account(tab).expect("escrow exists").data).unwrap()
}

fn lamports(svm: &LiteSVM, addr: &Address) -> u64 {
    svm.get_account(addr).map_or(0, |a| a.lamports)
}

fn is_closed(svm: &LiteSVM, addr: &Address) -> bool {
    svm.get_account(addr)
        .map_or(true, |a| a.lamports == 0 && a.data.is_empty())
}

#[test]
fn init_config_rejects_freeze_authority_and_enforces_bond_unbond_reputation() {
    // 1. Mint with freeze_authority != None MUST be rejected at INIT_CONFIG.
    {
        let mut svm = LiteSVM::new();
    dreggference_node::channel::install_full_ed25519_precompile(&mut svm);
        let program_id = Address::new_unique();
        let court_id = Address::new_unique();
        svm.add_program_from_file(program_id, deploy_so("dreggference_program.so"))
            .unwrap();
        svm.add_program_from_file(court_id, deploy_so("dreggference_col_dispute.so"))
            .unwrap();
        let auth = Keypair::new();
        svm.airdrop(&auth.pubkey(), 10_000_000_000).unwrap();
        let pdata = program_data_address(&program_id);
        let mut b = vec![0u8; 45];
        b[..4].copy_from_slice(&3u32.to_le_bytes());
        b[12] = 1;
        b[13..45].copy_from_slice(auth.pubkey().as_ref());
        svm.set_account(
            pdata,
            Account {
                lamports: 10_000_000,
                data: b,
                owner: loader_program_address(),
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();
        let frozen_mint = Address::new_unique();
        set_token_mint(&mut svm, frozen_mint, 6, COption::Some(auth.pubkey()));
        let args = InitConfigArgs {
            col_dispute_program_id: court_id.to_bytes(),
            dregg_mint: frozen_mint.to_bytes(),
            builder_treasury: auth.pubkey().to_bytes(),
            treasury_bps: DEFAULT_TREASURY_BPS,
            slash_bps: DEFAULT_SLASH_BPS,
            unbond_slots: ProtocolConfig::min_required_unbond_slots(16).unwrap(),
            challenge_window_slots: 16,
            max_bond_cap: 100_000_000_000,
            min_operator_bond: 1_000_000_000,
            dregg_decimals: 6,
        };
        let init = |args| ix_init_config(&program_id, &auth.pubkey(), args);
        let err = send_tx_err(&mut svm, &[init(&args)], &auth, &[&auth]);
        expect_custom(&err, DreggError::InvalidAccountData);

        set_token_mint(&mut svm, frozen_mint, 6, COption::None);
        let zero = InitConfigArgs { builder_treasury: [0; 32], ..args };
        let err = send_tx_err(&mut svm, &[init(&zero)], &auth, &[&auth]);
        expect_custom(&err, DreggError::InvalidBpsConfig);
        assert!(svm.get_account(&dreggference_sdk::config_pda(&program_id).0).is_none());
        send_tx(&mut svm, &[init(&args)], &auth, &[&auth]);
    }

    // 2. Reputation scaling, Sybil cap, unbond cooldown & withdrawal.
    let mut env = setup_env();
    for (operator, _) in &env.operators {
        let bond_pda = operator_bond_pda(&env.program_id, &operator.pubkey()).0;
        let bond = OperatorBond::unpack(&env.svm.get_account(&bond_pda).unwrap().data).unwrap();
        assert_eq!(bond.active, 1);
    }

    let (op, op_ata) = (env.operators[1].0.insecure_clone(), env.operators[1].1);
    warp_epoch(&mut env.svm, 20);
    send_tx(
        &mut env.svm,
        &[ix_advance_operator_epoch(
            &env.program_id,
            &env.authority.pubkey(),
            &op.pubkey(),
            15,
        )],
        &env.authority,
        &[&env.authority],
    );
    let bond = OperatorBond::unpack(
        &env.svm
            .get_account(&operator_bond_pda(&env.program_id, &op.pubkey()).0)
            .unwrap()
            .data,
    )
    .unwrap();
    assert_eq!(bond.epochs_clean, 15);
    assert_eq!(
        bond.reputation_weight,
        compute_reputation_weight(50_000_000_000, 100_000_000_000, 15)
    );

    // Partial unbond: cooldown enforced until unbond_ready_slot.
    send_tx(
        &mut env.svm,
        &[ix_request_unbond(&env.program_id, &op.pubkey(), 10_000_000_000)],
        &op,
        &[&op],
    );
    let early = send_tx_err(
        &mut env.svm,
        &[ix_withdraw_unbond(
            &env.program_id,
            &op.pubkey(),
            &op_ata,
            &dregg_mint_address(),
        )],
        &op,
        &[&op],
    );
    expect_custom(&early, DreggError::UnbondCooldownActive);

    let slot = env.svm.get_sysvar::<Clock>().slot;
    warp_slot(&mut env.svm, slot + ProtocolConfig::min_required_unbond_slots(16).unwrap() + 1);
    let before = token_balance(&env.svm, &op_ata);
    send_tx(
        &mut env.svm,
        &[ix_withdraw_unbond(
            &env.program_id,
            &op.pubkey(),
            &op_ata,
            &dregg_mint_address(),
        )],
        &op,
        &[&op],
    );
    assert_eq!(token_balance(&env.svm, &op_ata), before + 10_000_000_000);
}

#[test]
fn zero_alloc_dispute_winning_tile_deactivates_h128_and_blocks_open_pq_tab() {
    let mut env = setup_env();
    // 1. Register a model whose PTQ1_0 Merkle root commits an inadmissible Walsh-Hadamard H_128 tile
    //    (padded to K=5120, N=128 with the H_128 fixture tile at (0, 0) and a sibling chain).
    let bad_bundle = TileDisputeBundle::from_bytes(&FIXTURE_BAD_H128[32..]).unwrap();
    let TileOpeningKind::InadmissiblePtq1Block {
        prime_idx,
        opening,
        ..
    } = bad_bundle.opening
    else {
        panic!("expected InadmissiblePtq1Block");
    };
    let leaf0 = ptq1_block_leaf_hash(0, 0, &opening.blocks, &opening.q);
    // Build a 40-tile tree (K = 5120, N = 128 => depth 6) placing the inadmissible tile at index 0.
    let mut leaves = vec![[0x33u8; 32]; 40];
    leaves[0] = leaf0;
    let mut level = leaves.clone();
    level.resize(64, [0; 32]);
    let mut path = Vec::new();
    let mut idx = 0usize;
    while level.len() > 1 {
        path.push(level[idx ^ 1]);
        level = level
            .chunks_exact(2)
            .map(|p| dreggference_wire::node_hash(&p[0], &p[1]))
            .collect();
        idx >>= 1;
    }
    let bad_root = level[0];
    register_model(&mut env, 77, 5120, 128, bad_root);

    let mut witness = Vec::with_capacity(TILE * 28 + TILE + path.len() * 32);
    witness.extend_from_slice(&opening.blocks);
    for &qv in &opening.q {
        witness.push(qv as u8);
    }
    for sib in &path {
        witness.extend_from_slice(sib);
    }
    let witness_addr = install_witness_account(&mut env.svm, &witness);

    let cu = send_tx(
        &mut env.svm,
        &[
            ix_compute_unit_limit(1_400_000),
            ix_dispute_winning_tile(
                &env.program_id,
                77,
                &witness_addr,
                &DisputeWinningTileArgs {
                    witness_offset: 37,
                    prime_idx,
                    bl: 0,
                    bj: 0,
                    off_diag_idx: 12,
                    path_len: path.len() as u8,
                },
            ),
        ],
        &env.authority,
        &[&env.authority],
    );
    println!("CU[dispute_winning_tile H_128 zero-alloc]: {cu}");

    let model = ModelRecord::unpack(
        &env.svm
            .get_account(&model_pda(&env.program_id, 77).0)
            .unwrap()
            .data,
    )
    .unwrap();
    assert_eq!(model.block_admissible_flag, 0);

    // `OPEN_PQ_TAB` on a deactivated model MUST be rejected by the model admission check.
    let owner = Keypair::new();
    env.svm.airdrop(&owner.pubkey(), 2_000_000_000).unwrap();
    let worker_kp = env.operators[0].0.insecure_clone();
    let worker_ed448_id = verified_node_id(&mut env, &worker_kp, 0x31);
    let blocked = TabSession::new(
        &env,
        &owner.pubkey(),
        &worker_kp.pubkey(),
        worker_ed448_id,
        1,
        77,
        1_000,
        1_000,
        9,
        500,
    );
    let err = send_tx_err(
        &mut env.svm,
        &[ix_open_pq_tab(
            &env.program_id,
            &owner.pubkey(),
            &worker_kp.pubkey(),
            &blocked.args,
            None,
        )],
        &owner,
        &[&owner],
    );
    expect_custom(&err, DreggError::PqTabInvalid);
    assert!(is_closed(&env.svm, &blocked.tab));

    // 2. Honest admissible PTQ1_0 tile MUST be rejected by DISPUTE_WINNING_TILE.
    let honest_bundle = TileDisputeBundle::from_bytes(&FIXTURE_HONEST_PTQ1[32..]).unwrap();
    let TileOpeningKind::Ptq1(po) = honest_bundle.opening else {
        panic!("expected Ptq1");
    };
    let hleaf = ptq1_block_leaf_hash(0, 0, &po.blocks, &po.q);
    let mut hlevel = vec![[0x44u8; 32]; 40];
    hlevel[0] = hleaf;
    hlevel.resize(64, [0; 32]);
    let mut hpath = Vec::new();
    let mut hidx = 0usize;
    while hlevel.len() > 1 {
        hpath.push(hlevel[hidx ^ 1]);
        hlevel = hlevel
            .chunks_exact(2)
            .map(|p| dreggference_wire::node_hash(&p[0], &p[1]))
            .collect();
        hidx >>= 1;
    }
    register_model(&mut env, 78, 5120, 128, hlevel[0]);
    // The same terms on the admissible model open: the rejection above was the model's.
    let admitted = OpenPqTabArgs {
        model_id: 78,
        ..blocked.args
    };
    send_tx(
        &mut env.svm,
        &[ix_open_pq_tab(
            &env.program_id,
            &owner.pubkey(),
            &worker_kp.pubkey(),
            &admitted,
            None,
        )],
        &owner,
        &[&owner],
    );
    assert_eq!(tab_escrow(&env.svm, &blocked.tab).model_id, 78);
    let mut hw = Vec::new();
    hw.extend_from_slice(&po.blocks);
    for &qv in &po.q {
        hw.push(qv as u8);
    }
    for sib in &hpath {
        hw.extend_from_slice(sib);
    }
    let hw_addr = install_witness_account(&mut env.svm, &hw);
    for sel in [0u8, 12, 13, 14] {
        let herr = send_tx_err(
            &mut env.svm,
            &[
                ix_compute_unit_limit(1_400_000),
                ix_dispute_winning_tile(
                    &env.program_id,
                    78,
                    &hw_addr,
                    &DisputeWinningTileArgs {
                        witness_offset: 37,
                        prime_idx: 0,
                        bl: 0,
                        bj: 0,
                        off_diag_idx: sel,
                        path_len: hpath.len() as u8,
                    },
                ),
            ],
            &env.authority,
            &[&env.authority],
        );
        println!(
            "CU[dispute_winning_tile honest reject sel={sel}]: {}",
            herr.meta.compute_units_consumed
        );
        expect_custom(&herr, DreggError::TileDisputeFailed);
    }
}

/// `OPEN_PQ_TAB` for `session`, funded from `owner` in lamports or in `token`.
fn open_tab(
    env: &mut TestEnv,
    owner: &Keypair,
    worker: &Address,
    session: &TabSession,
    token: Option<(TabToken, Address)>,
) -> u64 {
    send_tx(
        &mut env.svm,
        &[ix_open_pq_tab(&env.program_id, &owner.pubkey(), worker, &session.args, token)],
        owner,
        &[owner],
    )
}

#[test]
fn pq_tab_open_enforces_minimum_term_onchain() {
    let mut env = setup_env();
    warp_slot(&mut env.svm, 100);
    register_model(&mut env, 1, 5120, 128, [0x11; 32]);
    let worker_kp = env.operators[0].0.insecure_clone();
    let worker = worker_kp.pubkey();
    let worker_ed448_id = verified_node_id(&mut env, &worker_kp, 0x4F);
    let owner = Keypair::new();
    env.svm.airdrop(&owner.pubkey(), 10_000_000_000).unwrap();

    for (tag, expiry_in) in [
        (0xD0, 0),
        (0xD1, 1),
        (0xD2, MIN_TAB_TERM_SLOTS - 1),
    ] {
        let session = TabSession::new(
            &env,
            &owner.pubkey(),
            &worker,
            worker_ed448_id,
            tag,
            1,
            100,
            10_000,
            9,
            expiry_in,
        );
        let err = send_tx_err(
            &mut env.svm,
            &[ix_open_pq_tab(&env.program_id, &owner.pubkey(), &worker, &session.args, None)],
            &owner,
            &[&owner],
        );
        expect_custom(&err, DreggError::PqTabInvalid);
        assert!(env.svm.get_account(&session.tab).is_none_or(|a| a.data.is_empty()));
    }

    let boundary = TabSession::new(
        &env,
        &owner.pubkey(),
        &worker,
        worker_ed448_id,
        0xD3,
        1,
        100,
        10_000,
        9,
        MIN_TAB_TERM_SLOTS,
    );
    open_tab(&mut env, &owner, &worker, &boundary, None);
    assert_eq!(tab_escrow(&env.svm, &boundary.tab).expiry_slot, boundary.args.expiry_slot);
}

/// An escrow pins its worker's stake until a receipt served on its last claim slot is past its
/// dispute horizon: no unbond started after the open, nor one already pending, lets the stake
/// leave before a scan slash, an `Ed448` slash or a bond dispute could still reach it.
#[test]
fn pq_tab_open_locks_the_worker_unbond_through_the_tab_dispute_horizon() {
    let mut env = setup_env();
    warp_slot(&mut env.svm, 100);
    register_model(&mut env, 1, 5120, 128, [0x11; 32]);
    let (worker_kp, worker_ata) = (env.operators[0].0.insecure_clone(), env.operators[0].1);
    let worker = worker_kp.pubkey();
    let worker_ed448_id = verified_node_id(&mut env, &worker_kp, 0x4E);
    let owner = Keypair::new();
    env.svm.airdrop(&owner.pubkey(), 10_000_000_000).unwrap();
    let bond_pda = operator_bond_pda(&env.program_id, &worker).0;
    let bond_of = |svm: &LiteSVM| OperatorBond::unpack(&svm.get_account(&bond_pda).unwrap().data).unwrap();
    let session = |env: &TestEnv, tag: u8, expiry_in: u64| {
        TabSession::new(env, &owner.pubkey(), &worker, worker_ed448_id, tag, 1, 100, 10_000, 9, expiry_in)
    };

    // A claimable horizon beyond the cap is refused: it would let a stranger hold the stake.
    let too_long = session(&env, 0xE0, MAX_TAB_HORIZON_SLOTS);
    let e = send_tx_err(
        &mut env.svm,
        &[ix_open_pq_tab(&env.program_id, &owner.pubkey(), &worker, &too_long.args, None)],
        &owner,
        &[&owner],
    );
    expect_custom(&e, DreggError::PqTabInvalid);

    // A tab that outlives the unbond delay several times over.
    let unbond_delay = ProtocolConfig::min_required_unbond_slots(16).unwrap();
    let tab = session(&env, 0xE1, 4 * unbond_delay);
    assert_eq!(bond_of(&env.svm).withdraw_locked_until_slot, 0);
    open_tab(&mut env, &owner, &worker, &tab, None);
    let last_claim = tab.args.last_claim_slot().unwrap();
    let lock = bond_of(&env.svm).withdraw_locked_until_slot;
    assert_eq!(lock, ProtocolConfig::tab_withdraw_lock_slot(16, last_claim).unwrap());
    assert!(lock >= last_claim + 16 + COURT_WINDOW_SLOTS, "a receipt on the last claim slot is still judged");

    // The worker unbonds right after the open.
    send_tx(
        &mut env.svm,
        &[ix_request_unbond(&env.program_id, &worker, 10_000_000_000)],
        &worker_kp,
        &[&worker_kp],
    );
    let ready = bond_of(&env.svm).unbond_ready_slot;
    assert!(ready < lock);

    // No new escrow is opened to a worker whose stake is on its way out.
    let second = session(&env, 0xE2, 1_000);
    let e = send_tx_err(
        &mut env.svm,
        &[ix_open_pq_tab(&env.program_id, &owner.pubkey(), &worker, &second.args, None)],
        &owner,
        &[&owner],
    );
    expect_custom(&e, DreggError::OperatorUnbonding);

    let withdraw = ix_withdraw_unbond(&env.program_id, &worker, &worker_ata, &dregg_mint_address());
    // The unbond delay alone has passed: still locked by the escrow.
    for slot in [ready, lock - 1] {
        warp_slot(&mut env.svm, slot);
        let e = send_tx_err(&mut env.svm, &[withdraw.clone()], &worker_kp, &[&worker_kp]);
        expect_custom(&e, DreggError::UnbondCooldownActive);
    }
    warp_slot(&mut env.svm, lock);
    let before = token_balance(&env.svm, &worker_ata);
    send_tx(&mut env.svm, &[withdraw], &worker_kp, &[&worker_kp]);
    assert_eq!(token_balance(&env.svm, &worker_ata), before + 10_000_000_000);
}

/// One `CLAIM_PQ_TAB_TICKS` checkpoint, submitted by the config authority (claims are
/// permissionless), under the full compute budget.
fn claim_ix(
    env: &TestEnv,
    session: &TabSession,
    worker: &Address,
    payees: &TabPayees,
    token: Option<TabToken>,
    args: &ClaimPqTabArgs,
) -> [Instruction; 2] {
    [
        ix_compute_unit_limit(1_400_000),
        ix_claim_pq_tab_ticks(
            &env.program_id,
            &session.tab,
            worker,
            session.args.model_id,
            payees,
            token,
            args,
        ),
    ]
}

/// Land every checkpoint of the worker's highest voucher. Returns the largest claim's CU.
fn claim_voucher(
    env: &mut TestEnv,
    session: &TabSession,
    worker: &Address,
    payees: &TabPayees,
    token: Option<TabToken>,
) -> u64 {
    let settled = tab_escrow(&env.svm, &session.tab).settled_tick;
    let authority = env.authority.insecure_clone();
    let mut max_cu = 0;
    for c in session.checkpoints(settled) {
        let ixs = claim_ix(env, session, worker, payees, token, &c);
        let cu = send_tx(&mut env.svm, &ixs, &authority, &[&authority]);
        assert!(cu < 1_400_000, "a 4096-step sol_keccak256 checkpoint must fit one transaction");
        max_cu = max_cu.max(cu);
    }
    max_cu
}

/// The claim rejections every funding kind shares, on an escrow settled below the worker's
/// voucher: replay, forged preimage, a jump over the step cap, the other mint kind's account
/// layout, and a payee the escrow does not commit to.
fn assert_claim_rejections(
    env: &mut TestEnv,
    session: &mut TabSession,
    worker: &Address,
    payees: &TabPayees,
    token: Option<TabToken>,
    other_layout: Option<TabToken>,
    wrong_worker_payee: Address,
) {
    let authority = env.authority.insecure_clone();
    let settled = tab_escrow(&env.svm, &session.tab).settled_tick;
    assert!(settled > 0);
    let reject = |env: &mut TestEnv, ixs: [Instruction; 2], want: DreggError| {
        let failed = send_tx_err(&mut env.svm, &ixs, &authority, &[&authority]);
        expect_custom(&failed, want);
    };

    // A settled tick again, with its genuine preimage.
    let replay = ClaimPqTabArgs { tick: settled, preimage: session.preimage_at(settled) };
    let ixs = claim_ix(env, session, worker, payees, token, &replay);
    reject(env, ixs, DreggError::PqTabClaimInvalid);

    // One fresh tick with a forged preimage.
    session.stream(1);
    let honest = session.checkpoints(settled).pop().unwrap();
    let mut forged = honest;
    forged.preimage[7] ^= 1;
    let ixs = claim_ix(env, session, worker, payees, token, &forged);
    reject(env, ixs, DreggError::PqTabClaimInvalid);

    // The honest tick with the account layout of the other mint kind, and to a foreign payee.
    let ixs = claim_ix(env, session, worker, payees, other_layout, &honest);
    reject(env, ixs, DreggError::MintMismatch);
    let foreign = TabPayees { worker: wrong_worker_payee, ..*payees };
    let ixs = claim_ix(env, session, worker, &foreign, token, &honest);
    reject(env, ixs, DreggError::Unauthorized);

    // A genuine preimage more than `MAX_CLAIM_STEP_TICKS` above the checkpoint.
    session.stream(MAX_CLAIM_STEP_TICKS);
    let top = session.worker.current_voucher();
    let jump = ClaimPqTabArgs { tick: top.tick, preimage: top.preimage };
    let ixs = claim_ix(env, session, worker, payees, token, &jump);
    reject(env, ixs, DreggError::PqTabClaimInvalid);
    assert_eq!(tab_escrow(&env.svm, &session.tab).settled_tick, settled);
}

/// Run the two-phase expiry of `session`'s escrow: neither phase can be entered early, the
/// worker's outstanding voucher still lands while the escrow is expiring, and finalize closes
/// the escrow. Returns the CU of `(initiate, finalize)`.
fn expire_tab(
    env: &mut TestEnv,
    session: &TabSession,
    worker: &Address,
    payees: &TabPayees,
    token: Option<TabToken>,
    payer: &Address,
    payer_token: Option<Address>,
) -> (u64, u64) {
    let authority = env.authority.insecure_clone();
    let initiate = ix_initiate_tab_expiry(&env.program_id, &session.tab);
    let finalize = ix_finalize_tab_expiry(
        &env.program_id,
        &session.tab,
        payer,
        token.zip(payer_token),
    );
    let early = send_tx_err(&mut env.svm, &[initiate.clone()], &authority, &[&authority]);
    expect_custom(&early, DreggError::PqTabExpiryWindow);

    warp_slot(&mut env.svm, session.args.expiry_slot + session.args.claim_grace_slots + 1);
    let initiate_cu = send_tx(&mut env.svm, &[initiate.clone()], &authority, &[&authority]);
    let twice = send_tx_err(&mut env.svm, &[initiate], &authority, &[&authority]);
    expect_custom(&twice, DreggError::PqTabExpiryWindow);
    let escrow = tab_escrow(&env.svm, &session.tab);
    assert_eq!(escrow.status, TabEscrowStatus::Expiring as u8);

    // The payer cannot cut the claim window: finalize is refused, the voucher still lands.
    let early = send_tx_err(&mut env.svm, &[finalize.clone()], &authority, &[&authority]);
    expect_custom(&early, DreggError::PqTabExpiryWindow);
    claim_voucher(env, session, worker, payees, token);
    assert_eq!(
        tab_escrow(&env.svm, &session.tab).settled_tick,
        session.worker.highest_tick()
    );

    warp_slot(&mut env.svm, escrow.expiry_initiated_slot + MIN_CLAIM_GRACE_SLOTS);
    let finalize_cu = send_tx(&mut env.svm, &[finalize], &authority, &[&authority]);
    assert!(is_closed(&env.svm, &session.tab), "escrow closed");
    (initiate_cu, finalize_cu)
}

#[test]
fn tab_10000_ticks_claim_in_3_checkpoints_dregg_100pct_compounded_sol_and_spl_85_15_with_refund() {
    let mut env = setup_env();
    let reg_cu = register_model(&mut env, 1, 5120, 128, bonsai_column::ROOT);
    println!("CU[register_model]: {reg_cu}");
    let owner = Keypair::new();
    env.svm.airdrop(&owner.pubkey(), 5_000_000_000).unwrap();
    let worker_kp = env.operators[0].0.insecure_clone(); // auto_compound == 1
    let worker = worker_kp.pubkey();
    let worker_ed448_id = verified_node_id(&mut env, &worker_kp, 0x41);
    let bond_of = |env: &TestEnv| {
        let data = env.svm.get_account(&operator_bond_pda(&env.program_id, &worker).0).unwrap().data;
        OperatorBond::unpack(&data).unwrap()
    };

    // Part A: Token-2022 $DREGG. 10,000 ticks land in 3 checkpoints, 100% to the worker,
    // auto-compounded into its bond vault, 0% treasury.
    let dregg_mint = dregg_mint_address();
    let dregg = TabToken { mint: dregg_mint, token_program: token_2022_program_address() };
    let deposit = 20_000_000u64;
    let owner_dregg = create_token_account(&mut env.svm, dregg_mint, owner.pubkey(), deposit);
    let mut a = TabSession::new(&env, &owner.pubkey(), &worker, worker_ed448_id, 1, 1, 20_000, 1_000, 6, 2_000);
    let open_cu = open_tab(&mut env, &owner, &worker, &a, Some((dregg, owner_dregg)));
    println!("CU[open_pq_tab $DREGG]: {open_cu}");
    let a_vault = pq_tab_vault_pda(&env.program_id, &a.tab).0;
    assert_eq!((token_balance(&env.svm, &owner_dregg), token_balance(&env.svm, &a_vault)), (0, deposit));
    let opened = tab_escrow(&env.svm, &a.tab);
    assert_eq!(opened.payment_mint, dregg_mint.to_bytes());
    assert_eq!(opened.payword_id, a.tab.to_bytes());
    assert_eq!(tab_token(&opened, &dregg.token_program), Some(dregg));

    a.stream(10_000);
    assert_eq!(a.checkpoints(0).len(), 3);
    let bond_vault = operator_vault_pda(&env.program_id, &worker).0;
    assert_eq!(compounding_worker_payee(&env.program_id, &worker), bond_vault);
    let a_payees = TabPayees { worker: bond_vault, treasury: env.treasury_dregg, royalty: env.treasury_dregg };
    let (vault_before, treas_before, bond_before) =
        (token_balance(&env.svm, &bond_vault), token_balance(&env.svm, &env.treasury_dregg), bond_of(&env));
    let claim_cu = claim_voucher(&mut env, &a, &worker, &a_payees, Some(dregg));
    println!("CU[claim_pq_tab_ticks $DREGG, 4096-step checkpoint]: {claim_cu}");
    let paid = 10_000 * 1_000;
    assert_eq!(tab_escrow(&env.svm, &a.tab).settled_tick, 10_000);
    assert_eq!(token_balance(&env.svm, &bond_vault), vault_before + paid);
    assert_eq!(token_balance(&env.svm, &env.treasury_dregg), treas_before, "0% protocol cut in $DREGG");
    assert_eq!(token_balance(&env.svm, &a_vault), deposit - paid);
    let bond_after = bond_of(&env);
    assert_eq!(bond_after.bonded_amount, bond_before.bonded_amount + paid);
    assert!(bond_after.reputation_weight >= bond_before.reputation_weight);

    assert_claim_rejections(&mut env, &mut a, &worker, &a_payees, Some(dregg), None, owner_dregg);
    let (init_cu, fin_cu) =
        expire_tab(&mut env, &a, &worker, &a_payees, Some(dregg), &owner.pubkey(), Some(owner_dregg));
    println!("CU[initiate_tab_expiry $DREGG]: {init_cu}");
    println!("CU[finalize_tab_expiry $DREGG]: {fin_cu}");
    // Every tick the worker verified was paid; the rest of the deposit is back with the payer.
    let earned = u64::from(a.worker.highest_tick()) * 1_000;
    assert_eq!(token_balance(&env.svm, &bond_vault), vault_before + earned);
    assert_eq!(token_balance(&env.svm, &owner_dregg), deposit - earned);
    assert!(is_closed(&env.svm, &a_vault), "token vault closed");

    // Part B: SOL lamports split 85% worker / 15% treasury (royalty 0).
    let mut b = TabSession::new(&env, &owner.pubkey(), &worker, worker_ed448_id, 2, 1, 10_000, 100, 9, 2_000);
    let open_cu = open_tab(&mut env, &owner, &worker, &b, None);
    println!("CU[open_pq_tab SOL]: {open_cu}");
    assert!(tab_escrow(&env.svm, &b.tab).is_native_sol());
    b.stream(4_000);
    let b_payees = TabPayees { worker, treasury: env.treasury_pk, royalty: env.treasury_pk };
    let (w_before, t_before, tab_before) =
        (lamports(&env.svm, &worker), lamports(&env.svm, &env.treasury_pk), lamports(&env.svm, &b.tab));
    let claim_cu = claim_voucher(&mut env, &b, &worker, &b_payees, None);
    println!("CU[claim_pq_tab_ticks SOL, 4000-step checkpoint]: {claim_cu}");
    assert_eq!(lamports(&env.svm, &worker), w_before + 340_000);
    assert_eq!(lamports(&env.svm, &env.treasury_pk), t_before + 60_000);
    assert_eq!(lamports(&env.svm, &b.tab), tab_before - 400_000, "exact lamport conservation");
    assert_claim_rejections(&mut env, &mut b, &worker, &b_payees, None, Some(dregg), owner.pubkey());
    let owner_before = lamports(&env.svm, &owner.pubkey());
    let (init_cu, fin_cu) = expire_tab(&mut env, &b, &worker, &b_payees, None, &owner.pubkey(), None);
    println!("CU[initiate_tab_expiry SOL]: {init_cu}");
    println!("CU[finalize_tab_expiry SOL]: {fin_cu}");
    let unclaimed = u64::from(10_000 - b.worker.highest_tick()) * 100;
    assert!(
        lamports(&env.svm, &owner.pubkey()) > owner_before + unclaimed,
        "unclaimed deposit and rent refunded to the payer"
    );

    // Part C: a plain SPL Token mint splits 85/15 through token accounts and never compounds.
    let spl_program = token_program_address();
    let spl_mint = Address::new_unique();
    set_token_mint_in(&mut env.svm, spl_program, spl_mint, 6, COption::None);
    let spl = TabToken { mint: spl_mint, token_program: spl_program };
    let owner_spl = create_token_account_in(&mut env.svm, spl_program, spl_mint, owner.pubkey(), 1_000_000);
    let worker_spl = create_token_account_in(&mut env.svm, spl_program, spl_mint, worker, 0);
    let treasury_spl = create_token_account_in(&mut env.svm, spl_program, spl_mint, env.treasury_pk, 0);
    let mut c = TabSession::new(&env, &owner.pubkey(), &worker, worker_ed448_id, 3, 1, 10_000, 100, 6, 2_000);
    let open_cu = open_tab(&mut env, &owner, &worker, &c, Some((spl, owner_spl)));
    println!("CU[open_pq_tab SPL]: {open_cu}");
    c.stream(4_000);
    let c_payees = TabPayees { worker: worker_spl, treasury: treasury_spl, royalty: treasury_spl };
    let bond_before = bond_of(&env).bonded_amount;
    let claim_cu = claim_voucher(&mut env, &c, &worker, &c_payees, Some(spl));
    println!("CU[claim_pq_tab_ticks SPL, 4000-step checkpoint]: {claim_cu}");
    assert_eq!(token_balance(&env.svm, &worker_spl), 340_000);
    assert_eq!(token_balance(&env.svm, &treasury_spl), 60_000);
    assert_eq!(bond_of(&env).bonded_amount, bond_before, "only $DREGG compounds");
    assert_claim_rejections(&mut env, &mut c, &worker, &c_payees, Some(spl), None, owner_spl);
    expire_tab(&mut env, &c, &worker, &c_payees, Some(spl), &owner.pubkey(), Some(owner_spl));
    let earned = u64::from(c.worker.highest_tick()) * 100;
    assert_eq!(token_balance(&env.svm, &worker_spl) + token_balance(&env.svm, &treasury_spl), earned);
    assert_eq!(token_balance(&env.svm, &owner_spl), 1_000_000 - earned);
}

/// Chains of `2^6` ticks under a tree of `2^14` chains: `2^20` ticks, any of which settles by at
/// most `64` chain steps and `14` tree levels.
const CHANNEL_LOG2_LEN: u8 = 6;
const CHANNEL_LOG2_CHAINS: u8 = 14;

fn user_vault(svm: &LiteSVM, vault: &Address) -> UserVault {
    UserVault::unpack(&svm.get_account(vault).expect("vault exists").data).unwrap()
}

/// One `UserVault` from open to close, in SOL or in `token`: open, top up, withdraw free
/// balance, open a `2^20`-tick channel, settle the costliest tick of a chain in one transaction,
/// close the channel (by the payee's release when `release_closes`, otherwise by the owner's
/// request and its grace), close the vault. Returns the CU of the costliest settlement.
fn vault_channel_lifecycle(env: &mut TestEnv, label: &str, token: Option<TabToken>, release_closes: bool) -> u64 {
    let program = env.program_id;
    let cranker = env.authority.insecure_clone();
    let (owner, payee) = (Keypair::new(), Keypair::new());
    env.svm.airdrop(&owner.pubkey(), 5_000_000_000).unwrap();
    env.svm.airdrop(&payee.pubkey(), 1_000_000_000).unwrap();
    let (deposit, top_up, withdrawn, unit_price) = (8_000_000u64, 2_000_000u64, 500_000u64, 3u64);

    // Where the owner, the payee and the treasury each hold the vault's asset.
    let (owner_at, payee_at, treasury_at) = match token {
        None => (owner.pubkey(), payee.pubkey(), env.treasury_pk),
        Some(t) => (
            create_token_account_in(&mut env.svm, t.token_program, t.mint, owner.pubkey(), deposit + top_up),
            create_token_account_in(&mut env.svm, t.token_program, t.mint, payee.pubkey(), 0),
            create_token_account_in(&mut env.svm, t.token_program, t.mint, env.treasury_pk, 0),
        ),
    };
    let user_token = token.map(|t| (t, owner_at));
    let held = |svm: &LiteSVM, at: &Address| if token.is_some() { token_balance(svm, at) } else { lamports(svm, at) };

    let args = OpenVaultArgs { nonce: [0x5A; 32], deposit, decimals: 6 };
    let vault = user_vault_pda(&program, &owner.pubkey(), &args.nonce).0;
    let vault_token = vault_token_pda(&program, &vault).0;
    // What holds the deposit: the vault account itself, or its token account.
    let custody = if token.is_some() { vault_token } else { vault };
    let cu = send_tx(&mut env.svm, &[ix_open_vault(&program, &owner.pubkey(), &args, user_token)], &owner, &[&owner]);
    println!("CU[open_vault {label}]: {cu}");
    let top = ix_top_up_vault(&program, &owner.pubkey(), &vault, top_up, user_token);
    let cu = send_tx(&mut env.svm, &[top], &owner, &[&owner]);
    println!("CU[top_up_vault {label}]: {cu}");
    let custody_before = held(&env.svm, &custody);
    let withdraw = ix_withdraw_vault_free(&program, &owner.pubkey(), &vault, withdrawn, user_token);
    let cu = send_tx(&mut env.svm, &[withdraw], &owner, &[&owner]);
    println!("CU[withdraw_vault_free {label}]: {cu}");
    let funded = deposit + top_up - withdrawn;
    assert_eq!(held(&env.svm, &custody), custody_before - withdrawn);
    let state = user_vault(&env.svm, &vault);
    assert_eq!((state.free_balance, state.reserved_balance, state.open_channels), (funded, 0, 0));
    assert_eq!(state.asset, token.map_or(NATIVE_SOL_MINT, |t| t.mint.to_bytes()));
    assert_eq!(state.settle_dom, program.to_bytes());
    if token.is_some() {
        assert_eq!((token_balance(&env.svm, &owner_at), token_balance(&env.svm, &custody)), (withdrawn, funded));
    }

    // The channel reserves its whole cap out of the free balance.
    let cap_ticks = merkle_capacity(CHANNEL_LOG2_LEN, CHANNEL_LOG2_CHAINS).unwrap();
    let (channel_id, release) = ([0xC4; 32], [0x5E; 32]);
    let (dom, vault_id) = (program.to_bytes(), vault.to_bytes());
    let (mut payer, seg_root) =
        channel_payer(&dom, &vault_id, &channel_id, CHANNEL_LOG2_LEN, CHANNEL_LOG2_CHAINS, cap_ticks, [0x77; 32])
            .unwrap();
    let terms = ChannelTerms {
        channel_id,
        payee: payee.pubkey().to_bytes(),
        seg_root,
        release_commit: release_commitment(&vault_id, &channel_id, &release, keccak256_block104),
        split_recipient: [0u8; 32],
        unit_price,
        cap_ticks,
        split_bps: 0,
        log2_len: CHANNEL_LOG2_LEN,
        log2_chains: CHANNEL_LOG2_CHAINS,
    };
    let channel = pay_channel_pda(&program, &vault, &channel_id).0;
    let open = ix_open_pay_channel(&program, &owner.pubkey(), &vault, &terms);
    let cu = send_tx(&mut env.svm, &[open], &owner, &[&owner]);
    println!("CU[open_pay_channel {label}]: {cu}");
    let reserved = u64::from(cap_ticks) * unit_price;
    let state = user_vault(&env.svm, &vault);
    assert_eq!((state.free_balance, state.reserved_balance, state.open_channels), (funded - reserved, reserved, 1));
    let close_vault = ix_close_vault(&program, &owner.pubkey(), &vault, user_token);
    let failed = send_tx_err(&mut env.svm, &[close_vault.clone()], &owner, &[&owner]);
    expect_custom(&failed, DreggError::VaultInvalid);

    // The payee checks the stream against the channel the chain shows it, and settles from the
    // voucher its verifier holds.
    let opened = PayChannel::unpack(&env.svm.get_account(&channel).expect("channel exists").data).unwrap();
    assert_eq!((opened.payee, opened.seg_root, opened.settled_tick), (terms.payee, seg_root, 0));
    let mut verifier = channel_verifier(&dom, &vault_id, &opened).unwrap();
    let mut voucher_at = |tick: u32| {
        let frame = payer.issue_tick(tick).unwrap();
        let mut wire = [0u8; MERKLE_TICK_MAX_WIRE_BYTES];
        let len = frame.write_wire_bytes(&mut wire);
        verifier.verify_wire_tick(&wire[..len]).unwrap();
        assert_eq!(verifier.highest_tick(), tick);
        verifier.cold_voucher().expect("the tick's chain path is held")
    };
    let payees = ChannelPayees {
        owner: owner.pubkey(),
        payee: payee_at,
        treasury: treasury_at,
        split: None,
        payee_authority: payee.pubkey(),
    };

    // The last tick of a chain: all 64 chain steps, then all 14 tree levels.
    let first_tick = 9_001 * 64;
    assert_eq!(merkle_tick_position(CHANNEL_LOG2_LEN, first_tick), (9_000, 64));
    let voucher = voucher_at(first_tick);
    assert_eq!(voucher.path().len(), usize::from(CHANNEL_LOG2_CHAINS));
    let settle_args = SettleChannelArgs::new(voucher.tick, voucher.preimage, None, voucher.path()).unwrap();
    let settle = ix_settle_pay_channel(&program, &vault, &channel_id, &payees, &settle_args, token);
    let (payee_before, treasury_before, custody_before) =
        (held(&env.svm, &payee_at), held(&env.svm, &treasury_at), held(&env.svm, &custody));
    let settle_cu = send_tx(&mut env.svm, &[settle.clone()], &cranker, &[&cranker]);
    println!(
        "CU[settle_pay_channel {label}, 1 tx, tick {first_tick} of 2^20, 64 + 14 = 78-hash MerkleSegment claim]: {settle_cu}"
    );
    let paid = u64::from(first_tick) * unit_price;
    let split = split_payout(paid, 0, DEFAULT_TREASURY_BPS).unwrap();
    assert!(split.fee > 0 && split.payee + split.fee == paid);
    assert_eq!(held(&env.svm, &payee_at), payee_before + split.payee);
    assert_eq!(held(&env.svm, &treasury_at), treasury_before + split.fee);
    assert_eq!(held(&env.svm, &custody), custody_before - paid, "exact conservation");
    let state = user_vault(&env.svm, &vault);
    assert_eq!((state.free_balance, state.reserved_balance), (funded - reserved, reserved - paid));
    // A settled tick does not pay again.
    let failed = send_tx_err(&mut env.svm, &[settle], &cranker, &[&cranker]);
    expect_custom(&failed, DreggError::ChannelSettleInvalid);

    // Closing the channel returns the unsettled reservation to the vault and the channel's rent
    // to the owner, whoever sends the transaction.
    let channel_rent = lamports(&env.svm, &channel);
    let mut settled_ticks = first_tick;
    let owner_lamports;
    if release_closes {
        settled_ticks += 1_000;
        let voucher = voucher_at(settled_ticks);
        let last = SettleChannelArgs::new(voucher.tick, voucher.preimage, Some(release), voucher.path()).unwrap();
        owner_lamports = lamports(&env.svm, &owner.pubkey());
        let settle = ix_settle_pay_channel(&program, &vault, &channel_id, &payees, &last, token);
        // The release is the payee's to spend: a cranker cannot carry it without the payee.
        let mut unsigned = settle.clone();
        unsigned.accounts.last_mut().unwrap().is_signer = false;
        let failed = send_tx_err(&mut env.svm, &[unsigned], &cranker, &[&cranker]);
        expect_program_error(&failed, "MissingRequiredSignature");
        let cu = send_tx(&mut env.svm, &[settle], &cranker, &[&cranker, &payee]);
        println!("CU[settle_pay_channel {label}, 1 tx, with the release that closes the channel]: {cu}");
    } else {
        let request = ix_request_channel_close(&program, &owner.pubkey(), &vault, &channel_id);
        let cu = send_tx(&mut env.svm, &[request], &owner, &[&owner]);
        println!("CU[request_channel_close {label}]: {cu}");
        let close = ix_close_pay_channel(&program, &vault, &channel_id, &owner.pubkey());
        let failed = send_tx_err(&mut env.svm, &[close.clone()], &cranker, &[&cranker]);
        expect_custom(&failed, DreggError::ChannelCloseWindow);
        let slot = env.svm.get_sysvar::<Clock>().slot;
        warp_slot(&mut env.svm, slot + CHANNEL_CLOSE_GRACE_SLOTS);
        owner_lamports = lamports(&env.svm, &owner.pubkey());
        let cu = send_tx(&mut env.svm, &[close], &cranker, &[&cranker]);
        println!("CU[close_pay_channel {label}]: {cu}");
    }
    assert!(is_closed(&env.svm, &channel));
    assert_eq!(lamports(&env.svm, &owner.pubkey()), owner_lamports + channel_rent, "channel rent reclaimed");
    let remaining = funded - u64::from(settled_ticks) * unit_price;
    let state = user_vault(&env.svm, &vault);
    assert_eq!((state.free_balance, state.reserved_balance, state.open_channels), (remaining, 0, 0));

    // Closing the vault returns everything left, and the rent of every account it had.
    let (asset_before, lamports_before) = (held(&env.svm, &owner_at), lamports(&env.svm, &owner.pubkey()));
    let cu = send_tx(&mut env.svm, &[close_vault], &owner, &[&owner]);
    println!("CU[close_vault {label}]: {cu}");
    assert!(is_closed(&env.svm, &vault));
    if token.is_some() {
        assert_eq!(token_balance(&env.svm, &owner_at), asset_before + remaining);
        assert!(is_closed(&env.svm, &vault_token), "token account closed");
        assert!(lamports(&env.svm, &owner.pubkey()) > lamports_before, "vault rent reclaimed");
    } else {
        assert!(lamports(&env.svm, &owner.pubkey()) > lamports_before + remaining, "balance and vault rent reclaimed");
    }
    settle_cu
}

#[test]
fn user_vault_pay_channel_sol_and_spl_settle_a_78_hash_claim_in_one_tx_and_reclaim_rent() {
    let mut env = setup_env();
    let sol_cu = vault_channel_lifecycle(&mut env, "SOL", None, false);

    // A `USDC`-shaped mint under each token program.
    let mut token_cu = Vec::new();
    for (label, token_program, release_closes) in
        [("SPL", token_program_address(), true), ("Token-2022", token_2022_program_address(), false)]
    {
        let mint = Address::new_unique();
        set_token_mint_in(&mut env.svm, token_program, mint, 6, COption::None);
        let token = TabToken { mint, token_program };
        token_cu.push(vault_channel_lifecycle(&mut env, label, Some(token), release_closes));
    }
    // Ceilings, not measurements: the printed figures are the measurements.
    assert!(sol_cu <= 50_000, "SOL settlement used {sol_cu} CU");
    assert!(token_cu.iter().all(|cu| *cu <= 150_000), "token settlements used {token_cu:?} CU");
}

/// Deterministic synthetic Case B `Dispute58` matrix + witness bundle (`K = 512`, `N = 128`, `m = 2`).
struct SyntheticDispute58Fixture {
    m_rows: usize,
    dim_k: usize,
    dim_n: usize,
    w_cols: Vec<Vec<[u8; PTQ1_BLOCK_BYTES]>>,
    w_mat_tree: MerkleTree58,
    w_col_trees: Vec<MerkleTree58>,
    q_tree: MerkleTree58,
    q_chunks: Vec<[u8; 116]>,
    y_tree: MerkleTree58,
    b_tree: MerkleTree58,
    y: Vec<u64>,
    b_star: Vec<u64>,
    honest_prefix: Vec<u64>,
    honest_coarse: Vec<u64>,
    worker_prefix: Vec<u64>,
    worker_coarse: Vec<u64>,
    row_t: usize,
    col_j: usize,
    bad_step: Option<usize>,
}

impl SyntheticDispute58Fixture {
    fn build(seed_init: u64, bad_step: Option<usize>) -> Self {
        let (m_rows, dim_k, dim_n) = (2usize, 512usize, 128usize);
        let steps = dim_k / SUB_CHUNK;
        let groups = dim_k / TILE;
        let mut seed = seed_init;
        let mut next = || {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            seed >> 11
        };
        let w_cols: Vec<Vec<[u8; PTQ1_BLOCK_BYTES]>> = (0..dim_n)
            .map(|_| {
                (0..groups)
                    .map(|_| {
                        let mut trits = [0i8; TILE];
                        for x in &mut trits {
                            *x = (next() % 3) as i8 - 1;
                        }
                        ptq1_0_encode(&trits, (next() % 127) as u16 + 1)
                    })
                    .collect()
            })
            .collect();
        let (w_mat_tree, w_col_trees) = build_w_mat_tree(&w_cols).unwrap();
        let centered_b: Vec<i64> = (0..m_rows * dim_k)
            .map(|_| center_q58(next() % Q_STREAM))
            .collect();
        let (q_tree, q_chunks) = build_q58_tree(&centered_b, m_rows, dim_k).unwrap();
        let (row_t, col_j) = (1usize, 19usize);
        let dots: Vec<u64> = (0..steps)
            .map(|s| {
                let mut b = [0u64; SUB_CHUNK];
                for (i, v) in b.iter_mut().enumerate() {
                    *v = reduce_q58_i128(centered_b[row_t * dim_k + s * SUB_CHUNK + i] as i128);
                }
                let sub = s % (TILE / SUB_CHUNK);
                eval_case_b_sub16(
                    &b,
                    &w_cols[col_j][s / (TILE / SUB_CHUNK)],
                    sub,
                    ScaleMode::ColMaxNorm7Int,
                    0,
                )
                .unwrap()
            })
            .collect();
        let (honest_prefix, honest_coarse) = build_prefix_coarse_q58(&dots);
        let mut worker_dots = dots.clone();
        if let Some(bs) = bad_step {
            worker_dots[bs] = addq58(worker_dots[bs], 7);
        }
        let (worker_prefix, worker_coarse) = build_prefix_coarse_q58(&worker_dots);
        let cell = row_t * dim_n + col_j;
        let mut y: Vec<u64> = (0..m_rows * dim_n)
            .map(|i| (i as u64 * 104_729 + 17) % Q_STREAM)
            .collect();
        y[cell] = *worker_prefix.last().unwrap();
        let b_star = y.clone();
        let y_tree = build_y58_tree(&y).unwrap();
        let b_tree = build_b58_tree(&b_star).unwrap();
        Self {
            m_rows,
            dim_k,
            dim_n,
            w_cols,
            w_mat_tree,
            w_col_trees,
            q_tree,
            q_chunks,
            y_tree,
            b_tree,
            y,
            b_star,
            honest_prefix,
            honest_coarse,
            worker_prefix,
            worker_coarse,
            row_t,
            col_j,
            bad_step,
        }
    }

    fn cell(&self) -> usize {
        self.row_t * self.dim_n + self.col_j
    }

    fn drive_case_b_on_svm(
        &self,
        svm: &mut LiteSVM,
        court_id: &Address,
        d58_pda: &Address,
        worker: &Keypair,
        challenger: &Keypair,
    ) {
        let cell = self.cell();
        let steps = self.dim_k / SUB_CHUNK;
        send_tx(
            svm,
            &[ix_d58_worker_open_y(
                court_id,
                d58_pda,
                &worker.pubkey(),
                self.y[cell],
                &self.y_tree.prove_bytes(cell),
            )],
            worker,
            &[worker],
        );
        send_tx(
            svm,
            &[ix_d58_select_case_b(
                court_id,
                d58_pda,
                &challenger.pubkey(),
                &self.w_col_trees[self.col_j].root(),
                &self.w_mat_tree.prove_bytes(self.col_j),
            )],
            challenger,
            &[challenger],
        );
        send_tx(
            svm,
            &[ix_d58_worker_post_coarse(
                court_id,
                d58_pda,
                &worker.pubkey(),
                &self.worker_coarse,
            )],
            worker,
            &[worker],
        );
        let c_star = self
            .worker_coarse
            .iter()
            .zip(&self.honest_coarse)
            .position(|(w, h)| w != h)
            .unwrap_or(0);
        send_tx(
            svm,
            &[ix_d58_challenger_pick_chunk(
                court_id,
                d58_pda,
                &challenger.pubkey(),
                c_star as u32,
            )],
            challenger,
            &[challenger],
        );
        let worker_fine = extract_fine_slice_q58(&self.worker_prefix, steps, c_star);
        send_tx(
            svm,
            &[ix_d58_worker_post_fine(
                court_id,
                d58_pda,
                &worker.pubkey(),
                &worker_fine,
            )],
            worker,
            &[worker],
        );
        let state = svm.get_account(d58_pda).unwrap().data;
        let onchain_fine = read_onchain_fine_sums(&state).unwrap();
        let honest_fine = extract_fine_slice_q58(&self.honest_prefix, steps, c_star);
        let s_local = find_first_bad_fine_step(&onchain_fine, &honest_fine).unwrap_or(0);
        let s = c_star * FINE_STEPS + s_local;
        if let Some(expected_bad) = self.bad_step {
            assert_eq!(s, expected_bad);
        }
        let g = s / (TILE / SUB_CHUNK);
        let q_idx = self.row_t * steps + s;
        send_tx(
            svm,
            &[ix_d58_resolve_case_b_step(
                court_id,
                d58_pda,
                &challenger.pubkey(),
                s_local as u8,
                &self.q_chunks[q_idx],
                &self.w_cols[self.col_j][g],
                &self.w_col_trees[self.col_j].prove_bytes(g),
                &self.q_tree.prove_bytes(q_idx),
            )],
            challenger,
            &[challenger],
        );
    }
}

#[test]
fn worker_receipt_v2_opens_without_worker_ed25519_and_rejects_foreign_ed448_identity() {
    use dreggference_wire::dregg_id::ed448::Ed448SigningKey as WorkerEd448SigningKey;

    let mut env = setup_env();
    warp_slot(&mut env.svm, 200);
    let bad_fix = SyntheticDispute58Fixture::build(0x5EED_D582, Some(17));
    send_tx(
        &mut env.svm,
        &[ix_register_stream_model(
            &env.program_id,
            &env.authority.pubkey(),
            &RegisterStreamModelArgs {
                base: RegisterModelArgs {
                    model_id: 78,
                    ptq1_merkle_root: bad_fix.w_mat_tree.root(),
                    dim_m: 1,
                    dim_k: bad_fix.dim_k as u32,
                    dim_n: bad_fix.dim_n as u32,
                    dim_r: 128,
                    num_layers: 1,
                    block_admissible_flag: 1,
                    creator_royalty_pubkey: env.treasury_pk.to_bytes(),
                    royalty_bps: 0,
                },
                w_mat_root: bad_fix.w_mat_tree.root(),
                h_mat_root: [0u8; 32],
                case_a_len: 0,
                scale_mode: ScaleMode::ColMaxNorm7Int as u8,
                scale_shift_s: 0,
            },
        )],
        &env.authority,
        &[&env.authority],
    );

    let worker = env.operators[1].0.insecure_clone();
    let worker_seed = [0x61u8; 57];
    verified_node_id(&mut env, &worker, 0x61);
    let worker_ed448 = WorkerEd448SigningKey::from_seed(worker_seed).verifying_key().0;
    let binding = WorkerReceiptBinding {
        ed448_pk: worker_ed448,
        mldsa44_pk_hash: mldsa44_pk_hash(&worker_seed),
    };
    let common = StreamReceipt {
        tab: [0u8; 32],
        worker: worker.pubkey().to_bytes(),
        model_id: 78,
        matrix_idx: 0,
        m_rows: bad_fix.m_rows as u32,
        seq: 1,
        issued_slot: 200,
        query_root: bad_fix.q_tree.root(),
        ksk_root: [0u8; 32],
        y_root: bad_fix.y_tree.root(),
        b_star_root: bad_fix.b_tree.root(),
        fee: 1_000,
    };
    let worker_body = WorkerStreamReceiptBody::from_dispute_receipt(&common, binding);
    let client_sk = SigningKey::from_bytes(&[0x62; 32]);
    let client_pk = client_sk.verifying_key().to_bytes();
    let challenger = Keypair::new();
    env.svm.airdrop(&challenger.pubkey(), 10_000_000_000).unwrap();
    let opening = Some((
        bad_fix.row_t as u32,
        bad_fix.col_j as u32,
        bad_fix.b_star[bad_fix.cell()],
        bad_fix.b_tree.prove_bytes(bad_fix.cell()),
    ));
    let args = OpenBondDisputeArgs::from_worker_receipt(
        worker_body,
        common.worker,
        client_pk,
        200,
        None,
        None,
        opening.clone(),
    );
    let digest = args.receipt_digest(sha256);
    assert_eq!(digest, worker_body.digest(sha256));
    assert_ne!(digest, common.digest(sha256));
    prove_honest_receipt_pq(&mut env.svm, &env.program_id, &challenger, &worker.pubkey(), &worker_seed, &digest);
    let client_sig = client_sk.sign(&args.qauth_message()).to_bytes();
    let open = ix_open_bond_dispute(&env.program_id, &env.court_id, &challenger.pubkey(), &args);
    assert_eq!(open.accounts.len(), 11);
    let bondcase = open.accounts[4].pubkey;
    // There is deliberately no worker Ed25519 signature anywhere in this transaction.
    send_tx(
        &mut env.svm,
        &[ix_worker_receipt_client_sig(&args, &client_sig), open],
        &challenger,
        &[&challenger],
    );
    assert!(env.svm.get_account(&bondcase).is_some());

    // The same valid ML-DSA-44 key over a body whose Ed448 key is not the registered one must not
    // open a case: binding the PQ signature alone is not enough to attribute the receipt.
    let mut foreign_body = worker_body;
    foreign_body.worker_ed448_pk[0] ^= 1;
    let foreign = OpenBondDisputeArgs::from_worker_receipt(
        foreign_body,
        common.worker,
        client_pk,
        200,
        None,
        None,
        opening,
    );
    let foreign_digest = foreign.receipt_digest(sha256);
    let foreign_challenger = Keypair::new();
    env.svm.airdrop(&foreign_challenger.pubkey(), 10_000_000_000).unwrap();
    prove_honest_receipt_pq(
        &mut env.svm,
        &env.program_id,
        &foreign_challenger,
        &worker.pubkey(),
        &worker_seed,
        &foreign_digest,
    );
    let foreign_open =
        ix_open_bond_dispute(&env.program_id, &env.court_id, &foreign_challenger.pubkey(), &foreign);
    let foreign_bondcase = foreign_open.accounts[4].pubkey;
    let _ = send_tx_err(
        &mut env.svm,
        &[ix_worker_receipt_client_sig(&foreign, &client_sig), foreign_open],
        &foreign_challenger,
        &[&foreign_challenger],
    );
    assert!(env.svm.get_account(&foreign_bondcase).is_none());
}

#[test]
fn bond_dispute58_cpi_slash_release_and_honest_worker_isolation() {
    let mut env = setup_env();
    warp_slot(&mut env.svm, 200);

    // 1. Register a real Dispute58 stream model (`K = 512`, `N = 128`, single-matrix).
    let bad_fix = SyntheticDispute58Fixture::build(0x5EED_D580, Some(17));
    send_tx(
        &mut env.svm,
        &[ix_register_stream_model(
            &env.program_id,
            &env.authority.pubkey(),
            &RegisterStreamModelArgs {
                base: RegisterModelArgs {
                    model_id: 77,
                    ptq1_merkle_root: bad_fix.w_mat_tree.root(),
                    dim_m: 1,
                    dim_k: bad_fix.dim_k as u32,
                    dim_n: bad_fix.dim_n as u32,
                    dim_r: 128,
                    num_layers: 1,
                    block_admissible_flag: 1,
                    creator_royalty_pubkey: env.treasury_pk.to_bytes(),
                    royalty_bps: 0,
                },
                w_mat_root: bad_fix.w_mat_tree.root(),
                h_mat_root: [0u8; 32],
                case_a_len: 0,
                scale_mode: ScaleMode::ColMaxNorm7Int as u8,
                scale_shift_s: 0,
            },
        )],
        &env.authority,
        &[&env.authority],
    );

    let worker_kp = env.operators[1].0.insecure_clone();
    let worker_sk = kp_signing_key(&worker_kp);
    let worker_pq_seed = [0x61u8; 57];
    verified_node_id(&mut env, &worker_kp, 0x61);
    let challenger = Keypair::new();
    env.svm.airdrop(&challenger.pubkey(), 10_000_000_000).unwrap();
    let challenger_dregg =
        create_token_account(&mut env.svm, dregg_mint_address(), challenger.pubkey(), 0);
    let client_sk = SigningKey::from_bytes(&[0x61; 32]);
    let client_pk = client_sk.verifying_key().to_bytes();
    // The receipt bills a tab whose payer is neither the challenger nor the QAUTH signer: the
    // finder share of its slash belongs to that payer alone.
    let tab_payer = Keypair::new().pubkey();
    let tab_payer_dregg = create_token_account(&mut env.svm, dregg_mint_address(), tab_payer, 0);
    let tab_nonce = [0x7A; 32];
    let (billed_tab, tab_bump) = Address::find_program_address(
        &[dreggference_wire::tab_escrow::SEED_PQ_TAB, tab_payer.as_ref(), &tab_nonce],
        &env.program_id,
    );
    let tab_payer_proof = dreggference_wire::receipt::TabPayerProof::PqTab {
        payer: tab_payer.to_bytes(),
        nonce: tab_nonce,
        bump: tab_bump,
    };

    let receipt = StreamReceipt {
        tab: billed_tab.to_bytes(),
        worker: worker_kp.pubkey().to_bytes(),
        model_id: 77,
        matrix_idx: 0,
        m_rows: bad_fix.m_rows as u32,
        seq: 1,
        issued_slot: 200,
        query_root: bad_fix.q_tree.root(),
        ksk_root: [0u8; 32],
        y_root: bad_fix.y_tree.root(),
        b_star_root: bad_fix.b_tree.root(),
        fee: 1_000,
    };
    let digest = receipt.digest(sha256);
    let worker_sig = worker_sk.sign(&stream_attest_message(&digest)).to_bytes();
    let qauth_msg = qauth_message(
        &receipt.tab,
        receipt.seq,
        &receipt.query_root,
        &receipt.ksk_root,
        200,
        receipt.fee,
    );
    let client_sig = client_sk.sign(&qauth_msg).to_bytes();

    // Adversarial Falsifier S1 + H3:
    // First, an arbitrary squatter WITHOUT the worker's Ed25519 signature (or tampering `y_root`
    // or `scale_mode` against an honest signature) MUST be rejected by standalone `OP_OPEN_DISPUTE`.
    let squatter = Keypair::new();
    env.svm.airdrop(&squatter.pubkey(), 5_000_000_000).unwrap();
    let squat_args = D58OpenDisputeArgs {
        scale_mode: ScaleMode::ColMaxNorm7Int,
        scale_shift_s: 0,
        receipt_digest: digest,
        worker: worker_kp.pubkey(),
        w_matrix_root: bad_fix.w_mat_tree.root(),
        h_matrix_root: [0u8; 32],
        query_root: receipt.query_root,
        ksk_root: receipt.ksk_root,
        y_root: receipt.y_root,
        b_star_root: receipt.b_star_root,
        m_rows: receipt.m_rows,
        dim_k: bad_fix.dim_k as u32,
        dim_n: bad_fix.dim_n as u32,
        case_a_len: 0,
        row_t: bad_fix.row_t as u32,
        col_j: bad_fix.col_j as u32,
        b_star_val: bad_fix.b_star[bad_fix.cell()],
        b_star_path: bad_fix.b_tree.prove_bytes(bad_fix.cell()),
    };
    let (standalone_pda, _) = d58_standalone_pda(&env.court_id, &squat_args);
    let _ = send_tx_err(
        &mut env.svm,
        &[ix_d58_open_dispute(&env.court_id, &squatter.pubkey(), &squat_args)],
        &squatter,
        &[&squatter],
    );
    assert!(env.svm.get_account(&standalone_pda).is_none());

    let collude_sig = worker_sk
        .sign(&d58_open_statement_message(&env.court_id, &squat_args))
        .to_bytes();
    let mut forged_y_args = squat_args.clone();
    forged_y_args.y_root[0] ^= 1;
    let _ = send_tx_err(
        &mut env.svm,
        &[
            ix_d58_open_statement_sig(&env.court_id, &squat_args, &collude_sig, 1),
            ix_d58_open_dispute(&env.court_id, &squatter.pubkey(), &forged_y_args),
        ],
        &squatter,
        &[&squatter],
    );
    let mut forged_scale_args = squat_args.clone();
    forged_scale_args.scale_mode = ScaleMode::F16Scaled;
    let _ = send_tx_err(
        &mut env.svm,
        &[
            ix_d58_open_statement_sig(&env.court_id, &squat_args, &collude_sig, 1),
            ix_d58_open_dispute(&env.court_id, &squatter.pubkey(), &forged_scale_args),
        ],
        &squatter,
        &[&squatter],
    );
    assert!(env.svm.get_account(&standalone_pda).is_none());

    // Even when a guilty worker colludes with `squatter` by signing the standalone statement to
    // open `[b"dispute58", worker, sha256(open_body)]`, the victim STILL opens cleanly on the 5-seed CPI PDA!
    send_tx(
        &mut env.svm,
        &[
            ix_d58_open_statement_sig(&env.court_id, &squat_args, &collude_sig, 1),
            ix_d58_open_dispute(&env.court_id, &squatter.pubkey(), &squat_args),
        ],
        &squatter,
        &[&squatter],
    );
    assert!(env.svm.get_account(&standalone_pda).is_some());

    // Victim STILL opens `OPEN_BOND_DISPUTE` cleanly on the isolated 5-seed CPI PDA!
    let bond_args = OpenBondDisputeArgs {
        receipt,
        client_pubkey: client_pk,
        min_slot: 200,
        worker_binding: None,
        manifest: None,
        h_manifest: None,
        b_star_opening: Some((
            bad_fix.row_t as u32,
            bad_fix.col_j as u32,
            bad_fix.b_star[bad_fix.cell()],
            bad_fix.b_tree.prove_bytes(bad_fix.cell()),
        )),
    };
    let (cpi_pda, _) = dispute58_program_pda(
        &env.court_id,
        &env.program_id,
        &worker_kp.pubkey(),
        &digest,
        &challenger.pubkey(),
    );
    assert_ne!(cpi_pda, standalone_pda);

    // Post-quantum gate. The challenger holds valid Ed25519 receipt and QAUTH signatures throughout,
    // which is all a quantum adversary forging the worker's Ed25519 key would hold.
    let open_ixs = [
        ix_stream_receipt_sig(&receipt, &worker_sig, &client_pk, 200, &client_sig),
        ix_open_bond_dispute(&env.program_id, &env.court_id, &challenger.pubkey(), &bond_args),
    ];
    let job_addr = mldsa_job_pda(&env.program_id, &digest, &challenger.pubkey());
    // (1) Without an ML-DSA-44 job the dispute does not open.
    let _ = send_tx_err(&mut env.svm, &open_ixs, &challenger, &[&challenger]);
    assert!(env.svm.get_account(&cpi_pda).is_none());
    // (2) An ML-DSA-44 signature under any key but the worker's pinned one is refused at the first step.
    let rogue = pq_attestation(&[0x99; 57], &digest);
    assert!(rogue.verify(&digest), "the rogue attestation is itself a valid signature");
    stage_receipt_pq(&mut env.svm, &env.program_id, &challenger, &worker_kp.pubkey(), &digest, &rogue);
    let pin_refused = send_tx_err(
        &mut env.svm,
        &[
            ix_compute_unit_limit(1_400_000),
            ix_step_mldsa_receipt_job(&env.program_id, &challenger.pubkey(), &worker_kp.pubkey(), &digest, 1),
        ],
        &challenger,
        &[&challenger],
    );
    expect_custom(&pin_refused, DreggError::MldsaKeyNotPinned);
    let _ = send_tx_err(&mut env.svm, &open_ixs, &challenger, &[&challenger]);
    send_tx(
        &mut env.svm,
        &[ix_close_mldsa_receipt_job(&env.program_id, &challenger.pubkey(), &digest)],
        &challenger,
        &[&challenger],
    );
    assert!(env.svm.get_account(&job_addr).map_or(true, |a| a.data.is_empty()));
    // (3) The pinned key with a signature over another receipt is rejected and cannot open the case.
    let mut replayed = pq_attestation(&worker_pq_seed, &digest);
    replayed.signature = pq_attestation(&worker_pq_seed, &[0xEE; 32]).signature;
    let (state, _) =
        prove_receipt_pq(&mut env.svm, &env.program_id, &challenger, &worker_kp.pubkey(), &digest, &replayed);
    assert_eq!(state, mldsa_job_state::REJECTED);
    let rejected = send_tx_err(&mut env.svm, &open_ixs, &challenger, &[&challenger]);
    expect_custom(&rejected, DreggError::MldsaJobInvalid);
    send_tx(
        &mut env.svm,
        &[ix_close_mldsa_receipt_job(&env.program_id, &challenger.pubkey(), &digest)],
        &challenger,
        &[&challenger],
    );
    // (4) The worker's real ML-DSA-44 signature is verified on chain, and the dispute opens.
    prove_honest_receipt_pq(&mut env.svm, &env.program_id, &challenger, &worker_kp.pubkey(), &worker_pq_seed, &digest);
    let open_bond_cu = send_tx(
        &mut env.svm,
        &[
            ix_stream_receipt_sig(&receipt, &worker_sig, &client_pk, 200, &client_sig),
            ix_open_bond_dispute(&env.program_id, &env.court_id, &challenger.pubkey(), &bond_args),
        ],
        &challenger,
        &[&challenger],
    );
    println!("CU[open_bond_dispute CPI Dispute58]: {open_bond_cu}");
    assert!(env.svm.get_account(&job_addr).map_or(true, |a| a.data.is_empty()), "the job is consumed");
    assert_eq!(
        env.svm.get_account(&cpi_pda).unwrap().data.len(),
        DISPUTE58_STATE_LEN
    );

    // Drive Dispute58 Case B to `SlashWorker` on the live `dreggference_col_dispute.so`!
    bad_fix.drive_case_b_on_svm(
        &mut env.svm,
        &env.court_id,
        &cpi_pda,
        &worker_kp,
        &challenger,
    );
    assert_eq!(
        env.svm.get_account(&cpi_pda).unwrap().data[d58_off::STATUS],
        Dispute58Status::SlashWorker as u8
    );
    assert_eq!(
        env.svm.get_account(&cpi_pda).unwrap().data[d58_off::FAULT_KIND],
        FaultKind::CaseBStepFault as u8
    );

    // Inside the court window nobody can settle a billed receipt's slash without opening its tab
    // to the payer, so the payer's share cannot be burned by settling first.
    let settle = |finder: Option<&dreggference_wire::receipt::TabPayerProof>, finder_dregg: &Address| {
        ix_settle_bond_slash(
            &env.program_id,
            &challenger.pubkey(),
            &challenger.pubkey(),
            &worker_kp.pubkey(),
            &cpi_pda,
            &digest,
            finder,
            finder_dregg,
            &env.treasury_dregg,
            &dregg_mint_address(),
        )
    };
    let unproven = settle(None, &challenger_dregg);
    let sybil_proof = dreggference_wire::receipt::TabPayerProof::PqTab {
        payer: challenger.pubkey().to_bytes(),
        nonce: tab_nonce,
        bump: tab_bump,
    };
    let sybil = settle(Some(&sybil_proof), &challenger_dregg);
    let misdirected = settle(Some(&tab_payer_proof), &challenger_dregg);
    let honest_settle = settle(Some(&tab_payer_proof), &tab_payer_dregg);
    let early = send_tx_err(&mut env.svm, &[unproven], &challenger, &[&challenger]);
    expect_custom(&early, DreggError::ChallengeWindowActive);

    // Adversarial Falsifier S2a (Post-Verdict Slash-Evasion & Bond-Theft Race):
    // Warp clock past `record.deadline_slot` (`COURT_WINDOW_SLOTS`) AFTER `SlashWorker` verdict!
    // Guilty worker attempting `RELEASE_BOND_DISPUTE` MUST FAIL with `ChallengeWindowActive`!
    warp_slot(&mut env.svm, 200 + COURT_WINDOW_SLOTS + 5);
    let post_verdict_evade = send_tx_err(
        &mut env.svm,
        &[ix_release_bond_dispute(
            &env.program_id,
            &challenger.pubkey(),
            &worker_kp.pubkey(),
            &cpi_pda,
            &digest,
        )],
        &worker_kp,
        &[&worker_kp],
    );
    expect_custom(&post_verdict_evade, DreggError::ChallengeWindowActive);

    // A challenger that names itself the tab's payer derives another address, and the payer's
    // share is paid to no account the payer does not own.
    let sybil_err = send_tx_err(&mut env.svm, &[sybil], &challenger, &[&challenger]);
    expect_custom(&sybil_err, DreggError::InvalidPda);
    send_tx_err(&mut env.svm, &[misdirected], &challenger, &[&challenger]);

    // The challenger settles the 10/90 slash (`50B * 50% = 25B`): `2.5B` to the tab's payer,
    // `22.5B` to the treasury, nothing to the challenger.
    let tre_before = token_balance(&env.svm, &env.treasury_dregg);
    let slash_cu = send_tx(&mut env.svm, &[honest_settle], &challenger, &[&challenger]);
    println!("CU[settle_bond_slash 10/90]: {slash_cu}");
    assert_eq!(token_balance(&env.svm, &tab_payer_dregg), 2_500_000_000);
    assert_eq!(token_balance(&env.svm, &challenger_dregg), 0);
    assert_eq!(
        token_balance(&env.svm, &env.treasury_dregg) - tre_before,
        22_500_000_000
    );

    // Adversarial Falsifier S2b (Active Worker-Turn Stall Race):
    // Open a second bond dispute on seq=99, warp past `record.deadline_slot` while worker stalls on
    // `WaitingWorkerY` -> worker MUST NOT be allowed to release & steal challenger's bond; instead
    // challenger claims timeout -> `SlashWorker`!
    let stall_slot = env.svm.get_sysvar::<Clock>().slot;
    let stall_receipt = StreamReceipt {
        seq: 99,
        issued_slot: stall_slot,
        ..receipt
    };
    let s_digest = stall_receipt.digest(sha256);
    let s_wsig = worker_sk.sign(&stream_attest_message(&s_digest)).to_bytes();
    let s_qauth = qauth_message(
        &stall_receipt.tab,
        stall_receipt.seq,
        &stall_receipt.query_root,
        &stall_receipt.ksk_root,
        stall_slot,
        stall_receipt.fee,
    );
    let s_csig = client_sk.sign(&s_qauth).to_bytes();
    let s_args = OpenBondDisputeArgs {
        receipt: stall_receipt,
        client_pubkey: client_pk,
        min_slot: stall_slot,
        worker_binding: None,
        manifest: None,
        h_manifest: None,
        b_star_opening: Some((
            bad_fix.row_t as u32,
            bad_fix.col_j as u32,
            bad_fix.b_star[bad_fix.cell()],
            bad_fix.b_tree.prove_bytes(bad_fix.cell()),
        )),
    };
    let (s_pda, _) = dispute58_program_pda(
        &env.court_id,
        &env.program_id,
        &worker_kp.pubkey(),
        &s_digest,
        &challenger.pubkey(),
    );
    prove_honest_receipt_pq(&mut env.svm, &env.program_id, &challenger, &worker_kp.pubkey(), &worker_pq_seed, &s_digest);
    send_tx(
        &mut env.svm,
        &[
            ix_stream_receipt_sig(&stall_receipt, &s_wsig, &client_pk, stall_slot, &s_csig),
            ix_open_bond_dispute(&env.program_id, &env.court_id, &challenger.pubkey(), &s_args),
        ],
        &challenger,
        &[&challenger],
    );
    // Past both the worker's `WORKER_ROUND_TIMEOUT_SLOTS` turn and `record.deadline_slot`.
    warp_slot(&mut env.svm, stall_slot + COURT_WINDOW_SLOTS + 5);
    let stall_evade = send_tx_err(
        &mut env.svm,
        &[ix_release_bond_dispute(
            &env.program_id,
            &challenger.pubkey(),
            &worker_kp.pubkey(),
            &s_pda,
            &s_digest,
        )],
        &worker_kp,
        &[&worker_kp],
    );
    expect_custom(&stall_evade, DreggError::ChallengeWindowActive);
    send_tx(
        &mut env.svm,
        &[dreggference_sdk::ix_d58_claim_timeout(
            &env.court_id,
            &s_pda,
            &challenger.pubkey(),
        )],
        &challenger,
        &[&challenger],
    );
    assert_eq!(
        env.svm.get_account(&s_pda).unwrap().data[d58_off::STATUS],
        Dispute58Status::SlashWorker as u8
    );
    assert!(env
        .svm
        .get_account(&opslash_pda(&env.program_id, &worker_kp.pubkey(), &digest))
        .is_some());

    // Closing the `SlashWorker` CPI PDA leaves the permanent 16 B `DRGD58CL` tombstone.
    let bondcase_pda = bond_dispute_record_pda(&env.program_id, &cpi_pda);
    send_tx(
        &mut env.svm,
        &[ix_d58_close_dispute(
            &env.court_id,
            &cpi_pda,
            &challenger.pubkey(),
            &worker_kp.pubkey(),
            Some(&bondcase_pda),
        )],
        &challenger,
        &[&challenger],
    );
    let tomb = env.svm.get_account(&cpi_pda).unwrap();
    assert_eq!(tomb.data.len(), DISPUTE58_TOMBSTONE_LEN);
    assert_eq!(&tomb.data[..8], &DISPUTE58_CLOSED_MAGIC);

    // 2. CPI `ExonerateWorker` clean close (zero permanent lockout):
    // Challenger challenges an HONEST receipt from operator 0 -> worker exonerated ->
    // `RELEASE_BOND_DISPUTE` succeeds immediately -> `OP_CLOSE` closes CPI PDA cleanly to 0 B!
    let honest_worker_kp = env.operators[0].0.insecure_clone();
    let honest_worker_sk = kp_signing_key(&honest_worker_kp);
    verified_node_id(&mut env, &honest_worker_kp, 0x62);
    let honest_fix = SyntheticDispute58Fixture::build(0x5EED_900D, None);
    let cur_slot = env.svm.get_sysvar::<Clock>().slot;
    send_tx(
        &mut env.svm,
        &[ix_register_stream_model(
            &env.program_id,
            &env.authority.pubkey(),
            &RegisterStreamModelArgs {
                base: RegisterModelArgs {
                    model_id: 78,
                    ptq1_merkle_root: honest_fix.w_mat_tree.root(),
                    dim_m: 1,
                    dim_k: honest_fix.dim_k as u32,
                    dim_n: honest_fix.dim_n as u32,
                    dim_r: 128,
                    num_layers: 1,
                    block_admissible_flag: 1,
                    creator_royalty_pubkey: env.treasury_pk.to_bytes(),
                    royalty_bps: 0,
                },
                w_mat_root: honest_fix.w_mat_tree.root(),
                h_mat_root: [0u8; 32],
                case_a_len: 0,
                scale_mode: ScaleMode::ColMaxNorm7Int as u8,
                scale_shift_s: 0,
            },
        )],
        &env.authority,
        &[&env.authority],
    );
    let honest_receipt = StreamReceipt {
        tab: [0u8; 32],
        worker: honest_worker_kp.pubkey().to_bytes(),
        model_id: 78,
        matrix_idx: 0,
        m_rows: honest_fix.m_rows as u32,
        seq: 2,
        issued_slot: cur_slot,
        query_root: honest_fix.q_tree.root(),
        ksk_root: [0u8; 32],
        y_root: honest_fix.y_tree.root(),
        b_star_root: honest_fix.b_tree.root(),
        fee: 1_000,
    };
    let h_digest = honest_receipt.digest(sha256);
    let h_wsig = honest_worker_sk
        .sign(&stream_attest_message(&h_digest))
        .to_bytes();
    let h_qauth = qauth_message(
        &honest_receipt.tab,
        honest_receipt.seq,
        &honest_receipt.query_root,
        &honest_receipt.ksk_root,
        cur_slot,
        honest_receipt.fee,
    );
    let h_csig = client_sk.sign(&h_qauth).to_bytes();
    let h_args = OpenBondDisputeArgs {
        receipt: honest_receipt,
        client_pubkey: client_pk,
        min_slot: cur_slot,
        worker_binding: None,
        manifest: None,
        h_manifest: None,
        b_star_opening: Some((
            honest_fix.row_t as u32,
            honest_fix.col_j as u32,
            honest_fix.b_star[honest_fix.cell()],
            honest_fix.b_tree.prove_bytes(honest_fix.cell()),
        )),
    };
    let (h_pda, _) = dispute58_program_pda(
        &env.court_id,
        &env.program_id,
        &honest_worker_kp.pubkey(),
        &h_digest,
        &challenger.pubkey(),
    );
    prove_honest_receipt_pq(&mut env.svm, &env.program_id, &challenger, &honest_worker_kp.pubkey(), &[0x62; 57], &h_digest);
    send_tx(
        &mut env.svm,
        &[
            ix_stream_receipt_sig(&honest_receipt, &h_wsig, &client_pk, cur_slot, &h_csig),
            ix_open_bond_dispute(&env.program_id, &env.court_id, &challenger.pubkey(), &h_args),
        ],
        &challenger,
        &[&challenger],
    );
    // Honest worker proves Y, coarse, and fine sums; challenger's attempt to resolve step 0 MUST fail
    // with `StepMatchesHonest` (113), and once challenger's turn expires, `CLAIM_TIMEOUT` exonerates worker!
    let h_cell = honest_fix.cell();
    let h_steps = honest_fix.dim_k / SUB_CHUNK;
    send_tx(
        &mut env.svm,
        &[ix_d58_worker_open_y(
            &env.court_id,
            &h_pda,
            &honest_worker_kp.pubkey(),
            honest_fix.y[h_cell],
            &honest_fix.y_tree.prove_bytes(h_cell),
        )],
        &honest_worker_kp,
        &[&honest_worker_kp],
    );
    send_tx(
        &mut env.svm,
        &[ix_d58_select_case_b(
            &env.court_id,
            &h_pda,
            &challenger.pubkey(),
            &honest_fix.w_col_trees[honest_fix.col_j].root(),
            &honest_fix.w_mat_tree.prove_bytes(honest_fix.col_j),
        )],
        &challenger,
        &[&challenger],
    );
    send_tx(
        &mut env.svm,
        &[ix_d58_worker_post_coarse(
            &env.court_id,
            &h_pda,
            &honest_worker_kp.pubkey(),
            &honest_fix.worker_coarse,
        )],
        &honest_worker_kp,
        &[&honest_worker_kp],
    );
    send_tx(
        &mut env.svm,
        &[ix_d58_challenger_pick_chunk(
            &env.court_id,
            &h_pda,
            &challenger.pubkey(),
            0,
        )],
        &challenger,
        &[&challenger],
    );
    let h_fine = extract_fine_slice_q58(&honest_fix.worker_prefix, h_steps, 0);
    send_tx(
        &mut env.svm,
        &[ix_d58_worker_post_fine(
            &env.court_id,
            &h_pda,
            &honest_worker_kp.pubkey(),
            &h_fine,
        )],
        &honest_worker_kp,
        &[&honest_worker_kp],
    );
    let q_idx0 = honest_fix.row_t * h_steps;
    let step_honest_err = send_tx_err(
        &mut env.svm,
        &[ix_d58_resolve_case_b_step(
            &env.court_id,
            &h_pda,
            &challenger.pubkey(),
            0,
            &honest_fix.q_chunks[q_idx0],
            &honest_fix.w_cols[honest_fix.col_j][0],
            &honest_fix.w_col_trees[honest_fix.col_j].prove_bytes(0),
            &honest_fix.q_tree.prove_bytes(q_idx0),
        )],
        &challenger,
        &[&challenger],
    );
    assert!(
        format!("{:?}", step_honest_err.err).contains("Custom(113)"),
        "expected StepMatchesHonest (113), got {:?}",
        step_honest_err.err
    );
    let h_deadline = {
        let st = env.svm.get_account(&h_pda).unwrap().data;
        u64::from_le_bytes(st[d58_off::DEADLINE_SLOT..d58_off::DEADLINE_SLOT + 8].try_into().unwrap())
    };
    warp_slot(&mut env.svm, h_deadline + 1);
    send_tx(
        &mut env.svm,
        &[dreggference_sdk::ix_d58_claim_timeout(
            &env.court_id,
            &h_pda,
            &honest_worker_kp.pubkey(),
        )],
        &honest_worker_kp,
        &[&honest_worker_kp],
    );
    assert_eq!(
        env.svm.get_account(&h_pda).unwrap().data[d58_off::STATUS],
        Dispute58Status::ExonerateWorker as u8
    );
    // Immediate release BEFORE deadline_slot succeeds because worker was exonerated!
    send_tx(
        &mut env.svm,
        &[ix_release_bond_dispute(
            &env.program_id,
            &challenger.pubkey(),
            &honest_worker_kp.pubkey(),
            &h_pda,
            &h_digest,
        )],
        &honest_worker_kp,
        &[&honest_worker_kp],
    );
    let h_bondcase = bond_dispute_record_pda(&env.program_id, &h_pda);
    assert!(env.svm.get_account(&h_bondcase).is_none());
    let worker_lamports_before = env.svm.get_account(&honest_worker_kp.pubkey()).unwrap().lamports;
    send_tx(
        &mut env.svm,
        &[ix_d58_close_dispute(
            &env.court_id,
            &h_pda,
            &challenger.pubkey(),
            &honest_worker_kp.pubkey(),
            Some(&h_bondcase),
        )],
        &challenger,
        &[&challenger],
    );
    // CPI `ExonerateWorker` PDA is COMPLETELY closed (0 bytes / deleted), and worker got the court bond!
    assert!(
        env.svm
            .get_account(&h_pda)
            .map(|a| a.data.is_empty() && a.lamports == 0)
            .unwrap_or(true),
        "CPI ExonerateWorker PDA must close completely instead of leaving a tombstone"
    );
    let worker_lamports_after = env.svm.get_account(&honest_worker_kp.pubkey()).unwrap().lamports;
    assert_eq!(
        worker_lamports_after - worker_lamports_before,
        DISPUTE58_BOND_LAMPORTS
    );
}

#[test]
fn single_pda_model_manifest_401_matrices_dispute58_and_winning_tile_negative_checks() {
    let mut env = setup_env();
    warp_slot(&mut env.svm, 100);
    let fix0 = SyntheticDispute58Fixture::build(0x401_0001, Some(9));

    // Build a full 401-matrix 27B LLM ModelManifest committed under ONE ModelRecord PDA!
    let mut entries: Vec<ManifestEntry> = (0..401u32)
        .map(|i| ManifestEntry {
            matrix_idx: i,
            dim_k: [512, 1024, 5120, 17408][(i as usize) % 4],
            dim_n: 128,
            matrix_ptq1_root: sha256(&[b"llm-matrix", &i.to_le_bytes()]),
        })
        .collect();
    entries[0] = ManifestEntry {
        matrix_idx: 0,
        dim_k: fix0.dim_k as u32,
        dim_n: fix0.dim_n as u32,
        matrix_ptq1_root: fix0.w_mat_tree.root(),
    };
    let (manifest_root, path_0) = manifest_tree(sha256, &entries, 0).unwrap();
    let (manifest_root_chk, path_337) = manifest_tree(sha256, &entries, 337).unwrap();
    assert_eq!(manifest_root, manifest_root_chk);

    send_tx(
        &mut env.svm,
        &[ix_register_stream_model(
            &env.program_id,
            &env.authority.pubkey(),
            &RegisterStreamModelArgs {
                base: RegisterModelArgs {
                    model_id: 42,
                    ptq1_merkle_root: manifest_root,
                    dim_m: 1,
                    dim_k: 0,
                    dim_n: 0,
                    dim_r: 128,
                    num_layers: 401,
                    block_admissible_flag: 1,
                    creator_royalty_pubkey: env.treasury_pk.to_bytes(),
                    royalty_bps: 0,
                },
                w_mat_root: manifest_root,
                h_mat_root: [0u8; 32],
                case_a_len: 0,
                scale_mode: ScaleMode::ColMaxNorm7Int as u8,
                scale_shift_s: 0,
            },
        )],
        &env.authority,
        &[&env.authority],
    );

    // A worker-signed `StreamReceipt` on matrix #0 of model 42, disputed bond-direct through
    // `OPEN_BOND_DISPUTE` with the manifest opening of the disputed matrix.
    let opener = Keypair::new();
    env.svm.airdrop(&opener.pubkey(), 10_000_000_000).unwrap();
    let opener_dregg =
        create_token_account(&mut env.svm, dregg_mint_address(), opener.pubkey(), 0);
    let client_sk = SigningKey::from_bytes(&[0x77; 32]);
    let client_pk = client_sk.verifying_key().to_bytes();
    let worker_kp = env.operators[0].0.insecure_clone();
    let worker_sk = kp_signing_key(&worker_kp);
    verified_node_id(&mut env, &worker_kp, 0x63);
    let issued_slot = env.svm.get_sysvar::<Clock>().slot;

    let sr = StreamReceipt {
        tab: [0u8; 32],
        worker: worker_kp.pubkey().to_bytes(),
        model_id: 42,
        matrix_idx: 0,
        m_rows: fix0.m_rows as u32,
        seq: 1,
        issued_slot,
        query_root: fix0.q_tree.root(),
        ksk_root: [0u8; 32],
        y_root: fix0.y_tree.root(),
        b_star_root: fix0.b_tree.root(),
        fee: 1_000,
    };
    let digest = sr.digest(sha256);
    let worker_sig = worker_sk.sign(&stream_attest_message(&digest)).to_bytes();
    let qauth_msg = qauth_message(&sr.tab, sr.seq, &sr.query_root, &sr.ksk_root, issued_slot, sr.fee);
    let client_sig = client_sk.sign(&qauth_msg).to_bytes();
    let (cpi_case, _) = dispute58_program_pda(
        &env.court_id,
        &env.program_id,
        &worker_kp.pubkey(),
        &digest,
        &opener.pubkey(),
    );
    let bond_args = |manifest: Option<ManifestProof>| OpenBondDisputeArgs {
        receipt: sr,
        client_pubkey: client_pk,
        min_slot: issued_slot,
        worker_binding: None,
        manifest,
        h_manifest: None,
        b_star_opening: Some((
            fix0.row_t as u32,
            fix0.col_j as u32,
            fix0.b_star[fix0.cell()],
            fix0.b_tree.prove_bytes(fix0.cell()),
        )),
    };
    let open_ixs = |args: &OpenBondDisputeArgs| {
        [
            ix_stream_receipt_sig(&sr, &worker_sig, &client_pk, issued_slot, &client_sig),
            ix_open_bond_dispute(&env.program_id, &env.court_id, &opener.pubkey(), args),
        ]
    };

    prove_honest_receipt_pq(&mut env.svm, &env.program_id, &opener, &worker_kp.pubkey(), &[0x63; 57], &digest);

    // Negative check 1: cross-matrix substitution (matrix 0 receipt + matrix 337 manifest proof) MUST fail!
    let bad_args = bond_args(Some(ManifestProof {
        entry: entries[337],
        path: path_337.clone(),
    }));
    let bad_ixs = open_ixs(&bad_args);
    let bad_err = send_tx_err(&mut env.svm, &bad_ixs, &opener, &[&opener]);
    expect_custom(&bad_err, DreggError::StreamDisputeInvalid);

    // Negative check 2: missing manifest proof on `num_layers > 1` MUST fail!
    let missing_ixs = open_ixs(&bond_args(None));
    let miss_err = send_tx_err(&mut env.svm, &missing_ixs, &opener, &[&opener]);
    expect_custom(&miss_err, DreggError::StreamDisputeInvalid);

    // Honest dispute on matrix #0 of the 401-matrix manifest -> CPI Dispute58 -> slash 10/90!
    let good_ixs = open_ixs(&bond_args(Some(ManifestProof {
        entry: entries[0],
        path: path_0,
    })));
    let disp_cu = send_tx(&mut env.svm, &good_ixs, &opener, &[&opener]);
    println!("CU[open_bond_dispute ModelManifest 401-mat Dispute58]: {disp_cu}");
    fix0.drive_case_b_on_svm(&mut env.svm, &env.court_id, &cpi_case, &worker_kp, &opener);
    let manifest_tre_before = token_balance(&env.svm, &env.treasury_dregg);
    send_tx(
        &mut env.svm,
        &[ix_settle_bond_slash(
            &env.program_id,
            &opener.pubkey(),
            &opener.pubkey(),
            &worker_kp.pubkey(),
            &cpi_case,
            &digest,
            None,
            &opener_dregg,
            &env.treasury_dregg,
            &dregg_mint_address(),
        )],
        &opener,
        &[&opener],
    );
    // The receipt bills no tab, so there is no payer to pay: the treasury takes the whole slash.
    assert_eq!(token_balance(&env.svm, &opener_dregg), 0);
    assert_eq!(
        token_balance(&env.svm, &env.treasury_dregg) - manifest_tre_before,
        25_000_000_000
    );
    // The receipt is marked slashed once and its dispute record is closed.
    assert!(env
        .svm
        .get_account(&opslash_pda(&env.program_id, &worker_kp.pubkey(), &digest))
        .is_some());
    let rec_pda = bond_dispute_record_pda(&env.program_id, &cpi_case);
    assert!(is_closed(&env.svm, &rec_pda));

    // --- Part C: DISPUTE_WINNING_TILE deactivates a multi-matrix ModelManifest PDA ---
    {
        let bad_bundle = TileDisputeBundle::from_bytes(&FIXTURE_BAD_H128[32..]).unwrap();
        let TileOpeningKind::InadmissiblePtq1Block {
            prime_idx,
            opening,
            ..
        } = bad_bundle.opening
        else {
            panic!("expected InadmissiblePtq1Block");
        };
        let leaf0 = ptq1_block_leaf_hash(0, 0, &opening.blocks, &opening.q);
        let mut level = vec![[0x33u8; 32]; 40];
        level[0] = leaf0;
        level.resize(64, [0; 32]);
        let mut tile_path = Vec::new();
        let mut idx = 0usize;
        while level.len() > 1 {
            tile_path.push(level[idx ^ 1]);
            level = level
                .chunks_exact(2)
                .map(|p| dreggference_wire::node_hash(&p[0], &p[1]))
                .collect();
            idx >>= 1;
        }
        let bad_matrix_root = level[0];
        let mut bad_entries = entries.clone();
        bad_entries[7] = ManifestEntry {
            matrix_idx: 7,
            dim_k: 5120,
            dim_n: 128,
            matrix_ptq1_root: bad_matrix_root,
        };
        let (bad_manifest_root, bad_manifest_path) =
            manifest_tree(sha256, &bad_entries, 7).unwrap();
        send_tx(
            &mut env.svm,
            &[ix_register_model(
                &env.program_id,
                &env.authority.pubkey(),
                &RegisterModelArgs {
                    model_id: 43,
                    ptq1_merkle_root: bad_manifest_root,
                    dim_m: 1,
                    dim_k: 0,
                    dim_n: 0,
                    dim_r: 128,
                    num_layers: 401,
                    block_admissible_flag: 1,
                    creator_royalty_pubkey: env.treasury_pk.to_bytes(),
                    royalty_bps: 0,
                },
            )],
            &env.authority,
            &[&env.authority],
        );
        let mut wit = Vec::new();
        wit.extend_from_slice(&opening.blocks);
        for &qv in &opening.q {
            wit.push(qv as u8);
        }
        for sib in &tile_path {
            wit.extend_from_slice(sib);
        }
        wit.extend_from_slice(&7u32.to_le_bytes());
        wit.extend_from_slice(&5120u32.to_le_bytes());
        wit.extend_from_slice(&128u32.to_le_bytes());
        for sib in &bad_manifest_path {
            wit.extend_from_slice(sib);
        }
        let wit_addr = install_witness_account(&mut env.svm, &wit);
        let tile_cu = send_tx(
            &mut env.svm,
            &[
                ix_compute_unit_limit(1_400_000),
                ix_dispute_winning_tile(
                    &env.program_id,
                    43,
                    &wit_addr,
                    &DisputeWinningTileArgs {
                        witness_offset: 37,
                        prime_idx,
                        bl: 0,
                        bj: 0,
                        off_diag_idx: 12,
                        path_len: tile_path.len() as u8,
                    },
                ),
            ],
            &env.authority,
            &[&env.authority],
        );
        println!("CU[dispute_winning_tile ModelManifest 401-mat H_128]: {tile_cu}");
        let rec43 = ModelRecord::unpack(
            &env.svm
                .get_account(&model_pda(&env.program_id, 43).0)
                .unwrap()
                .data,
        )
        .unwrap();
        assert_eq!(rec43.block_admissible_flag, 0);
    }
}

/// The payer side of one `OPEN_ANON_POOL_TAB`: the compact terms to submit and the escrow address
/// the claim must name.
struct PoolTabOpen {
    tab: Address,
    terms: PoolTabTerms,
    /// The payer's `PayWord` chain and the ids its ticks are bound to.
    payer: CheckpointedTabPayer,
    payword_id: [u8; 32],
    chain_id: [u8; 32],
}

/// A 1,000-tick escrow for the spend of `denom` lamports with `nullifier` from `pool_id`,
/// refundable to `refund`, paying `worker`, expiring at `expiry_slot`.
#[allow(clippy::too_many_arguments)]
fn pool_tab_open(
    program_id: &Address,
    pool_id: &[u8; 32],
    nullifier: &[u8; 32],
    denom: u64,
    refund: &Address,
    worker: &Address,
    worker_ed448_id: &[u8; 32],
    expiry_slot: u64,
) -> PoolTabOpen {
    let payer_pq_root = sha256(&[b"pool-payer-pq-root", nullifier]);
    let (payword_id, chain_id) =
        pool_payword_chain(pool_id, nullifier, &payer_pq_root, worker, worker_ed448_id);
    let (payer, pay_root) = CheckpointedTabPayer::new(
        payword_id,
        *nullifier,
        chain_id,
        1_000,
        sha256(&[b"pool-pay-seed", nullifier]),
    )
    .unwrap();
    let terms = PoolTabTerms {
        pay_root,
        payer_pq_root,
        max_ticks: 1_000,
        expiry_slot,
        claim_grace_slots: MIN_CLAIM_GRACE_SLOTS,
        model_id: 1,
    };
    let (full, tab) =
        pool_tab_address(program_id, &terms, denom, nullifier, worker_ed448_id, refund).unwrap();
    assert_eq!((full.pay_root, full.allowance_id), (pay_root, *nullifier));
    PoolTabOpen { tab, terms, payer, payword_id, chain_id }
}

/// The spend gate the test pool pins. No verifier program is deployed at this address, so no
/// receipt can exist: every open below must fail and leave the pool untouched.
const TEST_SPEND_GATE: PoolSpendGate =
    PoolSpendGate { verifier_program: [0xE7; 32], spend_vk_digest: [0x5C; 32] };

#[test]
fn anon_pool_e2e_gate_is_pinned_at_init_and_opens_fail_closed_without_a_spend_receipt() {
    let mut env = setup_env();
    warp_slot(&mut env.svm, 100);
    register_model(&mut env, 1, 5120, 128, [0x11; 32]);
    let worker_kp = env.operators[0].0.insecure_clone();
    let worker_ed448_id = verified_node_id(&mut env, &worker_kp, 0x51);
    let depositor = Keypair::new();
    env.svm.airdrop(&depositor.pubkey(), 20_000_000_000).unwrap();
    let relayer = Keypair::new();
    env.svm.airdrop(&relayer.pubkey(), 10_000_000_000).unwrap();

    // A pool is the 4-ary tree the spend circuit opens: any other depth is refused.
    for depth in [POOL_QUAD_DEPTH as u8 - 1, 20] {
        let bad_depth = ix_init_anon_pool(
            &env.program_id,
            &env.authority.pubkey(),
            &InitAnonPoolArgs {
                pool_id: [0xBA; 32],
                payment_mint: NATIVE_SOL_MINT,
                qsag_vault: [0u8; 32],
                qsag_program: [0u8; 32],
                denomination: 1_000_000,
                depth,
                gate: TEST_SPEND_GATE,
            },
        );
        let err = send_tx_err(&mut env.svm, &[bad_depth], &env.authority, &[&env.authority]);
        expect_custom(&err, DreggError::AnonPoolInvalidConfig);
    }

    // A pool cannot be created without a verifier program and a spend verifying key.
    for gate in [
        PoolSpendGate { verifier_program: [0; 32], ..TEST_SPEND_GATE },
        PoolSpendGate { spend_vk_digest: [0; 32], ..TEST_SPEND_GATE },
    ] {
        let bad_init = ix_init_anon_pool(
            &env.program_id,
            &env.authority.pubkey(),
            &InitAnonPoolArgs {
                pool_id: [0xBA; 32],
                payment_mint: NATIVE_SOL_MINT,
                qsag_vault: [0u8; 32],
                qsag_program: [0u8; 32],
                denomination: 1_000_000,
                depth: POOL_QUAD_DEPTH as u8,
                gate,
            },
        );
        let err = send_tx_err(&mut env.svm, &[bad_init], &env.authority, &[&env.authority]);
        expect_custom(&err, DreggError::AnonPoolInvalidSpendGate);
    }

    // 1. Initialize the pool: the vault pins the gate.
    let pool_id = [0x33; 32];
    let denom = 2_000_000u64;
    let init = ix_init_anon_pool(
        &env.program_id,
        &env.authority.pubkey(),
        &InitAnonPoolArgs {
            pool_id,
            payment_mint: NATIVE_SOL_MINT,
            qsag_vault: [0u8; 32],
            qsag_program: [0u8; 32],
            denomination: denom,
            depth: POOL_QUAD_DEPTH as u8,
            gate: TEST_SPEND_GATE,
        },
    );
    send_tx(&mut env.svm, &[init], &env.authority, &[&env.authority]);
    let vault_pda = anon_pool_vault_pda(&env.program_id, &pool_id).0;
    let vault_state = |svm: &LiteSVM| {
        let acct = svm.get_account(&vault_pda).unwrap();
        let v = PoolVaultState::load(&acct.data[..]).unwrap();
        (v.spend_gate(), v.liability_lamports(), v.total_deposits(), v.total_opens())
    };
    assert_eq!(vault_state(&env.svm), (TEST_SPEND_GATE, 0, 0, 0));

    // 2. Deposit one leaf.
    let dep_cu = send_tx(
        &mut env.svm,
        &[
            ix_compute_unit_limit(400_000),
            ix_deposit_anon_pool_leaf(&env.program_id, &depositor.pubkey(), &pool_id, [0x11; 32]),
        ],
        &depositor,
        &[&depositor],
    );
    println!("CU[deposit_anon_pool_leaf 4-ary d=10]: {dep_cu}");
    let pool_root = {
        let acct = env.svm.get_account(&anon_pool_pda(&env.program_id, &pool_id).0).unwrap();
        AnonPoolState::load(&acct.data).unwrap().current_root()
    };
    assert_eq!(vault_state(&env.svm), (TEST_SPEND_GATE, denom, 1, 0));

    // 3. A well-formed open of that deposit.
    let expiry_slot = env.svm.get_sysvar::<Clock>().slot + 500;
    let nullifier = [0x92; 32];
    let refund = Keypair::new().pubkey();
    let open = pool_tab_open(
        &env.program_id,
        &pool_id,
        &nullifier,
        denom,
        &refund,
        &worker_kp.pubkey(),
        &worker_ed448_id,
        expiry_slot,
    );
    let claim = PoolOpenClaim {
        pool_id,
        depth: POOL_QUAD_DEPTH as u8,
        pool_root,
        ticket_nonce: spend_ticket_nonce(&pool_id),
        nullifier,
        chan_nym: [0x52; 32],
        channel_pda: open.tab.to_bytes(),
        amount: denom,
    };
    let args = OpenAnonPoolTabArgs { claim, terms: open.terms, refund_owner: refund.to_bytes() };
    let pinned_verifier = Address::new_from_array(TEST_SPEND_GATE.verifier_program);
    let stage = Keypair::new().pubkey();
    let open_ix = |verifier: &Address, args: &OpenAnonPoolTabArgs| {
        ix_open_anon_pool_tab(
            &env.program_id,
            &relayer.pubkey(),
            &worker_kp.pubkey(),
            verifier,
            &stage,
            args,
        )
    };

    // A self-consistent pool escrow (including its term-committing PDA) still cannot be opened for
    // less than the shared minimum term. It fails before the missing proof receipt is consulted.
    let short = pool_tab_open(
        &env.program_id,
        &pool_id,
        &nullifier,
        denom,
        &refund,
        &worker_kp.pubkey(),
        &worker_ed448_id,
        env.svm.get_sysvar::<Clock>().slot + MIN_TAB_TERM_SLOTS - 1,
    );
    let short_args = OpenAnonPoolTabArgs {
        claim: PoolOpenClaim { channel_pda: short.tab.to_bytes(), ..claim },
        terms: short.terms,
        refund_owner: refund.to_bytes(),
    };
    let short_err = send_tx_err(
        &mut env.svm,
        &[open_ix(&pinned_verifier, &short_args)],
        &relayer,
        &[&relayer],
    );
    expect_custom(&short_err, DreggError::PqTabInvalid);

    // Terms the claimed escrow address does not commit to are refused before the gate.
    for swapped in [
        OpenAnonPoolTabArgs { terms: PoolTabTerms { pay_root: [0xEE; 32], ..args.terms }, ..args },
        OpenAnonPoolTabArgs { terms: PoolTabTerms { max_ticks: 500, ..args.terms }, ..args },
        OpenAnonPoolTabArgs { refund_owner: relayer.pubkey().to_bytes(), ..args },
    ] {
        let ix = open_ix(&pinned_verifier, &swapped);
        let err = send_tx_err(&mut env.svm, &[ix], &relayer, &[&relayer]);
        expect_custom(&err, DreggError::InvalidPda);
    }

    // A verifier program other than the pinned one is refused without being invoked.
    let rogue_ix = open_ix(&Address::new_from_array([0xE8; 32]), &args);
    let rogue_err = send_tx_err(&mut env.svm, &[rogue_ix], &relayer, &[&relayer]);
    expect_custom(&rogue_err, DreggError::AnonPoolUnprovenOpen);

    // The pinned verifier with no verified stage behind it yields no receipt: the open fails.
    let unproven_ix = open_ix(&pinned_verifier, &args);
    send_tx_err(&mut env.svm, &[unproven_ix], &relayer, &[&relayer]);

    // Nothing moved: no nullifier record, no escrow, the deposit still owed.
    assert!(env
        .svm
        .get_account(&pool_nullifier_pda(&env.program_id, &pool_id, &nullifier).0)
        .is_none_or(|a| a.data.is_empty()));
    assert!(env.svm.get_account(&open.tab).is_none_or(|a| a.data.is_empty()));
    assert_eq!(vault_state(&env.svm), (TEST_SPEND_GATE, denom, 1, 0));
}

/// The Lean-emitted pool-spend circuit (`PanZk.Pool.PoolSpend.poolSpendCircuit`).
const POOL_SPEND_WPRG: &[u8] =
    include_bytes!("../../dreggference-wire/artifacts/pool_spend_q10.wprg");

/// A pool holding `others_before` foreign notes, then the note `(seed, salt)`, then
/// `others_after` more: the sparse mirror and the note's leaf index.
fn quad_pool_with_note(
    seed: &[u8; 32],
    salt: &[u8; 32],
    others_before: u8,
    others_after: u8,
) -> (SparseQuadPoolTree, u32) {
    let mut tree = SparseQuadPoolTree::new(POOL_QUAD_DEPTH).unwrap();
    for i in 0..others_before {
        tree.insert(pool_note(&[i; 32], &[0xA0; 32]).leaf).unwrap();
    }
    let (idx, _) = tree.insert(pool_note(seed, salt).leaf).unwrap();
    for i in 0..others_after {
        tree.insert(pool_note(&[i; 32], &[0xA1; 32]).leaf).unwrap();
    }
    (tree, idx)
}

#[test]
fn pool_spend_wire_constants_match_the_verifier_crate_and_the_emitted_circuit() {
    use dreggference_wire::anon_pool as ap;
    use dsig_solana_sbf::prover::{encode_batched_statements, encode_public_io, encode_vk_payload};
    use dsig_solana_sbf::wire as zk;
    use dsig_solana_sbf::wprg::VkView;

    // The verifier interface the wire crate and the SDK builders mirror.
    assert_eq!(&ap::ZK_RECEIPT_MAGIC, zk::RECEIPT_MAGIC);
    assert_eq!(ap::ZK_RECEIPT_BYTES, zk::RECEIPT_BYTES);
    assert_eq!(ap::ZK_RECEIPT_TIER, dsig_solana_sbf::pcs::TIER_EVERYDAY80);
    assert_eq!((ap::ZK_VK_SEED, ap::ZK_STAGE_SEED), (zk::VK_SEED, zk::STAGE_SEED));
    assert_eq!(
        [
            ap::ZK_OP_INIT_VK,
            ap::ZK_OP_WRITE_VK,
            ap::ZK_OP_FREEZE_VK,
            ap::ZK_OP_INIT_STAGE,
            ap::ZK_OP_WRITE_STAGE,
            ap::ZK_OP_FREEZE_STAGE,
            ap::ZK_OP_VERIFY_CRANK,
            ap::ZK_OP_FINALIZE_EPHEMERAL_CLOSE,
            ap::ZK_OP_CLOSE_STAGE,
        ],
        [
            zk::OP_INIT_VK,
            zk::OP_WRITE_VK,
            zk::OP_FREEZE_VK,
            zk::OP_INIT_STAGE,
            zk::OP_WRITE_STAGE,
            zk::OP_FREEZE_STAGE,
            zk::OP_VERIFY_CRANK,
            zk::OP_FINALIZE_EPHEMERAL_CLOSE,
            zk::OP_CLOSE_STAGE,
        ]
    );
    assert_eq!(ap::ZK_MAX_CHUNK, zk::MAX_CHUNK);
    assert_eq!((ap::ZK_VK_DIGEST_OFF, ap::ZK_VK_PHASE_OFF), (zk::VK_DIGEST, zk::VK_PHASE));
    assert_eq!(
        (ap::ZK_STAGE_PHASE_OFF, ap::ZK_STAGE_PAYLOAD_OFF),
        (zk::STAGE_PHASE, zk::STAGE_PAYLOAD_OFF)
    );
    assert_eq!((ap::ZK_PHASE_FROZEN, ap::ZK_PHASE_VERIFIED), (zk::PHASE_FROZEN, zk::PHASE_VERIFIED));
    // Receipt field offsets `check_spend_receipt` reads.
    assert_eq!(
        (zk::RECEIPT_VK_DIGEST, zk::RECEIPT_STATEMENTS_ROOT, zk::RECEIPT_BATCH_COUNT),
        (8, 40, 72)
    );
    assert_eq!((zk::RECEIPT_TIER, zk::RECEIPT_RESERVED), (74, 75));

    // The emitted circuit: its pinned digest, shape and stage scratch tail.
    let payload = pool_spend_vk_payload(POOL_SPEND_WPRG);
    let (encoded, digest) = encode_vk_payload(POOL_SPEND_WPRG, &[], &[]);
    assert_eq!(encoded, payload);
    assert_eq!(digest, POOL_SPEND_VK_DIGEST);
    let vk = VkView::parse(&payload).expect("the emitted circuit parses in the verifier");
    assert_eq!((vk.wprg.num_words, vk.wprg.num_and_rows), (POOL_SPEND_WORDS, POOL_SPEND_ROWS));
    assert!(!vk.shout.enabled());
    assert_eq!((vk.wprg.word_vars(), vk.wprg.row_vars()), (12, 12));
    assert_eq!(vk.wprg.scratch_tail_bytes(), POOL_SPEND_STAGE_TAIL_BYTES);
    assert_eq!(
        pool_spend_stage_len(1_000),
        zk::STAGE_PAYLOAD_OFF + 1_000 + POOL_SPEND_STAGE_TAIL_BYTES
    );

    // The statement: the claim's public words in the verifier's public-I/O encoding.
    let (seed, salt) = ([0x21u8; 32], [0x22u8; 32]);
    let note = pool_note(&seed, &salt);
    let (tree, idx) = quad_pool_with_note(&seed, &salt, 6, 3);
    let (path, root) = tree.opening(idx).unwrap();
    let path: [QuadStep; POOL_QUAD_DEPTH] = path.try_into().unwrap();
    let program_id = [0x44u8; 32];
    let claim = PoolOpenClaim {
        pool_id: [0x33; 32],
        depth: POOL_QUAD_DEPTH as u8,
        pool_root: root,
        ticket_nonce: spend_ticket_nonce(&[0x33; 32]),
        nullifier: note.nullifier,
        chan_nym: [0x52; 32],
        channel_pda: [0x53; 32],
        amount: 2_000_000,
    };
    let words = claim.spend_public_words(&program_id);
    let pub_words: Vec<(u16, u64)> = words.iter().enumerate().map(|(i, w)| (i as u16, *w)).collect();
    assert_eq!(encode_public_io(&pub_words).0, claim.spend_public_io(&program_id));
    assert_eq!(
        encode_batched_statements(&[&pub_words]).1,
        claim.spend_statements_root(&program_id)
    );

    // The witness generator's trace satisfies every row of the emitted circuit and carries the
    // claim's public words.
    let w = pool_spend_witness(&seed, &salt, &path, &claim.spend_binding(&program_id));
    assert!(vk.wprg.eval_check(&w));
    assert_eq!(&w[..12], &words[..]);

    // Traces that are not an opening of a note fail a row: a changed seed word, a changed sibling
    // word, a mask moved to a sibling's slot, two masks, no mask, a non-boolean mask, and a
    // nullifier or root word that is not the note's.
    let level0 = 345;
    let honest_mask = level0 + usize::from(path[0].position);
    let other_mask = level0 + usize::from((path[0].position + 1) & 3);
    let mut bad: Vec<Vec<u64>> = Vec::new();
    for at in [12usize, 16, level0 + 4, 0, 4] {
        let mut t = w.clone();
        t[at] ^= 1;
        bad.push(t);
    }
    let mut t = w.clone();
    t[honest_mask] = 0;
    t[other_mask] = u64::MAX;
    bad.push(t);
    let mut t = w.clone();
    t[other_mask] = u64::MAX;
    bad.push(t);
    let mut t = w.clone();
    t[honest_mask] = 0;
    bad.push(t);
    let mut t = w.clone();
    t[honest_mask] = 1;
    bad.push(t);
    for (i, t) in bad.iter().enumerate() {
        assert!(!vk.wprg.eval_check(t), "tampered trace {i} must fail a row");
    }
    // The claim binding sits in no row: it is bound as public I/O only.
    let mut t = w.clone();
    t[9] ^= 1;
    assert!(vk.wprg.eval_check(&t));
}

#[test]
fn anon_pool_e2e_zk_spend_opens_a_tab_through_the_pinned_verifier_and_the_worker_claims() {
    use dreggference_wire::anon_pool::{ZK_MAX_CHUNK, ZK_STAGE_PAYLOAD_OFF, ZK_VK_DIGEST_OFF};

    let mut env = setup_env();
    warp_slot(&mut env.svm, 100);
    register_model(&mut env, 1, 5120, 128, [0x11; 32]);
    let worker_kp = env.operators[0].0.insecure_clone();
    let worker = worker_kp.pubkey();
    let worker_ed448_id = verified_node_id(&mut env, &worker_kp, 0x61);
    let depositor = Keypair::new();
    env.svm.airdrop(&depositor.pubkey(), 20_000_000_000).unwrap();
    let relayer = Keypair::new();
    env.svm.airdrop(&relayer.pubkey(), 20_000_000_000).unwrap();
    let vk_writer = Keypair::new();
    env.svm.airdrop(&vk_writer.pubkey(), 20_000_000_000).unwrap();

    // 0. The verifier program and the frozen pool-spend verifying key (once per circuit).
    let verifier = Address::new_from_array([0xE7; 32]);
    env.svm.add_program_from_file(verifier, deploy_so("dsig_solana_sbf.so")).unwrap();
    let vk_payload = pool_spend_vk_payload(POOL_SPEND_WPRG);
    let vk_salt = [0x5A; 32];
    let vk = zk_vk_pda(&verifier, &vk_writer.pubkey(), &vk_salt);
    send_tx(
        &mut env.svm,
        &[ix_zk_init_vk(&verifier, &vk_writer.pubkey(), &vk_salt, vk_payload.len() as u32)],
        &vk_writer,
        &[&vk_writer],
    );
    let vk_writes = ixs_zk_write_vk(&verifier, &vk_writer.pubkey(), &vk_salt, &vk_payload);
    let vk_write_txs = vk_writes.len();
    for ix in vk_writes {
        send_tx(&mut env.svm, &[ix], &vk_writer, &[&vk_writer]);
    }
    let mut freeze_cus = Vec::new();
    while !zk_vk_frozen(&env.svm.get_account(&vk).unwrap().data) {
        let ixs = [
            ix_compute_unit_limit(1_400_000),
            ix_zk_freeze_vk(&verifier, &vk_writer.pubkey(), &vk_salt),
        ];
        freeze_cus.push(send_tx(&mut env.svm, &ixs, &vk_writer, &[&vk_writer]));
        assert!(freeze_cus.len() <= 8);
    }
    let vk_acct = env.svm.get_account(&vk).unwrap();
    assert_eq!(vk_acct.data[ZK_VK_DIGEST_OFF..ZK_VK_DIGEST_OFF + 32], POOL_SPEND_VK_DIGEST);
    println!(
        "ZK[vk]: {} B payload, {} upload txs, freeze {freeze_cus:?} CU, rent {} lamports",
        vk_payload.len(),
        vk_write_txs + 1,
        vk_acct.lamports
    );

    // 1. The pool pins the verifier and the circuit's key digest. No attester exists anywhere.
    let gate = PoolSpendGate {
        verifier_program: verifier.to_bytes(),
        spend_vk_digest: POOL_SPEND_VK_DIGEST,
    };
    let pool_id = [0x35; 32];
    let denom = 2_000_000u64;
    let init = ix_init_anon_pool(
        &env.program_id,
        &env.authority.pubkey(),
        &InitAnonPoolArgs {
            pool_id,
            payment_mint: NATIVE_SOL_MINT,
            qsag_vault: [0u8; 32],
            qsag_program: [0u8; 32],
            denomination: denom,
            depth: POOL_QUAD_DEPTH as u8,
            gate,
        },
    );
    send_tx(&mut env.svm, &[init], &env.authority, &[&env.authority]);
    let pool_pda = anon_pool_pda(&env.program_id, &pool_id).0;
    let vault_pda = anon_pool_vault_pda(&env.program_id, &pool_id).0;
    let vault_state = |svm: &LiteSVM| {
        let acct = svm.get_account(&vault_pda).unwrap();
        let v = PoolVaultState::load(&acct.data[..]).unwrap();
        (v.liability_lamports(), v.total_deposits(), v.total_opens())
    };

    // 2. Deposits: five foreign notes, ours, then foreign notes up to the first checkpoint
    //    (64 deposits) and three past it. The on-chain tree tracks the sparse mirror.
    let (seed, salt) = ([0x71u8; 32], [0x72u8; 32]);
    let note = pool_note(&seed, &salt);
    let (tree, note_idx) = quad_pool_with_note(&seed, &salt, 5, 61);
    assert_eq!((note_idx, tree.len()), (5, 67));
    let mut max_dep_cu = 0u64;
    {
        let mut mirror = SparseQuadPoolTree::new(POOL_QUAD_DEPTH).unwrap();
        let mut leaves: Vec<[u8; 32]> = (0..5u8).map(|i| pool_note(&[i; 32], &[0xA0; 32]).leaf).collect();
        leaves.push(note.leaf);
        leaves.extend((0..61u8).map(|i| pool_note(&[i; 32], &[0xA1; 32]).leaf));
        for leaf in leaves {
            let cu = send_tx(
                &mut env.svm,
                &[
                    ix_compute_unit_limit(400_000),
                    ix_deposit_anon_pool_leaf(&env.program_id, &depositor.pubkey(), &pool_id, leaf),
                ],
                &depositor,
                &[&depositor],
            );
            max_dep_cu = max_dep_cu.max(cu);
            let (_, root) = mirror.insert(leaf).unwrap();
            let acct = env.svm.get_account(&pool_pda).unwrap();
            assert_eq!(AnonPoolState::load(&acct.data).unwrap().current_root(), root);
        }
        assert_eq!(mirror.root(), tree.root());
    }
    println!("CU[deposit_anon_pool_leaf 4-ary d=10, max of 67]: {max_dep_cu}");
    assert_eq!(vault_state(&env.svm), (67 * denom, 67, 0));

    // 3. The spender names the checkpoint root covering its leaf: it stays known while the proof
    //    is staged and cranked, whatever is deposited meanwhile.
    let (pool_root, covered) = {
        let acct = env.svm.get_account(&pool_pda).unwrap();
        let pool = AnonPoolState::load(&acct.data).unwrap();
        (
            pool.checkpoint_root_covering(note_idx).unwrap(),
            pool.checkpoint_deposit_count_covering(note_idx).unwrap(),
        )
    };
    assert_eq!(covered, 64);
    let (path, path_root) = tree.opening_at(note_idx, covered).unwrap();
    assert_eq!(path_root, pool_root);
    assert_ne!(pool_root, tree.root(), "later deposits moved the current root");
    let path: [QuadStep; POOL_QUAD_DEPTH] = path.try_into().unwrap();

    let expiry_slot = env.svm.get_sysvar::<Clock>().slot + 500;
    let refund = Keypair::new().pubkey();
    let mut open = pool_tab_open(
        &env.program_id,
        &pool_id,
        &note.nullifier,
        denom,
        &refund,
        &worker,
        &worker_ed448_id,
        expiry_slot,
    );
    let claim = PoolOpenClaim {
        pool_id,
        depth: POOL_QUAD_DEPTH as u8,
        pool_root,
        ticket_nonce: spend_ticket_nonce(&pool_id),
        nullifier: note.nullifier,
        chan_nym: [0x52; 32],
        channel_pda: open.tab.to_bytes(),
        amount: denom,
    };
    let args = OpenAnonPoolTabArgs { claim, terms: open.terms, refund_owner: refund.to_bytes() };

    // 4. Prove the spend off-chain: the note opens to `pool_root`, its nullifier is the claim's,
    //    and the proof is bound to this claim and this settlement program.
    let program_bytes = env.program_id.to_bytes();
    let witness = pool_spend_witness(&seed, &salt, &path, &claim.spend_binding(&program_bytes));
    let pub_words: Vec<(u16, u64)> = claim
        .spend_public_words(&program_bytes)
        .iter()
        .enumerate()
        .map(|(i, w)| (i as u16, *w))
        .collect();
    let t0 = std::time::Instant::now();
    let proved =
        dsig_solana_sbf::prover::prove_solana_slab(&vk_payload, &witness, &pub_words, &[0x90; 32]);
    assert_eq!(proved.vk_digest, POOL_SPEND_VK_DIGEST);
    assert_eq!(proved.statements_root, claim.spend_statements_root(&program_bytes));
    let proof = proved.proof_bytes;
    println!("ZK[prove]: {} B proof in {:.1} s", proof.len(), t0.elapsed().as_secs_f64());

    // 5. The relayer (the account that will pay for the open) stages the proof.
    let relayer_before = lamports(&env.svm, &relayer.pubkey());
    let mut relayer_txs = 0u64;
    let stage_salt = [0x5B; 32];
    let stage = zk_stage_pda(&verifier, &relayer.pubkey(), &stage_salt);
    let stage_len = |svm: &LiteSVM| svm.get_account(&stage).map_or(0, |a| a.data.len());
    send_tx(
        &mut env.svm,
        &[ix_zk_init_stage(
            &verifier,
            &relayer.pubkey(),
            &vk,
            &stage_salt,
            &claim.spend_statements_root(&program_bytes),
            proof.len() as u32,
        )],
        &relayer,
        &[&relayer],
    );
    relayer_txs += 1;
    while stage_len(&env.svm) < ZK_STAGE_PAYLOAD_OFF + ZK_MAX_CHUNK {
        let grow = ix_zk_grow_stage(&verifier, &relayer.pubkey(), &stage);
        send_tx(&mut env.svm, &[grow], &relayer, &[&relayer]);
        relayer_txs += 1;
    }
    for ix in ixs_zk_write_stage(&verifier, &relayer.pubkey(), &stage, &proof) {
        send_tx(&mut env.svm, &[ix], &relayer, &[&relayer]);
        relayer_txs += 1;
    }
    let full_len = pool_spend_stage_len(proof.len());
    while stage_len(&env.svm) < full_len {
        let grow = ix_zk_grow_stage(&verifier, &relayer.pubkey(), &stage);
        send_tx(&mut env.svm, &[grow], &relayer, &[&relayer]);
        relayer_txs += 1;
    }
    assert_eq!(stage_len(&env.svm), full_len);
    let stage_rent = lamports(&env.svm, &stage);
    let freeze = ix_zk_freeze_stage(&verifier, &relayer.pubkey(), &vk, &stage);
    send_tx(&mut env.svm, &[freeze], &relayer, &[&relayer]);
    relayer_txs += 1;
    println!("ZK[stage]: {full_len} B in {relayer_txs} txs, temporary rent {stage_rent} lamports");

    // An open before the proof is verified yields no receipt.
    let open_ix = |args: &OpenAnonPoolTabArgs| {
        [
            ix_compute_unit_limit(400_000),
            ix_open_anon_pool_tab(&env.program_id, &relayer.pubkey(), &worker, &verifier, &stage, args),
        ]
    };
    send_tx_err(&mut env.svm, &open_ix(&args), &relayer, &[&relayer]);

    // 6. Crank the verifier: one sub-step per transaction, each within the compute ceiling.
    let mut crank_cus = Vec::new();
    while !zk_stage_verified(&env.svm.get_account(&stage).unwrap().data) {
        let ixs = [
            ix_compute_unit_limit(1_400_000),
            ix_zk_verify_crank(&verifier, &vk, &stage, 1, None),
        ];
        crank_cus.push(send_tx(&mut env.svm, &ixs, &relayer, &[&relayer]));
        relayer_txs += 1;
        assert!(crank_cus.len() <= 200);
    }
    let (crank_max, crank_sum) = (*crank_cus.iter().max().unwrap(), crank_cus.iter().sum::<u64>());
    println!("ZK[verify]: {} cranks, {crank_sum} CU total, max {crank_max} CU", crank_cus.len());
    assert!(crank_max <= 1_250_000, "a verify crank used {crank_max} CU");

    // 7. The verified proof is for this claim only: the same stage does not open a claim that
    //    differs in any field, and that failed attempt leaves the stage intact.
    for other in [
        PoolOpenClaim { chan_nym: [0x53; 32], ..claim },
        PoolOpenClaim { pool_root: tree.root(), ..claim },
    ] {
        let err = send_tx_err(
            &mut env.svm,
            &open_ix(&OpenAnonPoolTabArgs { claim: other, ..args }),
            &relayer,
            &[&relayer],
        );
        expect_custom(&err, DreggError::AnonPoolUnprovenOpen);
    }
    assert!(zk_stage_verified(&env.svm.get_account(&stage).unwrap().data));

    // 8. `OPEN_ANON_POOL_TAB`: the program invokes the pinned verifier's finalize, checks its
    //    receipt against the pinned key and this claim, and funds the escrow from the vault.
    let open_cu = send_tx(&mut env.svm, &open_ix(&args), &relayer, &[&relayer]);
    relayer_txs += 1;
    println!("CU[open_anon_pool_tab, receipt by CPI]: {open_cu}");
    assert!(is_closed(&env.svm, &stage), "the open closes the proof stage");
    assert_eq!(vault_state(&env.svm), (66 * denom, 67, 1));
    let nullifier_pda = pool_nullifier_pda(&env.program_id, &pool_id, &note.nullifier).0;
    let nullifier_rent = lamports(&env.svm, &nullifier_pda);
    assert!(nullifier_rent > 0);
    let escrow = tab_escrow(&env.svm, &open.tab);
    assert!(escrow.is_native_sol());
    assert_eq!((escrow.settled_tick, escrow.max_ticks), (0, 1_000));
    // Every lamport of stage rent came back: the relayer is out its fees and what the open
    // itself funds, nothing more.
    let relayer_spent = relayer_before - lamports(&env.svm, &relayer.pubkey());
    println!(
        "ZK[rent]: relayer spent {relayer_spent} lamports over {relayer_txs} txs \
         (nullifier record {nullifier_rent}); stage rent {stage_rent} refunded"
    );
    assert!(relayer_spent <= 5_000 * relayer_txs + 10_000_000);
    assert!(stage_rent > 100 * relayer_spent);

    // The stage is gone, so the same proof cannot open again.
    send_tx_err(&mut env.svm, &open_ix(&args), &relayer, &[&relayer]);
    assert_eq!(vault_state(&env.svm), (66 * denom, 67, 1));

    // 9. `PayWord`: the payer releases 400 ticks, the worker verifies and claims them.
    let unit_price = denom / 1_000;
    let pay_root = open.terms.pay_root;
    let mut tab_worker = TabTickVerifier::new(
        open.payword_id,
        note.nullifier,
        open.chain_id,
        pay_root,
        1_000,
        unit_price,
        MAX_CLAIM_STEP_TICKS,
    )
    .unwrap();
    for _ in 0..400 {
        let tick = open.payer.next_tick().unwrap();
        assert_eq!(tab_worker.verify_wire_tick(&tick.to_wire_bytes()), Ok(1));
    }
    let payees = TabPayees { worker, treasury: env.treasury_pk, royalty: env.treasury_pk };
    let (w_before, t_before, tab_before) = (
        lamports(&env.svm, &worker),
        lamports(&env.svm, &env.treasury_pk),
        lamports(&env.svm, &open.tab),
    );
    let authority = env.authority.insecure_clone();
    let mut max_claim_cu = 0u64;
    for c in pq_tab_claim_checkpoints(&open.chain_id, 0, &tab_worker.current_voucher()) {
        let ixs = [
            ix_compute_unit_limit(1_400_000),
            ix_claim_pq_tab_ticks(&env.program_id, &open.tab, &worker, 1, &payees, None, &c),
        ];
        max_claim_cu = max_claim_cu.max(send_tx(&mut env.svm, &ixs, &authority, &[&authority]));
    }
    println!("CU[claim_pq_tab_ticks from a pool-opened escrow, 400 ticks]: {max_claim_cu}");
    assert_eq!(tab_escrow(&env.svm, &open.tab).settled_tick, 400);
    let paid = 400 * unit_price;
    assert_eq!(lamports(&env.svm, &open.tab), tab_before - paid, "exact lamport conservation");
    assert_eq!(
        lamports(&env.svm, &worker) + lamports(&env.svm, &env.treasury_pk),
        w_before + t_before + paid
    );
    assert!(lamports(&env.svm, &worker) > w_before);
}

// =================================================================================================
// On-chain `Ed448` operator identity + chunked `Ed448` fraud slashing (opcodes `22..=25`)
// =================================================================================================

mod ed448_slash_e2e {
    use super::*;
    use dreggference_sdk::ed448_slash::{
        comp_fault_digest, ed448_job_pda, fraud_digest, ix_finalize_ed448_fraud_slash,
        ix_finalize_node_id, ix_open_ed448_comp_fault_slash, ix_open_ed448_fraud_slash,
        ix_register_operator_node_id, ix_step_ed448, node_id_pda, pop_job_pda,
        register_node_id_args, signed_statement, slash_burn_sink_pda,
    };
    use dreggference_wire::dregg_id::ed448::Ed448SigningKey;
    use dreggference_wire::dregg_id::node::OperatorId;
    use dreggference_wire::dregg_id::slash::{FraudKind, FraudStatement};
    use dreggference_wire::dregg_id::x448::X448Secret;
    use dreggference_wire::ed448_slash::{
        blake3_1chunk_parts, build_droplet_freivalds_statement_and_witness,
        build_fountain_scrape_statement_and_witness, comp_fault,
        encode_droplet_signed_response_witness, job, job_state, purpose, shake256_32_parts,
        Ed448Job, OpenEd448CompFaultArgs, OpenEd448FraudArgs, OperatorNodeIdentity,
        AttestedCompFaultProof, MIN_CHALLENGER_SLASH_BOND,
    };

    /// Mainnet per-transaction compute ceiling; every transaction below requests exactly this.
    pub(super) const TX_CU_LIMIT: u32 = 1_400_000;
    /// Safety margin every measured transaction must stay under.
    const TX_CU_BUDGET: u64 = 1_350_000;

    pub(super) struct CuLog {
        label: &'static str,
        txs: Vec<u64>,
    }

    impl CuLog {
        pub(super) fn new(label: &'static str) -> Self {
            Self { label, txs: Vec::new() }
        }
        fn push(&mut self, cu: u64) {
            assert!(
                cu <= TX_CU_BUDGET,
                "{}: tx #{} used {cu} CU > {TX_CU_BUDGET}",
                self.label,
                self.txs.len()
            );
            self.txs.push(cu);
        }
        fn report(&self) {
            let max = self.txs.iter().copied().max().unwrap_or(0);
            let total: u64 = self.txs.iter().sum();
            println!(
                "CU[{}]: {} txs, max {max} CU/tx, total {total} CU, per-tx {:?}",
                self.label,
                self.txs.len(),
                self.txs
            );
        }
    }

    fn send(env: &mut TestEnv, ix: Instruction, payer: &Keypair) -> u64 {
        send_tx(
            &mut env.svm,
            &[ix_compute_unit_limit(TX_CU_LIMIT), ix],
            payer,
            &[payer],
        )
    }

    fn send_err(
        env: &mut TestEnv,
        ix: Instruction,
        payer: &Keypair,
    ) -> litesvm::types::FailedTransactionMetadata {
        send_tx_err(
            &mut env.svm,
            &[ix_compute_unit_limit(TX_CU_LIMIT), ix],
            payer,
            &[payer],
        )
    }

    fn job_header(env: &TestEnv, job_addr: &Address) -> Option<Ed448Job> {
        env.svm
            .get_account(job_addr)
            .filter(|a| !a.data.is_empty())
            .and_then(|a| Ed448Job::read_header(&a.data))
    }

    /// Crank `job_addr` until it leaves `RUNNING`; returns the final job state.
    fn crank(env: &mut TestEnv, job_addr: &Address, cranker: &Keypair, log: &mut CuLog) -> u8 {
        let pid = env.program_id;
        for _ in 0..64 {
            let h = job_header(env, job_addr).expect("job exists");
            if h.state != job_state::RUNNING {
                return h.state;
            }
            let cu = send(env, ix_step_ed448(&pid, &cranker.pubkey(), job_addr, None), cranker);
            log.push(cu);
        }
        panic!("job did not finish in 64 steps");
    }

    fn bond(env: &TestEnv, operator: &Address) -> OperatorBond {
        let pid = env.program_id;
        let acc = env
            .svm
            .get_account(&operator_bond_pda(&pid, operator).0)
            .unwrap();
        OperatorBond::unpack(&acc.data).unwrap()
    }

    fn node_identity(env: &TestEnv, operator: &Address) -> Option<OperatorNodeIdentity> {
        let pid = env.program_id;
        env.svm
            .get_account(&node_id_pda(&pid, operator).0)
            .filter(|a| !a.data.is_empty())
            .and_then(|a| OperatorNodeIdentity::unpack(&a.data))
    }

    pub(super) fn register(
        env: &mut TestEnv,
        op: &Keypair,
        signer: &Ed448SigningKey,
        claimed: &Ed448SigningKey,
        pq_root: [u8; 32],
        log: &mut CuLog,
    ) -> u8 {
        let pid = env.program_id;
        let x448 = X448Secret::from_bytes([0x44; 56]).public_key().0;
        // PoP signed by `signer` while claiming `claimed`'s public key.
        let mut args =
            register_node_id_args(&op.pubkey(), signer, x448, pq_root, super::mldsa44_pk_hash(signer.as_seed()));
        args.ed448_pk = claimed.verifying_key().0;
        env.pq_seeds.insert(op.pubkey(), *signer.as_seed());
        let cu = send(env, ix_register_operator_node_id(&pid, &op.pubkey(), &args), op);
        log.push(cu);
        let job_addr = pop_job_pda(&pid, &op.pubkey());
        let state = crank(env, &job_addr, op, log);
        let cu = send(env, ix_finalize_node_id(&pid, &op.pubkey(), &op.pubkey()), op);
        log.push(cu);
        assert!(env.svm.get_account(&job_addr).map_or(true, |a| a.data.is_empty()));
        state
    }

    struct Challenger {
        kp: Keypair,
        dregg: Address,
    }

    fn new_challenger(env: &mut TestEnv) -> Challenger {
        let kp = Keypair::new();
        env.svm.airdrop(&kp.pubkey(), 10_000_000_000).unwrap();
        let dregg = create_token_account(&mut env.svm, dregg_mint_address(), kp.pubkey(), 0);
        Challenger { kp, dregg }
    }

    /// Verify on chain the offender's `ML-DSA-44` attestation of each of `stmts`, signed with
    /// the key its registration pinned: `OPEN_ED448_FRAUD_SLASH` consumes one accepted job per
    /// statement of its proof. A statement whose job `ch` already holds is skipped.
    fn accept_stmt_pq(
        env: &mut TestEnv,
        ch: &Keypair,
        offender: &Address,
        stmts: &[[u8; FraudStatement::WIRE_LEN]],
    ) {
        let pid = env.program_id;
        let seed = env.pq_seeds[offender];
        for stmt in stmts {
            let digest = fraud_stmt_job_digest(stmt);
            let job_addr = mldsa_job_pda(&pid, &digest, &ch.pubkey());
            if env.svm.get_account(&job_addr).is_some_and(|a| !a.data.is_empty()) {
                continue;
            }
            let att = pq_attestation_kind(&seed, MldsaJobKind::FraudStatement, &digest);
            let (state, _) =
                prove_pq(&mut env.svm, &pid, ch, offender, MldsaJobKind::FraudStatement, &digest, &att);
            assert_eq!(state, mldsa_job_state::ACCEPTED);
        }
    }

    /// Open, crank and finalize one fraud proof; returns the final job state.
    fn prove(
        env: &mut TestEnv,
        ch: &Challenger,
        offender: &Address,
        args: &OpenEd448FraudArgs,
        log: &mut CuLog,
    ) -> u8 {
        let pid = env.program_id;
        let digest = fraud_digest(args).unwrap();
        accept_stmt_pq(env, &ch.kp, offender, &[args.stmt_a, args.stmt_b]);
        let cu = send(
            env,
            ix_open_ed448_fraud_slash(&pid, &ch.kp.pubkey(), offender, args),
            &ch.kp,
        );
        log.push(cu);
        assert_eq!(bond(env, offender).active_disputes, 1, "bond pinned while job open");
        let job_addr = ed448_job_pda(&pid, &digest, &ch.kp.pubkey()).0;
        let state = crank(env, &job_addr, &ch.kp, log);
        let treasury = env.treasury_dregg;
        let cu = send(
            env,
            ix_finalize_ed448_fraud_slash(
                &pid,
                &ch.kp.pubkey(),
                &ch.kp.pubkey(),
                offender,
                &digest,
                &ch.dregg,
                &treasury,
                &dregg_mint_address(),
            ),
            &ch.kp,
        );
        log.push(cu);
        assert!(env.svm.get_account(&job_addr).map_or(true, |a| a.data.is_empty()));
        assert_eq!(bond(env, offender).active_disputes, 0, "pin released");
        state
    }

    fn stmt(kind: FraudKind, accused: OperatorId, round: u64, digest_byte: u8) -> FraudStatement {
        FraudStatement {
            kind,
            epoch: 3,
            session_id: [0x5e; 32],
            round_or_step: round,
            accused_operator: accused,
            payload_digest: [digest_byte; 32],
        }
    }

    #[test]
    fn ed448_operator_identity_and_fraud_slashing_under_1_4m_cu_per_tx() {
        let mut env = setup_env();
        let pid = env.program_id;
        let op = env.operators[0].0.insecure_clone();
        let op_b = env.operators[1].0.insecure_clone();
        let sk = Ed448SigningKey::from_seed([0x11; 57]);
        let other_sk = Ed448SigningKey::from_seed([0x22; 57]);
        let pq_root = [0x7a; 32];
        let operator_id = OperatorId::derive(&sk.verifying_key(), &pq_root);

        // 1. Registration with a forged proof of possession (claims `sk`'s key, signed by another
        //    key) is rejected after cranking and the identity is cleared for a retry.
        let mut log = CuLog::new("register_forged_pop");
        let st = register(&mut env, &op_b, &other_sk, &sk, pq_root, &mut log);
        assert_eq!(st, job_state::REJECTED);
        assert!(node_identity(&env, &op_b.pubkey()).is_none());
        log.report();

        // 2. Honest registration: PoP verified on-chain across < 1.4M CU transactions.
        let mut log = CuLog::new("register_node_id");
        let st = register(&mut env, &op, &sk, &sk, pq_root, &mut log);
        assert_eq!(st, job_state::ACCEPTED);
        let id = node_identity(&env, &op.pubkey()).expect("identity");
        assert_eq!(id.verified, 1);
        assert_eq!(id.operator_id, operator_id.0);
        assert_eq!(id.ed448_pk, sk.verifying_key().0);
        log.report();
        // Re-registration is refused.
        let args = register_node_id_args(&op.pubkey(), &sk, [1; 56], pq_root, [7; 32]);
        let f = send_err(&mut env, ix_register_operator_node_id(&pid, &op.pubkey(), &args), &op);
        expect_custom(&f, DreggError::NodeIdentityInvalid);

        let cfg_slash = |total: u64| total * DEFAULT_SLASH_BPS as u64 / 10_000;
        let equivocation_kind = |kind: FraudKind, round: u64, da: u8, db: u8, ka: &Ed448SigningKey, kb: &Ed448SigningKey| {
            let (stmt_a, sig_a) = signed_statement(&stmt(kind, operator_id, round, da), ka);
            let (stmt_b, sig_b) = signed_statement(&stmt(kind, operator_id, round, db), kb);
            OpenEd448FraudArgs { stmt_a, sig_a, stmt_b, sig_b }
        };
        let equivocation = |round: u64, da: u8, db: u8, ka: &Ed448SigningKey, kb: &Ed448SigningKey| {
            equivocation_kind(FraudKind::CorruptStreamColumn, round, da, db, ka, kb)
        };

        // 2b. Stateless RPC & accusation FraudKinds (CorruptDropletStrip, CorruptQuorumShard,
        //     FalseAccusation) are rejected synchronously from EQUIVOCATION at OPEN!
        let ch_kind = new_challenger(&mut env);
        for forbidden_kind in [
            FraudKind::CorruptDropletStrip,
            FraudKind::CorruptQuorumShard,
            FraudKind::FalseAccusation,
        ] {
            let disallowed = equivocation_kind(forbidden_kind, 5, 0x11, 0x22, &sk, &sk);
            let f = send_err(
                &mut env,
                ix_open_ed448_fraud_slash(&pid, &ch_kind.kp.pubkey(), &op.pubkey(), &disallowed),
                &ch_kind.kp,
            );
            expect_custom(&f, DreggError::Ed448FraudInvalid);
        }
        assert_eq!(bond(&env, &op.pubkey()).active_disputes, 0);

        // 2c. M1: Non-canonical R (y >= p, unused bits, 4-torsion small-order) and non-canonical
        //     S >= L on sig_a OR sig_b are rejected synchronously at OPEN without pinning the bond!
        let valid_sample = equivocation(6, 0x31, 0x32, &sk, &sk);
        let mut bad_s = valid_sample.sig_a;
        bad_s[57..114].fill(0xFF);
        let mut bad_r_ge_p = valid_sample.sig_a;
        bad_r_ge_p[..56].fill(0xFF);
        bad_r_ge_p[56] = 0x00;
        let mut bad_r_highbits = valid_sample.sig_a;
        bad_r_highbits[56] = 0x40;
        let mut bad_r_torsion = valid_sample.sig_a;
        bad_r_torsion[..57].fill(0x00);
        bad_r_torsion[0] = 0x01; // identity point (order 1, 4-torsion)
        for bad_sig in [bad_s, bad_r_ge_p, bad_r_highbits, bad_r_torsion] {
            let mut bad_a = valid_sample;
            bad_a.sig_a = bad_sig;
            let f = send_err(
                &mut env,
                ix_open_ed448_fraud_slash(&pid, &ch_kind.kp.pubkey(), &op.pubkey(), &bad_a),
                &ch_kind.kp,
            );
            expect_custom(&f, DreggError::Ed448FraudInvalid);

            let mut bad_b = valid_sample;
            bad_b.sig_b = bad_sig;
            let f = send_err(
                &mut env,
                ix_open_ed448_fraud_slash(&pid, &ch_kind.kp.pubkey(), &op.pubkey(), &bad_b),
                &ch_kind.kp,
            );
            expect_custom(&f, DreggError::Ed448FraudInvalid);
        }
        assert_eq!(bond(&env, &op.pubkey()).active_disputes, 0);

        // 2d. M1: Challenger without MIN_CHALLENGER_SLASH_BOND lamports cannot open a slash job.
        let broke = Keypair::new();
        env.svm.airdrop(&broke.pubkey(), MIN_CHALLENGER_SLASH_BOND / 2).unwrap();
        let _broke_err = send_err(
            &mut env,
            ix_open_ed448_fraud_slash(&pid, &broke.pubkey(), &op.pubkey(), &valid_sample),
            &broke,
        );
        assert_eq!(bond(&env, &op.pubkey()).active_disputes, 0);

        // 2e. M1: Offender cannot self-challenge its own fraud proof (`OffenderCannotSelfChallenge`).
        let self_err = send_err(
            &mut env,
            ix_open_ed448_fraud_slash(&pid, &op.pubkey(), &op.pubkey(), &valid_sample),
            &op,
        );
        expect_custom(&self_err, DreggError::OffenderCannotSelfChallenge);
        assert_eq!(bond(&env, &op.pubkey()).active_disputes, 0);

        // 2f. Post-quantum gate. A proof whose two `Ed448` signatures are the operator's own opens
        //     no job until the operator's pinned `ML-DSA-44` key attested BOTH statements as fraud
        //     statements: with no job, with only the first statement attested, with the second
        //     attested as a stream receipt, and with a stream-receipt signature staged in a
        //     fraud-statement job, OPEN fails and the bond is never pinned.
        let ch_pq = new_challenger(&mut env);
        let gated = equivocation(16, 0xc1, 0xc2, &sk, &sk);
        let open_gated = |env: &mut TestEnv| {
            send_err(env, ix_open_ed448_fraud_slash(&pid, &ch_pq.kp.pubkey(), &op.pubkey(), &gated), &ch_pq.kp)
        };
        let _no_job = open_gated(&mut env);
        assert_eq!(bond(&env, &op.pubkey()).active_disputes, 0);
        accept_stmt_pq(&mut env, &ch_pq.kp, &op.pubkey(), &[gated.stmt_a]);
        let _one_job = open_gated(&mut env);
        assert_eq!(bond(&env, &op.pubkey()).active_disputes, 0);
        let pq_seed = env.pq_seeds[&op.pubkey()];
        let d_b = fraud_stmt_job_digest(&gated.stmt_b);
        let receipt_att = pq_attestation(&pq_seed, &d_b);
        let (st, _) = prove_receipt_pq(&mut env.svm, &pid, &ch_pq.kp, &op.pubkey(), &d_b, &receipt_att);
        assert_eq!(st, mldsa_job_state::ACCEPTED);
        expect_custom(&open_gated(&mut env), DreggError::MldsaJobInvalid);
        send(&mut env, ix_close_mldsa_receipt_job(&pid, &ch_pq.kp.pubkey(), &d_b), &ch_pq.kp);
        let (st, _) = prove_pq(
            &mut env.svm,
            &pid,
            &ch_pq.kp,
            &op.pubkey(),
            MldsaJobKind::FraudStatement,
            &d_b,
            &receipt_att,
        );
        assert_eq!(st, mldsa_job_state::REJECTED);
        expect_custom(&open_gated(&mut env), DreggError::MldsaJobInvalid);
        send(&mut env, ix_close_mldsa_receipt_job(&pid, &ch_pq.kp.pubkey(), &d_b), &ch_pq.kp);
        assert_eq!(bond(&env, &op.pubkey()).active_disputes, 0);

        // 3. Dual-signature equivocation: two conflicting operator-signed statements for one slot
        //    -> real $DREGG slash with 10% finder / 90% treasury split, and challenger bond returned.
        let ch = new_challenger(&mut env);
        let equiv = equivocation(7, 0xe1, 0xe2, &sk, &sk);
        let before = bond(&env, &op.pubkey());
        let op_lamports_before = env.svm.get_account(&op.pubkey()).unwrap().lamports;
        let treasury_before = token_balance(&env.svm, &env.treasury_dregg);
        let mut log = CuLog::new("equivocation_fraud_slash");
        assert_eq!(prove(&mut env, &ch, &op.pubkey(), &equiv, &mut log), job_state::ACCEPTED);
        log.report();
        assert_eq!(
            env.svm.get_account(&op.pubkey()).unwrap().lamports,
            op_lamports_before,
            "offender receives 0 bond forfeiture when fraud is ACCEPTED"
        );
        let after = bond(&env, &op.pubkey());
        let slashed = cfg_slash(before.bonded_amount + before.unbonding_amount);
        let expected_finder = slashed * ED448_FRAUD_FINDER_BPS as u64 / 10_000;
        assert!(slashed > 0);
        assert_eq!(after.slashed_count, before.slashed_count + 1);
        assert_eq!(after.total_slashed, before.total_slashed + slashed);
        assert_eq!(after.bonded_amount, before.bonded_amount - slashed);
        assert_eq!(token_balance(&env.svm, &ch.dregg), expected_finder);
        assert_eq!(
            token_balance(&env.svm, &env.treasury_dregg),
            treasury_before + (slashed - expected_finder)
        );
        let digest = fraud_digest(&equiv).unwrap();
        assert!(env
            .svm
            .get_account(&opslash_pda(&pid, &op.pubkey(), &digest))
            .is_some_and(|a| a.data.len() == 16));

        // 4. Replays of the slot are refused at OPEN: the same pair, the pair swapped, and a
        //    different conflicting pair for the same slot.
        let ch2 = new_challenger(&mut env);
        let swapped = OpenEd448FraudArgs {
            stmt_a: equiv.stmt_b,
            sig_a: equiv.sig_b,
            stmt_b: equiv.stmt_a,
            sig_b: equiv.sig_a,
        };
        for replay in [equiv, swapped, equivocation(7, 0xe1, 0xe3, &sk, &sk)] {
            let f = send_err(
                &mut env,
                ix_open_ed448_fraud_slash(&pid, &ch2.kp.pubkey(), &op.pubkey(), &replay),
                &ch2.kp,
            );
            expect_custom(&f, DreggError::ReceiptAlreadySlashed);
        }

        // 5. Forged signatures (first, or only the second, not by the operator's key): cranked
        //    to REJECTED, finalize burns MIN_CHALLENGER_SLASH_BOND to `slash_burn_sink_pda`,
        //    sends 0 lamports to the accused operator, does not slash $DREGG, and releases the pin.
        let burn_sink = slash_burn_sink_pda(&pid).0;
        for (label, forged) in [
            ("equivocation_first_sig_forged", equivocation(8, 0xf1, 0xf2, &other_sk, &sk)),
            ("equivocation_second_sig_forged", equivocation(9, 0xf1, 0xf2, &sk, &other_sk)),
        ] {
            let before = bond(&env, &op.pubkey());
            let op_lamports_before = env.svm.get_account(&op.pubkey()).unwrap().lamports;
            let burn_lamports_before = env.svm.get_account(&burn_sink).map_or(0, |a| a.lamports);
            let ch_lamports_before = env.svm.get_account(&ch2.kp.pubkey()).unwrap().lamports;
            let mut log = CuLog::new(label);
            assert_eq!(prove(&mut env, &ch2, &op.pubkey(), &forged, &mut log), job_state::REJECTED);
            log.report();
            let after = bond(&env, &op.pubkey());
            assert_eq!(after.bonded_amount, before.bonded_amount);
            assert_eq!(after.slashed_count, before.slashed_count);
            assert_eq!(token_balance(&env.svm, &ch2.dregg), 0);
            assert_eq!(
                env.svm.get_account(&op.pubkey()).unwrap().lamports,
                op_lamports_before,
                "REJECTED grief sends 0 lamports to accused operator"
            );
            assert_eq!(
                env.svm.get_account(&burn_sink).unwrap().lamports,
                burn_lamports_before + MIN_CHALLENGER_SLASH_BOND,
                "REJECTED grief must burn MIN_CHALLENGER_SLASH_BOND to slash_burn_sink"
            );
            assert!(
                env.svm.get_account(&ch2.kp.pubkey()).unwrap().lamports
                    <= ch_lamports_before - MIN_CHALLENGER_SLASH_BOND,
                "griefer loses at least MIN_CHALLENGER_SLASH_BOND"
            );
            let fd = fraud_digest(&forged).unwrap();
            assert!(env
                .svm
                .get_account(&opslash_pda(&pid, &op.pubkey(), &fd))
                .map_or(true, |a| a.data.is_empty()));
        }

        // 5b. Closing a REJECTED job leaves the slot unslashed so a legitimate proof on the exact
        //     same slot (`round = 8`, identical `fraud_digest`) can verify and slash with the
        //     10% finder / 90% treasury split!
        let honest_after_forged = equivocation(8, 0xf1, 0xf2, &sk, &sk);
        let ch_retry = new_challenger(&mut env);
        let before_retry = bond(&env, &op.pubkey());
        let treasury_before_retry = token_balance(&env.svm, &env.treasury_dregg);
        let mut retry_log = CuLog::new("equivocation_after_rejected_slot_freed");
        assert_eq!(
            prove(&mut env, &ch_retry, &op.pubkey(), &honest_after_forged, &mut retry_log),
            job_state::ACCEPTED
        );
        retry_log.report();
        let slashed_retry = cfg_slash(before_retry.bonded_amount + before_retry.unbonding_amount);
        let finder_retry = slashed_retry * ED448_FRAUD_FINDER_BPS as u64 / 10_000;
        assert_eq!(token_balance(&env.svm, &ch_retry.dregg), finder_retry);
        assert_eq!(
            token_balance(&env.svm, &env.treasury_dregg),
            treasury_before_retry + (slashed_retry - finder_retry)
        );

        // 6. Structurally invalid proofs are refused at OPEN: statements about another
        //    OperatorId, identical digests (no conflict), and mismatched slots.
        let mut other_op = equivocation(10, 0xa1, 0xa2, &sk, &sk);
        let mut s_other = stmt(FraudKind::CorruptStreamColumn, OperatorId([9; 32]), 10, 0xa1);
        other_op.stmt_a = s_other.to_bytes();
        other_op.sig_a = s_other.sign(&sk).0;
        s_other.payload_digest = [0xa2; 32];
        other_op.stmt_b = s_other.to_bytes();
        other_op.sig_b = s_other.sign(&sk).0;
        let same_digest = equivocation(11, 0xb1, 0xb1, &sk, &sk);
        let mut mismatched = equivocation(12, 0xc1, 0xc2, &sk, &sk);
        let (sb, gb) = signed_statement(&stmt(FraudKind::CorruptStreamColumn, operator_id, 13, 0xc2), &sk);
        mismatched.stmt_b = sb;
        mismatched.sig_b = gb;
        for bad in [other_op, same_digest, mismatched] {
            let f = send_err(
                &mut env,
                ix_open_ed448_fraud_slash(&pid, &ch2.kp.pubkey(), &op.pubkey(), &bad),
                &ch2.kp,
            );
            expect_custom(&f, DreggError::Ed448FraudInvalid);
        }

        // 7. FINALIZE of a running job, duplicate OPEN by the SAME challenger, and an over-budget
        //    STEP are refused; the bond stays pinned while the job is open.
        let pending = equivocation(14, 0x91, 0x92, &sk, &sk);
        let pd = fraud_digest(&pending).unwrap();
        accept_stmt_pq(&mut env, &ch2.kp, &op.pubkey(), &[pending.stmt_a, pending.stmt_b]);
        send(
            &mut env,
            ix_open_ed448_fraud_slash(&pid, &ch2.kp.pubkey(), &op.pubkey(), &pending),
            &ch2.kp,
        );
        let treasury = env.treasury_dregg;
        let f = send_err(
            &mut env,
            ix_finalize_ed448_fraud_slash(
                &pid,
                &ch2.kp.pubkey(),
                &ch2.kp.pubkey(),
                &op.pubkey(),
                &pd,
                &ch2.dregg,
                &treasury,
                &dregg_mint_address(),
            ),
            &ch2.kp,
        );
        expect_custom(&f, DreggError::Ed448VerifyPending);
        // Same challenger opening a duplicate job on the same digest IS rejected (`AlreadyInitialized`).
        let dup_err = send_err(
            &mut env,
            ix_open_ed448_fraud_slash(&pid, &ch2.kp.pubkey(), &op.pubkey(), &pending),
            &ch2.kp,
        );
        expect_custom(&dup_err, DreggError::AlreadyInitialized);
        let job_addr = ed448_job_pda(&pid, &pd, &ch2.kp.pubkey()).0;
        let data = env.svm.get_account(&job_addr).unwrap().data;
        assert_eq!(data.len(), job::LEN);
        assert_eq!(data[job::STATE], job_state::RUNNING);
        let f = send_err(
            &mut env,
            ix_step_ed448(&pid, &ch2.kp.pubkey(), &job_addr, Some(65)),
            &ch2.kp,
        );
        expect_custom(&f, DreggError::InvalidInstruction);
        // While the job is open the operator cannot withdraw (bond pinned).
        assert_eq!(bond(&env, &op.pubkey()).active_disputes, 1);

        // 7b. Anti-slot-squatting invariant (`[SEED_ED448_JOB, digest, owner]` + burn sink):
        //     1) Sybil opens a forged/garbage job on `(op, squat_digest)`.
        //     2) Honest challenger IMMEDIATELY opens a valid job on the exact same
        //        `(op, squat_digest)` in parallel (succeeds!), cranks and finalizes to ACCEPTED,
        //        and slashes `op`.
        //     3) Cranking and finalizing the sybil's garbage job resolves to REJECTED, releases
        //        `active_disputes`, burns `MIN_CHALLENGER_SLASH_BOND` to `slash_burn_sink_pda`,
        //        and sends 0 lamports to `op` (strictly negative EV for sybil).
        let sybil_racer = new_challenger(&mut env);
        let honest_challenger = new_challenger(&mut env);
        let sybil_garbage = equivocation(15, 0xd1, 0xd2, &other_sk, &other_sk);
        let honest_valid = equivocation(15, 0xd1, 0xd2, &sk, &sk);
        let squat_digest = fraud_digest(&honest_valid).unwrap();
        assert_eq!(fraud_digest(&sybil_garbage).unwrap(), squat_digest);
        // Both racers hold the operator's `ML-DSA-44` attestation of the two statements; only the
        // `Ed448` signatures of the sybil's proof are garbage. Record `sybil_lamports_before` prior
        // to staging the two `ML-DSA-44` job PDAs (whose rent `OPEN_ED448_FRAUD_SLASH` refunds on consume).
        let sybil_lamports_before = env.svm.get_account(&sybil_racer.kp.pubkey()).unwrap().lamports;
        accept_stmt_pq(&mut env, &sybil_racer.kp, &op.pubkey(), &[sybil_garbage.stmt_a, sybil_garbage.stmt_b]);
        accept_stmt_pq(&mut env, &honest_challenger.kp, &op.pubkey(), &[honest_valid.stmt_a, honest_valid.stmt_b]);

        send(
            &mut env,
            ix_open_ed448_fraud_slash(&pid, &sybil_racer.kp.pubkey(), &op.pubkey(), &sybil_garbage),
            &sybil_racer.kp,
        );
        assert_eq!(bond(&env, &op.pubkey()).active_disputes, 2);

        let before_squat_slash = bond(&env, &op.pubkey());
        let treasury_before_squat = token_balance(&env.svm, &env.treasury_dregg);
        send(
            &mut env,
            ix_open_ed448_fraud_slash(
                &pid,
                &honest_challenger.kp.pubkey(),
                &op.pubkey(),
                &honest_valid,
            ),
            &honest_challenger.kp,
        );
        assert_eq!(bond(&env, &op.pubkey()).active_disputes, 3);

        let honest_job_addr = ed448_job_pda(&pid, &squat_digest, &honest_challenger.kp.pubkey()).0;
        let sybil_job_addr = ed448_job_pda(&pid, &squat_digest, &sybil_racer.kp.pubkey()).0;
        assert_ne!(honest_job_addr, sybil_job_addr);

        let mut honest_log = CuLog::new("anti_squat_honest_parallel_slash");
        assert_eq!(
            crank(&mut env, &honest_job_addr, &honest_challenger.kp, &mut honest_log),
            job_state::ACCEPTED
        );
        let cu = send(
            &mut env,
            ix_finalize_ed448_fraud_slash(
                &pid,
                &honest_challenger.kp.pubkey(),
                &honest_challenger.kp.pubkey(),
                &op.pubkey(),
                &squat_digest,
                &honest_challenger.dregg,
                &treasury,
                &dregg_mint_address(),
            ),
            &honest_challenger.kp,
        );
        honest_log.push(cu);
        honest_log.report();
        assert!(env.svm.get_account(&honest_job_addr).map_or(true, |a| a.data.is_empty()));
        assert_eq!(bond(&env, &op.pubkey()).active_disputes, 2);
        let slashed_squat =
            cfg_slash(before_squat_slash.bonded_amount + before_squat_slash.unbonding_amount);
        let finder_squat = slashed_squat * ED448_FRAUD_FINDER_BPS as u64 / 10_000;
        assert!(slashed_squat > 0);
        assert_eq!(
            bond(&env, &op.pubkey()).bonded_amount,
            before_squat_slash.bonded_amount - slashed_squat
        );
        assert_eq!(token_balance(&env.svm, &honest_challenger.dregg), finder_squat);
        assert_eq!(
            token_balance(&env.svm, &env.treasury_dregg),
            treasury_before_squat + (slashed_squat - finder_squat)
        );

        let burn_before_sybil = env.svm.get_account(&burn_sink).map_or(0, |a| a.lamports);
        let op_lamports_before_sybil = env.svm.get_account(&op.pubkey()).unwrap().lamports;
        let op_bond_after_honest = bond(&env, &op.pubkey());
        let mut sybil_log = CuLog::new("anti_squat_sybil_garbage_rejected_and_burned");
        assert_eq!(
            crank(&mut env, &sybil_job_addr, &honest_challenger.kp, &mut sybil_log),
            job_state::REJECTED
        );
        let cu = send(
            &mut env,
            ix_finalize_ed448_fraud_slash(
                &pid,
                &honest_challenger.kp.pubkey(),
                &sybil_racer.kp.pubkey(),
                &op.pubkey(),
                &squat_digest,
                &sybil_racer.dregg,
                &treasury,
                &dregg_mint_address(),
            ),
            &honest_challenger.kp,
        );
        sybil_log.push(cu);
        sybil_log.report();
        assert!(env.svm.get_account(&sybil_job_addr).map_or(true, |a| a.data.is_empty()));
        assert_eq!(bond(&env, &op.pubkey()).active_disputes, 1);
        assert_eq!(
            bond(&env, &op.pubkey()).bonded_amount,
            op_bond_after_honest.bonded_amount,
            "sybil garbage job must not double-slash operator"
        );
        assert_eq!(token_balance(&env.svm, &sybil_racer.dregg), 0);
        assert_eq!(
            env.svm.get_account(&op.pubkey()).unwrap().lamports,
            op_lamports_before_sybil,
            "REJECTED sybil job sends 0 lamports to accused operator"
        );
        assert_eq!(
            env.svm.get_account(&burn_sink).unwrap().lamports,
            burn_before_sybil + MIN_CHALLENGER_SLASH_BOND,
            "REJECTED sybil job burns MIN_CHALLENGER_SLASH_BOND to slash_burn_sink"
        );
        assert!(
            env.svm.get_account(&sybil_racer.kp.pubkey()).unwrap().lamports
                <= sybil_lamports_before - MIN_CHALLENGER_SLASH_BOND,
            "sybil loses at least MIN_CHALLENGER_SLASH_BOND"
        );
    }

    fn prove_comp_fault(
        env: &mut TestEnv,
        ch: &Challenger,
        offender: &Address,
        args: &OpenEd448CompFaultArgs,
        log: &mut CuLog,
    ) -> u8 {
        prove_comp_fault_with_pq(env, ch, offender, args, None, log)
    }

    fn prove_attested_comp_fault(
        env: &mut TestEnv,
        ch: &Challenger,
        offender: &Address,
        proof: &AttestedCompFaultProof,
        log: &mut CuLog,
    ) -> u8 {
        let args = proof.open_args();
        prove_comp_fault_with_pq(env, ch, offender, &args, Some(&proof.pq), log)
    }

    fn prove_comp_fault_with_pq(
        env: &mut TestEnv,
        ch: &Challenger,
        offender: &Address,
        args: &OpenEd448CompFaultArgs,
        producer_pq: Option<&PqAttestation>,
        log: &mut CuLog,
    ) -> u8 {
        let pid = env.program_id;
        let digest = comp_fault_digest(args).unwrap();
        if let Some(att) = producer_pq {
            let stmt_digest = fraud_stmt_job_digest(&args.stmt);
            let (state, _) = prove_pq(
                &mut env.svm,
                &pid,
                &ch.kp,
                offender,
                MldsaJobKind::FraudStatement,
                &stmt_digest,
                att,
            );
            assert_eq!(state, mldsa_job_state::ACCEPTED);
        } else {
            accept_stmt_pq(env, &ch.kp, offender, &[args.stmt]);
        }
        let open_ix = ix_open_ed448_comp_fault_slash(&pid, &ch.kp.pubkey(), offender, args)
            .expect("valid comp fault args");
        let cu = send(env, open_ix, &ch.kp);
        log.push(cu);
        assert_eq!(bond(env, offender).active_disputes, 1, "bond pinned while job open");
        let job_addr = ed448_job_pda(&pid, &digest, &ch.kp.pubkey()).0;
        let h = job_header(env, &job_addr).expect("comp fault job created");
        assert_eq!(h.purpose, purpose::COMPUTATIONAL_FAULT);
        let state = crank(env, &job_addr, &ch.kp, log);
        let treasury = env.treasury_dregg;
        let cu = send(
            env,
            ix_finalize_ed448_fraud_slash(
                &pid,
                &ch.kp.pubkey(),
                &ch.kp.pubkey(),
                offender,
                &digest,
                &ch.dregg,
                &treasury,
                &dregg_mint_address(),
            ),
            &ch.kp,
        );
        log.push(cu);
        assert!(env.svm.get_account(&job_addr).map_or(true, |a| a.data.is_empty()));
        assert_eq!(bond(env, offender).active_disputes, 0, "pin released");
        state
    }

    #[test]
    fn ed448_single_lie_computational_fault_slashes_and_never_frames_honest_operator() {
        let mut env = setup_env();
        let pid = env.program_id;
        let liar_op = env.operators[0].0.insecure_clone();
        let honest_op = env.operators[1].0.insecure_clone();

        let liar_sk = Ed448SigningKey::from_seed([0x31; 57]);
        let honest_sk = Ed448SigningKey::from_seed([0x42; 57]);
        let forged_sk = Ed448SigningKey::from_seed([0x53; 57]);
        let pq_root = [0x6c; 32];
        let liar_id = OperatorId::derive(&liar_sk.verifying_key(), &pq_root);
        let honest_id = OperatorId::derive(&honest_sk.verifying_key(), &pq_root);

        let mut reg_log = CuLog::new("comp_fault_register_ops");
        assert_eq!(
            register(&mut env, &liar_op, &liar_sk, &liar_sk, pq_root, &mut reg_log),
            job_state::ACCEPTED
        );
        assert_eq!(
            register(&mut env, &honest_op, &honest_sk, &honest_sk, pq_root, &mut reg_log),
            job_state::ACCEPTED
        );
        reg_log.report();

        let cfg_slash = |total: u64| total * DEFAULT_SLASH_BPS as u64 / 10_000;

        // -------------------------------------------------------------------------------------
        // A. CorruptDropletStrip Variant 1 (`DROPLET_FREIVALDS` M31 Fiat-Shamir Freivalds):
        //    1) Honest operator's signed statement + ANY manipulated witness -> REJECTED (0 slash)
        //    2) Lying operator's single corrupt strip -> ACCEPTED & slashes real $DREGG!
        // -------------------------------------------------------------------------------------
        let y_strip: Vec<u32> = (0..32u32).map(|i| (i * 100_003 + 17) % comp_fault::M31).collect();
        let (honest_f_stmt, honest_f_wit, honest_eval) =
            build_droplet_freivalds_statement_and_witness(
                5, [0xA1; 32], 12, honest_id, [0xB2; 32], &y_strip, None,
            )
            .unwrap();
        let (honest_f_bytes, honest_f_sig) = signed_statement(&honest_f_stmt, &honest_sk);
        let honest_before = bond(&env, &honest_op.pubkey());

        let ch_frame = new_challenger(&mut env);
        // Unmodified witness against honest statement -> rejected at OPEN.
        let mut tampered_wit = honest_f_wit.clone();
        for flip_pos in [None, Some(9usize), Some(41), Some(45), Some(49), Some(honest_f_wit.len() - 1)] {
            if let Some(p) = flip_pos {
                tampered_wit[p] ^= 1;
            }
            let attempt = OpenEd448CompFaultArgs {
                stmt: honest_f_bytes,
                sig: honest_f_sig,
                witness: tampered_wit.clone(),
            };
            let ix = ix_open_ed448_comp_fault_slash(&pid, &ch_frame.kp.pubkey(), &honest_op.pubkey(), &attempt)
                .unwrap();
            let err = send_err(&mut env, ix, &ch_frame.kp);
            expect_custom(&err, DreggError::Ed448FraudInvalid);
            if let Some(p) = flip_pos {
                tampered_wit[p] ^= 1;
            }
        }
        assert_eq!(bond(&env, &honest_op.pubkey()), honest_before, "0 $DREGG slashed on honest operator");
        assert_eq!(token_balance(&env.svm, &ch_frame.dregg), 0);

        // Now lying operator signs 1 corrupt Freivalds strip commitment (never equivocated!).
        let corrupt_eval = (honest_eval + 1) % comp_fault::M31;
        let (liar_f_stmt, liar_f_wit, _) = build_droplet_freivalds_statement_and_witness(
            5, [0xA1; 32], 12, liar_id, [0xB2; 32], &y_strip, Some(corrupt_eval),
        )
        .unwrap();
        let (liar_f_bytes, liar_f_sig) = signed_statement(&liar_f_stmt, &liar_sk);
        let liar_f_args = OpenEd448CompFaultArgs {
            stmt: liar_f_bytes,
            sig: liar_f_sig,
            witness: liar_f_wit,
        };
        // M1: Offender cannot self-challenge its own computational fault either!
        let self_comp_err = send_err(
            &mut env,
            ix_open_ed448_comp_fault_slash(&pid, &liar_op.pubkey(), &liar_op.pubkey(), &liar_f_args)
                .unwrap(),
            &liar_op,
        );
        expect_custom(&self_comp_err, DreggError::OffenderCannotSelfChallenge);
        let ch1 = new_challenger(&mut env);
        let before1 = bond(&env, &liar_op.pubkey());
        let treas_before1 = token_balance(&env.svm, &env.treasury_dregg);
        let mut log1 = CuLog::new("comp_fault_droplet_freivalds_slash");
        assert_eq!(
            prove_comp_fault(&mut env, &ch1, &liar_op.pubkey(), &liar_f_args, &mut log1),
            job_state::ACCEPTED
        );
        log1.report();
        let slashed1 = cfg_slash(before1.bonded_amount + before1.unbonding_amount);
        let finder1 = slashed1 * ED448_FRAUD_FINDER_BPS as u64 / 10_000;
        assert!(slashed1 > 0);
        let after1 = bond(&env, &liar_op.pubkey());
        assert_eq!(after1.bonded_amount, before1.bonded_amount - slashed1);
        assert_eq!(after1.slashed_count, before1.slashed_count + 1);
        assert_eq!(token_balance(&env.svm, &ch1.dregg), finder1);
        assert_eq!(
            token_balance(&env.svm, &env.treasury_dregg),
            treas_before1 + (slashed1 - finder1)
        );
        let d1 = comp_fault_digest(&liar_f_args).unwrap();
        let marker1 = env.svm.get_account(&opslash_pda(&pid, &liar_op.pubkey(), &d1)).unwrap();
        assert_eq!(marker1.data[8], purpose::COMPUTATIONAL_FAULT);

        // -------------------------------------------------------------------------------------
        // B. CorruptDropletStrip Variant 2 (`DROPLET_SIGNED_RESPONSE` exact `dragons-breath`
        //    SignedResponse / SlashCert SHAKE256 + BLAKE3 commitment):
        //    1) Honest SignedResponse rejected for every cell & witness mutation.
        //    2) Corrupt SignedResponse slashes $DREGG and blocks multi-column replay!
        // -------------------------------------------------------------------------------------
        let (rows, k, cols) = (2usize, 8usize, 4usize);
        let query: Vec<u32> = (0..rows * k).map(|i| (i as u32 * 13 + 3) % comp_fault::M31).collect();
        let strip: Vec<u32> = (0..k * cols).map(|i| (i as u32 * 29 + 7) % comp_fault::M31).collect();
        let mut honest_vals = vec![0u32; rows * cols];
        for r in 0..rows {
            for c in 0..cols {
                let mut acc = 0u64;
                for t in 0..k {
                    acc += (query[r * k + t] as u64) * (strip[t * cols + c] as u64);
                }
                honest_vals[r * cols + c] = (acc % (comp_fault::M31 as u64)) as u32;
            }
        }
        let worker_nonce = [0x5a; 32];
        let mk_signed_resp_stmt = |task: u32, qid: u64, nonce: &[u8; 32], op_id: OperatorId, vals: &[u32]| -> FraudStatement {
            let mut q_le = Vec::with_capacity(query.len() * 4);
            query.iter().for_each(|v| q_le.extend_from_slice(&v.to_le_bytes()));
            let mut s_le = Vec::with_capacity(strip.len() * 4);
            strip.iter().for_each(|v| s_le.extend_from_slice(&v.to_le_bytes()));
            let mut v_le = Vec::with_capacity(vals.len() * 4);
            vals.iter().for_each(|v| v_le.extend_from_slice(&v.to_le_bytes()));
            let ctx = shake256_32_parts(&[
                b"dragons-breath/column-fountain/context/v1",
                &qid.to_le_bytes(),
                &(rows as u64).to_le_bytes(),
                &(k as u64).to_le_bytes(),
                &q_le,
            ]);
            let s_dig = blake3_1chunk_parts(&[
                b"dragons-breath/column-fountain/strip/v1",
                &(k as u64).to_le_bytes(),
                &(cols as u64).to_le_bytes(),
                &s_le,
            ])
            .unwrap();
            let sid = blake3_1chunk_parts(&[
                b"dragons-breath/column-fountain/session/v1",
                &ctx,
                &s_dig,
                nonce,
            ])
            .unwrap();
            let p_dig = blake3_1chunk_parts(&[
                b"dragons-breath/column-fountain/response/v3",
                &task.to_le_bytes(),
                &ctx,
                &s_dig,
                &(rows as u32).to_le_bytes(),
                &(cols as u32).to_le_bytes(),
                &v_le,
            ])
            .unwrap();
            FraudStatement {
                kind: FraudKind::CorruptDropletStrip,
                epoch: 5,
                session_id: sid,
                round_or_step: task as u64,
                accused_operator: op_id,
                payload_digest: p_dig,
            }
        };

        let honest_sr_stmt = mk_signed_resp_stmt(3, 99, &worker_nonce, honest_id, &honest_vals);
        let (honest_sr_bytes, honest_sr_sig) = signed_statement(&honest_sr_stmt, &honest_sk);
        for flat in 0..(rows * cols) as u32 {
            let wit = encode_droplet_signed_response_witness(
                99, &worker_nonce, rows as u16, k as u16, cols as u16, flat, &query, &strip, &honest_vals,
            )
            .unwrap();
            let mut fake_vals = honest_vals.clone();
            fake_vals[flat as usize] ^= 1;
            let wit_fake = encode_droplet_signed_response_witness(
                99, &worker_nonce, rows as u16, k as u16, cols as u16, flat, &query, &strip, &fake_vals,
            )
            .unwrap();
            for candidate_wit in [wit, wit_fake] {
                let attempt = OpenEd448CompFaultArgs {
                    stmt: honest_sr_bytes,
                    sig: honest_sr_sig,
                    witness: candidate_wit,
                };
                let ix = ix_open_ed448_comp_fault_slash(
                    &pid, &ch_frame.kp.pubkey(), &honest_op.pubkey(), &attempt,
                )
                .unwrap();
                let err = send_err(&mut env, ix, &ch_frame.kp);
                expect_custom(&err, DreggError::Ed448FraudInvalid);
            }
        }
        assert_eq!(bond(&env, &honest_op.pubkey()), honest_before);

        // Lying SignedResponse with two corrupted cells (flat=2 and flat=5): slashes once,
        // and replay at flat=5 is rejected with ReceiptAlreadySlashed!
        let mut corrupt_vals = honest_vals.clone();
        corrupt_vals[2] = (corrupt_vals[2] + 1) % comp_fault::M31;
        corrupt_vals[5] = (corrupt_vals[5] + 2) % comp_fault::M31;
        let liar_sr_stmt = mk_signed_resp_stmt(4, 99, &worker_nonce, liar_id, &corrupt_vals);
        let (liar_sr_bytes, liar_sr_sig) = signed_statement(&liar_sr_stmt, &liar_sk);
        let liar_sr_args = OpenEd448CompFaultArgs {
            stmt: liar_sr_bytes,
            sig: liar_sr_sig,
            witness: encode_droplet_signed_response_witness(
                99, &worker_nonce, rows as u16, k as u16, cols as u16, 2, &query, &strip, &corrupt_vals,
            )
            .unwrap(),
        };
        let ch2 = new_challenger(&mut env);
        let before2 = bond(&env, &liar_op.pubkey());
        let mut log2 = CuLog::new("comp_fault_droplet_signed_response_slash");
        assert_eq!(
            prove_comp_fault(&mut env, &ch2, &liar_op.pubkey(), &liar_sr_args, &mut log2),
            job_state::ACCEPTED
        );
        log2.report();
        assert!(bond(&env, &liar_op.pubkey()).bonded_amount < before2.bonded_amount);

        let replay_other_col = OpenEd448CompFaultArgs {
            stmt: liar_sr_bytes,
            sig: liar_sr_sig,
            witness: encode_droplet_signed_response_witness(
                99, &worker_nonce, rows as u16, k as u16, cols as u16, 5, &query, &strip, &corrupt_vals,
            )
            .unwrap(),
        };
        let replay_err = send_err(
            &mut env,
            ix_open_ed448_comp_fault_slash(&pid, &ch2.kp.pubkey(), &liar_op.pubkey(), &replay_other_col)
                .unwrap(),
            &ch2.kp,
        );
        expect_custom(&replay_err, DreggError::ReceiptAlreadySlashed);

        // -------------------------------------------------------------------------------------
        // C. OffCodewordShare / ForgedKingRoot Variant 3 (`FOUNTAIN_SCRAPE_PARITY` M61 SCRAPE
        //    dual-parity over Merkle-authenticated d+2 evaluation points, depth = 3):
        //    1) Honest degree-2 M61 codeword rejected under all witness/degree manipulations.
        //    2) Off-codeword M61 commitment slashes $DREGG and blocks subset replay!
        //    3) Forged Ed448 signature over faulty statement cranks to REJECTED (0 slash)!
        // -------------------------------------------------------------------------------------
        let m61 = comp_fault::M61;
        let eval_poly_m61 = |x: u64| -> u64 {
            // P(x) = 19 + 41*x + 73*x^2 mod M61
            let x2 = ((x as u128 * x as u128) % m61 as u128) as u64;
            ((19u128 + 41u128 * x as u128 + 73u128 * x2 as u128) % m61 as u128) as u64
        };
        let honest_codeword: Vec<(u64, u64)> = (1..=7u64).map(|x| (x, eval_poly_m61(x))).collect();
        let (honest_sc_stmt, mut honest_sc_wit) = build_fountain_scrape_statement_and_witness(
            FraudKind::ForgedKingRoot,
            5,
            [0xC3; 32],
            21,
            honest_id,
            2,
            3,
            [0xD4; 32],
            &honest_codeword,
            &[0, 2, 4, 6],
        )
        .unwrap();
        let (honest_sc_bytes, honest_sc_sig) = signed_statement(&honest_sc_stmt, &honest_sk);
        for mut_idx in [None, Some(9usize), Some(45), Some(55), Some(80)] {
            if let Some(p) = mut_idx {
                honest_sc_wit[p] ^= 1;
            }
            let attempt = OpenEd448CompFaultArgs {
                stmt: honest_sc_bytes,
                sig: honest_sc_sig,
                witness: honest_sc_wit.clone(),
            };
            let err = send_err(
                &mut env,
                ix_open_ed448_comp_fault_slash(&pid, &ch_frame.kp.pubkey(), &honest_op.pubkey(), &attempt)
                    .unwrap(),
                &ch_frame.kp,
            );
            expect_custom(&err, DreggError::Ed448FraudInvalid);
            if let Some(p) = mut_idx {
                honest_sc_wit[p] ^= 1;
            }
        }
        assert_eq!(bond(&env, &honest_op.pubkey()), honest_before, "honest fountain holder untouched");

        // Forged signature over a faulty SCRAPE statement against honest_op -> cranks to REJECTED (0 slash)!
        let mut bad_for_honest = honest_codeword.clone();
        bad_for_honest[2].1 = (bad_for_honest[2].1 + 1) % m61;
        let (forged_sc_stmt, forged_sc_wit) = build_fountain_scrape_statement_and_witness(
            FraudKind::OffCodewordShare,
            5,
            [0xC3; 32],
            22,
            honest_id,
            2,
            3,
            [0xD4; 32],
            &bad_for_honest,
            &[0, 1, 2, 3],
        )
        .unwrap();
        let (forged_sc_bytes, forged_sc_sig) = signed_statement(&forged_sc_stmt, &forged_sk);
        let forged_args = OpenEd448CompFaultArgs {
            stmt: forged_sc_bytes,
            sig: forged_sc_sig,
            witness: forged_sc_wit,
        };
        let mut forged_log = CuLog::new("comp_fault_forged_sig_rejected");
        let burn_sink = slash_burn_sink_pda(&pid).0;
        let burn_before_comp = env.svm.get_account(&burn_sink).map_or(0, |a| a.lamports);
        let honest_lamports_before = env.svm.get_account(&honest_op.pubkey()).unwrap().lamports;
        assert_eq!(
            prove_comp_fault(&mut env, &ch_frame, &honest_op.pubkey(), &forged_args, &mut forged_log),
            job_state::REJECTED
        );
        forged_log.report();
        assert_eq!(bond(&env, &honest_op.pubkey()), honest_before, "forged sig slashes 0 $DREGG");
        assert_eq!(token_balance(&env.svm, &ch_frame.dregg), 0);
        assert_eq!(
            env.svm.get_account(&honest_op.pubkey()).unwrap().lamports,
            honest_lamports_before,
            "forged comp-fault REJECTED sends 0 lamports to honest_op"
        );
        assert_eq!(
            env.svm.get_account(&burn_sink).unwrap().lamports,
            burn_before_comp + MIN_CHALLENGER_SLASH_BOND,
            "forged comp-fault REJECTED must burn MIN_CHALLENGER_SLASH_BOND to slash_burn_sink"
        );

        // Non-canonical R / S on COMPUTATIONAL_FAULT is rejected synchronously at OPEN!
        let mut bad_comp_sig = forged_args.clone();
        bad_comp_sig.sig[..56].fill(0xFF);
        bad_comp_sig.sig[56] = 0x00;
        let bad_sig_err = send_err(
            &mut env,
            ix_open_ed448_comp_fault_slash(&pid, &ch_frame.kp.pubkey(), &honest_op.pubkey(), &bad_comp_sig)
                .unwrap(),
            &ch_frame.kp,
        );
        expect_custom(&bad_sig_err, DreggError::Ed448FraudInvalid);

        // Lying operator signs 1 off-codeword M61 Merkle commitment -> slashes real $DREGG!
        let mut liar_codeword = honest_codeword;
        liar_codeword[4].1 = (liar_codeword[4].1 + 9) % m61;
        let (liar_sc_stmt, liar_sc_wit_a) = build_fountain_scrape_statement_and_witness(
            FraudKind::OffCodewordShare,
            5,
            [0xC3; 32],
            25,
            liar_id,
            2,
            3,
            [0xD4; 32],
            &liar_codeword,
            &[0, 2, 4, 6],
        )
        .unwrap();
        let (_, liar_sc_wit_b) = build_fountain_scrape_statement_and_witness(
            FraudKind::OffCodewordShare,
            5,
            [0xC3; 32],
            25,
            liar_id,
            2,
            3,
            [0xD4; 32],
            &liar_codeword,
            &[1, 3, 4, 5],
        )
        .unwrap();
        let (liar_sc_bytes, liar_sc_sig) = signed_statement(&liar_sc_stmt, &liar_sk);
        let liar_sc_args = OpenEd448CompFaultArgs {
            stmt: liar_sc_bytes,
            sig: liar_sc_sig,
            witness: liar_sc_wit_a,
        };
        let ch3 = new_challenger(&mut env);
        let before3 = bond(&env, &liar_op.pubkey());
        let mut log3 = CuLog::new("comp_fault_fountain_scrape_merkle_slash");
        assert_eq!(
            prove_comp_fault(&mut env, &ch3, &liar_op.pubkey(), &liar_sc_args, &mut log3),
            job_state::ACCEPTED
        );
        log3.report();
        let slashed3 = cfg_slash(before3.bonded_amount + before3.unbonding_amount);
        let finder3 = slashed3 * ED448_FRAUD_FINDER_BPS as u64 / 10_000;
        assert_eq!(bond(&env, &liar_op.pubkey()).bonded_amount, before3.bonded_amount - slashed3);
        assert_eq!(token_balance(&env.svm, &ch3.dregg), finder3);

        // Replaying with a different d+2 subset [1, 3, 4, 5] for the same statement -> refused!
        let subset_replay = OpenEd448CompFaultArgs {
            stmt: liar_sc_bytes,
            sig: liar_sc_sig,
            witness: liar_sc_wit_b,
        };
        let subset_err = send_err(
            &mut env,
            ix_open_ed448_comp_fault_slash(&pid, &ch3.kp.pubkey(), &liar_op.pubkey(), &subset_replay)
                .unwrap(),
            &ch3.kp,
        );
        expect_custom(&subset_err, DreggError::ReceiptAlreadySlashed);
    }

    #[test]
    fn ed448_live_dragons_breath_and_share_fountain_producers_slash_onchain() {
        use std::net::TcpListener;
        use std::time::Duration;

        use dragons_breath_condenser::net_pool::{serve_unauthenticated_dev, PoolOptions, TcpStripPool, WorkerConfig};
        use dragons_breath_core::column_fountain::{ColumnFountain, SlashCert};
        use dragons_breath_core::field::{Mat, Xof};
        use dragons_breath_core::grid::FleetProvider;
        use dreggference_wire::dregg_id::node::{
            sign_descriptor, DirectoryEntry, EpochDirectory, ExecutionDomain, ROLE_DROPLET_STRIP,
            ROLE_FOUNTAIN_HOLDER, ROLE_FOUNTAIN_KING,
        };
        use dreggference_wire::dregg_id::ed448::SECRET_KEY_LEN;
        use share_fountain::{
            ClusterGeometry, ClusterSession, FountainRng, HolderBehavior, HolderRoster,
            VendorDiversity,
        };

        let mut env = setup_env();
        let pid = env.program_id;
        let liar_op = env.operators[0].0.insecure_clone();
        let honest_op = env.operators[1].0.insecure_clone();

        let liar_sk = Ed448SigningKey::from_seed([0x61; SECRET_KEY_LEN]);
        let honest_sk = Ed448SigningKey::from_seed([0x72; SECRET_KEY_LEN]);
        let pq_root = [0x88; 32];

        let mut reg_log = CuLog::new("live_producers_register_ops");
        assert_eq!(
            register(&mut env, &liar_op, &liar_sk, &liar_sk, pq_root, &mut reg_log),
            job_state::ACCEPTED
        );
        assert_eq!(
            register(&mut env, &honest_op, &honest_sk, &honest_sk, pq_root, &mut reg_log),
            job_state::ACCEPTED
        );
        reg_log.report();

        // -------------------------------------------------------------------------------------
        // 1. Live TCP `dragons-breath` DRGNET01 workers:
        //    - Lying worker 0 (corrupt_prob = 1.0) -> SlashCert -> DROPLET_SIGNED_RESPONSE slash!
        //    - Lying worker (corrupt_freivalds_prob = 1.0) -> SignedResponse::to_onchain_freivalds_fault_witness
        //      -> DROPLET_FREIVALDS slash!
        //    - Honest worker 1 -> C1 (same query_id with Q1 != Q2, and same (query_id, Q1) across
        //      two strips) + H1 (Q' != Q) + Freivalds mutation -> 0 $DREGG slashed!
        // -------------------------------------------------------------------------------------
        let mk_worker_cfg = |task: u32, sk: &Ed448SigningKey, corrupt_prob: f64, corrupt_freivalds_prob: f64| {
            let x448_pk = X448Secret::from_bytes([task as u8 + 10; 56]).public_key();
            let mut tag = [0u8; 16];
            tag[..4].copy_from_slice(&task.to_le_bytes());
            let desc = sign_descriptor(
                sk,
                x448_pk,
                [0u8; 32],
                pq_root,
                ExecutionDomain::BareMetal {
                    asn: 64_600 + task,
                    operator_tag: tag,
                },
                ROLE_DROPLET_STRIP,
                5,
            );
            let mut cfg = WorkerConfig::with_descriptor(task, Ed448SigningKey::from_seed(*sk.as_seed()), desc);
            cfg.corrupt_prob = corrupt_prob;
            cfg.corrupt_freivalds_prob = corrupt_freivalds_prob;
            cfg
        };

        let w2_sk = Ed448SigningKey::from_seed([0x73; SECRET_KEY_LEN]);
        let w3_sk = Ed448SigningKey::from_seed([0x74; SECRET_KEY_LEN]);
        let cfgs = vec![
            mk_worker_cfg(0, &liar_sk, 1.0, 0.0),
            mk_worker_cfg(1, &honest_sk, 0.0, 0.0),
            mk_worker_cfg(2, &w2_sk, 0.0, 0.0),
            mk_worker_cfg(3, &w3_sk, 0.0, 0.0),
        ];
        let mut endpoints = Vec::new();
        for cfg in cfgs {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let addr = listener.local_addr().unwrap().to_string();
            let op_id = cfg.descriptor.operator_id;
            let vk = cfg.key.verifying_key();
            std::thread::spawn(move || {
                let _ = serve_unauthenticated_dev(listener, cfg);
            });
            endpoints.push((addr, op_id, Some(vk)));
        }

        let mut pool = TcpStripPool::connect_pinned_operators(
            &endpoints,
            PoolOptions {
                deadline: Duration::from_secs(5),
                grace: Duration::from_millis(20),
                ..PoolOptions::default()
            },
        )
        .unwrap();

        let (rows, k, n_cols, b) = (2usize, 4usize, 4usize, 2usize);
        let cf = ColumnFountain::new(k, n_cols, b).unwrap();
        let mut xof = Xof::new(&[b"live-db-e2e"]);
        let w_mat = Mat::rand(k, n_cols, &mut xof);
        let q1 = Mat::rand(rows, k, &mut xof);
        let q2 = Mat::rand(rows, k, &mut xof);
        let strips: Vec<Mat> = (0..4u32).map(|t| cf.strip_for(&w_mat, t)).collect();

        let mut dev = pool.open(1, &|| strips.clone()).unwrap();
        let resps = dev.answer_all(4, 1001, &q1, 4);
        assert_eq!(resps.len(), 4);
        let tasks: Vec<u32> = resps.iter().map(|r| r.task).collect();
        let mats: Vec<Mat> = resps.iter().map(|r| r.to_mat()).collect();
        let mat_refs: Vec<&Mat> = mats.iter().collect();
        let dec = cf.decode(&tasks, &mat_refs, 1).unwrap();
        assert_eq!(dec.bad.len(), 1, "only lying worker 0 must be blamed");
        let blame = &dec.bad[0];
        assert_eq!(blame.task, 0);

        let cert = SlashCert::new(b, 1, resps[0].context, blame.flat, blame.task, resps.clone());
        let sr_proof = cert
            .to_onchain_comp_fault_witness(1001, &q1, &strips[0])
            .unwrap();
        sr_proof.verify(&liar_sk.verifying_key(), &pq_root).unwrap();
        let mut sr_bad_pq = sr_proof.clone();
        sr_bad_pq.pq.signature[0] ^= 1;
        assert!(sr_bad_pq.verify(&liar_sk.verifying_key(), &pq_root).is_err());
        let ch_db1 = new_challenger(&mut env);
        let liar_before_1 = bond(&env, &liar_op.pubkey());
        let mut log_db1 = CuLog::new("live_dragons_breath_signed_response_slash");
        assert_eq!(
            prove_attested_comp_fault(
                &mut env,
                &ch_db1,
                &liar_op.pubkey(),
                &sr_proof,
                &mut log_db1,
            ),
            job_state::ACCEPTED
        );
        log_db1.report();
        assert!(bond(&env, &liar_op.pubkey()).bonded_amount < liar_before_1.bonded_amount);

        // Live lying worker 0 with corrupt_freivalds_prob = 1.0 -> DROPLET_FREIVALDS on-chain slash!
        let f_cfg = mk_worker_cfg(0, &liar_sk, 0.0, 1.0);
        let f_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let f_addr = f_listener.local_addr().unwrap().to_string();
        let f_op_id = f_cfg.descriptor.operator_id;
        let f_vk = f_cfg.key.verifying_key();
        std::thread::spawn(move || {
            let _ = serve_unauthenticated_dev(f_listener, f_cfg);
        });
        let mut f_pool = TcpStripPool::connect_pinned_operators(
            &[(f_addr, f_op_id, Some(f_vk))],
            PoolOptions::default(),
        )
        .unwrap();
        let mut f_dev = f_pool.open(1, &|| vec![strips[0].clone()]).unwrap();
        let bad_f_resp = f_dev.answer(0, 2002, &q1).unwrap();
        assert!(!bad_f_resp.freivalds_hint_matches());
        let f_proof = bad_f_resp.to_onchain_freivalds_fault_witness().unwrap();
        f_proof.verify(&liar_sk.verifying_key(), &pq_root).unwrap();
        let ch_db2 = new_challenger(&mut env);
        let liar_before_2 = bond(&env, &liar_op.pubkey());
        let mut log_db2 = CuLog::new("live_dragons_breath_freivalds_slash");
        assert_eq!(
            prove_attested_comp_fault(
                &mut env,
                &ch_db2,
                &liar_op.pubkey(),
                &f_proof,
                &mut log_db2,
            ),
            job_state::ACCEPTED
        );
        log_db2.report();
        assert!(bond(&env, &liar_op.pubkey()).bonded_amount < liar_before_2.bonded_amount);

        // Adversarial C1 + H1 framing attempts against live honest worker 1 -> 0 $DREGG slashed!
        let honest_resp_1 = resps.iter().find(|r| r.task == 1).unwrap().clone();
        assert!(honest_resp_1.freivalds_hint_matches());
        assert!(honest_resp_1.to_onchain_freivalds_fault_witness().is_err());
        let honest_resp_2 = dev.answer(1, 1001, &q2).unwrap(); // C1: same query_id, Q2 != Q1
        assert_ne!(honest_resp_1.session_id, honest_resp_2.session_id);
        let ch_adv = new_challenger(&mut env);
        let honest_before = bond(&env, &honest_op.pubkey());
        let c1_equiv = OpenEd448FraudArgs {
            stmt_a: honest_resp_1
                .fraud_statement(
                    honest_resp_1.epoch,
                    honest_resp_1.session_id,
                    &honest_resp_1.signer_pk,
                    honest_resp_1.pq_root,
                )
                .to_bytes(),
            sig_a: honest_resp_1.signature,
            stmt_b: honest_resp_2
                .fraud_statement(
                    honest_resp_2.epoch,
                    honest_resp_2.session_id,
                    &honest_resp_2.signer_pk,
                    honest_resp_2.pq_root,
                )
                .to_bytes(),
            sig_b: honest_resp_2.signature,
        };
        let c1_err = send_err(
            &mut env,
            ix_open_ed448_fraud_slash(&pid, &ch_adv.kp.pubkey(), &honest_op.pubkey(), &c1_equiv),
            &ch_adv.kp,
        );
        expect_custom(&c1_err, DreggError::Ed448FraudInvalid);
        // H1: submitting Q2 (Q' != Q1) against honest_resp_1 -> rejected synchronously at OPEN!
        let h1_wit = encode_droplet_signed_response_witness(
            1001,
            &honest_resp_1.worker_nonce,
            rows as u16,
            k as u16,
            cf.width() as u16,
            0,
            &q2.d,
            &strips[1].d,
            &honest_resp_1.values,
        )
        .unwrap();
        let h1_err = send_err(
            &mut env,
            ix_open_ed448_comp_fault_slash(
                &pid,
                &ch_adv.kp.pubkey(),
                &honest_op.pubkey(),
                &OpenEd448CompFaultArgs {
                    stmt: honest_resp_1
                        .fraud_statement(
                            honest_resp_1.epoch,
                            honest_resp_1.session_id,
                            &honest_resp_1.signer_pk,
                            honest_resp_1.pq_root,
                        )
                        .to_bytes(),
                    sig: honest_resp_1.signature,
                    witness: h1_wit,
                },
            )
            .unwrap(),
            &ch_adv.kp,
        );
        expect_custom(&h1_err, DreggError::Ed448FraudInvalid);
        assert_eq!(bond(&env, &honest_op.pubkey()), honest_before);

        // -------------------------------------------------------------------------------------
        // 2. Real `share-fountain` ClusterSession (N = 7, d = 2, depth = 3 Merkle SCRAPE):
        //    - Holder 0 = liar_op (HolderBehavior::BadDealer) -> FOUNTAIN_SCRAPE_PARITY slash!
        //    - Holder 1 = honest_op (Honest) -> 0 $DREGG slashed under every witness!
        // -------------------------------------------------------------------------------------
        let geo = ClusterGeometry::with_slack(1, 2, 1, 0, 2);
        let vendors = VendorDiversity::round_robin(geo.n, geo.n as u32, 1, 1);
        let mut keys = Vec::with_capacity(geo.n);
        let mut entries = Vec::with_capacity(geo.n);
        let mut order = Vec::with_capacity(geo.n);
        for i in 0..geo.n {
            let sk = match i {
                0 => Ed448SigningKey::from_seed(*liar_sk.as_seed()),
                1 => Ed448SigningKey::from_seed(*honest_sk.as_seed()),
                _ => Ed448SigningKey::from_seed([(0x80 + i) as u8; SECRET_KEY_LEN]),
            };
            let x448_pk = X448Secret::from_bytes([(0x40 + i) as u8; 56]).public_key();
            let mut op_tag = [0u8; 16];
            op_tag[0] = i as u8;
            let desc = sign_descriptor(
                &sk,
                x448_pk,
                [i as u8; 32],
                pq_root,
                ExecutionDomain::BareMetal {
                    asn: vendors.vendor_of[i],
                    operator_tag: op_tag,
                },
                ROLE_FOUNTAIN_HOLDER | ROLE_FOUNTAIN_KING,
                5,
            );
            order.push(desc.operator_id);
            entries.push(DirectoryEntry {
                descriptor: desc,
                bonded_dregg: 1_000,
                mlkem768_ek: None,
            });
            keys.push(sk);
        }
        let dir = EpochDirectory::new(5, entries).unwrap();
        let roster = HolderRoster::from_directory(&dir, &order, ROLE_FOUNTAIN_HOLDER | ROLE_FOUNTAIN_KING)
            .unwrap();
        let mut session = ClusterSession::new_m61_with_committee(
            geo,
            vendors,
            [0xF0; 32],
            keys,
            dir,
            roster,
        )
        .unwrap();
        session.faults[0].holder = HolderBehavior::BadDealer;

        let mut sf_rng = FountainRng::new(0xC0FFEE);
        let slots = vec![777u64, 999u64];

        // Honest holder 1: cannot be framed on-chain!
        let honest_commit = session
            .deal_signed_scrape_sharing(1, &slots, geo.d(), 3, &mut sf_rng)
            .unwrap();
        assert!(session.verify_scrape_commitment(&honest_commit).is_ok());
        assert!(honest_commit.to_onchain_comp_fault_witness(session.roster()).is_none());
        let honest_sf_stmt = honest_commit.statement(session.roster()).unwrap();
        let honest_sf_wit = honest_commit.encode_onchain_witness(&[0, 1, 2, 3]).unwrap();
        let sf_frame_err = send_err(
            &mut env,
            ix_open_ed448_comp_fault_slash(
                &pid,
                &ch_adv.kp.pubkey(),
                &honest_op.pubkey(),
                &OpenEd448CompFaultArgs {
                    stmt: honest_sf_stmt.to_bytes(),
                    sig: honest_commit.sig.0,
                    witness: honest_sf_wit,
                },
            )
            .unwrap(),
            &ch_adv.kp,
        );
        expect_custom(&sf_frame_err, DreggError::Ed448FraudInvalid);
        assert_eq!(bond(&env, &honest_op.pubkey()), honest_before);

        // Lying BadDealer holder 0 -> real SlashReceipt::ScrapeParityFault -> slashes $DREGG on-chain!
        let bad_commit = session
            .deal_signed_scrape_sharing(0, &slots, geo.d(), 3, &mut sf_rng)
            .unwrap();
        let sf_receipt = session.verify_scrape_commitment(&bad_commit).unwrap_err();
        let sf_proof = sf_receipt
            .to_onchain_comp_fault_witness(session.roster())
            .unwrap();
        sf_proof.verify(&liar_sk.verifying_key(), &pq_root).unwrap();
        let ch_sf = new_challenger(&mut env);
        let liar_before_3 = bond(&env, &liar_op.pubkey());
        let mut log_sf = CuLog::new("live_share_fountain_scrape_slash");
        assert_eq!(
            prove_attested_comp_fault(
                &mut env,
                &ch_sf,
                &liar_op.pubkey(),
                &sf_proof,
                &mut log_sf,
            ),
            job_state::ACCEPTED
        );
        log_sf.report();
        assert!(bond(&env, &liar_op.pubkey()).bonded_amount < liar_before_3.bonded_amount);
    }

    /// `ROTATE_OPERATOR_NODE_ID` answers only to the identity's operator, needs a proof of
    /// possession by the new key and a nonzero `ML-DSA-44` pin, and waits out a cooldown. The
    /// replaced key set convicts until `prev_valid_until_slot` and not after, and never mixed with
    /// the new set's `ML-DSA-44` key; the new set convicts throughout.
    #[test]
    fn rotate_operator_node_id_is_gated_and_keeps_the_replaced_keys_slashable_for_the_window() {
        use dreggference_sdk::ed448_slash::{
            ix_finalize_node_rotation, ix_rotate_operator_node_id, rotate_job_pda, rotate_node_id_args,
        };
        use dreggference_wire::ed448_slash::MIN_NODE_ROTATION_INTERVAL_SLOTS;
        use dreggference_wire::protocol::MAX_RECEIPT_FUTURE_SKEW_SLOTS;
        use solana_instruction::AccountMeta;

        let mut env = setup_env();
        let pid = env.program_id;
        let op = env.operators[0].0.insecure_clone();
        let stranger = env.operators[1].0.insecure_clone();
        let old_sk = Ed448SigningKey::from_seed([0x31; 57]);
        let new_sk = Ed448SigningKey::from_seed([0x32; 57]);
        let (old_root, new_root) = ([0x41; 32], [0x42; 32]);
        let mut log = CuLog::new("rotate_register");
        assert_eq!(register(&mut env, &op, &old_sk, &old_sk, old_root, &mut log), job_state::ACCEPTED);
        let old_id = OperatorId::derive(&old_sk.verifying_key(), &old_root);
        let new_id = OperatorId::derive(&new_sk.verifying_key(), &new_root);
        let x448 = X448Secret::from_bytes([0x45; 56]).public_key().0;
        let new_pin = super::mldsa44_pk_hash(new_sk.as_seed());
        let registered = node_identity(&env, &op.pubkey()).unwrap();
        assert_eq!(registered.generation, 0);
        let good = rotate_node_id_args(&pid, &registered, &new_sk, x448, new_root, new_pin);
        let rotate = |args| ix_rotate_operator_node_id(&pid, &op.pubkey(), 0, args);

        // Another signer cannot rotate the operator's identity.
        let mut foreign = rotate(&good);
        foreign.accounts[0] = AccountMeta::new(stranger.pubkey(), true);
        expect_custom(&send_err(&mut env, foreign, &stranger), DreggError::Unauthorized);
        // An all-zero `ML-DSA-44` pin is refused before any job opens.
        let unpinned = rotate_node_id_args(&pid, &registered, &new_sk, x448, new_root, [0; 32]);
        expect_custom(&send_err(&mut env, rotate(&unpinned), &op), DreggError::InvalidInstruction);
        // A proof of possession by a key other than the one installed rejects, and the identity
        // stays as registered.
        let mut forged = rotate_node_id_args(&pid, &registered, &old_sk, x448, new_root, new_pin);
        forged.ed448_pk = new_sk.verifying_key().0;
        send(&mut env, rotate(&forged), &op);
        let job_addr = rotate_job_pda(&pid, &op.pubkey(), 0);
        let mut log = CuLog::new("rotate_forged_pop");
        assert_eq!(crank(&mut env, &job_addr, &op, &mut log), job_state::REJECTED);
        send(&mut env, ix_finalize_node_rotation(&pid, &op.pubkey(), &op.pubkey(), 0), &op);
        assert_eq!(node_identity(&env, &op.pubkey()), Some(registered));
        // A proof signed for another deployment's program id rejects too.
        let elsewhere = rotate_node_id_args(&Address::new_unique(), &registered, &new_sk, x448, new_root, new_pin);
        send(&mut env, rotate(&elsewhere), &op);
        assert_eq!(crank(&mut env, &job_addr, &op, &mut log), job_state::REJECTED);
        send(&mut env, ix_finalize_node_rotation(&pid, &op.pubkey(), &op.pubkey(), 0), &op);
        assert_eq!(node_identity(&env, &op.pubkey()), Some(registered));

        // The honest rotation.
        let rotated_at = 100;
        warp_slot(&mut env.svm, rotated_at);
        let mut log = CuLog::new("rotate_node_id");
        log.push(send(&mut env, rotate(&good), &op));
        assert_eq!(crank(&mut env, &job_addr, &op, &mut log), job_state::ACCEPTED);
        log.push(send(&mut env, ix_finalize_node_rotation(&pid, &op.pubkey(), &op.pubkey(), 0), &op));
        log.report();
        assert!(env.svm.get_account(&job_addr).map_or(true, |a| a.data.is_empty()));
        let id = node_identity(&env, &op.pubkey()).unwrap();
        assert_eq!(
            (id.operator_id, id.ed448_pk, id.pq_root, id.mldsa44_pk_hash, id.x448_pk, id.generation),
            (new_id.0, new_sk.verifying_key().0, new_root, new_pin, x448, 1)
        );
        assert_eq!(
            (id.prev_operator_id, id.prev_ed448_pk, id.prev_mldsa44_pk_hash, id.rotated_at_slot),
            (old_id.0, old_sk.verifying_key().0, registered.mldsa44_pk_hash, rotated_at)
        );
        let until = id.prev_valid_until_slot;
        assert_eq!(until, rotated_at + 16 + MAX_RECEIPT_FUTURE_SKEW_SLOTS + 1);

        // The cooldown refuses a second rotation, even once the old keys' window has closed.
        let again = rotate_node_id_args(&pid, &id, &old_sk, x448, old_root, registered.mldsa44_pk_hash);
        let rotate_again = |env: &mut TestEnv| send_err(env, ix_rotate_operator_node_id(&pid, &op.pubkey(), 1, &again), &op);
        expect_custom(&rotate_again(&mut env), DreggError::NodeRotationCooldown);
        warp_slot(&mut env.svm, rotated_at + MIN_NODE_ROTATION_INTERVAL_SLOTS - 1);
        expect_custom(&rotate_again(&mut env), DreggError::NodeRotationCooldown);
        warp_slot(&mut env.svm, until - 1);

        let equivocation = |accused: OperatorId, round: u64, sk: &Ed448SigningKey| {
            let (stmt_a, sig_a) = signed_statement(&stmt(FraudKind::CorruptStreamColumn, accused, round, 0xA1), sk);
            let (stmt_b, sig_b) = signed_statement(&stmt(FraudKind::CorruptStreamColumn, accused, round, 0xB2), sk);
            OpenEd448FraudArgs { stmt_a, sig_a, stmt_b, sig_b }
        };
        let open = |env: &mut TestEnv, ch: &Challenger, args: &OpenEd448FraudArgs| {
            send_err(env, ix_open_ed448_fraud_slash(&pid, &ch.kp.pubkey(), &op.pubkey(), args), &ch.kp)
        };

        // Inside the window the old keys convict, but only as a set: old `Ed448` statements with
        // attestations under the new `ML-DSA-44` key open nothing.
        let mixed_ch = new_challenger(&mut env);
        let mixed = equivocation(old_id, 40, &old_sk);
        env.pq_seeds.insert(op.pubkey(), *new_sk.as_seed());
        accept_stmt_pq(&mut env, &mixed_ch.kp, &op.pubkey(), &[mixed.stmt_a, mixed.stmt_b]);
        expect_custom(&open(&mut env, &mixed_ch, &mixed), DreggError::MldsaKeyNotPinned);
        assert_eq!(bond(&env, &op.pubkey()).active_disputes, 0);

        // The current pair is already active, and the opposite mixed pair is invalid too.
        let mut log = CuLog::new("rotation_boundary");
        let current_ch = new_challenger(&mut env);
        let current = equivocation(new_id, 44, &new_sk);
        assert_eq!(prove(&mut env, &current_ch, &op.pubkey(), &current, &mut log), job_state::ACCEPTED);
        env.pq_seeds.insert(op.pubkey(), *old_sk.as_seed());
        let reverse_ch = new_challenger(&mut env);
        let reverse = equivocation(new_id, 45, &new_sk);
        accept_stmt_pq(&mut env, &reverse_ch.kp, &op.pubkey(), &[reverse.stmt_a, reverse.stmt_b]);
        expect_custom(&open(&mut env, &reverse_ch, &reverse), DreggError::MldsaKeyNotPinned);
        assert_eq!(bond(&env, &op.pubkey()).active_disputes, 0);

        let ch = new_challenger(&mut env);
        let old_fraud = equivocation(old_id, 41, &old_sk);
        let before = bond(&env, &op.pubkey());
        assert_eq!(prove(&mut env, &ch, &op.pubkey(), &old_fraud, &mut log), job_state::ACCEPTED);
        let after = bond(&env, &op.pubkey());
        assert_eq!(after.slashed_count, before.slashed_count + 1, "the replaced key is still slashable");
        assert!(token_balance(&env.svm, &ch.dregg) > 0);

        // Attestations staged inside the window, a proof opened once it closed: refused, and the
        // replaced `ML-DSA-44` key no longer passes a job's first step.
        let late_ch = new_challenger(&mut env);
        let late = equivocation(old_id, 42, &old_sk);
        accept_stmt_pq(&mut env, &late_ch.kp, &op.pubkey(), &[late.stmt_a, late.stmt_b]);
        warp_slot(&mut env.svm, until);
        // Both mixed openings rolled back and left their accepted attestations staged.
        // Now the old ID is unknown and the current ID still rejects the old pin.
        expect_custom(&open(&mut env, &mixed_ch, &mixed), DreggError::Ed448FraudInvalid);
        expect_custom(&open(&mut env, &reverse_ch, &reverse), DreggError::MldsaKeyNotPinned);
        expect_custom(&open(&mut env, &late_ch, &late), DreggError::Ed448FraudInvalid);
        assert_eq!(bond(&env, &op.pubkey()).active_disputes, 0);
        let late_digest = [0xD7; 32];
        stage_pq(
            &mut env.svm,
            &pid,
            &late_ch.kp,
            &op.pubkey(),
            MldsaJobKind::FraudStatement,
            &late_digest,
            &pq_attestation_kind(old_sk.as_seed(), MldsaJobKind::FraudStatement, &late_digest),
        );
        let step = ix_step_mldsa_receipt_job(&pid, &late_ch.kp.pubkey(), &op.pubkey(), &late_digest, PQ_ROWS_PER_STEP);
        let failed = send_tx_err(&mut env.svm, &[ix_compute_unit_limit(1_400_000), step], &late_ch.kp, &[&late_ch.kp]);
        expect_custom(&failed, DreggError::MldsaKeyNotPinned);

        // The new key set convicts after the window too.
        env.pq_seeds.insert(op.pubkey(), *new_sk.as_seed());
        let ch_new = new_challenger(&mut env);
        let new_fraud = equivocation(new_id, 43, &new_sk);
        let before = bond(&env, &op.pubkey());
        assert_eq!(prove(&mut env, &ch_new, &op.pubkey(), &new_fraud, &mut log), job_state::ACCEPTED);
        assert_eq!(bond(&env, &op.pubkey()).slashed_count, before.slashed_count + 1);
        log.report();

        // Past both the cooldown and the window, the next rotation (generation 1) opens.
        warp_slot(&mut env.svm, rotated_at + MIN_NODE_ROTATION_INTERVAL_SLOTS);
        send(&mut env, ix_rotate_operator_node_id(&pid, &op.pubkey(), 1, &again), &op);
        assert!(job_header(&env, &rotate_job_pda(&pid, &op.pubkey(), 1)).is_some());
    }

    /// On a pin-only rotation (`same Ed448 key + same pq_root => identical OperatorId`,
    /// new `ML-DSA-44` pin), pre-rotation statements attested under the replaced `ML-DSA-44` pin
    /// MUST still resolve to `previous_keys_at(slot)` and slash through the inclusive last receipt
    /// slot `R + 10 + challenge_window_slots`, while mixed `(old_pin, new_pin)` pairs and expired
    /// old-pin proofs are rejected with `MldsaKeyNotPinned`.
    #[test]
    fn pin_only_rotation_keeps_old_mldsa_pin_slashable_through_inclusive_window() {
        use dreggference_sdk::ed448_slash::{
            ix_finalize_node_rotation, ix_rotate_operator_node_id, rotate_job_pda, rotate_node_id_args,
        };
        use dreggference_wire::protocol::MAX_RECEIPT_FUTURE_SKEW_SLOTS;

        let mut env = setup_env();
        let pid = env.program_id;
        let op = env.operators[0].0.insecure_clone();
        let same_ed_sk = Ed448SigningKey::from_seed([0x61; 57]);
        let old_pq_seed = [0x61u8; 57];
        let new_pq_seed = [0x62u8; 57];
        let same_root = [0x71; 32];
        let mut log = CuLog::new("pin_only_register");
        assert_eq!(
            register(&mut env, &op, &same_ed_sk, &Ed448SigningKey::from_seed(old_pq_seed), same_root, &mut log),
            job_state::ACCEPTED
        );
        let same_id = OperatorId::derive(&same_ed_sk.verifying_key(), &same_root);
        let registered = node_identity(&env, &op.pubkey()).unwrap();
        let new_pin = super::mldsa44_pk_hash(&new_pq_seed);
        assert_ne!(registered.mldsa44_pk_hash, new_pin);

        // Rotate ONLY the ML-DSA-44 pin at slot R = 200 (keeping `same_ed_sk` and `same_root`).
        let rotated_at = 200;
        warp_slot(&mut env.svm, rotated_at);
        let pin_rot_args = rotate_node_id_args(
            &pid,
            &registered,
            &same_ed_sk,
            registered.x448_pk,
            same_root,
            new_pin,
        );
        send(&mut env, ix_rotate_operator_node_id(&pid, &op.pubkey(), 0, &pin_rot_args), &op);
        let rot_job = rotate_job_pda(&pid, &op.pubkey(), 0);
        assert_eq!(crank(&mut env, &rot_job, &op, &mut log), job_state::ACCEPTED);
        send(&mut env, ix_finalize_node_rotation(&pid, &op.pubkey(), &op.pubkey(), 0), &op);
        let id = node_identity(&env, &op.pubkey()).unwrap();
        assert_eq!(id.operator_id, id.prev_operator_id, "pin-only rotation preserves OperatorId");
        let last_inclusive = rotated_at + 16 + MAX_RECEIPT_FUTURE_SKEW_SLOTS;
        assert_eq!(id.prev_valid_until_slot, last_inclusive + 1);

        // Warp to the EXACT inclusive last receipt slot `R + 10 + challenge_window_slots`.
        warp_slot(&mut env.svm, last_inclusive);
        let make_equiv = |round: u64| {
            let (stmt_a, sig_a) = signed_statement(&stmt(FraudKind::CorruptStreamColumn, same_id, round, 0xC1), &same_ed_sk);
            let (stmt_b, sig_b) = signed_statement(&stmt(FraudKind::CorruptStreamColumn, same_id, round, 0xD2), &same_ed_sk);
            OpenEd448FraudArgs { stmt_a, sig_a, stmt_b, sig_b }
        };

        // 1. Mixed pins (stmt_a under old_pin, stmt_b under new_pin) MUST fail `MldsaKeyNotPinned`.
        let mixed_ch = new_challenger(&mut env);
        let mixed = make_equiv(80);
        let d_a = fraud_stmt_job_digest(&mixed.stmt_a);
        let d_b = fraud_stmt_job_digest(&mixed.stmt_b);
        let (st_a, _) = prove_pq(
            &mut env.svm,
            &pid,
            &mixed_ch.kp,
            &op.pubkey(),
            MldsaJobKind::FraudStatement,
            &d_a,
            &pq_attestation_kind(&old_pq_seed, MldsaJobKind::FraudStatement, &d_a),
        );
        let (st_b, _) = prove_pq(
            &mut env.svm,
            &pid,
            &mixed_ch.kp,
            &op.pubkey(),
            MldsaJobKind::FraudStatement,
            &d_b,
            &pq_attestation_kind(&new_pq_seed, MldsaJobKind::FraudStatement, &d_b),
        );
        assert_eq!((st_a, st_b), (mldsa_job_state::ACCEPTED, mldsa_job_state::ACCEPTED));
        let mixed_err = send_err(
            &mut env,
            ix_open_ed448_fraud_slash(&pid, &mixed_ch.kp.pubkey(), &op.pubkey(), &mixed),
            &mixed_ch.kp,
        );
        expect_custom(&mixed_err, DreggError::MldsaKeyNotPinned);

        // 2. Old-pin pre-rotation evidence slashes cleanly on the inclusive last slot `R + 10 + window`!
        env.pq_seeds.insert(op.pubkey(), old_pq_seed);
        let old_ch = new_challenger(&mut env);
        let old_equiv = make_equiv(81);
        let before = bond(&env, &op.pubkey());
        assert_eq!(prove(&mut env, &old_ch, &op.pubkey(), &old_equiv, &mut log), job_state::ACCEPTED);
        assert_eq!(bond(&env, &op.pubkey()).slashed_count, before.slashed_count + 1);

        // 3. New-pin post-rotation evidence also slashes cleanly!
        env.pq_seeds.insert(op.pubkey(), new_pq_seed);
        let new_ch = new_challenger(&mut env);
        let new_equiv = make_equiv(82);
        let before2 = bond(&env, &op.pubkey());
        assert_eq!(prove(&mut env, &new_ch, &op.pubkey(), &new_equiv, &mut log), job_state::ACCEPTED);
        assert_eq!(bond(&env, &op.pubkey()).slashed_count, before2.slashed_count + 1);

        // 4. One slot past `last_inclusive` (`R + 10 + window + 1`), an already-staged old-pin job
        //    is refused at `OPEN_ED448_FRAUD_SLASH` with `MldsaKeyNotPinned`.
        env.pq_seeds.insert(op.pubkey(), old_pq_seed);
        let expired_ch = new_challenger(&mut env);
        let expired = make_equiv(83);
        accept_stmt_pq(&mut env, &expired_ch.kp, &op.pubkey(), &[expired.stmt_a, expired.stmt_b]);
        warp_slot(&mut env.svm, last_inclusive + 1);
        let exp_err = send_err(
            &mut env,
            ix_open_ed448_fraud_slash(&pid, &expired_ch.kp.pubkey(), &op.pubkey(), &expired),
            &expired_ch.kp,
        );
        expect_custom(&exp_err, DreggError::MldsaKeyNotPinned);
    }
}

// -----------------------------------------------------------------------------------------------
// Money-path and court critique refutations
// -----------------------------------------------------------------------------------------------

/// A SOL `UserVault` of a fresh owner with one open channel to `payee`. Returns the vault, the
/// channel id, the release secret and the payer that holds every tick's preimage.
fn open_sol_channel(
    env: &mut TestEnv,
    owner: &Keypair,
    payee: &Address,
    split_recipient: [u8; 32],
    split_bps: u16,
    nonce: u8,
) -> (Address, [u8; 32], [u8; 32], dreggference_wire::tab_voucher::merkle::MerklePaywordPayer) {
    let program = env.program_id;
    let args = OpenVaultArgs { nonce: [nonce; 32], deposit: 8_000_000, decimals: 9 };
    let vault = user_vault_pda(&program, &owner.pubkey(), &args.nonce).0;
    send_tx(&mut env.svm, &[ix_open_vault(&program, &owner.pubkey(), &args, None)], owner, &[owner]);
    let cap_ticks = merkle_capacity(CHANNEL_LOG2_LEN, CHANNEL_LOG2_CHAINS).unwrap();
    let (channel_id, release) = ([nonce ^ 0xC4; 32], [nonce ^ 0x5E; 32]);
    let (dom, vault_id) = (program.to_bytes(), vault.to_bytes());
    let (payer, seg_root) =
        channel_payer(&dom, &vault_id, &channel_id, CHANNEL_LOG2_LEN, CHANNEL_LOG2_CHAINS, cap_ticks, [nonce; 32])
            .unwrap();
    let terms = ChannelTerms {
        channel_id,
        payee: payee.to_bytes(),
        seg_root,
        release_commit: release_commitment(&vault_id, &channel_id, &release, keccak256_block104),
        split_recipient,
        unit_price: 3,
        cap_ticks,
        split_bps,
        log2_len: CHANNEL_LOG2_LEN,
        log2_chains: CHANNEL_LOG2_CHAINS,
    };
    send_tx(&mut env.svm, &[ix_open_pay_channel(&program, &owner.pubkey(), &vault, &terms)], owner, &[owner]);
    (vault, channel_id, release, payer)
}

/// The settlement arguments for `tick`, as anyone holding the chain's preimages derives them.
fn channel_settle_args(
    env: &TestEnv,
    vault: &Address,
    channel_id: &[u8; 32],
    payer: &mut dreggference_wire::tab_voucher::merkle::MerklePaywordPayer,
    tick: u32,
    release: Option<[u8; 32]>,
) -> SettleChannelArgs {
    let channel = pay_channel_pda(&env.program_id, vault, channel_id).0;
    let opened = PayChannel::unpack(&env.svm.get_account(&channel).expect("channel exists").data).unwrap();
    let frame = payer.issue_tick(tick).unwrap();
    // `PayChannel` does not store the settled preimage, so a fresh account-only verifier cannot
    // resume a same-chain checkpoint. A full-path cold voucher is valid from every checkpoint.
    let (chain, _) = merkle_tick_position(opened.log2_len, tick);
    let (path_len, path) = payer.chain_path(chain).unwrap();
    SettleChannelArgs::new(tick, frame.frame.preimage, release, &path[..usize::from(path_len)]).unwrap()
}

/// P0: the accused operator cannot step a challenger's `ML-DSA-44` job between its writes (key
/// complete, signature half zero) to reject it; the challenger finishes the upload and the job
/// is `ACCEPTED`. Once the owner's first step makes it `RUNNING`, anyone may crank it.
#[test]
fn mldsa_job_half_written_cannot_be_stepped_by_the_accused_and_still_accepts() {
    let mut env = setup_env();
    let program = env.program_id;
    let worker = env.operators[0].0.insecure_clone();
    verified_node_id(&mut env, &worker, 0x71);
    let challenger = Keypair::new();
    env.svm.airdrop(&challenger.pubkey(), 2_000_000_000).unwrap();
    let digest = [0xD1; 32];
    let att = pq_attestation(&[0x71; 57], &digest);
    let job = mldsa_job_pda(&program, &digest, &challenger.pubkey());

    // The builder uploads the signature before the key.
    let writes = ixs_write_mldsa_receipt_job(&program, &challenger.pubkey(), &digest, &att);
    let offsets: Vec<u16> = writes.iter().map(|ix| u16::from_le_bytes([ix.data[1], ix.data[2]])).collect();
    assert_eq!(offsets.last(), Some(&0), "the chunk holding the key's head goes last: {offsets:?}");
    assert!(offsets.windows(2).all(|w| w[0] > w[1]), "{offsets:?}");

    // Upload in the key-first order an older client used, and stop once the key is complete.
    send_tx(
        &mut env.svm,
        &[ix_open_mldsa_receipt_job(&program, &challenger.pubkey(), &worker.pubkey(), &digest)],
        &challenger,
        &[&challenger],
    );
    let forward: Vec<Instruction> = writes.into_iter().rev().collect();
    for ix in &forward[..2] {
        send_tx(&mut env.svm, &[ix.clone()], &challenger, &[&challenger]);
    }
    let state = |svm: &LiteSVM| svm.get_account(&job).unwrap().data[mldsa_job::STATE];
    assert_eq!(state(&env.svm), mldsa_job_state::WRITING);

    // The accused operator's permissionless step, and one naming itself as the owner, both fail.
    let crank = ix_crank_mldsa_receipt_job(&program, &challenger.pubkey(), &worker.pubkey(), &digest, DEFAULT_STEP_ROWS);
    let failed = send_tx_err(&mut env.svm, &[ix_compute_unit_limit(1_400_000), crank], &worker, &[&worker]);
    expect_program_error(&failed, "MissingRequiredSignature");
    let mut impostor = ix_step_mldsa_receipt_job(&program, &challenger.pubkey(), &worker.pubkey(), &digest, DEFAULT_STEP_ROWS);
    impostor.accounts[2].pubkey = worker.pubkey();
    let failed = send_tx_err(&mut env.svm, &[ix_compute_unit_limit(1_400_000), impostor], &worker, &[&worker]);
    expect_custom(&failed, DreggError::MldsaJobInvalid);
    assert_eq!(state(&env.svm), mldsa_job_state::WRITING, "the job stays writable");

    // The challenger completes the upload; its own step starts the job and a stranger finishes it.
    for ix in &forward[2..] {
        send_tx(&mut env.svm, &[ix.clone()], &challenger, &[&challenger]);
    }
    let step = ix_step_mldsa_receipt_job(&program, &challenger.pubkey(), &worker.pubkey(), &digest, FALLBACK_STEP_ROWS);
    send_tx(&mut env.svm, &[ix_compute_unit_limit(1_400_000), step], &challenger, &[&challenger]);
    assert_eq!(state(&env.svm), mldsa_job_state::RUNNING);
    let crank = ix_crank_mldsa_receipt_job(&program, &challenger.pubkey(), &worker.pubkey(), &digest, FALLBACK_STEP_ROWS);
    send_tx(&mut env.svm, &[ix_compute_unit_limit(1_400_000), crank], &worker, &[&worker]);
    assert_eq!(state(&env.svm), mldsa_job_state::ACCEPTED, "the honest attestation still convicts");
}

/// End-to-end host-to-program round-trip for `v2` deployment-bound (`attest_message_in`)
/// and `v1` (`attest_message`) `ML-DSA-44` jobs across BOTH `StreamReceipt` (`OPEN_BOND_DISPUTE`)
/// and `FraudStatement` (`OPEN_ED448_FRAUD_SLASH`), plus negative wrong-deployment and version
/// cross-wiring rejections.
#[test]
fn mldsa_v1_and_v2_deployment_bound_host_to_program_roundtrip_and_wrong_deployment_rejection() {
    use dreggference_sdk::bond_dispute::{ix_open_bond_dispute_in, ix_stream_receipt_sig_in};
    use dreggference_sdk::ed448_slash::{
        ed448_job_pda, fraud_digest, ix_finalize_ed448_fraud_slash, ix_open_ed448_fraud_slash,
        ix_open_ed448_fraud_slash_in, ix_step_ed448,
    };
    use dreggference_sdk::pq_receipt::{
        fraud_stmt_job_digest_in, ix_open_mldsa_fraud_stmt_job_in, ix_open_mldsa_receipt_job_in,
    };
    use dreggference_wire::dregg_id::ed448::Ed448SigningKey;
    use dreggference_wire::dregg_id::node::OperatorId;
    use dreggference_wire::dregg_id::slash::{FraudKind, FraudStatement, StatementDeployment};
    use dreggference_wire::ed448_slash::{
        job_state as ed_job_state, OpenEd448FraudArgs, OperatorNodeIdentity,
    };
    use dreggference_wire::pq_receipt::FraudStatementPqKey;
    use dreggference_wire::receipt::{qauth_message_in, stream_attest_message_in, DeploymentDomain};

    let mut env = setup_env();
    let pid = env.program_id;
    let genesis_a = [0xA7; 32];
    let genesis_b = [0xB8; 32];
    let domain_a = DeploymentDomain::new(pid.to_bytes(), genesis_a);
    let domain_b = DeploymentDomain::new(pid.to_bytes(), genesis_b);

    let worker_kp = env.operators[0].0.insecure_clone();
    let worker_ed25519 = kp_signing_key(&worker_kp);
    let seed = [0x53u8; 57];
    verified_node_id(&mut env, &worker_kp, 0x53);
    let ed448_sk = Ed448SigningKey::from_seed(seed);
    let pq_key = FraudStatementPqKey::from_ed448(&ed448_sk);
    let (_, raw_mldsa_sk) = operator_mldsa44(&seed);

    let challenger = Keypair::new();
    env.svm.airdrop(&challenger.pubkey(), 10_000_000_000).unwrap();
    let challenger_dregg =
        create_token_account(&mut env.svm, dregg_mint_address(), challenger.pubkey(), 0);

    use dreggference_sdk::pq_receipt::{
        ix_verify_mldsa_job, ix_verify_mldsa_prepared, ixs_close_mldsa_key, ixs_prepare_mldsa_key,
    };
    let sponsor = Keypair::new();
    env.svm.airdrop(&sponsor.pubkey(), 1_000_000_000).unwrap();
    let send_v1 = |svm: &mut LiteSVM, payer: &Keypair, ixs: &[Instruction], label: &str| {
        svm.expire_blockhash();
        let tx = dreggference_sdk::pool_tab::build_zk_tx_v1(
            ixs, &payer.pubkey(), &[payer], svm.latest_blockhash(), Some(1_400_000),
        ).unwrap();
        let bytes = tx.message.serialize().len() + 64 * tx.signatures.len();
        assert!(bytes <= 4096);
        let meta = svm.send_transaction(tx).unwrap_or_else(|e| panic!("{label}: {e:?}"));
        eprintln!("ML-DSA-44 {label} bytes={bytes} cu={}", meta.compute_units_consumed);
        meta.compute_units_consumed
    };
    let pin = sha256(&[pq_key.pk()]);
    let cache = ixs_prepare_mldsa_key(&pid, &sponsor.pubkey(), pq_key.pk());
    for ix in &cache {
        send_v1(&mut env.svm, &sponsor, std::slice::from_ref(ix), "prepare");
    }
    let rent: u64 = cache.iter().map(|ix| env.svm.get_balance(&ix.accounts[1].pubkey).unwrap()).sum();
    eprintln!("ML-DSA-44 cache rent={rent}");

    // Use the same two immutable accounts for both kinds of job. The cold
    // branch must produce byte-identical records, including on rejection.
    let run_mldsa_job = |svm: &mut LiteSVM, open_ix: Instruction, digest: &[u8; 32], att: &PqAttestation| -> u8 {
        let mut cold = svm.clone();
        let cached = ix_verify_mldsa_prepared(open_ix.clone(), &sponsor.pubkey(), att).unwrap();
        let ix = ix_verify_mldsa_job(open_ix, att).unwrap();
        let job = mldsa_job_pda(&pid, digest, &challenger.pubkey());
        let mut reversed = cached.clone();
        reversed.accounts.swap(4, 5);
        send_tx_err(svm, &[reversed], &challenger, &[&challenger]);
        assert!(svm.get_account(&job).is_none());
        let raw = send_v1(&mut cold, &challenger, &[ix], "atomic");
        let warm = send_v1(svm, &challenger, &[cached], "prepared");
        assert!(warm < raw);
        let account = svm.get_account(&job).unwrap();
        assert_eq!(account.data.len(), mldsa_job::TERMINAL_LEN);
        assert_eq!(cold.get_account(&job).unwrap().data, account.data);
        let state = account.data[mldsa_job::STATE];
        eprintln!("ML-DSA-44 state={state} verdict rent={}", account.lamports);
        state
    };

    // -----------------------------------------------------------------------------------------
    // Part A: `StreamReceipt` v2 deployment-bound round-trip + negative wrong-deployment checks
    // -----------------------------------------------------------------------------------------
    let bad_fix = SyntheticDispute58Fixture::build(0x5EED_D582, Some(17));
    send_tx(
        &mut env.svm,
        &[ix_register_stream_model(
            &pid,
            &env.authority.pubkey(),
            &RegisterStreamModelArgs {
                base: RegisterModelArgs {
                    model_id: 91,
                    ptq1_merkle_root: [0x91; 32],
                    dim_m: 1,
                    dim_k: bad_fix.dim_k as u32,
                    dim_n: bad_fix.dim_n as u32,
                    dim_r: 128,
                    num_layers: 1,
                    block_admissible_flag: 1,
                    creator_royalty_pubkey: env.treasury_pk.to_bytes(),
                    royalty_bps: 0,
                },
                w_mat_root: bad_fix.w_mat_tree.root(),
                h_mat_root: [0u8; 32],
                case_a_len: 0,
                scale_mode: ScaleMode::ColMaxNorm7Int as u8,
                scale_shift_s: 0,
            },
        )],
        &env.authority,
        &[&env.authority],
    );
    warp_slot(&mut env.svm, 300);
    let client_sk = SigningKey::from_bytes(&[0x72; 32]);
    let client_pk = client_sk.verifying_key().to_bytes();
    let receipt = StreamReceipt {
        tab: [0u8; 32],
        worker: worker_kp.pubkey().to_bytes(),
        model_id: 91,
        matrix_idx: 0,
        m_rows: bad_fix.m_rows as u32,
        seq: 1,
        issued_slot: 300,
        query_root: bad_fix.q_tree.root(),
        ksk_root: [0u8; 32],
        y_root: bad_fix.y_tree.root(),
        b_star_root: bad_fix.b_tree.root(),
        fee: 1_000,
    };
    let r_digest_a = receipt.digest_in(sha256, &domain_a);
    let r_att_a = PqAttestation {
        pk: *pq_key.pk(),
        signature: qsag_cred::ml_dsa_sign_deterministic(
            &raw_mldsa_sk,
            &MldsaJobKind::StreamReceipt.attest_message_in(&domain_a, &r_digest_a),
            MldsaJobKind::StreamReceipt.ctx(),
        )
        .unwrap()
        .try_into()
        .unwrap(),
    };
    assert!(r_att_a.verify_in(&domain_a, &r_digest_a));
    assert!(!r_att_a.verify_in(&domain_b, &r_digest_a));

    // A1 (negative): v2 attestation staged in a v1 unbound job MUST reject.
    let st_v1_mismatch = run_mldsa_job(
        &mut env.svm,
        ix_open_mldsa_receipt_job(&pid, &challenger.pubkey(), &worker_kp.pubkey(), &r_digest_a),
        &r_digest_a,
        &r_att_a,
    );
    assert_eq!(st_v1_mismatch, mldsa_job_state::REJECTED);
    send_tx(
        &mut env.svm,
        &[ix_close_mldsa_receipt_job(&pid, &challenger.pubkey(), &r_digest_a)],
        &challenger,
        &[&challenger],
    );

    // A2 (negative): v2 attestation opened under wrong cluster genesis `genesis_b` MUST reject.
    let st_wrong_cluster = run_mldsa_job(
        &mut env.svm,
        ix_open_mldsa_receipt_job_in(&pid, &genesis_b, &challenger.pubkey(), &worker_kp.pubkey(), &r_digest_a).unwrap(),
        &r_digest_a,
        &r_att_a,
    );
    assert_eq!(st_wrong_cluster, mldsa_job_state::REJECTED);
    send_tx(
        &mut env.svm,
        &[ix_close_mldsa_receipt_job(&pid, &challenger.pubkey(), &r_digest_a)],
        &challenger,
        &[&challenger],
    );

    // A3 (negative): an ACCEPTED v1 job over `r_digest_a` CANNOT be consumed by v2 `OPEN_BOND_DISPUTE`.
    let r_att_forged_v1 = pq_attestation(&seed, &r_digest_a);
    assert_eq!(
        run_mldsa_job(
            &mut env.svm,
            ix_open_mldsa_receipt_job(&pid, &challenger.pubkey(), &worker_kp.pubkey(), &r_digest_a),
            &r_digest_a,
            &r_att_forged_v1,
        ),
        mldsa_job_state::ACCEPTED
    );
    let bond_args = OpenBondDisputeArgs {
        receipt,
        client_pubkey: client_pk,
        min_slot: 300,
        worker_binding: None,
        manifest: None,
        h_manifest: None,
        b_star_opening: Some((
            bad_fix.row_t as u32,
            bad_fix.col_j as u32,
            bad_fix.b_star[bad_fix.cell()],
            bad_fix.b_tree.prove_bytes(bad_fix.cell()),
        )),
    };
    let worker_sig_a = worker_ed25519
        .sign(&stream_attest_message_in(&domain_a, &r_digest_a))
        .to_bytes();
    let client_sig_a = client_sk
        .sign(&qauth_message_in(
            &domain_a,
            &receipt.tab,
            receipt.seq,
            &receipt.query_root,
            &receipt.ksk_root,
            300,
            receipt.fee,
        ))
        .to_bytes();
    let cross_ver_err = send_tx_err(
        &mut env.svm,
        &[
            ix_stream_receipt_sig_in(&domain_a, &receipt, &worker_sig_a, &client_pk, 300, &client_sig_a),
            ix_open_bond_dispute_in(&pid, &genesis_a, &env.court_id, &challenger.pubkey(), &bond_args).unwrap(),
        ],
        &challenger,
        &[&challenger],
    );
    expect_custom(&cross_ver_err, DreggError::MldsaJobInvalid);
    send_tx(
        &mut env.svm,
        &[ix_close_mldsa_receipt_job(&pid, &challenger.pubkey(), &r_digest_a)],
        &challenger,
        &[&challenger],
    );

    // A4 (positive): v2 deployment-bound receipt ML-DSA job ACCEPTS and opens v2 `OPEN_BOND_DISPUTE`!
    assert_eq!(
        run_mldsa_job(
            &mut env.svm,
            ix_open_mldsa_receipt_job_in(&pid, &genesis_a, &challenger.pubkey(), &worker_kp.pubkey(), &r_digest_a).unwrap(),
            &r_digest_a,
            &r_att_a,
        ),
        mldsa_job_state::ACCEPTED
    );
    send_tx(
        &mut env.svm,
        &[
            ix_stream_receipt_sig_in(&domain_a, &receipt, &worker_sig_a, &client_pk, 300, &client_sig_a),
            ix_open_bond_dispute_in(&pid, &genesis_a, &env.court_id, &challenger.pubkey(), &bond_args).unwrap(),
        ],
        &challenger,
        &[&challenger],
    );
    let (cpi_pda, _) = dispute58_program_pda(
        &env.court_id,
        &pid,
        &worker_kp.pubkey(),
        &r_digest_a,
        &challenger.pubkey(),
    );
    assert!(env.svm.get_account(&cpi_pda).is_some(), "v2 deployment-bound dispute must open");

    // -----------------------------------------------------------------------------------------
    // Part B: `FraudStatement` v2 deployment-bound round-trip + negative wrong-deployment checks
    // -----------------------------------------------------------------------------------------
    let id = OperatorNodeIdentity::unpack(
        &env.svm.get_account(&dreggference_sdk::ed448_slash::node_id_pda(&pid, &worker_kp.pubkey()).0).unwrap().data,
    )
    .unwrap();
    let stmt_domain_a = StatementDeployment::new(pid.to_bytes(), genesis_a);
    let mk_stmt = |payload_byte: u8| FraudStatement {
        kind: FraudKind::CorruptStreamColumn,
        epoch: 9,
        session_id: [0x44; 32],
        round_or_step: 77,
        accused_operator: OperatorId(id.operator_id),
        payload_digest: [payload_byte; 32],
    };
    let (sa, sb) = (mk_stmt(0xE1), mk_stmt(0xE2));
    let fraud_args = OpenEd448FraudArgs {
        stmt_a: sa.to_bytes(),
        sig_a: sa.sign_in(&stmt_domain_a, &ed448_sk).0,
        stmt_b: sb.to_bytes(),
        sig_b: sb.sign_in(&stmt_domain_a, &ed448_sk).0,
    };
    let f_dig_a = fraud_stmt_job_digest_in(&domain_a, &fraud_args.stmt_a);
    let f_dig_b = fraud_stmt_job_digest_in(&domain_a, &fraud_args.stmt_b);
    let f_att_a = pq_key.attest_in(&domain_a, &sa);
    let f_att_b = pq_key.attest_in(&domain_a, &sb);

    // B1 (negative): wrong cluster genesis `genesis_b` rejects the v2 fraud-statement attestation.
    assert_eq!(
        run_mldsa_job(
            &mut env.svm,
            ix_open_mldsa_fraud_stmt_job_in(&pid, &genesis_b, &challenger.pubkey(), &worker_kp.pubkey(), &f_dig_a).unwrap(),
            &f_dig_a,
            &f_att_a,
        ),
        mldsa_job_state::REJECTED
    );
    send_tx(
        &mut env.svm,
        &[ix_close_mldsa_receipt_job(&pid, &challenger.pubkey(), &f_dig_a)],
        &challenger,
        &[&challenger],
    );

    // B2 (positive): v2 fraud-statement jobs ACCEPT under `genesis_a`, refuse consumption by a
    //     legacy v1 `OPEN_ED448_FRAUD_SLASH`, and convict cleanly under v2 `OPEN_ED448_FRAUD_SLASH`!
    assert_eq!(
        run_mldsa_job(
            &mut env.svm,
            ix_open_mldsa_fraud_stmt_job_in(&pid, &genesis_a, &challenger.pubkey(), &worker_kp.pubkey(), &f_dig_a).unwrap(),
            &f_dig_a,
            &f_att_a,
        ),
        mldsa_job_state::ACCEPTED
    );
    assert_eq!(
        run_mldsa_job(
            &mut env.svm,
            ix_open_mldsa_fraud_stmt_job_in(&pid, &genesis_a, &challenger.pubkey(), &worker_kp.pubkey(), &f_dig_b).unwrap(),
            &f_dig_b,
            &f_att_b,
        ),
        mldsa_job_state::ACCEPTED
    );
    let mut legacy_with_v2_jobs = ix_open_ed448_fraud_slash(&pid, &challenger.pubkey(), &worker_kp.pubkey(), &fraud_args);
    legacy_with_v2_jobs.accounts[6].pubkey = mldsa_job_pda(&pid, &f_dig_a, &challenger.pubkey());
    legacy_with_v2_jobs.accounts[7].pubkey = mldsa_job_pda(&pid, &f_dig_b, &challenger.pubkey());
    let mismatch_err = send_tx_err(
        &mut env.svm,
        &[ix_compute_unit_limit(1_400_000), legacy_with_v2_jobs],
        &challenger,
        &[&challenger],
    );
    expect_custom(&mismatch_err, DreggError::MldsaJobInvalid);

    let before_bond = OperatorBond::unpack(
        &env.svm.get_account(&operator_bond_pda(&pid, &worker_kp.pubkey()).0).unwrap().data,
    )
    .unwrap();
    send_tx(
        &mut env.svm,
        &[
            ix_compute_unit_limit(1_400_000),
            ix_open_ed448_fraud_slash_in(&pid, &genesis_a, &challenger.pubkey(), &worker_kp.pubkey(), &fraud_args).unwrap(),
        ],
        &challenger,
        &[&challenger],
    );
    let ed_digest = fraud_digest(&fraud_args).unwrap();
    let ed_job = ed448_job_pda(&pid, &ed_digest, &challenger.pubkey()).0;
    loop {
        let st = env.svm.get_account(&ed_job).unwrap().data[dreggference_wire::ed448_slash::job::STATE];
        if st != ed_job_state::RUNNING {
            assert_eq!(st, ed_job_state::ACCEPTED);
            break;
        }
        send_tx(
            &mut env.svm,
            &[ix_compute_unit_limit(1_400_000), ix_step_ed448(&pid, &challenger.pubkey(), &ed_job, None)],
            &challenger,
            &[&challenger],
        );
    }
    send_tx(
        &mut env.svm,
        &[ix_finalize_ed448_fraud_slash(
            &pid,
            &challenger.pubkey(),
            &challenger.pubkey(),
            &worker_kp.pubkey(),
            &ed_digest,
            &challenger_dregg,
            &env.treasury_dregg,
            &dregg_mint_address(),
        )],
        &challenger,
        &[&challenger],
    );
    let after_bond = OperatorBond::unpack(
        &env.svm.get_account(&operator_bond_pda(&pid, &worker_kp.pubkey()).0).unwrap().data,
    )
    .unwrap();
    assert_eq!(after_bond.slashed_count, before_bond.slashed_count + 1);
    assert!(token_balance(&env.svm, &challenger_dregg) > 0);
    let close = ixs_close_mldsa_key(&pid, &sponsor.pubkey(), &pin);
    let mut other = close[0].clone();
    other.accounts[0].pubkey = challenger.pubkey();
    let err = send_tx_err(&mut env.svm, &[other], &challenger, &[&challenger]);
    expect_custom(&err, DreggError::Unauthorized);
    let before = env.svm.get_balance(&sponsor.pubkey()).unwrap();
    send_v1(&mut env.svm, &sponsor, &close, "close");
    assert_eq!(env.svm.get_balance(&sponsor.pubkey()), Some(before + rent - 5000));
    assert!(cache.iter().all(|ix| env.svm.get_account(&ix.accounts[1].pubkey).is_none()));
}

/// The owner holds every tick's preimage; seeing the payee's release in flight, it cannot pair
/// it with `settled + 1` to close the channel and keep `settled + 2 ..= T`.
#[test]
fn pay_channel_owner_cannot_front_run_the_payee_release_at_settled_plus_one() {
    let mut env = setup_env();
    let program = env.program_id;
    let (owner, payee) = (Keypair::new(), Keypair::new());
    env.svm.airdrop(&owner.pubkey(), 5_000_000_000).unwrap();
    env.svm.airdrop(&payee.pubkey(), 1_000_000_000).unwrap();
    let (vault, channel_id, release, mut payer) =
        open_sol_channel(&mut env, &owner, &payee.pubkey(), [0u8; 32], 0, 0x21);
    let channel = pay_channel_pda(&program, &vault, &channel_id).0;
    let payees = |authority: Address| ChannelPayees {
        owner: owner.pubkey(),
        payee: payee.pubkey(),
        treasury: env.treasury_pk,
        split: None,
        payee_authority: authority,
    };

    // The payee settles tick 100 without its release.
    let first = channel_settle_args(&env, &vault, &channel_id, &mut payer, 100, None);
    send_tx(&mut env.svm, &[ix_settle_pay_channel(&program, &vault, &channel_id, &payees(payee.pubkey()), &first, None)], &owner, &[&owner]);

    // The owner's front-run at tick 101 with the payee's release: under its own key ...
    let forged = channel_settle_args(&env, &vault, &channel_id, &mut payer, 101, Some(release));
    let as_owner = ix_settle_pay_channel(&program, &vault, &channel_id, &payees(owner.pubkey()), &forged, None);
    let failed = send_tx_err(&mut env.svm, &[as_owner], &owner, &[&owner]);
    expect_custom(&failed, DreggError::Unauthorized);
    // ... naming the payee without its signature ...
    let mut unsigned = ix_settle_pay_channel(&program, &vault, &channel_id, &payees(payee.pubkey()), &forged, None);
    unsigned.accounts.last_mut().unwrap().is_signer = false;
    let failed = send_tx_err(&mut env.svm, &[unsigned.clone()], &owner, &[&owner]);
    expect_program_error(&failed, "MissingRequiredSignature");
    // ... or in the release-less account layout.
    unsigned.accounts.pop();
    let failed = send_tx_err(&mut env.svm, &[unsigned], &owner, &[&owner]);
    expect_program_error(&failed, "NotEnoughAccountKeys");
    assert!(!is_closed(&env.svm, &channel));

    // The payee's own release settles everything it streamed and closes the channel.
    let payee_before = lamports(&env.svm, &payee.pubkey());
    let last = channel_settle_args(&env, &vault, &channel_id, &mut payer, 5_000, Some(release));
    let settle = ix_settle_pay_channel(&program, &vault, &channel_id, &payees(payee.pubkey()), &last, None);
    send_tx(&mut env.svm, &[settle], &owner, &[&owner, &payee]);
    assert!(is_closed(&env.svm, &channel));
    let split = split_payout((5_000 - 100) * 3, 0, DEFAULT_TREASURY_BPS).unwrap();
    assert_eq!(lamports(&env.svm, &payee.pubkey()), payee_before + split.payee);
}

/// GLM-PE-R-3: a blind relay is paid as a `PayChannel` payee and needs no operator bond. A wallet
/// that never bonded (no `OperatorBond` account) is the channel's payee, and a releaseless
/// settlement of the highest voucher it holds (what the relay's settlement watcher submits) pays it.
#[test]
fn pay_channel_settles_to_a_relay_payee_that_never_bonded() {
    let mut env = setup_env();
    let program = env.program_id;
    let (owner, relay) = (Keypair::new(), Keypair::new());
    env.svm.airdrop(&owner.pubkey(), 5_000_000_000).unwrap();
    env.svm.airdrop(&relay.pubkey(), 1_000_000_000).unwrap();
    assert!(
        env.svm.get_account(&operator_bond_pda(&program, &relay.pubkey()).0).is_none(),
        "the relay holds no OperatorBond"
    );
    let (vault, channel_id, _release, mut payer) =
        open_sol_channel(&mut env, &owner, &relay.pubkey(), [0u8; 32], 0, 0x52);
    let payees = ChannelPayees {
        owner: owner.pubkey(),
        payee: relay.pubkey(),
        treasury: env.treasury_pk,
        split: None,
        payee_authority: relay.pubkey(),
    };
    let relay_before = lamports(&env.svm, &relay.pubkey());
    let args = channel_settle_args(&env, &vault, &channel_id, &mut payer, 4_000, None);
    let settle = ix_settle_pay_channel(&program, &vault, &channel_id, &payees, &args, None);
    // Releaseless settlement is permissionless; a cranker pays the fee so the payout is exact.
    let cranker = env.authority.insecure_clone();
    send_tx(&mut env.svm, &[settle], &cranker, &[&cranker]);
    let channel = pay_channel_pda(&program, &vault, &channel_id).0;
    let settled = PayChannel::unpack(&env.svm.get_account(&channel).expect("channel stays open").data).unwrap();
    assert_eq!(settled.settled_tick, 4_000);
    let split = split_payout(4_000 * 3, 0, DEFAULT_TREASURY_BPS).unwrap();
    assert_eq!(lamports(&env.svm, &relay.pubkey()), relay_before + split.payee);
}

/// A channel cannot name its own vault or itself as the split recipient, and a split share too
/// small to make an empty wallet rent-exempt goes to the payee rather than reverting the payee's
/// settlement.
#[test]
fn pay_channel_split_to_vault_is_refused_and_sub_rent_split_folds_into_the_payee() {
    let mut env = setup_env();
    let program = env.program_id;
    let (owner, payee) = (Keypair::new(), Keypair::new());
    env.svm.airdrop(&owner.pubkey(), 5_000_000_000).unwrap();
    env.svm.airdrop(&payee.pubkey(), 1_000_000_000).unwrap();

    // Self-referential split recipients.
    let nonce = [0x31; 32];
    let vault = user_vault_pda(&program, &owner.pubkey(), &nonce).0;
    let args = OpenVaultArgs { nonce, deposit: 8_000_000, decimals: 9 };
    send_tx(&mut env.svm, &[ix_open_vault(&program, &owner.pubkey(), &args, None)], &owner, &[&owner]);
    let cap_ticks = merkle_capacity(CHANNEL_LOG2_LEN, CHANNEL_LOG2_CHAINS).unwrap();
    let channel_id = [0x32; 32];
    let channel = pay_channel_pda(&program, &vault, &channel_id).0;
    for split_recipient in [vault.to_bytes(), channel.to_bytes()] {
        let terms = ChannelTerms {
            channel_id,
            payee: payee.pubkey().to_bytes(),
            seg_root: [0x33; 32],
            release_commit: [0x34; 32],
            split_recipient,
            unit_price: 3,
            cap_ticks,
            split_bps: 1_000,
            log2_len: CHANNEL_LOG2_LEN,
            log2_chains: CHANNEL_LOG2_CHAINS,
        };
        let failed = send_tx_err(&mut env.svm, &[ix_open_pay_channel(&program, &owner.pubkey(), &vault, &terms)], &owner, &[&owner]);
        expect_custom(&failed, DreggError::VaultInvalid);
    }

    // A split recipient that has never held lamports, owed 10% of 3,000 lamports.
    let split_wallet = Address::new_unique();
    let (vault, channel_id, _, mut payer) =
        open_sol_channel(&mut env, &owner, &payee.pubkey(), split_wallet.to_bytes(), 1_000, 0x35);
    let payees = ChannelPayees {
        owner: owner.pubkey(),
        payee: payee.pubkey(),
        treasury: env.treasury_pk,
        split: Some(split_wallet),
        payee_authority: payee.pubkey(),
    };
    let (payee_before, treasury_before) = (lamports(&env.svm, &payee.pubkey()), lamports(&env.svm, &env.treasury_pk));
    let settle_args = channel_settle_args(&env, &vault, &channel_id, &mut payer, 1_000, None);
    let cranker = env.authority.insecure_clone();
    send_tx(&mut env.svm, &[ix_settle_pay_channel(&program, &vault, &channel_id, &payees, &settle_args, None)], &cranker, &[&cranker]);
    let split = split_payout(3_000, 1_000, DEFAULT_TREASURY_BPS).unwrap();
    assert!(split.split > 0 && split.split < 890_880, "the split share is below rent exemption");
    assert_eq!(lamports(&env.svm, &split_wallet), 0, "the empty wallet stays empty");
    assert_eq!(lamports(&env.svm, &payee.pubkey()), payee_before + split.payee + split.split);
    assert_eq!(lamports(&env.svm, &env.treasury_pk), treasury_before + split.fee);
    assert_eq!(user_vault(&env.svm, &vault).reserved_balance, u64::from(cap_ticks) * 3 - 3_000);
}

/// A split or royalty recipient the runtime cannot credit (here an executable program account)
/// never reverts the payout: its share goes to the payee of a channel settlement and to the
/// worker of a tab claim.
#[test]
fn executable_split_and_royalty_recipients_fold_into_the_payee() {
    let mut env = setup_env();
    let program = env.program_id;
    let executable = env.court_id;
    let exe = env.svm.get_account(&executable).unwrap();
    assert!(exe.executable && exe.lamports > 0);

    // Pay channel: 10% split to the executable account.
    let (owner, payee) = (Keypair::new(), Keypair::new());
    env.svm.airdrop(&owner.pubkey(), 5_000_000_000).unwrap();
    env.svm.airdrop(&payee.pubkey(), 1_000_000_000).unwrap();
    let (vault, channel_id, _, mut payer) =
        open_sol_channel(&mut env, &owner, &payee.pubkey(), executable.to_bytes(), 1_000, 0x37);
    let payees = ChannelPayees {
        owner: owner.pubkey(),
        payee: payee.pubkey(),
        treasury: env.treasury_pk,
        split: Some(executable),
        payee_authority: payee.pubkey(),
    };
    let (payee_before, treasury_before) = (lamports(&env.svm, &payee.pubkey()), lamports(&env.svm, &env.treasury_pk));
    let settle_args = channel_settle_args(&env, &vault, &channel_id, &mut payer, 1_000, None);
    let cranker = env.authority.insecure_clone();
    send_tx(&mut env.svm, &[ix_settle_pay_channel(&program, &vault, &channel_id, &payees, &settle_args, None)], &cranker, &[&cranker]);
    // The executable account is already rent-exempt, so only its creditability decides the fold.
    let split = split_payout(3_000, 1_000, DEFAULT_TREASURY_BPS).unwrap();
    assert!(split.split > 0);
    assert_eq!(lamports(&env.svm, &executable), exe.lamports, "the executable account is untouched");
    assert_eq!(lamports(&env.svm, &payee.pubkey()), payee_before + split.payee + split.split);
    assert_eq!(lamports(&env.svm, &env.treasury_pk), treasury_before + split.fee);

    // Tab claim: a model whose royalty key is the executable account.
    register_model(&mut env, 0x5151, 5120, 128, bonsai_column::ROOT);
    let authority = env.authority.insecure_clone();
    let terms = UpdateModelRecordArgs { creator_royalty_pubkey: executable.to_bytes(), royalty_bps: 500 };
    send_tx(&mut env.svm, &[ix_update_model_record(&program, &authority.pubkey(), 0x5151, &terms)], &authority, &[&authority]);
    let tab_owner = Keypair::new();
    env.svm.airdrop(&tab_owner.pubkey(), 5_000_000_000).unwrap();
    let worker_kp = env.operators[0].0.insecure_clone();
    let worker = worker_kp.pubkey();
    let worker_ed448_id = verified_node_id(&mut env, &worker_kp, 0x47);
    let mut tab = TabSession::new(&env, &tab_owner.pubkey(), &worker, worker_ed448_id, 7, 0x5151, 10_000, 100, 9, 2_000);
    open_tab(&mut env, &tab_owner, &worker, &tab, None);
    tab.stream(4_000);
    let tab_payees = TabPayees { worker, treasury: env.treasury_pk, royalty: executable };
    let (w_before, t_before, tab_before) =
        (lamports(&env.svm, &worker), lamports(&env.svm, &env.treasury_pk), lamports(&env.svm, &tab.tab));
    claim_voucher(&mut env, &tab, &worker, &tab_payees, None);
    let paid = 4_000 * 100;
    let model = ModelRecord::unpack(&env.svm.get_account(&model_pda(&program, 0x5151).0).unwrap().data).unwrap();
    let cfg = ProtocolConfig::unpack(&env.svm.get_account(&dreggference_sdk::config_pda(&program).0).unwrap().data).unwrap();
    let parts = dreggference_wire::protocol::compute_payment_split(paid, false, cfg.treasury_bps, model.royalty_bps).unwrap();
    assert!(parts.creator_royalty > 0);
    assert_eq!(lamports(&env.svm, &executable), exe.lamports);
    assert_eq!(lamports(&env.svm, &worker), w_before + parts.worker_payout + parts.creator_royalty);
    assert_eq!(lamports(&env.svm, &env.treasury_pk), t_before + parts.treasury_payout);
    assert_eq!(lamports(&env.svm, &tab.tab), tab_before - paid, "exact lamport conservation");
}

/// Tokens sent straight to a vault's token account cannot keep the owner from closing it.
#[test]
fn close_vault_sweeps_unsolicited_spl_dust_and_reclaims_the_token_account() {
    let mut env = setup_env();
    let program = env.program_id;
    let owner = Keypair::new();
    env.svm.airdrop(&owner.pubkey(), 5_000_000_000).unwrap();
    for (nonce, token_program) in [(0x41u8, token_program_address()), (0x42, token_2022_program_address())] {
        let mint = Address::new_unique();
        set_token_mint_in(&mut env.svm, token_program, mint, 6, COption::None);
        let token = TabToken { mint, token_program };
        let deposit = 1_000_000;
        let owner_at = create_token_account_in(&mut env.svm, token_program, mint, owner.pubkey(), deposit);
        let args = OpenVaultArgs { nonce: [nonce; 32], deposit, decimals: 6 };
        let vault = user_vault_pda(&program, &owner.pubkey(), &args.nonce).0;
        let vault_token = vault_token_pda(&program, &vault).0;
        send_tx(&mut env.svm, &[ix_open_vault(&program, &owner.pubkey(), &args, Some((token, owner_at)))], &owner, &[&owner]);

        // Unsolicited dust lands in the vault's token account, outside the vault's books.
        let dust = 777;
        let mut account = env.svm.get_account(&vault_token).unwrap();
        let mut state = TokenAccountState::unpack(&account.data[..TokenAccountState::LEN]).unwrap();
        state.amount += dust;
        TokenAccountState::pack(state, &mut account.data[..TokenAccountState::LEN]).unwrap();
        env.svm.set_account(vault_token, account).unwrap();
        assert_eq!(user_vault(&env.svm, &vault).free_balance, deposit);

        let lamports_before = lamports(&env.svm, &owner.pubkey());
        send_tx(&mut env.svm, &[ix_close_vault(&program, &owner.pubkey(), &vault, Some((token, owner_at)))], &owner, &[&owner]);
        assert!(is_closed(&env.svm, &vault) && is_closed(&env.svm, &vault_token));
        assert_eq!(token_balance(&env.svm, &owner_at), deposit + dust, "the deposit and the dust return");
        assert!(lamports(&env.svm, &owner.pubkey()) > lamports_before, "both accounts' rent returns");
    }
}

/// `UPDATE_CONFIG` and `UPDATE_MODEL_RECORD` answer only to their authorities and hold the same
/// bounds `INIT_CONFIG` and `REGISTER_MODEL` do.
#[test]
fn update_config_and_model_record_are_authority_gated_and_bounded() {
    let mut env = setup_env();
    let program = env.program_id;
    let authority = env.authority.insecure_clone();
    let stranger = Keypair::new();
    env.svm.airdrop(&stranger.pubkey(), 1_000_000_000).unwrap();
    let cfg_addr = dreggference_sdk::config_pda(&program).0;
    let cfg = |svm: &LiteSVM| ProtocolConfig::unpack(&svm.get_account(&cfg_addr).unwrap().data).unwrap();
    let before = cfg(&env.svm);
    let window = 2_000;
    let next_authority = Keypair::new();
    let good = UpdateConfigArgs {
        new_authority: next_authority.pubkey().to_bytes(),
        builder_treasury: [0x77; 32],
        treasury_bps: 300,
        slash_bps: 5_000,
        unbond_slots: ProtocolConfig::min_required_unbond_slots(window).unwrap(),
        challenge_window_slots: window,
        max_bond_cap: before.max_bond_cap,
        min_operator_bond: before.min_operator_bond * 2,
    };

    let failed = send_tx_err(&mut env.svm, &[ix_update_config(&program, &stranger.pubkey(), &good)], &stranger, &[&stranger]);
    expect_custom(&failed, DreggError::Unauthorized);
    for bad in [
        UpdateConfigArgs { unbond_slots: good.unbond_slots - 1, ..good },
        UpdateConfigArgs { builder_treasury: [0; 32], ..good },
        UpdateConfigArgs { new_authority: [0; 32], ..good },
        UpdateConfigArgs { slash_bps: 0, ..good },
        UpdateConfigArgs { min_operator_bond: good.max_bond_cap + 1, ..good },
        // GLM-PE-A-2b: a window too short to open a dispute in.
        UpdateConfigArgs { challenge_window_slots: 1, unbond_slots: ProtocolConfig::min_required_unbond_slots(1).unwrap(), ..good },
    ] {
        let failed = send_tx_err(&mut env.svm, &[ix_update_config(&program, &authority.pubkey(), &bad)], &authority, &[&authority]);
        expect_custom(&failed, DreggError::InvalidBpsConfig);
    }
    send_tx(&mut env.svm, &[ix_update_config(&program, &authority.pubkey(), &good)], &authority, &[&authority]);
    let after = cfg(&env.svm);
    assert_eq!(
        (after.authority, after.builder_treasury, after.challenge_window_slots, after.min_operator_bond),
        (good.new_authority, good.builder_treasury, window, good.min_operator_bond)
    );
    assert_eq!(
        (after.dregg_mint, after.col_dispute_program_id, after.dregg_decimals, after.bump),
        (before.dregg_mint, before.col_dispute_program_id, before.dregg_decimals, before.bump),
        "the mint and the court never change"
    );
    // The old authority is retired.
    let failed = send_tx_err(&mut env.svm, &[ix_update_config(&program, &authority.pubkey(), &good)], &authority, &[&authority]);
    expect_custom(&failed, DreggError::Unauthorized);

    // Model royalty terms: the authority sets them, the creator only moves and lowers its own.
    env.authority = next_authority.insecure_clone();
    env.svm.airdrop(&next_authority.pubkey(), 10_000_000_000).unwrap();
    let invalid = RegisterModelArgs {
        model_id: 0x5150,
        ptq1_merkle_root: [0x5A; 32],
        dim_m: 1,
        dim_k: 5120,
        dim_n: 128,
        dim_r: 128,
        num_layers: 1,
        block_admissible_flag: 1,
        creator_royalty_pubkey: [0; 32],
        royalty_bps: 1,
    };
    let ix = dreggference_sdk::ix_register_model(&program, &next_authority.pubkey(), &invalid);
    let failed = send_tx_err(&mut env.svm, &[ix], &next_authority, &[&next_authority]);
    expect_custom(&failed, DreggError::InvalidBpsConfig);
    assert!(env.svm.get_account(&model_pda(&program, invalid.model_id).0).is_none());
    register_model(&mut env, 0x5150, 5120, 128, [0x5A; 32]);
    let model_addr = model_pda(&program, 0x5150).0;
    let model = |svm: &LiteSVM| ModelRecord::unpack(&svm.get_account(&model_addr).unwrap().data).unwrap();
    let creator = Keypair::new();
    env.svm.airdrop(&creator.pubkey(), 1_000_000_000).unwrap();
    let terms = UpdateModelRecordArgs { creator_royalty_pubkey: creator.pubkey().to_bytes(), royalty_bps: 500 };
    let failed = send_tx_err(&mut env.svm, &[ix_update_model_record(&program, &stranger.pubkey(), 0x5150, &terms)], &stranger, &[&stranger]);
    expect_custom(&failed, DreggError::Unauthorized);
    let zero = UpdateModelRecordArgs { creator_royalty_pubkey: [0; 32], ..terms };
    let ix = ix_update_model_record(&program, &next_authority.pubkey(), 0x5150, &zero);
    let failed = send_tx_err(&mut env.svm, &[ix], &next_authority, &[&next_authority]);
    expect_custom(&failed, DreggError::InvalidBpsConfig);
    assert_eq!(model(&env.svm).royalty_bps, 0);
    send_tx(&mut env.svm, &[ix_update_model_record(&program, &next_authority.pubkey(), 0x5150, &terms)], &next_authority, &[&next_authority]);
    assert_eq!((model(&env.svm).creator_royalty_pubkey, model(&env.svm).royalty_bps), (terms.creator_royalty_pubkey, 500));
    let raise = UpdateModelRecordArgs { royalty_bps: 501, ..terms };
    let failed = send_tx_err(&mut env.svm, &[ix_update_model_record(&program, &creator.pubkey(), 0x5150, &raise)], &creator, &[&creator]);
    expect_custom(&failed, DreggError::InvalidBpsConfig);
    let moved = UpdateModelRecordArgs { creator_royalty_pubkey: [0x66; 32], royalty_bps: 400 };
    send_tx(&mut env.svm, &[ix_update_model_record(&program, &creator.pubkey(), 0x5150, &moved)], &creator, &[&creator]);
    let rec = model(&env.svm);
    assert_eq!((rec.creator_royalty_pubkey, rec.royalty_bps, rec.ptq1_merkle_root), ([0x66; 32], 400, [0x5A; 32]));
}

/// An operator cannot register an `OperatorNodeIdentity` without an `ML-DSA-44` pin: every slash
/// path verifies its attestation under that pin, so an unpinned identity would serve unslashable.
#[test]
fn register_node_id_refuses_an_all_zero_mldsa44_pin() {
    use dreggference_sdk::ed448_slash::{ix_register_operator_node_id, node_id_pda, register_node_id_args};
    use dreggference_wire::dregg_id::ed448::Ed448SigningKey;
    let mut env = setup_env();
    let program = env.program_id;
    let op = env.operators[1].0.insecure_clone();
    let sk = Ed448SigningKey::from_seed([0x73; 57]);
    let args = register_node_id_args(&op.pubkey(), &sk, [0x44; 56], [0x73; 32], [0u8; 32]);
    let failed = send_tx_err(&mut env.svm, &[ix_register_operator_node_id(&program, &op.pubkey(), &args)], &op, &[&op]);
    expect_custom(&failed, DreggError::InvalidInstruction);
    assert!(env.svm.get_account(&node_id_pda(&program, &op.pubkey()).0).map_or(true, |a| a.data.is_empty()));
}
