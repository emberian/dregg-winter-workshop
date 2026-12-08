// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Compiled-SBF end-to-end LiteSVM suite for the zero-alloc (`0 B` heap) programs:
//! `dreggference_program.so` and `dreggference_col_dispute.so` (`Dispute58`).

use std::path::PathBuf;

use dreggference_sdk::bond_dispute::{
    bond_dispute_record_pda, ix_open_bond_dispute, ix_release_bond_dispute, ix_settle_bond_slash,
    ix_stream_receipt_sig, opslash_pda,
};
use dreggference_sdk::pool_tab::{
    anon_pool_open_lookup_addresses, build_open_anon_pool_v0_tx,
    encode_address_lookup_table_account, ix_open_anon_pool_tab, ix_verified_open_attestation,
    pool_payword_chain, pool_tab_address, ADDRESS_LOOKUP_TABLE_PROGRAM_ID,
};
use dreggference_sdk::pq_receipt::{
    ix_close_mldsa_receipt_job, ix_open_mldsa_receipt_job, ix_step_mldsa_receipt_job,
    ixs_write_mldsa_receipt_job, mldsa_job_pda,
};
use dreggference_sdk::pq_tab::{
    compounding_worker_payee, ix_claim_pq_tab_ticks, ix_finalize_tab_expiry,
    ix_initiate_tab_expiry, ix_open_pq_tab, pq_tab_chain_id, pq_tab_claim_checkpoints, pq_tab_pda,
    pq_tab_vault_pda, tab_token, TabPayees, TabToken,
};
use dreggference_sdk::{
    anon_pool_pda, anon_pool_vault_pda, config_pda, d58_open_statement_message,
    d58_standalone_pda, dispute58_program_pda, dregg_mint_address, ix_advance_operator_epoch,
    ix_bond_operator,
    ix_compute_unit_limit, ix_d58_challenger_pick_chunk, ix_d58_close_dispute, ix_d58_open_dispute,
    ix_d58_open_statement_sig, ix_d58_resolve_case_b_step, ix_d58_select_case_b,
    ix_d58_worker_open_y, ix_d58_worker_post_coarse, ix_d58_worker_post_fine,
    ix_deposit_anon_pool_leaf, ix_dispute_winning_tile, ix_init_config, ix_register_model,
    ix_register_stream_model, ix_request_unbond, ix_rotate_pool_attester, ix_withdraw_unbond,
    ixs_init_anon_pool, loader_program_address, model_pda, operator_bond_pda, operator_vault_pda,
    pool_nullifier_pda, program_data_address, registry_pda, token_2022_program_address,
    token_program_address, D58OpenDisputeArgs,
};
use dreggference_wire::anon_pool::{
    spend_ticket_nonce, AnonPoolState, InitAnonPoolArgs, OpenAnonPoolTabArgs, PoolAttester,
    PoolOpenClaim, PoolQuorumPolicy, RotatePoolAttesterArgs, ANON_POOL_DEPTH,
};
const POOL_VENDOR_INTEL_TDX: u8 = 1;
const POOL_VENDOR_AMD_SEV_SNP: u8 = 2;
const POOL_VENDOR_AWS_NITRO: u8 = 3;
fn pack_attesters(entries: &[PoolAttester]) -> Vec<u8> {
    let mut out = Vec::with_capacity(entries.len() * 33);
    for e in entries {
        out.extend_from_slice(&e.key);
        out.push(e.vendor);
    }
    out
}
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
    OperatorBond, OperatorRegistry, ProtocolConfig, RegisterModelArgs, RegisterStreamModelArgs,
    COLUMN_REVIEW_SLOTS, DEFAULT_SLASH_BPS, DEFAULT_TREASURY_BPS, ED448_FRAUD_FINDER_BPS,
    NATIVE_SOL_MINT,
};
use dreggference_wire::receipt::{
    manifest_tree, qauth_message, sha256, stream_attest_message, ManifestEntry, ManifestProof,
    OpenBondDisputeArgs, StreamReceipt,
};
use dreggference_wire::tab_escrow::{
    ClaimPqTabArgs, OpenPqTabArgs, PoolTabTerms, TabEscrow, TabEscrowStatus, MAX_CLAIM_STEP_TICKS,
    MIN_CLAIM_GRACE_SLOTS,
};
use dreggference_wire::mldsa44::{derive_mldsa44_seed, WORKER_MLDSA44_SEED_DOMAIN};
use dreggference_wire::pq_receipt::{
    job as mldsa_job, job_state as mldsa_job_state, PqAttestation, STREAM_RECEIPT_MLDSA44_CTX,
};
use dreggference_wire::tab_voucher::{payword_iterate, CheckpointedTabPayer, TabTickVerifier};
use ed25519_dalek::{Signer as EdSigner, SigningKey};
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_message::{AddressLookupTableAccount, Message};
use solana_program_option::COption;
use solana_program_pack::Pack;
use solana_signer::Signer;
use solana_transaction::Transaction;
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
        _ => None,
    };
    if let Some(k) = env_key {
        if let Some(p) = std::env::var_os(k) {
            let pb = PathBuf::from(p);
            assert!(pb.exists(), "env {k} points to missing {}", pb.display());
            return pb;
        }
    }
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../target/deploy")
        .join(name);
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
}

fn kp_signing_key(kp: &Keypair) -> SigningKey {
    let seed: [u8; 32] = kp.to_bytes()[..32].try_into().unwrap();
    SigningKey::from_bytes(&seed)
}

fn send_tx(svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair, signers: &[&Keypair]) -> u64 {
    svm.expire_blockhash();
    let bh = svm.latest_blockhash();
    let msg = Message::new_with_blockhash(ixs, Some(&payer.pubkey()), &bh);
    let tx = Transaction::new(signers, msg, bh);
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
    let msg = Message::new_with_blockhash(ixs, Some(&payer.pubkey()), &bh);
    let tx = Transaction::new(signers, msg, bh);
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
    }
}

fn register_model(env: &mut TestEnv, model_id: u64, k: u32, n: u32, root: [u8; 32]) -> u64 {
    send_tx(
        &mut env.svm,
        &[ix_register_model(
            &env.program_id,
            &env.authority.pubkey(),
            &RegisterModelArgs {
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
    let (pk, sk) = operator_mldsa44(ed448_seed);
    let sig = qsag_cred::ml_dsa_sign_deterministic(
        &sk,
        &stream_attest_message(receipt_digest),
        STREAM_RECEIPT_MLDSA44_CTX,
    )
    .unwrap();
    PqAttestation {
        pk: pk.try_into().unwrap(),
        signature: sig.try_into().unwrap(),
    }
}

/// `ML-DSA-44` rows per `STEP_MLDSA_RECEIPT_JOB` transaction.
const PQ_ROWS_PER_STEP: u8 = 1;

/// Open `challenger`'s `ML-DSA-44` job for `(operator, receipt_digest)` and stage `att` in it.
fn stage_receipt_pq(
    svm: &mut LiteSVM,
    program: &Address,
    challenger: &Keypair,
    operator: &Address,
    receipt_digest: &[u8; 32],
    att: &PqAttestation,
) {
    let owner = challenger.pubkey();
    send_tx(svm, &[ix_open_mldsa_receipt_job(program, &owner, operator, receipt_digest)], challenger, &[challenger]);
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
    stage_receipt_pq(svm, program, challenger, operator, receipt_digest, att);
    let job = mldsa_job_pda(program, receipt_digest, &challenger.pubkey());
    let mut cus = Vec::new();
    for _ in 0..8 {
        let state = svm.get_account(&job).unwrap().data[mldsa_job::STATE];
        if state == mldsa_job_state::ACCEPTED || state == mldsa_job_state::REJECTED {
            return (state, cus);
        }
        let step = ix_step_mldsa_receipt_job(program, &challenger.pubkey(), operator, receipt_digest, PQ_ROWS_PER_STEP);
        let cu = send_tx(svm, &[ix_compute_unit_limit(1_400_000), step], challenger, &[challenger]);
        assert!(cu <= 1_350_000, "ML-DSA-44 step used {cu} CU");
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
        let err = send_tx_err(
            &mut svm,
            &[ix_init_config(
                &program_id,
                &auth.pubkey(),
                &InitConfigArgs {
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
                },
            )],
            &auth,
            &[&auth],
        );
        expect_custom(&err, DreggError::InvalidAccountData);
    }

    // 2. Reputation scaling, Sybil cap, unbond cooldown & withdrawal.
    let mut env = setup_env();
    let cfg = ProtocolConfig::unpack(&env.svm.get_account(&config_pda(&env.program_id).0).unwrap().data).unwrap();
    assert_eq!(cfg.active_operator_count, 2);
    let reg = OperatorRegistry::unpack(&env.svm.get_account(&registry_pda(&env.program_id).0).unwrap().data).unwrap();
    assert_eq!(reg.count, 2);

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

    let receipt = StreamReceipt {
        tab: [0u8; 32],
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

    // Adversarial Falsifier S2a (Post-Verdict Slash-Evasion & Bond-Theft Race):
    // Warp clock past `record.deadline_slot` (`COLUMN_REVIEW_SLOTS`) AFTER `SlashWorker` verdict!
    // Guilty worker attempting `RELEASE_BOND_DISPUTE` MUST FAIL with `ChallengeWindowActive`!
    warp_slot(&mut env.svm, 200 + COLUMN_REVIEW_SLOTS + 5);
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

    // Challenger settles 50/50 slash (`50B * 50% = 25B` total: `12.5B` challenger, `12.5B` treasury).
    let tre_before = token_balance(&env.svm, &env.treasury_dregg);
    let slash_cu = send_tx(
        &mut env.svm,
        &[ix_settle_bond_slash(
            &env.program_id,
            &challenger.pubkey(),
            &challenger.pubkey(),
            &worker_kp.pubkey(),
            &cpi_pda,
            &digest,
            &challenger_dregg,
            &env.treasury_dregg,
            &dregg_mint_address(),
        )],
        &challenger,
        &[&challenger],
    );
    println!("CU[settle_bond_slash 50/50]: {slash_cu}");
    assert_eq!(token_balance(&env.svm, &challenger_dregg), 12_500_000_000);
    assert_eq!(
        token_balance(&env.svm, &env.treasury_dregg) - tre_before,
        12_500_000_000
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
    warp_slot(&mut env.svm, stall_slot + COLUMN_REVIEW_SLOTS + 5);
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

    // Honest dispute on matrix #0 of the 401-matrix manifest -> CPI Dispute58 -> slash 50/50!
    let good_ixs = open_ixs(&bond_args(Some(ManifestProof {
        entry: entries[0],
        path: path_0,
    })));
    let disp_cu = send_tx(&mut env.svm, &good_ixs, &opener, &[&opener]);
    println!("CU[open_bond_dispute ModelManifest 401-mat Dispute58]: {disp_cu}");
    fix0.drive_case_b_on_svm(&mut env.svm, &env.court_id, &cpi_case, &worker_kp, &opener);
    send_tx(
        &mut env.svm,
        &[ix_settle_bond_slash(
            &env.program_id,
            &opener.pubkey(),
            &opener.pubkey(),
            &worker_kp.pubkey(),
            &cpi_case,
            &digest,
            &opener_dregg,
            &env.treasury_dregg,
            &dregg_mint_address(),
        )],
        &opener,
        &[&opener],
    );
    assert_eq!(token_balance(&env.svm, &opener_dregg), 12_500_000_000);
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

/// Register and verify `op`'s `OperatorNodeIdentity` on a bare `svm`. Returns its `OperatorId`.
fn verified_node_id_on(svm: &mut LiteSVM, program_id: &Address, op: &Keypair, seed: u8) -> [u8; 32] {
    use dreggference_sdk::ed448_slash::{
        ix_finalize_node_id, ix_register_operator_node_id, ix_step_ed448, pop_job_pda,
        register_node_id_args,
    };
    use dreggference_wire::dregg_id::ed448::Ed448SigningKey;
    use dreggference_wire::dregg_id::node::OperatorId;
    use dreggference_wire::ed448_slash::{job_state, Ed448Job};
    let sk = Ed448SigningKey::from_seed([seed; 57]);
    let pq_root = [seed; 32];
    let args = register_node_id_args(&op.pubkey(), &sk, [0x44; 56], pq_root, mldsa44_pk_hash(&[seed; 57]));
    // Every transaction of an Ed448 job asks for the full per-transaction compute budget.
    let send = |svm: &mut LiteSVM, ix: Instruction| {
        send_tx(svm, &[ix_compute_unit_limit(ed448_slash_e2e::TX_CU_LIMIT), ix], op, &[op])
    };
    send(svm, ix_register_operator_node_id(program_id, &op.pubkey(), &args));
    let job = pop_job_pda(program_id, &op.pubkey());
    let state = |svm: &LiteSVM| Ed448Job::read_header(&svm.get_account(&job).unwrap().data).unwrap().state;
    for _ in 0..64 {
        if state(svm) != job_state::RUNNING {
            break;
        }
        send(svm, ix_step_ed448(program_id, &op.pubkey(), &job, None));
    }
    assert_eq!(state(svm), job_state::ACCEPTED);
    send(svm, ix_finalize_node_id(program_id, &op.pubkey(), &op.pubkey()));
    OperatorId::derive(&sk.verifying_key(), &pq_root).0
}

/// The payer side of one `OPEN_ANON_POOL_TAB`: the compact terms to submit, the escrow address
/// the claim must name, and the `PayWord` chain bound to the pool-derived `payword_id`.
struct PoolTabOpen {
    tab: Address,
    terms: PoolTabTerms,
    chain_id: [u8; 32],
    payer: CheckpointedTabPayer,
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
    PoolTabOpen { tab, terms, chain_id, payer }
}

fn sign_open_claim(
    claim: &PoolOpenClaim,
    signers: &[&SigningKey],
) -> Vec<([u8; 32], [u8; 64])> {
    let msg = claim.verified_open_message();
    signers
        .iter()
        .map(|sk| (sk.verifying_key().to_bytes(), sk.sign(&msg).to_bytes()))
        .collect()
}

#[test]
fn anon_pool_e2e_v0_alt_k5_rotation_and_cu_bench() {
    let mut env = setup_env();
    warp_slot(&mut env.svm, 100);
    register_model(&mut env, 1, 5120, 128, [0x11; 32]);
    let worker_kp = env.operators[0].0.insecure_clone();
    let worker_ed448_id = verified_node_id(&mut env, &worker_kp, 0x51);
    let depositor = Keypair::new();
    env.svm.airdrop(&depositor.pubkey(), 20_000_000_000).unwrap();
    let relayer = Keypair::new();
    env.svm.airdrop(&relayer.pubkey(), 10_000_000_000).unwrap();

    // Adversarial Falsifier S4: `INIT_ANON_POOL` with mathematically uncompletable `M == k` (`k=3, M=3`)
    // MUST be rejected on-chain instead of bricking the pool PDA!
    let att_sks: Vec<SigningKey> = (0..8u8)
        .map(|i| SigningKey::from_bytes(&[0xA0 + i; 32]))
        .collect();
    let bad_roster = pack_attesters(&[
        PoolAttester { key: att_sks[0].verifying_key().to_bytes(), vendor: POOL_VENDOR_INTEL_TDX },
        PoolAttester { key: att_sks[1].verifying_key().to_bytes(), vendor: POOL_VENDOR_AMD_SEV_SNP },
        PoolAttester { key: att_sks[2].verifying_key().to_bytes(), vendor: POOL_VENDOR_AWS_NITRO },
    ]);
    let bad_init = ixs_init_anon_pool(
        &env.program_id,
        &env.authority.pubkey(),
        &InitAnonPoolArgs {
            pool_id: [0xBA; 32],
            payment_mint: NATIVE_SOL_MINT,
            qsag_vault: [0u8; 32],
            denomination: 1_000_000,
            depth: ANON_POOL_DEPTH as u8,
            policy: PoolQuorumPolicy {
                threshold_k: 3,
                num_attesters: 3,
                max_per_vendor: 1,
            },
            attesters: &bad_roster,
        },
    );
    let m_eq_k_err = send_tx_err(&mut env.svm, &bad_init, &env.authority, &[&env.authority]);
    expect_custom(&m_eq_k_err, DreggError::AnonPoolInvalidAttesters);

    // 1. Initialize `(k = 2, M = 3, max_per_vendor = 1)` pool, deposit, open, and test ROTATE_POOL_ATTESTER!
    let pool_id = [0x33; 32];
    let denom = 2_000_000u64;
    let roster_3 = pack_attesters(&[
        PoolAttester { key: att_sks[0].verifying_key().to_bytes(), vendor: POOL_VENDOR_INTEL_TDX },
        PoolAttester { key: att_sks[1].verifying_key().to_bytes(), vendor: POOL_VENDOR_AMD_SEV_SNP },
        PoolAttester { key: att_sks[2].verifying_key().to_bytes(), vendor: POOL_VENDOR_AWS_NITRO },
    ]);
    for ix in ixs_init_anon_pool(
        &env.program_id,
        &env.authority.pubkey(),
        &InitAnonPoolArgs {
            pool_id,
            payment_mint: NATIVE_SOL_MINT,
            qsag_vault: [0u8; 32],
            denomination: denom,
            depth: ANON_POOL_DEPTH as u8,
            policy: PoolQuorumPolicy {
                threshold_k: 2,
                num_attesters: 3,
                max_per_vendor: 1,
            },
            attesters: &roster_3,
        },
    ) {
        send_tx(&mut env.svm, &[ix], &env.authority, &[&env.authority]);
    }
    let dep_cu = send_tx(
        &mut env.svm,
        &[ix_deposit_anon_pool_leaf(
            &env.program_id,
            &depositor.pubkey(),
            &pool_id,
            [0x11; 32],
        )],
        &depositor,
        &[&depositor],
    );
    println!("CU[deposit_anon_pool_leaf d=20]: {dep_cu}");
    let pool_root = {
        let acct = env.svm.get_account(&anon_pool_pda(&env.program_id, &pool_id).0).unwrap();
        AnonPoolState::load(&acct.data).unwrap().current_root()
    };

    // Deposit a second leaf so we can test rotation + second open.
    send_tx(
        &mut env.svm,
        &[ix_deposit_anon_pool_leaf(
            &env.program_id,
            &depositor.pubkey(),
            &pool_id,
            [0x22; 32],
        )],
        &depositor,
        &[&depositor],
    );

    // Negative rotation check: changing attester[1]'s vendor to TDX (same as attester[0]) would
    // leave only {TDX, TDX, Nitro} which fails 1-vendor-loss liveness for (k=2, max_per_vendor=1)!
    let bad_rot = ix_rotate_pool_attester(
        &env.program_id,
        &env.authority.pubkey(),
        &RotatePoolAttesterArgs {
            pool_id,
            old_attester: att_sks[1].verifying_key().to_bytes(),
            new_attester: PoolAttester {
                key: att_sks[7].verifying_key().to_bytes(),
                vendor: POOL_VENDOR_INTEL_TDX,
            },
        },
    );
    let rot_err = send_tx_err(&mut env.svm, &[bad_rot], &env.authority, &[&env.authority]);
    expect_custom(&rot_err, DreggError::AnonPoolInvalidAttesters);

    // Valid rotation: replace attester[1] (AMD SNP) with att_sks[7] (AMD SNP).
    let rot_cu = send_tx(
        &mut env.svm,
        &[ix_rotate_pool_attester(
            &env.program_id,
            &env.authority.pubkey(),
            &RotatePoolAttesterArgs {
                pool_id,
                old_attester: att_sks[1].verifying_key().to_bytes(),
                new_attester: PoolAttester {
                    key: att_sks[7].verifying_key().to_bytes(),
                    vendor: POOL_VENDOR_AMD_SEV_SNP,
                },
            },
        )],
        &env.authority,
        &[&env.authority],
    );
    println!("CU[rotate_pool_attester]: {rot_cu}");

    // Open signed by rotated-OUT att_sks[1] MUST FAIL!
    let expiry_slot = env.svm.get_sysvar::<Clock>().slot + 500;
    let make_open = |nullifier: [u8; 32], tag: u8, signers: &[&SigningKey]| {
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
            depth: ANON_POOL_DEPTH as u8,
            pool_root,
            ticket_nonce: spend_ticket_nonce(&pool_id),
            nullifier,
            chan_nym: [0x50 + tag; 32],
            channel_pda: open.tab.to_bytes(),
            amount: denom,
        };
        let args = OpenAnonPoolTabArgs { claim, terms: open.terms, refund_owner: refund.to_bytes() };
        let sigs = sign_open_claim(&claim, signers);
        let att_ix = ix_verified_open_attestation(&sigs, 1).unwrap();
        (att_ix, args, open, refund)
    };
    let open_ix = |args: &OpenAnonPoolTabArgs| {
        ix_open_anon_pool_tab(&env.program_id, &relayer.pubkey(), &worker_kp.pubkey(), args)
    };
    let (bad_att, bad_args, _, _) = make_open([0x91; 32], 1, &[&att_sks[0], &att_sks[1]]);
    let bad_open = open_ix(&bad_args);
    let old_key_err = send_tx_err(&mut env.svm, &[bad_att, bad_open], &relayer, &[&relayer]);
    expect_custom(&old_key_err, DreggError::AnonPoolUnattestedOpen);

    // Under an honestly attested claim, a relayer that swaps the PayWord root, the tick count,
    // or the refund recipient names terms the claimed escrow address does not commit to.
    let (good_att, good_args, mut good, refund) =
        make_open([0x92; 32], 2, &[&att_sks[0], &att_sks[7]]);
    for swapped in [
        OpenAnonPoolTabArgs {
            terms: PoolTabTerms { pay_root: [0xEE; 32], ..good_args.terms },
            ..good_args
        },
        OpenAnonPoolTabArgs {
            terms: PoolTabTerms { max_ticks: 500, ..good_args.terms },
            ..good_args
        },
        OpenAnonPoolTabArgs { refund_owner: relayer.pubkey().to_bytes(), ..good_args },
    ] {
        let ixs = [good_att.clone(), open_ix(&swapped)];
        let err = send_tx_err(&mut env.svm, &ixs, &relayer, &[&relayer]);
        expect_custom(&err, DreggError::InvalidPda);
    }

    // Open signed by rotated-IN att_sks[7] + att_sks[0] SUCCEEDS!
    let good_ixs = [good_att, open_ix(&good_args)];
    let open_k2_cu = send_tx(&mut env.svm, &good_ixs, &relayer, &[&relayer]);
    println!("CU[open_anon_pool_tab k=2 after rotation]: {open_k2_cu}");
    assert!(env
        .svm
        .get_account(&pool_nullifier_pda(&env.program_id, &pool_id, &[0x92; 32]).0)
        .is_some());
    let escrow = tab_escrow(&env.svm, &good.tab);
    assert_eq!(escrow.payer, refund.to_bytes());
    assert_eq!(escrow.remaining_deposit(), Ok(denom));
    assert_ne!(escrow.payword_id, good.tab.to_bytes(), "bound to the pool spend, not the address");
    assert_eq!(escrow.chain_id, good.chain_id);

    // The payer's chain, built before the escrow address existed, pays the worker from it.
    let unit_price = denom / 1_000;
    let mut verifier = TabTickVerifier::new(
        escrow.payword_id,
        escrow.allowance_id,
        escrow.chain_id,
        escrow.pay_root,
        1_000,
        unit_price,
        MAX_CLAIM_STEP_TICKS,
    )
    .unwrap();
    for _ in 0..40 {
        verifier.verify_tick(&good.payer.next_tick().unwrap()).unwrap();
    }
    let payees = TabPayees {
        worker: worker_kp.pubkey(),
        treasury: env.treasury_pk,
        royalty: env.treasury_pk,
    };
    let worker_before = lamports(&env.svm, &worker_kp.pubkey());
    for c in pq_tab_claim_checkpoints(&escrow.chain_id, 0, &verifier.current_voucher()) {
        let ix = ix_claim_pq_tab_ticks(&env.program_id, &good.tab, &worker_kp.pubkey(), 1, &payees, None, &c);
        send_tx(&mut env.svm, &[ix_compute_unit_limit(1_400_000), ix], &relayer, &[&relayer]);
    }
    assert_eq!(tab_escrow(&env.svm, &good.tab).settled_tick, 40);
    assert_eq!(
        lamports(&env.svm, &worker_kp.pubkey()),
        worker_before + 40 * unit_price * 85 / 100,
        "85% of the gross payout in lamports"
    );

    // 2. Live `v0` Address Lookup Table `k = 5, M = 7` execution on compiled `dreggference_program.so`!
    let pool_k5 = [0x55; 32];
    let vendors_7 = [
        POOL_VENDOR_INTEL_TDX,
        POOL_VENDOR_INTEL_TDX,
        POOL_VENDOR_AMD_SEV_SNP,
        POOL_VENDOR_AMD_SEV_SNP,
        POOL_VENDOR_AWS_NITRO,
        POOL_VENDOR_AWS_NITRO,
        4u8,
    ];
    let roster_7: Vec<PoolAttester> = (0..7)
        .map(|i| PoolAttester {
            key: att_sks[i].verifying_key().to_bytes(),
            vendor: vendors_7[i],
        })
        .collect();
    let roster_7_bytes = pack_attesters(&roster_7);
    for ix in ixs_init_anon_pool(
        &env.program_id,
        &env.authority.pubkey(),
        &InitAnonPoolArgs {
            pool_id: pool_k5,
            payment_mint: NATIVE_SOL_MINT,
            qsag_vault: [0u8; 32],
            denomination: denom,
            depth: ANON_POOL_DEPTH as u8,
            policy: PoolQuorumPolicy {
                threshold_k: 5,
                num_attesters: 7,
                max_per_vendor: 2,
            },
            attesters: &roster_7_bytes,
        },
    ) {
        send_tx(&mut env.svm, &[ix], &env.authority, &[&env.authority]);
    }
    send_tx(
        &mut env.svm,
        &[ix_deposit_anon_pool_leaf(
            &env.program_id,
            &depositor.pubkey(),
            &pool_k5,
            [0x55; 32],
        )],
        &depositor,
        &[&depositor],
    );
    let root_k5 = {
        let acct = env.svm.get_account(&anon_pool_pda(&env.program_id, &pool_k5).0).unwrap();
        AnonPoolState::load(&acct.data).unwrap().current_root()
    };

    // Install active on-chain Address Lookup Table in LiteSVM and execute real `VersionedTransaction::V0`!
    let alt_key = Keypair::new().pubkey();
    let alt_addrs =
        anon_pool_open_lookup_addresses(&env.program_id, &pool_k5, 1, &worker_kp.pubkey());
    let alt_data = encode_address_lookup_table_account(&alt_addrs);
    let alt_rent = env.svm.minimum_balance_for_rent_exemption(alt_data.len());
    env.svm
        .set_account(
            alt_key,
            Account {
                lamports: alt_rent,
                data: alt_data,
                owner: ADDRESS_LOOKUP_TABLE_PROGRAM_ID,
                executable: false,
                rent_epoch: 0,
            },
        )
        .unwrap();

    let refund_k5 = Keypair::new().pubkey();
    let open_k5 = pool_tab_open(
        &env.program_id,
        &pool_k5,
        &[0x95; 32],
        denom,
        &refund_k5,
        &worker_kp.pubkey(),
        &worker_ed448_id,
        expiry_slot,
    );
    let claim_k5 = PoolOpenClaim {
        pool_id: pool_k5,
        depth: ANON_POOL_DEPTH as u8,
        pool_root: root_k5,
        ticket_nonce: spend_ticket_nonce(&pool_k5),
        nullifier: [0x95; 32],
        chan_nym: [0x59; 32],
        channel_pda: open_k5.tab.to_bytes(),
        amount: denom,
    };
    let args_k5 = OpenAnonPoolTabArgs {
        claim: claim_k5,
        terms: open_k5.terms,
        refund_owner: refund_k5.to_bytes(),
    };
    // 5 vendor-diverse signers (2 TDX, 2 SNP, 1 Nitro -> satisfies k=5, max_per_vendor=2)
    let sigs_k5 = sign_open_claim(
        &claim_k5,
        &[&att_sks[0], &att_sks[1], &att_sks[2], &att_sks[3], &att_sks[4]],
    );
    let att_ix_k5 = ix_verified_open_attestation(&sigs_k5, 1).unwrap();
    let open_ix_k5 =
        ix_open_anon_pool_tab(&env.program_id, &relayer.pubkey(), &worker_kp.pubkey(), &args_k5);
    env.svm.expire_blockhash();
    let bh = env.svm.latest_blockhash();
    let (v0_tx, wire_k5) = build_open_anon_pool_v0_tx(
        &relayer,
        att_ix_k5,
        open_ix_k5,
        bh,
        Some(AddressLookupTableAccount {
            key: alt_key,
            addresses: alt_addrs,
        }),
    )
    .unwrap();
    assert!(wire_k5.len() <= 1232);
    let meta_k5 = env
        .svm
        .send_transaction(v0_tx)
        .unwrap_or_else(|e| panic!("v0 k=5 tx failed: {:?}\n{}", e.err, e.meta.logs.join("\n")));
    println!(
        "CU[open_anon_pool_tab v0_ALT k=5 M=7]: {} CU ({} B wire <= 1232 B MTU)",
        meta_k5.compute_units_consumed,
        wire_k5.len()
    );
    assert_eq!(tab_escrow(&env.svm, &open_k5.tab).payer, refund_k5.to_bytes());
    let vault_acct = env
        .svm
        .get_account(&anon_pool_vault_pda(&env.program_id, &pool_k5).0)
        .unwrap();
    assert_eq!(
        dreggference_wire::anon_pool::PoolVaultState::load(&vault_acct.data)
            .unwrap()
            .liability_lamports(),
        0
    );
}

/// Deterministic apples-to-apples LiteSVM CU benchmark compatible with BOTH baseline and optimized
/// `dreggference_program.so` (zero PDA-bump jitter).
#[test]
fn bench_anon_pool_open_cus_for_baseline_comparison() {
    let mut svm = LiteSVM::new();
    dreggference_node::channel::install_full_ed25519_precompile(&mut svm);
    let program_id = Address::new_from_array([0xD4; 32]);
    let court_id = Address::new_from_array([0xC4; 32]);
    svm.add_program_from_file(program_id, deploy_so("dreggference_program.so"))
        .unwrap();
    svm.add_program_from_file(court_id, deploy_so("dreggference_col_dispute.so"))
        .unwrap();
    warp_slot(&mut svm, 100);

    let authority = Keypair::new_from_array([0x01; 32]);
    svm.airdrop(&authority.pubkey(), 100_000_000_000).unwrap();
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
    let treasury_pk = Address::new_from_array([0x02; 32]);
    svm.airdrop(&treasury_pk, 1_000_000).unwrap();
    let _treasury_dregg = create_token_account(&mut svm, dregg_mint, treasury_pk, 0);
    send_tx(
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
    let worker_kp = Keypair::new_from_array([0x03; 32]);
    svm.airdrop(&worker_kp.pubkey(), 10_000_000_000).unwrap();
    let worker_ata = create_token_account(&mut svm, dregg_mint, worker_kp.pubkey(), 100_000_000_000);
    send_tx(
        &mut svm,
        &[ix_bond_operator(
            &program_id,
            &worker_kp.pubkey(),
            &worker_ata,
            &dregg_mint,
            50_000_000_000,
            true,
        )],
        &worker_kp,
        &[&worker_kp],
    );
    send_tx(
        &mut svm,
        &[ix_register_model(
            &program_id,
            &authority.pubkey(),
            &RegisterModelArgs {
                model_id: 1,
                ptq1_merkle_root: [0x11; 32],
                dim_m: 1,
                dim_k: 5120,
                dim_n: 128,
                dim_r: 128,
                num_layers: 1,
                block_admissible_flag: 1,
                creator_royalty_pubkey: treasury_pk.to_bytes(),
                royalty_bps: 0,
            },
        )],
        &authority,
        &[&authority],
    );
    let depositor = Keypair::new_from_array([0x04; 32]);
    svm.airdrop(&depositor.pubkey(), 20_000_000_000).unwrap();
    let relayer = Keypair::new_from_array([0x05; 32]);
    svm.airdrop(&relayer.pubkey(), 10_000_000_000).unwrap();

    let att_sks: Vec<SigningKey> = (0..3u8)
        .map(|i| SigningKey::from_bytes(&[0xB0 + i; 32]))
        .collect();
    let pool_id = [0x77; 32];
    let denom = 1_000_000u64;
    let roster = pack_attesters(&[
        PoolAttester { key: att_sks[0].verifying_key().to_bytes(), vendor: POOL_VENDOR_INTEL_TDX },
        PoolAttester { key: att_sks[1].verifying_key().to_bytes(), vendor: POOL_VENDOR_AMD_SEV_SNP },
        PoolAttester { key: att_sks[2].verifying_key().to_bytes(), vendor: POOL_VENDOR_AWS_NITRO },
    ]);
    for ix in ixs_init_anon_pool(
        &program_id,
        &authority.pubkey(),
        &InitAnonPoolArgs {
            pool_id,
            payment_mint: NATIVE_SOL_MINT,
            qsag_vault: [0u8; 32],
            denomination: denom,
            depth: ANON_POOL_DEPTH as u8,
            policy: PoolQuorumPolicy {
                threshold_k: 2,
                num_attesters: 3,
                max_per_vendor: 1,
            },
            attesters: &roster,
        },
    ) {
        send_tx(&mut svm, &[ix], &authority, &[&authority]);
    }
    let pool_pda = anon_pool_pda(&program_id, &pool_id).0;
    let vault_pda = anon_pool_vault_pda(&program_id, &pool_id).0;
    let mut root_at_64 = [0u8; 32];
    let mut root_at_66 = [0u8; 32];
    let mut root_at_225 = [0u8; 32];
    let mut root_newest = [0u8; 32];

    if std::env::var_os("DREGG_SEED_POOL_HOST").is_some() {
        // Used only when benchmarking the unmodified baseline `.so`, whose `DEPOSIT_ANON_POOL_LEAF`
        // crashes on mainnet-beta features because `sol_blake3` is unactivated.
        let mut pool_acc = svm.get_account(&pool_pda).unwrap();
        let mut vault_acc = svm.get_account(&vault_pda).unwrap();
        {
            let mut st = AnonPoolState::load(&mut pool_acc.data[..]).unwrap();
            for i in 1..=289u32 {
                let mut leaf = [0u8; 32];
                leaf[..4].copy_from_slice(&i.to_le_bytes());
                leaf[31] = 1;
                let (_, r) = st.insert_leaf(leaf).unwrap();
                if i == 64 {
                    root_at_64 = r;
                } else if i == 66 {
                    root_at_66 = r;
                } else if i == 225 {
                    root_at_225 = r;
                } else if i == 289 {
                    root_newest = r;
                }
            }
        }
        {
            let mut v = dreggference_wire::anon_pool::PoolVaultState::load(&mut vault_acc.data[..]).unwrap();
            v.set_liability_lamports(289 * denom);
            v.set_total_deposits(289);
        }
        vault_acc.lamports += 289 * denom;
        svm.set_account(pool_pda, pool_acc).unwrap();
        svm.set_account(vault_pda, vault_acc).unwrap();
    } else {
        let mut dep_cus = Vec::new();
        for i in 1..=289u32 {
            let mut leaf = [0u8; 32];
            leaf[..4].copy_from_slice(&i.to_le_bytes());
            leaf[31] = 1;
            let cu = send_tx(
                &mut svm,
                &[ix_deposit_anon_pool_leaf(
                    &program_id,
                    &depositor.pubkey(),
                    &pool_id,
                    leaf,
                )],
                &depositor,
                &[&depositor],
            );
            if i <= 3 {
                dep_cus.push(cu);
            }
            if i == 64 || i == 66 || i == 225 || i == 289 {
                let r = AnonPoolState::load(&svm.get_account(&pool_pda).unwrap().data)
                    .unwrap()
                    .current_root();
                if i == 64 {
                    root_at_64 = r;
                } else if i == 66 {
                    root_at_66 = r;
                } else if i == 225 {
                    root_at_225 = r;
                } else {
                    root_newest = r;
                }
            }
        }
        println!("BENCH_CU[deposit_first_3]: {:?}", dep_cus);
    }

    let worker_ed448_id = verified_node_id_on(&mut svm, &program_id, &worker_kp, 0x52);
    let expiry_slot = svm.get_sysvar::<Clock>().slot + 500;
    let mut run_open = |label: &str, root: [u8; 32], tag: u8| {
        let refund = Address::new_from_array([0x70 + tag; 32]);
        let nullifier = [0xC0 + tag; 32];
        let open = pool_tab_open(
            &program_id,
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
            depth: ANON_POOL_DEPTH as u8,
            pool_root: root,
            ticket_nonce: spend_ticket_nonce(&pool_id),
            nullifier,
            chan_nym: [0x60 + tag; 32],
            channel_pda: open.tab.to_bytes(),
            amount: denom,
        };
        let args = OpenAnonPoolTabArgs { claim, terms: open.terms, refund_owner: refund.to_bytes() };
        let sigs = sign_open_claim(&claim, &[&att_sks[0], &att_sks[1]]);
        let att_ix = ix_verified_open_attestation(&sigs, 1).unwrap();
        let open_ix = ix_open_anon_pool_tab(&program_id, &relayer.pubkey(), &worker_kp.pubkey(), &args);
        let cu = send_tx(&mut svm, &[att_ix, open_ix], &relayer, &[&relayer]);
        println!("BENCH_CU[{label}]: {cu}");
        cu
    };

    run_open("open_newest_root_n289", root_newest, 1);
    run_open("open_mid_fast_ring_n225", root_at_225, 2);
    run_open("open_oldest_fast_ring_n66", root_at_66, 3);
    run_open("open_checkpoint_only_n64", root_at_64, 4);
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
        MIN_CHALLENGER_SLASH_BOND,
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
        let sybil_lamports_before = env.svm.get_account(&sybil_racer.kp.pubkey()).unwrap().lamports;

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
        let pid = env.program_id;
        let digest = comp_fault_digest(args).unwrap();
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

        use dragons_breath_condenser::net_pool::{serve, PoolOptions, TcpStripPool, WorkerConfig};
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
                let _ = serve(listener, cfg);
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
        let (sr_stmt, sr_sig, sr_wit) = cert
            .to_onchain_comp_fault_witness(1001, &q1, &strips[0])
            .unwrap();
        let ch_db1 = new_challenger(&mut env);
        let liar_before_1 = bond(&env, &liar_op.pubkey());
        let mut log_db1 = CuLog::new("live_dragons_breath_signed_response_slash");
        assert_eq!(
            prove_comp_fault(
                &mut env,
                &ch_db1,
                &liar_op.pubkey(),
                &OpenEd448CompFaultArgs {
                    stmt: sr_stmt.to_bytes(),
                    sig: sr_sig.0,
                    witness: sr_wit,
                },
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
            let _ = serve(f_listener, f_cfg);
        });
        let mut f_pool = TcpStripPool::connect_pinned_operators(
            &[(f_addr, f_op_id, Some(f_vk))],
            PoolOptions::default(),
        )
        .unwrap();
        let mut f_dev = f_pool.open(1, &|| vec![strips[0].clone()]).unwrap();
        let bad_f_resp = f_dev.answer(0, 2002, &q1).unwrap();
        assert!(!bad_f_resp.freivalds_hint_matches());
        let (f_stmt, f_sig, f_wit) = bad_f_resp.to_onchain_freivalds_fault_witness().unwrap();
        let ch_db2 = new_challenger(&mut env);
        let liar_before_2 = bond(&env, &liar_op.pubkey());
        let mut log_db2 = CuLog::new("live_dragons_breath_freivalds_slash");
        assert_eq!(
            prove_comp_fault(
                &mut env,
                &ch_db2,
                &liar_op.pubkey(),
                &OpenEd448CompFaultArgs {
                    stmt: f_stmt.to_bytes(),
                    sig: f_sig.0,
                    witness: f_wit,
                },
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
        let (sf_stmt, sf_sig, sf_wit) = sf_receipt
            .to_onchain_comp_fault_witness(session.roster())
            .unwrap();
        let ch_sf = new_challenger(&mut env);
        let liar_before_3 = bond(&env, &liar_op.pubkey());
        let mut log_sf = CuLog::new("live_share_fountain_scrape_slash");
        assert_eq!(
            prove_comp_fault(
                &mut env,
                &ch_sf,
                &liar_op.pubkey(),
                &OpenEd448CompFaultArgs {
                    stmt: sf_stmt.to_bytes(),
                    sig: sf_sig.0,
                    witness: sf_wit,
                },
                &mut log_sf,
            ),
            job_state::ACCEPTED
        );
        log_sf.report();
        assert!(bond(&env, &liar_op.pubkey()).bonded_amount < liar_before_3.bonded_amount);
    }
}
