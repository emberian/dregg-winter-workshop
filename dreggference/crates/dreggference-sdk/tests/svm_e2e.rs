// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Compiled-SBF end-to-end LiteSVM suite for the two zero-alloc (`0 B` heap) programs:
//! `dreggference_program.so` (`14` opcodes: `0..=13`) and `dreggference_col_dispute.so`.

use std::path::PathBuf;

use dreggference_node::chain::LiteSvmChainClient;
use dreggference_node::channel::{
    ColumnWatcher, LocalSigner, UserChannel, WorkerChannel,
};
use dreggference_node::inference::{Ptq1MatrixWorker, StageSettledVerifier, PTJ1_Q5};
use dreggference_sdk::channel::{
    dispute_record_pda, ix_channel_signatures, ix_checkpoint_channel, ix_dispute_channel,
    ix_ed25519, ix_force_close_finalize, ix_force_close_init, ix_open_channel,
    ix_release_channel_dispute, ix_slash_channel_dispute, slashed_pda, ChannelKeys, ChannelToken,
    Payees,
};
use dreggference_sdk::{
    config_pda, dregg_mint_address, ix_advance_operator_epoch,
    ix_bond_operator, ix_col_close, ix_col_import_tile, ix_col_init_cache, ix_col_resolve_cell,
    ix_compute_unit_limit, ix_dispute_winning_tile, ix_init_config, ix_register_model,
    ix_request_unbond, ix_withdraw_unbond, loader_program_address, model_pda, operator_bond_pda,
    operator_vault_pda, program_data_address, registry_pda, token_2022_program_address,
};
use dreggference_wire::channel::{
    case_len, layer_tree, layered_receipt_leaf, manifest_aux_tag, manifest_tree, sha256,
    statement_digest, Channel, ChannelState, DisputeArgs, DisputedReceipt, ManifestEntry,
    ManifestProof, Projection, ReceiptMmr, ReceiptSource, OPEN_WINDOW_SLOTS,
};
use dreggference_wire::col_dispute::{col_dispute_cache_size, ptq1_block_leaf_hash, TILE};
use dreggference_wire::pouw::{TileDisputeBundle, TileOpeningKind};
use dreggference_wire::protocol::{
    compute_reputation_weight, DisputeWinningTileArgs, DreggError, InitConfigArgs, ModelRecord,
    OperatorBond, OperatorRegistry, ProtocolConfig, RegisterModelArgs, COLUMN_BOND_LAMPORTS,
    COLUMN_REVIEW_SLOTS, DEFAULT_SLASH_BPS, DEFAULT_TREASURY_BPS,
};
use ed25519_dalek::{Signer as EdSigner, SigningKey};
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
use solana_system_interface::instruction as system_ix;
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
            owner: token_2022_program_address(),
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
}

fn create_token_account(svm: &mut LiteSVM, mint: Address, owner: Address, amount: u64) -> Address {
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
            owner: token_2022_program_address(),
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
    let mut svm = LiteSvmChainClient::new().svm;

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
                unbond_slots: 100,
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

#[test]
fn init_config_rejects_freeze_authority_and_enforces_bond_unbond_reputation() {
    // 1. Mint with freeze_authority != None MUST be rejected at INIT_CONFIG.
    {
        let mut svm = LiteSVM::new();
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
                    unbond_slots: 100,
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
    warp_slot(&mut env.svm, slot + 101);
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
fn zero_alloc_dispute_winning_tile_deactivates_h128_and_blocks_channel_open() {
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

    // Opening a channel on a deactivated model MUST be rejected.
    let owner = Keypair::new();
    env.svm.airdrop(&owner.pubkey(), 2_000_000_000).unwrap();
    let keys = ChannelKeys::new(
        env.program_id,
        Address::new_unique(),
        env.operators[0].0.pubkey(),
        owner.pubkey(),
        77,
        env.svm.get_sysvar::<Clock>().slot,
    );
    let err = send_tx_err(
        &mut env.svm,
        &[ix_open_channel(&keys, 1_000_000, None)],
        &owner,
        &[&owner],
    );
    expect_custom(&err, DreggError::ChannelDisputeInvalid);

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

#[test]
fn channel_10000_prompts_settle_in_2_txs_dregg_100pct_and_sol_85_15() {
    let mut env = setup_env();
    let reg_cu = register_model(&mut env, 1, 5120, 128, bonsai_column::ROOT);
    println!("CU[register_model]: {reg_cu}");

    // Part A: 10,000 prompts settled in 2 txs in $DREGG (100% worker, 0% treasury, auto-compound).
    let owner = Keypair::new();
    env.svm.airdrop(&owner.pubkey(), 5_000_000_000).unwrap();
    let dregg_mint = dregg_mint_address();
    let deposit = 20_000_000u64;
    let owner_dregg = create_token_account(&mut env.svm, dregg_mint, owner.pubkey(), deposit);
    let user_sk = SigningKey::from_bytes(&[0x11; 32]);
    let worker_kp = env.operators[0].0.insecure_clone(); // auto_compound == 1
    let worker_sk = kp_signing_key(&worker_kp);
    let keys = ChannelKeys::new(
        env.program_id,
        Address::new_from_array(user_sk.verifying_key().to_bytes()),
        worker_kp.pubkey(),
        owner.pubkey(),
        1,
        env.svm.get_sysvar::<Clock>().slot,
    );
    let tok = ChannelToken {
        mint: dregg_mint,
        token_program: token_2022_program_address(),
    };
    let open_cu = send_tx(
        &mut env.svm,
        &[ix_open_channel(&keys, deposit, Some((tok, owner_dregg, 6)))],
        &owner,
        &[&owner],
    );
    println!("CU[open_channel $DREGG]: {open_cu}");

    // Simulate 10,000 off-chain prompt receipts accumulated in ReceiptMmr (0 on-chain txs).
    let mut mmr = ReceiptMmr::default();
    let mut last_leaf = [0u8; 32];
    for seq in 1..=10_000u64 {
        last_leaf = sha256(&[b"prompt-leaf", &seq.to_le_bytes()]);
        mmr.push(sha256, &last_leaf);
    }
    let final_fee = 10_000 * 1_000; // 10,000,000 atomic $DREGG (10.0 $DREGG)
    let state = ChannelState {
        seq: 10_000,
        cum_fee: final_fee,
        settled_mmr_root: mmr.root(sha256),
        receipt_leaf: last_leaf,
    };
    let msg = state.message(keys.address().as_array());
    let u_sig = user_sk.sign(&msg).to_bytes();
    let w_sig = worker_sk.sign(&msg).to_bytes();

    // Advance past OPEN_WINDOW_SLOTS so close is permitted (replay protection).
    let slot = env.svm.get_sysvar::<Clock>().slot;
    warp_slot(&mut env.svm, slot + OPEN_WINDOW_SLOTS + 1);

    let vault = operator_vault_pda(&env.program_id, &worker_kp.pubkey()).0;
    let vault_before = token_balance(&env.svm, &vault);
    let treas_before = token_balance(&env.svm, &env.treasury_dregg);
    let owner_lamports_before = env.svm.get_account(&owner.pubkey()).unwrap().lamports;

    let payees = Payees {
        worker: vault,
        treasury: env.treasury_dregg,
        royalty: env.treasury_dregg,
        token: Some(tok),
    };
    let close_cu = send_tx(
        &mut env.svm,
        &[
            ix_channel_signatures(&keys, &state, &u_sig, &w_sig),
            ix_checkpoint_channel(&keys, &state, &payees, true, Some(owner_dregg)),
        ],
        &worker_kp,
        &[&worker_kp],
    );
    println!("CU[settle_and_close 10000 prompts $DREGG]: {close_cu}");

    assert_eq!(token_balance(&env.svm, &vault), vault_before + final_fee);
    assert_eq!(
        token_balance(&env.svm, &env.treasury_dregg),
        treas_before,
        "0% protocol cut in $DREGG"
    );
    assert_eq!(token_balance(&env.svm, &owner_dregg), deposit - final_fee);
    assert!(env.svm.get_account(&keys.address()).is_none(), "channel closed");
    assert!(
        env.svm.get_account(&owner.pubkey()).unwrap().lamports > owner_lamports_before,
        "100% rent reclaimed to owner"
    );

    // Reopening the deleted channel's nonce MUST fail (prevents signature replay).
    let reopen_err = send_tx_err(
        &mut env.svm,
        &[ix_open_channel(&keys, 1_000_000, None)],
        &owner,
        &[&owner],
    );
    expect_custom(&reopen_err, DreggError::ChannelWindow);

    // Part B: SOL channel verifies 85% worker / 15% treasury + force-close lifecycle.
    let sol_keys = ChannelKeys::new(
        env.program_id,
        Address::new_from_array(user_sk.verifying_key().to_bytes()),
        worker_kp.pubkey(),
        owner.pubkey(),
        1,
        env.svm.get_sysvar::<Clock>().slot,
    );
    send_tx(
        &mut env.svm,
        &[ix_open_channel(&sol_keys, 1_000_000, None)],
        &owner,
        &[&owner],
    );
    let sol_state = ChannelState {
        seq: 1,
        cum_fee: 400_000,
        settled_mmr_root: [0x22; 32],
        receipt_leaf: [0x33; 32],
    };
    let smsg = sol_state.message(sol_keys.address().as_array());
    let su = user_sk.sign(&smsg).to_bytes();
    let sw = worker_sk.sign(&smsg).to_bytes();
    let w_sol_before = env.svm.get_account(&worker_kp.pubkey()).unwrap().lamports;
    let t_sol_before = env.svm.get_account(&env.treasury_pk).unwrap().lamports;
    let sol_payees = Payees {
        worker: worker_kp.pubkey(),
        treasury: env.treasury_pk,
        royalty: env.treasury_pk,
        token: None,
    };
    send_tx(
        &mut env.svm,
        &[
            ix_channel_signatures(&sol_keys, &sol_state, &su, &sw),
            ix_force_close_init(&sol_keys, &owner.pubkey(), Some((&sol_state, &sol_payees))),
        ],
        &owner,
        &[&owner],
    );
    assert_eq!(
        env.svm.get_account(&worker_kp.pubkey()).unwrap().lamports,
        w_sol_before + 340_000
    );
    assert_eq!(
        env.svm.get_account(&env.treasury_pk).unwrap().lamports,
        t_sol_before + 60_000
    );
    // Stale seq must be rejected.
    let stale_err = send_tx_err(
        &mut env.svm,
        &[
            ix_channel_signatures(&sol_keys, &sol_state, &su, &sw),
            ix_checkpoint_channel(&sol_keys, &sol_state, &sol_payees, false, None),
        ],
        &owner,
        &[&owner],
    );
    expect_custom(&stale_err, DreggError::ChannelStateInvalid);

    // Finalize force-close after challenge + open window.
    let cur = env.svm.get_sysvar::<Clock>().slot;
    warp_slot(&mut env.svm, cur + OPEN_WINDOW_SLOTS + 20);
    let fc_cu = send_tx(
        &mut env.svm,
        &[ix_force_close_finalize(&sol_keys, None)],
        &owner,
        &[&owner],
    );
    println!("CU[force_close_finalize]: {fc_cu}");
    assert!(env.svm.get_account(&sol_keys.address()).is_none());
}

#[test]
fn channel_dispute_ptj1_multi_width_mmr_and_50_50_single_slash() {
    let mut env = setup_env();
    register_model(&mut env, 1, 5120, 128, bonsai_column::ROOT);
    // Also register a K=6144 wide model (48 tiles built by repeating 8 tiles) for 64-layer dispute.
    let base_tiles = bonsai_column::packed_weights();
    let mut tiles_6144 = base_tiles.clone();
    tiles_6144.extend_from_slice(&base_tiles[..8 * 3712]);
    let watcher_6144 = ColumnWatcher::new(6144, 128, tiles_6144).unwrap();
    register_model(&mut env, 2, 6144, 128, watcher_6144.weight_root());

    let owner = Keypair::new();
    env.svm.airdrop(&owner.pubkey(), 5_000_000_000).unwrap();
    let user_sk = SigningKey::from_bytes(&[0x55; 32]);
    let worker_kp = env.operators[1].0.insecure_clone();
    let worker_sk = kp_signing_key(&worker_kp);

    let keys = ChannelKeys::new(
        env.program_id,
        Address::new_from_array(user_sk.verifying_key().to_bytes()),
        worker_kp.pubkey(),
        owner.pubkey(),
        1,
        env.svm.get_sysvar::<Clock>().slot,
    );
    send_tx(
        &mut env.svm,
        &[ix_open_channel(&keys, 1_000_000, None)],
        &owner,
        &[&owner],
    );

    let worker = Ptq1MatrixWorker::new(1, 128)
        .unwrap()
        .with_weight_tiles(base_tiles.clone())
        .unwrap();
    let verifier = StageSettledVerifier::precompute(0, worker_kp.pubkey().to_bytes(), &worker).unwrap();
    let watcher = ColumnWatcher::new(5120, 128, base_tiles).unwrap();

    let mut u_ch = UserChannel::new(
        keys.address().to_bytes(),
        worker_kp.pubkey().to_bytes(),
        1,
        10_000,
        LocalSigner(user_sk.clone()),
    );
    let mut w_ch = WorkerChannel::new(
        keys.address().to_bytes(),
        user_sk.verifying_key().to_bytes(),
        1,
        1_000_000,
        worker_sk.clone(),
    );

    // Build a deterministic masked row and inject a 1-trit forgery in column 17.
    let row_b: Vec<u8> = (0..5120)
        .flat_map(|i| (((i as i64 * 7919) % 1000) - 500).to_le_bytes()[..5].to_vec())
        .collect();
    let (mut y_q5, z_wrap) = worker.eval_q5_with_wrap(&row_b, 1).unwrap();
    y_q5[17] = (y_q5[17] + 1) % (PTJ1_Q5 as u64);

    let forged = w_ch.attest(1, &row_b, y_q5, z_wrap, 128, 1_000).unwrap();
    let Err(dreggference_node::channel::ChannelSessionError::Unsettled(ev)) =
        u_ch.accept(&row_b, &verifier, &forged)
    else {
        panic!("expected pre-decrypt Settled to catch 1-trit forgery");
    };
    let conv = watcher.convict(worker_kp.pubkey().as_array(), &ev).unwrap();
    assert_eq!((conv.row, conv.col), (0, 17));

    // Watcher opens PTJ1 dispute on chain -> resolves -> slashes 50/50.
    let opener = Keypair::new();
    env.svm.airdrop(&opener.pubkey(), 5_000_000_000).unwrap();
    let opener_dregg = create_token_account(&mut env.svm, dregg_mint_address(), opener.pubkey(), 0);
    let case_kp = Keypair::new();
    let case_rent = env.svm.minimum_balance_for_rent_exemption(case_len(5120));
    let dispute_cu = send_tx(
        &mut env.svm,
        &[
            system_ix::create_account(
                &opener.pubkey(),
                &case_kp.pubkey(),
                case_rent,
                case_len(5120) as u64,
                &env.court_id,
            ),
            ix_ed25519(&[(
                worker_kp.pubkey().as_array(),
                &conv.attestation,
                &conv.attest_message,
            )]),
            ix_dispute_channel(
                &env.program_id,
                &opener.pubkey(),
                &keys.address(),
                &worker_kp.pubkey(),
                &env.court_id,
                &case_kp.pubkey(),
                &conv.dispute,
            ),
        ],
        &opener,
        &[&opener, &case_kp],
    );
    println!("CU[dispute_channel_projection K=5120]: {dispute_cu}");

    // Closing PTJ1 while DisputeRecord is still open MUST fail!
    let record_pda = dispute_record_pda(&env.program_id, &case_kp.pubkey());
    let _ = send_tx_err(
        &mut env.svm,
        &[ix_col_close(
            &env.court_id,
            &case_kp.pubkey(),
            &opener.pubkey(),
            Some(&record_pda),
        )],
        &opener,
        &[&opener, &case_kp],
    );

    // Stage column tiles into PTC1 cache and resolve cell (0, 17).
    let col_wit = install_witness_account(&mut env.svm, &conv.column_witness);
    let cache_kp = Keypair::new();
    let cache_len = col_dispute_cache_size(5120);
    let cache_rent = env.svm.minimum_balance_for_rent_exemption(cache_len);
    send_tx(
        &mut env.svm,
        &[
            system_ix::create_account(
                &opener.pubkey(),
                &cache_kp.pubkey(),
                cache_rent,
                cache_len as u64,
                &env.court_id,
            ),
            ix_col_init_cache(&env.court_id, &cache_kp.pubkey(), &bonsai_column::ROOT, 128, 17),
        ],
        &opener,
        &[&opener, &cache_kp],
    );
    for g in 0..40 {
        let off = (37 + g * conv.column_record_len) as u32;
        send_tx(
            &mut env.svm,
            &[
                ix_compute_unit_limit(400_000),
                ix_col_import_tile(&env.court_id, &cache_kp.pubkey(), &col_wit, off),
            ],
            &opener,
            &[&opener],
        );
    }
    let res_wit = install_witness_account(&mut env.svm, &conv.resolve_witness);
    let resolve_cu = send_tx(
        &mut env.svm,
        &[
            ix_compute_unit_limit(400_000),
            ix_col_resolve_cell(&env.court_id, &case_kp.pubkey(), &cache_kp.pubkey(), &res_wit, 37, 0),
        ],
        &opener,
        &[&opener],
    );
    println!("CU[ptj1_resolve K=5120]: {resolve_cu}");
    assert_eq!(&env.svm.get_account(&case_kp.pubkey()).unwrap().data[140..142], &[2, 3]);

    // Slash worker 50/50.
    let proj = conv.dispute.receipt.projection();
    let stmt = statement_digest(
        sha256,
        &bonsai_column::ROOT,
        proj.n,
        proj.m,
        &proj.prompt_root,
        &proj.response_root,
        5120,
    );
    let treas_before = token_balance(&env.svm, &env.treasury_dregg);
    let opener_lamports_before = env.svm.get_account(&opener.pubkey()).unwrap().lamports;
    let slash_cu = send_tx(
        &mut env.svm,
        &[ix_slash_channel_dispute(
            &env.program_id,
            &opener.pubkey(),
            &keys.address(),
            &worker_kp.pubkey(),
            &case_kp.pubkey(),
            &stmt,
            &opener.pubkey(),
            &opener_dregg,
            &env.treasury_dregg,
        )],
        &opener,
        &[&opener],
    );
    println!("CU[slash_from_channel_dispute]: {slash_cu}");

    // 50% of 50B = 25B slashed -> 12.5B opener bounty + 12.5B treasury.
    assert_eq!(token_balance(&env.svm, &opener_dregg), 12_500_000_000);
    assert_eq!(
        token_balance(&env.svm, &env.treasury_dregg),
        treas_before + 12_500_000_000
    );
    assert!(
        env.svm.get_account(&opener.pubkey()).unwrap().lamports
            > opener_lamports_before + COLUMN_BOND_LAMPORTS - 10_000
    );
    assert!(env.svm.get_account(&slashed_pda(&env.program_id, &keys.address(), &stmt)).is_some());

    // Now that DisputeRecord is closed, closing PTJ1 case & PTC1 cache succeeds cleanly!
    send_tx(
        &mut env.svm,
        &[
            ix_col_close(&env.court_id, &cache_kp.pubkey(), &opener.pubkey(), None),
            ix_col_close(
                &env.court_id,
                &case_kp.pubkey(),
                &opener.pubkey(),
                Some(&record_pda),
            ),
        ],
        &opener,
        &[&opener, &cache_kp, &case_kp],
    );
    assert!(env.svm.get_account(&case_kp.pubkey()).is_none());

    // Duplicate dispute for the already-slashed statement can be released immediately!
    let dup_case = Keypair::new();
    send_tx(
        &mut env.svm,
        &[
            system_ix::create_account(
                &opener.pubkey(),
                &dup_case.pubkey(),
                case_rent,
                case_len(5120) as u64,
                &env.court_id,
            ),
            ix_ed25519(&[(
                worker_kp.pubkey().as_array(),
                &conv.attestation,
                &conv.attest_message,
            )]),
            ix_dispute_channel(
                &env.program_id,
                &opener.pubkey(),
                &keys.address(),
                &worker_kp.pubkey(),
                &env.court_id,
                &dup_case.pubkey(),
                &conv.dispute,
            ),
        ],
        &opener,
        &[&opener, &dup_case],
    );
    send_tx(
        &mut env.svm,
        &[ix_release_channel_dispute(
            &env.program_id,
            &keys.address(),
            &worker_kp.pubkey(),
            &dup_case.pubkey(),
            &stmt,
            &opener.pubkey(),
        )],
        &opener,
        &[&opener],
    );

    // Also exercise 64-layer receipt at K=6144 + MMR inclusion proof dispute + deadline release!
    let layers: Vec<Projection> = (0..64u64)
        .map(|i| Projection {
            model_id: if i == 7 { 2 } else { 1 },
            m: 1,
            n: 128,
            prompt_root: [i as u8; 32],
            response_root: [(i + 1) as u8; 32],
        })
        .collect();
    let (lroot, lpath) = layer_tree(sha256, &layers, 7).unwrap();
    let lleaf = layered_receipt_leaf(sha256, 1, 1_000, &[0; 32], &lroot);
    let mut mmr = ReceiptMmr::default();
    for i in 0..100u64 {
        let lf = if i == 42 {
            lleaf
        } else {
            sha256(&[b"fill", &i.to_le_bytes()])
        };
        mmr.push(sha256, &lf);
    }
    let ch_state = ChannelState {
        seq: 100,
        cum_fee: 100_000,
        settled_mmr_root: mmr.root(sha256),
        receipt_leaf: sha256(&[b"fill", &99u64.to_le_bytes()]),
    };
    let sm = ch_state.message(keys.address().as_array());
    let us = user_sk.sign(&sm).to_bytes();
    let ws = worker_sk.sign(&sm).to_bytes();
    let sol_payees = Payees {
        worker: worker_kp.pubkey(),
        treasury: env.treasury_pk,
        royalty: env.treasury_pk,
        token: None,
    };
    send_tx(
        &mut env.svm,
        &[
            ix_channel_signatures(&keys, &ch_state, &us, &ws),
            ix_checkpoint_channel(&keys, &ch_state, &sol_payees, false, None),
        ],
        &owner,
        &[&owner],
    );
    let mmr_path = mmr.prove(sha256, 42).unwrap();
    let wide_case = Keypair::new();
    let wide_rent = env.svm.minimum_balance_for_rent_exemption(case_len(6144));
    let wide_args = DisputeArgs {
        source: ReceiptSource::Settled {
            count: 100,
            index: 42,
            path: mmr_path,
        },
        receipt: DisputedReceipt::Layered {
            pipeline_model_id: 1,
            fee: 1_000,
            aux_tag: [0; 32],
            index: 7,
            projection: layers[7],
            path: lpath,
        },
        manifest: None,
    };
    let mmr_cu = send_tx(
        &mut env.svm,
        &[
            system_ix::create_account(
                &opener.pubkey(),
                &wide_case.pubkey(),
                wide_rent,
                case_len(6144) as u64,
                &env.court_id,
            ),
            ix_dispute_channel(
                &env.program_id,
                &opener.pubkey(),
                &keys.address(),
                &worker_kp.pubkey(),
                &env.court_id,
                &wide_case.pubkey(),
                &wide_args,
            ),
        ],
        &opener,
        &[&opener, &wide_case],
    );
    println!("CU[dispute_channel_projection MMR+64-layer K=6144]: {mmr_cu}");
    let ch_onchain = Channel::unpack(&env.svm.get_account(&keys.address()).unwrap().data).unwrap();
    assert_eq!(ch_onchain.last_dispute_case, wide_case.pubkey().to_bytes());

    // After COLUMN_REVIEW_SLOTS, unproven wide case releases and compensates worker with COLUMN_BOND_LAMPORTS.
    let s = env.svm.get_sysvar::<Clock>().slot;
    warp_slot(&mut env.svm, s + COLUMN_REVIEW_SLOTS + 1);
    let wide_stmt = statement_digest(
        sha256,
        &watcher_6144.weight_root(),
        128,
        1,
        &layers[7].prompt_root,
        &layers[7].response_root,
        6144,
    );
    send_tx(
        &mut env.svm,
        &[ix_release_channel_dispute(
            &env.program_id,
            &keys.address(),
            &worker_kp.pubkey(),
            &wide_case.pubkey(),
            &wide_stmt,
            &opener.pubkey(),
        )],
        &opener,
        &[&opener],
    );
}

#[test]
fn single_pda_model_manifest_401_matrices_ptj1_slash_k5120_and_k17408_and_negative_checks() {
    let mut env = setup_env();
    let base_tiles = bonsai_column::packed_weights(); // 40 tiles = K=5120, N=128
    // Build a real K=17408, N=128 weight matrix (136 tiles = 3*40 + 16 tiles).
    let mut tiles_17408 = Vec::with_capacity(136 * 3712);
    for _ in 0..3 {
        tiles_17408.extend_from_slice(&base_tiles);
    }
    tiles_17408.extend_from_slice(&base_tiles[..16 * 3712]);

    let worker_5120 = Ptq1MatrixWorker::new_with_k(1, 5120, 128)
        .unwrap()
        .with_weight_tiles(base_tiles.clone())
        .unwrap();
    let worker_17408 = Ptq1MatrixWorker::new_with_k(1, 17408, 128)
        .unwrap()
        .with_weight_tiles(tiles_17408.clone())
        .unwrap();
    let root_5120 = worker_5120.weight_root().unwrap();
    let root_17408 = worker_17408.weight_root().unwrap();

    // Build a full 401-matrix 27B LLM ModelManifest committed under ONE ModelRecord PDA!
    let mut entries: Vec<ManifestEntry> = (0..401u32)
        .map(|i| ManifestEntry {
            matrix_idx: i,
            dim_k: [5120, 6144, 10240, 17408][(i as usize) % 4],
            dim_n: 128,
            matrix_ptq1_root: sha256(&[b"llm-matrix", &i.to_le_bytes()]),
        })
        .collect();
    entries[0] = ManifestEntry {
        matrix_idx: 0,
        dim_k: 5120,
        dim_n: 128,
        matrix_ptq1_root: root_5120,
    };
    entries[337] = ManifestEntry {
        matrix_idx: 337,
        dim_k: 17408,
        dim_n: 128,
        matrix_ptq1_root: root_17408,
    };
    let (manifest_root, path_0) = manifest_tree(sha256, &entries, 0).unwrap();
    let (manifest_root_check, path_337) = manifest_tree(sha256, &entries, 337).unwrap();
    assert_eq!(manifest_root, manifest_root_check);
    assert_eq!(path_0.len(), 9);
    assert_eq!(path_337.len(), 9);

    // Register ONE ModelRecord PDA (model_id = 42, num_layers = 401, dim_k = 0, dim_n = 0).
    let reg_cu = send_tx(
        &mut env.svm,
        &[ix_register_model(
            &env.program_id,
            &env.authority.pubkey(),
            &RegisterModelArgs {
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
        )],
        &env.authority,
        &[&env.authority],
    );
    println!("CU[register_model ModelManifest 401 matrices (1 PDA)]: {reg_cu}");
    let rec = ModelRecord::unpack(
        &env.svm
            .get_account(&model_pda(&env.program_id, 42).0)
            .unwrap()
            .data,
    )
    .unwrap();
    assert_eq!(rec.num_layers, 401);
    assert!(rec.is_manifest());

    // Helper: open channel, inject 1-trit forgery on matrix `idx`, verify cross-matrix substitution
    // rejection, then resolve PTJ1 and slash 50/50!
    let owner = Keypair::new();
    env.svm.airdrop(&owner.pubkey(), 10_000_000_000).unwrap();
    let opener = Keypair::new();
    env.svm.airdrop(&opener.pubkey(), 20_000_000_000).unwrap();
    let opener_dregg = create_token_account(&mut env.svm, dregg_mint_address(), opener.pubkey(), 0);
    let user_sk = SigningKey::from_bytes(&[0x99; 32]);

    // --- Part A: K=5120 (matrix_idx = 0) under single 401-matrix manifest PDA ---
    {
        let worker_kp = env.operators[0].0.insecure_clone();
        let worker_sk = kp_signing_key(&worker_kp);
        let keys = ChannelKeys::new(
            env.program_id,
            Address::new_from_array(user_sk.verifying_key().to_bytes()),
            worker_kp.pubkey(),
            owner.pubkey(),
            42,
            env.svm.get_sysvar::<Clock>().slot,
        );
        send_tx(
            &mut env.svm,
            &[ix_open_channel(&keys, 1_000_000, None)],
            &owner,
            &[&owner],
        );

        let verifier =
            StageSettledVerifier::precompute(0, worker_kp.pubkey().to_bytes(), &worker_5120).unwrap();
        let watcher = ColumnWatcher::new(5120, 128, base_tiles.clone()).unwrap();
        let row_b: Vec<u8> = (0..5120)
            .flat_map(|i| (((i as i64 * 1237) % 1000) - 500).to_le_bytes()[..5].to_vec())
            .collect();
        let (mut y_q5, z_wrap) = worker_5120.eval_q5_with_wrap(&row_b, 1).unwrap();
        y_q5[11] = (y_q5[11] + 1) % (PTJ1_Q5 as u64);

        let proj = Projection {
            model_id: 42,
            m: 1,
            n: 128,
            prompt_root: dreggference_wire::channel::sha256(&[
                b"dreggference/Bc-i40/v1",
                &0u32.to_le_bytes(),
                &row_b,
            ]),
            response_root: {
                let mut w_ch = WorkerChannel::new(
                    keys.address().to_bytes(),
                    user_sk.verifying_key().to_bytes(),
                    42,
                    1_000_000,
                    worker_sk.clone(),
                );
                w_ch.attest(1, &row_b, y_q5.clone(), z_wrap.clone(), 128, 1_000)
                    .unwrap()
                    .projection
                    .response_root
            },
        };
        let aux_0 = manifest_aux_tag(sha256, 0);
        let leaf = dreggference_wire::channel::flat_receipt_leaf(sha256, &proj, 1_000, &aux_0);
        let att_msg = dreggference_wire::channel::attest_message(keys.address().as_array(), 1, &leaf);
        let att_sig = worker_sk.sign(&att_msg).to_bytes();
        assert!(verifier.verify_handoff(&row_b, &y_q5, &z_wrap, 1).is_err());

        let mut ev = dreggference_node::channel::Evidence::for_row(
            keys.address().to_bytes(),
            1,
            DisputedReceipt::Flat {
                projection: proj,
                fee: 1_000,
                aux_tag: aux_0,
            },
            att_sig,
            &row_b,
            &y_q5,
            0,
        )
        .unwrap();
        ev.manifest = Some(ManifestProof {
            entry: entries[0],
            path: path_0.clone(),
        });
        let conv = watcher.convict(worker_kp.pubkey().as_array(), &ev).unwrap();
        assert_eq!((conv.row, conv.col), (0, 11));

        // Negative check 1: cross-matrix substitution (matrix 0 receipt + matrix 337 proof) MUST fail!
        let bad_case = Keypair::new();
        let bad_args = DisputeArgs {
            source: conv.dispute.source.clone(),
            receipt: conv.dispute.receipt.clone(),
            manifest: Some(ManifestProof {
                entry: entries[337],
                path: path_337.clone(),
            }),
        };
        let bad_rent = env.svm.minimum_balance_for_rent_exemption(case_len(17408));
        let bad_err = send_tx_err(
            &mut env.svm,
            &[
                system_ix::create_account(
                    &opener.pubkey(),
                    &bad_case.pubkey(),
                    bad_rent,
                    case_len(17408) as u64,
                    &env.court_id,
                ),
                ix_ed25519(&[(worker_kp.pubkey().as_array(), &conv.attestation, &conv.attest_message)]),
                ix_dispute_channel(
                    &env.program_id,
                    &opener.pubkey(),
                    &keys.address(),
                    &worker_kp.pubkey(),
                    &env.court_id,
                    &bad_case.pubkey(),
                    &bad_args,
                ),
            ],
            &opener,
            &[&opener, &bad_case],
        );
        expect_custom(&bad_err, DreggError::ChannelDisputeInvalid);

        // Negative check 2: missing manifest proof on num_layers > 1 MUST fail!
        let missing_case = Keypair::new();
        let missing_args = DisputeArgs {
            source: conv.dispute.source.clone(),
            receipt: conv.dispute.receipt.clone(),
            manifest: None,
        };
        let miss_rent = env.svm.minimum_balance_for_rent_exemption(case_len(5120));
        let miss_err = send_tx_err(
            &mut env.svm,
            &[
                system_ix::create_account(
                    &opener.pubkey(),
                    &missing_case.pubkey(),
                    miss_rent,
                    case_len(5120) as u64,
                    &env.court_id,
                ),
                ix_ed25519(&[(worker_kp.pubkey().as_array(), &conv.attestation, &conv.attest_message)]),
                ix_dispute_channel(
                    &env.program_id,
                    &opener.pubkey(),
                    &keys.address(),
                    &worker_kp.pubkey(),
                    &env.court_id,
                    &missing_case.pubkey(),
                    &missing_args,
                ),
            ],
            &opener,
            &[&opener, &missing_case],
        );
        expect_custom(&miss_err, DreggError::ChannelDisputeInvalid);

        // Honest dispute on matrix #0 (K = 5120) -> PTC1 -> PTJ1 -> 50/50 slash!
        let case_kp = Keypair::new();
        let case_rent_5120 = env.svm.minimum_balance_for_rent_exemption(case_len(5120));
        let disp_cu = send_tx(
            &mut env.svm,
            &[
                system_ix::create_account(
                    &opener.pubkey(),
                    &case_kp.pubkey(),
                    case_rent_5120,
                    case_len(5120) as u64,
                    &env.court_id,
                ),
                ix_ed25519(&[(worker_kp.pubkey().as_array(), &conv.attestation, &conv.attest_message)]),
                ix_dispute_channel(
                    &env.program_id,
                    &opener.pubkey(),
                    &keys.address(),
                    &worker_kp.pubkey(),
                    &env.court_id,
                    &case_kp.pubkey(),
                    &conv.dispute,
                ),
            ],
            &opener,
            &[&opener, &case_kp],
        );
        println!("CU[dispute_channel_projection ModelManifest 401-mat K=5120 (9-sib proof)]: {disp_cu}");

        let col_wit = install_witness_account(&mut env.svm, &conv.column_witness);
        let cache_kp = Keypair::new();
        let cache_len = col_dispute_cache_size(5120);
        let cache_rent_5120 = env.svm.minimum_balance_for_rent_exemption(cache_len);
        send_tx(
            &mut env.svm,
            &[
                system_ix::create_account(
                    &opener.pubkey(),
                    &cache_kp.pubkey(),
                    cache_rent_5120,
                    cache_len as u64,
                    &env.court_id,
                ),
                ix_col_init_cache(&env.court_id, &cache_kp.pubkey(), &root_5120, 128, 11),
            ],
            &opener,
            &[&opener, &cache_kp],
        );
        for g in 0..40 {
            let off = (37 + g * conv.column_record_len) as u32;
            send_tx(
                &mut env.svm,
                &[
                    ix_compute_unit_limit(400_000),
                    ix_col_import_tile(&env.court_id, &cache_kp.pubkey(), &col_wit, off),
                ],
                &opener,
                &[&opener],
            );
        }
        let res_wit = install_witness_account(&mut env.svm, &conv.resolve_witness);
        let res_cu = send_tx(
            &mut env.svm,
            &[
                ix_compute_unit_limit(400_000),
                ix_col_resolve_cell(&env.court_id, &case_kp.pubkey(), &cache_kp.pubkey(), &res_wit, 37, 0),
            ],
            &opener,
            &[&opener],
        );
        println!("CU[ptj1_resolve ModelManifest K=5120]: {res_cu}");
        let stmt = statement_digest(sha256, &root_5120, 128, 1, &proj.prompt_root, &proj.response_root, 5120);
        send_tx(
            &mut env.svm,
            &[ix_slash_channel_dispute(
                &env.program_id,
                &opener.pubkey(),
                &keys.address(),
                &worker_kp.pubkey(),
                &case_kp.pubkey(),
                &stmt,
                &opener.pubkey(),
                &opener_dregg,
                &env.treasury_dregg,
            )],
            &opener,
            &[&opener],
        );
        assert_eq!(token_balance(&env.svm, &opener_dregg), 12_500_000_000);
    }

    // --- Part B: K=17408 (matrix_idx = 337, Layered 401-matrix receipt) under THE EXACT SAME PDA! ---
    {
        let worker_kp = env.operators[1].0.insecure_clone();
        let worker_sk = kp_signing_key(&worker_kp);
        let keys = ChannelKeys::new(
            env.program_id,
            Address::new_from_array(user_sk.verifying_key().to_bytes()),
            worker_kp.pubkey(),
            owner.pubkey(),
            42,
            env.svm.get_sysvar::<Clock>().slot,
        );
        send_tx(
            &mut env.svm,
            &[ix_open_channel(&keys, 1_000_000, None)],
            &owner,
            &[&owner],
        );

        let watcher = ColumnWatcher::new(17408, 128, tiles_17408.clone()).unwrap();
        let row_b: Vec<u8> = (0..17408)
            .flat_map(|i| (((i as i64 * 3571) % 1000) - 500).to_le_bytes()[..5].to_vec())
            .collect();
        let (mut y_q5, _z_wrap) = worker_17408.eval_q5_with_wrap(&row_b, 1).unwrap();
        y_q5[73] = (y_q5[73] + 1) % (PTJ1_Q5 as u64);

        let mut w_ch = WorkerChannel::new(
            keys.address().to_bytes(),
            user_sk.verifying_key().to_bytes(),
            42,
            1_000_000,
            worker_sk.clone(),
        );
        let dummy_att = w_ch.attest(1, &row_b, y_q5.clone(), vec![0; 128], 128, 1_000).unwrap();
        let proj_337 = dummy_att.projection;

        // Build a full 401-projection Layered receipt tree (depth = 9) with matrix 337 at index 337!
        let mut projs: Vec<Projection> = (0..401u32)
            .map(|i| Projection {
                model_id: 42,
                m: 1,
                n: 128,
                prompt_root: [i as u8; 32],
                response_root: [(i.wrapping_add(1)) as u8; 32],
            })
            .collect();
        projs[337] = proj_337;
        let (layer_root, layer_path) = layer_tree(sha256, &projs, 337).unwrap();
        assert_eq!(layer_path.len(), 9);
        let receipt_leaf = layered_receipt_leaf(sha256, 42, 1_000, &[0; 32], &layer_root);
        let att_msg =
            dreggference_wire::channel::attest_message(keys.address().as_array(), 1, &receipt_leaf);
        let att_sig = worker_sk.sign(&att_msg).to_bytes();

        let mut ev = dreggference_node::channel::Evidence::for_row(
            keys.address().to_bytes(),
            1,
            DisputedReceipt::Layered {
                pipeline_model_id: 42,
                fee: 1_000,
                aux_tag: [0; 32],
                index: 337,
                projection: proj_337,
                path: layer_path,
            },
            att_sig,
            &row_b,
            &y_q5,
            0,
        )
        .unwrap();
        ev.manifest = Some(ManifestProof {
            entry: entries[337],
            path: path_337.clone(),
        });
        let conv = watcher.convict(worker_kp.pubkey().as_array(), &ev).unwrap();
        assert_eq!((conv.row, conv.col), (0, 73));

        let case_kp = Keypair::new();
        let case_rent_17408 = env.svm.minimum_balance_for_rent_exemption(case_len(17408));
        let disp_cu = send_tx(
            &mut env.svm,
            &[
                system_ix::create_account(
                    &opener.pubkey(),
                    &case_kp.pubkey(),
                    case_rent_17408,
                    case_len(17408) as u64,
                    &env.court_id,
                ),
                ix_ed25519(&[(worker_kp.pubkey().as_array(), &conv.attestation, &conv.attest_message)]),
                ix_dispute_channel(
                    &env.program_id,
                    &opener.pubkey(),
                    &keys.address(),
                    &worker_kp.pubkey(),
                    &env.court_id,
                    &case_kp.pubkey(),
                    &conv.dispute,
                ),
            ],
            &opener,
            &[&opener, &case_kp],
        );
        println!("CU[dispute_channel_projection ModelManifest 401-mat Layered K=17408 (9-sib+9-sib)]: {disp_cu}");

        let col_wit = install_witness_account(&mut env.svm, &conv.column_witness);
        let cache_kp = Keypair::new();
        let cache_len = col_dispute_cache_size(17408);
        let cache_rent_17408 = env.svm.minimum_balance_for_rent_exemption(cache_len);
        send_tx(
            &mut env.svm,
            &[
                system_ix::create_account(
                    &opener.pubkey(),
                    &cache_kp.pubkey(),
                    cache_rent_17408,
                    cache_len as u64,
                    &env.court_id,
                ),
                ix_col_init_cache(&env.court_id, &cache_kp.pubkey(), &root_17408, 128, 73),
            ],
            &opener,
            &[&opener, &cache_kp],
        );
        for g in 0..136 {
            let off = (37 + g * conv.column_record_len) as u32;
            send_tx(
                &mut env.svm,
                &[
                    ix_compute_unit_limit(400_000),
                    ix_col_import_tile(&env.court_id, &cache_kp.pubkey(), &col_wit, off),
                ],
                &opener,
                &[&opener],
            );
        }
        let res_wit = install_witness_account(&mut env.svm, &conv.resolve_witness);
        let res_cu = send_tx(
            &mut env.svm,
            &[
                ix_compute_unit_limit(1_000_000),
                ix_col_resolve_cell(&env.court_id, &case_kp.pubkey(), &cache_kp.pubkey(), &res_wit, 37, 0),
            ],
            &opener,
            &[&opener],
        );
        println!("CU[ptj1_resolve ModelManifest K=17408]: {res_cu}");
        assert_eq!(&env.svm.get_account(&case_kp.pubkey()).unwrap().data[140..142], &[2, 3]);
        let stmt = statement_digest(
            sha256,
            &root_17408,
            128,
            1,
            &proj_337.prompt_root,
            &proj_337.response_root,
            17408,
        );
        send_tx(
            &mut env.svm,
            &[ix_slash_channel_dispute(
                &env.program_id,
                &opener.pubkey(),
                &keys.address(),
                &worker_kp.pubkey(),
                &case_kp.pubkey(),
                &stmt,
                &opener.pubkey(),
                &opener_dregg,
                &env.treasury_dregg,
            )],
            &opener,
            &[&opener],
        );
        assert_eq!(token_balance(&env.svm, &opener_dregg), 25_000_000_000);
    }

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
