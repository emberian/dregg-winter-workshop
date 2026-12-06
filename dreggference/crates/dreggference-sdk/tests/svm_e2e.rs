// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Compiled-SBF end-to-end LiteSVM suite for the zero-alloc (`0 B` heap) programs:
//! `dreggference_program.so` and `dreggference_col_dispute.so` (`Dispute58`).

use std::path::PathBuf;

use dreggference_sdk::channel::{
    anon_pool_open_lookup_addresses, bond_dispute_record_pda, build_open_anon_pool_v0_tx,
    dispute_record_pda, encode_address_lookup_table_account, ix_channel_signatures,
    ix_checkpoint_channel, ix_dispute_channel, ix_ed25519, ix_force_close_finalize,
    ix_force_close_init, ix_open_anon_pool_channel, ix_open_bond_dispute, ix_open_channel,
    ix_release_bond_dispute, ix_slash_channel_dispute, ix_settle_bond_slash, ix_stream_receipt_sig,
    ix_verified_open_attestation, opslash_pda, slashed_pda, ChannelKeys, ChannelToken, Payees,
    ADDRESS_LOOKUP_TABLE_PROGRAM_ID,
};
use dreggference_sdk::{
    anon_pool_pda, anon_pool_vault_pda, config_pda, dispute58_pda, dispute58_program_pda,
    dregg_mint_address, ix_advance_operator_epoch, ix_bond_operator, ix_compute_unit_limit,
    ix_d58_challenger_pick_chunk, ix_d58_close_dispute, ix_d58_open_dispute,
    ix_d58_resolve_case_b_step, ix_d58_select_case_b, ix_d58_worker_open_y,
    ix_d58_worker_post_coarse, ix_d58_worker_post_fine, ix_deposit_anon_pool_leaf,
    ix_dispute_winning_tile, ix_init_config, ix_register_model, ix_register_stream_model,
    ix_request_unbond, ix_rotate_pool_attester, ix_withdraw_unbond, ixs_init_anon_pool,
    loader_program_address, model_pda, operator_bond_pda, operator_vault_pda, pool_nullifier_pda,
    program_data_address, registry_pda, token_2022_program_address, D58OpenDisputeArgs,
};
use dreggference_wire::anon_pool::{
    spend_ticket_nonce, AnonPoolState, InitAnonPoolArgs, OpenAnonPoolChannelArgs, PoolAttester,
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
use dreggference_wire::channel::{
    manifest_tree, qauth_message, sha256, stream_attest_message, ChannelState, DisputeArgs,
    DisputedReceipt, ManifestEntry, ManifestProof, OpenBondDisputeArgs, Projection, ReceiptMmr,
    ReceiptSource, StreamReceipt, OPEN_WINDOW_SLOTS,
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
    OperatorBond, OperatorRegistry, ProtocolConfig, RegisterModelArgs, RegisterStreamModelArgs,
    COLUMN_REVIEW_SLOTS, DEFAULT_SLASH_BPS, DEFAULT_TREASURY_BPS,
    NATIVE_SOL_MINT,
};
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
fn channel_dispute58_and_bond_dispute_cpi_slash_release_isolation() {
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
    let challenger = Keypair::new();
    env.svm.airdrop(&challenger.pubkey(), 10_000_000_000).unwrap();
    let challenger_dregg =
        create_token_account(&mut env.svm, dregg_mint_address(), challenger.pubkey(), 0);
    let client_sk = SigningKey::from_bytes(&[0x61; 32]);
    let client_pk = client_sk.verifying_key().to_bytes();

    let receipt = StreamReceipt {
        channel: [0u8; 32],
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
        &receipt.channel,
        receipt.seq,
        &receipt.query_root,
        &receipt.ksk_root,
        200,
        receipt.fee,
    );
    let client_sig = client_sk.sign(&qauth_msg).to_bytes();

    // Adversarial Falsifier S1: An attacker squats the STANDALONE 3-seed Dispute58 PDA
    // `[b"dispute58", worker, digest]` BEFORE the victim opens `OPEN_BOND_DISPUTE`.
    let squatter = Keypair::new();
    env.svm.airdrop(&squatter.pubkey(), 5_000_000_000).unwrap();
    let (standalone_pda, _) = dispute58_pda(&env.court_id, &worker_kp.pubkey(), &digest);
    send_tx(
        &mut env.svm,
        &[ix_d58_open_dispute(
            &env.court_id,
            &squatter.pubkey(),
            &D58OpenDisputeArgs {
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
            },
        )],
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
        &stall_receipt.channel,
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
        channel: [0u8; 32],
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
        &honest_receipt.channel,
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

    // Open a channel for model 42 and submit a `StreamReceipt` dispute via `DISPUTE_CHANNEL_PROJECTION`.
    let owner = Keypair::new();
    env.svm.airdrop(&owner.pubkey(), 10_000_000_000).unwrap();
    let opener = Keypair::new();
    env.svm.airdrop(&opener.pubkey(), 10_000_000_000).unwrap();
    let opener_dregg =
        create_token_account(&mut env.svm, dregg_mint_address(), opener.pubkey(), 0);
    let user_sk = SigningKey::from_bytes(&[0x77; 32]);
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

    let sr = StreamReceipt {
        channel: keys.address().to_bytes(),
        worker: worker_kp.pubkey().to_bytes(),
        model_id: 42,
        matrix_idx: 0,
        m_rows: fix0.m_rows as u32,
        seq: 1,
        issued_slot: 100,
        query_root: fix0.q_tree.root(),
        ksk_root: [0u8; 32],
        y_root: fix0.y_tree.root(),
        b_star_root: fix0.b_tree.root(),
        fee: 1_000,
    };
    let proj = Projection {
        model_id: 42,
        m: fix0.m_rows as u32,
        n: fix0.dim_n as u32,
        prompt_root: sr.query_root,
        response_root: sr.b_star_root,
    };
    let stream_disp = DisputedReceipt::Stream {
        receipt: sr,
        projection: proj,
    };
    let receipt_leaf = stream_disp.leaf(sha256).unwrap();
    let attest_msg = dreggference_wire::channel::attest_message(
        keys.address().as_array(),
        sr.seq,
        &receipt_leaf,
    );
    let attest_sig = worker_sk.sign(&attest_msg).to_bytes();
    let digest = sr.digest(sha256);
    let (cpi_case, _) = dispute58_program_pda(
        &env.court_id,
        &env.program_id,
        &worker_kp.pubkey(),
        &digest,
        &opener.pubkey(),
    );

    // Negative check 1: cross-matrix substitution (matrix 0 receipt + matrix 337 manifest proof) MUST fail!
    let bad_args = DisputeArgs {
        source: ReceiptSource::Attested { seq: 1 },
        receipt: stream_disp.clone(),
        manifest: Some(ManifestProof {
            entry: entries[337],
            path: path_337.clone(),
        }),
        h_manifest: None,
    };
    let bad_err = send_tx_err(
        &mut env.svm,
        &[
            ix_ed25519(&[(worker_kp.pubkey().as_array(), &attest_sig, &attest_msg)]),
            ix_dispute_channel(
                &env.program_id,
                &opener.pubkey(),
                &keys.address(),
                &worker_kp.pubkey(),
                &env.court_id,
                &cpi_case,
                &bad_args,
            ),
        ],
        &opener,
        &[&opener],
    );
    expect_custom(&bad_err, DreggError::ChannelDisputeInvalid);

    // Negative check 2: missing manifest proof on `num_layers > 1` MUST fail!
    let missing_args = DisputeArgs {
        source: ReceiptSource::Attested { seq: 1 },
        receipt: stream_disp.clone(),
        manifest: None,
        h_manifest: None,
    };
    let miss_err = send_tx_err(
        &mut env.svm,
        &[
            ix_ed25519(&[(worker_kp.pubkey().as_array(), &attest_sig, &attest_msg)]),
            ix_dispute_channel(
                &env.program_id,
                &opener.pubkey(),
                &keys.address(),
                &worker_kp.pubkey(),
                &env.court_id,
                &cpi_case,
                &missing_args,
            ),
        ],
        &opener,
        &[&opener],
    );
    expect_custom(&miss_err, DreggError::ChannelDisputeInvalid);

    // Honest dispute on matrix #0 of the 401-matrix manifest -> CPI Dispute58 -> slash 50/50!
    let good_args = DisputeArgs {
        source: ReceiptSource::Attested { seq: 1 },
        receipt: stream_disp.clone(),
        manifest: Some(ManifestProof {
            entry: entries[0],
            path: path_0,
        }),
        h_manifest: None,
    };
    let disp_cu = send_tx(
        &mut env.svm,
        &[
            ix_ed25519(&[(worker_kp.pubkey().as_array(), &attest_sig, &attest_msg)]),
            ix_dispute_channel(
                &env.program_id,
                &opener.pubkey(),
                &keys.address(),
                &worker_kp.pubkey(),
                &env.court_id,
                &cpi_case,
                &good_args,
            ),
        ],
        &opener,
        &[&opener],
    );
    println!("CU[dispute_channel_projection ModelManifest 401-mat Dispute58]: {disp_cu}");
    // Post b* opening on court, then drive Case B to SlashWorker!
    send_tx(
        &mut env.svm,
        &[dreggference_sdk::ix_d58_open_bstar(
            &env.court_id,
            &cpi_case,
            &opener.pubkey(),
            fix0.row_t as u32,
            fix0.col_j as u32,
            fix0.b_star[fix0.cell()],
            &fix0.b_tree.prove_bytes(fix0.cell()),
        )],
        &opener,
        &[&opener],
    );
    fix0.drive_case_b_on_svm(&mut env.svm, &env.court_id, &cpi_case, &worker_kp, &opener);
    send_tx(
        &mut env.svm,
        &[ix_slash_channel_dispute(
            &env.program_id,
            &opener.pubkey(),
            &keys.address(),
            &worker_kp.pubkey(),
            &cpi_case,
            &digest,
            &opener.pubkey(),
            &opener_dregg,
            &env.treasury_dregg,
        )],
        &opener,
        &[&opener],
    );
    assert_eq!(token_balance(&env.svm, &opener_dregg), 12_500_000_000);
    assert!(env
        .svm
        .get_account(&slashed_pda(&env.program_id, &keys.address(), &digest))
        .is_some());
    let rec_pda = dispute_record_pda(&env.program_id, &cpi_case);
    assert!(env.svm.get_account(&rec_pda).is_none());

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
    let make_open = |nullifier: [u8; 32], tag: u8, signers: &[&SigningKey]| {
        let pk_chan = Address::new_from_array(SigningKey::from_bytes(&[0x50 + tag; 32]).verifying_key().to_bytes());
        let refund = Keypair::new().pubkey();
        let keys = ChannelKeys::new(
            env.program_id,
            pk_chan,
            worker_kp.pubkey(),
            refund,
            1,
            100,
        );
        let claim = PoolOpenClaim {
            pool_id,
            depth: ANON_POOL_DEPTH as u8,
            pool_root,
            ticket_nonce: spend_ticket_nonce(&pool_id),
            nullifier,
            chan_nym: pk_chan.to_bytes(),
            channel_pda: keys.address().to_bytes(),
            amount: denom,
        };
        let args = OpenAnonPoolChannelArgs::from_claim_and_channel(
            &claim,
            keys.nonce,
            pk_chan.to_bytes(),
            refund.to_bytes(),
        );
        let sigs = sign_open_claim(&claim, signers);
        let att_ix = ix_verified_open_attestation(&sigs, 1).unwrap();
        let open_ix = ix_open_anon_pool_channel(&env.program_id, &relayer.pubkey(), &keys, &args);
        (att_ix, open_ix, keys)
    };
    let (bad_att, bad_open, _) = make_open([0x91; 32], 1, &[&att_sks[0], &att_sks[1]]);
    let old_key_err = send_tx_err(&mut env.svm, &[bad_att, bad_open], &relayer, &[&relayer]);
    expect_custom(&old_key_err, DreggError::AnonPoolUnattestedOpen);

    // Open signed by rotated-IN att_sks[7] + att_sks[0] SUCCEEDS!
    let (good_att, good_open, good_keys) =
        make_open([0x92; 32], 2, &[&att_sks[0], &att_sks[7]]);
    let open_k2_cu = send_tx(&mut env.svm, &[good_att, good_open], &relayer, &[&relayer]);
    println!("CU[open_anon_pool_channel k=2 after rotation]: {open_k2_cu}");
    assert!(env.svm.get_account(&good_keys.address()).is_some());
    assert!(env
        .svm
        .get_account(&pool_nullifier_pda(&env.program_id, &pool_id, &[0x92; 32]).0)
        .is_some());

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

    let pk_chan_k5 = Address::new_from_array(SigningKey::from_bytes(&[0x59; 32]).verifying_key().to_bytes());
    let refund_k5 = Keypair::new().pubkey();
    let keys_k5 = ChannelKeys::new(
        env.program_id,
        pk_chan_k5,
        worker_kp.pubkey(),
        refund_k5,
        1,
        100,
    );
    let claim_k5 = PoolOpenClaim {
        pool_id: pool_k5,
        depth: ANON_POOL_DEPTH as u8,
        pool_root: root_k5,
        ticket_nonce: spend_ticket_nonce(&pool_k5),
        nullifier: [0x95; 32],
        chan_nym: pk_chan_k5.to_bytes(),
        channel_pda: keys_k5.address().to_bytes(),
        amount: denom,
    };
    let args_k5 = OpenAnonPoolChannelArgs::from_claim_and_channel(
        &claim_k5,
        keys_k5.nonce,
        pk_chan_k5.to_bytes(),
        refund_k5.to_bytes(),
    );
    // 5 vendor-diverse signers (2 TDX, 2 SNP, 1 Nitro -> satisfies k=5, max_per_vendor=2)
    let sigs_k5 = sign_open_claim(
        &claim_k5,
        &[&att_sks[0], &att_sks[1], &att_sks[2], &att_sks[3], &att_sks[4]],
    );
    let att_ix_k5 = ix_verified_open_attestation(&sigs_k5, 1).unwrap();
    let open_ix_k5 =
        ix_open_anon_pool_channel(&env.program_id, &relayer.pubkey(), &keys_k5, &args_k5);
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
        "CU[open_anon_pool_channel v0_ALT k=5 M=7]: {} CU ({} B wire <= 1232 B MTU)",
        meta_k5.compute_units_consumed,
        wire_k5.len()
    );
    assert!(env.svm.get_account(&keys_k5.address()).is_some());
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

    let mut run_open = |label: &str, root: [u8; 32], tag: u8| {
        let pk_chan = Address::new_from_array(
            SigningKey::from_bytes(&[0x60 + tag; 32])
                .verifying_key()
                .to_bytes(),
        );
        let refund = Address::new_from_array([0x70 + tag; 32]);
        let keys = ChannelKeys::new(program_id, pk_chan, worker_kp.pubkey(), refund, 1, 100);
        let claim = PoolOpenClaim {
            pool_id,
            depth: ANON_POOL_DEPTH as u8,
            pool_root: root,
            ticket_nonce: spend_ticket_nonce(&pool_id),
            nullifier: [0xC0 + tag; 32],
            chan_nym: pk_chan.to_bytes(),
            channel_pda: keys.address().to_bytes(),
            amount: denom,
        };
        let args = OpenAnonPoolChannelArgs::from_claim_and_channel(
            &claim,
            keys.nonce,
            pk_chan.to_bytes(),
            refund.to_bytes(),
        );
        let sigs = sign_open_claim(&claim, &[&att_sks[0], &att_sks[1]]);
        let att_ix = ix_verified_open_attestation(&sigs, 1).unwrap();
        let open_ix = ix_open_anon_pool_channel(&program_id, &relayer.pubkey(), &keys, &args);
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
        fraud_digest, ix_finalize_ed448_fraud_slash, ix_finalize_node_id,
        ix_open_ed448_fraud_slash, ix_register_operator_node_id, ix_step_ed448, node_id_pda,
        pop_job_pda, register_node_id_args, signed_statement,
    };
    use dreggference_sdk::ed448_slash::ed448_job_pda;
    use dreggference_wire::dregg_id::ed448::Ed448SigningKey;
    use dreggference_wire::dregg_id::node::OperatorId;
    use dreggference_wire::dregg_id::slash::{FraudKind, FraudStatement};
    use dreggference_wire::dregg_id::x448::X448Secret;
    use dreggference_wire::ed448_slash::{
        job, job_state, Ed448Job, OpenEd448FraudArgs, OperatorNodeIdentity,
    };

    /// Mainnet per-transaction compute ceiling; every transaction below requests exactly this.
    const TX_CU_LIMIT: u32 = 1_400_000;
    /// Safety margin every measured transaction must stay under.
    const TX_CU_BUDGET: u64 = 1_350_000;

    struct CuLog {
        label: &'static str,
        txs: Vec<u64>,
    }

    impl CuLog {
        fn new(label: &'static str) -> Self {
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

    fn register(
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
        let mut args = register_node_id_args(&op.pubkey(), signer, x448, pq_root);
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
        let job_addr = ed448_job_pda(&pid, &ch.kp.pubkey(), &digest).0;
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
        let args = register_node_id_args(&op.pubkey(), &sk, [1; 56], pq_root);
        let f = send_err(&mut env, ix_register_operator_node_id(&pid, &op.pubkey(), &args), &op);
        expect_custom(&f, DreggError::NodeIdentityInvalid);

        let cfg_slash = |total: u64| total * DEFAULT_SLASH_BPS as u64 / 10_000;

        // 3. Single accused-signed statement -> real $DREGG slash.
        let ch = new_challenger(&mut env);
        let s1 = stmt(FraudKind::CorruptQuorumShard, operator_id, 1, 0xa1);
        let (stmt_a, sig_a) = signed_statement(&s1, &sk);
        let single = OpenEd448FraudArgs { stmt_a, sig_a, second: None };
        let before = bond(&env, &op.pubkey());
        let treasury_before = token_balance(&env.svm, &env.treasury_dregg);
        let mut log = CuLog::new("single_sig_fraud_slash");
        assert_eq!(prove(&mut env, &ch, &op.pubkey(), &single, &mut log), job_state::ACCEPTED);
        log.report();
        let after = bond(&env, &op.pubkey());
        let slashed = cfg_slash(before.bonded_amount + before.unbonding_amount);
        assert!(slashed > 0);
        assert_eq!(after.slashed_count, before.slashed_count + 1);
        assert_eq!(after.total_slashed, before.total_slashed + slashed);
        assert_eq!(after.bonded_amount, before.bonded_amount - slashed);
        assert_eq!(token_balance(&env.svm, &ch.dregg), slashed / 2);
        assert_eq!(
            token_balance(&env.svm, &env.treasury_dregg),
            treasury_before + (slashed - slashed / 2)
        );
        let digest = fraud_digest(&single).unwrap();
        assert!(env
            .svm
            .get_account(&opslash_pda(&pid, &op.pubkey(), &digest))
            .is_some_and(|a| a.data.len() == 16));

        // 4. Replay of the same statement (by anyone) is refused at OPEN.
        let ch2 = new_challenger(&mut env);
        let f = send_err(
            &mut env,
            ix_open_ed448_fraud_slash(&pid, &ch2.kp.pubkey(), &op.pubkey(), &single),
            &ch2.kp,
        );
        expect_custom(&f, DreggError::ReceiptAlreadySlashed);

        // 5. Forged signature (statement signed by a key that is not the operator's): cranked to
        //    REJECTED, finalize closes the job with no slash and releases the bond pin.
        let s2 = stmt(FraudKind::CorruptQuorumShard, operator_id, 2, 0xb2);
        let (stmt_f, sig_f) = signed_statement(&s2, &other_sk);
        let forged = OpenEd448FraudArgs { stmt_a: stmt_f, sig_a: sig_f, second: None };
        let before = bond(&env, &op.pubkey());
        let mut log = CuLog::new("forged_sig_fraud");
        assert_eq!(prove(&mut env, &ch2, &op.pubkey(), &forged, &mut log), job_state::REJECTED);
        log.report();
        let after = bond(&env, &op.pubkey());
        assert_eq!(after.bonded_amount, before.bonded_amount);
        assert_eq!(after.slashed_count, before.slashed_count);
        assert_eq!(token_balance(&env.svm, &ch2.dregg), 0);
        let fd = fraud_digest(&forged).unwrap();
        assert!(env
            .svm
            .get_account(&opslash_pda(&pid, &op.pubkey(), &fd))
            .map_or(true, |a| a.data.is_empty()));

        // 6. Statements about a different OperatorId, and an Equivocation-kind single, are refused.
        let wrong = stmt(FraudKind::CorruptQuorumShard, OperatorId([9; 32]), 3, 0xc3);
        let (sw, gw) = signed_statement(&wrong, &sk);
        let f = send_err(
            &mut env,
            ix_open_ed448_fraud_slash(
                &pid,
                &ch2.kp.pubkey(),
                &op.pubkey(),
                &OpenEd448FraudArgs { stmt_a: sw, sig_a: gw, second: None },
            ),
            &ch2.kp,
        );
        expect_custom(&f, DreggError::Ed448FraudInvalid);

        // 7. Dual-signature equivocation: two conflicting statements for one slot.
        let ea = stmt(FraudKind::Equivocation, operator_id, 7, 0xe1);
        let eb = stmt(FraudKind::Equivocation, operator_id, 7, 0xe2);
        let (sa, ga) = signed_statement(&ea, &sk);
        let (sb, gb) = signed_statement(&eb, &sk);
        let equiv = OpenEd448FraudArgs { stmt_a: sa, sig_a: ga, second: Some((sb, gb)) };
        let f = send_err(
            &mut env,
            ix_open_ed448_fraud_slash(
                &pid,
                &ch2.kp.pubkey(),
                &op.pubkey(),
                &OpenEd448FraudArgs { stmt_a: sa, sig_a: ga, second: Some((sa, ga)) },
            ),
            &ch2.kp,
        );
        expect_custom(&f, DreggError::Ed448FraudInvalid);
        let before = bond(&env, &op.pubkey());
        let ch3 = new_challenger(&mut env);
        let mut log = CuLog::new("equivocation_fraud_slash");
        assert_eq!(prove(&mut env, &ch3, &op.pubkey(), &equiv, &mut log), job_state::ACCEPTED);
        log.report();
        let after = bond(&env, &op.pubkey());
        let slashed = cfg_slash(before.bonded_amount + before.unbonding_amount);
        assert_eq!(after.slashed_count, before.slashed_count + 1);
        assert_eq!(after.bonded_amount, before.bonded_amount - slashed);
        assert_eq!(token_balance(&env.svm, &ch3.dregg), slashed / 2);

        // 8. The same equivocated slot presented in the other order is a replay.
        let swapped = OpenEd448FraudArgs { stmt_a: sb, sig_a: gb, second: Some((sa, ga)) };
        let f = send_err(
            &mut env,
            ix_open_ed448_fraud_slash(&pid, &ch2.kp.pubkey(), &op.pubkey(), &swapped),
            &ch2.kp,
        );
        expect_custom(&f, DreggError::ReceiptAlreadySlashed);

        // 9. Equivocation whose second signature is forged: first verifies, second rejects.
        let fa = stmt(FraudKind::Equivocation, operator_id, 8, 0xf1);
        let fb = stmt(FraudKind::Equivocation, operator_id, 8, 0xf2);
        let (fsa, fga) = signed_statement(&fa, &sk);
        let (fsb, mut fgb) = signed_statement(&fb, &sk);
        fgb[3] ^= 0x10;
        let half_forged = OpenEd448FraudArgs { stmt_a: fsa, sig_a: fga, second: Some((fsb, fgb)) };
        let before = bond(&env, &op.pubkey());
        let mut log = CuLog::new("equivocation_second_sig_forged");
        assert_eq!(prove(&mut env, &ch2, &op.pubkey(), &half_forged, &mut log), job_state::REJECTED);
        log.report();
        assert_eq!(bond(&env, &op.pubkey()).bonded_amount, before.bonded_amount);

        // 10. STEP on a finished/closed job and FINALIZE of a running job are refused.
        let pending = OpenEd448FraudArgs {
            stmt_a: signed_statement(&stmt(FraudKind::ForgedKingRoot, operator_id, 9, 0x99), &sk).0,
            sig_a: signed_statement(&stmt(FraudKind::ForgedKingRoot, operator_id, 9, 0x99), &sk).1,
            second: None,
        };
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
        let job_addr = ed448_job_pda(&pid, &ch2.kp.pubkey(), &pd).0;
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
    }
}
