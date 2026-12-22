// SPDX-License-Identifier: AGPL-3.0-or-later
//! A shielded `CoReceipt` order on LiteSVM, on the compiled programs: created from a Pool5 note,
//! refused by the ordinary spend and consolidation circuits, cancelled by its owner before expiry and
//! reclaimed after it. A second cancel meets the first one's nullifier, and a pool that asks for
//! Standard128 refuses a verified Everyday80 receipt.

use std::path::PathBuf;
use std::time::Instant;

use dreggference_sdk::coreceipt_flash::{
    ix_cancel_or_reclaim_coreceipt, ix_deposit_pool5_note, ix_init_pool5, ix_spend_pool5_private,
    pool5_asset_vault_pda, pool5_pda, pool5_token_vault_pda,
};
use dreggference_sdk::pool_tab::{
    build_zk_tx_v1, zk_stage_can_finish, ix_zk_close_stage, ix_zk_freeze_vk,
    ix_zk_verify_crank_auto, zk_vk_packets_v1, zk_stage_packets_v1, zk_stage_pda, zk_stage_verified,
    zk_vk_frozen, zk_vk_pda,
};
use dreggference_sdk::{
    dregg_mint_address, ix_init_config, loader_program_address,
    program_data_address, token_2022_program_address,
};
use dreggference_wire::anon_pool::ZK_RECEIPT_TIER;
use dreggference_wire::coreceipt_flash::{
    coreceipt_cancel_binding, coreceipt_cancel_statements_root, coreceipt_fill_d2_vk,
    coreceipt_fill_key, prove_coreceipt_fill, CancelOrReclaimCoReceiptArgs, CoReceiptFillWitness,
    DepositPool5NoteArgs, InitPool5Args, ShieldedCoReceiptTerms, SpendPool5PrivateArgs,
    CANCEL_MODE_OWNER_CANCEL, CANCEL_MODE_POST_EXPIRY_RECLAIM, CORECEIPT_ACTION_MAKER_CANCEL,
    CORECEIPT_ACTION_POST_EXPIRY_RECLAIM,
};
use dreggference_wire::pool5::{
    pool5_nullifier, pool5_scope, pool5_spend_binding, DrgPool5Note, Pool5AssetVault,
    Pool5ConsolidateInput, Pool5ConsolidateWitness, Pool5Error, Pool5State, SparsePool5Tree,
};
use dreggference_wire::protocol::{
    DreggError, InitConfigArgs, ProtocolConfig, DEFAULT_SLASH_BPS, DEFAULT_TREASURY_BPS,
};
use dsig_solana_wire::pcs::SolanaSecurityTier;
use dsig_solana_wire::slab::{
    STEP_BF_SUMCHECK, STEP_BF_WFINAL, STEP_DONE, STEP_FINAL_CHECK, STEP_INNER_EQ, STEP_INNER_FINAL,
    STEP_INNER_TREES, STEP_OUTER, STEP_OUTER_CONST, STEP_OUTER_EQ, STEP_PUB_AND_INNER,
    STEP_RING_SWITCH, STEP_SHOUT_GKR, STEP_SHOUT_T, STEP_SLIR_CONST, STEP_SLIR_WEIGHTS,
    STEP_TREE0_LEAVES, STEP_TREE0_MERKLE, STEP_WEIGHT_FOLD, STEP_WPRG_WEIGHTS,
};
use dsig_solana_wire::wire::{STAGE_CRANK_STEP, STAGE_TREE_CURSOR};
use dsig_solana_wire::wprg::VkView;
use litesvm::types::{FailedTransactionMetadata, TransactionMetadata};
use litesvm::LiteSVM;
use panzk_passkey::prf_custody::{GuardianMember, GuardianPolicy, GuardianVendor};
use panzk_passkey_wasm::pool5::{
    pool5_spend_vk, Pool5DepthMode, Pool5SpendRequest, Pool5VaultInput, WasmPool5Vault,
};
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

const SOL: u64 = 1_000_000_000;

fn deploy_so(name: &str) -> PathBuf {
    let env_key = match name {
        "dreggference_program.so" => "DREGG_PROGRAM_SO",
        _ => "DSIG_SOLANA_SBF_SO",
    };
    if let Some(p) = std::env::var_os(env_key) {
        return PathBuf::from(p);
    }
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let candidates: &[&str] = if name == "dsig_solana_sbf.so" {
        &["../../../dsig-v2/crates/dsig-solana-sbf/target/deploy"]
    } else {
        &["../dreggference-program/target/deploy", "../../target/deploy"]
    };
    for dir in candidates {
        let p = manifest.join(dir).join(name);
        if p.exists() {
            return p;
        }
    }
    panic!(
        "missing compiled SBF binary {name}; build with cargo-build-sbf first (searched {candidates:?})"
    );
}

#[path = "support/v1.rs"]
mod v1;
use v1::Cost;

fn send_meta(
    svm: &mut LiteSVM,
    ixs: &[Instruction],
    payer: &Keypair,
    signers: &[&Keypair],
) -> TransactionMetadata {
    svm.expire_blockhash();
    let bh = svm.latest_blockhash();
    let tx = build_zk_tx_v1(ixs, &payer.pubkey(), signers, bh, Some(1_400_000)).expect("v1");
    let bytes = tx.message.serialize().len() + 64 * tx.signatures.len();
    assert!(bytes <= 4096);
    let meta = svm
        .send_transaction(tx)
        .unwrap_or_else(|e| panic!("tx failed: {:?}\nlogs:\n{}", e.err, e.meta.logs.join("\n")));
    println!(
        "[APPLY] op={} signed_bytes={bytes} cu={}",
        ixs[0].data[0], meta.compute_units_consumed
    );
    meta
}

fn send_err(
    svm: &mut LiteSVM,
    ixs: &[Instruction],
    payer: &Keypair,
    signers: &[&Keypair],
) -> FailedTransactionMetadata {
    svm.expire_blockhash();
    let bh = svm.latest_blockhash();
    let tx = build_zk_tx_v1(ixs, &payer.pubkey(), signers, bh, Some(1_400_000)).expect("v1");
    let bytes = tx.message.serialize().len() + 64 * tx.signatures.len();
    assert!(bytes <= 4096);
    svm.send_transaction(tx)
        .expect_err("expected transaction to fail")
}

fn expect_custom(failed: &FailedTransactionMetadata, code: u32, label: &str) {
    let shown = format!("{:?}", failed.err);
    assert!(
        shown.contains(&format!("Custom({code})")),
        "[{label}] expected Custom({code}), got {shown}\nlogs:\n{}",
        failed.meta.logs.join("\n")
    );
}

fn warp_slot(svm: &mut LiteSVM, slot: u64) {
    let mut c = svm.get_sysvar::<Clock>();
    c.slot = slot;
    svm.set_sysvar::<Clock>(&c);
}

fn set_token22_mint(svm: &mut LiteSVM, mint: Address, decimals: u8) {
    let state = TokenMintState {
        mint_authority: COption::Some(Address::new_unique()),
        supply: 1_000_000_000_000,
        decimals,
        is_initialized: true,
        freeze_authority: COption::None,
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

fn create_token22_account(svm: &mut LiteSVM, mint: Address, owner: Address, amount: u64) -> Address {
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

fn token22_balance(svm: &LiteSVM, addr: &Address) -> u64 {
    let acc = svm.get_account(addr).expect("token-2022 account exists");
    TokenAccountState::unpack(&acc.data[..TokenAccountState::LEN])
        .unwrap()
        .amount
}

fn step_name(step: u8, tree: u8) -> String {
    match step {
        STEP_OUTER => "Outer".into(),
        STEP_SHOUT_T => "ShoutT".into(),
        STEP_SHOUT_GKR => "ShoutGKR".into(),
        STEP_PUB_AND_INNER => "PubInner".into(),
        STEP_WPRG_WEIGHTS => "WprgWeights".into(),
        STEP_INNER_FINAL => "InnerFinal".into(),
        STEP_RING_SWITCH => "RingSwitch".into(),
        STEP_BF_SUMCHECK => "BfSumcheck".into(),
        STEP_BF_WFINAL => "BfWfinal".into(),
        STEP_TREE0_LEAVES => "Tree0Leaves".into(),
        STEP_TREE0_MERKLE => "Tree0Merkle".into(),
        STEP_INNER_TREES => format!("InnerTree{tree}"),
        STEP_FINAL_CHECK => "FinalPoly".into(),
        STEP_DONE => "Done".into(),
        STEP_OUTER_EQ => "OuterEq".into(),
        STEP_OUTER_CONST => "OuterConst".into(),
        STEP_INNER_EQ => "InnerEq".into(),
        STEP_WEIGHT_FOLD => "WeightFold".into(),
        STEP_SLIR_CONST => "SlirConst".into(),
        STEP_SLIR_WEIGHTS => "SlirWeights".into(),
        _ => format!("Step{step}"),
    }
}

/// Upload and freeze a real `WprgVk` PDA on `dsig_solana_sbf.so`.
fn upload_and_freeze_vk(
    svm: &mut LiteSVM,
    verifier: &Address,
    writer: &Keypair,
    salt: &[u8; 32],
    vk_payload: &[u8],
    label: &str,
) -> Address {
    let vk_pda = zk_vk_pda(verifier, &writer.pubkey(), salt);
    let mut cost = Cost::default();
    for packet in zk_vk_packets_v1(verifier, &writer.pubkey(), salt, vk_payload).unwrap() {
        cost.send(svm, writer, &packet);
    }
    let mut freezes = 1;
    while !zk_vk_frozen(&svm.get_account(&vk_pda).unwrap().data) {
        assert!(freezes < 32, "key {label} did not freeze");
        cost.send(
            svm,
            writer,
            &[ix_zk_freeze_vk(verifier, &writer.pubkey(), salt)],
        );
        freezes += 1;
    }
    println!(
        "[VK {label}] payload={} freezes={freezes} {cost:?}",
        vk_payload.len()
    );
    vk_pda
}

/// Stage a proof (with explicit tier), freeze it, and crank every `OP_VERIFY_CRANK` sub-step on
/// `dsig_solana_sbf.so`, asserting every crank stays strictly `<= 1,400,000 CU`.
#[allow(clippy::too_many_arguments)]
fn stage_and_crank_proof(
    svm: &mut LiteSVM,
    verifier: &Address,
    writer: &Keypair,
    vk_pda: &Address,
    vk_payload: &[u8],
    salt: &[u8; 32],
    statements_root: &[u8; 32],
    tier: u8,
    proof: &[u8],
    finish_in_apply: bool,
    label: &str,
) -> Address {
    let stage_pda = zk_stage_pda(verifier, &writer.pubkey(), salt);
    let vk_view = VkView::parse(vk_payload).expect("valid vk_payload");
    let tail_len = vk_view.wprg.scratch_tail_bytes_for_tier(tier);
    let packets = zk_stage_packets_v1(
        verifier,
        &writer.pubkey(),
        vk_pda,
        salt,
        statements_root,
        tier,
        proof,
        tail_len,
        1,
    )
    .unwrap();
    let mut cost = Cost::default();
    for packet in &packets {
        cost.send(svm, writer, packet);
    }
    let mut remaining = 0;
    let mut by_step: Vec<(String, usize, u64, u64)> = Vec::new();
    loop {
        let acc = svm.get_account(&stage_pda).unwrap();
        if zk_stage_verified(&acc.data) || (finish_in_apply && zk_stage_can_finish(&acc.data)) {
            break;
        }
        let lbl = step_name(acc.data[STAGE_CRANK_STEP], acc.data[STAGE_TREE_CURSOR]);
        let crank = ix_zk_verify_crank_auto(verifier, vk_pda, &stage_pda);
        let cu = cost.send(svm, writer, &[crank]);
        remaining += 1;
        match by_step.iter_mut().find(|(l, _, _, _)| *l == lbl) {
            Some((_, n, mx, sum)) => {
                *sum += cu;
                *n += 1;
                *mx = (*mx).max(cu);
            }
            None => by_step.push((lbl, 1, cu, cu)),
        }
        assert!(
            remaining < 1_500,
            "[{label}] did not verify within 1,500 cranks"
        );
    }
    println!("[CRANK {label}] tier={tier} proof={} tail={tail_len} through_first={} remaining={remaining} allow_fused_finish={finish_in_apply} {cost:?}", proof.len(), packets.len());
    for (lbl, n, mx, sum) in &by_step {
        println!("    - {lbl}: {n} step(s), {sum} CU, max {mx} CU");
        if lbl == "WprgWeights" && tail_len > 0 {
            let rows = if tier == ZK_RECEIPT_TIER { 260 } else { 90 };
            assert!(*n <= vk_view.wprg.num_and_rows.div_ceil(rows), "unprofiled key: {label}");
        }
    }
    stage_pda
}

fn sample_guardian_policy() -> GuardianPolicy {
    GuardianPolicy {
        threshold: 2,
        min_distinct_vendors: 2,
        require_conjunctive_pq: true,
        members: vec![
            GuardianMember {
                vendor: GuardianVendor::AppleSecureEnclave,
                passkey_key_commitment: Some([0x11; 32]),
                pq_key_id: None,
            },
            GuardianMember {
                vendor: GuardianVendor::AndroidTitan,
                passkey_key_commitment: Some([0x22; 32]),
                pq_key_id: Some([0xA2; 32]),
            },
            GuardianMember {
                vendor: GuardianVendor::PqColdKey,
                passkey_key_commitment: None,
                pq_key_id: Some([0xA3; 32]),
            },
        ],
    }
}

#[test]
fn coreceipt_cancel_and_reclaim_everyday80() {
    run(SolanaSecurityTier::Everyday80);
}

#[test]
#[ignore = "a counted crank of the depth-2 spend key exceeds 1.4M CU at Standard128"]
fn coreceipt_cancel_and_reclaim_standard128() {
    run(SolanaSecurityTier::Standard128);
}

fn run(tier: SolanaSecurityTier) {
    let t_start = Instant::now();
    let mut svm = LiteSVM::new();

    // ---------------------------------------------------------------------------------------------
    // 0. Deploy REAL SBPFv3 programs (`dsig_solana_sbf.so` + `dreggference_program.so`),
    //    initialize ProtocolConfig, Token-2022 Mint-A & Mint-B, and upload the spend and order VKs.
    // ---------------------------------------------------------------------------------------------
    let program_id = Address::new_unique();
    let verifier_id = Address::new_from_array([0xE7; 32]);
    svm.add_program_from_file(program_id, deploy_so("dreggference_program.so"))
        .unwrap();
    svm.add_program_from_file(verifier_id, deploy_so("dsig_solana_sbf.so"))
        .unwrap();
    warp_slot(&mut svm, 150);

    let authority = Keypair::new();
    let maker = Keypair::new();
    for kp in [&authority, &maker] {
        svm.airdrop(&kp.pubkey(), 200 * SOL).unwrap();
    }

    // Install Upgradeable Loader ProgramData so `INIT_CONFIG` authorizes `authority`.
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
    set_token22_mint(&mut svm, dregg_mint, 6);
    let treasury = Address::new_unique();
    svm.airdrop(&treasury, SOL).unwrap();

    let init_cfg = send_meta(
        &mut svm,
        &[ix_init_config(
            &program_id,
            &authority.pubkey(),
            &InitConfigArgs {
                col_dispute_program_id: verifier_id.to_bytes(),
                dregg_mint: dregg_mint.to_bytes(),
                builder_treasury: treasury.to_bytes(),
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
    println!("[CU] INIT_CONFIG: {}", init_cfg.compute_units_consumed);

    // Real Token-2022 mints: Mint-A (sell asset) & Mint-B (buy asset).
    let tok22 = token_2022_program_address();
    let mint_a = Address::new_unique();
    let mint_b = Address::new_unique();
    set_token22_mint(&mut svm, mint_a, 6);
    set_token22_mint(&mut svm, mint_b, 6);

    let maker_tok_a = create_token22_account(&mut svm, mint_a, maker.pubkey(), 1_350);

    // Upload & freeze the spend and order VKs on `dsig_solana_sbf.so`:
    let (spend_vk_payload, spend_vk_digest) = pool5_spend_vk(Pool5DepthMode::FastD2);
    let spend_vk_pda = upload_and_freeze_vk(
        &mut svm,
        &verifier_id,
        &authority,
        &[0xA1; 32],
        spend_vk_payload,
        "pool5_spend_d2",
    );

    let (fill_vk_payload, fill_vk_digest) = coreceipt_fill_d2_vk();
    let fill_vk_pda = upload_and_freeze_vk(
        &mut svm,
        &verifier_id,
        &authority,
        &[0xA2; 32],
        fill_vk_payload,
        "coreceipt_fill_d2",
    );

    // Initialize `DRGPOOL5` with the selected minimum tier!
    let pool_id = [0x55; 32];
    let cluster_genesis = [0x77; 32];
    let pool_scope = pool5_scope(program_id.as_array(), &cluster_genesis, &pool_id);
    let (pool5_addr, _) = pool5_pda(&program_id, &pool_id);

    let init_args = InitPool5Args {
        pool_id,
        cluster_genesis,
        verifier_program: verifier_id.to_bytes(),
        spend_vk_digest: *spend_vk_digest,
        coreceipt_fill_vk_digest: *fill_vk_digest,
        payword_vk_digest: dreggference_wire::pool5_payword::pool5_payword_d2_vk().1,
        joinsplit_vk_digest: dreggference_wire::pool5_joinsplit::pool5_joinsplit_vk(2)
            .expect("depth-2 joinsplit vk")
            .1,
        association_vk_digest: panzk_zkvm::pool5_joinsplit_poi::pool5_association_sbf_vk(2).unwrap().1,
        depth: 2,
        min_security_tier: tier.tag(),
    };
    let init_pool_meta = send_meta(
        &mut svm,
        &[
            ix_init_pool5(
                &program_id,
                &authority.pubkey(),
                &init_args,
            ),
        ],
        &authority,
        &[&authority],
    );
    println!(
        "[CU] INIT_POOL5 (d=2, min_tier={tier:?}): {}",
        init_pool_meta.compute_units_consumed
    );

    let mut tree = SparsePool5Tree::new(2).unwrap();
    let check_pool_sync = |svm: &LiteSVM, tree: &SparsePool5Tree| {
        let acc = svm.get_account(&pool5_addr).unwrap();
        let st = Pool5State::load(acc.data.as_slice()).unwrap();
        assert_eq!(st.min_security_tier(), tier.tag());
        assert_eq!(st.next_leaf_index(), tree.len());
        assert_eq!(st.current_root(), tree.root());
    };
    check_pool_sync(&svm, &tree);

    // ---------------------------------------------------------------------------------------------
    // 1. Maker opens `FaceIdPrfCustody` (`WasmPool5Vault`), shields `1,000` Token-A into `DRGPOOL5`,
    //    and proves a `2-in / 3-out` `SPEND_POOL5_PRIVATE` creating a
    //    `ShieldedCoReceipt` (`sell 600 Token-A for >= 1,200 Token-B`).
    // ---------------------------------------------------------------------------------------------
    let guardian_policy = sample_guardian_policy();
    let maker_vault = WasmPool5Vault::open([0x3Au8; 32], Some(&guardian_policy)).unwrap();
    let maker_desc = maker_vault.descriptor();
    maker_desc.verify().unwrap();

    let deposit_note = DrgPool5Note::standard(
        mint_a.to_bytes(),
        1_000,
        maker_desc.owner_root,
        [0x11; 24],
    );
    let dep_meta = send_meta(
        &mut svm,
        &[
            ix_deposit_pool5_note(
                &program_id,
                &maker.pubkey(),
                &pool_id,
                &DepositPool5NoteArgs {
                    note: deposit_note,
                    decimals: 6,
                },
                Some((&maker_tok_a, &tok22)),
            ),
        ],
        &maker,
        &[&maker],
    );
    println!(
        "[CU] DEPOSIT_POOL5_NOTE (1,000 Token-A): {}",
        dep_meta.compute_units_consumed
    );
    let (dep_idx, root_after_dep) = tree.insert(deposit_note.commitment()).unwrap();
    assert_eq!(dep_idx, 0);
    check_pool_sync(&svm, &tree);

    let (vault_a_pda, _) = pool5_asset_vault_pda(&program_id, &pool_id, mint_a.as_array());
    let (vault_a_tok, _) = pool5_token_vault_pda(&program_id, &pool_id, mint_a.as_array());
    assert_eq!(token22_balance(&svm, &maker_tok_a), 350);
    assert_eq!(token22_balance(&svm, &vault_a_tok), 1_000);
    let va_state = Pool5AssetVault::unpack(&svm.get_account(&vault_a_pda).unwrap().data).unwrap();
    assert_eq!(va_state.liability, 1_000);

    // Create `ShieldedCoReceipt` terms (`sell 600 Token-A for >= 1,200 Token-B`, `min_lot = 100`).
    let terms = ShieldedCoReceiptTerms {
        sell_mint: mint_a.to_bytes(),
        buy_mint: mint_b.to_bytes(),
        total_sell: 600,
        start_min_buy: 1_200,
        end_min_buy: 1_200,
        auction_start_slot: 100,
        auction_end_slot: 200,
        expiry_slot: 500,
        min_lot: 100,
        receive_precommit: maker_desc.receive_precommit,
        owner_root: maker_desc.owner_root,
        predicate_vk_digest: [0u8; 32],
        linked_context_digest: [0u8; 32],
        nonce: [0x61; 32],
    };
    terms.validate().unwrap();

    let (dep_path, _) = tree.opening(dep_idx).unwrap();
    let fill_secret = [0x8F; 32];
    let order_salt = [0x21; 24];
    let order_note = terms.initial_note(&fill_secret, order_salt);
    let change_note = DrgPool5Note::standard(mint_a.to_bytes(), 400, maker_desc.owner_root, [0x22; 24]);
    let zero_fee_note = DrgPool5Note::standard(mint_a.to_bytes(), 0, maker_desc.owner_root, [0x23; 24]);
    let create_memo_hash = [0xB1; 32];
    let create_binding = pool5_spend_binding(
        program_id.as_array(),
        &pool_id,
        maker.pubkey().as_array(),
        &[0u8; 32],
        6,
        &create_memo_hash,
    );
    let create_req = Pool5SpendRequest::create_coreceipt_order(
        Pool5DepthMode::FastD2,
        tier,
        root_after_dep,
        pool_scope,
        [
            Pool5VaultInput {
                note: deposit_note,
                is_dummy: false,
                leaf_idx: u64::from(dep_idx),
                path: dep_path,
            },
            Pool5VaultInput::dummy(2, maker_desc.owner_root, [0x29; 24]),
        ],
        &terms,
        &fill_secret,
        order_salt,
        change_note,
        zero_fee_note,
        create_binding,
    )
    .unwrap();
    let t_p1 = Instant::now();
    let create_bundle = maker_vault.prove_spend(&create_req, &[0xD1; 32]).unwrap();
    println!(
        "[PROVE] SPEND_POOL5_PRIVATE (create CoReceipt, {tier:?}): {:.2} ms, proof={} B",
        t_p1.elapsed().as_secs_f64() * 1_000.0,
        create_bundle.proof_bytes.len()
    );

    let create_stage = stage_and_crank_proof(
        &mut svm,
        &verifier_id,
        &maker,
        &spend_vk_pda,
        spend_vk_payload,
        &[0x11; 32],
        &create_bundle.statements_root,
        tier.tag(),
        &create_bundle.proof_bytes,
        false,
        "SPEND1_CREATE_CORECEIPT",
    );
    let create_meta = send_meta(
        &mut svm,
        &[
            ix_spend_pool5_private(
                &program_id,
                &maker.pubkey(),
                &verifier_id,
                &create_stage,
                &pool_id,
                &maker.pubkey(),
                &SpendPool5PrivateArgs {
                    pool_root: create_bundle.statement.pool_root,
                    nf0: create_bundle.statement.nf0,
                    nf1: create_bundle.statement.nf1,
                    cm_out: create_bundle.statement.cm_out,
                    pub_asset: create_bundle.statement.pub_asset,
                    pub_out: create_bundle.statement.pub_out,
                    memo_hash: create_memo_hash,
                    decimals: 6,
                },
                None,
            ),
        ],
        &maker,
        &[&maker],
    );
    println!(
        "[CU] SPEND_POOL5_PRIVATE (create ShieldedCoReceipt 600 Token-A): {}",
        create_meta.compute_units_consumed
    );
    assert!(svm.get_account(&create_stage).is_none(), "stage must close via CPI");

    let (order_idx, _) = tree.insert(order_note.commitment()).unwrap();
    let (_chg_idx, _) = tree.insert(change_note.commitment()).unwrap();
    let (_fee_idx, root_after_create) = tree.insert(zero_fee_note.commitment()).unwrap();
    assert_eq!(order_idx, 1);
    check_pool_sync(&svm, &tree);

    // P0 Tooth (1-Note-1-Nullifier Law): attempting to spend or consolidate an active typed
    // `ShieldedCoReceipt` note (`app_tag != 0`) through standard `sk_spend` circuits MUST fail!
    let (order_path_check, _) = tree.opening(order_idx).unwrap();
    let bad_typed_spend_req = Pool5SpendRequest {
        mode: Pool5DepthMode::FastD2,
        tier: SolanaSecurityTier::Everyday80,
        pool_root: root_after_create,
        pool_scope,
        tx_asset_id: mint_a.to_bytes(),
        inputs: [
            Pool5VaultInput {
                note: order_note,
                is_dummy: false,
                leaf_idx: u64::from(order_idx),
                path: order_path_check.clone(),
            },
            Pool5VaultInput::dummy(2, maker_desc.owner_root, [0x2A; 24]),
        ],
        outputs: [
            DrgPool5Note::standard(mint_a.to_bytes(), 600, maker_desc.owner_root, [0x2B; 24]),
            DrgPool5Note::standard(mint_a.to_bytes(), 0, maker_desc.owner_root, [0x2C; 24]),
            DrgPool5Note::standard(mint_a.to_bytes(), 0, maker_desc.owner_root, [0x2D; 24]),
        ],
        pub_out: 0,
        reveal_pub_asset_when_zero: false,
        binding: [0xEE; 32],
    };
    assert!(
        maker_vault.prove_spend(&bad_typed_spend_req, &[0xDE; 32]).is_err(),
        "standard Pool5Spend MUST refuse active typed ShieldedCoReceipt notes"
    );
    let maker_custody_check =
        panzk_passkey::prf_custody::FaceIdPrfCustody::from_prf_secret([0x3Au8; 32]).unwrap();
    let bad_cons_inputs: [Pool5ConsolidateInput; 8] = core::array::from_fn(|i| match i {
        0 => Pool5ConsolidateInput {
            active: true,
            note: order_note,
            leaf_idx: u64::from(order_idx),
            path: order_path_check.clone(),
        },
        _ => Pool5ConsolidateInput::dummy(2, maker_desc.owner_root, [0x90 + i as u8; 24]),
    });
    let bad_cons_wit = Pool5ConsolidateWitness {
        depth: 2,
        pool_root: root_after_create,
        pool_scope,
        tx_asset_id: mint_a.to_bytes(),
        sk_spend: *maker_custody_check.sk_spend(),
        guardian_policy_root: maker_desc.guardian_policy_root,
        inputs: bad_cons_inputs,
        out_salt: [0x59; 24],
        binding: [0xC9; 32],
    };
    assert_eq!(
        bad_cons_wit.build_statement_and_trace().unwrap_err(),
        Pool5Error::NonStandardNoteInSpend,
        "Pool5Consolidate MUST refuse active typed ShieldedCoReceipt notes"
    );

    let maker_custody =
        panzk_passkey::prf_custody::FaceIdPrfCustody::from_prf_secret([0x3Au8; 32]).unwrap();

    // ---------------------------------------------------------------------------------------------
    // 2. Opcode `101` (`CANCEL_OR_RECLAIM_CORECEIPT`), verified against `meta.coreceipt_fill_vk_digest`:
    //    - owner cancel (`mode = 0`, slot `150 <= 500`): refunds `150` shielded + `50` public Token-A;
    //    - post-expiry reclaim (`mode = 1`): refused before expiry, then pays all `150` publicly.
    // ---------------------------------------------------------------------------------------------
    let terms2 = ShieldedCoReceiptTerms {
        total_sell: 200,
        start_min_buy: 400,
        end_min_buy: 400,
        min_lot: 50,
        nonce: [0x62; 32],
        ..terms
    };
    let fill_secret2 = [0x8E; 32];
    let order2_note = terms2.initial_note(&fill_secret2, [0x71; 24]);
    send_meta(
        &mut svm,
        &[
            ix_deposit_pool5_note(
                &program_id,
                &maker.pubkey(),
                &pool_id,
                &DepositPool5NoteArgs {
                    note: order2_note,
                    decimals: 6,
                },
                Some((&maker_tok_a, &tok22)),
            ),
        ],
        &maker,
        &[&maker],
    );
    let (order2_idx, root_before_cancel) = tree.insert(order2_note.commitment()).unwrap();
    assert_eq!(order2_idx, 4);
    check_pool_sync(&svm, &tree);

    let (order2_path, _) = tree.opening(order2_idx).unwrap();
    let fk2 = coreceipt_fill_key(&terms2.app_tag(), &fill_secret2);
    let nf_order2 = pool5_nullifier(&fk2, &order2_note.commitment(), u64::from(order2_idx), &pool_scope);
    let refund2_salt = [0x72; 24];
    let refund2_note = terms2.refund_note(150, refund2_salt);
    let refund2_cm = refund2_note.commitment();
    let cancel2_binding = coreceipt_cancel_binding(
        program_id.as_array(),
        &pool_id,
        &pool_scope,
        CANCEL_MODE_OWNER_CANCEL,
        terms2.expiry_slot,
        maker.pubkey().as_array(),
        maker_tok_a.as_array(),
        6,
    );
    let cancel2_wit = CoReceiptFillWitness {
        depth: 2,
        action_mode: CORECEIPT_ACTION_MAKER_CANCEL,
        pool_root: root_before_cancel,
        pool_scope,
        note_in: order2_note,
        leaf_idx: u64::from(order2_idx),
        fill_secret: fill_secret2,
        maker_owner_root: maker_desc.owner_root,
        sk_spend: *maker_custody.sk_spend(),
        guardian_policy_root: maker_desc.guardian_policy_root,
        path: order2_path.clone(),
        out_amount: 50,
        refund_salt: refund2_salt,
        buy_mint: [0u8; 32],
        min_buy_required: 0,
        buy_delivered: 0,
        receive_precommit: [0u8; 32],
        bus_link: None,
        binding: cancel2_binding,
    };
    let (cancel2_stmt, cancel2_proved) =
        prove_coreceipt_fill(&cancel2_wit, tier, &[0xD7; 32]).unwrap();
    assert_eq!(cancel2_stmt.nf, nf_order2);
    assert_eq!(cancel2_stmt.remainder_or_refund_cm, refund2_cm);
    assert_eq!(
        cancel2_stmt.statements_root(),
        coreceipt_cancel_statements_root(
            program_id.as_array(),
            &pool_id,
            &pool_scope,
            &root_before_cancel,
            &nf_order2,
            &terms2.app_tag(),
            mint_a.as_array(),
            CANCEL_MODE_OWNER_CANCEL,
            terms2.expiry_slot,
            200,
            &refund2_cm,
            50,
            maker.pubkey().as_array(),
            maker_tok_a.as_array(),
            6,
        )
    );
    let cancel2_args = CancelOrReclaimCoReceiptArgs {
        pool_root: root_before_cancel,
        nullifier: nf_order2,
        terms: terms2,
        mode: CANCEL_MODE_OWNER_CANCEL,
        rem_sell_before: 200,
        refund_cm: refund2_cm,
        public_out: 50,
        decimals: 6,
    };
    let cancel2 = |stage: &Address| {
        ix_cancel_or_reclaim_coreceipt(
            &program_id,
            &maker.pubkey(),
            &verifier_id,
            stage,
            &pool_id,
            &maker.pubkey(),
            &cancel2_args,
            Some((&maker_tok_a, &tok22)),
        )
    };
    let cancel2_stage = stage_and_crank_proof(
        &mut svm,
        &verifier_id,
        &maker,
        &fill_vk_pda,
        fill_vk_payload,
        &[0x45; 32],
        &cancel2_proved.statements_root,
        tier.tag(),
        &cancel2_proved.proof_bytes,
        false,
        "CORECEIPT_OWNER_CANCEL",
    );
    let cancel2_meta = send_meta(&mut svm, &[cancel2(&cancel2_stage)], &maker, &[&maker]);
    println!(
        "[CU] CANCEL_OR_RECLAIM_CORECEIPT (opcode 101, owner cancel 50 pub + 150 shielded): {}",
        cancel2_meta.compute_units_consumed
    );
    assert!(svm.get_account(&cancel2_stage).is_none());
    let (_ref2_idx, _) = tree.insert(refund2_cm).unwrap();
    check_pool_sync(&svm, &tree);

    // The order's one nullifier is spent: the same cancel again is refused.
    let again_stage = stage_and_crank_proof(
        &mut svm,
        &verifier_id,
        &maker,
        &fill_vk_pda,
        fill_vk_payload,
        &[0x46; 32],
        &cancel2_proved.statements_root,
        tier.tag(),
        &cancel2_proved.proof_bytes,
        false,
        "CORECEIPT_SECOND_CANCEL",
    );
    let again = send_err(&mut svm, &[cancel2(&again_stage)], &maker, &[&maker]);
    expect_custom(&again, DreggError::NullifierAlreadySpent as u32, "a second cancel of one order");
    send_meta(&mut svm, &[ix_zk_close_stage(&verifier_id, &maker.pubkey(), &again_stage)], &maker, &[&maker]);

    // Post-Expiry Reclaim (`mode = 1`, `now_slot > expiry_slot`):
    let terms3 = ShieldedCoReceiptTerms {
        total_sell: 150,
        start_min_buy: 300,
        end_min_buy: 300,
        min_lot: 50,
        nonce: [0x63; 32],
        ..terms
    };
    let fill_secret3 = [0x8D; 32];
    let order3_note = terms3.initial_note(&fill_secret3, [0x73; 24]);
    send_meta(
        &mut svm,
        &[
            ix_deposit_pool5_note(
                &program_id,
                &maker.pubkey(),
                &pool_id,
                &DepositPool5NoteArgs {
                    note: order3_note,
                    decimals: 6,
                },
                Some((&maker_tok_a, &tok22)),
            ),
        ],
        &maker,
        &[&maker],
    );
    let (order3_idx, root_before_reclaim) = tree.insert(order3_note.commitment()).unwrap();
    assert_eq!(order3_idx, 6);
    check_pool_sync(&svm, &tree);

    let (order3_path, _) = tree.opening(order3_idx).unwrap();
    let fk3 = coreceipt_fill_key(&terms3.app_tag(), &fill_secret3);
    let nf_order3 = pool5_nullifier(&fk3, &order3_note.commitment(), u64::from(order3_idx), &pool_scope);
    let reclaim3_binding = coreceipt_cancel_binding(
        program_id.as_array(),
        &pool_id,
        &pool_scope,
        CANCEL_MODE_POST_EXPIRY_RECLAIM,
        terms3.expiry_slot,
        maker.pubkey().as_array(),
        maker_tok_a.as_array(),
        6,
    );
    let reclaim3_wit = CoReceiptFillWitness {
        depth: 2,
        action_mode: CORECEIPT_ACTION_POST_EXPIRY_RECLAIM,
        pool_root: root_before_reclaim,
        pool_scope,
        note_in: order3_note,
        leaf_idx: u64::from(order3_idx),
        fill_secret: fill_secret3,
        maker_owner_root: maker_desc.owner_root,
        sk_spend: *maker_custody.sk_spend(),
        guardian_policy_root: maker_desc.guardian_policy_root,
        path: order3_path,
        out_amount: 150,
        refund_salt: [0u8; 24],
        buy_mint: [0u8; 32],
        min_buy_required: 0,
        buy_delivered: 0,
        receive_precommit: [0u8; 32],
        bus_link: None,
        binding: reclaim3_binding,
    };
    let (_, reclaim3_proved) =
        prove_coreceipt_fill(&reclaim3_wit, tier, &[0xD9; 32]).unwrap();
    let reclaim3_stage = stage_and_crank_proof(
        &mut svm,
        &verifier_id,
        &maker,
        &fill_vk_pda,
        fill_vk_payload,
        &[0x47; 32],
        &reclaim3_proved.statements_root,
        tier.tag(),
        &reclaim3_proved.proof_bytes,
        false,
        "CORECEIPT_POST_EXPIRY_RECLAIM",
    );
    let reclaim3_args = CancelOrReclaimCoReceiptArgs {
        pool_root: root_before_reclaim,
        nullifier: nf_order3,
        terms: terms3,
        mode: CANCEL_MODE_POST_EXPIRY_RECLAIM,
        rem_sell_before: 150,
        refund_cm: [0u8; 32],
        public_out: 150,
        decimals: 6,
    };
    // Before expiry (`slot 150 <= 500`), post-expiry reclaim MUST fail with `CoReceiptNotYetExpired`!
    warp_slot(&mut svm, terms3.expiry_slot);
    let early_reclaim_err = send_err(
        &mut svm,
        &[
            ix_cancel_or_reclaim_coreceipt(
                &program_id,
                &maker.pubkey(),
                &verifier_id,
                &reclaim3_stage,
                &pool_id,
                &maker.pubkey(),
                &reclaim3_args,
                Some((&maker_tok_a, &tok22)),
            ),
        ],
        &maker,
        &[&maker],
    );
    expect_custom(
        &early_reclaim_err,
        DreggError::CoReceiptInvalid as u32,
        "post-expiry reclaim rejected before expiry_slot",
    );

    // Advance past `expiry_slot = 500` -> post-expiry reclaim succeeds and refunds all 150 Token-A!
    warp_slot(&mut svm, terms3.expiry_slot + 1);
    let reclaim3_meta = send_meta(
        &mut svm,
        &[
            ix_cancel_or_reclaim_coreceipt(
                &program_id,
                &maker.pubkey(),
                &verifier_id,
                &reclaim3_stage,
                &pool_id,
                &maker.pubkey(),
                &reclaim3_args,
                Some((&maker_tok_a, &tok22)),
            ),
        ],
        &maker,
        &[&maker],
    );
    println!(
        "[CU] CANCEL_OR_RECLAIM_CORECEIPT (opcode 101, post-expiry reclaim 150 Token-A): {}",
        reclaim3_meta.compute_units_consumed
    );
    assert!(svm.get_account(&reclaim3_stage).is_none());
    check_pool_sync(&svm, &tree);

    // Final multi-asset vault solvency assertions:
    assert_eq!(token22_balance(&svm, &maker_tok_a), 200);
    assert_eq!(token22_balance(&svm, &vault_a_tok), 1_150);
    let va_final = Pool5AssetVault::unpack(&svm.get_account(&vault_a_pda).unwrap().data).unwrap();
    assert_eq!(va_final.liability, 1_150);
    assert_eq!(va_final.total_inflow, 1_350);
    assert_eq!(va_final.total_outflow, 200);
    if tier == SolanaSecurityTier::Everyday80 {
        // A pool that asks for Standard128 refuses a verified Everyday80 receipt of a true statement.
        let strict_id = [0x56; 32];
        let strict_scope = pool5_scope(program_id.as_array(), &cluster_genesis, &strict_id);
        let init = InitPool5Args {
            pool_id: strict_id,
            min_security_tier: SolanaSecurityTier::Standard128.tag(),
            ..init_args
        };
        send_meta(&mut svm, &[ix_init_pool5(&program_id, &authority.pubkey(), &init)], &authority, &[&authority]);
        let deposit = DepositPool5NoteArgs { note: order3_note, decimals: 6 };
        let deposit = ix_deposit_pool5_note(
            &program_id, &maker.pubkey(), &strict_id, &deposit, Some((&maker_tok_a, &tok22)),
        );
        send_meta(&mut svm, &[deposit], &maker, &[&maker]);
        let mut strict_tree = SparsePool5Tree::new(2).unwrap();
        let (leaf, strict_root) = strict_tree.insert(order3_note.commitment()).unwrap();
        let wit = CoReceiptFillWitness {
            pool_root: strict_root,
            pool_scope: strict_scope,
            leaf_idx: u64::from(leaf),
            path: strict_tree.opening(leaf).unwrap().0,
            binding: coreceipt_cancel_binding(
                program_id.as_array(),
                &strict_id,
                &strict_scope,
                CANCEL_MODE_POST_EXPIRY_RECLAIM,
                terms3.expiry_slot,
                maker.pubkey().as_array(),
                maker_tok_a.as_array(),
                6,
            ),
            ..reclaim3_wit
        };
        let (stmt, proved) = prove_coreceipt_fill(&wit, tier, &[0xD5; 32]).unwrap();
        let stage = stage_and_crank_proof(
            &mut svm,
            &verifier_id,
            &maker,
            &fill_vk_pda,
            fill_vk_payload,
            &[0x48; 32],
            &proved.statements_root,
            tier.tag(),
            &proved.proof_bytes,
            false,
            "CORECEIPT_RECLAIM_LOWER_TIER",
        );
        let args = CancelOrReclaimCoReceiptArgs { pool_root: strict_root, nullifier: stmt.nf, ..reclaim3_args };
        let reclaim = ix_cancel_or_reclaim_coreceipt(
            &program_id,
            &maker.pubkey(),
            &verifier_id,
            &stage,
            &strict_id,
            &maker.pubkey(),
            &args,
            Some((&maker_tok_a, &tok22)),
        );
        let refused = send_err(&mut svm, &[reclaim], &maker, &[&maker]);
        expect_custom(&refused, DreggError::ZkTierDowngrade as u32, "an Everyday80 receipt on a Standard128 pool");
        assert_eq!(token22_balance(&svm, &maker_tok_a), 50);
    }
    println!(
        "order, cancel and reclaim at {tier:?} finished in {:.2} s",
        t_start.elapsed().as_secs_f64()
    );
}
