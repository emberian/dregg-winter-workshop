// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pool5 rolling partial fills on LiteSVM. Token-2022 custody, two signed
//! flash swaps, linked predicate receipts, encrypted discovery, withdrawal,
//! owner cancellation and timeout reclaim run on compiled programs.
//! Everyday80 is the demo. Run the ignored Standard128 test for downgrade
//! checks. The separate eight-slot consolidation proof is finalized and
//! closed without applying its outputs. The actual withdrawal consumes
//! the two discovered notes directly.

use std::path::PathBuf;
use std::time::Instant;

use dreggference_sdk::coreceipt_flash::{
    build_atomic_flash_fill_instructions, coreceipt_flash_lock_pda, ix_cancel_or_reclaim_coreceipt,
    ix_deposit_pool5_note, ix_flash_begin_coreceipt_fill, ix_init_pool5, ix_spend_pool5_private,
    pool5_asset_vault_pda, pool5_nullifier_pda, pool5_pda, pool5_token_vault_pda, zk_mmr_pda,
};
use dreggference_sdk::pool_tab::{
    build_zk_tx_v1, zk_stage_can_finish, zk_finish_stage, ix_zk_close_stage, ix_zk_freeze_vk, ix_zk_verify_crank_auto,
    zk_vk_packets_v1, zk_stage_packets_v1, zk_stage_pda, zk_stage_verified, zk_vk_frozen, zk_vk_pda,
};
use dreggference_sdk::{
    dregg_mint_address, ix_init_config, loader_program_address,
    program_data_address, token_2022_program_address,
};
use dreggference_wire::anon_pool::{
    ZK_ERR_TIER_DOWNGRADE, ZK_RECEIPT_TIER,
    ZK_RECEIPT_TIER_STANDARD128,
};
use dreggference_wire::coreceipt_flash::{
    bus_port_commitment, coreceipt_cancel_binding, coreceipt_cancel_statements_root,
    coreceipt_fill_binding, coreceipt_fill_bus_words_80b, coreceipt_fill_d2_vk, coreceipt_fill_key,
    coreceipt_fill_statements_root, linked_bus_statements_root, prove_coreceipt_fill,
    CancelOrReclaimCoReceiptArgs, CoReceiptBusLinkWitness, CoReceiptFillWitness,
    DepositPool5NoteArgs, FlashBeginCoReceiptFillArgs, FlashSettleCoReceiptFillArgs, InitPool5Args,
    LinkedMmrLinkArgs, ShieldedCoReceiptTerms, SpendPool5PrivateArgs, CANCEL_MODE_OWNER_CANCEL,
    CANCEL_MODE_POST_EXPIRY_RECLAIM, CORECEIPT_ACTION_FILL, CORECEIPT_ACTION_MAKER_CANCEL,
    CORECEIPT_ACTION_POST_EXPIRY_RECLAIM, MAX_MMR_SIBLINGS, SCHEMA_CORECEIPT_FILL_V1,
};
use dreggference_wire::pool5::{
    pool5_consolidate_d2_vk, pool5_nullifier, pool5_scope, pool5_spend_binding,
    prove_pool5_consolidate, DrgPool5Note, Pool5AssetVault, Pool5ConsolidateInput,
    Pool5ConsolidateWitness, Pool5Error, Pool5State, SparsePool5Tree,
};
use dreggference_wire::protocol::{
    DreggError, InitConfigArgs, ProtocolConfig, DEFAULT_SLASH_BPS, DEFAULT_TREASURY_BPS,
};
use dsig_solana_wire::pcs::SolanaSecurityTier;
use dsig_solana_wire::prover::{
    encode_vk_payload, prove_solana_slab_with_tier, LeanWprgBuilder,
};
use dsig_solana_wire::slab::{
    STEP_BF_SUMCHECK, STEP_BF_WFINAL, STEP_DONE, STEP_FINAL_CHECK, STEP_INNER_EQ, STEP_INNER_FINAL,
    STEP_INNER_TREES, STEP_OUTER, STEP_OUTER_CONST, STEP_OUTER_EQ, STEP_PUB_AND_INNER,
    STEP_RING_SWITCH, STEP_SHOUT_GKR, STEP_SHOUT_T, STEP_SLIR_CONST, STEP_SLIR_WEIGHTS,
    STEP_TREE0_LEAVES, STEP_TREE0_MERKLE, STEP_WEIGHT_FOLD, STEP_WPRG_WEIGHTS,
};
use dsig_solana_wire::wire::{
    check_receipt_min_tier, init_mmr_ix_data, ERR_TIER_DOWNGRADE, OP_FINALIZE_APPEND_MMR,
    OP_FINALIZE_EPHEMERAL_CLOSE, STAGE_CRANK_STEP, STAGE_TREE_CURSOR,
};
use dsig_solana_wire::wprg::{LeanShiftOp, VkView};
use litesvm::types::{FailedTransactionMetadata, TransactionMetadata};
use litesvm::LiteSVM;
use panzk_passkey::prf_custody::{
    GuardianMember, GuardianPolicy, GuardianVendor, NoteDiscoveryEnvelope,
};
use panzk_passkey_wasm::pool5::{
    pool5_spend_vk, seal_pool5_discovery_memo, Pool5DepthMode, Pool5SpendRequest, Pool5VaultInput,
    WasmPool5Vault,
};
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_program_option::COption;
use solana_program_pack::Pack;
use solana_signer::Signer;
use solana_system_interface::program as system_program;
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

/// Build a Token-2022 `TransferChecked` (opcode `12`) instruction directly.
fn ix_token22_transfer_checked(
    source: &Address,
    mint: &Address,
    destination: &Address,
    authority: &Address,
    amount: u64,
    decimals: u8,
) -> Instruction {
    let mut data = [0u8; 10];
    data[0] = 12;
    data[1..9].copy_from_slice(&amount.to_le_bytes());
    data[9] = decimals;
    Instruction {
        program_id: token_2022_program_address(),
        accounts: vec![
            AccountMeta::new(*source, false),
            AccountMeta::new_readonly(*mint, false),
            AccountMeta::new(*destination, false),
            AccountMeta::new_readonly(*authority, true),
        ],
        data: data.to_vec(),
    }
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

/// Maker's public two-lot policy. The linked predicate key pins the
/// context and both salted fill commitments before the order opens.
/// One sign bit selects an entire commitment, never a mix of limbs.
fn build_linked_bus_predicate_vk(
    context: &[u8; 32],
    lots: [&[u8; 32]; 2],
) -> (Vec<u8>, [u8; 32]) {
    let mut b = LeanWprgBuilder::new(8);
    let choice = b.alloc_word();
    for i in 0..4 {
        let word = |x: &[u8; 32]| u64::from_le_bytes(x[8 * i..8 * i + 8].try_into().unwrap());
        // (actual_context XOR required_context) AND -1 = 0
        b.push_row(word(context), vec![(i, LeanShiftOp::Id)], u64::MAX, vec![], 0, vec![]);
        // (lot0 XOR lot1) AND sign(choice) = lot0 XOR public_commitment
        b.push_row(
            word(lots[0]) ^ word(lots[1]), vec![],
            0, vec![(choice, LeanShiftOp::Sar(63))],
            word(lots[0]), vec![(4 + i, LeanShiftOp::Id)],
        );
    }
    encode_vk_payload(&b.encode(), &[], &[])
}

fn prove_linked_bus_predicate(
    tier: SolanaSecurityTier,
    vk_payload: &[u8],
    linked_context: &[u8; 32],
    bus_port_commit: &[u8; 32],
    second_lot: bool,
    entropy: &[u8; 32],
) -> dsig_solana_wire::prover::ProvedSlab {
    let mut witness = [0u64; 9];
    for i in 0..4 {
        witness[i] = u64::from_le_bytes(linked_context[8 * i..8 * i + 8].try_into().unwrap());
        witness[4 + i] = u64::from_le_bytes(bus_port_commit[8 * i..8 * i + 8].try_into().unwrap());
    }
    witness[8] = u64::from(second_lot) << 63;
    let vk = VkView::parse(vk_payload).unwrap();
    assert!(vk.wprg.eval_check(&witness));
    let mut wrong = witness;
    wrong[8] ^= 1 << 63;
    assert!(!vk.wprg.eval_check(&wrong));
    for i in 0..8 {
        let mut wrong = witness;
        wrong[i] ^= 1;
        assert!(!vk.wprg.eval_check(&wrong));
    }
    let pub_words: [(u16, u64); 8] = core::array::from_fn(|i| (i as u16, witness[i]));
    let proved = prove_solana_slab_with_tier(vk_payload, &witness, &pub_words, tier, entropy);
    assert_eq!(
        proved.statements_root,
        linked_bus_statements_root(linked_context, bus_port_commit)
    );
    proved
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
        let crank = ix_zk_verify_crank_auto(verifier, vk_pda, &stage_pda, &acc.data);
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
fn coreceipt_flash_everyday80() {
    run(SolanaSecurityTier::Everyday80, false);
}

#[test]
#[ignore = "full Standard128 control with stage and receipt downgrade checks"]
fn coreceipt_flash_standard128() {
    run(SolanaSecurityTier::Standard128, false);
}

#[test]
fn coreceipt_public_policy() {
    run(SolanaSecurityTier::Everyday80, true);
}

fn run(tier: SolanaSecurityTier, direct: bool) {
    let t_start = Instant::now();
    let mut svm = LiteSVM::new();

    // ---------------------------------------------------------------------------------------------
    // 0. Deploy REAL SBPFv3 programs (`dsig_solana_sbf.so` + `dreggference_program.so`),
    //    initialize ProtocolConfig, Token-2022 Mint-A & Mint-B, and upload all 4 real WPRG VKs!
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
    let solver = Keypair::new();
    let dex_pool = Keypair::new();
    for kp in [&authority, &maker, &solver, &dex_pool] {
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
    let maker_tok_b = create_token22_account(&mut svm, mint_b, maker.pubkey(), 0);
    let solver_tok_a = create_token22_account(&mut svm, mint_a, solver.pubkey(), 0);
    let solver_tok_b = create_token22_account(&mut svm, mint_b, solver.pubkey(), 0);
    let dex_tok_a = create_token22_account(&mut svm, mint_a, dex_pool.pubkey(), 0);
    let dex_tok_b = create_token22_account(&mut svm, mint_b, dex_pool.pubkey(), 10_000);

    // Upload & freeze all 4 real WPRG VKs on `dsig_solana_sbf.so`:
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

    let linked_ctx = [0x91; 32];
    let bus_salt_1 = [0x71; 32];
    let bus_payload_1 =
        coreceipt_fill_bus_words_80b(mint_a.as_array(), mint_b.as_array(), 250, 500);
    let c_bus_1 =
        bus_port_commitment(SCHEMA_CORECEIPT_FILL_V1, &bus_payload_1, &bus_salt_1).unwrap();
    let bus_salt_2 = [0x72; 32];
    let bus_payload_2 =
        coreceipt_fill_bus_words_80b(mint_a.as_array(), mint_b.as_array(), 350, 700);
    let c_bus_2 =
        bus_port_commitment(SCHEMA_CORECEIPT_FILL_V1, &bus_payload_2, &bus_salt_2).unwrap();
    let (pred_vk_payload, private_pin) =
        build_linked_bus_predicate_vk(&linked_ctx, [&c_bus_1, &c_bus_2]);
    use dsig_solana_wire::keccak::HostKeccak256;
    use dsig_solana_wire::public_policy;
    let pred_vk_digest = if direct {
        public_policy::pin(&HostKeccak256, tier.tag(), &pred_vk_payload)
    } else {
        private_pin
    };
    let pred_vk_pda = (!direct).then(|| {
        upload_and_freeze_vk(
            &mut svm,
            &verifier_id,
            &authority,
            &[0xA3; 32],
            &pred_vk_payload,
            "drglink_bus_predicate",
        )
    });

    let (cons_vk_payload, cons_vk_digest) = pool5_consolidate_d2_vk();
    let cons_vk_pda = upload_and_freeze_vk(
        &mut svm,
        &verifier_id,
        &authority,
        &[0xA4; 32],
        cons_vk_payload,
        "pool5_consolidate_d2",
    );

    // Initialize real `PQMMRA02` accumulator pinned to `pred_vk_digest`!
    let mmr_namespace = [0x4D; 32];
    let (mmr_pda, _) = zk_mmr_pda(&verifier_id, &solver.pubkey(), &mmr_namespace, &pred_vk_digest);
    let init_mmr_ix = Instruction {
        program_id: verifier_id,
        accounts: vec![
            AccountMeta::new(solver.pubkey(), true),
            AccountMeta::new(mmr_pda, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data: init_mmr_ix_data(&mmr_namespace, &pred_vk_digest).to_vec(),
    };
    let m_mmr = send_meta(&mut svm, &[init_mmr_ix], &solver, &[&solver]);
    println!("[CU] OP_INIT_MMR (PQMMRA02): {}", m_mmr.compute_units_consumed);

    let public_lot = |bus: &[u8; 32], second: bool| {
        let mut trace = [0u64; 9];
        for (i, word) in linked_ctx
            .chunks_exact(8)
            .chain(bus.chunks_exact(8))
            .enumerate()
        {
            trace[i] = u64::from_le_bytes(word.try_into().unwrap());
        }
        trace[8] = (second as u64) << 63;
        let data = public_policy::append_data(
            tier.tag(),
            &pred_vk_payload,
            &trace,
            &public_policy::pin(&HostKeccak256, tier.tag(), &pred_vk_payload),
            &linked_bus_statements_root(&linked_ctx, bus),
        )
        .unwrap();
        Instruction {
            program_id: verifier_id,
            accounts: vec![
                AccountMeta::new_readonly(solver.pubkey(), true),
                AccountMeta::new(mmr_pda, false),
            ],
            data,
        }
    };
    let prepend = |mut packet: Vec<Instruction>, bus: &[u8; 32], second: bool| {
        if direct {
            packet.insert(0, public_lot(bus, second));
        }
        packet
    };
    if !direct {
        // The existing proof-only policy must reject the same relation
        // evaluated publicly, even for a correct witness.
        let rejected = send_err(
            &mut svm,
            &[public_lot(&c_bus_1, false)],
            &solver,
            &[&solver],
        );
        expect_custom(
            &rejected,
            dsig_solana_wire::wire::ERR_VK_MISMATCH,
            "private policy pin",
        );
    }
    if direct {
        assert_ne!(pred_vk_digest, private_pin);
        let before = svm.get_account(&mmr_pda).unwrap();
        let mut wrong_tier = public_lot(&c_bus_1, false);
        wrong_tier.data[1] = SolanaSecurityTier::Standard128.tag();
        let mut wrong_ctx = public_lot(&c_bus_1, false);
        wrong_ctx.data[4 + pred_vk_payload.len()] ^= 1;
        let mut wrong_choice = public_lot(&c_bus_1, false);
        *wrong_choice.data.last_mut().unwrap() ^= 0x80;
        let mut wrong_bus = public_lot(&c_bus_1, false);
        wrong_bus.data[4 + pred_vk_payload.len() + 32] ^= 1;
        for bad in [wrong_choice, wrong_bus, wrong_tier, wrong_ctx] {
            let failure = send_err(&mut svm, &[bad], &solver, &[&solver]);
            assert!(failure.meta.compute_units_consumed < 1_400_000);
            assert_eq!(svm.get_account(&mmr_pda).unwrap(), before);
        }
    }

    // Initialize `DRGPOOL5` with the selected minimum tier!
    let pool_id = [0x55; 32];
    let cluster_genesis = [0x77; 32];
    let pool_scope = pool5_scope(program_id.as_array(), &cluster_genesis, &pool_id);
    let (pool5_addr, _) = pool5_pda(&program_id, &pool_id);

    let init_pool_meta = send_meta(
        &mut svm,
        &[
            ix_init_pool5(
                &program_id,
                &authority.pubkey(),
                &InitPool5Args {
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
                },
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
    //    `ShieldedCoReceipt` (`sell 600 Token-A for >= 1,200 Token-B`, linked to `PQMMRA02`)!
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

    // Create `ShieldedCoReceipt` terms (`sell 600 Token-A for >= 1,200 Token-B`, `min_lot = 100`,
    // bound to `pred_vk_digest` + `linked_ctx` via `PQMMRA02`!).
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
        predicate_vk_digest: pred_vk_digest,
        linked_context_digest: linked_ctx,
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

    // ---------------------------------------------------------------------------------------------
    // 2. Solver proves `coReceiptFillWprg` + linked `PQMMRA02` `DRGLINK/BUS/v1`
    //    statement for Partial Fill #1 (`250` of `600` Token-A -> `>= 500` Token-B), verifies:
    //    - Blinded `buy_proceeds_cm` (its in-circuit salt never appears in calldata);
    //    - Adversarial (b1) unpaired `FLASH_BEGIN` aborts;
    //    - Adversarial (b2) under-delivering `499 Token-B` aborts the ENTIRE atomic tx (0 mutation);
    //    - Honest atomic `[FLASH_BEGIN, Token-2022 DEX swap 250 A -> 500 B, FLASH_SETTLE]` lands
    //      `BuyProceedsNote(500 Token-B)` + `RemainderCoReceiptNote(350 Token-A)` & closes lock!
    // ---------------------------------------------------------------------------------------------
    let fill_key = coreceipt_fill_key(&terms.app_tag(), &fill_secret);
    let nf_fill1 = pool5_nullifier(&fill_key, &order_note.commitment(), u64::from(order_idx), &pool_scope);
    let rem1_amt = 350u64;
    let rem1_note = terms.remainder_note(&fill_secret, rem1_amt, &nf_fill1);
    let rem1_cm = rem1_note.commitment();
    // The proceeds salt is derived in-circuit from `(fill_key, nf)`: the maker recomputes it.
    let proc1_salt = terms.proceeds_salt(&fill_secret, &nf_fill1);
    let proc1_note = terms.buy_proceeds_note(500, &fill_secret, &nf_fill1);
    let proc1_cm = proc1_note.commitment();

    // Prove & append `PQMMRA02` statement bound to `c_bus_1`!
    if !direct {
        let pred1 = prove_linked_bus_predicate(
            tier,
            &pred_vk_payload,
            &linked_ctx,
            &c_bus_1,
            false,
            &[0xE1; 32],
        );
        let pred1_stage = stage_and_crank_proof(
            &mut svm,
            &verifier_id,
            &solver,
            pred_vk_pda.as_ref().unwrap(),
            &pred_vk_payload,
            &[0x21; 32],
            &pred1.statements_root,
            tier.tag(),
            &pred1.proof_bytes,
            false,
            "PREDICATE_BUS_LINK_1",
        );
        let app1_meta = send_meta(
            &mut svm,
            &[Instruction {
                program_id: verifier_id,
                accounts: vec![
                    AccountMeta::new(solver.pubkey(), true),
                    AccountMeta::new(pred1_stage, false),
                    AccountMeta::new(mmr_pda, false),
                ],
                data: vec![OP_FINALIZE_APPEND_MMR],
            }],
            &solver,
            &[&solver],
        );
        println!(
            "[CU] OP_FINALIZE_APPEND_MMR (leaf 0, {tier:?}): {}",
            app1_meta.compute_units_consumed
        );
    }

    let (order_path, _) = tree.opening(order_idx).unwrap();
    let fill1_binding = coreceipt_fill_binding(
        program_id.as_array(),
        &pool_id,
        &pool_scope,
        &terms.app_tag(),
        600,
        250,
        &rem1_cm,
        &proc1_cm,
        &c_bus_1,
        &solver.pubkey().to_bytes(),
    );
    let fill1_wit = CoReceiptFillWitness {
        depth: 2,
        action_mode: CORECEIPT_ACTION_FILL,
        pool_root: root_after_create,
        pool_scope,
        note_in: order_note,
        leaf_idx: u64::from(order_idx),
        fill_secret,
        maker_owner_root: maker_desc.owner_root,
        sk_spend: [0u8; 32],
        guardian_policy_root: [0u8; 32],
        path: order_path,
        out_amount: 250,
        refund_salt: [0u8; 24],
        buy_mint: mint_b.to_bytes(),
        min_buy_required: 500,
        buy_delivered: 500,
        receive_precommit: terms.receive_precommit,
        bus_link: Some(CoReceiptBusLinkWitness {
            schema_id: SCHEMA_CORECEIPT_FILL_V1,
            bus_salt: bus_salt_1,
        }),
        binding: fill1_binding,
    };
    let t_f1 = Instant::now();
    let (fill1_stmt, fill1_proved) =
        prove_coreceipt_fill(&fill1_wit, tier, &[0xD2; 32]).unwrap();
    println!(
        "[PROVE] CoReceiptFill #1 (250/600, {tier:?}): {:.2} ms, proof={} B",
        t_f1.elapsed().as_secs_f64() * 1_000.0,
        fill1_proved.proof_bytes.len()
    );
    assert_eq!(
        fill1_stmt.statements_root(),
        coreceipt_fill_statements_root(
            program_id.as_array(),
            &pool_id,
            &pool_scope,
            &root_after_create,
            &nf_fill1,
            &terms.app_tag(),
            mint_a.as_array(),
            600,
            250,
            &rem1_cm,
            SCHEMA_CORECEIPT_FILL_V1,
            mint_b.as_array(),
            500,
            500,
            &terms.receive_precommit,
            &proc1_cm,
            &c_bus_1,
            &solver.pubkey().to_bytes(),
        )
    );

    let fill1_stage = stage_and_crank_proof(
        &mut svm,
        &verifier_id,
        &solver,
        &fill_vk_pda,
        fill_vk_payload,
        &[0x22; 32],
        &fill1_proved.statements_root,
        tier.tag(),
        &fill1_proved.proof_bytes,
        false,
        "CORECEIPT_FILL_1",
    );

    let fill1_begin_args = FlashBeginCoReceiptFillArgs {
        pool_root: root_after_create,
        nullifier: nf_fill1,
        terms,
        rem_sell_before: 600,
        sold_amount: 250,
        buy_delivered: 500,
        buy_proceeds_cm: proc1_cm,
        remainder_cm: rem1_cm,
        bus_port_commit: c_bus_1,
        sell_decimals: 6,
        mmr_link: Some(LinkedMmrLinkArgs {
            leaf_index: 0,
            vk_digest: pred_vk_digest,
            linked_context_digest: linked_ctx,
            batch_count: 1,
            security_tier: tier.tag(),
            num_siblings: 0, // < 1,000 CU PQMMRA02 recent_ring fast path!
            siblings: [[0u8; 32]; MAX_MMR_SIBLINGS],
        }),
    };
    // P2 privacy check: the derived proceeds salt is blinded inside `buy_proceeds_cm` and never appears on-chain.
    let fill1_begin_wire = fill1_begin_args.encode_vec().unwrap();
    assert!(
        !fill1_begin_wire.windows(24).any(|w| w == proc1_salt.as_slice()),
        "FLASH_BEGIN calldata must not expose cleartext proceeds_salt"
    );

    // Adversarial (b1): Standalone `FLASH_BEGIN_CORECEIPT_FILL` without `FLASH_SETTLE` MUST trap!
    let unpaired_ix = ix_flash_begin_coreceipt_fill(
        &program_id,
        &solver.pubkey(),
        &verifier_id,
        &fill1_stage,
        &pool_id,
        &fill1_begin_args,
        Some(&mmr_pda),
        Some((&solver_tok_a, &tok22)),
    )
    .unwrap();
    let unpaired_err = send_err(&mut svm, &prepend(vec![unpaired_ix], &c_bus_1, false), &solver, &[&solver]);
    expect_custom(
        &unpaired_err,
        DreggError::CoReceiptAtomicPairMissing as u32,
        "unpaired FLASH_BEGIN",
    );

    // Adversarial (b2): Under-delivering `499 Token-B` (`< 500`) on `FLASH_SETTLE` MUST abort
    // the ENTIRE atomic transaction and leave every vault, nullifier, lock, and stage unchanged!
    let underpay_swap = vec![
        ix_token22_transfer_checked(&solver_tok_a, &mint_a, &dex_tok_a, &solver.pubkey(), 250, 6),
        ix_token22_transfer_checked(&dex_tok_b, &mint_b, &solver_tok_b, &dex_pool.pubkey(), 499, 6),
    ];
    let underpay_ixs = build_atomic_flash_fill_instructions(
        &program_id,
        &solver.pubkey(),
        &verifier_id,
        &fill1_stage,
        &pool_id,
        &fill1_begin_args,
        Some(&mmr_pda),
        Some((&solver_tok_a, &tok22)),
        underpay_swap,
        &FlashSettleCoReceiptFillArgs {
            buy_delivered: 499,
            buy_decimals: 6,
        },
        Some((&solver_tok_b, &tok22)),
    )
    .unwrap();
    let underpay_ixs = prepend(underpay_ixs, &c_bus_1, false);
    let before_mmr = svm.get_account(&mmr_pda).unwrap();
    let underpay_err = send_err(&mut svm, &underpay_ixs, &solver, &[&solver, &dex_pool]);
    expect_custom(
        &underpay_err,
        DreggError::CoReceiptShortfall as u32,
        "under-delivering 499 < 500 Token-B",
    );
    assert_eq!(svm.get_account(&mmr_pda).unwrap(),before_mmr);
    // Confirm 100% atomic rollback: zero state changed, stage still verified!
    assert_eq!(token22_balance(&svm, &vault_a_tok), 1_000);
    assert_eq!(token22_balance(&svm, &solver_tok_a), 0);
    assert_eq!(token22_balance(&svm, &dex_tok_b), 10_000);
    assert!(svm.get_account(&pool5_nullifier_pda(&program_id, &pool_id, &nf_fill1).0).is_none());
    assert!(svm.get_account(&coreceipt_flash_lock_pda(&program_id, &pool_id, &nf_fill1).0).is_none());
    assert!(zk_stage_verified(&svm.get_account(&fill1_stage).unwrap().data));
    check_pool_sync(&svm, &tree);

    // Honest Atomic Partial Fill #1 (`250 Token-A` -> DEX swap -> `500 Token-B`):
    let swap1 = vec![
        ix_token22_transfer_checked(&solver_tok_a, &mint_a, &dex_tok_a, &solver.pubkey(), 250, 6),
        ix_token22_transfer_checked(&dex_tok_b, &mint_b, &solver_tok_b, &dex_pool.pubkey(), 500, 6),
    ];
    let fill1_ixs = build_atomic_flash_fill_instructions(
        &program_id,
        &solver.pubkey(),
        &verifier_id,
        &fill1_stage,
        &pool_id,
        &fill1_begin_args,
        Some(&mmr_pda),
        Some((&solver_tok_a, &tok22)),
        swap1,
        &FlashSettleCoReceiptFillArgs {
            buy_delivered: 500,
            buy_decimals: 6,
        },
        Some((&solver_tok_b, &tok22)),
    )
    .unwrap();
    let fill1_ixs = prepend(fill1_ixs, &c_bus_1, false);
    let fill1_meta = send_meta(&mut svm, &fill1_ixs, &solver, &[&solver, &dex_pool]);
    println!(
        "[CU] ATOMIC PARTIAL FILL #1 (FLASH_BEGIN + PQMMRA02 + Token-2022 DEX swap + FLASH_SETTLE): {}",
        fill1_meta.compute_units_consumed
    );
    assert!(svm.get_account(&fill1_stage).is_none(), "fill1 stage must close");
    assert!(
        svm.get_account(&coreceipt_flash_lock_pda(&program_id, &pool_id, &nf_fill1).0).is_none(),
        "FlashFillLock #1 must close with 0 permanent rent"
    );
    assert!(svm.get_account(&pool5_nullifier_pda(&program_id, &pool_id, &nf_fill1).0).is_some());

    let (vault_b_pda, _) = pool5_asset_vault_pda(&program_id, &pool_id, mint_b.as_array());
    let (vault_b_tok, _) = pool5_token_vault_pda(&program_id, &pool_id, mint_b.as_array());
    assert_eq!(token22_balance(&svm, &vault_a_tok), 750);
    assert_eq!(token22_balance(&svm, &dex_tok_a), 250);
    assert_eq!(token22_balance(&svm, &solver_tok_a), 0);
    assert_eq!(token22_balance(&svm, &vault_b_tok), 500);
    assert_eq!(token22_balance(&svm, &dex_tok_b), 9_500);
    assert_eq!(token22_balance(&svm, &solver_tok_b), 0);
    assert_eq!(
        Pool5AssetVault::unpack(&svm.get_account(&vault_a_pda).unwrap().data).unwrap().liability,
        750
    );
    assert_eq!(
        Pool5AssetVault::unpack(&svm.get_account(&vault_b_pda).unwrap().data).unwrap().liability,
        500
    );

    let (proc1_idx, _) = tree.insert(proc1_note.commitment()).unwrap();
    let (rem1_idx, root_after_fill1) = tree.insert(rem1_note.commitment()).unwrap();
    assert_eq!((proc1_idx, rem1_idx), (4, 5));
    check_pool_sync(&svm, &tree);

    // Solver publishes `DRGDISC1` `ML-KEM-1024` discovery memo for `BuyProceedsNote(500 Token-B)`!
    let memo_proc1 = seal_pool5_discovery_memo(
        &maker_desc.ek_1024,
        &maker_desc.dir_id,
        &proc1_note,
        u64::from(proc1_idx),
        b"fill#1",
        &[0xC1; 32],
    )
    .unwrap();

    // ---------------------------------------------------------------------------------------------
    // 3. Solver executes Atomic Partial Fill #2 (`350` remaining Token-A -> `700` Token-B),
    //    closing out `rem_after = 0` (`remainder_cm = 0`)!
    // ---------------------------------------------------------------------------------------------
    let nf_fill2 = pool5_nullifier(&fill_key, &rem1_note.commitment(), u64::from(rem1_idx), &pool_scope);
    let proc2_note = terms.buy_proceeds_note(700, &fill_secret, &nf_fill2);
    let proc2_cm = proc2_note.commitment();

    if !direct {
        let pred2 = prove_linked_bus_predicate(
            tier,
            &pred_vk_payload,
            &linked_ctx,
            &c_bus_2,
            true,
            &[0xE2; 32],
        );
        let pred2_stage = stage_and_crank_proof(
            &mut svm,
            &verifier_id,
            &solver,
            pred_vk_pda.as_ref().unwrap(),
            &pred_vk_payload,
            &[0x23; 32],
            &pred2.statements_root,
            tier.tag(),
            &pred2.proof_bytes,
            false,
            "PREDICATE_BUS_LINK_2",
        );
        send_meta(
            &mut svm,
            &[Instruction {
                program_id: verifier_id,
                accounts: vec![
                    AccountMeta::new(solver.pubkey(), true),
                    AccountMeta::new(pred2_stage, false),
                    AccountMeta::new(mmr_pda, false),
                ],
                data: vec![OP_FINALIZE_APPEND_MMR],
            }],
            &solver,
            &[&solver],
        );
    }

    let (rem1_path, _) = tree.opening(rem1_idx).unwrap();
    let fill2_binding = coreceipt_fill_binding(
        program_id.as_array(),
        &pool_id,
        &pool_scope,
        &terms.app_tag(),
        350,
        350,
        &[0u8; 32],
        &proc2_cm,
        &c_bus_2,
        &solver.pubkey().to_bytes(),
    );
    let fill2_wit = CoReceiptFillWitness {
        depth: 2,
        action_mode: CORECEIPT_ACTION_FILL,
        pool_root: root_after_fill1,
        pool_scope,
        note_in: rem1_note,
        leaf_idx: u64::from(rem1_idx),
        fill_secret,
        maker_owner_root: maker_desc.owner_root,
        sk_spend: [0u8; 32],
        guardian_policy_root: [0u8; 32],
        path: rem1_path,
        out_amount: 350,
        refund_salt: [0u8; 24],
        buy_mint: mint_b.to_bytes(),
        min_buy_required: 700,
        buy_delivered: 700,
        receive_precommit: terms.receive_precommit,
        bus_link: Some(CoReceiptBusLinkWitness {
            schema_id: SCHEMA_CORECEIPT_FILL_V1,
            bus_salt: bus_salt_2,
        }),
        binding: fill2_binding,
    };
    let t_f2 = Instant::now();
    let (fill2_stmt, fill2_proved) =
        prove_coreceipt_fill(&fill2_wit, tier, &[0xD3; 32]).unwrap();
    assert_eq!(fill2_stmt.remainder_or_refund_cm, [0u8; 32]);
    println!(
        "[PROVE] CoReceiptFill #2 (350/350 final closeout, {tier:?}): {:.2} ms, proof={} B",
        t_f2.elapsed().as_secs_f64() * 1_000.0,
        fill2_proved.proof_bytes.len()
    );

    let fill2_stage = stage_and_crank_proof(
        &mut svm,
        &verifier_id,
        &solver,
        &fill_vk_pda,
        fill_vk_payload,
        &[0x24; 32],
        &fill2_proved.statements_root,
        tier.tag(),
        &fill2_proved.proof_bytes,
        true,
        "CORECEIPT_FILL_2",
    );

    let fill2_begin_args = FlashBeginCoReceiptFillArgs {
        pool_root: root_after_fill1,
        nullifier: nf_fill2,
        terms,
        rem_sell_before: 350,
        sold_amount: 350,
        buy_delivered: 700,
        buy_proceeds_cm: proc2_cm,
        remainder_cm: [0u8; 32],
        bus_port_commit: c_bus_2,
        sell_decimals: 6,
        mmr_link: Some(LinkedMmrLinkArgs {
            leaf_index: 1,
            vk_digest: pred_vk_digest,
            linked_context_digest: linked_ctx,
            batch_count: 1,
            security_tier: tier.tag(),
            num_siblings: 0,
            siblings: [[0u8; 32]; MAX_MMR_SIBLINGS],
        }),
    };
    let swap2 = vec![
        ix_token22_transfer_checked(&solver_tok_a, &mint_a, &dex_tok_a, &solver.pubkey(), 350, 6),
        ix_token22_transfer_checked(&dex_tok_b, &mint_b, &solver_tok_b, &dex_pool.pubkey(), 700, 6),
    ];
    let mut fill2_ixs = build_atomic_flash_fill_instructions(
        &program_id,
        &solver.pubkey(),
        &verifier_id,
        &fill2_stage,
        &pool_id,
        &fill2_begin_args,
        Some(&mmr_pda),
        Some((&solver_tok_a, &tok22)),
        swap2,
        &FlashSettleCoReceiptFillArgs {
            buy_delivered: 700,
            buy_decimals: 6,
        },
        Some((&solver_tok_b, &tok22)),
    )
    .unwrap();
    // If the last tree has not already consumed the final check, finish
    // it in the application packet. A wrong MMR context must roll back
    // both the proof-account transition and every token movement.
    let pre_final = svm.get_account(&fill2_stage).unwrap();
    assert!(zk_stage_can_finish(&pre_final.data));
    let packet = zk_finish_stage(
        &verifier_id,
        &fill2_stage,
        &pre_final.data,
        fill2_ixs.remove(0),
    ).unwrap();
    let mut packet = prepend(packet, &c_bus_2, true);
    let begin = packet.len() - 1;
    println!("[FLASH2] crank_in_apply={begin}");
    packet.extend(fill2_ixs);
    let mut wrong = fill2_begin_args;
    wrong.mmr_link.as_mut().unwrap().linked_context_digest[31] ^= 1;
    let mut wrong_packet = packet.clone();
    wrong_packet[begin].data = wrong.encode_vec().unwrap();
    expect_custom(
        &send_err(&mut svm, &wrong_packet, &solver, &[&solver, &dex_pool]),
        DreggError::CoReceiptMmrLinkFailed as u32,
        "wrong linked predicate context",
    );
    assert_eq!(svm.get_account(&fill2_stage).unwrap().data, pre_final.data);
    assert_eq!(token22_balance(&svm, &vault_a_tok), 750);
    assert_eq!(token22_balance(&svm, &vault_b_tok), 500);
    assert!(svm.get_account(&pool5_nullifier_pda(&program_id, &pool_id, &nf_fill2).0).is_none());
    check_pool_sync(&svm, &tree);
    let fill2_meta = send_meta(&mut svm, &packet, &solver, &[&solver, &dex_pool]);
    println!(
        "[CU] ATOMIC PARTIAL FILL #2 (final closeout rem_after=0): {}",
        fill2_meta.compute_units_consumed
    );
    assert!(svm.get_account(&fill2_stage).is_none());
    assert!(svm.get_account(&coreceipt_flash_lock_pda(&program_id, &pool_id, &nf_fill2).0).is_none());
    assert_eq!(token22_balance(&svm, &vault_a_tok), 400);
    assert_eq!(token22_balance(&svm, &dex_tok_a), 600);
    assert_eq!(token22_balance(&svm, &vault_b_tok), 1_200);
    assert_eq!(token22_balance(&svm, &dex_tok_b), 8_800);

    let (proc2_idx, root_after_fill2) = tree.insert(proc2_note.commitment()).unwrap();
    assert_eq!(proc2_idx, 6);
    check_pool_sync(&svm, &tree);

    let memo_proc2 = seal_pool5_discovery_memo(
        &maker_desc.ek_1024,
        &maker_desc.dir_id,
        &proc2_note,
        u64::from(proc2_idx),
        b"fill#2",
        &[0xC2; 32],
    )
    .unwrap();
    let stranger_vault = WasmPool5Vault::open([0x99u8; 32], None).unwrap();
    let foreign_memo = seal_pool5_discovery_memo(
        &stranger_vault.descriptor().ek_1024,
        &stranger_vault.descriptor().dir_id,
        &DrgPool5Note::standard(mint_b.to_bytes(), 9_999, stranger_vault.owner_root(), [0xEE; 24]),
        0,
        b"decoy",
        &[0xC3; 32],
    )
    .unwrap();

    // P2 privacy check: DRGDISC2 pads all memos to 2,126 B and leaks zero static dir_id bytes!
    assert_eq!(memo_proc1.len(), NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES);
    assert_eq!(memo_proc2.len(), NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES);
    assert_eq!(foreign_memo.len(), NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES);
    assert_ne!(&memo_proc1[8..10], &memo_proc2[8..10]);
    assert!(!memo_proc1.windows(32).any(|w| w == maker_desc.dir_id.as_slice()));

    // ---------------------------------------------------------------------------------------------
    // 4. Maker scans `DRGDISC2` `ML-KEM-1024` memos, discovers BOTH `BuyProceedsNote`s
    //    (`500 + 700 = 1,200 Token-B`), proves `8-to-1` `Pool5Consolidate`, spends them
    //    on-chain, verifies relayer recipient-hijack rejection, AND verifies adversarial
    //    `Everyday80 -> Standard128` downgrade refusal!
    // ---------------------------------------------------------------------------------------------
    let discovered = maker_vault.scan_pool5_discovery_memos(
        &pool_scope,
        &[foreign_memo.as_slice(), memo_proc1.as_slice(), memo_proc2.as_slice()],
    );
    assert_eq!(discovered.len(), 2);
    assert_eq!(discovered[0].note.amount, 500);
    assert_eq!(discovered[0].leaf_idx, 4);
    assert_eq!(discovered[1].note.amount, 700);
    assert_eq!(discovered[1].leaf_idx, 6);
    assert_eq!(discovered[0].note.amount + discovered[1].note.amount, 1_200);

    let (p1_path, _) = tree.opening(discovered[0].leaf_idx as u32).unwrap();
    let (p2_path, _) = tree.opening(discovered[1].leaf_idx as u32).unwrap();

    // 4a. Build the two-note spend. The stronger control also tests both downgrade paths.
    let spend2_memo_hash = [0xB2; 32];
    let spend2_binding = pool5_spend_binding(
        program_id.as_array(),
        &pool_id,
        maker.pubkey().as_array(),
        maker_tok_b.as_array(),
        6,
        &spend2_memo_hash,
    );
    let spend_proceeds_e80_req = Pool5SpendRequest {
        mode: Pool5DepthMode::FastD2,
        tier: SolanaSecurityTier::Everyday80,
        pool_root: root_after_fill2,
        pool_scope,
        tx_asset_id: mint_b.to_bytes(),
        inputs: [
            Pool5VaultInput {
                note: discovered[0].note,
                is_dummy: false,
                leaf_idx: discovered[0].leaf_idx,
                path: p1_path.clone(),
            },
            Pool5VaultInput {
                note: discovered[1].note,
                is_dummy: false,
                leaf_idx: discovered[1].leaf_idx,
                path: p2_path.clone(),
            },
        ],
        outputs: [
            DrgPool5Note::standard(mint_b.to_bytes(), 200, maker_desc.owner_root, [0x41; 24]),
            DrgPool5Note::standard(mint_b.to_bytes(), 0, maker_desc.owner_root, [0x42; 24]),
            DrgPool5Note::standard(mint_b.to_bytes(), 0, maker_desc.owner_root, [0x43; 24]),
        ],
        pub_out: 1_000,
        reveal_pub_asset_when_zero: false,
        binding: spend2_binding,
    };
    if tier == SolanaSecurityTier::Standard128 {
        let e80_bundle = maker_vault
            .prove_spend(&spend_proceeds_e80_req, &[0xD4; 32])
            .unwrap();

        // Downgrade check #1: submitting an Everyday80 proof into a Standard128 stage fails at
        // `OP_FREEZE_STAGE` with `dsig_solana_wire::wire::ERR_TIER_DOWNGRADE = 19`!
        let down_salt = [0x41; 32];
        let down_stage = zk_stage_pda(&verifier_id, &maker.pubkey(), &down_salt);
        let s128_tail = VkView::parse(spend_vk_payload)
            .unwrap()
            .wprg
            .scratch_tail_bytes_for_tier(ZK_RECEIPT_TIER_STANDARD128);
        let down_packets = zk_stage_packets_v1(
            &verifier_id,
            &maker.pubkey(),
            &spend_vk_pda,
            &down_salt,
            &e80_bundle.statements_root,
            ZK_RECEIPT_TIER_STANDARD128,
            &e80_bundle.proof_bytes,
            s128_tail,
            0,
        )
        .unwrap();
        let (last, uploads) = down_packets.split_last().unwrap();
        let mut cost = Cost::default();
        for packet in uploads {
            cost.send(&mut svm, &maker, packet);
        }
        let freeze_down_err = send_err(&mut svm, last, &maker, &[&maker]);
        assert_eq!(ERR_TIER_DOWNGRADE, ZK_ERR_TIER_DOWNGRADE);
        expect_custom(
            &freeze_down_err,
            ERR_TIER_DOWNGRADE,
            "E80 proof in S128 stage -> ERR_TIER_DOWNGRADE",
        );
        send_meta(
            &mut svm,
            &[ix_zk_close_stage(
                &verifier_id,
                &maker.pubkey(),
                &down_stage,
            )],
            &maker,
            &[&maker],
        );

        // Downgrade check #2: genuinely verified Everyday80 stage (`PQVERF02` receipt with tier=1)
        // submitted to an S128 `DRGPOOL5` pool MUST be rejected by `dreggference_program.so`!
        let e80_stage = stage_and_crank_proof(
            &mut svm,
            &verifier_id,
            &maker,
            &spend_vk_pda,
            spend_vk_payload,
            &[0x42; 32],
            &e80_bundle.statements_root,
            ZK_RECEIPT_TIER,
            &e80_bundle.proof_bytes,
            false,
            "ADVERSARIAL_E80_ON_S128_POOL",
        );
        let pool_down_err = send_err(
            &mut svm,
            &[ix_spend_pool5_private(
                &program_id,
                &maker.pubkey(),
                &verifier_id,
                &e80_stage,
                &pool_id,
                &maker.pubkey(),
                &SpendPool5PrivateArgs {
                    pool_root: e80_bundle.statement.pool_root,
                    nf0: e80_bundle.statement.nf0,
                    nf1: e80_bundle.statement.nf1,
                    cm_out: e80_bundle.statement.cm_out,
                    pub_asset: e80_bundle.statement.pub_asset,
                    pub_out: e80_bundle.statement.pub_out,
                    memo_hash: spend2_memo_hash,
                    decimals: 6,
                },
                Some((&maker_tok_b, &tok22)),
            )],
            &maker,
            &[&maker],
        );
        expect_custom(
            &pool_down_err,
            DreggError::ZkTierDowngrade as u32,
            "verified E80 receipt rejected by S128 DRGPOOL5 pool",
        );
        // Clean up rejected E80 stage (100% rent refund).
        send_meta(
            &mut svm,
            &[ix_zk_close_stage(&verifier_id, &maker.pubkey(), &e80_stage)],
            &maker,
            &[&maker],
        );
        assert_eq!(token22_balance(&svm, &maker_tok_b), 0);
    }

    // 4b. Prove real `8-to-1` `Pool5Consolidate` (`pool5_consolidate_d2.wprg.gz`)
    //     consolidating the 2 discovered `BuyProceedsNote`s (`500 + 700 = 1,200 Token-B`) + 6 dummy
    //     slots and verify it directly on-chain on `dsig_solana_sbf.so`!
    let maker_custody =
        panzk_passkey::prf_custody::FaceIdPrfCustody::from_prf_secret([0x3Au8; 32]).unwrap();
    let cons_inputs: [Pool5ConsolidateInput; 8] = core::array::from_fn(|i| match i {
        0 => Pool5ConsolidateInput {
            active: true,
            note: discovered[0].note,
            leaf_idx: discovered[0].leaf_idx,
            path: p1_path.clone(),
        },
        1 => Pool5ConsolidateInput {
            active: true,
            note: discovered[1].note,
            leaf_idx: discovered[1].leaf_idx,
            path: p2_path.clone(),
        },
        _ => Pool5ConsolidateInput::dummy(2, maker_desc.owner_root, [0x80 + i as u8; 24]),
    });
    let cons_wit = Pool5ConsolidateWitness {
        depth: 2,
        pool_root: root_after_fill2,
        pool_scope,
        tx_asset_id: mint_b.to_bytes(),
        sk_spend: *maker_custody.sk_spend(),
        guardian_policy_root: maker_desc.guardian_policy_root,
        inputs: cons_inputs,
        out_salt: [0x51; 24],
        binding: [0xC5; 32],
    };
    let t_cons = Instant::now();
    let (cons_stmt, cons_note, cons_proved) =
        prove_pool5_consolidate(&cons_wit, tier, &[0xD5; 32]).unwrap();
    assert_eq!(cons_note.amount, 1_200);
    assert_eq!(cons_note.asset_id, mint_b.to_bytes());
    assert_eq!(cons_note.owner_root, maker_desc.owner_root);
    for k in 2..8 {
        assert_eq!(cons_stmt.nfs[k], [0u8; 32], "dummy slot {k} must not burn a nullifier");
    }
    println!(
        "[PROVE] Pool5Consolidate 8-to-1 (500+700 -> 1,200 Token-B, {tier:?}): {:.2} ms, proof={} B",
        t_cons.elapsed().as_secs_f64() * 1_000.0,
        cons_proved.proof_bytes.len()
    );
    let cons_stage = stage_and_crank_proof(
        &mut svm,
        &verifier_id,
        &maker,
        &cons_vk_pda,
        cons_vk_payload,
        &[0x43; 32],
        &cons_proved.statements_root,
        tier.tag(),
        &cons_proved.proof_bytes,
        false,
        "POOL5_CONSOLIDATE_8TO1",
    );
    let cons_fin = send_meta(
        &mut svm,
        &[Instruction {
            program_id: verifier_id,
            accounts: vec![
                AccountMeta::new(maker.pubkey(), true),
                AccountMeta::new(cons_stage, false),
            ],
            data: vec![OP_FINALIZE_EPHEMERAL_CLOSE],
        }],
        &maker,
        &[&maker],
    );
    assert_eq!(
        check_receipt_min_tier(
            &cons_fin.return_data.data,
            cons_vk_digest,
            &cons_proved.statements_root,
            1,
            tier,
        ),
        Ok(tier)
    );

    // 4c. Maker spends both discovered `BuyProceedsNote`s (`500 + 700 = 1,200 Token-B`) on-chain
    //     `200 Token-B` consolidated shielded note + `1,000 Token-B` withdrawal!
    let withdraw_req = Pool5SpendRequest {
        tier,
        ..spend_proceeds_e80_req
    };
    let withdraw_bundle = maker_vault
        .prove_spend(&withdraw_req, &[0xD6; 32])
        .unwrap();
    let withdraw_stage = stage_and_crank_proof(
        &mut svm,
        &verifier_id,
        &maker,
        &spend_vk_pda,
        spend_vk_payload,
        &[0x44; 32],
        &withdraw_bundle.statements_root,
        tier.tag(),
        &withdraw_bundle.proof_bytes,
        false,
        "SPEND2_WITHDRAW_PROCEEDS",
    );
    // P0 Tooth (Relayer Recipient-Hijack Rejection): substituting `attacker_tok_b` (or `attacker`)
    // on an already-verified `SPEND_POOL5_PRIVATE` proof MUST fail on-chain via deterministic
    // `pool5_spend_binding`, leaving `attacker_tok_b` at 0 and `withdraw_stage` untouched!
    let attacker = Keypair::new();
    let attacker_tok_b = create_token22_account(&mut svm, mint_b, attacker.pubkey(), 0);
    let hijack_err = send_err(
        &mut svm,
        &[
            ix_spend_pool5_private(
                &program_id,
                &maker.pubkey(),
                &verifier_id,
                &withdraw_stage,
                &pool_id,
                &maker.pubkey(),
                &SpendPool5PrivateArgs {
                    pool_root: withdraw_bundle.statement.pool_root,
                    nf0: withdraw_bundle.statement.nf0,
                    nf1: withdraw_bundle.statement.nf1,
                    cm_out: withdraw_bundle.statement.cm_out,
                    pub_asset: withdraw_bundle.statement.pub_asset,
                    pub_out: withdraw_bundle.statement.pub_out,
                    memo_hash: spend2_memo_hash,
                    decimals: 6,
                },
                Some((&attacker_tok_b, &tok22)),
            ),
        ],
        &maker,
        &[&maker],
    );
    expect_custom(
        &hijack_err,
        DreggError::AnonPoolUnprovenOpen as u32,
        "relayer recipient_tok hijack rejected on-chain",
    );
    assert_eq!(token22_balance(&svm, &attacker_tok_b), 0);
    assert!(zk_stage_verified(&svm.get_account(&withdraw_stage).unwrap().data));

    let spend2_meta = send_meta(
        &mut svm,
        &[
            ix_spend_pool5_private(
                &program_id,
                &maker.pubkey(),
                &verifier_id,
                &withdraw_stage,
                &pool_id,
                &maker.pubkey(),
                &SpendPool5PrivateArgs {
                    pool_root: withdraw_bundle.statement.pool_root,
                    nf0: withdraw_bundle.statement.nf0,
                    nf1: withdraw_bundle.statement.nf1,
                    cm_out: withdraw_bundle.statement.cm_out,
                    pub_asset: withdraw_bundle.statement.pub_asset,
                    pub_out: withdraw_bundle.statement.pub_out,
                    memo_hash: spend2_memo_hash,
                    decimals: 6,
                },
                Some((&maker_tok_b, &tok22)),
            ),
        ],
        &maker,
        &[&maker],
    );
    println!(
        "[CU] SPEND_POOL5_PRIVATE (spend 500+700 Token-B -> 200 shielded + 1,000 Token-B withdrawal): {}",
        spend2_meta.compute_units_consumed
    );
    assert!(svm.get_account(&withdraw_stage).is_none());
    for cm in withdraw_bundle.statement.cm_out {
        tree.insert(cm).unwrap();
    }
    check_pool_sync(&svm, &tree);

    // ---------------------------------------------------------------------------------------------
    // 5. Unbricked Opcode `101` (`CANCEL_OR_RECLAIM_CORECEIPT`)
    //    verified against `meta.coreceipt_fill_vk_digest`:
    //    - 5a: Owner Cancel (`mode = 0`, slot `150 <= 500`): refunds `150` shielded + `50` public
    //          Token-A, AND proves a subsequent solver fill collides on the EXACT SAME `fill_key`
    //          nullifier PDA (`NullifierAlreadySpent` — closing §1.1 & §1.4 simultaneously!).
    //    - 5b: Post-Expiry Reclaim (`mode = 1`): rejects before expiry (`NotYetExpired`), then
    //          after `warp_slot(501)` reclaims all `150` Token-A publicly to `maker_tok_a`!
    // ---------------------------------------------------------------------------------------------
    let terms2 = ShieldedCoReceiptTerms {
        total_sell: 200,
        start_min_buy: 400,
        end_min_buy: 400,
        min_lot: 50,
        predicate_vk_digest: [0u8; 32],
        linked_context_digest: [0u8; 32],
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
    assert_eq!(order2_idx, 10);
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
    let cancel2_meta = send_meta(
        &mut svm,
        &[
            ix_cancel_or_reclaim_coreceipt(
                &program_id,
                &maker.pubkey(),
                &verifier_id,
                &cancel2_stage,
                &pool_id,
                &maker.pubkey(),
                &CancelOrReclaimCoReceiptArgs {
                    pool_root: root_before_cancel,
                    nullifier: nf_order2,
                    terms: terms2,
                    mode: CANCEL_MODE_OWNER_CANCEL,
                    rem_sell_before: 200,
                    refund_cm: refund2_cm,
                    public_out: 50,
                    decimals: 6,
                },
                Some((&maker_tok_a, &tok22)),
            ),
        ],
        &maker,
        &[&maker],
    );
    println!(
        "[CU] CANCEL_OR_RECLAIM_CORECEIPT (opcode 101, owner cancel 50 pub + 150 shielded): {}",
        cancel2_meta.compute_units_consumed
    );
    assert!(svm.get_account(&cancel2_stage).is_none());
    let (_ref2_idx, _) = tree.insert(refund2_cm).unwrap();
    check_pool_sync(&svm, &tree);

    // Verify solver attempting to fill already-cancelled `order2_note` collides on `nf_order2` PDA!
    let proc_dup_cm = terms2.buy_proceeds_note(400, &fill_secret2, &nf_order2).commitment();
    let fill_dup_binding = coreceipt_fill_binding(
        program_id.as_array(),
        &pool_id,
        &pool_scope,
        &terms2.app_tag(),
        200,
        200,
        &[0u8; 32],
        &proc_dup_cm,
        &[0u8; 32],
        &solver.pubkey().to_bytes(),
    );
    let fill_dup_wit = CoReceiptFillWitness {
        depth: 2,
        action_mode: CORECEIPT_ACTION_FILL,
        pool_root: root_before_cancel,
        pool_scope,
        note_in: order2_note,
        leaf_idx: u64::from(order2_idx),
        fill_secret: fill_secret2,
        maker_owner_root: maker_desc.owner_root,
        sk_spend: [0u8; 32],
        guardian_policy_root: [0u8; 32],
        path: order2_path,
        out_amount: 200,
        refund_salt: [0u8; 24],
        buy_mint: mint_b.to_bytes(),
        min_buy_required: 400,
        buy_delivered: 400,
        receive_precommit: terms2.receive_precommit,
        bus_link: None,
        binding: fill_dup_binding,
    };
    let (fill_dup_stmt, fill_dup_proved) =
        prove_coreceipt_fill(&fill_dup_wit, tier, &[0xD8; 32]).unwrap();
    assert_eq!(
        fill_dup_stmt.nf, nf_order2,
        "1-Note-1-Nullifier Law: solver fill and maker cancel MUST emit the exact same fill_key nullifier"
    );
    let fill_dup_stage = stage_and_crank_proof(
        &mut svm,
        &verifier_id,
        &solver,
        &fill_vk_pda,
        fill_vk_payload,
        &[0x46; 32],
        &fill_dup_proved.statements_root,
        tier.tag(),
        &fill_dup_proved.proof_bytes,
        false,
        "CORECEIPT_POST_CANCEL_DOUBLE_SPEND",
    );
    let fill_dup_begin = FlashBeginCoReceiptFillArgs {
        pool_root: root_before_cancel,
        nullifier: nf_order2,
        terms: terms2,
        rem_sell_before: 200,
        sold_amount: 200,
        buy_delivered: 400,
        buy_proceeds_cm: proc_dup_cm,
        remainder_cm: [0u8; 32],
        bus_port_commit: [0u8; 32],
        sell_decimals: 6,
        mmr_link: None,
    };
    let dup_ixs = build_atomic_flash_fill_instructions(
        &program_id,
        &solver.pubkey(),
        &verifier_id,
        &fill_dup_stage,
        &pool_id,
        &fill_dup_begin,
        None,
        Some((&solver_tok_a, &tok22)),
        vec![
            ix_token22_transfer_checked(&solver_tok_a, &mint_a, &dex_tok_a, &solver.pubkey(), 200, 6),
            ix_token22_transfer_checked(&dex_tok_b, &mint_b, &solver_tok_b, &dex_pool.pubkey(), 400, 6),
        ],
        &FlashSettleCoReceiptFillArgs {
            buy_delivered: 400,
            buy_decimals: 6,
        },
        Some((&solver_tok_b, &tok22)),
    )
    .unwrap();
    let dup_err = send_err(&mut svm, &dup_ixs, &solver, &[&solver, &dex_pool]);
    expect_custom(
        &dup_err,
        DreggError::NullifierAlreadySpent as u32,
        "solver fill after maker cancel collides on canonical fill_key nullifier PDA",
    );
    send_meta(&mut svm, &[ix_zk_close_stage(&verifier_id, &solver.pubkey(), &fill_dup_stage)], &solver, &[&solver]);

    // 5b. Post-Expiry Reclaim (`mode = 1`, `now_slot > expiry_slot`):
    let terms3 = ShieldedCoReceiptTerms {
        total_sell: 150,
        start_min_buy: 300,
        end_min_buy: 300,
        min_lot: 50,
        predicate_vk_digest: [0u8; 32],
        linked_context_digest: [0u8; 32],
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
    assert_eq!(order3_idx, 12);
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
    assert_eq!(token22_balance(&svm, &maker_tok_b), 1_000);
    assert_eq!(token22_balance(&svm, &vault_b_tok), 200);
    assert_eq!(token22_balance(&svm, &vault_a_tok), 550);
    let vb_final = Pool5AssetVault::unpack(&svm.get_account(&vault_b_pda).unwrap().data).unwrap();
    assert_eq!(vb_final.liability, 200);
    assert_eq!(vb_final.total_inflow, 1_200);
    assert_eq!(vb_final.total_outflow, 1_000);
    let va_final = Pool5AssetVault::unpack(&svm.get_account(&vault_a_pda).unwrap().data).unwrap();
    assert_eq!(va_final.liability, 550);
    assert_eq!(va_final.total_inflow, 1_350);
    assert_eq!(va_final.total_outflow, 800);
    println!(
        "[E2E PASS] Full SBPFv3 LiteSVM {tier:?} DRGPOOL5 + CoReceiptFill + Opcode 101 Cancel/Reclaim + PQMMRA02 + DRGDISC2 + 8-to-1 Consolidate finished in {:.2} s",
        t_start.elapsed().as_secs_f64()
    );
}
