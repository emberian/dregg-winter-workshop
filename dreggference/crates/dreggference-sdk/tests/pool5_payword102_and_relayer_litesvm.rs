// SPDX-License-Identifier: AGPL-3.0-or-later
//! Multi-Program Solana `SBPFv3` (`LiteSVM`) End-to-End Test:
//! 1. On-Chain Opcode `102` (`SETTLE_OR_REFUND_POOL5_PAYWORD`):
//!    - Distinct `payword_vk_digest` enforcement (`Pool5VkDigestInvalid = 103` on zero / duplicate VK);
//!    - Positive payee tick settlement (`k > 0`, `settle_mode = 0`) via gasless relayer fee payer;
//!    - Negative unauthorized settler (`SettlerNotAuthorized` when payer tries `k > 0` or payee tries `k == 0`);
//!    - Negative pre-expiry payer refund (`settle_mode = 1`, `now_slot < expiry_slot` -> `PayWordRefundBeforeExpiry = 105`);
//!    - Negative relayer `recipient` / `recipient_tok` substitution (`AnonPoolUnprovenOpen = 35`);
//!    - Negative post-expiry double-spend refund on already-settled channel (`NullifierAlreadySpent = 30`);
//!    - Positive post-expiry payer refund (`settle_mode = 1`, `now_slot >= expiry_slot`) on abandoned channel;
//! 2. Gasless `FaceID-PRF` Withdrawal (`SPEND_POOL5_PRIVATE`, opcode `98`) spending the payee's
//!    settled `PayeeProceedsNote` through `GaslessPool5Relayer` with deterministic in-circuit
//!    `relayer_fee` (`cm_out[1]`) and Token-2022 recipient anti-hijack binding!

use std::path::PathBuf;

use dreggference_sdk::root_refresh::refresh_spend;
use dreggference_sdk::coreceipt_flash::{
    ix_deposit_pool5_note, ix_init_pool5, ix_settle_or_refund_pool5_payword,
    ix_spend_pool5_private, pool5_asset_vault_pda, pool5_nullifier_pda, pool5_pda,
};
use dreggference_sdk::pool_tab::{
    build_zk_tx_v1, ix_zk_freeze_vk, ix_zk_verify_crank_auto,
    zk_vk_packets_v1, zk_stage_packets_v1, zk_stage_pda, zk_stage_verified, zk_vk_frozen, zk_vk_pda,
};
use dreggference_sdk::{
    dregg_mint_address, ix_init_config, loader_program_address,
    program_data_address, token_2022_program_address,
};
use dreggference_wire::anon_pool::ZK_RECEIPT_TIER;
use dreggference_wire::coreceipt_flash::{
    coreceipt_fill_d2_vk, DepositPool5NoteArgs, InitPool5Args, SettleOrRefundPool5PayWordArgs,
};
use dreggference_wire::pool5::{
    pool5_scope, DrgPool5Note, Pool5AssetVault, Pool5InputWitness, Pool5SpendWitness, Pool5State,
    SparsePool5Tree, POOL5_SPEND_PUB_WORDS,
};
use dreggference_wire::pool5_payword::{
    pool5_payword_binding, pool5_payword_d2_vk, prove_pool5_payword_settle_os,
    synthesize_pool5_payword_witness, Pool5PayWordError, Pool5PayWordSettleWitness,
    ShieldedPayWordPayer, ShieldedPayWordVerifier, PAYWORD_SETTLE_MODE_REFUND,
    PAYWORD_SETTLE_MODE_TICKS, POOL5_PAYWORD_DEFAULT_MAX_STEPS,
};
use dreggference_wire::protocol::{
    DreggError, InitConfigArgs, DEFAULT_SLASH_BPS, DEFAULT_TREASURY_BPS, MIN_UNBOND_SLOTS,
};
use dreggference_wire::pool5_joinsplit::Pool5JoinSplitForm;
use dsig_solana_wire::pcs::SolanaSecurityTier;
use dsig_solana_wire::wprg::VkView;
use litesvm::types::{FailedTransactionMetadata, TransactionMetadata};
use litesvm::LiteSVM;
use panzk_passkey_wasm::pool5::{pool5_spend_vk, Pool5DepthMode};
use panzk_zkvm::layerless_bridge::{FaceIdPrfShieldedIdentity, GaslessPool5Relayer};
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_program_pack::Pack;
use solana_signer::Signer;
use spl_token_2022_interface::state::{
    Account as TokenAccountState, AccountState,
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
    panic!("missing compiled SBF binary {name}; build with cargo-build-sbf first");
}

fn send_meta(
    svm: &mut LiteSVM,
    ixs: &[Instruction],
    payer: &Keypair,
    signers: &[&Keypair],
) -> TransactionMetadata {
    svm.expire_blockhash();
    let bh = svm.latest_blockhash();
    let tx = build_zk_tx_v1(ixs, &payer.pubkey(), signers, bh, Some(1_400_000)).unwrap();
    let bytes = tx.message.serialize().len() + 64 * tx.signatures.len();
    assert!(bytes <= 4096);
    let meta = svm
        .send_transaction(tx)
        .unwrap_or_else(|e| panic!("tx failed: {:?}\nlogs:\n{}", e.err, e.meta.logs.join("\n")));
    eprintln!("v1 ledger op={} bytes={bytes} cu={}", ixs.last().unwrap().data[0], meta.compute_units_consumed);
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
    let tx = build_zk_tx_v1(ixs, &payer.pubkey(), signers, bh, Some(1_400_000)).unwrap();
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

fn evict_root(
    svm: &mut LiteSVM, tree: &mut SparsePool5Tree, program_id: Address, pool_id: [u8; 32],
    token_mint: Address, depositor: &Keypair, depositor_tok: Address,
) {
    let tok_prog = token_2022_program_address();
    let mut cost = Cost::default();
    for i in 0..dreggference_wire::pool5::POOL5_RECENT_ROOTS_CAP {
        let mut salt = [0; 24];
        salt[..8].copy_from_slice(&(i as u64).to_le_bytes());
        let note = DrgPool5Note::standard(token_mint.to_bytes(), 1, [42; 32], salt);
        let deposit = ix_deposit_pool5_note(
            &program_id, &depositor.pubkey(), &pool_id,
            &DepositPool5NoteArgs { note, decimals: 6 }, Some((&depositor_tok, &tok_prog)),
        );
        cost.send(svm, depositor, &[deposit]);
        tree.insert(note.commitment()).unwrap();
    }
    eprintln!("Root eviction deposits {cost:?}");
}

fn warp_slot(svm: &mut LiteSVM, slot: u64) {
    let mut c = svm.get_sysvar::<Clock>();
    c.slot = slot;
    svm.set_sysvar::<Clock>(&c);
}

#[path = "support/mint22.rs"]
mod mint22;
use mint22::{create_token22_account, set_token22_mint, token22_balance};

#[path = "support/v1.rs"]
mod v1;
use v1::Cost;

fn upload_and_freeze_vk(
    svm: &mut LiteSVM,
    verifier: &Address,
    writer: &Keypair,
    salt: &[u8; 32],
    vk_payload: &[u8],
) -> Address {
    let vk_pda = zk_vk_pda(verifier, &writer.pubkey(), salt);
    let packets = zk_vk_packets_v1(verifier, &writer.pubkey(), salt, vk_payload).unwrap();
    let mut cost = Cost::default();
    for ixs in &packets {
        cost.send(svm, writer, ixs);
    }
    let mut freezes = 0;
    for _ in 0..32 {
        if zk_vk_frozen(&svm.get_account(&vk_pda).unwrap().data) {
            break;
        }
        cost.send(svm, writer, &[ix_zk_freeze_vk(verifier, &writer.pubkey(), salt)]);
        freezes += 1;
    }
    eprintln!("VK bytes={} extra_freezes={freezes} {cost:?}", vk_payload.len());
    assert!(zk_vk_frozen(&svm.get_account(&vk_pda).unwrap().data));
    vk_pda
}

#[derive(Clone, Copy)]
enum Cranks {
    Stream(usize),
    Verify(usize),
    Fuse(usize),
}

impl From<usize> for Cranks {
    fn from(limit: usize) -> Self {
        Self::Verify(limit)
    }
}

impl Cranks {
    fn limit(self) -> usize {
        match self {
            Self::Verify(limit) | Self::Stream(limit) | Self::Fuse(limit) => limit,
        }
    }
}

fn finish_payword(
    svm: &LiteSVM,
    verifier: &Address,
    stage: &Address,
    proof: &[u8],
    consumer: Instruction,
    fused: bool,
) -> Vec<Instruction> {
    use dreggference_sdk::pool_tab::zk_finish_stage_with_proof;
    use dsig_solana_wire::wire::STAGE_STATE_OFF;

    let account = svm.get_account(stage).unwrap();
    let packet = zk_finish_stage_with_proof(
        verifier, stage, &account.data[..STAGE_STATE_OFF], &proof[..9], consumer,
    ).expect("final crank and consumer can share a transaction");
    assert_eq!(packet.len(), if fused { 2 } else { 1 });
    packet
}

/// With `DREGG_STAGE_DUMP=<dir>`, write the key payload, proof and stage parameters of every
/// staged proof to `<dir>/<first 8 bytes of the statements root>/` so a local validator can
/// stage and crank the same bytes (vk.bin, proof.bin, stage.txt: root hex, tier, batch count).
fn dump_stage(vk_payload: &[u8], statements_root: &[u8; 32], tier: u8, proof: &[u8]) {
    let Some(dir) = std::env::var_os("DREGG_STAGE_DUMP") else { return };
    let hex: String = statements_root.iter().map(|b| format!("{b:02x}")).collect();
    let dir = PathBuf::from(dir).join(&hex[..16]);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("vk.bin"), vk_payload).unwrap();
    std::fs::write(dir.join("proof.bin"), proof).unwrap();
    std::fs::write(dir.join("stage.txt"), format!("{hex} {tier} 1\n")).unwrap();
    eprintln!("stage dump {}", dir.display());
}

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
    crank_budget: impl Into<Cranks>,
) -> Address {
    let stage_pda = zk_stage_pda(verifier, &writer.pubkey(), salt);
    let vk_view = VkView::parse(vk_payload).expect("valid vk_payload");
    let tail_len = vk_view.wprg.scratch_tail_bytes_for_tier(tier);
    let crank_budget = crank_budget.into();
    let compact_case = matches!(crank_budget, Cranks::Stream(_) | Cranks::Fuse(_));
    let original = compact_case.then(|| svm.clone());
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
    .expect("v1 stage plan");
    dump_stage(vk_payload, statements_root, tier, proof);
    run_packets(
        svm,
        verifier,
        writer,
        vk_pda,
        stage_pda,
        packets,
        tier,
        proof.len(),
        tail_len,
        crank_budget,
    );
    if let Some(mut original) = original {
        compact::compare(&mut original, verifier, writer, vk_pda, salt,
            statements_root, proof, dsig_solana_wire::wire::compact_tail_len(&vk_view), crank_budget, true);
        *svm = original;
    }
    stage_pda
}

#[path = "support/compact.rs"]
mod compact;

#[allow(clippy::too_many_arguments)]
fn run_packets(
    svm: &mut LiteSVM,
    verifier: &Address,
    writer: &Keypair,
    vk_pda: &Address,
    stage_pda: Address,
    packets: Vec<Vec<Instruction>>,
    tier: u8,
    proof_len: usize,
    tail_len: usize,
    crank_budget: impl Into<Cranks>,
) -> Address {
    use dsig_solana_wire::slab::{STEP_INNER_TREES, STEP_TREE0_LEAVES};
    use dsig_solana_wire::wire::{STAGE_ACTIVE_COUNT, STAGE_PROOF_CURSOR, STAGE_TREE_CURSOR};
    let crank_budget = crank_budget.into();
    let mut before_final = None;
    let mut prefix = None;
    let mut active = [0usize; 8];
    let mut trees = 0;
    // A counted crank can verify two trees; the frontier between them is then not observed.
    let mut every_frontier = true;
    let mut cost = Cost::default();
    for ixs in &packets {
        cost.send(svm, writer, ixs);
    }
    use dsig_solana_wire::slab::{STEP_INNER_EQ, STEP_OUTER_EQ, STEP_WPRG_WEIGHTS};
    use dsig_solana_wire::wire::STAGE_CRANK_STEP;
    let mut weights = 0;
    let mut eq = 0;
    let upload_cu = cost.cu;
    while !zk_stage_verified(&svm.get_account(&stage_pda).unwrap().data) {
        let acc = svm.get_account(&stage_pda).unwrap();
        // Keep an unfused control for the proof census and CU comparison.
        // The live D12 payment resumes one crank earlier on the same bytes.
        if matches!(crank_budget, Cranks::Fuse(_))
            && dreggference_sdk::pool_tab::zk_stage_can_finish(&acc.data)
        {
            assert!(before_final.is_none());
            before_final = Some((svm.clone(), cost.packets, cost.cu));
        }
        // The verifier already counted each distinct fiber. Record its
        // first live frontier before a subsequent crank can merge it.
        let tree = acc.data[STAGE_TREE_CURSOR] as usize;
        if acc.data[STAGE_CRANK_STEP] == STEP_TREE0_LEAVES && prefix.is_none() {
            prefix = Some(u32::from_le_bytes(
                acc.data[STAGE_PROOF_CURSOR..STAGE_PROOF_CURSOR + 4]
                    .try_into()
                    .unwrap(),
            ) as usize);
            active[0] = u16::from_le_bytes(
                acc.data[STAGE_ACTIVE_COUNT..STAGE_ACTIVE_COUNT + 2]
                    .try_into()
                    .unwrap(),
            ) as usize;
            trees = 1;
        }
        let ix = ix_zk_verify_crank_auto(verifier, vk_pda, &stage_pda);
        let cu = cost.send(svm, writer, &[ix]);
        eprintln!("crank step={} cu={cu}", acc.data[STAGE_CRANK_STEP]);
        if acc.data[STAGE_CRANK_STEP] == STEP_INNER_TREES && tree == trees {
            let next = svm.get_account(&stage_pda).unwrap();
            active[tree] = u16::from_le_bytes(
                next.data[STAGE_ACTIVE_COUNT..STAGE_ACTIVE_COUNT + 2]
                    .try_into()
                    .unwrap(),
            ) as usize;
            if next.data[STAGE_CRANK_STEP] != STEP_INNER_TREES
                || next.data[STAGE_TREE_CURSOR] as usize != tree
            {
                trees += 1;
                every_frontier &= next.data[STAGE_CRANK_STEP] != STEP_INNER_TREES
                    || next.data[STAGE_TREE_CURSOR] as usize == tree + 1;
            }
        }
        match acc.data[STAGE_CRANK_STEP] {
            STEP_WPRG_WEIGHTS => weights += cu,
            STEP_INNER_EQ | STEP_OUTER_EQ => eq += cu,
            _ => {}
        }
        let cranks = cost.packets - packets.len();
        assert!(cranks <= crank_budget.limit(), "more than {} cranks", crank_budget.limit());
    }
    if let Some(prefix) = prefix.filter(|_| every_frontier) {
        let (ext, digest, salt) = if tier == ZK_RECEIPT_TIER {
            (24, 32, 16)
        } else {
            (40, 48, 32)
        };
        let leaf_bytes = active[0] * (16 + 2 * ext + salt);
        let inner_bytes = active[..trees]
            .windows(2)
            .map(|w| (4 * w[1] - w[0]) * ext)
            .sum::<usize>();
        let paths = proof_len - prefix - leaf_bytes - inner_bytes;
        assert_eq!(paths % digest, 0);
        eprintln!("proof census prefix={prefix} stage0={leaf_bytes} inner={inner_bytes} siblings={paths} frontiers={:?}",&active[..trees]);
    }
    eprintln!("proof={} tail={tail_len} through_first={} remaining={} remaining_cu={} weights={weights} eq={eq} {cost:?}",
        proof_len, packets.len(), cost.packets - packets.len(), cost.cu - upload_cu);
    if matches!(crank_budget, Cranks::Fuse(_)) {
        let (snapshot, count, cu) = before_final.expect("expected a fusible final tree");
        assert_eq!(cost.packets, count + 1);
        eprintln!("split control last crank cu={} packets before fused op102={count}", cost.cu - cu);
        *svm = snapshot;
    }
    stage_pda
}

#[test]
fn litesvm_sbfv3_opcode102_shielded_payword_settle_refund_and_gasless_relayer_e2e() {
    exercise_payword(false);
}

#[test]
#[ignore = "full D12 key registration and three proofs"]
fn payword_d12_sbf_collection_and_timeout() {
    exercise_payword(true);
}

fn exercise_payword(deep: bool) {
    let mut svm = LiteSVM::new();
    let program_id = Address::new_unique();
    let verifier_id = Address::new_from_array([0xE8; 32]);
    svm.add_program_from_file(program_id, deploy_so("dreggference_program.so"))
        .unwrap();
    svm.add_program_from_file(verifier_id, deploy_so("dsig_solana_sbf.so"))
        .unwrap();
    warp_slot(&mut svm, 100);

    let authority = Keypair::new();
    let depositor = Keypair::new();
    let relayer_kp = Keypair::new();
    for kp in [&authority, &depositor, &relayer_kp] {
        svm.airdrop(&kp.pubkey(), 200 * SOL).unwrap();
    }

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
    send_meta(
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
                unbond_slots: MIN_UNBOND_SLOTS,
                challenge_window_slots: 16,
                max_bond_cap: 100 * SOL,
                min_operator_bond: SOL,
                dregg_decimals: 6,
            },
        )],
        &authority,
        &[&authority],
    );

    let token_mint = Address::new_unique();
    set_token22_mint(&mut svm, token_mint, 6);
    let depositor_tok = create_token22_account(&mut svm, token_mint, depositor.pubkey(), 100_000);
    let payee_wallet = Address::new_unique(); // ZERO SOL! Pure gasless recipient!
    let payee_tok = create_token22_account(&mut svm, token_mint, payee_wallet, 0);
    let relayer_hijack_tok = create_token22_account(&mut svm, token_mint, relayer_kp.pubkey(), 0);
    let payer_refund_wallet = Address::new_unique();

    use dreggference_sdk::pool_tab::payword::{prove_sbf, sbf_key_digest};
    use dsig_solana_wire::keccak::{sbf_vk_digest, HostKeccak256};
    let mode = if deep { Pool5DepthMode::ProductionD12 } else { Pool5DepthMode::FastD2 };
    let depth = mode.depth();
    let (spend_vk_payload, _) = pool5_spend_vk(mode);
    let spend_vk_digest = sbf_vk_digest(&HostKeccak256, spend_vk_payload);
    let (fill_vk_payload, _) = if deep {
        dreggference_wire::coreceipt_flash::coreceipt_fill_d12_vk()
    } else {
        coreceipt_fill_d2_vk()
    };
    let fill_vk_digest = sbf_vk_digest(&HostKeccak256, fill_vk_payload);
    let (payword_vk_payload, payword_vk_digest) = if deep {
        let (payload, digest) = dreggference_wire::pool5_payword::pool5_payword_d12_vk();
        assert_eq!(*digest, sbf_key_digest());
        (payload, *digest)
    } else {
        let (payload, digest) = pool5_payword_d2_vk();
        (payload, *digest)
    };
    let prove = if deep { prove_sbf } else { prove_pool5_payword_settle_os };
    let (_, joinsplit_vk_digest) = dreggference_wire::pool5_joinsplit::pool5_joinsplit_sbf_vk(
        depth, Pool5JoinSplitForm::Flat,
    ).unwrap();
    let spend_vk_pda = if deep { Address::default() } else {
        upload_and_freeze_vk(&mut svm, &verifier_id, &authority, &[0xB1; 32], spend_vk_payload)
    };
    let payword_vk_pda =
        upload_and_freeze_vk(&mut svm, &verifier_id, &authority, &[0xB2; 32], payword_vk_payload);

    use dsig_solana_wire::wire::{VK_DIGEST, VK_PHASE};
    let frozen = svm.get_account(&payword_vk_pda).unwrap();
    assert_eq!(&frozen.data[VK_DIGEST..VK_PHASE], &payword_vk_digest);

    let pool_id = [0x61; 32];
    let cluster_genesis = [0x62; 32];
    let pool_scope = pool5_scope(program_id.as_array(), &cluster_genesis, &pool_id);
    let (pool5_addr, _) = pool5_pda(&program_id, &pool_id);

    // Negative INIT_POOL5: aliasing `payword_vk_digest == spend_vk_digest` is rejected (`103`)!
    let bad_init = send_err(
        &mut svm,
        &[ix_init_pool5(
            &program_id,
            &authority.pubkey(),
            &InitPool5Args {
                pool_id,
                cluster_genesis,
                verifier_program: verifier_id.to_bytes(),
                spend_vk_digest,
                coreceipt_fill_vk_digest: fill_vk_digest,
                payword_vk_digest: spend_vk_digest,
                joinsplit_vk_digest,
                association_vk_digest: panzk_zkvm::pool5_joinsplit_poi::pool5_association_sbf_vk(2).unwrap().1,
                depth: depth as u8,
                min_security_tier: ZK_RECEIPT_TIER,
            },
        )],
        &authority,
        &[&authority],
    );
    expect_custom(&bad_init, DreggError::Pool5VkDigestInvalid as u32, "aliased_payword_vk");

    send_meta(
        &mut svm,
        &[ix_init_pool5(
            &program_id,
            &authority.pubkey(),
            &InitPool5Args {
                pool_id,
                cluster_genesis,
                verifier_program: verifier_id.to_bytes(),
                spend_vk_digest,
                coreceipt_fill_vk_digest: fill_vk_digest,
                payword_vk_digest,
                joinsplit_vk_digest,
                association_vk_digest: panzk_zkvm::pool5_joinsplit_poi::pool5_association_sbf_vk(2).unwrap().1,
                depth: depth as u8,
                min_security_tier: ZK_RECEIPT_TIER,
            },
        )],
        &authority,
        &[&authority],
    );

    let mut tree = SparsePool5Tree::new(depth).unwrap();
    let payer_guard = [0x31; 32];
    let payee_guard = [0x32; 32];
    let relayer_guard = [0x33; 32];
    let payer_id = FaceIdPrfShieldedIdentity::from_webauthn_prf([0x41; 32], payer_guard);
    let payee_id = FaceIdPrfShieldedIdentity::from_webauthn_prf([0x42; 32], payee_guard);
    let relayer_id = FaceIdPrfShieldedIdentity::from_webauthn_prf([0x43; 32], relayer_guard);

    // Derive identical spend keys matching `FaceIdPrfShieldedIdentity` for PayWord witness auth:
    let derive_sk = |s_prf: [u8; 32]| -> [u8; 32] {
        let mut pre = [0u8; 17 + 32];
        pre[..17].copy_from_slice(b"DRGPOOL5/SPEND/v1");
        pre[17..].copy_from_slice(&s_prf);
        let mut sk = [0u8; 32];
        dsig_field::keccak::turboshake256(&pre, 0x1F, &mut sk);
        sk
    };
    let payer_sk = derive_sk([0x41; 32]);
    let payee_sk = derive_sk([0x42; 32]);

    // ---------------------------------------------------------------------------------------------
    // Channel 1: Fund 12,000 Token-2022 (`max_ticks = 12`, `unit_price = 1_000`, `expiry = 500`),
    // stream `k = 5` ticks (`paid = 5_000`, `refund = 7_000`).
    // ---------------------------------------------------------------------------------------------
    let mut pw_payer1 = ShieldedPayWordPayer::new(
        [0x71; 32],
        pool_scope,
        12,
        1_000,
        500,
        payee_id.owner_root(),
        payer_id.owner_root(),
    )
    .unwrap();
    let terms1 = *pw_payer1.terms();
    let mut pw_ver1 = ShieldedPayWordVerifier::new(terms1, pool_scope, 16).unwrap();
    for t in 1..=5 {
        let wire = pw_payer1.issue_tick(t).unwrap().to_wire_bytes();
        pw_ver1.verify_wire_tick(&wire).unwrap();
    }
    let voucher1 = pw_ver1.current_voucher();
    let chan_secret1 = [0x72; 32];
    let chan_note1 = terms1.channel_note(token_mint.to_bytes(), 12_000, &chan_secret1, [0x73; 24]);
    let tok_prog = token_2022_program_address();
    send_meta(
        &mut svm,
        &[ix_deposit_pool5_note(
            &program_id,
            &depositor.pubkey(),
            &pool_id,
            &DepositPool5NoteArgs {
                note: chan_note1,
                decimals: 6,
            },
            Some((&depositor_tok, &tok_prog)),
        )],
        &depositor,
        &[&depositor],
    );
    let (idx1, root1) = tree.insert(chan_note1.commitment()).unwrap();
    let (path1, _) = tree.opening(idx1).unwrap();

    // Negative Refuter A: Unauthorized settler (payer trying to front-run `k = 5` under `payer_sk`)!
    let memo1 = [0x91; 32];
    let settle_bind1 = pool5_payword_binding(
        program_id.as_array(),
        &pool_id,
        &pool_scope,
        500,
        PAYWORD_SETTLE_MODE_TICKS,
        payee_wallet.as_array(),
        payee_tok.as_array(),
        &memo1,
    );
    let honest_wit1 = Pool5PayWordSettleWitness {
        depth,
        max_steps: POOL5_PAYWORD_DEFAULT_MAX_STEPS,
        pool_root: root1,
        pool_scope,
        asset_id: token_mint.to_bytes(),
        deposit_amt: 12_000,
        salt_in: [0x73; 24],
        leaf_idx: u64::from(idx1),
        chan_secret: chan_secret1,
        terms: terms1,
        path: path1.clone(),
        k: 5,
        tick_preimage: voucher1.preimage,
        payee_salt: [0x74; 24],
        auth_sk: payee_sk,
        auth_guardian_policy_root: payee_guard,
        binding: settle_bind1,
    };
    let mut unauthorized_frontrun = honest_wit1.clone();
    unauthorized_frontrun.auth_sk = payer_sk;
    unauthorized_frontrun.auth_guardian_policy_root = payer_guard;
    assert_eq!(
        synthesize_pool5_payword_witness(&unauthorized_frontrun),
        Err(Pool5PayWordError::SettlerNotAuthorized)
    );

    // Negative Refuter B: Premature pre-expiry payer refund (`now_slot = 200 < expiry_slot = 500`)!
    warp_slot(&mut svm, 200);
    let refund_bind1 = pool5_payword_binding(
        program_id.as_array(),
        &pool_id,
        &pool_scope,
        500,
        PAYWORD_SETTLE_MODE_REFUND,
        payer_refund_wallet.as_array(),
        &[0u8; 32],
        &memo1,
    );
    let refund_wit1 = Pool5PayWordSettleWitness {
        k: 0,
        tick_preimage: terms1.pay_root,
        auth_sk: payer_sk,
        auth_guardian_policy_root: payer_guard,
        binding: refund_bind1,
        ..honest_wit1.clone()
    };
    let (refund_stmt1, refund_proof1) =
        prove(&refund_wit1, SolanaSecurityTier::Everyday80).unwrap();
    let refund_zk_stage_ch1 = stage_and_crank_proof(
        &mut svm,
        &verifier_id,
        &relayer_kp,
        &payword_vk_pda,
        payword_vk_payload,
        &[0xC1; 32],
        &refund_proof1.statements_root,
        ZK_RECEIPT_TIER,
        &refund_proof1.proof_bytes,
        if deep { 92 } else { 71 },
    );
    let refund_args1 = SettleOrRefundPool5PayWordArgs {
        pool_root: refund_stmt1.pool_root,
        nullifier: refund_stmt1.nf,
        payee_proceeds_cm: refund_stmt1.payee_proceeds_cm,
        payer_refund_cm: refund_stmt1.payer_refund_cm,
        expiry_slot: 500,
        settle_mode: PAYWORD_SETTLE_MODE_REFUND,
        memo_hash: memo1,
    };
    let pre_expiry_err = send_err(
        &mut svm,
        &[ix_settle_or_refund_pool5_payword(
            &program_id,
            &relayer_kp.pubkey(),
            &verifier_id,
            &refund_zk_stage_ch1,
            &pool_id,
            &payer_refund_wallet,
            &refund_args1,
            None,
        )],
        &relayer_kp,
        &[&relayer_kp],
    );
    expect_custom(
        &pre_expiry_err,
        DreggError::PayWordRefundBeforeExpiry as u32,
        "pre_expiry_refund_rejected",
    );

    // Prove honest `k = 5` tick settlement & stage on `dsig_solana_sbf.so`:
    let (settle_stmt1, settle_proof1) =
        prove(&honest_wit1, SolanaSecurityTier::Everyday80).unwrap();
    let settle_stage1 = stage_and_crank_proof(
        &mut svm,
        &verifier_id,
        &relayer_kp,
        &payword_vk_pda,
        payword_vk_payload,
        &[0xC2; 32],
        &settle_proof1.statements_root,
        ZK_RECEIPT_TIER,
        &settle_proof1.proof_bytes,
        if deep { Cranks::Fuse(92) } else { Cranks::Verify(71) },
    );
    let settle_args1 = SettleOrRefundPool5PayWordArgs {
        pool_root: settle_stmt1.pool_root,
        nullifier: settle_stmt1.nf,
        payee_proceeds_cm: settle_stmt1.payee_proceeds_cm,
        payer_refund_cm: settle_stmt1.payer_refund_cm,
        expiry_slot: 500,
        settle_mode: PAYWORD_SETTLE_MODE_TICKS,
        memo_hash: memo1,
    };

    let before_hijack = svm.get_account(&settle_stage1).unwrap();
    // Negative Refuter C: Relayer attempts to hijack `recipient_tok` on Opcode 102!
    let payment = finish_payword(
        &svm,
        &verifier_id,
        &settle_stage1,
        &settle_proof1.proof_bytes,
        ix_settle_or_refund_pool5_payword(
            &program_id,
            &relayer_kp.pubkey(),
            &verifier_id,
            &settle_stage1,
            &pool_id,
            &payee_wallet,
            &settle_args1,
            Some(&relayer_hijack_tok),
        ),
        deep,
    );
    let hijack_err = send_err(
        &mut svm,
        &payment,
        &relayer_kp,
        &[&relayer_kp],
    );
    expect_custom(
        &hijack_err,
        DreggError::AnonPoolUnprovenOpen as u32,
        "opcode102_recipient_tok_hijack",
    );

    assert_eq!(svm.get_account(&settle_stage1).unwrap().data, before_hijack.data,
        "failed consumer must roll back the last crank");

    // At D12 the worker returns after expiry. The signed ticks remain
    // collectible until the competing refund actually consumes this note.
    if deep { warp_slot(&mut svm, 501); }
    // Positive Opcode 102 Tick Settlement via Gasless Relayer (`relayer_kp` pays fees, `payee_wallet` has 0 SOL!):
    let mut payment = finish_payword(
        &svm,
        &verifier_id,
        &settle_stage1,
        &settle_proof1.proof_bytes,
        ix_settle_or_refund_pool5_payword(
            &program_id,
            &relayer_kp.pubkey(),
            &verifier_id,
            &settle_stage1,
            &pool_id,
            &payee_wallet,
            &settle_args1,
            Some(&payee_tok),
        ),
        deep,
    );
    let old_count = tree.len();
    if deep {
        // Keep the fused success control on a fork of this same bank.
        let mut fresh = svm.clone();
        send_meta(&mut fresh, &payment, &relayer_kp, &[&relayer_kp]);
        assert!(fresh.get_account(&settle_stage1).is_none());
        drop(fresh);
        // The proof is already staged. Evict its non-checkpoint root via
        // real Token-2022 deposits while the holder is offline.
        evict_root(&mut svm, &mut tree, program_id, pool_id, token_mint, &depositor, depositor_tok);
        let account = svm.get_account(&pool5_addr).unwrap();
        let state = Pool5State::load(account.data.as_slice()).unwrap();
        assert_eq!(state.current_root(), tree.root());
        assert!(!state.is_known_root(&root1));
        let missing = send_err(&mut svm, &payment, &relayer_kp, &[&relayer_kp]);
        expect_custom(&missing, DreggError::AnonPoolUnknownRoot as u32, "evicted root");
        refresh_spend(payment.last_mut().unwrap(), &tree, old_count).unwrap();
        let mut bad = payment.clone();
        *bad.last_mut().unwrap().data.last_mut().unwrap() ^= 1;
        let wrong = send_err(&mut svm, &bad, &relayer_kp, &[&relayer_kp]);
        expect_custom(&wrong, DreggError::AnonPoolUnknownRoot as u32, "wrong boundary");
        assert_eq!(svm.get_account(&settle_stage1).unwrap().data, before_hijack.data);
        assert_eq!(svm.get_account(&pool5_addr).unwrap().data, account.data);
    }
    send_meta(
        &mut svm,
        &payment,
        &relayer_kp,
        &[&relayer_kp],
    );
    assert!(svm.get_account(&settle_stage1).is_none());
    let (payee_note_idx, _) = tree.insert(settle_stmt1.payee_proceeds_cm).unwrap();
    let (_, root_after_settle1) = tree.insert(settle_stmt1.payer_refund_cm).unwrap();
    let pool_acc1 = svm.get_account(&pool5_addr).unwrap();
    let pool_st = Pool5State::load(pool_acc1.data.as_slice()).unwrap();
    assert_eq!(pool_st.current_root(), root_after_settle1);
    assert!(svm
        .get_account(&pool5_nullifier_pda(&program_id, &pool_id, &settle_stmt1.nf).0)
        .is_some());

    // Negative Refuter D: Post-expiry refund on already-settled Channel 1 (`NullifierAlreadySpent = 30`)!
    warp_slot(&mut svm, 510);
    let mut competing_refund = ix_settle_or_refund_pool5_payword(
        &program_id, &relayer_kp.pubkey(), &verifier_id, &refund_zk_stage_ch1,
        &pool_id, &payer_refund_wallet, &refund_args1, None,
    );
    if deep {
        refresh_spend(&mut competing_refund, &tree, old_count).unwrap();
    }
    let double_spend_err = send_err(
        &mut svm, &[competing_refund], &relayer_kp, &[&relayer_kp],
    );
    expect_custom(
        &double_spend_err,
        DreggError::NullifierAlreadySpent as u32,
        "refund_after_settle_double_spend",
    );

    // ---------------------------------------------------------------------------------------------
    // The losing payer can reclaim stage rent even after the nullifier
    // was consumed. This closes only the proof account.
    if deep {
        let rent = svm.get_account(&refund_zk_stage_ch1).unwrap().lamports;
        let before = svm.get_balance(&relayer_kp.pubkey()).unwrap();
        let meta = send_meta(
            &mut svm,
            &[dreggference_sdk::pool_tab::ix_zk_close_stage(
                &verifier_id, &relayer_kp.pubkey(), &refund_zk_stage_ch1,
            )],
            &relayer_kp,
            &[&relayer_kp],
        );
        assert!(svm.get_account(&refund_zk_stage_ch1).is_none());
        assert_eq!(svm.get_balance(&relayer_kp.pubkey()), Some(before + rent - meta.fee));
    }
    // Channel 2: Abandoned channel (`expiry_slot = 550`, `k = 0`) -> Positive Post-Expiry Refund!
    // ---------------------------------------------------------------------------------------------
    let pw_payer2 = ShieldedPayWordPayer::new(
        [0x81; 32],
        pool_scope,
        8,
        1_000,
        550,
        payee_id.owner_root(),
        payer_id.owner_root(),
    )
    .unwrap();
    let terms2 = *pw_payer2.terms();
    let chan_secret2 = [0x82; 32];
    let chan_note2 = terms2.channel_note(token_mint.to_bytes(), 8_000, &chan_secret2, [0x83; 24]);
    send_meta(
        &mut svm,
        &[ix_deposit_pool5_note(
            &program_id,
            &depositor.pubkey(),
            &pool_id,
            &DepositPool5NoteArgs {
                note: chan_note2,
                decimals: 6,
            },
            Some((&depositor_tok, &tok_prog)),
        )],
        &depositor,
        &[&depositor],
    );
    let (idx2, root2) = tree.insert(chan_note2.commitment()).unwrap();
    let (path2, _) = tree.opening(idx2).unwrap();

    warp_slot(&mut svm, 550);
    let memo2 = [0x92; 32];
    let refund_bind2 = pool5_payword_binding(
        program_id.as_array(),
        &pool_id,
        &pool_scope,
        550,
        PAYWORD_SETTLE_MODE_REFUND,
        payer_refund_wallet.as_array(),
        &[0u8; 32],
        &memo2,
    );
    let refund_wit2 = Pool5PayWordSettleWitness {
        depth,
        max_steps: POOL5_PAYWORD_DEFAULT_MAX_STEPS,
        pool_root: root2,
        pool_scope,
        asset_id: token_mint.to_bytes(),
        deposit_amt: 8_000,
        salt_in: [0x83; 24],
        leaf_idx: u64::from(idx2),
        chan_secret: chan_secret2,
        terms: terms2,
        path: path2,
        k: 0,
        tick_preimage: terms2.pay_root,
        payee_salt: [0x84; 24],
        auth_sk: payer_sk,
        auth_guardian_policy_root: payer_guard,
        binding: refund_bind2,
    };
    let (refund_stmt2, refund_proof2) =
        prove(&refund_wit2, SolanaSecurityTier::Everyday80).unwrap();
    let refund_zk_stage_ch2 = stage_and_crank_proof(
        &mut svm,
        &verifier_id,
        &relayer_kp,
        &payword_vk_pda,
        payword_vk_payload,
        &[0xC3; 32],
        &refund_proof2.statements_root,
        ZK_RECEIPT_TIER,
        &refund_proof2.proof_bytes,
        if deep { Cranks::Fuse(92) } else { Cranks::Verify(71) },
    );
    let payment = finish_payword(
        &svm,
        &verifier_id,
        &refund_zk_stage_ch2,
        &refund_proof2.proof_bytes,
        ix_settle_or_refund_pool5_payword(
            &program_id,
            &relayer_kp.pubkey(),
            &verifier_id,
            &refund_zk_stage_ch2,
            &pool_id,
            &payer_refund_wallet,
            &SettleOrRefundPool5PayWordArgs {
                pool_root: refund_stmt2.pool_root,
                nullifier: refund_stmt2.nf,
                payee_proceeds_cm: refund_stmt2.payee_proceeds_cm,
                payer_refund_cm: refund_stmt2.payer_refund_cm,
                expiry_slot: 550,
                settle_mode: PAYWORD_SETTLE_MODE_REFUND,
                memo_hash: memo2,
            },
            None,
        ),
        deep,
    );
    send_meta(
        &mut svm,
        &payment,
        &relayer_kp,
        &[&relayer_kp],
    );
    assert!(svm.get_account(&refund_zk_stage_ch2).is_none());
    let (_, root_after_refund2) = tree.insert(refund_stmt2.payer_refund_cm).unwrap();
    let pool_acc2 = svm.get_account(&pool5_addr).unwrap();
    let pool_st2 = Pool5State::load(pool_acc2.data.as_slice()).unwrap();
    assert_eq!(pool_st2.current_root(), root_after_refund2);

    // ---------------------------------------------------------------------------------------------
    // The D12 exercise covers PayWord only. The relayer below uses a D2 spend key.
    if deep { return; }

    // 3. Gasless `FaceID-PRF` Withdrawal on Payee's Settled `5,000` PayWord Proceeds Note!
    // ---------------------------------------------------------------------------------------------
    let payee_proceeds_note = terms1.payee_proceeds_note(token_mint.to_bytes(), 5_000, [0x74; 24]);
    assert_eq!(payee_proceeds_note.commitment(), settle_stmt1.payee_proceeds_cm);
    let (gasless_order, _, payee_change_note) = payee_id
        .prepare_gasless_withdrawal(
            &tree,
            program_id.as_array(),
            &pool_id,
            &pool_scope,
            payee_proceeds_note,
            payee_note_idx,
            payee_wallet.to_bytes(),
            payee_tok.to_bytes(),
            6,
            3_500,
            relayer_id.owner_root(),
            200,
            [0xD9; 32],
        )
        .unwrap();
    assert_eq!(payee_change_note.amount, 1_300);

    let mut relayer_engine =
        GaslessPool5Relayer::new(relayer_kp.pubkey().to_bytes(), relayer_id.owner_root());
    relayer_engine.set_min_fee(token_mint.to_bytes(), 150);
    let accepted = relayer_engine
        .validate_and_accept_withdrawal(
            program_id.as_array(),
            &pool_id,
            &pool_scope,
            &[root_after_refund2],
            &gasless_order,
        )
        .unwrap();
    assert_eq!(accepted.earned_relayer_fee, 200);

    // Prove `SPEND_POOL5_PRIVATE` (`Everyday80`) for the gasless withdrawal:
    let (p0, cur_root) = tree.opening(payee_note_idx).unwrap();
    let (p_dummy, _) = tree.opening(0).unwrap();
    let zero_out = DrgPool5Note {
        asset_id: token_mint.to_bytes(),
        amount: 0,
        owner_root: payee_id.owner_root(),
        app_tag: [0; 32],
        salt: [0xEE; 24],
    };
    // Re-prepare witness with exact salts matching `gasless_order` for SBF proof generation:
    let spend_wit = Pool5SpendWitness {
        depth: 2,
        pool_root: cur_root,
        pool_scope,
        tx_asset_id: token_mint.to_bytes(),
        in_notes: [
            Pool5InputWitness {
                note: payee_proceeds_note,
                is_dummy: false,
                leaf_idx: u64::from(payee_note_idx),
                sk_spend: payee_sk,
                guardian_policy_root: payee_guard,
                path: p0,
            },
            Pool5InputWitness {
                note: DrgPool5Note::standard(token_mint.to_bytes(), 0, payee_id.owner_root(), [0x5A; 24]),
                is_dummy: true,
                leaf_idx: 0,
                sk_spend: payee_sk,
                guardian_policy_root: payee_guard,
                path: p_dummy,
            },
        ],
        out_notes: [payee_change_note, gasless_order.relayer_fee_note, zero_out],
        pub_out: 3_500,
        binding: gasless_order.public_statement.binding,
    };
    let (spend_stmt, spend_trace) = spend_wit.build_statement_and_trace().unwrap();
    let spend_pub_words: [(u16, u64); POOL5_SPEND_PUB_WORDS] =
        core::array::from_fn(|i| (i as u16, spend_trace[i]));
    let spend_proved = dreggference_wire::pool5_banked::prove_banked_sbf(
        dreggference_wire::pool5_banked::BankedCircuit::Spend,
        depth,
        &[&spend_trace],
        &[&spend_pub_words],
        SolanaSecurityTier::Everyday80,
        &[0xA7; 32],
    )
    .expect("banked spend proof");
    let mut spend_args = gasless_order.args;
    spend_args.nf1 = spend_stmt.nf1;
    spend_args.cm_out = spend_stmt.cm_out;

    let spend_stage = stage_and_crank_proof(
        &mut svm,
        &verifier_id,
        &relayer_kp,
        &spend_vk_pda,
        spend_vk_payload,
        &[0xC4; 32],
        &spend_proved.statements_root,
        ZK_RECEIPT_TIER,
        &spend_proved.proof_bytes,
        47,
    );

    // Negative: Relayer attempting to redirect `3,500` Token-2022 withdrawal to `relayer_hijack_tok` fails!
    let hijack_withdraw_err = send_err(
        &mut svm,
        &[ix_spend_pool5_private(
            &program_id,
            &relayer_kp.pubkey(),
            &verifier_id,
            &spend_stage,
            &pool_id,
            &payee_wallet,
            &spend_args,
            Some((&relayer_hijack_tok, &tok_prog)),
        )],
        &relayer_kp,
        &[&relayer_kp],
    );
    expect_custom(
        &hijack_withdraw_err,
        DreggError::AnonPoolUnprovenOpen as u32,
        "gasless_withdrawal_recipient_hijack",
    );

    // Positive: Relayer executes gasless withdrawal; payee (0 SOL!) receives 3,500 Token-2022!
    send_meta(
        &mut svm,
        &[ix_spend_pool5_private(
            &program_id,
            &relayer_kp.pubkey(),
            &verifier_id,
            &spend_stage,
            &pool_id,
            &payee_wallet,
            &spend_args,
            Some((&payee_tok, &tok_prog)),
        )],
        &relayer_kp,
        &[&relayer_kp],
    );
    assert_eq!(token22_balance(&svm, &payee_tok), 3_500);
    let (vault_addr, _) = pool5_asset_vault_pda(&program_id, &pool_id, &token_mint.to_bytes());
    let vault_st =
        Pool5AssetVault::unpack(svm.get_account(&vault_addr).unwrap().data.as_slice()).unwrap();
    assert_eq!(vault_st.liability, 12_000 + 8_000 - 3_500);
}

#[test]
fn litesvm_sbfv3_opcode103_pool5_joinsplit_gasless_relayer_e2e() {
    exercise_joinsplit(Pool5DepthMode::FastD2, Pool5JoinSplitForm::Flat, 51);
}

// Permit one extra crank for sampling variation. The two production-depth
// tests use the same ledger flow and public constraints with different VKs.
#[test]
fn joinsplit_d12_flat() {
    exercise_joinsplit(Pool5DepthMode::ProductionD12, Pool5JoinSplitForm::Flat, 93);
}

#[test]
fn joinsplit_d12_banked() {
    exercise_joinsplit(Pool5DepthMode::ProductionD12, Pool5JoinSplitForm::Banked, 29);
}

#[path = "support/funded_pair.rs"]
mod funded_pair;

#[test]
fn funded_ordered_joinsplit_pair() {
    exercise_joinsplit_case(Pool5DepthMode::FastD2, Pool5JoinSplitForm::Flat, 51, Case::Pair);
}

#[path = "support/rfq.rs"]
mod rfq;

#[path = "support/association.rs"]
mod association;

#[path = "support/fiat_escrow.rs"]
mod fiat_escrow;

#[test]
#[ignore = "four independent D12 revisions, a competing exit and four cold D12 withdrawals"]
fn independent_rfq_d12() {
    exercise_joinsplit_case(Pool5DepthMode::ProductionD12, Pool5JoinSplitForm::Banked, 76, Case::Rfq);
}

#[test]
#[ignore = "D12 public lease close and two independent private Token-2022 exits"]
fn short_close_d12() {
    exercise_joinsplit_case(Pool5DepthMode::ProductionD12, Pool5JoinSplitForm::Banked, 76, Case::Short);
}

/// The JoinSplit of `litesvm_sbfv3_opcode103_pool5_joinsplit_gasless_relayer_e2e` with both inputs'
/// association proofs checked on chain (`VERIFY_POOL5_ASSOCIATION`, `121`) against roots a
/// publisher put on chain (`120`), in the transaction of the JoinSplit.
#[test]
fn litesvm_opcode121_association_checked_with_its_joinsplit() {
    exercise_joinsplit_case(Pool5DepthMode::FastD2, Pool5JoinSplitForm::Flat, 51, Case::Associated)
}

/// Fiat escrows decided on chain (opcode `124`): funded by the maker's JoinSplits and bound in
/// their transactions, released by a majority of the notary committee's endorsements, and
/// reclaimed after expiry only when no seat endorsed.
#[test]
fn litesvm_opcode124_fiat_escrow_released_by_its_committee() {
    exercise_joinsplit_case(Pool5DepthMode::FastD2, Pool5JoinSplitForm::Flat, 51, Case::Fiat)
}

enum Case { Single, Pair, Rfq, Short, Associated, Fiat }

fn exercise_joinsplit(mode: Pool5DepthMode, form: Pool5JoinSplitForm, budget: usize) {
    exercise_joinsplit_case(mode, form, budget, Case::Single)
}

fn exercise_joinsplit_case(
    mode: Pool5DepthMode,
    form: Pool5JoinSplitForm,
    budget: usize,
    case: Case,
) {
    use dreggference_wire::coreceipt_flash::coreceipt_fill_d12_vk;
    use dreggference_sdk::pool_tab::payword::sbf_key_digest;
    use dreggference_sdk::coreceipt_flash::{ix_execute_pool5_joinsplit, JoinSplitSplAccounts};
    use dreggference_wire::pool5::{pool5_owner_root, pool5_pk_prf};
    use dreggference_wire::pool5_joinsplit::{
        pool5_joinsplit_memo_hash, pool5_joinsplit_sbf_vk, prove_pool5_joinsplit_sbf,
        ExecutePool5JoinSplitArgs, Pool5JoinSplitInput, Pool5JoinSplitRelayerTerms,
        Pool5JoinSplitWitness,
    };

    let mut svm = LiteSVM::new();
    let program_id = Address::new_unique();
    let verifier_id = Address::new_from_array([0xE9; 32]);
    svm.add_program_from_file(program_id, deploy_so("dreggference_program.so"))
        .unwrap();
    svm.add_program_from_file(verifier_id, deploy_so("dsig_solana_sbf.so"))
        .unwrap();
    warp_slot(&mut svm, 200);

    let authority = Keypair::new();
    let depositor = Keypair::new();
    let relayer_kp = Keypair::new();
    for kp in [&authority, &depositor, &relayer_kp] {
        svm.airdrop(&kp.pubkey(), 200 * SOL).unwrap();
    }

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
    send_meta(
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
                unbond_slots: MIN_UNBOND_SLOTS,
                challenge_window_slots: 16,
                max_bond_cap: 100 * SOL,
                min_operator_bond: SOL,
                dregg_decimals: 6,
            },
        )],
        &authority,
        &[&authority],
    );

    let tok_prog = token_2022_program_address();
    let usdc_mint = Address::new_unique();
    set_token22_mint(&mut svm, usdc_mint, 6);
    let depositor_tok = create_token22_account(&mut svm, usdc_mint, depositor.pubkey(), 50_000);
    let recipient_wallet = Address::new_unique(); // 0 SOL gasless recipient
    let recipient_tok = create_token22_account(&mut svm, usdc_mint, recipient_wallet, 0);
    let relayer_tok = create_token22_account(&mut svm, usdc_mint, relayer_kp.pubkey(), 0);
    let attacker_wallet = Address::new_unique();
    let attacker_tok = create_token22_account(&mut svm, usdc_mint, attacker_wallet, 0);

    let depth = mode.depth();
    let (_, spend_vk_digest) = pool5_spend_vk(mode);
    let ((_, fill_vk_digest), payword_vk_digest) = match mode {
        Pool5DepthMode::FastD2 => (coreceipt_fill_d2_vk(), pool5_payword_d2_vk().1),
        Pool5DepthMode::ProductionD12 => (coreceipt_fill_d12_vk(), sbf_key_digest()),
    };
    let (js_vk_payload, js_vk_digest) = pool5_joinsplit_sbf_vk(depth, form).unwrap();
    eprintln!("d{depth} {form:?}");
    let js_vk_pda =
        upload_and_freeze_vk(&mut svm, &verifier_id, &authority, &[0xD1; 32], js_vk_payload);

    // The host pin must be identical to the immutable digest assembled by
    // the program, including both ordered halves for the flat depth-12 key.
    let vk_data = svm.get_account(&js_vk_pda).unwrap().data;
    use dsig_solana_wire::wire::{VK_DIGEST, VK_PHASE};
    assert_eq!(&vk_data[VK_DIGEST..VK_PHASE], &js_vk_digest);

    let pool_id = [0x71; 32];
    let cluster_genesis = [0x72; 32];
    let pool_scope = pool5_scope(program_id.as_array(), &cluster_genesis, &pool_id);
    let (pool5_addr, _) = pool5_pda(&program_id, &pool_id);
    send_meta(
        &mut svm,
        &[ix_init_pool5(
            &program_id,
            &authority.pubkey(),
            &InitPool5Args {
                pool_id,
                cluster_genesis,
                verifier_program: verifier_id.to_bytes(),
                spend_vk_digest: *spend_vk_digest,
                coreceipt_fill_vk_digest: *fill_vk_digest,
                payword_vk_digest,
                joinsplit_vk_digest: js_vk_digest,
                association_vk_digest: panzk_zkvm::pool5_joinsplit_poi::pool5_association_sbf_vk(2).unwrap().1,
                depth: depth as u8,
                min_security_tier: ZK_RECEIPT_TIER,
            },
        )],
        &authority,
        &[&authority],
    );

    if matches!(case, Case::Rfq | Case::Short) {
        let fixture = rfq::Fixture {
            program: program_id,
            verifier: verifier_id,
            vk: js_vk_pda,
            payload: js_vk_payload,
            pool_id,
            scope: pool_scope,
            writer: &relayer_kp,
            budget,
        };
        if matches!(case, Case::Short) {
            return fixture.exercise_short(&mut svm);
        }
        return fixture.exercise(&mut svm);
    }
    if matches!(case, Case::Fiat) {
        return fiat_escrow::Fixture {
            program: program_id,
            verifier: verifier_id,
            vk: js_vk_pda,
            payload: js_vk_payload,
            pool_id,
            scope: pool_scope,
            pool5: pool5_addr,
            depositor: &depositor,
            depositor_tok,
            relayer: &relayer_kp,
            mint: usdc_mint,
            depth,
            form,
            budget,
        }
        .exercise(&mut svm);
    }

    let sk = [0x41u8; 32];
    let guard = [0x52u8; 32];
    let owner = pool5_owner_root(&pool5_pk_prf(&sk), &guard);
    let mut tree = SparsePool5Tree::new(depth).unwrap();
    let note0 = DrgPool5Note::standard(usdc_mint.to_bytes(), 700, owner, [0x11; 24]);
    let note1 = DrgPool5Note::standard(usdc_mint.to_bytes(), 500, owner, [0x22; 24]);
    for note in [note0, note1] {
        send_meta(
            &mut svm,
            &[ix_deposit_pool5_note(
                &program_id,
                &depositor.pubkey(),
                &pool_id,
                &DepositPool5NoteArgs { note, decimals: 6 },
                Some((&depositor_tok, &tok_prog)),
            )],
            &depositor,
            &[&depositor],
        );
    }
    let idx0 = tree.insert(note0.commitment()).unwrap().0;
    let (idx1, root) = tree.insert(note1.commitment()).unwrap();

    let env0 = [0xA0u8; 2_126];
    let env1 = [0xA1u8; 2_126];
    let memo_hash = pool5_joinsplit_memo_hash(&[&env0, &env1]);
    let relayer_terms = Pool5JoinSplitRelayerTerms {
        recipient: recipient_wallet.to_bytes(),
        relayer: relayer_kp.pubkey().to_bytes(),
        relayer_fee: 20,
        public_withdraw_amount: 80,
        target_chain_scope: pool_scope,
        memo_hash,
    };
    let wit = Pool5JoinSplitWitness {
        depth,
        pool_root: root,
        pool_scope,
        tx_asset_id: usdc_mint.to_bytes(),
        inputs: [
            Pool5JoinSplitInput {
                is_dummy: false,
                sk_spend: sk,
                guardian_policy_root: guard,
                note: note0,
                leaf_idx: u64::from(idx0),
                path: tree.opening(idx0).unwrap().0,
                bus_salt: [0xB1; 32],
            },
            Pool5JoinSplitInput {
                is_dummy: false,
                sk_spend: sk,
                guardian_policy_root: guard,
                note: note1,
                leaf_idx: u64::from(idx1),
                path: tree.opening(idx1).unwrap().0,
                bus_salt: [0xB2; 32],
            },
        ],
        out_note0: DrgPool5Note::standard(usdc_mint.to_bytes(), 600, owner, [0x33; 24]),
        out_note1: DrgPool5Note::standard(usdc_mint.to_bytes(), 500, owner, [0x44; 24]),
        relayer_terms,
    };
    if matches!(case, Case::Pair) {
        return funded_pair::Pair {
            program: program_id,
            verifier: verifier_id,
            vk: js_vk_pda,
            payload: js_vk_payload,
            pool_id,
            depositor: &depositor,
            depositor_tok,
            relayer: &relayer_kp,
            relayer_tok,
            first_tok: recipient_tok,
        }
        .exercise(&mut svm, tree, wit);
    }
    let mut entropy = [0u8; 32];
    dsig_field::rng::XofRng::from_os().unwrap().fill(&mut entropy);
    let (stmt, _, proved) =
        prove_pool5_joinsplit_sbf(&wit, form, SolanaSecurityTier::Everyday80, &entropy).unwrap();
    let stage = stage_and_crank_proof(
        &mut svm,
        &verifier_id,
        &relayer_kp,
        &js_vk_pda,
        js_vk_payload,
        &[0xE1; 32],
        &proved.statements_root,
        ZK_RECEIPT_TIER,
        &proved.proof_bytes,
        if matches!((mode, form), (Pool5DepthMode::ProductionD12, Pool5JoinSplitForm::Banked)) {
            Cranks::Stream(budget)
        } else { Cranks::Verify(budget) },
    );
    let args = ExecutePool5JoinSplitArgs::from_public(&stmt, memo_hash, 6);

    // Negative 1: Relayer attempts recipient hijack -> rejected (`AnonPoolUnprovenOpen`)!
    let hijack_err = send_err(
        &mut svm,
        &[ix_execute_pool5_joinsplit(
            &program_id,
            &relayer_kp.pubkey(),
            &verifier_id,
            &stage,
            &pool_id,
            &attacker_wallet,
            &args,
            Some(JoinSplitSplAccounts {
                recipient_tok: &attacker_tok,
                relayer_tok: &relayer_tok,
                token_program: &tok_prog,
            }),
        )],
        &relayer_kp,
        &[&relayer_kp],
    );
    expect_custom(
        &hijack_err,
        DreggError::AnonPoolUnprovenOpen as u32,
        "opcode103_recipient_hijack",
    );

    // Negative 2: Relayer attempts fee inflation (20 -> 25) -> rejected (`AnonPoolUnprovenOpen`)!
    let mut inflated = args;
    inflated.relayer_fee = 25;
    let fee_err = send_err(
        &mut svm,
        &[ix_execute_pool5_joinsplit(
            &program_id,
            &relayer_kp.pubkey(),
            &verifier_id,
            &stage,
            &pool_id,
            &recipient_wallet,
            &inflated,
            Some(JoinSplitSplAccounts {
                recipient_tok: &recipient_tok,
                relayer_tok: &relayer_tok,
                token_program: &tok_prog,
            }),
        )],
        &relayer_kp,
        &[&relayer_kp],
    );
    expect_custom(
        &fee_err,
        DreggError::AnonPoolUnprovenOpen as u32,
        "opcode103_fee_inflation",
    );

    // Negative 3: Duplicate nullifier (`nf0 == nf1`) -> rejected (`Pool5Invalid`)!
    let mut dup_nf = args;
    dup_nf.nf1 = dup_nf.nf0;
    let dup_err = send_err(
        &mut svm,
        &[ix_execute_pool5_joinsplit(
            &program_id,
            &relayer_kp.pubkey(),
            &verifier_id,
            &stage,
            &pool_id,
            &recipient_wallet,
            &dup_nf,
            Some(JoinSplitSplAccounts {
                recipient_tok: &recipient_tok,
                relayer_tok: &relayer_tok,
                token_program: &tok_prog,
            }),
        )],
        &relayer_kp,
        &[&relayer_kp],
    );
    expect_custom(
        &dup_err,
        DreggError::Pool5Invalid as u32,
        "opcode103_duplicate_nullifier",
    );

    // Positive: Gasless `EXECUTE_POOL5_JOINSPLIT` (opcode 103) executes atomically.
    // The public withdrawal moves exactly 80 from the asset vault's token account to
    // the proof-bound recipient's token account and 20 to the relayer's. No other
    // token account in the test changes.
    let vault_tok = dreggference_sdk::coreceipt_flash::pool5_token_vault_pda(
        &program_id, &pool_id, &usdc_mint.to_bytes(),
    ).0;
    let token_accounts = [vault_tok, recipient_tok, relayer_tok, depositor_tok, attacker_tok];
    let before = token_accounts.map(|key| token22_balance(&svm, &key));
    let association = matches!(case, Case::Associated).then(|| {
        association::verify_ix(&mut svm, association::Fixture {
            program: program_id,
            verifier: verifier_id,
            writer: &relayer_kp,
            pool_id,
            pool5: pool5_addr,
            scope: pool_scope,
            deposits: [(u64::from(idx0), note0.commitment()), (u64::from(idx1), note1.commitment())],
            bus_salts: [[0xB1; 32], [0xB2; 32]],
            links: [stmt.poi_link_commit0, stmt.poi_link_commit1],
        })
    });
    let meta = send_meta(
        &mut svm,
        &[association.into_iter().collect::<Vec<_>>(), vec![ix_execute_pool5_joinsplit(
            &program_id,
            &relayer_kp.pubkey(),
            &verifier_id,
            &stage,
            &pool_id,
            &recipient_wallet,
            &args,
            Some(JoinSplitSplAccounts {
                recipient_tok: &recipient_tok,
                relayer_tok: &relayer_tok,
                token_program: &tok_prog,
            }),
        )]].concat(),
        &relayer_kp,
        &[&relayer_kp],
    );
    let after = token_accounts.map(|key| token22_balance(&svm, &key));
    assert_eq!(
        after,
        [before[0] - 100, before[1] + 80, before[2] + 20, before[3], before[4]],
        "opcode 103 pays the public amount to the bound recipient and the fee to the relayer only",
    );
    assert_eq!(after[1], 80);
    assert!(svm.get_account(&stage).is_none(), "ephemeral ZK stage closed");
    assert!(svm
        .get_account(&pool5_nullifier_pda(&program_id, &pool_id, &stmt.nf0).0)
        .is_some());
    assert!(svm
        .get_account(&pool5_nullifier_pda(&program_id, &pool_id, &stmt.nf1).0)
        .is_some());
    tree.insert(stmt.cm_out0).unwrap();
    let (_, expected_root) = tree.insert(stmt.cm_out1).unwrap();
    let pool_acc3 = svm.get_account(&pool5_addr).unwrap();
    let pool_st = Pool5State::load(pool_acc3.data.as_slice()).unwrap();
    assert_eq!(pool_st.current_root(), expected_root);
    let (vault_addr, _) = pool5_asset_vault_pda(&program_id, &pool_id, &usdc_mint.to_bytes());
    let vault_st =
        Pool5AssetVault::unpack(svm.get_account(&vault_addr).unwrap().data.as_slice()).unwrap();
    assert_eq!(vault_st.liability, 1_100);
    if matches!(case, Case::Associated) {
        association::assert_event(&meta.logs);
    }
    assert!(
        meta.logs.iter().any(|l| l.starts_with("Program data: ")),
        "expected DRGDISC2 sol_log_data event in logs"
    );
    // A reader of the pool's history finds both spent markers, both outputs at their
    // indices and the pair's place in this transaction's logs alone.
    {
        use dreggference_node::pool5_events::{read_pool_tx, PoolIx, PoolTx};
        let read = read_pool_tx(&PoolTx {
            signature: meta.signature.to_string(),
            instructions: vec![PoolIx { program: program_id, accounts: vec![relayer_kp.pubkey()], data: vec![103] }],
            logs: meta.logs.clone(),
        }, &program_id).unwrap();
        let first = idx1 + 1;
        assert_eq!(read.nullifiers, vec![stmt.nf0, stmt.nf1]);
        assert_eq!(read.leaves, vec![(first, stmt.cm_out0), (first + 1, stmt.cm_out1)]);
        assert_eq!(read.pairs.iter().map(|p| (p.first, p.memo_hash)).collect::<Vec<_>>(), vec![(first, memo_hash)]);
    }

    // Negative 4: Replaying spent nullifiers fails (`NullifierAlreadySpent`)!
    let stage2 = stage_and_crank_proof(
        &mut svm,
        &verifier_id,
        &relayer_kp,
        &js_vk_pda,
        js_vk_payload,
        &[0xE2; 32],
        &proved.statements_root,
        ZK_RECEIPT_TIER,
        &proved.proof_bytes,
        budget,
    );
    let replay_err = send_err(
        &mut svm,
        &[ix_execute_pool5_joinsplit(
            &program_id,
            &relayer_kp.pubkey(),
            &verifier_id,
            &stage2,
            &pool_id,
            &recipient_wallet,
            &args,
            Some(JoinSplitSplAccounts {
                recipient_tok: &recipient_tok,
                relayer_tok: &relayer_tok,
                token_program: &tok_prog,
            }),
        )],
        &relayer_kp,
        &[&relayer_kp],
    );
    expect_custom(
        &replay_err,
        DreggError::NullifierAlreadySpent as u32,
        "opcode103_double_spend_replay",
    );
}

/// Compare one proof and an ordered pair under the same registered key.
/// This control exercises only verification and statement binding.
/// `funded_ordered_joinsplit_pair` separately measures actual token payments.
#[test]
#[ignore = "two Pool5 proofs and v1 SBF verification"]
fn ordered_joinsplit_pair() {
    use dreggference_sdk::pool_tab::{ix_zk_close_stage, zk_batch_packets_v1};
    use dreggference_wire::pool5::{pool5_owner_root, pool5_pk_prf};
    use dreggference_wire::pool5_joinsplit::*;
    use dsig_solana_wire::prover::prove_solana_slab_batch_for_sbf;
    use dsig_solana_wire::wire::{STAGE_BATCH_COUNT, STAGE_STATEMENTS_ROOT};
    let mut svm = LiteSVM::new();
    let verifier = Address::new_from_array([0xE9; 32]);
    svm.add_program_from_file(verifier, deploy_so("dsig_solana_sbf.so"))
        .unwrap();
    let writer = Keypair::new();
    svm.airdrop(&writer.pubkey(), 100 * SOL).unwrap();
    let form = Pool5JoinSplitForm::Flat;
    let (payload, digest) = pool5_joinsplit_sbf_vk(2, form).unwrap();
    let vk = upload_and_freeze_vk(&mut svm, &verifier, &writer, &[0xd4; 32], payload);
    let view = VkView::parse(payload).unwrap();
    let tier = SolanaSecurityTier::Everyday80;
    let tail = view.wprg.scratch_tail_bytes_for_tier(tier.tag());
    let (asset, scope, guard) = ([7; 32], [13; 32], [17; 32]);
    let sk = [21u8, 22];
    let owner = sk.map(|k| pool5_owner_root(&pool5_pk_prf(&[k; 32]), &guard));
    let mut tree = SparsePool5Tree::new(2).unwrap();
    let notes: [_; 4] = core::array::from_fn(|j| {
        DrgPool5Note::standard(asset, 600, owner[j / 2], [j as u8 + 1; 24])
    });
    let mut root = [0; 32];
    for note in notes {
        root = tree.insert(note.commitment()).unwrap().1;
    }
    let mut traces = Vec::new();
    let mut public = Vec::new();
    for i in 0..2 {
        let terms = Pool5JoinSplitRelayerTerms {
            recipient: [30 + i as u8; 32],
            relayer: writer.pubkey().to_bytes(),
            relayer_fee: 20,
            public_withdraw_amount: 80,
            target_chain_scope: scope,
            memo_hash: [40 + i as u8; 32],
        };
        let wit = Pool5JoinSplitWitness {
            depth: 2,
            pool_root: root,
            pool_scope: scope,
            tx_asset_id: asset,
            inputs: core::array::from_fn(|k| {
                let j = i * 2 + k;
                Pool5JoinSplitInput {
                    is_dummy: false,
                    sk_spend: [sk[i]; 32],
                    guardian_policy_root: guard,
                    note: notes[j],
                    leaf_idx: j as u64,
                    path: tree.opening(j as u32).unwrap().0,
                    bus_salt: [50 + j as u8; 32],
                }
            }),
            out_note0: DrgPool5Note::standard(asset, 500, owner[i], [61; 24]),
            out_note1: DrgPool5Note::standard(asset, 600, owner[i], [62; 24]),
            relayer_terms: terms,
        };
        let (stmt, _, trace) = wit.build_statement_and_trace_in(form).unwrap();
        assert_eq!(stmt.relayer_recipient_binding, terms.binding());
        public.push(
            stmt.public_words()
                .into_iter()
                .enumerate()
                .map(|(j, w)| (j as u16, w))
                .collect::<Vec<_>>(),
        );
        traces.push(trace);
    }
    for n in [1usize, 2] {
        let inputs: Vec<_> = traces[..n].iter().map(|v| v.as_slice()).collect();
        let expected: Vec<_> = public[..n].iter().map(|v| v.as_slice()).collect();
        let mut entropy = [0; 32];
        dsig_field::rng::XofRng::from_os()
            .unwrap()
            .fill(&mut entropy);
        let proof = prove_solana_slab_batch_for_sbf(payload, &inputs, &expected, tier, &entropy);
        assert_eq!(proof.vk_digest, digest);
        let salt = [70 + n as u8; 32];
        let plan = |words: &[&[(u16, u64)]]| {
            zk_batch_packets_v1(
                &verifier,
                &writer.pubkey(),
                &vk,
                &salt,
                words,
                tier.tag(),
                &proof.proof_bytes,
                tail,
                1,
            )
        };
        assert!(plan(&expected[..n - 1]).is_none());
        if n == 2 {
            assert!(plan(&[expected[1], expected[0]]).is_none());
        }
        let stage = zk_stage_pda(&verifier, &writer.pubkey(), &salt);
        eprintln!("JoinSplit batch {n}");
        run_packets(
            &mut svm,
            &verifier,
            &writer,
            &vk,
            stage,
            plan(&expected).unwrap(),
            tier.tag(),
            proof.proof_bytes.len(),
            tail,
            90,
        );
        let account = svm.get_account(&stage).unwrap();
        assert_eq!(
            &account.data[STAGE_BATCH_COUNT..STAGE_BATCH_COUNT + 2],
            &(n as u16).to_le_bytes()
        );
        assert_eq!(
            &account.data[STAGE_STATEMENTS_ROOT..STAGE_STATEMENTS_ROOT + 32],
            &proof.statements_root
        );
        Cost::default().send(
            &mut svm,
            &writer,
            &[ix_zk_close_stage(&verifier, &writer.pubkey(), &stage)],
        );
    }
}
