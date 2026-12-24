// SPDX-License-Identifier: AGPL-3.0-or-later
//! Chain publication of `DRGPOOL5` discovery frames (`122`, `123`) and the append event, in the
//! in-process VM against the program image named by `DREGG_PROGRAM_SO`:
//!
//! 1. Every deposit logs `DRGLEAF1` with the leaf's index and commitment.
//! 2. A writer stages two `2,136 B` frames in legacy-sized writes. Publishing before the last
//!    chunk is refused (the staged bytes do not hash to the `memo_hash` in the buffer's seeds).
//!    Another signer cannot write into that buffer. After the last chunk, publishing logs exactly
//!    the frames and their hash and returns the buffer's rent to the writer.
//! 3. A reader with no ledger rebuilds the pool from these transactions' logs alone: the leaves
//!    from index 0 reach the program's root, and the published frames come back.

use std::path::PathBuf;

use dreggference_node::pool5_events::{assemble, pool5_events, read_pool_tx, PoolIx, PoolTx};
use dreggference_sdk::coreceipt_flash::{ix_deposit_pool5_note, ix_init_pool5};
use dreggference_sdk::pool5_memo::{ix_publish_pool5_frames, pool5_memo_pda};
use dreggference_sdk::pool_tab::build_zk_tx_v1;
use dreggference_sdk::{
    dregg_mint_address, ix_init_config, loader_program_address, program_data_address,
    token_2022_program_address,
};
use dreggference_wire::anon_pool::ZK_RECEIPT_TIER;
use dreggference_wire::coreceipt_flash::{DepositPool5NoteArgs, InitPool5Args};
use dreggference_wire::pool5::DrgPool5Note;
use dreggference_wire::pool5_memo::{WritePool5MemoArgs, MAX_WRITE_CHUNK, V1_WRITE_CHUNK};
use dreggference_wire::protocol::{
    DreggError, InitConfigArgs, DEFAULT_SLASH_BPS, DEFAULT_TREASURY_BPS, MIN_UNBOND_SLOTS,
};
use litesvm::types::{FailedTransactionMetadata, TransactionMetadata};
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

#[path = "support/mint22.rs"]
mod mint22;
use mint22::{create_token22_account, set_token22_mint};

const SOL: u64 = 1_000_000_000;

fn program_so() -> PathBuf {
    if let Some(p) = std::env::var_os("DREGG_PROGRAM_SO") {
        return PathBuf::from(p);
    }
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../dreggference-program/target/deploy/dreggference_program.so")
}

fn tx(svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair) -> Result<TransactionMetadata, FailedTransactionMetadata> {
    svm.expire_blockhash();
    let bh = svm.latest_blockhash();
    let tx = build_zk_tx_v1(ixs, &payer.pubkey(), &[payer], bh, Some(1_400_000)).unwrap();
    assert!(tx.message.serialize().len() + 64 * tx.signatures.len() <= 4096);
    svm.send_transaction(tx)
}

fn send(svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair) -> TransactionMetadata {
    tx(svm, ixs, payer).unwrap_or_else(|e| panic!("tx failed: {:?}\n{}", e.err, e.meta.logs.join("\n")))
}

fn refused(svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair, code: DreggError, label: &str) {
    let failed = tx(svm, ixs, payer).expect_err(label);
    let shown = format!("{:?}", failed.err);
    assert!(
        shown.contains(&format!("Custom({})", code as u32)),
        "[{label}] expected {code:?}, got {shown}\n{}",
        failed.meta.logs.join("\n")
    );
}

/// Size of a legacy transaction carrying `ix` with a compute-unit price, as the relay sends it.
fn legacy_len(ix: &Instruction, payer: &Address) -> usize {
    let price = solana_compute_budget_interface::ComputeBudgetInstruction::set_compute_unit_price(1);
    let msg = solana_message::Message::new(&[price, ix.clone()], Some(payer));
    1 + 64 * usize::from(msg.header.num_required_signatures) + msg.serialize().len()
}

#[test]
fn appends_log_their_leaves_and_published_frames_hash_to_their_memo() {
    let mut svm = LiteSVM::new();
    let program = Address::new_unique();
    svm.add_program_from_file(program, program_so()).unwrap();
    // The configuration takes no court that is not a program. This test never calls it: any program stands there.
    svm.add_program_from_file(Address::new_from_array([0xE8; 32]), program_so()).unwrap();

    let authority = Keypair::new();
    let depositor = Keypair::new();
    let writer = Keypair::new();
    let other = Keypair::new();
    for kp in [&authority, &depositor, &writer, &other] {
        svm.airdrop(&kp.pubkey(), 50 * SOL).unwrap();
    }
    let pdata = program_data_address(&program);
    let mut pdata_bytes = vec![0u8; 45];
    pdata_bytes[..4].copy_from_slice(&3u32.to_le_bytes());
    pdata_bytes[12] = 1;
    pdata_bytes[13..45].copy_from_slice(authority.pubkey().as_ref());
    svm.set_account(pdata, Account { lamports: 10_000_000, data: pdata_bytes, owner: loader_program_address(), executable: false, rent_epoch: 0 })
        .unwrap();
    let dregg_mint = dregg_mint_address();
    set_token22_mint(&mut svm, dregg_mint, 6);
    let treasury = Address::new_unique();
    svm.airdrop(&treasury, SOL).unwrap();
    send(
        &mut svm,
        &[ix_init_config(&program, &authority.pubkey(), &InitConfigArgs {
            col_dispute_program_id: [0xE8; 32],
            dregg_mint: dregg_mint.to_bytes(),
            builder_treasury: treasury.to_bytes(),
            treasury_bps: DEFAULT_TREASURY_BPS,
            slash_bps: DEFAULT_SLASH_BPS,
            unbond_slots: MIN_UNBOND_SLOTS,
            challenge_window_slots: 16,
            max_bond_cap: 100 * SOL,
            min_operator_bond: SOL,
            dregg_decimals: 6,
        })],
        &authority,
    );
    let pool_id = [0x61; 32];
    send(
        &mut svm,
        &[ix_init_pool5(&program, &authority.pubkey(), &InitPool5Args {
            pool_id,
            cluster_genesis: [0x62; 32],
            verifier_program: [0xE8; 32],
            spend_vk_digest: [0x71; 32],
            coreceipt_fill_vk_digest: [0x72; 32],
            payword_vk_digest: [0x73; 32],
            joinsplit_vk_digest: [0x74; 32],
            association_vk_digest: [0x75; 32],
            depth: 2,
            min_security_tier: ZK_RECEIPT_TIER,
        })],
        &authority,
    );

    // 1. Each deposit logs its leaf at its index.
    let mint = Address::new_unique();
    set_token22_mint(&mut svm, mint, 6);
    let depositor_tok = create_token22_account(&mut svm, mint, depositor.pubkey(), 1_000);
    let tok_prog = token_2022_program_address();
    // Every successful transaction, as a reader of the pool's history receives it.
    let mut history = Vec::new();
    let record = |history: &mut Vec<PoolTx>, ixs: &[Instruction], meta: &TransactionMetadata| {
        history.push(PoolTx {
            signature: meta.signature.to_string(),
            instructions: ixs.iter().map(|i| PoolIx {
                program: i.program_id,
                accounts: i.accounts.iter().map(|a| a.pubkey).collect(),
                data: i.data.clone(),
            }).collect(),
            logs: meta.logs.clone(),
        });
    };
    for (index, salt) in [(0u32, [1u8; 24]), (1, [2; 24])] {
        let note = DrgPool5Note::standard(mint.to_bytes(), 10, [0x44; 32], salt);
        let deposit = [ix_deposit_pool5_note(&program, &depositor.pubkey(), &pool_id,
            &DepositPool5NoteArgs { note, decimals: 6 }, Some((&depositor_tok, &tok_prog)))];
        let meta = send(&mut svm, &deposit, &depositor);
        record(&mut history, &deposit, &meta);
        let events = pool5_events(&meta.logs, &program).unwrap();
        assert_eq!(events.leaves, vec![(index, note.commitment())]);
        assert!(events.memos.is_empty());
    }

    // 2. Stage, refuse an incomplete or foreign write, publish.
    let frame0: Vec<u8> = (0..2136u32).map(|i| (i * 7) as u8).collect();
    let frame1: Vec<u8> = (0..2136u32).map(|i| (i * 13 + 1) as u8).collect();
    let frames: [&[u8]; 2] = [&frame0, &frame1];
    // Legacy-sized writes fit a 1,232 B transaction; the relay sends the v1-sized ones.
    let (legacy, _, _) = ix_publish_pool5_frames(&program, &writer.pubkey(), &pool_id, &frames, MAX_WRITE_CHUNK);
    for write in &legacy {
        assert!(legacy_len(write, &writer.pubkey()) <= 1232, "a write fits a legacy transaction");
    }
    let (writes, publish, memo_hash) = ix_publish_pool5_frames(&program, &writer.pubkey(), &pool_id, &frames, V1_WRITE_CHUNK);
    let buffer = pool5_memo_pda(&program, &pool_id, &writer.pubkey(), &memo_hash).0;
    assert_eq!(writes.len(), 2);
    let before = svm.get_account(&writer.pubkey()).unwrap().lamports;
    let (last, first) = writes.split_last().unwrap();
    for write in first {
        send(&mut svm, std::slice::from_ref(write), &writer);
    }
    refused(&mut svm, std::slice::from_ref(&publish), &writer, DreggError::Pool5Invalid, "publish before the last chunk");

    let mut foreign = last.clone();
    foreign.accounts[0] = AccountMeta::new(other.pubkey(), true);
    refused(&mut svm, &[foreign], &other, DreggError::InvalidPda, "another signer writes the buffer");

    let args = WritePool5MemoArgs::decode(&last.data[1..]).unwrap();
    let mut past = last.clone();
    past.data = WritePool5MemoArgs { offset: args.content_len - 1, chunk: &[0, 0], ..args }.encode();
    refused(&mut svm, &[past], &writer, DreggError::InvalidInstruction, "a chunk past the content");

    send(&mut svm, std::slice::from_ref(last), &writer);
    let meta = send(&mut svm, std::slice::from_ref(&publish), &writer);
    record(&mut history, std::slice::from_ref(&publish), &meta);
    let events = pool5_events(&meta.logs, &program).unwrap();
    assert_eq!(events.memos, vec![(memo_hash, vec![frame0.clone(), frame1.clone()])]);
    assert!(events.leaves.is_empty());
    assert!(svm.get_account(&buffer).is_none_or(|a| a.lamports == 0), "the buffer is closed");
    let after = svm.get_account(&writer.pubkey()).unwrap().lamports;
    assert!(before - after < 100_000, "the buffer's rent returns to the writer; only fees remain");

    // 3. Rebuild from the logs alone, starting from an empty ledger.
    let none = |_: &Address, _: &[u8; 32]| -> Result<Option<Vec<Vec<u8>>>, String> { Ok(None) };
    let read: Vec<_> = history.iter().map(|t| read_pool_tx(t, &program).unwrap()).collect();
    let rebuilt = assemble(&read, 0, &none).unwrap();
    let mut tree = dreggference_wire::pool5::SparsePool5Tree::new(2).unwrap();
    for cm in &rebuilt.leaves {
        tree.insert(*cm).unwrap();
    }
    let (pool5, _) = dreggference_sdk::coreceipt_flash::pool5_pda(&program, &pool_id);
    let account = svm.get_account(&pool5).unwrap();
    let on_chain = dreggference_wire::pool5::Pool5State::load(account.data.as_slice()).unwrap();
    assert_eq!(rebuilt.leaves.len(), on_chain.next_leaf_index() as usize);
    assert_eq!(tree.root(), on_chain.current_root(), "the logs alone give the program's root");
    assert!(rebuilt.pairs.is_empty() && rebuilt.deliveries.is_empty(), "no spend placed the pair");
}
