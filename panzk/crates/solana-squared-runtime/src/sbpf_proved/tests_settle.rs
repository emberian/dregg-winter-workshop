// SPDX-License-Identifier: AGPL-3.0-or-later
//! One forced message that adds 7 to a counter, from `OP_ENQUEUE` to `OP_SETTLE` in LiteSVM: the run, the batch, the evidence
//! book's proof of the run, the closing book, the custody span book and its last proof, which `last_proof_span.so` checks.
//! A proof of a run that adds 8 is refused by the closing book, the last proof with one word of its statement changed by
//! `last_proof_span.so`, and a receipt for another state, chain or count of the queue by `vault_node.so`.
//!
//! `solana-squared-node/tests/emberdancer_proved_counter_vault_settle.rs` does this for a block that emberdancer ran.

use super::load;
use crate::cli::{KeygenOptions, bootstrap_l1_with_verifier, generate_cluster_configs};
use crate::config::L1ExecutionKind;
use crate::l1::{
    CustodySpanProver, InMemoryLiteSvmL1,
    clean::{self, Kind},
};
use crate::vault_program;
use dsig_binfield::BinZkProfile;
use dsig_solana_wire::{
    bridge_vault as vault,
    claim_run::{TOKEN, dg},
    keccak::HostKeccak256,
    ledger_run,
};
use panzk_zkvm::{
    sbpf_zk_exec::cpi::{Programs, RENT, Reserved},
    sem_vm::{SemTileCounts, SemVmProgram},
    solana_slot::account_proof::AccountInfoSnapshot as Image,
    solana_squared::{
        evidence::{self, Aside, Chain, Instruction},
        solana_key,
        step::{
            Batch, Ledger, StepError,
            closed::{Opening, custody_span::CustodySpan},
            closing::{ClosingBook, Shown, closing_book},
            fold::Keys,
            sbpf_closing::{Engine, Executed, with_execution},
            sbpf_evidence_book::{self, PostedRun, Stretch},
        },
    },
    verifier_machine::Descriptor,
};
use solana_address::Address as Pubkey;
use solana_instruction::{AccountMeta, Instruction as SolInstruction};
use solana_keypair::Keypair;
use solana_signer::Signer as _;
use std::{fs, path::{Path, PathBuf}};

const ZERO: [u64; 4] = [0; 4];

const PROGRAM: [u8; 32] = [0xc0; 32];
const COUNTER: [u8; 32] = [0xc1; 32];
const HEAVY_UNITS: u32 = 1_400_000;

fn image(pubkey: [u8; 32], owner: [u8; 32], data: Vec<u8>) -> Image {
    Image {
        pubkey,
        owner,
        data,
        lamports: 5_000_000,
        executable: false,
    }
}

/// Bypass client preflight and invoke `vault_node.so` `OP_SETTLE` directly in LiteSVM,
/// asserting that the vault program refuses with `Custom(check + 1)` and leaves state untouched.
fn assert_vault_refuses_settle(
    l: &InMemoryLiteSvmL1,
    payer: &Keypair,
    receipt_at: [u8; 32],
    inbox_0: [u8; 32],
    check: u32,
) {
    let v = l.vault_address;
    let prog = Pubkey::new_from_array(l.program_id);
    let out = Pubkey::find_program_address(&[vault::OUTBOX_V3_SEED, &v, &0u64.to_le_bytes()], &prog).0;
    let accounts = vault::settle_v3_accounts(
        payer.pubkey().to_bytes(),
        v,
        receipt_at,
        out.to_bytes(),
        [0; 32],
        inbox_0,
        v,
    )
    .map(|m| AccountMeta {
        pubkey: m.pubkey.into(),
        is_signer: m.is_signer,
        is_writable: m.is_writable,
    });
    let ix = SolInstruction {
        program_id: prog,
        accounts: accounts.into(),
        data: vault::encode_settle_v3(None),
    };
    let before = l.account(&Pubkey::new_from_array(v)).unwrap().unwrap().data;
    let err = l.send(&[ix], &[payer], HEAVY_UNITS).unwrap_err();
    assert!(
        err.contains(&format!("Custom({})", check + 1)),
        "expected vault refusal check {check} (Custom({})), got: {err}",
        check + 1
    );
    assert_eq!(
        l.account(&Pubkey::new_from_array(v)).unwrap().unwrap().data,
        before,
        "refused OP_SETTLE must not mutate vault"
    );
}

#[test]
#[ignore = "a last proof of 2^19: 40 GB"]
fn a_forced_run_of_the_counter_settles_by_its_last_proof() {
    let dir = tempfile::tempdir().unwrap();
    let mut made = generate_cluster_configs(&KeygenOptions {
        pool: false,
        custody: true,
        execution: L1ExecutionKind::in_room(format!("small:{}", hex::encode([7; 32]))),
        max_rounds: 1,
        max_seqs: 2,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();

    // Load the payer keypair that will both pay for OP_ENQUEUE and sign the posted counter message.
    let payer_kp = crate::config::load_solana_keypair(made.keys_dir.join("payer.key")).unwrap();
    let payer = payer_kp.pubkey().to_bytes();

    // Initialize genesis Ledger holding payer and arrived COUNTER (value = 3), both at 0 lamports
    // (Ledger::genesis requires 0 initial lamports; both are funded via OP_ENQUEUE below).
    let payer_img = image(payer, [0; 32], vec![]);
    let counter_before = image(COUNTER, PROGRAM, [&payer[..], &3u64.to_le_bytes()].concat());
    let mut payer_zero = payer_img.clone();
    payer_zero.lamports = 0;
    let mut counter_zero = counter_before.clone();
    counter_zero.lamports = 0;
    let before_imgs = [payer_img.clone(), counter_before.clone()];
    let aside = Aside::from([(COUNTER, 1u64)].into_iter().collect::<evidence::Marks>());
    let before_ledger = Ledger::genesis(
        vec![
            (dg(&payer), evidence::step_account_of(&payer_zero, &aside.marks).unwrap()),
            (dg(&COUNTER), evidence::step_account_of(&counter_zero, &aside.marks).unwrap()),
        ],
        &[],
    )
    .expect("genesis ledger with payer and counter=3");

    let m = &mut made.manifest;
    m.genesis_ledger_hex = hex::encode(before_ledger.to_snapshot_bytes());
    let p = m.custody.as_mut().unwrap();
    let artifacts = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/dsig-lastproof/artifacts");
    let sem_vm = Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm");
    let prover = CustodySpanProver::read(&sem_vm, &artifacts, p.decider).expect("scripts/emit-all solift/last-proof-custody-span");
    (p.batch_circuit, p.escape_circuit) = (prover.last.circuit_name(), [0xE3; 32]);
    p.allow_forced_public_tx = true;
    let (decider, circuit) = (p.decider, p.batch_circuit);

    let verifier = fs::read(artifacts.join("last_proof_span.so")).expect("scripts/emit-all solift/last-proof-custody-span");
    let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(&verifier))
        .expect("open the vault beside last_proof_span.so in LiteSVM");
    let vault_addr = l.vault_address;
    assert_eq!(l.head().unwrap().state, ledger_run::bytes(&before_ledger.root()));

    // Build sparse program chain anchored to this live LiteSVM vault address.
    let counter_elf = fs::read(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so"
    ))
    .expect("emit panzk/crossing-counter-sbf");
    let spl_elf = include_bytes!("../../../../../solana-lift/programs/spl_token.so");
    let chain = Chain {
        id: solana_key(&vault_addr),
        assets: Default::default(),
        bridged: Default::default(),
        profile: BinZkProfile::Common128,
        programs: Programs {
            deployed: vec![
                (PROGRAM, load(&counter_elf).expect("load v3 counter")),
                (TOKEN, load(spl_elf).expect("load v0 spl_token")),
            ],
            token: TOKEN,
            rent: RENT,
            reserved: Reserved::runtime(),
        },
    }
    .with_sparse_programs();
    let opening = Opening {
        id: chain.id,
        chain: chain.digest(),
    };
    let inst = opening.instance();

    // Canonical legacy messages for counter +7 (3 -> 10) and altered counter +8 (3 -> 11).
    let make_msg = |delta: u8| {
        evidence::message(
            &chain,
            1,
            &payer,
            &[Instruction {
                program: PROGRAM,
                accounts: vec![(COUNTER, false, true), (payer, true, false)],
                data: vec![delta],
            }],
        )
    };
    let msg_7 = make_msg(7);
    let msg_8 = make_msg(8);

    // 1. Live OP_ENQUEUE in LiteSVM:
    //    seq=0: Kind::Deposit funding COUNTER (5M lamports so Solana SVM retains its 40-byte account data),
    //    seq=1: Kind::Public funding payer (5M lamports) and posting counter +7 (Clean.lean one-signer rule).
    let dep_cu = l
        .enqueue(Kind::Deposit, COUNTER, counter_before.lamports, None, &[], None)
        .expect("OP_ENQUEUE deposit counter");
    assert!(dep_cu > 0);
    let dep_rec = l.inbox_record(0).expect("read live InboxRecordV3 seq=0");
    assert_eq!(dep_rec.seq, 0);
    assert_eq!(dep_rec.kind, Kind::Deposit);
    let dep_wire_rec = vault::InboxRecordV3 {
        seq: dep_rec.seq,
        posted_slot: dep_rec.posted_slot,
        mint: dep_rec.mint,
        amount: dep_rec.amount,
        refund_to: dep_rec.refund,
        l2_recipient: dep_rec.recipient,
        decimals: dep_rec.decimals,
        kind: vault::INBOX_KIND_DEPOSIT,
        payload_hash: vault::inbox_payload_hash_v3(&HostKeccak256, &dep_rec.payload),
        chain: dep_rec.chain,
    };

    let enqueue_cu = l
        .enqueue(Kind::Public, payer, payer_img.lamports, None, &msg_7, None)
        .expect("OP_ENQUEUE counter +7");
    assert!(enqueue_cu > 0);
    let live_rec = l.inbox_record(1).expect("read live InboxRecordV3 seq=1");
    assert_eq!(live_rec.seq, 1);
    assert_eq!(live_rec.kind, Kind::Public);
    assert_eq!(live_rec.recipient, payer);
    assert_eq!(live_rec.payload, msg_7);
    let wire_rec = vault::InboxRecordV3 {
        seq: live_rec.seq,
        posted_slot: live_rec.posted_slot,
        mint: live_rec.mint,
        amount: live_rec.amount,
        refund_to: live_rec.refund,
        l2_recipient: live_rec.recipient,
        decimals: live_rec.decimals,
        kind: vault::INBOX_KIND_FORCED_PUBLIC_TX,
        payload_hash: vault::inbox_payload_hash_v3(&HostKeccak256, &live_rec.payload),
        chain: live_rec.chain,
    };

    // 2. Real off-chain execution, step child, joined slot-5 child, the closing book on both.
    let run_7 = PostedRun::replay(&chain, &msg_7, &before_imgs, &aside, 0).expect("replay +7");
    let run_8 = PostedRun::replay(&chain, &msg_8, &before_imgs, &aside, 0).expect("replay +8");
    assert_eq!(run_7.after()[1].data[32..], 10u64.to_le_bytes());
    assert_eq!(run_8.after()[1].data[32..], 11u64.to_le_bytes());

    let mut batch_10 = Batch::new(inst, &before_ledger);
    batch_10
        .deposit_back(dg(&COUNTER), counter_before.lamports, dg(&payer))
        .expect("batch_10.deposit_back");
    batch_10
        .call(dg(&payer), payer_img.lamports, dg(&payer), run_7.transaction())
        .expect("batch_10.call");
    let claims_10 = batch_10.claims().to_vec();

    let mut batch_11 = Batch::new(inst, &before_ledger);
    batch_11
        .deposit_back(dg(&COUNTER), counter_before.lamports, dg(&payer))
        .expect("batch_11.deposit_back");
    batch_11
        .call(dg(&payer), payer_img.lamports, dg(&payer), run_8.transaction())
        .expect("batch_11.call");
    let claims_11 = batch_11.claims().to_vec();

    let step_child_10 = batch_10.proving_tape().prove_child("open", [0x11; 32]).unwrap();

    let evidence_path: PathBuf = std::env::var_os("SSQ_SBPF_EVIDENCE_BOOK")
        .map(Into::into)
        .unwrap_or_else(|| {
            PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("../panzk-zkvm/artifacts/sem_vm/solana_squared_sbpf_evidence.semstate")
        });
    let evidence_vm: &'static SemVmProgram = Box::leak(Box::new(
        SemVmProgram::from_lean_state_book_bytes(
            &fs::read(&evidence_path).expect("read solana_squared_sbpf_evidence.semstate"),
        )
        .unwrap(),
    ));
    let verifier_dir: PathBuf = std::env::var_os("SSQ_VERIFIER_DIR")
        .map(Into::into)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm/verifier"));
    let mut keys = Keys::read(&verifier_dir).expect("read verifier keys");
    let joined_room = if let Some(desc_path) = std::env::var_os("SSQ_SBPF_EVIDENCE_DESC") {
        let desc = Descriptor::from_bytes(&fs::read(desc_path).unwrap()).unwrap();
        keys = with_execution(keys, desc, None).unwrap();
        let mut r = SemTileCounts::of(
            &Stretch::new(&chain, &before_ledger, ZERO, &[run_7.clone()], &claims_10).unwrap().execute(evidence_vm).unwrap(),
        );
        let exec_11 = Stretch::new(&chain, &before_ledger, ZERO, &[run_8.clone()], &claims_11).unwrap().execute(evidence_vm).unwrap();
        for (a, b) in r.activations.iter_mut().zip(&exec_11.activation_counts) {
            *a = (*a).max(*b);
        }
        r.arena_words = r.arena_words.max(exec_11.arena_words.len());
        r.hash_ops = r.hash_ops.max(exec_11.hash_ops.len());
        r
    } else {
        sbpf_evidence_book::room()
    };

    let child_10 = Stretch::new(&chain, &before_ledger, ZERO, &[run_7], &claims_10).unwrap().prove(evidence_vm, &joined_room, [0x22; 32]).unwrap();
    let child_11 = Stretch::new(&chain, &before_ledger, ZERO, &[run_8], &claims_11).unwrap().prove(evidence_vm, &joined_room, [0x33; 32]).unwrap();
    let executed_10 = Executed::new(Engine::Sparse, inst, ZERO, &claims_10, child_10).unwrap();
    let executed_11 = Executed::new(Engine::Sparse, inst, ZERO, &claims_11, child_11).unwrap();

    let closing: &'static ClosingBook = if let Some(path) = std::env::var_os("SSQ_CLOSING_BOOK") {
        Box::leak(Box::new(ClosingBook::from_program(
            SemVmProgram::from_lean_state_book_bytes(&fs::read(path).unwrap()).unwrap(),
        )))
    } else {
        closing_book()
    };

    // Real-path ClosingBook.run refusal on altered counter=11 child.
    assert!(closing.run(&inst, &keys, &step_child_10, &[Shown::Executed(&executed_11)]).is_err());
    assert!(matches!(
        closing.run_unchecked_executed(&inst, &keys, &step_child_10, &executed_11),
        Err(StepError::Refused)
    ));

    // Prove closed child for counter=10 (zero residual claims).
    let closed_child = closing
        .prove_child(&inst, &keys, &step_child_10, &[Shown::Executed(&executed_10)], [0x44; 32])
        .unwrap();
    assert!(closed_child.claims.is_empty());

    // No committee signs, so the vault waits for its force window.
    let head_before = l.head().unwrap();
    l.warp_slots(head_before.force + 1).unwrap();
    let ref_slot = l.head().unwrap().slot;
    let records = vec![dep_wire_rec, wire_rec];
    let span = CustodySpan::new(closed_child, vault_addr, opening, &before_ledger, records, [0; 32], ref_slot).expect("a closed batch is a span");
    let stmt = span.statement();
    assert_eq!(stmt.consumed_inbox_chain, live_rec.chain);
    assert_eq!(stmt.consumed_to, 2);
    assert_eq!(stmt.post_root, ledger_run::bytes(&batch_10.ledger().root()));
    let frame = clean::Frame { batch: 0, statement: stmt, rotation: None };
    let proof = l.prove_custody_span(&frame, &span, prover.book, &prover.keys, &prover.last, [0x66; 32]).expect("the last proof");

    // The state after a run that adds 8, under the proof of one that adds 7.
    let mut altered = proof.bytes.clone();
    altered[64..96].copy_from_slice(&ledger_run::bytes(&batch_11.ledger().root()));
    let err = l.verify_batch_with(&altered, proof.state, (proof.program, proof.circuit)).unwrap_err();
    assert!(err.contains("verifier phase"), "{err}");
    assert_eq!(l.head().unwrap().state, ledger_run::bytes(&before_ledger.root()));

    // Receipts laid where the verifier's would be, as no proof makes them: what the vault itself compares.
    let inbox_last = Pubkey::find_program_address(
        &[vault::INBOX_V3_SEED, &vault_addr, &1u64.to_le_bytes()],
        &Pubkey::new_from_array(l.program_id),
    )
    .0
    .to_bytes();
    let mutations: [(&str, fn(&mut vault::SettleStatementV3), u32); 4] = [
        ("the vault", |s| s.instance_id[0] ^= 1, 309),
        ("the state before", |s| s.pre_root[0] ^= 1, 311),
        ("the queue's chain", |s| s.consumed_inbox_chain[0] ^= 1, 321),
        ("the queue's count", |s| s.consumed_to += 1, 315),
    ];
    for (i, (label, mutate, check)) in mutations.into_iter().enumerate() {
        let mut bad = stmt;
        mutate(&mut bad);
        let at = [0x90 + i as u8; 32];
        l.rpc.put(&at, &decider, bad.to_verified_receipt(&circuit, &[1; 32], &[2; 32], &payer).to_vec()).unwrap();
        assert_vault_refuses_settle(&l, &payer_kp, at, inbox_last, check);
        let h = l.head().unwrap();
        assert_eq!((h.batch, h.consumed, h.state), (0, 0, ledger_run::bytes(&before_ledger.root())), "{label}");
    }

    l.settle_custody_span(&frame, &proof).expect("the run that adds 7 settles");
    let settled = l.head().unwrap();
    assert_eq!((settled.batch, settled.consumed, settled.state), (1, 2, ledger_run::bytes(&batch_10.ledger().root())));
}
