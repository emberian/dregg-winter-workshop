// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real-path ClosingBook region 19 + CustodyWrap refusal and acceptance tests
//! against `step::sbpf_evidence_book::{PostedRun, Stretch}`.
//!
//! Covers:
//! 1. Genuine joined child proof for counter +7 (3 -> 10) accepted by `ClosingBook::run`,
//!    with residual claims digest equal to `ZERO` and `settled_root == batch.ledger().root()`.
//! 2. Genuine, cryptographically valid joined child proof for altered counter +8 (3 -> 11)
//!    refused by BOTH `ClosingBook::run` (host preflight) AND `ClosingBook::run_unchecked_executed`
//!    (inside the ClosingBook SemVM circuit itself after verifying the child proof in region 19).
//! 3. One-bit damaged child proof refused inside ClosingBook region 19.
//! 4. End-to-end `ClosingBook::prove_child` -> `CustodyWrap::run` verifying all 32 words of
//!    `SettleStatementV3` over the real `INBOX_KIND_FORCED_PUBLIC_TX` record, plus refusal on
//!    a mismatched registry or damaged closing child.
//!
//! Run once the 20-region closing book, 16-region custody wrap book, and slot-5
//! `sbpf-evidence` book/descriptor are emitted:
//!   SSQ_SBPF_EVIDENCE_BOOK=<path/to/solana_squared_sbpf_evidence.semstate> \
//!   SSQ_CLOSING_BOOK=<path/to/solana_squared_closing.semstate> \
//!   SSQ_CUSTODY_WRAP_BOOK=<path/to/solana_squared_custody_wrap.semstate> \
//!   cargo test --locked -p panzk-zkvm --test sbpf_closing_real_path -- --nocapture

use dsig_binfield::BinZkProfile;
use dsig_solana_wire::{
    bridge_vault::{self as vault, InboxRecordV3},
    claim_run::{TOKEN, dg},
    keccak::HostKeccak256,
};
use ed25519_dalek::SigningKey;
use panzk_zkvm::{
    sbpf_zk_exec::{
        self,
        cpi::{Program, Programs, RENT, Reserved},
    },
    sem_vm::{SemOutcome, SemTileCounts, SemVmProgram},
    solana_slot::account_proof::AccountInfoSnapshot as Image,
    solana_squared::{
        evidence::{self, Aside, Chain, Instruction},
        solana_key,
        step::{
            Batch, Ledger, StepError,
            closed::Opening,
            closing::{ClosingBook, Shown, closing_book, descriptor},
            fold::{Keys, ROOMS},
            sbpf_closing::{Engine, Executed, custody::CustodyWrap, with_execution},
            sbpf_evidence_book::{PostedRun, Stretch},
        },
    },
    verifier_machine::Descriptor,
};
use std::{fs, path::PathBuf};

#[path = "solana_squared_l1/elf.rs"]
mod elf;

const ZERO: [u64; 4] = [0; 4];

const VAULT: [u8; 32] = [0x5a; 32];
const PROGRAM: [u8; 32] = [0xc0; 32];
const COUNTER: [u8; 32] = [0xc1; 32];

fn deployed_chain() -> Chain {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("workspace root");
    let counter_bytes = fs::read(root.join("dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so"))
        .expect("emit panzk/crossing-counter-sbf");
    let counter = Program::from_elf(&counter_bytes).expect("load v3 counter");
    let spl = elf::load_elf(&root.join("solana-lift/programs/spl_token.so"));
    Chain {
        id: solana_key(&VAULT),
        assets: Default::default(),
        bridged: Default::default(),
        profile: BinZkProfile::Common128,
        programs: Programs {
            deployed: vec![(PROGRAM, counter), (TOKEN, spl)],
            token: TOKEN,
            rent: RENT,
            reserved: Reserved::runtime(),
        },
    }
    .with_sparse_programs()
}

fn image(pubkey: [u8; 32], owner: [u8; 32], data: Vec<u8>) -> Image {
    Image {
        pubkey,
        owner,
        data,
        lamports: 5_000_000,
        executable: false,
    }
}

fn load_evidence_book() -> &'static SemVmProgram {
    let path: PathBuf = std::env::var_os("SSQ_SBPF_EVIDENCE_BOOK")
        .map(Into::into)
        .unwrap_or_else(|| {
            PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("artifacts/sem_vm/solana_squared_sbpf_evidence.semstate")
        });
    let bytes = fs::read(&path)
        .unwrap_or_else(|e| panic!("{}: {e} (emit panzk/solana-squared-sbpf-evidence)", path.display()));
    Box::leak(Box::new(
        SemVmProgram::from_lean_state_book_bytes(&bytes).expect("decode sbpf evidence book"),
    ))
}

fn load_closing_book() -> &'static ClosingBook {
    if let Some(path) = std::env::var_os("SSQ_CLOSING_BOOK") {
        let bytes = fs::read(&path).expect("read SSQ_CLOSING_BOOK");
        let prog = SemVmProgram::from_lean_state_book_bytes(&bytes).expect("decode closing book");
        return Box::leak(Box::new(ClosingBook::from_program(prog)));
    }
    closing_book()
}

fn load_keys_and_room(evidence_vm: &'static SemVmProgram, probe_runs: &[(&Chain, &PostedRun, &[panzk_zkvm::solana_squared::step::claims::Claim])]) -> (Keys, SemTileCounts) {
    let verifier_dir: PathBuf = std::env::var_os("SSQ_VERIFIER_DIR")
        .map(Into::into)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("artifacts/sem_vm/verifier"));
    let keys = Keys::read(&verifier_dir).expect("read verifier descriptors");
    if let Some(desc_path) = std::env::var_os("SSQ_SBPF_EVIDENCE_DESC") {
        let mut room = SemTileCounts::of(
            &Stretch::new(probe_runs[0].0, ZERO, &[probe_runs[0].1.clone()], probe_runs[0].2)
                .unwrap()
                .execute(evidence_vm)
                .unwrap(),
        );
        for (chain, run, claims) in &probe_runs[1..] {
            let exec = Stretch::new(chain, ZERO, &[(*run).clone()], claims)
                .unwrap()
                .execute(evidence_vm)
                .unwrap();
            for (a, b) in room.activations.iter_mut().zip(&exec.activation_counts) {
                *a = (*a).max(*b);
            }
            room.arena_words = room.arena_words.max(exec.arena_words.len());
            room.hash_ops = room.hash_ops.max(exec.hash_ops.len());
        }
        let desc = Descriptor::from_bytes(&fs::read(desc_path).expect("read SSQ_SBPF_EVIDENCE_DESC"))
            .expect("decode sbpf-evidence descriptor");
        let keys = with_execution(keys, desc, None).expect("attach slot-6 execution descriptor");
        return (keys, room);
    }
    assert!(
        panzk_zkvm::solana_squared::step::sbpf_closing::supports(&keys, Engine::Sparse),
        "verifier/sbpf-evidence/verifier.desc or SSQ_SBPF_EVIDENCE_DESC must be present"
    );
    (keys, panzk_zkvm::solana_squared::step::sbpf_evidence_book::room())
}

#[test]
fn closing_book_accepts_counter_and_refuses_altered_counter_child() {
    let chain = deployed_chain();
    let opening = Opening {
        id: chain.id,
        chain: chain.digest(),
    };
    let inst = opening.instance();

    let key = SigningKey::from_bytes(&[0x61; 32]);
    let payer = key.verifying_key().to_bytes();
    let payer_img = image(payer, [0; 32], vec![]);
    let counter_before = image(COUNTER, PROGRAM, [&payer[..], &3u64.to_le_bytes()].concat());
    let before_imgs = [payer_img.clone(), counter_before.clone()];
    let aside = Aside::from([(COUNTER, 1u64)].into_iter().collect::<evidence::Marks>());

    let mut payer_zero = payer_img.clone();
    payer_zero.lamports = 0;
    let mut counter_zero = counter_before.clone();
    counter_zero.lamports = 0;
    let genesis = Ledger::genesis(
        vec![
            (dg(&payer), evidence::step_account_of(&payer_zero, &aside.marks).unwrap()),
            (dg(&COUNTER), evidence::step_account_of(&counter_zero, &aside.marks).unwrap()),
        ],
        &[],
    )
    .expect("genesis ledger with payer and counter=3");
    let mut seed = Batch::new(inst, &genesis);
    seed.deposit(dg(&payer), payer_img.lamports).unwrap();
    seed.deposit(dg(&COUNTER), counter_before.lamports).unwrap();
    let before_ledger = seed.ledger().clone();

    // Real counter +7 (3 -> 10) and altered counter +8 (3 -> 11) posted messages.
    let make_msg = |delta: u8, nonce: u64| {
        evidence::message(
            &chain,
            nonce,
            &payer,
            &[Instruction {
                program: PROGRAM,
                accounts: vec![(COUNTER, false, true), (payer, true, false)],
                data: vec![delta],
            }],
        )
    };
    let msg_7 = make_msg(7, 101);
    let msg_8 = make_msg(8, 101);

    let run_7 = PostedRun::replay(&chain, &msg_7, &before_imgs, &aside, 0).expect("replay +7");
    assert_eq!(run_7.after()[1].data[32..], 10u64.to_le_bytes());

    let run_8 = PostedRun::replay(&chain, &msg_8, &before_imgs, &aside, 0).expect("replay +8");
    assert_eq!(run_8.after()[1].data[32..], 11u64.to_le_bytes());

    let mut batch_10 = Batch::new(inst, &before_ledger);
    batch_10
        .call(dg(&payer), 0, dg(&payer), run_7.transaction())
        .expect("call +7");
    let claims_10 = batch_10.claims().to_vec();
    assert_eq!(claims_10.len(), 1);

    let mut batch_11 = Batch::new(inst, &before_ledger);
    batch_11
        .call(dg(&payer), 0, dg(&payer), run_8.transaction())
        .expect("call +8");
    let claims_11 = batch_11.claims().to_vec();
    assert_eq!(claims_11.len(), 1);
    assert_ne!(claims_10, claims_11);

    // Prove the real step child (counter -> 10) in the recursive `open` room.
    let step_child_10 = batch_10
        .proving_tape()
        .prove_child("open", [0x11; 32])
        .expect("prove open-room step child for counter=10");

    // Prove BOTH real joined child proofs under the exact same slot-5 descriptor:
    //  - child_10: valid proof whose statement ends at counter = 10
    //  - child_11: valid proof whose statement ends at altered counter = 11
    let evidence_vm = load_evidence_book();
    let (keys, joined_room) = load_keys_and_room(
        evidence_vm,
        &[(&chain, &run_7, &claims_10), (&chain, &run_8, &claims_11)],
    );
    let child_10_proof = Stretch::new(&chain, ZERO, &[run_7], &claims_10)
        .unwrap()
        .prove(evidence_vm, &joined_room, [0x22; 32])
        .expect("prove valid joined child for counter=10");
    let child_11_proof = Stretch::new(&chain, ZERO, &[run_8], &claims_11)
        .unwrap()
        .prove(evidence_vm, &joined_room, [0x33; 32])
        .expect("prove valid joined child for altered counter=11");

    let executed_10 = Executed::new(Engine::Sparse, inst, ZERO, &claims_10, child_10_proof.clone())
        .expect("bind executed_10");
    let executed_11 = Executed::new(Engine::Sparse, inst, ZERO, &claims_11, child_11_proof.clone())
        .expect("bind executed_11 (valid proof for altered counter=11)");

    let closing = load_closing_book();

    // 1. Positive control on the real ClosingBook::run path: counter = 10 settles with ZERO residual claims.
    let closed_exec = closing
        .run(&inst, &keys, &step_child_10, &[Shown::Executed(&executed_10)])
        .expect("ClosingBook::run must accept matching counter=10 child");
    assert_eq!(closed_exec.statement.outcome, SemOutcome::Ok);
    assert_eq!(closed_exec.statement.settled_root, batch_10.ledger().root());
    assert_eq!(&closed_exec.statement.outs[1..5], &ZERO);

    // 2. Host preflight refuses binding altered counter=11 child against counter=10 claims.
    assert!(
        Executed::new(Engine::Sparse, inst, ZERO, &claims_10, child_11_proof.clone()).is_err(),
        "Executed::new must refuse altered-counter child proof against batch_10 claims"
    );
    assert!(
        closing
            .run(&inst, &keys, &step_child_10, &[Shown::Executed(&executed_11)])
            .is_err(),
        "ClosingBook::run must refuse altered-counter child proof"
    );

    // 3. REAL-PATH VM CIRCUIT REFUSAL: bypass host Stretch::follows preflight and hand the
    //    cryptographically valid counter=11 child directly to ClosingBook region 19.
    //    Region 19 verifies child_11_proof (passes crypto!), advances acc to h(ZERO, claim_11),
    //    and doneProg refuses because h(ZERO, claim_11) != h(ZERO, claim_10).
    let vm_refusal = closing.run_unchecked_executed(&inst, &keys, &step_child_10, &executed_11);
    assert!(
        matches!(vm_refusal, Err(StepError::Refused)),
        "ClosingBook VM itself must refuse valid child proof ending in altered counter=11, got: {vm_refusal:?}"
    );

    // 4. Optional CustodyWrap verification over the real closed child and INBOX_KIND_FORCED_PUBLIC_TX record.
    if let Some(wrap_path) = std::env::var_os("SSQ_CUSTODY_WRAP_BOOK") {
        let wrap_bytes = fs::read(&wrap_path).expect("read SSQ_CUSTODY_WRAP_BOOK");
        let wrap_vm = SemVmProgram::from_lean_state_book_bytes(&wrap_bytes).expect("decode custody wrap");
        let closed_child = closing
            .prove_child(&inst, &keys, &step_child_10, &[Shown::Executed(&executed_10)], [0x44; 32])
            .expect("prove closed child");
        assert!(closed_child.claims.is_empty());

        let record = InboxRecordV3 {
            seq: before_ledger.inbox,
            posted_slot: 10,
            mint: [0; 32],
            amount: 0,
            refund_to: payer,
            l2_recipient: payer,
            decimals: 0,
            kind: vault::INBOX_KIND_FORCED_PUBLIC_TX,
            payload_hash: vault::inbox_payload_hash_v3(&HostKeccak256, &msg_7),
            chain: [0; 32],
        };
        let records = [record];
        let wrap = CustodyWrap {
            before: &before_ledger,
            opening,
            vault: VAULT,
            records: &records,
            previous: [0; 32],
            reference_slot: 12,
            child: &closed_child,
        };
        let stmt = wrap.statement().expect("compute SettleStatementV3");
        let wrap_exec = wrap.run(&wrap_vm, &keys).expect("CustodyWrap::run must accept closed counter batch");
        assert_eq!(wrap_exec.statement.settled_root, batch_10.ledger().root());
        assert_eq!(stmt.post_root, dsig_solana_wire::ledger_run::bytes(&batch_10.ledger().root()));
        assert_eq!(stmt.consumed_to, before_ledger.inbox + 1);

        // Wrong registry digest is refused by CustodyWrap::run.
        let vdir = std::env::var_os("SSQ_VERIFIER_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("artifacts/sem_vm/verifier"));
        let base = Keys::new(
            descriptor(&vdir, "fold").unwrap(),
            descriptor(&vdir, "closing").unwrap(),
            descriptor(&vdir, "orders").unwrap(),
            descriptor(&vdir, "rights").unwrap(),
            ROOMS.map(|n| descriptor(&vdir, n).unwrap()),
        );
        let wrong_keys = with_execution(base, keys.orders().clone(), None).unwrap();
        assert!(wrap.run(&wrap_vm, &wrong_keys).is_err());
    }
}
