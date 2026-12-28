// SPDX-License-Identifier: AGPL-3.0-or-later
//! Region 20 of the closing book and the custody span book on runs of the counter, against
//! `step::sbpf_evidence_book::{PostedRun, Stretch}`.
//!
//! 1. A proof of the run 3 -> 10 closes the batch that says so: no claim is left and the root is the batch's.
//! 2. A proof as good, of the run 3 -> 11, does not: not in our own checks before the run, and not in the book.
//! 3. The span book takes the closed proof with the record of the forced message, states the 32 words of `SettleStatementV3`,
//!    and does not run under another registry of keys.
//!
//! `cargo test --locked -p panzk-zkvm --test sbpf_closing_real_path -- --nocapture`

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
            self, Batch, Ledger, StepError,
            closed::{Opening, custody_span::{CustodySpan, CustodySpanBook, custody_span_room}},
            closing::{ClosingBook, Shown, closing_book, descriptor},
            fold::{Child, Keys, ROOMS, fold_book},
            sbpf_closing::{Engine, Executed, mixed::{Evidence, close_runs}, with_execution},
            sbpf_evidence_book::{PostedRun, ProgramEntry, Stretch},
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

fn load_keys_and_room(evidence_vm: &'static SemVmProgram, first: &Ledger, probe_runs: &[(&Chain, &PostedRun, &[panzk_zkvm::solana_squared::step::claims::Claim])]) -> (Keys, SemTileCounts) {
    let verifier_dir: PathBuf = std::env::var_os("SSQ_VERIFIER_DIR")
        .map(Into::into)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("artifacts/sem_vm/verifier"));
    let keys = Keys::read(&verifier_dir).expect("read verifier descriptors");
    if let Some(desc_path) = std::env::var_os("SSQ_SBPF_EVIDENCE_DESC") {
        let mut room = SemTileCounts::of(
            &Stretch::new(probe_runs[0].0, first, ZERO, &[probe_runs[0].1.clone()], probe_runs[0].2)
                .unwrap()
                .execute(evidence_vm)
                .unwrap(),
        );
        for (chain, run, claims) in &probe_runs[1..] {
            let exec = Stretch::new(chain, first, ZERO, &[(*run).clone()], claims)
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

/// A program that somebody deployed in one batch is called in the next, and the closing takes the proof of its run: alone, and over a fold that begins with the call. It takes no proof that
/// looked for the program in another state than the one that the closed proof begins with, though the program is there too.
#[test]
fn closing_takes_a_deployed_program_from_the_state_it_begins_with() {
    use dsig_solana_wire::{deployed, ledger_run::bytes};
    let base = deployed_chain();
    let program = base.programs.deployed[0].1.clone().deployed_here();
    let name = step::short(&ProgramEntry::of(&program).digest(&[0; 32]));
    let home = deployed::home(&name, 0);
    let at = bytes(&home);
    let chain = base.with_deployed([(at, program)].into_iter());
    let inst = Opening { id: chain.id, chain: chain.digest() }.instance();
    let payer = SigningKey::from_bytes(&[0x61; 32]).verifying_key().to_bytes();
    let before = [image(payer, [0; 32], vec![]), image(COUNTER, at, [&payer[..], &3u64.to_le_bytes()].concat())];

    let there = before.iter().map(|a| (dg(&a.pubkey), evidence::step_account(&Image { lamports: 0, ..a.clone() }).unwrap())).collect();
    let mut seed = Batch::new(inst, &Ledger::genesis(there, &[deployed::vk()]).unwrap());
    for a in &before {
        seed.deposit(dg(&a.pubkey), a.lamports).unwrap();
    }
    let mut deploys = Batch::new(inst, seed.ledger());
    assert_eq!(deploys.create(deployed::vk(), None, name, 0).unwrap(), home);
    let ledger = deploys.ledger().clone();

    let add = Instruction { program: at, accounts: vec![(COUNTER, false, true), (payer, true, false)], data: vec![7] };
    let message = evidence::message(&chain, 101, &payer, &[add]);
    let run = PostedRun::reexecute(&chain, &message, &before, &Aside::default()).unwrap();
    assert_eq!(run.after()[1].data[32..], 10u64.to_le_bytes());
    let mut calls = Batch::new(inst, &ledger);
    calls.call(dg(&payer), 0, dg(&payer), run.transaction()).unwrap();
    let claims = calls.claims().to_vec();

    let vm = load_evidence_book();
    let (keys, room) = load_keys_and_room(vm, &ledger, &[(&chain, &run, &claims)]);
    let closing = load_closing_book();
    let child = calls.proving_tape().prove_child("open", [0x54; 32]).unwrap();
    let close = |first: &Ledger| close_runs(&keys, &Evidence { chain: &chain, first, program: vm, room: &room }, &inst, &claims, child.clone(), &[(0, run.clone())], || [0x51; 32]);
    let (closed, left) = close(&ledger).expect("the deployed program's run closes its batch");
    assert_eq!((closed.statement().pre_root, closed.statement().settled_root), (ledger.root(), calls.ledger().root()));
    assert!(closed.claims.is_empty() && left.is_empty());
    // The ledger before the deployment has no such program.
    assert!(matches!(close(seed.ledger()), Err(StepError::Shape("a program that was not deployed when the batch began"))));

    // The same program in a state with one lamport more: a valid proof, of another root.
    let mut richer = Batch::new(inst, &ledger);
    richer.deposit(home, 1).unwrap();
    let prove = |l: &Ledger, seed| {
        let proof = Stretch::new(&chain, l, ZERO, &[run.clone()], &claims).unwrap().prove(vm, &room, [seed; 32]).unwrap();
        Executed::new(Engine::Sparse, inst, ZERO, &claims, proof).unwrap()
    };
    let here = prove(&ledger, 0x52);
    let elsewhere = prove(richer.ledger(), 0x53);
    assert!(closing.run_unchecked_executed(&inst, &keys, &child, &here).is_ok());
    assert!(matches!(closing.run_unchecked_executed(&inst, &keys, &child, &elsewhere), Err(StepError::Refused)));
    assert!(closing.run(&inst, &keys, &child, &[Shown::Executed(&elsewhere)]).is_err());

    // Of a fold the first root is its first batch's.
    let mut later = Batch::new(inst, calls.ledger());
    later.tick();
    let deployment = deploys.proving_tape().prove_child("open", [0x55; 32]).unwrap();
    let later = later.proving_tape().prove_child("open", [0x56; 32]).unwrap();
    let fold = |a: &Child, b: &Child, seed| fold_book().prove_child(&inst, &keys, &[a, b], [seed; 32]).unwrap();
    assert!(closing.run(&inst, &keys, &fold(&child, &later, 0x57), &[Shown::Executed(&here)]).is_ok());
    let from_before = fold(&deployment, &child, 0x58);
    assert!(matches!(closing.run_unchecked_executed(&inst, &keys, &from_before, &here), Err(StepError::Refused)));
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
        &before_ledger,
        &[(&chain, &run_7, &claims_10), (&chain, &run_8, &claims_11)],
    );
    let child_10_proof = Stretch::new(&chain, &before_ledger, ZERO, &[run_7], &claims_10)
        .unwrap()
        .prove(evidence_vm, &joined_room, [0x22; 32])
        .expect("prove valid joined child for counter=10");
    let child_11_proof = Stretch::new(&chain, &before_ledger, ZERO, &[run_8], &claims_11)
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

    // 4. The span book on the closed proof and the record of the forced message.
    let closed_child = closing
        .prove_child(&inst, &keys, &step_child_10, &[Shown::Executed(&executed_10)], [0x44; 32])
        .expect("prove closed child");
    assert!(closed_child.claims.is_empty());
    let mut record = InboxRecordV3 {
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
    let link = |r: &InboxRecordV3| {
        vault::inbox_chain_link_v3(
            &HostKeccak256, &[0; 32], r.seq, r.posted_slot, &r.mint, r.amount, &r.refund_to, &r.l2_recipient, r.kind, r.decimals, &r.payload_hash,
        )
    };
    record.chain = link(&record);
    let sem_vm = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("artifacts/sem_vm");
    let span_book = CustodySpanBook::read(&sem_vm, &keys).expect("scripts/emit-all panzk/solana-squared-custody-span");
    let span_of = |r: InboxRecordV3| CustodySpan::new(closed_child.clone(), VAULT, opening, &before_ledger, vec![r], [0; 32], 12);
    let span = span_of(record).expect("a closed batch is a span");
    let stmt = span.statement();
    let run = span_book.run(&keys, &span).expect("the span book takes a batch closed by region 20");
    assert!(SemTileCounts::of(&run).fits(&custody_span_room()));
    assert_eq!(run.statement.settled_root, batch_10.ledger().root());
    assert_eq!(stmt.post_root, dsig_solana_wire::ledger_run::bytes(&batch_10.ledger().root()));
    assert_eq!(stmt.consumed_to, before_ledger.inbox + 1);
    let mut other = record;
    other.payload_hash = vault::inbox_payload_hash_v3(&HostKeccak256, &msg_8);
    other.chain = link(&other);
    assert!(span_of(other).is_err(), "the record of another message");

    // Another registry of keys is refused before the run, and by the book, which has its registry's digest in it.
    let vdir = sem_vm.join("verifier");
    let base = Keys::new(
        descriptor(&vdir, "fold").unwrap(),
        descriptor(&vdir, "closing").unwrap(),
        descriptor(&vdir, "orders").unwrap(),
        descriptor(&vdir, "rights").unwrap(),
        ROOMS.map(|n| descriptor(&vdir, n).unwrap()),
    );
    let wrong_keys = with_execution(base, keys.orders().clone(), None).unwrap();
    assert!(span_book.run(&wrong_keys, &span).is_err());
    assert!(matches!(span_book.run_input(&stmt, span.arena(&wrong_keys).unwrap()), Err(StepError::Refused)));
}
