// SPDX-License-Identifier: AGPL-3.0-or-later
//! A fresh LiteSVM vault settles one paid two-instruction V3 message.
//! Run with `bash panzk/scripts/sbpf_pair_custody_span.sh <new directory>`.
//! SSQ_L1_DIR points keygen at SSQ_PAIR_ROOT/sem_vm/solana_squared_l1.
//! The alternative slot-six descriptor and last proof stay in that private tree.
#![cfg(feature = "litesvm-backend")]

use dsig_solana_wire::{bridge_vault as vault, claim_run::dg, ledger_run::bytes};
use panzk_zkvm::{
    sbpf_instructions::posted::{InboxLink, PostedPair},
    sem_vm::SemVmProgram,
    solana_slot::account_proof::AccountInfoSnapshot as Image,
    solana_squared::{
        evidence::{self, Aside, Instruction, Marks, step_account_of},
        step::{
            Batch, ZERO,
            claims::{Claim, EvItem},
            closed::custody_span::CustodySpan,
            closing::{Shown, closing_book},
            fold::Keys,
            sbpf_closing::{Engine, Executed},
            sbpf_evidence_book::{self as book, PostedRun, Stretch},
        },
    },
};
use solana_signer::Signer as _;
use solana_squared_runtime::{
    cli::{KeygenOptions, bootstrap_l1_with_verifier, generate_cluster_configs},
    config::{KeygenRoom, L1ExecutionKind, ProgramAccount, ProgramEntry, load_solana_keypair},
    l1::{CustodySpanProver, InMemoryLiteSvmL1, L1Adapter as _, L1Rpc, clean::Kind},
    vault_program,
};
use std::{
    fs,
    path::{Path, PathBuf},
    time::Instant,
};

const PROGRAM: [u8; 32] = [0xc0; 32];
const COUNTER: [u8; 32] = [0xc1; 32];
const FUND: u64 = 5_000_000;
const CREDIT: u64 = 5_000_000;
const FEE: u64 = 5_000;

#[test]
#[ignore = "private pair registry and 2^19 custody span LastProof, 48 GB builder"]
fn paid_pair_settles_in_one_custody_span() {
    let clock = Instant::now();
    let root = PathBuf::from(std::env::var_os("SSQ_PAIR_ROOT").expect("isolated pair artifacts"));
    assert!(root.is_absolute());
    let sem = root.join("sem_vm");
    let last = root.join("last_proof");
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    let standard = here.join("../panzk-zkvm/artifacts/sem_vm/verifier");
    let installed = Keys::read(&standard).unwrap();
    let descriptor = |dir: &Path, name: &str| fs::read(dir.join(name).join("verifier.desc")).unwrap();
    for key in ["fold", "closing", "orders", "rights", "small", "open", book::SHAPE] {
        let changed = descriptor(&standard, key) != descriptor(&sem.join("verifier"), key);
        assert_eq!(changed, key == book::SHAPE, "unexpected descriptor at {key}");
    }
    let name = fs::read_to_string(last.join("last_proof_span.name")).unwrap();
    let execution = L1ExecutionKind::custody_span_of(name.trim()).unwrap();
    assert_ne!(execution.tree().unwrap(), Some(installed.digest()), "set SSQ_L1_DIR to the private rooms");
    let elf = fs::read(here.join("../../../dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so")).unwrap();

    // Genesis can hold the program-owned 40-byte buffer and the unmarked
    // System wallet, both empty of lamports. Only the queue funds them.
    let dir = tempfile::tempdir_in(root.parent().unwrap()).unwrap();
    let mut made = generate_cluster_configs(&KeygenOptions {
        custody: true,
        pool: false,
        max_rounds: 1,
        max_seqs: 2,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        execution: KeygenRoom::Pinned(execution),
        batch_circuit: Some(hex::decode(name.trim()).unwrap().try_into().unwrap()),
        escape_circuit: Some([0; 32]), // keygen pins the separate escape program for this instance
        programs: vec![ProgramEntry { address_hex: hex::encode(PROGRAM), elf_hex: hex::encode(elf) }],
        genesis_accounts: vec![ProgramAccount {
            address_hex: hex::encode(COUNTER),
            owner_hex: hex::encode(PROGRAM),
            data_hex: hex::encode([0; 40]),
        }],
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let payer = load_solana_keypair(made.keys_dir.join("payer.key")).unwrap().pubkey().to_bytes();
    let m = &mut made.manifest;
    let chain = m.programs_chain().unwrap();
    let names = book::opening(&chain).unwrap();
    let inst = names.instance();
    assert_eq!(inst, m.step_chain().unwrap().instance());
    let aside = Aside::from(Marks::from([(COUNTER, 1)]));
    let wallet = Image { pubkey: payer, owner: [0; 32], lamports: 0, data: vec![], executable: false };
    let counter = Image { pubkey: COUNTER, owner: PROGRAM, lamports: 0, data: vec![0; 40], executable: false };
    let mut genesis = m.genesis_ledger().unwrap();
    assert_eq!(genesis.get(&dg(&COUNTER)), Some(&step_account_of(&counter, &aside.marks).unwrap()));
    genesis.begin_with(dg(&payer), step_account_of(&wallet, &aside.marks).unwrap()).unwrap();
    m.genesis_ledger_hex = hex::encode(genesis.to_snapshot_bytes());

    let p = m.custody.as_ref().unwrap();
    let prover = CustodySpanProver::read(&sem, &last, p.decider).unwrap();
    assert_eq!(m.execution.tree().unwrap(), Some(prover.keys.digest()));
    assert_eq!(p.batch_circuit, prover.last.circuit_name());
    assert!(p.batch_verifiers.is_empty());
    let verifier = vault_program::last_proof_of(Some(&last.join("last_proof_span.so"))).unwrap().unwrap();
    let cap = prover.last.commitment();
    assert!(verifier.windows(cap.len()).any(|w| w == cap));
    let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(&verifier)).unwrap();
    let start = l.head().unwrap();
    let reserve_before = l.balance(&l.vault_address).unwrap();
    let records = [0u64, 1].map(|index| {
        solana_address::Address::find_program_address(
            &[vault::INBOX_V3_SEED, &l.vault_address, &index.to_le_bytes()], &l.program_id.into(),
        ).0
    });
    let on_bank = || l.rpc.accounts(&records).unwrap().iter().map(Option::is_some).collect::<Vec<_>>();
    assert_eq!(on_bank(), [false, false]);
    assert!(start.allow_forced_public_tx);
    assert_eq!((start.state, start.batch, start.consumed, start.total, start.reserve), (bytes(&genesis.root()), 0, 0, 0, 0));
    assert_eq!(l.payer_keypair().unwrap().pubkey().to_bytes(), payer);

    // The second instruction refers to the counter twice. Both positions
    // inherit the writable privilege from the first instruction.
    let init = Instruction { program: PROGRAM, accounts: vec![(COUNTER, false, true), (payer, true, false)], data: vec![0] };
    let add = Instruction {
        program: PROGRAM,
        accounts: vec![(COUNTER, false, false), (payer, true, false), (COUNTER, false, false)],
        data: vec![7],
    };
    let message = evidence::message(&chain, 101, &payer, &[init, add]);
    l.enqueue(Kind::Deposit, COUNTER, FUND, None, &[], None).unwrap();
    let funded = l.head().unwrap();
    assert_eq!(l.balance(&l.vault_address).unwrap(), reserve_before + FUND);
    let funding = l.inbox_record(0).unwrap();
    assert_eq!(funding.kind, Kind::Deposit);
    let deposit = funding.wire_in(start.allow_forced_public_tx).custody_record().unwrap();
    assert_eq!((deposit.l2_recipient, deposit.amount, deposit.chain), (COUNTER, FUND, funded.tip));
    l.enqueue(Kind::Public, payer, CREDIT, None, &message, None).unwrap();
    let queued = l.head().unwrap();
    assert_eq!(l.balance(&l.vault_address).unwrap(), reserve_before + FUND + CREDIT);
    assert_eq!(on_bank(), [true, true]);
    let live = l.inbox_record(1).unwrap();
    assert_eq!((live.kind, live.recipient, live.amount), (Kind::Public, payer, CREDIT));
    assert_eq!(live.payload, message);
    let paid = live.wire_in(start.allow_forced_public_tx).custody_record().unwrap();
    assert_eq!((queued.total, queued.consumed, queued.tip, queued.reserve), (2, 0, paid.chain, FUND + CREDIT));

    // Use the vault's permissionless path after the force window.
    l.warp_slots(queued.force + 1).unwrap();
    let ready = l.head().unwrap();
    assert!(ready.can_self_propose());
    let link = InboxLink { vault: l.vault_address, prev: funded.tip, next: queued.tip, l1_ref_slot: ready.slot };
    let before = [Image { lamports: CREDIT, ..wallet }, Image { lamports: FUND, ..counter }];
    let pair = PostedPair::new(&chain, link, &paid, &message, &before, &aside).unwrap();
    let mut batch = Batch::new(inst, &genesis);
    batch.deposit_back(dg(&deposit.l2_recipient), deposit.amount, dg(&deposit.refund_to)).unwrap();
    let proofs = pair.prove([0x31; 32]).unwrap();
    let checked = pair.append(&mut batch, &proofs).unwrap();
    assert_eq!(checked.instruction_units(), [328, 130]);
    assert_eq!(checked.transaction().salt, dg(&paid.payload_hash));
    let [Claim::Evidence { fee: FEE, items, .. }] = batch.claims() else { panic!("one paid claim") };
    assert!(matches!(items.as_slice(), [EvItem::Posted, EvItem::Write { .. }, EvItem::Write { .. }]));
    let mut expected = before.clone();
    expected[0].lamports -= FEE;
    expected[1].data = [&payer[..], &7u64.to_le_bytes()].concat();
    assert_eq!(checked.after(), expected.as_slice());

    let run = PostedRun::from_checked_pair(&checked).unwrap();
    let vm = Box::leak(Box::new(
        SemVmProgram::from_lean_state_book_bytes(&fs::read(sem.join("solana_squared_sbpf_evidence_pair.semstate")).unwrap()).unwrap(),
    ));
    let joined =
        Stretch::new(&chain, &genesis, ZERO, &[run], batch.claims()).unwrap().prove(vm, &book::pair_room(), [0x32; 32]).unwrap();
    joined.verify().unwrap();
    eprintln!(
        "{:?} paid pair {:?}, joined proof {} bytes",
        clock.elapsed(),
        checked.instruction_units(),
        joined.proof.to_bytes().len()
    );
    let executed = Executed::new(Engine::Sparse, inst, ZERO, batch.claims(), joined).unwrap();
    assert_eq!(executed.count(), 1);

    let (open, end) = batch.prove_child("open", [0x33; 32]).unwrap();
    assert_eq!(open.claims, [checked.claim().digest(&inst).unwrap()]);
    assert_eq!((end.inbox, end.vault, end.fees), (2, FUND + CREDIT, FEE));
    let entries = vec![deposit, paid];
    let span_of = |child| CustodySpan::new(child, l.vault_address, names, &genesis, entries.clone(), start.tip, ready.slot);
    assert!(matches!(span_of(open.clone()), Err(e) if e.contains("zero claims")));
    let shown = [Shown::Executed(&executed)];
    assert!(closing_book().run(&inst, &installed, &open, &shown).is_err(), "installed registry accepted the pair");
    let closed = closing_book().prove_child(&inst, &prover.keys, &open, &shown, [0x34; 32]).unwrap();
    closed.holds().unwrap();
    assert!(closed.claims.is_empty() && closed.exits.is_empty());
    assert_eq!(closed.deposits, open.deposits);
    assert_eq!(closed.statement().settled_root, end.root());
    eprintln!("{:?} closed proof {} bytes, registry {:?}", clock.elapsed(), closed.to_bytes().len(), prover.keys.digest());

    let span = span_of(closed).unwrap();
    let frame = l.settlement_frame(bytes(&end.root()), &[], end.inbox, None).unwrap();
    assert_eq!(span.statement(), frame.statement);
    assert_eq!(frame.statement.consumed_inbox_chain, queued.tip);
    let proof = l.prove_custody_span(&frame, &span, prover.book, &prover.keys, &prover.last, [0x35; 32]).unwrap();
    assert_eq!((proof.program, proof.circuit), (p.decider, p.batch_circuit));
    eprintln!("{:?} LastProof {} bytes, circuit {}", clock.elapsed(), proof.bytes.len(), hex::encode(proof.circuit));
    let units = l.settle_custody_span(&frame, &proof).unwrap();
    assert!(units > 0);
    let settled = l.head().unwrap();
    assert_eq!(l.balance(&l.vault_address).unwrap(), reserve_before + FUND + CREDIT);
    assert_eq!(on_bank(), [false, false]);
    assert_eq!((settled.batch, settled.total, settled.consumed, settled.tip), (1, 2, 2, paid.chain));
    assert_eq!((settled.state, settled.reserve, settled.last_ref), (bytes(&end.root()), FUND + CREDIT, ready.slot));
    for image in &expected {
        let key = dg(&image.pubkey);
        let account = step_account_of(image, &aside.marks).unwrap();
        assert_eq!(end.open(&key).root(&key, &account), Some(dg(&settled.state)));
    }
    assert!(l.settle_custody_span(&frame, &proof).unwrap_err().contains("not current"));
    assert_eq!(l.head().unwrap(), settled);

    check_transactions(&l, p.decider, payer, &message);
    eprintln!(
        "{:?} OP_SETTLE bundle {units} CU, root {}, consumed {} at {}, fee {}, wallet {}, owner {}, counter 7",
        clock.elapsed(),
        hex::encode(settled.state),
        settled.consumed,
        hex::encode(settled.tip),
        end.fees,
        expected[0].lamports,
        hex::encode(expected[1].owner)
    );
}

// Read only transactions that actually succeeded in this LiteSVM bank.
// Check the signature and bytes of the paid enqueue even after both PDAs close.
fn check_transactions(l: &InMemoryLiteSvmL1, decider: [u8; 32], payer: [u8; 32], message: &[u8]) {
    use vault::{OP_CLOSE_CONSUMED_INBOX as CLOSE, OP_ENQUEUE, OP_INIT_VAULT, OP_SETTLE};
    let calls = |id: [u8; 32]| {
        let mut data = Vec::new();
        for landed in l.rpc.finalized_naming(&id.into(), usize::MAX).unwrap().into_iter().rev() {
            let tx = landed.tx;
            let keys = tx.message.static_account_keys();
            for ix in tx.message.instructions() {
                if keys[usize::from(ix.program_id_index)].to_bytes() == id {
                    if id == l.program_id && ix.data[0] == OP_ENQUEUE {
                        assert_eq!(keys[0].to_bytes(), payer);
                        assert_eq!(tx.verify_with_results(), [true]);
                    }
                    data.push(ix.data.clone());
                }
            }
        }
        data
    };
    let vault_calls = calls(l.program_id);
    let ops = vault_calls.iter().map(|ix| ix[0]).collect::<Vec<_>>();
    assert_eq!(ops, [OP_INIT_VAULT, OP_ENQUEUE, OP_ENQUEUE, OP_SETTLE, CLOSE, CLOSE]);
    let paid = vault::encode_enqueue_v3(&[0; 32], CREDIT, &payer, &payer, vault::INBOX_KIND_FORCED_PUBLIC_TX, 0, message);
    assert_eq!(vault_calls[2], paid);
    // Staging instructions start at 250. The verifier checks in three calls and returns the receipt rent.
    let checks = calls(decider).iter().map(|ix| ix[0]).filter(|&op| op < 250).collect::<Vec<_>>();
    assert_eq!(checks, [0, 1, 3, 2]);
}
