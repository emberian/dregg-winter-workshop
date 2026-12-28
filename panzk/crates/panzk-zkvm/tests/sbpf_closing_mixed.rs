// SPDX-License-Identifier: AGPL-3.0-or-later
//! Executions of a real program closed in a batch that has another claim between them, and more of them than one proof has room for.

use dsig_binfield::BinZkProfile;
use dsig_solana_wire::claim_run::{TOKEN, dg};
use ed25519_dalek::SigningKey;
use panzk_zkvm::{
    sbpf_zk_exec::{self, cpi::{Program, Programs, RENT, Reserved}},
    solana_slot::account_proof::AccountInfoSnapshot as Image,
    solana_squared::{
        evidence::{self, Aside, Chain, Instruction},
        solana_key,
        step::{
            Batch, Ledger,
            closed::Opening,
            fold::Keys,
            sbpf_closing::mixed::{Evidence, close_runs},
            sbpf_evidence_book::{PostedRun, room, sbpf_evidence_book},
        },
    },
};
use std::path::PathBuf;

#[path = "solana_squared_l1/elf.rs"]
mod elf;

const PROGRAM: [u8; 32] = [0xc0; 32];
const COUNTER: [u8; 32] = [0xc1; 32];

fn chain() -> Chain {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let counter = std::fs::read(root.join("dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so")).expect("emit panzk/crossing-counter-sbf");
    Chain {
        id: solana_key(&[0x5a; 32]),
        assets: Default::default(),
        bridged: Default::default(),
        profile: BinZkProfile::Common128,
        programs: Programs {
            deployed: vec![(PROGRAM, Program::from_elf(&counter).unwrap()), (TOKEN, elf::load_elf(&root.join("solana-lift/programs/spl_token.so")))],
            token: TOKEN,
            rent: RENT,
            reserved: Reserved::runtime(),
        },
    }
}

#[test]
fn executions_beside_another_claim_are_closed_and_it_stays() {
    let chain = chain();
    let inst = Opening { id: chain.id, chain: chain.digest() }.instance();
    let payer = SigningKey::from_bytes(&[0x61; 32]).verifying_key().to_bytes();
    let aside = Aside::from([(COUNTER, 1u64)].into_iter().collect::<evidence::Marks>());
    let image = |pubkey, owner, data: Vec<u8>, lamports| Image { pubkey, owner, data, lamports, executable: false };
    let first = |lamports| vec![image(payer, [0; 32], vec![], lamports), image(COUNTER, PROGRAM, [&payer[..], &3u64.to_le_bytes()].concat(), lamports)];
    let empty = first(0).iter().map(|a| (dg(&a.pubkey), evidence::step_account_of(a, &aside.marks).unwrap())).collect();
    let mut seed = Batch::new(inst, &Ledger::genesis(empty, &[]).unwrap());
    for to in [payer, COUNTER] {
        seed.deposit(dg(&to), 5_000_000).unwrap();
    }

    // The counter goes from 3 by 1, 2, 3 and 4. After the first an entry is given back, which leaves a claim of another kind.
    let mut batch = Batch::new(inst, seed.ledger());
    let mut at = first(5_000_000);
    let mut runs = Vec::new();
    let mut other = None;
    for by in 1..=4u8 {
        let ix = Instruction { program: PROGRAM, accounts: vec![(COUNTER, false, true), (payer, true, false)], data: vec![by] };
        let run = PostedRun::reexecute(&chain, &evidence::message(&chain, by.into(), &payer, &[ix]), &at, &aside).unwrap();
        if by == 1 {
            // The same message counting by 9, from the same accounts: a good execution, and not this batch's.
            let ix = Instruction { program: PROGRAM, accounts: vec![(COUNTER, false, true), (payer, true, false)], data: vec![9] };
            other = Some(PostedRun::reexecute(&chain, &evidence::message(&chain, 1, &payer, &[ix]), &at, &aside).unwrap());
        }
        batch.call(dg(&payer), 0, dg(&payer), run.transaction()).unwrap();
        at = run.after().to_vec();
        runs.push((batch.claims().len() - 1, run));
        if by == 1 {
            batch.bounce(dg(&payer), 10, dg(&payer), [77, 0, 0, 0]).unwrap();
        }
    }
    assert_eq!(at[1].data[32..], 13u64.to_le_bytes());
    assert_eq!(runs.iter().map(|r| r.0).collect::<Vec<_>>(), [0, 2, 3, 4]);
    let claims = batch.claims().to_vec();
    let keys = Keys::read(&PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("artifacts/sem_vm/verifier")).unwrap();
    let room = room();
    let evidence = Evidence { chain: &chain, first: seed.ledger(), program: sbpf_evidence_book(), room: &room };
    evidence.provable(&runs[0].1, 0).unwrap();

    let step = batch.proving_tape().prove_child("open", [1; 32]).unwrap();
    let close = |runs: &[(usize, PostedRun)]| {
        let mut n = 1;
        close_runs(&keys, &evidence, &inst, &claims, step.clone(), runs, || {
            n += 1;
            [n; 32]
        })
    };
    // Another execution than the claim's, one at another's place, and one out of order close nothing.
    assert!(close(&[(0, other.unwrap())]).is_err());
    assert!(close(&[(1, runs[0].1.clone())]).is_err());
    assert!(close(&[runs[1].clone(), runs[0].clone()]).is_err());

    let (closed, left) = close(&runs).unwrap();
    closed.holds().unwrap();
    assert_eq!(left, [1]);
    assert_eq!(closed.claims, [claims[1].digest(&inst).unwrap()]);
    assert_eq!(closed.statement().settled_root, batch.ledger().root());
}
