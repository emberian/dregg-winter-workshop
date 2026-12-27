// SPDX-License-Identifier: AGPL-3.0-or-later
//! Record and check a Surface call as a program leg of a recursive root.
//! Run the Lean emitter on the circuit before recording, then on the
//! recorded verifier shape before proving. Use a local directory for both.

use std::{fs, path::Path};
use dsig_solana_wire::{bridge_vault::RootPublicFrame, ssqbdec1::Frame};
use panzk_zkvm::sem_vm::SemVmProgram;
use panzk_zkvm::solana_squared::step::{
    Auth, Batch, Ledger, Moves, StepLeg, Transaction, closing::descriptor,
    fold::{FoldBook, Keys}, l1::Opening1,
    span::recursive::{Discharge, RootStatement, Settlement, mosaic::{Program, commitment}, registration},
};

fn main() {
    let args: Vec<_> = std::env::args().collect();
    assert_eq!(args.len(), 5, "ssq_mosaic_leg record|prove <surface file stem> <state words> <work dir>");
    let stem = Path::new(&args[2]);
    let states = args[3].parse().unwrap();
    let dir = Path::new(&args[4]);
    let read = |suffix| fs::read(stem.with_extension(suffix)).unwrap();
    let (slbc, slrn, mut mosvk) = (read("slbc"), read("slrn"), read("mosvk"));
    let calls = String::from_utf8(read("calls")).unwrap();
    let mut public: Vec<u64> = calls.lines().next().unwrap().split_whitespace().map(|w| w.parse().unwrap()).collect();
    // One book per process. LastWireProof holds a static reference to it.
    let bytes = fs::read(dir.join("call.semstate")).unwrap();
    let book = Box::leak(Box::new(SemVmProgram::from_lean_state_book_bytes(&bytes).unwrap()));
    let program = Program::new(&slbc, &mosvk, states, book).unwrap();
    for index in 0..mosvk.len() {
        mosvk[index] ^= 1;
        assert!(Program::new(&slbc, &mosvk, states, book).is_err());
        mosvk[index] ^= 1;
    }
    if args[1] == "record" {
        let child = program.prove(&slrn, &public, [7; 32]).unwrap();
        for (name, text) in child.files().unwrap() {
            fs::write(dir.join(name), text).unwrap();
        }
        return;
    }
    assert_eq!(args[1], "prove");
    let desc = descriptor(dir.parent().unwrap(), dir.file_name().unwrap().to_str().unwrap()).unwrap();
    let registered = program.register(desc);
    let vk = registered.key().vk();
    let mut wrong = vk;
    wrong[3] ^= 1;
    assert!(registered.leg(wrong, &slrn, &public, [8; 32]).is_err());
    let leg = registered.leg(vk, &slrn, &public, [8; 32]).unwrap();
    let mid = public.len() - states;
    let pre = commitment(&public[mid - states..mid]);
    let post = commitment(&public[mid..]);
    assert_eq!((leg.proof.statement.pre_root, leg.proof.statement.settled_root), (pre, post));
    *public.last_mut().unwrap() ^= 1;
    assert!(registered.leg(vk, &slrn, &public, [9; 32]).is_err());
    let vm = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/sem_vm"));
    let keys = Keys::read(&vm.join("verifier")).unwrap();
    let root = FoldBook::read_root(vm, &keys).unwrap();
    let inst = [11, 12, 13, 14];
    let mut b = Batch::new(inst, &Ledger::genesis(vec![], &[]).unwrap());
    b.register(vk).unwrap();
    let key = b.create(vk, None, pre, 0).unwrap();
    let step = StepLeg { key, commitment: post, moves: Moves::default(), auth: Auth::Claimed };
    b.transaction(&Transaction { legs: vec![step], ..Transaction::default() }).unwrap();
    let tape = b.proving_tape();
    let mut expected = RootStatement::from_told(&tape.told().unwrap()).unwrap();
    assert_eq!(tape.claims.len(), 1);
    expected.claims = [0; 4];
    let frame: Frame = RootPublicFrame {
        pre_root: expected.pre, post_root: expected.post, inputs_chain: expected.inputs,
        exits_root: expected.exits, ..Default::default()
    }.to_decider_words(inst, 0, [0; 6]).into_iter()
        .flat_map(u64::to_le_bytes).collect::<Vec<_>>().try_into().unwrap();
    let opening = Opening1::EVERYDAY;
    let evidence = [Discharge::Program(&leg)];
    let mut n = 10u8;
    let (receipt, told) = Settlement::prove_closed(root, &keys, opening, &frame, [(&tape, "open", evidence.as_slice())], || {
        n += 1;
        [n; 32]
    }).unwrap();
    assert!(told.claims.is_empty());
    let pin = registration().to_mosvk_bytes();
    receipt.verify_closed(root, &keys, opening, &expected, &frame, &pin).unwrap();
    receipt.last.verify().unwrap();
    let mut tampered = expected;
    tampered.post[0] ^= 1;
    assert!(receipt.verify_closed(root, &keys, opening, &tampered, &frame, &pin).is_err());
    println!("verified {} actions under {:?}, {} proof words, no remaining claims", expected.acts, vk, receipt.last.words().unwrap().len());
}
