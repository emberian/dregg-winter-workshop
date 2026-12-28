// SPDX-License-Identifier: AGPL-3.0-or-later
//! Offline counterpart of the shared_book walk's batch 15. No node or
//! wallet files: four public bids, a funded book and a fixture signer.
use super::*;
use crate::{
    core::{self, SPAN_ROOM, execute_prover_job},
    wire::{self, ProverJob, ProverOutput},
};
use dsig_binfield::BinZkProfile;
use dsig_solana_wire::samasika::Tip;
use panzk_zkvm::solana_squared::{
    Account, NATIVE, net, solana_key,
    evidence::{Proof, StepChain, World},
    fission::{Ask, PoolKey, Rate, Terms},
    fission_child,
    fission_lob::{LobOp, Quote, SCALE, shared},
    step::{self, Auth, Batch, Keys, Ledger, LIMIT, StepLeg, Transaction, closing, home_of},
};

const FEE: u64 = 5_000;
const LOT: u64 = 25_000_000;
const SOLD: u64 = 62_500_001;
const PAID: u64 = 337_162_504;
const SEQ: u64 = 15;
const PROFILE: BinZkProfile = BinZkProfile::Everyday80;

fn sweep() -> (StepChain, step::ProvingTape, Proof) {
    let chain = StepChain { id: solana_key(&[31; 32]), profile: PROFILE, solana: None, floors: None };
    let inst = chain.instance();
    let key = PoolKey {
        asset: 17,
        terms: Terms { fee: Rate { parts: 10, cap: LIMIT }, transfer: Rate { parts: 0, cap: 0 } },
    };
    let shape = core::installed(shared::NAME).unwrap();
    let registration = fission_child::key_of(&key, shape.digest());
    let vk = registration.bound_vk();
    let mut book = shared::Book::default();
    let market = home_of(&vk, None, &book.commitment(), 0);
    for (i, price) in [4, 5, 5, 6].into_iter().enumerate() {
        let op = LobOp::Quote { maker: i as u64 + 1, quote: Quote { slot: 0, ask: false, price: price * SCALE, qty: LOT } };
        let bid = shared::Action { market, actor: [(i / 2 + 1) as u64; 4], op, once: (i % 2) as u64 };
        book = shared::run(&book, &key, bid, inst, i as u64, 12 + i as u64).unwrap().0.after;
    }
    assert_eq!(book.reserves.holds(), [500_000_000, 0]);

    // Start immediately before the sale, after the four postings and
    // the seller's inventory purchase. Native balances come from deposits.
    let seller = Keys::new([15; 32]);
    let plain = [1, 0, 0, 0];
    let actor = home_of(&seller.vk(), None, &plain, 0);
    let mut venue = step::account(&vk, &book.commitment());
    let mut owner = step::account(&seller.vk(), &plain);
    let (Account::Vk(v), Account::Vk(o)) = (&mut venue, &mut owner) else { unreachable!() };
    v.nonce = 4;
    o.nonce = 1;
    o.port = vec![(NATIVE, 0), (key.asset, 89_904_319)];
    let ledger = Ledger::genesis(vec![(market, venue), (actor, owner)], &[vk]).unwrap();
    let mut fund = Batch::new(inst, &ledger);
    fund.deposit(market, 500_000_000).unwrap();
    fund.deposit(actor, 119_995_000).unwrap();
    for _ in 0..SEQ { fund.tick(); }
    fund.run().unwrap();

    let mut batch = Batch::new(inst, fund.ledger());
    batch.tick();
    let slot = batch.ledger().slot;
    let op = LobOp::Take { ask: Ask { sell: true, amount: SOLD, least: 277_522_881 }, limit: Some(5 * SCALE) };
    let act = shared::Action { market, actor, op, once: 1 };
    let (fill, proof) = shared::prove(&book, &key, act, inst, 4, slot, [15; 32]).unwrap();
    assert_eq!(fill.steps, 3);
    for (id, owed) in [(1, 0), (2, LOT), (3, SOLD - 2 * LOT), (4, LOT)] {
        let row = fill.after.receipt(id).unwrap().slot;
        assert_eq!((row.owed, row.qty), (owed, LOT - owed));
    }
    let other = fill.other(FEE).unwrap();
    assert_eq!(other.lamports, (PAID - FEE) as i64);
    let until = slot + 2;
    let word = batch.leg_digest_until(&fill.tx, &actor, &plain, &other, 1, until).unwrap();
    let auth = Auth::SignedUntil(seller.sign(1, &word).unwrap(), until);
    batch.transaction(&Transaction {
        salt: fill.salt, fee: FEE,
        legs: vec![
            StepLeg { key: market, commitment: fill.after.commitment(), moves: fill.moves, auth: Auth::Claimed },
            StepLeg { key: actor, commitment: plain, moves: other, auth },
        ],
        ..Default::default()
    }).unwrap();
    let held = batch.ledger().get(&actor).unwrap().holds();
    assert_eq!(net(&held, NATIVE), i128::from(119_995_000 + PAID - FEE));
    assert_eq!(net(&held, key.asset), i128::from(89_904_319 - SOLD));
    let tape = batch.proving_tape();
    assert_eq!(tape.claims.len(), 1);
    let leg = closing::ProvenLeg { key: registration, shape, proof };
    let call = closing::ProgramCall::from_node_bytes(&leg.node_bytes().unwrap()).unwrap();
    call.check_node(&inst, &tape.claims[0]).unwrap();
    (chain, tape, Proof::Proven(Box::new(call)))
}

#[test]
fn three_fills_in_one_shared_book_claim() {
    let (_, tape, proof) = sweep();
    tape.run().unwrap();
    let wire = wire::encode_claim_proof(&proof).unwrap();
    let Proof::Proven(call) = wire::decode_claim_proof(&wire).unwrap() else { unreachable!() };
    call.check_node(&tape.inst, &tape.claims[0]).unwrap();
}

#[test]
#[ignore = "full recursive trade proof; see shared-book-runtime.tsv"]
fn three_fills_through_child_and_root() {
    let (chain, tape, proof) = sweep();
    let [key, book] = core::root_key().unwrap();
    let root = sealed_key_digest(&key);
    let pins = [sealed_key_digest(&core::room_key(PROFILE, crate::cli::ROOM).unwrap()[0]), root].concat();
    let takes = Takes { name: settle::name(&HostKeccak256, &tape.inst, &pins), keys: pins, progs: vec![], step_key: None };
    let place = Place { instance: [31; 32], epoch: 0, seq: SEQ, inbox_chain: [0; 32], tip: Tip::GENESIS, trail: [0; 32] };
    let pre = wide(&tape.pre);
    let tape_wire_hex = hex::encode(wire::encode_proving_tape(&tape));
    let program = hex::encode(wire::encode_claim_proof(&proof).unwrap());
    // Match the daemon after startup. Time the jobs, transfers between
    // them and both local checks, excluding fixture and key construction.
    core::folding().unwrap();
    let started = std::time::Instant::now();
    let work = |job| {
        let start = std::time::Instant::now();
        let result = execute_prover_job(&job, PROFILE, 0, false).unwrap();
        eprintln!("{} took {:?}", crate::prove::name_of(&job), start.elapsed());
        result
    };
    let ProverOutput::OffchainStepBatch { settled_wire_hex, .. } = work(ProverJob::OffchainStepBatch {
        job_id: 1, seq: SEQ, at_instance_hex: hex::encode(place.instance), at_epoch: place.epoch,
        at_inbox_chain_hex: hex::encode(place.inbox_chain), at_tip_hex: hex::encode(place.tip.to_bytes()),
        at_trail_hex: hex::encode(place.trail), inbox: 2, pre_state_hex: hex::encode(pre),
        tape_wire_hex: tape_wire_hex.clone(), beside_hex: String::new(), claim_proofs_wire_hex: vec![program.clone()],
        deposits_wire: vec![], exits_wire: vec![],
    }) else { unreachable!() };
    let settled = wire::decode_settled_step_batch(&hex::decode(settled_wire_hex).unwrap()).unwrap();
    settled.verify(&World::default(), &chain, &place, 2, &pre).unwrap();
    assert_eq!(settled.header.post_state, wide(&tape.post));

    let ProverOutput::Folded { child, .. } = work(ProverJob::Child {
        job_id: 2, seq: SEQ, room_name: SPAN_ROOM.into(), tape_wire_hex, inside: vec![(0, program)],
        closing_key: None,
    }) else { unreachable!() };
    let mut told = tape.told().unwrap();
    told.claims.clear();
    let ProverOutput::L1TransparentSpan { proof_words, post_root, key_hex, .. } = work(ProverJob::Root {
        job_id: 3, first_seq: SEQ, last_seq: SEQ, root_key: hex::encode(root),
        told_hex: hex::encode(wire::encode_told(&told)), span_hex: hex::encode(&child),
    }) else { unreachable!() };
    assert_eq!(post_root, tape.post);
    assert_eq!(key_hex, hex::encode(root));
    let claim = Claimed {
        header: &settled.header, place: &place, pre: &pre, inbox: 2,
        deposits: &tape.deposits, exits: &tape.exits, shown: None,
    };
    check(&takes, Words { key: &key, book: &book, proof: &proof_words }, &claim).unwrap();
    eprintln!("shared book jobs and checks {:?}, child {} bytes {}, root {} words {}",
        started.elapsed(), child.len(), blake3::hash(&child),
        proof_words.len(), blake3::hash(machine::bytes(&proof_words)));
}
