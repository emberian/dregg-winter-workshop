// SPDX-License-Identifier: AGPL-3.0-or-later
//! Swaps whose market's leg is shown by a proof, and whose buyer signed its own leg or an order, closed with the proofs into one that leaves no claim.
use super::super::fold::ROOMS;
use super::super::orders::{self, Filled, Order};
use super::super::{Auth, Batch, Keys as Signers, Ledger, Moves, StepLeg, Transaction, ZERO, account, tx_of};
use super::*;
use crate::sem_vm::SemVmStatement;
use crate::solana_squared::fission::{Ask, Pool, PoolKey, Rate, Terms};
use crate::solana_squared::{Account, NATIVE, fission_child};

const E80: BinZkProfile = BinZkProfile::Everyday80;
const INST: Root = [11, 22, 33, 44];
const POOL: Root = [1, 0, 0, 0];
const BUYER: Root = [2, 0, 0, 0];
const TOKEN: u64 = 77;
const TERMS: Terms = Terms { fee: Rate { parts: 30, cap: LIMIT }, transfer: Rate { parts: 100, cap: 5_000 } };

/// The descriptor emitted for `name`: the market's proofs, the fold, or a room.
fn descriptor(name: &str) -> Descriptor {
    let dir: std::path::PathBuf = std::env::var_os("SSQ_VERIFIER_DIR").map_or_else(|| concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/sem_vm/verifier").into(), Into::into);
    let path = dir.join(name).join("verifier.desc");
    Descriptor::from_bytes(&std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e} (scripts/emit-all panzk/verifier)", path.display()))).unwrap()
}

fn keys() -> ClosingKeys {
    ClosingKeys { batches: Keys::new(descriptor("fold"), ROOMS.map(descriptor)), orders: vec![descriptor("orders").digest()] }
}

fn market() -> ProvenKey {
    let t = TERMS;
    ProvenKey { shapes: vec![descriptor("cpmm").digest()], terms: [t.fee.parts, t.fee.cap, t.transfer.parts, t.transfer.cap], asset: TOKEN }
}

fn pool() -> Pool {
    Pool { lamports: 1_000_000, tokens: 3_000_000, fees: 11, withheld: 5 }
}

/// The order `ask` of the pool `at`, and its proof as what shows the market's leg.
fn order(at: &Pool, ask: Ask, seed: u8) -> (crate::solana_squared::fission::Outcome, ProvenLeg) {
    let (out, proof) = fission_child::prove(&PoolKey { terms: TERMS, asset: TOKEN }, at, &[ask], [seed; 32]).unwrap();
    (out, ProvenLeg { key: market(), shape: descriptor("cpmm"), proof })
}

/// A swap, proved: the ledger's root before it, the batch's proof, the claim of the market's leg and the proof that shows it; and when the buyer signed an order, the proof of its leg.
struct Swap {
    pre: Root,
    batch: Child,
    claim: Claim,
    leg: ProvenLeg,
    orders: Option<OrdersLegs>,
}

impl Swap {
    fn shown(&self) -> Vec<Shown<'_>> {
        vec![match &self.orders {
            None => Shown::Proven(&self.claim, &self.leg),
            Some(o) => Shown::Traded(o, &self.claim, &self.leg),
        }]
    }
}

/// The buyer pays 10,000 lamports into the market. It signs its leg, for exactly what the market gives, or an order that takes no less than 1 and pays the batch's maker 25. The
/// market's leg nobody signs.
fn swap(by_order: bool) -> Swap {
    let buyer = Signers::new([1; 32]);
    let mut hot = account(&market().vk(), &pool().commitment());
    if let Account::Vk(v) = &mut hot {
        v.port = vec![(NATIVE, 0), (TOKEN, pool().holds()[1] as i128)];
    }
    let from = Ledger::genesis(vec![(POOL, hot), (BUYER, account(&buyer.vk(), &ZERO))], &[]).unwrap();
    let mut b = Batch::new(INST, &from);
    // One deposit to a batch: the market has what its reserves are from the batch before.
    b.deposit(POOL, pool().holds()[0]).unwrap();
    let mut b = Batch::new(INST, b.ledger());
    let pre = b.ledger().root();
    b.deposit(BUYER, 50_000).unwrap();
    let (out, leg) = order(&pool(), Ask { sell: false, amount: 10_000, least: 1 }, 5);
    assert!(out.paid[0] > 0);
    let (salt, fee) = ([7, 0, 0, 0], if by_order { 25 } else { 0 });
    let tx = tx_of(&salt, &[], [BUYER, POOL].into_iter());
    let pays = Moves { lamports: -out.gained[0] - fee, asset: TOKEN, amount: -out.gained[1] };
    let (auth, orders) = if by_order {
        let order = Order { market: POOL, asset: TOKEN, sell: false, amount: 10_000, least: 1, fee: fee as u64, last: 3 };
        let signature = buyer.sign(0, &order.said(&INST, &BUYER, 0)).unwrap();
        let filled = Filled { key: BUYER, commitment: ZERO, vk: buyer.vk(), order, paid: out.paid[0], slot: b.ledger().slot, signature };
        assert_eq!(order.moves(out.paid[0]), Some(pays));
        let proof = orders::prove(&INST, &tx, &ZERO, &[filled], [8; 32]).unwrap();
        (Auth::Claimed, Some(OrdersLegs { shape: descriptor("orders"), proof }))
    } else {
        (Auth::Signed(buyer.sign(0, &b.leg_digest(&tx, &BUYER, &ZERO, &pays).unwrap()).unwrap()), None)
    };
    let legs = vec![
        StepLeg { key: BUYER, commitment: ZERO, moves: pays, auth },
        StepLeg { key: POOL, commitment: out.after.commitment(), moves: Moves { lamports: out.gained[0], asset: TOKEN, amount: out.gained[1] }, auth: Auth::Claimed },
    ];
    b.transaction(&Transaction { salt, legs, fee: fee as u64, ..Transaction::default() }).unwrap();
    assert_eq!(b.claims().len(), 1 + by_order as usize);
    let claim = b.claims().last().unwrap().clone();
    let (batch, _) = b.prove_child("small", [9; 32]).unwrap();
    Swap { pre, batch, claim, leg, orders }
}

/// The roots, the instance and the outputs of a statement.
fn stated(s: &SemVmStatement) -> (Root, Root, Vec<u64>, Vec<u64>) {
    (s.pre_root, s.settled_root, s.args[..4].to_vec(), s.outs.clone())
}

/// The market's leg is shown by its proof, and the run states the batch with no claim. Left, it states the batch as it is. A leg, a key or a proof that is changed in any
/// word is refused by the program itself, when its prover skips every check of its own.
#[test]
fn a_markets_leg_closes_with_its_proof() {
    let (book, keys, s) = (closing_book(), keys(), swap(false));
    let shown = s.shown();
    let exec = book.run(&INST, &keys, &s.batch, &shown).unwrap();
    for (r, lanes) in book.program.regions().iter().zip(&exec.activation_counts) {
        println!("closing {:<20} {lanes:>6} lanes of {:>4} words", r.name, r.system.word_count);
    }
    let mut whole = stated(s.batch.statement());
    assert_eq!(whole.3[1..5], chain(&s.batch.claims));
    let left = book.run(&INST, &keys, &s.batch, &[Shown::Left]).unwrap();
    assert_eq!(stated(&left.statement), whole);
    whole.3[1..5].copy_from_slice(&ZERO);
    assert_eq!(stated(&exec.statement), whole);

    let heap = book.arena(&keys, &s.batch, &shown).unwrap();
    println!("closing: a heap of {}, {} hashes", heap.len(), exec.hash_ops.len());
    let name = keys.digest();
    let ok = |pre: Root, heap: Vec<u64>| book.execute(&INST, &name, pre, heap).is_ok_and(|e| e.statement.outcome == SemOutcome::Ok);
    assert!(ok(s.pre, heap.clone()));
    let refused = |what: &str, change: &dyn Fn(&mut Vec<u64>)| {
        let mut heap = heap.clone();
        change(&mut heap);
        assert!(!ok(s.pre, heap), "{what}");
    };
    // The claim's record, past the number of its lane.
    let at = 2 * heap[2] as usize + 4;
    let base = 2 * heap[at + 32] as usize;
    let head = |i: usize| base + heap[base + i] as usize;
    let out = base + 2 * heap[base + 9] as usize;
    let names = 2 * heap[at + 34] as usize;
    for (what, i) in [
        ("the transaction", at),
        ("the account", at + 4),
        ("the commitment after", at + 8),
        ("the lamports", at + 12),
        ("the asset", at + 13),
        ("the amount", at + 14),
        ("the commitment before", at + 16),
        ("the count", at + 20),
        ("the slot", at + 21),
        ("the hash of the shapes", at + 24),
        ("the terms", at + 28),
        ("where the proof is", at + 32),
        ("the number of the shape", at + 33),
        ("how many shapes", at + 35),
        ("a shape's name", names + 1),
        ("the proof's transcript", head(4) + 900),
        ("a tree's block", head(13) + 5),
        ("the name in the out record", out + 1),
        ("the market before, in the out record", out + 4 + 4),
        ("the market after, in the out record", out + 4 + 11),
        ("what it gained, in the out record", out + 4 + 20),
        ("the number of the lane", at - 4),
    ] {
        refused(what, &|h| h[i] ^= 1);
    }
    refused("no lane for the claim", &|h| h[at - 4] = DONE);
    refused("a region of the verifier for a lane", &|h| h[at - 4] = 4);

    // A good proof of another order of the same market, and one of the same order from another state of it.
    let (_, other) = order(&pool(), Ask { sell: false, amount: 10_001, least: 1 }, 6);
    let (_, later) = order(&Pool { tokens: 3_000_001, ..pool() }, Ask { sell: false, amount: 10_000, least: 1 }, 7);
    for leg in [&other, &later] {
        assert!(matches!(book.run(&INST, &keys, &s.batch, &[Shown::Proven(&s.claim, leg)]), Err(StepError::Refused)));
    }
    // A good proof that the key does not name: the key is of other shapes, so the leg's claim is another's.
    let foreign = ProvenLeg { key: ProvenKey { shapes: vec![descriptor("small").digest(), descriptor("cpmm").digest()], ..market() }, ..s.leg.clone() };
    assert!(matches!(book.run(&INST, &keys, &s.batch, &[Shown::Proven(&s.claim, &foreign)]), Err(StepError::Refused)));
    let unnamed = ProvenLeg { key: ProvenKey { shapes: vec![descriptor("small").digest()], ..market() }, ..s.leg.clone() };
    assert!(matches!(book.run(&INST, &keys, &s.batch, &[Shown::Proven(&s.claim, &unnamed)]), Err(StepError::Refused)));
}

/// The buyer signs an order and not its leg: two claims, which the proof of the order and the market's show together. A proof of the same order paid otherwise, on another transaction, or
/// of another order, is refused beside the market's; so is the market's leg alone, whose order's leg nobody showed; and proofs of orders of a shape that the keys do not have.
#[test]
fn an_order_closes_with_the_market_that_filled_it() {
    let (book, keys, s) = (closing_book(), keys(), swap(true));
    let exec = book.run(&INST, &keys, &s.batch, &s.shown()).unwrap();
    let mut whole = stated(s.batch.statement());
    whole.3[1..5].copy_from_slice(&ZERO);
    assert_eq!(stated(&exec.statement), whole);
    let of = s.orders.as_ref().unwrap();
    // One leg is shown and the other left: the statement has the one that is left.
    let alone = [Shown::Left, Shown::Proven(&s.claim, &s.leg)];
    assert_eq!(book.run(&INST, &keys, &s.batch, &alone).unwrap().statement.outs[1..5], chain(&s.batch.claims[..1]));

    let buyer = Signers::new([1; 32]);
    let tx = tx_of(&[7, 0, 0, 0], &[], [BUYER, POOL].into_iter());
    let paid = s.leg.proof.statement.outs[2].wrapping_neg();
    let honest = Order { market: POOL, asset: TOKEN, sell: false, amount: 10_000, least: 1, fee: 25, last: 3 };
    let proof = |order: Order, paid: u64, tx: &Root, before: &Root| {
        let signature = buyer.sign(0, &order.said(&INST, &BUYER, 0)).unwrap();
        let filled = Filled { key: BUYER, commitment: ZERO, vk: buyer.vk(), order, paid, slot: 0, signature };
        OrdersLegs { shape: descriptor("orders"), proof: orders::prove(&INST, tx, before, &[filled], [8; 32]).unwrap() }
    };
    let taken = |o: &OrdersLegs| book.run(&INST, &keys, &s.batch, &[Shown::Traded(o, &s.claim, &s.leg)]);
    assert!(taken(&proof(honest, paid, &tx, &ZERO)).is_ok());
    for (what, o) in [
        ("paid less", proof(honest, paid - 1, &tx, &ZERO)),
        ("not filled", proof(honest, 0, &tx, &ZERO)),
        ("another least", proof(Order { least: 2, ..honest }, paid, &tx, &ZERO)),
        ("another market", proof(Order { market: [3, 0, 0, 0], ..honest }, paid, &tx, &ZERO)),
        ("another transaction", proof(honest, paid, &[1; 4], &ZERO)),
        ("another place among the claims", proof(honest, paid, &tx, &[1; 4])),
    ] {
        assert!(matches!(taken(&o), Err(StepError::Refused)), "{what}");
    }
    // The keys are the receiver's: a program that says orders were signed is one of its choice.
    let others = ClosingKeys { orders: vec![descriptor("cpmm").digest()], ..keys.clone() };
    assert!(matches!(book.run(&INST, &others, &s.batch, &[Shown::Traded(of, &s.claim, &s.leg)]), Err(StepError::Refused)));
}

/// What a receiver holds: one hiding proof, the roots, the keys and the entries. It is of no other roots, and of no claims.
#[test]
fn a_closed_swap_is_one_proof() {
    let (book, keys, s) = (closing_book(), keys(), swap(true));
    let flows = Flows { deposits: s.batch.deposits.clone(), exits: s.batch.exits.clone() };
    let t = std::time::Instant::now();
    let z = book.prove(&INST, &keys, &s.batch, &s.shown(), E80, [3; 32]).unwrap();
    println!("proved in {:.1?}, {} bytes", t.elapsed(), z.proof.byte_len());
    let ok = |pre: &Root, left: &[Root], by: &Flows, z: &ClosingZk| book.verify(&INST, &keys.digest(), pre, left, by, E80, z).is_ok();
    let t = std::time::Instant::now();
    assert!(ok(&s.pre, &[], &flows, &z));
    println!("checked in {:.1?}", t.elapsed());
    assert!(!ok(&z.post, &[], &flows, &z));
    assert!(!ok(&s.pre, &s.batch.claims, &flows, &z));
    assert!(!ok(&s.pre, &[], &Flows::default(), &z));
    assert!(!ok(&s.pre, &[], &flows, &ClosingZk { acts: z.acts + 1, ..z.clone() }));
}
