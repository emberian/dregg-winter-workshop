// SPDX-License-Identifier: AGPL-3.0-or-later
//! Swaps whose market's leg is shown by a proof, and whose buyer signed its own leg or an order, and ledgers inside ledgers, closed with the proofs into one that leaves no claim.
use dsig_solana_wire::claim_run::child::name;

use super::super::child::{Code, entry, landing};
use super::super::fold::{ROOMS, fold_book};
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
fn verifier_dir() -> std::path::PathBuf {
    std::env::var_os("SSQ_VERIFIER_DIR").map_or_else(|| concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm", "/artifacts/sem_vm/verifier").into(), Into::into)
}

fn descriptor(name: &str) -> Descriptor {
    let path = verifier_dir().join(name).join("verifier.desc");
    Descriptor::from_bytes(&std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e} (scripts/emit-all panzk/verifier)", path.display()))).unwrap()
}

/// The tree that the emitted root has as a constant, with the descriptors of executions that are there.
fn keys() -> Keys {
    Keys::read(&verifier_dir()).unwrap()
}

// The first stretch consumes the batch. Every subsequent stretch consumes
// the previous closing, even for just one call. Check the installed shapes
// before spending time proving the mixed batch.
#[test]
fn sparse_execution_fits_beside_a_batch_and_a_closing() {
    let demand = |name: &str| FixedDemand::of(&descriptor(name)).unwrap();
    let evidence = demand("sbpf-evidence");
    let cap = room();
    for name in ROOMS.into_iter().chain([SHAPE]) {
        let pair = evidence.pair(demand(name), &cap);
        assert_eq!(pair.excess(&cap), None, "sparse evidence with {name}: {pair:?}");
    }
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

/// A swap, proved: the ledger's root before it, the ledger after, the batch's proof, the claim of the market's leg and the proof that shows it; and when the buyer signed an order, the proof of its leg.
struct Swap {
    pre: Root,
    after: Ledger,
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
fn swap_batch(by_order: bool) -> (Root, Batch, ProvenLeg, Option<OrdersLegs>) {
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
        let filled = Filled { key: BUYER, commitment: ZERO, vk: buyer.vk(), order, limit: None, paid: out.paid[0], slot: b.ledger().slot, signature };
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
    (pre, b, leg, orders)
}

fn swap(by_order: bool) -> Swap {
    let (pre, b, leg, orders) = swap_batch(by_order);
    let claim = b.claims().last().unwrap().clone();
    let (batch, after) = b.prove_child("small", [9; 32]).unwrap();
    Swap { pre, after, batch, claim, leg, orders }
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

    let heap = book.arena(&INST, &keys, &s.batch, &shown).unwrap();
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

/// An account whose key is of the kind that says where its legs are takes no proof that does not: a market's good proof shows a leg of it in neither lane, and a leg of the market's own account is
/// not shown by the lane that asks for the place.
#[test]
fn a_proof_that_names_no_place_shows_no_leg_that_needs_one() {
    let (book, keys, s) = (closing_book(), keys(), swap(false));
    assert!(book.run(&INST, &keys, &s.batch, &[Shown::Proven(&s.claim, &s.leg)]).is_ok());
    assert!(matches!(book.run(&INST, &keys, &s.batch, &[Shown::Bound(&s.claim, &s.leg)]), Err(StepError::Refused)));
    assert_ne!(market().vk(), market().bound_vk());
    let Claim::Leg { commitment, moves, before, .. } = &s.claim else { panic!("the market's leg") };
    let mut there = account(&market().bound_vk(), before);
    if let Account::Vk(v) = &mut there {
        v.port = vec![(NATIVE, 0), (TOKEN, pool().holds()[1] as i128)];
    }
    let buyer = Signers::new([1; 32]);
    let mut b = Batch::new(INST, &Ledger::genesis(vec![(POOL, there), (BUYER, account(&buyer.vk(), &ZERO))], &[]).unwrap());
    b.deposit(POOL, pool().holds()[0]).unwrap();
    // One deposit to a batch.
    let mut b = Batch::new(INST, b.ledger());
    b.deposit(BUYER, 50_000).unwrap();
    let salt = [7, 0, 0, 0];
    let tx = tx_of(&salt, &[], [BUYER, POOL].into_iter());
    let pays = Moves { lamports: -moves.lamports, asset: TOKEN, amount: -moves.amount };
    let signature = buyer.sign(0, &b.leg_digest(&tx, &BUYER, &ZERO, &pays).unwrap()).unwrap();
    let legs = vec![
        StepLeg { key: BUYER, commitment: ZERO, moves: pays, auth: Auth::Signed(signature) },
        StepLeg { key: POOL, commitment: *commitment, moves: *moves, auth: Auth::Claimed },
    ];
    b.transaction(&Transaction { salt, legs, ..Transaction::default() }).unwrap();
    let claim = b.claims()[0].clone();
    let batch = b.prove_child("small", [9; 32]).unwrap().0;
    for shown in [Shown::Proven(&claim, &s.leg), Shown::Bound(&claim, &s.leg)] {
        assert!(matches!(book.run(&INST, &keys, &batch, &[shown]), Err(StepError::Refused)));
    }
    assert!(book.run(&INST, &keys, &batch, &[Shown::Left]).is_ok());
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
        let filled = Filled { key: BUYER, commitment: ZERO, vk: buyer.vk(), order, limit: None, paid, slot: 0, signature };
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
    let others = Keys::new(descriptor("fold"), descriptor(SHAPE), descriptor("cpmm"), descriptor(RIGHTS), ROOMS.map(descriptor));
    assert!(matches!(book.run(&INST, &others, &s.batch, &[Shown::Traded(of, &s.claim, &s.leg)]), Err(StepError::Refused)));
}

/// The market's account issues a right to the buyer, who pays for it, and both sign. The proof of the transaction's rights shows its five claims, and nothing is left. Left, they stay claims. A proof for another place among the
/// claims, of another transaction, for another instance or of a shape that the keys do not have is refused, and so is a word for more or fewer claims than it shows.
#[test]
fn a_transaction_of_rights_closes_with_its_proof() {
    use super::super::rights_proof::{self, RightsTx, Signed, said};
    use super::super::StepRightsBook;
    let (book, keys) = (closing_book(), keys());
    let (issuer, buyer) = (Signers::new([4; 32]), Signers::new([1; 32]));
    let from = Ledger::genesis(vec![(POOL, account(&issuer.vk(), &ZERO)), (BUYER, account(&buyer.vk(), &ZERO))], &[]).unwrap();
    let made = |inst: Root, units: i64| {
        let mut b = Batch::new(inst, &from);
        b.deposit(BUYER, 50_000).unwrap();
        let leg = |key, n| StepLeg { key, commitment: ZERO, moves: Moves::lamports(n), auth: Auth::Claimed };
        let mut rights = StepRightsBook::default();
        rights.issue(POOL, 3, BUYER, units).unwrap();
        let t = RightsTx::new(1, vec![], vec![leg(BUYER, -700), leg(POOL, 700)], rights, 0).unwrap();
        t.append(&mut b).unwrap();
        let claims = b.claims().to_vec();
        assert_eq!(claims.len(), 5);
        let signed: Vec<_> = [&issuer, &buyer].iter().zip(&claims).map(|(k, c)| Signed { by: k.sign(0, &said(&inst, c, 9).unwrap()).unwrap(), until: 9 }).collect();
        let proof = |prior: Root| rights_proof::prove(&inst, &prior, &t, &claims, &[], &signed, [8; 32]).unwrap();
        let (here, there) = (proof(ZERO), proof([1; 4]));
        let shape = descriptor(RIGHTS);
        (b, RightsLegs { claims: 5, shape: shape.clone(), proof: here }, RightsLegs { claims: 5, shape, proof: there })
    };
    let (b, legs, elsewhere) = made(INST, 6);
    let batch = b.prove_child("open", [9; 32]).unwrap().0;
    let mut whole = stated(batch.statement());
    let left = book.run(&INST, &keys, &batch, &[Shown::Left; 5]).unwrap();
    assert_eq!(stated(&left.statement), whole);
    whole.3[1..5].copy_from_slice(&ZERO);
    let exec = book.run(&INST, &keys, &batch, &[Shown::Rights(&legs)]).unwrap();
    assert_eq!(stated(&exec.statement), whole);
    for (r, lanes) in book.program.regions().iter().zip(&exec.activation_counts) {
        println!("closing rights {:<20} {lanes:>6} lanes of {:>4} words", r.name, r.system.word_count);
    }
    assert!(SemTileCounts::of(&exec).fits(&room()));
    let refused = |what: &str, keys: &Keys, shown: &[Shown<'_>]| assert!(matches!(book.run(&INST, keys, &batch, shown), Err(StepError::Refused | StepError::Shape(_))), "{what}");
    refused("another place among the claims", &keys, &[Shown::Rights(&elsewhere)]);
    refused("another transaction", &keys, &[Shown::Rights(&made(INST, 7).1)]);
    refused("another instance", &keys, &[Shown::Rights(&made([11, 22, 33, 45], 6).1)]);
    refused("fewer claims than it shows", &keys, &[Shown::Rights(&RightsLegs { claims: 4, ..legs.clone() }), Shown::Left]);
    // The keys are the receiver's: a proof of orders is none of rights, and the other way.
    let others = Keys::new(descriptor("fold"), descriptor(SHAPE), descriptor(RIGHTS), descriptor(ORDERS), ROOMS.map(descriptor));
    refused("keys that have it for something else", &others, &[Shown::Rights(&legs)]);
    // It is no batch: nobody passes it off as one, under its own number or a room's.
    for key in [RIGHTS_KEY, RIGHTS_KEY + 1] {
        let child = Child { proof: legs.proof.clone(), key, claims: vec![], deposits: vec![], exits: vec![] };
        assert!(book.run(&INST, &keys, &child, &[]).is_err(), "a proof of rights for a batch, as key {key}");
    }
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

/// The accounts of the ledgers inside, each in the one above it.
const IN: Root = [6, 6, 6, 6];
const DEEP: Root = [61, 6, 6, 6];

/// What a ledger inside is here: its legs are shown by proofs under these keys.
fn code() -> Code {
    Code { tree: keys().digest() }
}

/// A batch of the ledger at `key`, settled in the batch `b` of the one above by a transaction with the account of `who`, whose one-time key signs number `n` of its messages; `gets` is what that account gains, and
/// the rest is the fee. The claim, and what shows it but the proof.
fn settled(b: &mut Batch, key: Root, inside: &Batch, deposits: Vec<Crossing>, who: &Signers, n: u64, gets: i64, fee: u64) -> (Claim, Settles) {
    let s = Settles { key, number: n, touched: vec![key, BUYER], deposits, exits: inside.exits().to_vec() };
    let moves = Moves::lamports(gets);
    let signature = who.sign(n, &b.leg_digest(&s.tx(), &BUYER, &ZERO, &moves).unwrap()).unwrap();
    let leg = StepLeg { key: BUYER, commitment: ZERO, moves, auth: Auth::Signed(signature) };
    let before = b.claims().len();
    b.transaction(&s.transaction(inside.ledger().root(), vec![leg], fee).unwrap()).unwrap();
    assert_eq!(b.claims().len(), before + 1, "the ledger's own leg alone is a claim");
    (b.claims()[before].clone(), s)
}

/// The buyer pays 900 of its lamports into a ledger inside, and 40 come out of that at once, 30 for its account here and 10 for Solana. The proof of the ledger's batch shows the leg, and nothing is left. Every word
/// that the lane reads is checked by the program itself; and a good proof of another batch, of another ledger of the same code, or of one that leaves a claim shows nothing.
#[test]
fn a_ledger_inside_closes_with_its_proof() {
    let (book, keys, buyer) = (closing_book(), keys(), Signers::new([1; 32]));
    let sol = [99, 1, 2, 3];
    let empty = Ledger::genesis(vec![(BUYER, account(&buyer.vk(), &ZERO))], &[]).unwrap();
    let above = Ledger::genesis(vec![(BUYER, account(&buyer.vk(), &ZERO)), (IN, account(&code().vk(), &empty.root()))], &[]).unwrap();
    let mut b = Batch::new(INST, &above);
    b.deposit(BUYER, 50_000).unwrap();
    // What the ledger does. `signed`: its holder's leg is in the proof, and else a claim.
    let inside = |inst: Root, n: u64, signed: bool| {
        let mut c = Batch::new(inst, &empty);
        c.deposit_back(BUYER, n, BUYER).unwrap();
        let exits = vec![landing(BUYER, 30), Crossing::value(sol, 10)];
        let (salt, moves) = ([4; 4], Moves::lamports(-40));
        let digest = c.leg_digest(&tx_of(&salt, &exits, [BUYER].into_iter()), &BUYER, &ZERO, &moves).unwrap();
        let auth = if signed { Auth::Signed(buyer.sign(0, &digest).unwrap()) } else { Auth::Claimed };
        c.transaction(&Transaction { salt, legs: vec![StepLeg { key: BUYER, commitment: ZERO, moves, auth }], exits, ..Transaction::default() }).unwrap();
        c
    };
    let one = name(&INST, &IN);
    let c = inside(one, 900, true);
    let (claim, settles) = settled(&mut b, IN, &c, vec![entry(BUYER, 900, &BUYER)], &buyer, 0, -875, 5);
    assert_eq!(b.exits(), [Crossing::value(sol, 10)], "what lands stays here");
    let proved = |c: Batch, seed: u8| c.prove_child("open", [seed; 32]).unwrap().0;
    let by = BelowLeg { settles, program: Code::program(), span: proved(c, 11) };
    let batch = proved(b, 12);
    let shown = [Shown::Below(&claim, &by)];
    let exec = book.run(&INST, &keys, &batch, &shown).unwrap();
    for (r, lanes) in book.program.regions().iter().zip(&exec.activation_counts) {
        println!("closing {:<20} {lanes:>6} lanes of {:>4} words", r.name, r.system.word_count);
    }
    let mut whole = stated(batch.statement());
    whole.3[1..5].copy_from_slice(&ZERO);
    assert_eq!(stated(&exec.statement), whole);

    let heap = book.arena(&INST, &keys, &batch, &shown).unwrap();
    let name_ = keys.digest();
    let ok = |heap: Vec<u64>| book.execute(&INST, &name_, above.root(), heap).is_ok_and(|e| e.statement.outcome == SemOutcome::Ok);
    assert!(ok(heap.clone()));
    let at = 2 * heap[2] as usize + 4;
    let [base, touched, deposits, exits] = [at, at + 16, at + 20, at + 22].map(|i| 2 * heap[i] as usize);
    let out = base + 2 * heap[base + 9] as usize;
    for (what, i) in [
        ("where the proof is", at),
        ("the number of its key", at + 1),
        ("how many keys", at + 3),
        ("the program", at + 4),
        ("the account", at + 8),
        ("the number of the settlement", at + 12),
        ("the count", at + 13),
        ("the slot", at + 14),
        ("which account it is", at + 15),
        ("how many accounts", at + 17),
        ("the account that gets what lands", at + 18),
        ("how many entries", at + 21),
        ("how many exits", at + 23),
        ("what is owed", at + 24),
        ("an account", touched + 5),
        ("an entry's receiver", deposits),
        ("an entry's amount", deposits + 9),
        ("an entry's kind", deposits + 10),
        ("who lands", exits + 1),
        ("that it lands", exits + 4),
        ("what lands", exits + 9),
        ("what is owed after the one that goes up", exits + 16 + 13),
        ("what goes up", exits + 16 + 9),
        ("the name in the out record", out + 1),
        ("the root before", out + 4 + 4),
        ("the root after", out + 4 + 11),
        ("the ledger", out + 4 + 15),
    ] {
        let mut heap = heap.clone();
        heap[i] ^= 1;
        assert!(!ok(heap), "{what}");
    }
    // The orders' key for the ledger's: a proof of it is of no batch, whatever it says.
    let mut other = heap.clone();
    other[at + 1] = ORDERS_KEY as u64;
    assert!(!ok(other));

    for (what, c) in [("another batch", inside(one, 901, true)), ("another ledger", inside(name(&INST, &DEEP), 900, true)), ("a claim that is left", inside(one, 900, false))] {
        let wrong = BelowLeg { span: proved(c, 13), ..by.clone() };
        assert!(matches!(book.run(&INST, &keys, &batch, &[Shown::Below(&claim, &wrong)]), Err(StepError::Refused)), "{what}");
    }
}

/// Three open proofs fit together, and beside them no fourth, even a small one: it has no room in the arena. Two open ones and two small ones fit.
/// Where the verifier's lanes run out, the last leg is left for the next closing. Take the first two legs requested, in reverse claim order, and check
/// the remaining statement and proof.
#[test]
fn a_ledger_inside_closes_with_its_proof_beside_another() {
    let (book, keys, buyer) = (closing_book(), keys(), Signers::new([1; 32]));
    let mut ledger = Ledger::genesis(vec![(BUYER, account(&buyer.vk(), &ZERO))], &[]).unwrap();
    let above = Ledger::genesis(vec![(BUYER, account(&buyer.vk(), &ZERO)), (IN, account(&code().vk(), &ledger.root()))], &[]).unwrap();
    let mut b = Batch::new(INST, &above);
    b.deposit(BUYER, 5_000).unwrap();
    let mut legs = Vec::new();
    for n in 0..4 {
        let mut c = Batch::new(name(&INST, &IN), &ledger);
        c.deposit_back(BUYER, 900, BUYER).unwrap();
        let (claim, settles) = settled(&mut b, IN, &c, vec![entry(BUYER, 900, &BUYER)], &buyer, n, -900, 0);
        let (span, post) = c.prove_child(if n % 2 == 1 { "small" } else { "open" }, [31 + n as u8; 32]).unwrap();
        ledger = post;
        legs.push((claim, BelowLeg { settles, program: Code::program(), span }));
    }
    let batch = b.prove_child("open", [38; 32]).unwrap().0;
    let of = |order: [usize; 3]| order.map(|i| (i, &legs[i].0, &legs[i].1));
    let wanted = of([2, 0, 1]);
    // Reserve exactly three open blocks. The actual room has space for no small one beside them either.
    let mut tight = room();
    tight.arena_words = 3 * keys.get(batch.key).unwrap().block_words();
    assert_eq!(below_limit(&tight, &keys, &batch, &[wanted[0]; 3]).unwrap(), 2);
    assert_eq!(below_limit(&room(), &keys, &batch, &wanted).unwrap(), 2);
    // One open ledger and two small ones have space in the arena.
    let lanes = of([2, 1, 3]);
    assert_eq!(below_limit(&room(), &keys, &batch, &lanes).unwrap(), 3);
    let shown = legs.iter().enumerate().map(|(i, (claim, by))| if i == 0 { Shown::Left } else { Shown::Below(claim, by) }).collect::<Vec<_>>();
    let counts = SemTileCounts::of(&book.run(&INST, &keys, &batch, &shown).unwrap());
    assert!(counts.fits(&room()), "{counts:?}");
    let (closed, used) = book.prove_below(&INST, &keys, &batch, &lanes, [39; 32]).unwrap();
    assert_eq!((used, &closed.claims), (3, &vec![batch.claims[0]]));
    closed.holds().unwrap();
    // With one lane less than those three take, the last of them stays.
    let mut fewer = room();
    fewer.activations[5] = counts.activations[5] - 1;
    let (_, exec, used) = book.run_below(&fewer, &INST, &keys, &batch, &lanes).unwrap();
    assert!(used == 2 && SemTileCounts::of(&exec).fits(&fewer));
    assert!(book.prove_below(&INST, &keys, &batch, &[wanted[0]; 2], [35; 32]).is_err());
    let wrong = [wanted[0], (0, &legs[0].0, &legs[1].1)];
    assert!(matches!(book.prove_below(&INST, &keys, &batch, &wrong, [36; 32]), Err(StepError::Refused)));
    let (closed, used) = book.prove_below(&INST, &keys, &batch, &wanted, [37; 32]).unwrap();
    assert_eq!(used, 2);
    assert_eq!(closed.claims, [batch.claims[1], batch.claims[3]]);
    let mut expected = stated(batch.statement());
    expected.3[1..5].copy_from_slice(&chain(&closed.claims));
    assert_eq!(stated(closed.statement()), expected);
    closed.holds().unwrap();
}

/// A ledger inside a ledger inside this one, over two batches: lamports go down both, and come up again to an account here and to Solana. The middle one's batch is closed over the proof of the lowest, and the first
/// one's over that closing; two such are folded; and the fold states what the two batches did, with no claim, for whoever checks the one proof.
#[test]
fn ledgers_inside_ledgers_are_one_proof() {
    let (book, keys, buyer) = (closing_book(), keys(), Signers::new([1; 32]));
    let (sol, holder) = ([99, 1, 2, 3], account(&buyer.vk(), &ZERO));
    let (one, two) = (name(&INST, &IN), name(&name(&INST, &IN), &DEEP));
    let low = Ledger::genesis(vec![(BUYER, holder.clone())], &[]).unwrap();
    let mid = Ledger::genesis(vec![(BUYER, holder.clone()), (DEEP, account(&code().vk(), &low.root()))], &[]).unwrap();
    let top = Ledger::genesis(vec![(BUYER, holder), (IN, account(&code().vk(), &mid.root()))], &[]).unwrap();
    let small = |b: Batch, seed: u8| b.prove_child("small", [seed; 32]).unwrap().0;
    let closed = |what: &str, inst: &Root, batch: Batch, claim: Claim, settles: Settles, span: Child, seed: u8| {
        let batch = batch.prove_child("open", [seed; 32]).unwrap().0;
        let by = BelowLeg { settles, program: Code::program(), span };
        let t = std::time::Instant::now();
        let c = book.prove_child(inst, &keys, &batch, &[Shown::Below(&claim, &by)], [seed; 32]).unwrap();
        println!("{what}: closed in {:.1?}, {} bytes", t.elapsed(), c.proof.proof.to_bytes().len());
        assert!(c.claims.is_empty() && c.statement().outs[1..5] == ZERO);
        c.holds().unwrap();
        c
    };

    // Down: 5,000 come in, 900 of them go into the first ledger and 300 of those into the second.
    let mut g = Batch::new(two, &low);
    g.deposit_back(BUYER, 300, BUYER).unwrap();
    let mut c = Batch::new(one, &mid);
    c.deposit_back(BUYER, 900, BUYER).unwrap();
    let (gc, gs) = settled(&mut c, DEEP, &g, vec![entry(BUYER, 300, &BUYER)], &buyer, 0, -300, 0);
    let mut b = Batch::new(INST, &top);
    b.deposit(BUYER, 5_000).unwrap();
    let (cc, cs) = settled(&mut b, IN, &c, vec![entry(BUYER, 900, &BUYER)], &buyer, 0, -900, 0);
    let ledgers = [b.ledger(), c.ledger(), g.ledger()].map(Clone::clone);
    let inner = closed("the middle ledger", &one, c, gc, gs, small(g, 21), 22);
    let first = closed("the first batch", &INST, b, cc, cs, inner, 23);

    // Up: 100 of the lowest one's go through the middle to Solana, and 200 of the middle one's land here, less a fee of 5.
    let leaves = |b: &mut Batch, n: u64, exits: Vec<Crossing>| {
        let moves = Moves::lamports(-(exits.iter().map(|x| x.n as i64).sum::<i64>()));
        let digest = b.leg_digest(&tx_of(&[5; 4], &exits, [BUYER].into_iter()), &BUYER, &ZERO, &moves).unwrap();
        let leg = StepLeg { key: BUYER, commitment: ZERO, moves, auth: Auth::Signed(buyer.sign(n, &digest).unwrap()) };
        b.transaction(&Transaction { salt: [5; 4], legs: vec![leg], exits, ..Transaction::default() }).unwrap();
    };
    let mut g = Batch::new(two, &ledgers[2]);
    leaves(&mut g, 0, vec![Crossing::value(sol, 100)]);
    let mut c = Batch::new(one, &ledgers[1]);
    let (gc, gs) = settled(&mut c, DEEP, &g, vec![], &buyer, 1, 0, 0);
    leaves(&mut c, 2, vec![landing(BUYER, 200)]);
    let mut b = Batch::new(INST, &ledgers[0]);
    let (cc, cs) = settled(&mut b, IN, &c, vec![], &buyer, 1, 195, 5);
    assert_eq!(b.exits(), [Crossing::value(sol, 100)]);
    let after = b.ledger().root();
    let inner = closed("the middle ledger", &one, c, gc, gs, small(g, 24), 25);
    let second = closed("the second batch", &INST, b, cc, cs, inner, 26);

    let t = std::time::Instant::now();
    let all = fold_book().prove_child(&INST, &keys, &[&first, &second], [27; 32]).unwrap();
    println!("both batches: folded in {:.1?}", t.elapsed());
    all.holds().unwrap();
    let s = all.statement();
    assert_eq!((s.pre_root, s.settled_root, s.outs[1..5].to_vec()), (top.root(), after, ZERO.to_vec()));
    assert_eq!((all.deposits.len(), &all.exits[..]), (1, &[Crossing::value(sol, 100)][..]));
    // A closing over the fold has nothing to show, and states the same.
    assert_eq!(stated(&book.run(&INST, &keys, &all, &[]).unwrap().statement), stated(s));
}

/// A root over a fold of two batches that leave claims: its statement is the span's of the two, the machine that L1 runs takes the proof under the room's key, and refuses it with a word changed. A root of other
/// keys makes no proof.
#[test]
fn a_root_is_checked_as_l1_checks() {
    use super::super::fold::{FoldBook, ROOT};
    use super::super::l1::{Opening1, Programs, tests::check_in};
    let sem_vm = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm", "/artifacts/sem_vm"));
    let keys = keys();
    let root = FoldBook::read_root(sem_vm, &keys).unwrap();
    let first = swap(false);
    // The batch of a swap, whose claim is left, and a tick after it.
    let two = first.after.clone();
    let mut t = Batch::new(INST, &two);
    t.tick();
    let second = t.prove_child("open", [32; 32]).unwrap().0;
    let both = fold_book().prove_child(&INST, &keys, &[&first.batch, &second], [31; 32]).unwrap();
    assert_eq!(both.claims.len(), 1);
    let t = std::time::Instant::now();
    let p = root.prove_l1(&INST, &keys, &both, Opening1::EVERYDAY, [33; 32]).unwrap();
    println!("proved in {:.1?}", t.elapsed());
    let s = both.statement();
    assert_eq!((&p.statement.args[..], p.statement.pre_root, p.statement.settled_root, &p.statement.outs), (&s.args[..4], s.pre_root, s.settled_root, &s.outs));
    p.verify().unwrap();
    let programs = Programs::read(&sem_vm.join("solana_squared_l1"), ROOT).unwrap();
    let (key, words) = (p.key(&programs).unwrap(), p.words().unwrap());
    println!("{} bytes for L1, a key of {} and a book of {}", 8 * words.len(), 8 * key.len(), 8 * programs.book.len());
    println!("checked: {:?}", check_in(&key, &programs.book, &words, 1_300_000, None).unwrap());
    for at in [words.len() / 5, words.len() / 2, words.len() - 9] {
        let mut words = words.clone();
        words[at] ^= 1;
        assert!(check_in(&key, &programs.book, &words, 1_300_000, None).is_err(), "word {at}");
    }
    let others = Keys::new(descriptor("fold"), descriptor(SHAPE), descriptor(ORDERS), descriptor(RIGHTS), [descriptor("open"), descriptor("small")]);
    assert!(root.prove_l1(&INST, &others, &both, Opening1::EVERYDAY, [33; 32]).is_err());
    assert!(fold_book().prove_l1(&INST, &keys, &both, Opening1::EVERYDAY, [33; 32]).is_err());
}

/// The receiver checks only its own public boundary, the pinned root key
/// and the reduction. No orders or program proof are passed to it.
#[test]
fn a_program_closes_before_the_recursive_root() {
    use super::super::fold::{FoldBook, ROOT};
    use super::super::l1::{Opening1, Programs, tests::check_in};
    use super::super::span::recursive::{Discharge, RootStatement, Settlement, registration};
    use dsig_solana_wire::bridge_vault::RootPublicFrame;
    use dsig_solana_wire::ssqbdec1::Frame;

    let dir = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm", "/artifacts/sem_vm"));
    let keys = keys();
    let root = FoldBook::read_root(dir, &keys).unwrap();
    let (_, b, leg, _) = swap_batch(false);
    let tape = b.proving_tape();
    let mut public = RootStatement::from_told(&tape.told().unwrap()).unwrap();
    assert_ne!(public.claims, ZERO);
    let frame: Frame = RootPublicFrame {
        pre_root: public.pre,
        post_root: public.post,
        inputs_chain: public.inputs,
        exits_root: public.exits,
        ..Default::default()
    }.to_decider_words(INST, 0, [0; 6]).into_iter()
        .flat_map(u64::to_le_bytes).collect::<Vec<_>>().try_into().unwrap();
    let opening = Opening1::EVERYDAY;
    let prove = |proofs: &[Discharge<'_>]| {
        let mut n = 0u8;
        Settlement::prove_closed(root, &keys, opening, &frame, [(&tape, "small", proofs)], || {
            n += 1;
            [n; 32]
        })
    };
    let one = Discharge::Program(&leg);
    assert!(prove(&[]).is_err());
    assert!(prove(&[one, one]).is_err());
    let mut wrong = leg.clone();
    wrong.key.terms[0] ^= 1;
    assert!(prove(&[Discharge::Program(&wrong)]).is_err());
    let (receipt, told) = prove(&[one]).unwrap();
    assert!(told.claims.is_empty());
    let vk = registration().to_mosvk_bytes();
    assert!(receipt.verify_closed(root, &keys, opening, &public, &frame, &vk).is_err());
    public.claims = ZERO;
    receipt.verify_closed(root, &keys, opening, &public, &frame, &vk).unwrap();
    let programs = Programs::read(&dir.join("solana_squared_l1"), ROOT).unwrap();
    let key = receipt.last.key(&programs).unwrap();
    let words = receipt.last.words().unwrap();
    check_in(&key, &programs.book, &words, 1_300_000, None).unwrap();
    public.post[0] ^= 1;
    assert!(receipt.verify_closed(root, &keys, opening, &public, &frame, &vk).is_err());
}

/// A single open batch, two independently keyed venues and one signed order
/// per venue. Each closing removes one contiguous pair of claims. Only the
/// final root is presented to the same verifier used by the vault.
#[test]
fn signed_clmm_and_orderbook_settle_in_one_root() {
    use super::super::claims::stripped;
    use super::super::fold::{FoldBook, ROOT};
    use super::super::l1::{Opening1, Programs, tests::check_in};
    use super::super::span::recursive::{Discharge, RootStatement, Settlement, registration};
    use crate::solana_squared::evidence::{Proof, StepChain, World};
    use crate::solana_squared::fission_child::{CLMM, ORDERBOOK, ProvedPool, key_of};
    use crate::solana_squared::fission_clmm::{ClmmKey, ClmmOrder, ClmmPool, Tick};
    use crate::solana_squared::fission_lob::{LobOp, Answer, LobKey, Orderbook, SCALE, Slot};
    use dsig_solana_wire::bridge_vault::RootPublicFrame;
    use dsig_solana_wire::ssqbdec1::Frame;

    let of = StepChain { id: [7; 50], profile: E80, solana: None, floors: None };
    let inst = of.instance();
    let buyer = Signers::new([1; 32]);
    let venues = [POOL, [3, 0, 0, 0]];
    let shapes = [CLMM, ORDERBOOK].map(descriptor);
    let names = shapes.each_ref().map(Descriptor::digest);
    assert_ne!(names[0], names[1]);
    let world = World { venue_shapes: Some(names), ..World::default() };
    let pool_key = PoolKey { terms: TERMS, asset: TOKEN };
    let clmm = ClmmPool {
        reserves: pool(), sqrt_price: 1 << 64, liquidity: 3_000_000, tick: 0,
        ticks: vec![
            Tick { sqrt_price: 1 << 63, net: 3_000_000 },
            Tick { sqrt_price: (1u128 << 64) + (1 << 54), net: -2_000_000 },
            Tick { sqrt_price: 2 << 64, net: -1_000_000 },
        ],
    };
    let mut book = Orderbook::EMPTY;
    for i in 0..2 {
        book.slots[i] = Slot { maker: 1, price: SCALE + i as u64, qty: 9_000, ask: true, seq: i as u64, owed: 0 };
        book.reserves.tokens += book.slots[i].qty;
        book.next += 1;
    }
    assert!(book.backed());
    let before = [clmm.commitment(), book.commitment()];
    let holds = [clmm.holds(), book.holds()];
    let mut genesis = vec![(BUYER, account(&buyer.vk(), &ZERO))];
    for i in 0..2 {
        let mut hot = account(&key_of(&pool_key, names[i]).vk(), &before[i]);
        let Account::Vk(v) = &mut hot else { unreachable!() };
        v.port = vec![(NATIVE, 0), (TOKEN, i128::from(holds[i][1]))];
        genesis.push((venues[i], hot));
    }
    let mut funded = Batch::new(inst, &Ledger::genesis(genesis, &[]).unwrap());
    funded.deposit(venues[0], holds[0][0]).unwrap();
    let mut b = Batch::new(inst, funded.ledger());
    b.deposit(BUYER, 50_000).unwrap();
    let ask = Ask { sell: false, amount: 10_000, least: 1 };
    let bounds = [2u128 << 64, u128::from(SCALE + 1)];
    let clmm_order = ClmmOrder { ask, limit: Some(bounds[0]) };
    let take = LobOp::Take { ask, limit: Some(SCALE + 1) };
    let (c, cl) = ProvedPool::prove_clmm(&ClmmKey { terms: TERMS, asset: TOKEN }, names[0], &clmm, &[clmm_order], [2; 32]).unwrap();
    let (o, ob) = ProvedPool::prove_orderbook(&LobKey { terms: TERMS, asset: TOKEN, makers: vec![] }, names[1], &book, &[take], [3; 32]).unwrap();
    assert!(c.steps > 1 && o.steps > 1);
    let Answer::Paid(paid) = o.answers[0] else { unreachable!() };
    let keys = keys();
    let mut pairs = Vec::new();
    let mut proofs = Vec::new();
    for (i, (leg, com, gained, paid)) in [(cl, c.after.commitment(), c.gained, c.paid[0]), (ob, o.after.commitment(), o.gained, paid)].into_iter().enumerate() {
        assert!(paid > 0);
        let order = Order { market: venues[i], asset: TOKEN, sell: false, amount: ask.amount, least: ask.least, fee: 25, last: 9 };
        let nonce = i as u64;
        let limit = Some(bounds[i]);
        let signature = buyer.sign(nonce, &order.said_with_limit(&inst, &BUYER, nonce, limit)).unwrap();
        let owner = Filled { key: BUYER, commitment: ZERO, vk: buyer.vk(), order, limit, paid, slot: b.ledger().slot, signature };
        let legs = vec![
            StepLeg { key: BUYER, commitment: ZERO, moves: order.moves(paid).unwrap(), auth: Auth::Claimed },
            StepLeg { key: venues[i], commitment: com, moves: Moves { lamports: gained[0], asset: TOKEN, amount: gained[1] }, auth: Auth::Claimed },
        ];
        let t = Transaction { salt: [42, nonce, 0, 0], legs, fee: order.fee, ..Transaction::default() };
        let tx = t.digest();
        b.transaction(&t).unwrap();
        let claim = b.claims().last().unwrap();
        let venue = [CLMM, ORDERBOOK][i];
        let by = leg.proven_venue(venue, &shapes[i], claim).unwrap();
        let mut changed = leg.clone();
        let bytes = std::sync::Arc::make_mut(&mut changed.proof);
        let at = bytes.len() / 2;
        bytes[at] ^= 1;
        assert!(changed.proven_venue(venue, &shapes[i], claim).is_err());
        proofs.push(Proof::Ordered(Box::new(owner.clone())));
        proofs.push(Proof::ProvedPool(Box::new(leg)));
        let proof = orders::prove(&inst, &tx, &ZERO, &[owner], [8 + i as u8; 32]).unwrap();
        pairs.push((OrdersLegs { shape: keys.orders().clone(), proof }, by));
    }
    assert!(stripped(&world, &of, b.claims(), &proofs).unwrap().is_empty());
    assert!(stripped(&world, &of, b.claims(), &proofs[..3]).is_err());
    let swapped = World { venue_shapes: Some([names[1], names[0]]), ..World::default() };
    assert!(stripped(&swapped, &of, b.claims(), &proofs).is_err());
    let tape = b.proving_tape();
    let ds: Vec<_> = pairs.iter().map(|(o, p)| Discharge::Orders(o, p)).collect();
    assert!(tape.prove_closed_child("open", &keys, &ds[..1], || panic!("missing leg reached the prover")).is_err());

    // Bypass host checks. A missing record fails, leaving it in place
    // retains the open claims, and altering an output inside the arena
    // fails even though the original proof was valid.
    let cb = closing_book();
    let batch = tape.prove_child("open", [4; 32]).unwrap();
    assert!(cb.run(&inst, &keys, &batch, &[]).is_err());
    let skipped = cb.run(&inst, &keys, &batch, &[Shown::Left; 4]).unwrap();
    assert_eq!(skipped.statement.outs[1..5], chain(&batch.claims));
    assert_ne!(skipped.statement.outs[1..5], ZERO);
    for (i, (signed, by)) in pairs.iter().enumerate() {
        // On the untouched batch the second proof starts after the first
        // two claims. In the final proof the first pair is already closed.
        let at = 2 * i;
        let claim = &b.claims()[at + 1];
        let Claim::Leg { tx, .. } = claim else { unreachable!() };
        let Proof::Ordered(filled) = &proofs[at] else { unreachable!() };
        let second;
        let signed = if at == 0 { signed } else {
            let prefix = chain(&batch.claims[..at]);
            let proof = orders::prove(&inst, tx, &prefix, std::slice::from_ref(filled.as_ref()), [6; 32]).unwrap();
            second = OrdersLegs { shape: keys.orders().clone(), proof };
            &second
        };
        let mut shown = [Shown::Left; 3];
        shown[at] = Shown::Traded(signed, claim, by);
        let exec = cb.run(&inst, &keys, &batch, &shown).unwrap();
        let counts = SemTileCounts::of(&exec);
        assert!(counts.fits(&room()), "{counts:?}");
        let other = if at == 0 { &batch.claims[2..] } else { &batch.claims[..2] };
        assert_eq!(exec.statement.outs[1..5], chain(other));
        let heap = cb.arena(&inst, &keys, &batch, &shown).unwrap();
        let record = 2 * heap[2] as usize + 8 * at;
        assert_eq!(heap[record], TRADED);
        let base = 2 * heap[record + 8 + 32] as usize;
        let out = base + 2 * heap[base + 9] as usize + 4;
        for index in [record, out + 11, out + 20, out + 21, out + 22] {
            let mut corrupt = heap.clone();
            if index == record { corrupt[index] = DONE; } else { corrupt[index] ^= 1; }
            assert!(!cb.execute(&inst, &keys.digest(), batch.statement().pre_root, corrupt)
                .is_ok_and(|e| e.statement.outcome == SemOutcome::Ok), "venue {i}, offset {index}");
        }
        for other in [names[1 - i], descriptor(MARKET).digest()] {
            let mut wrong = by.clone();
            wrong.key.shapes[0] = other;
            let mut bad = [Shown::Left; 3];
            bad[at] = Shown::Traded(signed, claim, &wrong);
            assert!(cb.run(&inst, &keys, &batch, &bad).is_err());
        }
    }
    let dir = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm", "/artifacts/sem_vm"));
    let root = FoldBook::read_root(dir, &keys).unwrap();
    let mut public = RootStatement::from_told(&tape.told().unwrap()).unwrap();
    assert_ne!(public.claims, ZERO);
    let frame: Frame = RootPublicFrame {
        pre_root: public.pre, post_root: public.post, inputs_chain: public.inputs, exits_root: public.exits, ..Default::default()
    }.to_decider_words(inst, 0, [0; 6]).into_iter().flat_map(u64::to_le_bytes).collect::<Vec<_>>().try_into().unwrap();
    let opening = Opening1::EVERYDAY;
    let mut n = 10u8;
    let (receipt, told) = Settlement::prove_closed(root, &keys, opening, &frame, [(&tape, "open", ds.as_slice())], || {
        n += 1;
        [n; 32]
    }).unwrap();
    assert!(told.claims.is_empty());
    let vk = registration().to_mosvk_bytes();
    assert!(receipt.verify_closed(root, &keys, opening, &public, &frame, &vk).is_err());
    public.claims = ZERO;
    receipt.verify_closed(root, &keys, opening, &public, &frame, &vk).unwrap();
    let programs = Programs::read(&dir.join("solana_squared_l1"), ROOT).unwrap();
    check_in(&receipt.last.key(&programs).unwrap(), &programs.book, &receipt.last.words().unwrap(), 1_300_000, None).unwrap();
}
