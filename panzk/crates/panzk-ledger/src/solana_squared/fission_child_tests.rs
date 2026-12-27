// SPDX-License-Identifier: AGPL-3.0-or-later
use dsig_binfield::{BinExt192 as E, ChallengeField};

use super::super::step::last_wire::tests::{descriptor, drawn, one_verifier_takes};
use super::*;

fn key() -> PoolKey {
    PoolKey { terms: Terms { fee: Rate { parts: 30, cap: LIMIT }, transfer: Rate { parts: 100, cap: 5_000 } }, asset: 7 }
}

const POOL: Pool = Pool { lamports: 1_000_000_007, tokens: 3_000_000_019, fees: 11, withheld: 5 };

/// `n` orders of both directions, of which every third asks more than the pool pays.
fn asks(n: u64) -> Vec<Ask> {
    (0..n).map(|i| Ask { sell: i % 2 == 1, amount: 1_000 + 77_777 * i, least: if i % 3 == 2 { LIMIT } else { 1 } }).collect()
}

/// The room is what [`ORDERS`] orders take.
#[test]
fn the_room_is_of_its_orders() {
    assert_eq!(SemTileCounts::of(&run(&key(), &POOL, &asks(ORDERS as u64)).unwrap().1), room());
}

/// The verifier that reads the shape of its proof takes the proofs of a pool's orders, of few and of as many as the room has, under one
/// descriptor, and refuses them with a changed word of each kind.
#[test]
fn the_one_verifier_takes_a_pools_orders() {
    for n in [1, ORDERS as u64] {
        let (_, p) = prove(&key(), &POOL, &asks(n), [7; 32]).unwrap();
        p.verify().unwrap();
        one_verifier_takes("cpmm", &p);
    }
}

/// The program of the integer products checks what the native verifier does: when any one value of the run's messages is another and the
/// transcript is drawn again from it, a check of the run's own fails, not only the claims it hands on.
#[test]
fn every_message_of_the_products_is_checked() {
    let (_, p) = prove(&key(), &POOL, &asks(ORDERS as u64), [9; 32]).unwrap();
    let t = p.transcript().unwrap();
    let at = t.runs.iter().position(|r| r.name == "intmul").unwrap();
    // The descriptor's programs are of the header and then of the runs.
    let descriptor = descriptor("cpmm");
    let checks = |streams: &[Vec<u64>; 4]| descriptor.checks(streams).unwrap().swap_remove(1 + at);
    let [absorbed, exposed, exports, trees] = p.streams().unwrap();
    let honest = checks(&[absorbed.clone(), exposed, exports.clone(), trees.clone()]);
    assert!(honest.iter().all(|x| *x == E::ZERO));
    // The run's words before its first draw: its index, the header and the rows' digest, and then the root's value.
    let words = E::WORDS;
    let first = t.runs[at].absorbed + 1 + 6 + 7 + 6 + 4;
    let end = t.runs.get(at + 1).unwrap_or(&t.end).absorbed;
    assert_eq!((end - first) % words, 0);
    println!("intmul: {} checks, {} values sent", honest.len(), (end - first) / words);
    // Seven layers of the first reduction, the step between, six of the second, and one for each segment; the rest state the claims.
    const OWN: usize = 7 + 1 + 6 + 2;
    for i in (first..end).step_by(words) {
        let mut absorbed = absorbed.clone();
        absorbed[i] ^= 1 << (i % 64);
        let exposed = drawn(&absorbed, &t.calls).concat();
        let changed = checks(&[absorbed, exposed, exports.clone(), trees.clone()]);
        assert!(changed[..OWN].iter().any(|x| *x != E::ZERO), "the value at word {}", i - first);
    }
}

/// Whoever has a batch and no proof of it checks the leg of a pool and those of its orders by themselves, and to the same end as a proof that takes them in: the orders are those that their owners signed, in the
/// pool's order, and each was paid what the pool's proof says. An order that the pool does not fill moves its fee alone.
#[test]
fn a_receiver_takes_a_pools_leg_with_the_orders_that_it_filled() {
    use super::super::evidence::{Proof, StepChain, World};
    use super::super::step::claims::stripped;
    use super::super::step::orders::{Filled, Order};
    use super::super::step::{Auth, Batch, Keys, Ledger, Moves, StepLeg, Transaction, ZERO, account};
    use super::super::{Account, NATIVE};

    let of = StepChain { id: [7; 50], profile: dsig_binfield::BinZkProfile::Everyday80, solana: None, floors: None };
    // What a receiver knows of the shape is its name.
    let (inst, shape, market) = (of.instance(), [5, 6, 7, 8], [1, 0, 0, 0]);
    let world = World { market: Some(shape), ..World::default() };
    let owners = [Keys::new([1; 32]), Keys::new([2; 32])];
    let at = [[2, 0, 0, 0], [3, 0, 0, 0]];
    let holding = |a: Account, n: u64| match a {
        Account::Vk(mut v) => {
            v.port = vec![(NATIVE, 0), (key().asset, i128::from(n))];
            Account::Vk(v)
        }
        a => a,
    };
    let [lamports, tokens] = POOL.holds();
    let accounts = vec![
        (market, holding(account(&key_of(&key(), shape).vk(), &POOL.commitment()), tokens)),
        (at[0], account(&owners[0].vk(), &ZERO)),
        (at[1], holding(account(&owners[1].vk(), &ZERO), 9_000)),
    ];
    let mut first = Batch::new(inst, &Ledger::genesis(accounts, &[]).unwrap());
    for (k, n) in [(market, lamports), (at[0], 50_000), (at[1], 50_000)] {
        first.deposit(k, n).unwrap();
    }
    let mut b = Batch::new(inst, first.ledger());
    let asks = [Ask { sell: false, amount: 10_000, least: 1 }, Ask { sell: true, amount: 9_000, least: LIMIT - 1 }];
    let (out, leg) = ProvedPool::prove(&key(), shape, &POOL, &asks, [7; 32]).unwrap();
    assert!(out.paid[0] > 0 && out.paid[1] == 0);
    let filled: Vec<Filled> = (0..2)
        .map(|i| {
            let order = Order { market, asset: key().asset, sell: asks[i].sell, amount: asks[i].amount, least: asks[i].least, fee: 25, last: 9 };
            let signature = owners[i].sign(0, &order.said(&inst, &at[i], 0)).unwrap();
            Filled { key: at[i], commitment: ZERO, vk: owners[i].vk(), order, limit: None, paid: out.paid[i], slot: b.ledger().slot, signature }
        })
        .collect();
    let claimed = |key, commitment, moves| StepLeg { key, commitment, moves, auth: Auth::Claimed };
    let mut legs: Vec<StepLeg> = filled.iter().map(|f| claimed(f.key, f.commitment, f.order.moves(f.paid).unwrap())).collect();
    legs.push(claimed(market, out.after.commitment(), Moves { lamports: out.gained[0], asset: key().asset, amount: out.gained[1] }));
    b.transaction(&Transaction { salt: [9, 0, 0, 0], legs, fee: 50, ..Transaction::default() }).unwrap();

    let shown = |f: &[Filled], l: &ProvedPool| -> Vec<Proof> { f.iter().map(|f| Proof::Ordered(Box::new(f.clone()))).chain([Proof::ProvedPool(Box::new(l.clone()))]).collect() };
    let takes = |w: &World, p: &[Proof]| stripped(w, &of, b.claims(), p).map(|left| assert!(left.is_empty()));
    takes(&world, &shown(&filled, &leg)).unwrap();

    let refused = |what: &str, w: &World, p: Vec<Proof>| {
        let why = takes(w, &p).expect_err(what);
        assert_eq!(takes(w, &p).unwrap_err(), why, "{what}: whoever asks is told the same");
        println!("{what}: {why}");
    };
    let bent = |i: usize, f: &dyn Fn(&mut Filled)| {
        let mut l = filled.clone();
        f(&mut l[i]);
        shown(&l, &leg)
    };
    refused("an order paid otherwise", &world, bent(0, &|f| f.paid -= 1));
    refused("an order that was filled and says it was not", &world, bent(0, &|f| f.paid = 0));
    refused("another limit than was signed", &world, bent(0, &|f| f.order.least = 2));
    refused("a signature that is changed", &world, bent(0, &|f| f.signature.salt ^= 1));
    refused("another pool than was signed for", &world, bent(0, &|f| f.order.market = at[1]));
    let of_leg = |f: &dyn Fn(&mut ProvedPool)| {
        let mut l = leg.clone();
        f(&mut l);
        shown(&filled, &l)
    };
    refused("other orders than the proof is of", &world, of_leg(&|l| l.fills[0] ^= 1));
    refused("a proof with a changed byte", &world, of_leg(&|l| { let mut b = l.proof.to_vec(); let n = b.len() / 2; b[n] ^= 1; l.proof = Arc::new(b); }));
    refused("a proof cut short", &world, of_leg(&|l| l.proof = Arc::new(l.proof[..l.proof.len() - 1].to_vec())));
    // A good proof of a run that ends in the same state, by an order with another limit: nobody signed that one.
    let (same, other) = ProvedPool::prove(&key(), shape, &POOL, &[Ask { least: 2, ..asks[0] }, asks[1]], [8; 32]).unwrap();
    assert_eq!(same.after, out.after);
    refused("the pool's proof of an order that nobody signed", &world, shown(&filled, &other));
    // A key may name any shape. The leg is no use to who cannot take such a proof in.
    refused("a shape that the receiver does not know", &World { market: Some([5, 6, 7, 9]), ..World::default() }, shown(&filled, &leg));
    refused("a receiver that knows no shape", &World::default(), shown(&filled, &leg));
}

/// A caller that bypasses prove_orderbook still cannot post or cancel
/// a quote in the taker descriptor. The real book accepts the quote, but
/// it requires a maker activation which is absent from the proof room.
#[test]
fn the_taker_descriptor_has_no_maker_lane() {
    let k = LobKey { terms: key().terms, asset: key().asset, makers: vec![[1; 50]] };
    let quote = fission_lob::Quote { slot: 0, ask: true, price: fission_lob::SCALE, qty: 2_000 };
    let op = [LobOp::Quote { maker: 1, quote }];
    let (out, exec) = fission_lob::run(&k, &Orderbook::EMPTY, &op).unwrap();
    assert_eq!(out.after.slots[0].qty, quote.qty);
    assert_eq!(exec.activation_counts[2], 1);
    assert_eq!(orderbook_room().activations[2], 0);
    assert!(LastWireProof::of(fission_lob::book(), exec, LastOpening::ROOM, &orderbook_room(), [1; 32]).is_err());
    assert!(ProvedPool::prove_orderbook(&k, [0; 4], &Orderbook::EMPTY, &op, [1; 32]).is_err());
}
