// SPDX-License-Identifier: AGPL-3.0-or-later
//! A concentrated-liquidity pool and an order book in one batch of a step ledger: makers quote, owners of shielded notes trade their net
//! order with either venue, and others trade in the open with a price limit. Each venue's account moves once a transaction.
#![cfg(feature = "full")]

use dreggference_wire::pool5::DrgPool5Note;
use dsig_binfield::BinZkProfile;
use ed25519_dalek::{Signer, SigningKey};
use panzk_zkvm::solana_squared::evidence::{Proof, StepChain, VkDesc, World};
use panzk_zkvm::solana_squared::fission::{Ask, Filled, Limited, Order, Rate, Terms};
use panzk_zkvm::solana_squared::fission_clmm::ranges::{Act, Ranged, Wanted, amounts};
use panzk_zkvm::solana_squared::fission_clmm::{ClmmKey, ClmmOrder};
use panzk_zkvm::solana_squared::fission_lob::{self, Answer, LobKey, LobOp, MakerFilled, MakerOrder, Orderbook, Quote, SCALE};
use panzk_zkvm::solana_squared::shielded_amm::{self as amm, Clearing, Intent, Offer, Opening, Owned, Shielded, ShieldedKey};
use panzk_zkvm::solana_squared::step::claims::{self, ClaimBundle, key_of};
use panzk_zkvm::solana_squared::step::{self, Auth, Batch, BatchZk, LIMIT, Ledger, Moves, Root, StepLeg, Transaction, tx_of};
use panzk_zkvm::solana_squared::{Account, Deposit, NATIVE, VkAccount, solana_key};

const E80: BinZkProfile = BinZkProfile::Everyday80;
const USD: u64 = 7_777;
const FEE: u64 = 5_000;
const ONE: u128 = 1 << 64;
const CLMM: [u8; 32] = [0xb1; 32];
const BOOK: [u8; 32] = [0xb2; 32];
/// The account of the notes that trade with each.
const NOTES: [[u8; 32]; 2] = [[0xc1; 32], [0xc2; 32]];
/// Owners 0 to 2 hold notes for the pool and 3 to 5 for the book; 6 and 7 are the book's makers, and 8 trades in the open.
const OWNERS: u8 = 6;
const MAKERS: [u8; 2] = [6, 7];
const PUBLIC: u8 = 8;
/// What the owners of one account of notes give: lamports, lamports, tokens.
const GIVEN: [u64; 3] = [4_000_000, 3_500_000, 1_000_000];

fn terms() -> Terms {
    Terms { fee: Rate { parts: 30, cap: LIMIT }, transfer: Rate { parts: 100, cap: 5_000 } }
}

fn clmm_key() -> ClmmKey {
    ClmmKey { terms: terms(), asset: USD }
}

fn lob_key() -> LobKey {
    LobKey { terms: terms(), asset: USD, makers: MAKERS.map(|i| solana_key(&address(i))).to_vec() }
}

/// About a price of one, with a tick each four million lamports or so: four ranges.
fn pool() -> Ranged {
    let at = |i: u128| ONE - ONE / 1_000 + i * (ONE / 1_000);
    [(0, 2, 500_000_000), (0, 3, 500_000_000), (1, 3, 1_000_000_000), (1, 4, 2_000_000_000)].into_iter().fold(Ranged::start(ONE + 1).unwrap(), |s, (a, b, liquidity)| {
        let range = Wanted { owner: address(PUBLIC), lower: at(a), upper: at(b), liquidity };
        let paid = amounts(liquidity, range.lower, range.upper, ONE + 1, true).unwrap();
        s.act(&Act::Mint { range, paid, nonce: 0, opening: Opening { exits: vec![], keys: vec![] } }).unwrap().0
    })
}

fn owner(i: u8) -> SigningKey {
    SigningKey::from_bytes(&[i + 1; 32])
}

fn address(i: u8) -> [u8; 32] {
    owner(i).verifying_key().to_bytes()
}

fn claimed(key: Root, commitment: Root, [lamports, amount]: [i64; 2]) -> StepLeg {
    StepLeg { key, commitment, moves: Moves { lamports, asset: USD, amount }, auth: Auth::Claimed }
}

fn com(i: u8) -> Root {
    [i as u64, 1, 0, 0]
}

fn nonce(b: &Batch, a: &[u8; 32]) -> u64 {
    b.ledger().get(&key_of(a)).unwrap().as_vk().unwrap().nonce
}

struct Settled {
    w: World,
    of: StepChain,
    before: Ledger,
    after: Ledger,
    batch: BatchZk,
    bundle: ClaimBundle,
    deposits: Vec<Deposit>,
    clearings: [Clearing; 2],
    pool: Ranged,
    book: Orderbook,
}

/// Index of a proof of [`settle`]'s bundle.
const QUOTES: usize = 8;
const LIMITED: usize = 12;
const POOL: usize = 13;
const TAKER: usize = 15;
const CLAIM: usize = 16;
const LOB: usize = 17;

fn settle() -> Settled {
    let of = StepChain { id: solana_key(&[0xc0; 32]), profile: E80, solana: None, floors: None };
    let mut w = World::default();
    w.add_step(of);
    let inst = of.instance();
    let keys = [CLMM, BOOK].map(|v| ShieldedKey { asset: USD, pool: solana_key(&v), slack: [1 << 12; 2], floor: 100_000, epoch_slots: 2, out: None });
    let mut notes: Vec<Shielded> = keys.iter().zip(&NOTES).map(|(k, a)| Shielded::new(*k, inst, key_of(a), 0)).collect();
    let account = |vk: Root, commitment: Root, tokens: u64| {
        let port = vec![(NATIVE, 0), (USD, tokens as i128)];
        Account::Vk(VkAccount { vk: step::wide(&vk), floor: None, commitment: step::wide(&commitment), port, nonce: 0 })
    };
    let mut accounts: Vec<_> =
        (0..9).map(|i| (key_of(&address(i)), account(claims::vk_of(&VkDesc::Signer(address(i))), com(i), 20_000_000))).collect();
    accounts.push((key_of(&CLMM), account(claims::vk_of(&VkDesc::FissionedClmm(clmm_key())), pool().commitment(), pool().holds()[1])));
    accounts.push((key_of(&BOOK), account(claims::vk_of(&VkDesc::FissionedOrderbook(lob_key())), Orderbook::EMPTY.commitment(), 0)));
    for (k, (a, n)) in keys.iter().zip(NOTES.iter().zip(&notes)) {
        accounts.push((key_of(a), account(claims::vk_of(&VkDesc::Shielded(*k)), n.commitment(), 0)));
    }
    let before = Ledger::genesis(accounts, &[]).unwrap();
    let mut b = Batch::new(inst, &before);
    let mut deposits = Vec::new();
    for (to, n) in (0..9).map(|i| (address(i), 20_000_000)).chain([(CLMM, pool().holds()[0])]) {
        b.deposit(key_of(&to), n).unwrap();
        deposits.push(Deposit::value(n, solana_key(&to)));
    }
    let mut proofs = Vec::new();

    // 1. The owners pay a note each into the accounts of notes: three legs and the account's, twice.
    let sk = |i: u8| [0x40 + i; 32];
    let owned: Vec<Owned> = (0..OWNERS)
        .map(|i| {
            let asset = if i % 3 == 2 { USD } else { NATIVE };
            let guard = [0x70 + i; 32];
            let note = DrgPool5Note::standard(amm::note_asset(asset), GIVEN[i as usize % 3], amm::owner_of(&sk(i), &guard), [i + 1; 24]);
            Owned { note, key: sk(i), guard }
        })
        .collect();
    for v in 0..2 {
        let mine: Vec<u8> = (3 * v as u8..3 * v as u8 + 3).collect();
        let made: Vec<DrgPool5Note> = mine.iter().map(|&i| owned[i as usize].note).collect();
        let salt = amm::shield_salt(&made, 1);
        let named: Vec<Root> = mine.iter().map(|&i| key_of(&address(i))).chain([key_of(&NOTES[v])]).collect();
        let tx = tx_of(&salt, &[], named.iter().copied());
        let m = notes[v].shield(made, 1, Opening { exits: vec![], keys: named }, b.ledger().slot).unwrap();
        let mut legs = Vec::new();
        for &i in &mine {
            let n = -(GIVEN[i as usize % 3] as i64);
            let leg = claimed(key_of(&address(i)), com(i), if i % 3 == 2 { [0, n] } else { [n, 0] });
            let d = b.leg_digest(&tx, &leg.key, &com(i), &leg.moves).unwrap();
            proofs.push(Proof::Signed { desc: VkDesc::Signer(address(i)), signature: owner(i).sign(&step::wide(&d)).to_bytes() });
            legs.push(leg);
        }
        legs.push(claimed(key_of(&NOTES[v]), m.after.commitment(), m.moved));
        proofs.push(Proof::Shielded(Box::new(m.leg)));
        b.transaction(&Transaction { salt, legs, ..Transaction::default() }).unwrap();
        notes[v] = m.after;
    }

    // 2. The makers quote: two asks and a bid, in one transaction.
    let maker = |b: &Batch, i: u8, quote: Quote, gained: [i64; 2]| {
        let n = MAKERS.iter().position(|m| *m == i).unwrap() as u64 + 1;
        let order = MakerOrder { book: solana_key(&BOOK), asset: USD, maker: n, quote, fee: FEE, until: 10 };
        let signature = owner(i).sign(&order.signed_digest(&inst, &key_of(&address(i)), nonce(b, &address(i)))).to_bytes();
        let leg = claimed(key_of(&address(i)), com(i), order.moves(gained).unwrap());
        (leg, Proof::LobMaker(Box::new(MakerFilled { signer: address(i), order, signature, gained })))
    };
    let mut book = Orderbook::EMPTY;
    let quotes = [
        (6, Quote { slot: 0, ask: true, price: SCALE + 1_000, qty: 3_000_000 }),
        (7, Quote { slot: 1, ask: true, price: SCALE + 2_000, qty: 9_000_000 }),
    ];
    let ops: Vec<LobOp> = quotes.iter().map(|(i, q)| LobOp::Quote { maker: *i as u64 - 5, quote: *q }).collect();
    let (o, leg) = fission_lob::prove(&lob_key(), &book, &ops, E80, [21; 32]).unwrap();
    let mut legs = Vec::new();
    for ((i, q), a) in quotes.iter().zip(&o.answers) {
        let Answer::Moved(g) = a else { panic!("a maker's answer") };
        let (l, p) = maker(&b, *i, *q, *g);
        legs.push(l);
        proofs.push(p);
    }
    legs.push(claimed(key_of(&BOOK), o.after.commitment(), o.gained));
    proofs.push(Proof::FissionedOrderbook(Box::new(leg)));
    b.transaction(&Transaction { salt: [2, 0, 0, 0], legs, fee: 2 * FEE, ..Transaction::default() }).unwrap();
    book = o.after;

    // 3. The owners' intents, of notes that go both ways, and what they clear to at each venue.
    let mut clearings = Vec::new();
    let mut intents: Vec<Vec<Intent>> = Vec::new();
    for v in 0..2usize {
        let l: Vec<Intent> = (3 * v..3 * v + 3)
            .map(|i| {
                let amount = GIVEN[i % 3];
                let guard = [0x80 + i as u8; 32];
                let to = amm::owner_of(&sk(i as u8), &guard);
                let offer = Offer { sell: i % 3 == 2, amount, least: amount * 9 / 10, owner: to, salt_in: [i as u8 + 21; 24], salt_out: [i as u8 + 41; 24] };
                notes[v].intend(&owned[i], offer, [i as u8 + 61; 24], 10, E80, [i as u8; 32]).unwrap()
            })
            .collect();
        let offers: Vec<Offer> = l.iter().map(|x| x.offer).collect();
        clearings.push(match v {
            0 => amm::clear_clmm(&keys[0], &clmm_key(), &pool().pool, &offers, FEE).unwrap(),
            _ => amm::clear_lob(&keys[1], &lob_key(), &book, &offers, FEE).unwrap(),
        });
        intents.push(l);
    }
    let swap = |b: &Batch, v: usize, notes: &Shielded, l: Vec<Intent>, c: &Clearing, tx: &Root| {
        let (after, moved) = notes.swapped(&l, c, b.ledger().slot).unwrap();
        let com = after.commitment();
        let st = notes.statement(b.ledger(), tx, &com, moved).unwrap();
        let m = notes.swap(&st, l, c, E80, [9 + v as u8; 32]).unwrap();
        (claimed(key_of(&NOTES[v]), com, moved), Proof::Shielded(Box::new(m.leg)), m.after)
    };
    let mut intents = intents.into_iter();

    // 4. The notes' net order against the concentrated pool, past a tick, and one in the open with a price limit.
    let order = Order { pool: solana_key(&CLMM), asset: USD, ask: Ask { sell: true, amount: 60_000, least: 1 }, fee: FEE, until: 10 };
    let limit = ONE;
    let (after_, o, leg) = pool().prove(&clmm_key(), &[clearings[0].ask.into(), ClmmOrder { ask: order.ask, limit: Some(limit) }], E80, [22; 32]).unwrap();
    assert!(o.after.tick > pool().pool.tick && o.steps == 3, "the net order passes a tick");
    assert_eq!(o.paid[0], clearings[0].paid);
    let salt = [3, 0, 0, 0];
    let tx = tx_of(&salt, &[], [NOTES[0], address(PUBLIC), CLMM].iter().map(key_of));
    let (l0, p0, after) = swap(&b, 0, &notes[0], intents.next().unwrap(), &clearings[0], &tx);
    notes[0] = after;
    let who = key_of(&address(PUBLIC));
    let signature = owner(PUBLIC).sign(&order.signed_limited_digest(&inst, &who, nonce(&b, &address(PUBLIC)), limit)).to_bytes();
    let filled = Filled { signer: address(PUBLIC), order, signature, paid: o.paid[1] };
    let legs = vec![l0, claimed(who, com(PUBLIC), order.moves(o.paid[1]).unwrap()), claimed(key_of(&CLMM), after_.commitment(), o.gained)];
    proofs.extend([p0, Proof::Limited(Box::new(Limited { filled, limit })), Proof::FissionedClmm(Box::new(leg))]);
    b.transaction(&Transaction { salt, legs, fee: 2 * FEE, ..Transaction::default() }).unwrap();
    let pool = after_;

    // 5. The same against the book, past the first quote; one in the open without a limit; and the first maker takes out what it was paid.
    let order = Order { pool: solana_key(&BOOK), asset: USD, ask: Ask { sell: false, amount: 50_000, least: 1 }, fee: FEE, until: 10 };
    let leave = Quote { slot: 0, ask: true, price: 0, qty: 0 };
    let (o, leg) =
        fission_lob::prove(&lob_key(), &book, &[clearings[1].ask.into(), order.ask.into(), LobOp::Quote { maker: 1, quote: leave }], E80, [23; 32]).unwrap();
    let [Answer::Paid(net), Answer::Paid(open), Answer::Moved(out)] = o.answers[..] else { panic!("two takers and a maker") };
    assert_eq!((o.steps, net), (4, clearings[1].paid), "the net order passes a quote");
    assert_eq!(out, [3_003_000, 0]);
    let salt = [4, 0, 0, 0];
    let tx = tx_of(&salt, &[], [NOTES[1], address(PUBLIC), address(6), BOOK].iter().map(key_of));
    let (l0, p0, after) = swap(&b, 1, &notes[1], intents.next().unwrap(), &clearings[1], &tx);
    notes[1] = after;
    let signature = owner(PUBLIC).sign(&order.signed_digest(&inst, &who, nonce(&b, &address(PUBLIC)))).to_bytes();
    let filled = Filled { signer: address(PUBLIC), order, signature, paid: open };
    let (l2, p2) = maker(&b, 6, leave, out);
    let legs = vec![l0, claimed(who, com(PUBLIC), order.moves(open).unwrap()), l2, claimed(key_of(&BOOK), o.after.commitment(), o.gained)];
    proofs.extend([p0, Proof::Filled(Box::new(filled)), p2, Proof::FissionedOrderbook(Box::new(leg))]);
    b.transaction(&Transaction { salt, legs, fee: 3 * FEE, ..Transaction::default() }).unwrap();
    let book = o.after;

    let (batch, after) = b.prove(E80, [6; 32]).unwrap();
    let clearings = clearings.try_into().unwrap();
    Settled { w, of, before, after, batch, bundle: ClaimBundle { proofs, pq: None }, deposits, clearings, pool, book }
}

impl Settled {
    fn check(&self, bundle: &ClaimBundle) -> Result<(), String> {
        self.of.verify(&self.w, &self.before.commitment(), &self.after.commitment(), &self.deposits, &[], &self.batch, bundle)
    }

    #[track_caller]
    fn refused(&self, why: &str, at: usize, f: impl FnOnce(&mut Proof)) {
        let mut b = self.bundle.clone();
        f(&mut b.proofs[at]);
        let e = self.check(&b).unwrap_err();
        assert!(e.contains(why), "{why}: {e}");
    }
}

#[test]
fn shielded_notes_trade_with_a_concentrated_pool_and_an_order_book() {
    let s = settle();
    s.check(&s.bundle).unwrap();

    // Both net orders are less than what was offered: a part met inside.
    for c in &s.clearings {
        assert!(!c.ask.sell && c.ask.amount < GIVEN[0] + GIVEN[1] && c.fills.len() == 3 && c.passed.is_empty());
    }
    // Each venue's account has what its commitment says, and moved once a transaction.
    for (a, holds, nonce) in [(CLMM, s.pool.holds(), 1), (BOOK, s.book.holds(), 2)] {
        let v = s.after.get(&key_of(&a)).unwrap().as_vk().unwrap().clone();
        assert_eq!((v.nonce, v.port), (nonce, vec![(NATIVE, holds[0].into()), (USD, holds[1].into())]));
    }
    assert!(s.book.backed());

    // A limit its owner did not sign, and an order said to have none.
    s.refused("the owner's signature", LIMITED, |p| {
        let Proof::Limited(l) = p else { panic!() };
        l.limit -= 1;
    });
    s.refused("the owner's signature", LIMITED, |p| {
        let Proof::Limited(l) = p else { panic!() };
        *p = Proof::Filled(Box::new(l.filled.clone()));
    });
    // A quote its maker did not sign, one that moves something else, and one under the other maker's number.
    let quote = |p: &mut Proof, f: &dyn Fn(&mut MakerFilled)| {
        let Proof::LobMaker(m) = p else { panic!("a maker's leg") };
        f(m)
    };
    s.refused("the maker's signature", QUOTES, |p| quote(p, &|m| m.order.quote.price += 1));
    s.refused("does not move what the order was paid", CLAIM, |p| quote(p, &|m| m.gained[0] += 1));
    s.refused("the maker's signature", CLAIM, |p| quote(p, &|m| m.order.maker = 2));
    // Another count, digest, terms or ring.
    s.refused("a concentrated pool's orders", POOL, |p| {
        let Proof::FissionedClmm(l) = p else { panic!() };
        l.proof.fills[0] ^= 1;
    });
    s.refused("not a proof under the account's key", LOB, |p| {
        let Proof::FissionedOrderbook(l) = p else { panic!() };
        l.key.makers.swap(0, 1);
    });
    s.refused("does not move what the order was paid", TAKER, |p| {
        let Proof::Filled(f) = p else { panic!() };
        f.paid += 1;
    });
}

/// A maker's signed quote under the number of another: the book's proof and every signature are good, and the ring is not.
#[test]
fn a_quote_is_of_the_maker_its_number_names() {
    let of = StepChain { id: solana_key(&[0xc0; 32]), profile: E80, solana: None, floors: None };
    let mut w = World::default();
    w.add_step(of);
    let inst = of.instance();
    let account = |vk: Root, commitment: Root| {
        Account::Vk(VkAccount { vk: step::wide(&vk), floor: None, commitment: step::wide(&commitment), port: vec![(NATIVE, 0)], nonce: 0 })
    };
    let start = |of: u8| (key_of(&address(of)), account(claims::vk_of(&VkDesc::Signer(address(of))), com(of)));
    let accounts = vec![start(6), start(7), (key_of(&BOOK), account(claims::vk_of(&VkDesc::FissionedOrderbook(lob_key())), Orderbook::EMPTY.commitment()))];
    let before = Ledger::genesis(accounts, &[]).unwrap();
    let quote = Quote { slot: 0, ask: false, price: SCALE, qty: 1_000_000 };
    for (number, good) in [(2, true), (1, false)] {
        let mut b = Batch::new(inst, &before);
        b.deposit(key_of(&address(7)), 2_000_000).unwrap();
        let (o, leg) = fission_lob::prove(&lob_key(), &Orderbook::EMPTY, &[LobOp::Quote { maker: number, quote }], E80, [31; 32]).unwrap();
        let Answer::Moved(gained) = o.answers[0] else { panic!() };
        let order = MakerOrder { book: solana_key(&BOOK), asset: USD, maker: number, quote, fee: FEE, until: 10 };
        let signature = owner(7).sign(&order.signed_digest(&inst, &key_of(&address(7)), 0)).to_bytes();
        let legs = vec![claimed(key_of(&address(7)), com(7), order.moves(gained).unwrap()), claimed(key_of(&BOOK), o.after.commitment(), o.gained)];
        b.transaction(&Transaction { salt: [1; 4], legs, fee: FEE, ..Transaction::default() }).unwrap();
        let (batch, after) = b.prove(E80, [6; 32]).unwrap();
        let proofs = vec![Proof::LobMaker(Box::new(MakerFilled { signer: address(7), order, signature, gained })), Proof::FissionedOrderbook(Box::new(leg))];
        let deposits = [Deposit::value(2_000_000, solana_key(&address(7)))];
        let r = of.verify(&w, &before.commitment(), &after.commitment(), &deposits, &[], &batch, &ClaimBundle { proofs, pq: None });
        assert_eq!(r.is_ok(), good, "{r:?}");
        assert!(good || r.unwrap_err().contains("another maker's number"));
    }
}
