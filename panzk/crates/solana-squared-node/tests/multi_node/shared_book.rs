// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public shared book. The last bid has the best price, the middle two
//! tie, and the first is untouched. Both makers have money to recover.
use super::*;
use panzk_zkvm::solana_squared::{
    fission::{Ask, Pool, PoolKey, Rate, Terms},
    fission_lob::{Answer, LobOp, Quote, SCALE, shared::{self, Action, Book}},
    step::{Keys, LIMIT, sig_ok},
};

const FEE: u64 = 5_000;
const LOT: u64 = 25_000_000;
const BIDS: [(usize, u64); 4] = [(0, 4), (0, 5), (1, 5), (1, 6)];
const SOLD: u64 = 2 * LOT + LOT / 2 + 1;
const GROSS: u64 = 6 * LOT + 5 * (SOLD - LOT);
const BOOK_FEE: u64 = GROSS.div_ceil(1_000); // 10 parts in 10,000, on the aggregate
const PAID: u64 = GROSS - BOOK_FEE;

fn terms() -> Terms {
    Terms { fee: Rate { parts: 10, cap: LIMIT }, transfer: Rate { parts: 0, cap: 0 } }
}

fn bid(id: u64, price: u64) -> LobOp {
    LobOp::Quote { maker: id, quote: Quote { slot: 0, ask: false, price: price * SCALE, qty: LOT } }
}

fn collect(id: u64) -> LobOp {
    // The wallet sends ask=true and a zero quantity for either side.
    LobOp::Quote { maker: id, quote: Quote { slot: 0, ask: true, price: 0, qty: 0 } }
}

fn sell(amount: u64) -> LobOp {
    LobOp::Take { ask: Ask { sell: true, amount, least: 1 }, limit: Some(4 * SCALE) }
}

fn check_sweep(b: &Book, owners: [Root; 2]) {
    for (i, filled) in [0, LOT, SOLD - 2 * LOT, LOT].into_iter().enumerate() {
        let r = b.receipt(i as u64 + 1).unwrap();
        let (owner, price) = BIDS[i];
        assert_eq!((r.owner, r.once), (owners[owner], i as u64 % 2));
        assert_eq!((r.slot.price, r.slot.qty, r.slot.owed), (price * SCALE, LOT - filled, filled));
    }
    assert_eq!(b.reserves, Pool { lamports: 20 * LOT - GROSS, tokens: SOLD, fees: BOOK_FEE, withheld: 0 });
}

// A previously signed cancellation is still in time and at the same nonce.
// Filling the bid changes both of its payouts. Check the actual signing leg
// against the emitted program, even when no localnet is running.
#[test]
fn partial_bid_invalidates_an_unexpired_collection() {
    let key = PoolKey { terms: terms(), asset: 7777 };
    let (inst, market) = ([41; 4], [42; 4]);
    let maker = Keys::new([43; 32]);
    let owners = [[44; 4], home_of(&maker.vk(), None, &COMMITMENT, 0)];
    let mut b = Book::default();
    for (i, (who, price)) in BIDS.into_iter().enumerate() {
        let a = Action { market, actor: owners[who], op: bid(i as u64 + 1, price), once: i as u64 % 2 };
        b = shared::run(&b, &key, a, inst, i as u64, 7).unwrap().0.after;
    }
    let cancel = Action { market, actor: owners[1], op: collect(3), once: 2 };
    let digest = |f: &shared::Fill| Claim::Leg {
        tx: f.tx, key: cancel.actor, before: COMMITMENT, commitment: COMMITMENT,
        moves: f.other(FEE).unwrap(), nonce: 2, slot: 11, vk: maker.vk(),
    }.digest(&inst).unwrap();
    let old = shared::preview(&b, &key, cancel).unwrap();
    assert_eq!(old.answer, Answer::Moved([125_000_000, 0]));
    let sig = maker.sign(2, &digest(&old)).unwrap();
    assert!(sig_ok(&maker.vk(), 2, &digest(&old), &sig));

    let sale = |amount| Action { market, actor: [45; 4], op: sell(amount), once: 1 };
    assert!(shared::preview(&b, &key, sale(3 * LOT + 1)).is_err());
    let f = shared::run(&b, &key, sale(SOLD), inst, 4, 8).unwrap().0;
    assert_eq!((f.steps, f.answer), (3, Answer::Paid(PAID)));
    check_sweep(&f.after, owners);
    let now = shared::run(&f.after, &key, cancel, inst, 5, 9).unwrap().0;
    assert_eq!(now.answer, Answer::Moved([62_499_995, 12_500_001]));
    assert!(!sig_ok(&maker.vk(), 2, &digest(&now), &sig));
    assert!(shared::preview(&now.after, &key, cancel).is_err());
}

#[path = "shared_book_localnet.rs"]
mod localnet;

pub(super) use localnet::{Trader, inventory};
