// SPDX-License-Identifier: AGPL-3.0-or-later
//! Markets of claims through a node: a set is paid for by an account or by a shielded note, its legs are found, paid on and redeemed by their owners, and a
//! member that does not make the proofs makes the same batches ([`Net::batch`]).

use dreggference_wire::pool5::pool5_pk_prf;
use dsig_realcrypto::mlkem_diversified::{Address as PayTo, Wallet};
use panzk_zkvm::solana_squared::fission::Ask;
use panzk_zkvm::solana_squared::partition_market::{Holding, MarketLeg, Splitting, redeem_together};
use panzk_zkvm::solana_squared::shielded_amm as amm;
use panzk_zkvm::solana_squared::shielded_note::{Hash, Owned};
use panzk_zkvm::solana_squared::step::Moves;

use super::*;
use crate::markets::tests::{Net, User, two};
use crate::markets::{GIVES, MarketAct, MarketQuote, holding, leg_message, quote};
use crate::wire::MempoolAction;

/// Somebody with notes.
struct Holder(Hash, Wallet);

impl Holder {
    fn new(i: u8) -> Self {
        let sk = [i; 32];
        Holder(sk, Wallet::from_seed(&[i ^ 0xff; 32], &pool5_pk_prf(&sk)))
    }

    fn address(&self) -> PayTo {
        self.1.address(&self.1.index(&[7; 8]))
    }

    /// Its notes in the market at `at` that have something.
    fn finds(&self, n: &Net, at: &Root) -> Vec<Owned> {
        let all: Vec<_> = n.told.iter().filter(|r| r.0 == *at).map(|r| r.1.clone()).collect();
        let told = notes(n.m(), at, all.iter(), true).unwrap();
        assert_eq!(told["records"].as_array().unwrap().len(), all.len());
        let spent: Vec<String> = serde_json::from_value(told["spent"].clone()).unwrap();
        let scope = n.m().claims[at].market.scope();
        let mine = amm::receive(&self.1, &self.0, &records(&all).unwrap());
        let live = |(i, o): (usize, Owned)| {
            let nf = dreggference_wire::pool5::pool5_nullifier(&self.0, &o.note.commitment(), all[i].leaf_index, &scope);
            (o.note.amount != 0 && !spent.contains(&hex::encode(nf))).then_some(o)
        };
        mine.into_iter().filter_map(live).collect()
    }
}

fn wired(l: &[NoteRecord]) -> Vec<ShieldedRecordWire> {
    let one = |r: &NoteRecord| ShieldedRecordWire { commitment_hex: hex::encode(r.cm), leaf_index: 0, ciphertext_hex: hex::encode(&r.kem[..]), body_hex: hex::encode(r.body), sealed_hex: None };
    l.iter().map(one).collect()
}

const FEE: u64 = 5_000;

/// `sets` of the market at `at`, paid by `u`, leg `i` for `to[i % to.len()]`.
fn split(n: &Net, u: &User, at: Root, sets: u64, to: &[&Holder]) -> Act {
    let m = &n.m().claims[&at].market;
    let s = m.splitting(sets, |i| to[i % to.len()].address(), &[0x31; 32]).unwrap();
    let proof_hex = hex::encode(s.prove(n.member.profile(), [0x32; 32]).unwrap().to_bytes());
    let from = u.at(0);
    let tx = tx_of(&split_salt(&s.records, 1), &[], [from, at].into_iter());
    let out = (sets * m.key.q + FEE) as i64;
    let d = leg_message(&n.member.inst, &n.next(), tx, from, &u.pk(), Moves::lamports(-out)).unwrap();
    let payer = Payer::Account { signer_pubkey_hex: u.hex(), signature_hex: u.sign(&d) };
    Act::Split { of: vec![Sets { market: at, sets, records: wired(&s.records), proof_hex, nonce: 1 }], payer, fee: FEE }
}

/// `u` takes `lamports` that leave the market at `at` in the transaction of `salt`.
fn takes(n: &Net, u: &User, at: Root, salt: Root, lamports: u64) -> Taker {
    let to = u.at(0);
    let tx = tx_of(&salt, &[], [at, to].into_iter());
    let d = leg_message(&n.member.inst, &n.next(), tx, to, &u.pk(), Moves::lamports(lamports as i64)).unwrap();
    Taker::Account { signer_pubkey_hex: u.hex(), signature_hex: u.sign(&d) }
}

fn act(n: &mut Net, of: Act) -> Vec<Value> {
    n.act(vec![MarketAct::Claims { of }])
}

fn named(n: &Net, name: &str) -> Root {
    *n.m().claims.iter().find(|(_, h)| h.of.name.starts_with(name)).unwrap().0
}

fn redeem(n: &Net, u: &User, at: Root, who: &Holder, o: &Owned, leg: u16, each: u64) -> Act {
    let to = To::Here(holding(&u.pk(), 0));
    let (a, told) = n.m().claims[&at].market.redeem(o, leg, o.note.amount, (to, FEE), &who.address(), n.member.profile(), [0x41; 32]).unwrap();
    let Move::Redeem { notes, payout, .. } = &a else { unreachable!() };
    let amount = notes[0].amount;
    Act::Redeem { of: vec![redeems(at, &a, &told)], to: takes(n, u, at, payout.salt, amount * each - FEE), fee: FEE }
}

fn redeems(market: Root, a: &Move, told: &[NoteRecord]) -> Redeems {
    let Move::Redeem { notes, .. } = a else { unreachable!() };
    let notes = notes.iter().map(|n| RedeemedNote { leg: n.leg, amount: n.amount, spend_hex: hex::encode(n.spend.to_bytes()) }).collect();
    Redeems { market, notes, records: wired(told) }
}

#[test]
fn a_loan_goes_through_the_node_from_its_set_to_its_last_leg() {
    let (mut n, a, b) = two();
    let at = named(&n, "A loan");
    let (lender, borrower, buyer) = (Holder::new(0x51), Holder::new(0x52), Holder::new(0x53));

    // The lender has the first two of the loan's legs and the borrower the last.
    let s = split(&n, &a, at, 10, &[&lender, &lender, &borrower]);
    let told = serde_json::to_string(&s).unwrap();
    act(&mut n, s);
    let q = n.m().claims[&at].market.key.q;
    assert_eq!(n.has(&a.at(0), NATIVE)[0], i128::from(GIVES[0] - 10 * q - FEE));
    assert_eq!(n.has(&at, NATIVE)[0], i128::from(10 * q));
    let (mine, theirs) = (lender.finds(&n, &at), borrower.finds(&n, &at));
    assert_eq!((mine.len(), theirs.len(), buyer.finds(&n, &at).len()), (2, 1, 0));
    // What went to the node, what it keeps and what it tells have no owner and no salt.
    let seen = [told, view(&n.member, n.m(), n.slot()).to_string(), notes(n.m(), &at, n.told.iter().filter(|r| r.0 == at).map(|r| &r.1), true).unwrap().to_string(), hex::encode(n.state.to_bytes())].concat();
    for o in mine.iter().chain(&theirs) {
        assert!(!seen.contains(&hex::encode(o.note.owner_root)) && !seen.contains(&hex::encode(o.note.salt)));
    }

    // The first lender sells four of its ten.
    let (m, p) = (n.m().claims[&at].market.clone(), n.member.profile());
    let (pay, told) = m.pay(&mine[0], 4, &buyer.address(), &lender.address(), p, [0x33; 32]).unwrap();
    let Move::Pay { spend, .. } = pay else { unreachable!() };
    let records = wired(&told);
    // Nobody passes it on without what tells the buyer.
    let bare = Act::Pay { market: at, spend_hex: hex::encode(spend.to_bytes()), records: records[1..].to_vec() };
    assert!(!n.refused(MarketAct::Claims { of: bare }).is_empty());
    act(&mut n, Act::Pay { market: at, spend_hex: hex::encode(spend.to_bytes()), records });
    assert_eq!(buyer.finds(&n, &at)[0].note.amount, 4);

    // Nobody says the number. The market asks for the price after eight slots; a later one is settled, and then the next batch, with nothing in it, ends the market. The member that checks it
    // has no key of the house, and comes to the same.
    let last = n.m().claims[&at].of.asks().1;
    while n.slot() <= last + 1 {
        assert!(n.m().claims[&at].market.state.outcome.is_none());
        n.batch(&[], vec![]);
    }
    assert_eq!(n.m().claims[&at].shown.len(), 8);
    n.batch(&[], vec![]);
    assert!(n.member.house.is_none() && n.m().claims[&at].shown.is_empty());
    let ends = n.m().claims[&at].market.state.outcome;
    let Some(Outcome::Valid(x)) = ends else { panic!("{ends:?}") };
    let sol = 225_000_000u64;
    assert!(x.abs_diff(sol) < sol / 1_000, "{x}");
    let pays = n.m().claims[&at].market.key.pays(&Outcome::Valid(x)).unwrap();
    assert_eq!(pays.iter().sum::<u64>(), q);
    let asked = quote(&n.member, &n.state, &MarketQuote::Claims { address: hex::encode(address_of(&at)), at: vec![x] }).unwrap();
    assert_eq!(asked["pays"][0], json!(pays.iter().map(u64::to_string).collect::<Vec<_>>()));

    // Everybody is paid when they come, and then the market has nothing left.
    let scope = m.scope();
    let leg_of = |o: &Owned| (0..3).find(|i| panzk_zkvm::solana_squared::partition_market::leg_asset(&scope, *i) == o.note.asset_id).unwrap();
    for who in [&buyer, &borrower, &lender] {
        while let Some(o) = who.finds(&n, &at).first().copied() {
            let leg = leg_of(&o);
            let r = redeem(&n, &b, at, who, &o, leg as u16, pays[leg]);
            act(&mut n, r);
        }
    }
    assert_eq!(n.has(&at, NATIVE)[0], 0);
}

/// A note of the shielded account pays for a set: nobody sees who has it. A whole set leaves before there is a number.
#[test]
fn a_shielded_note_pays_for_a_set_and_the_set_comes_back() {
    let mut n = Net::new();
    let (pool, who, at) = (n.member.pool.clone().unwrap(), Holder::new(0x91), named(&n, "A forecast"));
    n.batch(&[(pool.faucet, 1 << 44)], vec![]);
    n.batch(&[], vec![MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(who.address().0) }]);
    let owned = amm::receive(&who.1, &who.0, &records(&n.state.records.pool).unwrap())[0].1;
    let m = n.m().claims[&at].market.clone();
    let s: Splitting = m.splitting(1, |_| who.address(), &[1; 32]).unwrap();
    let proof_hex = hex::encode(s.prove(n.member.profile(), [2; 32]).unwrap().to_bytes());
    let tx = tx_of(&split_salt(&s.records, 9), &[], [pool.notes, at].into_iter());
    let x = n.state.notes.as_ref().unwrap().pay_out(&owned, m.key.q + FEE, &tx, [6; 24], n.member.profile(), [7; 32]).unwrap();
    let payer = Payer::Note(Box::new(NotePays { spend_wire_hex: hex::encode(x.to_bytes()), change: Some(crate::book::a_record(&x.made[0])), admission_hex: None }));
    act(&mut n, Act::Split { of: vec![Sets { market: at, sets: 1, records: wired(&s.records), proof_hex, nonce: 9 }], payer, fee: FEE });
    let mut mine = who.finds(&n, &at);
    assert_eq!(mine.len(), m.key.basis.legs());

    let u = User(ed25519_dalek::SigningKey::from_bytes(&[0x67; 32]));
    n.batch(&[], vec![u.create()]);
    mine.sort_by_key(|o| (0..m.key.basis.legs()).position(|i| panzk_zkvm::solana_squared::partition_market::leg_asset(&m.scope(), i) == o.note.asset_id));
    let to = To::Here(u.at(0));
    let (merge, told) = n.m().claims[&at].market.merge(&mine, 1, (to, FEE), &who.address(), n.member.profile(), [8; 32]).unwrap();
    let Move::Merge { spends, payout, .. } = merge else { unreachable!() };
    let spends_hex = spends.iter().map(|s| hex::encode(s.to_bytes())).collect();
    let taker = takes(&n, &u, at, payout.salt, m.key.q - FEE);
    act(&mut n, Act::Merge { market: at, sets: 1, spends_hex, records: wired(&told), to: taker, fee: FEE });
    assert_eq!((n.has(&at, NATIVE)[0], n.has(&u.at(0), NATIVE)[0]), (0, i128::from(m.key.q - FEE)));
}

/// One market on whether the price rises to a level and one on where it is then, if it does: both paid for at once, ended by the ledger itself at the price that a trade made, and paid at once.
#[test]
fn a_program_over_two_markets_goes_through_the_node() {
    let (mut n, a, _) = two();
    let who = Holder::new(0x71);
    // What a sale of tokens will make of the price, and a level half the way there.
    let (e, now) = (n.e().clmm, Reads::TokensForSol.of(&n.m().clmm));
    let amount = GIVES[1] / 4;
    let (after, _) = n.m().clmm.replay(&n.e().clmm_key, &[Ask { sell: true, amount, least: 1 }.into()]).unwrap();
    let then = Reads::TokensForSol.of(&after);
    let level = now + (then - now) / 2;
    println!("the price goes from {now} to {then}, past {level}");
    let from = n.slot() + 2;
    let touch = Watch { from, every: 1, count: 6, asks: Asks::Touches { up: true, level } };
    let of = |name: &str, watch, given, cuts: Vec<u64>, legs: &[&str]| ClaimsConfig {
        name: name.into(), reads: Reads::TokensForSol, shape: Shape::Ranges { cuts }, legs: legs.iter().map(|l| l.to_string()).collect(), q: 1_000_000, watch, given, rule_hex: None, deadline: from + 50, dealer: None,
    };
    let whether = of("Whether", touch, None, vec![1], &["No", "Yes"]);
    let given = Given { watch: touch, cuts: vec![1], row: 1 };
    let last = Watch { from: from + 7, every: 1, count: 1, asks: Asks::Last };
    let where_ = of("Where, if so", last, Some(given), vec![level], &["Under", "Over", "Not so"]);
    // A price that is known already is no question, nor is one that asks for more than a node keeps.
    let late = ClaimsConfig { watch: Watch { from: 1, ..last }, given: None, legs: vec!["Under".into(), "Over".into()], ..where_.clone() };
    let long = ClaimsConfig { watch: Watch { count: 65, ..touch }, deadline: from + 100, ..whether.clone() };
    for c in [late, long] {
        assert!(!n.refused(MarketAct::Claims { of: Act::Open { of: c } }).is_empty());
    }
    let ends: Vec<Root> = n.act([whether, where_].map(|of| MarketAct::Claims { of: Act::Open { of } }).to_vec()).iter()
        .map(|v| key_of(&hex::decode(v["address_hex"].as_str().unwrap()).unwrap().try_into().unwrap())).collect();

    // Three sets of the one and two of the other, for one signature.
    let splits: Vec<Splitting> = ends.iter().zip([3, 2]).map(|(k, sets)| n.m().claims[k].market.splitting(sets, |_| who.address(), &[sets as u8; 32]).unwrap()).collect();
    let each: Vec<Root> = splits.iter().map(|s| split_salt(&s.records, 4)).collect();
    let tx = tx_of(&portfolio::salt(&each), &[], [a.at(0), ends[0], ends[1]].into_iter());
    let d = leg_message(&n.member.inst, &n.next(), tx, a.at(0), &a.pk(), Moves::lamports(-((5_000_000 + FEE) as i64))).unwrap();
    let payer = Payer::Account { signer_pubkey_hex: a.hex(), signature_hex: a.sign(&d) };
    let sets = splits.iter().zip(&ends).zip([3, 2]).map(|((s, k), sets)| Sets { market: *k, sets, records: wired(&s.records), proof_hex: hex::encode(s.prove(n.member.profile(), [9; 32]).unwrap().to_bytes()), nonce: 4 });
    let both = Act::Split { of: sets.collect(), payer, fee: FEE };
    // One of them alone is not what was signed.
    let Act::Split { of: all, payer, fee } = both.clone() else { unreachable!() };
    assert!(!n.refused(MarketAct::Claims { of: Act::Split { of: all[..1].to_vec(), payer, fee } }).is_empty());
    act(&mut n, both);
    assert_eq!(ends.iter().map(|k| n.has(k, NATIVE)[0]).collect::<Vec<_>>(), [3_000_000, 2_000_000]);

    // The trade, inside the window. The first market ends as soon as the price that it made is settled, before its window is over.
    while n.slot() < from + 1 {
        n.batch(&[], vec![]);
    }
    let o = n.order(&a, e, true, amount, 1, None);
    n.act(vec![o]);
    let traded = n.state.ledger.slot;
    assert_eq!(Reads::TokensForSol.of(&n.m().clmm), then);
    n.batch(&[], vec![]);
    assert!(n.m().claims[&ends[0]].market.state.outcome.is_none());
    n.batch(&[], vec![]);
    assert_eq!((n.m().claims[&ends[0]].market.state.outcome, n.state.ledger.slot), (Some(Outcome::Valid(1)), traded + 2));
    assert!(traded + 2 < touch.end() && n.m().claims[&ends[1]].market.state.outcome.is_none());
    while n.m().claims[&ends[1]].market.state.outcome.is_none() {
        assert!(n.slot() < from + 12);
        n.batch(&[], vec![]);
    }
    // It is where the price then was: over the level.
    assert_eq!(n.m().claims[&ends[1]].market.state.outcome, Some(Outcome::Valid(1)));

    // The legs that pay, of both, in one transaction for one payee.
    let notes = |k: &Root| who.finds(&n, k).into_iter().find(|o| o.note.asset_id == panzk_zkvm::solana_squared::partition_market::leg_asset(&n.m().claims[k].market.scope(), 1)).unwrap();
    let hold: Vec<Holding> = ends.iter().map(|k| (k, notes(k))).map(|(k, o)| Holding { market: &n.m().claims[k].market, at: *k, notes: vec![(o, 1, o.note.amount)] }).collect();
    let moves = redeem_together(&hold, (To::Here(a.at(0)), FEE), &who.address(), n.member.profile(), [0x55; 32]).unwrap();
    let Move::Redeem { payout, .. } = &moves[0].0 else { unreachable!() };
    let tx = tx_of(&payout.salt, &[], [ends[0], ends[1], a.at(0)].into_iter());
    let gets = 5_000_000 - FEE;
    let d = leg_message(&n.member.inst, &n.next(), tx, a.at(0), &a.pk(), Moves::lamports(gets as i64)).unwrap();
    let to = Taker::Account { signer_pubkey_hex: a.hex(), signature_hex: a.sign(&d) };
    let had = n.has(&a.at(0), NATIVE)[0];
    let of = moves.iter().zip(&ends).map(|((m, told), k)| redeems(*k, m, told)).collect();
    act(&mut n, Act::Redeem { of, to, fee: FEE });
    assert_eq!(n.has(&a.at(0), NATIVE)[0] - had, i128::from(gets));
    assert_eq!(ends.iter().map(|k| n.has(k, NATIVE)[0]).collect::<Vec<_>>(), [0, 0]);
}

/// What a network begins with is sound, and its numbers are the pool's price.
#[test]
fn the_first_markets_are_markets() {
    let c = crate::markets::MarketsConfig::standard(7, [400_000_000_000, 90_000_000_000], [1; 32]);
    let all = genesis(&[3; 4], [5; 4], &Pins::default(), &c.claims).unwrap();
    assert_eq!(all.len(), 6);
    for h in all.values() {
        let k = &h.market.key;
        for x in [0, 1, 200_000_000, 225_000_000, 4_444_444, u64::MAX] {
            assert_eq!(k.pays(&Outcome::Valid(x)).unwrap().iter().sum::<u64>(), k.q);
        }
    }
    let mut w = BinWriter::new();
    write(&mut w, &all);
    let b = w.finish();
    assert_eq!(read(&[3; 4], [5; 4], &Pins::default(), &mut BinReader::new(&b)).unwrap(), all);
    assert!(MarketLeg::from_bytes(&b).is_none());
}

/// `u`'s order to buy, paid from its account, and its deposit's name. `i` tells it from others.
fn bid(n: &Net, u: &User, at: Root, basket: [u8; 2], limit: u64, lots: u64, i: u8) -> (Act, Hash) {
    let t = Ticket { batch: n.slot() / OPEN, limit, lots, sell: false, basket: (basket[0], basket[1]), owner: u.pk(), salt: [i; 24] };
    let (_, d, name) = order(&n.m().claims[&at], &t).unwrap();
    let tx = tx_of(&short(&ticket::pay_in(&wide(&at), &[d], None, t.nonce())), &[], [u.at(0), at].into_iter());
    let m = leg_message(&n.member.inst, &n.next(), tx, u.at(0), &u.pk(), Moves::lamports(-((d.amount + FEE) as i64))).unwrap();
    let payer = Payer::Account { signer_pubkey_hex: u.hex(), signature_hex: u.sign(&m) };
    (Act::Bid { market: at, batch: t.batch, limit, lots, basket, salt_hex: hex::encode(t.salt), owner_hex: u.hex(), payer, fee: FEE }, name)
}

/// `u`'s order to sell of `mine`, a note of each leg of the basket in order.
fn offer(n: &Net, u: &User, at: Root, (who, mine): (&Holder, &[Owned]), basket: [u8; 2], limit: u64, lots: u64, i: u8) -> (Act, Hash) {
    let t = Ticket { batch: n.slot() / OPEN, limit, lots, sell: true, basket: (basket[0], basket[1]), owner: u.pk(), salt: [i; 24] };
    let (terms, d, name) = order(&n.m().claims[&at], &t).unwrap();
    let (made, told) = n.m().claims[&at].market.offer(mine, d, terms, &who.address(), n.member.profile(), [0x46; 32]).unwrap();
    let Move::Offer { spends, .. } = made else { unreachable!() };
    let spends_hex = spends.iter().map(|s| hex::encode(s.to_bytes())).collect();
    (Act::Offer { market: at, batch: t.batch, limit, lots, basket, salt_hex: hex::encode(t.salt), owner_hex: u.hex(), spends_hex, records: wired(&told) }, name)
}

/// `u` takes out what the deposit `name` came to, its legs for `who`.
fn take_out(n: &Net, u: &User, at: Root, who: &Holder, name: Hash) -> Act {
    let m = &n.m().claims[&at].market;
    let (_, money, legs) = m.comes_to(&name, n.slot()).unwrap();
    let s = Splitting::new(m.scope(), legs.clone(), |_| who.address(), &name).unwrap();
    let (salt, to) = (take_salt(&name, &s.records), (money != 0).then_some(u.at(0)));
    let tx = tx_of(&salt, &[], std::iter::once(at).chain(to));
    let proof_hex = (!legs.is_empty()).then(|| hex::encode(s.prove(n.member.profile(), [0x45; 32]).unwrap().to_bytes()));
    let signature_hex = u.sign(&partition_hall::take_digest(&m.scope(), &wide(&tx), &name));
    let to = to.map(|_| takes(n, u, at, salt, money - FEE));
    Act::Take { market: at, deposit_hex: hex::encode(name), records: wired(&s.records), proof_hex, fee: if to.is_some() { FEE } else { 0 }, to, signature_hex }
}

/// The ledger goes on by itself until nobody waits in a hall, and the market's last batch.
fn cleared(n: &mut Net, at: &Root) -> Resolution {
    while !n.m().claims[at].market.opened().is_empty() {
        assert!(waits(&n.m().claims, n.slot()));
        n.batch(&[], vec![]);
    }
    let r = n.m().claims[at].cleared.clone().unwrap().1;
    assert_eq!(r.prices.iter().sum::<i64>(), n.m().claims[at].market.key.q as i64, "the legs' prices are a set's");
    r
}

fn leg_of(n: &Net, at: &Root, o: &Owned) -> u16 {
    let scope = n.m().claims[at].market.scope();
    (0..32).find(|i| panzk_zkvm::solana_squared::partition_market::leg_asset(&scope, usize::from(*i)) == o.note.asset_id).unwrap()
}

#[test]
fn large_hall_lists_partial_deposits_in_book_order_without_changing_the_root() {
    let n = Net::new();
    let mut h = n.m().claims[&named(&n, "A loan")].clone();
    let m = partition_hall::market(&h.market.key).unwrap();
    let book = &mut h.market.state.hall.as_mut().unwrap().book;
    for i in 1..=10_000 {
        let d = Deposit { batch: 0, asset: m.goods[0], span: 2, amount: i, owner: [7; 32], tag: [8; 32], salt: [9; 24] };
        book.pay_in(&m, m.start, d, Some(m.goods[1])).unwrap();
    }
    let before = book.committed();
    let expected: Vec<_> = book.entries().map(|(name, x)| json!({
        "deposit": hex::encode(name), "batch": "0", "owner": hex::encode([7; 32]), "lamports": "0",
        "legs": [{ "leg": 1, "amount": dec(x.deposit.amount) }],
    })).collect();
    let view = hall_view(&h, m.start);
    assert_eq!(view["waiting"], json!([]));
    assert_eq!(view["ended"].as_array().unwrap().len(), 10_000);
    assert!(serde_json::to_vec(&view["ended"]).unwrap() == serde_json::to_vec(&expected).unwrap());
    assert_eq!(h.market.state.hall.as_ref().unwrap().book.committed(), before);
}

/// Two who never met make a loan through the market's hall: each pays for its own leg, the market makes the sets, and nobody sold anything. The one then sells its leg to the other, who has
/// whole sets by that, and sells some of them back to the market. The rest is redeemed.
#[test]
fn legs_are_bought_when_nobody_sells_them_and_whole_sets_go_back() {
    let (mut n, a, b) = two();
    let at = named(&n, "A loan");
    let (lender, borrower) = (Holder::new(0x71), Holder::new(0x72));
    let q = n.m().claims[&at].market.key.q;
    let of = |of| MarketAct::Claims { of };
    // Whoever would have two legs at any price needs nobody else's order. At the whole price of a set it is as well off without them, and gets none.
    let ask = |limit| MarketQuote::ClaimHall { address: hex::encode(address_of(&at)), basket: [0, 1], sell: false, limit, lots: 4 };
    assert_eq!([101, 100].map(|l| quote(&n.member, &n.state, &ask(l)).unwrap()["filled"].clone()), [json!("4"), json!("0")]);

    // The lender takes the first two legs together, and pays up to 90 hundredths; the borrower pays up to 20 for the last.
    while n.slot() % OPEN != 0 {
        n.batch(&[], vec![]);
    }
    let (x, lent) = bid(&n, &a, at, [0, 1], 90, 4, 1);
    let late = x.clone();
    let (y, borrowed) = bid(&n, &b, at, [2, 2], 20, 4, 2);
    n.act(vec![of(x), of(y)]);
    assert_eq!(n.has(&at, NATIVE)[0], i128::from(4 * (q / 100 * 110)));
    let seen = view(&n.member, n.m(), n.slot());
    let hall = seen.as_array().unwrap().iter().find(|m| m["of"]["address"] == json!(hex::encode(address_of(&at)))).unwrap()["hall"].clone();
    assert_eq!((hall["waiting"].as_array().unwrap().len(), hall["ended"].as_array().unwrap().len()), (2, 0));
    let r = cleared(&mut n, &at);
    assert_eq!((r.sets, n.m().claims[&at].market.state.sets), (4, 4));
    let held = &n.m().claims[&at];
    let hall = held.market.state.hall.as_ref().unwrap();
    let expected: Vec<_> = hall.book.entries().map(|(name, x)| {
        let (owner, money, legs) = held.market.comes_to(name, n.slot()).unwrap();
        let legs: Vec<_> = legs.into_iter().map(|(leg, amount)| json!({ "leg": leg, "amount": dec(amount) })).collect();
        json!({ "deposit": hex::encode(name), "batch": dec(x.deposit.batch), "owner": hex::encode(owner), "lamports": dec(money), "legs": legs })
    }).collect();
    assert_eq!(serde_json::to_vec(&hall_view(held, n.slot())["ended"]).unwrap(), serde_json::to_vec(&expected).unwrap());
    assert!(n.refused(of(late)).contains("has closed"));
    // Nobody else takes it out.
    let t = take_out(&n, &b, at, &borrower, lent);
    assert!(!n.refused(of(t)).is_empty());
    let t = take_out(&n, &a, at, &lender, lent);
    act(&mut n, t);
    let t = take_out(&n, &b, at, &borrower, borrowed);
    act(&mut n, t);
    assert_eq!((lender.finds(&n, &at).len(), borrower.finds(&n, &at).len()), (2, 1));
    assert_eq!(n.has(&at, NATIVE)[0], i128::from(4 * q), "the account has what the sets cost");

    // The borrower sells its leg, and the lender buys it: then it has whole sets.
    let mine = borrower.finds(&n, &at);
    while n.slot() % OPEN != 0 {
        n.batch(&[], vec![]);
    }
    let (x, sold) = offer(&n, &b, at, (&borrower, &mine), [2, 2], 5, 4, 3);
    let (y, bought) = bid(&n, &a, at, [2, 2], 30, 4, 4);
    n.act(vec![of(x), of(y)]);
    assert!(borrower.finds(&n, &at).is_empty());
    assert_eq!(cleared(&mut n, &at).sets, 0);
    let t = take_out(&n, &b, at, &borrower, sold);
    act(&mut n, t);
    let t = take_out(&n, &a, at, &lender, bought);
    act(&mut n, t);
    assert_eq!((lender.finds(&n, &at).len(), borrower.finds(&n, &at).len(), n.has(&at, NATIVE)[0]), (3, 0, i128::from(4 * q)));

    // It sells three of its four sets whole. Nobody buys, and the market takes them back.
    let mut mine = lender.finds(&n, &at);
    mine.sort_by_key(|o| leg_of(&n, &at, o));
    let (x, back) = offer(&n, &a, at, (&lender, &mine), [0, 2], 90, 3, 5);
    act(&mut n, x);
    assert_eq!((cleared(&mut n, &at).sets, n.m().claims[&at].market.state.sets), (-3, 1));
    let t = take_out(&n, &a, at, &lender, back);
    act(&mut n, t);
    assert_eq!(n.has(&at, NATIVE)[0], i128::from(q));

    // What is left is redeemed at the market's number, to the last lamport.
    while n.m().claims[&at].market.state.outcome.is_none() {
        n.batch(&[], vec![]);
    }
    let k = &n.m().claims[&at].market;
    let pays = k.key.pays(&k.state.outcome.unwrap()).unwrap();
    for o in lender.finds(&n, &at) {
        let leg = leg_of(&n, &at, &o);
        if pays[usize::from(leg)] != 0 {
            let r = redeem(&n, &a, at, &lender, &o, leg, pays[usize::from(leg)]);
            act(&mut n, r);
        }
    }
    assert_eq!(n.has(&at, NATIVE)[0], 0);
}

/// Somebody would have a leg at any price and pays the whole of a set, and nobody would have the other for nothing: it is stranded, and at the outcome it is burned: what it would have been paid stays in the account, and nobody has it. An order that still
/// waited then has no batch any more, and leaves as it came.
#[test]
fn a_market_ends_with_an_order_in_its_hall_and_a_leg_that_nobody_would_have() {
    let (mut n, a, b) = two();
    let who = Holder::new(0x73);
    // It ends in the second slot of a batch of the hall.
    let from = (n.slot() + 8..).find(|s| s % OPEN == 2).unwrap();
    let watch = Watch { from, every: 1, count: 1, asks: Asks::Last };
    let legs = vec!["Nothing".to_string(), "Something".to_string()];
    let c = ClaimsConfig { name: "Whether it has a price".into(), reads: Reads::TokensForSol, shape: Shape::Ranges { cuts: vec![1] }, legs, q: 1_000_000, watch, given: None, rule_hex: None, deadline: from + 50, dealer: None };
    let again = MarketAct::Claims { of: Act::Open { of: ClaimsConfig { name: "The same by another name".into(), ..c.clone() } } };
    let made = act(&mut n, Act::Open { of: c });
    assert!(n.refused(again).contains("\"Whether it has a price\" is open on the same terms"));
    let at = key_of(&hex::decode(made[0]["address_hex"].as_str().unwrap()).unwrap().try_into().unwrap());

    let (x, whole) = bid(&n, &a, at, [0, 0], 101, 3, 1);
    act(&mut n, x);
    let r = cleared(&mut n, &at);
    assert_eq!((r.sets, r.prices, n.m().claims[&at].market.state.hall.as_ref().unwrap().stranded.clone()), (3, vec![1_000_000, 0], vec![0, 3]));
    let t = take_out(&n, &a, at, &who, whole);
    act(&mut n, t);
    assert_eq!((who.finds(&n, &at)[0].note.amount, n.has(&at, NATIVE)[0]), (3, 3_000_000));

    while n.slot() < from + 1 {
        n.batch(&[], vec![]);
    }
    let (x, late) = bid(&n, &b, at, [1, 1], 40, 2, 2);
    act(&mut n, x);
    assert_eq!(n.has(&at, NATIVE)[0], 3_800_000);
    // The next batch, with nothing in it, ends the market and burns what is stranded.
    n.batch(&[], vec![]);
    let h = &n.m().claims[&at];
    assert_eq!((h.market.key.pays(&h.market.state.outcome.unwrap()).unwrap(), h.market.state.hall.as_ref().unwrap().stranded.clone()), (vec![0, 1_000_000], vec![0, 0]));
    assert_eq!((h.burned(), n.has(&at, NATIVE)[0]), (3_000_000, 3_800_000));
    let mut w = BinWriter::new();
    write(&mut w, &n.m().claims);
    assert_eq!(read(&n.member.inst, n.e().clmm, &n.e().chains, &mut BinReader::new(&w.finish())).unwrap(), n.m().claims);

    // The ledger goes on until the order is late, and no longer than that.
    assert!(n.m().claims[&at].market.comes_to(&late, n.slot()).is_err());
    let mut more = 0;
    while waits(&n.m().claims, n.slot()) {
        n.batch(&[], vec![]);
        more += 1;
    }
    assert!((1..=OPEN + CLEAR).contains(&more), "{more}");
    let had = n.has(&b.at(0), NATIVE)[0];
    let t = take_out(&n, &b, at, &who, late);
    act(&mut n, t);
    assert_eq!((n.has(&b.at(0), NATIVE)[0] - had, n.has(&at, NATIVE)[0]), (i128::from(800_000 - FEE), 3_000_000));
}

/// Two orders of one wallet that got nothing come back as lamports alone, with no note in either transaction, and each of them comes back.
#[test]
fn every_order_that_got_nothing_comes_back() {
    let (mut n, a, _) = two();
    let (at, who) = (named(&n, "A loan"), Holder::new(0x74));
    let had = n.has(&a.at(0), NATIVE)[0];
    let mut back = vec![];
    for i in 1..=2 {
        let (x, name) = bid(&n, &a, at, [0, 0], 1, 2, i);
        act(&mut n, x);
        assert_eq!(cleared(&mut n, &at).sets, 0);
        back.push(name);
    }
    for name in back {
        let t = take_out(&n, &a, at, &who, name);
        act(&mut n, t);
    }
    assert!(who.finds(&n, &at).is_empty());
    assert_eq!((n.has(&at, NATIVE)[0], had - n.has(&a.at(0), NATIVE)[0]), (0, i128::from(4 * FEE)), "all of it, but for the four fees");
}
