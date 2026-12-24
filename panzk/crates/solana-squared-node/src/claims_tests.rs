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
    let payer = Payer::Note(Box::new(NotePays { spend_wire_hex: hex::encode(x.to_bytes()), change: None, admission_hex: None }));
    act(&mut n, Act::Split { of: vec![Sets { market: at, sets: 1, records: wired(&s.records), proof_hex, nonce: 9 }], payer, fee: FEE });
    let mut mine = who.finds(&n, &at);
    assert_eq!(mine.len(), m.key.basis.legs());

    let u = User(ed25519_dalek::SigningKey::from_bytes(&[0x67; 32]));
    n.batch(&[], vec![u.create()]);
    mine.sort_by_key(|o| (0..6).position(|i| panzk_zkvm::solana_squared::partition_market::leg_asset(&m.scope(), i) == o.note.asset_id));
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
    let (after, _) = panzk_zkvm::solana_squared::fission_clmm::replay(&n.e().clmm_key, &n.m().clmm, &[Ask { sell: true, amount, least: 1 }.into()]).unwrap();
    let then = Reads::TokensForSol.of(&after);
    let level = now + (then - now) / 2;
    println!("the price goes from {now} to {then}, past {level}");
    let from = n.slot() + 2;
    let touch = Watch { from, every: 1, count: 6, asks: Asks::Touches { up: true, level } };
    let of = |name: &str, watch, given, cuts: Vec<u64>, legs: &[&str]| ClaimsConfig {
        name: name.into(), reads: Reads::TokensForSol, shape: Shape::Ranges { cuts }, legs: legs.iter().map(|l| l.to_string()).collect(), q: 1_000_000, watch, given, deadline: from + 50,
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
    let all = genesis(&[3; 4], [5; 4], &c.claims).unwrap();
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
    assert_eq!(read(&[3; 4], [5; 4], &mut BinReader::new(&b)).unwrap(), all);
    assert!(MarketLeg::from_bytes(&b).is_none());
}
