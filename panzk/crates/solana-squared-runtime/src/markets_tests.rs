// SPDX-License-Identifier: AGPL-3.0-or-later
//! Two people on the venues of a network: a sequencer that proves and a member that does not make the same batches, and every claim has its proof.

use super::*;
use crate::book::{Assembled, DeskState, Draft, Entry, PublicItem, PublicPart, Unsealed, assemble, blind_fee, blind_fee_message, blind_payload};
use crate::cli::KeygenOptions;
use crate::config::load_ed25519_signing_key;
use crate::wire::{MempoolAction, read_claim_proof, write_claim_proof};
use panzk_zkvm::solana_squared::blind_seq::{Payload, SealedOrder};
use panzk_zkvm::solana_squared::economics::Prices;
use panzk_zkvm::solana_squared::{Deposit as Inbound, solana_key};
use panzk_zkvm::solana_squared::step::Batch;
use panzk_zkvm::solana_squared::step::claims::stripped;

const SOL: u64 = 1_000_000_000;

#[path = "markets/agent_tests.rs"]
mod agent_tests;

pub(crate) struct Net {
    _dir: tempfile::TempDir,
    pub(crate) sequencer: Env,
    pub(crate) member: Env,
    pub(crate) state: DeskState,
    /// The records of markets of claims so far.
    pub(crate) told: Vec<(Root, crate::wire::ShieldedRecordWire)>,
}

pub(crate) struct User(pub(crate) SigningKey);

impl User {
    pub(crate) fn pk(&self) -> [u8; 32] {
        self.0.verifying_key().to_bytes()
    }

    pub(crate) fn hex(&self) -> String {
        hex::encode(self.pk())
    }

    pub(crate) fn at(&self, number: u64) -> Root {
        holding(&self.pk(), number)
    }

    pub(crate) fn sign(&self, d: &[u8]) -> String {
        hex::encode(self.0.sign(d).to_bytes())
    }

    pub(crate) fn create(&self) -> MempoolAction {
        MempoolAction::CreateAccount { vk: vk_of(&VkDesc::Signer(self.pk())), commitment: PLAIN, number: 0, signer_pubkey_hex: Some(self.hex()) }
    }
}

impl Net {
    pub(crate) fn new() -> Self {
        Self::with(|_| {})
    }

    /// A network whose venues' configuration `edit` changed before anybody began.
    pub(crate) fn with(edit: impl FnOnce(&mut MarketsConfig)) -> Self {
        let dir = tempfile::tempdir().unwrap();
        // These tests spend the demo house and gift balances. Proof genesis leaves both purses empty.
        let mut made = crate::cli::local_market_steps(&KeygenOptions {
            max_seqs: 1, max_rounds: 1, ticket_bits: 0,
            execution: crate::config::L1ExecutionKind::in_room(crate::cli::ROOM),
            ..KeygenOptions::new(dir.path().join("net"))
        }, false);
        edit(made.manifest.genesis_markets.as_mut().unwrap());
        let env = |n: u8| Env::local_steps(&made.manifest, &dir.path().join(n.to_string()));
        let (mut sequencer, member) = (env(1), env(2));
        sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
        sequencer.house = Some(load_ed25519_signing_key(made.keys_dir.join("house.key")).unwrap());
        let state = DeskState::genesis(&member, &made.manifest).unwrap();
        let mut n = Net { _dir: dir, sequencer, member, state, told: vec![] };
        let first = made.manifest.genesis_markets.as_ref().unwrap().deposits().unwrap();
        n.batch(&first, vec![]);
        n
    }

    pub(crate) fn e(&self) -> &MarketsEnv {
        self.member.markets.as_ref().unwrap()
    }

    pub(crate) fn m(&self) -> &Markets {
        self.state.markets.as_ref().unwrap()
    }

    pub(crate) fn slot(&self) -> u64 {
        self.state.ledger.slot + 1
    }

    /// Lamports, and the asset, of an account.
    pub(crate) fn has(&self, k: &Root, asset: u64) -> [i128; 2] {
        self.state.ledger.get(k).map_or([0; 2], |a| [NATIVE, asset].map(|x| net(&a.holds(), x)))
    }

    /// The ledger as the next batch's actions find it.
    pub(crate) fn next(&self) -> Ledger {
        let mut b = Batch::new(self.member.inst, &self.state.ledger);
        b.tick();
        b.ledger().clone()
    }

    pub(crate) fn batch(&mut self, deposits: &[([u8; 32], u64)], actions: Vec<MempoolAction>) -> Assembled {
        self.batch_with(deposits, actions, &[])
    }

    /// With sealed orders, as the committee opened them.
    fn batch_with(&mut self, deposits: &[([u8; 32], u64)], actions: Vec<MempoolAction>, sealed: &[Unsealed]) -> Assembled {
        let entries: Vec<Entry> = deposits.iter().map(|(to, n)| Entry { of: Inbound::value(*n, solana_key(to)), brings: vec![] }).collect();
        let mut d = Draft::new(&mut self.sequencer, &self.state, &entries).unwrap();
        for action in actions {
            let hall = matches!(action, MempoolAction::Market { act: MarketAct::Basket { .. } });
            let seed_hex = matches!(action, MempoolAction::ShieldedFaucet { .. }).then(|| hex::encode([3; 32]));
            let what = format!("{action:.200?}");
            let item = d.item(&self.sequencer, action, seed_hex).unwrap();
            d.offer(&mut self.sequencer, item).unwrap_or_else(|e| panic!("{e}: {what}"));
            while let Some(action) = d.house_next(&self.sequencer, false).filter(|_| hall) {
                d.offer(&mut self.sequencer, action.into()).unwrap();
            }
        }
        while let Some(action) = d.house_next(&self.sequencer, true).filter(|_| !sealed.is_empty()) {
            d.offer(&mut self.sequencer, action.into()).unwrap();
        }
        let public = PublicPart {
            slot: self.state.tip.slot + 1,
            inbox: self.state.ledger.inbox,
            deposits: entries.iter().map(|e| e.to_bytes().into()).collect(),
            items: d.items().to_vec(),
            prices: [1, 1, 1_000],
            ..PublicPart::default()
        };
        let a = assemble(&mut self.sequencer, &self.state, &public, sealed, true).unwrap();
        let b = assemble(&mut self.member, &self.state, &PublicPart::from_bytes(&public.to_bytes()).unwrap(), sealed, false).unwrap();
        assert_eq!(a.header, b.header);
        let bytes = a.after.to_bytes();
        assert_eq!(b.after.to_bytes(), bytes, "the member makes the whole state");
        assert_eq!(crate::book::again(&mut self.member, &self.state, &a.script, &a.header).unwrap().to_bytes(), bytes);
        assert_eq!(DeskState::from_bytes(&self.member, &bytes).unwrap().to_bytes(), bytes);
        // The proofs go to the others as bytes.
        let proofs: Vec<Proof> = a
            .proofs
            .iter()
            .map(|p| {
                let mut w = BinWriter::new();
                write_claim_proof(&mut w, p).unwrap();
                read_claim_proof(&mut BinReader::new(&w.finish())).unwrap()
            })
            .collect();
        self.member.prepare(a.batch.claims().iter().zip(&proofs)).unwrap();
        assert!(stripped(&self.member.world, &self.member.of, a.batch.claims(), &proofs).unwrap().is_empty());
        self.state = a.after.clone();
        self.told.extend(a.after.records.markets.clone());
        a
    }

    pub(crate) fn act(&mut self, acts: Vec<MarketAct>) -> Vec<Value> {
        let a = self.batch(&[], acts.into_iter().map(|act| MempoolAction::Market { act }).collect());
        a.results.into_iter().map(Result::unwrap).collect()
    }

    pub(crate) fn refused(&mut self, act: MarketAct) -> String {
        let mut d = Draft::new(&mut self.sequencer, &self.state, &[]).unwrap();
        d.item(&self.sequencer, MempoolAction::Market { act }, None).and_then(|i| d.offer(&mut self.sequencer, i)).unwrap_err()
    }

    fn nonce(&self, k: &Root) -> u64 {
        self.state.ledger.get(k).unwrap().as_vk().unwrap().nonce
    }

    pub(crate) fn order(&self, u: &User, venue: Root, sell: bool, amount: u64, least: u64, limit: Option<u128>) -> MarketAct {
        let (k, until) = (u.at(0), self.slot());
        let o = Order { pool: wide(&venue), asset: self.e().asset, ask: Ask { sell, amount, least }, fee: 500, until };
        let d = match limit {
            Some(p) => o.signed_limited_digest(&self.member.inst, &k, self.nonce(&k), p),
            None => o.signed_digest(&self.member.inst, &k, self.nonce(&k)),
        };
        MarketAct::Order { venue, owner_key: k, signer_pubkey_hex: u.hex(), sell, amount, least, limit: limit.map(|p| p.to_string()), fee: 500, until, once: None, signature_hex: u.sign(&d) }
    }

    fn own_book(&self, u: &User) -> Root {
        let maker = hex::encode(address_of(&u.at(0)));
        let q = quote(&self.member, &self.state, &MarketQuote::OwnBook { maker }).unwrap();
        key_of(&decode_hex_exact("", q["address"].as_str().unwrap()).unwrap())
    }

    fn quote(&self, u: &User, book: Root, ask: bool, price: u64, qty: u64) -> MarketAct {
        let (k, until) = (u.at(0), self.slot());
        let q = MakerOrder { book: wide(&book), asset: self.e().asset, maker: 1, quote: Quote { slot: 0, ask, price, qty }, fee: 500, until };
        let d = q.signed_digest(&self.member.inst, &k, self.nonce(&k));
        MarketAct::Quote { book, owner_key: k, signer_pubkey_hex: u.hex(), slot: 0, ask, price, qty, fee: 500, until, once: None, signature_hex: u.sign(&d) }
    }

    fn basket(&self, u: &User, sell: bool, basket: [u8; 2], limit: u64, lots: u64) -> MarketAct {
        self.basket_on(&self.next(), u, sell, basket, limit, lots)
    }

    /// An order of the hall of `u`, sealed: its fee is paid first, so what it signs inside is for the update after.
    fn sealed(&self, u: &User, of: impl Fn(&Self, &Ledger) -> MarketAct) -> Unsealed {
        let (e, mut after) = (self.e(), Batch::new(self.member.inst, &self.next()));
        let (key, bits) = (u.at(0), most_sealed_bits(e));
        let fee = Transaction { salt: [1; 4], legs: vec![leg(key, PLAIN, -1, (NATIVE, 0), Auth::Claimed)], fee: 1, ..Transaction::default() };
        after.transaction(&fee).unwrap();
        let mut holds = Payload::from_bytes(&blind_payload(&MempoolAction::Market { act: of(self, after.ledger()) })).unwrap();
        assert!(holds.message.len() <= ticket::sealed_len(e.goods.len()), "{}", holds.message.len());
        holds.message.resize(ticket::sealed_len(e.goods.len()), b' ');
        let ciphertext = holds.to_bytes();
        let lamports = blind_fee(&Prices { byte: 1, bit: 1, margin: 1_000 }, ciphertext.len(), bits, 0).unwrap();
        let fee = blind_fee_message(&self.member.inst, key, &u.pk(), &PLAIN, self.nonce(&key), self.slot(), &ciphertext, lamports);
        let order = SealedOrder { ticket: 0, payer: u.pk(), ciphertext, bits, tip: 0, fee_signature: u.0.sign(&fee).to_bytes(), fee, void: None, signature: [0; 64] };
        Unsealed { order, holds: Some(holds), void: false }
    }

    fn basket_on(&self, l: &Ledger, u: &User, sell: bool, basket: [u8; 2], limit: u64, lots: u64) -> MarketAct {
        let e = self.e();
        let t = Ticket { batch: e.batch(l.slot), limit, lots, sell, basket: (basket[0], basket[1]), owner: u.pk(), salt: [7; 24] };
        let (_, d) = t.open(e.market()).unwrap();
        let sign = |(tx, from, m)| u.sign(&leg_message(&self.member.inst, l, tx, from, &u.pk(), m).unwrap());
        let signatures = payments(e, &t, &d, &u.pk()).into_iter().map(sign).collect();
        MarketAct::Basket { note: None, signer_pubkey_hex: u.hex(), batch: t.batch, limit, lots, sell, basket, salt_hex: hex::encode(t.salt), fee: 0, signatures }
    }

    fn collect(&self, u: &User, names: &[Hash]) -> MarketAct {
        let (e, l) = (self.e(), self.next());
        let take = |g: Leaving| {
            let d = ticket::leave(&wide(&self.member.inst), &wide(&e.hall), &wide(&g.tx), &g.names, Some(g.asset));
            let to = leg_message(&self.member.inst, &l, g.tx, *g.keys.last().unwrap(), &u.pk(), moves(g.asset, g.amount as i64)).unwrap();
            Take { asset: g.asset, leave_hex: u.sign(&d), to_hex: u.sign(&to) }
        };
        let takes = leaving(e, self.m(), l.slot, &u.pk(), names).unwrap().into_iter().map(take).collect();
        MarketAct::Collect { signer_pubkey_hex: u.hex(), deposits: names.iter().map(hex::encode).collect(), takes }
    }

    pub(crate) fn fund(&self, u: &User) -> MarketAct {
        let (to, l) = (u.at(0), self.next());
        let tx = tx_of(&fund_salt(&to), &[], [holding(&self.e().house, GIFTS), to].into_iter());
        let [lamports, tokens] = self.e().gives(&l).unwrap().map(|n| n as i64);
        let m = Moves { lamports, asset: self.e().asset, amount: tokens };
        MarketAct::Fund { signer_pubkey_hex: u.hex(), signature_hex: u.sign(&leg_message(&self.member.inst, &l, tx, to, &u.pk(), m).unwrap()) }
    }
}

fn name(v: &Value) -> Hash {
    decode_hex_exact("", v["deposit"].as_str().unwrap()).unwrap()
}

fn num(v: &Value) -> u64 {
    v.as_str().unwrap().parse().unwrap()
}

/// Two accounts with the house's test money.
pub(crate) fn two() -> (Net, User, User) {
    let (mut n, a, b) = (Net::new(), User(SigningKey::from_bytes(&[0x61; 32])), User(SigningKey::from_bytes(&[0x62; 32])));
    n.batch(&[], vec![a.create(), b.create()]);
    let gifts = [&a, &b].map(|u| n.fund(u)).to_vec();
    n.act(gifts);
    let usd = n.e().asset;
    assert_eq!(n.has(&a.at(0), usd), GIVES.map(i128::from));
    let again = n.fund(&a);
    assert!(n.refused(again).contains("has had"));
    (n, a, b)
}

/// A gift that was signed for the batch before, or by somebody else, is refused when it is handed in: in a batch it would be a claim that nobody can prove.
#[test]
fn a_gift_signed_for_another_batch_is_not_taken_in() {
    let (mut n, a, b) = (Net::new(), User(SigningKey::from_bytes(&[0x61; 32])), User(SigningKey::from_bytes(&[0x62; 32])));
    n.batch(&[], vec![a.create(), b.create()]);
    // Two people ask at once, and the other's batch is made first.
    let (first, late) = (n.fund(&a), n.fund(&b));
    n.act(vec![first]);
    assert!(n.refused(late).contains("signature"));
    let MarketAct::Fund { signature_hex, .. } = n.fund(&a) else { unreachable!() };
    assert!(n.refused(MarketAct::Fund { signer_pubkey_hex: b.hex(), signature_hex }).contains("signature"));
    let again = n.fund(&b);
    n.act(vec![again]);
    let usd = n.e().asset;
    assert_eq!(n.has(&b.at(0), usd), GIVES.map(i128::from));
}

/// A locked batch is made whatever its proposer put in it, or none would follow it. A gift that nobody could show does nothing in it, at every node alike, and what is left can be proved.
#[test]
fn a_locked_gift_that_nobody_can_show_does_nothing() {
    let (mut n, a, b) = (Net::new(), User(SigningKey::from_bytes(&[0x61; 32])), User(SigningKey::from_bytes(&[0x62; 32])));
    n.batch(&[], vec![a.create(), b.create()]);
    let (first, late) = (n.fund(&a), n.fund(&b));
    n.act(vec![first]);
    let of = |n: &mut Net, act| Draft::new(&mut n.sequencer, &n.state, &[]).unwrap().item(&n.sequencer, MempoolAction::Market { act }, None).unwrap();
    let stale = of(&mut n, late);
    let now = n.fund(&b);
    let good = of(&mut n, now);
    let (unsigned, forged) = (PublicItem { paid_hex: None, ..good.clone() }, PublicItem { paid_hex: Some("5a".repeat(64)), ..good.clone() });
    let public = PublicPart { slot: n.state.tip.slot + 1, inbox: n.state.ledger.inbox, items: vec![stale, unsigned, forged, good], prices: [1, 1, 1_000], ..PublicPart::default() };
    let mut made = assemble(&mut n.sequencer, &n.state, &public, &[], true).unwrap();
    let again = assemble(&mut n.member, &n.state, &public, &[], false).unwrap();
    assert_eq!(made.header, again.header);
    assert_eq!(made.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [false, false, false, true]);
    made.provable(&mut n.member, &public).unwrap();
    // The batch that stopped a network: the second claim is the receiver's, and its signature is of another batch.
    let Proof::Signed { signature, .. } = &mut made.proofs[1] else { panic!("the receiver signs") };
    signature[0] ^= 1;
    assert_eq!(made.provable(&mut n.sequencer, &public).unwrap_err(), "claim 1: the key's signature");
}

/// An account keeps one asset beside lamports. One that has another cannot be paid in the pool's, and its order stops nobody else's: the trades of a batch with the pool are one transaction.
#[test]
fn an_order_that_cannot_be_paid_stops_no_other() {
    let (mut n, a, b) = two();
    let (e, pool) = (n.e().clone(), n.member.pool.clone().unwrap());
    let buys = n.basket(&a, false, [0, 2], 75, 2);
    let mine = name(&n.act(vec![buys])[0]);
    while n.m().waits(&e, n.slot()) {
        n.batch(&[], vec![]);
    }
    let takes = n.collect(&a, &[mine]);
    n.act(vec![takes]);
    let (good, has) = (e.goods[0].asset, a.at(e.goods[0].asset));
    n.batch(&[(address_of(&has), 3 * SOL), (address_of(&pool.pool), n.state.pool.unwrap().lamports)], vec![]);
    assert_eq!(n.has(&has, good), [i128::from(3 * SOL), 2]);
    let until = n.slot();
    let order = |u: &User, owner_key: Root| {
        let o = Order { pool: wide(&pool.pool), asset: pool.amm.asset, ask: Ask { sell: false, amount: SOL, least: 1 }, fee: 500, until };
        let signature_hex = u.sign(&o.signed_digest(&n.member.inst, &owner_key, n.nonce(&owner_key)));
        PublicItem::from(MempoolAction::FissionOrder { owner_key, signer_pubkey_hex: u.hex(), sell: false, amount: SOL, least: 1, fee: 500, until, signature_hex })
    };
    let public = PublicPart { slot: n.state.tip.slot + 1, inbox: n.state.ledger.inbox, items: vec![order(&a, has), order(&b, b.at(0))], prices: [1, 1, 1_000], ..PublicPart::default() };
    let made = assemble(&mut n.sequencer, &n.state, &public, &[], true).unwrap();
    assert_eq!(made.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [false, true], "{:?}", made.results);
    assert_eq!(assemble(&mut n.member, &n.state, &public, &[], false).unwrap().header, made.header);
    made.provable(&mut n.member, &public).unwrap();
}

/// A shielded note pays for an order: the ledger shows the order, the owner and the amount, and not the note. The spend is good for that order alone.
#[test]
fn a_shielded_note_pays_for_an_order_of_the_hall() {
    use dreggference_wire::pool5::pool5_pk_prf;
    use dsig_realcrypto::mlkem_diversified::Wallet;
    use panzk_zkvm::solana_squared::shielded_amm::{self as amm, NoteRecord};
    let mut n = Net::new();
    let (e, pool, sk) = (n.e().clone(), n.member.pool.clone().unwrap(), [0x91; 32]);
    let wallet = Wallet::from_seed(&[0x92; 32], &pool5_pk_prf(&sk));
    n.batch(&[(pool.faucet, 1 << 44)], vec![]);
    let pays = MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(wallet.address(&wallet.index(&[0; 8])).0) };
    n.batch(&[], vec![pays]);
    let record = |r: &ShieldedRecordWire| NoteRecord {
        kem: Box::new(decode_hex_exact("", &r.ciphertext_hex).unwrap()), body: decode_hex_exact("", &r.body_hex).unwrap(), cm: decode_hex_exact("", &r.commitment_hex).unwrap(),
    };
    let owned = amm::receive(&wallet, &sk, &n.state.records.pool.iter().map(record).collect::<Vec<_>>())[0].1;

    // The owner has no account yet: it is only whom the goods are for.
    let u = User(SigningKey::from_bytes(&[0x63; 32]));
    let l = n.next();
    let t = Ticket { batch: e.batch(l.slot), limit: 75, lots: 2, sell: false, basket: (0, 2), owner: u.pk(), salt: [5; 24] };
    let (_, d) = t.open(e.market()).unwrap();
    let tx = tx_of(&basket::pay_in_salt(&wide(&e.hall), &[d], None, t.nonce()), &[], [pool.notes, e.hall].into_iter());
    let spend = n.state.notes.as_ref().unwrap().pay_out(&owned, d.amount + 5_000, &tx, [6; 24], n.member.profile(), [7; 32]).unwrap();
    let note = Some(Box::new(NotePays { spend_wire_hex: hex::encode(spend.to_bytes()), change: Some(crate::book::a_record(&spend.made[0])) }));
    let order = |lots: u64, fee: u64, owner: &User| MarketAct::Basket {
        note: note.clone(), signer_pubkey_hex: owner.hex(), batch: t.batch, limit: 75, lots, sell: false, basket: [0, 2], salt_hex: hex::encode(t.salt), fee, signatures: vec![],
    };
    // Whoever passes it on changes nothing: not the lots, the fee or whom the goods are for.
    for other in [order(1, 5_000, &u), order(2, 6_000, &u), order(2, 5_000, &User(SigningKey::from_bytes(&[0x64; 32])))] {
        assert!(!n.refused(other).is_empty());
    }
    let had = n.has(&pool.notes, NATIVE)[0];
    let out = n.act(vec![order(2, 5_000, &u)]);
    let mine = name(&out[0]);
    assert_eq!(n.has(&pool.notes, NATIVE)[0], had - i128::from(d.amount + 5_000));
    assert!(n.refused(order(2, 5_000, &u)).contains("spent") || !n.refused(order(2, 5_000, &u)).is_empty());
    while n.m().waits(&e, n.slot()) {
        n.batch(&[], vec![]);
    }
    let c = n.collect(&u, &[mine]);
    n.act(vec![c]);
    assert_eq!(e.goods.iter().map(|g| n.has(&u.at(g.asset), g.asset)[1]).collect::<Vec<_>>(), [2, 2, 2]);
}

/// The pool serves its first price to both ends of its liquidity, from what it holds.
#[test]
fn the_first_pool_has_what_its_ticks_promise() {
    let c = MarketsConfig::standard(7, [400_000_000_000, 90_000_000_000], [1; 32]);
    let (e, p) = (MarketsEnv::of(&c).unwrap(), c.clmm().unwrap());
    for sell in [false, true] {
        let paid = |n: u64| p.replay(&e.clmm_key, &[Ask { sell, amount: n, least: 1 }.into()]).unwrap().1[0];
        // The most it takes, to a thousandth: there the price is at the last tick, and past it nothing is filled.
        let (mut lo, mut hi) = (1_000_000u64, 1 << 45);
        while hi - lo > lo / 1_000 {
            let mid = lo + (hi - lo) / 2;
            if paid(mid) != 0 { lo = mid } else { hi = mid }
        }
        let has = p.holds()[usize::from(!sell)];
        assert!(paid(lo) > has / 100 * 95 && paid(lo) < has, "{sell}: {} of {has}", paid(lo));
    }
    // One SOL at the middle price, less a thousandth and the way it moves the price.
    let (_, paid) = p.replay(&e.clmm_key, &[Ask { sell: false, amount: SOL, least: 1 }.into()]).unwrap();
    assert!((224_000_000..225_000_000).contains(&paid[0]), "{}", paid[0]);
    assert!(c.book().ok() && c.book().backed());
}

/// Whoever starts a network says what the pool and the book begin with, for the deposits are its own. They serve the same prices then, on a smaller scale.
#[test]
fn the_venues_begin_with_what_their_founder_names() {
    // As on a network that proofs settle: the house, its gifts and the claims' dealers have nothing.
    let mut standard = MarketsConfig { house_lamports: 0, gift_lamports: 0, ..MarketsConfig::standard(7, [500_000_000, 112_500_000], [1; 32]) };
    standard.claims.iter_mut().for_each(|c| c.dealer = None);
    let owed = |c: &MarketsConfig| c.deposits().unwrap().iter().map(|d| d.1).sum::<u64>();
    assert!(owed(&standard) > 400 * SOL, "{}", owed(&standard));
    assert!(!toml::to_string(&standard).unwrap().contains("venues_over"), "a manifest from before has no such line");
    for most in [LEAST_VENUES, SOL, 10 * SOL, 1_000 * SOL] {
        let c = standard.clone().with_venues_of(most).unwrap();
        let has = owed(&c);
        assert!(has <= most && (has > most / 100 * 95 || c.venues_over == 1), "{has} of {most}");
        assert!(c.book().ok() && c.book().backed());
        let prices = |c: &MarketsConfig| c.book().slots.map(|s| (s.price, s.ask));
        assert_eq!((prices(&c), c.clmm().unwrap().holds().map(|n| n > 0)), (prices(&standard), [true; 2]));
        // A thousandth of what is there trades at the first price, less the fee and the way it moves it.
        let (e, p) = (MarketsEnv::of(&c).unwrap(), c.clmm().unwrap());
        let n = p.holds()[0] / 1_000;
        let (_, paid) = p.replay(&e.clmm_key, &[Ask { sell: false, amount: n, least: 1 }.into()]).unwrap();
        assert!((n * 224 / 1_000..=n * 225 / 1_000).contains(&paid[0]), "{} for {n}", paid[0]);
        // Everybody who reads the manifest has the same ledger.
        let read: MarketsConfig = toml::from_str(&toml::to_string(&c).unwrap()).unwrap();
        assert_eq!(read, c);
        assert_eq!(Markets::genesis(&e, &c).unwrap().clmm, Markets::genesis(&MarketsEnv::of(&read).unwrap(), &read).unwrap().clmm);
    }
    assert!(standard.with_venues_of(LEAST_VENUES - 1).is_err());
}

#[test]
fn a_pool_and_books_take_everybodys_orders_in_one_proof_each() {
    let (mut n, a, b) = two();
    let (clmm, book, usd) = (n.e().clmm, n.e().book, n.e().asset);
    // Both on the pool: one buys, one sells more than the price allows it.
    let out = {
        let orders = vec![n.order(&a, clmm, false, SOL, 220_000_000, None), n.order(&b, clmm, true, 100_000_000, 1 << 40, None)];
        n.act(orders)
    };
    assert!(num(&out[0]["paid"]) >= 220_000_000 && num(&out[1]["paid"]) == 0);
    assert_eq!((out[0]["proof"]["orders"].as_u64(), out[1]["filled"].as_bool()), (Some(2), Some(false)));
    assert_eq!(n.has(&a.at(0), usd)[1], i128::from(GIVES[1] + num(&out[0]["paid"])));
    assert_eq!(n.has(&b.at(0), usd), [i128::from(GIVES[0] - 500), i128::from(GIVES[1])], "one that is not filled pays its fee alone");

    // The book: a taker within its limit, and one whose limit is under every ask.
    let ask = n.m().books[&book].book.slots.iter().filter(|s| s.ask).map(|s| s.price).min().unwrap();
    let out = {
        let orders = vec![n.order(&a, book, false, SOL / 10, 1, Some(ask.into())), n.order(&b, book, false, SOL / 10, 1, Some(u128::from(ask) - 1))];
        n.act(orders)
    };
    assert!(num(&out[0]["paid"]) > 22_000_000 && num(&out[1]["paid"]) == 0);

    // A book of one's own: an offer rests in it, somebody takes a part, and its maker takes the rest and the money out.
    let at = n.own_book(&a);
    let price = ask - 10_000;
    let stranger = n.quote(&b, at, true, price, 1_000_000);
    assert!(n.refused(stranger).contains("no such book"), "nobody opens a book for somebody else");
    let nothing = n.quote(&a, at, true, price, 0);
    assert!(n.refused(nothing).contains("no such book"), "it is opened by an offer");
    let before = n.has(&a.at(0), usd);
    let q = n.quote(&a, at, true, price, 100_000_000);
    n.act(vec![q]);
    assert_eq!(n.has(&a.at(0), usd)[1], before[1] - 100_000_000);
    assert_eq!(view(&n.member, &n.state)["books"].as_array().unwrap().len(), 2);
    let stranger = n.quote(&b, at, true, price, 1_000_000);
    assert!(n.refused(stranger).contains("another maker"));
    let second = n.own_book(&a);
    assert_ne!(second, at);
    let q = n.quote(&a, second, true, price, 1_000_000);
    assert!(n.refused(q).contains("a book already"), "one account takes one place");
    let t = n.order(&b, at, false, SOL / 10, 1, None);
    let paid = num(&n.act(vec![t])[0]["paid"]);
    assert_eq!(u128::from(paid), u128::from(SOL / 10 - SOL / 10_000) * 1_000_000 / u128::from(price));
    let q = n.quote(&a, at, true, price, 0);
    n.act(vec![q]);
    assert_eq!(n.has(&a.at(0), usd), [before[0] - 1_000 + i128::from(SOL / 10 - SOL / 10_000), before[1] - i128::from(paid)]);
    // Its last offer is out, so its place is free, and its maker's next offer opens another.
    assert_eq!(view(&n.member, &n.state)["books"].as_array().unwrap().len(), 1);
    let at = n.own_book(&a);
    let q = n.quote(&a, at, true, price, 1_000_000);
    n.act(vec![q]);
    assert!(n.m().books.contains_key(&at));
}

/// Places in the list are for books that have an offer. With all of them taken the next maker is told so, takers still trade, and a place that an empty
/// book leaves is the next maker's.
#[test]
fn a_book_that_is_emptied_leaves_its_place() {
    let (mut n, a, b) = two();
    let price = n.m().books[&n.e().book].book.slots.iter().filter(|s| s.ask).map(|s| s.price).min().unwrap() - 10_000;
    let at = n.own_book(&a);
    let q = n.quote(&a, at, true, price, 1_000_000);
    n.act(vec![q]);
    let (theirs, free) = (n.m().books[&at].clone(), n.state.markets.clone());
    let full = n.state.markets.as_mut().unwrap();
    (full.books.len() as u64..MOST_BOOKS as u64).for_each(|i| drop(full.books.insert([i, 0, 0, 0], theirs.clone())));
    let next = n.own_book(&b);
    let q = n.quote(&b, next, true, price, 1_000_000);
    assert!(n.refused(q.clone()).contains("all the books"));
    n.state.markets = free;
    let out = n.quote(&a, at, true, price, 0);
    n.act(vec![out, q]);
    assert!(n.m().books.contains_key(&next) && !n.m().books.contains_key(&at));
}

/// The numbers in the guide's page for whoever writes a client.
#[test]
fn the_guide_s_client_signs_what_the_node_checks() {
    let page = include_str!("../../../../docs/guide/trading.md");
    let (me, house) = (User(SigningKey::from_bytes(&[0x61; 32])), SigningKey::from_bytes(&[0x62; 32]).verifying_key().to_bytes());
    let (inst, to, purse) = ([1, 2, 3, 4], me.at(0), holding(&house, GIFTS));
    let account = Account::Vk(VkAccount { vk: wide(&vk_of(&VkDesc::Signer(me.pk()))), floor: None, commitment: wide(&PLAIN), port: vec![(NATIVE, 0)], nonce: 0 });
    let mut l = Ledger::genesis(vec![(to, account)], &[]).unwrap();
    l.slot = 9;
    let gift = leg_message(&inst, &l, tx_of(&fund_salt(&to), &[], [purse, to].into_iter()), to, &me.pk(), Moves { lamports: 3_000_000_000, asset: 7777, amount: 500_000_000 }).unwrap();
    let ask = Ask { sell: false, amount: 100_000_000, least: 22_000_000 };
    let order = Order { pool: solana_key(&[0xd1; 32]), asset: 7777, ask, fee: 5_000, until: 29 }.signed_digest(&inst, &to, 1);
    for n in [&address_of(&to)[..], &address_of(&purse), &gift, &order] {
        assert!(page.contains(&format!("`{}`", hex::encode(n))), "{}", hex::encode(n));
    }
}

/// The guide's table of acts: a request with the fields of its row, and no other, is one that the node reads, and there is a row for every act.
#[test]
fn the_guide_has_the_fields_of_every_act() {
    let page = include_str!("../../../../docs/guide/trading.md");
    let table = page.split("## The acts").nth(1).unwrap().split("\n**").next().unwrap();
    let ticked = |s: &str| s.split('`').skip(1).step_by(2).map(str::to_owned).collect::<Vec<_>>();
    // A value of a field's kind, by its name.
    let value = |act: &str, f: &str| match (act, f) {
        ("root_book_settle", "orders") => json!([{"signer_pubkey_hex":"00","lots":[1]}]),
        (_, "salt") => json!([1, 2, 3, 4]),
        ("basket", "basket") => json!([0, 1]),
        ("order", "limit") | (_, "lower" | "upper") => json!("1"),
        ("venue_order", "order") => json!({ "address": "ab".repeat(32), "owner_key": [1, 2, 3, 4], "number": 1, "fee": 1, "until": 1, "action": { "do": "lock", "shares": 1, "open_at": null } }),
        ("publish_feed", "signatures") => json!(["00", "00"]),
        (_, "venue" | "book" | "owner_key" | "market" | "issuer") => json!([1, 2, 3, 4]),
        (_, "sell" | "ask") => json!(true),
        (_, "signatures" | "deposits") => json!(["00"]),
        (_, "takes") => json!([{ "asset": 1, "leave_hex": "00", "to_hex": "00" }]),
        ("claims", "of") => json!({ "do": "pay", "market": [1, 2, 3, 4], "spend_hex": "00", "records": [] }),
        (_, f) if f.ends_with("_hex") => json!("00"),
        _ => json!(1),
    };
    let mut rows = vec![];
    // The first row is the heading.
    for row in table.lines().filter(|l| l.starts_with("| `")).skip(1) {
        let cells: Vec<&str> = row.split('|').collect();
        let act = ticked(cells[1]).remove(0);
        let fields = ticked(cells[2]);
        let mut body = serde_json::Map::from_iter(fields.iter().map(|f| (f.clone(), value(&act, f))));
        body.insert("act".into(), json!(act));
        let read: MarketAct = serde_json::from_value(body.into()).unwrap_or_else(|e| panic!("{act}: {e}"));
        let has = serde_json::to_value(&read).unwrap();
        for f in &fields {
            assert!(has.get(f).is_some(), "{act} has no field {f}");
        }
        rows.push(act);
    }
    // What serde says of an act that there is not names all that there are.
    let all = serde_json::from_value::<MarketAct>(json!({ "act": "?" })).unwrap_err().to_string();
    let mut all = ticked(all.split("expected").nth(1).unwrap());
    rows.sort();
    all.sort();
    assert_eq!(rows, all);
}

/// After eight thousand accounts, six times as many as whole gifts would have been enough for, the next one is still given a hundred times the fee of an
/// order. The house's quotes are paid from elsewhere.
#[test]
fn the_house_s_gifts_shrink_with_their_purse() {
    let (n, ..) = two();
    let (e, l) = (n.e(), &n.state.ledger);
    let left = n.has(&holding(&e.house, GIFTS), NATIVE)[0] as u64;
    assert_eq!(left, e.gifts - 2 * GIVES[0]);
    let with = |began: u64| MarketsEnv { gifts: began, ..e.clone() }.gives(l);
    assert_eq!(with(2 * left), Some(GIVES));
    assert_eq!(with(2 * left + 2), Some(GIVES.map(|n| n / 2)));
    assert_eq!(with(8 * left), Some(GIVES.map(|n| n / 4)));
    // The purse as the gifts take it.
    let mut left = e.gifts;
    for _ in 0..8_000 {
        let halvings = (0..).find(|k| left >= e.gifts >> k >> 1).unwrap();
        let gift = GIVES[0] >> halvings;
        assert!((100 * 5_000..=left).contains(&gift), "{gift} of {left}");
        left -= gift;
    }
    assert!(6 * (e.gifts / GIVES[0]) < 8_000);
    assert_eq!(n.has(&holding(&e.house, 0), NATIVE)[0], 1_000 * i128::from(SOL));
}

#[test]
fn a_bundle_meets_three_sellers_at_one_price_a_good() {
    let (mut n, a, b) = two();
    let e = n.e().clone();
    let goods: Vec<u64> = e.goods.iter().map(|g| g.asset).collect();
    // The network says before what it does after.
    let q = quote(&n.member, &n.state, &MarketQuote::Hall { basket: [0, 2], sell: false, limit: 75, lots: 3 }).unwrap();
    // One wants all three goods or none; the other the first two, for less than anybody sells them.
    let orders = vec![n.basket(&a, false, [0, 2], 75, 3), n.basket(&b, false, [0, 1], 30, 2)];
    let out = n.act(orders);
    let (mine, theirs) = (name(&out[0]), name(out.iter().skip(1).find(|v| !v["deposit"].is_null() && name(v) != name(&out[0]) && n.m().opened[&name(v)].owner == b.pk()).unwrap()));
    assert_eq!(n.m().opened.len(), 2 + QUOTES.len(), "the house answers");
    let paid = n.has(&a.at(0), NATIVE)[0];
    assert_eq!(paid, i128::from(GIVES[0] - 75 * 3 * e.market().table[1]));
    // An order is for a batch that takes orders.
    let late = MarketAct::Basket { note: None, batch: 1_000_000, signer_pubkey_hex: a.hex(), limit: 1, lots: 1, sell: false, basket: [0, 0], salt_hex: hex::encode([1; 24]), fee: 0, signatures: vec![hex::encode([0; 64])] };
    assert!(!n.refused(late).is_empty());

    // The ledger goes on by itself until the batch is over.
    let (before, opened) = (n.m().hall.clone(), n.m().opened.clone());
    for _ in 0..e.market().open + 1 {
        assert!(!Draft::new(&mut n.sequencer, &n.state, &[]).unwrap().is_empty() || !n.m().waits(&e, n.slot()));
        n.batch(&[], vec![]);
    }
    assert!(!n.m().waits(&e, n.slot()) && Draft::new(&mut n.sequencer, &n.state, &[]).unwrap().is_empty());
    let r = &n.m().resolved[0].of;
    let level = e.market().table[1] as i64;
    assert_eq!(r.prices.iter().map(|p| p / level).collect::<Vec<_>>(), [40, 20, 10]);
    assert_eq!(q["prices"].as_array().unwrap().iter().map(|p| num(p) as i64).collect::<Vec<_>>(), r.prices);
    let fill = |d: &Hash| r.listed.iter().find(|l| l.deposit == *d).unwrap().fill;
    assert_eq!((fill(&mine), fill(&theirs)), (3, 0));

    // Whoever resolves it lists everybody, or it is not resolved.
    let slot = e.market().window(r.batch).unwrap().0;
    let resolve = |r: Resolution| basket::moved(&e.hall_key, &before, &Move::Resolve { resolution: r, certificate: None }, slot);
    assert!(resolve(r.clone()).is_ok());
    let without = opened.iter().filter(|(d, _)| **d != theirs).map(|(d, t)| (*d, *t)).collect();
    assert!(resolve(before.clear(e.market(), r.batch, &without).unwrap()).unwrap_err().contains("without all"));
    let mut dear = r.clone();
    dear.prices[0] += 1;
    assert!(resolve(dear).is_err());

    // Each takes out what is theirs, the goods into accounts of their own.
    let acts = vec![n.collect(&a, &[mine]), n.collect(&b, &[theirs])];
    n.act(acts);
    assert_eq!(goods.iter().map(|g| n.has(&a.at(*g), *g)[1]).collect::<Vec<_>>(), [3, 3, 3]);
    assert_eq!(n.has(&a.at(0), NATIVE)[0], i128::from(GIVES[0] - 70 * 3 * e.market().table[1]));
    assert_eq!(n.has(&b.at(0), NATIVE)[0], i128::from(GIVES[0]));

    // One of the goods goes back to the house's bid.
    let sells = n.basket(&a, true, [0, 0], 30, 2);
    let sold = name(&n.act(vec![sells])[0]);
    assert_eq!(n.has(&a.at(goods[0]), goods[0])[1], 1);
    while n.m().waits(&e, n.slot()) {
        n.batch(&[], vec![]);
    }
    let got = n.has(&a.at(0), NATIVE)[0];
    let c = n.collect(&a, &[sold]);
    n.act(vec![c]);
    assert!(n.has(&a.at(0), NATIVE)[0] >= got + i128::from(2 * 30 * e.market().table[1]));

    // What the hall and its stores hold is what the deposits may take out.
    let claims = n.m().hall.claims(e.market());
    assert_eq!(n.has(&e.hall, NATIVE)[0] as u128, claims.get(&NATIVE).copied().unwrap_or(0));
    for (g, k) in goods.iter().zip(&e.stores) {
        assert_eq!(n.has(k, *g)[1] as u128, claims.get(g).copied().unwrap_or(0));
    }

    // A store that pays without its market, and a market whose store pays another amount than its deposits take.
    let thief = |n: &Net, market: bool| {
        let mut b = Batch::new(n.member.inst, &n.next());
        let (store, to) = (e.stores[0], a.at(goods[0]));
        let mut legs = vec![leg(store, PLAIN, 0, (goods[0], -5), Auth::Claimed), leg(to, PLAIN, 0, (goods[0], 5), Auth::Claimed)];
        let mut keys = vec![store, to];
        let hall = n.m().hall.clone();
        if market {
            legs.push(leg(e.hall, short(&basket::commitment(&hall)), 0, (NATIVE, 0), Auth::Claimed));
            keys.push(e.hall);
        }
        let salt = [9; 4];
        let tx = tx_of(&salt, &[], keys.into_iter());
        let m = leg_message(&n.member.inst, &n.next(), tx, to, &a.pk(), moves(goods[0], 5)).unwrap();
        b.transaction(&Transaction { salt, legs, ..Transaction::default() }).unwrap();
        let mut proofs = vec![Proof::BasketStore(e.store(goods[0])), Proof::Signed { desc: VkDesc::Signer(a.pk()), signature: decode_hex_exact("", &a.sign(&m)).unwrap() }];
        if market {
            let resolution = Resolution { batch: 0, listed: vec![], prices: vec![0; 3], sets: 0, left: vec![0; 3], least: vec![] };
            proofs.push(Proof::BasketMarket(Box::new(MarketLeg { key: e.hall_key.clone(), before: hall, action: Move::Resolve { resolution, certificate: None } })));
        }
        stripped(&n.member.world, &n.member.of, b.claims(), &proofs).unwrap_err()
    };
    assert!(thief(&n, false).contains("stores do not move"), "{}", thief(&n, false));
    assert!(!thief(&n, true).is_empty());
}

/// Two goods are sold together to people who want one of them each time, and what nobody wants of a bundle goes back to its seller.
#[test]
fn a_bundle_is_sold_whole() {
    let (mut n, a, b) = two();
    let e = n.e().clone();
    let (goods, level) = (e.goods.iter().map(|g| g.asset).collect::<Vec<_>>(), e.market().table[1] as i128);
    let wait = |n: &mut Net| while n.m().waits(&e, n.slot()) { n.batch(&[], vec![]); };
    // The house sells them all three goods.
    let buys = vec![n.basket(&a, false, [0, 2], 75, 6)];
    let mine = name(&n.act(buys)[0]);
    wait(&mut n);
    let takes = vec![n.collect(&a, &[mine])];
    n.act(takes);
    let has = |n: &Net, u: &User| goods.iter().map(|g| n.has(&u.at(*g), *g)[1]).collect::<Vec<_>>();
    assert_eq!(has(&n, &a), [6, 6, 6]);

    // Four pairs of the first two goods at 51 each: the house bids 36 and 17 for them.
    let before = n.has(&a.at(0), NATIVE)[0];
    let q = quote(&n.member, &n.state, &MarketQuote::Hall { basket: [0, 1], sell: true, limit: 51, lots: 4 }).unwrap();
    assert_eq!(num(&q["filled"]), 4);
    let sells = n.basket(&a, true, [0, 1], 51, 4);
    // One signature for two goods, or the same twice, is refused, and nothing of the bundle stays in the hall.
    let but = |f: &dyn Fn(&mut Vec<String>)| { let mut s = sells.clone(); if let MarketAct::Basket { signatures, .. } = &mut s { f(signatures) } s };
    for bad in [but(&|s| { s.pop(); }), but(&|s| s[1] = s[0].clone()), but(&|s| s.swap(0, 1))] {
        assert!(!n.refused(bad).is_empty());
        assert!(n.m().hall.entries().all(|(_, x)| x.deposit.owner != a.pk()));
    }
    let sold = name(&n.act(vec![sells])[0]);
    assert_eq!(has(&n, &a), [2, 2, 6]);
    wait(&mut n);
    let r = n.m().resolved[0].of.clone();
    assert!(r.prices[0] + r.prices[1] >= 51 * level as i64 && r.listed.iter().find(|l| l.deposit == sold).unwrap().fill == 0);
    let takes = vec![n.collect(&a, &[sold])];
    n.act(takes);
    assert_eq!(n.has(&a.at(0), NATIVE)[0], before + 4 * i128::from(r.prices[0] + r.prices[1]));

    // Forty of a pair that costs less than the first good alone: the house wants twenty of each at its bids, and a stranger more of the first.
    let more = vec![n.basket(&a, false, [0, 1], 75, 20)];
    let mine = name(&n.act(more)[0]);
    wait(&mut n);
    let takes = vec![n.collect(&a, &[mine])];
    n.act(takes);
    let (mut acts, had) = (vec![n.basket(&a, true, [0, 1], 1, 22)], has(&n, &a));
    assert_eq!(had, [22, 22, 6]);
    acts.push(n.basket(&b, false, [0, 0], 50, 15));
    let out = n.act(acts);
    let pairs = name(&out[0]);
    wait(&mut n);
    let r = n.m().resolved[0].of.clone();
    let shown = resolution_json(&e, &n.m().resolved[0]);
    let of_mine = shown["orders"].as_array().unwrap().iter().find(|o| o["deposit"] == hex::encode(pairs)).unwrap();
    let back: u64 = of_mine["back"].as_array().unwrap().iter().map(num).sum();
    assert_eq!(back, r.left.iter().sum::<u64>());
    r.left.iter().zip(&r.prices).for_each(|(left, p)| assert!(*left == 0 || *p == 0));
    // What the hall and its stores hold is what the deposits may take out.
    let claims = n.m().hall.claims(e.market());
    for (g, k) in goods.iter().zip(&e.stores) {
        assert_eq!(n.has(k, *g)[1] as u128, claims.get(g).copied().unwrap_or(0));
    }
}

/// Sealed orders of the hall: what everybody sees of them before the batch is locked says nothing of what they are, they run only when no other order can come into
/// their batch, and the house has its offers there though it cannot read them.
#[test]
fn a_sealed_order_opens_when_nobody_can_answer_it() {
    let (mut n, a, b) = two();
    let e = n.e().clone();
    let closes = |n: &Net| e.market().window(e.batch(n.slot())).unwrap().0;
    let last = |n: &Net| n.slot() + 1 == closes(n);
    while last(&n) {
        n.batch(&[], vec![]);
    }
    // Before the last slot of the window: it pays its fee and is in no batch of the hall.
    let had = n.has(&a.at(0), NATIVE)[0];
    let early = n.sealed(&a, |n, l| n.basket_on(l, &a, false, [0, 2], 75, 2));
    let paid = early.order.ciphertext.len();
    let out = n.batch_with(&[], vec![], &[early]);
    assert_eq!((out.ran, n.m().opened.len()), (vec![false], 0));
    assert!(n.has(&a.at(0), NATIVE)[0] < had - paid as i128 && n.has(&a.at(0), NATIVE)[0] > had - i128::from(GIVES[0] / 100));

    // Nobody waits, so the ledger would stand still. It goes on for whoever asks.
    while last(&n) {
        n.batch(&[], vec![]);
    }
    assert!(!n.m().waits(&e, n.slot()) && Draft::new(&mut n.sequencer, &n.state, &[]).unwrap().is_empty());
    let told = n.act(vec![MarketAct::Call {}]);
    assert_eq!(num(&told[0]["closes"]), closes(&n));
    while !last(&n) {
        assert!(!Draft::new(&mut n.sequencer, &n.state, &[]).unwrap().is_empty());
        n.batch(&[], vec![]);
    }

    // The last slot: one buys all goods and one the first two. The two orders look alike, and like any other.
    let all = [n.sealed(&a, |n, l| n.basket_on(l, &a, false, [0, 2], 75, 2)), n.sealed(&b, |n, l| n.basket_on(l, &b, false, [0, 1], 62, 1))];
    let seen = |u: &Unsealed| (u.order.ciphertext.len(), u.order.bits, u.order.tip, u.order.fee.len());
    for (sell, basket, lots) in [(true, [0, 2], 255), (true, [1, 1], 1), (false, [2, 2], 9)] {
        assert_eq!(seen(&n.sealed(&a, |n, l| n.basket_on(l, &a, sell, basket, 200, lots))), seen(&all[0]));
    }
    assert_eq!(seen(&all[0]), seen(&all[1]));
    let batch = e.batch(n.slot());
    let out = n.batch_with(&[], vec![], &all);
    assert_eq!(out.ran, [true, true]);
    assert_eq!((n.m().opened.len(), n.m().opened.values().filter(|t| t.owner == e.house).count()), (2 + QUOTES.len(), QUOTES.len()));
    // It is resolved in the next slot, and nobody was in between.
    n.batch(&[], vec![]);
    let r = n.m().resolved[0].of.clone();
    assert_eq!(r.batch, batch);
    let fills: Vec<_> = r.listed.iter().filter(|l| l.terms.owner != e.house).map(|l| l.fill == l.terms.lots).collect();
    assert_eq!(fills, [true, true]);

    // What an order asks for is what it paid for, and a note pays for none: the pool's gate could not look at it.
    while !last(&n) {
        n.act(vec![MarketAct::Call {}]);
    }
    let mut cheap = n.sealed(&a, |n, l| n.basket_on(l, &a, false, [0, 0], 50, 1));
    let act = |u: &Unsealed| serde_json::from_slice::<MempoolAction>(&u.holds.as_ref().unwrap().message).unwrap();
    let MempoolAction::Market { act: one } = act(&cheap) else { panic!("an act of a market") };
    assert!(sealed_bits(&n.member, &one, n.slot()).unwrap() <= cheap.order.bits);
    let MarketAct::Basket { signer_pubkey_hex, batch, limit, lots, sell, basket, salt_hex, fee, signatures, .. } = one else { panic!("an order") };
    let note = Some(Box::new(NotePays { spend_wire_hex: String::new(), change: None }));
    let noted = MarketAct::Basket { note, signer_pubkey_hex, batch, limit, lots, sell, basket, salt_hex, fee, signatures };
    assert!(sealed_bits(&n.member, &noted, n.slot()).is_err());
    assert!(sealed_bits(&n.member, &MarketAct::Call {}, n.slot()).is_err());
    cheap.holds = Some(Payload::from_bytes(&blind_payload(&MempoolAction::Market { act: noted })).unwrap());
    let out = n.batch_with(&[], vec![], &[cheap]);
    assert_eq!(out.ran, [false]);
}

/// An agent's episodes draw from its own beacon trees rather than producer block draws: terms without a beacon are refused, and one with a beacon cuts cleanly even on a single-operator network.
#[test]
fn without_producers_nobody_cuts_off_an_agents_letters() {
    use crate::wire::AgentAct;
    use panzk_zkvm::solana_squared::agent::{Beacon, Brain, Mind, Terms};
    let mut n = Net::new();
    let bad = Terms { least: 5_000, reserve: 1, epoch_cap: 1, epoch_slots: 100, bounty: 5_000, room: 8, words: 16, lapse: 3_600, delay: 1_800, asset_caps: vec![], soon_vks: vec![], asks: None, beacon: Beacon::default() };
    let bad_make = MempoolAction::AgentCreate { terms_hex: hex::encode(bad.to_bytes()), mind_hex: hex::encode(Mind::Vk(Brain::letters().digest()).to_bytes()), number: 0, brain: None };
    let mut bad_draft = Draft::new(&mut n.sequencer, &n.state, &[]).unwrap();
    assert!(bad_draft.offer(&mut n.sequencer, bad_make.into()).is_err());
    drop(bad_draft);
    let terms = Terms { beacon: Beacon { depth: 6, roots: vec![[1, 2, 3, 4]] }, ..bad };
    let made = MempoolAction::AgentCreate { terms_hex: hex::encode(terms.to_bytes()), mind_hex: hex::encode(Mind::Vk(Brain::letters().digest()).to_bytes()), number: 0, brain: None };
    let a = n.batch(&[], vec![made]);
    assert!(a.results[0].is_ok(), "{:?}", a.results);
    let address_hex = a.results[0].as_ref().unwrap()["address_hex"].as_str().unwrap().to_string();
    let cut = MempoolAction::AgentMove { address_hex, what: AgentAct::Cut, number: 1, with: None };
    let mut d = Draft::new(&mut n.sequencer, &n.state, &[]).unwrap();
    let why = d.offer(&mut n.sequencer, cut.into()).map(|_| ()).unwrap_err();
    assert!(!why.contains("producers"), "{why}");
    n.batch(&[([9; 32], 7_000)], vec![]);
}

/// A fresh `--demo-cohort` cluster boots pre-seeded with live zero-signer canonical markets
/// (ETH/USD, SOL/USD, Base 8453 WETH/USDC, Robinhood 4663 tokenized equity), verified chain checkpoints,
/// generous gift & faucet reserves, credentials issuer, and `[relayer]` attached to `light-client.toml`.
#[test]
fn demo_cohort_cluster_seeds_live_markets_checkpoints_gifts_and_relayer() {
    use crate::cli::KeygenOptions;
    use crate::cohort_feeds::{Chain, demo_relayer_config};
    use crate::config::RoleConfig;

    // Somewhere that has a file of anchors, as `slot-receipt` writes one.
    let serve = |slots: Option<u64>| {
        use std::io::{BufRead as _, Write as _};
        let mut file = vec![];
        slots.inspect(|n| crate::cohort_feeds::tests::numbered_slots(486_374_939, *n).write(&mut file));
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}/", listener.local_addr().unwrap());
        std::thread::spawn(move || {
            for s in listener.incoming() {
                let mut s = s.unwrap();
                let mut r = std::io::BufReader::new(s.try_clone().unwrap());
                let (mut first, mut line) = (String::new(), String::new());
                r.read_line(&mut first).unwrap();
                while r.read_line(&mut line).unwrap() > 2 {
                    line.clear();
                }
                let status = if slots.is_some() && first.starts_with("GET /slots.anchors ") { "200 OK" } else { "404 Not Found" };
                write!(s, "HTTP/1.1 {status}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n", file.len()).unwrap();
                s.write_all(&file).unwrap();
            }
        });
        url
    };
    let dir = tempfile::tempdir().unwrap();
    let relayer = |anchors: Option<String>| demo_relayer_config(
        None,
        Some("http://127.0.0.1:8545".into()),
        Some("http://127.0.0.1:5052".into()),
        Some("http://127.0.0.1:9545".into()),
        Some("http://127.0.0.1:9645".into()),
        anchors,
    );
    let options = |relayer: &Option<crate::chain_relayer::RelayerConfig>| KeygenOptions {
        max_seqs: 2,
        max_rounds: 1,
        ticket_bits: 0,
        demo_cohort: true,
        // The relayer needs the demo cohort's live markets.
        execution: crate::config::L1ExecutionKind::in_room(crate::cli::ROOM),
        relayer: relayer.clone(),
        ..KeygenOptions::new(dir.path().join("demo-net"))
    };
    // Where the anchors are named and not there, or too few, nothing is made.
    for (slots, why) in [(None, "no slots.anchors there"), (Some(63), "fewer anchors")] {
        let o = options(&relayer(Some(serve(slots))));
        for rich in [false, true] {
            assert!(crate::cli::generate_network(&o, rich).unwrap_err().contains(why));
            assert!(!o.out_dir.exists());
        }
    }
    let relayer = relayer(Some(serve(Some(64))));
    // As `keygen --demo-cohort` and `localnet up --demo-cohort` make it. A light client whose relayer reads a chain that the network does not follow would not start.
    let own = crate::cli::generate_network(&KeygenOptions { out_dir: dir.path().join("own-net"), ..options(&relayer) }, false).unwrap();
    let opened = MarketsEnv::of(own.manifest.genesis_markets.as_ref().unwrap()).unwrap();
    RoleConfig::load(&own.light_client).unwrap().relayer.unwrap().check(&opened.chains).unwrap();
    assert!(own.manifest.genesis_markets.as_ref().unwrap().claims.iter().any(|c| c.name.contains("SOL")));
    let made = crate::cli::generate_network(&options(&relayer), true).unwrap();

    let m = &made.manifest;
    assert!(m.genesis_credentials.is_some(), "demo cohort enables credentials faucet");
    let pool = m.genesis_pool.as_ref().expect("demo cohort pool");
    assert!(pool.faucet_lamports >= 10_000_000_000_000);
    let mkts = m.genesis_markets.as_ref().expect("demo cohort markets");
    assert!(mkts.gift_lamports >= 10_000_000_000_000);
    let env = MarketsEnv::of(mkts).unwrap();
    assert!(env.chains.follows(&Chain::Ethereum(1)));
    assert!(env.chains.follows(&Chain::Ethereum(8_453)));
    assert!(env.chains.follows(&Chain::Ethereum(4_663)));
    assert!(env.chains.follows(&Chain::Solana(panzk_zkvm::solana_squared::canonical_markets::SOLANA)));
    assert_eq!(crate::config::NetworkManifest::load(&made.network).unwrap(), *m);
    assert!(mkts.claims.iter().any(|c| c.name.contains("Base")));
    assert_eq!(mkts.claims.iter().any(|c| c.name.contains("Robinhood")), std::env::var_os("SSQ_ROBINHOOD_EQUITY_ORACLE").is_some());
    assert!(mkts.claims.iter().any(|c| c.name.contains("ETH") && !c.name.contains("Base")));
    assert!(mkts.claims.iter().any(|c| c.name.contains("SOL")));
    let state = Markets::genesis(&env, mkts).unwrap();
    assert_eq!(state.claims.len(), mkts.claims.len());
    // Light-client node config carries the configured `[relayer]` for out-of-the-box chain feeding.
    let lc = RoleConfig::load(&made.light_client).unwrap();
    assert_eq!(lc.relayer, relayer);
    lc.relayer.as_ref().unwrap().check(&env.chains).unwrap();
}

#[test]
fn root_book_rejects_retired_orders_and_unfunded_snapshots() {
    let n = Net::new();
    let book = &n.e().root_book;
    let lots = vec![1u64; book.channels().len() * book.tiers()];
    assert!(serde_json::from_value::<MarketQuote>(json!({"venue":"root_book","lots":lots})).is_err());
    for body in [
        json!({"act":"root_book_order","owner_hex":hex::encode([1;32]),"lots":lots,
            "cash_amount":200,"cash_salt_hex":hex::encode([2;24]),
            "good_amounts":vec![1;book.goods()],"good_salts_hex":vec![hex::encode([3;24]);book.goods()]}),
        json!({"act":"root_book_clear","scale":100,"search_budget":4096}),
    ] {
        assert!(serde_json::from_value::<MarketAct>(body).is_err());
    }
    let markets = view(&n.member, &n.state);
    assert!(markets["venueProofs"].as_array().unwrap().iter().all(|row| row["venue"] != "rootBookQueue"));
    let mut saved = n.m().clone();
    saved.root_last = Some(RootBookClearingRecord {
        seq: 1, orders: 2, prices_num: vec![1; book.goods()], prices_denom: 1, fills: lots,
    });
    let encode = |m: &Markets| {
        let mut w = BinWriter::new();
        m.write(&mut w);
        w.finish()
    };
    let start = encode(n.m()).len();
    let mut bytes = encode(&saved);
    let read = |b: &[u8]| Markets::read(n.e(), &mut BinReader(b));
    assert_eq!(read(&bytes).unwrap().root_last, saved.root_last);
    bytes[start] = 1;
    assert!(read(&bytes).is_none());
    bytes[start] = 0;
    // Empty queue count, option tag and sequence precede the tagged order count.
    bytes[start + 4 + 1 + 8 + 7] &= 0x7f;
    assert!(read(&bytes).is_none());
}
