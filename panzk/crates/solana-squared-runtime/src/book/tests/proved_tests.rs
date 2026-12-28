// SPDX-License-Identifier: AGPL-3.0-or-later
//! Orders that one-time keys signed, on a network whose batches L1 checks by proofs: in one batch with a spend of private notes, and as the proof of that batch takes them in.

use panzk_zkvm::solana_squared::shielded_amm::Owned;
use panzk_zkvm::solana_squared::shielded_note::exit_notes;

use dreggference_wire::pool5::{POOL5_QUAD_DEPTH, SparsePool5Tree};

use super::*;
use crate::core::{Inside, inside, is_taken_in, taken_in};
use crate::l1_shown::Shown as OnL1;

#[path = "partition_creation.rs"]
mod partition_creation;
#[path = "margin.rs"]
mod margin;

/// Two public accounts under one-time keys, on a network that settles by proofs. The first paid for a private note.
struct Street {
    t: Two,
    keys: [Keys; 2],
    at: [Root; 2],
    note: Owned,
    house: SigningKey,
    _dir: tempfile::TempDir,
}

const FEE: u64 = 5_000;

impl Street {
    fn new() -> Self { Self::configured(false) }

    fn configured(feed: bool) -> Self {
        let dir = tempfile::tempdir().unwrap();
        let keys = [Keys::new([1; 32]), Keys::new([2; 32])];
        let at = [0, 1].map(|i: usize| home_of(&keys[i].vk(), None, &PLAIN, 0));
        let bearer_feeds = feed.then(|| {
            // Configure the binary range *before* serializing the genesis ledger.
            let reporters = [at[0], at[1], home_of(&Keys::new([3; 32]).vk(), None, &PLAIN, 0)]
                .map(|a| hex::encode(address_of(&a)));
            let file = dir.path().join("reporters.json");
            let specs = [markets::bearer::FeedSpec { source: 3, closes: Some(10), time: 13, reporters }];
            std::fs::write(&file, serde_json::to_vec(&specs).unwrap()).unwrap();
            file
        });
        let options = KeygenOptions { demo_dealer: true, bearer_feeds, max_seqs: if feed { 20 } else { 8 }, max_rounds: 1,
            ticket_bits: 0, execution: L1ExecutionKind::in_room(crate::cli::ROOM), ..KeygenOptions::new(dir.path().join("net")) };
        let made = generate_cluster_configs(&options).unwrap();
        let m = &made.manifest;
        let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        t.sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
        assert!(t.member.claimless && t.member.proved);
        // The network's first deposits, and an account for each.
        let begins: Vec<([u8; 32], u64)> = m.genesis_pool.as_ref().unwrap().deposits().unwrap().iter().map(|(k, n)| (k[..32].try_into().unwrap(), *n)).collect();
        assert_eq!(begins.len(), 3);
        let markets = m.genesis_markets.as_ref().unwrap();
        let toml = toml::to_string(markets).unwrap();
        assert_eq!(toml::from_str::<markets::MarketsConfig>(&toml).unwrap().proof_shapes, markets.proof_shapes);
        let venues = markets.deposits().unwrap();
        let e = t.member.markets.as_ref().unwrap();
        let mut expected = vec![address_of(&e.clmm), address_of(&e.book)];
        let dealers: Vec<_> = t.state.markets.as_ref().unwrap().claims.values().filter_map(|h| h.dealer.as_ref()).collect();
        let shape = panzk_zkvm::solana_squared::venue_circuit::general::DEALER_SHAPE;
        let file = std::path::Path::new("verifier").join(shape).join("verifier.desc");
        assert!(panzk_zkvm::solana_squared::step::fold::files().contains(&file));
        assert_eq!(dealers.len(), 1);
        for d in dealers {
            assert!(venues.contains(&(address_of(&d.address), d.state.cash as u64)));
            expected.push(address_of(&d.address));
        }
        assert_eq!(venues.iter().map(|(at, _)| *at).collect::<Vec<_>>(), expected);
        assert!(venues.iter().all(|(_, cash)| *cash != 0));
        t.batch(&venues, vec![], &[]);
        let create = |i: usize| MempoolAction::CreateAccount { vk: keys[i].vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None };
        t.batch(&begins, vec![create(0), create(1)], &[]);
        t.batch(&at.map(|k| (address_of(&k), 20 * SOL)), vec![], &[]);

        let (key, guard) = ([1; 32], [2; 32]);
        let note = Owned { note: DrgPool5Note::standard([0; 32], 5 * SOL, amm::owner_of(&key, &guard), [3; 24]), key, guard };
        let notes = t.member.pool.as_ref().unwrap().notes;
        let salt = amm::shield_salt(&[note.note], 0);
        let slot = t.state.ledger.slot + 1;
        let leg = Claim::Leg { tx: tx_of(&salt, &[], [at[0], notes].into_iter()), key: at[0], commitment: PLAIN, moves: Moves::lamports(-((5 * SOL + FEE) as i64)), before: PLAIN, vk: keys[0].vk(), nonce: 0, slot };
        let shield = MempoolAction::Shield {
            from: at[0], from_new_commitment: PLAIN, fee: FEE, signer_pubkey_hex: None, records: vec![],
            notes: vec![PaidNote { asset: 0, amount: note.note.amount, owner_hex: hex::encode(note.note.owner_root), salt_hex: hex::encode(note.note.salt) }],
            auth_hex: hex::encode(keys[0].sign(0, &leg.digest(&t.member.inst).unwrap()).unwrap().to_bytes()),
        };
        let a = t.batch(&[], vec![shield], &[]);
        assert!(a.results[0].is_ok(), "{:?}", a.results);
        Street { t, keys, at, note, house: SigningKey::from_bytes(&[9; 32]), _dir: dir }
    }

    fn pool(&self) -> ProvedPoolEnv {
        self.t.member.pool.as_ref().unwrap().proved.unwrap()
    }

    fn has(&self, i: usize) -> [i128; 2] {
        let v = self.t.state.ledger.get(&self.at[i]).unwrap().as_vk().unwrap();
        [net(&v.port, NATIVE), net(&v.port, self.pool().key.asset)]
    }

    fn order(&self, i: usize, sell: bool, amount: u64, least: u64) -> MempoolAction {
        let (p, until) = (self.pool(), self.t.state.ledger.slot + 3);
        let nonce = self.t.state.ledger.get(&self.at[i]).unwrap().as_vk().unwrap().nonce;
        let o = orders::Order { market: p.at, asset: p.key.asset, sell, amount, least, fee: FEE, last: until };
        let signature = self.keys[i].sign(nonce, &o.said(&self.t.member.inst, &self.at[i], nonce)).unwrap();
        MempoolAction::FissionOrder { owner_key: self.at[i], signer_pubkey_hex: String::new(), sell, amount, least, fee: FEE, until, signature_hex: hex::encode(signature.to_bytes()) }
    }

    /// Lamports of the note, out to an address on L1.
    fn leaves(&self, to: [u8; 32]) -> MempoolAction {
        let s = &self.t.state;
        let notes = s.notes.as_ref().unwrap();
        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        s.leaves.iter().for_each(|c| drop(tree.insert(*c).unwrap()));
        let spend = amm::Spending::new(
            notes.scope(), exit_binding(&notes.scope(), &key_of(&to), SOL - FEE, FEE), &self.note, notes.find(&self.note.note.commitment()).unwrap(), &tree,
            exit_notes(&self.note, SOL, (self.note.note.owner_root, [0x70; 24])).unwrap(), SOL,
        ).unwrap().prove_for(self.t.member.profile(), [9; 32], true).unwrap();
        MempoolAction::ShieldedExit { to_hex: hex::encode(to), lamports: SOL - FEE, fee: FEE, change: Some(a_record(&spend.made[0])), spend_wire_hex: hex::encode(spend.to_bytes()) }
    }

    /// One batch: a note is spent, one order is filled, and one asks for more than the pool gives.
    fn mixed(&mut self) -> Assembled {
        let acts = vec![self.leaves([0x5A; 32]), self.order(0, false, SOL, 1), self.order(1, false, SOL, LIMIT - 1)];
        self.t.batch(&[], acts, &[])
    }
}

/// A spend of private notes and public orders are in one batch, where L1 checks proofs. L1 is shown the notes' leg, and nothing of the orders: the batch's proof takes them in. Whoever gets the batch
/// refuses it when anything that shows them is changed.
#[test]
fn a_spend_of_notes_and_public_orders_settle_in_one_batch_of_proofs() {
    let mut s = Street::new();
    let (had, reserves) = ([s.has(0), s.has(1)], s.t.state.proved_pool.unwrap());
    let a = s.mixed();
    assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
    let paid: u64 = a.results[1].as_ref().unwrap()["paid"].as_str().unwrap().parse().unwrap();
    assert!(paid > 0 && a.results[2].as_ref().unwrap()["paid"] == "0");
    let fee = i128::from(FEE);
    assert_eq!(s.has(0), [had[0][0] - i128::from(SOL) - fee, had[0][1] + i128::from(paid)]);
    assert_eq!(s.has(1), [had[1][0] - fee, had[1][1]], "what is not filled costs its fee");
    assert_eq!(s.t.state.proved_pool.unwrap().tokens, reserves.tokens - paid);
    assert_eq!((a.exits.len(), a.exits[0].recipient), (1, [0x5A; 32]));
    let modes = crate::core::venue_modes::venue_proofs(&s.t.member, &s.t.state);
    assert!(modes.iter().any(|v| v["venue"] == "provedPool" && v["address"] == hex::encode(address_of(&s.pool().at)) && v["proofMode"] == "l1_proof"), "{modes:?}");

    // What the batch's proof takes in is one trade, and L1 is shown the rest.
    let (env, claims) = (&mut s.t.member, a.batch.claims());
    let within: Vec<_> = taken_in(&a.proofs).collect();
    assert!(matches!(&inside(&within).unwrap()[..], [Inside::Traded { orders, .. }] if orders.len() == 2));
    let rest: (Vec<Claim>, Vec<Proof>) = claims.iter().zip(&a.proofs).filter(|c| !is_taken_in(c.1)).map(|(c, p)| (c.clone(), p.clone())).unzip();
    assert!(!rest.0.is_empty() && rest.0.len() + 3 == claims.len());
    let shown = OnL1::of(env, claims, &a.proofs).unwrap();
    assert!(shown.is_some() && shown == OnL1::of(env, &rest.0, &rest.1).unwrap());
    all_shown(env, claims, &a.proofs).unwrap();

    // Each of these is refused by whoever asks, and to each for the same reason.
    let (first, last) = (within[0].0, within[2].0);
    let mut refused = |what: &str, at: usize, bend: &dyn Fn(&mut Proof)| {
        let mut proofs = a.proofs.clone();
        bend(&mut proofs[at]);
        let why = all_shown(env, claims, &proofs).expect_err(what);
        assert_eq!(all_shown(env, claims, &proofs).unwrap_err(), why, "{what}");
        println!("{what}: {why}");
    };
    let pool = |f: fn(&mut ProvedPool)| move |p: &mut Proof| if let Proof::ProvedPool(l) = p { f(l) } else { panic!("the pool's leg") };
    let order = |f: fn(&mut orders::Filled)| move |p: &mut Proof| if let Proof::Ordered(o) = p { f(o) } else { panic!("an order's leg") };
    refused("a pool's proof with a changed byte", last, &pool(|l| {
        let mut b = l.proof.to_vec();
        let n = b.len() / 2;
        b[n] ^= 1;
        l.proof = Arc::new(b);
    }));
    refused("other orders than the pool's proof is of", last, &pool(|l| l.fills[1] ^= 1));
    refused("an order paid more", first, &order(|o| o.paid += 1));
    refused("an order that nobody signed", first, &order(|o| o.signature.salt ^= 1));
    // An order whose pool's leg is elsewhere is one that no proof takes in: L1 would never be shown it.
    assert!(OnL1::of(env, &claims[..last], &a.proofs[..last]).unwrap_err().contains("no pool's leg follows"));
}

/// Where L1 checks proofs, an order that it could never be shown is refused before it is in a batch, and by itself: a good one beside it is filled. Nothing else says that there are no markets there.
#[test]
fn an_order_that_nobody_could_show_l1_is_refused_by_itself() {
    let mut s = Street::new();
    let good = s.order(0, false, SOL, 1);
    let MempoolAction::FissionOrder { owner_key, sell, amount, fee, until, signature_hex, .. } = s.order(1, false, SOL, 1) else { unreachable!() };
    // The same order for less than was signed, one by an Ed25519 key, one for an unregistered personal listing, and one of a venue whose proofs no batch's proof reads.
    let forged = MempoolAction::FissionOrder { owner_key, signer_pubkey_hex: String::new(), sell, amount, least: 2, fee, until, signature_hex };
    let signer = hex::encode(s.house.verifying_key().to_bytes());
    let signed = MempoolAction::FissionOrder { owner_key: s.at[1], signer_pubkey_hex: signer.clone(), sell: false, amount: SOL, least: 1, fee: FEE, until, signature_hex: hex::encode([0; 64]) };
    let personal = MempoolAction::Market { act: MarketAct::Order { venue: s.pool().at, owner_key: s.at[1], signer_pubkey_hex: signer, sell: false, amount: SOL, least: 1, limit: None, fee: FEE, until, once: None, signature_hex: hex::encode([0; 64]) } };
    let venue = MempoolAction::Market { act: MarketAct::Call {} };
    let before = s.has(1);
    let a = s.t.batch(&[], vec![forged, signed, personal, venue, good], &[]);
    let why: Vec<&str> = a.results[..4].iter().map(|r| r.as_ref().unwrap_err().as_str()).collect();
    assert!(
        why[0].contains("the owner's signature")
            && why[1] == UNSIGNED
            && why[2] == "a one-time signature and explicit price for a personal listing"
            && why[3] == UNREAD,
        "{why:?}"
    );
    assert!(a.results[4].is_ok() && s.has(1) == before, "{:?}", a.results);
    assert_eq!(a.batch.claims().len(), 2);
    // More of the same account in the batch waits for the next, and what a one-time key signed is good once.
    let again = s.order(0, false, SOL, 1);
    let a = s.t.batch(&[], vec![again.clone(), again.clone()], &[]);
    assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [true, false]);
    assert!(s.t.batch(&[], vec![again], &[]).results[0].is_err());
}

/// A prover makes the proof of the batch with the pool's and the orders' inside it. It leaves the notes' claims and no other, and it is what goes on into a root for L1.
#[test]
fn the_proof_of_a_batch_takes_in_the_orders_beside_a_spend_of_notes() {
    let a = Street::new().mixed();
    let within: Vec<(usize, &Proof)> = taken_in(&a.proofs).collect();
    let span = crate::core::prove_span(&a.tape, crate::core::SPAN_ROOM, &within, false).unwrap();
    span.holds().unwrap();
    let rest: Vec<Root> = a.batch.claims().iter().zip(&a.proofs).filter(|c| !is_taken_in(c.1)).map(|c| c.0.digest(&a.tape.inst).unwrap()).collect();
    assert_eq!(span.claims, rest);
    let s = span.statement();
    assert_eq!((s.pre_root, s.settled_root), (a.tape.pre, a.tape.post));
    // Without the pool's leg there is no proof.
    assert!(crate::core::prove_span(&a.tape, crate::core::SPAN_ROOM, &within[..2], false).is_err());
}

/// An account keeps one asset beside lamports. One that has another cannot be paid in the pool's, and is told so by itself: the orders of a batch are one transaction.
#[test]
fn an_account_with_another_asset_is_no_buyer() {
    let has = |port| panzk_zkvm::solana_squared::VkAccount { vk: wide(&PLAIN), floor: None, commitment: wide(&PLAIN), port, nonce: 0 };
    assert!(has_room_for(&has(vec![(NATIVE, 5)]), 7).is_ok());
    assert!(has_room_for(&has(vec![(NATIVE, 5), (7, 1)]), 7).is_ok());
    assert!(has_room_for(&has(vec![(NATIVE, 5), (8, 1)]), 7).unwrap_err().contains("another asset"));
}

/// The orders are the last that comes into a batch. Where its proof has no room for them the pool does not trade, for a batch that no proof takes would never settle; with room the same order is filled.
#[test]
fn orders_that_the_proof_has_no_room_for_do_not_trade() {
    let mut s = Street::new();
    let nothing = s.t.batch(&[], vec![], &[]);
    let room = || Some(SemTileCounts::of(&nothing.tape.run().unwrap()));
    let was = (s.t.sequencer.room.take(), s.t.member.room.take());
    (s.t.sequencer.room, s.t.member.room) = (room(), room());
    let (tokens, had, order) = (s.t.state.proved_pool.unwrap().tokens, s.has(0), s.order(0, false, SOL, 1));
    let a = s.t.batch(&[], vec![order.clone()], &[]);
    assert!(a.results[0].as_ref().unwrap_err().contains(NO_ROOM), "{:?}", a.results);
    assert_eq!((s.t.state.proved_pool.unwrap().tokens, s.has(0)), (tokens, had));
    assert!(SemTileCounts::of(&a.tape.run().unwrap()).fits(s.t.member.room.as_ref().unwrap()));
    (s.t.sequencer.room, s.t.member.room) = was;
    assert!(s.t.batch(&[], vec![order], &[]).results[0].is_ok());
}

/// Eight people open an account in one batch of a network that settles by proofs, each with a key of their own, and the ninth waits for the next.
#[test]
fn eight_accounts_are_opened_in_one_batch() {
    let mut s = Street::new();
    let opens = |i: usize| MempoolAction::CreateAccount { vk: Keys::new([40 + i as u8; 32]).vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None };
    let mut d = Draft::new(&mut s.t.sequencer, &s.t.state, &[]).unwrap();
    for i in 0..8 {
        d.offer(&mut s.t.sequencer, opens(i).into()).unwrap_or_else(|e| panic!("account {i}: {e}"));
    }
    assert!(d.offer(&mut s.t.sequencer, opens(8).into()).unwrap_err().contains(NO_ROOM));
    let a = s.t.batch(&[], (0..8).map(opens).collect(), &[]);
    assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
    assert!(SemTileCounts::of(&a.tape.run().unwrap()).fits(s.t.member.room.as_ref().unwrap()));
}

impl Street {
    fn taker(&self, i: usize, venue: Root) -> MempoolAction {
        self.bounded(i, venue, None)
    }

    fn bounded(&self, i: usize, venue: Root, limit: Option<u128>) -> MempoolAction {
        let owner_key = self.at[i];
        let until = self.t.state.ledger.slot + 3;
        let nonce = self.t.state.ledger.get(&owner_key).unwrap().as_vk().unwrap().nonce;
        let order = orders::Order { market: venue, asset: self.pool().key.asset, sell: false, amount: SOL, least: 1, fee: FEE, last: until };
        let signature = self.keys[i].sign(nonce, &order.said_with_limit(&self.t.member.inst, &owner_key, nonce, limit)).unwrap();
        MempoolAction::Market { act: MarketAct::Order {
            venue, owner_key, signer_pubkey_hex: String::new(), sell: false, amount: SOL, least: 1, fee: FEE, until,
            limit: limit.map(|p| p.to_string()), once: None, signature_hex: hex::encode(signature.to_bytes()),
        } }
    }
}

#[test]
fn fixed_venue_orders_require_their_own_market_and_both_child_proofs() {
    let mut s = Street::new();
    let e = s.t.member.markets.as_ref().unwrap();
    let (clmm, book) = (e.clmm, e.book);
    let shapes = e.proof_shapes.unwrap();
    let page = markets::view(&s.t.member, &s.t.state);
    for v in [&page["clmm"], &page["books"][0]] {
        assert_eq!(v["proofMode"], "l1_proof");
        assert_eq!(v["takersOnly"], true);
    }
    let bounds = [(1u128 << 96) - 1, u128::from(u64::MAX)];
    let actions = vec![s.bounded(0, book, Some(bounds[1])), s.bounded(1, clmm, Some(bounds[0]))];
    let mut wrong = actions[0].clone();
    let MempoolAction::Market { act: MarketAct::Order { venue, .. } } = &mut wrong else { unreachable!() };
    *venue = clmm;
    let mut limited = actions[1].clone();
    let MempoolAction::Market { act: MarketAct::Order { limit, .. } } = &mut limited else { unreachable!() };
    *limit = Some("1".into());
    let bad = s.t.batch(&[], vec![wrong, limited], &[]);
    assert!(bad.results[0].as_ref().unwrap_err().contains("signature"));
    assert!(bad.results[1].as_ref().unwrap_err().contains("signature"));
    assert!(bad.batch.claims().is_empty());
    let before = [s.has(0), s.has(1)];
    let a = s.t.batch(&[], actions, &[]);
    for i in 0..2 {
        let paid: i128 = a.results[i].as_ref().unwrap()["paid"].as_str().unwrap().parse().unwrap();
        assert!(paid > 0);
        assert_eq!(s.has(i), [before[i][0] - i128::from(SOL + FEE), before[i][1] + paid]);
    }
    let claims = a.batch.claims();
    assert_eq!(claims.len(), 4);
    assert!(OnL1::of(&s.t.member, claims, &a.proofs).unwrap().is_none());
    all_shown(&mut s.t.member, claims, &a.proofs).unwrap();
    let saved = DeskState::from_bytes(&s.t.member, &s.t.state.to_bytes()).unwrap();
    assert_eq!(saved.markets, s.t.state.markets);
    for (i, at) in [clmm, book].into_iter().enumerate() {
        let j = claims.iter().position(|c| matches!(c, Claim::Leg { key, .. } if *key == at)).unwrap();
        let Proof::Ordered(order) = &a.proofs[j-1] else { panic!("owner before venue") };
        assert_eq!(order.order.market, at);
        assert_eq!(order.limit, Some(bounds[i]));
        let mut wire = crate::wire::encode_claim_proof(&a.proofs[j - 1]).unwrap();
        let Proof::Ordered(roundtrip) = crate::wire::decode_claim_proof(&wire).unwrap() else { unreachable!() };
        assert_eq!(roundtrip.limit, order.limit);
        assert!(roundtrip.good(&s.t.member.inst));
        // Proof tag, four roots, then the direction and limit bits.
        wire[1 + 4 * 32] |= 4;
        assert!(crate::wire::decode_claim_proof(&wire).is_none());
        let mut changed = a.proofs.clone();
        let Proof::Ordered(f) = &mut changed[j - 1] else { unreachable!() };
        f.limit = None;
        assert!(all_shown(&mut s.t.member, claims, &changed).is_err());
        let Proof::ProvedPool(p) = &a.proofs[j] else { panic!("absent proof") };
        assert_eq!(p.shape, shapes[i]);
        let omitted = taken_in(&a.proofs).filter(|(i, _)| *i != j).collect::<Vec<_>>();
        assert!(crate::core::prove_span(&a.tape, crate::core::SPAN_ROOM, &omitted, false).is_err());
        let mut missing = a.proofs.clone();
        missing.remove(j);
        assert!(all_shown(&mut s.t.member, claims, &missing).is_err());
        assert!(OnL1::of(&s.t.member, claims, &missing).is_err());
        let mut wrong = a.proofs.clone();
        let Proof::ProvedPool(p) = &mut wrong[j] else { unreachable!() };
        p.shape = shapes[1-i];
        assert!(all_shown(&mut s.t.member, claims, &wrong).is_err());
        let mut changed = a.proofs.clone();
        let Proof::ProvedPool(p) = &mut changed[j] else { unreachable!() };
        let mid = p.proof.len()/2;
        std::sync::Arc::make_mut(&mut p.proof)[mid] ^= 1;
        assert!(all_shown(&mut s.t.member, claims, &changed).is_err());
        let mutated = taken_in(&changed).collect::<Vec<_>>();
        assert!(crate::core::prove_span(&a.tape, crate::core::SPAN_ROOM, &mutated, false).is_err());
    }
    let shown = taken_in(&a.proofs).collect::<Vec<_>>();
    let span = crate::core::prove_span(&a.tape, crate::core::SPAN_ROOM, &shown, false).unwrap();
    crate::core::check_venue_root(&a.tape, &span);
    assert_eq!((span.statement().pre_root, span.statement().settled_root), (a.tape.pre, a.tape.post));
}

#[test]
fn fixed_proof_keys_refuse_maker_rights() {
    let s = Street::new();
    let e = s.t.member.markets.as_ref().unwrap();
    let mut wrong = s.t.member.markets.clone().unwrap();
    wrong.proof_shapes.as_mut().unwrap().swap(0, 1);
    for at in [e.clmm, e.book] {
        assert!(e.has_proved_key(&s.t.state.ledger, &at));
        assert!(!wrong.has_proved_key(&s.t.state.ledger, &at));
    }
    let owner_key = s.at[0];
    let quote = MarketAct::Quote { book: e.book, owner_key, signer_pubkey_hex: String::new(), slot: 0, ask: true,
        price: 1, qty: 0, fee: FEE, until: 100, once: None, signature_hex: String::new() };
    assert!(s.t.member.trades_here(&MempoolAction::Market { act: quote }).unwrap_err().contains("takers only"));
    let bytes = s.t.state.to_bytes();
    let restored = DeskState::from_bytes(&s.t.member, &bytes).unwrap();
    assert_eq!(restored.proved_pool, s.t.state.proved_pool);
    assert_eq!(restored.markets, s.t.state.markets);
    assert!(DeskState::from_bytes(&s.t.member, &bytes[..bytes.len() - 32]).is_err());
    let mut saved = s.t.state.clone();
    saved.markets.as_mut().unwrap().clmm.next = 1;
    assert!(DeskState::from_bytes(&s.t.member, &saved.to_bytes()).is_err());
}

#[test]
fn preflight_counts_all_the_ticks_and_slots_in_a_transaction() {
    let mut s = Street::new();
    let d = Draft::new(&mut s.t.sequencer, &s.t.state, &[]).unwrap();
    let e = s.t.sequencer.markets.as_ref().unwrap();
    for at in [e.clmm, e.book] {
        // No single order reaches its minimum. Each subsequent one
        // therefore walks the same levels from the original opening.
        let asks = [ClmmOrder::from(Ask { sell: false, amount: 1_000 * SOL, least: 1_000 * SOL }); orders::ORDERS];
        let check = |n| d.w.can_fill(&s.t.sequencer, at, &asks[..n]);
        check(1).unwrap();
        let n = (2..=asks.len()).find(|&n| check(n).is_err()).expect("a walk beyond the proof room");
        assert_eq!(check(n).unwrap_err(), NO_ROOM);
        check(n-1).unwrap();
    }
}

#[test]
fn venue_quotes_and_admission_distinguish_an_oversized_walk_from_a_full_proof() {
    use panzk_zkvm::solana_squared::{fission_child, fission_clmm::Tick};
    use markets::MarketQuote;

    let mut s = Street::new();
    let t = &mut s.t;
    // With no input fee each interval costs exactly 2^20 / 16 lamports.
    // Give the pool enough intervals to exceed a single proof.
    let e = t.sequencer.markets.as_mut().unwrap();
    e.clmm_key.terms.fee.parts = 0;
    let (at, book) = (e.clmm, e.book);
    let pool = &mut t.state.markets.as_mut().unwrap().clmm.pool;
    pool.tick = 0;
    pool.liquidity = 1 << 20;
    pool.sqrt_price = 1 << 64;
    pool.ticks = (0..12u128).map(|i| Tick { sqrt_price: (16 + i) << 60, net: 0 }).collect();
    let limit = fission_child::CLMM_STEPS;
    let page = markets::view(&t.sequencer, &t.state);
    assert_eq!(page["clmm"]["batchStepLimit"], limit);
    assert_eq!(page["books"][0]["batchStepLimit"], fission_child::ORDERBOOK_STEPS);
    let quote = |q| markets::quote(&t.sequencer, &t.state, &q);
    let b = quote(MarketQuote::Book { address: hex::encode(address_of(&book)), sell: false, amount: SOL.to_string() }).unwrap();
    assert!(b["proofSteps"].as_u64().unwrap() > 0);
    let ask = |n: usize| Ask { sell: false, amount: (n as u64) << 16, least: 1 };
    let clmm = |n| quote(MarketQuote::Clmm { sell: false, amount: ask(n).amount.to_string() });
    assert_eq!(clmm(limit).unwrap()["proofSteps"], limit);
    let too_large = clmm(limit + 1).unwrap_err();
    assert!(too_large.contains("smaller order"));
    let d = Draft::new(&mut t.sequencer, &t.state, &[]).unwrap();
    let check = |asks: &[Ask]| d.w.can_fill(&t.sequencer, at, &asks.iter().copied().map(ClmmOrder::from).collect::<Vec<_>>());
    assert_eq!(check(&[ask(limit + 1)]).unwrap_err(), too_large);
    check(&[ask(limit)]).unwrap();
    check(&[ask(1)]).unwrap();
    assert_eq!(check(&[ask(limit), ask(1)]).unwrap_err(), NO_ROOM);
}

#[test]
fn fixed_venues_consume_each_order_once_and_roll_back_the_whole_trade() {
    let mut s = Street::new();
    let e = s.t.member.markets.as_ref().unwrap();
    for at in [e.clmm, e.book] {
        let (a, b) = (s.taker(0, at), s.taker(1, at));
        let mut draft = Draft::new(&mut s.t.sequencer, &s.t.state, &[]).unwrap();
        draft.offer(&mut s.t.sequencer, a.clone().into()).unwrap();
        let duplicate = draft.offer(&mut s.t.sequencer, a.clone().into()).unwrap_err();
        assert!(duplicate.contains("already moves"), "{duplicate}");
        draft.offer(&mut s.t.sequencer, b.clone().into()).unwrap();
        assert_eq!(draft.orders.len(), 2);
        let (root, openings) = (draft.ledger().commitment(), draft.w.state.markets.clone());
        let trial = draft.w.try_append(|w| {
            let paid = w.trade_proved(&s.t.sequencer, &draft.orders, false)?;
            assert!(paid.iter().all(|p| *p > 0));
            assert_ne!(w.batch.ledger().commitment(), root);
            assert_ne!(w.state.markets, openings);
            Err::<(), String>("refused after the fills".into())
        });
        assert_eq!(trial.unwrap_err(), "refused after the fills");
        assert_eq!(draft.ledger().commitment(), root);
        assert_eq!(draft.w.state.markets, openings);
        assert!(draft.w.proofs.is_empty());
        assert!(draft.w.batch.claims().is_empty());

        let nonce = |s: &Street, i: usize| s.t.state.ledger.get(&s.at[i]).unwrap().as_vk().unwrap().nonce;
        let stock = |s: &Street| {
            let port = &s.t.state.ledger.get(&at).unwrap().as_vk().unwrap().port;
            [net(port, NATIVE), net(port, s.pool().key.asset)]
        };
        let before = stock(&s);
        let owners = [s.has(0), s.has(1)];
        let nonces = [nonce(&s, 0), nonce(&s, 1)];
        let filled = s.t.batch(&[], vec![a.clone(), a.clone(), b], &[]);
        assert_eq!(filled.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [true, false, true]);
        let after = stock(&s);
        for i in 0..2 {
            assert_eq!(nonce(&s, i), nonces[i] + 1);
            assert!(s.has(i)[1] > owners[i][1]);
            let total = |stock: [i128; 2], x: [i128; 2], y: [i128; 2]| stock[i] + x[i] + y[i];
            let fees = if i == 0 { 2 * i128::from(FEE) } else { 0 };
            assert_eq!(total(before, owners[0], owners[1]), total(after, s.has(0), s.has(1)) + fees);
        }
        // The oracle history gains one entry even in an empty slot. Neither
        // venue nor either account can change on an attempted replay.
        let after_markets = s.t.state.markets.as_ref().unwrap().clone();
        let balances = [s.has(0), s.has(1)];
        let replay = s.t.batch(&[], vec![a], &[]);
        assert!(replay.results[0].as_ref().unwrap_err().contains("signature"));
        assert!(replay.batch.claims().is_empty());
        let m = s.t.state.markets.as_ref().unwrap();
        assert_eq!(m.clmm, after_markets.clmm);
        assert_eq!(m.books, after_markets.books);
        assert_eq!([s.has(0), s.has(1)], balances);
        assert_eq!([nonce(&s, 0), nonce(&s, 1)], nonces.map(|n| n + 1));
        assert_eq!(stock(&s), after);
    }
}

/// Cash and two goods, six payment signatures, one registered certificate.
/// No party can replace the clearing or take just the payment it likes.
#[test]
fn funded_root_payments_and_certificate_close_as_one_group() {
    use panzk_zkvm::solana_squared::step::account;
    use crate::wire::{encode_claim_proof, decode_claim_proof};

    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions {
        max_seqs: 8, max_rounds: 1, ticket_bits: 0,
        execution: L1ExecutionKind::in_room(crate::cli::ROOM), ..KeygenOptions::new(dir.path().join("net"))
    };
    let mut m = generate_cluster_configs(&options).unwrap().manifest;
    let cfg = m.genesis_markets.as_ref().unwrap();
    let owners: Vec<_> = (1..=8).map(|i| Keys::new([i; 32])).collect();
    let accounts: Vec<_> = owners.iter().map(|k| home_of(&k.vk(), None, &PLAIN, 0)).collect();
    let mut genesis: Vec<_> = m.genesis_ledger().unwrap().accounts().map(|(&k, v)| (k, v.clone())).collect();
    for (i, key) in owners.iter().enumerate() {
        let mut a = account(&key.vk(), &PLAIN);
        if i == 5 || i == 6 {
            let Account::Vk(v) = &mut a else { unreachable!() };
            v.port = vec![(NATIVE, 0), (cfg.goods[i - 5].asset, 100)];
        }
        genesis.push((accounts[i], a));
    }
    m.genesis_ledger_hex = hex::encode(Ledger::genesis(genesis, &[panzk_zkvm::solana_squared::note_box::note_box_vk()]).unwrap().to_snapshot_bytes());
    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let mut t = Two::new(env(1), env(2), DeskState::genesis(&env(3), &m).unwrap());
    t.batch(&[(address_of(&accounts[0]), 1_000_000)], vec![], &[]);
    let mut bid = vec![0; 48];
    let mut offer = bid.clone();
    bid[0..2].copy_from_slice(&[2, 1]);
    bid[8..10].copy_from_slice(&[3, 2]);
    offer[4..6].copy_from_slice(&[1, 2]);
    offer[12..14].copy_from_slice(&[4, 1]);
    let addresses: Vec<_> = accounts.iter().map(|k| hex::encode(address_of(k))).collect();
    let orders = json!([
        {"accounts_hex": &addresses[..4], "lots": bid},
        {"accounts_hex": &addresses[4..], "lots": offer},
    ]);
    let quote = |orders: Value| serde_json::from_value(json!({
        "venue": "root_book_settle", "scale": 100, "search_budget": 4096, "orders": orders,
    })).unwrap();
    let too_many = Value::Array(vec![orders[0].clone(); 9]);
    assert!(markets::quote(&t.member, &t.state, &quote(too_many)).unwrap_err().contains("2 to 8 orders"));
    let mut duplicate = orders.clone();
    duplicate[1]["accounts_hex"][0] = json!(addresses[0]);
    assert!(markets::quote(&t.member, &t.state, &quote(duplicate)).is_err());
    let q = markets::quote(&t.member, &t.state, &quote(orders.clone())).unwrap();
    assert_eq!(q["proofMode"], "l1_proof");
    let messages = q["messages"].as_array().unwrap();
    assert_eq!(messages.len(), 6);
    for (i, account) in [0, 4, 1, 5, 2, 6].into_iter().enumerate() {
        assert_eq!(q["legs"][i]["account"], addresses[account]);
    }
    let signatures: Vec<_> = messages.iter().enumerate().map(|(i, message)| {
        let who = addresses.iter().position(|key| q["legs"][i]["account"] == *key).unwrap();
        let nonce = message["nonce"].as_str().unwrap().parse().unwrap();
        let said = key_of(&decode_hex_exact("message", message["message_hex"].as_str().unwrap()).unwrap());
        hex::encode(owners[who].sign(nonce, &said).unwrap().to_bytes())
    }).collect();
    let action = |s: &[String]| MempoolAction::Market { act: serde_json::from_value(json!({
        "act": "root_book_settle", "orders": orders, "scale": 100, "search_budget": 4096, "signatures": s,
    })).unwrap() };
    let a = t.batch(&[], vec![action(&signatures)], &[]);
    assert!(a.results[0].is_ok(), "{:?}", a.results);
    let claims = a.batch.claims();
    assert_eq!(claims.len(), 7);
    let Claim::Leg { vk, .. } = &claims[6] else { unreachable!() };
    assert!(a.batch.ledger().is_registered(vk));
    let proofs = a.proofs.iter().map(|p| decode_claim_proof(&encode_claim_proof(p).unwrap()).unwrap()).collect::<Vec<_>>();
    assert!(matches!(proofs.last(), Some(Proof::RootClearing(_))));
    let mut encoded = encode_claim_proof(proofs.last().unwrap()).unwrap();
    assert!(decode_claim_proof(&encoded[..encoded.len() - 1]).is_none());
    *encoded.last_mut().unwrap() ^= 1;
    if let Some(forged) = decode_claim_proof(&encoded) {
        let mut bad = proofs.clone();
        *bad.last_mut().unwrap() = forged;
        assert!(all_shown(&mut t.member, claims, &bad).is_err());
        let shown = taken_in(&bad).collect::<Vec<_>>();
        assert!(crate::core::prove_span(&a.tape, crate::core::SPAN_ROOM, &shown, false).is_err());
    }
    all_shown(&mut t.member, claims, &proofs).unwrap();
    assert!(OnL1::of(&t.member, claims, &proofs).unwrap().is_none());
    for i in 0..proofs.len() {
        let mut short = proofs.clone();
        short.remove(i);
        assert!(all_shown(&mut t.member, claims, &short).is_err());
        let omitted = taken_in(&proofs).filter(|(j, _)| *j != i).collect::<Vec<_>>();
        assert!(crate::core::prove_span(&a.tape, crate::core::SPAN_ROOM, &omitted, false).is_err());
    }
    let mut swapped = proofs.clone();
    swapped.swap(0, 1);
    assert!(all_shown(&mut t.member, claims, &swapped).is_err());
    let mut changed = a.tape.clone();
    let Claim::Leg { commitment, .. } = &mut changed.claims[6] else { unreachable!() };
    commitment[0] ^= 1;
    let inside = taken_in(&proofs).collect::<Vec<_>>();
    assert!(crate::core::prove_span(&changed, crate::core::SPAN_ROOM, &inside, false).is_err());
    let span = crate::core::prove_span(&a.tape, crate::core::SPAN_ROOM, &inside, false).unwrap();
    crate::core::check_venue_root(&a.tape, &span);
    let replay = t.batch(&[], vec![action(&signatures)], &[]);
    assert!(replay.results[0].is_err() && replay.batch.claims().is_empty());
}

#[test]
fn signed_buy_limits_stop_both_walks_and_charge_only_the_fee() {
    let mut s = Street::new();
    let e = s.t.member.markets.as_ref().unwrap();
    let (clmm, book) = (e.clmm, e.book);
    let before = [s.has(0), s.has(1)];
    let openings = s.t.state.markets.clone();
    let actions = vec![s.bounded(0, book, Some(1)), s.bounded(1, clmm, Some(1))];
    let a = s.t.batch(&[], actions, &[]);
    for i in 0..2 {
        assert_eq!(a.results[i].as_ref().unwrap()["paid"], "0");
        assert_eq!(s.has(i), [before[i][0] - i128::from(FEE), before[i][1]]);
    }
    let m = s.t.state.markets.as_ref().unwrap();
    let old = openings.as_ref().unwrap();
    assert_eq!(m.books, old.books);
    assert_eq!(m.clmm, old.clmm);
    all_shown(&mut s.t.member, a.batch.claims(), &a.proofs).unwrap();
}

#[test]
fn one_time_listing_recovers_each_opening_and_pays_its_maker() {
    use panzk_zkvm::solana_squared::fission_lob::{LobOp, Orderbook, Quote, SCALE, personal};
    let mut s = Street::new();
    let e = s.t.member.markets.clone().unwrap();
    let buy = s.bounded(1, e.book, Some(u64::MAX.into()));
    let start = s.t.batch(&[], vec![buy], &[]);
    assert!(start.results[0].is_ok(), "{:?}", start.results);
    let amount = u64::try_from(s.has(1)[1] / 2).unwrap().min(40_000);
    assert!(amount > 1);
    let (maker, seller) = (s.at[0], s.at[1]);
    let market = markets::own_book(&e, &s.t.state.ledger, &maker).0;
    let key = PoolKey { terms: e.terms, asset: e.asset };
    let quote = |qty| LobOp::Quote { maker: 1, quote: Quote { slot: 0, ask: false, price: SCALE, qty } };
    let take = LobOp::Take { ask: Ask { sell: true, amount, least: 1 }, limit: Some(SCALE) };
    let before = s.has(0);
    let nonce = |s: &Street, k| vk_account(&s.t.state.ledger, &k).unwrap().nonce;
    let count = nonce(&s, maker);
    let mut expected = personal::Listing { owner: maker, book: Orderbook::EMPTY };
    let mut first_take_once = None;
    for (j, (i, op)) in [
        (0, quote(100_000)),
        (1, take),
        (1, take),
        (0, quote(100_000 - 2 * amount)),
        (0, quote(0)),
    ].into_iter().enumerate() {
        let actor = [maker, seller][i];
        let n = nonce(&s, actor);
        let build = |s: &Street, once: u64| {
            let until = s.t.state.ledger.slot + 2;
            let f = personal::preview(expected, &key, personal::Action { market, actor, op, once }).unwrap();
            let claim = Claim::Leg { tx: f.tx, key: actor, before: PLAIN, commitment: PLAIN, moves: f.other(FEE).unwrap(), slot: until, nonce: n, vk: s.keys[i].vk() };
            let signature_hex = hex::encode(s.keys[i].sign(n, &claim.digest(&s.t.member.inst).unwrap()).unwrap().to_bytes());
            let act = match op {
                LobOp::Quote { quote: q, .. } => MarketAct::Quote { book: market, owner_key: actor, signer_pubkey_hex: String::new(), slot: q.slot, ask: q.ask, price: q.price, qty: q.qty, fee: FEE, until, once: Some(once), signature_hex },
                LobOp::Take { ask, .. } => MarketAct::Order { venue: market, owner_key: actor, signer_pubkey_hex: String::new(), sell: ask.sell, amount, least: 1, limit: Some(SCALE.to_string()), fee: FEE, until, once: Some(once), signature_hex },
            };
            (f, act)
        };
        if j == 1 {
            first_take_once = Some(n);
        }
        if j == 2 {
            // Reusing the first take's `once` collides on `tx` in `Ledger::mark` ("Place") and is refused.
            let (_, replay) = build(&s, first_take_once.unwrap());
            let r = s.t.batch(&[], vec![MempoolAction::Market { act: replay }], &[]);
            assert_eq!(r.results[0].as_ref().unwrap_err(), "Place");
            assert!(r.batch.claims().is_empty());
            assert_eq!(nonce(&s, actor), n);
        }
        let (f, act) = build(&s, n);
        let mut bad = act.clone();
        match &mut bad {
            MarketAct::Quote { fee, .. } => *fee += 1,
            MarketAct::Order { limit, .. } => *limit = Some((SCALE - 1).to_string()),
            _ => unreachable!(),
        }
        let a = s.t.batch(&[], vec![MempoolAction::Market { act: bad }, MempoolAction::Market { act }], &[]);
        assert!(a.results[0].is_err() && a.results[1].is_ok(), "{:?}", a.results);
        assert_eq!(a.batch.claims().len(), 1);
        assert_eq!(nonce(&s, actor), n + 1);
        assert_eq!(nonce(&s, market), (j + 1) as u64);
        expected = f.after;
        let saved = s.t.state.to_bytes();
        s.t.state = DeskState::from_bytes(&s.t.member, &saved).unwrap();
        let books = &s.t.state.markets.as_ref().unwrap().books;
        if j == 4 {
            assert!(!books.contains_key(&market));
        } else {
            assert_eq!(books[&market].book, expected.book);
        }
        if j == 1 {
            let mut changed = s.t.state.clone();
            changed.markets.as_mut().unwrap().books.get_mut(&market).unwrap().book.slots[0].owed += 1;
            assert!(DeskState::from_bytes(&s.t.member, &changed.to_bytes()).is_err());
        }
    }
    assert_eq!(nonce(&s, maker), count + 3);
    assert_eq!(s.has(0), [before[0] - i128::from(3 * FEE + 2 * amount), before[1] + i128::from(2 * amount)]);
    // Omitted `once` must not serialize `"once":null`, preserving legacy batch JSON digests on replay.
    let legacy_order = MarketAct::Order {
        venue: e.book, owner_key: maker, signer_pubkey_hex: String::new(), sell: false, amount: 1, least: 1,
        limit: None, fee: FEE, until: 1, once: None, signature_hex: String::new(),
    };
    let legacy_quote = MarketAct::Quote {
        book: e.book, owner_key: maker, signer_pubkey_hex: String::new(), slot: 0, ask: true,
        price: SCALE, qty: 1, fee: FEE, until: 1, once: None, signature_hex: String::new(),
    };
    assert!(!serde_json::to_string(&legacy_order).unwrap().contains("\"once\""));
    assert!(!serde_json::to_string(&legacy_quote).unwrap().contains("\"once\""));
    // Non-personal venues refuse `once`.
    let mut bad_house = legacy_order;
    if let MarketAct::Order { once, .. } = &mut bad_house {
        *once = Some(0);
    }
    let rej = s.t.batch(&[], vec![MempoolAction::Market { act: bad_house }], &[]);
    assert_eq!(rej.results[0].as_ref().unwrap_err(), "once is for personal books alone");
}

/// Resting `DarkLadder` liquidity settles reversibly via one-time-signed sweeps
/// discharged as `Proof::Proven(ProgramCall)` on ClosingBook lane 18, reporting
/// `l1_proof` on `/markets` and `/state`, refusing a sweep under an Ed25519
/// key and rejecting omitted, corrupted or claim-mismatched proofs.
#[test]
fn dark_ladder_sweeps_close_under_bound_proof_and_reject_tampering() {
    use panzk_zkvm::solana_squared::dark_ladder::{DarkLadderLeg, DarkLadderMove};
    use crate::wire::{decode_claim_proof, encode_claim_proof};

    let mut s = Street::new();
    let e = s.t.member.markets.as_ref().unwrap().clone();
    assert!(e.has_proved_ladder(&s.t.state.ledger));

    let page = markets::view(&s.t.member, &s.t.state);
    assert_eq!(page["darkLadder"]["proofMode"], "l1_proof");
    let modes = crate::core::venue_modes::venue_proofs(&s.t.member, &s.t.state);
    assert!(
        modes.iter().any(|v| v["venue"] == "darkLadder" && v["address"] == hex::encode(address_of(&e.dark_ladder)) && v["proofMode"] == "l1_proof"),
        "{modes:?}"
    );
    let q = markets::quote(&s.t.member, &s.t.state, &markets::MarketQuote::DarkLadder { delta_lots: 2 }).unwrap();
    assert_eq!(q["proofMode"], "l1_proof");

    // The holder signs with its one-time key and no other.
    let signer = hex::encode(s.house.verifying_key().to_bytes());
    let ed_sweep = MempoolAction::Market { act: MarketAct::DarkLadderSweep {
        owner_key: s.at[1], signer_pubkey_hex: signer, delta_lots: 1,
        max_quote: None, min_quote: None, salt: [3; 4], fee: FEE, signature_hex: hex::encode([0; 64]),
    } };
    let refused = s.t.batch(&[], vec![ed_sweep], &[]);
    assert_eq!(refused.results[0].as_ref().unwrap_err(), UNSIGNED);
    assert!(refused.batch.claims().is_empty());

    // Sign the actual transfer once. In the same slot and draft, a limit
    // one lamport too tight must leave the exact-price order admissible.
    let bounded_sweep = |s: &mut Street, i: usize, delta_lots: i64, salt: Root| {
        let quote = markets::quote(&s.t.member, &s.t.state, &markets::MarketQuote::DarkLadder { delta_lots }).unwrap();
        let net = quote["netQuoteIntoVault"].as_str().unwrap().parse::<i128>().unwrap();
        let buy = delta_lots > 0;
        let limit = u64::try_from(if buy { net } else { -net }).unwrap();
        assert!(limit > 0);
        let m = s.t.state.markets.as_ref().unwrap();
        let (_, lamports_delta, tokens_delta, _) = DarkLadderLeg {
            key: e.dark_ladder_key,
            before: m.dark_ladder.clone(),
            action: DarkLadderMove::Sweep { delta_lots },
            signature: None,
        }.step().unwrap();
        let l_d = i64::try_from(lamports_delta).unwrap();
        let t_d = i64::try_from(tokens_delta).unwrap();
        let owner_lamports = (-l_d) - (FEE as i64);
        let owner_key = s.at[i];
        let nonce = s.t.state.ledger.get(&owner_key).unwrap().as_vk().unwrap().nonce;
        let slot = s.t.state.ledger.slot + 1;
        let tx = tx_of(&salt, &[], [owner_key, e.dark_ladder].into_iter());
        let moves = Moves { lamports: owner_lamports, asset: if t_d == 0 { NATIVE } else { e.asset }, amount: -t_d };
        let leg = Claim::Leg { tx, key: owner_key, commitment: PLAIN, moves, before: PLAIN, vk: s.keys[i].vk(), nonce, slot };
        let sig = s.keys[i].sign(nonce, &leg.digest(&s.t.member.inst).unwrap()).unwrap();
        let signature_hex = hex::encode(sig.to_bytes());
        let order = |bound| MempoolAction::Market { act: MarketAct::DarkLadderSweep {
            owner_key, signer_pubkey_hex: String::new(), delta_lots,
            max_quote: buy.then_some(bound), min_quote: (!buy).then_some(bound), salt, fee: FEE,
            signature_hex: signature_hex.clone(),
        } };
        let (too_tight, reason) = if buy {
            (limit - 1, "dark ladder sweep quote exceeds max_quote")
        } else {
            (limit + 1, "dark ladder sweep payout below min_quote")
        };
        let mut draft = Draft::new(&mut s.t.sequencer, &s.t.state, &[]).unwrap();
        assert_eq!(draft.offer(&mut s.t.sequencer, order(too_tight).into()).unwrap_err(), reason);
        assert!(draft.items().is_empty());
        draft.offer(&mut s.t.sequencer, order(limit).into()).unwrap();
        (order(limit), net)
    };

    // Forward sweep (+2 base lots) closes under ClosingBook lane 18 (`Proof::Proven`).
    let before_has = s.has(1);
    let (forward, cost) = bounded_sweep(&mut s, 1, 2, [0x41; 4]);
    let a = s.t.batch(&[], vec![forward.clone()], &[]);
    assert!(a.results[0].is_ok(), "{:?}", a.results);
    let res = a.results[0].as_ref().unwrap();
    assert_eq!(res["proofMode"], "l1_proof");
    assert_eq!(res["cursorBefore"], 0);
    assert_eq!(res["cursorAfter"], 2);
    assert_eq!(res["certValid"], true);
    let paid_quote: i128 = res["netQuoteIntoVault"].as_str().unwrap().parse().unwrap();
    assert_eq!(paid_quote, cost);
    let got_lots: i128 = res["netBaseOut"].as_str().unwrap().parse().unwrap();
    assert!(paid_quote > 0 && got_lots == 2, "paid_quote={paid_quote} got_lots={got_lots}");
    assert_eq!(s.has(1), [before_has[0] - paid_quote - i128::from(FEE), before_has[1] + got_lots * i128::from(e.dark_ladder_key.lot_size)]);
    let saved = DeskState::from_bytes(&s.t.member, &s.t.state.to_bytes()).unwrap();
    assert_eq!(saved.markets, s.t.state.markets);

    let claims = a.batch.claims();
    assert_eq!(claims.len(), 1);
    assert_eq!(a.proofs.len(), 1);
    assert!(matches!(a.proofs[0], Proof::Proven(_)));
    let encoded = encode_claim_proof(&a.proofs[0]).unwrap();
    let decoded = vec![decode_claim_proof(&encoded).unwrap()];
    all_shown(&mut s.t.member, claims, &decoded).unwrap();
    assert!(OnL1::of(&s.t.member, claims, &decoded).unwrap().is_none());

    // Negative fail-closed checks: omitted, truncated, bit-flipped, or mismatched claim.
    assert!(all_shown(&mut s.t.member, claims, &[]).is_err());
    assert!(OnL1::of(&s.t.member, claims, &[]).is_err());
    let unclosed = crate::core::prove_span(&a.tape, crate::core::SPAN_ROOM, &[], false).unwrap();
    assert_eq!(unclosed.claims.len(), 1);
    assert!(decode_claim_proof(&encoded[..encoded.len() - 1]).is_none());
    let mut flipped = encoded.clone();
    let mid = flipped.len() / 2;
    flipped[mid] ^= 1;
    if let Some(forged) = decode_claim_proof(&flipped) {
        let bad = vec![forged];
        assert!(all_shown(&mut s.t.member, claims, &bad).is_err());
        let shown = taken_in(&bad).collect::<Vec<_>>();
        assert!(crate::core::prove_span(&a.tape, crate::core::SPAN_ROOM, &shown, false).is_err());
    }
    // Verify canonical SSQPRG01 register padding refusal and per-region verifier refusal
    // across every region of the block (descriptor, absorbed, drawn, exports, trees,
    // lanes, columns, packs, out, and active register words).
    assert_eq!(&encoded[5..13], b"SSQPRG01");
    let block_offset = 13usize;
    let head = |i: usize| -> usize {
        let off = block_offset + i * 8;
        u64::from_le_bytes(encoded[off..off + 8].try_into().unwrap()) as usize
    };
    let file_word = 2 * head(8);
    let out_word = 2 * head(9);
    // Flipping a register's unused 4th padding word must fail canonical SSQPRG01 decode.
    let mut pad_flip = encoded.clone();
    pad_flip[block_offset + (file_word + 3) * 8] ^= 1;
    assert!(decode_claim_proof(&pad_flip).is_none(), "nonzero SSQPRG01 4th register word must fail decode");
    // Flipping an active word in every region must be refused by `all_shown` (and mid active register by `prove_span`).
    let mid_reg_word = ((mid - block_offset) / 8) & !3;
    let region_flips = [
        ("descriptor", 32usize),
        ("absorbed", head(4)),
        ("drawn", head(5)),
        ("exports", head(10)),
        ("trees", head(13)),
        ("lanes", head(14)),
        ("columns", head(15)),
        ("packs", head(16)),
        ("out", out_word),
        ("file_r0", file_word),
        ("file_mid_r0", mid_reg_word),
    ];
    for (region, word_idx) in region_flips {
        let mut tampered = encoded.clone();
        tampered[block_offset + word_idx * 8] ^= 1;
        match decode_claim_proof(&tampered) {
            None => println!("dark_ladder tamper region={region} word={word_idx}: refused at decode"),
            Some(forged) => {
                let bad = vec![forged];
                let err = all_shown(&mut s.t.member, claims, &bad)
                    .expect_err(&format!("tampered region={region} word={word_idx} must be refused by all_shown"));
                println!("dark_ladder tamper region={region} word={word_idx}: refused by all_shown ({err})");
                if region == "file_mid_r0" {
                    let shown = taken_in(&bad).collect::<Vec<_>>();
                    assert!(crate::core::prove_span(&a.tape, crate::core::SPAN_ROOM, &shown, false).is_err());
                }
            }
        }
    }
    let inside = taken_in(&decoded).collect::<Vec<_>>();
    for tamper in [0u8, 1, 2] {
        let mut changed = a.tape.clone();
        let Claim::Leg { commitment, moves, nonce, .. } = &mut changed.claims[0] else { unreachable!() };
        match tamper {
            0 => commitment[0] ^= 1,
            1 => moves.amount += 1,
            _ => *nonce += 1,
        }
        assert!(all_shown(&mut s.t.member, &changed.claims, &decoded).is_err());
        assert!(crate::core::prove_span(&changed, crate::core::SPAN_ROOM, &inside, false).is_err());
    }

    // Real recursive ClosingBook span and L1 root proof close the bound ladder leg with zero open L1 claims.
    let span = crate::core::prove_span(&a.tape, crate::core::SPAN_ROOM, &inside, false).unwrap();
    crate::core::check_venue_root(&a.tape, &span);
    assert_eq!((span.statement().pre_root, span.statement().settled_root), (a.tape.pre, a.tape.post));

    // Reverse sweep (-1 base lot) returns quote lamports under the same bound proof path,
    // and replaying the spent forward sweep fails closed.
    let mid_has = s.has(1);
    let (reverse, proceeds) = bounded_sweep(&mut s, 1, -1, [0x42; 4]);
    let b = s.t.batch(&[], vec![reverse], &[]);
    assert!(b.results[0].is_ok(), "{:?}", b.results);
    let b_res = b.results[0].as_ref().unwrap();
    assert_eq!(b_res["proofMode"], "l1_proof");
    assert_eq!(b_res["cursorBefore"], 2);
    assert_eq!(b_res["cursorAfter"], 1);
    let rev_quote: i128 = b_res["netQuoteIntoVault"].as_str().unwrap().parse().unwrap();
    assert_eq!(rev_quote, proceeds);
    assert_eq!(s.has(1), [mid_has[0] - rev_quote - i128::from(FEE), mid_has[1] - i128::from(e.dark_ladder_key.lot_size)]);
    all_shown(&mut s.t.member, b.batch.claims(), &b.proofs).unwrap();
    assert!(OnL1::of(&s.t.member, b.batch.claims(), &b.proofs).unwrap().is_none());

    let replay = s.t.batch(&[], vec![forward], &[]);
    assert!(replay.results[0].is_err() && replay.batch.claims().is_empty());
}

/// Whoever comes under the key of a ledger inside with the root of something else is refused, by itself: nobody has that ledger's state, and a node that saved its own could not read it again. The key is
/// public, and these acts are free.
#[test]
fn a_stranger_puts_no_account_under_the_key_of_a_ledger_inside() {
    let mut s = Street::new();
    let (code, nothing, inst) = (*s.t.member.code_below().unwrap(), Ledger::default().root(), s.t.member.inst);
    let reads = |s: &Street, what: &str| {
        let b = s.t.state.to_bytes();
        let again = DeskState::from_bytes(&s.t.member, &b).unwrap_or_else(|e| panic!("after {what} no node reads its state: {e}"));
        assert_eq!(again.to_bytes(), b);
    };
    let create = |vk, commitment, number| MempoolAction::CreateAccount { vk, commitment, number, signer_pubkey_hex: None };
    // One that makes the account with the root of a ledger that nobody has shown, and a neighbour whose account is good.
    let (junk, neighbour) = ([7, 0, 0, 0], Keys::new([77; 32]).vk());
    let a = s.t.batch(&[], vec![create(code.vk(), junk, 0), create(neighbour, PLAIN, 0)], &[]);
    reads(&s, "an account made with another root");
    assert!(a.results[0].as_ref().is_err_and(|e| e.contains("begin with nothing in it")) && a.results[1].is_ok(), "{:?}", a.results);
    assert!(s.t.state.ledger.get(&home_of(&code.vk(), None, &junk, 0)).is_none() && s.t.state.ledger.get(&home_of(&neighbour, None, &PLAIN, 0)).is_some());
    // One whose own account, with something in it, goes over to that key.
    let by = s.keys[1].changes(&s.at[1], &code.vk(), 0, &inst).unwrap();
    let change = MempoolAction::ChangeKey { account: s.at[1], next: code.vk(), auth_hex: hex::encode(by.to_bytes()), then: None };
    let a = s.t.batch(&[], vec![change], &[]);
    reads(&s, "a change to that key");
    assert!(a.results[0].as_ref().is_err_and(|e| e.contains("begin with nothing in it")), "{:?}", a.results);
    assert_eq!(s.t.state.ledger.get(&s.at[1]).unwrap().as_vk().unwrap().vk, wide(&s.keys[1].vk()));
    // One that pays into an account which the payment makes.
    let (to, slot, salt) = (home_of(&code.vk(), None, &junk, 0), s.t.state.ledger.slot + 1, [9; 4]);
    let nonce = s.t.state.ledger.get(&s.at[0]).unwrap().as_vk().unwrap().nonce;
    let tx = tx_of(&salt, &[], [s.at[0], to].into_iter());
    let sign = |k: &Keys, key, vk, nonce, commitment, n: i64| {
        let leg = Claim::Leg { tx, key, commitment, moves: Moves::lamports(n), before: commitment, vk, nonce, slot };
        hex::encode(k.sign(nonce, &leg.digest(&inst).unwrap()).unwrap().to_bytes())
    };
    let auth_hex = [sign(&s.keys[0], s.at[0], s.keys[0].vk(), nonce, PLAIN, -1_000), sign(&s.keys[1], to, code.vk(), 0, junk, 1_000)].join(",");
    let pay = MempoolAction::TransferOrExit {
        salt, from: s.at[0], from_new_commitment: PLAIN, to: Some(to), to_new_commitment: Some(junk), to_new_vk: Some(code.vk()), exit_recipient_hex: None,
        lamports: 1_000, asset: NATIVE, token_amount: 0, fee: 0, auth_hex, signer_pubkey_hex: None,
    };
    let a = s.t.batch(&[], vec![pay], &[]);
    reads(&s, "a payment that makes one");
    assert!(a.results[0].as_ref().is_err_and(|e| e.contains("begin with nothing in it")), "{:?}", a.results);
    // Whoever wants a ledger has one still.
    let a = s.t.batch(&[], vec![create(code.vk(), nothing, 0)], &[]);
    assert!(a.results[0].is_ok(), "{:?}", a.results);
    reads(&s, "a ledger of nothing");
}

/// A ledger that begins with nothing in it opens by anybody's act and settles. The state after it reads back with what is in the ledger, and does not without: a ledger that has settled is not passed over.
#[test]
fn a_ledger_inside_opens_settles_and_reads_back() {
    use crate::below::{Act, Settle};
    let mut s = Street::new();
    let (code, nothing) = (*s.t.member.code_below().unwrap(), Ledger::default().root());
    let a = s.t.batch(&[], vec![MempoolAction::CreateAccount { vk: code.vk(), commitment: nothing, number: 0, signer_pubkey_hex: None }], &[]);
    assert!(a.results[0].is_ok(), "{:?}", a.results);
    let account = home_of(&code.vk(), None, &nothing, 0);
    let acts = [(code.vk(), nothing), ([5; 4], PLAIN)].map(|(vk, commitment)| Act::Open { vk, commitment, number: 0 }).to_vec();
    let settle = Settle { account, number: 0, entries: vec![], acts, with: vec![], at: 0, fee: 0, proof_hex: Default::default() };
    let mut b = Batch::new(s.t.member.inst, &s.t.state.ledger);
    settle.run(&s.t.member.of, &code, &mut b, &mut vec![], &mut s.t.state.below).unwrap();
    s.t.state.ledger = b.ledger().clone();
    let again = DeskState::from_bytes(&s.t.member, &s.t.state.to_bytes()).unwrap();
    assert_eq!((again.below[&account].batches, again.below[&account].ledger.accounts().count()), (1, 2));
    s.t.state.below.clear();
    assert!(DeskState::from_bytes(&s.t.member, &s.t.state.to_bytes()).is_err_and(|e| e.contains("without its state")));
}

/// What a stranger can send at the account `to`, which is under the key of a ledger inside: a payment into it, a leg of it in a transaction of several, and a change of its key to the
/// same. Nobody signs for that key, so each is signed by whoever is at hand.
fn strangers_acts(s: &Street, to: Root, commitment: Root) -> Vec<MempoolAction> {
    let (code, inst, slot, salt) = (*s.t.member.code_below().unwrap(), s.t.member.inst, s.t.state.ledger.slot + 1, [9; 4]);
    let nonce = |k: &Root| s.t.state.ledger.get(k).unwrap().as_vk().unwrap().nonce;
    let tx = tx_of(&salt, &[], [s.at[0], to].into_iter());
    let sign = |k: &Keys, key, vk, nonce, commitment, n: i64| {
        let leg = Claim::Leg { tx, key, commitment, moves: Moves::lamports(n), before: commitment, vk, nonce, slot };
        hex::encode(k.sign(nonce, &leg.digest(&inst).unwrap()).unwrap().to_bytes())
    };
    // Of the generation that the account is in.
    let stranger = Keys::of_generation([2; 32], nonce(&to) / dsig_solana_wire::ledger_run::GENERATION, 0);
    let auths = [sign(&s.keys[0], s.at[0], s.keys[0].vk(), nonce(&s.at[0]), PLAIN, -1_000), sign(&stranger, to, code.vk(), nonce(&to), commitment, 1_000)];
    let pay = MempoolAction::TransferOrExit {
        salt, from: s.at[0], from_new_commitment: PLAIN, to: Some(to), to_new_commitment: Some(commitment), to_new_vk: None, exit_recipient_hex: None,
        lamports: 1_000, asset: NATIVE, token_amount: 0, fee: 0, auth_hex: auths.join(","), signer_pubkey_hex: None,
    };
    let leg = |account, commitment, lamports, auth: &String| AcrossLeg { account, commitment, lamports, asset: NATIVE, amount: 0, shown: AcrossProof::OneTime(auth.clone()) };
    let across = MempoolAction::AcrossInstances { salt, legs: vec![leg(s.at[0], PLAIN, -1_000, &auths[0]), leg(to, commitment, 1_000, &auths[1])], fee: 0 };
    let signed = AcrossLeg {
        shown: AcrossProof::Signed { signer_pubkey_hex: hex::encode(s.house.verifying_key().to_bytes()), signature_hex: hex::encode([7; 64]) }, ..leg(to, commitment, 0, &auths[1])
    };
    let alone = MempoolAction::AcrossInstances { salt: [10; 4], legs: vec![signed], fee: 0 };
    let by = stranger.changes(&to, &code.vk(), nonce(&to), &inst).unwrap();
    let again = MempoolAction::ChangeKey { account: to, next: code.vk(), auth_hex: hex::encode(by.to_bytes()), then: None };
    vec![pay, across, alone, again]
}

/// A ledger inside that opened with nothing in it and settled once.
fn settled_once(s: &mut Street) -> Root {
    use crate::below::{Act, Settle};
    let (code, nothing) = (*s.t.member.code_below().unwrap(), Ledger::default().root());
    let a = s.t.batch(&[], vec![MempoolAction::CreateAccount { vk: code.vk(), commitment: nothing, number: 0, signer_pubkey_hex: None }], &[]);
    assert!(a.results[0].is_ok(), "{:?}", a.results);
    let account = home_of(&code.vk(), None, &nothing, 0);
    let acts = vec![Act::Open { vk: [5; 4], commitment: PLAIN, number: 0 }];
    let settle = Settle { account, number: 0, entries: vec![], acts, with: vec![], at: 0, fee: 0, proof_hex: Default::default() };
    let mut b = Batch::new(s.t.member.inst, &s.t.state.ledger);
    settle.run(&s.t.member.of, &code, &mut b, &mut vec![], &mut s.t.state.below).unwrap();
    s.t.state.ledger = b.ledger().clone();
    account
}

/// Nobody moves the account of a ledger inside but by a proof of what the ledger did, and nobody can give a ledger that settled its own key again. No signature is under that key, neither one
/// that the step book reads nor one that shows a consent.
#[test]
fn nobody_signs_or_consents_for_the_key_of_a_ledger_inside() {
    let mut s = Street::new();
    let (code, inst) = (*s.t.member.code_below().unwrap(), s.t.member.inst);
    let account = settled_once(&mut s);
    let root = narrow(&s.t.state.ledger.get(&account).unwrap().as_vk().unwrap().commitment).unwrap();
    let a = s.t.batch(&[], strangers_acts(&s, account, root), &[]);
    assert!(a.results.iter().all(Result::is_err));
    assert_eq!(s.t.state.ledger.get(&account).unwrap().as_vk().unwrap().nonce, 1);
    let mut signed = Batch::new(inst, &s.t.state.ledger);
    signed.change_key(account, code.vk(), s.keys[1].changes(&account, &code.vk(), 1, &inst).unwrap()).unwrap();
    assert!(signed.run().is_err());
    let mut claimed = Batch::new(inst, &s.t.state.ledger);
    claimed.upgrade(account, code.vk(), Auth::Claimed).unwrap();
    assert!(matches!(claimed.claims(), [Claim::Consent { vk, .. }] if *vk == code.vk()));
    let said = panzk_zkvm::solana_squared::step::claims::consent_digest(&inst, &account, &code.vk(), 1);
    let by = Proof::Signed { desc: VkDesc::Signer(s.house.verifying_key().to_bytes()), signature: s.house.sign(&said).to_bytes() };
    assert!(stripped(&s.t.member.world, &s.t.member.of, claimed.claims(), &[by]).is_err());
}

#[test]
fn shared_clob_persists_receipts_and_labels_only_the_bound_key() {
    use panzk_zkvm::solana_squared::fission_lob::{LobOp,Quote,SCALE,shared};
    let mut s = Street::new();
    let e = s.t.member.markets.clone().unwrap();
    let (market,_) = e.shared.unwrap();
    let key = PoolKey { terms:e.terms,asset:e.asset };
    let buy = s.bounded(1,e.book,Some(u64::MAX.into()));
    let start = s.t.batch(&[],vec![buy],&[]);
    assert!(start.results[0].is_ok(),"{:?}",start.results);
    let amount = u64::try_from(s.has(1)[1]/2).unwrap().min(40_000);
    assert!(amount > 1);
    let quote = |qty| LobOp::Quote { maker:1,quote:Quote { slot:0,ask:false,price:SCALE,qty } };
    let take = LobOp::Take { ask:Ask { sell:true,amount,least:1 },limit:Some(SCALE) };
    let mut book = shared::Book::default();
    for (i,op) in [(0,quote(shared::MIN_QUOTE)),(1,take),(0,quote(0))] {
        let actor = s.at[i];
        let n = vk_account(&s.t.state.ledger,&actor).unwrap().nonce;
        let until = s.t.state.ledger.slot + 2;
        let f = shared::preview(&book,&key,shared::Action {market,actor,op,once:n}).unwrap();
        let claim = Claim::Leg { tx:f.tx,key:actor,before:PLAIN,commitment:PLAIN,moves:f.other(FEE).unwrap(),slot:until,nonce:n,vk:s.keys[i].vk() };
        let signature_hex = hex::encode(s.keys[i].sign(n,&claim.digest(&s.t.member.inst).unwrap()).unwrap().to_bytes());
        let act = match op {
            LobOp::Quote { maker,quote:q } => MarketAct::Quote { book:market,owner_key:actor,signer_pubkey_hex:String::new(),slot:maker,ask:q.ask,price:q.price,qty:q.qty,fee:FEE,until,once:Some(n),signature_hex },
            LobOp::Take { ask,.. } => MarketAct::Order { venue:market,owner_key:actor,signer_pubkey_hex:String::new(),sell:ask.sell,amount,least:1,limit:Some(SCALE.to_string()),fee:FEE,until,once:Some(n),signature_hex },
        };
        let a = s.t.batch(&[],vec![MempoolAction::Market { act }],&[]);
        assert!(a.results[0].is_ok(),"{:?}",a.results);
        assert_eq!(a.batch.claims().len(),1);
        s.t.state = DeskState::from_bytes(&s.t.member,&s.t.state.to_bytes()).unwrap();
        let m = s.t.state.markets.as_ref().unwrap();
        assert_eq!(m.shared.as_ref(),Some(&f.after));
        let view = markets::view(&s.t.member,&s.t.state);
        let v = view["books"].as_array().unwrap().iter().find(|v| v["shared"] == true).unwrap();
        assert_eq!(v["takersOnly"],false);
        assert_eq!(v["proofMode"],"l1_proof");
        let mut wrong = e.clone();
        wrong.shared = Some((market,[0;4]));
        assert!(!wrong.known_shared(&market,m,&s.t.state.ledger));
        book = f.after;
    }
    assert!(book.receipt(1).is_none());
}

#[test]
fn shared_clob_covers_the_flow_residual_under_the_bound_key() {
    use panzk_zkvm::solana_squared::{fission_lob::{LobOp,Quote,SCALE,shared},flow_curve::FlowSide};
    let mut s = Street::new();
    let pool = s.t.member.pool.clone().unwrap();
    assert!(pool.shielded.on_l1());
    let e = s.t.member.markets.clone().unwrap();
    let (market,_) = e.shared.unwrap();
    let actor = s.at[1];
    let buy = s.bounded(1,e.book,Some(u64::MAX.into()));
    assert!(s.t.batch(&[],vec![buy],&[]).results[0].is_ok());
    let qty = shared::MIN_QUOTE;
    assert!(s.has(1)[1] >= i128::from(qty));
    let n = vk_account(&s.t.state.ledger,&actor).unwrap().nonce;
    let until = s.t.state.ledger.slot + 3;
    let key = PoolKey { terms:e.terms, asset:e.asset };
    let op = LobOp::Quote { maker:1,quote:Quote { slot:0,ask:true,price:SCALE,qty } };
    let f = shared::preview(&shared::Book::default(),&key,shared::Action { market,actor,op,once:n }).unwrap();
    let claim = Claim::Leg { tx:f.tx,key:actor,before:PLAIN,commitment:PLAIN,moves:f.other(FEE).unwrap(),slot:until,nonce:n,vk:s.keys[1].vk() };
    let signature_hex = hex::encode(s.keys[1].sign(n,&claim.digest(&s.t.member.inst).unwrap()).unwrap().to_bytes());
    let act = MarketAct::Quote { book:market,owner_key:actor,signer_pubkey_hex:String::new(),slot:1,ask:true,price:SCALE,qty,fee:FEE,until,once:Some(n),signature_hex };
    let post = s.t.batch(&[],vec![MempoolAction::Market {act}],&[]);
    assert!(post.results[0].is_ok(),"{:?}",post.results);
    let mut who = [Trader::new(0),Trader::new(1)];
    let pays = who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex:hex::encode(w.payee().0) }).collect();
    let funded = s.t.batch(&[(pool.faucet,1 << 44)],pays,&[]);
    assert!(funded.results.iter().all(Result::is_ok),"{:?}",funded.results);
    let until = s.t.state.tip.slot + 3;
    let orders = [
        who[0].offer_with(&s.t,false,456*pool.ladder.collateral(FlowSide::Buy,75).unwrap(),75,until,FlowOrderCrowd::TradeNow),
        who[1].offer_with(&s.t,true,pool.ladder.collateral(FlowSide::Sell,50).unwrap(),50,until,FlowOrderCrowd::TradeNow),
    ];
    let before = s.t.state.pool;
    let batch = s.t.batch(&[],orders.into_iter().map(|o|o.0).collect(),&[]);
    assert!(batch.results.iter().all(Result::is_ok),"{:?}",batch.results);
    batch.tape.run().unwrap();
    let fees = &s.t.state.cleared.as_ref().unwrap().flow_curve.as_ref().unwrap().fees;
    assert_eq!(fees.shared_book,Some(hex::encode(address_of(&market))));
    assert!(fees.owed > 0 && fees.paid >= fees.owed);
    assert_eq!(s.t.state.pool,before);
    let receipt = s.t.state.markets.as_ref().unwrap().shared.as_ref().unwrap().receipt(1).unwrap();
    assert_eq!((qty - receipt.slot.qty,receipt.slot.owed),(fees.paid,fees.gave-fees.pool_fee));
    assert!(batch.proofs.iter().any(|p| matches!(p,Proof::Proven(_))));
    assert!(batch.proofs.iter().any(|p| matches!(p,Proof::Shielded(_))));
}

/// Package the two independent descriptors only on a machine where
/// they are installed. An existing network can still load its original files.
#[test]
fn rebalancer_files_follow_the_installation() {
    use panzk_zkvm::solana_squared::{agent::brain_book, step::fold};
    let programs = crate::core::sem_vm_dir().unwrap();
    let empty = tempfile::tempdir().unwrap();
    for name in [brain_book::SHAPE, brain_book::REBALANCER_SHAPE] {
        let path = std::path::Path::new("verifier").join(name).join("verifier.desc");
        assert!(!fold::files().contains(&path));
        assert!(!fold::beside(empty.path()).contains(&path));
        assert_eq!(fold::beside(&programs).iter().filter(|p| **p == path).count(), 1);
        crate::core::installed(name).unwrap();
    }
}

/// Replay the signed fund, mail, crank and collection with an independent
/// member and the serialized script. Both must reproduce all balances.
#[test]
fn an_agent_with_a_brain_settles_by_proofs() {
    use panzk_zkvm::solana_squared::agent::brain_book::{HidingBrain, REBALANCER_SHAPE};
    use panzk_zkvm::solana_squared::agent::{self, Agent, Letter, Mind, Move, Opening, Terms};
    use crate::agent::word_moving;
    use crate::core::venue_modes::venue_proofs;
    use crate::wire::{AgentAct, AgentParty, BrainWire, decode_claim_proof, encode_claim_proof};

    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions { max_seqs: 8, max_rounds: 1, ticket_bits: 0, pool: false, execution: L1ExecutionKind::in_room(crate::cli::ROOM), ..KeygenOptions::new(dir.path().join("net")) };
    let made = generate_cluster_configs(&options).unwrap();
    let m = &made.manifest;
    assert!(m.cipherclerk_network_json().unwrap()["agentBrainShape"].is_string());
    let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
    let mut t = Two::new(env(1), env(2), DeskState::genesis(&env(3), m).unwrap());
    let mut disabled = m.clone();
    disabled.agent_brain_shape_hex.clear();
    assert!(disabled.cipherclerk_network_json().unwrap()["agentBrainShape"].is_null());
    disabled.agent_brain_shape_hex = m.agent_shape_hex.clone();
    assert!(disabled.takes_agents().is_err());

    let artifacts = PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm/artifacts"));
    let brain = agent::Brain::of(HidingBrain::load_rebalancer(&artifacts).unwrap());
    let alt = std::fs::read(artifacts.join("sem_vm/verifier").join(format!("{REBALANCER_SHAPE}-alt/verifier.desc"))).unwrap();
    let wire = |b: &agent::Brain| { let (x, y) = b.parts(); BrainWire { slbc_hex: hex::encode(x), slrn_hex: hex::encode(y) } };
    let terms = Terms {
        least: 5_000, reserve: 1_000_000, epoch_cap: 500_000, epoch_slots: 100, bounty: 10_000, room: 8, words: 8, lapse: 50, delay: 20,
        asset_caps: vec![], soon_vks: vec![], asks: None, beacon: m.agent_beacon.as_ref().unwrap().beacon().unwrap(),
    };
    let mind = Mind::Vk(brain.digest());
    assert_eq!(m.cipherclerk_network_json().unwrap()["agentBrainPin"], hex::encode(&brain.digest()[..32]));
    let create = |terms: &Terms, mind: &Mind, brain, number| MempoolAction::AgentCreate { terms_hex: hex::encode(terms.to_bytes()), mind_hex: hex::encode(mind.to_bytes()), number, brain };
    let made_by = |r: &Assembled| r.results.last().unwrap().clone();

    // This circuit with another's descriptor, and terms with a price for a brain.
    let mut other = wire(&brain);
    let bytes = brain.parts().0;
    let len = u32::from_le_bytes(bytes[8..12].try_into().unwrap()) as usize;
    other.slbc_hex = hex::encode([&bytes[..12 + len], &alt].concat());
    let r = t.batch(&[], vec![create(&terms, &mind, Some(other), 1)], &[]);
    assert!(made_by(&r).unwrap_err().contains("verifier.desc"));
    let asks = Terms { asks: Some(agent::BrainAsks { reward: 1_000, weights: Default::default() }), ..terms.clone() };
    assert!(made_by(&t.batch(&[], vec![create(&asks, &mind, Some(wire(&brain)), 1)], &[])).unwrap_err().contains("BrainAsks"));
    assert!(t.state.agents.is_empty());

    let alice = Keys::new([0xA1; 32]);
    let alice_key = home_of(&alice.vk(), None, &PLAIN, 0);
    let begins = vec![MempoolAction::CreateAccount { vk: alice.vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None }, create(&terms, &mind, None, 1)];
    let r = t.batch(&[(address_of(&alice_key), SOL)], begins, &[]);
    assert!(r.results.iter().all(Result::is_ok), "{:?}", r.results);
    let me = crate::agent::home(&terms, &mind, 1, m.agent_brain_shape().unwrap());
    let address = hex::encode(address_of(&me));
    assert_eq!(made_by(&r).unwrap()["address_hex"], address);
    assert!(venue_proofs(&t.member, &t.state).iter().any(|v| v["venue"] == "agent" && v["address"] == address && v["proofMode"] == "l1_proof"));
    let again = DeskState::from_bytes(&t.member, &t.state.to_bytes()).unwrap();
    assert!(again.same_side_state(&t.state, &t.member).is_ok());

    // A move with Alice, who gains `lamports` by it.
    let with = |t: &Two, action: &Move, what: AgentAct, number: u64, lamports: i64| {
        let a = t.state.ledger.get(&alice_key).unwrap().as_vk().unwrap();
        let msg = word_moving(&t.member.inst, &me, &t.state.agents[&me].agent, action, number, &alice_key, Moves::lamports(lamports), (PLAIN, a.nonce, t.state.ledger.slot + 1), alice.vk()).unwrap();
        let party = AgentParty { account: alice_key, new_commitment: PLAIN, auth_hex: hex::encode(alice.sign(a.nonce, &msg).unwrap().to_bytes()), signer_pubkey_hex: None };
        MempoolAction::AgentMove { address_hex: address.clone(), what, number, with: Some(party) }
    };
    let alone = |what, number| MempoolAction::AgentMove { address_hex: address.clone(), what, number, with: None };
    let go = |t: &mut Two, a: MempoolAction| {
        let r = t.batch(&[], vec![a], &[]);
        assert!(r.results[0].is_ok(), "{:?}", r.results);
        let proofs: Vec<_> = r.proofs.iter().map(|p| decode_claim_proof(&encode_claim_proof(p).unwrap()).unwrap()).collect();
        assert!(OnL1::of(&t.member, r.batch.claims(), &proofs).unwrap().is_none());
        all_shown(&mut t.member, r.batch.claims(), &proofs).unwrap();
        (r, proofs)
    };
    let fund = with(&t, &Move::Fund { from: wide(&alice_key), lamports: 2_000_000 }, AgentAct::Fund { lamports: 2_000_000 }, 2, -2_000_000);
    go(&mut t, fund);
    let words = vec![1, 187_420_000, 100_000];
    let mail = with(&t, &Move::Mail(Letter { sender: wide(&alice_key), words: words.clone(), fee: 5_000 }), AgentAct::Mail { words, fee: 5_000 }, 3, -5_000);
    go(&mut t, mail);
    go(&mut t, alone(AgentAct::Cut, 4));
    let draw = t.state.agents[&me].agent.awaits().unwrap();
    t.batch(&[], vec![], &[]);
    let cfg = m.agent_beacon.as_ref().unwrap();
    let mut all = crate::beacon::Beacon::open(Some(cfg), None).unwrap();
    for i in 0..m.members.len() {
        let seeds = made.keys_dir.join(format!("committee-{i}.master.key.{}", crate::beacon::FILE));
        for (s, own) in crate::beacon::Beacon::open(Some(cfg), Some(&seeds)).unwrap().due(std::iter::once(draw), t.state.ledger.slot, 0, 100) {
            own.into_iter().for_each(|(j, x)| all.take(s, j, x).unwrap());
        }
    }
    // The sequencer adds the draw and the thought.
    let crank = with(&t, &Move::Crank { keeper: wide(&alice_key), opening: Opening::default(), shown: None }, AgentAct::Crank { opening_hex: None, shown_hex: None }, 5, 5_000);
    let mut whole = crank.clone();
    crate::agent::Thoughts::default().add(&t.sequencer, &t.state, &all, &mut whole).unwrap();
    let balance = |t: &Two, key: &Root| panzk_zkvm::solana_squared::net(&t.state.ledger.get(key).unwrap().holds(), 0);
    let balances = |t: &Two| (balance(t, &alice_key), balance(t, &me));
    let mut again = crank.clone();
    crate::agent::Thoughts::default().add(&t.member, &t.state, &all, &mut again).unwrap();
    assert_eq!(serde_json::to_vec(&again).unwrap(), serde_json::to_vec(&whole).unwrap());
    let (alice_before, locked) = balances(&t);
    assert_eq!(locked, 2_005_000);
    let (r, proofs) = go(&mut t, whole);
    assert_eq!(balances(&t), (alice_before + 5_000, locked - 5_000));
    let a: &Agent = &t.state.agents[&me].agent;
    assert_eq!((a.episode, a.spent, a.dues[0].lamports, &a.memory[..]), (1, 100_000, 100_000, &[1, 187_420_000][..]));
    // The brain asks for two assets that these terms do not name.
    assert!(t.state.agents[&me].last.as_ref().unwrap().outcome.refused.iter().any(|x| matches!(x, agent::Act::PayVec { .. })));

    let claims = r.batch.claims();
    let prove = |proofs: &[Proof]| crate::core::prove_span(&r.tape, crate::core::SPAN_ROOM, &taken_in(proofs).collect::<Vec<_>>(), false);
    let mut bad = proofs.clone();
    let Proof::ProvedAgent(leg) = &mut bad[0] else { panic!("another kind of proof") };
    let Move::Crank { shown: Some(x), .. } = &mut leg.action else { unreachable!() };
    x.words[8] += 1;
    assert!(all_shown(&mut t.member, claims, &bad).is_err() && prove(&bad).is_err());
    assert!(all_shown(&mut t.member, claims, &[]).is_err());
    let mut changed = claims.to_vec();
    let Claim::Leg { moves, .. } = &mut changed[0] else { panic!("expected a leg") };
    moves.lamports -= 1;
    assert!(OnL1::of(&t.member, &changed, &proofs).is_err());
    assert!(all_shown(&mut t.member, &changed, &proofs).is_err());
    assert_eq!(prove(&[]).unwrap().claims.len(), 1);
    let span = prove(&proofs).unwrap();
    crate::core::check_venue_root(&r.tape, &span);

    let collect = with(&t, &Move::Collect { place: 0 }, AgentAct::Collect { place: 0 }, 6, 100_000);
    let (alice_before, locked) = balances(&t);
    let (paid, paid_proofs) = go(&mut t, collect);
    assert_eq!(balances(&t), (alice_before + 100_000, locked - 100_000));
    let paid_span = crate::core::prove_span(&paid.tape, crate::core::SPAN_ROOM, &taken_in(&paid_proofs).collect::<Vec<_>>(), false).unwrap();
    paid_span.holds().unwrap();
    assert!(paid_span.claims.is_empty());
    assert!(t.state.agents[&me].agent.dues.is_empty());
}

/// A proof-settled network (`L1ExecutionKind::in_room`) advertises `agents=true`, `agentShape`,
/// `agentBeacon`, and `venueProofs` `agent -> l1_proof`. Its genesis reflex agent runs
/// `Mail -> Cut -> member beacon broadcast -> Crank`, discharges its claim via `Proof::ProvedAgent`
/// into `ClosingBook` lane 18 (`Closes::Bound`), and fails red when the agent proof is omitted or mutated.
#[test]
fn an_agent_move_discharges_in_closing_lane_18_and_fails_when_omitted_or_mutated() {
    use panzk_zkvm::solana_squared::agent::{Letter, Move, Opening};
    use crate::agent::{DESK_LAMPORTS, word_moving};
    use crate::wire::{AgentAct, AgentParty, decode_claim_proof, encode_claim_proof};

    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions {
        max_seqs: 8, max_rounds: 1, ticket_bits: 0, pool: false,
        agent_lamports: DESK_LAMPORTS,
        execution: L1ExecutionKind::in_room(crate::cli::ROOM),
        ..KeygenOptions::new(dir.path().join("net"))
    };
    let made = generate_cluster_configs(&options).unwrap();
    let m = &made.manifest;
    assert!(m.takes_agents().unwrap());
    let net_view = m.cipherclerk_network_json().unwrap();
    assert_eq!(net_view["agents"], json!(true));
    assert!(net_view["agentShape"].is_string());
    assert!(net_view["agentBeacon"]["roots"].as_array().is_some_and(|r| !r.is_empty()));

    let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
    let mut t = Two::new(env(1), env(2), DeskState::genesis(&env(3), m).unwrap());
    let (&agent_key, _) = t.state.agents.iter().next().expect("genesis proved agent");
    let modes = crate::core::venue_modes::venue_proofs(&t.member, &t.state);
    assert!(
        modes.iter().any(|v| v["venue"] == "agent" && v["address"] == hex::encode(address_of(&agent_key)) && v["proofMode"] == "l1_proof" && v["l1Proved"] == true),
        "{modes:?}"
    );

    let alice = Keys::new([0xA1; 32]);
    let alice_key = home_of(&alice.vk(), None, &PLAIN, 0);
    let deposit_agent = m.genesis_agent.as_ref().unwrap().deposit().unwrap();
    let b0 = t.batch(
        &[deposit_agent, (address_of(&alice_key), SOL)],
        vec![MempoolAction::CreateAccount { vk: alice.vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None }],
        &[],
    );
    assert!(b0.results.iter().all(Result::is_ok), "{:?}", b0.results);

    let sign_party = |t: &Two, action: &Move, number: u64, moves: Moves| -> AgentParty {
        let a = t.state.ledger.get(&alice_key).unwrap().as_vk().unwrap();
        let slot = t.state.ledger.slot + 1;
        let msg = word_moving(&t.member.inst, &agent_key, &t.state.agents[&agent_key].agent, action, number, &alice_key, moves, (PLAIN, a.nonce, slot), alice.vk()).unwrap();
        let sig = alice.sign(a.nonce, &msg).unwrap();
        AgentParty { account: alice_key, new_commitment: PLAIN, auth_hex: hex::encode(sig.to_bytes()), signer_pubkey_hex: None }
    };

    const FEE: u64 = 5_000;
    const GRANT: u64 = 70_000;
    let mail_move = Move::Mail(Letter { sender: wide(&alice_key), words: vec![1, GRANT], fee: FEE });
    let mail_act = MempoolAction::AgentMove {
        address_hex: hex::encode(address_of(&agent_key)),
        what: AgentAct::Mail { words: vec![1, GRANT], fee: FEE },
        number: 1,
        with: Some(sign_party(&t, &mail_move, 1, Moves::lamports(-(FEE as i64)))),
    };
    let b1 = t.batch(&[], vec![mail_act], &[]);
    assert!(b1.results[0].is_ok(), "{:?}", b1.results);
    assert!(matches!(&b1.proofs[..], [Proof::ProvedAgent(_)]));

    let cut_act = MempoolAction::AgentMove { address_hex: hex::encode(address_of(&agent_key)), what: AgentAct::Cut, number: 2, with: None };
    let b2 = t.batch(&[], vec![cut_act], &[]);
    assert!(b2.results[0].is_ok(), "{:?}", b2.results);
    let draw_slot = t.state.agents[&agent_key].agent.cut.as_ref().unwrap().slot + 1;

    // Advance so `cut.slot + 1` settles, then members release their beacon leaves.
    let b3 = t.batch(&[], vec![], &[]);
    assert!(b3.after.ledger.slot >= draw_slot);
    let cfg = m.agent_beacon.as_ref().unwrap();
    let mut collected = crate::beacon::Beacon::open(Some(cfg), None).unwrap();
    for i in 0..m.members.len() {
        let p = made.keys_dir.join(format!("committee-{i}.master.key.{}", crate::beacon::FILE));
        let mut member_beacon = crate::beacon::Beacon::open(Some(cfg), Some(&p)).unwrap();
        for (s, own) in member_beacon.due(std::iter::once(draw_slot), b3.after.ledger.slot, 0, 100) {
            for (j, x) in own {
                collected.take(s, j, x).unwrap();
            }
        }
    }
    let opening = collected.opening(draw_slot).expect("all member beacon leaves collected");

    let crank_move = Move::Crank { keeper: wide(&alice_key), opening: Opening::default(), shown: None };
    let crank_act = MempoolAction::AgentMove {
        address_hex: hex::encode(address_of(&agent_key)),
        what: AgentAct::Crank { opening_hex: Some(hex::encode(opening.to_bytes())), shown_hex: None },
        number: 3,
        with: Some(sign_party(&t, &crank_move, 3, Moves::lamports(FEE as i64))),
    };
    let b4 = t.batch(&[], vec![crank_act], &[]);
    assert!(b4.results[0].is_ok(), "{:?}", b4.results);
    assert_eq!(t.state.agents[&agent_key].agent.episode, 1);
    assert_eq!(t.state.agents[&agent_key].agent.dues.len(), 1);
    assert_eq!(t.state.agents[&agent_key].agent.dues[0].lamports, GRANT);

    // Wire roundtrip of Proof::ProvedAgent + lane-18 ClosingBook discharge.
    let claims = b4.batch.claims();
    assert_eq!(claims.len(), 1);
    let proofs: Vec<_> = b4.proofs.iter().map(|p| decode_claim_proof(&encode_claim_proof(p).unwrap()).unwrap()).collect();
    assert!(matches!(&proofs[..], [Proof::ProvedAgent(_)]));
    assert!(OnL1::of(&t.member, claims, &proofs).unwrap().is_none());
    all_shown(&mut t.member, claims, &proofs).unwrap();

    // Omitting the agent proof leaves the claim undischarged and fails all_shown.
    assert!(all_shown(&mut t.member, claims, &[]).is_err());
    let span_omitted = crate::core::prove_span(&b4.tape, crate::core::SPAN_ROOM, &[], false).unwrap();
    assert_eq!(span_omitted.claims.len(), 1, "omitted agent proof leaves claim undischarged");

    // Mutating the ProvedAgent leg fails both receiver validation and ClosingBook proving.
    let mut bad_opening = proofs.clone();
    if let Proof::ProvedAgent(leg) = &mut bad_opening[0] {
        if let Move::Crank { opening, .. } = &mut leg.action {
            opening.0[0].secret[0] ^= 1;
        }
    }
    assert!(all_shown(&mut t.member, claims, &bad_opening).is_err());
    let bad_inside: Vec<_> = taken_in(&bad_opening).collect();
    assert!(crate::core::prove_span(&b4.tape, crate::core::SPAN_ROOM, &bad_inside, false).is_err());

    let mut bad_before = proofs.clone();
    if let Proof::ProvedAgent(leg) = &mut bad_before[0] {
        leg.before.treasury ^= 1;
    }
    assert!(all_shown(&mut t.member, claims, &bad_before).is_err());
    let bad_before_inside: Vec<_> = taken_in(&bad_before).collect();
    assert!(crate::core::prove_span(&b4.tape, crate::core::SPAN_ROOM, &bad_before_inside, false).is_err());

    // A1 control: an agent with room=9 (bigger than SovereignBook's proof room) is refused at AgentCreate.
    let mut oversized = t.state.agents[&agent_key].terms.clone();
    oversized.room = panzk_zkvm::solana_squared::agent::book::ROOM_LETTERS as u64 + 1;
    let oversized_create = MempoolAction::AgentCreate {
        terms_hex: hex::encode(oversized.to_bytes()),
        mind_hex: hex::encode(t.state.agents[&agent_key].agent.mind.to_bytes()),
        number: 99,
        brain: None,
    };
    let rejected = t.batch(&[], vec![oversized_create], &[]);
    assert!(rejected.results[0].is_err(), "room=9 agent must be refused on a proved network");

    // A3 control: ClosingBook lane 18 itself (`closing_book().prove_child`) refuses a real,
    // cryptographically valid ProvenLeg of another leg (b2's Cut) handed as Closes::Bound for b4's Crank!
    let shape = crate::core::agent_descriptor().unwrap();
    let Proof::ProvedAgent(cut_leg) = &b2.proofs[0] else { unreachable!() };
    let real_cut_proof = cut_leg.prove(&b2.tape.inst, &b2.tape.claims[0], (*shape).clone(), [7; 32]).unwrap();
    let keys = crate::core::tree_keys().unwrap();
    let raw_b4 = b4.tape.prove_child(crate::core::SPAN_ROOM, [0; 32]).unwrap();
    assert!(
        matches!(
            panzk_zkvm::solana_squared::step::closing::closing_book()
                .prove_child(&b4.tape.inst, &keys, &raw_b4, &[panzk_zkvm::solana_squared::step::closing::Shown::Bound(&b4.tape.claims[0], &real_cut_proof)], [8; 32]),
            Err(panzk_zkvm::solana_squared::step::StepError::Refused)
        ),
        "lane 18 must reject a valid ProvenLeg belonging to a different tx/slot with StepError::Refused"
    );

    // Valid ProvedAgent discharges via Closes::Bound lane 18 with zero leftover claims.
    let within: Vec<_> = taken_in(&proofs).collect();
    assert!(matches!(&inside(&within).unwrap()[..], [Inside::Agent(0, _)]));
    let span = crate::core::prove_span(&b4.tape, crate::core::SPAN_ROOM, &within, false).unwrap();
    span.holds().unwrap();
    assert!(span.claims.is_empty(), "lane 18 bound proof discharges the agent claim completely");
}

#[test]
fn bearer_lp_quote_issue_snapshot_and_burn() {
    use crate::markets::bearer::{Action, Order};
    use panzk_zkvm::solana_squared::{autopoietic_venue::lp_kind, step::OwingPort};
    let mut s = Street::new();
    let buy = s.order(1, false, SOL, 1);
    let got = s.t.batch(&[], vec![buy], &[]);
    assert!(got.results[0].is_ok(), "{:?}", got.results);
    let owner = s.at[1];
    let home = *s.t.state.markets.as_ref().unwrap().venues.keys().next().unwrap();
    let at = hex::encode(address_of(&home));
    let epoch = (s.t.state.ledger.slot + 1) / s.t.state.markets.as_ref().unwrap().venues[&home].key.epoch_slots;
    let balance = |s: &Street, who| OwingPort { home, owner: who, kind: lp_kind(epoch) }.balance(&s.t.state.ledger).unwrap();
    let submit = |s: &mut Street, number, action| {
        let order = Order { address: at.clone(), owner_key: owner, number, fee: FEE, until: s.t.state.ledger.slot + 1, action };
        let q = markets::quote(&s.t.member, &s.t.state, &markets::MarketQuote::VenueOrder { order: order.clone() }).unwrap();
        assert_eq!(q["proofMode"], "l1_proof");
        let message = key_of(&decode_hex_exact("quoted digest", q["message_hex"].as_str().unwrap()).unwrap());
        let nonce = s.t.state.ledger.get(&owner).unwrap().as_vk().unwrap().nonce;
        let sig = s.keys[1].sign(nonce, &message).unwrap();
        let act = MarketAct::VenueOrder { order, signature_hex: hex::encode(sig.to_bytes()) };
        let batch = s.t.batch(&[], vec![MempoolAction::Market { act }], &[]);
        assert!(batch.results[0].is_ok(), "{:?}", batch.results);
        assert!(OnL1::of(&s.t.member, batch.batch.claims(), &batch.proofs).unwrap().is_none());
        let saved = DeskState::from_bytes(&s.t.member, &s.t.state.to_bytes()).unwrap();
        assert_eq!(saved.markets, s.t.state.markets);
        batch
    };
    let issued = submit(&mut s, 123, Action::Lock { shares: 2, open_at: Some(1) });
    assert_eq!((balance(&s, home), balance(&s, owner)), (-2, 2));
    assert!(matches!(issued.proofs.first(), Some(Proof::Issued(_))));
    let mut truncated = issued.proofs.clone();
    truncated.pop();
    assert!(inside(&taken_in(&truncated).collect::<Vec<_>>()).is_err());
    let epoch_slots = s.t.state.markets.as_ref().unwrap().venues[&home].key.epoch_slots;
    for _ in 0..epoch_slots {
        if (s.t.state.ledger.slot + 1) / epoch_slots > epoch { break; }
        s.t.batch(&[], vec![], &[]);
    }
    submit(&mut s, 124, Action::Burn { epoch, shares: 2 });
    assert_eq!((balance(&s, home), balance(&s, owner)), (0, 0));
}

#[test]
fn bearer_hall_from_issue_to_resolution() {
    use crate::markets::bearer::{Action, Order};
    use panzk_zkvm::solana_squared::step::OwingPort;
    let mut s = Street::configured(true);
    let view = markets::view(&s.t.member, &s.t.state);
    let listing = &view["bearerPartitions"][0];
    assert_eq!(listing["proofMode"], "l1_proof");
    assert_eq!(listing["hall"]["proofMode"], "l1_proof");
    let market = listing["address"].as_str().unwrap();
    let hall = listing["hall"]["address"].as_str().unwrap();
    let issuer = key_of(&decode_hex_exact("issuer", market).unwrap());
    let submit = |s: &mut Street, i: usize, address: &str, action| {
        let until = s.t.state.ledger.slot + 1;
        let order = Order { address: address.to_owned(), owner_key: s.at[i], number: until, fee: FEE, until, action };
        let q = markets::quote(&s.t.member, &s.t.state, &markets::MarketQuote::VenueOrder { order: order.clone() }).unwrap();
        let msg = key_of(&decode_hex_exact("digest", q["message_hex"].as_str().unwrap()).unwrap());
        let sig = s.keys[i].sign(q["nonce"].as_str().unwrap().parse().unwrap(), &msg).unwrap();
        let act = MarketAct::VenueOrder { order, signature_hex: hex::encode(sig.to_bytes()) };
        let b = s.t.batch(&[], vec![MempoolAction::Market { act }], &[]);
        assert!(b.results[0].is_ok(), "{:?}", b.results);
        assert!(OnL1::of(&s.t.member, b.batch.claims(), &b.proofs).unwrap().is_none());
        let saved = DeskState::from_bytes(&s.t.member, &s.t.state.to_bytes()).unwrap();
        assert_eq!(saved.markets, s.t.state.markets);
    };
    let wait_until = |s: &mut Street, slot| {
        for _ in s.t.state.ledger.slot..slot { s.t.batch(&[], vec![], &[]); }
        assert_eq!(s.t.state.ledger.slot, slot);
    };
    let held = |s: &Street, owner| OwingPort { home: issuer, kind: 1, owner }.balance(&s.t.state.ledger).unwrap();
    submit(&mut s, 0, market, Action::Mint { units: 2 });
    assert_eq!(held(&s, issuer), -2);
    submit(&mut s, 0, hall, Action::Offer { mask: 2, lots: 1, limit: 40_000_000 });
    submit(&mut s, 1, hall, Action::Bid { mask: 2, lots: 1, limit: 60_000_000 });
    wait_until(&mut s, 9);
    submit(&mut s, 0, hall, Action::Clear { prices: [50_000_000; 2], allocations: vec![0, 1] });
    submit(&mut s, 1, hall, Action::Take { index: 1 });
    submit(&mut s, 0, hall, Action::Take { index: 0 });
    assert_eq!((held(&s, s.at[0]), held(&s, s.at[1])), (1, 1));
    let q = markets::quote(&s.t.member, &s.t.state, &markets::MarketQuote::PublishFeed { issuer, pair: 0, value: 2 }).unwrap();
    let signatures = [0usize, 1].map(|i| {
        let a = &q["signers"][i];
        let msg = key_of(&decode_hex_exact("digest", a["message_hex"].as_str().unwrap()).unwrap());
        hex::encode(s.keys[i].sign(a["nonce"].as_str().unwrap().parse().unwrap(), &msg).unwrap().to_bytes())
    });
    let act = MarketAct::PublishFeed { issuer, pair: 0, value: 2, signatures };
    let published = s.t.batch(&[], vec![MempoolAction::Market { act }], &[]);
    assert!(published.results[0].is_ok(), "{:?}", published.results);
    // The last root at slot 13 becomes readable only once slot 14
    // itself has settled. No external crank is required in slot 15.
    let later = s.t.batch(&[], vec![], &[]);
    assert!(!later.proofs.iter().any(|p| matches!(p, Proof::Proven(_))));
    let resolved = s.t.batch(&[], vec![], &[]);
    assert_eq!(resolved.proofs.iter().filter(|p| matches!(p, Proof::Proven(_))).count(), 2);
    let before = s.has(1)[0];
    submit(&mut s, 1, market, Action::Redeem { kind: 1, units: 1 });
    assert_eq!(held(&s, s.at[1]), 0);
    assert_eq!(s.has(1)[0], before + 100_000_000 - i128::from(FEE));
}

/// Start from the funded notes account of a freshly generated proof network.
/// Its key requires banked proofs. Both members must replay exactly the same
/// records, commitments and nullifier and the vault must read the claim.
#[test]
fn payword_proved_pool_open_close_and_expiry() {
    use dreggference_wire::pool5_payword::{Pool5PayWordChannelTerms, payword_chain_ts12};
    use panzk_zkvm::solana_squared::shielded_payword::{PayWordSettling, payword_open_notes_from_total};
    for k in [5u64, 0] {
        let mut s = Street::new();
        let n = s.t.state.notes.as_ref().unwrap();
        let scope = n.scope();
        assert!(n.key.on_l1());
        let profile = s.t.member.profile();
        let expiry = s.t.state.ledger.slot + 3;
        let (seed, secret, salt) = ([8; 32], [9; 32], [10; 24]);
        let (sk, guard) = ([31; 32], [32; 32]);
        let terms = Pool5PayWordChannelTerms::open_registered(&seed, 16, 50_000, expiry, amm::owner_of(&sk, &guard), s.note.note.owner_root).unwrap();
        let made = payword_open_notes_from_total([0; 32], s.note.note.amount, 800_000, &terms, &secret, salt, (s.note.note.owner_root, [11; 24])).unwrap();
        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        for cm in s.t.state.leaves.iter() { tree.insert(*cm).unwrap(); }
        let spend = amm::Spending::new(scope, renew_binding(&scope), &s.note, n.find(&s.note.note.commitment()).unwrap(), &tree, made, 0)
            .unwrap().prove_for(profile, [12; 32], true).unwrap();
        let open = MempoolAction::PayWordOpen {
            spend_wire_hex: hex::encode(spend.to_bytes()),
            channel_record: None, change_record: Some(a_record(&spend.made[1])),
        };
        let opened = s.t.batch(&[], vec![open], &[]);
        assert!(opened.results[0].is_ok(), "{:?}", opened.results);
        all_shown(&mut s.t.member, opened.batch.claims(), &opened.proofs).unwrap();
        let (at, _) = tree.insert(spend.made[0]).unwrap();
        tree.insert(spend.made[1]).unwrap();
        tree.insert(spend.made[2]).unwrap();
        let (auth, guardian) = if k == 0 { (s.note.key, s.note.guard) } else { (sk, guard) };
        let preimage = payword_chain_ts12(&terms.chan_domain(), &seed, (16 - k) as u32);
        let close = PayWordSettling::new(scope, amm::payword_binding(&scope), [0; 32], 800_000, salt, at, &tree, secret,
            terms, k, preimage, if k == 0 { [0; 24] } else { [13; 24] }, auth, guardian)
            .unwrap().prove_for(profile, [14; 32], true).unwrap();
        let action = MempoolAction::PayWordSettle {
            settlement_wire_hex: hex::encode(close.to_bytes()),
            payee_record: (k > 0).then(|| a_record(&close.payee_proceeds_cm)),
            refund_record: Some(a_record(&close.payer_refund_cm)),
        };
        assert_eq!(spent_nullifiers(&action), vec![close.nullifier]);
        if k == 0 {
            let early = s.t.batch(&[], vec![action.clone()], &[]);
            assert!(early.results[0].is_err());
            assert_eq!(s.t.state.ledger.slot + 1, expiry);
        }
        let a = s.t.batch(&[], vec![action.clone()], &[]);
        assert!(a.results[0].is_ok(), "{:?}", a.results);
        assert!(OnL1::of(&s.t.member, a.batch.claims(), &a.proofs).unwrap().is_some());
        all_shown(&mut s.t.member, a.batch.claims(), &a.proofs).unwrap();
        let notes = s.t.state.notes.as_ref().unwrap();
        for cm in close.output_commitments() { assert!(notes.find(&cm).is_some()); }
        let replay = s.t.batch(&[], vec![action], &[]);
        assert!(replay.results[0].is_err());
    }
}

/// Two orders of one account that sealed entries held, opened in one batch: the first holds the account, and the second is left shut for the next batch, where nothing is before it, as anything that
/// a batch has no room for. Until 2026-12-28 a batch that opened both dropped the second ("the account already moves in this batch: send it for the next"), and its entry was done with.
#[test]
fn a_second_opened_order_of_one_account_waits_for_the_next_batch() {
    let mut s = Street::new();
    let (first, second) = (s.order(0, false, SOL, 1), s.order(0, false, 2 * SOL, 1));
    let opened = |m: &[&MempoolAction]| Opened { messages: m.iter().map(|a| serde_json::to_vec(a).unwrap()).collect(), ..Opened::default() };
    let e = Draft::begin(&mut s.t.sequencer, &s.t.state, &[], &opened(&[&first, &second])).err().expect("a batch that opens an order it has no room for");
    assert!(e.starts_with(NO_ROOM) && e.contains("already moves"), "{e}");
    // Each by itself has a batch to itself.
    Draft::begin(&mut s.t.sequencer, &s.t.state, &[], &opened(&[&first])).unwrap();
    Draft::begin(&mut s.t.sequencer, &s.t.state, &[], &opened(&[&second])).unwrap();
}
