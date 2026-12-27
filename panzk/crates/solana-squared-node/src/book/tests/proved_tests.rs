// SPDX-License-Identifier: AGPL-3.0-or-later
//! Orders that one-time keys signed, on a network whose batches L1 checks by proofs: in one batch with a spend of private notes, and as the proof of that batch takes them in.

use panzk_zkvm::solana_squared::shielded_amm::Owned;
use panzk_zkvm::solana_squared::shielded_note::exit_notes;

use dreggference_wire::pool5::{POOL5_QUAD_DEPTH, SparsePool5Tree};

use super::*;
use crate::core::{Inside, inside, is_taken_in, taken_in};
use crate::l1_shown::Shown as OnL1;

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
    fn new() -> Self {
        let dir = tempfile::tempdir().unwrap();
        let options = KeygenOptions { max_seqs: 8, max_rounds: 1, ticket_bits: 0, execution: L1ExecutionKind::in_room(crate::cli::ROOM), ..KeygenOptions::new(dir.path().join("net")) };
        let made = generate_cluster_configs(&options).unwrap();
        let m = &made.manifest;
        let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
        let (sequencer, member) = (env(1), env(2));
        let state = DeskState::genesis(&member, m).unwrap();
        let mut t = Two::new(sequencer, member, state);
        assert!(t.member.claimless && t.member.proved);
        let keys = [Keys::new([1; 32]), Keys::new([2; 32])];
        let at = [0, 1].map(|i: usize| home_of(&keys[i].vk(), None, &PLAIN, 0));
        // The network's first deposits, and an account for each.
        let begins: Vec<([u8; 32], u64)> = m.genesis_pool.as_ref().unwrap().deposits().unwrap().iter().map(|(k, n)| (k[..32].try_into().unwrap(), *n)).collect();
        assert_eq!(begins.len(), 3);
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
        MempoolAction::ShieldedExit { to_hex: hex::encode(to), lamports: SOL - FEE, fee: FEE, change: Some(a_record(&spend.made[0])), spend_wire_hex: hex::encode(spend.to_bytes()), admission_hex: None }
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
    all_shown(env, claims, &a.proofs, None).unwrap();

    // Each of these is refused by whoever asks, and to each for the same reason.
    let (first, last) = (within[0].0, within[2].0);
    let mut refused = |what: &str, at: usize, bend: &dyn Fn(&mut Proof)| {
        let mut proofs = a.proofs.clone();
        bend(&mut proofs[at]);
        let why = all_shown(env, claims, &proofs, None).expect_err(what);
        assert_eq!(all_shown(env, claims, &proofs, None).unwrap_err(), why, "{what}");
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
    // The same order for less than was signed, one by an Ed25519 key, and one of a venue whose proofs no batch's proof reads.
    let forged = MempoolAction::FissionOrder { owner_key, signer_pubkey_hex: String::new(), sell, amount, least: 2, fee, until, signature_hex };
    let signer = hex::encode(s.house.verifying_key().to_bytes());
    let signed = MempoolAction::FissionOrder { owner_key: s.at[1], signer_pubkey_hex: signer.clone(), sell: false, amount: SOL, least: 1, fee: FEE, until, signature_hex: hex::encode([0; 64]) };
    let venue = MempoolAction::Market { act: MarketAct::Order { venue: s.pool().at, owner_key: s.at[1], signer_pubkey_hex: signer, sell: false, amount: SOL, least: 1, limit: None, fee: FEE, until, signature_hex: hex::encode([0; 64]) } };
    let before = s.has(1);
    let a = s.t.batch(&[], vec![forged, signed, venue, good], &[]);
    let why: Vec<&str> = a.results[..3].iter().map(|r| r.as_ref().unwrap_err().as_str()).collect();
    assert!(why[0].contains("the owner's signature") && why[1] == UNSIGNED && why[2] == UNREAD, "{why:?}");
    assert!(a.results[3].is_ok() && s.has(1) == before, "{:?}", a.results);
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
