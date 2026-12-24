// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shielded cash swapped against a public pool, many owners at once, in a batch of a step ledger; and a private child ledger whose
//! sBPF program's user buys from the same pool. Owners are paid at diversified ML-KEM-1024 addresses and find their notes by
//! scanning; the notes' nullifiers are horizon-routed, so a note born epochs ago is spent by a few openings against closed blocks.
#![cfg(feature = "full")]

use std::time::Instant;

use dreggference_wire::pool5::{DrgPool5Note, pool5_pk_prf};
use dsig_binfield::BinZkProfile;
use dsig_realcrypto::mlkem_diversified::Wallet;
use dsig_solana_wire::ledger_run::{Crossing, ZERO, carried};
use ed25519_dalek::{Signer, SigningKey};
use panzk_zkvm::solana_squared::evidence::{Proof, StepChain, VkDesc, World};
use panzk_zkvm::solana_squared::fission::{self, Ask, Filled, Order, Pool, PoolKey, Rate, Terms};
use panzk_zkvm::sbpf_zk_exec::{SbpfVersion, insn};
use panzk_zkvm::solana_squared::private_l3::{self, App, Called, Data, Pays, PrivateLeg};
use panzk_zkvm::solana_squared::shielded_amm::{
    self as amm, Buy, Clearing, Intent, Offer, Op, Opening, Owned, Shielded, ShieldedKey, ShieldedLeg, Swap, WayOut,
};
use panzk_zkvm::solana_squared::step::claims::{self, ClaimBundle, key_of};
use panzk_zkvm::solana_squared::step::{self, Auth, Batch, BatchZk, Keys, LIMIT, Ledger, Moves, Root, StepLeg, Transaction, tx_of};
use panzk_zkvm::solana_squared::{Account, Deposit, NATIVE, VkAccount, solana_key};

const E80: BinZkProfile = BinZkProfile::Everyday80;
const POOL: [u8; 32] = [0xb0; 32];
const NOTES: [u8; 32] = [0xc5; 32];
/// The slab verifier a note would leave by, were the vault frozen.
const VERIFIER: [u8; 32] = [0xe5; 32];
const ABOVE: [u8; 32] = [0xe1; 32];
const LATER: [u8; 32] = [0xe2; 32];
/// Slots of a nullifier epoch.
const EPOCH: u64 = 2;
const USD: u64 = 7_777;
const FEE: u64 = 5_000;
const START: Pool = Pool { lamports: 40_000_000, tokens: 90_000_000, fees: 0, withheld: 0 };

fn pool_key() -> PoolKey {
    PoolKey { terms: Terms { fee: Rate { parts: 30, cap: LIMIT }, transfer: Rate { parts: 0, cap: 0 } }, asset: USD }
}

fn owner(i: u8) -> SigningKey {
    SigningKey::from_bytes(&[i + 1; 32])
}

fn address(i: u8) -> [u8; 32] {
    owner(i).verifying_key().to_bytes()
}

/// A leg whose proof is a claim.
fn claimed(key: Root, commitment: Root, [lamports, amount]: [i64; 2]) -> StepLeg {
    StepLeg { key, commitment, moves: Moves { lamports, asset: USD, amount }, auth: Auth::Claimed }
}

/// The leg of a signature key's account, with its signature.
fn signed(b: &Batch, i: u8, tx: &Root, moved: [i64; 2]) -> (StepLeg, Proof) {
    let key = key_of(&address(i));
    let com = step::narrow(&b.ledger().get(&key).unwrap().as_vk().unwrap().commitment).unwrap();
    let leg = claimed(key, com, moved);
    let m = b.leg_digest(tx, &key, &com, &leg.moves).unwrap();
    (leg, Proof::Signed { desc: VkDesc::Signer(address(i)), signature: owner(i).sign(&step::wide(&m)).to_bytes() })
}

/// Eight owners: the first five give lamports, the others tokens. A ninth trades with the pool in the open.
const LAMPORTS: [u64; 5] = [3_000_000, 1_250_000, 40_000, 700_001, 2_000_000];
const TOKENS: [u64; 3] = [1_500_000, 2_222_222, 9_999];
const PUBLIC: u8 = 8;

struct Settled {
    w: World,
    of: StepChain,
    before: Ledger,
    after: Ledger,
    batch: BatchZk,
    bundle: ClaimBundle,
    deposits: Vec<Deposit>,
    exits: Vec<panzk_zkvm::solana_squared::evidence::Exit>,
    /// Which claim is the swap's, and which the spend of an older note's.
    swap: usize,
    late: usize,
    clearing: Clearing,
    offers: Vec<Offer>,
    notes: Shielded,
}

fn settle() -> Settled {
    let of = StepChain { id: solana_key(&[0xc0; 32]), profile: E80, solana: None, floors: None };
    let mut w = World::default();
    w.add_step(of);
    let inst = of.instance();
    let key = ShieldedKey { asset: USD, pool: solana_key(&POOL), slack: [1 << 12; 2], floor: 100_000, epoch_slots: EPOCH, out: WayOut::by(VERIFIER, 1) };
    let mut notes = Shielded::new(key, inst, key_of(&NOTES), 0);
    let account = |vk: Root, commitment: Root, tokens: u64| {
        let port = vec![(NATIVE, 0), (USD, tokens as i128)];
        Account::Vk(VkAccount { vk: step::wide(&vk), floor: None, commitment: step::wide(&commitment), port, nonce: 0 })
    };
    let mut accounts: Vec<_> =
        (0..9).map(|i| (key_of(&address(i)), account(claims::vk_of(&VkDesc::Signer(address(i))), [i as u64, 1, 0, 0], 5_000_000))).collect();
    accounts.push((key_of(&POOL), account(claims::vk_of(&VkDesc::FissionedPool(pool_key())), START.commitment(), START.tokens)));
    accounts.push((key_of(&NOTES), account(claims::vk_of(&VkDesc::Shielded(key)), notes.commitment(), 0)));
    let before = Ledger::genesis(accounts, &[]).unwrap();
    let mut b = Batch::new(inst, &before);
    let mut deposits = Vec::new();
    for (to, n) in (0..9).map(|i| (address(i), 4_000_000)).chain([(POOL, START.lamports)]) {
        b.deposit(key_of(&to), n).unwrap();
        deposits.push(Deposit::value(n, solana_key(&to)));
    }
    let mut proofs = Vec::new();

    // 1. Each owner pays one note in, to a fresh address of its own wallet, and finds it among the records by scanning.
    let sks: Vec<[u8; 32]> = (0..8u8).map(|i| [0x40 + i; 32]).collect();
    let wallets: Vec<Wallet> = (0..8u8).map(|i| Wallet::from_seed(&[0x90 + i; 32], &pool5_pk_prf(&sks[i as usize]))).collect();
    let mut records = Vec::new();
    for (i, w) in wallets.iter().enumerate() {
        let addr = w.address(&w.index(&[i as u8; 8]));
        assert_eq!(addr.0.len(), 1_584);
        let (asset, n) = if i < 5 { (NATIVE, LAMPORTS[i]) } else { (USD, TOKENS[i - 5]) };
        records.push(amm::pay_to(&addr, asset, n, &[0xa0 + i as u8; 32]).unwrap());
    }
    // A payment to somebody else among them.
    let stranger = Wallet::from_seed(&[0xee; 32], &pool5_pk_prf(&[0xef; 32]));
    records.push(amm::pay_to(&stranger.address(&stranger.index(&[0; 8])), NATIVE, 5, &[0xab; 32]).unwrap());
    let (paid_in, records): (Vec<DrgPool5Note>, Vec<_>) = records.into_iter().unzip();
    let t = Instant::now();
    let owned: Vec<Owned> = (0..8)
        .map(|i| {
            let found = amm::receive(&wallets[i], &sks[i], &records);
            assert_eq!(found.len(), 1, "owner {i} finds its one note");
            assert_eq!((found[0].0, found[0].1.note), (i, paid_in[i]));
            found[0].1
        })
        .collect();
    println!("8 owners scanned {} records of {} bytes each in {:?}", records.len(), records[0].kem.len() + 40 + 32, t.elapsed());
    let made: Vec<DrgPool5Note> = owned.iter().map(|o| o.note).collect();
    let salt = amm::shield_salt(&made, 1);
    let keys: Vec<Root> = (0..8).map(|i| key_of(&address(i))).chain([key_of(&NOTES)]).collect();
    let tx = tx_of(&salt, &[], keys.iter().copied());
    let m = notes.shield(made, 1, Opening { exits: vec![], keys }, b.ledger().slot).unwrap();
    let mut legs = Vec::new();
    for (i, o) in owned.iter().enumerate() {
        let n = -(o.note.amount as i64);
        let (leg, p) = signed(&b, i as u8, &tx, if i < 5 { [n, 0] } else { [0, n] });
        legs.push(leg);
        proofs.push(p);
    }
    legs.push(claimed(key_of(&NOTES), m.after.commitment(), m.moved));
    proofs.push(Proof::Shielded(Box::new(m.leg)));
    b.transaction(&Transaction { salt, legs, ..Transaction::default() }).unwrap();
    notes = m.after;

    // 2. Each proves an intent with its own key, to be paid at another address of its wallet. The rest is the clearer's, who has
    // the offers alone.
    let payee = |i: usize| wallets[i].index(&[0x80 + i as u8; 8]);
    let t = Instant::now();
    let intents: Vec<Intent> = owned
        .iter()
        .enumerate()
        .map(|(i, o)| {
            // One keeps change; the limits are a little under the pool's price.
            let amount = if i == 0 { o.note.amount - 1_000_000 } else { o.note.amount };
            let sell = i >= 5;
            let least = if sell { amount / 4 } else { amount };
            let owner = wallets[i].address(&payee(i)).owner_root();
            let offer = Offer { sell, amount, least, owner, salt_in: [i as u8 + 21; 24], salt_out: [i as u8 + 41; 24] };
            notes.intend(o, offer, [i as u8 + 61; 24], 10, E80, [i as u8; 32]).unwrap()
        })
        .collect();
    println!("8 intents proved by their owners: {:?} each", t.elapsed() / 8);
    let offers: Vec<Offer> = intents.iter().map(|x| x.offer).collect();
    let clearing = amm::clear(&key, &pool_key(), &START, &offers, FEE).unwrap();
    let gross: u64 = offers.iter().filter(|o| !o.sell).map(|o| o.amount).sum();
    println!("{gross} lamports and {} tokens offered; the pool takes {:?} for {}", offers.iter().filter(|o| o.sell).map(|o| o.amount).sum::<u64>(),
        clearing.ask, clearing.paid);

    // The pool takes the net order, and then a public one.
    let public = Ask { sell: true, amount: 60_000, least: 1 };
    let (o, leg) = fission::prove(&pool_key(), &START, &[clearing.ask, public], E80, [5; 32]).unwrap();
    assert_eq!(o.paid[0], clearing.paid);
    let order = Order { pool: solana_key(&POOL), asset: USD, ask: public, fee: FEE, until: 10 };
    let salt = [2, 0, 0, 0];
    let keys = [NOTES, address(PUBLIC), POOL].map(|a| key_of(&a));
    let tx = tx_of(&salt, &[], keys.into_iter());
    let (com, moved) = notes.swapped(&intents, &clearing, b.ledger().slot).unwrap();
    let st = notes.statement(b.ledger(), &tx, &com, moved).unwrap();
    let t = Instant::now();
    let m = notes.swap(&st, intents, &clearing, E80, [9; 32]).unwrap();
    println!("the clearing proved in {:?}; proof bytes {:?}", t.elapsed(), amm::proof_bytes(&m.leg.op));
    assert_eq!((m.after.commitment(), m.moved), (com, moved));
    let swap = proofs.len();
    proofs.push(Proof::Shielded(Box::new(m.leg)));
    let who = key_of(&address(PUBLIC));
    let signature = owner(PUBLIC).sign(&order.signed_digest(&inst, &who, 0)).to_bytes();
    proofs.push(Proof::Filled(Box::new(Filled { signer: address(PUBLIC), order, signature, paid: o.paid[1] })));
    proofs.push(Proof::FissionedPool(Box::new(leg)));
    let legs = vec![
        claimed(keys[0], com, moved),
        claimed(who, [PUBLIC as u64, 1, 0, 0], order.moves(o.paid[1]).unwrap()),
        claimed(keys[2], o.after.commitment(), o.gained),
    ];
    b.transaction(&Transaction { salt, legs, fee: 2 * FEE, ..Transaction::default() }).unwrap();
    notes = m.after;

    // 3. A seller spends what it was paid, to an address above.
    let i = 6;
    let paid = Owned { note: offers[i].payout(USD, clearing.paid_to(i).unwrap()), key: sks[i], guard: wallets[i].guardian_root(&payee(i)) };
    let (to, n, salt) = (key_of(&ABOVE), 100_000, [3, 0, 0, 0]);
    let m = notes.exit(&paid, to, n, FEE, salt, [99; 24], b.ledger().slot, E80, [11; 32]).unwrap();
    let t = Transaction { salt, legs: vec![claimed(key_of(&NOTES), m.after.commitment(), m.moved)], exits: vec![Crossing::value(to, n)], fee: FEE, writes: vec![] };
    b.transaction(&t).unwrap();
    proofs.push(Proof::Shielded(Box::new(m.leg)));
    notes = m.after;

    // 4. Epochs pass, and the window of active epochs moves on from the one everything above was spent in. Owner 0 spends its
    // change, born in epoch 0, from epoch 3: each nullifier by at most 2 m openings against closed blocks, for 3 < 2^m.
    while key.epoch(b.ledger().slot) < 3 {
        b.tick();
    }
    let change = Owned { note: DrgPool5Note::standard(amm::note_asset(NATIVE), 1_000_000, owned[0].note.owner_root, [61; 24]), ..owned[0] };
    let (later, n2, salt) = (key_of(&LATER), 400_000, [4, 0, 0, 0]);
    let m = notes.exit(&change, later, n2, FEE, salt, [98; 24], b.ledger().slot, E80, [12; 32]).unwrap();
    for r in &m.leg.routed {
        assert_eq!((r.tx.born, r.tx.horizon), (0, 3));
        assert!(r.tx.openings.len() <= 2 * 2);
    }
    println!(
        "a note born 3 epochs earlier: {} openings for each nullifier; {} bytes of history and insertions for the leg's 2",
        m.leg.routed[0].tx.openings.len(),
        m.leg.routed.iter().map(amm::Routed::witness_bytes).sum::<usize>()
    );
    let t = Transaction { salt, legs: vec![claimed(key_of(&NOTES), m.after.commitment(), m.moved)], exits: vec![Crossing::value(later, n2)], fee: FEE, writes: vec![] };
    b.transaction(&t).unwrap();
    let late = proofs.len();
    proofs.push(Proof::Shielded(Box::new(m.leg)));
    notes = m.after;
    let fp = notes.nullifiers().footprint();
    assert_eq!((notes.nullifiers().epoch(), fp.closed_roots, fp.active_values), (3, 3 + 1 + 0, 2));
    println!("the account's nullifier state: {fp:?}, {} bytes", fp.bytes());
    // The seller's note again: its nullifier is in a closed block, and nobody has an opening that says otherwise.
    let Err(again) = notes.exit(&paid, to, 1, FEE, [5, 0, 0, 0], [97; 24], b.ledger().slot, E80, [13; 32]) else {
        panic!("a second spend of the seller's note")
    };
    assert!(again.contains("a note spent before"), "{again}");

    let t = Instant::now();
    let (batch, after) = b.prove(E80, [6; 32]).unwrap();
    println!("the batch of {} actions proved in {:?}, {} bytes", batch.acts, t.elapsed(), batch.proof.byte_len());
    let exits = vec![
        panzk_zkvm::solana_squared::evidence::Exit::pay(ABOVE, n),
        panzk_zkvm::solana_squared::evidence::Exit::pay(LATER, n2),
    ];
    Settled { w, of, before, after, batch, bundle: ClaimBundle { proofs, pq: None }, deposits, exits, swap, late, clearing, offers, notes }
}

impl Settled {
    fn check(&self, bundle: &ClaimBundle) -> Result<(), String> {
        self.of.verify(&self.w, &self.before.commitment(), &self.after.commitment(), &self.deposits, &self.exits, &self.batch, bundle)
    }

    #[track_caller]
    fn refused_leg(&self, at: usize, why: &str, f: impl FnOnce(&mut ShieldedLeg)) {
        let mut b = self.bundle.clone();
        let Proof::Shielded(p) = &mut b.proofs[at] else { panic!("the shielded account's leg") };
        f(p);
        let e = self.check(&b).unwrap_err();
        assert!(e.contains(why), "{why}: {e}");
    }

    #[track_caller]
    fn refused(&self, why: &str, f: impl FnOnce(&mut Swap)) {
        self.refused_leg(self.swap, why, |p| {
            let Op::Swap(s) = &mut p.op else { panic!("a swap") };
            f(s)
        })
    }
}

#[test]
fn many_owners_swap_shielded_notes_with_a_public_pool_by_one_order() {
    let s = settle();
    let t = Instant::now();
    s.check(&s.bundle).unwrap();
    println!("the batch and its {} claims checked in {:?}", s.batch.claims.len(), t.elapsed());

    // The pool saw less than was offered: what went both ways met inside.
    let offered: u64 = s.offers.iter().filter(|o| !o.sell).map(|o| o.amount).sum();
    assert!(s.clearing.ask.amount < offered && !s.clearing.ask.sell);
    // Everyone is paid at one price, whoever comes first, and the pool's fee is of the net order alone. (In the open, in turn, those who
    // sell after others bought are paid more than here, and those who buy last less.)
    let asks: Vec<Ask> = s.offers.iter().map(|o| Ask { sell: o.sell, amount: o.amount, least: 1 }).collect();
    let (open, in_turn) = fission::replay(&pool_key(), &START, &asks).unwrap();
    let (netted, _) = fission::replay(&pool_key(), &START, &[s.clearing.ask]).unwrap();
    assert!(s.clearing.passed.is_empty() && s.clearing.left == 0);
    let paid: Vec<u64> = (0..8).map(|i| s.clearing.paid_to(i).unwrap()).collect();
    for ((o, paid), in_turn) in s.offers.iter().zip(&paid).zip(in_turn) {
        println!("{:>9} {} paid {paid:>9}; in the open, in turn {in_turn:>9}", o.amount, if o.sell { "tokens  " } else { "lamports" });
        assert!(*paid >= o.least);
    }
    println!("the pool's fees: {} lamports netted, {} in the open", netted.fees, open.fees);
    assert!(netted.fees < open.fees);
    // The port has the notes and what rounding left.
    let v = s.after.get(&key_of(&NOTES)).unwrap().as_vk().unwrap();
    assert_eq!(v.commitment, step::wide(&s.notes.commitment()));
    let (paid_l, paid_t) = s.offers.iter().zip(&paid).fold((0, 0), |(l, t), (o, p)| if o.sell { (l + p, t) } else { (l, t + p) });
    let live = [1_000_000 + paid_l - 100_000 - FEE - 400_000 - FEE, paid_t];
    assert_eq!(v.port, vec![(NATIVE, (live[0] + s.clearing.rest[0]) as i128), (USD, (live[1] + s.clearing.rest[1]) as i128)]);

    // Other payouts, pool prices, fees or terms than the proofs have.
    s.refused("the clearing", |x| x.payouts.swap(0, 1));
    s.refused("the clearing", |x| x.payouts[2] = s.offers[2].payout(USD, paid[2] - 1).commitment());
    s.refused("the clearing", |x| x.payouts[2] = s.offers[2].payout(USD, paid[2] + 1).commitment());
    s.refused("the clearing", |x| x.paid -= 1);
    s.refused("the clearing", |x| x.fee += 1);
    s.refused("a spend", |x| x.until[3] += 1);
    // Another rate that the account's trade allows, and one it does not.
    s.refused("the clearing", |x| x.rate[1] -= 1);
    s.refused("not the account's own trade's", |x| x.rate[1] = x.rate[1] / 100 * 99);
    // The note that comes back, and an intent that nobody proved to be out of reach.
    s.refused("the clearing", |x| x.back[0] ^= 1);
    s.refused("the clearing", |x| x.passed.push(x.intents[3].made[0]));
    s.refused("a spend", |x| x.intents[3].nullifiers[0][0] ^= 1);
    s.refused("a spend", |x| x.intents[3].made[1][0] ^= 1);
    s.refused("a root the account does not keep", |x| x.intents[3].anchor[0] ^= 1);
    s.refused("a payout and a last slot for each", |x| x.payouts.truncate(7));
    // One note in two intents, and a net order the pool's proof does not have.
    s.refused("the clearing", |x| x.intents[4] = x.intents[3].clone());
    s.refused("the orders of a pool's proof", |x| x.ask.least -= 1);

    // The older note's spend with another birth epoch than the account's (a later one would skip the block of an earlier spend),
    // without one nullifier's history, with the histories swapped, with an opening, a closed root or an insertion changed.
    s.refused_leg(s.late, "a birth epoch other than the account's", |p| p.routed[0].tx.born = 1);
    s.refused_leg(s.late, "without its history", |p| drop(p.routed.pop()));
    s.refused_leg(s.late, "a history of another nullifier", |p| p.routed.swap(0, 1));
    s.refused_leg(s.late, "a note spent before, or its history", |p| p.routed[0].tx.openings[0].leaf.hi = p.routed[0].tx.openings[0].leaf.lo);
    s.refused_leg(s.late, "a note spent before, or its history", |p| p.routed[1].tx.roots[0][7] ^= 1);
    s.refused_leg(s.late, "a nullifier's insertion", |p| p.routed[0].inserts[3].post_root[0] ^= 1);
    // A state before the leg that is not the account's.
    s.refused_leg(s.late, "not the shielded account's state", |p| p.before.anchors[0][0] ^= 1);
}

/// The limits an owner sets decide whether it takes part, and the batch goes on without those it does not reach.
#[test]
fn a_batch_fills_whom_its_price_reaches() {
    let key = ShieldedKey { asset: USD, pool: solana_key(&POOL), slack: [1 << 12; 2], floor: 100_000, epoch_slots: EPOCH, out: WayOut::by(VERIFIER, 1) };
    let offer = |sell, amount, least| Offer { sell, amount, least, owner: [1; 32], salt_in: [2; 24], salt_out: [3; 24] };
    let clear = |l: &[Offer]| amm::clear(&key, &pool_key(), &START, l, FEE);
    // The wallet has no circuit: it names the account's key by the digests it was built with.
    assert_eq!(key.digest(), key.digest_of(panzk_zkvm::solana_squared::shielded_note::CIRCUITS.each_ref()));
    // 90 tokens for 40 lamports, less the fee. The second asks for more than twice that.
    let c = clear(&[offer(false, 1_000_000, 1), offer(false, 1_000_000, 5_000_000)]).unwrap();
    assert_eq!((c.passed.clone(), c.fills.len(), c.left), (vec![1], 1, 0), "{c:?}");
    // Most of the tokens the buyer gets are the seller's.
    let c = clear(&[offer(false, 1_000_000, 2_000_000), offer(true, 1_000_000, 1)]).unwrap();
    assert!(!c.ask.sell && c.ask.amount < 600_000 && c.paid_to(0).unwrap() > 1_000_000 + c.paid / 2, "{c:?}");
    let c = clear(&[offer(false, 100_000, 1), offer(true, 3_000_000, 1)]).unwrap();
    assert!(c.ask.sell && c.ask.amount < 3_000_000, "{c:?}");
    // Two sides that nearly meet trade with each other, inside the pool's spread, beside the least order: each is paid better than by the pool.
    let deep = Pool { lamports: 400_000_000_000, tokens: 90_000_000_000, fees: 0, withheld: 0 };
    let alone = |sell, amount| fission::replay(&pool_key(), &deep, &[Ask { sell, amount, least: 1 }]).unwrap().1[0];
    let meet = [offer(false, 1_000_000_000, 1), offer(true, 225_000_000, 1)];
    let c = amm::clear(&ShieldedKey { floor: 200_000, ..key }, &pool_key(), &deep, &meet, FEE).unwrap();
    assert!(c.passed.is_empty() && c.left == 0 && c.ask.amount <= 1_000_000, "{c:?}");
    assert!(c.paid_to(0).unwrap() > alone(false, 1_000_000_000) && c.paid_to(1).unwrap() > alone(true, 225_000_000), "{c:?}");
    // One that is large enough to move the price to its own limit is filled up to there.
    let c = clear(&[offer(false, 10_000_000, 20_000_000)]).unwrap();
    assert!(c.left > 0 && c.fills[0].take + c.left == 10_000_000, "{c:?}");
    assert!(c.fills[0].paid >= 2 * c.fills[0].take && c.fills[0].paid < 2 * c.fills[0].take + 1_000, "{c:?}");
    // Nobody the price reaches, nobody at all, and more than the pool can serve.
    assert_eq!(clear(&[offer(false, 1_000_000, 5_000_000)]), None);
    assert_eq!(clear(&[]), None);
    assert_eq!(clear(&[offer(false, 100, 1)]), None);
}

/// Whatever is offered, a clearing is what the circuit asks (Lean `ClearOk`) and what follows of it: at the rate it says who is filled and who
/// is not, no two that are left would trade, and nothing is made. And there nearly always is one when somebody's limit is met.
#[test]
fn a_clearing_leaves_no_trade_undone() {
    let near = u128::from(panzk_zkvm::solana_squared::shielded_note::NEAR);
    let (mut seed, mut cleared, mut partly, mut inside, mut none) = (7u64, 0, 0, 0, 0);
    let mut next = |below: u64| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed % below
    };
    let key = ShieldedKey { asset: USD, pool: solana_key(&POOL), slack: [1 << 12; 2], floor: 200_000, epoch_slots: EPOCH, out: WayOut::by(VERIFIER, 1) };
    let pool = Pool { lamports: 400_000_000_000, tokens: 90_000_000_000, fees: 0, withheld: 0 };
    for round in 0..300 {
        let n = 1 + next(16);
        let offers: Vec<Offer> = (0..n)
            .map(|_| {
                let sell = next(2) == 1;
                let lamports = 10_000_000 + next(if round % 3 == 0 { 40_000_000_000 } else { 2_000_000_000 });
                // Limits from 4 % worse than the pool's price to 4 % better.
                let limit = 960 + next(if round % 2 == 0 { 40 } else { 80 });
                let tokens = lamports / 40 * 9;
                let (amount, fair) = if sell { (tokens, lamports) } else { (lamports, tokens) };
                Offer { sell, amount, least: fair / 1_000 * limit, owner: [1; 32], salt_in: [2; 24], salt_out: [3; 24] }
            })
            .collect();
        let Some(c) = amm::clear(&key, &pool_key(), &pool, &offers, FEE) else {
            // Nobody asks less than the pool pays for a small order, or the two would meet.
            let price = |sell, amount: u64| fission::replay(&pool_key(), &pool, &[Ask { sell, amount, least: 1 }]).unwrap().1[0];
            let small = |o: &Offer| u128::from(price(o.sell, 10_000_000)) * u128::from(o.amount) / 10_000_000 > u128::from(o.least) * 1_002 / 1_000 + near;
            none += offers.iter().any(|o| small(o)) as u32;
            continue;
        };
        cleared += 1;
        partly += (c.left != 0) as u32;
        inside += (c.rate[0] * 1 != c.rate[2] || c.rate[1] != c.rate[3]) as u32;
        let worth = |o: &Offer, n: u64| u128::from(o.pays(&c.rate, n).unwrap());
        let mut rest = [0i128; 2];
        let mut left: Vec<&Offer> = c.passed.iter().map(|i| &offers[*i]).collect();
        for (k, f) in c.fills.iter().enumerate() {
            let o = &offers[f.at];
            assert_eq!(u128::from(f.paid), worth(o, f.take));
            assert!(worth(o, o.amount) >= u128::from(o.least), "a limit");
            assert!(k == 0 || f.take == o.amount, "all of it, past the first");
            rest[o.sell as usize] += i128::from(f.take);
            rest[!o.sell as usize] -= i128::from(f.paid);
            if f.take < o.amount {
                assert_eq!(c.left, o.amount - f.take);
                left.push(o);
            }
        }
        for o in &left {
            assert!(worth(o, o.amount) <= u128::from(o.least) + near, "passed over: {o:?} {c:?}");
        }
        for (a, b) in left.iter().flat_map(|a| left.iter().map(move |b| (a, b))).filter(|(a, b)| !a.sell && b.sell) {
            let [p, q, r, s] = c.rate.map(u128::from);
            // To a part in 2^30: the products are of six words.
            let ratio = (a.amount as f64 * b.amount as f64) / ((u128::from(a.least) + near + 1) as f64 * (u128::from(b.least) + near + 1) as f64);
            assert!(ratio < (p * s) as f64 / (q * r) as f64 * (1.0 + 1e-9), "two that would trade: {a:?} {b:?}");
        }
        let (into, out) = if c.ask.sell { (1, 0) } else { (0, 1) };
        rest[into] -= i128::from(c.ask.amount);
        rest[out] += i128::from(c.paid);
        rest[0] -= i128::from(FEE);
        assert_eq!(rest, c.rest.map(i128::from));
        assert!(rest.iter().all(|r| (0..=4096).contains(r)));
    }
    println!("{cleared} batches cleared, {partly} with one in part, {inside} inside the spread; {none} that should have");
    assert!(cleared > 200 && partly > 20 && none <= 3, "{cleared} {partly} {none}");
}

// --- A private child ledger ---

const CHILD: [u8; 32] = [0xd3; 32];

/// A vault in sBPF v3. Its data: lamports, units, asset, withdrawals so far, and the address that may withdraw. Its instruction: the caller's
/// address, then `0` to pay an amount in, or `1` to take one out, of which a hundredth stays.
fn vault_program() -> App {
    use insn::*;
    let v = SbpfVersion::V3;
    // The instruction's data begins 10,416 bytes into the input: a header, 64 bytes of data and the room to grow.
    let (caller, op, amount) = (10_416i16, 10_448i16, 10_456i16);
    let refuse = 40;
    let mut code = vec![
        mov64_reg(6, 1),
        ldxdw(v, 2, 6, op),
        ldxdw(v, 3, 6, amount),
        ldxdw(v, 4, 6, 96),
        ldxdw(v, 9, 6, 120),
        jne_imm(2, 0, 5),
        add64_reg(4, 3),
        jlt_reg(4, 3, refuse - 8),
        stxdw(v, 6, 4, 96),
        mov64_imm(0, 0),
        exit(),
    ];
    for i in 0..4 {
        let at = code.len() as i16;
        code.extend([ldxdw(v, 7, 6, caller + 8 * i), ldxdw(v, 8, 6, 128 + 8 * i), jne_reg(7, 8, refuse - (at + 3))]);
    }
    let at = code.len() as i16;
    code.extend([
        jgt_reg(3, 4, refuse - (at + 1)),
        mov64_reg(5, 3),
        div64_imm(v, 5, 100),
        stxdw(v, 10, 5, -8),
        ldxdw(v, 7, 10, -8),
        sub64_reg(3, 7),
        sub64_reg(4, 3),
        stxdw(v, 6, 4, 96),
        add64_imm(9, 1),
        stxdw(v, 6, 9, 120),
        mov64_imm(0, 0),
        exit(),
    ]);
    code.resize(refuse as usize, exit());
    code.extend([mov64_imm(0, 1), exit()]);
    App::new(code)
}

struct Nested {
    w: World,
    of: StepChain,
    before: Ledger,
    after: Ledger,
    batch: BatchZk,
    bundle: ClaimBundle,
    deposits: Vec<Deposit>,
    /// Which claims are the private child's.
    legs: [usize; 2],
    /// Words of the child that its parent must not find in a leg.
    hidden: Vec<u64>,
    buy: Buy,
    paid: u64,
}

fn nested() -> Nested {
    let of = StepChain { id: solana_key(&[0xc0; 32]), profile: E80, solana: None, floors: None };
    let child = StepChain { id: of.child_id(&solana_key(&CHILD)), profile: E80, solana: None, floors: None };
    let mut w = World::default();
    w.add_step(of);
    w.add_step(child);
    let chain = child.code(&w).unwrap();
    let (inst, inner) = (of.instance(), child.instance());

    // The child: a user under one-time keys, and a vault of the private program that the user may withdraw from.
    let app = vault_program();
    let (keys, user, vault): (_, Root, Root) = (Keys::new([77; 32]), [0xa11ce, 0x5a17, 7, 8], [0x7a017, 0x5a18, 9, 10]);
    let data: Data = [0, 0, 0, 0, user[0], user[1], user[2], user[3]];
    let genesis = vec![(user, step::account(&keys.vk(), &[0x5ec, 1, 2, 3])), (vault, private_l3::account(&app, &data))];
    let l3 = Ledger::genesis(genesis, &[]).unwrap();

    // The parent: the pool, the shielded notes, the child, and somebody who pays into the child.
    let key = ShieldedKey { asset: USD, pool: solana_key(&POOL), slack: [1 << 12; 2], floor: 100_000, epoch_slots: EPOCH, out: WayOut::by(VERIFIER, 1) };
    let mut notes = Shielded::new(key, inst, key_of(&NOTES), 0);
    let account = |vk: Root, commitment: Root, tokens: u64| {
        let port = vec![(NATIVE, 0), (USD, tokens as i128)];
        Account::Vk(VkAccount { vk: step::wide(&vk), floor: None, commitment: step::wide(&commitment), port, nonce: 0 })
    };
    let before = Ledger::genesis(
        vec![
            (key_of(&address(0)), account(claims::vk_of(&VkDesc::Signer(address(0))), [1; 4], 0)),
            (key_of(&POOL), account(claims::vk_of(&VkDesc::FissionedPool(pool_key())), START.commitment(), START.tokens)),
            (key_of(&NOTES), account(claims::vk_of(&VkDesc::Shielded(key)), notes.commitment(), 0)),
            (key_of(&CHILD), account(claims::vk_of(&VkDesc::PrivateStep(chain)), l3.root(), 0)),
        ],
        &[],
    )
    .unwrap();
    let mut b = Batch::new(inst, &before);
    let mut deposits = Vec::new();
    for (to, n) in [(address(0), 5_000_000), (POOL, START.lamports)] {
        b.deposit(key_of(&to), n).unwrap();
        deposits.push(Deposit::value(n, solana_key(&to)));
    }
    let mut proofs = Vec::new();

    // 1. A payment into the child, for the user.
    let paid_in = vec![Crossing { data: carried(&user, &ZERO), ..Crossing::value(user, 2_000_000) }];
    let mut c = Batch::new(inner, &l3);
    c.deposit(user, 2_000_000).unwrap();
    c.tick();
    let salt = private_l3::settle_salt(&paid_in, 1);
    let keys_ = vec![key_of(&address(0)), key_of(&CHILD)];
    let tx = tx_of(&salt, &[], keys_.iter().copied());
    let (leg, l3) = private_l3::prove(&child, c, &[], paid_in, vec![], 1, Opening { exits: vec![], keys: keys_ }, [21; 32]).unwrap();
    let (from, p) = signed(&b, 0, &tx, [-2_000_000, 0]);
    proofs.push(p);
    let mut legs = vec![proofs.len()];
    proofs.push(Proof::PrivateStep(Box::new(leg)));
    b.transaction(&Transaction { salt, legs: vec![from, claimed(key_of(&CHILD), l3.root(), [2_000_000, 0])], ..Transaction::default() }).unwrap();

    // 2. Inside, the user pays into the vault and takes some out, and sends lamports to the public pool for tokens in a shielded note.
    let owner = amm::owner_of(&[0x71; 32], &[0; 32]);
    let buy = Buy { pool: solana_key(&POOL), asset: USD, lamports: 600_000, least: 1_300_000, fee: FEE, until: 10, owner, salt: [0x33; 24], shielded: key_of(&NOTES) };
    let mut c = Batch::new(inner, &l3);
    let mut called = Vec::new();
    let mut data = data;
    let exit = Pays::Order(buy).exit().unwrap();
    // (what the vault is asked, exits): the user's leg moves the rest.
    for (n, (args, exits)) in [([0, 1_234_567], vec![]), ([1, 1_000_000], vec![exit])].into_iter().enumerate() {
        let call = app.call(vault, user, args, &data).unwrap();
        let salt: Root = std::array::from_fn(|i| 0x9e37_79b9_7f4a_7c15u64.wrapping_mul(4 * n as u64 + i as u64 + 1));
        let tx = tx_of(&salt, &exits, [user, vault].into_iter());
        let out: i64 = exits.iter().map(|e| e.n as i64).sum();
        let moves = Moves::lamports(-call.moves().lamports - out);
        let com = [n as u64, 0x5ec, 1, 1];
        let m = c.leg_digest(&tx, &user, &com, &moves).unwrap();
        let nonce = c.ledger().get(&user).unwrap().as_vk().unwrap().nonce;
        let mine = StepLeg { key: user, commitment: com, moves, auth: Auth::Signed(keys.sign(nonce, &m).unwrap()) };
        let theirs = StepLeg { key: vault, commitment: private_l3::commit(&call.after), moves: call.moves(), auth: Auth::Claimed };
        c.transaction(&Transaction { salt, legs: vec![mine, theirs], exits: exits.clone(), ..Transaction::default() }).unwrap();
        data = call.after;
        called.push(Called { call, salt, exits });
    }
    // 1% of what was taken stayed.
    assert_eq!((data[0], data[3]), (1_234_567 - 990_000, 1));
    let salt = private_l3::settle_salt(&[], 2);
    let keys_ = [CHILD, NOTES, POOL].map(|a| key_of(&a));
    let t = Instant::now();
    let (leg, l3_after) =
        private_l3::prove(&child, c, &called, vec![], vec![Pays::Order(buy)], 2, Opening { exits: vec![], keys: keys_.to_vec() }, [22; 32]).unwrap();
    println!("the private child's batch of 2 calls proved in {:?}; bytes of batch, runs, links: {:?}", t.elapsed(), leg.proof_bytes());
    println!("its runs took {:?} steps", leg.calls.iter().map(|c| c.run.fuel_limit - c.run.fuel_out).collect::<Vec<_>>());
    let (o, pool) = fission::prove(&pool_key(), &START, &[buy.ask()], E80, [5; 32]).unwrap();
    let paid = o.paid[0];
    let m = notes.bought(vec![(buy, paid)], b.ledger().slot).unwrap();
    legs.push(proofs.len());
    proofs.extend([Proof::PrivateStep(Box::new(leg)), Proof::Shielded(Box::new(m.leg)), Proof::FissionedPool(Box::new(pool))]);
    let of_legs = vec![
        claimed(keys_[0], l3_after.root(), [-(buy.spends().unwrap() as i64), 0]),
        claimed(keys_[1], m.after.commitment(), m.moved),
        claimed(keys_[2], o.after.commitment(), o.gained),
    ];
    b.transaction(&Transaction { salt, legs: of_legs, fee: FEE, ..Transaction::default() }).unwrap();
    notes = m.after;
    assert_eq!(notes.notes(), 1);

    let hidden = [&user[..2], &vault[..2], &app.vk(), &keys.vk(), &[1_234_567, 990_000, data[0]], &private_l3::commit(&data)].concat();
    let (batch, after) = b.prove(E80, [6; 32]).unwrap();
    Nested { w, of, before, after, batch, bundle: ClaimBundle { proofs, pq: None }, deposits, legs: [legs[0], legs[1]], hidden, buy, paid }
}

impl Nested {
    fn check(&self, bundle: &ClaimBundle) -> Result<(), String> {
        self.of.verify(&self.w, &self.before.commitment(), &self.after.commitment(), &self.deposits, &[], &self.batch, bundle)
    }

    fn leg<'a>(&self, b: &'a mut ClaimBundle, i: usize) -> &'a mut PrivateLeg {
        let Proof::PrivateStep(p) = &mut b.proofs[self.legs[i]] else { panic!("the child's leg") };
        p
    }

    #[track_caller]
    fn refused(&self, why: &str, f: impl FnOnce(&mut PrivateLeg)) {
        let mut b = self.bundle.clone();
        f(self.leg(&mut b, 1));
        let e = self.check(&b).unwrap_err();
        assert!(e.contains(why), "{why}: {e}");
    }
}

#[test]
fn a_private_child_runs_sbpf_and_buys_from_the_public_pool() {
    let s = nested();
    let t = Instant::now();
    s.check(&s.bundle).unwrap();
    println!("the parent's batch and its claims checked in {:?}", t.elapsed());

    // The parent holds for the child what came in less what it paid, and the notes' account what was bought.
    let port = |a: &[u8; 32]| s.after.get(&key_of(a)).unwrap().as_vk().unwrap().port.clone();
    assert_eq!(port(&CHILD)[0], (NATIVE, 2_000_000 - 600_000 - FEE as i128));
    assert!(s.paid >= s.buy.least && port(&NOTES)[1] == (USD, s.paid as i128));

    // No word of the child's accounts, program or amounts is in its second leg.
    let mut b = s.bundle.clone();
    let words = s.leg(&mut b, 1).public_words();
    assert!(s.hidden.iter().all(|w| !words.contains(w)), "a hidden word");

    // Another payer or payee, another end, a claim without its run, runs out of order, a run of another call.
    s.refused("a claim of the child's batch that nothing answers", |p| drop(p.calls.pop()));
    s.refused("a claim's link", |p| p.calls.swap(0, 1));
    s.refused("a claim's link", |p| p.calls[1].run = p.calls[0].run.clone());
    s.refused("a run", |p| p.calls[0].run.root[0] ^= 1);
    s.refused("a claim's link", |p| p.calls[0].claims[0] ^= 1);
    s.refused("the child's batch", |p| p.batch.claims[0] ^= 1);
    s.refused("the child's batch", |p| p.batch.acts += 1);
    s.refused("the child's state after", |p| p.batch.post[0] ^= 1);
    s.refused("the child's batch", |p| if let Pays::Order(b) = &mut p.pays[0] { b.owner[0] ^= 1 });
    s.refused("does not move what the child's vault gained", |p| if let Pays::Order(b) = &mut p.pays[0] { b.lamports += 1 });
    s.refused("deposits the transaction does not name", |p| p.nonce += 1);
    // The notes are made for somebody else than the child's order names, or not at all.
    let mut b = s.bundle.clone();
    let Proof::Shielded(n) = &mut b.proofs[s.legs[1] + 1] else { panic!("the notes' leg") };
    n.op = Op::Bought(vec![(Buy { owner: [9; 32], ..s.buy }, s.paid)]);
    assert!(s.check(&b).is_err());
    // An order of the child delivered into another shielded account of the same pool.
    let Proof::Shielded(n) = &mut b.proofs[s.legs[1] + 1] else { panic!("the notes' leg") };
    n.op = Op::Bought(vec![(Buy { shielded: key_of(&POOL), ..s.buy }, s.paid)]);
    let e = s.check(&b).unwrap_err();
    assert!(e.contains("an order for another shielded account"), "{e}");
}

/// What the program refuses has no run, and what it does not do has no link.
#[test]
fn a_private_program_decides_what_its_account_does() {
    let app = vault_program();
    let (user, thief, vault): (Root, Root, Root) = ([1, 2, 3, 4], [1, 2, 3, 5], [6; 4]);
    let data: Data = [500, 0, 0, 0, 1, 2, 3, 4];
    let c = app.call(vault, user, [1, 200], &data).unwrap();
    assert_eq!((c.after[0], c.after[3], c.moves().lamports), (302, 1, -198));
    assert!(app.call(vault, thief, [1, 200], &data).is_err());
    assert!(app.call(vault, user, [1, 501], &data).is_err());
    assert_eq!(app.call(vault, thief, [0, 7], &data).unwrap().after[0], 507);
}
