// SPDX-License-Identifier: AGPL-3.0-or-later
use super::super::{account, sig_ok};
use super::*;
use crate::solana_squared::evidence::message_accounts;
use crate::solana_squared::step::l1::shape_is;
use dsig_solana_wire::ledger_run::SIG_CHAINS;

const NAMES: Opening = Opening { id: [0xA5; 50], chain: *b"the digest of a configuration of fifty bytes ....." };
const ALICE: Root = [101, 1, 1, 1];
const BOB: Root = [202, 2, 2, 2];

/// Alice's transfers to Bob of these lamports, each ordered on L1.
fn batch(amounts: &[u64]) -> (Batch, Vec<Order>) {
    let mut b = Batch::new(NAMES.instance(), &Ledger::genesis(vec![], &[]).unwrap());
    b.deposit(ALICE, 1_000_000).unwrap();
    let messages = amounts
        .iter()
        .enumerate()
        .map(|(i, &lamports)| {
            let t = Transfer { src: ALICE, dst: BOB, life: NAMES.life(i as u64), lamports };
            order(&mut b, &t, 10_000).unwrap();
            Order { message: t.message(), accounts: vec![] }
        })
        .collect();
    (b, messages)
}

#[test]
fn the_message_is_solanas() {
    let t = Transfer { src: ALICE, dst: BOB, life: [7; 4], lamports: 0x0102_0304_0506_0708 };
    let m = t.message();
    assert_eq!((m.len(), message_accounts(&m).unwrap().len()), (150, 3));
    assert_eq!(Transfer::read(&m), Some(t));
    for i in 0..m.len() {
        let mut other = m.clone();
        other[i] ^= 1;
        assert_ne!(Transfer::read(&other), Some(t), "byte {i}");
    }
}

/// The run says what the step's says, but for the claims, of which it has none.
#[test]
fn a_batch_leaves_no_claims() {
    let (b, messages) = batch(&[300_000, 1, 0]);
    let step = b.run().unwrap().statement;
    let c = Closed::new(b, NAMES, &messages).unwrap();
    let s = c.run().unwrap().statement;
    assert_ne!(step.outs[1..5], [0; 4]);
    assert_eq!(s.outs[1..5], [0; 4]);
    assert_eq!((s.pre_root, s.settled_root, s.outs[0], &s.outs[5..]), (step.pre_root, step.settled_root, step.outs[0], &step.outs[5..]));
    // And of no claims at all.
    let (b, _) = batch(&[]);
    assert_eq!(Closed::new(b, NAMES, &[]).unwrap().run().unwrap().statement.outs[1..5], [0; 4]);
}

/// Every word of the claims' tape counts: a changed one, a claim left out, or one twice, and the run does not end.
#[test]
fn the_program_checks_the_claims() {
    let (b, messages) = batch(&[300_000, 7]);
    let c = Closed::new(b, NAMES, &messages).unwrap();
    let runs = |tape: Vec<u64>| Closed { tape, ..c.clone() }.run().is_ok();
    assert!(runs(c.tape.clone()));
    // A lane's words: the tag, then the two keys and the lifetime, the amounts, whether the other was there, and the slot.
    for i in (0..1).chain(4..21) {
        let mut tape = c.tape.clone();
        tape[i] ^= if i == 19 { 0 } else { 1 };
        // Whether the other was there is any word but zero.
        if i == 19 {
            tape[i] = u64::from(tape[i] == 0);
        }
        assert!(!runs(tape), "word {i}");
    }
    let lane = 24;
    assert!(!runs(c.tape[lane..].to_vec()));
    assert!(!runs([&c.tape[..lane], &c.tape].concat()));
    assert!(!runs(c.tape[2 * lane..].to_vec()));
    let mut swapped = c.tape.clone();
    swapped[..2 * lane].rotate_left(lane);
    assert!(!runs(swapped));
}

/// Alice's account of the mint has 1,000 tokens for 2,039,280 lamports, Bob's has 5; then her transfers of these amounts to him, each ordered on L1.
fn token_batch(amounts: &[u64]) -> (Batch, Vec<Order>) {
    let (src, dst, mint) = ([301, 0, 0, 0], [302, 0, 0, 0], [303, 0, 0, 0]);
    let accounts = |a, b| vec![token_account(&src, &mint, &ALICE, 2_039_280, a), token_account(&dst, &mint, &BOB, 2_039_280, b)];
    let genesis = accounts(1_000, 5).iter().zip([src, dst]).map(|(a, k)| (k, empty(step_account(a).unwrap()))).collect();
    let mut b = Batch::new(NAMES.instance(), &Ledger::genesis(genesis, &[]).unwrap());
    [src, dst].into_iter().for_each(|k| b.deposit(k, 2_039_280).unwrap());
    let (mut left, mut more) = (1_000, 5);
    let orders = amounts
        .iter()
        .enumerate()
        .map(|(i, &amount)| {
            let t = TokenTransfer { payer: ALICE, src, dst, life: NAMES.life(i as u64), amount };
            order_tokens(&mut b, &t, 10_000).unwrap();
            let o = Order { message: t.message(), accounts: accounts(left, more) };
            (left, more) = (left - amount, more + amount);
            o
        })
        .collect();
    (b, orders)
}

#[test]
fn tokens_move_and_leave_no_claims() {
    let (b, orders) = token_batch(&[400, 1, 599]);
    assert_eq!((orders[0].message.len(), message_accounts(&orders[0].message).unwrap().len()), (180, 4));
    let step = b.run().unwrap().statement;
    let c = Closed::new(b, NAMES, &orders).unwrap();
    let s = c.run().unwrap().statement;
    assert_ne!(step.outs[1..5], [0; 4]);
    assert_eq!(s.outs[1..5], [0; 4]);
    assert_eq!((s.settled_root, s.outs[0], &s.outs[5..]), (step.settled_root, step.outs[0], &step.outs[5..]));
    assert!(matches!(c.ledger().get(&[302, 0, 0, 0]), Some(Account::Svm { token: Some((_, 1_005)), .. })));
    // The two kinds in one batch.
    let (mut b, mut orders) = token_batch(&[7]);
    let t = Transfer { src: ALICE, dst: BOB, life: NAMES.life(50), lamports: 3 };
    order(&mut b, &t, 10_000).unwrap();
    orders.push(Order { message: t.message(), accounts: vec![] });
    assert_eq!(Closed::new(b, NAMES, &orders).unwrap().run().unwrap().statement.outs[1..5], [0; 4]);
}

/// Every word of a token lane counts, and the program refuses what its maker's own checks would have: an account of another owner or mint, frozen, delegated, of
/// wrapped lamports, and a transfer of nothing.
#[test]
fn the_program_checks_token_accounts() {
    let (b, orders) = token_batch(&[400]);
    let c = Closed::new(b, NAMES, &orders).unwrap();
    let runs = |tape: Vec<u64>| Closed { tape, ..c.clone() }.run().is_ok();
    assert!(runs(c.tape.clone()));
    // The tag's first word; then all but the words past the slot.
    for i in (0..1).chain(4..27).chain(28..60) {
        let mut tape = c.tape.clone();
        tape[i] ^= 1 << 41;
        assert!(!runs(tape), "word {i}");
    }
    // Accounts whose digests the ledger has as they are, each of which the lane refuses.
    let (src, dst, mint) = ([301, 0, 0, 0], [302, 0, 0, 0], [303, 0, 0, 0]);
    type Bend = fn(&mut [AccountInfoSnapshot; 2]);
    let bends: [(&str, u64, Bend); 8] = [
        ("as it was", 400, |_| ()),
        ("nothing", 0, |_| ()),
        ("another owner", 400, |a| a[0].data[32] ^= 1),
        ("another mint", 400, |a| a[1].data[0] ^= 1),
        ("frozen", 400, |a| a[0].data[108] = 2),
        ("frozen, the other", 400, |a| a[1].data[108] = 2),
        ("a delegate", 400, |a| a[0].data[72] = 1),
        ("wrapped lamports", 400, |a| a[1].data[109] = 1),
    ];
    for (what, amount, bend) in bends {
        let mut accounts = [token_account(&src, &mint, &ALICE, 7, 1_000), token_account(&dst, &mint, &BOB, 7, 5)];
        bend(&mut accounts);
        // As the ledger would have it whatever it is: of the mint's asset, with the digest of the data.
        let genesis = accounts
            .iter()
            .zip([(src, 1_000), (dst, 5)])
            .map(|(a, (k, n))| {
                let mut plain = a.data.clone();
                plain[64..72].fill(0);
                let data = wide(&crate::solana_squared::step::short(&digest50(b"solana-squared.account/v1", &[&a.owner, &[0], &plain])));
                (k, Account::Svm { lamports: 0, token: Some((crate::solana_squared::step::asset_of(&mint), n)), data })
            })
            .collect();
        let mut b = Batch::new(NAMES.instance(), &Ledger::genesis(genesis, &[]).unwrap());
        [src, dst].into_iter().for_each(|k| b.deposit(k, 7).unwrap());
        let t = TokenTransfer { payer: ALICE, src, dst, life: NAMES.life(0), amount };
        order_tokens(&mut b, &t, 10_000).unwrap();
        let (own, other) = (words_of(&accounts[0].data), words_of(&accounts[1].data));
        let amounts = [amount, 10_000, 1_000, 7, 5, 7, 0, 0];
        let tape = [&[PAID, 0, 0, 0][..], &ALICE, &src, &dst, &t.life, &amounts, &own[..4], &own[9..], &other[4..8], &other[9..], &[END, 0, 0, 0]].concat();
        assert_eq!(Closed { mosaic: false, batch: b, names: NAMES, tape, far: vec![], refs: vec![], cells: vec![], to_cells: vec![], from_cells: vec![] }.run().is_ok(), what == "as it was", "{what}");
    }
}

/// A message for another instance does not run, and neither does a batch whose instance is not opened.
#[test]
fn a_message_is_for_one_instance() {
    let (b, messages) = batch(&[5]);
    let c = Closed::new(b.clone(), NAMES, &messages).unwrap();
    let flip = |mut d: Digest, at: usize| {
        d[at] ^= 1;
        d
    };
    for at in [0, 7, 48, 49] {
        for names in [Opening { id: flip(NAMES.id, at), ..NAMES }, Opening { chain: flip(NAMES.chain, at), ..NAMES }] {
            assert!(Closed::new(b.clone(), names, &messages).is_err());
            assert!(Closed { names, ..c.clone() }.run().is_err(), "byte {at}");
        }
    }
    // Every word of the message's lifetime but its number.
    let t = Transfer { src: ALICE, dst: BOB, life: [1, 2, 3, 0], lamports: 5 };
    let mut other = Batch::new(NAMES.instance(), &Ledger::genesis(vec![], &[]).unwrap());
    other.deposit(ALICE, 1_000_000).unwrap();
    order(&mut other, &t, 10_000).unwrap();
    assert!(Closed::new(other.clone(), NAMES, &[Order { message: t.message(), accounts: vec![] }]).is_err());
    let tape = [&[SENT, 0, 0, 0][..], &t.src, &t.dst, &t.life, &[5, 1_010_000, 0, 0, 0, 0, 0, 0], &[END, 0, 0, 0]].concat();
    assert!(Closed { mosaic: false, batch: other, names: NAMES, tape, far: vec![], refs: vec![], cells: vec![], to_cells: vec![], from_cells: vec![] }.run().is_err());
}

/// A step whose writes are not what the message does is one of the step book, and has no run here.
#[test]
fn a_transfer_that_makes_lamports_is_refused() {
    let t = Transfer { src: ALICE, dst: BOB, life: NAMES.life(0), lamports: 100 };
    let theft = |left: u64, more: u64, fee: u64| {
        let mut b = Batch::new(NAMES.instance(), &Ledger::genesis(vec![], &[]).unwrap());
        b.deposit(ALICE, 1_000_000).unwrap();
        let of = |n| Account::Svm { lamports: n, token: None, data: super::super::wide(&super::super::EMPTY_DATA) };
        let writes = vec![(ALICE, of(left)), (BOB, of(more))];
        b.call(ALICE, 0, ALICE, &super::super::Transaction { salt: message_salt(&t.message()), writes, fee, ..Default::default() }).unwrap();
        b.run().expect("the step book balances it and leaves the rest as a claim");
        assert!(Closed::new(b.clone(), NAMES, &[Order { message: t.message(), accounts: vec![] }]).is_err() || (left, more, fee) == (994_900, 100, FEE));
        // Its maker's own checks skipped.
        let tape = [&[SENT, 0, 0, 0][..], &t.src, &t.dst, &t.life, &[t.lamports, 1_000_000, 0, 0, 0, 0, 0, 0], &[END, 0, 0, 0]].concat();
        Closed { mosaic: false, batch: b, names: NAMES, tape, far: vec![], refs: vec![], cells: vec![], to_cells: vec![], from_cells: vec![] }.run().is_ok()
    };
    assert!(theft(994_900, 100, FEE));
    // Bob takes all of it; the operator takes a larger fee.
    assert!(!theft(0, 995_000, FEE));
    assert!(!theft(994_800, 100, FEE + 100));
}

const SEVERAL: Root = [303, 3, 3, 3];
const ONE: Root = [404, 4, 4, 4];

/// Who holds the keys of a ledger with two accounts: one under a key of three, of which two sign, and under a floor that lists the key it is to have next; and
/// one under a key of one.
struct Holders {
    members: [Keys; 3],
    one: Keys,
    next: Keys,
    list: KeyList,
}

fn holders() -> (Holders, Ledger) {
    let members = [11, 12, 13].map(|n| Keys::new([n; 32]));
    let (one, next) = (Keys::new([14; 32]), Keys::new([15; 32]));
    let list = KeyList::new(&[[9; 4], next.vk()]).unwrap();
    let vk = key_of_several(2, &members.each_ref().map(Keys::vk)).unwrap();
    let floored = Account::Vk(VkAccount { vk: wide(&vk), floor: Some(wide(&list.floor())), commitment: wide(&ZERO), port: Vec::new(), nonce: 0 });
    let ledger = Ledger::genesis(vec![(SEVERAL, floored), (ONE, account(&one.vk(), &ZERO))], &[next.vk()]).unwrap();
    (Holders { members, one, next, list }, ledger)
}

/// What the members `who` of the key of several show of `m`, each signing with its key number `nonce`.
fn several(k: &Holders, m: &Root, nonce: u64, who: [bool; 3]) -> Shown {
    let members = k.members.iter().zip(who).map(|(key, signs)| (key.vk(), signs.then(|| key.sign(nonce, m).unwrap()))).collect();
    Shown::Several { threshold: 2, members }
}

/// What the claims of [`keyed`] are of, for a test to show them otherwise: the leg's digest, and what each account's key signs of its change.
struct Said {
    leg: Root,
    agreed: Root,
    signed: Root,
}

/// A batch in which the account of several pays the other one, and both take the key `next`: a leg under the key of several, its consent and its floor, and the
/// consent of the key of one. With each claim, what shows it.
fn keyed(k: &Holders, from: &Ledger) -> (Batch, Vec<Shown>, Said) {
    let mut b = Batch::new(NAMES.instance(), from);
    b.deposit(SEVERAL, 1_000).unwrap();
    let salt = [70, 0, 0, 0];
    let tx = tx_of(&salt, &[], [SEVERAL, ONE].into_iter());
    let (pays, gets) = (Moves::lamports(-305), Moves::lamports(300));
    let leg = b.leg_digest(&tx, &SEVERAL, &[1, 0, 0, 0], &pays).unwrap();
    let other = k.one.sign(0, &b.leg_digest(&tx, &ONE, &[2, 0, 0, 0], &gets).unwrap()).unwrap();
    let legs = vec![
        StepLeg { key: SEVERAL, commitment: [1, 0, 0, 0], moves: pays, auth: Auth::Claimed },
        StepLeg { key: ONE, commitment: [2, 0, 0, 0], moves: gets, auth: Auth::Signed(other) },
    ];
    b.transaction(&Transaction { salt, legs, fee: 5, ..Transaction::default() }).unwrap();
    let next = k.next.vk();
    let agreed = consent_of(&b, &SEVERAL, &next).unwrap();
    b.upgrade(SEVERAL, next, Auth::Claimed).unwrap();
    let signed = consent_of(&b, &ONE, &next).unwrap();
    b.upgrade(ONE, next, Auth::Claimed).unwrap();
    let shown = vec![
        several(k, &leg, 0, [true, false, true]),
        several(k, &agreed, 1, [false, true, true]),
        k.list.shows(&next).unwrap(),
        Shown::Signed(k.one.sign(1, &signed).unwrap()),
    ];
    (b, shown, Said { leg, agreed, signed })
}

/// [`keyed`], closed.
pub(in super::super) fn keyed_batch() -> Closed {
    let (k, from) = holders();
    let (b, shown, _) = keyed(&k, &from);
    Closed::of(b, NAMES, &shown).unwrap()
}

/// A leg under a key of several, a change of key that such a key agrees to, the floor's list, and a change that a key of one signs: the run leaves no claim, and
/// says what the step says otherwise.
#[test]
fn what_keys_say_leaves_no_claims() {
    let (k, from) = holders();
    let (b, shown, _) = keyed(&k, &from);
    assert!(matches!(b.claims(), [Claim::Leg { .. }, Claim::Consent { .. }, Claim::Floor { .. }, Claim::Consent { .. }]));
    let step = b.run().unwrap().statement;
    let c = Closed::of(b, NAMES, &shown).unwrap();
    let s = c.run().unwrap().statement;
    assert_ne!(step.outs[1..5], [0; 4]);
    assert_eq!(s.outs[1..5], [0; 4]);
    assert_eq!((s.pre_root, s.settled_root, s.outs[0], &s.outs[5..]), (step.pre_root, step.settled_root, step.outs[0], &step.outs[5..]));
    // Both accounts have the next key and the first nonce of its generation, and the one of several paid.
    let key = |a: &Root| c.ledger().get(a).and_then(Account::as_vk).map(|v| (narrow(&v.vk).unwrap(), v.nonce));
    assert_eq!((key(&SEVERAL), key(&ONE)), (Some((k.next.vk(), 1 << KEY_DEPTH)), Some((k.next.vk(), 1 << KEY_DEPTH))));
}

/// Such a batch is one proof. Its receiver holds the root before and what the batch took in, and checks nothing else: the step's own proof of it would state four
/// claims, and each would need what shows it.
#[test]
fn what_keys_say_is_one_proof() {
    const E80: BinZkProfile = BinZkProfile::Everyday80;
    let (k, from) = holders();
    let (b, shown, _) = keyed(&k, &from);
    let (inst, pre, deposits) = (NAMES.instance(), from.root(), b.deposits.clone());
    let t = std::time::Instant::now();
    let (z, after) = Closed::of(b, NAMES, &shown).unwrap().prove(E80, [9; 32]).unwrap();
    println!("a closed batch of what keys say: proved in {:?}, {} bytes", t.elapsed(), z.proof.byte_len());
    let ok = |inst: &Root, pre: &Root, deposits: &[Crossing], z: &ClosedZk| z.verify(inst, pre, deposits, &[], E80).is_ok();
    assert!(ok(&inst, &pre, &deposits, &z));
    assert_eq!((z.post, z.acts), (after.root(), 4));
    // Another instance, start, end or count; a deposit that was not made.
    assert!(!ok(&[1; 4], &pre, &deposits, &z));
    assert!(!ok(&inst, &after.root(), &deposits, &z));
    assert!(!ok(&inst, &pre, &[], &z));
    assert!(!ok(&inst, &pre, &deposits, &ClosedZk { post: [z.post[0] ^ 1, z.post[1], z.post[2], z.post[3]], ..z.clone() }));
    assert!(!ok(&inst, &pre, &deposits, &ClosedZk { acts: z.acts + 1, ..z.clone() }));
}

/// What the program refuses of each kind of claim, when its maker shows something else than what the key said.
#[test]
fn the_program_checks_what_keys_say() {
    let (k, from) = holders();
    let (b, shown, said) = keyed(&k, &from);
    let runs = |shown: &[Shown]| Closed::of(b.clone(), NAMES, shown).is_ok_and(|c| c.run().is_ok());
    assert!(runs(&shown));
    let with = |i: usize, s: Shown| {
        let mut l = shown.clone();
        l[i] = s;
        l
    };
    // The leg. One member signs where two are asked; all three do; two do with another number of their keys; a stranger signs in a member's place, under his own
    // key and under the member's; the key is said to ask for one.
    assert!(!runs(&with(0, several(&k, &said.leg, 0, [true, false, false]))));
    assert!(!runs(&with(0, several(&k, &said.leg, 0, [true, true, true]))));
    assert!(!runs(&with(0, several(&k, &said.leg, 1, [true, false, true]))));
    let stranger = Keys::new([99; 32]);
    let Shown::Several { members, .. } = &shown[0] else { unreachable!() };
    for key in [stranger.vk(), members[0].0] {
        let mut members = members.clone();
        members[0] = (key, Some(stranger.sign(0, &said.leg).unwrap()));
        assert!(!runs(&with(0, Shown::Several { threshold: 2, members })));
    }
    assert!(!runs(&with(0, Shown::Several { threshold: 1, members: members.clone() })));
    // A signature of another message, and one with a salt whose digits do not add up.
    assert!(!runs(&with(0, several(&k, &said.agreed, 0, [true, false, true]))));
    let mut unsalted = members.clone();
    unsalted[0].1 = Some(k.members[0].show(0, &said.leg, members[0].1.as_ref().unwrap().salt + 1));
    assert!(!runs(&with(0, Shown::Several { threshold: 2, members: unsalted })));
    // The change of key of the account of several: signed for another instance, or for the claim alone.
    let Claim::Consent { vk, key, next, nonce } = b.claims()[1] else { unreachable!() };
    let claim = Claim::Consent { vk, key, next, nonce }.digest(&NAMES.instance()).unwrap();
    assert_eq!(said.agreed, seal(&claim, &NAMES.instance()));
    assert!(!runs(&with(1, several(&k, &seal(&claim, &[7; 4]), 1, [false, true, true]))));
    assert!(!runs(&with(1, several(&k, &claim, 1, [false, true, true]))));
    // And of the account of one: signed by another key, with the number it signed its leg with, or for another instance.
    assert!(!runs(&with(3, Shown::Signed(k.next.sign(1, &said.signed).unwrap()))));
    assert!(!runs(&with(3, Shown::Signed(k.one.sign(0, &said.signed).unwrap()))));
    let Claim::Consent { vk, key, next, nonce } = b.claims()[3] else { unreachable!() };
    let claim = Claim::Consent { vk, key, next, nonce }.digest(&NAMES.instance()).unwrap();
    assert!(!runs(&with(3, Shown::Signed(k.one.sign(1, &seal(&claim, &[7; 4])).unwrap()))));
    // The floor: the key at another place, under another root, and a list that has another key there.
    let Shown::Listed { root, place, path } = &shown[2] else { unreachable!() };
    assert!(!runs(&with(2, Shown::Listed { root: *root, place: place ^ 1, path: path.clone() })));
    assert!(!runs(&with(2, Shown::Listed { root: [root[0] ^ 1, root[1], root[2], root[3]], place: *place, path: path.clone() })));
    let other = KeyList::new(&[[9; 4], [8; 4]]).unwrap();
    let Some(Shown::Listed { root: r, place: i, path: sibs }) = other.shows(&[8; 4]) else { unreachable!() };
    assert_ne!(other.floor(), k.list.floor());
    assert!(!runs(&with(2, Shown::Listed { root: r, place: i, path: sibs })));
    // Each claim is shown by its own kind, and in its place.
    assert!(Closed::of(b.clone(), NAMES, &with(2, shown[3].clone())).is_err());
    assert!(!runs(&[shown[1].clone(), shown[0].clone(), shown[2].clone(), shown[3].clone()]));
    // The words of the leg's lane that its digest, its key and its counts are made of.
    let c = Closed::of(b.clone(), NAMES, &shown).unwrap();
    for i in [4, 9, 14, 16, 17, 18, 20, 21, 22, 26, 28, 29, 30, 31, 33] {
        let mut tape = c.tape.clone();
        tape[i] ^= 1;
        assert!(Closed { tape, ..c.clone() }.run().is_err(), "word {i}");
    }
}

/// A key that asks for none, or for more than it has, is no key: nothing would move its account.
#[test]
fn a_key_of_several_asks_for_some_of_its_own() {
    let k = [[1; 4], [2; 4]];
    assert!(key_of_several(0, &k).is_none() && key_of_several(3, &k).is_none() && key_of_several(1, &[]).is_none());
    assert!(key_of_several(1, &k).is_some() && key_of_several(2, &k).is_some());
    assert_ne!(key_of_several(1, &k), key_of_several(2, &k));
}

/// A member whose key is half a tree of one-time keys. Were the key of several the chain of its members' keys and no more, it would be the root of a tree with that
/// half on one side, and the member would sign for all under it, with the upper half of the numbers. Under the key's tail no member's key is so near the root.
#[test]
fn a_member_does_not_sign_for_all() {
    let (honest, rogue) = (Keys::new([21; 32]), Keys::new([22; 32]));
    let m = [5, 6, 7, 8];
    let s = rogue.sign(5, &m).unwrap();
    let climb = |v: Root, n: u64, sibs: &[Root]| sibs.iter().enumerate().fold(v, |v, (l, s)| if n >> l & 1 == 1 { h(*s, v) } else { h(v, *s) });
    // The half of the rogue's tree that its key number 5 is in.
    let half = climb(s.one_time_key(5, &m), 5, &s.path[..KEY_DEPTH - 1]);
    let members = [honest.vk(), half];
    // The chain alone is a tree: what comes before the last member on the left, the half on the right.
    let before = chain_from([13, 2, 0, 0], &members[..1]);
    let number = 1 << (KEY_DEPTH - 1) | 5;
    let under = |nonce: u64, sib: Root| Signature { nonce, path: [&s.path[..KEY_DEPTH - 1], &[sib][..]].concat(), ..s.clone() };
    assert_eq!(h(before, half), members_digest(2, &members));
    assert!(sig_ok(&members_digest(2, &members), number, &m, &under(number, before)));
    // The key is not, with that sibling or with any of its own.
    let key = key_of_several(2, &members).unwrap();
    for sib in [before, members_digest(2, &members), [15, 0, 0, 0], half] {
        assert!((0..1 << KEY_DEPTH).all(|n| !sig_ok(&key, n, &m, &under(n, sib))));
    }
}

const WALLET: Root = [505, 5, 5, 5];

/// A wallet whose key is program `program` (a chain's verifier, or a tree's), with a guard key; and an account under a key of one that pays it and is paid by it.
struct Wallet {
    key: ProgramKey,
    guard: Keys,
    payer: Keys,
    commits: fn([u64; 2], &Root) -> Root,
}

fn wallet(program: usize) -> (Wallet, Ledger) {
    let (guard, payer) = (Keys::new([21; 32]), Keys::new([22; 32]));
    let commits = [program::wallet_chain, program::wallet_tree][program];
    let key = ProgramKey { program, asset: 0, tape: vec![] };
    let genesis = vec![(WALLET, account(&key.vk().unwrap(), &commits([0, 0], &guard.vk()))), (ONE, account(&payer.vk(), &ZERO))];
    (Wallet { key, guard, payer, commits }, Ledger::genesis(genesis, &[]).unwrap())
}

/// One transaction between the wallet and the other account, in which the wallet's lamports go from `was` to `is` by `moves`. `signs` is whether the guard key
/// signs the step, with its one-time key `number`. What shows the wallet's leg is returned.
fn wallet_step(w: &Wallet, b: &mut Batch, salt: u64, was: u64, is: u64, moves: i64, signs: Option<u64>) -> Shown {
    let (salt, g) = ([salt, 0, 0, 0], w.guard.vk());
    let tx = tx_of(&salt, &[], [WALLET, ONE].into_iter());
    let (before, after) = ((w.commits)([was, 0], &g), (w.commits)([is, 0], &g));
    let (mine, others) = (Moves::lamports(moves), Moves::lamports(-moves - 5));
    let leg = b.leg_digest(&tx, &WALLET, &after, &mine).unwrap();
    let nonce = b.ledger().get(&ONE).and_then(Account::as_vk).unwrap().nonce;
    let other = w.payer.sign(nonce, &b.leg_digest(&tx, &ONE, &ZERO, &others).unwrap()).unwrap();
    let legs = vec![
        StepLeg { key: WALLET, commitment: after, moves: mine, auth: Auth::Claimed },
        StepLeg { key: ONE, commitment: ZERO, moves: others, auth: Auth::Signed(other) },
    ];
    b.transaction(&Transaction { salt, legs, fee: 5, ..Transaction::default() }).unwrap();
    let signatures = signs.map(|n| w.guard.sign(n, &program::wallet_step(&before, &after, &leg, &mine)).unwrap()).into_iter().collect();
    Shown::Program { key: w.key.clone(), message: program::wallet_message(([was, 0], g), ([is, 0], g), signs.unwrap_or(0)), signatures }
}

/// The wallet is paid 500 lamports, which nobody signs for it, and pays 205 of them, which its guard key signs.
fn wallet_batch(program: usize) -> (Batch, Vec<Shown>) {
    let (w, from) = wallet(program);
    let mut b = Batch::new(NAMES.instance(), &from);
    b.deposit(ONE, 1_000).unwrap();
    let paid = wallet_step(&w, &mut b, 80, 0, 500, 500, None);
    let pays = wallet_step(&w, &mut b, 81, 500, 295, -205, Some(0));
    (b, vec![paid, pays])
}

/// Legs under a key that is a program leave no claim: the program's lane ran it on each, and the run says what the step says otherwise. Both programs of the
/// wallet do.
#[test]
fn a_closed_batch_runs_the_program_of_a_key() {
    for program in 0..program::PANEL {
        let (b, shown) = wallet_batch(program);
        assert!(matches!(b.claims(), [Claim::Leg { .. }, Claim::Leg { .. }]));
        let step = b.run().unwrap().statement;
        let c = Closed::of(b, NAMES, &shown).unwrap();
        let exec = c.run().unwrap();
        let s = &exec.statement;
        assert_ne!(step.outs[1..5], [0; 4]);
        assert_eq!(s.outs[1..5], [0; 4]);
        assert_eq!((s.pre_root, s.settled_root, s.outs[0], &s.outs[5..]), (step.pre_root, step.settled_root, step.outs[0], &step.outs[5..]));
        println!("program {program}: {:?}", SemTileCounts::of(&exec));
    }
}

/// What a program's lane refuses. The maker of a batch has no leg to show that the program does not take; and a lane that is told of one, or told otherwise
/// than the leg is, stops: the run is refused, by each of the two programs.
#[test]
fn a_closed_batch_runs_no_program_wrongly() {
    let refused = |c: Closed| matches!(c.run(), Err(StepError::Refused));
    for program in 0..program::PANEL {
        let (w, from) = wallet(program);
        let fresh = || {
            let mut b = Batch::new(NAMES.instance(), &from);
            b.deposit(ONE, 1_000).unwrap();
            let paid = wallet_step(&w, &mut b, 80, 0, 500, 500, None);
            (b, paid)
        };
        let told = |s: &Shown| match s.clone() {
            Shown::Program { key, message, signatures } => Shown::Told { key, message, signatures },
            other => other,
        };
        // Lamports leave without the guard's signature: there is no such leg to show, and a lane that is told of it stops.
        let (mut b, paid) = fresh();
        let unsigned = wallet_step(&w, &mut b, 81, 500, 295, -205, None);
        assert!(Closed::of(b.clone(), NAMES, &[paid.clone(), unsigned.clone()]).is_err());
        assert!(refused(Closed::of(b, NAMES, &[paid, told(&unsigned)]).unwrap()), "program {program}: unsigned");
        // The guard signs a step to a state with more than is left: the commitment after opens to it, and the asset's equation does not hold.
        let (mut b, paid) = fresh();
        let more = wallet_step(&w, &mut b, 81, 500, 300, -205, Some(0));
        assert!(Closed::of(b.clone(), NAMES, &[paid.clone(), more.clone()]).is_err());
        assert!(refused(Closed::of(b, NAMES, &[paid, told(&more)]).unwrap()), "program {program}: lamports made");
        // The other program's key; and a balance before that is not the one committed to.
        let (mut b, paid) = fresh();
        let Shown::Program { key, mut message, signatures } = wallet_step(&w, &mut b, 81, 500, 295, -205, Some(0)) else { unreachable!() };
        let other = ProgramKey { program: 1 - program, ..key.clone() };
        assert!(Closed::of(b.clone(), NAMES, &[paid.clone(), Shown::Program { key: other, message: message.clone(), signatures: signatures.clone() }]).is_err());
        message[0][0] = 600;
        let wrong = Shown::Told { key: key.clone(), message: message.clone(), signatures: signatures.clone() };
        assert!(refused(Closed::of(b.clone(), NAMES, &[paid.clone(), wrong]).unwrap()), "program {program}: another balance");
        message[0][0] = 500;
        // What the lane is told, it checks: the batch that runs does not when a hint or a word of a tape is another.
        let c = Closed::of(b, NAMES, &[paid, Shown::Program { key, message, signatures }]).unwrap();
        assert!(c.run().is_ok());
        // The second leg's cells: six tapes, the signature and its salt, and the side of the guard's `or` that holds.
        let second = c.cells.len() - 9;
        let cell = |i: usize, w: usize, x: u64| {
            let mut cells = c.cells.clone();
            cells[i][w] = x;
            refused(Closed { cells, ..c.clone() })
        };
        assert_eq!(c.cells[second + 8], [0, 0]);
        assert!(cell(second + 8, 0, 1), "the side on which no lamports leave");
        assert!(cell(second + 7, 0, c.cells[second + 7][0] ^ 1), "another salt");
        assert!(cell(second + 1, 1, 2), "a statement of two words");
        assert!(cell(second + 4, 1, 1), "a challenge");
        assert!(cell(second + 5, 1, 5), "a message without its key after");
        // Each word of the statement and of the message that the program reads.
        let (m, word) = (c.far.len(), |i: usize, w: usize| {
            let mut far = c.far.clone();
            far[i][w] ^= 1;
            refused(Closed { far, ..c.clone() })
        });
        let sig = SIG_CHAINS + KEY_DEPTH;
        // The digests kept last: the statement (3), what comes in (2), what goes out (2), the message (8), the signature.
        let tapes = m - sig - 15;
        for i in tapes..tapes + 13 {
            assert!(word(i, 0), "word {} of the tapes", i - tapes);
        }
        assert!(word(m - 1, 3), "a sibling of the one-time key");
        assert!(word(m - sig, 0), "a value of the signature");
    }
}

/// A batch with legs of a program is one proof. Its receiver holds the root before and what the batch took in: neither the message that the program took each
/// leg on nor the guard's signature is in it, and no claim is left for anybody to show.
#[test]
fn a_closed_batch_of_a_program_is_one_proof() {
    const E80: BinZkProfile = BinZkProfile::Everyday80;
    let (_, from) = wallet(0);
    let (b, shown) = wallet_batch(0);
    let (inst, pre, deposits) = (NAMES.instance(), from.root(), b.deposits.clone());
    let t = std::time::Instant::now();
    let (z, after) = Closed::of(b, NAMES, &shown).unwrap().prove(E80, [9; 32]).unwrap();
    println!("a closed batch of a program's legs: proved in {:?}, {} bytes", t.elapsed(), z.proof.byte_len());
    let ok = |inst: &Root, pre: &Root, deposits: &[Crossing], z: &ClosedZk| z.verify(inst, pre, deposits, &[], E80).is_ok();
    assert!(ok(&inst, &pre, &deposits, &z));
    assert_eq!((z.post, z.acts), (after.root(), 3));
    assert!(!ok(&[1; 4], &pre, &deposits, &z));
    assert!(!ok(&inst, &after.root(), &deposits, &z));
    assert!(!ok(&inst, &pre, &[], &z));
}

/// The wider room has a batch of orders and of what keys say, which the room of orders has not.
#[test]
fn a_room_has_every_kind_of_claim() {
    let [orders, every, _] = ROOMS.map(|(name, room)| {
        let c = room.counts().unwrap();
        println!("{name}: {c:?}");
        c
    });
    // Every region the one has, the other has: the rows of its circuits serve both.
    assert!(orders.activations.iter().zip(&every.activations).all(|(a, b)| *a == 0 || *b > 0));
    let (k, from) = holders();
    let (mut b, mut shown, _) = keyed(&k, &from);
    b.deposit(ALICE, 1_000_000).unwrap();
    for i in 0..2 {
        let t = Transfer { src: ALICE, dst: BOB, life: NAMES.life(i), lamports: 7 };
        order(&mut b, &t, 10_000).unwrap();
        shown.push(Shown::Order(Order { message: t.message(), accounts: vec![] }));
    }
    let counts = SemTileCounts::of(&Closed::of(b, NAMES, &shown).unwrap().run().unwrap());
    assert!(counts.fits(&every) && !counts.fits(&orders), "{counts:?}");
}

/// The shapes the emitter reads are the rooms'.
#[test]
fn the_shapes_are_the_rooms() {
    for (name, room) in ROOMS {
        shape_is(name, room.shape_files().unwrap());
    }
}

// --- An account that a panel of arbiters lets go ---

// The same pair as ClosedWorld.Ends.sharingTooth. Both sides of the leg descend through a shared digit.
const ESCROW: Root = super::super::l1::SHARING.0;
const COUNTERPARTY: Root = super::super::l1::SHARING.1;
const LOCKED: i64 = 600;

/// The trees of a panel of three of whom two decide, of the payee and of the payer, whose own account is the one under [`COUNTERPARTY`].
struct Escrow {
    trees: Vec<Keys>,
    payee: Keys,
    payer: Keys,
    own: Keys,
    sealers: panel::Sealers,
    terms: panel::PanelTerms,
}

fn escrow() -> (Escrow, Ledger) {
    let trees: Vec<Keys> = (50..53).map(|n| Keys::new([n; 32])).collect();
    let [payee, payer, own] = [54, 55, 56].map(|n| Keys::new([n; 32]));
    let sealers = panel::Sealers { answers: 2, trees: trees.iter().map(Keys::vk).collect() };
    let terms = panel::PanelTerms { root: sealers.root(), step: [8, 8, 8, 8], payee: payee.vk(), payer: payer.vk(), lamports: LOCKED as u64, asset: 0, amount: 0 };
    let genesis = vec![(ESCROW, account(&terms.vk(), &panel::OPEN)), (COUNTERPARTY, account(&own.vk(), &ZERO))];
    (Escrow { trees, payee, payer, own, sealers, terms }, Ledger::genesis(genesis, &[]).unwrap())
}

impl Escrow {
    /// The seals of `who` of one outcome in one view.
    fn seals(&self, who: &[u32], view: u32, outcome: Outcome) -> panel::Certificate {
        let of = |i: &u32| (*i, self.trees[*i as usize].sign(view.into(), &panel::sealed(&self.terms.step, view, outcome, *i)).unwrap());
        panel::Certificate { sealers: self.sealers.clone(), view, outcome, seals: who.iter().map(of).collect() }
    }

    /// One transaction between the account and the other: `moves` lamports come into it, and `action` says why, of the leg's digest.
    fn step(&self, b: &mut Batch, salt: u64, after: Root, moves: i64, action: impl Fn(&Root) -> panel::PanelMove) -> panel::PanelLeg {
        let salt = [salt, 0, 0, 0];
        let tx = tx_of(&salt, &[], [ESCROW, COUNTERPARTY].into_iter());
        let (mine, others) = (Moves::lamports(moves), Moves::lamports(-moves - 5));
        let leg = b.leg_digest(&tx, &ESCROW, &after, &mine).unwrap();
        let nonce = b.ledger().get(&COUNTERPARTY).and_then(Account::as_vk).unwrap().nonce;
        let other = self.own.sign(nonce, &b.leg_digest(&tx, &COUNTERPARTY, &ZERO, &others).unwrap()).unwrap();
        let legs = vec![
            StepLeg { key: ESCROW, commitment: after, moves: mine, auth: Auth::Claimed },
            StepLeg { key: COUNTERPARTY, commitment: ZERO, moves: others, auth: Auth::Signed(other) },
        ];
        b.transaction(&Transaction { salt, legs, fee: 5, ..Transaction::default() }).unwrap();
        panel::PanelLeg { terms: self.terms, action: action(&leg) }
    }

    /// The account is given what it holds.
    fn locked(&self, from: &Ledger) -> (Batch, Shown) {
        let mut b = Batch::new(NAMES.instance(), from);
        b.deposit(COUNTERPARTY, 1_000).unwrap();
        let fund = self.step(&mut b, 90, panel::OPEN, LOCKED, |_| panel::PanelMove::Fund);
        (b, Shown::from(&fund))
    }

    /// And pays by `c`, for which `by` signs.
    fn paid(&self, b: &mut Batch, c: &panel::Certificate, by: &Keys, n: i64) -> panel::PanelLeg {
        self.step(b, 91, panel::DONE, -n, |leg| panel::PanelMove::Take { certificate: c.clone(), signature: by.sign(0, leg).unwrap() })
    }
}

/// A batch in which such an account is filled and pays.
pub fn panel_batch() -> Closed {
    let (e, from) = escrow();
    let (mut b, funded) = e.locked(&from);
    let paid = e.paid(&mut b, &e.seals(&[1, 2], 1, Outcome::Commit), &e.payee, LOCKED);
    Closed::of(b, NAMES, &[funded, Shown::from(&paid)]).unwrap()
}

/// The room of such accounts has what they do, and has it for a panel with every place taken.
#[test]
fn a_room_has_a_panel() {
    let room = ROOMS.iter().find(|r| r.0 == "panel").unwrap().1.counts().unwrap();
    println!("panel: {room:?}");
    // Each split needs one lone-tree run, including its terminal lane (Lean rLone).
    use dsig_solana_wire::places::{LEVELS, TREES};
    let lone = (TREES - 1) * (LEVELS + 1);
    let claims = super::super::l1::ROOMS.iter().find(|r| r.0 == "claims").unwrap().1.counts().unwrap();
    for counts in [&room, &claims] {
        assert_eq!(counts.activations[super::super::l1::LONE], lone);
        assert!(counts.activations[super::super::l1::NEST] >= TREES - 1);
    }
    // All five accesses (one credit and two pairs of legs) traverse every digit.
    let (e, mut from) = escrow();
    from.acc = from.acc.at_full_depth();
    let (mut b, funded) = e.locked(&from);
    let paid = e.paid(&mut b, &e.seals(&[1, 2], 1, Outcome::Commit), &e.payee, LOCKED);
    let step = SemTileCounts::of(&b.run().unwrap());
    assert_eq!(step.activations[super::super::l1::NEST], 5 * (TREES - 1));
    assert!(step.fits(&claims), "{step:?}");
    let full = Closed::of(b, NAMES, &[funded, Shown::from(&paid)]).unwrap();
    let deep = SemTileCounts::of(&full.run().unwrap());
    assert_eq!(deep.activations[super::super::l1::NEST], step.activations[super::super::l1::NEST]);
    assert!(deep.fits(&room), "{deep:?}");
    let counts = SemTileCounts::of(&panel_batch().run().unwrap());
    assert!(counts.fits(&room), "{counts:?}");
    assert!(!counts.fits(&ROOMS[1].1.counts().unwrap()), "the room of keys has no lane of a program");
}

/// A leg by which a panel's account pays leaves no claim, whether the arbiters decided in the first view or after it was over, and for a commit or a fail.
#[test]
fn a_closed_batch_reads_the_seals_of_a_panel() {
    use Outcome::*;
    use dsig_solana_wire::places::{digit, place};
    let (e, from) = escrow();
    let [a, b] = [ESCROW, COUNTERPARTY].map(|k| place(&k));
    assert_eq!(digit(&a, 0), digit(&b, 0));
    assert_ne!(digit(&a, 1), digit(&b, 1));
    for k in [ESCROW, COUNTERPARTY] {
        let opening = from.open(&k);
        assert_eq!(opening.byte_len(), opening.to_bytes().len());
        assert_eq!(opening.byte_len(), super::super::settle::Opening::BYTES + 32 * super::super::DEPTH);
        assert_eq!(opening.root(&k, from.get(&k).unwrap()), Some(from.root()));
    }
    for (who, view, outcome) in [(&[0, 1][..], 0, Commit), (&[1, 2], 1, Commit), (&[0, 1, 2], 1, Commit), (&[0, 2], 7, Fail)] {
        let (mut b, funded) = e.locked(&from);
        let paid = e.paid(&mut b, &e.seals(who, view, outcome), if outcome == Commit { &e.payee } else { &e.payer }, LOCKED);
        let step = b.run().unwrap().statement;
        let exec = Closed::of(b, NAMES, &[funded, Shown::from(&paid)]).unwrap().run().unwrap();
        assert_ne!(step.outs[1..5], [0; 4]);
        assert_eq!(exec.statement.outs[1..5], [0; 4]);
        assert_eq!(exec.statement.settled_root, step.settled_root);
        println!("{who:?} in view {view}, {outcome:?}: {:?}", SemTileCounts::of(&exec));
    }
}

/// Whoever makes the batch has no way to have the account pay without enough seals of its own panel. There is no lane to make for such a leg, and one that is told of it all the same, by a prover that skips every check
/// of its own, stops: the run is refused, so there is no proof.
#[test]
fn a_closed_batch_reads_no_forged_seal() {
    use Outcome::*;
    let (e, from) = escrow();
    let refused = |c: panel::Certificate, by: &Keys, n: i64, what: &str| {
        let (mut b, funded) = e.locked(&from);
        let Shown::Program { key, message, signatures } = Shown::from(&e.paid(&mut b, &c, by, n)) else { unreachable!() };
        let shown = |s| [funded.clone(), s];
        assert!(Closed::of(b.clone(), NAMES, &shown(Shown::Program { key: key.clone(), message: message.clone(), signatures: signatures.clone() })).is_err(), "{what}: a lane");
        let told = Closed::of(b, NAMES, &shown(Shown::Told { key, message, signatures })).expect(what);
        assert!(matches!(told.run(), Err(StepError::Refused)), "{what}: a run");
    };
    let good = e.seals(&[0, 1], 0, Commit);
    let with = |seals: Vec<(u32, Signature)>| panel::Certificate { seals, ..good.clone() };
    let [a, b] = [0, 1].map(|i| good.seals[i].1.clone());
    refused(with(vec![(0, a.clone())]), &e.payee, LOCKED, "one arbiter of two");
    refused(with(vec![]), &e.payee, LOCKED, "no arbiter");
    refused(with(vec![(0, a.clone()), (1, a.clone())]), &e.payee, LOCKED, "one arbiter at two places");
    refused(with(vec![(0, a.clone()), (2, b.clone())]), &e.payee, LOCKED, "a seal at another's place");
    refused(with(vec![(0, a.clone()), (3, b.clone())]), &e.payee, LOCKED, "a place that the panel has not");
    refused(panel::Certificate { outcome: Fail, ..good.clone() }, &e.payer, LOCKED, "seals of a commit for a fail");
    refused(panel::Certificate { view: 1, ..good.clone() }, &e.payee, LOCKED, "seals of another view");
    let late = e.seals(&[1], 1, Fail).seals[0].clone();
    refused(with(vec![(0, a.clone()), late]), &e.payee, LOCKED, "a fail of a later view beside a commit");
    // Another panel, which the prover has the trees of, and the same with fewer that decide.
    let own = panel::Sealers { answers: 2, trees: vec![e.trees[0].vk(), e.payee.vk(), e.payer.vk()] };
    let mine = |k: &Keys, i: u32| (i, k.sign(0, &panel::sealed(&e.terms.step, 0, Commit, i)).unwrap());
    refused(panel::Certificate { sealers: own, seals: vec![mine(&e.payee, 1), mine(&e.payer, 2)], ..good.clone() }, &e.payee, LOCKED, "another panel");
    refused(panel::Certificate { sealers: panel::Sealers { answers: 1, ..e.sealers.clone() }, ..with(vec![(0, a)]) }, &e.payee, LOCKED, "a panel in which one decides");
    // Enough seals, and what leaves is not what the key says, or the wrong one signs.
    refused(good.clone(), &e.payee, LOCKED - 1, "less than the key says");
    refused(good.clone(), &e.payer, LOCKED, "the payer takes a commit");
    refused(e.seals(&[0, 1], 0, Fail), &e.payee, LOCKED, "the payee takes a fail");
}

use panzk_orders::solana_squared::step::test_support::{TestKey, TestSignature};
