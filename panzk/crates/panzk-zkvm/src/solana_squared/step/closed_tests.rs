// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::solana_squared::evidence::message_accounts;
use crate::solana_squared::step::l1::shape_is;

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
        assert_eq!(Closed { batch: b, names: NAMES, tape }.run().is_ok(), what == "as it was", "{what}");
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
    assert!(Closed { batch: other, names: NAMES, tape }.run().is_err());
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
        Closed { batch: b, names: NAMES, tape }.run().is_ok()
    };
    assert!(theft(994_900, 100, FEE));
    // Bob takes all of it; the operator takes a larger fee.
    assert!(!theft(0, 995_000, FEE));
    assert!(!theft(994_800, 100, FEE + 100));
}

/// The shape the emitter reads is the room's.
#[test]
fn the_shape_is_the_rooms() {
    shape_is(ROOM, CLOSED.shape_files().unwrap());
}
