// SPDX-License-Identifier: AGPL-3.0-or-later
//! A stream of 100,000 payments settled by one action of a batch of SolanaSquared
//! (`panzk_zkvm::solana_squared::payword`, Lean `PanZk.Zkvm.SolanaSquaredPayWord`): the port pays the payee's Solana
//! account in the same transaction, the payer takes back the rest after the expiry, and a receiver that keeps a clock
//! takes the batch's slots only with their steps.

use std::time::Instant;

use dsig_binfield::BinZkProfile;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::sbpf_zk_exec::cpi::{Programs, Reserved};
use panzk_zkvm::solana_slot::account_proof::AccountInfoSnapshot;
use panzk_zkvm::solana_slot::partial_zk::{SPL_TOKEN_PROGRAM_ID as TOKEN, SYSTEM_PROGRAM_ID as SYSTEM};
use panzk_zkvm::solana_squared::batch::{BatchError, Node, Proposer, receive};
use panzk_zkvm::solana_squared::clock::{Clock, Rate};
use panzk_zkvm::solana_squared::evidence::{Address, Chain, Instruction, Proof, VkDesc, World, handover_tx, home, message};
use panzk_zkvm::solana_squared::payword::{Channel, Meter, Move, PayLeg, State, Words};
use panzk_zkvm::solana_squared::*;

const TICKS: u64 = 200_000;
const SENT: u64 = 100_000;
const PRICE: u64 = 3;
const FEE: u64 = 5_000;

fn addr(k: &SigningKey) -> Address {
    k.verifying_key().to_bytes()
}

fn lamports(n: &Node, k: &Address) -> u64 {
    match n.state.accounts.get(&solana_key(k)).unwrap() {
        Some(Account::Svm { lamports, .. }) => *lamports,
        a => panic!("no Solana account: {a:?}"),
    }
}

/// `by` pays the fee of a transaction that moves `amount` out of the channel to `to`, by the move `action`.
#[allow(clippy::too_many_arguments)]
fn pay_out(
    p: &mut Proposer<'_>, at: &Address, by: &SigningKey, nonce: u64, channel: Channel, before: State, action: Move, amount: u64, to: Address,
) -> Result<(), BatchError> {
    let data = [&2u32.to_le_bytes()[..], &amount.to_le_bytes()].concat();
    let ix = Instruction { program: SYSTEM, accounts: vec![(*at, false, true), (to, false, true)], data };
    let m = message(p.chain(), nonce, &addr(by), &[ix]);
    let after = if let Move::Settle { tick, word } = action { State { settled: tick, anchor: word } } else { before };
    let deltas = vec![Delta { asset: NATIVE, delta: -(amount as i64) }];
    let st = p.leg_statement(&m, solana_key(at), after.commitment(), deltas.clone()).unwrap();
    let proof = Proof::PayWord(Box::new(PayLeg { channel, before, action, signature: by.sign(&st.digest()).to_bytes() }));
    let leg = Leg { skip: 0, key: solana_key(at), commitment: after.commitment(), deltas, proof };
    p.transaction(m.clone(), vec![by.sign(&m).to_bytes()], vec![leg], [9; 32])
}

fn refused(r: Result<(), BatchError>) -> bool {
    matches!(r, Err(BatchError::Refused(_, Refused::Leg, _)))
}

#[test]
fn one_action_settles_a_hundred_thousand_payments() {
    let [payer, payee] = [1, 2].map(|n| SigningKey::from_bytes(&[n; 32]));
    let mut w = World::default();
    let chain = w.add(Chain {
        id: solana_key(&[0x11; 32]),
        assets: Default::default(),
        bridged: Default::default(),
        programs: Programs { deployed: Vec::new(), token: TOKEN, reserved: Reserved::runtime(), rent: panzk_zkvm::sbpf_zk_exec::cpi::RENT },
        profile: BinZkProfile::Everyday80,
    });
    let empty = |k: Address| AccountInfoSnapshot { pubkey: k, lamports: 0, owner: SYSTEM, executable: false, data: Vec::new() };
    let mut node = Node::new(&w, chain, vec![empty(addr(&payer)), empty(addr(&payee))]).unwrap();
    let genesis = node.state.commitment();

    // The channel's strings name its account, so the account is made under the payer's key, which gives it the channel's.
    let first = VkDesc::Signer(addr(&payer));
    let account = home(&first.digest(), None, &[1; 50], 0);
    let at: Address = account[..32].try_into().unwrap();
    let terms = Channel { payer: addr(&payer), payee: addr(&payee), asset: NATIVE, price: PRICE, ticks: TICKS, expiry: 2, root: [0; 32] };
    let (channel, words) = Words::new(terms, &account, [7; 32]).unwrap();
    let open = channel.open();
    let vk = VkDesc::PayWord(channel).digest();
    let dep = |amount, to| Deposit::value(amount, to);
    let mut p = node.propose(&w, vec![
        dep(1_000_000, solana_key(&addr(&payer))),
        dep(1_000_000, solana_key(&addr(&payee))),
        dep(TICKS * PRICE, account),
    ]);
    (0..2).for_each(|_| p.act(Action::Deposit).unwrap());
    p.act(Action::Register(vk)).unwrap();
    p.act(Action::Register(first.digest())).unwrap();
    p.act(Action::Create { vk: first.digest(), floor: None, commitment: [1; 50], number: 0, admission: None }).unwrap();
    let data = [&2u32.to_le_bytes()[..], &0u64.to_le_bytes()].concat();
    let m = message(p.chain(), 0, &addr(&payer), &[Instruction { program: SYSTEM, accounts: vec![(addr(&payer), true, true), (at, false, true)], data }]);
    let st = p.leg_statement(&m, account, open.commitment(), vec![]).unwrap();
    let proof = Proof::Signed { desc: first.clone(), signature: payer.sign(&st.digest()).to_bytes() };
    p.transaction(m.clone(), vec![payer.sign(&m).to_bytes()], vec![Leg { skip: 0, key: account, commitment: open.commitment(), deltas: vec![], proof }], [9; 32]).unwrap();
    let agreed = payer.sign(&handover_tx(&chain, &account, 1, &vk)).to_bytes();
    p.act(Action::Upgrade { skip: 0, key: account, vk, auth: Proof::Signed { desc: first, signature: agreed }, admission: None }).unwrap();
    p.act(Action::Deposit).unwrap();

    // The stream, off the ledger: a string a payment.
    let mut meter = Meter::new(&channel, &account, open);
    let t = Instant::now();
    assert!((1..=SENT).all(|i| meter.take(i, words.word(i).unwrap())));
    let streamed = t.elapsed();

    let settle = Move::Settle { tick: SENT, word: meter.last.anchor };
    let to = addr(&payee);
    assert!(refused(pay_out(&mut p, &at, &payee, 1, channel, open, settle, SENT * PRICE + 1, to)));
    assert!(refused(pay_out(&mut p, &at, &payee, 2, channel, open, Move::Settle { tick: SENT + 1, word: meter.last.anchor }, (SENT + 1) * PRICE, to)));
    assert!(refused(pay_out(&mut p, &at, &payer, 3, channel, open, settle, SENT * PRICE, addr(&payer))));
    pay_out(&mut p, &at, &payee, 4, channel, open, settle, SENT * PRICE, to).unwrap();
    // The same string again pays nothing, and the payer waits for the expiry.
    assert!(refused(pay_out(&mut p, &at, &payee, 5, channel, meter.last, settle, SENT * PRICE, to)));
    let rest = (TICKS - SENT) * PRICE;
    assert!(refused(pay_out(&mut p, &at, &payer, 6, channel, meter.last, Move::Refund, rest, addr(&payer))));
    (0..2).for_each(|_| p.act(Action::Tick).unwrap());
    pay_out(&mut p, &at, &payer, 7, channel, meter.last, Move::Refund, rest, addr(&payer)).unwrap();
    let batch = p.finish();

    let t = Instant::now();
    let got = receive(&w, &w.chains[&chain], &batch, &genesis).unwrap();
    let received = t.elapsed();
    assert_eq!(got.post.commitment(), node.state.commitment());
    assert_eq!(lamports(&node, &to), 1_000_000 + SENT * PRICE - FEE);
    assert_eq!(lamports(&node, &addr(&payer)), 1_000_000 + rest - 2 * FEE);
    println!("{SENT} payments: {:.2} M/s at the payee's meter; the batch that settles them received in {received:?}", SENT as f64 / streamed.as_secs_f64() / 1e6);

    // A receiver with a clock.
    let (clock, rate) = (Clock([0; 32]), Rate { steps_per_slot: 1 << 16, limit: 1 << 24 });
    let slots = got.post.slot - batch.pre.slot;
    let t = Instant::now();
    let steps = clock.prove(&genesis, slots, &rate).unwrap();
    let made = t.elapsed();
    let t = Instant::now();
    let next = clock.advance(&genesis, slots, &rate, steps.as_ref()).unwrap();
    println!("clock: {slots} slots of {} steps made in {made:?}, replayed in {:?}", rate.steps_per_slot, t.elapsed());
    assert!(clock.advance(&genesis, slots, &rate, None).is_err());
    assert!(next.advance(&node.state.commitment(), slots, &rate, steps.as_ref()).is_err());
}
