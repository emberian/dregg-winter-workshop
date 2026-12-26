// SPDX-License-Identifier: AGPL-3.0-or-later
//! A withdrawal gate on SolanaSquared, by the kernel and real proofs of the circuits Lean emits: a clean withdrawal is
//! paid to its recipient and to nobody else, a drain is held, and a gate that gets no verdict lets its lamports go
//! after a review. Every refusal stands beside a control that is accepted.

use std::collections::BTreeMap;

use dsig_binfield::BinZkProfile;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::sbpf_zk_exec::cpi::{Programs, Reserved};
use panzk_zkvm::solana_slot::account_proof::AccountInfoSnapshot;
use panzk_zkvm::solana_slot::partial_zk::{SPL_TOKEN_PROGRAM_ID as TOKEN, SYSTEM_PROGRAM_ID as SYSTEM};
use panzk_zkvm::solana_squared::batch::{BatchError, Node, Proposer, receive};
use panzk_zkvm::solana_squared::evidence::{Address, Chain, Instruction, Proof, VkDesc, World, home, message};
use panzk_zkvm::solana_squared::gate::{self, Cell, GateProof, LOCK, Move, REVIEW};
use panzk_zkvm::solana_squared::*;

const E80: BinZkProfile = BinZkProfile::Everyday80;
const SOL: u64 = 1_000_000_000;
const RECIPIENT: Address = [0x51; 32];
const THIEF: Address = [0x7F; 32];

fn user(n: u8) -> SigningKey {
    SigningKey::from_bytes(&[n; 32])
}

fn addr(k: &SigningKey) -> Address {
    k.verifying_key().to_bytes()
}

/// The address of an account made under `vk` with the state `commitment`.
fn made(vk: &VkDesc, commitment: &Digest) -> Address {
    home(&vk.digest(), None, commitment, 0)[..32].try_into().unwrap()
}

/// The gate that began with `cell`.
fn gate_of(cell: &Cell) -> Address {
    made(&VkDesc::Gate, &cell.commitment())
}

/// An instance with a funded user, who carries everybody's messages, and a gate that holds `cell`'s amount.
fn setup(cell: &Cell) -> (World, Node) {
    let mut w = World::default();
    let chain = w.add(Chain {
        id: solana_key(&[0x11; 32]),
        assets: BTreeMap::new(),
        bridged: Default::default(),
        programs: Programs { deployed: Vec::new(), token: TOKEN, reserved: Reserved::runtime(), rent: panzk_zkvm::sbpf_zk_exec::cpi::RENT },
        profile: E80,
    });
    let carrier = AccountInfoSnapshot { pubkey: addr(&user(1)), lamports: 0, owner: SYSTEM, executable: false, data: Vec::new() };
    let mut n = Node::new(&w, chain, vec![carrier]).unwrap();
    let vk = VkDesc::Gate.digest();
    let deposit = |to: &Address, amount| Deposit::value(amount, solana_key(to));
    let mut p = n.propose(&w, vec![deposit(&addr(&user(1)), SOL), deposit(&gate_of(cell), cell.amount)]);
    p.act(Action::Register(vk)).unwrap();
    p.act(Action::Create { vk, floor: None, commitment: cell.commitment(), number: 0, admission: None }).unwrap();
    p.act(Action::Deposit).unwrap();
    p.act(Action::Deposit).unwrap();
    p.finish();
    (w, n)
}

/// A message of the carrier's that transfers `amount` from `src`.
fn transfer(p: &Proposer<'_>, nonce: u64, src: Address, dst: Address, amount: u64) -> Vec<u8> {
    let carrier = addr(&user(1));
    let data = [&2u32.to_le_bytes()[..], &amount.to_le_bytes()].concat();
    message(p.chain(), nonce, &carrier, &[Instruction { program: SYSTEM, accounts: vec![(src, src == carrier, true), (dst, false, true)], data }])
}

/// A message that pays nobody and names the gate.
fn touch(p: &Proposer<'_>, nonce: u64, at: Address) -> Vec<u8> {
    transfer(p, nonce, addr(&user(1)), at, 0)
}

fn leg(at: Address, after: &Cell, paid: u64, proof: GateProof) -> Leg<Proof> {
    Leg { skip: 0, key: solana_key(&at), commitment: after.commitment(), deltas: gate::deltas_of(paid), proof: Proof::Gate(Box::new(proof)) }
}

/// The proof that `action` takes the gate from `cell` to `after` and pays `paid` in the transaction `m`.
fn proved(p: &Proposer<'_>, m: &[u8], at: Address, action: Move, cell: &Cell, after: &Cell, paid: u64) -> Option<GateProof> {
    let st = p.leg_statement(m, solana_key(&at), after.commitment(), gate::deltas_of(paid)).unwrap();
    gate::prove(&st, action, cell, m, E80, [7; 32])
}

fn send(p: &mut Proposer<'_>, m: Vec<u8>, legs: Vec<Leg<Proof>>) -> Result<(), BatchError> {
    let signature = user(1).sign(&m).to_bytes();
    p.transaction(m, vec![signature], legs, [9; 32])
}

fn refused(r: Result<(), BatchError>) -> Refused {
    match r.expect_err("refused") {
        BatchError::Refused(_, why, _) => why,
        e => panic!("refused by the receiver, not the kernel: {e:?}"),
    }
}

fn lamports(p: &Proposer<'_>, k: &Address) -> i128 {
    p.state().accounts.get(&solana_key(k)).unwrap().map_or(0, |a| net(&a.holds(), NATIVE))
}

/// Tick until the ledger's slot is `slot`.
fn wait(p: &mut Proposer<'_>, slot: u64) {
    while p.state().slot < slot {
        p.act(Action::Tick).unwrap();
    }
}

fn ordinary() -> Cell {
    Cell::pending(RECIPIENT, 60 * SOL, 500 * SOL, true, 0, 100)
}

#[test]
fn a_clean_withdrawal_is_paid_to_its_recipient_and_to_nobody_else() {
    let cell = ordinary();
    let (w, mut n) = setup(&cell);
    let at = gate_of(&cell);
    let (chain, pre) = (n.chain, n.state.commitment());
    let mut p = n.propose(&w, vec![]);
    let (after, paid) = gate::moved(&cell, Move::Settle, 0);
    assert_eq!((paid, after.released), (60 * SOL, true), "the network says clean");
    let honest = transfer(&p, 1, at, RECIPIENT, paid);
    let good = proved(&p, &honest, at, Move::Settle, &cell, &after, paid).expect("the honest settlement has a proof");

    // The assembler of the action is the thief: the same leg, in a transaction that pays another account.
    let theft = transfer(&p, 1, at, THIEF, paid);
    assert!(proved(&p, &theft, at, Move::Settle, &cell, &after, paid).is_none(), "no witness pays the thief");
    assert_eq!(refused(send(&mut p, theft, vec![leg(at, &after, paid, good.clone())])), Refused::Leg);
    // Or an account of the thief's own key, whose leg takes the lamports in (Lean `tooth_leg_names_no_payee`).
    let fence = user(66);
    let vk = VkDesc::Signer(addr(&fence)).digest();
    p.act(Action::Register(vk)).unwrap();
    p.act(Action::Create { vk, floor: None, commitment: [1; 50], number: 0, admission: None }).unwrap();
    let fenced = made(&VkDesc::Signer(addr(&fence)), &[1; 50]);
    let theft = transfer(&p, 2, at, fenced, paid);
    assert!(proved(&p, &theft, at, Move::Settle, &cell, &after, paid).is_none());
    let deltas = vec![Delta { asset: NATIVE, delta: paid as i64 }];
    let st = p.leg_statement(&theft, solana_key(&fenced), [2; 50], deltas.clone()).unwrap();
    let take = Proof::Signed { desc: VkDesc::Signer(addr(&fence)), signature: fence.sign(&st.digest()).to_bytes() };
    let take = Leg { skip: 0, key: solana_key(&fenced), commitment: [2; 50], deltas, proof: take };
    assert_eq!(refused(send(&mut p, theft, vec![leg(at, &after, paid, good.clone()), take])), Refused::Leg);
    // The recipient, with another amount in the message than the leg moves.
    let less = transfer(&p, 3, at, RECIPIENT, paid - 1);
    assert!(proved(&p, &less, at, Move::Settle, &cell, &after, paid).is_none());
    assert_eq!((lamports(&p, &at), lamports(&p, &THIEF)), (paid as i128, 0));

    // The control.
    send(&mut p, honest, vec![leg(at, &after, paid, good)]).unwrap();
    assert_eq!((lamports(&p, &at), lamports(&p, &RECIPIENT)), (0, paid as i128));
    // It is settled once.
    let again = transfer(&p, 4, at, RECIPIENT, paid);
    assert!(proved(&p, &again, at, Move::Settle, &cell, &after, paid).is_none());
    let batch = p.finish();
    receive(&w, &w.chains[&chain], &batch, &pre).expect("another verifier accepts the batch");
}

#[test]
fn a_drain_is_held_and_not_called_clean() {
    // Nine tenths of what the vault held, to a new recipient.
    let cell = Cell::pending(RECIPIENT, 450 * SOL, 500 * SOL, true, 0, 100);
    let (w, mut n) = setup(&cell);
    let at = gate_of(&cell);
    let mut p = n.propose(&w, vec![]);
    let (after, paid) = gate::moved(&cell, Move::Settle, 0);
    assert_eq!((paid, after.unlock_at, after.released), (0, LOCK, false), "the network says suspicious");

    // Paying it now: no witness of a settlement, a release or a fallback.
    let pay = transfer(&p, 1, at, RECIPIENT, cell.amount);
    let clean = Cell { status: 2, released: true, ..cell.clone() };
    assert!(proved(&p, &pay, at, Move::Settle, &cell, &clean, cell.amount).is_none());
    assert!(proved(&p, &pay, at, Move::Release, &cell, &Cell { released: true, ..cell.clone() }, cell.amount).is_none());
    // The proof that it is held does not pay, whatever is written beside it.
    let m = touch(&p, 2, at);
    let held = proved(&p, &m, at, Move::Settle, &cell, &after, 0).expect("the verdict has a proof");
    let lie = GateProof { paid: cell.amount, ..held.clone() };
    assert_eq!(refused(send(&mut p, pay.clone(), vec![leg(at, &clean, cell.amount, lie)])), Refused::Leg);
    // Nor does an ordinary withdrawal's clean proof: this account's in this transaction, had it held that withdrawal.
    let other = ordinary();
    let (after2, paid2) = gate::moved(&other, Move::Settle, 0);
    let m2 = transfer(&p, 3, at, RECIPIENT, paid2);
    let st = p.leg_statement(&m2, solana_key(&at), after2.commitment(), gate::deltas_of(paid2)).unwrap();
    let there = LegStatement { before: other.commitment(), ..st };
    let clean2 = gate::prove(&there, Move::Settle, &other, &m2, E80, [7; 32]).expect("clean there");
    gate::verify(&there, &clean2, E80).expect("clean there");
    assert_eq!(refused(send(&mut p, m2, vec![leg(at, &after2, paid2, clean2)])), Refused::Leg);

    // The control: held, and paid once the review is over.
    send(&mut p, m, vec![leg(at, &after, 0, held)]).unwrap();
    assert_eq!(lamports(&p, &at), cell.amount as i128);
    let (last, paid) = gate::moved(&after, Move::Release, LOCK);
    wait(&mut p, LOCK - 1);
    assert!(proved(&p, &pay, at, Move::Release, &after, &last, paid).is_none(), "the review is not over");
    wait(&mut p, LOCK);
    let out = proved(&p, &pay, at, Move::Release, &after, &last, paid).expect("the review is over");
    send(&mut p, pay, vec![leg(at, &last, paid, out)]).unwrap();
    assert_eq!((lamports(&p, &at), lamports(&p, &RECIPIENT)), (0, cell.amount as i128));
}

#[test]
fn a_gate_without_a_verdict_lets_go() {
    let cell = Cell::pending(RECIPIENT, 60 * SOL, 500 * SOL, true, 0, 5);
    let (w, mut n) = setup(&cell);
    let at = gate_of(&cell);
    let mut p = n.propose(&w, vec![]);
    let m = touch(&p, 1, at);
    let (early, _) = gate::moved(&cell, Move::Fallback, 0);
    assert!(proved(&p, &m, at, Move::Fallback, &cell, &early, 0).is_none(), "the deadline is not past");
    wait(&mut p, 6);
    // Past it there is no settlement any more, clean or not.
    let pay = transfer(&p, 2, at, RECIPIENT, cell.amount);
    let clean = Cell { status: 2, released: true, ..cell.clone() };
    assert!(proved(&p, &pay, at, Move::Settle, &cell, &clean, cell.amount).is_none());
    // Anyone starts the review.
    let (under, _) = gate::moved(&cell, Move::Fallback, 6);
    assert_eq!(under.unlock_at, LOCK.max(6 + REVIEW));
    let f = proved(&p, &m, at, Move::Fallback, &cell, &under, 0).expect("a late withdrawal has its fallback");
    send(&mut p, m, vec![leg(at, &under, 0, f)]).unwrap();
    // And after it the recipient is paid; a thief is not.
    wait(&mut p, under.unlock_at);
    let (last, paid) = gate::moved(&under, Move::Release, under.unlock_at);
    let theft = transfer(&p, 3, at, THIEF, paid);
    assert!(proved(&p, &theft, at, Move::Release, &under, &last, paid).is_none());
    let out = proved(&p, &pay, at, Move::Release, &under, &last, paid).expect("the review is over");
    assert_eq!(refused(send(&mut p, theft, vec![leg(at, &last, paid, out.clone())])), Refused::Leg);
    send(&mut p, pay, vec![leg(at, &last, paid, out)]).unwrap();
    assert_eq!((lamports(&p, &at), lamports(&p, &RECIPIENT)), (0, cell.amount as i128));
}

/// Lean `kernel_fallback`: a message whose only account is the gate, which nobody signs, carries the fallback, and another verifier takes the batch.
#[test]
fn a_gate_starts_its_own_review() {
    let cell = Cell::pending(RECIPIENT, 60 * SOL, 500 * SOL, true, 0, 5);
    let (w, mut n) = setup(&cell);
    let at = gate_of(&cell);
    let (chain, pre) = (n.chain, n.state.commitment());
    let mut p = n.propose(&w, vec![]);
    wait(&mut p, 6);
    // Lean `gateMessage`.
    let alone = |p: &Proposer<'_>, nonce| message(p.chain(), nonce, &at, &[]);
    let m = alone(&p, 1);
    assert_eq!((m.len(), &m[..4], &m[4..36], &m[36..60]), (69, &[1, 0, 0, 1][..], &at[..], &p.chain().digest()[..24]));
    let (under, _) = gate::moved(&cell, Move::Fallback, 6);
    let f = proved(&p, &m, at, Move::Fallback, &cell, &under, 0).expect("a late withdrawal has its fallback");
    // The proof is of this transaction: under another number it is refused.
    let other = alone(&p, 2);
    assert_eq!(refused(p.transaction(other, vec![], vec![leg(at, &under, 0, f.clone())], [9; 32])), Refused::Leg);
    p.transaction(m, vec![], vec![leg(at, &under, 0, f)], [9; 32]).unwrap();
    assert_eq!(lamports(&p, &at), cell.amount as i128);
    let batch = p.finish();
    receive(&w, &w.chains[&chain], &batch, &pre).expect("another verifier accepts the batch");
}
