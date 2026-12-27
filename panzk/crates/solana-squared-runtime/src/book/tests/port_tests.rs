// SPDX-License-Identifier: AGPL-3.0-or-later
//! A wallet's native port as a node takes it: an account under the port's bound key, turns that its devices signed, and the proof
//! of each in the batch's own.

use panzk_zkvm::solana_squared::step::home_of;

use super::across_tests::settle_program;
use super::*;
use crate::book::port::{Call, Opening, REFUSED, SignedTurn, Terms, Tier, open};
use crate::programs::show;

const PAYEE: [u8; 32] = [9; 32];

struct Wallet {
    devices: [Keys; 3],
    terms: Terms,
    account: Root,
    /// What the account commits to now.
    at: Opening,
    nonce: u64,
}

impl Wallet {
    /// A wallet of three devices and the action that opens its account. One device pays 300,000 lamports at once and 500,000 in four
    /// slots, two pay 800,000 in them, one or two 2,000,000 ever, and a freeze lasts three slots.
    fn new() -> (Self, MempoolAction) {
        let devices = [61, 62, 63].map(|b| Keys::new([b; 32]));
        let terms = Terms {
            charter_hex: hex::encode([7; 32]), devices_hex: devices.each_ref().map(|k| show(&k.vk())), payee_hex: hex::encode(PAYEE),
            window: 4, per_tx: 300_000, hot: 500_000, standard: 800_000, freeze_for: 3, drawdown: 2_000_000,
        };
        let at = Opening { wallet_hex: hex::encode([1; 32]), ..Opening::default() };
        let (account, create) = open(&terms, &at, 0).unwrap();
        assert_eq!(account, home_of(&terms.policy().unwrap().key(&crate::book::port::shape().unwrap()).bound_vk(), None, &at.state().unwrap().commitment(), 0));
        (Wallet { devices, terms, account, at, nonce: 0 }, create)
    }

    /// A turn for the batch after `t`'s last, signed by the devices `by` where the port has a state after it.
    fn signed(&self, t: &Two, tier: Tier, debit: u64, fee: u64, by: &[usize]) -> SignedTurn {
        let mut s = SignedTurn {
            terms: self.terms.clone(), before: self.at.clone(), next_wallet_hex: hex::encode([self.nonce as u8 + 2; 32]), account_hex: show(&self.account),
            nonce: self.nonce, slot: t.state.ledger.slot + 1, tier, debit, fee, salt_hex: hex::encode([self.nonce as u8 + 40; 32]), signatures_hex: [None, None, None],
        };
        if let Ok(m) = s.turn(&t.member.inst).and_then(|turn| turn.message().map_err(why)) {
            for &i in by {
                s.signatures_hex[i] = Some(hex::encode(self.devices[i].sign(self.nonce, &m).unwrap().to_bytes()));
            }
        }
        s
    }

    /// The turn with its proof, and the wallet after it.
    fn proved(&mut self, t: &Two, tier: Tier, debit: u64, fee: u64, by: &[usize]) -> MempoolAction {
        let s = self.signed(t, tier, debit, fee, by);
        let call = s.prove(&t.member.inst, [self.nonce as u8 + 80; 32]).unwrap();
        eprintln!("{tier:?} by {by:?}: a proof of {} bytes", call.proof_hex.len() / 2);
        self.at = Opening::of(&s.turn(&t.member.inst).unwrap().after().unwrap());
        assert_eq!(call.commitment_hex, show(&self.at.state().unwrap().commitment()));
        self.nonce += 1;
        call.action().unwrap()
    }

    fn refused(&self, t: &Two, tier: Tier, debit: u64, fee: u64, by: &[usize]) {
        assert_eq!(self.signed(t, tier, debit, fee, by).prove(&t.member.inst, [3; 32]).unwrap_err(), REFUSED, "{tier:?} of {debit} by {by:?}");
    }
}

fn network(dir: &Path) -> (crate::cli::GeneratedCluster, Two) {
    let o = KeygenOptions { execution: L1ExecutionKind::in_room(crate::cli::ROOM), pool: false, max_seqs: 8, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.join("net")) };
    let made = generate_cluster_configs(&o).unwrap();
    let env = |n: u8| Env::new(&made.manifest, None, &dir.join(n.to_string())).unwrap();
    let t = Two::new(env(1), env(2), DeskState::genesis(&env(3), &made.manifest).unwrap());
    assert!(t.member.proved && t.member.claimless, "the network settles by L1's check of a proof");
    (made, t)
}

fn ok(a: &Assembled) -> Vec<bool> {
    a.results.iter().map(Result::is_ok).collect()
}

fn lamports(t: &Two, k: &Root) -> i128 {
    net(&t.state.ledger.get(k).unwrap().holds(), NATIVE)
}

/// The batch's proof takes in what shows the claim, and L1 is shown nothing beside it.
fn taken_in(t: &Two, a: &Assembled) {
    assert_eq!(a.proofs.len(), 1);
    assert!(crate::l1_shown::Shown::of(&t.member, a.batch.claims(), &a.proofs).unwrap().is_none());
    assert_eq!(crate::core::inside(&crate::core::taken_in(&a.proofs).collect::<Vec<_>>()).unwrap().len(), 1);
}

/// A wallet's life over seven batches, each made by one member and made again by another. What the port does not allow has no proof,
/// whoever signs it.
#[test]
fn a_wallet_pays_by_its_tiers_and_no_further() {
    let dir = tempfile::tempdir().unwrap();
    let (_made, mut t) = network(dir.path());
    let (mut w, create) = Wallet::new();
    assert_eq!(ok(&t.batch(&[(address_of(&w.account), 5_000_000)], vec![create], &[])), [true]);

    // One device pays within the cap of a payment. More than that it does not pay, and two devices' cap is not one's.
    w.refused(&t, Tier::Hot, 300_001, 1_000, &[0]);
    w.refused(&t, Tier::Standard, 300_001, 1_000, &[0]);
    // Nor does a turn that nobody signed, or that the device of another place signed for the first.
    w.refused(&t, Tier::Hot, 250_000, 1_000, &[]);
    let mut other = w.signed(&t, Tier::Hot, 250_000, 1_000, &[1]);
    other.signatures_hex.swap(0, 1);
    assert_eq!(other.prove(&t.member.inst, [4; 32]).unwrap_err(), REFUSED);
    let pay = w.proved(&t, Tier::Hot, 250_000, 1_000, &[0]);
    let a = t.batch(&[], vec![pay.clone()], &[]);
    assert_eq!(ok(&a), [true], "{:?}", a.results);
    taken_in(&t, &a);
    assert_eq!(a.tape.exits, [Crossing::value(key_of(&PAYEE), 249_000)]);
    assert_eq!(lamports(&t, &w.account), 4_750_000);
    assert_eq!(t.commitment(&w.account), wide(&w.at.state().unwrap().commitment()));
    // The same turn again is for a slot that is over and a count that the account went past.
    assert_eq!(ok(&t.batch(&[], vec![pay], &[])), [false]);

    // The window has 250,000 of one device's 500,000: 250,001 more is past it, and two devices pay it.
    w.refused(&t, Tier::Hot, 250_001, 1_000, &[2]);
    w.refused(&t, Tier::Standard, 250_001, 1_000, &[2]);
    let pay = w.proved(&t, Tier::Standard, 250_001, 1_000, &[1, 2]);
    let a = t.batch(&[], vec![pay], &[]);
    assert_eq!(ok(&a), [true], "{:?}", a.results);
    taken_in(&t, &a);
    assert_eq!(lamports(&t, &w.account), 4_499_999);

    // Any one device freezes the wallet. Then neither one nor two pay, and nobody freezes it again while it lasts.
    let freeze = w.proved(&t, Tier::Freeze, 0, 0, &[2]);
    let a = t.batch(&[], vec![freeze], &[]);
    assert_eq!(ok(&a), [true], "{:?}", a.results);
    taken_in(&t, &a);
    assert!(a.tape.exits.is_empty());
    assert_eq!(w.at.frozen_until, t.state.ledger.slot + 3);
    w.refused(&t, Tier::Hot, 1_000, 100, &[0]);
    w.refused(&t, Tier::Standard, 1_000, 100, &[0, 1]);
    w.refused(&t, Tier::Freeze, 0, 0, &[0]);
    // Two devices do not do what three do.
    w.refused(&t, Tier::Cold, 4_000_000, 1_000, &[0, 1]);
    w.refused(&t, Tier::Thaw, 0, 0, &[1, 2]);

    // All three pay the pinned address all of it, through the freeze and past every cap: 4,499,999 is over what one or two may ever pay.
    let all = lamports(&t, &w.account) as u64;
    let sweep = w.proved(&t, Tier::Cold, all, 1_000, &[0, 1, 2]);
    let a = t.batch(&[], vec![sweep], &[]);
    assert_eq!(ok(&a), [true], "{:?}", a.results);
    taken_in(&t, &a);
    assert_eq!(a.tape.exits, [Crossing::value(key_of(&PAYEE), all - 1_000)]);
    assert_eq!(lamports(&t, &w.account), 0);

    // The port has no change of devices. Whoever replaces one opens another wallet with the new key and pays into it from the
    // pinned address, as this deposit does.
    let devices = [61, 62, 99].map(|b| Keys::new([b; 32]));
    let terms = Terms { devices_hex: devices.each_ref().map(|k| show(&k.vk())), ..w.terms.clone() };
    let (next, create) = open(&terms, &Opening { wallet_hex: hex::encode([1; 32]), ..Opening::default() }, 0).unwrap();
    assert_ne!(next, w.account);
    assert_eq!(ok(&t.batch(&[(address_of(&next), all - 1_000)], vec![create], &[])), [true]);
    let mut w = Wallet { devices, terms, account: next, at: Opening { wallet_hex: hex::encode([1; 32]), ..Opening::default() }, nonce: 0 };
    let pay = w.proved(&t, Tier::Hot, 100_000, 1_000, &[2]);
    let a = t.batch(&[], vec![pay], &[]);
    assert_eq!(ok(&a), [true], "{:?}", a.results);
    taken_in(&t, &a);
}

/// A proof is of one turn. With it the node takes no other debit, address, count or state, and no other account.
#[test]
fn a_proof_of_one_turn_moves_nothing_else() {
    let dir = tempfile::tempdir().unwrap();
    let (_made, mut t) = network(dir.path());
    let (w, create) = Wallet::new();
    // A second wallet of the same devices, with another charter and so another key.
    let (other, create_other) = open(&Terms { charter_hex: hex::encode([8; 32]), ..w.terms.clone() }, &w.at, 0).unwrap();
    assert_eq!(ok(&t.batch(&[(address_of(&w.account), 5_000_000), (address_of(&other), 5_000_000)], vec![create, create_other], &[])), [true, true]);
    let call = w.signed(&t, Tier::Hot, 250_000, 1_000, &[0]).prove(&t.member.inst, [5; 32]).unwrap();
    let mut state = w.at.clone();
    state.wallet_hex = hex::encode([6; 32]);
    // Each alone, as a node tries an action before it takes it: what the proof does not state is refused for that.
    let (moves, place) = ("program proof does not authorize this leg", "bound program proof place mismatch");
    let wrong = [
        (Call { debit: 250_001, ..call.clone() }, moves),
        (Call { debit: 249_999, ..call.clone() }, moves),
        (Call { fee: 2_000, ..call.clone() }, place),
        (Call { payee_hex: Some(hex::encode([8; 32])), ..call.clone() }, place),
        (Call { nonce: 1, ..call.clone() }, place),
        (Call { salt_hex: hex::encode([77; 32]), ..call.clone() }, place),
        (Call { commitment_hex: show(&state.state().unwrap().commitment()), ..call.clone() }, moves),
        (Call { account_hex: show(&other), ..call.clone() }, "unregistered bound program"),
    ];
    let mut probe = Draft::new(&mut t.sequencer, &t.state, &[]).unwrap();
    for (c, why) in &wrong {
        let e = probe.offer(&mut t.sequencer, c.action().unwrap().into()).unwrap_err();
        assert!(e.contains(why), "{e}, and not: {why}");
    }
    drop(probe);
    let a = t.batch(&[], vec![call.action().unwrap()], &[]);
    assert_eq!(ok(&a), [true], "{:?}", a.results);
    assert_eq!(a.proofs.len(), 1);
    assert_eq!((lamports(&t, &w.account), lamports(&t, &other)), (4_750_000, 5_000_000));
    // A turn that pays nothing names no address, and one that pays names one.
    assert!(Call { payee_hex: None, ..call.clone() }.action().is_err());
    assert!(Call { debit: 0, fee: 0, ..call.clone() }.action().is_err());
    assert!(Call { fee: call.debit, ..call }.action().is_err());
}

/// The first batch of a network opens a wallet and takes a turn of it. The batch's proof is closed over the turn's (lane 18), folded
/// to the root that L1 reads, and the vault's program checks that and pays the pinned address.
fn settles(tier: Tier, debit: u64, by: &[usize]) {
    let dir = tempfile::tempdir().unwrap();
    let (made, mut t) = network(dir.path());
    let (mut w, create) = Wallet::new();
    let turn = w.proved(&t, tier, debit, 1_000, by);
    let a = t.batch(&[(address_of(&w.account), 5_000_000)], vec![create, turn], &[]);
    assert_eq!(ok(&a), [true, true], "{:?}", a.results);
    assert_eq!(a.tape.exits, [Crossing::value(key_of(&PAYEE), debit - 1_000)]);
    assert_eq!(lamports(&t, &w.account), 5_000_000 - debit as i128);
    settle_program(dir, made.keys_dir, made.manifest, &t, &a);
}

#[test]
#[ignore = "proves the recursive closing and the root, and runs the proof-checking vault"]
fn one_device_pays_within_its_cap_under_the_vault_proof() {
    settles(Tier::Hot, 250_000, &[0]);
}

#[test]
#[ignore = "proves the recursive closing and the root, and runs the proof-checking vault"]
fn three_devices_pay_past_every_cap_under_the_vault_proof() {
    settles(Tier::Cold, 4_999_000, &[0, 1, 2]);
}
