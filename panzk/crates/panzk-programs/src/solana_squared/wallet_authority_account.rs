// SPDX-License-Identifier: AGPL-3.0-or-later
//! The fixed three-device, native-lamport port of a charter account.
//! The host wallet checks its full private state separately. This child
//! checks the port rules, including the actual recipient and amount, and
//! authenticates both wallet commitments with independent Step keys.
//! Register only the descriptor emitted for this book.
use std::sync::OnceLock;

use dsig_solana_wire::ledger_run::Crossing;

use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::verifier_machine::Descriptor;
use super::step::claims::Claim;
use super::step::closing::{Place, ProvenKey, ProvenLeg, Shown};
use super::step::last_wire::{LastOpening, LastWireProof};
use super::step::{Auth, Keys, LIMIT, Moves, Root, Signature, StepError, StepLeg, Transaction, chain, sig_ok, tx_of};

pub const SHAPE: &str = "wallet-authority";

pub fn book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let b = SemVmProgram::from_lean_state_book_bytes(include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/wallet_authority_port.semstate"))
            .expect("emit the wallet authority book");
        assert_eq!(b.state_abi(), Some(StateAbi { nargs: 4, nouts: 17 }));
        b
    })
}

#[derive(Clone, Debug)]
pub struct Policy {
    pub charter: Root,
    pub devices: [Root; 3],
    pub payee: Root,
    pub window: u64,
    pub per_tx: u64,
    pub hot: u64,
    pub standard: u64,
    pub freeze_for: u64,
    /// Lifetime hot and standard outflow ceiling in lamports. Deposits never replenish it.
    pub drawdown: u64,
}

impl Policy {
    fn words(&self) -> [Root; 7] {
        let [a, b, c] = self.devices;
        [self.charter, a, b, c, self.payee, [self.window, self.per_tx, self.hot, self.standard], [self.freeze_for, self.drawdown, 0, 0]]
    }

    pub fn terms(&self) -> Root {
        chain(&self.words())
    }

    pub fn key(&self, descriptor: &Descriptor) -> ProvenKey {
        ProvenKey { terms: self.terms(), shapes: vec![descriptor.digest()], asset: 0 }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct State {
    pub wallet: Root,
    pub slot: u64,
    pub frozen_until: u64,
    pub spent: u64,
    pub times: Root,
    pub amounts: Root,
}

impl State {
    fn words(&self) -> [Root; 4] {
        [self.wallet, [self.slot, self.frozen_until, self.spent, 0], self.times, self.amounts]
    }

    pub fn commitment(&self) -> Root {
        chain(&self.words())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u64)]
pub enum Action {
    Hot, Standard, Cold, Freeze, Thaw,
}

#[derive(Clone, Debug)]
pub struct Turn {
    pub policy: Policy,
    pub before: State,
    pub next_wallet: Root,
    pub account: Root,
    pub instance: Root,
    pub nonce: u64,
    pub slot: u64,
    pub action: Action,
    /// Total debit, including the fee.
    pub amount: u64,
    pub fee: u64,
    pub salt: Root,
}

impl Turn {
    fn operation(&self) -> Root {
        [self.nonce, self.slot, self.action as u64, self.amount]
    }

    pub fn after(&self) -> Result<State, StepError> {
        let p = &self.policy;
        let [a, b, c] = p.devices;
        let mut s = self.before.clone();
        let limited = matches!(self.action, Action::Hot | Action::Standard);
        if a == b || b == c || a == c || p.window == 0 || p.freeze_for == 0
            || [self.slot, self.amount, p.window, p.freeze_for, p.per_tx, p.hot, p.standard, p.drawdown, s.spent].iter().any(|&n| n >= LIMIT)
            || s.slot > self.slot || ((limited || self.action == Action::Freeze) && self.slot < s.frozen_until)
            || s.times.iter().any(|t| *t > self.slot) || s.amounts.iter().any(|v| *v >= LIMIT)
            || s.spent > p.drawdown || (limited && s.spent + self.amount > p.drawdown) {
            return Err(StepError::Refused);
        }
        match self.action {
            Action::Freeze | Action::Thaw => {
                if self.amount != 0 || self.fee != 0 { return Err(StepError::Refused); }
                s.frozen_until = if self.action == Action::Freeze { self.slot + p.freeze_for } else { 0 };
            }
            Action::Cold => {
                if self.amount <= self.fee { return Err(StepError::Refused); }
            }
            Action::Standard | Action::Hot => {
                let recent = |i: usize| if self.slot < s.times[i] + p.window { s.amounts[i] } else { 0 };
                let hot = self.action == Action::Hot;
                let cap = if hot { p.hot } else { p.standard };
                if self.amount <= self.fee || recent(0) != 0 || (hot && self.amount > p.per_tx)
                    || recent(1) + recent(2) + recent(3) + self.amount > cap {
                    return Err(StepError::Refused);
                }
                s.times.rotate_left(1);
                s.amounts.rotate_left(1);
                s.times[3] = self.slot;
                s.amounts[3] = self.amount;
                s.spent += self.amount;
            }
        }
        s.wallet = self.next_wallet;
        s.slot = self.slot;
        Ok(s)
    }

    fn exits(&self) -> Vec<Crossing> {
        if self.amount == 0 { vec![] } else { vec![Crossing::value(self.policy.payee, self.amount.saturating_sub(self.fee))] }
    }

    pub fn transaction(&self) -> Result<Transaction, StepError> {
        let commitment = self.after()?.commitment();
        let moves = Moves::lamports(-(self.amount as i64));
        let leg = StepLeg { key: self.account, commitment, moves, auth: Auth::ClaimedFor(self.nonce) };
        Ok(Transaction { salt: self.salt, legs: vec![leg], exits: self.exits(), fee: self.fee, ..Default::default() })
    }

    pub fn claim(&self, descriptor: &Descriptor) -> Result<Claim, StepError> {
        let tx = self.transaction()?;
        Ok(Claim::Leg {
            tx: tx.digest(), key: self.account, commitment: tx.legs[0].commitment, moves: tx.legs[0].moves,
            before: self.before.commitment(), vk: self.policy.key(descriptor).bound_vk(), nonce: self.nonce, slot: self.slot,
        })
    }

    /// Approve only after checking this turn against the device's own wallet.
    /// Each Step key must keep its own durable nonce log.
    pub fn message(&self) -> Result<Root, StepError> {
        let tx = tx_of(&self.salt, &self.exits(), std::iter::once(self.account));
        Ok(chain(&[[0x5741504f52543031, 0, 0, 0], self.policy.terms(), self.instance, self.account,
            self.before.commitment(), self.after()?.commitment(), self.operation(), tx]))
    }

    fn arena(&self, signatures: &[Option<Signature>; 3]) -> Result<Vec<u64>, StepError> {
        self.witness(&self.message()?, signatures)
    }

    /// The program's witness of the turn, whose devices signed `message`.
    fn witness(&self, message: &Root, signatures: &[Option<Signature>; 3]) -> Result<Vec<u64>, StepError> {
        let mut words = self.policy.words().as_flattened().to_vec();
        words.extend_from_slice(self.before.words().as_flattened());
        words.extend_from_slice([self.next_wallet, self.account, self.instance, self.operation(), self.salt].as_flattened());
        let mut cell = 20 * 2;
        for (sig, key) in signatures.iter().zip(&self.policy.devices) {
            if let Some(sig) = sig {
                if !sig_ok(key, self.nonce, message, sig) { return Err(StepError::Refused); }
                let path = cell + 2 * sig.shown.len() as u64;
                words.extend([1, sig.salt, cell, path]);
                cell = path + 2 * sig.path.len() as u64;
            } else {
                words.extend([0; 4]);
            }
        }
        words.extend([self.fee, 0, 0, 0]);
        for sig in signatures.iter().flatten() {
            words.extend_from_slice(sig.shown.as_flattened());
            words.extend_from_slice(sig.path.as_flattened());
        }
        Ok(words)
    }

    fn execute(&self, arena: Vec<u64>) -> Result<SemExecution, StepError> {
        let e = book().execute_with_args(0, 0, 0, &self.policy.terms(), 1 << 32, self.before.commitment(), arena)?;
        let tx = self.transaction()?;
        let place = Place { tx: tx.digest(), nonce: self.nonce, slot: self.slot, key: self.account, inst: self.instance };
        let mut expected = vec![0, tx.legs[0].moves.lamports as u64, 0];
        expected.extend(place.outs());
        if e.statement.outcome != SemOutcome::Ok || e.statement.settled_root != tx.legs[0].commitment || e.statement.outs != expected {
            return Err(StepError::Refused);
        }
        Ok(e)
    }

    pub fn run(&self, signatures: &[Option<Signature>; 3]) -> Result<SemExecution, StepError> {
        self.execute(self.arena(signatures)?)
    }

    fn proof(&self, signatures: &[Option<Signature>; 3], entropy: [u8; 32]) -> Result<LastWireProof, StepError> {
        Ok(LastWireProof::of(book(), self.run(signatures)?, LastOpening::ROOM, room(), entropy)?)
    }

    /// Supply the installed descriptor, pinned when the account is opened.
    pub fn prove(&self, signatures: &[Option<Signature>; 3], shape: Descriptor, entropy: [u8; 32]) -> Result<Discharge, StepError> {
        let proof = self.proof(signatures, entropy)?;
        let claim = self.claim(&shape)?;
        let key = self.policy.key(&shape);
        Ok(Discharge { claim, leg: ProvenLeg { key, shape, proof } })
    }
}

pub struct Discharge {
    pub claim: Claim,
    pub leg: ProvenLeg,
}

impl Discharge {
    pub fn shown(&self) -> Shown<'_> {
        Shown::Bound(&self.claim, &self.leg)
    }
}

fn full() -> Result<SemExecution, StepError> {
    let keys = [41, 42, 43].map(|i| Keys::new([i; 32]));
    let policy = Policy {
        charter: [1; 4], devices: keys.each_ref().map(Keys::vk), payee: [5; 4],
        window: 10, per_tx: 2, hot: 4, standard: 8, freeze_for: 3, drawdown: 10,
    };
    let turn = Turn {
        policy, before: State::default(), next_wallet: [6; 4], account: [7; 4], instance: [8; 4],
        nonce: 0, slot: 1, action: Action::Cold, amount: 1, fee: 0, salt: [9; 4],
    };
    let m = turn.message()?;
    turn.run(&keys.each_ref().map(|k| k.sign(0, &m)))
}

pub fn room() -> &'static SemTileCounts {
    static ROOM: OnceLock<SemTileCounts> = OnceLock::new();
    ROOM.get_or_init(|| SemTileCounts::of(&full().expect("three signed device approvals")))
}

pub fn shape_files() -> Result<Vec<(&'static str, String)>, StepError> {
    Ok(LastWireProof::of(book(), full()?, LastOpening::ROOM, room(), [0; 32])?.files()?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solana_squared::step::{Batch, Ledger, home_of};

    #[test]
    fn wallet_authority_port() {
        let keys = [91, 92, 93].map(|b| Keys::new([b; 32]));
        let policy = Policy { devices: keys.each_ref().map(Keys::vk), charter: [10; 4], payee: [11; 4],
            window: 10, per_tx: 5, hot: 6, standard: 10, freeze_for: 3, drawdown: 12 };
        let mut t = Turn { policy, before: State::default(), next_wallet: [12; 4], account: [13; 4], instance: [14; 4],
            nonce: 0, slot: 1, action: Action::Hot, amount: 4, fee: 1, salt: [15; 4] };
        let sign = |t: &Turn, n: usize| {
            let m = t.message().unwrap();
            std::array::from_fn(|i| if i < n { keys[i].sign(t.nonce, &m) } else { None })
        };
        let hot = sign(&t, 1);
        let e = t.run(&hot).unwrap();
        let single = SemTileCounts::of(&e);
        assert!(single.fits(room()));
        assert_eq!(single.activations[2], 32);
        println!("Hot {single:?}, three devices {:?}", room());
        // Bypass the host-side signature check and feed the changed
        // witness to the emitted program itself.
        let arena = t.arena(&hot).unwrap();
        for word in [4, 16, 28, 44, 48, 52, 56, 57, 58, 59, 60, 64, 76, 80] {
            let mut bad = arena.clone();
            bad[word] ^= 1;
            assert!(t.execute(bad).is_err(), "word {word}");
        }
        let mut batch = Batch::new(t.instance, &Ledger::default());
        batch.tick();
        let vk = ProvenKey { shapes: vec![[17; 4]], terms: t.policy.terms(), asset: 0 }.bound_vk();
        batch.register(vk).unwrap();
        let before = t.before.commitment();
        let account = home_of(&vk, None, &before, 0);
        batch.deposit(account, 25).unwrap();
        assert_eq!(batch.create(vk, None, before, 0).unwrap(), account);
        t.account = account;
        t.nonce = 1;
        let tx = t.transaction().unwrap();
        // Fee is determined by flow conservation, outside tx.digest().
        let mut changed = tx.clone();
        changed.fee += 1;
        assert_eq!(changed.digest(), tx.digest());
        let mut wrong = batch.clone();
        assert!(wrong.transaction(&changed).and_then(|_| wrong.run()).is_err());
        batch.transaction(&tx).unwrap();
        let [claim] = batch.claims() else { panic!("a single bound claim") };
        let exec = t.run(&sign(&t, 1)).unwrap();
        assert_eq!(exec.statement.outs[3..], Place::of(&t.instance, claim).unwrap().outs());
        assert_eq!(tx.exits, [Crossing::value(t.policy.payee, 3)]);
        batch.run().unwrap();

        t.before = t.after().unwrap();
        t.nonce = 2;
        assert!(t.after().is_err(), "sliding cap");
        t.action = Action::Standard;
        let standard = sign(&t, 2);
        assert!(t.run(&[standard[0].clone(), None, None]).is_err());
        t.run(&standard).unwrap();
        t.before = t.after().unwrap();
        t.nonce = 3;
        t.action = Action::Freeze;
        t.amount = 0;
        t.fee = 0;
        t.run(&sign(&t, 1)).unwrap();
        t.before = t.after().unwrap();
        assert!(t.after().is_err(), "a device cannot prolong a freeze");
        t.nonce = 4;
        t.action = Action::Cold;
        t.amount = 14;
        let all = sign(&t, 3);
        assert!(t.run(&[all[0].clone(), all[1].clone(), None]).is_err());
        t.run(&all).unwrap();
        assert_eq!(t.after().unwrap().spent, 8);
        t.nonce = 5;
        t.action = Action::Hot;
        t.slot = 11;
        t.amount = 5;
        assert!(t.after().is_err(), "past lifetime drawdown");
        t.amount = 4;
        t.run(&sign(&t, 1)).unwrap();
    }

    /// Whether the emitted program takes the turn as it is, where nothing checks it before: the devices `by` sign what the program
    /// makes of it, so only the program's own rules are left to refuse it.
    fn taken(t: &Turn, keys: &[Keys; 3], by: &[usize]) -> bool {
        let mut after = t.before.clone();
        match t.action {
            Action::Freeze => after.frozen_until = t.slot + t.policy.freeze_for,
            Action::Thaw => after.frozen_until = 0,
            Action::Cold => {}
            Action::Hot | Action::Standard => {
                after.times.rotate_left(1);
                after.amounts.rotate_left(1);
                (after.times[3], after.amounts[3]) = (t.slot, t.amount);
                after.spent += t.amount;
            }
        }
        (after.wallet, after.slot) = (t.next_wallet, t.slot);
        let tx = tx_of(&t.salt, &t.exits(), std::iter::once(t.account));
        let m = chain(&[[0x5741504f52543031, 0, 0, 0], t.policy.terms(), t.instance, t.account, t.before.commitment(), after.commitment(), t.operation(), tx]);
        let signatures = std::array::from_fn(|i| by.contains(&i).then(|| keys[i].sign(t.nonce, &m)).flatten());
        let arena = t.witness(&m, &signatures).unwrap();
        let took = book().execute_with_args(0, 0, 0, &t.policy.terms(), 1 << 32, t.before.commitment(), arena)
            .is_ok_and(|e| e.statement.outcome == SemOutcome::Ok && e.statement.settled_root == after.commitment());
        // The devices' own check of a turn says the same, where the turn has the signatures of its tier.
        if took {
            assert_eq!(t.after().unwrap(), after);
        } else if by.len() == 3 {
            assert!(t.after().is_err());
        }
        took
    }

    /// Turns that real devices signed and that the terms forbid, each beside the nearest turn that they allow.
    #[test]
    fn the_program_refuses_what_the_terms_forbid() {
        let keys = [71, 72, 73].map(|b| Keys::new([b; 32]));
        let policy = Policy { devices: keys.each_ref().map(Keys::vk), charter: [20; 4], payee: [21; 4],
            window: 10, per_tx: 5, hot: 8, standard: 12, freeze_for: 3, drawdown: 20 };
        let turn = |before: &State, slot: u64, action: Action, amount: u64, fee: u64| Turn {
            policy: policy.clone(), before: before.clone(), next_wallet: [22; 4], account: [23; 4], instance: [24; 4],
            nonce: 0, slot, action, amount, fee, salt: [25; 4],
        };
        let fresh = State::default();
        let paid = turn(&fresh, 1, Action::Hot, 5, 1).after().unwrap();
        let spent = State { spent: 18, slot: 50, ..State::default() };
        let frozen = State { frozen_until: 10, slot: 7, ..State::default() };
        let later = State { times: [0, 0, 0, 9], amounts: [0, 0, 0, 1], ..State::default() };
        use Action::*;
        let cases: [(&State, u64, Action, u64, u64, &[usize], bool); 35] = [
            // One device pays the cap of a payment and no more, and any one of the three does.
            (&fresh, 1, Hot, 5, 1, &[0], true),
            (&fresh, 1, Hot, 6, 1, &[0], false),
            (&fresh, 1, Hot, 5, 1, &[2], true),
            (&fresh, 1, Hot, 5, 1, &[], false),
            // A payment pays the address something.
            (&fresh, 1, Hot, 2, 2, &[0], false),
            // Two pay the window's cap and no more, and one does not pay what two may.
            (&fresh, 1, Standard, 12, 1, &[0, 1], true),
            (&fresh, 1, Standard, 12, 1, &[0, 2], true),
            (&fresh, 1, Standard, 13, 1, &[0, 1], false),
            (&fresh, 1, Standard, 12, 1, &[1], false),
            // What was paid counts for a window, and not after it.
            (&paid, 2, Hot, 3, 1, &[0], true),
            (&paid, 2, Hot, 4, 1, &[0], false),
            (&paid, 10, Hot, 4, 1, &[0], false),
            (&paid, 11, Hot, 4, 1, &[0], true),
            (&paid, 2, Standard, 7, 1, &[0, 1], true),
            (&paid, 2, Standard, 8, 1, &[0, 1], false),
            // One or two devices pay 20 ever. All three pay past it.
            (&spent, 100, Hot, 2, 1, &[0], true),
            (&spent, 100, Hot, 3, 1, &[0], false),
            (&spent, 100, Standard, 3, 1, &[0, 1], false),
            (&spent, 100, Cold, 3, 1, &[0, 1, 2], true),
            (&fresh, 1, Cold, 30, 1, &[0, 1, 2], true),
            (&fresh, 1, Cold, 30, 1, &[0, 1], false),
            // While it is frozen neither one nor two pay, nobody freezes again, and all three pay or end it.
            (&frozen, 8, Hot, 2, 1, &[0], false),
            (&frozen, 8, Standard, 2, 1, &[0, 1], false),
            (&frozen, 8, Freeze, 0, 0, &[0], false),
            (&frozen, 8, Cold, 2, 1, &[0, 1, 2], true),
            (&frozen, 8, Thaw, 0, 0, &[0, 1, 2], true),
            (&frozen, 8, Thaw, 0, 0, &[0, 1], false),
            (&frozen, 10, Hot, 2, 1, &[0], true),
            (&frozen, 10, Freeze, 0, 0, &[1], true),
            // No turn is before the wallet's last, or before a payment that it counts.
            (&frozen, 6, Cold, 2, 1, &[0, 1, 2], false),
            (&later, 5, Hot, 2, 1, &[0], false),
            // All three pay the address something, and end a freeze with nothing.
            (&fresh, 1, Cold, 2, 2, &[0, 1, 2], false),
            (&frozen, 8, Thaw, 1, 0, &[0, 1, 2], false),
            // A freeze moves nothing.
            (&fresh, 1, Freeze, 1, 0, &[0], false),
            (&fresh, 1, Freeze, 0, 0, &[0], true),
        ];
        for (i, (before, slot, action, amount, fee, by, allowed)) in cases.into_iter().enumerate() {
            assert_eq!(taken(&turn(before, slot, action, amount, fee), &keys, by), allowed, "case {i}: {action:?} of {amount} at {slot} by {by:?}");
        }
    }

    #[test]
    fn wallet_authority_last_wire() {
        let exec = full().unwrap();
        let mut proof = LastWireProof::of(book(), exec, LastOpening::ROOM, room(), [59; 32]).unwrap();
        proof.verify().unwrap();
        proof.statement.outs[7] ^= 1;
        assert!(proof.verify().is_err());
    }
}
