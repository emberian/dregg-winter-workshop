// SPDX-License-Identifier: AGPL-3.0-or-later
//! A native port has two ways out of a frozen vault, on one count: all three devices take what is left (op 39), and one or
//! two go on within their limits by the proofs of the port's own program (ops 35 to 38). Here both run on one account, in
//! every order. The consent runs, receipts, shares and counts are the programs' own. Only the starting ledger and, as in the
//! tests beside, the verifier's word that a turn's proof is good are put there: which turns the port's program proves is its own matter.
use super::*;
use crate::port::{buffer, freeze, issue, pay, run, step, submit};
use dsig_solana_wire::escape_item::port::{Exit, SHAPE, key};
use dsig_solana_wire::ledger_run::home_of;

const TURN: u64 = 1_500_000;
const SALT: Dg = [7; 4];

struct Both {
    h: ProgHarness,
    devices: [step::Keys; 3],
    account: Dg,
    vk: Dg,
    policy: Dg,
    terms: [Dg; 7],
    state: [Dg; 4],
    /// The commitment and the count of the port's program after its last turn.
    at: (Dg, u64),
}

impl Both {
    fn new() -> Self {
        let devices = [31, 32, 33].map(|i| step::Keys::new([i; 32]));
        let [a, b, c] = devices.each_ref().map(step::Keys::vk);
        let terms = [[11; 4], a, b, c, dg(TO.as_ref()), [3, 1, 3, 9], [20, 40, 0, 0]];
        let vk = key(&terms);
        let state = [[14; 4], [4, 0, 1, 0], ZERO, ZERO];
        let cm = chain_from(ZERO, &state);
        let account = home_of(&vk, None, &chain_from(ZERO, &[[13; 4], ZERO, ZERO, ZERO]), 0);
        let rec = [account, vk, [5, 6, 0, 0], ZERO, cm, [1, HELD, 0, 0]];
        let h = ProgHarness::at_inbox(&[rec], [0x55; 32], true, false, 0);
        let mut it = Self { h, devices, account, vk, policy: chain_from(ZERO, &terms), terms, state, at: (cm, 6) };
        it.on(freeze);
        it
    }

    /// The same machine and vault, for the helpers of the three devices.
    fn on<R>(&mut self, f: impl FnOnce(&mut Net) -> R) -> R {
        let h = &mut self.h;
        let svm = std::mem::replace(&mut h.svm, LiteSVM::new());
        let mut n = Net { svm, payer: h.payer.insecure_clone(), vault: h.vault, root: h.root, opened: h.opened.clone(), salt: h.salt };
        let r = f(&mut n);
        (h.svm, h.salt) = (n.svm, n.salt);
        r
    }

    fn open_generic(&mut self) {
        let (k, policy) = (self.account, self.policy);
        self.h.init_program_asset(0, &k, &chain_from(ZERO, &[SHAPE]), &policy, 0, false, &pins()).unwrap();
    }

    /// A turn of the port's program: its receipt, or the check that refused it.
    fn turn(&mut self, amount: u64) -> Result<(Address, u64), Option<u32>> {
        let (k, (before, nonce)) = (self.account, self.at);
        let after = [0x700 + nonce, 1, 2, 3];
        let slot = 100 + WIND + 1;
        let tx = direct_tx(&SALT, &k, TO.as_array(), &[0; 32], 0, amount, 0);
        let said = BoundLegStatement {
            inst: *self.h.vault.as_array(), account: *bytes(&k), vk: *bytes(&self.vk), before: *bytes(&before), after: *bytes(&after), nonce,
            tx: *bytes(&tx), slot: SLOT + (slot - 100), pay_sol: amount, asset: 0, pay_tok: 0,
        };
        let proof = self.h.put_bound_receipt(&said);
        let payer = self.h.payer.insecure_clone();
        let (_, receipt, _, _) = self.h.submit_leg(&payer, &k, nonce, proof, &TO, slot, &SALT, MODE_DIRECT_EXIT, None)?;
        self.at = (after, nonce + 1);
        Ok((receipt, nonce))
    }

    fn paid(&mut self, (receipt, nonce): (Address, u64)) {
        let k = self.account;
        self.h.escape_sol(receipt, &k, nonce, &TO).unwrap();
    }

    /// The three devices sign now. What comes back issues and pays with those signatures whenever it is asked to.
    fn three_sign(&mut self) -> Three {
        let (vault, root, opening) = (self.h.vault, self.h.root, self.h.opened[0].clone());
        let (terms, state) = (self.terms, self.state);
        let devices = self.devices.clone();
        let (buf, runs) = self.on(|n| {
            let e = Exit::open(vault.as_array(), &root, 0, &opening, terms, state).unwrap();
            (buffer(n, &e.payload()), devices.each_ref().map(|k| run(n, &e, k, vault, true)))
        });
        Three { opening, buf, runs }
    }

    /// Issue and pay in one transaction, or only issue.
    fn three(&mut self, t: &Three, and_pay: bool) -> Result<Instruction, Option<u32>> {
        let (vault, root, terms, state) = (self.h.vault, self.h.root, self.terms, self.state);
        self.on(|n| {
            let e = Exit::open(vault.as_array(), &root, 0, &t.opening, terms, state).unwrap();
            let op = issue(n, &e, t.buf, t.runs);
            let mut all = vec![op.clone()];
            if and_pay { all.push(pay(n, &op, account_id(&H, &e.account), TO)); }
            submit(n, all).map(|_| op)
        })
    }

    fn pay_three(&mut self, op: &Instruction) -> Sent {
        let id = account_id(&H, &self.account);
        self.on(|n| { let p = pay(n, op, id, TO); submit(n, vec![p]) })
    }

    /// What the payee has, and that the vault's reserve went down by just that.
    fn out(&mut self) -> u64 {
        self.on(|n| {
            let got = n.svm.get_account(&TO).map_or(0, |a| a.lamports);
            assert_eq!(v::VaultV3::from_bytes(&n.data(&n.vault)).unwrap().sol_reserve, RESERVE - got);
            got
        })
    }

    fn counted(&self) -> u64 {
        let c = self.h.count_pda(bytes(&self.account));
        self.h.svm.get_account(&c).map_or(0, |a| u64::from_le_bytes(a.data[8..16].try_into().unwrap()))
    }
}

struct Three { opening: Vec<u8>, buf: Address, runs: [Address; 3] }

/// The dispatcher's case: whoever has one stolen device sends a payment after the three have signed. Their signatures take the rest.
#[test]
fn a_payment_in_between_does_not_spend_the_three_signatures() {
    let mut b = Both::new();
    b.open_generic();
    let signed = b.three_sign();
    for _ in 0..2 {
        let one = b.turn(TURN).unwrap();
        b.paid(one);
    }
    assert_eq!((b.out(), b.counted()), (2 * TURN, 2 * TURN));
    b.three(&signed, true).unwrap();
    assert_eq!((b.out(), b.counted()), (HELD, HELD));
    assert_eq!(b.three(&signed, true).map(|_| ()), Err(Some(22)));
    assert_eq!(b.turn(1).map(|_| ()), Err(Some(1741)));
    assert_eq!((b.out(), b.counted()), (HELD, HELD));
}

/// Issued by both before either is paid, and paid in the other order.
#[test]
fn receipts_of_both_ways_never_pay_more_than_the_balance() {
    let mut b = Both::new();
    b.open_generic();
    let signed = b.three_sign();
    let one = b.turn(TURN).unwrap();
    let rest = b.three(&signed, false).unwrap();
    // The program's own steps that were open before the three came have nothing more to give.
    assert_eq!(b.turn(1).map(|_| ()), Err(Some(1741)));
    b.pay_three(&rest).unwrap();
    assert_eq!(b.out(), HELD - TURN);
    b.paid(one);
    assert_eq!((b.out(), b.counted()), (HELD, HELD));
    // A receipt that was lost is had again for the same amount, though the count is full, and is paid no second time.
    let k = b.account;
    b.on(|n| n.close(rest.accounts[1].pubkey));
    let again = b.three(&signed, false).unwrap();
    assert_eq!(b.pay_three(&again), Err(Some(22)));
    assert_eq!((b.out(), b.counted()), (HELD, HELD));
    let _ = k;
}

/// A receipt of the three that was never paid is had again for what it was, and not for what the count would leave now.
#[test]
fn a_lost_receipt_keeps_its_amount() {
    let mut b = Both::new();
    b.open_generic();
    let one = b.turn(TURN).unwrap();
    b.paid(one);
    let signed = b.three_sign();
    let lost = b.three(&signed, false).unwrap();
    b.on(|n| n.close(lost.accounts[1].pubkey));
    b.three(&signed, true).unwrap();
    assert_eq!((b.out(), b.counted()), (HELD, HELD));
}

#[test]
fn nothing_left_has_a_word_of_its_own() {
    let mut b = Both::new();
    b.open_generic();
    let all = b.turn(HELD).unwrap();
    b.paid(all);
    let signed = b.three_sign();
    assert_eq!(b.three(&signed, true).map(|_| ()), Err(Some(1761)));
    assert_eq!((b.out(), b.counted()), (HELD, HELD));
}

/// The three first, and the program's steps opened only after.
#[test]
fn the_program_has_nothing_after_the_three() {
    let mut b = Both::new();
    let signed = b.three_sign();
    b.three(&signed, true).unwrap();
    b.open_generic();
    assert_eq!(b.turn(TURN).map(|_| ()), Err(Some(1741)));
    assert_eq!((b.out(), b.counted()), (HELD, HELD));
}
