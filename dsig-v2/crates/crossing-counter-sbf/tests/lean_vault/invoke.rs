// SPDX-License-Identifier: AGPL-3.0-or-later
//! An exit that is a call (Lean `SolanaLift.Vault.Invoke`): its lamports are paid to whom it names, and then the program that an account of the ledger asked for is called, signed for that account. The System program
//! is the one called here: it moves what was just paid from the address that signs for the account.
use super::*;
use dsig_solana_wire::bridge_vault::*;
use dsig_solana_wire::claim_run::dg;
use dsig_solana_wire::ledger_run::{CALL, Crossing};

/// Who asked, in the ledger.
const FROM: [u8; 32] = [0x33; 32];
const PAID: u64 = 4_000_000;
/// What the address that signs has before.
const HAD: u64 = 2_000_000;

fn caller(b: &Both) -> Address {
    at(&[CALLER_SEED, b.vault.as_ref(), &FROM])
}
fn home() -> Address {
    life::who(0x44)
}

/// A call: the program, whether it is told whose it is, its accounts with whether each is written, its data.
fn call(program: Address, told: bool, accounts: &[(Address, bool)], data: &[u8]) -> Vec<u8> {
    let mut c = [program.as_ref(), &[told as u8, accounts.len() as u8]].concat();
    accounts.iter().for_each(|(k, w)| c.extend([k.as_ref(), &[*w as u8]].concat()));
    [c, data.to_vec()].concat()
}
fn moves(n: u64) -> Vec<u8> {
    [&2u32.to_le_bytes()[..], &n.to_le_bytes()].concat()
}

/// The exit number `index` of a batch is `asked` with `n` lamports for `to`, and the batch has `left` to pay.
fn exit(b: &mut Both, to: Address, asked: &[u8], n: u64, index: u32, left: u64) -> (Vec<AccountMeta>, Vec<u8>) {
    let (batch, claim) = crossing::settled(b, &Crossing { to: dg(to.as_ref()), n, kind: CALL, data: call_digest(&FROM, asked) }, index, left);
    let invoker = at(&[b"SSQINVOK", b.vault.as_ref()]);
    let program = Address::new_from_array(asked[..32].try_into().unwrap());
    let mut accounts = life::claiming(b, batch, to);
    accounts.extend([ro(invoker), ro(PROGRAM), ro(program)]);
    if let Some(c) = Call::read(asked) {
        accounts.extend(c.accounts().map(|(k, w)| AccountMeta { pubkey: Address::new_from_array(*k), is_signer: false, is_writable: w }));
    }
    (accounts, [&[INVOKE][..], &claim, &FROM, asked].concat())
}

/// The account's address here gives `n` lamports to [`home`].
fn giving(told: bool, n: u64) -> (Both, Vec<AccountMeta>, Vec<u8>) {
    let mut b = node::both();
    let from = caller(&b);
    b.put(from, SYSTEM, HAD, vec![]);
    let asked = call(SYSTEM, told, &[(from, true), (home(), true)], &moves(n));
    let (accounts, data) = exit(&mut b, from, &asked, PAID, 3, PAID + 5);
    (b, accounts, data)
}

#[test]
fn a_call_is_made_once_with_what_the_exit_paid() {
    for told in [false, true] {
        // More than it had before.
        let (mut b, accounts, data) = giving(told, HAD + 1_000_000);
        let vault = b.get(&b.vault).lamports;
        let units = b.send(&[], accounts.clone(), data.clone(), &[]).unwrap();
        assert_eq!((b.get(&caller(&b)).lamports, b.get(&home()).lamports), (PAID - 1_000_000, HAD + 1_000_000));
        assert_eq!((vault - b.get(&b.vault).lamports, life::of_vault(&b, V_CLAIMED)), (PAID, PAID));
        assert!(b.send(&[], accounts, data, &[]).is_err(), "again");
        println!("a call with two accounts, told {told}: {units} units");
    }
}

#[test]
fn a_program_that_refuses_leaves_the_exit() {
    let (mut b, accounts, data) = giving(false, HAD + PAID + 1);
    let was = [b.vault, accounts[1].pubkey, caller(&b)].map(|k| (k, b.get(&k)));
    assert!(b.send(&[], accounts, data, &[]).is_err());
    was.iter().for_each(|(k, a)| assert!(b.get(k) == *a));
}

#[test]
fn nobody_else_makes_it() {
    let (mut b, accounts, data) = giving(false, 1_000_000);
    // By a plain claim, by the payment alone, and for another who asked.
    let mut claim = data[..1 + CLAIM_DATA].to_vec();
    assert!(b.send(&[], accounts[..5].to_vec(), claim.clone(), &[]).is_err());
    claim[0] = CLAIM;
    for n in [4, 5] {
        assert!(b.send(&[], accounts[..n].to_vec(), claim.clone(), &[]).is_err());
    }
    let mut other = data.clone();
    other[1 + CLAIM_DATA] ^= 1;
    assert!(b.send(&[], accounts.clone(), other, &[]).is_err());
    b.send(&[], accounts, data, &[]).unwrap();
}

/// A call has as many accounts and as much data as there may be, or none, and the batch's last lamport closes its record.
#[test]
fn calls_of_every_size() {
    for (n, len, ok) in [(0usize, 0usize, true), (0, 512, true), (0, 513, false), (16, 12, true), (17, 12, false)] {
        let mut b = node::both();
        let from = caller(&b);
        b.put(from, SYSTEM, HAD, vec![]);
        // The compute budget's program takes whatever it is given.
        let accounts: Vec<(Address, bool)> = (0..n).map(|i| match i { 0 => (from, true), 1 => (home(), true), _ => (life::who(i as u8 + 0x50), i % 3 == 0) }).collect();
        let asked = if n == 0 { call(COMPUTE_BUDGET, true, &[], &vec![2; len]) } else { call(SYSTEM, true, &accounts, &moves(1_000_000)) };
        let to = life::who(0x45);
        let (accounts, data) = exit(&mut b, to, &asked, PAID, 255, PAID);
        let batch = accounts[1].pubkey;
        assert_eq!(b.send(&[], accounts, data, &[]).is_ok(), ok, "{n} accounts, {len} bytes");
        if ok {
            assert_eq!((b.get(&to).lamports, b.get(&batch).lamports), (PAID, 0));
        }
    }
}

mod each {
    use super::*;
    use crate::mutants::{Case, mutants};
    fn making(told: bool) -> Case {
        let (b, accounts, data) = giving(told, 1_000_000);
        Case { before: vec![], accounts, data, signers: vec![], from: None, b }
    }
    #[test]
    fn a_call_with_a_change() {
        mutants("a_call", || making(false), 700);
    }
    #[test]
    fn a_call_that_is_told_with_a_change() {
        mutants("a_call_that_is_told", || making(true), 700);
    }
}
