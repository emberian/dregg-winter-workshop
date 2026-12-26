// SPDX-License-Identifier: AGPL-3.0-or-later
//! An exit that is a call (`SolanaLift.Vault.Trampoline` -> `vault_node.so` `CLAIM (35)` -> external target CPI):
//! `vault_node.so` itself has zero self-CPI and zero arbitrary external CPI. Stateless `trampoline.so` verifies the
//! `solana-squared.call/v1` preimage, CPIs `vault_node.so`'s 5-account `CLAIM (35)` signed by `[SSQTRAMP, vault]`,
//! and then CPIs the external target program signed by `[SSQCALLR, vault, from]`.
use super::*;
use dsig_solana_wire::bridge_vault::*;
use dsig_solana_wire::claim_run::dg;
use dsig_solana_wire::ledger_run::{CALL, Crossing};

const TRAMPOLINE: Address = Address::new_from_array([98; 32]);
/// Who asked, in the ledger.
const FROM: [u8; 32] = [0x33; 32];
const PAID: u64 = 4_000_000;
/// What the address that signs has before.
const HAD: u64 = 2_000_000;

fn caller(b: &Both) -> Address {
    Address::find_program_address(&[CALLER_SEED, b.vault.as_ref(), &FROM], &TRAMPOLINE).0
}
fn home() -> Address {
    life::who(0x44)
}

fn setup() -> Both {
    let mut b = node::both();
    let tramp_so = std::env::var("LEAN_TRAMPOLINE_SO")
        .unwrap_or_else(|_| format!("{}/artifacts/trampoline.so", env!("CARGO_MANIFEST_DIR")));
    let tramp_bytes = std::fs::read(tramp_so).unwrap();
    for svm in [&mut b.lean, &mut b.older[1]] {
        svm.add_program(TRAMPOLINE, &tramp_bytes).unwrap();
    }
    b.vault_put(V_TRAMPOLINE_PROGRAM, TRAMPOLINE.as_ref());
    b
}

/// Send an instruction to `program` on both Lean LiteSVM layouts (direct-mapping and copied-buffer) and verify agreement.
fn send_lean(b: &mut Both, program: Address, accounts: Vec<AccountMeta>, data: Vec<u8>) -> Result<u64, Option<u64>> {
    let limit = Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data: [&[2][..], &1_400_000u32.to_le_bytes()].concat() };
    let ixs = [limit, Instruction { program_id: program, accounts: accounts.clone(), data }];
    let payer = b.payer.insecure_clone();
    let run = |svm: &mut LiteSVM| {
        svm.expire_blockhash();
        svm.send_transaction(Transaction::new_signed_with_payer(&ixs, Some(&payer.pubkey()), &[&payer], svm.latest_blockhash()))
    };
    let (now, older) = (run(&mut b.lean), run(&mut b.older[1]));
    both_layouts("lean", &ixs[1].data, &now, &older);
    for k in accounts.iter().map(|a| a.pubkey).chain([payer.pubkey(), b.vault]) {
        let [x, y] = [&b.lean, &b.older[1]].map(|svm| svm.get_account(&k).filter(|a| a.lamports != 0));
        assert!(x == y, "{k}: now {x:?}\nin the older layout {y:?}");
    }
    match now {
        Ok(m) => Ok(m.compute_units_consumed),
        Err(e) => {
            let log = e.meta.logs.join("\n");
            let prefix = format!("Program {program} failed: custom program error: 0x");
            let check = log.lines().find(|l| l.contains(" failed: ")).and_then(|l| u64::from_str_radix(l.strip_prefix(&prefix)?, 16).ok()?.checked_sub(1));
            assert!(b.quiet || check.is_some() || !log.contains("ccess violation"), "a fault that is no check's: {log}");
            Err(check)
        }
    }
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
    let tramp_pda = Address::find_program_address(&[TRAMPOLINE_SEED, b.vault.as_ref()], &TRAMPOLINE).0;
    let program = Address::new_from_array(asked[..32].try_into().unwrap());
    let mut accounts = life::claiming(b, batch, to);
    accounts.extend([ro(tramp_pda), ro(PROGRAM), ro(program)]);
    if let Some(c) = Call::read(asked) {
        accounts.extend(c.accounts().map(|(k, w)| AccountMeta { pubkey: Address::new_from_array(*k), is_signer: false, is_writable: w }));
    }
    (accounts, [&[TRAMPOLINE_OP][..], &claim, &FROM, asked].concat())
}

/// The account's address here gives `n` lamports to [`home`].
fn giving(told: bool, n: u64) -> (Both, Vec<AccountMeta>, Vec<u8>) {
    let mut b = setup();
    let from = caller(&b);
    b.put(from, SYSTEM, HAD, vec![]);
    let asked = call(SYSTEM, told, &[(from, true), (home(), true)], &moves(n));
    let (accounts, data) = exit(&mut b, from, &asked, PAID, 3, PAID + 5);
    (b, accounts, data)
}

#[test]
fn a_call_is_made_once_with_what_the_exit_paid() {
    for told in [false, true] {
        let (mut b, accounts, data) = giving(told, HAD + 1_000_000);
        let vault = b.get(&b.vault).lamports;
        let units = send_lean(&mut b, TRAMPOLINE, accounts.clone(), data.clone()).unwrap();
        assert_eq!((b.get(&caller(&b)).lamports, b.get(&home()).lamports), (PAID - 1_000_000, HAD + 1_000_000));
        assert_eq!((vault - b.get(&b.vault).lamports, life::of_vault(&b, V_CLAIMED)), (PAID, PAID));
        assert!(send_lean(&mut b, TRAMPOLINE, accounts, data).is_err(), "again");
        println!("a call with two accounts via trampoline.so, told {told}: {units} units");
    }
}

#[test]
fn a_program_that_refuses_leaves_the_exit() {
    let (mut b, accounts, data) = giving(false, HAD + PAID + 1);
    let was = [b.vault, accounts[1].pubkey, caller(&b)].map(|k| (k, b.get(&k)));
    assert!(send_lean(&mut b, TRAMPOLINE, accounts, data).is_err());
    was.iter().for_each(|(k, a)| assert!(b.get(k) == *a));
}

#[test]
fn nobody_else_makes_it_and_reentrancy_is_refused() {
    let (mut b, accounts, data) = giving(false, 1_000_000);
    // Direct opcode 81 on vault_node.so is gone (check 8).
    assert_eq!(send_lean(&mut b, PROGRAM, accounts.clone(), data.clone()), Err(Some(8)));
    // Plain 4-account or unsigned 5-account CLAIM (35) on vault_node.so cannot take a kCall exit.
    let mut claim = data[..1 + CLAIM_DATA].to_vec();
    claim[0] = CLAIM;
    for n in [4, 5] {
        assert!(send_lean(&mut b, PROGRAM, accounts[..n].to_vec(), claim.clone()).is_err());
    }
    // Reentrancy attempt targeting vault_node.so (PROGRAM) or trampoline.so (TRAMPOLINE) is refused.
    for target in [PROGRAM, TRAMPOLINE] {
        let mut b_re = setup();
        let asked = call(target, false, &[], &[0]);
        let (re_accts, re_data) = exit(&mut b_re, home(), &asked, PAID, 7, PAID);
        assert!(send_lean(&mut b_re, TRAMPOLINE, re_accts, re_data).is_err());
    }
    // Tampered `from` preimage is refused.
    let mut other = data.clone();
    other[1 + CLAIM_DATA] ^= 1;
    assert!(send_lean(&mut b, TRAMPOLINE, accounts.clone(), other).is_err());
    send_lean(&mut b, TRAMPOLINE, accounts, data).unwrap();
}

/// A call has as many accounts and as much data as there may be, or none, and the batch's last lamport closes its record.
#[test]
fn calls_of_every_size() {
    for (n, len, ok) in [(0usize, 0usize, true), (0, 512, true), (0, 513, false), (16, 12, true), (17, 12, false)] {
        let mut b = setup();
        let from = caller(&b);
        b.put(from, SYSTEM, HAD, vec![]);
        let accounts: Vec<(Address, bool)> = (0..n).map(|i| match i { 0 => (from, true), 1 => (home(), true), _ => (life::who(i as u8 + 0x50), i % 3 == 0) }).collect();
        let asked = if n == 0 { call(COMPUTE_BUDGET, true, &[], &vec![2; len]) } else { call(SYSTEM, true, &accounts, &moves(1_000_000)) };
        let to = life::who(0x45);
        let (accounts, data) = exit(&mut b, to, &asked, PAID, 255, PAID);
        let batch = accounts[1].pubkey;
        assert_eq!(send_lean(&mut b, TRAMPOLINE, accounts, data).is_ok(), ok, "{n} accounts, {len} bytes");
        if ok {
            assert_eq!((b.get(&to).lamports, b.get(&batch).lamports), (PAID, 0));
        }
    }
}

mod each {
    use super::*;

    fn check_mutants(told: bool, rounds: usize) {
        let (mut b, base_accounts, base_data) = giving(told, 1_000_000);
        b.quiet = true;
        let saved: Vec<(Address, Account)> = base_accounts
            .iter()
            .map(|a| a.pubkey)
            .chain([b.vault, caller(&b), home()])
            .filter(|k| ![PROGRAM, TRAMPOLINE, SYSTEM, COMPUTE_BUDGET].contains(k))
            .map(|k| (k, b.get(&k)))
            .collect();
        let mut seed = 0x51a7_72a4_0000_0001u64 ^ (told as u64);
        let mut next = || {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            (seed >> 33) as usize
        };
        for i in 0..rounds {
            for (k, a) in &saved {
                b.put(*k, a.owner, a.lamports, a.data.clone());
            }
            let (mut accts, mut data) = (base_accounts.clone(), base_data.clone());
            if i != 0 {
                match next() % 4 {
                    0 => {
                        let k = next() % data.len();
                        data[k] ^= 1 << (next() % 8);
                    }
                    1 => data.truncate(1 + (next() % data.len())),
                    2 => {
                        let x = next() % accts.len();
                        let y = next() % accts.len();
                        accts.swap(x, y);
                    }
                    _ => {
                        let idx = next() % saved.len();
                        let (k, mut a) = saved[idx].clone();
                        if !a.data.is_empty() {
                            let off = next() % a.data.len();
                            a.data[off] ^= 1 << (next() % 8);
                            b.put(k, a.owner, a.lamports, a.data);
                        }
                    }
                }
            }
            let res = send_lean(&mut b, TRAMPOLINE, accts, data);
            assert!(i != 0 || res.is_ok(), "baseline told={told}: {res:?}");
        }
    }

    #[test]
    fn a_call_with_a_change() {
        check_mutants(false, 250);
    }

    #[test]
    fn a_call_that_is_told_with_a_change() {
        check_mutants(true, 250);
    }
}
