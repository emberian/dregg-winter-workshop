// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the settled ledger has is told to who asks, and whose accounts cross to it (Lean `SolanaLift.Vault.Calls`).
use super::*;
use dsig_solana_wire::bridge_vault::READ;
use dsig_solana_wire::claim_run::{self as run, bytes, dg};
use dsig_solana_wire::crossing::{MOVER, MOVER_SEED, strict_elf};
use dsig_solana_wire::semvm::settle;
use dsig_solana_wire::places::{LEVELS, climb, digit, element, place};
use dsig_solana_wire::ledger_run::{Dg, ZERO, chain_from, compress, wide};

/// What both programs answer.
fn told(b: &mut Both, data: Vec<u8>) -> Result<Vec<u8>, Option<u64>> {
    let accounts = vec![ro(b.vault)];
    b.send(&[], accounts.clone(), data.clone(), &[])?;
    let limit = Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data: [&[2][..], &1_400_000u32.to_le_bytes()].concat() };
    let ix = Instruction { program_id: PROGRAM, accounts, data };
    let payer = b.payer.insecure_clone();
    let [rust, lean, older @ ..] = b.each().map(|svm| {
        svm.expire_blockhash();
        svm.send_transaction(Transaction::new_signed_with_payer(&[limit.clone(), ix.clone()], Some(&payer.pubkey()), &[&payer], svm.latest_blockhash())).unwrap().return_data.data
    });
    assert_eq!(rust, lean);
    assert_eq!(older, [&rust[..], &lean]);
    Ok(lean)
}

fn vault_at(state: &[u8; 50]) -> Both {
    let mut b = Both::new();
    b.vault_put(v::V_STATE, state);
    b.vault_put(v::V_INBOX, &3u64.to_le_bytes());
    b.vault_put(v::V_SEQ, &41u64.to_le_bytes());
    b
}

/// A ledger that has done a transaction of `n` accounts, and what shows it.
pub fn done(n: u8) -> (Both, Vec<u8>, Dg) {
    let (acc, reg, top, salt, pay): (Dg, Dg, Dg, Dg, Dg) = ([1; 4], [2; 4], [5, 6, 7, 8], [9; 4], [10; 4]);
    let touched: Vec<Dg> = (0..n as u64).map(|i| [i + 11; 4]).collect();
    let tx = touched.iter().fold(compress(&ZERO, &compress(&salt, &pay)), |t, a| compress(&t, a));
    let sibs: Vec<Dg> = (0..LEVELS as u64).map(|l| [l + 3; 4]).collect();
    let root = climb::<()>(digit(&place(&tx), 0), element(&tx), |l| Ok(sibs[l])).unwrap();
    let a = chain_from(ZERO, &[acc, root, [top[1], 3, 0, 0]]);
    let state = wide(&chain_from(ZERO, &[a, reg, [top[0], top[2], top[3], 0]]));
    let words = |l: &[Dg]| -> Vec<u8> { l.iter().flat_map(|x| *bytes(x)).collect() };
    let data = [&[READ, 1][..], &words(&[acc, reg, top, salt, pay]), &[n], &words(&touched), &1u64.to_le_bytes(), &words(&sibs)].concat();
    (vault_at(&state), data, salt)
}
pub fn an_account() -> (Both, Vec<u8>, Vec<u8>) {
    let rec = [[9, 1, 1, 1], [2; 4], [1, 50, 0, 0], [4; 4], [5; 4], [6; 4]];
    let (state, opening) = crossing::state_of(3, &[rec]);
    (vault_at(&state), [&[READ, 0][..], &opening[0]].concat(), rec.iter().flat_map(|x| *bytes(x)).collect())
}

#[test]
fn an_account_of_the_ledger_is_told() {
    let (mut b, data, rec) = an_account();
    assert_eq!(told(&mut b, data.clone()).unwrap(), [&41u64.to_le_bytes()[..], &rec].concat());
    for k in (2..data.len()).step_by(97) {
        let mut d = data.clone();
        d[k] ^= 1;
        assert!(told(&mut b, d).is_err(), "byte {k}");
    }
    assert_eq!(told(&mut b, [&data[..], &[0]].concat()), Err(Some(767)));
    assert_eq!(told(&mut b, data[..data.len() - 1].to_vec()), Err(Some(338)));
    assert_eq!(told(&mut b, data[..289].to_vec()), Err(Some(340)));
    assert_eq!((told(&mut b, vec![READ, 2]), told(&mut b, vec![READ])), (Err(Some(766)), Err(Some(764))));
    // In a frozen vault too.
    b.vault_put(v::V_FROZEN, &[1]);
    told(&mut b, data).unwrap();
}

#[test]
fn a_message_that_ran_is_told() {
    for n in [0, 1, 7, 20] {
        let (mut b, data, salt) = done(n);
        assert_eq!(told(&mut b, data.clone()).unwrap(), [&41u64.to_le_bytes()[..], bytes(&salt)].concat());
        for k in (2..data.len()).step_by(89) {
            let mut d = data.clone();
            d[k] ^= 1;
            assert!(told(&mut b, d).is_err(), "byte {k}");
        }
        assert_eq!(told(&mut b, [&data[..], &[0]].concat()), Err(Some(761)));
    }
}

// --- Programs whose accounts cross ---

const CLAIMS: Address = Address::new_from_array([77; 32]);
const SEALED: Address = Address::new_from_array([79; 32]);

fn movers(b: &Both) -> Vec<AccountMeta> {
    let loader = b.get(&crossing::COUNTERS).owner;
    let code = Address::find_program_address(&[crossing::COUNTERS.as_ref()], &loader).0;
    let record = at(&[MOVER_SEED, b.vault.as_ref(), crossing::COUNTERS.as_ref()]);
    vec![by(b.payer.pubkey()), ro(b.vault), ro(CLAIMS), ro(SEALED), ro(crossing::COUNTERS), ro(code), rw(record), ro(SYSTEM)]
}

/// A vault that trusts its committee for what its ledger is, whose authority says that the counters cross.
pub fn moving() -> (Both, Vec<AccountMeta>, Vec<u8>) {
    let mut b = crossing::new();
    let accounts = movers(&b);
    b.put(accounts[6].pubkey, SYSTEM, 0, vec![]);
    (b, accounts, vec![MOVER])
}

/// A vault that names its ledger, claims that were opened for it, and the counters' program as that ledger has it.
pub fn moving_by_the_ledger() -> (Both, Vec<AccountMeta>, Vec<u8>) {
    let (mut b, accounts, _) = moving();
    let elf = b.get(&accounts[5].pubkey).data[45..].to_vec();
    let (code, ro, entry) = strict_elf(&elf).unwrap();
    let key = dg(crossing::COUNTERS.as_ref());
    let tail = [ro, &vec![0; ro.len().next_multiple_of(8) - ro.len()]].concat();
    let head: Vec<u8> = [run::PROGRAM_MAGIC, key[0], key[1], key[2], key[3], 3, entry, code.len() as u64 / 8, ro.len() as u64].iter().flat_map(|w| w.to_le_bytes()).collect();
    let words = [&head[..], code, &tail].concat();
    let digest = [0x5e; 32];
    let sealed = [&b"WPRGVK01"[..], &[1; 32], &digest, &[1, 0, 0, 0], &(words.len() as u32 + 4).to_le_bytes(), &[0; 4], &[0xff; 4], &words].concat();
    b.put(SEALED, PROGRAM, 1_000_000_000, sealed);
    // An account of claims (`claim_run::Head`): of the vault, a ledger's name, a rent, two programs.
    let (inst, keys): (Dg, _) = ([21, 22, 23, 24], [[8u8; 32], [9; 32]].concat());
    let mut c = vec![0; run::HEAD + 2_000];
    let mut word = |i: usize, x: &[u8]| c[8 * i..8 * i + x.len()].copy_from_slice(x);
    word(0, &run::MAGIC.to_le_bytes());
    word(5, b.vault.as_ref());
    word(9, bytes(&inst));
    word(430, &run::RENT[..16]);
    word(433, &2u64.to_le_bytes());
    word(434, &[4; 32]);
    word(438, crossing::COUNTERS.as_ref());
    word(450, &digest);
    word(454, &digest);
    b.put(CLAIMS, PROGRAM, 1_000_000_000, c);
    b.vault_put(v::V_EXECUTION, &settle::name(&H, &inst, &keys));
    (b, accounts, [&[MOVER][..], &keys].concat())
}

#[test]
fn who_opened_the_vault_says_whose_accounts_cross() {
    let (mut b, accounts, data) = moving();
    let mut strangers = accounts.clone();
    strangers[0] = by(crossing::alice().pubkey());
    assert_eq!(b.send(&[], strangers, data.clone(), &[&crossing::alice()]), Err(Some(806)));
    b.vault_put(v::V_ENTRIES, &[1]);
    assert_eq!(b.send(&[], accounts.clone(), data.clone(), &[]), Err(Some(773)));
    b.vault_put(v::V_ENTRIES, &[0]);
    // A program that somebody may still change.
    let (code, whole) = (accounts[5].pubkey, b.get(&accounts[5].pubkey));
    let mut open = whole.data.clone();
    open[12] = 1;
    b.put(code, whole.owner, whole.lamports, open);
    assert_eq!(b.send(&[], accounts.clone(), data.clone(), &[]), Err(Some(779)));
    b.put(code, whole.owner, whole.lamports, whole.data);
    b.send(&[], accounts.clone(), data.clone(), &[]).unwrap();
    assert_eq!(b.get(&accounts[6].pubkey).data, MOVER_SEED);
    assert!(b.send(&[], accounts, data, &[]).is_err(), "once");
}

#[test]
fn the_ledger_says_whose_accounts_cross() {
    let (mut b, accounts, data) = moving_by_the_ledger();
    let mut keys = data.clone();
    keys[5] ^= 1;
    assert_eq!(b.send(&[], accounts.clone(), keys, &[]), Err(Some(783)));
    // Claims of another vault, a program under another seal, less rent; another program sealed, another version, entry, code and read-only data.
    let end = b.get(&SEALED).data.len() - 9;
    for (k, at, check) in [(CLAIMS, 40, 782), (CLAIMS, 8 * 454, 789), (SEALED, 72, 787), (SEALED, 40, 789), (SEALED, 96, 788), (SEALED, 128, 792), (SEALED, 136, 799), (SEALED, 160, 802)] {
        let whole = b.get(&k);
        let mut d = whole.data.clone();
        d[at] ^= 1;
        b.put(k, whole.owner, whole.lamports, d);
        assert_eq!(b.send(&[], accounts.clone(), data.clone(), &[]), Err(Some(check)), "{at}");
        b.put(k, whole.owner, whole.lamports, whole.data);
    }
    let whole = b.get(&SEALED);
    let mut d = whole.data.clone();
    d[end] ^= 1;
    b.put(SEALED, whole.owner, whole.lamports, d);
    assert!(b.send(&[], accounts.clone(), data.clone(), &[]).is_err());
    b.put(SEALED, whole.owner, whole.lamports, whole.data);
    b.send(&[], accounts.clone(), data.clone(), &[]).unwrap();
}
