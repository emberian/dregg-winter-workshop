// SPDX-License-Identifier: AGPL-3.0-or-later
//! Token accounts go down to an instance and come home (Lean `SolanaLift.Vault.Tokens`, `PanZk.Zkvm.TokenHomes`), with the token programs that a cluster has.
use super::*;
use dsig_solana_wire::claim_run::{TOKEN, TOKEN_2022, dg};
use dsig_solana_wire::crossing::*;
use dsig_solana_wire::ledger_run::{ACCOUNT, Crossing};

const MINT: Address = Address::new_from_array([0x31; 32]);
pub const HERS: Address = Address::new_from_array([0x32; 32]);
const CAROL: [u8; 32] = [0x34; 32];

fn token_bytes(mint: &Address, owner: &[u8], amount: u64) -> Vec<u8> {
    let mut d = vec![0; TOKEN_LEN];
    d[..32].copy_from_slice(mint.as_ref());
    d[32..64].copy_from_slice(owner);
    d[64..72].copy_from_slice(&amount.to_le_bytes());
    d[108] = 1;
    d
}
fn closable(mut d: Vec<u8>, by: &[u8; 32]) -> Vec<u8> {
    d[129] = 1;
    d[133..165].copy_from_slice(by);
    d
}
fn rent(b: &Both) -> u64 {
    b.lean.minimum_balance_for_rent_exemption(TOKEN_LEN)
}
fn hers() -> Vec<u8> {
    token_bytes(&MINT, crossing::alice().pubkey().as_ref(), 100)
}
fn reserve(b: &Both) -> Address {
    at(&[RESERVE_SEED, b.vault.as_ref(), MINT.as_ref()])
}
fn shell() -> Address {
    at(&[SHELL_SEED, HERS.as_ref()])
}

/// Alice has 100, in an account that has 500 lamports more than it needs.
pub fn new(program: [u8; 32]) -> Both {
    let mut b = node::legacy();
    let token = Address::new_from_array(program);
    let mut mint = vec![0; MINT_LEN];
    mint[0] = 1;
    mint[4..36].copy_from_slice(&CAROL);
    mint[36..44].copy_from_slice(&100u64.to_le_bytes());
    mint[45] = 1;
    b.put(MINT, token, 10_000_000, mint);
    let lamports = rent(&b) + 500;
    b.put(HERS, token, lamports, hers());
    b.put(crossing::alice().pubkey(), SYSTEM, 1_000_000_000, vec![]);
    b
}

pub fn sending(b: &Both, program: [u8; 32]) -> Vec<AccountMeta> {
    let owner = AccountMeta::new_readonly(crossing::alice().pubkey(), true);
    let record = crossing::deposit(b, word(&b.get(&b.vault).data, v::V_DEPOSITS));
    vec![rw(HERS), owner, by(b.payer.pubkey()), rw(shell()), rw(b.vault), rw(record), ro(SYSTEM), ro(MINT), rw(reserve(b)), ro(Address::new_from_array(program))]
}
pub fn send(b: &mut Both, program: [u8; 32]) -> crossing::Sent {
    let accounts = sending(b, program);
    b.send(&[], accounts, vec![SEND_TOKEN], &[&crossing::alice()])
}
pub fn fetching(b: &Both, program: [u8; 32]) -> Vec<AccountMeta> {
    vec![rw(HERS), rw(shell()), rw(b.payer.pubkey()), rw(b.vault), rw(reserve(b)), ro(Address::new_from_array(program))]
}
fn fetch(b: &mut Both, program: [u8; 32]) -> crossing::Sent {
    let accounts = fetching(b, program);
    b.send(&[], accounts, vec![FETCH_TOKEN], &[])
}
/// What left under `mark` lands as `data`, with `lamports`.
pub fn land(b: &mut Both, program: [u8; 32], mark: u64, data: &[u8], lamports: u64) -> crossing::Sent {
    let x = Crossing { to: dg(HERS.as_ref()), n: lamports, kind: ACCOUNT, data: marked(mark, &program, data) };
    let (batch, claim) = crossing::settled(b, &x, 2, lamports);
    let mut accounts = crossing::landing(b, batch, SYSTEM, &[]);
    (accounts[4], accounts[5]) = (rw(HERS), rw(shell()));
    b.send(&[], accounts, [&[LAND][..], &claim, &program, &[0], data].concat(), &[])
}
pub fn home() -> Both {
    let mut b = new(TOKEN);
    send(&mut b, TOKEN).unwrap();
    let (now, lamports) = (closable(token_bytes(&MINT, &CAROL, 70), &[0x36; 32]), rent(&b) + 900);
    land(&mut b, TOKEN, 0, &now, lamports).unwrap();
    b
}

#[test]
fn down_and_home_and_down_again() {
    for program in [TOKEN, TOKEN_2022] {
        let mut b = new(program);
        let (vault, need) = (b.vault, rent(&b));
        send(&mut b, program).unwrap();
        let there = b.get(&HERS).data;
        assert_eq!((word(&b.get(&reserve(&b)).data, 64), word(&there, 64), &there[32..64]), (100, 0, vault.as_ref()));
        assert_eq!(b.get(&shell()).data[S_PHASE], AWAY);
        assert!(send(&mut b, program).is_err() && fetch(&mut b, program).is_err());
        // It got another owner, somebody who may close it, and 900 lamports; 30 of its tokens are somebody's below.
        let now = closable(token_bytes(&MINT, &CAROL, 70), &[0x36; 32]);
        assert!(land(&mut b, program, 0, &token_bytes(&HERS, &CAROL, 70), need).is_err(), "another mint's");
        land(&mut b, program, 0, &now, need + 900).unwrap();
        fetch(&mut b, program).unwrap();
        let home = b.get(&HERS);
        assert_eq!((home.data, home.lamports), (now, need + 500 + 900));
        assert_eq!((word(&b.get(&reserve(&b)).data, 64), b.get(&shell()).lamports), (30, 0));
        // Hers again, it goes down again: the reserve is there.
        let t = Address::new_from_array(program);
        b.put(HERS, t, need, token_bytes(&MINT, crossing::alice().pubkey().as_ref(), 0));
        send(&mut b, program).unwrap();
        land(&mut b, program, 1, &token_bytes(&MINT, crossing::alice().pubkey().as_ref(), 30), need).unwrap();
        fetch(&mut b, program).unwrap();
        assert_eq!(word(&b.get(&reserve(&b)).data, 64), 0);
    }
}

#[test]
fn the_reserve_pays_what_it_has() {
    let mut b = new(TOKEN);
    send(&mut b, TOKEN).unwrap();
    let need = rent(&b);
    land(&mut b, TOKEN, 0, &token_bytes(&MINT, &CAROL, 101), need).unwrap();
    assert!(fetch(&mut b, TOKEN).is_err());
}

#[test]
fn what_could_not_be_given_back_does_not_leave() {
    let with = |at: usize, x: &[u8]| {
        let mut d = hers();
        d[at..at + x.len()].copy_from_slice(x);
        d
    };
    for (data, check) in [
        ([&hers()[..], &[2, 7, 0, 0, 0]].concat(), 710), (with(108, &[2]), 711), (with(109, &[1]), 712), (with(72, &[1]), 713), (closable(hers(), &CAROL), 714), (with(32, &CAROL), 716), (with(0, &CAROL), 717),
    ] {
        let mut b = new(TOKEN);
        b.put(HERS, Address::new_from_array(TOKEN), 10_000_000, data);
        assert_eq!(send(&mut b, TOKEN), Err(Some(check)));
    }
    let mut b = new(TOKEN);
    b.put(HERS, crossing::COUNTERS, 10_000_000, hers());
    assert_eq!(send(&mut b, TOKEN), Err(Some(705)));
    let mut b = new(TOKEN);
    let mut mint = b.get(&MINT).data;
    mint.resize(165, 0);
    b.put(MINT, Address::new_from_array(TOKEN), 10_000_000, mint);
    assert_eq!(send(&mut b, TOKEN), Err(Some(719)));
    b.vault_put(v::V_ENTRIES, &[1]);
    assert_eq!(send(&mut b, TOKEN), Err(Some(704)));
    // The other token program than the account's.
    let mut b = new(TOKEN);
    assert_eq!(send(&mut b, TOKEN_2022), Err(Some(706)));
}

/// The vault is frozen while the account is away. No batch took it in, and it comes back as it left; or one did, and it comes home as the last state has it, with another owner and fewer tokens. Then anybody gives it to its
/// token program again, once.
#[test]
fn a_token_account_leaves_a_dead_vault() {
    for program in [TOKEN, TOKEN_2022] {
        for taken in [false, true] {
            let mut b = new(program);
            let had = b.get(&HERS).lamports;
            send(&mut b, program).unwrap();
            let record = crossing::deposit(&b, 0);
            let lamports = word(&b.get(&record).data, v::D_AMOUNT);
            let payer = b.payer.pubkey();
            let now = if taken { closable(token_bytes(&MINT, &CAROL, 70), &[0x36; 32]) } else { hers() };
            let (accounts, data) = if taken {
                let key = dg(HERS.as_ref());
                let (state, opening) = crossing::state_of(1, &[[key, marked(0, &program, &now), [1, lamports, 0, 0], [0; 4], [0; 4], [0; 4]]]);
                crossing::settled_at(&mut b, &state, lamports);
                let places = at(&[v::ESCAPE_SEED, b.vault.as_ref(), &(key[0] as u32 >> v::ESCAPE_BITS).to_le_bytes()]);
                (vec![by(payer), rw(b.vault), rw(places), rw(HERS), rw(shell()), ro(SYSTEM), ro(SYSTEM)], [&[ESCAPE, 0, 0][..], &opening[0], &[0], &program, &[0], &now].concat())
            } else {
                (vec![rw(b.vault), rw(record), rw(payer), rw(HERS), rw(shell())], vec![RECLAIM])
            };
            assert_eq!(b.send(&[], accounts.clone(), data.clone(), &[]), Err(Some(14)), "while the vault goes on");
            b.vault_put(v::V_FROZEN, &[1]);
            assert!(fetch(&mut b, program).is_err(), "before it is home");
            b.send(&[], accounts.clone(), data.clone(), &[]).unwrap();
            assert!(b.send(&[], accounts, data, &[]).is_err(), "again");
            fetch(&mut b, program).unwrap();
            let home = b.get(&HERS);
            assert_eq!((home.data, home.owner, home.lamports), (now, Address::new_from_array(program), had), "taken in: {taken}");
            assert_eq!((word(&b.get(&reserve(&b)).data, 64), b.get(&shell()).lamports), (if taken { 30 } else { 0 }, 0));
        }
    }
}
