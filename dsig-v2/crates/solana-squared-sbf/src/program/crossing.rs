// SPDX-License-Identifier: AGPL-3.0-or-later
//! Accounts that go down to a vault's instance and come home ([`crate::crossing`], Lean `PanZk.Zkvm.AccountHomes`).

use super::bridge::{CLAIM_DATA, Entry, deposit_of, enqueue, frozen, leave_place, live, pay, take_exit, vault_of};
use super::*;
use dsig_solana_accounts::credit;
use crate::bridge_vault::{
    D_AMOUNT, D_INDEX, D_KIND, D_PAYER, V_AUTHORITY, V_DEPOSITED, V_DEPOSITS, V_ESCAPED, V_EXECUTION, V_EXITED, V_INBOX, V_LAST_BATCH, V_NAMESPACE, V_RECLAIMED, V_STATE,
    V_TAKEN, V_WINDOW, VAULT_LEN,
};
use crate::claim_run::{self, Reader, bytes, dg};
use crate::crossing::*;
use crate::ledger_run::{ACCOUNT, BACK as GIVEN_BACK};
use crate::semvm::settle;
use pinocchio::{
    Resize,
    sysvars::{Sysvar, rent::Rent},
};
use pinocchio_system::instructions::Transfer;

const DENIED: ProgramError = ProgramError::MissingRequiredSignature;
const SHORT: ProgramError = ProgramError::InsufficientFunds;

/// `BPFLoaderUpgradeab1e11111111111111111111111`, whose programs are fixed once nobody has their upgrade authority.
const LOADER: Address = Address::new_from_array([
    2, 168, 246, 145, 78, 136, 161, 176, 226, 16, 21, 62, 247, 99, 174, 43, 0, 194, 185, 61, 22, 193, 36, 210, 192, 83, 122, 16, 4, 128, 0, 0,
]);
/// The bytes of a program's code account before its ELF.
const PROGRAM_DATA: usize = 45;

/// The program `owner` signs, by its address for that.
fn signs(signer: &AccountView, owner: &Address, bump: u8) -> ProgramResult {
    if signer.is_signer() && Address::create_program_address(&[SIGNER_SEED, &[bump]], owner).as_ref() == Ok(signer.address()) { Ok(()) } else { Err(DENIED) }
}

fn is_at(record: &AccountView, seeds: &[&[u8]], id: &Address) -> bool {
    record.address() == &Address::find_program_address(seeds, id).0
}

/// What a shell says, but for the data.
struct Shell {
    vault: [u8; 32],
    owner: Address,
    payer: [u8; 32],
    lander: [u8; 32],
    growth: u64,
    mark: u64,
    phase: u8,
}

/// The shell of the account `key`: only [`take`] makes an account at its address, and only for `key`.
fn shell_of(id: &Address, shell: &AccountView, key: &AccountView) -> Result<Shell, ProgramError> {
    if !shell.owned_by(id) {
        return Err(STATE);
    }
    let s = shell.try_borrow()?;
    if s.len() < S_DATA || &s[..8] != SHELL_SEED || &s[S_KEY..S_OWNER] != key.address().as_ref() {
        return Err(STATE);
    }
    let at = |i: usize| -> [u8; 32] { s[i..i + 32].try_into().expect("32 bytes") };
    Ok(Shell {
        vault: at(S_VAULT),
        owner: Address::new_from_array(at(S_OWNER)),
        payer: at(S_PAYER),
        lander: at(S_LANDER),
        growth: rd_u64(&s, S_GROWTH),
        mark: rd_u64(&s, S_MARK),
        phase: s[S_PHASE],
    })
}

fn put_u64(b: &mut [u8], at: usize, v: u64) {
    b[at..at + 8].copy_from_slice(&v.to_le_bytes());
}

fn debit(from: &mut AccountView, amount: u64) -> ProgramResult {
    from.set_lamports(from.lamports().checked_sub(amount).ok_or(SHORT)?);
    Ok(())
}

/// Data: the bump of the program's signing address. Accounts: the account, that address (signer), payer (signer), shell, vault, the record that the
/// program's accounts cross to it, system program.
#[inline(never)]
fn take(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [key, signer, payer, shell, vault, mover, system] = a else { return Err(BAD) };
    let &[bump] = data else { return Err(BAD) };
    let owner = key.owner();
    signs(signer, &owner, bump)?;
    live(id, vault)?;
    if system.address() != &pinocchio_system::ID || key.executable() || !key.is_writable() || key.data_len() > MAX_DATA {
        return Err(BAD);
    }
    if !mover.owned_by(id) || !is_at(mover, &[MOVER_SEED, vault.address().as_ref(), owner.as_ref()], id) {
        return Err(STATE);
    }
    let len = S_DATA + key.data_len();
    // One shell an account: this fails where there is one.
    create_pda_funded(id, payer, shell, &[SHELL_SEED, key.address().as_ref()], len, len)?;
    let mut s = shell.try_borrow_mut()?;
    s[..8].copy_from_slice(SHELL_SEED);
    s[S_VAULT..S_KEY].copy_from_slice(vault.address().as_ref());
    s[S_KEY..S_OWNER].copy_from_slice(key.address().as_ref());
    s[S_OWNER..S_PAYER].copy_from_slice(owner.as_ref());
    s[S_PAYER..S_LANDER].copy_from_slice(payer.address().as_ref());
    s[S_PHASE] = TAKEN;
    s[S_DATA..].copy_from_slice(&key.try_borrow()?);
    Ok(())
}

/// The program gave the account up: it is the bridge's and empty. Accounts: the account, payer (signer), shell, vault, the record of the deposit,
/// system program.
#[inline(never)]
fn seal(id: &Address, a: &mut [AccountView]) -> ProgramResult {
    let [key, payer, shell, vault, record, system] = a else { return Err(BAD) };
    let s = shell_of(id, shell, key)?;
    if s.phase != TAKEN || &s.vault != vault.address().as_array() || !key.owned_by(id) || key.data_len() != 0 || system.address() != &pinocchio_system::ID {
        return Err(STATE);
    }
    let amount = key.lamports();
    let mark = rd_u64(&live(id, vault)?, V_DEPOSITS);
    let x = marked(mark, s.owner.as_array(), &shell.try_borrow()?[S_DATA..]);
    let mut to = [0; 50];
    to[..32].copy_from_slice(key.address().as_ref());
    // The digest is in the record as well, where whoever runs the ledger reads it.
    let back = *shell.address().as_array();
    enqueue(id, payer, vault, record, &Entry { amount, to: &to, back: &back, kind: ACCOUNT, what: x, message: bytes(&x) })?;
    // The address stays taken for what an empty account costs, which its payer gets back.
    Transfer { from: payer, to: key, lamports: Rent::get()?.try_minimum_balance(0)? }.invoke()?;
    debit(key, amount)?;
    credit(vault, amount)?;
    let mut b = shell.try_borrow_mut()?;
    put_u64(&mut b, S_MARK, mark);
    b[S_PHASE] = AWAY;
    Ok(())
}

/// The account at `key` is home with `amount` lamports, which the caller took out of the vault, and with `data` if that is not what it left with.
/// `lander` pays for a shell that grows.
fn landed(key: &mut AccountView, lander: &AccountView, shell: &mut AccountView, amount: u64, data: Option<&[u8]>) -> ProgramResult {
    if let Some(data) = data {
        let len = S_DATA + data.len();
        let growth = Rent::get()?.try_minimum_balance(len)?.saturating_sub(shell.lamports());
        if growth != 0 {
            Transfer { from: lander, to: shell, lamports: growth }.invoke()?;
        }
        shell.resize(len)?;
        let mut s = shell.try_borrow_mut()?;
        s[S_DATA..].copy_from_slice(data);
        s[S_LANDER..S_GROWTH].copy_from_slice(lander.address().as_ref());
        put_u64(&mut s, S_GROWTH, growth);
    }
    shell.try_borrow_mut()?[S_PHASE] = HOME;
    credit(key, amount)
}

/// The bytes a call brings: in its data after a 0, or in an account, whoever's, after a 1 and where they begin and how many.
fn brought<'a>(r: &mut Reader<'a>, from: &'a [u8]) -> Result<&'a [u8], ProgramError> {
    let refused = |_| BAD;
    let b = match r.u8().map_err(refused)? {
        0 => core::mem::take(&mut r.0),
        1 => {
            let (at, len) = (r.u32().map_err(refused)? as usize, r.u32().map_err(refused)? as usize);
            from.get(at..).and_then(|b| b.get(..len)).ok_or(BAD)?
        }
        _ => return Err(BAD),
    };
    if r.0.is_empty() && b.len() <= MAX_DATA { Ok(b) } else { Err(BAD) }
}

/// Data: what `CLAIM` reads, then, unless the exit gives the departure back, the account's bytes ([`brought`]). Accounts: lander (signer), vault, batch
/// record, who paid for it, the account, shell, system program, and the account that has the bytes (any, when the data has them).
#[inline(never)]
fn land(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [lander, vault, batch, payer, key, shell, _system, from] = a else { return Err(BAD) };
    if data.len() < CLAIM_DATA || !lander.is_signer() {
        return Err(BAD);
    }
    let s = shell_of(id, shell, key)?;
    if s.phase != AWAY || &s.vault != vault.address().as_array() {
        return Err(STATE);
    }
    let (exit, rest) = data.split_at(CLAIM_DATA);
    let (kind, what) = (rd_u64(exit, 20), dg(&exit[28..60]));
    let from = from.try_borrow()?;
    // Either the account as it is now, of this shell's number, or this shell's departure given back, whose bytes it has.
    let (to, content) = match kind {
        ACCOUNT => {
            let content = brought(&mut Reader(rest), &from)?;
            if what != marked(s.mark, s.owner.as_array(), content) {
                return Err(DENIED);
            }
            (*key.address().as_array(), Some(content))
        }
        GIVEN_BACK if rest.is_empty() && what == [s.mark, 0, 0, 0] => (*shell.address().as_array(), None),
        _ => return Err(DENIED),
    };
    let (amount, left) = take_exit(id, vault, batch, payer, exit, |_, is| is(&to))?;
    debit(vault, amount)?;
    landed(key, lander, shell, amount, content)?;
    if left == 0 { wipe_close_and_refund(batch, payer) } else { Ok(()) }
}

/// Give the account to its program, whose first call this is, and at its second close the shell. Data: the bump of the program's signing
/// address. Accounts: the account, that address (signer), shell, who paid for the shell, who paid for its growth.
#[inline(never)]
fn back(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [key, signer, shell, payer, lander] = a else { return Err(BAD) };
    let &[bump] = data else { return Err(BAD) };
    let s = shell_of(id, shell, key)?;
    signs(signer, &s.owner, bump)?;
    if payer.address().as_array() != &s.payer || (s.growth != 0 && lander.address().as_array() != &s.lander) {
        return Err(STATE);
    }
    match s.phase {
        HOME if key.owned_by(id) => {
            // What keeping the address cost goes back, but for what the account needs to be kept at its size here.
            let need = Rent::get()?.try_minimum_balance(shell.data_len() - S_DATA)?;
            let spare = key.lamports().saturating_sub(need).min(Rent::get()?.try_minimum_balance(0)?);
            debit(key, spare)?;
            credit(payer, spare)?;
            key.assign(&s.owner);
            shell.try_borrow_mut()?[S_PHASE] = FETCHED;
            Ok(())
        }
        FETCHED => {
            if s.growth != 0 {
                debit(shell, s.growth)?;
                credit(lander, s.growth)?;
            }
            wipe_close_and_refund(shell, payer)
        }
        _ => Err(STATE),
    }
}

/// Land an account out of the last settled state of a frozen vault, whatever instance below its own it had gone on into: they died with it. Data,
/// itself in the instruction or in an account ([`brought`]), since a transaction has no room for three openings: [`find`]'s; whether its program there
/// had given it to the bridge (1, and to go where) or not (0); then the account's bytes ([`brought`]).
/// Accounts: lander (signer), vault, the record of the places paid, the account, shell, system program, the account that has what is not in the instruction, and for each
/// instance below the record of what was paid out of it.
#[inline(never)]
fn escape(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [lander, vault, paid, key, shell, system, from, ports @ ..] = a else { return Err(BAD) };
    if !lander.is_signer() || system.address() != &pinocchio_system::ID {
        return Err(BAD);
    }
    let v = frozen(id, vault)?;
    let s = shell_of(id, shell, key)?;
    if s.phase != AWAY || &s.vault != vault.address().as_array() {
        return Err(STATE);
    }
    let refused = |e: claim_run::Refused| ProgramError::Custom(e as u32);
    let from = from.try_borrow()?;
    let mut r = Reader(brought(&mut Reader(data), &from)?);
    let own = s.owner.as_array();
    let f = find(vault.address().as_array(), &v[V_STATE..V_LAST_BATCH], rd_u64(&v, V_INBOX), key.address().as_array(), own, s.mark, &mut r).map_err(refused)?;
    let to: Option<&[u8; 32]> = match r.u8().map_err(refused)? {
        0 => None,
        1 => Some(r.take(32).map_err(refused)?.try_into().expect("32 bytes")),
        _ => return Err(BAD),
    };
    let content = brought(&mut r, &from)?;
    if !f.is(s.mark, own, to, content) {
        return Err(DENIED);
    }
    leave_place(id, lander, vault, paid, f.place, false)?;
    // No more comes out of an instance below than the ledger it is settled on holds for it.
    if ports.len() != f.depth {
        return Err(BAD);
    }
    for (record, (name, port, amount)) in ports.iter_mut().zip(&f.below) {
        let seeds: [&[u8]; 3] = [PORT_SEED, vault.address().as_ref(), bytes(name)];
        if !record.owned_by(id) {
            create_pda_funded(id, lander, record, &seeds, PORT_LEN, PORT_LEN)?;
            record.try_borrow_mut()?[..8].copy_from_slice(PORT_SEED);
        } else if !is_at(record, &seeds, id) {
            return Err(STATE);
        }
        let mut b = record.try_borrow_mut()?;
        let sum = rd_u64(&b, 8).checked_add(*amount).filter(|n| n <= port).ok_or(SHORT)?;
        put_u64(&mut b, 8, sum);
    }
    let most = rd_u64(&v, V_TAKEN).checked_sub(rd_u64(&v, V_EXITED)).ok_or(SHORT)?;
    pay(vault, key, &v, V_ESCAPED, f.lamports, most)?;
    landed(key, lander, shell, 0, Some(content))
}

/// Land an account whose departure no batch of a frozen vault took in, as it left. Accounts: vault, the record of the deposit, who paid for it, the
/// account, shell.
#[inline(never)]
fn reclaim(id: &Address, a: &mut [AccountView]) -> ProgramResult {
    let [vault, record, payer, key, shell] = a else { return Err(BAD) };
    let v = frozen(id, vault)?;
    let s = shell_of(id, shell, key)?;
    let r = deposit_of(id, vault, record)?;
    if s.phase != AWAY || &s.vault != vault.address().as_array() || rd_u64(&r, D_KIND) != ACCOUNT || rd_u64(&r, D_INDEX) != s.mark {
        return Err(STATE);
    }
    if s.mark < rd_u64(&v, V_INBOX) || payer.address().as_ref() != &r[D_PAYER..D_KIND] {
        return Err(STATE);
    }
    let most = rd_u64(&v, V_DEPOSITED).checked_sub(rd_u64(&v, V_TAKEN)).ok_or(SHORT)?;
    pay(vault, key, &v, V_RECLAIMED, rd_u64(&r, D_AMOUNT), most)?;
    landed(key, payer, shell, 0, None)?;
    wipe_close_and_refund(record, payer)
}

/// Record that the accounts of a program cross to a vault: nobody can change the program, and the vault's ledger has it, with the code it has here.
/// The ledger's name says so where the vault has one; where a vault trusts its committee for what its ledger is, whoever opened it says so.
/// Data: the digests of the keys the vault names. Accounts: payer (signer), vault, claims opened for it, the sealed program, the program, its code, the
/// record, system program.
#[inline(never)]
fn mover(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [payer, vault, claims, sealed, program, code, record, system] = a else { return Err(BAD) };
    if system.address() != &pinocchio_system::ID || data.len() % 32 != 0 {
        return Err(BAD);
    }
    let v: [u8; VAULT_LEN] = vault_of(id, vault)?;
    // The runtime's records: a program names its code, and code whose authority is none is there for good.
    let elf = code.try_borrow()?;
    {
        let at = program.try_borrow()?;
        let named = program.owned_by(&LOADER) && code.owned_by(&LOADER) && at.len() == 36 && rd_u32(&at, 0) == 2 && &at[4..] == code.address().as_ref();
        if !named || elf.len() < PROGRAM_DATA || rd_u32(&elf, 0) != 3 || elf[12] != 0 {
            return Err(STATE);
        }
    }
    if v[V_EXECUTION..V_WINDOW] == [0; 32] {
        if !payer.is_signer() || payer.address().as_ref() != &v[V_AUTHORITY..V_NAMESPACE] {
            return Err(DENIED);
        }
    } else {
        if !claims.owned_by(id) || !sealed.owned_by(id) {
            return Err(STATE);
        }
        let c = claims.try_borrow()?;
        let h = claim_run::head(&c).ok_or(STATE)?;
        let named = settle::name(&crate::keccak::SolKeccak256, &h.inst, data);
        if h.magic != claim_run::MAGIC || h.vault != dg(vault.address().as_ref()) || named[..] != v[V_EXECUTION..V_WINDOW] {
            return Err(STATE);
        }
        let s = sealed.try_borrow()?;
        let p = claim_run::Prog::read(super::semvm::key(&s)?).ok_or(STATE)?;
        let digest = super::semvm::digest_words(s[VK_DIGEST..VK_PHASE].try_into().expect("a digest"));
        if !h.runs(&p.key, &digest) || bytes(&p.key) != program.address().as_array() {
            return Err(STATE);
        }
        if !p.is(strict_elf(&elf[PROGRAM_DATA..]).ok_or(STATE)?) {
            return Err(STATE);
        }
    }
    drop(elf);
    create_pda_funded(id, payer, record, &[MOVER_SEED, vault.address().as_ref(), program.address().as_ref()], 8, 8)?;
    record.try_borrow_mut()?.copy_from_slice(MOVER_SEED);
    Ok(())
}

pub(super) fn process(id: &Address, a: &mut [AccountView], op: u8, data: &[u8]) -> ProgramResult {
    match op {
        TAKE => take(id, a, data),
        SEAL if data.is_empty() => seal(id, a),
        LAND => land(id, a, data),
        BACK => back(id, a, data),
        ESCAPE => escape(id, a, data),
        RECLAIM if data.is_empty() => reclaim(id, a),
        MOVER => mover(id, a, data),
        _ => Err(BAD),
    }
}
