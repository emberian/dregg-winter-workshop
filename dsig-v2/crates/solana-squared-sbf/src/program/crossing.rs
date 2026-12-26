// SPDX-License-Identifier: AGPL-3.0-or-later
//! Accounts that go down to a vault's instance and come home ([`crate::crossing`], Lean `PanZk.Zkvm.AccountHomes`).

use super::bridge::{CLAIM_DATA, Entry, deposit_of, draw, enqueue, frozen, has_gone, leave_place, live, take_exit, vault_of, went};
use super::*;
use dsig_solana_accounts::credit;
use crate::bridge_vault::{
    D_AMOUNT, D_INDEX, D_KIND, D_PAYER, V_AUTHORITY, V_DEPOSITED, V_DEPOSITS, V_ENTRIES, V_ESCAPED, V_EXECUTION, V_EXITED, V_INBOX, V_LAST_BATCH, V_NAMESPACE, V_RECLAIMED, V_STATE,
    V_TAKEN, V_WINDOW, VAULT_LEN, WENT_LEN,
};
use crate::claim_run::{self, Reader, bytes, dg};
use crate::crossing::*;
use crate::ledger_run::{ACCOUNT, BACK as GIVEN_BACK};
use crate::semvm::settle;
use crate::wind_out::Went;
use pinocchio::{
    Resize,
    sysvars::{Sysvar, get_sysvar, rent::Rent},
};
use pinocchio_system::instructions::{Assign, Transfer};

pub(super) const DENIED: ProgramError = ProgramError::MissingRequiredSignature;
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

pub(super) fn is_at(record: &AccountView, seeds: &[&[u8]], id: &Address) -> bool {
    record.address() == &Address::find_program_address(seeds, id).0
}

/// Whether the accounts of `owner` cross to `vault`, as the record `mover` says.
fn crosses(id: &Address, mover: &AccountView, vault: &AccountView, owner: &Address) -> bool {
    mover.owned_by(id) && is_at(mover, &[MOVER_SEED, vault.address().as_ref(), owner.as_ref()], id)
}

/// What a shell says, but for the data.
pub(super) struct Shell {
    pub vault: [u8; 32],
    pub owner: Address,
    pub payer: [u8; 32],
    pub lander: [u8; 32],
    pub growth: u64,
    pub mark: u64,
    pub phase: u8,
}

impl Shell {
    /// Whether it is of a token account, whose lamports the shell takes home ([`super::token`]).
    fn of_token(&self) -> bool {
        is_token(self.owner.as_array())
    }
}

/// The shell of the account `key`: only [`take`] makes an account at its address, and only for `key`.
pub(super) fn shell_of(id: &Address, shell: &AccountView, key: &AccountView) -> Result<Shell, ProgramError> {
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

pub(super) fn put_u64(b: &mut [u8], at: usize, v: u64) {
    b[at..at + 8].copy_from_slice(&v.to_le_bytes());
}

pub(super) fn debit(from: &mut AccountView, amount: u64) -> ProgramResult {
    from.set_lamports(from.lamports().checked_sub(amount).ok_or(SHORT)?);
    Ok(())
}

/// Data: the bump of the program's signing address. Accounts: the account, that address (signer), payer (signer), shell, vault, the record that the
/// program's accounts cross to it, system program. Or, of an address where nothing is, no data, the address itself for the one that signs, and
/// in place of the program's record that of the deposit: nobody else has to give anything up, so it is sealed too ([`seal`]).
#[inline(never)]
fn take(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [key, signer, payer, shell, vault, record, system] = a else { return Err(BAD) };
    let owner = key.owner();
    let empty = match data {
        [] => key.is_signer() && signer.address() == key.address() && owner == pinocchio_system::ID && key.data_len() == 0,
        &[bump] => signs(signer, &owner, bump).map(|()| false)?,
        _ => return Err(BAD),
    };
    if data.is_empty() && !empty {
        return Err(DENIED);
    }
    live(id, vault)?;
    if system.address() != &pinocchio_system::ID || key.executable() || !key.is_writable() || key.data_len() > MAX_DATA || key.lamports() == 0 {
        return Err(BAD);
    }
    if !empty && !crosses(id, record, vault, &owner) {
        return Err(STATE);
    }
    copied(id, key, payer, shell, vault)?;
    if empty {
        Assign { account: key, owner: id }.invoke()?;
        return sealed_in(id, key, payer, shell, vault, record);
    }
    Ok(())
}

/// The bridge has a copy of the account, in a new shell. There is one shell an account: this fails where one is.
pub(super) fn copied(id: &Address, key: &AccountView, payer: &AccountView, shell: &mut AccountView, vault: &AccountView) -> ProgramResult {
    let len = S_DATA + key.data_len();
    create_pda_funded(id, payer, shell, &[SHELL_SEED, key.address().as_ref()], len, len)?;
    let mut s = shell.try_borrow_mut()?;
    s[..8].copy_from_slice(SHELL_SEED);
    s[S_VAULT..S_KEY].copy_from_slice(vault.address().as_ref());
    s[S_KEY..S_OWNER].copy_from_slice(key.address().as_ref());
    s[S_OWNER..S_PAYER].copy_from_slice(key.owner().as_ref());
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
    if system.address() != &pinocchio_system::ID {
        return Err(STATE);
    }
    sealed_in(id, key, payer, shell, vault, record)
}

/// The account at `key` goes into the vault's queue.
#[inline(never)]
fn sealed_in(id: &Address, key: &mut AccountView, payer: &AccountView, shell: &mut AccountView, vault: &mut AccountView, record: &mut AccountView) -> ProgramResult {
    let s = shell_of(id, shell, key)?;
    if s.phase != TAKEN || &s.vault != vault.address().as_array() || !key.owned_by(id) || key.data_len() != 0 {
        return Err(STATE);
    }
    let amount = key.lamports();
    // What it needs here when it is home again.
    let len = shell.data_len() - S_DATA;
    if s.owner != pinocchio_system::ID && amount < Rent::get()?.try_minimum_balance(len)? {
        return Err(SHORT);
    }
    departs(id, key.address(), &s.owner, payer, shell, vault, record, amount)?;
    // The address stays taken for what an empty account costs, which its payer gets back.
    Transfer { from: payer, to: key, lamports: Rent::get()?.try_minimum_balance(0)? }.invoke()?;
    debit(key, amount)?;
    credit(vault, amount)
}

/// A vault of entries alone takes no account: who reads it has Solana's instructions, and an account's bytes are in none of them.
fn departure_mark(id: &Address, vault: &AccountView) -> Result<u64, ProgramError> {
    let v = live(id, vault)?;
    if v[V_ENTRIES] == 1 { Err(STATE) } else { Ok(rd_u64(&v, V_DEPOSITS)) }
}

/// What the shell has of the account `key` of `owner` is the vault's next entry, with `amount` lamports, which the caller moves in. It is away.
#[allow(clippy::too_many_arguments)]
pub(super) fn departs(
    id: &Address, key: &Address, owner: &Address, payer: &AccountView, shell: &mut AccountView, vault: &mut AccountView, record: &mut AccountView, amount: u64,
) -> ProgramResult {
    let mark = departure_mark(id, vault)?;
    let x = marked(mark, owner.as_array(), &shell.try_borrow()?[S_DATA..]);
    let mut to = [0; 50];
    to[..32].copy_from_slice(key.as_ref());
    // The digest is in the record as well, where whoever runs the ledger reads it.
    let back = *shell.address().as_array();
    enqueue(id, payer, vault, record, &Entry { amount, to: &to, back: &back, kind: ACCOUNT, what: x, message: bytes(&x) })?;
    let mut b = shell.try_borrow_mut()?;
    put_u64(&mut b, S_MARK, mark);
    b[S_PHASE] = AWAY;
    Ok(())
}

/// The account at `key` is home with `amount` lamports, which the caller took out of the vault, and with the owner and the data of `now` if it is not what it left as.
/// `lander` pays for a shell that grows. Of a token account the shell has all of it, the lamports too, until it is fetched ([`FETCH_TOKEN`]).
fn landed(s: &Shell, key: &mut AccountView, lander: &AccountView, shell: &mut AccountView, amount: u64, now: Option<(&Address, &[u8])>) -> ProgramResult {
    if s.of_token() {
        let mut b = shell.try_borrow_mut()?;
        if let Some((owner, data)) = now {
            // It is of the mint whose tokens it left here.
            if owner != &s.owner || data.len() != TOKEN_LEN || data[..32] != b[S_DATA..S_DATA + 32] {
                return Err(STATE);
            }
            b[S_DATA..].copy_from_slice(data);
        }
        put_u64(&mut b, S_LANDER, amount);
        b[S_PHASE] = HOME;
        drop(b);
        return credit(shell, amount);
    }
    if let Some((owner, data)) = now {
        let len = S_DATA + data.len();
        let growth = Rent::get()?.try_minimum_balance(len)?.saturating_sub(shell.lamports());
        if growth != 0 {
            Transfer { from: lander, to: shell, lamports: growth }.invoke()?;
        }
        shell.resize(len)?;
        let mut s = shell.try_borrow_mut()?;
        s[S_OWNER..S_PAYER].copy_from_slice(owner.as_ref());
        s[S_DATA..].copy_from_slice(data);
        s[S_LANDER..S_GROWTH].copy_from_slice(lander.address().as_ref());
        put_u64(&mut s, S_GROWTH, growth);
    }
    shell.try_borrow_mut()?[S_PHASE] = HOME;
    credit(key, amount)
}

/// The bytes a call brings: in its data after a 0, or in an account, whoever's, after a 1 and where they begin and how many.
pub(super) fn brought<'a>(r: &mut Reader<'a>, from: &'a [u8]) -> Result<&'a [u8], ProgramError> {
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

/// Whose an account comes home as, the first bytes of `r`: its program's when it left; nobody's; or that of another program, which made it below or was given it there. That one's
/// accounts have to cross to the vault too, or it would find on Solana an account of its own that it never wrote: `mover` is the record of that.
fn owner_of(id: &Address, r: &mut Reader<'_>, s: &Shell, vault: &AccountView, mover: Option<&AccountView>) -> Result<Address, ProgramError> {
    let owner = Address::new_from_array(r.take(32).map_err(|_| BAD)?.try_into().expect("32 bytes"));
    if owner == s.owner || owner == pinocchio_system::ID || mover.is_some_and(|m| crosses(id, m, vault, &owner)) { Ok(owner) } else { Err(STATE) }
}

/// Data: what `CLAIM` reads, then, unless the exit gives the departure back, the account's owner and its bytes ([`owner_of`], [`brought`]). Accounts: lander (signer),
/// vault, batch record, who paid for it, the account, shell, system program, the account that has the bytes (any, when the data has them), and the record that
/// the accounts of a new owner cross, if it has one.
#[inline(never)]
fn land(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [lander, vault, batch, payer, key, shell, _system, from, mover @ ..] = a else { return Err(BAD) };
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
            let mut r = Reader(rest);
            let owner = owner_of(id, &mut r, &s, vault, mover.first())?;
            let content = brought(&mut r, &from)?;
            if what != marked(s.mark, owner.as_array(), content) {
                return Err(DENIED);
            }
            (*key.address().as_array(), Some((owner, content)))
        }
        GIVEN_BACK if rest.is_empty() && what == [s.mark, 0, 0, 0] => (*shell.address().as_array(), None),
        _ => return Err(DENIED),
    };
    let (amount, left) = take_exit(id, vault, batch, payer, exit, |_, is| is(&to))?;
    debit(vault, amount)?;
    landed(&s, key, lander, shell, amount, content.as_ref().map(|(owner, data)| (owner, *data)))?;
    if left == 0 { wipe_close_and_refund(batch, payer) } else { Ok(()) }
}

/// Give the account to its program, whose first call this is, and at its second close the shell. Data: the bump of the program's signing
/// address. Accounts: the account, that address (signer), shell, who paid for the shell, who paid for its growth. An empty address goes back to the
/// System program and its shell is closed by one call, which is anybody's: no data, and any account in the place of the one that signs.
#[inline(never)]
fn back(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [key, signer, shell, payer, lander] = a else { return Err(BAD) };
    let s = shell_of(id, shell, key)?;
    let nobodys = s.owner == pinocchio_system::ID;
    match data {
        [] if nobodys => {}
        &[bump] => signs(signer, &s.owner, bump)?,
        _ => return Err(BAD),
    }
    if payer.address().as_array() != &s.payer || (s.growth != 0 && lander.address().as_array() != &s.lander) {
        return Err(STATE);
    }
    match s.phase {
        // It was given to the bridge empty, and nothing here gives it data.
        HOME if key.owned_by(id) && key.is_data_empty() => {
            // What keeping the address cost goes back, but for what the account needs to be kept at its size here.
            let need = Rent::get()?.try_minimum_balance(shell.data_len() - S_DATA)?;
            let spare = key.lamports().saturating_sub(need).min(Rent::get()?.try_minimum_balance(0)?);
            debit(key, spare)?;
            credit(payer, spare)?;
            if nobodys {
                // Room it was given below and no program: zeros.
                key.resize(shell.data_len() - S_DATA)?;
                key.assign(&s.owner);
                return closed(shell, payer, lander, s.growth);
            }
            key.assign(&s.owner);
            shell.try_borrow_mut()?[S_PHASE] = FETCHED;
            Ok(())
        }
        FETCHED => closed(shell, payer, lander, s.growth),
        _ => Err(STATE),
    }
}

/// The shell goes, and what was paid for it back to who paid.
fn closed(shell: &mut AccountView, payer: &mut AccountView, lander: &mut AccountView, growth: u64) -> ProgramResult {
    if growth != 0 {
        debit(shell, growth)?;
        credit(lander, growth)?;
    }
    wipe_close_and_refund(shell, payer)
}

/// What was paid since the freeze out of the account below the vault's ledger with the name `name`, by its record at [`PORT_SEED`]; nothing where there is none.
pub(super) fn paid_below(id: &Address, vault: &AccountView, record: &AccountView, name: &[u8; 32]) -> Result<u64, ProgramError> {
    if !record.owned_by(id) {
        return Ok(0);
    }
    if !is_at(record, &[PORT_SEED, vault.address().as_ref(), name], id) {
        return Err(STATE);
    }
    let b = record.try_borrow()?;
    if b.len() != PORT_LEN || &b[..8] != PORT_SEED {
        return Err(STATE);
    }
    Ok(rd_u64(&b, 8))
}

/// Count `amount` more there, of the `most` that there are. The record is made when it is the first.
pub(super) fn charge(id: &Address, payer: &AccountView, vault: &AccountView, record: &mut AccountView, name: &[u8; 32], amount: u64, most: u64) -> ProgramResult {
    let sum = paid_below(id, vault, record, name)?.checked_add(amount).filter(|n| *n <= most).ok_or(SHORT)?;
    if !record.owned_by(id) {
        create_pda_funded(id, payer, record, &[PORT_SEED, vault.address().as_ref(), name], PORT_LEN, PORT_LEN)?;
        record.try_borrow_mut()?[..8].copy_from_slice(PORT_SEED);
    }
    put_u64(&mut record.try_borrow_mut()?, 8, sum);
    Ok(())
}

/// Land an account out of the last settled state of a frozen vault, whatever instance below its own it had gone on into: they died with it. Data,
/// itself in the instruction or in an account ([`brought`]), since a transaction has no room for three openings: [`find`]'s; whether its program there
/// had given it to the bridge (1, and to go where) or not (0); then whose it is ([`owner_of`]) and its bytes ([`brought`]).
/// Accounts: lander (signer), vault, the record of the places paid, the account, shell, system program, the account that has what is not in the instruction, and for each
/// instance below the record of what was paid out of it, which for the first is that of its account in the vault's ledger ([`went`]); then the record that the accounts of a new owner cross, if it has one.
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
    // Whether it is that record is asked below, when the instance is known.
    let before = match ports.first() {
        Some(p) if p.owned_by(id) && p.data_len() == WENT_LEN => Went::read(p.try_borrow()?[8..].try_into().expect("a record")),
        _ => Went::default(),
    };
    let f = find(vault.address().as_array(), &v[V_STATE..V_LAST_BATCH], rd_u64(&v, V_INBOX), key.address().as_array(), s.mark, before, &mut r).map_err(refused)?;
    let to: Option<&[u8; 32]> = match r.u8().map_err(refused)? {
        0 => None,
        1 => Some(r.take(32).map_err(refused)?.try_into().expect("32 bytes")),
        _ => return Err(BAD),
    };
    if ports.len() < f.depth {
        return Err(BAD);
    }
    let (ports, mover) = ports.split_at_mut(f.depth);
    let owner = owner_of(id, &mut r, &s, vault, mover.first())?;
    let content = brought(&mut r, &from)?;
    if !f.is(s.mark, owner.as_array(), to, content) {
        return Err(DENIED);
    }
    leave_place(id, lander, vault.address().as_array(), paid, f.place)?;
    // No more comes out of an instance below than the ledger it is settled on holds for it.
    for (i, (record, b)) in ports.iter_mut().zip(&f.below).enumerate() {
        if i == 0 {
            // Its key may take what is held for it as well: there is one count.
            let mut after = went(id, vault, record, b.place)?.less(b.amount, b.port).map_err(|_| SHORT)?;
            after.shown = after.shown.wrapping_add(1);
            has_gone(id, lander, vault, record, b.place, &after)?;
            continue;
        }
        charge(id, lander, vault, record, bytes(&b.name), b.amount, b.port)?;
    }
    let most = rd_u64(&v, V_TAKEN).checked_sub(rd_u64(&v, V_EXITED)).ok_or(SHORT)?;
    draw(vault, &v, V_ESCAPED, f.lamports, most)?;
    landed(&s, key, lander, shell, f.lamports, Some((&owner, content)))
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
    let amount = rd_u64(&r, D_AMOUNT);
    draw(vault, &v, V_RECLAIMED, amount, most)?;
    landed(&s, key, payer, shell, amount, None)?;
    wipe_close_and_refund(record, payer)
}

/// Record that the accounts of a program cross to a vault: nobody can change the program, and the vault's ledger has it, with the code it has here.
/// Rent is no higher here than there. The ledger's name says so where the vault has one; where a vault trusts its committee for what its ledger is, whoever opened it says so.
/// Data: the digests of the keys the vault names. Accounts: payer (signer), vault, claims opened for it, the sealed program, the program, its code, the
/// record, system program.
#[inline(never)]
fn mover(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [payer, vault, claims, sealed, program, code, record, system] = a else { return Err(BAD) };
    if system.address() != &pinocchio_system::ID || data.len() % 32 != 0 {
        return Err(BAD);
    }
    let v: [u8; VAULT_LEN] = vault_of(id, vault)?;
    if v[V_ENTRIES] == 1 {
        return Err(STATE);
    }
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
        // An account that has enough by the ledger's rent has enough here ([`kept`]).
        let mut rent = [0; 17];
        get_sysvar(&mut rent, &Address::new_from_array(claim_run::RENT_ID), 0)?;
        if !h.covers(&rent) {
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
