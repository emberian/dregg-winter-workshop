// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stakers' bonds: put up, taken down, paid back and lost (Lean `PanZk.Zkvm.Samasika.Slashing`). Layouts and signed bytes are [`crate::samasika`]'s.
//!
//! No instruction here reads another staker's account, so none can wait for another staker. What they share is the table and the vault's token account.
use dsig_solana_accounts::{BAD, STATE, create_pda_funded, rd_u64, wipe_close_and_refund};
use pinocchio::{
    AccountView, Address, ProgramResult,
    cpi::{Signer, invoke_signed},
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
    sysvars::{Sysvar, clock::Clock},
};

use super::bridge::{DENIED, OVERFLOW, TOKEN, live, signatures, signs_with_vault, vault_of};
use crate::bridge_vault::*;
use crate::ledger_run::Dg;
use crate::samasika::{
    BOND_DATA, Block, MAX_STRIP_PATH, PAGE_LEN, PAGE_SEED, PAGES, Preconf, STAKER_LEN, STAKER_SEED, STRIP_BYTES, Staker, Strip, begin_epochs, give_up_place,
    next_place, page_of, released_after, set_leaf, set_table, slot_at, take_place,
};

type Vault = [u8; VAULT_LEN];

/// The staker's account, if it is one of this vault's.
fn staker_of(id: &Address, vault: &AccountView, record: &AccountView) -> Result<Staker, ProgramError> {
    if !record.owned_by(id) {
        return Err(STATE);
    }
    let s = Staker::from_bytes(&record.try_borrow()?).ok_or(STATE)?;
    let own = Address::find_program_address(&[STAKER_SEED, vault.address().as_ref(), &s.key], id).0;
    if record.address() != &own { Err(STATE) } else { Ok(s) }
}

fn save(record: &mut AccountView, s: &Staker) -> ProgramResult {
    record.try_borrow_mut()?.copy_from_slice(&s.to_bytes());
    Ok(())
}

/// That `page` is the one of `layer` above `place`; a staker that is the first below it pays for it.
fn page(id: &Address, payer: Option<&AccountView>, vault: &AccountView, page: &mut AccountView, place: u32, layer: usize) -> ProgramResult {
    let n = page_of(place, layer).to_le_bytes();
    let seeds: [&[u8]; 4] = [PAGE_SEED, vault.address().as_ref(), &[layer as u8], &n];
    match payer {
        Some(payer) if !page.owned_by(id) => {
            create_pda_funded(id, payer, page, &seeds, PAGE_LEN, PAGE_LEN)?;
            page.try_borrow_mut()?[..8].copy_from_slice(PAGE_SEED);
            Ok(())
        }
        _ if page.owned_by(id) && page.address() == &Address::find_program_address(&seeds, id).0 => Ok(()),
        _ => Err(STATE),
    }
}

/// Put the leaf of a staker that had the stake `was` in the table, whose pages above `place` are `pages`, checked.
fn enter(vault: &mut AccountView, pages: &mut [AccountView], place: u32, leaf: &Dg, was: u64, is: u64, now: u64) -> ProgramResult {
    let [a, b, c, d] = pages else { return Err(BAD) };
    let (mut a, mut b, mut c, mut d) = (a.try_borrow_mut()?, b.try_borrow_mut()?, c.try_borrow_mut()?, d.try_borrow_mut()?);
    let whole = |_| STATE;
    let mut pages: [&mut [u8; PAGE_LEN]; PAGES] =
        [(&mut a[..]).try_into().map_err(whole)?, (&mut b[..]).try_into().map_err(whole)?, (&mut c[..]).try_into().map_err(whole)?, (&mut d[..]).try_into().map_err(whole)?];
    let root = set_leaf(&mut pages, place, leaf);
    let mut v = vault.try_borrow_mut()?;
    // The epochs that began so far have the table as it is.
    let at = slot_at(rd_u64(&v, V_GENESIS), rd_u64(&v, V_SLOT_LEN), now);
    begin_epochs(&mut v, at);
    set_table(&mut v, &root, was, is).ok_or(OVERFLOW)
}

/// SPL Token `Transfer` (tag 3) or `Burn` (tag 8): both take the account debited, the other account and the authority.
fn token(tag: u8, debited: &AccountView, other: &AccountView, authority: &AccountView, amount: u64, by: &[Signer]) -> ProgramResult {
    let mut data = [tag; 9];
    data[1..].copy_from_slice(&amount.to_le_bytes());
    let ix = InstructionView {
        program_id: &TOKEN,
        accounts: &[InstructionAccount::writable(debited.address()), InstructionAccount::writable(other.address()), InstructionAccount::readonly_signer(authority.address())],
        data: &data,
    };
    invoke_signed(&ix, &[debited, other, authority], by)
}

fn is_bonds(v: &Vault, bonds: &AccountView) -> bool {
    bonds.address().as_ref() == &v[V_BOND_ACCOUNT..V_COMMITTEE]
}

/// Stake, or add to a stake; and name where it goes back to and the key it is drawn with, anew each time. Data: the amount, the key. Zero, of one that has its
/// stake or all of it on the way out, only names. Accounts: staker (signer), vault, its record, its tokens, where they go back to, the vault's token account, token program, system
/// program, and the four pages above its place, which is the vault's next for a new one ([`next_place`]).
#[inline(never)]
fn bond(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [staker, vault, record, from, payout, bonds, _token, system, pages @ ..] = a else { return Err(BAD) };
    let v = live(id, vault)?;
    if data.len() != BOND_DATA || !staker.is_signer() || system.address() != &pinocchio_system::ID || pages.len() != PAGES || !is_bonds(&v, bonds) {
        return Err(BAD);
    }
    let (amount, vrf) = (rd_u64(data, 0), core::array::from_fn(|i| rd_u64(data, 8 + 8 * i)));
    let new = !record.owned_by(id);
    let mut s = if new {
        // The vault's entries alone need no producer.
        if v[V_ENTRIES] == 1 {
            return Err(STATE);
        }
        Staker { key: *staker.address().as_array(), place: next_place(&vault.try_borrow()?).ok_or(STATE)?, ..Staker::default() }
    } else {
        staker_of(id, vault, record)?
    };
    if s.convicted || &s.key != staker.address().as_array() {
        return Err(DENIED);
    }
    {
        let t = payout.try_borrow()?;
        if !payout.owned_by(&TOKEN) || t.len() != 165 || t[..32] != v[V_MINT..V_BOND_ACCOUNT] || t[108] != 1 || is_bonds(&v, payout) {
            return Err(BAD);
        }
    }
    let was = s.bonded;
    (s.vrf, s.payout, s.bonded) = (vrf, *payout.address().as_array(), was.checked_add(amount).ok_or(OVERFLOW)?);
    let only_names = !new && amount == 0 && s.bonded == 0;
    if s.bonded < rd_u64(&v, V_MIN_BOND) && !only_names {
        return Err(STATE);
    }
    if new {
        create_pda_funded(id, staker, record, &[STAKER_SEED, vault.address().as_ref(), &s.key], STAKER_LEN, STAKER_LEN)?;
    }
    for (layer, p) in pages.iter_mut().enumerate() {
        page(id, Some(staker), vault, p, s.place, layer)?;
    }
    if amount != 0 {
        token(3, from, bonds, staker, amount, &[])?;
    }
    if new {
        let mut p = pages[0].try_borrow_mut()?;
        take_place(&mut vault.try_borrow_mut()?, (&mut p[..]).try_into().map_err(|_| STATE)?, s.place);
    }
    enter(vault, pages, s.place, &s.leaf(), was, s.bonded, Clock::get()?.slot)?;
    save(record, &s)
}

/// Take some or all of a stake out of the table. It stays at risk until no epoch is drawn with it any more and then for the vault's window; the clock starts anew for what was on its way out
/// before. Data: the amount. Accounts: staker (signer), vault, its record, its four pages.
#[inline(never)]
fn unbond(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [staker, vault, record, pages @ ..] = a else { return Err(BAD) };
    if data.len() != 8 || pages.len() != PAGES {
        return Err(BAD);
    }
    let v = vault_of(id, vault)?;
    let mut s = staker_of(id, vault, record)?;
    if !staker.is_signer() || &s.key != staker.address().as_array() {
        return Err(DENIED);
    }
    let (was, amount, now) = (s.bonded, rd_u64(data, 0), Clock::get()?.slot);
    s.bonded = was.checked_sub(amount).filter(|left| amount != 0 && (*left == 0 || *left >= rd_u64(&v, V_MIN_BOND))).ok_or(STATE)?;
    s.unbonding = s.unbonding.checked_add(amount).ok_or(OVERFLOW)?;
    s.release = released_after(rd_u64(&v, V_GENESIS), rd_u64(&v, V_SLOT_LEN), rd_u64(&v, V_UNBOND_WINDOW), now);
    for (layer, p) in pages.iter_mut().enumerate() {
        page(id, None, vault, p, s.place, layer)?;
    }
    enter(vault, pages, s.place, &s.leaf(), was, s.bonded, now)?;
    save(record, &s)
}

/// Pay back what waited out its window. Anybody may send this: it pays the account that the staker named. One that has no stake left gives up its place, and has the
/// rent of its record back. Accounts: staker, vault, its record, the account it named, the vault's token account, token program, the page of layer 0 above its place.
#[inline(never)]
fn release(id: &Address, a: &mut [AccountView]) -> ProgramResult {
    let [staker, vault, record, payout, bonds, _token, leaves] = a else { return Err(BAD) };
    let v = vault_of(id, vault)?;
    let mut s = staker_of(id, vault, record)?;
    if &s.key != staker.address().as_array() || payout.address().as_array() != &s.payout || !is_bonds(&v, bonds) {
        return Err(DENIED);
    }
    let amount = core::mem::take(&mut s.unbonding);
    if amount == 0 || Clock::get()?.slot <= s.release {
        return Err(STATE);
    }
    signs_with_vault(&v, |by| token(3, bonds, payout, vault, amount, by))?;
    if s.bonded != 0 {
        return save(record, &s);
    }
    page(id, None, vault, leaves, s.place, 0)?;
    give_up(vault, leaves, s.place)?;
    wipe_close_and_refund(record, staker)
}

fn give_up(vault: &mut AccountView, leaves: &mut AccountView, place: u32) -> ProgramResult {
    let mut p = leaves.try_borrow_mut()?;
    give_up_place(&mut vault.try_borrow_mut()?, (&mut p[..]).try_into().map_err(|_| STATE)?, place);
    Ok(())
}

/// Convict a staker of what it signed (Lean `judge`): all it has at risk is taken, nine tenths burned, the rest to `bounty`. Data: the instruction with the signatures: of two blocks or of two
/// promises that conflict, of one promise that was broken, or of one strip; and for a strip then the leaf that the root has there, and its siblings from
/// the leaves up. Accounts: vault, its record, the vault's token account, mint, bounty, token program, instructions sysvar, its four pages.
///
/// The record stays, so what the staker signed, which is evidence for good, costs it one bond.
#[inline(never)]
fn slash(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [vault, record, bonds, mint, bounty, _token, sysvar, pages @ ..] = a else { return Err(BAD) };
    let v = vault_of(id, vault)?;
    let mut s = staker_of(id, vault, record)?;
    if pages.len() != PAGES || !is_bonds(&v, bonds) || mint.address().as_ref() != &v[V_MINT..V_BOND_ACCOUNT] || bounty.address() == bonds.address() {
        return Err(BAD);
    }
    let (&index, shown) = data.split_first().ok_or(BAD)?;
    let stake = s.at_risk().filter(|n| *n != 0).ok_or(STATE)?;
    let (mut said, mut n) = ([([0u8; STRIP_BYTES], 0usize); 2], 0);
    signatures(sysvar, index, |key, m| {
        let (b, len) = said.get_mut(n).ok_or(BAD)?;
        if key != &s.key || m.get(8..40) != Some(vault.address().as_ref()) {
            return Err(DENIED);
        }
        b.get_mut(..m.len()).ok_or(BAD)?.copy_from_slice(m);
        (*len, n) = (m.len(), n + 1);
        Ok(())
    })?;
    let [first, second] = [0, 1].map(|i| &said[i].0[..said[i].1]);
    let guilty = match (n, shown.is_empty()) {
        (2, true) => {
            let blocks = Block::from_bytes(first).zip(Block::from_bytes(second)).is_some_and(|(p, q)| p.conflicts(&q));
            blocks || Preconf::from_bytes(first).zip(Preconf::from_bytes(second)).is_some_and(|(p, q)| p.conflicts(&q))
        }
        (1, true) => Preconf::from_bytes(first).ok_or(BAD)?.broken(&vault.try_borrow()?),
        (1, false) => {
            let (leaf, []) = shown.as_chunks::<48>() else { return Err(BAD) };
            let (leaf, path) = leaf.split_first().ok_or(BAD)?;
            path.len() <= MAX_STRIP_PATH && Strip::from_bytes(first).ok_or(BAD)?.false_by(leaf, path)
        }
        _ => return Err(BAD),
    };
    if !guilty {
        return Err(STATE);
    }
    for (layer, p) in pages.iter_mut().enumerate() {
        page(id, None, vault, p, s.place, layer)?;
    }
    let (burn, pay) = burn_and_bounty(stake);
    signs_with_vault(&v, |by| {
        token(8, bonds, mint, vault, burn, by)?;
        token(3, bonds, bounty, vault, pay, by)
    })?;
    let was = core::mem::take(&mut s.bonded);
    (s.unbonding, s.convicted) = (0, true);
    enter(vault, pages, s.place, &s.leaf(), was, 0, Clock::get()?.slot)?;
    give_up(vault, &mut pages[0], s.place)?;
    save(record, &s)
}

pub(super) fn process(id: &Address, a: &mut [AccountView], op: u8, data: &[u8]) -> ProgramResult {
    match op {
        STAKER_BOND => bond(id, a, data),
        STAKER_UNBOND => unbond(id, a, data),
        STAKER_RELEASE if data.is_empty() => release(id, a),
        STAKER_SLASH => slash(id, a, data),
        _ => Err(BAD),
    }
}
