// SPDX-License-Identifier: AGPL-3.0-or-later
//! A frozen Step venue pays signed bearer balances. Price and redemption
//! each read their own paths so neither needs a whole ledger on chain.
use dsig_solana_accounts::{BAD, STATE, create_pda_funded, credit, rd_u64, wipe_close_and_refund};
use pinocchio::{AccountView, Address, ProgramResult, error::ProgramError};
use crate::bridge_vault::{V_ESCAPED, V_EXITED, V_INBOX, V_LAST_BATCH, V_STATE, V_TAKEN};
use crate::claim_run::{Reader, Refused, bytes};
use crate::wind_out::rights::{Authority, BURN_SEED, CLOSE, Paid, QUOTE, QUOTE_SEED, Quote, REDEEM};
use super::bridge::{DENIED, OVERFLOW, draw, frozen, has_gone, went};
use super::crossing::brought;

const LEN: usize = 8 + 32 + 32 + 96;

fn refused(e: Refused) -> ProgramError { ProgramError::Custom(e as u32) }

#[inline(never)]
fn quote(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [payer, vault, run, system, evidence] = a else { return Err(BAD) };
    let (salt, body) = data.split_first_chunk::<8>().ok_or(BAD)?;
    if system.address() != &pinocchio_system::ID || !payer.is_signer() { return Err(BAD); }
    let v = frozen(id, vault)?;
    let evidence = evidence.try_borrow()?;
    let data = brought(&mut Reader(body), &evidence)?;
    let q = Quote::read(&v[V_STATE..V_LAST_BATCH], rd_u64(&v, V_INBOX), data).map_err(refused)?;
    let (at, by) = (vault.address().as_array(), payer.address().as_array());
    create_pda_funded(id, payer, run, &[QUOTE_SEED, at, by, salt], LEN, LEN)?;
    let mut b = run.try_borrow_mut()?;
    b[..8].copy_from_slice(QUOTE_SEED);
    b[8..40].copy_from_slice(at);
    b[40..72].copy_from_slice(by);
    for (dst, block) in b[72..].chunks_exact_mut(32).zip(q.blocks()) { dst.copy_from_slice(bytes(&block)); }
    Ok(())
}

fn read(id: &Address, payer: &AccountView, vault: &AccountView, run: &AccountView) -> Result<Quote, ProgramError> {
    let b = run.try_borrow()?;
    if !run.owned_by(id) || !payer.is_signer() || b.len() != LEN || &b[..8] != QUOTE_SEED ||
        &b[8..40] != vault.address().as_ref() || &b[40..72] != payer.address().as_ref() {
        return Err(DENIED);
    }
    Quote::stored(&mut Reader(&b[72..])).map_err(refused)
}

/// Only the full signed cell identity has a counter. A second witness or
/// a different fee payer still sees the very same remaining balance.
#[inline(never)]
fn counter(id: &Address, payer: &AccountView, vault: &AccountView, record: &mut AccountView, vk: &[u8; 32], owner: &[u8; 32]) -> Result<u64, ProgramError> {
    let seeds: &[&[u8]] = &[BURN_SEED, vault.address().as_ref(), vk, owner];
    if !record.owned_by(id) {
        create_pda_funded(id, payer, record, seeds, 16, 16)?;
        record.try_borrow_mut()?[..8].copy_from_slice(BURN_SEED);
        return Ok(0);
    }
    let b = record.try_borrow()?;
    if record.address() != &Address::find_program_address(seeds, id).0 || b.len() != 16 || &b[..8] != BURN_SEED {
        return Err(STATE);
    }
    Ok(rd_u64(&b, 8))
}

#[inline(never)]
fn redeem(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [payer, vault, run, venue, holder, issuer, to, system, evidence, notes @ ..] = a else { return Err(BAD) };
    if system.address() != &pinocchio_system::ID ||
        [vault.address(), run.address(), venue.address(), holder.address(), issuer.address()].contains(&to.address()) {
        return Err(BAD);
    }
    let v = frozen(id, vault)?;
    let q = read(id, payer, vault, run)?;
    let burn;
    let by = if notes.is_empty() {
        Authority::Signer(payer.address().as_array())
    } else {
        burn = super::note_out::burn(id, payer, vault, to.address(), notes)?;
        Authority::Spend(&burn)
    };
    let opened = {
        let evidence = evidence.try_borrow()?;
        q.holder(&v[V_STATE..V_LAST_BATCH], rd_u64(&v, V_INBOX), brought(&mut Reader(data), &evidence)?, by).map_err(refused)?
    };
    let place = q.home[0] as u32;
    let before = Paid {
        units: counter(id, payer, vault, holder, bytes(&q.vk), bytes(&opened.owner))?,
        retired: counter(id, payer, vault, issuer, bytes(&q.vk), bytes(&q.home))?,
        venue: went(id, vault, venue, place)?,
    };
    let after = q.after(&opened, before).map_err(refused)?;
    holder.try_borrow_mut()?[8..].copy_from_slice(&after.units.to_le_bytes());
    issuer.try_borrow_mut()?[8..].copy_from_slice(&after.retired.to_le_bytes());
    has_gone(id, payer, vault, venue, place, &after.venue)?;
    let most = rd_u64(&v, V_TAKEN).checked_sub(rd_u64(&v, V_EXITED)).ok_or(OVERFLOW)?;
    draw(vault, &v, V_ESCAPED, q.lamports, most)?;
    credit(to, q.lamports)?;
    wipe_close_and_refund(run, payer)
}

pub(super) fn process(id: &Address, a: &mut [AccountView], op: u8, data: &[u8]) -> ProgramResult {
    match op {
        QUOTE => quote(id, a, data),
        REDEEM => redeem(id, a, data),
        CLOSE if data.is_empty() => {
            let [payer, vault, run] = a else { return Err(BAD) };
            read(id, payer, vault, run)?;
            wipe_close_and_refund(run, payer)
        }
        _ => Err(BAD),
    }
}
