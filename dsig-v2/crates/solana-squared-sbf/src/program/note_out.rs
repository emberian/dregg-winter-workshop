// SPDX-License-Identifier: AGPL-3.0-or-later
//! A shielded note leaves a frozen vault ([`crate::note_out`], Lean `PanZk.Zkvm.ShieldedFrozenExit`, `Moves.note`): the run that reads the settled
//! state, and the payment on the receipt of the slab verifier that the account's key names.
use dsig_solana_accounts::{BAD, STATE, create_pda_funded, credit, rd_u64, wipe_close_and_refund};
use pinocchio::{
    AccountView, Address, ProgramResult,
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
};

use super::bridge::{DENIED, OVERFLOW, draw, frozen, has_gone, went};
use super::crossing::brought;
use crate::bridge_vault::{V_ESCAPED, V_EXECUTION, V_EXITED, V_INBOX, V_LAST_BATCH, V_NAMESPACE, V_STATE, V_TAKEN};
use crate::claim_run::{Reader, dg};
use crate::keccak::SolKeccak256 as H;
use crate::ledger_name;
use crate::note_out::{CLOSE, ITEMS, MARK_SEED, NoteOut, OPEN, OPEN_LEG, OUT, RUN_LEN, RUN_SEED, Refused};
use crate::wire::OP_FINALIZE_EPHEMERAL_CLOSE;

fn refused(e: Refused) -> ProgramError {
    ProgramError::Custom(e as u32)
}

fn run_of(id: &Address, run: &AccountView) -> Result<NoteOut, ProgramError> {
    if !run.owned_by(id) {
        return Err(DENIED);
    }
    <&[u8; RUN_LEN]>::try_from(&run.try_borrow()?[..]).ok().and_then(NoteOut::read).ok_or(DENIED)
}

fn save(run: &mut AccountView, r: &NoteOut) -> ProgramResult {
    r.write((&mut run.try_borrow_mut()?[..]).try_into().map_err(|_| STATE)?);
    Ok(())
}

/// Begin a run for a spend out of an account of the frozen vault's settled state ([`OPEN`]).
/// With four accounts the opening follows the salt. A legacy packet cannot hold an ordinary
/// spend and its account path together. For `OPEN` only, a fifth account can carry those same
/// bytes, referenced as for `ITEMS`. In both cases the vault checks the entire opening below.
#[inline(never)]
fn open(id: &Address, a: &mut [AccountView], op: u8, data: &[u8]) -> ProgramResult {
    let Some((salt, data)) = data.split_first_chunk::<8>() else { return Err(BAD) };
    let (payer, vault, run, system, from) = match a {
        [payer, vault, run, system] => (payer, vault, run, system, None),
        [payer, vault, run, system, from] if op == OPEN && data.first() == Some(&1) => (payer, vault, run, system, Some(from.try_borrow()?)),
        _ => return Err(BAD),
    };
    let data = match &from {
        Some(bytes) => brought(&mut Reader(data), bytes)?,
        None => data,
    };
    if system.address() != &pinocchio_system::ID {
        return Err(BAD);
    }
    let v = frozen(id, vault)?;
    let (at, by) = (vault.address().as_array(), payer.address().as_array());
    let key = |at: usize| <&[u8; 32]>::try_from(&v[at..at + 32]).expect("32 bytes");
    let mut r = Reader(data);
    let inst = ledger_name::instance(&H, at, key(V_EXECUTION), key(V_NAMESPACE), &mut r).map_err(|_| refused(Refused::Ledger))?;
    let begin = match op {
        crate::wind_out::rights::OPEN_NOTE => NoteOut::open_right,
        OPEN_LEG => NoteOut::open_leg,
        _ => NoteOut::open,
    };
    let r = begin(&H, by, at, &v[V_STATE..V_LAST_BATCH], rd_u64(&v, V_INBOX), &inst, r.0).map_err(refused)?;
    create_pda_funded(id, payer, run, &[RUN_SEED, at, by, salt], RUN_LEN, RUN_LEN)?;
    save(run, &r)
}

/// Add the notes' state and blocks to a run ([`ITEMS`]).
#[inline(never)]
fn items(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let (payer, run, from) = match a {
        [payer, run] => (payer, run, None),
        [payer, run, from] => (payer, run, Some(from.try_borrow()?)),
        _ => return Err(BAD),
    };
    let mut r = run_of(id, run)?;
    if !payer.is_signer() || payer.address().as_array() != &r.payer {
        return Err(DENIED);
    }
    r.items(brought(&mut Reader(data), from.as_deref().unwrap_or(&[]))?).map_err(refused)?;
    save(run, &r)
}

/// The record of a nullifier that leaves, made now: a second time there is one already.
fn mark(id: &Address, payer: &AccountView, vault: &AccountView, record: &mut AccountView, key: &[u8; 32], nf: &[u8; 32]) -> ProgramResult {
    create_pda_funded(id, payer, record, &[MARK_SEED, vault.address().as_ref(), key, nf], 8, 8)?;
    record.try_borrow_mut()?.copy_from_slice(MARK_SEED);
    Ok(())
}

/// Pay what a spend moves out ([`OUT`], Lean `takes`): the run is whole, the verifier that the account's key names returns its receipt for the spend's
/// statement, neither nullifier has a record, and the account's port has the lamports left. Whoever's run it is, it pays whom the proof names.
#[inline(never)]
fn out(id: &Address, a: &mut [AccountView]) -> ProgramResult {
    let [writer, vault, run, record, to, first, second, system, verifier, stage] = a else { return Err(BAD) };
    if system.address() != &pinocchio_system::ID || to.address() == vault.address() || to.address() == record.address() {
        return Err(BAD);
    }
    let v = frozen(id, vault)?;
    let r = run_of(id, run)?;
    if r.port >= crate::ledger_run::LIMIT { return Err(DENIED); }
    // The stage is its writer's, who signs here: the verifier gives its receipt to nobody else.
    let metas = [InstructionAccount::writable_signer(writer.address()), InstructionAccount::writable(stage.address())];
    pinocchio::cpi::invoke(&InstructionView { program_id: verifier.address(), accounts: &metas, data: &[OP_FINALIZE_EPHEMERAL_CLOSE] }, &[&*writer, &*stage])?;
    let returned = pinocchio::cpi::get_return_data().ok_or(refused(Refused::Receipt))?;
    let before = went(id, vault, record, &dg(&r.account))?;
    let (lamports, after) =
        r.takes(vault.address().as_array(), to.address().as_array(), before, returned.program_id().as_array(), returned.as_slice()).map_err(refused)?;
    mark(id, writer, vault, first, &r.account, &r.nfs[0])?;
    mark(id, writer, vault, second, &r.account, &r.nfs[1])?;
    has_gone(id, writer, vault, record, &dg(&r.account), &after)?;
    // As every account of the state: out of what batches took in and did not pay.
    let most = rd_u64(&v, V_TAKEN).checked_sub(rd_u64(&v, V_EXITED)).ok_or(OVERFLOW)?;
    draw(vault, &v, V_ESCAPED, lamports, most)?;
    credit(to, lamports)
}

/// A bearer spend shares the ordinary note marks. It releases no cash
/// at this account. The caller pays out of the issuing venue instead.
#[inline(never)]
pub(super) fn burn(id: &Address, writer: &AccountView, vault: &AccountView, to: &Address, a: &mut [AccountView]) -> Result<crate::note_out::Burn, ProgramError> {
    let [run, record, first, second, verifier, stage] = a else { return Err(BAD) };
    let r = run_of(id, run)?;
    if verifier.address().as_array() != &r.verifier || r.port >> 63 != 1 { return Err(DENIED); }
    let metas = [InstructionAccount::writable_signer(writer.address()), InstructionAccount::writable(stage.address())];
    pinocchio::cpi::invoke(&InstructionView { program_id: verifier.address(), accounts: &metas, data: &[OP_FINALIZE_EPHEMERAL_CLOSE] }, &[writer, &*stage])?;
    let returned = pinocchio::cpi::get_return_data().ok_or(refused(Refused::Receipt))?;
    let mut before = went(id, vault, record, &dg(&r.account))?;
    let burn = r.burn(vault.address().as_array(), to.as_array(), before, returned.program_id().as_array(), returned.as_slice()).map_err(refused)?;
    mark(id, writer, vault, first, &r.account, &r.nfs[0])?;
    mark(id, writer, vault, second, &r.account, &r.nfs[1])?;
    before.shown = before.shown.checked_add(2).ok_or(OVERFLOW)?;
    has_gone(id, writer, vault, record, &dg(&r.account), &before)?;
    Ok(burn)
}

/// Close a run, for its payer ([`CLOSE`]).
#[inline(never)]
fn close(id: &Address, a: &mut [AccountView]) -> ProgramResult {
    let [payer, run] = a else { return Err(BAD) };
    if !payer.is_signer() || payer.address().as_array() != &run_of(id, run)?.payer {
        return Err(DENIED);
    }
    wipe_close_and_refund(run, payer)
}

pub(super) fn process(id: &Address, a: &mut [AccountView], op: u8, data: &[u8]) -> ProgramResult {
    match op {
        OPEN | OPEN_LEG => open(id, a, op, data),
        crate::wind_out::rights::OPEN_NOTE => open(id, a, op, data),
        ITEMS => items(id, a, data),
        OUT if data.is_empty() => out(id, a),
        CLOSE if data.is_empty() => close(id, a),
        _ => Err(BAD),
    }
}
