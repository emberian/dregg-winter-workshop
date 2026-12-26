// SPDX-License-Identifier: AGPL-3.0-or-later
//! Entries hidden until their place is fixed ([`crate::sealed`]; Lean `SolanaSquaredBook/Mempool`).

use super::bridge::{Entry, enqueue, live, signatures, vault_of};
use super::*;
use crate::bridge_vault::*;
use crate::keccak::SolKeccak256 as H;
use crate::ledger_run::{self, CALL, ZERO, carried};
use crate::sealed::*;
use dsig_solana_accounts::rd_u64;
use pinocchio::sysvars::{Sysvar, clock::Clock};
use pinocchio_system::instructions::Transfer;

const DENIED: ProgramError = ProgramError::MissingRequiredSignature;

fn at32(b: &[u8], at: usize) -> [u8; 32] {
    b[at..at + 32].try_into().expect("32 bytes")
}

/// Post a hidden message. Whoever signs this instruction signs the message, as `POST` has it, so who signs is not hidden, and neither are its lamports.
/// Data: lamports for the account that pays for the message, the address that has them back if it is not run, the commitment, the envelope.
/// Accounts: payer (signer), vault, record, system program, then the message's signers in its order (signers).
#[inline(never)]
fn seal(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [payer, vault, record, system, signers @ ..] = a else { return Err(BAD) };
    if data.len() <= 72 || signers.is_empty() || signers.len() > MAX_CALL_ACCOUNTS || system.address() != &pinocchio_system::ID {
        return Err(BAD);
    }
    if rd_u64(&live(id, vault)?, V_KEYS) == 0 {
        return Err(STATE);
    }
    let mut by = [0; 32 * MAX_CALL_ACCOUNTS];
    for (k, s) in by.chunks_exact_mut(32).zip(signers.iter()) {
        if !s.is_signer() {
            return Err(DENIED);
        }
        k.copy_from_slice(s.address().as_ref());
    }
    let by = &by[..32 * signers.len()];
    let mut to = [0; 50];
    to[..32].copy_from_slice(&by[..32]);
    let amount = rd_u64(data, 0);
    let mut rest = [0; 64];
    rest[..32].copy_from_slice(&signers_digest(&H, by));
    rest[32..].copy_from_slice(&envelope_digest(&H, &data[72..]));
    let what = crate::claim_run::dg(&data[40..72]);
    enqueue(id, payer, vault, record, &Entry { amount, to: &to, back: &at32(data, 8), kind: SEALED, what, message: &rest })?;
    Transfer { from: payer, to: vault, lamports: amount }.invoke()
}

/// `t` of the vault's holders signed `message`.
fn vouched(v: &[u8; VAULT_LEN], holders: &[u8], sysvar: &AccountView, index: u8, message: &[u8]) -> ProgramResult {
    if holders.len() != 32 * v[V_HOLDERS_N] as usize || holders_root(&H, holders)[..] != v[V_HOLDERS..V_HOLDERS_N] {
        return Err(DENIED);
    }
    let mut seen = 0u32;
    signatures(sysvar, index, |key, m| {
        if m != message {
            return Err(DENIED);
        }
        seen |= 1 << holders.as_chunks::<32>().0.iter().position(|k| k == key).ok_or(DENIED)?;
        Ok(())
    })?;
    if seen.count_ones() < v[V_HOLDERS_T] as u32 { Err(DENIED) } else { Ok(()) }
}

/// Say what the first entries that wait became. Data: the holders' word, as the index of the signatures' instruction, how many holders' keys follow and the
/// keys, or two zeros where no outcome is theirs to say; then the outcomes ([`Outcome`]). Accounts: vault, instructions sysvar, the entries' records in
/// order. Anybody's call, and a frozen vault takes it too: what waits there is given back by its record whatever it became.
#[inline(never)]
fn resolve(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [vault, sysvar, records @ ..] = a else { return Err(BAD) };
    let [index, n, rest @ ..] = data else { return Err(BAD) };
    let (holders, mut outcomes) = rest.split_at_checked(32 * *n as usize).ok_or(BAD)?;
    let v = vault_of(id, vault)?;
    let (mut at, end) = (rd_u64(&v, V_RESOLVED), rd_u64(&v, V_DEPOSITS));
    if records.is_empty() || end - at < records.len() as u64 {
        return Err(BAD);
    }
    let theirs = *n != 0;
    if theirs {
        vouched(&v, holders, sysvar, *index, &word(&H, vault.address().as_array(), at, outcomes))?;
    }
    let now = Clock::get()?.slot;
    let mut chain = at32(&v, V_CHAIN);
    for record in records.iter_mut() {
        let (outcome, more) = Outcome::read(outcomes).ok_or(BAD)?;
        outcomes = more;
        // An index that the program made at this address, so the vault's entry of that number.
        let own = Address::find_program_address(&[DEPOSIT_SEED, vault.address().as_ref(), &at.to_le_bytes()], id).0;
        if record.address() != &own || !record.owned_by(id) || (outcome.is_theirs() && !theirs) {
            return Err(STATE);
        }
        let mut r = record.try_borrow_mut()?;
        if &r[..8] != DEPOSIT_SEED {
            return Err(STATE);
        }
        let kind = rd_u64(&r, D_KIND);
        let late = now > rd_u64(&r, D_SLOT).saturating_add(rd_u64(&v, V_KEYS));
        let salt = match (kind == SEALED, outcome) {
            (false, Outcome::Clear) => None,
            (true, Outcome::Opened { key, message }) if !late => {
                let signers = at32(&r, S_SIGNERS);
                if message.len() > MAX_MESSAGE || commitment(&H, vault.address().as_array(), &signers, key, message)[..] != r[D_DATA..D_SLOT] {
                    return Err(DENIED);
                }
                Some(opened_salt(&H, &signers, message))
            }
            (true, Outcome::None) => Some(ZERO),
            (true, Outcome::Expired) if late => Some(ZERO),
            _ => return Err(STATE),
        };
        if let Some(salt) = salt {
            r[D_KIND..D_DATA].copy_from_slice(&CALL.to_le_bytes());
            let data = ledger_run::bytes(&carried(&crate::claim_run::dg(&r[D_BACK..D_PAYER]), &salt));
            r[D_DATA..D_SLOT].copy_from_slice(&data);
        }
        let to = r[D_TO..D_CHAIN].try_into().expect("50 bytes");
        chain = deposit_link(&H, &chain, at, rd_u64(&r, D_AMOUNT), to, rd_u64(&r, D_KIND), &at32(&r, D_DATA));
        r[D_CHAIN..D_SUM].copy_from_slice(&chain);
        at += 1;
    }
    if !outcomes.is_empty() {
        return Err(BAD);
    }
    let mut v = vault.try_borrow_mut()?;
    v[V_RESOLVED..V_RESOLVED + 8].copy_from_slice(&at.to_le_bytes());
    v[V_CHAIN..V_DEPOSITED].copy_from_slice(&chain);
    Ok(())
}

pub(super) fn process(id: &Address, a: &mut [AccountView], op: u8, data: &[u8]) -> ProgramResult {
    match op {
        crate::sealed::SEAL => seal(id, a, data),
        crate::sealed::RESOLVE => resolve(id, a, data),
        _ => Err(BAD),
    }
}
