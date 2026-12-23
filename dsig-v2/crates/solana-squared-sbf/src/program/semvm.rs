// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checks of `SemVm` proofs ([`crate::semvm::machine`]).
//!
//! The account of a check is made by its payer, of the size its key and its proof take, and given to this program; the payer writes
//! the proof into it and has it checked, call by call. A call says how many of the proof's words are written, in order from the
//! first: the check goes on over those, and a word it has taken into the transcript is not written again. The openings are all there
//! before the first is read.

use super::*;
use crate::bridge_vault::*;
use crate::semvm::machine::{self, CHECK_MAGIC, DONE, PROGRAM, SETTLED, UPLOAD, c, state_words};
use crate::semvm::settle;

/// The bytes of a sealed key's payload before its words, which start at a multiple of eight in the account.
const KEY_AT: usize = VK_HEADER_BYTES + 4;
const _: () = assert!(KEY_AT % 8 == 0);

pub(super) fn words(b: &[u8]) -> Result<&[u64], ProgramError> {
    if b.as_ptr() as usize % 8 != 0 {
        return Err(STATE);
    }
    // SAFETY: aligned, inside `b`, and any bytes are words.
    Ok(unsafe { core::slice::from_raw_parts(b.as_ptr().cast(), b.len() / 8) })
}

pub(super) fn words_mut(b: &mut [u8]) -> Result<&mut [u64], ProgramError> {
    if b.as_ptr() as usize % 8 != 0 {
        return Err(STATE);
    }
    // SAFETY: as in `words`, and `b` is borrowed for as long.
    Ok(unsafe { core::slice::from_raw_parts_mut(b.as_mut_ptr().cast(), b.len() / 8) })
}

/// The words of a sealed key, given its account's data.
pub(super) fn key(v: &[u8]) -> Result<&[u64], ProgramError> {
    if v.len() < KEY_AT || &v[..8] != VK_MAGIC || v[VK_PHASE] != PHASE_FROZEN {
        return Err(STATE);
    }
    words(v.get(KEY_AT..VK_HEADER_BYTES + rd_u32(v, VK_TOTAL_LEN) as usize).ok_or(STATE)?)
}

pub(super) fn digest_words(d: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|i| rd_u64(d, 8 * i))
}

fn bytes_of(w: &[u64]) -> &[u8] {
    crate::semvm::machine::bytes(w)
}

/// The words of a check that `payer`, who signed, opened.
fn opened<'a>(payer: &AccountView, owned: bool, d: &'a mut [u8]) -> Result<&'a mut [u64], ProgramError> {
    let w = words_mut(d)?;
    if !owned || !payer.is_signer() || w.len() < c::LEN || w[c::MAGIC] != CHECK_MAGIC || bytes_of(&w[c::PAYER..c::KEY]) != payer.address().as_ref() {
        return Err(STATE);
    }
    Ok(w)
}

pub(super) fn process(id: &Address, a: &mut [AccountView], op: u8, data: &[u8]) -> ProgramResult {
    match (op, a) {
        // Accounts: payer (signer), sealed key, the check's account, new and zero.
        (CHECK_OPEN, [payer, vk, check]) if data.is_empty() => {
            if !payer.is_signer() || !vk.owned_by(id) || !check.owned_by(id) {
                return Err(STATE);
            }
            let v = vk.try_borrow()?;
            let mut d = check.try_borrow_mut()?;
            let k = key(&v)?;
            let state = state_words(k).ok_or(STATE)?;
            let w = words_mut(&mut d)?;
            if w.len() <= state || w[..c::LEN].iter().any(|x| *x != 0) {
                return Err(STATE);
            }
            w[c::PAYER..c::KEY].copy_from_slice(&digest_words(payer.address().as_array()));
            w[c::KEY..c::PHASE].copy_from_slice(&digest_words(v[VK_DIGEST..VK_PHASE].try_into().expect("a digest")));
            w[c::PHASE] = UPLOAD;
            w[c::PROOF] = (w.len() - state) as u64;
            w[c::ABSORBED] = k[machine::k::ABSORBED];
            w[c::MAGIC] = CHECK_MAGIC;
            Ok(())
        }
        // Data: the offset in the proof, then bytes of it. Accounts: payer (signer), check.
        (CHECK_WRITE, [payer, check]) if data.len() > 4 => {
            let owned = check.owned_by(id);
            let mut d = check.try_borrow_mut()?;
            let end = d.len();
            let w = opened(payer, owned, &mut d)?;
            let at = rd_u32(data, 0);
            if !machine::writable(w, at as u64 / 8) {
                return Err(ProgramError::Custom(ERR_FROZEN));
            }
            let from = (end - 8 * w[c::PROOF] as usize).checked_add(at as usize).ok_or(BAD)?;
            d.get_mut(from..from + data.len() - 4).ok_or(BAD)?.copy_from_slice(&data[4..]);
            Ok(())
        }
        // Data: the compute units to spend, and how many words of the proof are written. Accounts: payer (signer), sealed key, the
        // sealed rows of circuits it names, check.
        (CHECK_CRANK, [payer, vk, book, check]) if data.len() == 8 => {
            if !vk.owned_by(id) || !book.owned_by(id) {
                return Err(STATE);
            }
            let owned = check.owned_by(id);
            let v = vk.try_borrow()?;
            let mut d = check.try_borrow_mut()?;
            let w = opened(payer, owned, &mut d)?;
            if bytes_of(&w[c::KEY..c::PHASE]) != &v[VK_DIGEST..VK_PHASE] {
                return Err(STATE);
            }
            let (k, b) = (key(&v)?, book.try_borrow()?);
            let rows = key(&b)?;
            if state_words(k).is_none() || bytes_of(&k[machine::k::BOOK..][..4]) != &b[VK_DIGEST..VK_PHASE] {
                return Err(STATE);
            }
            if w[c::PHASE] == UPLOAD {
                w[c::PHASE] = PROGRAM;
            }
            machine::crank(&SolKeccak256, k, rows, w, rd_u32(data, 0) as u64, rd_u32(data, 4) as u64).map_err(|e| ProgramError::Custom(e as u32))?;
            Ok(())
        }
        // Data: 1 for deposits the batch took in or 2 for exits it paid, then the next of them, to whom and lamports each. Accounts:
        // payer (signer), vault, check. The first of these calls fixes which batch of the vault it is.
        (CHECK_FLOWS, [payer, vault, check]) if !data.is_empty() => {
            let v = super::bridge::vault_of(id, vault)?;
            let owned = check.owned_by(id);
            let mut d = check.try_borrow_mut()?;
            let w = opened(payer, owned, &mut d)?;
            if w[c::PHASE] != DONE {
                return Err(STATE);
            }
            let b = settle::batch(w).ok_or(STATE)?;
            let chain = v[V_INBOX_CHAIN..V_TAKEN].try_into().expect("a digest");
            b.begin(vault.address().as_array(), rd_u64(&v, V_SEQ), rd_u64(&v, V_INBOX), chain);
            if bytes_of(&b.vault) != vault.address().as_ref() {
                return Err(STATE);
            }
            b.flows(&SolKeccak256, data[0], &data[1..]).map_err(|e| ProgramError::Custom(e as u32))
        }
        // Data: the digests of the keys the vault settles by. Accounts: payer (signer), vault, check; and when the proof leaves claims,
        // the account in which this program established them, whoever's it is.
        (CHECK_SETTLE, [payer, vault, check, claims @ ..]) if claims.len() < 2 => {
            let v = super::bridge::vault_of(id, vault)?;
            let owned = check.owned_by(id);
            let mut d = check.try_borrow_mut()?;
            let w = opened(payer, owned, &mut d)?;
            if w[c::PHASE] != DONE {
                return Err(STATE);
            }
            let key: [u64; 4] = w[c::KEY..c::PHASE].try_into().expect("a digest");
            let b = settle::batch(w).ok_or(STATE)?;
            if bytes_of(&b.vault) != vault.address().as_ref() {
                return Err(STATE);
            }
            let shown = match claims {
                [c] if c.owned_by(id) => Some(c.try_borrow()?),
                [] => None,
                _ => return Err(STATE),
            };
            let shown = match &shown {
                Some(c) => Some(crate::claim_run::head(c).ok_or(STATE)?),
                None => None,
            };
            b.is_whole(&SolKeccak256, &v[V_EXECUTION..V_WINDOW], &key, data, shown).map_err(|e| ProgramError::Custom(e as u32))?;
            b.entries = u64::from(b.is_of_entries(shown));
            w[c::PHASE] = SETTLED;
            Ok(())
        }
        // Accounts: payer (signer), check.
        (CHECK_CLOSE, [payer, check]) if data.is_empty() => {
            let owned = check.owned_by(id);
            opened(payer, owned, &mut check.try_borrow_mut()?)?;
            wipe_close_and_refund(check, payer)
        }
        _ => Err(BAD),
    }
}
