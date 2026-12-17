// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The fill adapter holds checked Ethereum heads and proves fills and gaps
//! against them. A head is advanced on chain by a sync-committee light-client
//! step (`light`); neither a pending head nor another account of this
//! program is a tip. The witness is untrusted. Only the adapter writes the
//! origin root.
#![cfg_attr(target_os = "solana", no_std)]

use dreggference_wire::solana_fill::{
    evidence::{
        history::{self, Cursor},
        verify, verify_empty, Checkpoint, COMMITTEE_TAG, ETH_FINAL, HEAD_ACCOUNT_BYTES,
    },
    origin::{ABSENCE_TAG, FIRST_TAG, INDEXED_TAG, STAGING_TAG},
};
use pinocchio::{error::ProgramError, AccountView, Address, ProgramResult, Resize};

#[cfg(target_os = "solana")]
pinocchio::program_entrypoint!(process, 2);
#[cfg(target_os = "solana")]
pinocchio::default_allocator!();
#[cfg(target_os = "solana")]
pinocchio::nostd_panic_handler!();

pub mod light;

const BAD: ProgramError = ProgramError::InvalidInstructionData;

/// 1 and 2 accept inline fill and gap. 4 uploads a signed prefix.
/// 5 and 6 append the suffix and verify the fill or gap respectively.
/// 3 closes a result or partial upload to the signing key's chosen address.
/// 7 starts a signed historical cursor. 8 continues it without the tip.
/// 9 anchors a head (upgrade authority), 10 seals a staged committee and
/// 12 advances a head by a checked light-client step (see `light`).
pub fn process(program: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    match data.split_first() {
        Some((9, body)) => return light::anchor(program, accounts, body),
        Some((10, [])) => {
            let [committee] = accounts else {
                return Err(ProgramError::NotEnoughAccountKeys);
            };
            if !committee.owned_by(program) {
                return Err(ProgramError::IncorrectProgramId);
            }
            return light::seal(committee);
        }
        Some((12, [n @ (1 | 2), expected @ ..])) if expected.len() == 32 => {
            let (head, rest) = accounts.split_first_mut().ok_or(ProgramError::NotEnoughAccountKeys)?;
            let n = usize::from(*n);
            if !head.owned_by(program) || rest.len() <= n {
                return Err(ProgramError::InvalidAccountData);
            }
            let (committees, pages) = rest.split_at(n);
            if committees.iter().chain(pages).any(|a| !a.owned_by(program) || a.is_writable()) {
                return Err(ProgramError::InvalidAccountData);
            }
            let upload = light::assemble(pages)?;
            return light::advance(head, committees, &upload, expected);
        }
        _ => {}
    }
    let [first, second] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if first.address() == second.address() || !second.is_writable() {
        return Err(ProgramError::InvalidArgument);
    }
    if data == [3] {
        return close(program, first, second);
    }
    if !second.owned_by(program) {
        return Err(ProgramError::IncorrectProgramId);
    }
    let (op, body) = data.split_first().ok_or(BAD)?;
    if *op == 4 {
        if !first.is_signer() {
            return Err(ProgramError::MissingRequiredSignature);
        }
        append(second, body)?;
        return Ok(());
    }
    if *op == 8 {
        if !first.is_signer() {
            return Err(ProgramError::MissingRequiredSignature);
        }
        let cursor = Cursor::decode(&second.try_borrow()?).ok_or(BAD)?;
        return advance(second, cursor, body);
    }
    if !first.owned_by(program) {
        return Err(ProgramError::InvalidAccountData);
    }
    let checkpoint = first.try_borrow()?;
    let historical = checkpoint.starts_with(history::TAG);
    // Privileges are shared by the transaction. A following close may
    // promote a signed adapter cursor, never the retained checkpoint.
    if first.is_writable() && !(historical && first.is_signer()) {
        return Err(ProgramError::InvalidAccountData);
    }
    let cursor = if historical {
        Some(Cursor::decode(&checkpoint).ok_or(BAD)?)
    } else {
        if checkpoint.len() != HEAD_ACCOUNT_BYTES || &checkpoint[..8] != ETH_FINAL {
            return Err(ProgramError::InvalidAccountData);
        }
        None
    };
    let spine = &checkpoint[8..40];
    let pin = Checkpoint::decode(&checkpoint[40..132]).ok_or(BAD)?;
    if *op == 7 {
        if historical || &*second.try_borrow()? != &[0; history::SIZE] {
            return Err(BAD);
        }
        return advance(
            second,
            Cursor::new(spine.try_into().map_err(|_| BAD)?, pin),
            body,
        );
    }
    if matches!(*op, 5 | 6) {
        let n = append(second, body)?;
        let packed = {
            let data = second.try_borrow()?;
            if n + 12 != data.len() {
                return Err(BAD);
            }
            let verified = receipt(cursor.as_ref(), &pin, spine, *op == 5, &data[12..])?;
            if verified.len() > data.len() {
                return Err(BAD);
            }
            verified
        };
        second.resize(packed.len())?;
        second.try_borrow_mut()?.copy_from_slice(&packed);
        return Ok(());
    }
    let mut record = second.try_borrow_mut()?;
    if record.len() != 104 || record.iter().any(|&x| x != 0) {
        return Err(ProgramError::AccountAlreadyInitialized);
    }
    if !matches!(*op, 1 | 2) {
        return Err(BAD);
    }
    let packed = receipt(cursor.as_ref(), &pin, spine, *op == 1, body)?;
    if packed.len() != record.len() {
        return Err(BAD);
    }
    record.copy_from_slice(&packed);
    Ok(())
}

fn advance(account: &mut AccountView, cursor: Cursor, page: &[u8]) -> ProgramResult {
    if !account.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let next = decode_page(cursor, page)?;
    account.try_borrow_mut()?.copy_from_slice(&next.encode());
    Ok(())
}

extern crate alloc;
#[inline(never)]
fn receipt(
    cursor: Option<&Cursor>,
    pin: &Checkpoint,
    spine: &[u8],
    positive: bool,
    bytes: &[u8],
) -> Result<alloc::vec::Vec<u8>, ProgramError> {
    if let Some(c) = cursor {
        c.check_target(bytes).map_err(|_| BAD)?;
    }
    if positive {
        let v = verify(pin, bytes).map_err(|_| BAD)?;
        if v.fill.claim.spine_scope != spine {
            return Err(BAD);
        }
        return v.record().ok_or(BAD);
    }
    let v = verify_empty(pin, bytes).map_err(|_| BAD)?;
    if &v.order[156..188] != spine {
        return Err(BAD);
    }
    let mut record = alloc::vec![0;104];
    record[..8].copy_from_slice(ABSENCE_TAG);
    record[8..40].copy_from_slice(spine);
    record[40..72].copy_from_slice(&v.intent_id);
    record[72..].copy_from_slice(&v.checkpoint);
    Ok(record)
}

/// An upload is never an outbox record. The ephemeral signer alone
/// appends at the confirmed cursor, verifies the suffix or aborts.
fn append(scratch: &mut AccountView, body: &[u8]) -> Result<usize, ProgramError> {
    if !scratch.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let (offset, chunk) = body.split_first_chunk::<4>().ok_or(BAD)?;
    let start = u32::from_le_bytes(*offset) as usize;
    let mut b = scratch.try_borrow_mut()?;
    if !(104..=65547).contains(&b.len()) || chunk.is_empty() || start + 12 + chunk.len() > b.len() {
        return Err(BAD);
    }
    if start == 0 {
        if b[..12] != [0; 12] {
            return Err(BAD);
        }
        b[..8].copy_from_slice(STAGING_TAG);
    } else if &b[..8] != STAGING_TAG || b[8..12] != *offset {
        return Err(BAD);
    }
    let end = start + chunk.len();
    b[12 + start..12 + end].copy_from_slice(chunk);
    b[8..12].copy_from_slice(&(end as u32).to_le_bytes());
    Ok(end)
}

fn close(
    program: &Address,
    record: &mut AccountView,
    recipient: &mut AccountView,
) -> ProgramResult {
    if !record.owned_by(program) || !record.is_writable() || !record.is_signer() {
        return Err(ProgramError::InvalidArgument);
    }
    {
        let bytes = record.try_borrow()?;
        if bytes.len() < 104
            || (&bytes[..8] != FIRST_TAG
                && &bytes[..8] != ABSENCE_TAG
                && &bytes[..8] != INDEXED_TAG
                && &bytes[..8] != STAGING_TAG
                && &bytes[..8] != COMMITTEE_TAG
                && &bytes[..8] != history::TAG)
        {
            return Err(ProgramError::InvalidAccountData);
        }
    }
    let total = recipient
        .lamports()
        .checked_add(record.lamports())
        .ok_or(ProgramError::ArithmeticOverflow)?;
    recipient.set_lamports(total);
    record.set_lamports(0);
    record.close()
}

/// Page-local byte deltas. Never trust a shared field. Reconstruct each
/// full canonical header and run the very same hash and ordering checks.
/// A raw Osaka list cannot start with zero, so raw pages remain unambiguous.
#[inline(never)]
fn decode_page(mut cursor: Cursor, data: &[u8]) -> Result<Cursor, ProgramError> {
    let Some((&0, mut page)) = data.split_first() else {
        return cursor.advance(data).map_err(|_| BAD);
    };
    let mut bytes = [0; 1024];
    let mut previous = 0;
    if page.is_empty() {
        return Err(BAD);
    }
    while !page.is_empty() {
        let (metadata, tail) = page.split_first_chunk::<3>().ok_or(BAD)?;
        page = tail;
        let size = u16::from_be_bytes([metadata[0], metadata[1]]) as usize;
        if size == 0 || size > bytes.len() {
            return Err(BAD);
        }
        if size > previous {
            bytes[previous..size].fill(0);
        }
        previous = size;
        let mut end = 0;
        for _ in 0..metadata[2] {
            let (range, tail) = page.split_first_chunk::<4>().ok_or(BAD)?;
            let start = u16::from_be_bytes([range[0], range[1]]) as usize;
            let n = u16::from_be_bytes([range[2], range[3]]) as usize;
            if n == 0 || start < end || start + n > size {
                return Err(BAD);
            }
            end = start + n;
            let (patch, rest) = tail.split_at_checked(n).ok_or(BAD)?;
            bytes[start..end].copy_from_slice(patch);
            page = rest;
        }
        cursor = cursor.advance(&bytes[..size]).map_err(|_| BAD)?;
    }
    Ok(cursor)
}
