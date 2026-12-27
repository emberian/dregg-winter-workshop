// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the Solana programs over `dsig-solana-wire` share about accounts: program addresses made and closed, and the accounts of keys.
#![no_std]
#![cfg(target_os = "solana")]

use dsig_solana_wire::keccak::{Keccak256Oracle, SBF_VK_SINGLE_HASH_LIMIT, SolKeccak256, sbf_vk_leaf, sbf_vk_root};
use dsig_solana_wire::wire::*;
use pinocchio::{
    AccountView, Address, ProgramResult, Resize,
    cpi::{Seed, Signer},
    error::ProgramError,
    sysvars::{Sysvar, rent::Rent},
};
use pinocchio_system::instructions::{CreateAccountAllowPrefund, Funding};

pub const BAD: ProgramError = ProgramError::InvalidInstructionData;
pub const STATE: ProgramError = ProgramError::InvalidAccountData;

#[inline(always)]
pub fn rd_u16(b: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([b[off], b[off + 1]])
}

#[inline(always)]
pub fn wr_u16(b: &mut [u8], off: usize, v: u16) {
    b[off..off + 2].copy_from_slice(&v.to_le_bytes());
}

#[inline(always)]
pub fn rd_u32(b: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

#[inline(always)]
pub fn wr_u32(b: &mut [u8], off: usize, v: u32) {
    b[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

#[inline(always)]
pub fn rd_u64(b: &[u8], off: usize) -> u64 {
    u64::from_le_bytes([
        b[off], b[off + 1], b[off + 2], b[off + 3], b[off + 4], b[off + 5], b[off + 6], b[off + 7],
    ])
}

/// Create the PDA at `seeds` (2 to 4), topping up whatever lamports it already holds.
pub fn create_pda_funded(
    id: &Address,
    payer: &AccountView,
    target: &AccountView,
    seeds: &[&[u8]],
    initial_size: usize,
    final_rent_size: usize,
) -> ProgramResult {
    if !payer.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if !(2..=4).contains(&seeds.len()) {
        return Err(BAD);
    }
    let (address, bump) = Address::find_program_address(seeds, id);
    if target.address() != &address
        || !target.owned_by(&pinocchio_system::ID)
        || target.data_len() != 0
    {
        return Err(ProgramError::InvalidSeeds);
    }
    let rent = Rent::get()?.try_minimum_balance(final_rent_size)?;
    let lamports = rent.saturating_sub(target.lamports());
    let bump_arr = [bump];
    let mut signer_seeds = [
        Seed::from(seeds[0]),
        Seed::from(seeds[1]),
        Seed::from(seeds.get(2).copied().unwrap_or(&bump_arr)),
        Seed::from(&bump_arr),
        Seed::from(&bump_arr),
    ];
    if let Some(fourth) = seeds.get(3) {
        signer_seeds[3] = Seed::from(*fourth);
    }
    let signer_seeds = &signer_seeds[..seeds.len() + 1];
    CreateAccountAllowPrefund {
        to: target,
        space: initial_size as u64,
        owner: id,
        funding: if lamports == 0 {
            None
        } else {
            Some(Funding { from: payer, lamports })
        },
    }
    .invoke_signed(&[Signer::from(signer_seeds)])
}

pub fn credit(to: &mut AccountView, amount: u64) -> ProgramResult {
    to.set_lamports(
        to.lamports()
            .checked_add(amount)
            .ok_or(ProgramError::ArithmeticOverflow)?,
    );
    Ok(())
}

pub fn close_and_refund(target: &mut AccountView, refund: &mut AccountView) -> ProgramResult {
    credit(refund, target.lamports())?;
    target.close()
}

/// Zero `target`'s data, then close it to `refund`: the account leaves this program with no
/// lamports and no bytes, so nothing reads a stale header if its address is ever funded again.
pub fn wipe_close_and_refund(target: &mut AccountView, refund: &mut AccountView) -> ProgramResult {
    if target.address() == refund.address() {
        return Err(BAD);
    }
    target.try_borrow_mut()?.fill(0);
    close_and_refund(target, refund)
}

// These phases cannot be written to or used as a verifying key. Start
// hashing only after all source and lowered bytes have been checked.
// A key whose check takes several calls is not written to from the first of them on.
const VK_CHECKING: u8 = 6;
const VK_HASH_LEFT: u8 = 4;
const VK_HASH_RIGHT: u8 = 5;

fn seal_vk(head: &mut [u8], payload: &[u8]) {
    let h = SolKeccak256;
    let digest = match head[VK_PHASE] {
        VK_HASH_LEFT => {
            head[VK_DIGEST..VK_PHASE].copy_from_slice(&sbf_vk_leaf(&h, payload, false));
            head[VK_PHASE] = VK_HASH_RIGHT;
            return;
        }
        VK_HASH_RIGHT => {
            let left = head[VK_DIGEST..VK_PHASE].try_into().unwrap();
            sbf_vk_root(&h, payload.len(), left, &sbf_vk_leaf(&h, payload, true))
        }
        _ if payload.len() > SBF_VK_SINGLE_HASH_LIMIT => {
            head[VK_PHASE] = VK_HASH_LEFT;
            return;
        }
        _ => h.keccak256(payload),
    };
    head[VK_DIGEST..VK_PHASE].copy_from_slice(&digest);
    head[VK_PHASE] = PHASE_FROZEN;
}

/// The instructions on the account of a key: `OP_INIT_VK`, `OP_WRITE_VK`, `OP_FREEZE_VK`, `OP_KEEP_VK` and `OP_CLOSE_VK`. A key written whole is sealed
/// under the digest of its bytes once `admitted(head, payload)` is true; false is that it goes on in another call, by what it left in
/// the head.
pub fn key(
    id: &Address,
    accounts: &mut [AccountView],
    op: u8,
    data: &[u8],
    admitted: impl FnOnce(&mut [u8], &[u8]) -> Result<bool, ProgramError>,
) -> ProgramResult {
    match (op, accounts) {
        // OP_INIT_VK: data = [vk_salt: 32 B][total_vk_len: u32]
        // accounts = [writer (signer), vk_pda (mut), system_program]
        (OP_INIT_VK, [writer, vk, system])
            if data.len() == 36 && system.address() == &pinocchio_system::ID =>
        {
            let salt = &data[0..32];
            let total_len = rd_u32(data, 32) as usize;
            if total_len < 44 || total_len > MAX_VK_BYTES {
                return Err(BAD);
            }
            let final_size = VK_HEADER_BYTES + total_len;
            let init_size = final_size.min(MAX_RESIZE_STEP);
            create_pda_funded(
                id,
                writer,
                vk,
                &[VK_SEED, writer.address().as_ref(), salt],
                init_size,
                final_size,
            )?;
            let mut v = vk.try_borrow_mut()?;
            v[0..8].copy_from_slice(VK_MAGIC);
            v[VK_WRITER..VK_DIGEST].copy_from_slice(writer.address().as_ref());
            v[VK_PHASE] = PHASE_WRITING;
            wr_u32(&mut v, VK_TOTAL_LEN, total_len as u32);
            wr_u32(&mut v, VK_WRITTEN, 0);
            Ok(())
        }

        // OP_WRITE_VK: data = [offset: u32][chunk bytes]
        // In any order, and again, until the first call that checks the key: its digest is of all of it, so a piece that is not there makes another key, which nobody asks for. So all pieces can go out at once.
        // `VK_WRITTEN` is the end of the last one. Without bytes the account grows by one step.
        // accounts = [writer (signer), vk_pda (mut)]
        (OP_WRITE_VK, [writer, vk]) if data.len() >= 4 && data.len() <= 4 + MAX_CHUNK => {
            if !writer.is_signer() || !vk.owned_by(id) || vk.data_len() < VK_HEADER_BYTES {
                return Err(STATE);
            }
            let (total_len, cur_written) = {
                let v = vk.try_borrow()?;
                if &v[0..8] != VK_MAGIC || &v[VK_WRITER..VK_DIGEST] != writer.address().as_ref() {
                    return Err(STATE);
                }
                if v[VK_PHASE] != PHASE_WRITING {
                    return Err(ProgramError::Custom(ERR_FROZEN));
                }
                (rd_u32(&v, VK_TOTAL_LEN) as usize, rd_u32(&v, VK_WRITTEN) as usize)
            };
            let offset = rd_u32(data, 0) as usize;
            let chunk = &data[4..];
            let end = offset.checked_add(chunk.len()).ok_or(BAD)?;
            if end > total_len && !chunk.is_empty() {
                return Err(BAD);
            }
            let final_size = VK_HEADER_BYTES + total_len;
            let cur_len = vk.data_len();
            if cur_len < final_size {
                let grow = (cur_len + MAX_RESIZE_STEP).min(final_size);
                vk.resize(grow)?;
            }
            if chunk.is_empty() {
                return Ok(());
            }
            if vk.data_len() < VK_HEADER_BYTES + end {
                return Err(ProgramError::Custom(ERR_INCOMPLETE_UPLOAD));
            }
            let mut v = vk.try_borrow_mut()?;
            v[VK_HEADER_BYTES + offset..VK_HEADER_BYTES + end].copy_from_slice(chunk);
            wr_u32(&mut v, VK_WRITTEN, end.max(cur_written) as u32);
            Ok(())
        }

        // OP_FREEZE_VK: data = []
        // accounts = [writer (signer), vk_pda (mut)]
        // Called until its phase is `PHASE_FROZEN`: `admitted` may take several calls over a large key, and the last hash the payload.
        (OP_FREEZE_VK, [writer, vk]) if data.is_empty() => {
            if !writer.is_signer() || !vk.owned_by(id) || vk.data_len() < VK_HEADER_BYTES {
                return Err(STATE);
            }
            let mut v = vk.try_borrow_mut()?;
            if &v[0..8] != VK_MAGIC || &v[VK_WRITER..VK_DIGEST] != writer.address().as_ref() {
                return Err(STATE);
            }
            if !matches!(v[VK_PHASE], PHASE_WRITING | VK_CHECKING | VK_HASH_LEFT | VK_HASH_RIGHT) {
                return Err(ProgramError::Custom(ERR_FROZEN));
            }
            let total_len = rd_u32(&v, VK_TOTAL_LEN) as usize;
            let written = rd_u32(&v, VK_WRITTEN) as usize;
            if written != total_len || v.len() < VK_HEADER_BYTES + total_len {
                return Err(ProgramError::Custom(ERR_INCOMPLETE_UPLOAD));
            }
            let (head, payload) = v.split_at_mut(VK_HEADER_BYTES);
            let payload = &payload[..total_len];
            if matches!(head[VK_PHASE], VK_HASH_LEFT | VK_HASH_RIGHT) || admitted(head, payload)? {
                seal_vk(head, payload);
            } else {
                // The next call goes on from what this one has checked, so nothing of it changes any more.
                head[VK_PHASE] = VK_CHECKING;
            }
            Ok(())
        }

        // OP_KEEP_VK: data = []
        // accounts = [writer (signer), vk_pda (mut)]
        // From here on its writer is its own address, for which only this program could sign and never does: nobody closes it.
        (OP_KEEP_VK, [writer, vk]) if data.is_empty() => {
            if !writer.is_signer() || !vk.owned_by(id) || vk.data_len() < VK_HEADER_BYTES {
                return Err(STATE);
            }
            let own = vk.address().clone();
            let mut v = vk.try_borrow_mut()?;
            if &v[0..8] != VK_MAGIC || &v[VK_WRITER..VK_DIGEST] != writer.address().as_ref() || v[VK_PHASE] != PHASE_FROZEN {
                return Err(STATE);
            }
            v[VK_WRITER..VK_DIGEST].copy_from_slice(own.as_ref());
            Ok(())
        }

        // OP_CLOSE_VK: data = []
        // accounts = [writer (signer, mut, rent recipient), vk_pda (mut)]
        // In any phase: aborts an upload or retires a frozen VK that is not kept. No account links to a VK
        // address; stages and pins re-check its digest (see `OP_CLOSE_VK`).
        (OP_CLOSE_VK, [writer, vk]) if data.is_empty() => {
            if !writer.is_signer() {
                return Err(ProgramError::MissingRequiredSignature);
            }
            if !vk.owned_by(id) || vk.data_len() < VK_HEADER_BYTES {
                return Err(STATE);
            }
            {
                let v = vk.try_borrow()?;
                if &v[0..8] != VK_MAGIC {
                    return Err(STATE);
                }
                if &v[VK_WRITER..VK_DIGEST] != writer.address().as_ref() {
                    return Err(ProgramError::IncorrectAuthority);
                }
            }
            wipe_close_and_refund(vk, writer)
        }

        _ => Err(BAD),
    }
}
