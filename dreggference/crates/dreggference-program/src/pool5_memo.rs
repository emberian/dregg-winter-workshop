// SPDX-License-Identifier: AGPL-3.0-or-later
//! Chain publication of `DRGPOOL5` discovery frames (opcodes `122`, `123`; see
//! [`dreggference_wire::pool5_memo`]). A writer stages the `memo_hash` preimage in its own buffer
//! PDA; publishing hashes it, requires the hash named in the buffer's seeds, logs the frames and
//! closes the buffer.

use dreggference_wire::pool5::POOL5_DISC;
use dreggference_wire::pool5_joinsplit::POOL5_JS_MEMO_TAG;
use dreggference_wire::pool5_memo::{
    accounts as acc, buffer_len, tagged_memo_hash, PublishPool5MemoArgs, WritePool5MemoArgs,
    CONTENT_OFFSET, POOL5_MEMO_BUFFER_DISC, POOL5_MEMO_EVENT_TAG, SEED_POOL5_MEMO, TAGGED_OFFSET,
};
use dreggference_wire::protocol::DreggError;
use pinocchio::{cpi::Seed, error::ProgramError, AccountView, Address, ProgramResult};

use crate::cpi::{close_pda_account, create_pda_account, err, verify_pda, writable_data};

fn invalid() -> ProgramError {
    err(DreggError::InvalidInstruction)
}

/// Content length a live buffer was created for, after checking owner and discriminator.
fn staged_len(buffer: &AccountView, program_id: &Address) -> Result<usize, ProgramError> {
    if !buffer.owned_by(program_id) {
        return Err(ProgramError::IncorrectProgramId);
    }
    let data = buffer.try_borrow()?;
    if data.len() < CONTENT_OFFSET || data[..8] != POOL5_MEMO_BUFFER_DISC {
        return Err(err(DreggError::InvalidAccountData));
    }
    let len = u32::from_le_bytes(data[8..12].try_into().map_err(|_| invalid())?) as usize;
    if data.len() != buffer_len(len) {
        return Err(err(DreggError::InvalidAccountData));
    }
    Ok(len)
}

/// `WRITE_POOL5_MEMO` (opcode `122`): `[writer (signer, writable), buffer (writable), system]`.
/// The first write to an empty buffer creates it at the size `content_len` names. Every write
/// copies its chunk at `offset`; a chunk past the content is refused.
#[inline(never)]
pub(crate) fn write_pool5_memo(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != acc::WRITE_LEN {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let args = WritePool5MemoArgs::decode(body).ok_or_else(invalid)?;
    let (head, tail) = accounts.split_at_mut(acc::WRITE_BUFFER);
    let writer = &head[acc::WRITE_WRITER];
    let buffer = &mut tail[0];
    if !writer.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let writer_key = *writer.address().as_array();
    let bump = verify_pda(
        buffer.address(),
        &[SEED_POOL5_MEMO, &args.pool_id, &writer_key, &args.memo_hash],
        program_id,
    )?;
    let len = args.content_len as usize;
    if buffer.data_len() == 0 {
        let bump_s = [bump];
        create_pda_account(
            writer,
            buffer,
            buffer_len(len),
            program_id,
            &[
                Seed::from(SEED_POOL5_MEMO),
                Seed::from(&args.pool_id[..]),
                Seed::from(&writer_key[..]),
                Seed::from(&args.memo_hash[..]),
                Seed::from(&bump_s),
            ],
        )?;
        let mut data = writable_data(buffer)?;
        data[..8].copy_from_slice(&POOL5_MEMO_BUFFER_DISC);
        data[8..TAGGED_OFFSET].copy_from_slice(&args.content_len.to_le_bytes());
        data[TAGGED_OFFSET..CONTENT_OFFSET].copy_from_slice(POOL5_JS_MEMO_TAG);
    } else if staged_len(buffer, program_id)? != len {
        return Err(invalid());
    }
    let at = CONTENT_OFFSET + args.offset as usize;
    writable_data(buffer)?[at..at + args.chunk.len()].copy_from_slice(args.chunk);
    Ok(())
}

/// `PUBLISH_POOL5_MEMO` (opcode `123`): `[writer (signer, writable), buffer (writable), pool5]`.
/// Requires the pool account of `pool_id` and a buffer whose tagged content hashes to
/// `memo_hash`; logs `[DRGMEMO1, memo_hash, content]` and returns the buffer's rent to the writer.
#[inline(never)]
pub(crate) fn publish_pool5_memo(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != acc::PUBLISH_LEN {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let args = PublishPool5MemoArgs::decode(body).ok_or_else(invalid)?;
    let (head, tail) = accounts.split_at_mut(acc::PUBLISH_BUFFER);
    let writer = &mut head[acc::PUBLISH_WRITER];
    let (buffer, pool) = tail.split_at_mut(1);
    let (buffer, pool) = (&mut buffer[0], &pool[0]);
    if !writer.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let writer_key = *writer.address().as_array();
    verify_pda(
        buffer.address(),
        &[SEED_POOL5_MEMO, &args.pool_id, &writer_key, &args.memo_hash],
        program_id,
    )?;
    if !pool.owned_by(program_id) {
        return Err(ProgramError::IncorrectProgramId);
    }
    {
        let pool_data = pool.try_borrow()?;
        if pool_data.len() < 40 || pool_data[..8] != POOL5_DISC || pool_data[8..40] != args.pool_id {
            return Err(err(DreggError::Pool5Invalid));
        }
    }
    let len = staged_len(buffer, program_id)?;
    {
        let data = buffer.try_borrow()?;
        if tagged_memo_hash(&data[TAGGED_OFFSET..]) != args.memo_hash {
            return Err(err(DreggError::Pool5Invalid));
        }
        emit_memo(&args.memo_hash, &data[CONTENT_OFFSET..CONTENT_OFFSET + len]);
    }
    close_pda_account(buffer, writer)
}

#[inline(never)]
fn emit_memo(memo_hash: &[u8; 32], content: &[u8]) {
    let fields: [&[u8]; 3] = [POOL5_MEMO_EVENT_TAG, memo_hash, content];
    #[cfg(target_os = "solana")]
    // SAFETY: `fields` is a live array of `&[u8]` fat pointers, the `(addr, len)` layout the
    // `sol_log_data` syscall reads; it is only read for the duration of the call.
    unsafe {
        pinocchio::syscalls::sol_log_data(fields.as_ptr() as *const u8, fields.len() as u64);
    }
    #[cfg(not(target_os = "solana"))]
    let _ = fields;
}
