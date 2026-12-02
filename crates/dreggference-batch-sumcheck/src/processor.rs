// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-allocator Pinocchio SBF instruction processor for `dreggference-batch-sumcheck`.

use pinocchio::{error::ProgramError, AccountView, Address, ProgramResult};

use crate::fp::Ext5;
use crate::sumcheck::{
    verify_batch_sumcheck, verify_staged_io_matrices, BatchSumcheckStatement, SumcheckError,
    BPSC_STATE_LEN, BPSC_STATE_MAGIC, SC_OFF_AUTHORITY, SC_OFF_IO_VERIFIED, SC_OFF_MAGIC,
    SC_OFF_RANGE_VERSION, SC_OFF_R_PT, SC_OFF_VERIFIED, SC_OFF_V_K, SC_OFF_V_N, SC_OFF_V_P,
    SC_OFF_WEIGHT_ROOT, SC_OFF_W_EVAL,
};
use crate::zero_copy_olab::{
    init_standalone_olab, init_static_weight_opening, proof_buffer_digest, step_zero_copy,
    OuterLabError, FIXED_HEADER_LEN, MAX_SUMCHECK_VARS, OFF_AUTHORITY, ZCLB_STATE_MAGIC,
};

pub const PBUF_MAGIC: [u8; 4] = *b"PBUF";
// magic(4) + frozen(1) + pad(3) + authority(32) + total_len(4) + written_len(4) + digest(32)
pub const PBUF_HEADER_LEN: usize = 80;

pub const IX_INIT_BUFFER: u8 = 0;
pub const IX_APPEND_CHUNK: u8 = 1;
pub const IX_INIT_OLAB_STANDALONE: u8 = 2;
pub const IX_STEP_OLAB: u8 = 3;
pub const IX_VERIFY_SUMCHECK: u8 = 4;
pub const IX_VERIFY_IO_MATRICES: u8 = 5;
pub const IX_CHAIN_SUMCHECK_TO_OLAB: u8 = 6;
pub const IX_CLOSE_ACCOUNT: u8 = 7;

fn map_olab_err(e: OuterLabError) -> ProgramError {
    let code = match e {
        OuterLabError::Shape => 100,
        OuterLabError::LinearLane => 101,
        OuterLabError::AjtaiCommitment => 102,
        OuterLabError::FinalL2Bound => 103,
        OuterLabError::JlProjectionBound => 104,
        OuterLabError::JlTraceMismatch => 105,
        OuterLabError::CorruptState => 106,
        OuterLabError::InvalidStatement => 107,
        OuterLabError::AccountTooSmall => 108,
        OuterLabError::ProofDigestMismatch => 109,
        OuterLabError::WrongStaticCommitment => 110,
        OuterLabError::OpeningTraceMismatch => 111,
    };
    ProgramError::Custom(code)
}

fn map_sc_err(e: SumcheckError) -> ProgramError {
    let code = match e {
        SumcheckError::InvalidStatement => 200,
        SumcheckError::InvalidProof => 201,
        SumcheckError::NonCanonicalField => 202,
        SumcheckError::FinalBoundaryMismatch => 203,
        SumcheckError::IoRootMismatch => 204,
        SumcheckError::IoEvalMismatch => 205,
        SumcheckError::AccountTooSmall => 206,
        SumcheckError::CorruptState => 207,
    };
    ProgramError::Custom(code)
}

#[inline(never)]
fn handle_init_buffer(
    program_id: &Address,
    accounts: &mut [AccountView],
    args: &[u8],
) -> ProgramResult {
    let [buf_acc, authority] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if !buf_acc.is_signer()
        || args.len() != 4
        || !authority.is_signer()
        || !buf_acc.owned_by(program_id)
        || !buf_acc.is_writable()
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    let total_len = u32::from_le_bytes(args.try_into().unwrap()) as usize;
    let mut data = buf_acc.try_borrow_mut()?;
    if total_len == 0
        || data.len() < PBUF_HEADER_LEN.saturating_add(total_len)
        || data[..4] != [0; 4]
    {
        return Err(ProgramError::InvalidAccountData);
    }
    data[0..4].copy_from_slice(&PBUF_MAGIC);
    data[4..8].fill(0); // frozen = 0
    data[8..40].copy_from_slice(authority.address().as_ref());
    data[40..44].copy_from_slice(&(total_len as u32).to_le_bytes());
    data[44..48].copy_from_slice(&0u32.to_le_bytes());
    data[48..80].fill(0);
    Ok(())
}

#[inline(never)]
fn handle_append_chunk(
    program_id: &Address,
    accounts: &mut [AccountView],
    args: &[u8],
) -> ProgramResult {
    let [buf_acc, authority] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if args.len() < 4 || !authority.is_signer() || !buf_acc.owned_by(program_id) || !buf_acc.is_writable() {
        return Err(ProgramError::InvalidInstructionData);
    }
    let offset = u32::from_le_bytes(args[..4].try_into().unwrap()) as usize;
    let chunk = &args[4..];
    let mut data = buf_acc.try_borrow_mut()?;
    if data.len() < PBUF_HEADER_LEN || data[0..4] != PBUF_MAGIC || data[4] != 0 {
        return Err(ProgramError::InvalidAccountData);
    }
    if &data[8..40] != authority.address().as_ref() {
        return Err(ProgramError::IllegalOwner);
    }
    let total_len = u32::from_le_bytes(data[40..44].try_into().unwrap()) as usize;
    let end = offset
        .checked_add(chunk.len())
        .ok_or(ProgramError::InvalidInstructionData)?;
    let written = u32::from_le_bytes(data[44..48].try_into().unwrap()) as usize;
    if chunk.is_empty()
        || offset != written
        || end > total_len
        || PBUF_HEADER_LEN + end > data.len()
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    data[PBUF_HEADER_LEN + offset..PBUF_HEADER_LEN + end].copy_from_slice(chunk);
    data[44..48].copy_from_slice(&(end as u32).to_le_bytes());
    // Auto-freeze & compute pinned SHA-256 digest ONCE when the final byte lands!
    if end == total_len {
        let digest = proof_buffer_digest(&data[PBUF_HEADER_LEN..PBUF_HEADER_LEN + total_len]);
        data[48..80].copy_from_slice(&digest);
        data[4] = 1;
    }
    Ok(())
}

fn borrow_pbuf_payload<'a>(buf: &'a [u8]) -> Result<(&'a [u8; 32], &'a [u8]), ProgramError> {
    if buf.len() < PBUF_HEADER_LEN || buf[0..4] != PBUF_MAGIC || buf[4] != 1 {
        return Err(ProgramError::InvalidAccountData);
    }
    let total_len = u32::from_le_bytes(buf[40..44].try_into().unwrap()) as usize;
    let written_len = u32::from_le_bytes(buf[44..48].try_into().unwrap()) as usize;
    if written_len != total_len {
        return Err(ProgramError::InvalidAccountData);
    }
    let digest: &[u8; 32] = buf[48..80].try_into().unwrap();
    let payload = buf
        .get(PBUF_HEADER_LEN..PBUF_HEADER_LEN + total_len)
        .ok_or(ProgramError::InvalidAccountData)?;
    Ok((digest, payload))
}

#[inline(never)]
fn handle_init_olab_standalone(
    program_id: &Address,
    accounts: &mut [AccountView],
    args: &[u8],
) -> ProgramResult {
    let [state_acc, proof_acc, authority] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if !args.is_empty()
        || !authority.is_signer()
        || !state_acc.owned_by(program_id)
        || !state_acc.is_signer() || !state_acc.is_writable()
        || !proof_acc.owned_by(program_id)
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    let mut state = state_acc.try_borrow_mut()?;
    if state.len() < FIXED_HEADER_LEN || state[0..4] != [0; 4] {
        return Err(ProgramError::InvalidAccountData);
    }
    let proof_data = proof_acc.try_borrow()?;
    let (digest, payload) = borrow_pbuf_payload(&proof_data)?;
    let auth_bytes: &[u8; 32] = authority.address().as_ref().try_into().unwrap();
    init_standalone_olab(&mut state, auth_bytes, digest, payload).map_err(map_olab_err)
}

#[inline(never)]
fn handle_step_olab(
    program_id: &Address,
    accounts: &mut [AccountView],
    args: &[u8],
) -> ProgramResult {
    let [state_acc, proof_acc] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if args.len() != 1
        || !state_acc.owned_by(program_id)
        || !state_acc.is_writable()
        || !proof_acc.owned_by(program_id)
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    let budget = args[0] as usize;
    let mut state = state_acc.try_borrow_mut()?;
    let proof_data = proof_acc.try_borrow()?;
    let (digest, payload) = borrow_pbuf_payload(&proof_data)?;
    let _ = step_zero_copy(&mut state, digest, payload, budget).map_err(map_olab_err)?;
    Ok(())
}

#[inline(never)]
fn handle_verify_sumcheck(
    program_id: &Address,
    accounts: &mut [AccountView],
    args: &[u8],
) -> ProgramResult {
    if args.len() < BatchSumcheckStatement::WIRE_LEN {
        return Err(ProgramError::InvalidInstructionData);
    }
    let stmt = BatchSumcheckStatement::from_bytes(&args[..BatchSumcheckStatement::WIRE_LEN])
        .ok_or(ProgramError::InvalidInstructionData)?;
    let inline_proof = &args[BatchSumcheckStatement::WIRE_LEN..];

    match accounts {
        // Inline proof (for compact proofs fitting in a single Solana tx).
        [sc_acc, authority] => {
            if !authority.is_signer() || !sc_acc.owned_by(program_id) || !sc_acc.is_signer() || !sc_acc.is_writable() {
                return Err(ProgramError::InvalidInstructionData);
            }
            let mut sc_state = sc_acc.try_borrow_mut()?;
            let auth_bytes: &[u8; 32] = authority.address().as_ref().try_into().unwrap();
            verify_batch_sumcheck(&mut sc_state, auth_bytes, &stmt, inline_proof)
                .map_err(map_sc_err)
        }
        // Staged proof buffer (for full 20–28 round `Ext5` Sumcheck proofs > 1 KiB).
        [sc_acc, proof_acc, authority] => {
            if !inline_proof.is_empty()
                || !authority.is_signer()
                || !sc_acc.owned_by(program_id)
                || !sc_acc.is_signer() || !sc_acc.is_writable()
                || !proof_acc.owned_by(program_id)
            {
                return Err(ProgramError::InvalidInstructionData);
            }
            let mut sc_state = sc_acc.try_borrow_mut()?;
            let proof_data = proof_acc.try_borrow()?;
            let (_, payload) = borrow_pbuf_payload(&proof_data)?;
            let auth_bytes: &[u8; 32] = authority.address().as_ref().try_into().unwrap();
            verify_batch_sumcheck(&mut sc_state, auth_bytes, &stmt, payload).map_err(map_sc_err)
        }
        _ => Err(ProgramError::NotEnoughAccountKeys),
    }
}

#[inline(never)]
fn handle_verify_io_matrices(
    program_id: &Address,
    accounts: &mut [AccountView],
    args: &[u8],
) -> ProgramResult {
    let [sc_acc, io_acc] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if !args.is_empty()
        || !sc_acc.owned_by(program_id)
        || !sc_acc.is_writable()
        || !io_acc.owned_by(program_id)
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    let mut sc_state = sc_acc.try_borrow_mut()?;
    let io_data = io_acc.try_borrow()?;
    let (_, payload) = borrow_pbuf_payload(&io_data)?;
    verify_staged_io_matrices(&mut sc_state, payload).map_err(map_sc_err)
}

#[inline(never)]
fn handle_chain_sumcheck_to_olab(
    program_id: &Address,
    accounts: &mut [AccountView],
    args: &[u8],
) -> ProgramResult {
    let [olab_acc, sc_acc, proof_acc, authority] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if !args.is_empty()
        || !authority.is_signer()
        || !olab_acc.owned_by(program_id)
        || !olab_acc.is_signer() || !olab_acc.is_writable()
        || !sc_acc.owned_by(program_id)
        || !proof_acc.owned_by(program_id)
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    let sc_data = sc_acc.try_borrow()?;
    if sc_data.len() < BPSC_STATE_LEN
        || sc_data[SC_OFF_MAGIC..SC_OFF_MAGIC + 4] != BPSC_STATE_MAGIC
        || sc_data[SC_OFF_VERIFIED] != 1
        || sc_data[SC_OFF_IO_VERIFIED] != 1
        || sc_data[SC_OFF_RANGE_VERSION] != 1
    {
        return Err(ProgramError::InvalidAccountData);
    }
    let v_w = sc_data[SC_OFF_V_P] as usize + sc_data[SC_OFF_V_K] as usize + sc_data[SC_OFF_V_N] as usize;
    if v_w == 0 || v_w > MAX_SUMCHECK_VARS {
        return Err(ProgramError::InvalidAccountData);
    }
    let mut weight_root = [0u8; 32];
    weight_root.copy_from_slice(&sc_data[SC_OFF_WEIGHT_ROOT..SC_OFF_WEIGHT_ROOT + 32]);
    let w_eval = Ext5::from_canonical_bytes(&sc_data[SC_OFF_W_EVAL..SC_OFF_W_EVAL + 40])
        .ok_or(ProgramError::InvalidAccountData)?;
    let mut r_pt = [Ext5::ZERO; MAX_SUMCHECK_VARS];
    for i in 0..v_w {
        let o = SC_OFF_R_PT + i * 40;
        r_pt[i] = Ext5::from_canonical_bytes(&sc_data[o..o + 40])
            .ok_or(ProgramError::InvalidAccountData)?;
    }

    let mut olab_state = olab_acc.try_borrow_mut()?;
    if olab_state.len() < FIXED_HEADER_LEN || olab_state[0..4] != [0; 4] {
        return Err(ProgramError::InvalidAccountData);
    }
    let proof_data = proof_acc.try_borrow()?;
    let (digest, payload) = borrow_pbuf_payload(&proof_data)?;
    let auth_bytes: &[u8; 32] = authority.address().as_ref().try_into().unwrap();
    init_static_weight_opening(
        &mut olab_state,
        auth_bytes,
        &weight_root,
        v_w,
        &r_pt[..v_w],
        w_eval,
        digest,
        payload,
    )
    .map_err(map_olab_err)
}

#[inline(never)]
fn handle_close_account(
    program_id: &Address,
    accounts: &mut [AccountView],
    args: &[u8],
) -> ProgramResult {
    let [target, authority, recipient] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if !args.is_empty()
        || !authority.is_signer()
        || !target.owned_by(program_id)
        || !target.is_writable()
        || !recipient.is_writable()
        || target.address() == recipient.address()
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    {
        let data = target.try_borrow()?;
        if data.len() < 4 {
            return Err(ProgramError::InvalidAccountData);
        }
        let magic = &data[0..4];
        let stored_auth = if magic == [0; 4] && target.is_signer() {
            authority.address().as_ref()
        } else if magic == PBUF_MAGIC && data.len() >= PBUF_HEADER_LEN {
            &data[8..40]
        } else if magic == ZCLB_STATE_MAGIC && data.len() >= FIXED_HEADER_LEN {
            &data[OFF_AUTHORITY..OFF_AUTHORITY + 32]
        } else if (magic == BPSC_STATE_MAGIC || magic == *b"BPSC") && data.len() >= BPSC_STATE_LEN {
            &data[SC_OFF_AUTHORITY..SC_OFF_AUTHORITY + 32]
        } else {
            return Err(ProgramError::InvalidAccountData);
        };
        if stored_auth != authority.address().as_ref() {
            return Err(ProgramError::IllegalOwner);
        }
    }
    let new_bal = recipient
        .lamports()
        .checked_add(target.lamports())
        .ok_or(ProgramError::ArithmeticOverflow)?;
    recipient.set_lamports(new_bal);
    target.close()
}

pub fn process_instruction(
    program_id: &Address,
    accounts: &mut [AccountView],
    instruction_data: &[u8],
) -> ProgramResult {
    let (&tag, args) = instruction_data
        .split_first()
        .ok_or(ProgramError::InvalidInstructionData)?;
    match tag {
        IX_INIT_BUFFER => handle_init_buffer(program_id, accounts, args),
        IX_APPEND_CHUNK => handle_append_chunk(program_id, accounts, args),
        IX_INIT_OLAB_STANDALONE => handle_init_olab_standalone(program_id, accounts, args),
        IX_STEP_OLAB => handle_step_olab(program_id, accounts, args),
        IX_VERIFY_SUMCHECK => handle_verify_sumcheck(program_id, accounts, args),
        IX_VERIFY_IO_MATRICES => handle_verify_io_matrices(program_id, accounts, args),
        IX_CHAIN_SUMCHECK_TO_OLAB => handle_chain_sumcheck_to_olab(program_id, accounts, args),
        IX_CLOSE_ACCOUNT => handle_close_account(program_id, accounts, args),
        _ => Err(ProgramError::InvalidInstructionData),
    }
}
