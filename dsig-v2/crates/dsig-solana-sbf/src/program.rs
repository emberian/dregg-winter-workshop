//! Zero-alloc Pinocchio Solana `SBPFv3` program entrypoint and instruction processor.
//!
//! * Reusable frozen `WprgVk` PDAs (`OP_INIT_VK` / `OP_WRITE_VK` / `OP_FREEZE_VK`) holding a Lean
//!   `WPRG` v1 circuit or a Lean `SLBC` v1/v2 circuit with its checked `SLIR` lowering.
//! * Ephemeral multi-tx `StageBuffer` PDAs (`OP_INIT_STAGE` / `OP_WRITE_STAGE` / `OP_FREEZE_STAGE`)
//!   with `100%` temporary SOL rent refunded on finalize or abort (`OP_CLOSE_STAGE`).
//! * Multi-phase packed cursor verification (`OP_VERIFY_CRANK`, `<= 1.4M CU / tx`). A circuit above
//!   `2^9` words or rows keeps its `eq` tables in a scratch tail of its `StageBuffer`, sized at
//!   `OP_INIT_STAGE`.
//! * Zero-rent ephemeral CPI finalization (`OP_FINALIZE_EPHEMERAL_CLOSE`: `0` permanent accounts,
//!   `0` permanent lamports, emits `80 B` `PQVERF02` receipt via `sol_set_return_data`).
//! * Fixed-size `1,680 B` 32-peak Keccak-256 MMR accumulator (`OP_INIT_MMR` /
//!   `OP_FINALIZE_APPEND_MMR` / `OP_VERIFY_MMR_INCLUSION`: `O(1)` rent forever, `0` lamports/proof).
//! * Rent reclaim: the VK's writer closes it (`OP_CLOSE_VK`), the MMR's authority closes it
//!   (`OP_CLOSE_MMR`).

use pinocchio::{
    AccountView, Address, ProgramResult, Resize,
    cpi::{Seed, Signer},
    error::ProgramError,
    sysvars::{Sysvar, rent::Rent},
};
use pinocchio_system::instructions::{CreateAccountAllowPrefund, Funding};

use crate::keccak::{Digest, Keccak256Oracle, SolKeccak256};
use crate::mmr::{hash_stmt_leaf, mmr_append, mmr_init, mmr_verify_inclusion};
use crate::pcs::TIER_EVERYDAY80;
use crate::slab::{validate_proof_prefix, verify_crank_step};
use crate::wire::*;
use crate::slbc::{FREEZE_SLBC_TERM_CHUNK, SLBC_MAGIC, SlbcFreeze, slbc_freeze_step};
use crate::wprg::{ShoutSpec, VkView, WprgView};

const BAD: ProgramError = ProgramError::InvalidInstructionData;
const STATE: ProgramError = ProgramError::InvalidAccountData;

#[inline(always)]
fn rd_u16(b: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([b[off], b[off + 1]])
}

#[inline(always)]
fn wr_u16(b: &mut [u8], off: usize, v: u16) {
    b[off..off + 2].copy_from_slice(&v.to_le_bytes());
}

#[inline(always)]
fn rd_u32(b: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

#[inline(always)]
fn wr_u32(b: &mut [u8], off: usize, v: u32) {
    b[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

#[inline(always)]
fn rd_u64(b: &[u8], off: usize) -> u64 {
    u64::from_le_bytes([
        b[off], b[off + 1], b[off + 2], b[off + 3], b[off + 4], b[off + 5], b[off + 6], b[off + 7],
    ])
}

/// Create the PDA at `seeds` (`3` or `4` of them), topping up whatever lamports it already holds.
fn create_pda_funded(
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
    if seeds.len() != 3 && seeds.len() != 4 {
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
        Seed::from(seeds[2]),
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

fn credit(to: &mut AccountView, amount: u64) -> ProgramResult {
    to.set_lamports(
        to.lamports()
            .checked_add(amount)
            .ok_or(ProgramError::ArithmeticOverflow)?,
    );
    Ok(())
}

fn close_and_refund(target: &mut AccountView, refund: &mut AccountView) -> ProgramResult {
    credit(refund, target.lamports())?;
    target.close()
}

/// Zero `target`'s data, then close it to `refund`: the account leaves this program with no
/// lamports and no bytes, so nothing reads a stale header if its address is ever funded again.
fn wipe_close_and_refund(target: &mut AccountView, refund: &mut AccountView) -> ProgramResult {
    if target.address() == refund.address() {
        return Err(BAD);
    }
    target.try_borrow_mut()?.fill(0);
    close_and_refund(target, refund)
}

/// Emit canonical `80 B` `VerifiedProofReceipt` via Solana return data (`sol_set_return_data`).
#[inline(never)]
fn emit_verified_receipt(
    vk_digest: &Digest,
    statements_root: &Digest,
    batch_count: u16,
    tier: u8,
    proof_len: u32,
) {
    let mut receipt = [0u8; RECEIPT_BYTES];
    receipt[0..8].copy_from_slice(RECEIPT_MAGIC);
    receipt[RECEIPT_VK_DIGEST..RECEIPT_STATEMENTS_ROOT].copy_from_slice(vk_digest);
    receipt[RECEIPT_STATEMENTS_ROOT..RECEIPT_BATCH_COUNT].copy_from_slice(statements_root);
    receipt[RECEIPT_BATCH_COUNT..RECEIPT_TIER].copy_from_slice(&batch_count.to_le_bytes());
    receipt[RECEIPT_TIER] = tier;
    receipt[RECEIPT_RESERVED] = 0;
    receipt[RECEIPT_PROOF_LEN..RECEIPT_BYTES].copy_from_slice(&proof_len.to_le_bytes());
    // SAFETY: `receipt` is a valid contiguous `80 B` buffer live for the duration of the syscall.
    unsafe {
        pinocchio::syscalls::sol_set_return_data(receipt.as_ptr(), receipt.len() as u64);
    }
}

/// Extract verified metadata from a `PHASE_VERIFIED` `StageBuffer` owned by `id` and `writer`.
fn read_verified_stage(
    id: &Address,
    writer: &AccountView,
    stage: &AccountView,
) -> Result<(Digest, Digest, u16, u8, u32), ProgramError> {
    if !writer.is_signer() || !stage.owned_by(id) || stage.data_len() < STAGE_STATE_OFF {
        return Err(STATE);
    }
    let s = stage.try_borrow()?;
    if &s[0..8] != STAGE_MAGIC || &s[STAGE_WRITER..STAGE_VK_KEY] != writer.address().as_ref() {
        return Err(STATE);
    }
    if s[STAGE_PHASE] != PHASE_VERIFIED {
        return Err(ProgramError::Custom(ERR_NOT_VERIFIED));
    }
    let vk_d: Digest = s[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT].try_into().unwrap();
    let st_root: Digest = s[STAGE_STATEMENTS_ROOT..STAGE_TIER].try_into().unwrap();
    let batch_count = rd_u16(&s, STAGE_BATCH_COUNT);
    let tier = s[STAGE_TIER];
    let proof_len = rd_u32(&s, STAGE_PROOF_LEN);
    Ok((vk_d, st_root, batch_count, tier, proof_len))
}

pub fn process(id: &Address, accounts: &mut [AccountView], ix: &[u8]) -> ProgramResult {
    let (&op, data) = ix.split_first().ok_or(BAD)?;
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
        // accounts = [writer (signer), vk_pda (mut)]
        (OP_WRITE_VK, [writer, vk]) if data.len() > 4 && data.len() <= 4 + MAX_CHUNK => {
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
            if offset != cur_written || end > total_len {
                return Err(BAD);
            }
            let final_size = VK_HEADER_BYTES + total_len;
            let cur_len = vk.data_len();
            if cur_len < final_size {
                let grow = (cur_len + MAX_RESIZE_STEP).min(final_size);
                vk.resize(grow)?;
            }
            let mut v = vk.try_borrow_mut()?;
            v[VK_HEADER_BYTES + offset..VK_HEADER_BYTES + end].copy_from_slice(chunk);
            wr_u32(&mut v, VK_WRITTEN, end as u32);
            Ok(())
        }

        // OP_FREEZE_VK: data = []
        // accounts = [writer (signer), vk_pda (mut)]
        // Validates up to `FREEZE_VK_TERM_CHUNK` terms per call. A VK with no more terms than
        // that freezes in one call; a larger one is called until its phase is `PHASE_FROZEN`
        // (the last call hashes the payload).
        (OP_FREEZE_VK, [writer, vk]) if data.is_empty() => {
            if !writer.is_signer() || !vk.owned_by(id) || vk.data_len() < VK_HEADER_BYTES {
                return Err(STATE);
            }
            let mut v = vk.try_borrow_mut()?;
            if &v[0..8] != VK_MAGIC || &v[VK_WRITER..VK_DIGEST] != writer.address().as_ref() {
                return Err(STATE);
            }
            if v[VK_PHASE] != PHASE_WRITING {
                return Err(ProgramError::Custom(ERR_FROZEN));
            }
            let total_len = rd_u32(&v, VK_TOTAL_LEN) as usize;
            let written = rd_u32(&v, VK_WRITTEN) as usize;
            if written != total_len || v.len() < VK_HEADER_BYTES + total_len {
                return Err(ProgramError::Custom(ERR_INCOMPLETE_UPLOAD));
            }
            let (head, payload) = v.split_at_mut(VK_HEADER_BYTES);
            let payload = &payload[..total_len];
            let checked = (rd_u32(head, VK_CHECKED_TERMS) & 0x00FF_FFFF) as usize;
            let bad = || ProgramError::Custom(ERR_INVALID_VK);

            if payload.get(4..8) == Some(SLBC_MAGIC.as_slice()) {
                // An `SLBC` payload's `SLIR` is checked against the canonical lowering of its
                // `SLBC` bytes, `FREEZE_SLBC_TERM_CHUNK` flat-row terms per call. Until the VK is
                // frozen, `VK_DIGEST[..4]` holds the byte offset of the next unchecked AND row.
                let mut st = SlbcFreeze { rows_checked: checked, pos: rd_u32(head, VK_DIGEST) as usize };
                let done = slbc_freeze_step(payload, &mut st, FREEZE_SLBC_TERM_CHUNK).map_err(|_| bad())?;
                if !done {
                    head[VK_CHECKED_TERMS..VK_CHECKED_TERMS + 3]
                        .copy_from_slice(&(st.rows_checked as u32).to_le_bytes()[..3]);
                    wr_u32(head, VK_DIGEST, st.pos as u32);
                    return Ok(());
                }
                let digest = SolKeccak256.keccak256(payload);
                head[VK_DIGEST..VK_PHASE].copy_from_slice(&digest);
                head[VK_PHASE] = PHASE_FROZEN;
                return Ok(());
            }

            let wprg_len = rd_u32(payload, 0) as usize;
            let wprg_end =
                4usize.checked_add(wprg_len).filter(|&e| e <= total_len).ok_or_else(bad)?;
            let wprg = WprgView::parse_header(&payload[4..wprg_end]).ok_or_else(bad)?;
            if checked == 0
                && (!wprg.offsets_valid()
                    || ShoutSpec::parse(&payload[wprg_end..], wprg.num_words).is_none())
            {
                return Err(bad());
            }
            let single_call = wprg.total_terms <= FREEZE_VK_TERM_CHUNK;
            if checked < wprg.total_terms || single_call {
                // The first call of a multi-call freeze also walks the CSR offsets.
                let budget = if checked == 0 && !single_call {
                    FREEZE_VK_TERM_CHUNK / 4
                } else {
                    FREEZE_VK_TERM_CHUNK
                };
                let hi = (checked + budget).min(wprg.total_terms);
                if !wprg.terms_valid(checked, hi) {
                    return Err(bad());
                }
                head[VK_CHECKED_TERMS..VK_CHECKED_TERMS + 3]
                    .copy_from_slice(&(hi as u32).to_le_bytes()[..3]);
                if !single_call {
                    return Ok(());
                }
            }
            let digest = SolKeccak256.keccak256(payload);
            head[VK_DIGEST..VK_PHASE].copy_from_slice(&digest);
            head[VK_PHASE] = PHASE_FROZEN;
            Ok(())
        }

        // OP_INIT_STAGE: data = [stage_salt: 32 B][statements_root: 32 B][batch_count: u16][tier: u8][proof_len: u32]
        // accounts = [writer (signer), vk_pda (ro), stage_pda (mut), system_program]
        (OP_INIT_STAGE, [writer, vk, stage, system])
            if data.len() == 71 && system.address() == &pinocchio_system::ID =>
        {
            if !vk.owned_by(id) || vk.data_len() < VK_HEADER_BYTES {
                return Err(STATE);
            }
            let (vk_digest, tail_len): (Digest, usize) = {
                let v = vk.try_borrow()?;
                if &v[0..8] != VK_MAGIC || v[VK_PHASE] != PHASE_FROZEN {
                    return Err(ProgramError::Custom(ERR_INVALID_VK));
                }
                let vk_len = rd_u32(&v, VK_TOTAL_LEN) as usize;
                let vk_view = VkView::from_frozen(&v[VK_HEADER_BYTES..VK_HEADER_BYTES + vk_len])
                    .ok_or(ProgramError::Custom(ERR_INVALID_VK))?;
                (v[VK_DIGEST..VK_PHASE].try_into().unwrap(), vk_view.wprg.scratch_tail_bytes())
            };
            let salt = &data[0..32];
            let statements_root = &data[32..64];
            let batch_count = rd_u16(data, 64);
            let tier = data[66];
            let proof_len = rd_u32(data, 67) as usize;
            if batch_count == 0
                || !(batch_count as usize).is_power_of_two()
                || (batch_count as usize) > MAX_BATCH_COUNT
                || tier != TIER_EVERYDAY80
                || proof_len < 64
                || proof_len > MAX_PROOF_BYTES
            {
                return Err(BAD);
            }
            let final_size = STAGE_PAYLOAD_OFF + proof_len + tail_len;
            let init_size = final_size.min(MAX_RESIZE_STEP);
            create_pda_funded(
                id,
                writer,
                stage,
                &[STAGE_SEED, writer.address().as_ref(), salt],
                init_size,
                final_size,
            )?;
            let mut s = stage.try_borrow_mut()?;
            s[0..8].copy_from_slice(STAGE_MAGIC);
            s[STAGE_WRITER..STAGE_VK_KEY].copy_from_slice(writer.address().as_ref());
            s[STAGE_VK_KEY..STAGE_VK_DIGEST].copy_from_slice(vk.address().as_ref());
            s[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT].copy_from_slice(&vk_digest);
            s[STAGE_STATEMENTS_ROOT..STAGE_TIER].copy_from_slice(statements_root);
            s[STAGE_TIER] = tier;
            s[STAGE_PHASE] = PHASE_WRITING;
            s[STAGE_CRANK_STEP] = 0;
            s[STAGE_TREE_CURSOR] = 0;
            wr_u32(&mut s, STAGE_PROOF_LEN, proof_len as u32);
            wr_u32(&mut s, STAGE_WRITTEN, 0);
            wr_u32(&mut s, STAGE_ROW_CURSOR, 0);
            wr_u32(&mut s, STAGE_PROOF_CURSOR, 0);
            wr_u16(&mut s, STAGE_ACTIVE_COUNT, 0);
            wr_u16(&mut s, STAGE_BATCH_COUNT, batch_count);
            wr_u32(&mut s, STAGE_TAIL_LEN, tail_len as u32);
            Ok(())
        }

        // OP_WRITE_STAGE: data = [offset: u32][chunk bytes]
        // accounts = [writer (signer), stage_pda (mut)]
        (OP_WRITE_STAGE, [writer, stage]) if data.len() > 4 && data.len() <= 4 + MAX_CHUNK => {
            if !writer.is_signer() || !stage.owned_by(id) || stage.data_len() < STAGE_STATE_OFF {
                return Err(STATE);
            }
            let (body_len, proof_len, cur_written) = {
                let s = stage.try_borrow()?;
                if &s[0..8] != STAGE_MAGIC
                    || &s[STAGE_WRITER..STAGE_VK_KEY] != writer.address().as_ref()
                {
                    return Err(STATE);
                }
                if s[STAGE_PHASE] != PHASE_WRITING {
                    return Err(ProgramError::Custom(ERR_FROZEN));
                }
                (
                    rd_u32(&s, STAGE_PROOF_LEN) as usize + rd_u32(&s, STAGE_TAIL_LEN) as usize,
                    rd_u32(&s, STAGE_PROOF_LEN) as usize,
                    rd_u32(&s, STAGE_WRITTEN) as usize,
                )
            };
            let offset = rd_u32(data, 0) as usize;
            let chunk = &data[4..];
            let end = offset.checked_add(chunk.len()).ok_or(BAD)?;
            if offset != cur_written || end > proof_len {
                return Err(BAD);
            }
            let final_size = STAGE_PAYLOAD_OFF + body_len;
            let cur_len = stage.data_len();
            if cur_len < final_size {
                let grow = (cur_len + MAX_RESIZE_STEP).min(final_size);
                stage.resize(grow)?;
            }
            if stage.data_len() < STAGE_PAYLOAD_OFF + end {
                return Err(ProgramError::Custom(ERR_INCOMPLETE_UPLOAD));
            }
            let mut s = stage.try_borrow_mut()?;
            s[STAGE_PAYLOAD_OFF + offset..STAGE_PAYLOAD_OFF + end].copy_from_slice(chunk);
            wr_u32(&mut s, STAGE_WRITTEN, end as u32);
            Ok(())
        }

        // Pure-grow variant of OP_WRITE_STAGE (`data.len() == 4`): one resize step towards the
        // stage's full size (`STAGE_PAYLOAD_OFF + proof_len + tail_len`).
        (OP_WRITE_STAGE, [writer, stage]) if data.len() == 4 => {
            if !writer.is_signer() || !stage.owned_by(id) || stage.data_len() < STAGE_STATE_OFF {
                return Err(STATE);
            }
            let body_len = {
                let s = stage.try_borrow()?;
                if &s[0..8] != STAGE_MAGIC
                    || &s[STAGE_WRITER..STAGE_VK_KEY] != writer.address().as_ref()
                {
                    return Err(STATE);
                }
                if s[STAGE_PHASE] != PHASE_WRITING {
                    return Err(ProgramError::Custom(ERR_FROZEN));
                }
                rd_u32(&s, STAGE_PROOF_LEN) as usize + rd_u32(&s, STAGE_TAIL_LEN) as usize
            };
            let final_size = STAGE_PAYLOAD_OFF + body_len;
            let cur_len = stage.data_len();
            if cur_len < final_size {
                let grow = (cur_len + MAX_RESIZE_STEP).min(final_size);
                stage.resize(grow)?;
            }
            Ok(())
        }

        // OP_FREEZE_STAGE: data = []
        // accounts = [writer (signer), vk_pda (ro), stage_pda (mut)]
        (OP_FREEZE_STAGE, [writer, vk, stage]) if data.is_empty() => {
            if !writer.is_signer()
                || !vk.owned_by(id)
                || !stage.owned_by(id)
                || vk.data_len() < VK_HEADER_BYTES
                || stage.data_len() < STAGE_PAYLOAD_OFF
            {
                return Err(STATE);
            }
            let v = vk.try_borrow()?;
            if &v[0..8] != VK_MAGIC || v[VK_PHASE] != PHASE_FROZEN {
                return Err(ProgramError::Custom(ERR_INVALID_VK));
            }
            let vk_len = rd_u32(&v, VK_TOTAL_LEN) as usize;
            let vk_view = VkView::from_frozen(&v[VK_HEADER_BYTES..VK_HEADER_BYTES + vk_len])
                .ok_or(ProgramError::Custom(ERR_INVALID_VK))?;

            let mut s = stage.try_borrow_mut()?;
            if &s[0..8] != STAGE_MAGIC
                || &s[STAGE_WRITER..STAGE_VK_KEY] != writer.address().as_ref()
                || &s[STAGE_VK_KEY..STAGE_VK_DIGEST] != vk.address().as_ref()
                || &s[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT] != &v[VK_DIGEST..VK_PHASE]
            {
                return Err(ProgramError::Custom(ERR_VK_MISMATCH));
            }
            if s[STAGE_PHASE] != PHASE_WRITING {
                return Err(ProgramError::Custom(ERR_FROZEN));
            }
            let proof_len = rd_u32(&s, STAGE_PROOF_LEN) as usize;
            let written = rd_u32(&s, STAGE_WRITTEN) as usize;
            let tail_len = rd_u32(&s, STAGE_TAIL_LEN) as usize;
            if written != proof_len
                || tail_len != vk_view.wprg.scratch_tail_bytes()
                || s.len() < STAGE_PAYLOAD_OFF + proof_len + tail_len
            {
                return Err(ProgramError::Custom(ERR_INCOMPLETE_UPLOAD));
            }
            let tier = s[STAGE_TIER];
            let batch_count = rd_u16(&s, STAGE_BATCH_COUNT);
            let statements_root: Digest = s[STAGE_STATEMENTS_ROOT..STAGE_TIER].try_into().unwrap();
            let proof = &s[STAGE_PAYLOAD_OFF..STAGE_PAYLOAD_OFF + proof_len];
            validate_proof_prefix(&SolKeccak256, &vk_view, tier, batch_count, &statements_root, proof)
                .map_err(ProgramError::Custom)?;
            s[STAGE_PHASE] = PHASE_FROZEN;
            Ok(())
        }

        // OP_VERIFY_CRANK: data = [max_substeps: u8, row_chunk_opt: optional u16]
        // An omitted (or zero) row chunk selects the verifier's default for the circuit.
        // accounts = [vk_pda (ro), stage_pda (mut)]
        (OP_VERIFY_CRANK, [vk, stage]) if data.len() == 1 || data.len() == 3 => {
            if !vk.owned_by(id)
                || !stage.owned_by(id)
                || vk.data_len() < VK_HEADER_BYTES
                || stage.data_len() < STAGE_PAYLOAD_OFF
            {
                return Err(STATE);
            }
            let max_steps = data[0].max(1) as usize;
            let row_chunk = if data.len() == 3 { rd_u16(data, 1) as usize } else { 0 };

            let v = vk.try_borrow()?;
            if &v[0..8] != VK_MAGIC || v[VK_PHASE] != PHASE_FROZEN {
                return Err(ProgramError::Custom(ERR_INVALID_VK));
            }
            let vk_len = rd_u32(&v, VK_TOTAL_LEN) as usize;
            let vk_view = VkView::from_frozen(&v[VK_HEADER_BYTES..VK_HEADER_BYTES + vk_len])
                .ok_or(ProgramError::Custom(ERR_INVALID_VK))?;

            let mut s = stage.try_borrow_mut()?;
            if &s[0..8] != STAGE_MAGIC
                || &s[STAGE_VK_KEY..STAGE_VK_DIGEST] != vk.address().as_ref()
                || &s[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT] != &v[VK_DIGEST..VK_PHASE]
            {
                return Err(ProgramError::Custom(ERR_VK_MISMATCH));
            }
            for _ in 0..max_steps {
                let done = verify_crank_step(&SolKeccak256, &vk_view, &mut s, row_chunk)
                    .map_err(ProgramError::Custom)?;
                if done {
                    break;
                }
            }
            Ok(())
        }

        // OP_FINALIZE_EPHEMERAL_CLOSE: data = []
        // accounts = [writer (signer, mut, refund target), stage_pda (mut)]
        // 0 permanent accounts, 0 permanent lamports locked, 100% staging rent refunded,
        // emits canonical 80 B `VerifiedProofReceipt` (`PQVERF02`) via `sol_set_return_data`!
        (OP_FINALIZE_EPHEMERAL_CLOSE, [writer, stage]) if data.is_empty() => {
            let (vk_digest, statements_root, batch_count, tier, proof_len) =
                read_verified_stage(id, writer, stage)?;
            emit_verified_receipt(&vk_digest, &statements_root, batch_count, tier, proof_len);
            close_and_refund(stage, writer)
        }

        // OP_CLOSE_STAGE: data = []
        // accounts = [writer (signer, mut), stage_pda (mut)]
        (OP_CLOSE_STAGE, [writer, stage]) if data.is_empty() => {
            if !writer.is_signer() || !stage.owned_by(id) || stage.data_len() < STAGE_STATE_OFF {
                return Err(STATE);
            }
            {
                let s = stage.try_borrow()?;
                if &s[0..8] != STAGE_MAGIC
                    || &s[STAGE_WRITER..STAGE_VK_KEY] != writer.address().as_ref()
                {
                    return Err(STATE);
                }
            }
            close_and_refund(stage, writer)
        }

        // OP_INIT_MMR: data = [namespace: 32 B][nonzero pinned_vk_digest: 32 B]
        // The PDA commits to the authority (the signing payer), the namespace and the VK, so no
        // other key can create, and later close, an accumulator at an address a consumer pins.
        // accounts = [authority (signer, mut, payer), mmr_pda (mut), system_program]
        (OP_INIT_MMR, [payer, mmr, system])
            if data.len() == 64 && system.address() == &pinocchio_system::ID =>
        {
            let namespace: &[u8; 32] = data[..32].try_into().unwrap();
            let pinned_vk_digest: &Digest = data[32..].try_into().unwrap();
            if pinned_vk_digest == &[0u8; 32] {
                return Err(ProgramError::Custom(ERR_INVALID_MMR));
            }
            let authority: &[u8; 32] = payer.address().as_array();
            create_pda_funded(
                id,
                payer,
                mmr,
                &mmr_seeds(authority, namespace, pinned_vk_digest),
                MMR_BYTES,
                MMR_BYTES,
            )?;
            let mut m = mmr.try_borrow_mut()?;
            mmr_init(&SolKeccak256, &mut m, authority, namespace, pinned_vk_digest)
                .map_err(ProgramError::Custom)?;
            Ok(())
        }

        // OP_CLOSE_VK: data = []
        // accounts = [writer (signer, mut, rent recipient), vk_pda (mut)]
        // In any phase: aborts an upload or retires a frozen VK. No account links to a VK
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

        // OP_CLOSE_MMR: data = []
        // accounts = [authority (signer), mmr_pda (mut), recipient (mut)]
        (OP_CLOSE_MMR, [authority, mmr, recipient]) if data.is_empty() => {
            if !authority.is_signer() {
                return Err(ProgramError::MissingRequiredSignature);
            }
            if !mmr.owned_by(id) || mmr.data_len() != MMR_BYTES {
                return Err(ProgramError::Custom(ERR_INVALID_MMR));
            }
            {
                let m = mmr.try_borrow()?;
                if &m[0..8] != MMR_MAGIC {
                    return Err(ProgramError::Custom(ERR_INVALID_MMR));
                }
                if &m[MMR_AUTHORITY..MMR_NAMESPACE] != authority.address().as_ref() {
                    return Err(ProgramError::IncorrectAuthority);
                }
            }
            wipe_close_and_refund(mmr, recipient)
        }

        // OP_FINALIZE_APPEND_MMR: data = []
        // accounts = [writer (signer, mut, refund target), stage_pda (mut), mmr_pda (mut)]
        // Appends statement leaf into fixed-size 1,680 B MMR (0 new lamports!), emits 80 B receipt,
        // and closes `stage_pda` refunding 100% of temporary rent to `writer`.
        (OP_FINALIZE_APPEND_MMR, [writer, stage, mmr]) if data.is_empty() => {
            if !mmr.owned_by(id) || mmr.data_len() != MMR_BYTES {
                return Err(ProgramError::Custom(ERR_INVALID_MMR));
            }
            let (vk_digest, statements_root, batch_count, tier, proof_len) =
                read_verified_stage(id, writer, stage)?;
            {
                let mut m = mmr.try_borrow_mut()?;
                mmr_append(
                    &SolKeccak256,
                    &mut m,
                    &vk_digest,
                    &statements_root,
                    batch_count,
                    tier,
                )
                .map_err(ProgramError::Custom)?;
            }
            emit_verified_receipt(&vk_digest, &statements_root, batch_count, tier, proof_len);
            close_and_refund(stage, writer)
        }

        // OP_VERIFY_MMR_INCLUSION:
        // data = [leaf_index: u64][vk_digest: 32 B][statements_root: 32 B][batch_count: u16]
        //        [security_tier: u8][num_siblings: u8][siblings: num_siblings * 32 B]
        // accounts = [mmr_pda (ro)]
        (OP_VERIFY_MMR_INCLUSION, [mmr]) if data.len() >= 76 => {
            if !mmr.owned_by(id) || mmr.data_len() != MMR_BYTES {
                return Err(ProgramError::Custom(ERR_INVALID_MMR));
            }
            let leaf_index = rd_u64(data, 0);
            let vk_digest: &Digest = data[8..40].try_into().unwrap();
            let statements_root: &Digest = data[40..72].try_into().unwrap();
            let batch_count = rd_u16(data, 72);
            let tier = data[74];
            let num_siblings = data[75] as usize;
            if data.len() != 76 + num_siblings * 32 {
                return Err(BAD);
            }
            let siblings = &data[76..];
            let leaf = hash_stmt_leaf(&SolKeccak256, vk_digest, statements_root, batch_count, tier);
            let m = mmr.try_borrow()?;
            mmr_verify_inclusion(&SolKeccak256, &m, leaf_index, &leaf, siblings)
                .map_err(ProgramError::Custom)?;
            Ok(())
        }

        _ => Err(BAD),
    }
}
