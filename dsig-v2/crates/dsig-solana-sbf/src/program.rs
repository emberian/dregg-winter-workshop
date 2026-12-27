// SPDX-License-Identifier: AGPL-3.0-or-later
//! The slab verifier as a Solana program, which the Pool5 program calls for the receipt of a checked proof.
//!
//! * A key is an account: a Lean `WPRG` circuit, or a Lean `SLBC` circuit with its `SLIR` lowering, which is checked before the key
//!   is sealed under its digest (`OP_INIT_VK`, `OP_WRITE_VK`, `OP_FREEZE_VK`; its writer has the rent of a circuit's
//!   source back with `OP_SLIM_VK`, and closes it with `OP_CLOSE_VK` unless `OP_KEEP_VK` gave that up).
//! * A proof is checked in a stage, an account of its writer's (`OP_INIT_STAGE`, `OP_WRITE_STAGE`, `OP_FREEZE_STAGE`), by as many
//!   `OP_VERIFY_CRANK` calls as it takes. A circuit above `2^9` words or rows keeps its `eq` tables in a tail of the stage.
//! * `OP_FINALIZE_EPHEMERAL_CLOSE` returns the receipt of a checked stage and refunds the stage; `OP_CLOSE_STAGE` gives one up.

use dsig_solana_accounts::{BAD, STATE, close_and_refund, create_pda_funded, credit, key as key_account, rd_u16, rd_u32, wr_u16, wr_u32};
use pinocchio::{
    AccountView, Address, ProgramResult, Resize,
    error::ProgramError,
    sysvars::{Sysvar, rent::Rent},
};

use crate::keccak::{Digest, SolKeccak256};
use crate::slab::{Crank, validate_proof_prefix, verify_crank};
use crate::slbc::{FREEZE_SLBC_TERM_CHUNK, SLBC_MAGIC, SlbcFreeze, drop_source, slbc_freeze_step};
use crate::wire::*;
use crate::wprg::{ShoutSpec, VkView, WprgView};

/// The bytes of a stage.
fn stage_size(s: &[u8]) -> Result<usize, ProgramError> {
    slab_stage_size(s[STAGE_TIER], s[STAGE_LAYOUT], rd_u32(s, STAGE_PROOF_LEN) as usize, stage_tail_len(s)).ok_or(STATE)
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
    // In the program because it is named here.
    core::hint::black_box(&dsig_solana_wire::SOURCES);
    match (op, accounts) {
        // OP_INIT_STAGE: [salt:32][statements_root:32][batch_count:u16][tier:u8][proof_len:u32][optional compact layout:u8]
        // accounts = [writer (signer), vk_pda (ro), stage_pda (mut), system_program]
        (OP_INIT_STAGE, [writer, vk, stage, system])
            if matches!(data.len(), 71 | 72) && system.address() == &pinocchio_system::ID =>
        {
            if !vk.owned_by(id) || vk.data_len() < VK_HEADER_BYTES {
                return Err(STATE);
            }
            let salt = &data[0..32];
            let statements_root = &data[32..64];
            let batch_count = rd_u16(data, 64);
            let tier = data[66];
            let proof_len = rd_u32(data, 67) as usize;
            let layout = data.get(71).copied().unwrap_or(0);
            // Direct stages omit the layout byte, so explicit zero is noncanonical.
            if data.len() == 72 && layout == 0 {
                return Err(BAD);
            }
            let (vk_digest, tail_len): (Digest, usize) = {
                let v = vk.try_borrow()?;
                if &v[0..8] != VK_MAGIC || v[VK_PHASE] != PHASE_FROZEN {
                    return Err(ProgramError::Custom(ERR_INVALID_VK));
                }
                let vk_len = rd_u32(&v, VK_TOTAL_LEN) as usize;
                let vk_view = VkView::from_frozen(&v[VK_HEADER_BYTES..VK_HEADER_BYTES + vk_len])
                    .ok_or(ProgramError::Custom(ERR_INVALID_VK))?;
                let bytes = slab_tail_len(&vk_view, tier, layout);
                (v[VK_DIGEST..VK_PHASE].try_into().unwrap(), bytes)
            };
            if !batch_count.is_power_of_two() || batch_count as usize > MAX_BATCH_COUNT {
                return Err(BAD);
            }
            let final_size = slab_stage_size(tier, layout, proof_len, tail_len).ok_or(BAD)?;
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
            s[STAGE_LAYOUT] = layout;
            s[STAGE_KIND] = STAGE_KIND_SLAB;
            Ok(())
        }

        // OP_WRITE_STAGE: data = [offset: u32][chunk bytes]
        // In any order, and again, until the stage is frozen: whoever writes it says what is in all of it, and a piece that
        // is not there is wrong bytes, which no check takes. So all pieces can go out at once. `STAGE_WRITTEN` is the end of
        // the last one. A compact stage reuses what was read, so its pieces come one after another.
        // accounts = [writer (signer), stage_pda (mut)]
        (OP_WRITE_STAGE, [writer, stage]) if data.len() > 4 && data.len() <= 4 + MAX_CHUNK => {
            if !writer.is_signer() || !stage.owned_by(id) || stage.data_len() < STAGE_STATE_OFF {
                return Err(STATE);
            }
            let (payload_off, final_size, limit, cur_written) = {
                let s = stage.try_borrow()?;
                if &s[0..8] != STAGE_MAGIC
                    || &s[STAGE_WRITER..STAGE_VK_KEY] != writer.address().as_ref()
                {
                    return Err(STATE);
                }
                let payload_off =
                    stage_payload_off_for_tier(s[STAGE_TIER]).ok_or(STATE)?;
                let limit = if s[STAGE_LAYOUT] != 0 {
                    compact_write_limit(&s).ok_or(ProgramError::Custom(ERR_FROZEN))?
                } else if s[STAGE_PHASE] == PHASE_WRITING {
                    rd_u32(&s, STAGE_PROOF_LEN) as usize
                } else {
                    return Err(ProgramError::Custom(ERR_FROZEN));
                };
                (payload_off, stage_size(&s)?, limit, rd_u32(&s, STAGE_WRITTEN) as usize)
            };
            let offset = rd_u32(data, 0) as usize;
            let chunk = &data[4..];
            let end = offset.checked_add(chunk.len()).ok_or(BAD)?;
            let compact = stage.try_borrow()?[STAGE_LAYOUT] != 0;
            if (compact && offset != cur_written) || end > limit {
                return Err(BAD);
            }
            let cur_len = stage.data_len();
            if cur_len < final_size {
                let grow = (cur_len + MAX_RESIZE_STEP).min(final_size);
                stage.resize(grow)?;
            }
            if stage.data_len() < payload_off + end {
                return Err(ProgramError::Custom(ERR_INCOMPLETE_UPLOAD));
            }
            let mut s = stage.try_borrow_mut()?;
            s[payload_off + offset..payload_off + end].copy_from_slice(chunk);
            wr_u32(&mut s, STAGE_WRITTEN, end.max(cur_written) as u32);
            Ok(())
        }

        // Pure-grow variant of OP_WRITE_STAGE (`data.len() == 4`): one resize step towards the
        // stage's full size, including the compact overlap if selected.
        (OP_WRITE_STAGE, [writer, stage]) if data.len() == 4 => {
            if !writer.is_signer() || !stage.owned_by(id) || stage.data_len() < STAGE_STATE_OFF {
                return Err(STATE);
            }
            let final_size = {
                let s = stage.try_borrow()?;
                if &s[0..8] != STAGE_MAGIC
                    || &s[STAGE_WRITER..STAGE_VK_KEY] != writer.address().as_ref()
                {
                    return Err(STATE);
                }
                if s[STAGE_PHASE] != PHASE_WRITING {
                    return Err(ProgramError::Custom(ERR_FROZEN));
                }
                stage_size(&s)?
            };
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
                || s[STAGE_KIND] != STAGE_KIND_SLAB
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
            let tail_len = stage_tail_len(&s);
            let tier = s[STAGE_TIER];
            let payload_off = stage_payload_off_for_tier(tier).ok_or(STATE)?;
            let ready = if s[STAGE_LAYOUT] == 0 {
                written == proof_len
            } else {
                written >= STAGE_COMPACT_HEAD && written <= compact_write_limit(&s).ok_or(STATE)?
            };
            let expected_tail = slab_tail_len(&vk_view, tier, s[STAGE_LAYOUT]);
            if !ready
                || tail_len != expected_tail
                || s.len() < stage_size(&s)?
            {
                return Err(ProgramError::Custom(ERR_INCOMPLETE_UPLOAD));
            }
            let batch_count = rd_u16(&s, STAGE_BATCH_COUNT);
            let statements_root: Digest = s[STAGE_STATEMENTS_ROOT..STAGE_TIER].try_into().unwrap();
            let proof = &s[payload_off..payload_off + written];
            validate_proof_prefix(&SolKeccak256, &vk_view, tier, batch_count, &statements_root, proof)
                .map_err(ProgramError::Custom)?;
            s[STAGE_PHASE] = PHASE_FROZEN;
            Ok(())
        }

        // OP_VERIFY_CRANK: data = [max_substeps: u8, row_chunk_opt: optional u16]   (fixed)
        //                     or [max_substeps: u8, budget: u32]                     (counted)
        // An omitted (or zero) row chunk selects the verifier's default for the circuit. The
        // counted form works while the compute the verifier counts for its work stays within
        // `budget` (`slab::Crank::Counted`, prices in `meter::METER`).
        // accounts = [vk_pda (ro), stage_pda (mut)]
        (OP_VERIFY_CRANK, [vk, stage]) if matches!(data.len(), 1 | 3 | 5) => {
            if !vk.owned_by(id)
                || !stage.owned_by(id)
                || vk.data_len() < VK_HEADER_BYTES
                || stage.data_len() < STAGE_STATE_OFF
            {
                return Err(STATE);
            }
            let max_steps = data[0].max(1) as usize;
            let crank = match data.len() {
                5 => Crank::Counted { budget: rd_u32(data, 1) as u64 },
                3 => Crank::Chunks { row_chunk: rd_u16(data, 1) as usize },
                _ => Crank::Chunks { row_chunk: 0 },
            };

            let v = vk.try_borrow()?;
            if &v[0..8] != VK_MAGIC || v[VK_PHASE] != PHASE_FROZEN {
                return Err(ProgramError::Custom(ERR_INVALID_VK));
            }
            let vk_len = rd_u32(&v, VK_TOTAL_LEN) as usize;
            let vk_view = VkView::from_frozen(&v[VK_HEADER_BYTES..VK_HEADER_BYTES + vk_len])
                .ok_or(ProgramError::Custom(ERR_INVALID_VK))?;

            let mut s = stage.try_borrow_mut()?;
            if s[STAGE_KIND] != STAGE_KIND_SLAB {
                return Err(STATE);
            }
            let payload_off = stage_payload_off_for_tier(s[STAGE_TIER]).ok_or(STATE)?;
            if s.len() < payload_off
                || &s[0..8] != STAGE_MAGIC
                || &s[STAGE_VK_KEY..STAGE_VK_DIGEST] != vk.address().as_ref()
                || &s[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT] != &v[VK_DIGEST..VK_PHASE]
            {
                return Err(ProgramError::Custom(ERR_VK_MISMATCH));
            }
            verify_crank(&SolKeccak256, &vk_view, &mut s, max_steps, crank)
                .map_err(ProgramError::Custom)?;
            Ok(())
        }

        // OP_FINALIZE_EPHEMERAL_CLOSE: data = []
        // accounts = [writer (signer, mut, refund target), stage_pda (mut)]
        // The receipt (`PQVERF02`, 80 B) is the return data; the stage's rent goes back to the writer.
        (OP_FINALIZE_EPHEMERAL_CLOSE, [writer, stage]) if data.is_empty() => {
            let (vk_digest, statements_root, batch_count, tier, proof_len) =
                read_verified_stage(id, writer, stage)?;
            emit_verified_receipt(&vk_digest, &statements_root, batch_count, tier, proof_len);
            close_and_refund(stage, writer)
        }

        // Retain the complete authenticated receipt, without consuming it.
        // A retry sees the same header and can only return excess lamports.
        (OP_SHRINK_VERIFIED, [writer, stage]) if data.is_empty() => {
            read_verified_stage(id, writer, stage)?;
            let keep = Rent::get()?.try_minimum_balance(STAGE_STATE_OFF)?;
            let refund = stage.lamports().checked_sub(keep).ok_or(STATE)?;
            stage.resize(STAGE_STATE_OFF)?;
            stage.set_lamports(keep);
            credit(writer, refund)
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

        // OP_SLIM_VK: data = []
        // accounts = [writer (signer, mut, rent recipient), vk_pda (mut)]
        // The digest is of the whole payload, and a frozen key takes no bytes: what is left is what that payload said.
        (OP_SLIM_VK, [writer, vk]) if data.is_empty() => {
            if !writer.is_signer() || !vk.owned_by(id) || vk.data_len() < VK_HEADER_BYTES {
                return Err(STATE);
            }
            let len = {
                let mut v = vk.try_borrow_mut()?;
                if &v[0..8] != VK_MAGIC || &v[VK_WRITER..VK_DIGEST] != writer.address().as_ref() || v[VK_PHASE] != PHASE_FROZEN {
                    return Err(STATE);
                }
                let end = VK_HEADER_BYTES + rd_u32(&v, VK_TOTAL_LEN) as usize;
                let left = drop_source(v.get_mut(VK_HEADER_BYTES..end).ok_or(STATE)?).ok_or(BAD)?;
                wr_u32(&mut v, VK_TOTAL_LEN, left as u32);
                wr_u32(&mut v, VK_WRITTEN, left as u32);
                VK_HEADER_BYTES + left
            };
            vk.resize(len)?;
            let keep = Rent::get()?.try_minimum_balance(len)?;
            let refund = vk.lamports().saturating_sub(keep);
            vk.set_lamports(vk.lamports() - refund);
            credit(writer, refund)
        }

        (op, accounts) => key_account(id, accounts, op, data, admitted),
    }
}

/// Bytes from which on a key's hash, half a unit a byte, has a call of its own after the one that checked the last of its terms: the two are more than a transaction has.
const HASHED_ALONE: usize = 1 << 20;
/// In place of how many terms are checked: all, and the hash comes next.
const CHECKED: usize = 0x00FF_FFFF;

/// Whether a key is checked whole, `FREEZE_VK_TERM_CHUNK` terms of a `WPRG` circuit or `FREEZE_SLBC_TERM_CHUNK` of an `SLBC` one a call.
/// The head keeps how far that is.
fn admitted(head: &mut [u8], payload: &[u8]) -> Result<bool, ProgramError> {
    let checked = (rd_u32(head, VK_CHECKED_TERMS) & 0x00FF_FFFF) as usize;
    let bad = || ProgramError::Custom(ERR_INVALID_VK);

    if payload.get(4..8) == Some(SLBC_MAGIC.as_slice()) {
        if checked == CHECKED {
            return Ok(true);
        }
        // An `SLBC` payload's `SLIR` is checked against the canonical lowering of its
        // `SLBC` bytes, `FREEZE_SLBC_TERM_CHUNK` flat-row terms per call. Until the VK is
        // frozen, `VK_DIGEST[..4]` holds the byte offset of the next unchecked AND row.
        let mut st = SlbcFreeze {
            rows_checked: checked,
            pos: rd_u32(head, VK_DIGEST) as usize,
            source_blocks: rd_u32(head, VK_DIGEST + 4) as usize,
            emitted_blocks: rd_u32(head, VK_DIGEST + 8) as usize,
        };
        let done = slbc_freeze_step(payload, &mut st, FREEZE_SLBC_TERM_CHUNK).map_err(|_| bad())?;
        if !done {
            head[VK_CHECKED_TERMS..VK_CHECKED_TERMS + 3]
                .copy_from_slice(&(st.rows_checked as u32).to_le_bytes()[..3]);
            wr_u32(head, VK_DIGEST, st.pos as u32);
            wr_u32(head, VK_DIGEST + 4, st.source_blocks as u32);
            wr_u32(head, VK_DIGEST + 8, st.emitted_blocks as u32);
            return Ok(false);
        }
        if payload.len() > HASHED_ALONE {
            head[VK_CHECKED_TERMS..VK_CHECKED_TERMS + 3].copy_from_slice(&(CHECKED as u32).to_le_bytes()[..3]);
            return Ok(false);
        }
        return Ok(true);
    }

    let wprg_len = rd_u32(payload, 0) as usize;
    let wprg_end =
        4usize.checked_add(wprg_len).filter(|&e| e <= payload.len()).ok_or_else(bad)?;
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
            return Ok(false);
        }
    }
    Ok(true)
}
