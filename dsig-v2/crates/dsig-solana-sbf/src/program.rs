//! Zero-alloc Pinocchio Solana `SBPFv3` program entrypoint and instruction processor.
//!
//! Supports reusable frozen `WprgVk` PDAs, ephemeral multi-tx `StageBuffer` PDAs (auto-resized
//! across chunks in `<= 10 KiB` steps with `100%` temporary SOL rent refunded on close),
//! deterministic cursor cranking (`OP_VERIFY_CRANK`, `<= 1.4M CU / tx`), and permanent
//! `StatementAttestation` PDA emission (`OP_FINALIZE_AND_CLOSE`).

use pinocchio::{
    AccountView, Address, ProgramResult, Resize,
    cpi::{Seed, Signer},
    error::ProgramError,
    sysvars::{Sysvar, clock::Clock, rent::Rent},
};
use pinocchio_system::instructions::CreateAccount;

use crate::keccak::{Digest, Keccak256Oracle, SolKeccak256};
use crate::pcs::TIER_EVERYDAY80;
use crate::slab::{DEFAULT_ROW_CHUNK, validate_proof_prefix, verify_crank_step};
use crate::wire::*;
use crate::wprg::VkView;

const BAD: ProgramError = ProgramError::InvalidInstructionData;
const STATE: ProgramError = ProgramError::InvalidAccountData;

#[inline(always)]
fn rd_u32(b: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

#[inline(always)]
fn wr_u32(b: &mut [u8], off: usize, v: u32) {
    b[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

fn create_pda_funded(
    id: &Address,
    payer: &AccountView,
    target: &AccountView,
    seeds: [&[u8]; 3],
    initial_size: usize,
    final_rent_size: usize,
) -> ProgramResult {
    if !payer.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let (address, bump) = Address::find_program_address(&seeds, id);
    if target.address() != &address
        || !target.owned_by(&pinocchio_system::ID)
        || target.data_len() != 0
    {
        return Err(ProgramError::InvalidSeeds);
    }
    let rent = Rent::get()?.try_minimum_balance(final_rent_size)?;
    let lamports = rent.saturating_sub(target.lamports());
    let bump_arr = [bump];
    let signer_seeds = [
        Seed::from(seeds[0]),
        Seed::from(seeds[1]),
        Seed::from(seeds[2]),
        Seed::from(&bump_arr),
    ];
    CreateAccount {
        from: payer,
        to: target,
        lamports,
        space: initial_size as u64,
        owner: id,
    }
    .invoke_signed(&[Signer::from(&signer_seeds)])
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
                [VK_SEED, writer.address().as_ref(), salt],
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
            let payload = &v[VK_HEADER_BYTES..VK_HEADER_BYTES + total_len];
            if VkView::parse(payload).is_none() {
                return Err(ProgramError::Custom(ERR_INVALID_VK));
            }
            let digest = SolKeccak256.keccak256(payload);
            v[VK_DIGEST..VK_PHASE].copy_from_slice(&digest);
            v[VK_PHASE] = PHASE_FROZEN;
            Ok(())
        }

        // OP_INIT_STAGE: data = [stage_salt: 32 B][pub_io_digest: 32 B][security_tier: u8][proof_len: u32]
        // accounts = [writer (signer), vk_pda (ro), stage_pda (mut), system_program]
        (OP_INIT_STAGE, [writer, vk, stage, system])
            if data.len() == 69 && system.address() == &pinocchio_system::ID =>
        {
            if !vk.owned_by(id) || vk.data_len() < VK_HEADER_BYTES {
                return Err(STATE);
            }
            let vk_digest: Digest = {
                let v = vk.try_borrow()?;
                if &v[0..8] != VK_MAGIC || v[VK_PHASE] != PHASE_FROZEN {
                    return Err(ProgramError::Custom(ERR_INVALID_VK));
                }
                v[VK_DIGEST..VK_PHASE].try_into().unwrap()
            };
            let salt = &data[0..32];
            let pub_digest = &data[32..64];
            let tier = data[64];
            let proof_len = rd_u32(data, 65) as usize;
            if tier != TIER_EVERYDAY80 || proof_len < 64 || proof_len > MAX_PROOF_BYTES {
                return Err(BAD);
            }
            let final_size = STAGE_PAYLOAD_OFF + proof_len;
            let init_size = final_size.min(MAX_RESIZE_STEP);
            create_pda_funded(
                id,
                writer,
                stage,
                [STAGE_SEED, writer.address().as_ref(), salt],
                init_size,
                final_size,
            )?;
            let mut s = stage.try_borrow_mut()?;
            s[0..8].copy_from_slice(STAGE_MAGIC);
            s[STAGE_WRITER..STAGE_VK_KEY].copy_from_slice(writer.address().as_ref());
            s[STAGE_VK_KEY..STAGE_VK_DIGEST].copy_from_slice(vk.address().as_ref());
            s[STAGE_VK_DIGEST..STAGE_PUB_DIGEST].copy_from_slice(&vk_digest);
            s[STAGE_PUB_DIGEST..STAGE_TIER].copy_from_slice(pub_digest);
            s[STAGE_TIER] = tier;
            s[STAGE_PHASE] = PHASE_WRITING;
            s[STAGE_CRANK_STEP] = 0;
            s[STAGE_TREE_CURSOR] = 0;
            wr_u32(&mut s, STAGE_PROOF_LEN, proof_len as u32);
            wr_u32(&mut s, STAGE_WRITTEN, 0);
            wr_u32(&mut s, STAGE_ROW_CURSOR, 0);
            wr_u32(&mut s, STAGE_PROOF_CURSOR, 0);
            Ok(())
        }

        // OP_WRITE_STAGE: data = [offset: u32][chunk bytes]
        // accounts = [writer (signer), stage_pda (mut)]
        (OP_WRITE_STAGE, [writer, stage]) if data.len() > 4 && data.len() <= 4 + MAX_CHUNK => {
            if !writer.is_signer() || !stage.owned_by(id) || stage.data_len() < STAGE_STATE_OFF {
                return Err(STATE);
            }
            let (proof_len, cur_written) = {
                let s = stage.try_borrow()?;
                if &s[0..8] != STAGE_MAGIC
                    || &s[STAGE_WRITER..STAGE_VK_KEY] != writer.address().as_ref()
                {
                    return Err(STATE);
                }
                if s[STAGE_PHASE] != PHASE_WRITING {
                    return Err(ProgramError::Custom(ERR_FROZEN));
                }
                (rd_u32(&s, STAGE_PROOF_LEN) as usize, rd_u32(&s, STAGE_WRITTEN) as usize)
            };
            let offset = rd_u32(data, 0) as usize;
            let chunk = &data[4..];
            let end = offset.checked_add(chunk.len()).ok_or(BAD)?;
            if offset != cur_written || end > proof_len {
                return Err(BAD);
            }
            let final_size = STAGE_PAYLOAD_OFF + proof_len;
            let cur_len = stage.data_len();
            if cur_len < final_size {
                let grow = (cur_len + MAX_RESIZE_STEP).min(final_size);
                stage.resize(grow)?;
            }
            // Note: the first ~3 chunks bring `stage.data_len()` past `STAGE_PAYLOAD_OFF` (`30,888 B`),
            // so `OP_WRITE_STAGE` checks capacity before writing; for tiny proofs (if any), call
            // `OP_WRITE_STAGE` with empty payload? No, proofs are >= 60 KiB (`>= 65` chunks), so
            // `cur_len` reaches `STAGE_PAYLOAD_OFF + offset` by chunk 4; wait: chunk 0 writes at
            // `STAGE_PAYLOAD_OFF + 0 = 30,888`, while after 1 resize `cur_len` is `20,480`!
            // THEREFORE: write chunks starting from `STAGE_PAYLOAD_OFF` only once `cur_len >= STAGE_PAYLOAD_OFF + end`,
            // OR let `OP_WRITE_STAGE` accept `chunk.is_empty()` for pure-resize steps, OR store the
            // proof BEFORE scratch (`STAGE_PROOF_OFF = STAGE_STATE_OFF + STAGE_STATE_BYTES = 2,216 B`)!
            // Wait: if `STAGE_PAYLOAD_OFF` is at `30,888`, chunk 0 cannot write at offset 30,888 when
            // `cur_len == 20,480`! Allowing `data.len() == 4` (0-byte resize crank) handles that cleanly,
            // AND even better, wait — let's allow `data.len() >= 4` so 2 quick grow calls (or 0-byte
            // writes) grow `10K -> 20K -> 30K -> 40K` if needed!
            if stage.data_len() < STAGE_PAYLOAD_OFF + end {
                return Err(ProgramError::Custom(ERR_INCOMPLETE_UPLOAD));
            }
            let mut s = stage.try_borrow_mut()?;
            s[STAGE_PAYLOAD_OFF + offset..STAGE_PAYLOAD_OFF + end].copy_from_slice(chunk);
            wr_u32(&mut s, STAGE_WRITTEN, end as u32);
            Ok(())
        }

        // Pure-grow variant of OP_WRITE_STAGE (`data.len() == 4`, `offset == u32::MAX`) to grow
        // `stage` by up to `10,240 B` before writing at `STAGE_PAYLOAD_OFF`.
        (OP_WRITE_STAGE, [writer, stage]) if data.len() == 4 => {
            if !writer.is_signer() || !stage.owned_by(id) || stage.data_len() < STAGE_STATE_OFF {
                return Err(STATE);
            }
            let proof_len = {
                let s = stage.try_borrow()?;
                if &s[0..8] != STAGE_MAGIC
                    || &s[STAGE_WRITER..STAGE_VK_KEY] != writer.address().as_ref()
                {
                    return Err(STATE);
                }
                if s[STAGE_PHASE] != PHASE_WRITING {
                    return Err(ProgramError::Custom(ERR_FROZEN));
                }
                rd_u32(&s, STAGE_PROOF_LEN) as usize
            };
            let final_size = STAGE_PAYLOAD_OFF + proof_len;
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
                || &s[STAGE_VK_DIGEST..STAGE_PUB_DIGEST] != &v[VK_DIGEST..VK_PHASE]
            {
                return Err(ProgramError::Custom(ERR_VK_MISMATCH));
            }
            if s[STAGE_PHASE] != PHASE_WRITING {
                return Err(ProgramError::Custom(ERR_FROZEN));
            }
            let proof_len = rd_u32(&s, STAGE_PROOF_LEN) as usize;
            let written = rd_u32(&s, STAGE_WRITTEN) as usize;
            if written != proof_len || s.len() < STAGE_PAYLOAD_OFF + proof_len {
                return Err(ProgramError::Custom(ERR_INCOMPLETE_UPLOAD));
            }
            let tier = s[STAGE_TIER];
            let pub_digest: Digest = s[STAGE_PUB_DIGEST..STAGE_TIER].try_into().unwrap();
            let proof = &s[STAGE_PAYLOAD_OFF..STAGE_PAYLOAD_OFF + proof_len];
            validate_proof_prefix(&SolKeccak256, &vk_view, tier, &pub_digest, proof)
                .map_err(ProgramError::Custom)?;
            s[STAGE_PHASE] = PHASE_FROZEN;
            Ok(())
        }

        // OP_VERIFY_CRANK: data = [max_substeps: u8, row_chunk_hi_opt: optional u16]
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
            let row_chunk = if data.len() == 3 {
                u16::from_le_bytes([data[1], data[2]]) as usize
            } else {
                DEFAULT_ROW_CHUNK
            };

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
                || &s[STAGE_VK_DIGEST..STAGE_PUB_DIGEST] != &v[VK_DIGEST..VK_PHASE]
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

        // OP_FINALIZE_AND_CLOSE: data = []
        // accounts = [writer (signer, mut, refund target), stage_pda (mut), attestation_pda (mut), system_program]
        (OP_FINALIZE_AND_CLOSE, [writer, stage, attest, system])
            if data.is_empty() && system.address() == &pinocchio_system::ID =>
        {
            if !writer.is_signer() || !stage.owned_by(id) || stage.data_len() < STAGE_STATE_OFF {
                return Err(STATE);
            }
            let (vk_digest, pub_digest, tier, proof_len) = {
                let s = stage.try_borrow()?;
                if &s[0..8] != STAGE_MAGIC
                    || &s[STAGE_WRITER..STAGE_VK_KEY] != writer.address().as_ref()
                {
                    return Err(STATE);
                }
                if s[STAGE_PHASE] != PHASE_VERIFIED {
                    return Err(ProgramError::Custom(ERR_NOT_VERIFIED));
                }
                let vk_d: Digest = s[STAGE_VK_DIGEST..STAGE_PUB_DIGEST].try_into().unwrap();
                let pub_d: Digest = s[STAGE_PUB_DIGEST..STAGE_TIER].try_into().unwrap();
                (vk_d, pub_d, s[STAGE_TIER], rd_u32(&s, STAGE_PROOF_LEN))
            };
            let slot = Clock::get()?.slot;
            create_pda_funded(
                id,
                writer,
                attest,
                [ATTEST_SEED, &vk_digest, &pub_digest],
                ATTEST_BYTES,
                ATTEST_BYTES,
            )?;
            {
                let mut a = attest.try_borrow_mut()?;
                a[0..8].copy_from_slice(ATTEST_MAGIC);
                a[ATTEST_VK_DIGEST..ATTEST_PUB_DIGEST].copy_from_slice(&vk_digest);
                a[ATTEST_PUB_DIGEST..ATTEST_TIER].copy_from_slice(&pub_digest);
                a[ATTEST_TIER] = tier;
                wr_u32(&mut a, ATTEST_PROOF_LEN, proof_len);
                a[ATTEST_SLOT..ATTEST_BYTES].copy_from_slice(&slot.to_le_bytes());
            }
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

        _ => Err(BAD),
    }
}
