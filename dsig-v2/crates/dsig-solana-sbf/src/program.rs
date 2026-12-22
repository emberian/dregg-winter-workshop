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
//! * The bridge vault of a SolanaSquared instance (`bridge`, opcodes 32 to 65).
//! * Rent reclaim: the VK's writer closes it (`OP_CLOSE_VK`), the MMR's authority closes it
//!   (`OP_CLOSE_MMR`).

use pinocchio::{
    AccountView, Address, ProgramResult, Resize,
    cpi::{Seed, Signer},
    error::ProgramError,
    sysvars::{Sysvar, rent::Rent},
};
use pinocchio_system::instructions::{CreateAccountAllowPrefund, Funding};

use dsig_lattice_pcs::outer_lab_nostd::{
    OlabState, olab_verify_crank_step, parse_olb_header,
};
use dsig_lattice_pcs::pikkufold::{
    MAX_V_RINGS, PIKKUFOLD_ACC_MAGIC, PKA_OFF_AUTHORITY, PKA_OFF_B_ACC, PKA_OFF_CRS_SEED,
    PKA_OFF_EPOCH_COUNT, PKA_OFF_KAPPA, PKA_OFF_MAGIC, PKA_OFF_PROJ_MODE, PKA_OFF_R_ACC,
    PKA_OFF_RESERVED, PKA_OFF_T_MAX, PKA_OFF_TIER, PKA_OFF_V_RINGS, PikkuFoldParams,
    PikkuFoldScratch, ProjectionMode, apply_periodic_decider, pka_cm_acc_digest, pka_state_bytes,
    pka_u_acc_digest, read_pka_params, verify_fold_step_crank,
};
use dsig_lattice_pcs::ring71::SecurityTier;

use crate::keccak::{Digest, Keccak256Oracle, SolKeccak256};
use crate::lattice::{
    MAX_OLAB_LANE_RINGS, MAX_OLAB_PROOF_BYTES, STAGE_OLAB_PAYLOAD_OFF, STAGE_PKF_PAYLOAD_OFF,
    SolSha256, lattice_tier_to_solana, map_olab_err, map_pkf_err, olab_lane_offset,
    olab_stage_tail_len, olab_statements_root, olab_vk_digest, pkf_statements_root, pkf_vk_digest,
    solana_tier_to_lattice, stage_payload_off_for_kind_and_tier,
};
use crate::mmr::{hash_stmt_leaf, mmr_append, mmr_init, mmr_verify_inclusion};
use crate::pcs::SolanaSecurityTier;
use crate::slab::{Crank, validate_proof_prefix, verify_crank};
use crate::wire::*;
use crate::slbc::{FREEZE_SLBC_TERM_CHUNK, SLBC_MAGIC, SlbcFreeze, slbc_freeze_step};
use crate::wprg::{ShoutSpec, VkView, WprgView};

const BAD: ProgramError = ProgramError::InvalidInstructionData;
const STATE: ProgramError = ProgramError::InvalidAccountData;

fn stage_size(s: &[u8], payload_off: usize) -> Result<usize, ProgramError> {
    let proof_len = rd_u32(s, STAGE_PROOF_LEN) as usize;
    let tail_len = stage_tail_len(s);
    if s[STAGE_KIND] == STAGE_KIND_SLAB {
        slab_stage_size(s[STAGE_TIER], s[STAGE_LAYOUT], proof_len, tail_len).ok_or(STATE)
    } else {
        Ok(payload_off + proof_len + tail_len)
    }
}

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

/// Create the PDA at `seeds` (2 to 4), topping up whatever lamports it already holds.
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

#[cfg(feature = "row-verifier")]
#[path = "row.rs"]
mod row;
#[cfg(feature = "row-verifier")]
#[path = "vault.rs"]
mod vault;

#[path = "bridge.rs"]
mod bridge;

#[path = "semvm.rs"]
mod semvm;

#[path = "claims.rs"]
mod claims;

// These phases cannot be written to or used as a verifying key. Start
// hashing only after all source and lowered bytes have been checked.
const VK_HASH_LEFT: u8 = 4;
const VK_HASH_RIGHT: u8 = 5;

fn seal_vk(head: &mut [u8], payload: &[u8]) {
    use crate::keccak::{SBF_VK_SINGLE_HASH_LIMIT, sbf_vk_leaf, sbf_vk_root};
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

pub fn process(id: &Address, accounts: &mut [AccountView], ix: &[u8]) -> ProgramResult {
    let (&op, data) = ix.split_first().ok_or(BAD)?;
    #[cfg(feature = "row-verifier")]
    if (crate::row_stage::INIT..=crate::row_stage::CLOSE).contains(&op) {
        return row::process(id, accounts, op, data);
    }
    #[cfg(feature = "row-verifier")]
    if matches!(
        op, crate::row_vault::DEPOSIT | crate::row_vault::SPEND | crate::row_vault::SPLIT_FEE
            | crate::row_order::FILL | crate::row_order::EXPIRE
    ) {
        return vault::process(id, accounts, op, data);
    }
    if matches!(
        op, crate::bridge_vault::OPEN..=crate::bridge_vault::RUN_CLOSE
            | crate::bridge_vault::WIND_OUT..=crate::bridge_vault::ESCAPE_CONSENT
    ) {
        return bridge::process(id, accounts, op, data);
    }
    if (crate::bridge_vault::CHECK_OPEN..=crate::bridge_vault::CHECK_SETTLE).contains(&op) {
        return semvm::process(id, accounts, op, data);
    }
    if (crate::bridge_vault::CLAIMS_OPEN..=crate::bridge_vault::CLAIMS_PROGRAM).contains(&op) || matches!(op, crate::bridge_vault::CLAIMS_ADMITTED | crate::bridge_vault::CLAIMS_NUMERAL) {
        return claims::process(id, accounts, op, data);
    }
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
            if !matches!(v[VK_PHASE], PHASE_WRITING | VK_HASH_LEFT | VK_HASH_RIGHT) {
                return Err(ProgramError::Custom(ERR_FROZEN));
            }
            let total_len = rd_u32(&v, VK_TOTAL_LEN) as usize;
            let written = rd_u32(&v, VK_WRITTEN) as usize;
            if written != total_len || v.len() < VK_HEADER_BYTES + total_len {
                return Err(ProgramError::Custom(ERR_INCOMPLETE_UPLOAD));
            }
            let (head, payload) = v.split_at_mut(VK_HEADER_BYTES);
            let payload = &payload[..total_len];
            if head[VK_PHASE] != PHASE_WRITING {
                seal_vk(head, payload);
                return Ok(());
            }
            let checked = (rd_u32(head, VK_CHECKED_TERMS) & 0x00FF_FFFF) as usize;
            let bad = || ProgramError::Custom(ERR_INVALID_VK);

            if payload.get(4..8) == Some(SLBC_MAGIC.as_slice()) {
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
                    return Ok(());
                }
                seal_vk(head, payload);
                return Ok(());
            }

            // The key of a `SemVm` proof is whatever its digest says: whoever trusts a check has pinned that, and a check
            // under any key writes nothing outside itself (`semvm::machine`).
            // So is a program a step ledger's transactions run (`claim_run`): its digest is in the ledger's name.
            if [crate::semvm::machine::KEY_MAGIC, crate::claim_run::PROGRAM_MAGIC].iter().any(|m| payload.get(4..12) == Some(&m.to_le_bytes()[..])) {
                if payload[..4] != [0xFF; 4] || total_len % 8 != 4 {
                    return Err(bad());
                }
                seal_vk(head, payload);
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
            seal_vk(head, payload);
            Ok(())
        }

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
                    stage_payload_off_for_kind_and_tier(s[STAGE_KIND], s[STAGE_TIER]).ok_or(STATE)?;
                let limit = if s[STAGE_KIND] == STAGE_KIND_SLAB && s[STAGE_LAYOUT] != 0 {
                    compact_write_limit(&s).ok_or(ProgramError::Custom(ERR_FROZEN))?
                } else if s[STAGE_PHASE] == PHASE_WRITING {
                    rd_u32(&s, STAGE_PROOF_LEN) as usize
                } else {
                    return Err(ProgramError::Custom(ERR_FROZEN));
                };
                (payload_off, stage_size(&s, payload_off)?, limit, rd_u32(&s, STAGE_WRITTEN) as usize)
            };
            let offset = rd_u32(data, 0) as usize;
            let chunk = &data[4..];
            let end = offset.checked_add(chunk.len()).ok_or(BAD)?;
            if offset != cur_written || end > limit {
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
            wr_u32(&mut s, STAGE_WRITTEN, end as u32);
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
                let payload_off =
                    stage_payload_off_for_kind_and_tier(s[STAGE_KIND], s[STAGE_TIER]).ok_or(STATE)?;
                stage_size(&s, payload_off)?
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
                || s.len() < stage_size(&s, payload_off)?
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
        // 0 permanent accounts, 0 permanent lamports locked, 100% staging rent refunded,
        // emits canonical 80 B `VerifiedProofReceipt` (`PQVERF02`) via `sol_set_return_data`!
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

        // Explicitly public predicates are evaluated in full. Never
        // emit PQVERF02 or append under the private proof's VK digest.
        (crate::public_policy::APPEND_PUBLIC, [authority, mmr]) => {
            if !authority.is_signer() || !mmr.owned_by(id) || mmr.data_len()!=MMR_BYTES {
                return Err(STATE);
            }
            let mut m=mmr.try_borrow_mut()?;
            if &m[MMR_AUTHORITY..MMR_NAMESPACE]!=authority.address().as_ref() {
                return Err(ProgramError::IncorrectAuthority);
            }
            let (pin, root, tier) = crate::public_policy::evaluate(&SolKeccak256, data).ok_or(BAD)?;
            mmr_append(&SolKeccak256, &mut m, &pin, &root, 1, tier)
                .map(|_| ())
                .map_err(ProgramError::Custom)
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
            if SolanaSecurityTier::from_tag(tier).is_none() || data.len() != 76 + num_siblings * 32 {
                return Err(BAD);
            }
            let siblings = &data[76..];
            let leaf = hash_stmt_leaf(&SolKeccak256, vk_digest, statements_root, batch_count, tier);
            let m = mmr.try_borrow()?;
            mmr_verify_inclusion(&SolKeccak256, &m, leaf_index, &leaf, siblings)
                .map_err(ProgramError::Custom)?;
            Ok(())
        }

        (OP_INIT_PKA, [authority, pka, system])
            if data.len() == 70 && system.address() == &pinocchio_system::ID =>
        {
            handle_init_pka_create(id, authority, pka, data)
        }

        (OP_INIT_PKA, [authority, pka]) if data.is_empty() => {
            handle_init_pka_grow(id, authority, pka)
        }

        (OP_INIT_PKF_STAGE, [writer, pka, stage, system])
            if data.len() == 37 && system.address() == &pinocchio_system::ID =>
        {
            handle_init_pkf_stage(id, writer, pka, stage, data)
        }

        (OP_VERIFY_PKF_CRANK, [pka, stage]) if data.len() == 1 => {
            handle_verify_pkf_crank(id, pka, stage, data[0])
        }

        (OP_APPLY_PKA_DECIDER, [authority, pka]) if data.len() == 64 => {
            handle_apply_pka_decider(id, authority, pka, data)
        }

        (OP_CLOSE_PKA, [authority, pka]) if data.is_empty() => {
            handle_close_pka(id, authority, pka)
        }

        (OP_INIT_OLAB_STAGE, [writer, stage, system])
            if data.len() == 105 && system.address() == &pinocchio_system::ID =>
        {
            handle_init_olab_stage(id, writer, stage, data)
        }

        (OP_VERIFY_OLAB_CRANK, [stage]) if data.len() == 1 => {
            handle_verify_olab_crank(id, stage, data[0])
        }

        _ => Err(BAD),
    }
}

#[inline(never)]
fn handle_init_pka_create(
    id: &Address,
    authority: &AccountView,
    pka: &mut AccountView,
    data: &[u8],
) -> ProgramResult {
    let salt = &data[0..32];
    let crs_seed = &data[32..64];
    let tier = solana_tier_to_lattice(data[64]).ok_or(BAD)?;
    let proj_mode = ProjectionMode::from_u8(data[65]).ok_or(BAD)?;
    let v_rings = data[66];
    if data[67] != 0 || v_rings == 0 || (v_rings as usize) > MAX_V_RINGS {
        return Err(BAD);
    }
    let t_max = rd_u16(data, 68);
    if t_max == 0 {
        return Err(BAD);
    }
    let params = PikkuFoldParams::build(tier, proj_mode, v_rings, t_max);
    let final_size = pka_state_bytes(params.kappa as usize);
    let init_size = final_size.min(MAX_RESIZE_STEP);
    create_pda_funded(
        id,
        authority,
        pka,
        &[PKA_SEED, authority.address().as_ref(), salt],
        init_size,
        final_size,
    )?;
    let mut m = pka.try_borrow_mut()?;
    m[PKA_OFF_MAGIC..PKA_OFF_MAGIC + 4].copy_from_slice(&PIKKUFOLD_ACC_MAGIC);
    m[PKA_OFF_TIER] = params.tier as u8;
    m[PKA_OFF_PROJ_MODE] = params.proj_mode as u8;
    m[PKA_OFF_V_RINGS] = params.v_rings;
    m[PKA_OFF_KAPPA] = params.kappa;
    m[PKA_OFF_T_MAX..PKA_OFF_T_MAX + 2].copy_from_slice(&params.t_max.to_le_bytes());
    // `PKA_OFF_RESERVED = 1` until grown to full `pka_state_bytes(kappa)`.
    m[PKA_OFF_RESERVED] = if init_size < final_size { 1 } else { 0 };
    m[PKA_OFF_AUTHORITY..PKA_OFF_AUTHORITY + 32].copy_from_slice(authority.address().as_ref());
    m[PKA_OFF_CRS_SEED..PKA_OFF_CRS_SEED + 32].copy_from_slice(crs_seed);
    Ok(())
}

#[inline(never)]
fn handle_init_pka_grow(
    id: &Address,
    authority: &AccountView,
    pka: &mut AccountView,
) -> ProgramResult {
    if !authority.is_signer() || !pka.owned_by(id) || pka.data_len() < PKA_OFF_R_ACC {
        return Err(STATE);
    }
    let final_size = {
        let m = pka.try_borrow()?;
        if m[..4] != PIKKUFOLD_ACC_MAGIC
            || &m[PKA_OFF_AUTHORITY..PKA_OFF_AUTHORITY + 32] != authority.address().as_ref()
            || m[PKA_OFF_RESERVED] != 1
        {
            return Err(STATE);
        }
        let tier = SecurityTier::from_u8(m[PKA_OFF_TIER]).ok_or(STATE)?;
        let proj = ProjectionMode::from_u8(m[PKA_OFF_PROJ_MODE]).ok_or(STATE)?;
        let v_rings = m[PKA_OFF_V_RINGS];
        let t_max = rd_u16(&m, PKA_OFF_T_MAX);
        if v_rings == 0 || (v_rings as usize) > MAX_V_RINGS || t_max == 0 {
            return Err(STATE);
        }
        let params = PikkuFoldParams::build(tier, proj, v_rings, t_max);
        if m[PKA_OFF_KAPPA] != params.kappa {
            return Err(STATE);
        }
        pka_state_bytes(params.kappa as usize)
    };
    let cur = pka.data_len();
    if cur < final_size {
        pka.resize((cur + MAX_RESIZE_STEP).min(final_size))?;
    }
    if pka.data_len() == final_size {
        let mut m = pka.try_borrow_mut()?;
        m[PKA_OFF_R_ACC..final_size].fill(0);
        m[PKA_OFF_RESERVED] = 0;
    }
    Ok(())
}

#[inline(never)]
fn handle_init_pkf_stage(
    id: &Address,
    writer: &AccountView,
    pka: &AccountView,
    stage: &mut AccountView,
    data: &[u8],
) -> ProgramResult {
    if !pka.owned_by(id) || pka.data_len() < PKA_OFF_R_ACC {
        return Err(STATE);
    }
    let salt = &data[0..32];
    let req_tier = data[32];
    let payload_len = rd_u32(data, 33) as usize;
    let req_lat_tier = solana_tier_to_lattice(req_tier).ok_or(BAD)?;

    let vk_digest = {
        let m = pka.try_borrow()?;
        if m[PKA_OFF_RESERVED] != 0 {
            return Err(ProgramError::Custom(ERR_INVALID_VK));
        }
        let params = read_pka_params(&m).map_err(|e| ProgramError::Custom(map_pkf_err(e)))?;
        if (params.tier as u8) < (req_lat_tier as u8) {
            return Err(ProgramError::Custom(ERR_TIER_DOWNGRADE));
        }
        if params.tier != req_lat_tier {
            return Err(BAD);
        }
        let expected_len = params.cm_packed_bytes() + 32 + params.proof_wire_bytes();
        if payload_len != expected_len {
            return Err(BAD);
        }
        let crs_seed: &[u8; 32] = m[PKA_OFF_CRS_SEED..PKA_OFF_CRS_SEED + 32].try_into().unwrap();
        pkf_vk_digest(&SolKeccak256, pka.address().as_array(), crs_seed, &params)
    };

    let final_size = STAGE_PKF_PAYLOAD_OFF + payload_len;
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
    s[STAGE_VK_KEY..STAGE_VK_DIGEST].copy_from_slice(pka.address().as_ref());
    s[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT].copy_from_slice(&vk_digest);
    s[STAGE_STATEMENTS_ROOT..STAGE_TIER].fill(0);
    s[STAGE_TIER] = req_tier;
    s[STAGE_PHASE] = PHASE_WRITING;
    s[STAGE_CRANK_STEP] = 0;
    s[STAGE_TREE_CURSOR] = 0;
    wr_u32(&mut s, STAGE_PROOF_LEN, payload_len as u32);
    wr_u32(&mut s, STAGE_WRITTEN, 0);
    wr_u32(&mut s, STAGE_ROW_CURSOR, 0);
    wr_u32(&mut s, STAGE_PROOF_CURSOR, 0);
    wr_u16(&mut s, STAGE_ACTIVE_COUNT, 0);
    wr_u16(&mut s, STAGE_BATCH_COUNT, 1);
    wr_u32(&mut s, STAGE_TAIL_LEN, 0);
    s[STAGE_KIND] = STAGE_KIND_PIKKUFOLD;
    Ok(())
}

#[inline(never)]
fn handle_verify_pkf_crank(
    id: &Address,
    pka: &mut AccountView,
    stage: &mut AccountView,
    max_steps_raw: u8,
) -> ProgramResult {
    if !pka.owned_by(id)
        || !stage.owned_by(id)
        || pka.data_len() < PKA_OFF_R_ACC
        || stage.data_len() < STAGE_PKF_PAYLOAD_OFF
    {
        return Err(STATE);
    }
    let max_steps = max_steps_raw.max(1).min(8) as usize;
    let pka_addr: [u8; 32] = *pka.address().as_array();
    let mut p = pka.try_borrow_mut()?;
    if p[PKA_OFF_RESERVED] != 0 {
        return Err(ProgramError::Custom(ERR_INVALID_VK));
    }
    let params = read_pka_params(&p).map_err(|e| ProgramError::Custom(map_pkf_err(e)))?;
    let crs_seed: [u8; 32] = p[PKA_OFF_CRS_SEED..PKA_OFF_CRS_SEED + 32].try_into().unwrap();
    let expected_vk = pkf_vk_digest(&SolKeccak256, &pka_addr, &crs_seed, &params);

    let mut s = stage.try_borrow_mut()?;
    if &s[0..8] != STAGE_MAGIC
        || s[STAGE_KIND] != STAGE_KIND_PIKKUFOLD
        || &s[STAGE_VK_KEY..STAGE_VK_DIGEST] != &pka_addr
        || &s[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT] != &expected_vk
    {
        return Err(ProgramError::Custom(ERR_VK_MISMATCH));
    }
    let phase = s[STAGE_PHASE];
    if phase == PHASE_VERIFIED {
        return Ok(());
    }
    let payload_len = rd_u32(&s, STAGE_PROOF_LEN) as usize;
    let written = rd_u32(&s, STAGE_WRITTEN) as usize;
    let cm_bytes = params.cm_packed_bytes();
    if written != payload_len
        || payload_len != cm_bytes + 32 + params.proof_wire_bytes()
        || s.len() < STAGE_PKF_PAYLOAD_OFF + payload_len
    {
        return Err(ProgramError::Custom(ERR_INCOMPLETE_UPLOAD));
    }
    let stage_tier = s[STAGE_TIER];
    if lattice_tier_to_solana(params.tier) != stage_tier {
        return Err(ProgramError::Custom(ERR_TIER_DOWNGRADE));
    }
    if phase == PHASE_WRITING {
        let proof_tier_byte = s[STAGE_PKF_PAYLOAD_OFF + cm_bytes + 32 + 4];
        if let Some(pt) = SecurityTier::from_u8(proof_tier_byte) {
            if (pt as u8) < (params.tier as u8) {
                return Err(ProgramError::Custom(ERR_TIER_DOWNGRADE));
            }
        }
        s[STAGE_STATE_OFF..STAGE_PKF_PAYLOAD_OFF].fill(0);
        s[STAGE_PHASE] = PHASE_VERIFYING;
    }

    let (head_and_scratch, body) = s.split_at_mut(STAGE_PKF_PAYLOAD_OFF);
    let (head, scratch_bytes) = head_and_scratch.split_at_mut(STAGE_STATE_OFF);
    let payload = &body[..payload_len];
    let cm_fresh = &payload[..cm_bytes];
    let bps2_bind: &[u8; 32] = payload[cm_bytes..cm_bytes + 32].try_into().unwrap();
    let proof = &payload[cm_bytes + 32..];
    let scratch = PikkuFoldScratch::from_bytes_mut(scratch_bytes).ok_or(STATE)?;

    // No pending state is stored in the accumulator. The final crank
    // checks its snapshot, applies all rows and publishes atomically.
    for _ in 0..max_steps {
        let done = verify_fold_step_crank::<SolSha256>(&mut p, cm_fresh, bps2_bind, proof, scratch)
            .map_err(|e| ProgramError::Custom(map_pkf_err(e)))?;
        head[STAGE_CRANK_STEP] = scratch.phase_done;
        if done.is_some() {
            finish_pkf_verified(&p, head, params.kappa as usize, bps2_bind);
            break;
        }
    }
    Ok(())
}

#[inline(never)]
fn finish_pkf_verified(p: &[u8], head: &mut [u8], kappa: usize, bps2_bind: &[u8; 32]) {
    let epoch_after = rd_u32(p, PKA_OFF_EPOCH_COUNT);
    let b_acc_after = rd_u64(p, PKA_OFF_B_ACC);
    let cm_dig = pka_cm_acc_digest::<SolSha256>(p, kappa);
    let u_dig = pka_u_acc_digest::<SolSha256>(p);
    let st_root = pkf_statements_root(
        &SolKeccak256,
        epoch_after,
        b_acc_after,
        &cm_dig,
        &u_dig,
        bps2_bind,
    );
    head[STAGE_STATEMENTS_ROOT..STAGE_TIER].copy_from_slice(&st_root);
    head[STAGE_PHASE] = PHASE_VERIFIED;
}

#[inline(never)]
fn handle_apply_pka_decider(
    id: &Address,
    authority: &AccountView,
    pka: &mut AccountView,
    data: &[u8],
) -> ProgramResult {
    if !authority.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if !pka.owned_by(id) || pka.data_len() < PKA_OFF_R_ACC {
        return Err(STATE);
    }
    let expected_cm_dig: &[u8; 32] = data[0..32].try_into().unwrap();
    let decider_dig: &[u8; 32] = data[32..64].try_into().unwrap();
    let mut p = pka.try_borrow_mut()?;
    if p[PKA_OFF_RESERVED] != 0
        || &p[PKA_OFF_AUTHORITY..PKA_OFF_AUTHORITY + 32] != authority.address().as_ref()
    {
        return Err(ProgramError::IncorrectAuthority);
    }
    apply_periodic_decider::<SolSha256>(&mut p, expected_cm_dig, decider_dig)
        .map_err(|e| ProgramError::Custom(map_pkf_err(e)))
}

#[inline(never)]
fn handle_close_pka(
    id: &Address,
    authority: &mut AccountView,
    pka: &mut AccountView,
) -> ProgramResult {
    if !authority.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if !pka.owned_by(id) || pka.data_len() < PKA_OFF_R_ACC {
        return Err(STATE);
    }
    {
        let p = pka.try_borrow()?;
        if p[..4] != PIKKUFOLD_ACC_MAGIC {
            return Err(STATE);
        }
        if &p[PKA_OFF_AUTHORITY..PKA_OFF_AUTHORITY + 32] != authority.address().as_ref() {
            return Err(ProgramError::IncorrectAuthority);
        }
    }
    wipe_close_and_refund(pka, authority)
}

#[inline(never)]
fn handle_init_olab_stage(
    id: &Address,
    writer: &AccountView,
    stage: &mut AccountView,
    data: &[u8],
) -> ProgramResult {
    let salt = &data[0..32];
    let vk_digest = &data[32..64];
    let statements_root = &data[64..96];
    let tier = data[96];
    let proof_len = rd_u32(data, 97) as usize;
    let max_lane_rings = rd_u32(data, 101) as usize;
    if solana_tier_to_lattice(tier).is_none()
        || proof_len < 662
        || proof_len > MAX_OLAB_PROOF_BYTES
        || max_lane_rings == 0
        || max_lane_rings > MAX_OLAB_LANE_RINGS
    {
        return Err(BAD);
    }
    let tail_len = olab_stage_tail_len(proof_len, max_lane_rings);
    let final_size = STAGE_OLAB_PAYLOAD_OFF + proof_len + tail_len;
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
    s[STAGE_VK_KEY..STAGE_VK_DIGEST].fill(0);
    s[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT].copy_from_slice(vk_digest);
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
    wr_u16(&mut s, STAGE_BATCH_COUNT, 1);
    wr_u32(&mut s, STAGE_TAIL_LEN, tail_len as u32);
    s[STAGE_KIND] = STAGE_KIND_OUTERLAB;
    Ok(())
}

#[inline(never)]
fn handle_verify_olab_crank(
    id: &Address,
    stage: &mut AccountView,
    max_steps_raw: u8,
) -> ProgramResult {
    if !stage.owned_by(id) || stage.data_len() < STAGE_OLAB_PAYLOAD_OFF {
        return Err(STATE);
    }
    let max_steps = max_steps_raw.max(1).min(32) as usize;
    let mut s = stage.try_borrow_mut()?;
    if &s[0..8] != STAGE_MAGIC || s[STAGE_KIND] != STAGE_KIND_OUTERLAB {
        return Err(STATE);
    }
    let phase = s[STAGE_PHASE];
    if phase == PHASE_VERIFIED {
        return Ok(());
    }
    let tier = s[STAGE_TIER];
    let expected_tier = solana_tier_to_lattice(tier).ok_or(STATE)?;
    let proof_len = rd_u32(&s, STAGE_PROOF_LEN) as usize;
    let written = rd_u32(&s, STAGE_WRITTEN) as usize;
    let tail_len = rd_u32(&s, STAGE_TAIL_LEN) as usize;
    if written != proof_len || s.len() < STAGE_OLAB_PAYLOAD_OFF + proof_len + tail_len {
        return Err(ProgramError::Custom(ERR_INCOMPLETE_UPLOAD));
    }
    if phase == PHASE_WRITING {
        let payload = &s[STAGE_OLAB_PAYLOAD_OFF..STAGE_OLAB_PAYLOAD_OFF + proof_len];
        let (hdr, _) = parse_olb_header(payload)
            .map_err(|e| ProgramError::Custom(map_olab_err(e)))?;
        if (hdr.tier as u8) < (expected_tier as u8) {
            return Err(ProgramError::Custom(ERR_TIER_DOWNGRADE));
        }
        if hdr.tier != expected_tier {
            return Err(ProgramError::Custom(ERR_PROOF_FORMAT));
        }
        let vk_d = olab_vk_digest(
            &SolKeccak256,
            hdr.tier,
            hdr.n0,
            hdr.in_bound_sq,
            &hdr.rounds[..hdr.num_rounds],
            &hdr.crs_seed,
            &hdr.lane_seed,
        );
        if &s[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT] != &vk_d {
            return Err(ProgramError::Custom(ERR_VK_MISMATCH));
        }
        let st_r = olab_statements_root(&SolKeccak256, &hdr.statement_digest, &hdr.rhs);
        if &s[STAGE_STATEMENTS_ROOT..STAGE_TIER] != &st_r {
            return Err(ProgramError::Custom(ERR_PUBLIC_IO_MISMATCH));
        }
        s[STAGE_STATE_OFF..STAGE_OLAB_PAYLOAD_OFF].fill(0);
        s[STAGE_PHASE] = PHASE_VERIFYING;
    }

    let lane_rel = olab_lane_offset(proof_len) - STAGE_OLAB_PAYLOAD_OFF;
    let (head_and_state, rest) = s.split_at_mut(STAGE_OLAB_PAYLOAD_OFF);
    let (head, state_bytes) = head_and_state.split_at_mut(STAGE_STATE_OFF);
    let (payload_and_pad, lane_bytes) = rest.split_at_mut(lane_rel);
    let payload = &payload_and_pad[..proof_len];
    let st = OlabState::from_bytes_mut(state_bytes).ok_or(STATE)?;

    for _ in 0..max_steps {
        let done = olab_verify_crank_step(st, expected_tier, payload, lane_bytes)
            .map_err(|e| ProgramError::Custom(map_olab_err(e)))?;
        head[STAGE_CRANK_STEP] = st.step;
        if done {
            head[STAGE_PHASE] = PHASE_VERIFIED;
            break;
        }
    }
    Ok(())
}
