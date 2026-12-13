// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-heap `#![no_std]` `SBPFv3` `Dispute58` fraud court for 58-bit `StreamReinsPIRe-PTQ1`:
//! adjudicates both Case B (`Y = B_in * W mod Q_STREAM` up to `K = 17,408..32,640`, `N <= 248,320`)
//! and Case A (`b* - Y = <h_{j*}, ksk_b> mod Q_STREAM` for `Everyday80 n=2048, ell=8` and
//! `Standard128 n=4096, ell=8`) in `4-5` legacy transactions (`<= 1,213 B <= 1,232 B` MTU with
//! priority fee), `~30k` total CU, and `0` staging buffers.
#![no_std]

use hfhss_wire::col_dispute::dispute58::{
    apply_challenger_pick_chunk, apply_claim_timeout, apply_open_b_star,
    apply_resolve_case_a_step_shifted, apply_resolve_case_b_step, apply_select_case,
    apply_worker_open_y, apply_worker_post_coarse, apply_worker_post_fine, check_state_magic,
    decode_packed_m_rows, ed25519_ix_verifies_open_statement_with, ed25519_y_is_canonical,
    init_dispute_state, off, op, open_statement_message, read_case_a_shift,
    standalone_open_seed_digest, validate_open_params, verify_b_star_opening, Dispute58Error,
    Dispute58Status, OpenDisputeParams, ScaleMode, CHALLENGER_BOND_LAMPORTS, DISPUTE58_CLOSED_MAGIC,
    DISPUTE58_STATE_LEN, DISPUTE58_TOMBSTONE_LEN, ED25519_PROGRAM_ID, OPEN_STMT_BODY_LEN,
    SEED_DISPUTE58,
};
use pinocchio::{
    cpi::{Seed, Signer},
    error::ProgramError,
    sysvars::{clock::Clock, instructions::Instructions, rent::Rent, Sysvar},
    AccountView, Address, ProgramResult, Resize,
};
use pinocchio_system::instructions::{CreateAccountAllowPrefund, Transfer};
use solana_sha256_hasher::hashv;

pinocchio::program_entrypoint!(process, 6);
pinocchio::nostd_panic_handler!();
pinocchio::no_allocator!();

fn sha256(parts: &[&[u8]]) -> [u8; 32] {
    hashv(parts).to_bytes()
}

/// Canonical, decompressible Edwards25519 point outside the small-order subgroup (`0 B` heap).
#[cfg(target_os = "solana")]
#[inline(never)]
fn strict_ed25519_point(bytes: &[u8; 32]) -> bool {
    if !ed25519_y_is_canonical(bytes) {
        return false;
    }
    let mut cofactor = [0u8; 32];
    cofactor[0] = 8;
    let mut product = [0u8; 32];
    let mut identity = [0u8; 32];
    identity[0] = 1;
    let rc = unsafe {
        pinocchio::syscalls::sol_curve_group_op(
            0, // CURVE25519_EDWARDS
            2, // MUL
            cofactor.as_ptr(),
            bytes.as_ptr(),
            product.as_mut_ptr(),
        )
    };
    rc == 0 && product != identity
}

#[cfg(not(target_os = "solana"))]
fn strict_ed25519_point(bytes: &[u8; 32]) -> bool {
    ed25519_y_is_canonical(bytes) && *bytes != [0u8; 32]
}

/// Verify via `sysvar::instructions` that the immediately preceding instruction is an
/// `Ed25519SigVerify` precompile carrying `worker`'s valid signature over the canonical
/// standalone `OP_OPEN_DISPUTE` statement
/// `b"DRGD58OP1" || SHA-256(b"DRGD58OP1" || court_program_id || args[1..275])`.
#[inline(never)]
fn require_standalone_open_sig(
    program_id: &Address,
    sysvar: &AccountView,
    worker: &[u8; 32],
    args: &[u8],
) -> ProgramResult {
    let instructions = Instructions::try_from(sysvar)?;
    let current = instructions.load_current_index();
    let cur_ix = instructions.load_instruction_at(usize::from(current))?;
    let cur_data = cur_ix.get_instruction_data();
    if cur_ix.get_program_id() != program_id
        || cur_data.first() != Some(&op::OPEN_DISPUTE)
        || cur_data.get(1..276) != Some(&args[..275])
    {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let previous = current
        .checked_sub(1)
        .ok_or(ProgramError::MissingRequiredSignature)?;
    let precompile = instructions.load_instruction_at(usize::from(previous))?;
    if precompile.get_program_id().as_array() != &ED25519_PROGRAM_ID {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let open_body: &[u8; OPEN_STMT_BODY_LEN] = args[1..275].try_into().unwrap();
    let expected_msg = open_statement_message(sha256, program_id.as_array(), open_body);
    if !ed25519_ix_verifies_open_statement_with(
        precompile.get_instruction_data(),
        worker,
        &expected_msg,
        current,
        strict_ed25519_point,
    ) {
        return Err(ProgramError::MissingRequiredSignature);
    }
    Ok(())
}

#[inline]
fn map_err(e: Dispute58Error) -> ProgramError {
    ProgramError::Custom(e as u32)
}

#[inline]
fn r_u32(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(b[at..at + 4].try_into().unwrap())
}

#[inline]
fn r_u64(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().unwrap())
}

#[inline]
fn r_32(b: &[u8], at: usize) -> [u8; 32] {
    b[at..at + 32].try_into().unwrap()
}

fn verify_dispute58_pda(
    pda: &Address,
    worker: &[u8; 32],
    statement_seed: &[u8; 32],
    program_id: &Address,
) -> Result<u8, ProgramError> {
    let (derived, bump) =
        Address::find_program_address(&[SEED_DISPUTE58, worker, statement_seed], program_id);
    if &derived != pda {
        return Err(ProgramError::InvalidSeeds);
    }
    Ok(bump)
}

/// Program-namespaced, challenger-isolated CPI PDA for `OP_OPEN_FROM_PROGRAM`:
/// `[SEED_DISPUTE58, source_program, worker, receipt_digest, challenger]`.
/// Prevents standalone `OP_OPEN_DISPUTE` squatting, rogue-program CPI collisions, and
/// guilty-worker sybil front-running/lockout of honest victims.
fn verify_dispute58_program_pda(
    pda: &Address,
    source_program: &[u8; 32],
    worker: &[u8; 32],
    receipt_digest: &[u8; 32],
    challenger: &[u8; 32],
    program_id: &Address,
) -> Result<u8, ProgramError> {
    let (derived, bump) = Address::find_program_address(
        &[
            SEED_DISPUTE58,
            source_program,
            worker,
            receipt_digest,
            challenger,
        ],
        program_id,
    );
    if &derived != pda {
        return Err(ProgramError::InvalidSeeds);
    }
    Ok(bump)
}

/// Shared open logic for standalone `OP_OPEN_DISPUTE` (`source_record = [0; 32]`) and
/// CPI `OP_OPEN_FROM_PROGRAM` (`source_record = record_pda`).
///
/// Body layout (`275 B` header + optional `16 + d_b * 32 B` `b_star` opening):
/// - `0`: `has_b_star: u8` (`1` = verify `b_star_val` + `b_star_path` immediately; `0` = defer to `OP_OPEN_BSTAR`)
/// - `1`: `scale_mode: u8`
/// - `2`: `scale_shift_s: i8`
/// - `3..35`: `receipt_digest: [u8; 32]`
/// - `35..67`: `worker: [u8; 32]`
/// - `67..99`: `w_matrix_root: [u8; 32]`
/// - `99..131`: `h_matrix_root: [u8; 32]`
/// - `131..163`: `query_root: [u8; 32]`
/// - `163..195`: `ksk_root: [u8; 32]`
/// - `195..227`: `y_root: [u8; 32]`
/// - `227..259`: `b_star_root: [u8; 32]`
/// - `259..263`: `m_rows: u32`
/// - `263..267`: `dim_k: u32`
/// - `267..271`: `dim_n: u32`
/// - `271..275`: `case_a_len: u32`
/// - if `has_b_star == 1`: `275..279 row_t | 279..283 col_j | 283..291 b_star_val | 291.. b_star_path`
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn handle_open(
    program_id: &Address,
    challenger: &AccountView,
    pda: &mut AccountView,
    system_prog: &AccountView,
    instructions_sysvar: Option<&AccountView>,
    source_program: Option<&[u8; 32]>,
    source_record: [u8; 32],
    require_b_star: bool,
    args: &[u8],
) -> ProgramResult {
    if !challenger.is_signer()
        || !challenger.is_writable()
        || !pda.is_writable()
        || challenger.address() == pda.address()
        || system_prog.address() != &pinocchio_system::ID
        || !pda.owned_by(&pinocchio_system::ID)
        || pda.data_len() != 0
    {
        return Err(ProgramError::InvalidAccountData);
    }
    if args.len() < 275 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let has_b_star = match args[0] {
        0 if !require_b_star => false,
        1 => true,
        _ => return Err(ProgramError::InvalidInstructionData),
    };
    let scale_mode =
        ScaleMode::from_u8(args[1]).ok_or(ProgramError::InvalidInstructionData)?;
    let scale_shift_s = args[2] as i8;
    let receipt_digest = r_32(args, 3);
    let worker = r_32(args, 35);
    if challenger.address().as_array() == &worker {
        return Err(ProgramError::InvalidAccountData);
    }
    // Standalone opens (`source_program.is_none()`) have no calling program verifying the worker's
    // signed receipt or model registry `scale_mode`, so require a worker-signed `DRGD58OP1`
    // statement via `Ed25519SigVerify` precompile introspection BEFORE touching System CPI.
    if source_program.is_none() {
        let sysvar = instructions_sysvar.ok_or(ProgramError::NotEnoughAccountKeys)?;
        require_standalone_open_sig(program_id, sysvar, &worker, args)?;
    }
    let w_matrix_root = r_32(args, 67);
    let h_matrix_root = r_32(args, 99);
    let query_root = r_32(args, 131);
    let ksk_root = r_32(args, 163);
    let y_root = r_32(args, 195);
    let b_star_root = r_32(args, 227);
    let raw_m_rows = r_u32(args, 259);
    let (active_rows, _shift) = decode_packed_m_rows(raw_m_rows).map_err(map_err)?;
    let dim_k = r_u32(args, 263);
    let dim_n = r_u32(args, 267);
    let case_a_len = r_u32(args, 271);

    let b_star_opening = if has_b_star {
        if args.len() < 291 {
            return Err(ProgramError::InvalidInstructionData);
        }
        let row_t = r_u32(args, 275);
        let col_j = r_u32(args, 279);
        let b_star_val = r_u64(args, 283);
        // Verify b* inclusion BEFORE creating PDA so forged b* fails closed (`F8`).
        verify_b_star_opening(
            sha256,
            &b_star_root,
            active_rows,
            dim_n,
            row_t,
            col_j,
            b_star_val,
            &args[291..],
        )
        .map_err(map_err)?;
        Some((row_t, col_j, b_star_val))
    } else {
        if args.len() != 275 {
            return Err(ProgramError::InvalidInstructionData);
        }
        None
    };

    let challenger_pk = *challenger.address().as_array();
    let open_body: &[u8; OPEN_STMT_BODY_LEN] = args[1..275].try_into().unwrap();
    let standalone_seed = if source_program.is_none() {
        standalone_open_seed_digest(sha256, open_body)
    } else {
        [0u8; 32]
    };
    let bump = match source_program {
        Some(src_prog) => verify_dispute58_program_pda(
            pda.address(),
            src_prog,
            &worker,
            &receipt_digest,
            &challenger_pk,
            program_id,
        )?,
        None => verify_dispute58_pda(pda.address(), &worker, &standalone_seed, program_id)?,
    };
    let params = OpenDisputeParams {
        bump,
        scale_mode,
        scale_shift_s,
        receipt_digest,
        worker,
        challenger: challenger_pk,
        source_record,
        w_matrix_root,
        h_matrix_root,
        query_root,
        ksk_root,
        y_root,
        b_star_root,
        m_rows: raw_m_rows,
        dim_k,
        dim_n,
        case_a_len,
    };
    // Reject malformed roots/dims before paying for `CreateAccount` and the bond transfer.
    validate_open_params(&params).map_err(map_err)?;
    let bump_s = [bump];
    let create = CreateAccountAllowPrefund::with_minimum_balance(
        challenger,
        pda,
        DISPUTE58_STATE_LEN as u64,
        program_id,
        None,
    )?;
    if let Some(src_prog) = source_program {
        let seeds = [
            Seed::from(SEED_DISPUTE58),
            Seed::from(&src_prog[..]),
            Seed::from(&worker[..]),
            Seed::from(&receipt_digest[..]),
            Seed::from(&challenger_pk[..]),
            Seed::from(&bump_s),
        ];
        create.invoke_signed(&[Signer::from(&seeds)])?;
    } else {
        let seeds = [
            Seed::from(SEED_DISPUTE58),
            Seed::from(&worker[..]),
            Seed::from(&standalone_seed[..]),
            Seed::from(&bump_s),
        ];
        create.invoke_signed(&[Signer::from(&seeds)])?;
    }

    // Escrow anti-griefing bond on top of PDA rent-exemption.
    Transfer {
        from: challenger,
        to: pda,
        lamports: CHALLENGER_BOND_LAMPORTS,
    }
    .invoke()?;

    let now_slot = Clock::get()?.slot;
    let mut dst = pda.try_borrow_mut()?;
    init_dispute_state(&mut dst, &params, b_star_opening, now_slot).map_err(map_err)
}

/// Split a CPI-opened exonerated case's lamports into `(worker_forfeit, challenger_rent_refund)`.
/// The caller supplies rent for the original full state account; everything above it is the bond,
/// including any active-dispute escalation.
fn cpi_exoneration_bond_split(distributable: u64, state_rent: u64) -> (u64, u64) {
    let refund = distributable.min(state_rent);
    (distributable - refund, refund)
}

/// Settle anti-griefing bond + excess rent and shrink `dispute58_pda` to a permanent `16 B`
/// tombstone (`*b"DRGD58CL"`) so `(worker, receipt_digest)` can never be reopened (`P2`).
#[inline(never)]
fn handle_close(id: &Address, accounts: &mut [AccountView], args: &[u8]) -> ProgramResult {
    if !args.is_empty() || accounts.len() < 3 {
        return Err(ProgramError::InvalidInstructionData);
    }
    if !accounts[0].owned_by(id)
        || !accounts[0].is_writable()
        || !accounts[1].is_writable()
        || !accounts[2].is_writable()
        || accounts[0].address() == accounts[1].address()
        || accounts[0].address() == accounts[2].address()
        || accounts[1].address() == accounts[2].address()
    {
        return Err(ProgramError::InvalidAccountData);
    }
    let (status, fault_kind, challenger_pk, worker_pk, source_record) = {
        let dst = accounts[0].try_borrow()?;
        let st = check_state_magic(&dst).map_err(map_err)?;
        (
            st,
            dst[off::FAULT_KIND],
            r_32(&dst, off::CHALLENGER),
            r_32(&dst, off::WORKER),
            r_32(&dst, off::SOURCE_RECORD),
        )
    };
    if !matches!(
        status,
        Dispute58Status::SlashWorker | Dispute58Status::ExonerateWorker
    ) {
        return Err(map_err(Dispute58Error::InvalidState));
    }
    if accounts[1].address().as_array() != &challenger_pk
        || accounts[2].address().as_array() != &worker_pk
    {
        return Err(ProgramError::InvalidAccountData);
    }
    if source_record != [0u8; 32] {
        if accounts.len() != 4 || accounts[3].address().as_array() != &source_record {
            return Err(ProgramError::InvalidAccountData);
        }
        let src_bytes = accounts[3].try_borrow()?;
        if !src_bytes.is_empty() {
            return Err(map_err(Dispute58Error::InvalidState));
        }
    } else if accounts.len() != 3 {
        return Err(ProgramError::InvalidInstructionData);
    }

    // For CPI-opened disputes that end in `ExonerateWorker`, fully close the PDA (paying the
    // forfeited bond to `worker` and returning 100% of rent to `challenger`) rather than leaving
    // a permanent tombstone: global slash-once enforcement lives in `OPSLASH`/`SLASHED` PDAs, and
    // closing cleanly prevents sybil/honest-cell exoneration from permanently blocking a victim.
    let close_fully = source_record != [0u8; 32] && status == Dispute58Status::ExonerateWorker;
    let total_lamports = accounts[0].lamports();
    let keep = if close_fully {
        0u64
    } else {
        {
            let mut dst = accounts[0].try_borrow_mut()?;
            dst[..8].copy_from_slice(&DISPUTE58_CLOSED_MAGIC);
            dst[8] = status as u8;
            dst[9] = fault_kind;
            dst[10..16].fill(0);
        }
        accounts[0].resize(DISPUTE58_TOMBSTONE_LEN)?;
        let min_rent = Rent::get()?.try_minimum_balance(DISPUTE58_TOMBSTONE_LEN)?;
        total_lamports.min(min_rent)
    };
    let distributable = total_lamports - keep;
    match status {
        Dispute58Status::SlashWorker => {
            let new_chal = accounts[1]
                .lamports()
                .checked_add(distributable)
                .ok_or(ProgramError::ArithmeticOverflow)?;
            accounts[1].set_lamports(new_chal);
        }
        Dispute58Status::ExonerateWorker => {
            let (forfeit, refund) = if close_fully {
                // CPI callers may escalate the bond above CHALLENGER_BOND_LAMPORTS. Refund only
                // the original state account's rent: every lamport of the actual challenger bond
                // is forfeited on exoneration/expiry, not merely its first base-bond slice.
                let state_rent = Rent::get()?.try_minimum_balance(DISPUTE58_STATE_LEN)?;
                cpi_exoneration_bond_split(distributable, state_rent)
            } else {
                let forfeit = distributable.min(CHALLENGER_BOND_LAMPORTS);
                (forfeit, distributable - forfeit)
            };
            let new_worker = accounts[2]
                .lamports()
                .checked_add(forfeit)
                .ok_or(ProgramError::ArithmeticOverflow)?;
            accounts[2].set_lamports(new_worker);
            if refund > 0 {
                let new_chal = accounts[1]
                    .lamports()
                    .checked_add(refund)
                    .ok_or(ProgramError::ArithmeticOverflow)?;
                accounts[1].set_lamports(new_chal);
            }
        }
        _ => unreachable!(),
    }
    accounts[0].set_lamports(keep);
    if close_fully {
        accounts[0].close()?;
    }
    Ok(())
}

fn require_role_signer(
    state: &AccountView,
    actor: &AccountView,
    id: &Address,
    role_offset: usize,
) -> ProgramResult {
    if !state.owned_by(id) || !state.is_writable() {
        return Err(ProgramError::InvalidAccountOwner);
    }
    if !actor.is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let dst = state.try_borrow()?;
    let _ = check_state_magic(&dst).map_err(map_err)?;
    if actor.address().as_ref() != &dst[role_offset..role_offset + 32] {
        return Err(ProgramError::MissingRequiredSignature);
    }
    Ok(())
}

fn process(id: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let (&opcode, args) = data
        .split_first()
        .ok_or(ProgramError::InvalidInstructionData)?;

    match opcode {
        op::OPEN_DISPUTE => {
            let [challenger, pda, system_prog, instructions_sysvar] = accounts else {
                return Err(ProgramError::NotEnoughAccountKeys);
            };
            handle_open(
                id,
                challenger,
                pda,
                system_prog,
                Some(instructions_sysvar),
                None,
                [0u8; 32],
                true,
                args,
            )
        }
        op::OPEN_FROM_PROGRAM => {
            let [challenger, pda, source_rec, system_prog] = accounts else {
                return Err(ProgramError::NotEnoughAccountKeys);
            };
            // Strict CPI PDA gate: `source_rec` MUST be an active signer, owned by an external
            // program (neither SystemProgram nor this court), initialized with a valid record
            // discriminator (`DRGCCS01` or `DRGBDC01`), AND equal to the canonical off-curve PDA
            // `[seed, pda]` under `source_rec.owner()` (impossible for any on-curve keypair).
            if !source_rec.is_signer()
                || source_rec.owned_by(&pinocchio_system::ID)
                || source_rec.owned_by(id)
            {
                return Err(ProgramError::MissingRequiredSignature);
            }
            let expected_seed: &[u8] = {
                let src_data = source_rec.try_borrow()?;
                if src_data.len() < 8 {
                    return Err(ProgramError::InvalidAccountData);
                }
                if &src_data[..8] == b"DRGCCS01" {
                    b"chcase"
                } else if &src_data[..8] == b"DRGBDC01" {
                    b"bondcase"
                } else {
                    return Err(ProgramError::InvalidAccountData);
                }
            };
            let src_owner = source_rec.owner();
            let (expected_pda, _) =
                Address::find_program_address(&[expected_seed, pda.address().as_ref()], &src_owner);
            if source_rec.address() != &expected_pda {
                return Err(ProgramError::MissingRequiredSignature);
            }
            let src_owner_pk = *src_owner.as_array();
            let src_pk = *source_rec.address().as_array();
            handle_open(
                id,
                challenger,
                pda,
                system_prog,
                None,
                Some(&src_owner_pk),
                src_pk,
                false,
                args,
            )
        }
        op::OPEN_BSTAR => {
            let [pda, challenger] = accounts else {
                return Err(ProgramError::NotEnoughAccountKeys);
            };
            require_role_signer(pda, challenger, id, off::CHALLENGER)?;
            let now_slot = Clock::get()?.slot;
            let mut dst = pda.try_borrow_mut()?;
            apply_open_b_star(sha256, &mut dst, args, now_slot).map_err(map_err)
        }
        op::WORKER_OPEN_Y => {
            let [pda, worker] = accounts else {
                return Err(ProgramError::NotEnoughAccountKeys);
            };
            require_role_signer(pda, worker, id, off::WORKER)?;
            let now_slot = Clock::get()?.slot;
            let mut dst = pda.try_borrow_mut()?;
            apply_worker_open_y(sha256, &mut dst, args, now_slot).map_err(map_err)
        }
        op::SELECT_CASE => {
            let [pda, challenger] = accounts else {
                return Err(ProgramError::NotEnoughAccountKeys);
            };
            require_role_signer(pda, challenger, id, off::CHALLENGER)?;
            let now_slot = Clock::get()?.slot;
            let mut dst = pda.try_borrow_mut()?;
            apply_select_case(sha256, &mut dst, args, now_slot).map_err(map_err)
        }
        op::WORKER_POST_COARSE => {
            let [pda, worker] = accounts else {
                return Err(ProgramError::NotEnoughAccountKeys);
            };
            require_role_signer(pda, worker, id, off::WORKER)?;
            let now_slot = Clock::get()?.slot;
            let mut dst = pda.try_borrow_mut()?;
            apply_worker_post_coarse(&mut dst, args, now_slot).map_err(map_err)
        }
        op::CHALLENGER_PICK_CHUNK => {
            let [pda, challenger] = accounts else {
                return Err(ProgramError::NotEnoughAccountKeys);
            };
            require_role_signer(pda, challenger, id, off::CHALLENGER)?;
            let now_slot = Clock::get()?.slot;
            let mut dst = pda.try_borrow_mut()?;
            apply_challenger_pick_chunk(&mut dst, args, now_slot).map_err(map_err)
        }
        op::WORKER_POST_FINE => {
            let [pda, worker] = accounts else {
                return Err(ProgramError::NotEnoughAccountKeys);
            };
            require_role_signer(pda, worker, id, off::WORKER)?;
            let now_slot = Clock::get()?.slot;
            let mut dst = pda.try_borrow_mut()?;
            apply_worker_post_fine(&mut dst, args, now_slot).map_err(map_err)
        }
        op::RESOLVE_CASE_B_STEP => {
            let [pda, challenger] = accounts else {
                return Err(ProgramError::NotEnoughAccountKeys);
            };
            require_role_signer(pda, challenger, id, off::CHALLENGER)?;
            let now_slot = Clock::get()?.slot;
            let mut dst = pda.try_borrow_mut()?;
            apply_resolve_case_b_step(sha256, &mut dst, args, now_slot).map_err(map_err)
        }
        op::RESOLVE_CASE_A_STEP => {
            let [pda, challenger] = accounts else {
                return Err(ProgramError::NotEnoughAccountKeys);
            };
            require_role_signer(pda, challenger, id, off::CHALLENGER)?;
            let now_slot = Clock::get()?.slot;
            let mut dst = pda.try_borrow_mut()?;
            let shift = read_case_a_shift(&dst).map_err(map_err)?;
            apply_resolve_case_a_step_shifted(sha256, &mut dst, args, shift, now_slot)
                .map_err(map_err)
        }
        op::CLAIM_TIMEOUT => {
            let [pda, caller] = accounts else {
                return Err(ProgramError::NotEnoughAccountKeys);
            };
            if !pda.owned_by(id) || !pda.is_writable() {
                return Err(ProgramError::InvalidAccountOwner);
            }
            if !caller.is_signer() || !args.is_empty() {
                return Err(ProgramError::InvalidInstructionData);
            }
            let now_slot = Clock::get()?.slot;
            let mut dst = pda.try_borrow_mut()?;
            apply_claim_timeout(&mut dst, now_slot).map_err(map_err)
        }
        op::CLOSE_DISPUTE => handle_close(id, accounts, args),
        _ => Err(ProgramError::InvalidInstructionData),
    }
}

#[cfg(all(test, not(target_os = "solana")))]
mod tests {
    use super::*;

    #[test]
    fn dispute58_pda_binds_worker_and_receipt_only() {
        let court = Address::new_from_array([0xAA; 32]);
        let worker = [0x11; 32];
        let receipt = [0x22; 32];
        let (pda, bump) =
            Address::find_program_address(&[SEED_DISPUTE58, &worker, &receipt], &court);
        assert_eq!(verify_dispute58_pda(&pda, &worker, &receipt, &court), Ok(bump));
        // Wrong receipt or wrong worker must fail PDA check.
        let mut other_receipt = receipt;
        other_receipt[0] ^= 1;
        assert_eq!(
            verify_dispute58_pda(&pda, &worker, &other_receipt, &court),
            Err(ProgramError::InvalidSeeds)
        );
        // Distinct challenger addresses cannot derive a second PDA for the same receipt.
        let (pda_again, _) =
            Address::find_program_address(&[SEED_DISPUTE58, &worker, &receipt], &court);
        assert_eq!(pda, pda_again);
    }

    #[test]
    fn cpi_exoneration_forfeits_the_entire_escalated_bond_and_only_rents_back() {
        let rent = 1_500_000;
        assert_eq!(
            cpi_exoneration_bond_split(rent + CHALLENGER_BOND_LAMPORTS, rent),
            (CHALLENGER_BOND_LAMPORTS, rent)
        );
        assert_eq!(
            cpi_exoneration_bond_split(rent + 5 * CHALLENGER_BOND_LAMPORTS, rent),
            (5 * CHALLENGER_BOND_LAMPORTS, rent)
        );
        assert_eq!(cpi_exoneration_bond_split(rent / 2, rent), (0, rent / 2));
    }
}
