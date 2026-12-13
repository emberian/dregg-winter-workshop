// SPDX-License-Identifier: AGPL-3.0-or-later
//! Zero-alloc bond-direct `Dispute58` slashing (instructions `14..=16`, `0 B` heap).
//!
//! A challenger presents a worker-signed `StreamReceipt` together with the client's signed query
//! authorization. `OPEN_BOND_DISPUTE` checks a v1 worker Ed25519 signature, or a v2 worker Ed448
//! and ML-DSA-44 binding against `OperatorNodeIdentity`, plus the client's Ed25519 QAUTH. Both
//! forms consume the challenger's `ACCEPTED` `ML-DSA-44` job proving the worker also signed the
//! receipt under its pinned post-quantum key ([`crate::pq_receipt`]), pin the disputed matrix
//! through the model's manifest, and open a case in the `Dispute58` column court; `SETTLE_BOND_SLASH`
//! slashes the worker's `$DREGG` bond once the court convicts, and `RELEASE_BOND_DISPUTE` frees
//! the bond when the court exonerates or the challenger abandons the case. No payment account is
//! read or written: the receipt binds the worker's `OperatorBond` owner key directly.

use dreggference_wire::col_dispute::dispute58::{
    decode_packed_m_rows, off as d58_off, op as d58_op, Dispute58Status, CHALLENGER_BOND_LAMPORTS,
    DISPUTE58_MAGIC, DISPUTE58_STATE_LEN, MAX_STREAM_ROWS,
};
use dreggference_wire::col_dispute::{COL_DISPUTE_MAX_N, TILE};
use dreggference_wire::protocol::{
    DreggError, ModelRecord, OperatorBond, ProtocolConfig, COURT_WINDOW_SLOTS, ED25519_PROGRAM_ID,
    MAX_RECEIPT_FUTURE_SKEW_SLOTS, challenger_bond_for,
};
use dreggference_wire::receipt::{
    dispute58_width, ed25519_ix_covers_with, manifest_root_from_path_bytes,
    stream_attest_message, stream_attest_message_in, BondDisputeRecord, DeploymentDomain,
    OpenBondDisputeArgsRef, StreamReceipt,
    TabPayerProof, WorkerReceiptBinding, MAX_MANIFEST_MATRICES, OPSLASH_DISC, SEED_BONDCASE, SEED_OPSLASH,
};
use pinocchio::{
    cpi::{Seed, Signer},
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
    sysvars::{clock::Clock, instructions::Instructions, Sysvar},
    AccountView, Address, ProgramResult,
};
use solana_sha256_hasher::hashv;
use pinocchio_system::instructions::Transfer;

use crate::ed448_slash::load_node_id;
use crate::cpi::{
    close_pda_account, create_pda_account, err, is_token_2022_program, strict_ed25519_point,
    verify_pda, writable_data,
};
use crate::processor::{
    load_config, load_model, release_bond_dispute_count, require_program_owned,
    slash_operator_bond_indexed, store_bond,
};

fn sha(parts: &[&[u8]]) -> [u8; 32] {
    hashv(parts).to_bytes()
}

/// The instruction immediately before this one must be an `Ed25519SigVerify` precompile
/// proving exactly `expected`.
fn require_signed(
    program: &Address,
    sysvar: &AccountView,
    expected: &[(&[u8; 32], &[u8])],
) -> ProgramResult {
    let instructions = Instructions::try_from(sysvar)?;
    let current = instructions.load_current_index();
    let cur_ix = instructions.load_instruction_at(usize::from(current))?;
    if cur_ix.get_program_id() != program {
        return Err(err(DreggError::Unauthorized));
    }
    let previous = current
        .checked_sub(1)
        .ok_or(err(DreggError::Unauthorized))?;
    let precompile = instructions.load_instruction_at(usize::from(previous))?;
    if precompile.get_program_id().as_array() != &ED25519_PROGRAM_ID
        || !ed25519_ix_covers_with(
            precompile.get_instruction_data(),
            expected,
            strict_ed25519_point,
        )
    {
        return Err(err(DreggError::Unauthorized));
    }
    Ok(())
}

/// `d58_op::OPEN_FROM_PROGRAM` CPI payload with distinct real `(query_root, ksk_root, y_root, b_star_root)`.
struct Dispute58OpenCpi<'a> {
    scale_mode: u8,
    scale_shift_s: i8,
    receipt_digest: &'a [u8; 32],
    worker: &'a [u8; 32],
    w_mat_root: &'a [u8; 32],
    h_mat_root: &'a [u8; 32],
    receipt: &'a StreamReceipt,
    dim_k: u32,
    dim_n: u32,
    case_a_len: u32,
    b_star_opening: Option<(u32, u32, u64, &'a [u8])>,
}

impl Dispute58OpenCpi<'_> {
    /// Largest payload: `292 B` header + `28`-level `b_star` path.
    const MAX_LEN: usize = 1188;

    fn pack(&self, cpi_buf: &mut [u8]) -> Option<usize> {
        if cpi_buf.len() < 276 {
            return None;
        }
        cpi_buf[0] = d58_op::OPEN_FROM_PROGRAM;
        cpi_buf[2] = self.scale_mode;
        cpi_buf[3] = self.scale_shift_s as u8;
        cpi_buf[4..36].copy_from_slice(self.receipt_digest);
        cpi_buf[36..68].copy_from_slice(self.worker);
        cpi_buf[68..100].copy_from_slice(self.w_mat_root);
        cpi_buf[100..132].copy_from_slice(self.h_mat_root);
        cpi_buf[132..164].copy_from_slice(&self.receipt.query_root);
        cpi_buf[164..196].copy_from_slice(&self.receipt.ksk_root);
        cpi_buf[196..228].copy_from_slice(&self.receipt.y_root);
        cpi_buf[228..260].copy_from_slice(&self.receipt.b_star_root);
        cpi_buf[260..264].copy_from_slice(&self.receipt.m_rows.to_le_bytes());
        cpi_buf[264..268].copy_from_slice(&self.dim_k.to_le_bytes());
        cpi_buf[268..272].copy_from_slice(&self.dim_n.to_le_bytes());
        cpi_buf[272..276].copy_from_slice(&self.case_a_len.to_le_bytes());
        if let Some((row_t, col_j, b_star_val, path_bytes)) = self.b_star_opening {
            let need = 292 + path_bytes.len();
            if need > cpi_buf.len() {
                return None;
            }
            cpi_buf[1] = 1;
            cpi_buf[276..280].copy_from_slice(&row_t.to_le_bytes());
            cpi_buf[280..284].copy_from_slice(&col_j.to_le_bytes());
            cpi_buf[284..292].copy_from_slice(&b_star_val.to_le_bytes());
            cpi_buf[292..need].copy_from_slice(path_bytes);
            Some(need)
        } else {
            cpi_buf[1] = 0;
            Some(276)
        }
    }

    /// Pack and invoke `OPEN_FROM_PROGRAM` on the court, signed by the opening record PDA.
    ///
    /// Kept out of line so the `1,188 B` payload buffer lives in its own `4 KiB` SBF frame
    /// instead of on top of the caller's decoded accounts and receipt.
    #[inline(never)]
    fn invoke(
        &self,
        court: &AccountView,
        [opener, d58_pda, record, system]: [&AccountView; 4],
        record_signer: Signer,
    ) -> ProgramResult {
        let mut cpi_buf = [0u8; Self::MAX_LEN];
        let cpi_len = self
            .pack(&mut cpi_buf)
            .ok_or(err(DreggError::InvalidInstruction))?;
        let metas = [
            InstructionAccount::writable_signer(opener.address()),
            InstructionAccount::writable(d58_pda.address()),
            InstructionAccount::readonly_signer(record.address()),
            InstructionAccount::readonly(system.address()),
        ];
        pinocchio::cpi::invoke_signed(
            &InstructionView {
                program_id: court.address(),
                accounts: &metas,
                data: &cpi_buf[..cpi_len],
            },
            &[opener, d58_pda, record, system],
            &[record_signer],
        )
    }
}

fn proven(case: &AccountView, court: &[u8; 32]) -> Result<bool, ProgramError> {
    if !case.owned_by(&Address::new_from_array(*court)) {
        return Ok(false);
    }
    let v = case.try_borrow()?;
    Ok(v.len() == DISPUTE58_STATE_LEN
        && v[..8] == DISPUTE58_MAGIC
        && v[d58_off::STATUS] == Dispute58Status::SlashWorker as u8)
}

fn load_bond_record(
    account: &AccountView,
    program: &Address,
) -> Result<BondDisputeRecord, ProgramError> {
    require_program_owned(account, program)?;
    let rec =
        BondDisputeRecord::unpack(&account.try_borrow()?).ok_or(err(DreggError::InvalidAccountData))?;
    let bump = verify_pda(
        account.address(),
        &[SEED_BONDCASE, &rec.dispute58_pda],
        program,
    )?;
    if bump != rec.bump {
        return Err(err(DreggError::InvalidPda));
    }
    Ok(rec)
}

fn exonerated(case: &AccountView, court: &[u8; 32]) -> Result<bool, ProgramError> {
    if !case.owned_by(&Address::new_from_array(*court)) {
        return Ok(false);
    }
    let v = case.try_borrow()?;
    Ok(v.len() == DISPUTE58_STATE_LEN
        && v[..8] == DISPUTE58_MAGIC
        && v[d58_off::STATUS] == Dispute58Status::ExonerateWorker as u8)
}

/// Returns `true` if the `Dispute58` court state MUST block `release_bond_dispute`
/// even when `now >= record.deadline_slot`:
/// - `SlashWorker`: worker is already convicted and must be slashed, never released.
/// - Any worker turn (`WaitingWorkerY | WaitingWorkerCoarse | WaitingWorkerFine`): a guilty
///   worker must never evade slashing by stalling past `record.deadline_slot` on their own turn.
/// - Any challenger turn while `now <= dispute58.deadline_slot`: challenger is still within
///   their legal interactive court turn (cannot be cut off mid-dispute).
fn dispute58_blocks_release(
    case: &AccountView,
    court: &[u8; 32],
    now_slot: u64,
) -> Result<bool, ProgramError> {
    if !case.owned_by(&Address::new_from_array(*court)) {
        return Ok(false);
    }
    let v = case.try_borrow()?;
    if v.len() != DISPUTE58_STATE_LEN || v[..8] != DISPUTE58_MAGIC {
        return Ok(false);
    }
    let status = v[d58_off::STATUS];
    if status == Dispute58Status::ExonerateWorker as u8 {
        return Ok(false);
    }
    if status == Dispute58Status::SlashWorker as u8
        || status == Dispute58Status::WaitingWorkerY as u8
        || status == Dispute58Status::WaitingWorkerCoarse as u8
        || status == Dispute58Status::WaitingWorkerFine as u8
    {
        return Ok(true);
    }
    let turn_deadline = u64::from_le_bytes(
        v[d58_off::DEADLINE_SLOT..d58_off::DEADLINE_SLOT + 8]
            .try_into()
            .unwrap(),
    );
    Ok(now_slot <= turn_deadline)
}

/// What both slashing paths establish about a receipt before judging it: who signed it, that
/// it is still disputable, and which registered matrix it answers for.
pub(crate) struct AdmittedReceipt {
    pub receipt: StreamReceipt,
    pub receipt_digest: [u8; 32],
    /// Root of the disputed matrix's `W` column tree.
    pub w_matrix_root: [u8; 32],
    /// Root of its `H'_W` column tree (all-zero when the dispute carries none).
    pub h_matrix_root: [u8; 32],
    pub dim_k: u32,
    pub dim_n: u32,
    pub case_a_len: u32,
}

/// The gate of `OPEN_BOND_DISPUTE` and `INSTANT_SCAN_COLUMN_SLASH`. A v1 receipt carries worker and
/// client `Ed25519` signatures in the preceding precompile; a v2 receipt carries only the client
/// signature there and instead checks its `Ed448` / `ML-DSA-44` binding against `node_identity`.
/// The accepted `ML-DSA-44` job over the same receipt digest is consumed by both callers.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn admit_receipt(
    program: &Address,
    cfg: &ProtocolConfig,
    bond: &OperatorBond,
    model: &ModelRecord,
    args: &OpenBondDisputeArgsRef,
    challenger: &[u8; 32],
    instructions_sysvar: &AccountView,
    node_identity: Option<&AccountView>,
    now: u64,
) -> Result<AdmittedReceipt, ProgramError> {
    // An operator that disputes its own receipt would take the finder share of its own slash
    // and spend the receipt's slash-once marker before the client it wronged can.
    if challenger == &bond.operator {
        return Err(err(DreggError::OffenderCannotSelfChallenge));
    }
    if args.client_pubkey == [0u8; 32] || args.client_pubkey == bond.operator {
        return Err(err(DreggError::Unauthorized));
    }
    let Ok((active_rows, _bsgs_shift)) = decode_packed_m_rows(args.m_rows) else {
        return Err(err(DreggError::StreamDisputeInvalid));
    };
    if active_rows == 0
        || (active_rows as usize) > MAX_STREAM_ROWS
        || args.query_root == [0u8; 32]
        || args.y_root == [0u8; 32]
        || args.b_star_root == [0u8; 32]
        || args.y_root == args.b_star_root
        || model.w_mat_root == [0u8; 32]
        || model.dim_r != 128
        || model.num_layers == 0
        || model.num_layers > MAX_MANIFEST_MATRICES
    {
        return Err(err(DreggError::StreamDisputeInvalid));
    }

    let receipt = args.into_receipt(bond.operator, model.model_id);
    let deployment = args.cluster_genesis.map(|genesis| {
        DeploymentDomain::new(*program.as_array(), genesis)
    });
    let receipt_digest = match &deployment {
        Some(domain) => args.receipt_digest_in(bond.operator, model.model_id, sha, domain),
        None => args.receipt_digest(bond.operator, model.model_id, sha),
    };
    if let Some(binding) = args.worker_binding {
        let identity_account = node_identity.ok_or(err(DreggError::NodeIdentityInvalid))?;
        let identity = load_node_id(identity_account, program)?;
        // The binding names one of the operator's key sets: the current one, or the one its last
        // rotation replaced while that set's slashing window is open.
        if identity.verified != 1
            || identity.operator != bond.operator
            || binding.mldsa44_pk_hash == [0u8; 32]
            || identity
                .slashable_keys_at(now, |k| {
                    k.ed448_pk == binding.ed448_pk && k.mldsa44_pk_hash == binding.mldsa44_pk_hash
                })
                .is_none()
        {
            return Err(err(DreggError::NodeIdentityInvalid));
        }
        match &deployment {
            Some(domain) => require_signed(
                program,
                instructions_sysvar,
                &[(&args.client_pubkey, &args.qauth_message_in(domain))],
            )?,
            None => require_signed(
                program,
                instructions_sysvar,
                &[(&args.client_pubkey, &args.qauth_message())],
            )?,
        }
    } else {
        if node_identity.is_some() {
            return Err(err(DreggError::InvalidInstruction));
        }
        match &deployment {
            Some(domain) => {
                let attest_msg = stream_attest_message_in(domain, &receipt_digest);
                let qauth_msg = args.qauth_message_in(domain);
                require_signed(
                    program,
                    instructions_sysvar,
                    &[
                        (&bond.operator, &attest_msg),
                        (&args.client_pubkey, &qauth_msg),
                    ],
                )?;
            }
            None => {
                let attest_msg = stream_attest_message(&receipt_digest);
                let qauth_msg = args.qauth_message();
                require_signed(
                    program,
                    instructions_sysvar,
                    &[
                        (&bond.operator, &attest_msg),
                        (&args.client_pubkey, &qauth_msg),
                    ],
                )?;
            }
        }
    }

    if receipt.issued_slot < args.min_slot
        || receipt.issued_slot > now.saturating_add(MAX_RECEIPT_FUTURE_SKEW_SLOTS)
        || now > receipt.issued_slot.saturating_add(cfg.challenge_window_slots)
    {
        return Err(err(DreggError::ReceiptExpiredOrSkewed));
    }

    let (w_matrix_root, h_matrix_root, dim_k, dim_n, case_a_len) = if model.num_layers == 1 {
        if args.matrix_idx != 0
            || args.manifest.is_some()
            || args.h_manifest.is_some()
            || !dispute58_width(model.dim_k)
            || model.dim_n == 0
            || model.dim_n % (TILE as u32) != 0
            || (model.dim_n as usize) > COL_DISPUTE_MAX_N
        {
            return Err(err(DreggError::StreamDisputeInvalid));
        }
        if model.h_mat_root != [0u8; 32] && receipt.ksk_root == [0u8; 32] {
            return Err(err(DreggError::StreamDisputeInvalid));
        }
        (
            model.w_mat_root,
            model.h_mat_root,
            model.dim_k,
            model.dim_n,
            model.case_a_len,
        )
    } else {
        let Some(mp) = args.manifest else {
            return Err(err(DreggError::StreamDisputeInvalid));
        };
        if mp.entry.matrix_idx != args.matrix_idx
            || !dispute58_width(mp.entry.dim_k)
            || mp.entry.dim_n == 0
            || mp.entry.dim_n % (TILE as u32) != 0
            || (mp.entry.dim_n as usize) > COL_DISPUTE_MAX_N
            || mp.entry.matrix_ptq1_root == [0; 32]
            || manifest_root_from_path_bytes(sha, model.num_layers, &mp.entry, mp.path_bytes)
                != Some(model.w_mat_root)
        {
            return Err(err(DreggError::StreamDisputeInvalid));
        }
        let (h_root, ca_len) = if let Some(hmp) = args.h_manifest {
            if model.h_mat_root == [0; 32]
                || receipt.ksk_root == [0; 32]
                || hmp.entry.matrix_idx != args.matrix_idx
                || hmp.entry.dim_k != mp.entry.dim_k
                || hmp.entry.dim_n != mp.entry.dim_n
                || hmp.entry.matrix_ptq1_root == [0; 32]
                || manifest_root_from_path_bytes(sha, model.num_layers, &hmp.entry, hmp.path_bytes)
                    != Some(model.h_mat_root)
            {
                return Err(err(DreggError::StreamDisputeInvalid));
            }
            (hmp.entry.matrix_ptq1_root, model.case_a_len)
        } else {
            ([0u8; 32], 0u32)
        };
        (
            mp.entry.matrix_ptq1_root,
            h_root,
            mp.entry.dim_k,
            mp.entry.dim_n,
            ca_len,
        )
    };

    Ok(AdmittedReceipt {
        receipt,
        receipt_digest,
        w_matrix_root,
        h_matrix_root,
        dim_k,
        dim_n,
        case_a_len,
    })
}

/// The key the finder share of a slash of a receipt billed to `tab` is paid to, from the slash
/// instruction's `body`: the payer a [`TabPayerProof`] opens `tab` to, or `None` (the treasury
/// takes the whole slash) for an empty body. A nonzero `tab` takes an empty body only once
/// `payer_priority_over`.
pub(crate) fn tab_finder(
    program: &Address,
    tab: &[u8; 32],
    body: &[u8],
    payer_priority_over: bool,
) -> Result<Option<[u8; 32]>, ProgramError> {
    if body.is_empty() {
        if tab != &[0u8; 32] && !payer_priority_over {
            return Err(err(DreggError::ChallengeWindowActive));
        }
        return Ok(None);
    }
    let proof = TabPayerProof::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    let opens = proof.derives(tab, |seeds| {
        Address::create_program_address(seeds, program)
            .ok()
            .map(|address| *address.as_array())
    });
    if !opens {
        return Err(err(DreggError::InvalidPda));
    }
    Ok(Some(*proof.payer()))
}

/// Create the permanent `[SEED_OPSLASH, worker, receipt_digest]` marker, so a receipt is slashed
/// at most once across every slashing path.
pub(crate) fn mark_receipt_slashed(
    program: &Address,
    payer: &AccountView,
    opslash: &mut AccountView,
    worker: &[u8; 32],
    receipt_digest: &[u8; 32],
) -> ProgramResult {
    let bump = verify_pda(opslash.address(), &[SEED_OPSLASH, worker, receipt_digest], program)?;
    if opslash.data_len() != 0 || !opslash.owned_by(&pinocchio_system::ID) {
        return Err(err(DreggError::ReceiptAlreadySlashed));
    }
    let bump_s = [bump];
    create_pda_account(
        payer,
        opslash,
        16,
        program,
        &[
            Seed::from(SEED_OPSLASH),
            Seed::from(&worker[..]),
            Seed::from(&receipt_digest[..]),
            Seed::from(&bump_s),
        ],
    )?;
    let mut marker = writable_data(opslash)?;
    marker[..8].copy_from_slice(&OPSLASH_DISC);
    marker[8] = 1;
    marker[9..16].fill(0);
    Ok(())
}

/// Accounts (`10` for v1, `11` for v2):
/// `0: challenger(signer, w) | 1: config(ro) | 2: operator_bond(w) | 3: model_record(ro) |`
/// `4: bondcase_pda(w) | 5: dispute58_pda(w) | 6: system_program(ro) | 7: court_program(ro) | 8: instructions_sysvar(ro) |`
/// `9: mldsa_job_pda(w) | 10: operator_node_identity(ro, v2 only)`.
#[inline(never)]
pub(crate) fn open_bond_dispute(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if (accounts.len() != 10 && accounts.len() != 11) || !accounts[0].is_signer() {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let cfg = load_config(&accounts[1], program)?;
    let mut bond = crate::processor::load_bond(&accounts[2], program)?;
    let model = load_model(&accounts[3], program)?;
    if cfg.col_dispute_program_id != *accounts[7].address().as_array() || !accounts[7].executable()
    {
        return Err(ProgramError::IncorrectProgramId);
    }

    let args = match OpenBondDisputeArgsRef::decode_in(body) {
        Some((args, _)) => args,
        None => OpenBondDisputeArgsRef::decode(body).ok_or(err(DreggError::InvalidInstruction))?,
    };
    let node_identity = match (args.worker_binding, accounts.len()) {
        (Some(_), 11) => Some(&accounts[10]),
        (None, 10) => None,
        _ => return Err(err(DreggError::InvalidInstruction)),
    };
    let now = Clock::get()?.slot;
    let AdmittedReceipt {
        receipt,
        receipt_digest,
        w_matrix_root,
        h_matrix_root,
        dim_k,
        dim_n,
        case_a_len: cpi_case_a_len,
    } = admit_receipt(
        program,
        &cfg,
        &bond,
        &model,
        &args,
        accounts[0].address().as_array(),
        &accounts[8],
        node_identity,
        now,
    )?;

    let d58_key = *accounts[5].address().as_array();
    let bump = verify_pda(accounts[4].address(), &[SEED_BONDCASE, &d58_key], program)?;
    let bump_s = [bump];
    let record_seeds = [
        Seed::from(SEED_BONDCASE),
        Seed::from(&d58_key[..]),
        Seed::from(&bump_s),
    ];
    create_pda_account(
        &accounts[0],
        &accounts[4],
        BondDisputeRecord::LEN,
        program,
        &record_seeds,
    )?;

    let deadline_slot = now.saturating_add(COURT_WINDOW_SLOTS);
    let rec = BondDisputeRecord {
        worker: bond.operator,
        challenger: *accounts[0].address().as_array(),
        dispute58_pda: d58_key,
        receipt_digest,
        tab: receipt.tab,
        issued_slot: receipt.issued_slot,
        deadline_slot,
        bump,
    };
    {
        // Pack `DRGBDC01` BEFORE invoking `OPEN_FROM_PROGRAM` so the court's PDA gate verifies it!
        rec.pack(&mut writable_data(&mut accounts[4])?)
            .ok_or(err(DreggError::InvalidAccountData))?;
    }

    Dispute58OpenCpi {
        scale_mode: model.scale_mode,
        scale_shift_s: model.scale_shift_s,
        receipt_digest: &receipt_digest,
        worker: &bond.operator,
        w_mat_root: &w_matrix_root,
        h_mat_root: &h_matrix_root,
        receipt: &receipt,
        dim_k,
        dim_n,
        case_a_len: cpi_case_a_len,
        b_star_opening: args.b_star_opening,
    }
    .invoke(
        &accounts[7],
        [&accounts[0], &accounts[5], &accounts[4], &accounts[6]],
        Signer::from(&record_seeds),
    )?;

    // The court escrowed the base bond during OPEN_FROM_PROGRAM. Top up that SAME PDA to the
    // active-dispute escalator, so settlement/refund/forfeiture remains one atomic lamport path.
    // The receipt's own (QAUTH-verified) client always pays the base bond, and the escalation
    // is capped, so cases the operator opens on itself cannot price its victims out (GLM-PE-A-1).
    let required_bond = challenger_bond_for(bond.active_disputes, accounts[0].address().as_array(), &args.client_pubkey)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    let escalation = required_bond
        .checked_sub(CHALLENGER_BOND_LAMPORTS)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    if escalation > 0 {
        Transfer {
            from: &accounts[0],
            to: &accounts[5],
            lamports: escalation,
        }
        .invoke()?;
    }

    bond.active_disputes = bond
        .active_disputes
        .checked_add(1)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    bond.withdraw_locked_until_slot = bond.withdraw_locked_until_slot.max(deadline_slot);
    if bond.unbonding_amount > 0 && receipt.issued_slot > bond.unbond_requested_slot {
        let extended = receipt
            .issued_slot
            .checked_add(cfg.unbond_slots)
            .ok_or(err(DreggError::ArithmeticOverflow))?;
        if extended > bond.unbond_ready_slot {
            bond.unbond_ready_slot = extended;
        }
    }
    store_bond(&mut accounts[2], &bond)?;

    let (challenger, rest) = accounts.split_at_mut(1);
    let pk_hash = crate::pq_receipt::consume_accepted(
        program,
        &mut rest[8],
        &mut challenger[0],
        &bond.operator,
        dreggference_wire::pq_receipt::MldsaJobKind::StreamReceipt,
        &receipt_digest,
        args.cluster_genesis,
    )?;
    require_binding_pin(args.worker_binding.as_ref(), &pk_hash)
}

/// A v2 receipt's `ML-DSA-44` job must have verified under the key its binding names. Both of the
/// operator's live pins pass a job's first step, so without this a receipt bound to one key set
/// could be convicted by an attestation under the other.
pub(crate) fn require_binding_pin(
    binding: Option<&WorkerReceiptBinding>,
    job_pk_hash: &[u8; 32],
) -> ProgramResult {
    match binding {
        Some(b) if &b.mldsa44_pk_hash != job_pk_hash => Err(err(DreggError::MldsaKeyNotPinned)),
        _ => Ok(()),
    }
}

/// Accounts (`13`):
/// `0: payer(signer, w) | 1: config(ro) | 2: bondcase_pda(w) | 3: operator_bond(w) |`
/// `4: operator_vault(w) | 5: finder_dregg(w) | 6: treasury_dregg(w) | 7: dregg_mint(ro) |`
/// `8: token_2022_program(ro) | 9: dispute58_pda(ro) | 10: opslash_pda(w) |`
/// `11: system_program(ro) | 12: challenger_wallet(w)`.
///
/// The body is a [`TabPayerProof`] of the disputed receipt's `tab`, whose payer owns
/// `finder_dregg`, or empty ([`tab_finder`]): the challenger that opened the case gets its court
/// bond and rent back and no part of the slash.
#[inline(never)]
pub(crate) fn settle_bond_slash(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 13 || !accounts[0].is_signer() {
        return Err(err(DreggError::InvalidInstruction));
    }
    let cfg = load_config(&accounts[1], program)?;
    if !is_token_2022_program(accounts[8].address()) {
        return Err(ProgramError::IncorrectProgramId);
    }
    let record = load_bond_record(&accounts[2], program)?;
    let finder = tab_finder(
        program,
        &record.tab,
        body,
        Clock::get()?.slot > record.deadline_slot,
    )?;
    if record.dispute58_pda != *accounts[9].address().as_array()
        || record.challenger != *accounts[12].address().as_array()
        || !proven(&accounts[9], &cfg.col_dispute_program_id)?
    {
        return Err(err(DreggError::TileDisputeFailed));
    }
    {
        let v = accounts[9].try_borrow()?;
        if v[d58_off::SOURCE_RECORD..d58_off::SOURCE_RECORD + 32]
            != *accounts[2].address().as_array()
            || v[d58_off::WORKER..d58_off::WORKER + 32] != record.worker
            || v[d58_off::RECEIPT_DIGEST..d58_off::RECEIPT_DIGEST + 32] != record.receipt_digest
        {
            return Err(err(DreggError::TileDisputeFailed));
        }
    }

    {
        let (head, tail) = accounts.split_at_mut(10);
        mark_receipt_slashed(program, &head[0], &mut tail[0], &record.worker, &record.receipt_digest)?;
    }

    release_bond_dispute_count(&mut accounts[3], program, &record.worker)?;
    slash_operator_bond_indexed(
        program,
        accounts,
        finder.as_ref(),
        1,
        3,
        4,
        5,
        6,
        7,
        8,
        &record.worker,
    )?;
    let (head, tail) = accounts.split_at_mut(12);
    close_pda_account(&mut head[2], &mut tail[0])
}

/// Accounts (`6`):
/// `0: config(ro) | 1: bondcase_pda(w) | 2: dispute58_pda(ro) | 3: operator_bond(w) |`
/// `4: challenger_wallet(w) | 5: opslash_pda(ro)`.
#[inline(never)]
pub(crate) fn release_bond_dispute(
    program: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if !body.is_empty() || accounts.len() != 6 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let cfg = load_config(&accounts[0], program)?;
    let record = load_bond_record(&accounts[1], program)?;
    if record.dispute58_pda != *accounts[2].address().as_array()
        || record.challenger != *accounts[4].address().as_array()
    {
        return Err(err(DreggError::Unauthorized));
    }
    verify_pda(
        accounts[5].address(),
        &[SEED_OPSLASH, &record.worker, &record.receipt_digest],
        program,
    )?;
    let already_slashed = accounts[5].owned_by(program);
    if !already_slashed {
        let is_exon = exonerated(&accounts[2], &cfg.col_dispute_program_id)?;
        let now = Clock::get()?.slot;
        if !is_exon
            && (now < record.deadline_slot
                || dispute58_blocks_release(&accounts[2], &cfg.col_dispute_program_id, now)?)
        {
            return Err(err(DreggError::ChallengeWindowActive));
        }
    }
    release_bond_dispute_count(&mut accounts[3], program, &record.worker)?;
    let (head, tail) = accounts.split_at_mut(4);
    close_pda_account(&mut head[1], &mut tail[0])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cpi_payload_carries_distinct_query_ksk_y_and_b_star_roots() {
        let receipt = StreamReceipt {
            tab: [0xC1; 32],
            worker: [0x11; 32],
            model_id: 7,
            matrix_idx: 2,
            m_rows: 4,
            seq: 11,
            issued_slot: 500,
            query_root: [0x21; 32],
            ksk_root: [0x31; 32],
            y_root: [0x41; 32],
            b_star_root: [0x51; 32],
            fee: 1_000,
        };
        let digest = [0x99; 32];
        let w_root = [0xAA; 32];
        let h_root = [0xBB; 32];
        let mut buf = [0u8; 400];
        let path = [0xCC; 64];
        let len = Dispute58OpenCpi {
            scale_mode: 0,
            scale_shift_s: 0,
            receipt_digest: &digest,
            worker: &receipt.worker,
            w_mat_root: &w_root,
            h_mat_root: &h_root,
            receipt: &receipt,
            dim_k: 5120,
            dim_n: 128,
            case_a_len: 16_384,
            b_star_opening: Some((3, 17, 42_000, &path)),
        }
        .pack(&mut buf)
        .unwrap();
        assert_eq!(len, 292 + 64);
        assert_eq!(buf[0], d58_op::OPEN_FROM_PROGRAM);
        assert_eq!(buf[1], 1);
        assert_eq!(&buf[4..36], &digest);
        assert_eq!(&buf[36..68], &receipt.worker);
        assert_eq!(&buf[68..100], &w_root);
        assert_eq!(&buf[100..132], &h_root);
        assert_eq!(&buf[132..164], &receipt.query_root);
        assert_eq!(&buf[164..196], &receipt.ksk_root);
        assert_eq!(&buf[196..228], &receipt.y_root);
        assert_eq!(&buf[228..260], &receipt.b_star_root);
        assert_ne!(&buf[196..228], &buf[228..260]);
        assert_ne!(&buf[164..196], &[0u8; 32]);
        assert_eq!(u32::from_le_bytes(buf[276..280].try_into().unwrap()), 3);
        assert_eq!(u32::from_le_bytes(buf[280..284].try_into().unwrap()), 17);
        assert_eq!(u64::from_le_bytes(buf[284..292].try_into().unwrap()), 42_000);
        assert_eq!(&buf[292..356], &[0xCC; 64]);
        // The deepest `b_star` path the court accepts (`d_b = 28`) fills the buffer exactly.
        let deep = [0xDD; 28 * 32];
        let mut max_buf = [0u8; Dispute58OpenCpi::MAX_LEN];
        let deep_cpi = Dispute58OpenCpi {
            scale_mode: 0,
            scale_shift_s: 0,
            receipt_digest: &digest,
            worker: &receipt.worker,
            w_mat_root: &w_root,
            h_mat_root: &h_root,
            receipt: &receipt,
            dim_k: 5120,
            dim_n: 128,
            case_a_len: 0,
            b_star_opening: Some((0, 0, 1, &deep)),
        };
        assert_eq!(deep_cpi.pack(&mut max_buf), Some(Dispute58OpenCpi::MAX_LEN));
    }
}
