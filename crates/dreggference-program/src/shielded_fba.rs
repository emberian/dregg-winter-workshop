// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `$DREGG`-bonded Post-Committee Shielded Dark FBA (`DRGFBA02`, instructions `38..=42`).
//!
//! Upgrades Dark FBA from a 3-custodian (`2/3` read collusion) plaintext-book path to a
//! dishonest-majority `N_c`-of-`N_c` SPDZ committee (`N_c = 7` `Everyday80` default,
//! `N_c = 11` `Standard128` reference) settled via 1-tx BLS12-381 `LegoGroth16` (`FBA2`)
//! with Ferreira identifiable abort (individual non-broadcaster slashing; zero honest-custodian
//! grief-slashing).

use dreggference_wire::protocol::{DreggError, SLOT_HASHES_ID};
use dreggference_wire::shielded_fba::{
    compute_shielded_fba_fee_split, select_committee_n, FreezeShieldedFbaArgs,
    ShieldedFbaBatchRecord, ShieldedFbaStatus, ShieldedFbaTier, SEED_SHIELDED_FBA,
    SFBA_OFF_ADMISSION_ROOT, SFBA_OFF_A_AT_DUAL, SFBA_OFF_BOND_PROGRAM, SFBA_OFF_B_AT_DUAL,
    SFBA_OFF_C_BOOK, SFBA_OFF_DUAL, SFBA_OFF_MAGIC, SFBA_OFF_NUM_ORDERS, SFBA_OFF_PRICE,
    SFBA_OFF_REQUIRE_BONDED, SFBA_OFF_SETTLED, SFBA_OFF_SOURCE_RECORD, SFBA_OFF_VK,
    SFBA_OFF_VOLUME, SHIELDED_FBA_BONDED_STATE_SIZE, SHIELDED_FBA_MAGIC,
};
use pinocchio::{
    cpi::{Seed, Signer},
    error::ProgramError,
    instruction::{InstructionAccount, InstructionView},
    sysvars::{clock::Clock, Sysvar},
    AccountView, Address, ProgramResult,
};
use pinocchio_system::instructions::Transfer;

use crate::cpi::{
    create_pda_account, err, transfer_pda_lamports_indexed, verify_pda, writable_data,
};
use crate::processor::{
    committee_bond, load_config, load_registry, release_challenge, require_program_owned,
    slash_operator_bond_indexed, store_bond,
};

fn load_shielded_record(
    account: &AccountView,
    program_id: &Address,
) -> Result<ShieldedFbaBatchRecord, ProgramError> {
    require_program_owned(account, program_id)?;
    let rec = ShieldedFbaBatchRecord::unpack(&account.try_borrow()?)
        .ok_or(err(DreggError::InvalidAccountData))?;
    let bump = verify_pda(account.address(), &[SEED_SHIELDED_FBA, &rec.batch], program_id)?;
    if bump != rec.bump {
        return Err(err(DreggError::InvalidPda));
    }
    Ok(rec)
}

fn store_shielded_record(
    account: &mut AccountView,
    rec: &ShieldedFbaBatchRecord,
) -> ProgramResult {
    rec.pack(&mut writable_data(account)?)
        .ok_or(err(DreggError::InvalidAccountData))
}

/// Opcode 38 (`FREEZE_SHIELDED_FBA_BATCH`):
/// Select `N_c` (`7` for `Everyday80`, `11` for `Standard128`) active `$DREGG`-bonded custodians
/// from `OperatorRegistry`, create `DRGFBA02`, escrow `clearing_fee`, and CPI into
/// `dreggference-darkfba` opcode 8 (bonded) to freeze the `198 B` `FBA2` batch (`0 B` plaintext
/// orders on Solana!).
///
/// Accounts:
/// 0. `creator` (writable, signer)
/// 1. `config` (readonly)
/// 2. `registry` (readonly)
/// 3. `fba_batch` (writable, signer, `198 B` owned by `darkfba_prog`)
/// 4. `fba_record` (writable PDA `["shielded_fba", fba_batch]`)
/// 5. `vk_account` (readonly `FBVK` owned by `darkfba_prog`)
/// 6. `darkfba_prog` (executable, pinned in `cfg.darkfba_program_id`)
/// 7. `slot_hashes` (readonly sysvar)
/// 8. `system_program` (readonly)
#[inline(never)]
pub fn freeze(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let [creator, cfg_acc, reg_acc, fba_batch, fba_record, vk_acc, darkfba_prog, hashes, _system] =
        accounts
    else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let args =
        FreezeShieldedFbaArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    let tier = ShieldedFbaTier::from_u8(args.tier).ok_or(err(DreggError::InvalidInstruction))?;
    let n_c = args.committee_size as usize;
    if n_c != tier.expected_committee_size()
        || args.num_orders == 0
        || args.clearing_fee == 0
        || !creator.is_signer()
        || !creator.is_writable()
        || !fba_batch.is_signer()
        || !fba_batch.is_writable()
        || !darkfba_prog.executable()
        || fba_record.data_len() != 0
        || hashes.address().as_array() != &SLOT_HASHES_ID
    {
        return Err(err(DreggError::InvalidInstruction));
    }

    let cfg = load_config(cfg_acc, program_id)?;
    if cfg.darkfba_program_id == [0; 32]
        || darkfba_prog.address().as_array() != &cfg.darkfba_program_id
        || !fba_batch.owned_by(darkfba_prog.address())
        || !vk_acc.owned_by(darkfba_prog.address())
        || fba_batch.data_len() != SHIELDED_FBA_BONDED_STATE_SIZE
    {
        return Err(err(DreggError::FbaSettlementInvalid));
    }

    let reg = load_registry(reg_acc, program_id)?;
    if (reg.count as usize) < n_c {
        return Err(err(DreggError::InsufficientOperators));
    }

    let clock = Clock::get()?;
    if args.beacon_slot > clock.slot || clock.slot.saturating_sub(args.beacon_slot) > 64 {
        return Err(err(DreggError::InvalidJobStatus));
    }
    let min_deadline = clock
        .slot
        .checked_add(cfg.erasure_window_slots)
        .ok_or(err(DreggError::ArithmeticOverflow))?;
    let max_deadline = clock
        .slot
        .saturating_add(cfg.erasure_window_slots.saturating_mul(4));
    if args.deadline_slot < min_deadline || args.deadline_slot > max_deadline {
        return Err(err(DreggError::InvalidInstruction));
    }
    let beacon_hash: [u8; 32] = {
        let data = hashes.try_borrow()?;
        let count = u64::from_le_bytes(
            data.get(..8)
                .ok_or(ProgramError::InvalidAccountData)?
                .try_into()
                .unwrap(),
        );
        let entries = data.get(8..).ok_or(ProgramError::InvalidAccountData)?;
        if count > 512 || count as usize > entries.len() / 40 {
            return Err(ProgramError::InvalidAccountData);
        }
        let history = &entries[..count as usize * 40];
        let row = history
            .chunks_exact(40)
            .find(|r| u64::from_le_bytes(r[..8].try_into().unwrap()) == args.beacon_slot)
            .ok_or(err(DreggError::InvalidJobStatus))?;
        row[8..40].try_into().unwrap()
    };

    let batch_pk = *fba_batch.address().as_array();
    let batch_seed = u64::from_le_bytes(batch_pk[..8].try_into().unwrap());
    let committee = select_committee_n(
        program_id.as_array(),
        reg.active_slice(),
        &reg.weights[..reg.count as usize],
        &beacon_hash,
        batch_seed,
        n_c,
    )
    .ok_or(err(DreggError::InsufficientOperators))?;

    let rec_bump = verify_pda(
        fba_record.address(),
        &[SEED_SHIELDED_FBA, &batch_pk],
        program_id,
    )?;
    let bump_s = [rec_bump];
    let rec_seeds = [
        Seed::from(SEED_SHIELDED_FBA),
        Seed::from(&batch_pk[..]),
        Seed::from(&bump_s),
    ];
    create_pda_account(
        creator,
        fba_record,
        ShieldedFbaBatchRecord::LEN,
        program_id,
        &rec_seeds,
    )?;
    Transfer {
        from: creator,
        to: fba_record,
        lamports: args.clearing_fee,
    }
    .invoke()?;

    let rec = ShieldedFbaBatchRecord {
        batch: batch_pk,
        creator: *creator.address().as_array(),
        vk_account: *vk_acc.address().as_array(),
        c_book: args.c_book,
        admission_root: args.admission_root,
        num_orders: args.num_orders,
        tier: args.tier,
        committee_size: args.committee_size,
        status: ShieldedFbaStatus::PendingConsent as u8,
        bump: rec_bump,
        consent_mask: 0,
        abort_commit_mask: 0,
        slashed_mask: 0,
        clearing_fee: args.clearing_fee,
        freeze_slot: clock.slot,
        deadline_slot: args.deadline_slot,
        price: 0,
        dual: 0,
        volume: 0,
        b_at_dual: 0,
        a_at_dual: 0,
        committee,
        abort_commits: [[0u8; 32]; 11],
    };
    store_shielded_record(fba_record, &rec)?;

    // PDA-signed CPI into `dreggference-darkfba` opcode 8 (bonded) to freeze `FBA2` (`198 B`).
    let mut cpi_data = [0u8; 115];
    cpi_data[0] = 8;
    cpi_data[1..3].copy_from_slice(&args.num_orders.to_le_bytes());
    cpi_data[3..51].copy_from_slice(&args.c_book);
    cpi_data[51..83].copy_from_slice(&args.admission_root);
    cpi_data[83..115].copy_from_slice(program_id.as_ref());
    let metas = [
        InstructionAccount::writable_signer(fba_batch.address()),
        InstructionAccount::readonly(vk_acc.address()),
        InstructionAccount::readonly_signer(fba_record.address()),
    ];
    let ix = InstructionView {
        program_id: darkfba_prog.address(),
        accounts: &metas,
        data: &cpi_data,
    };
    pinocchio::cpi::invoke_signed(
        &ix,
        &[&*fba_batch, &*vk_acc, &*fba_record],
        &[Signer::from(&rec_seeds)],
    )
}

/// Opcode 39 (`CONSENT_SHIELDED_FBA_BATCH`):
/// One or more selected custodians sign to lock their `$DREGG` `OperatorBond` for this batch.
/// Transitions `PendingConsent -> Frozen` atomically once all `N_c` custodians have consented.
///
/// Accounts: `[cfg, fba_record (w), (custodian_k (s), operator_bond_k (w))...]`
#[inline(never)]
pub fn consent(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if !body.is_empty() || accounts.len() < 4 || !(accounts.len() - 2).is_multiple_of(2) {
        return Err(err(DreggError::InvalidInstruction));
    }
    let (head, pairs) = accounts.split_at_mut(2);
    let cfg = load_config(&head[0], program_id)?;
    let mut rec = load_shielded_record(&head[1], program_id)?;
    if rec.status != ShieldedFbaStatus::PendingConsent as u8 {
        return Err(err(DreggError::InvalidJobStatus));
    }
    if Clock::get()?.slot >= rec.deadline_slot {
        return Err(err(DreggError::ChallengeWindowExpired));
    }
    let n_c = rec.committee_size as usize;

    for pair in pairs.chunks_exact_mut(2) {
        let [cust, bond_acc] = pair else {
            return Err(err(DreggError::InvalidInstruction));
        };
        if !cust.is_signer() {
            return Err(ProgramError::MissingRequiredSignature);
        }
        let pk = *cust.address().as_array();
        let idx = (0..n_c)
            .find(|&i| rec.committee[i] == pk)
            .ok_or(err(DreggError::Unauthorized))?;
        let bit = 1u16 << idx;
        if rec.consent_mask & bit != 0 {
            return Err(err(DreggError::InvalidJobStatus));
        }
        let mut bond = committee_bond(bond_acc, program_id, &pk)?;
        if bond.active == 0 || bond.bonded_amount < cfg.min_operator_bond {
            return Err(err(DreggError::OperatorNotActive));
        }
        bond.active_challenges = bond
            .active_challenges
            .checked_add(1)
            .ok_or(err(DreggError::ArithmeticOverflow))?;
        bond.withdraw_locked_until_slot = bond.withdraw_locked_until_slot.max(rec.deadline_slot);
        store_bond(bond_acc, &bond)?;
        rec.consent_mask |= bit;
    }

    if rec.consent_mask == rec.full_quorum_mask() {
        rec.status = ShieldedFbaStatus::Frozen as u8;
    }
    store_shielded_record(&mut head[1], &rec)
}

/// Opcode 40 (`SETTLE_SHIELDED_FBA_BATCH`):
/// Settle a `DRGFBA02` batch once `dreggference-darkfba` opcode 7 verified the BLS12-381
/// `LegoGroth16` proof and marked `FBA2.settled == 1`. Releases all `N_c` bond locks and
/// distributes the escrowed `clearing_fee` (`85% / N_c` per custodian + `15%` treasury).
///
/// Accounts: `[cfg, fba_record (w), fba_batch, treasury (w), bond_0..bond_{N_c-1} (w), cust_0..cust_{N_c-1} (w)]`
#[inline(never)]
pub fn settle(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if !body.is_empty() || accounts.len() < 4 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let cfg = load_config(&accounts[0], program_id)?;
    let mut rec = load_shielded_record(&accounts[1], program_id)?;
    let n_c = rec.committee_size as usize;
    if accounts.len() != 4 + 2 * n_c {
        return Err(err(DreggError::InvalidInstruction));
    }
    if rec.status != ShieldedFbaStatus::Frozen as u8
        || cfg.darkfba_program_id == [0; 32]
        || accounts[2].address().as_array() != &rec.batch
        || !accounts[2].owned_by(&Address::new_from_array(cfg.darkfba_program_id))
    {
        return Err(err(DreggError::FbaSettlementInvalid));
    }

    let (price, dual, volume, b_at_dual, a_at_dual) = {
        let fba = accounts[2].try_borrow()?;
        if fba.len() != SHIELDED_FBA_BONDED_STATE_SIZE
            || fba[SFBA_OFF_MAGIC..SFBA_OFF_MAGIC + 4] != SHIELDED_FBA_MAGIC
            || fba[SFBA_OFF_NUM_ORDERS..SFBA_OFF_NUM_ORDERS + 2] != rec.num_orders.to_le_bytes()
            || fba[SFBA_OFF_C_BOOK..SFBA_OFF_C_BOOK + 48] != rec.c_book
            || fba[SFBA_OFF_ADMISSION_ROOT..SFBA_OFF_ADMISSION_ROOT + 32] != rec.admission_root
            || fba[SFBA_OFF_VK..SFBA_OFF_VK + 32] != rec.vk_account
            || fba[SFBA_OFF_SETTLED] != 1
            || fba[SFBA_OFF_REQUIRE_BONDED] != 1
            || fba[SFBA_OFF_BOND_PROGRAM..SFBA_OFF_BOND_PROGRAM + 32] != *program_id.as_ref()
            || fba[SFBA_OFF_SOURCE_RECORD..SFBA_OFF_SOURCE_RECORD + 32]
                != *accounts[1].address().as_ref()
        {
            return Err(err(DreggError::FbaSettlementInvalid));
        }
        (
            fba[SFBA_OFF_PRICE],
            fba[SFBA_OFF_DUAL],
            u32::from_le_bytes(fba[SFBA_OFF_VOLUME..SFBA_OFF_VOLUME + 4].try_into().unwrap()),
            u32::from_le_bytes(fba[SFBA_OFF_B_AT_DUAL..SFBA_OFF_B_AT_DUAL + 4].try_into().unwrap()),
            u32::from_le_bytes(fba[SFBA_OFF_A_AT_DUAL..SFBA_OFF_A_AT_DUAL + 4].try_into().unwrap()),
        )
    };

    for i in 0..n_c {
        if accounts[4 + n_c + i].address().as_array() != &rec.committee[i] {
            return Err(err(DreggError::Unauthorized));
        }
    }
    let (cust_payouts, treasury_payout) =
        compute_shielded_fba_fee_split(rec.clearing_fee, cfg.treasury_bps, n_c)
            .ok_or(err(DreggError::ArithmeticOverflow))?;
    if treasury_payout > 0 && accounts[3].address().as_array() != &cfg.builder_treasury {
        return Err(err(DreggError::Unauthorized));
    }

    for i in 0..n_c {
        release_challenge(&mut accounts[4 + i], program_id, &rec.committee[i])?;
    }
    for i in 0..n_c {
        transfer_pda_lamports_indexed(accounts, 1, 4 + n_c + i, cust_payouts[i])?;
    }
    transfer_pda_lamports_indexed(accounts, 1, 3, treasury_payout)?;

    rec.price = price;
    rec.dual = dual;
    rec.volume = volume;
    rec.b_at_dual = b_at_dual;
    rec.a_at_dual = a_at_dual;
    rec.consent_mask = 0;
    rec.status = ShieldedFbaStatus::Settled as u8;
    store_shielded_record(&mut accounts[1], &rec)
}

/// Opcode 41 (`POST_SHIELDED_ABORT_COMMIT`):
/// Ferreira identifiable abort: if a peer stalls before `deadline_slot`, honest custodians post
/// their `32 B` signed R1 final-round commit hash on-chain. Any custodian with its bit set in
/// `abort_commit_mask` is immune from grief-slashing on timeout!
///
/// Accounts: `[custodian (s), fba_record (w)]`, Body: `commit_hash: [u8; 32]`.
#[inline(never)]
pub fn post_abort_commit(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let [custodian, fba_record] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if !custodian.is_signer() || body.len() != 32 {
        return Err(err(DreggError::InvalidInstruction));
    }
    let commit: [u8; 32] = body.try_into().unwrap();
    if commit == [0u8; 32] {
        return Err(err(DreggError::InvalidInstruction));
    }
    let mut rec = load_shielded_record(fba_record, program_id)?;
    if rec.status != ShieldedFbaStatus::Frozen as u8 {
        return Err(err(DreggError::InvalidJobStatus));
    }
    if Clock::get()?.slot >= rec.deadline_slot {
        return Err(err(DreggError::ChallengeWindowExpired));
    }
    let pk = *custodian.address().as_array();
    let n_c = rec.committee_size as usize;
    let idx = (0..n_c)
        .find(|&i| rec.committee[i] == pk)
        .ok_or(err(DreggError::Unauthorized))?;
    rec.abort_commits[idx] = commit;
    rec.abort_commit_mask |= 1u16 << idx;
    store_shielded_record(fba_record, &rec)
}

/// Opcode 42 (`SLASH_SHIELDED_FBA_ABORT`):
/// Ferreira identifiable abort resolution for a single committee index `party_idx: u8` after
/// `deadline_slot` when `FBA2.settled == 0`:
/// - If `status == PendingConsent`: cancels batch, releases consenting bonds unslashed, refunds fee.
/// - If `status ∈ {Frozen, Slashed}`:
///   - If `abort_commit_mask != 0 && (abort_commit_mask & (1 << party_idx)) != 0`:
///     honest committing custodian -> **0% slash** (bond unlocked 100% intact!).
///   - Else (non-broadcaster omitted commit): **50% individual slash** (`slashed_mask |= 1 << i`)!
///   - Refunds `clearing_fee` to `creator` on the first resolution call.
///
/// Accounts (`12`):
/// 0. `caller` (signer)
/// 1. `config`
/// 2. `registry` (writable)
/// 3. `fba_record` (writable)
/// 4. `fba_batch` (readonly `FBA2`)
/// 5. `creator` (writable)
/// 6. `operator_bond` (writable, for `committee[party_idx]`)
/// 7. `operator_vault` (writable, for `committee[party_idx]`)
/// 8. `treasury_token` (writable)
/// 9. `caller_token` (writable)
/// 10. `dregg_mint`
/// 11. `token_program`
#[inline(never)]
pub fn slash_abort(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != 12 || body.len() != 1 || !accounts[0].is_signer() {
        return Err(err(DreggError::InvalidInstruction));
    }
    let party_idx = body[0] as usize;
    let cfg = load_config(&accounts[1], program_id)?;
    let mut rec = load_shielded_record(&accounts[3], program_id)?;
    let n_c = rec.committee_size as usize;
    if party_idx >= n_c
        || cfg.darkfba_program_id == [0; 32]
        || accounts[4].address().as_array() != &rec.batch
        || !accounts[4].owned_by(&Address::new_from_array(cfg.darkfba_program_id))
        || accounts[5].address().as_array() != &rec.creator
    {
        return Err(err(DreggError::FbaSettlementInvalid));
    }
    if Clock::get()?.slot < rec.deadline_slot {
        return Err(err(DreggError::ErasureWindowNotExpired));
    }
    {
        let fba = accounts[4].try_borrow()?;
        if fba.len() != SHIELDED_FBA_BONDED_STATE_SIZE
            || fba[SFBA_OFF_MAGIC..SFBA_OFF_MAGIC + 4] != SHIELDED_FBA_MAGIC
            || fba[SFBA_OFF_SETTLED] != 0
            || fba[SFBA_OFF_REQUIRE_BONDED] != 1
            || fba[SFBA_OFF_BOND_PROGRAM..SFBA_OFF_BOND_PROGRAM + 32] != *program_id.as_ref()
            || fba[SFBA_OFF_SOURCE_RECORD..SFBA_OFF_SOURCE_RECORD + 32]
                != *accounts[3].address().as_ref()
        {
            return Err(err(DreggError::FbaSettlementInvalid));
        }
    }

    let was_pending = rec.status == ShieldedFbaStatus::PendingConsent as u8
        || rec.status == ShieldedFbaStatus::Cancelled as u8;
    let was_frozen = rec.status == ShieldedFbaStatus::Frozen as u8
        || rec.status == ShieldedFbaStatus::Slashed as u8;
    if !was_pending && !was_frozen {
        return Err(err(DreggError::InvalidJobStatus));
    }

    let bit = 1u16 << party_idx;
    if rec.consent_mask & bit != 0 {
        rec.consent_mask &= !bit;
        release_challenge(&mut accounts[6], program_id, &rec.committee[party_idx])?;
        // Ferreira identifiable abort: ONLY slash if batch reached Frozen AND party failed to commit.
        let honest_committed = rec.abort_commit_mask != 0 && (rec.abort_commit_mask & bit) != 0;
        if was_frozen && !honest_committed && (rec.slashed_mask & bit) == 0 {
            rec.slashed_mask |= bit;
            slash_operator_bond_indexed(
                program_id,
                accounts,
                0,
                1,
                2,
                6,
                7,
                9, // challenger_dregg_idx (caller_token)
                8, // treasury_dregg_idx (treasury_token)
                10,
                11,
                &rec.committee[party_idx],
            )?;
        }
    }

    if rec.clearing_fee > 0 {
        let fee = rec.clearing_fee;
        rec.clearing_fee = 0;
        transfer_pda_lamports_indexed(accounts, 3, 5, fee)?;
    }
    rec.status = if was_pending {
        ShieldedFbaStatus::Cancelled as u8
    } else {
        ShieldedFbaStatus::Slashed as u8
    };
    store_shielded_record(&mut accounts[3], &rec)
}
