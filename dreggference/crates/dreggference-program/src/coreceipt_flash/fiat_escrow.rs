// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fiat escrows decided on chain (opcode [`OP`], [`dreggference_wire::fiat_escrow`]).
//!
//! Every decision is `Dreggference.FiatRelease`'s, linked as `dreggference-fiat`: the committee
//! shape an escrow may have (`shape64`), whether a seat's checked signature adds it to a claim
//! (`endorse64`), whether a claim releases the escrow (`release64`) and whether the escrow may be
//! reclaimed (`cancel64`, never the maker's own cancel). This module gathers the facts those
//! decisions take (byte comparisons, the Jorts Everyday80 check of `qsag_core::jorts_keccak`, the
//! clock) and applies the outcome: the escrow note's nullifier marker at funding, and one append
//! through the pool's `D12Room` admission at release or reclaim.

use super::pool5_ledger::{admit_append, facts, split_ledger};
use super::{
    check_bump, create_pda_account, create_pool5_nullifier, emit_pool5_event, err, insert_pool5_leaf,
    load_pool5_meta, require_program_owned, verify_pda, writable_data, AccountView, Address, Clock,
    DreggError, Pool5State, ProgramError, ProgramResult, Seed, Sysvar,
};
use dreggference_d12::{Facts, Kind};
use dreggference_fiat::Status;
use dreggference_wire::coreceipt_flash::{accounts::JOINSPLIT_POOL5, ix::EXECUTE_POOL5_JOINSPLIT};
use dreggference_wire::fiat_escrow::{
    decode_endorse, decode_post, endorsement_digest, fact, proceeds_note, read_statement, refund_note,
    statement_digest, statement_facts, status, sub, FiatClaim, FiatEscrow, FiatEscrowSpec, FIAT_EVENT_TAG,
    JORTS_PK_LEN, JORTS_SIG_LEN, MAX_SEATS, SEED_FIAT_CLAIM, SEED_FIAT_ESCROW,
};
use dreggference_wire::pool5::refresh::PREFIX_PROOF_BYTES;
use dreggference_wire::pool5_joinsplit::ExecutePool5JoinSplitArgs;
use pinocchio::sysvars::instructions::Instructions;
use qsag_core::jorts_keccak::{verify_jorts_ev80_wire, Keccak256Oracle, EV80_N, EV80_SIG_BYTES};

pub use dreggference_wire::fiat_escrow::OP;

const _: () = assert!(EV80_SIG_BYTES == JORTS_SIG_LEN && 2 * EV80_N == JORTS_PK_LEN);

fn invalid() -> ProgramError {
    err(DreggError::FiatEscrowInvalid)
}

/// Dispatch on the sub-operation byte.
pub(crate) fn process(program_id: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    let (&op, body) = body.split_first().ok_or(err(DreggError::InvalidInstruction))?;
    match op {
        sub::OPEN => open(program_id, accounts, body),
        sub::BIND => bind(program_id, accounts, body),
        sub::POST => post(program_id, accounts, body),
        sub::ENDORSE => endorse(program_id, accounts, body),
        sub::RELEASE => release(program_id, accounts, body),
        sub::RECLAIM => reclaim(program_id, accounts, body),
        _ => Err(err(DreggError::InvalidInstruction)),
    }
}

fn require_payer(payer: &AccountView, system: &AccountView) -> ProgramResult {
    if system.address() != &pinocchio_system::ID {
        return Err(ProgramError::IncorrectProgramId);
    }
    if !payer.is_signer() || !payer.is_writable() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    Ok(())
}

#[inline(never)]
fn load_escrow(acc: &AccountView, program_id: &Address) -> Result<FiatEscrow, ProgramError> {
    require_program_owned(acc, program_id)?;
    let e = FiatEscrow::unpack(&acc.try_borrow()?).ok_or_else(invalid)?;
    check_bump(acc, program_id, &[SEED_FIAT_ESCROW, &e.pool_id, &e.spec_digest], e.bump)?;
    Ok(e)
}

#[inline(never)]
fn store_escrow(acc: &mut AccountView, e: &FiatEscrow) -> ProgramResult {
    e.pack(&mut writable_data(acc)?).ok_or(err(DreggError::InvalidAccountData))
}

#[inline(never)]
fn load_claim(acc: &AccountView, program_id: &Address, escrow: &Address) -> Result<FiatClaim, ProgramError> {
    require_program_owned(acc, program_id)?;
    let c = FiatClaim::unpack(&acc.try_borrow()?).ok_or_else(invalid)?;
    if &c.escrow != escrow.as_array() {
        return Err(invalid());
    }
    check_bump(acc, program_id, &[SEED_FIAT_CLAIM, &c.escrow, &c.statement_digest], c.bump)?;
    Ok(c)
}

fn status_of(e: &FiatEscrow) -> Result<Status, ProgramError> {
    Status::from_u8(e.status).ok_or_else(invalid)
}

/// `tag || escrow || sub || statement_digest || cm || leaf_index_le4`.
fn emit(escrow: &Address, op: u8, statement: &[u8; 32], cm: &[u8; 32], leaf_index: u32) {
    emit_pool5_event(&[FIAT_EVENT_TAG, escrow.as_array(), &[op], statement, cm, &leaf_index.to_le_bytes()]);
}

/// `OPEN`: `[payer (s, w), pool5, escrow (w), system]`, body [`FiatEscrowSpec`]. Records the spec
/// at `[SEED_FIAT_ESCROW, pool_id, spec_digest]` with the escrow note's commitment, unfunded.
#[inline(never)]
fn open(program_id: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    let [payer, pool, escrow, system] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    require_payer(payer, system)?;
    let spec = FiatEscrowSpec::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    if !spec.well_formed() || !dreggference_fiat::shape(spec.seats, spec.threshold) {
        return Err(invalid());
    }
    let pool_id = load_pool5_meta(pool, program_id, None)?.pool_id;
    let spec_digest = spec.digest(program_id.as_array(), &pool_id);
    if escrow.data_len() != 0 {
        return Err(err(DreggError::AlreadyInitialized));
    }
    let bump = verify_pda(escrow.address(), &[SEED_FIAT_ESCROW, &pool_id, &spec_digest], program_id)?;
    let bump_s = [bump];
    create_pda_account(
        payer,
        escrow,
        FiatEscrow::LEN,
        program_id,
        &[Seed::from(SEED_FIAT_ESCROW), Seed::from(&pool_id[..]), Seed::from(&spec_digest[..]), Seed::from(&bump_s)],
    )?;
    let record = FiatEscrow {
        escrow_cm: spec.escrow_note().commitment(),
        spec,
        pool_id,
        spec_digest,
        nullifier: [0; 32],
        leaf_index: 0,
        status: status::UNFUNDED,
        endorsed: 0,
        released: [0; 32],
        bump,
    };
    store_escrow(escrow, &record)
}

/// The instruction just before this one is this program's single `EXECUTE_POOL5_JOINSPLIT` on
/// `pool5` whose first output is `escrow_cm` and whose memo hash is `spec_digest`: the maker's
/// proof chose this escrow, and its two outputs are the pool's last two leaves.
#[inline(never)]
fn funded_by_previous_joinsplit(
    program_id: &Address,
    instructions_sysvar: &AccountView,
    pool5: &Address,
    escrow_cm: &[u8; 32],
    spec_digest: &[u8; 32],
) -> ProgramResult {
    let instructions = Instructions::try_from(instructions_sysvar)?;
    let current = usize::from(instructions.load_current_index());
    if instructions.load_instruction_at(current)?.get_program_id() != program_id {
        return Err(invalid());
    }
    let prev = instructions.load_instruction_at(current.checked_sub(1).ok_or_else(invalid)?)?;
    if prev.get_program_id() != program_id
        || prev.num_account_metas() <= JOINSPLIT_POOL5
        || &prev.get_instruction_account_at(JOINSPLIT_POOL5)?.key != pool5
    {
        return Err(invalid());
    }
    let width = ExecutePool5JoinSplitArgs::BODY_LEN;
    let data = prev.get_instruction_data();
    let body = match data.split_first() {
        Some((&EXECUTE_POOL5_JOINSPLIT, b)) if b.len() == width || b.len() == width + PREFIX_PROOF_BYTES => b,
        _ => return Err(invalid()),
    };
    let args = ExecutePool5JoinSplitArgs::decode(&body[..width]).ok_or_else(invalid)?;
    if &args.cm_out0 != escrow_cm || &args.memo_hash != spec_digest {
        return Err(invalid());
    }
    Ok(())
}

/// `BIND`: `[payer (s, w), pool5, escrow (w), nullifier (w), instructions, system]`, no body.
/// Directly after the funding JoinSplit: the escrow note is leaf `next_leaf_index - 2`; its
/// nullifier marker is created (so no CoReceipt arm can spend it) and the escrow opens.
#[inline(never)]
fn bind(program_id: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    let [payer, pool, escrow, nullifier, instructions, system] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if !body.is_empty() {
        return Err(err(DreggError::InvalidInstruction));
    }
    require_payer(payer, system)?;
    let meta = load_pool5_meta(pool, program_id, None)?;
    let mut e = load_escrow(escrow, program_id)?;
    if e.pool_id != meta.pool_id || e.status != status::UNFUNDED {
        return Err(invalid());
    }
    funded_by_previous_joinsplit(program_id, instructions, pool.address(), &e.escrow_cm, &e.spec_digest)?;
    let next = {
        let data = pool.try_borrow()?;
        Pool5State::load(&*data).ok_or(err(DreggError::Pool5Invalid))?.next_leaf_index()
    };
    let leaf_index = next.checked_sub(2).ok_or_else(invalid)?;
    let nf = e.nullifier_at(leaf_index, &meta.pool_scope);
    create_pool5_nullifier(program_id, payer, nullifier, &meta.pool_id, &nf, Clock::get()?.slot)?;
    e.nullifier = nf;
    e.leaf_index = leaf_index;
    e.status = status::OPEN;
    store_escrow(escrow, &e)?;
    emit(escrow.address(), sub::BIND, &[0; 32], &e.escrow_cm, leaf_index);
    Ok(())
}

/// `POST`: `[payer (s, w), escrow, claim (w), system]`, body `statement || proceeds_owner_root ||
/// proceeds_salt`. Records a statement of an open escrow at `[SEED_FIAT_CLAIM, escrow,
/// statement_digest]` when every statement fact holds for the proceeds note it names.
#[inline(never)]
fn post(program_id: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    let [payer, escrow, claim, system] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    require_payer(payer, system)?;
    let (statement, proceeds_owner_root, proceeds_salt) =
        decode_post(body).ok_or(err(DreggError::InvalidInstruction))?;
    let e = load_escrow(escrow, program_id)?;
    if e.status != status::OPEN {
        return Err(invalid());
    }
    let view = read_statement(statement).ok_or_else(invalid)?;
    let proceeds_cm = proceeds_note(&e.spec, &proceeds_owner_root, proceeds_salt).commitment();
    let facts = statement_facts(&e, &view, &proceeds_cm);
    if facts != fact::ALL {
        return Err(invalid());
    }
    let digest = statement_digest(statement);
    if claim.data_len() != 0 {
        return Err(err(DreggError::AlreadyInitialized));
    }
    let escrow_key = *escrow.address().as_array();
    let bump = verify_pda(claim.address(), &[SEED_FIAT_CLAIM, &escrow_key, &digest], program_id)?;
    let bump_s = [bump];
    create_pda_account(
        payer,
        claim,
        FiatClaim::LEN,
        program_id,
        &[Seed::from(SEED_FIAT_CLAIM), Seed::from(&escrow_key[..]), Seed::from(&digest[..]), Seed::from(&bump_s)],
    )?;
    FiatClaim { escrow: escrow_key, statement_digest: digest, proceeds_owner_root, proceeds_salt, facts, endorsed: 0, bump }
        .pack(&mut writable_data(claim)?)
        .ok_or(err(DreggError::InvalidAccountData))
}

/// `sol_keccak256` on chain, the same Keccak-256 on the host.
struct ChainKeccak;

impl Keccak256Oracle for ChainKeccak {
    #[inline(always)]
    fn keccak256(&self, data: &[u8]) -> [u8; 32] {
        #[cfg(target_os = "solana")]
        {
            #[repr(C)]
            struct SolSlice {
                ptr: *const u8,
                len: u64,
            }
            let slice = SolSlice { ptr: data.as_ptr(), len: data.len() as u64 };
            let mut out = [0u8; 32];
            // SAFETY: one `(ptr, len)` slice that lives for the call; `out` is 32 writable bytes.
            unsafe {
                pinocchio::syscalls::sol_keccak256((&slice as *const SolSlice).cast::<u8>(), 1, out.as_mut_ptr());
            }
            out
        }
        #[cfg(not(target_os = "solana"))]
        {
            qsag_core::jorts_keccak::HostKeccak256.keccak256(data)
        }
    }
}

/// Whether `signature` is seat key `pk`'s Jorts Everyday80 signature on `digest`.
#[inline(never)]
fn jorts_checks(pk: &[u8; JORTS_PK_LEN], digest: &[u8; 32], signature: &[u8; JORTS_SIG_LEN]) -> bool {
    let mut seed = [0u8; EV80_N];
    let mut root = [0u8; EV80_N];
    seed.copy_from_slice(&pk[..EV80_N]);
    root.copy_from_slice(&pk[EV80_N..]);
    verify_jorts_ev80_wire(&ChainKeccak, &seed, &root, digest, signature).is_some()
}

/// `ENDORSE`: `[escrow (w), claim (w)]`, body `seat || signature`. The seat's signature over
/// [`endorsement_digest`] is checked under its key in the spec, and `endorse64` decides.
#[inline(never)]
fn endorse(program_id: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    let [escrow, claim] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    let (seat, signature) = decode_endorse(body).ok_or(err(DreggError::InvalidInstruction))?;
    let mut e = load_escrow(escrow, program_id)?;
    let mut c = load_claim(claim, program_id, escrow.address())?;
    let digest = endorsement_digest(program_id.as_array(), escrow.address().as_array(), seat, &c.statement_digest);
    let checked = usize::from(seat) < MAX_SEATS && jorts_checks(&e.spec.jorts[usize::from(seat)], &digest, signature);
    let mask = dreggference_fiat::endorse(status_of(&e)?, e.spec.seats, c.endorsed, seat, checked)
        .ok_or(err(DreggError::FiatEndorsementRefused))?;
    c.endorsed = mask;
    e.endorsed |= 1u8 << seat;
    c.pack(&mut writable_data(claim)?).ok_or(err(DreggError::InvalidAccountData))?;
    store_escrow(escrow, &e)
}

/// The admission of the one append a release or a reclaim makes: the escrow note is spent once,
/// by the open escrow, and one nonzero commitment is appended.
fn spend_facts(e: &FiatEscrow, cm: &[u8; 32]) -> Facts {
    Facts {
        nonzero: e.nullifier != [0; 32],
        unspent: e.status == status::OPEN,
        cms: *cm != [0; 32],
        n: 1,
        ..facts(Kind::Spend)
    }
}

/// `RELEASE`: `[escrow (w), claim, pool5 (w), ledger]`. When `release64` admits the claim, the
/// proceeds note it names is appended and the escrow is released.
#[inline(never)]
fn release(program_id: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    let (accounts, ledger) = split_ledger(accounts)?;
    let [escrow, claim, pool] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if !body.is_empty() {
        return Err(err(DreggError::InvalidInstruction));
    }
    let mut e = load_escrow(escrow, program_id)?;
    let c = load_claim(claim, program_id, escrow.address())?;
    if load_pool5_meta(pool, program_id, None)?.pool_id != e.pool_id {
        return Err(invalid());
    }
    if !dreggference_fiat::release(status_of(&e)?, e.spec.seats, e.spec.threshold, c.endorsed, c.facts) {
        return Err(err(DreggError::FiatReleaseRefused));
    }
    let cm = proceeds_note(&e.spec, &c.proceeds_owner_root, c.proceeds_salt).commitment();
    admit_append(program_id, ledger, pool, None, 0, spend_facts(&e, &cm))?;
    let leaf_index = insert_pool5_leaf(pool, cm)?;
    e.status = status::RELEASED;
    e.released = c.statement_digest;
    store_escrow(escrow, &e)?;
    emit(escrow.address(), sub::RELEASE, &c.statement_digest, &cm, leaf_index);
    Ok(())
}

/// `RECLAIM`: `[escrow (w), pool5 (w), ledger]`. When `cancel64` admits (open, no seat endorsed,
/// past `terms.expiry_slot`), the refund note to the maker is appended and the escrow reclaimed.
#[inline(never)]
fn reclaim(program_id: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    let (accounts, ledger) = split_ledger(accounts)?;
    let [escrow, pool] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if !body.is_empty() {
        return Err(err(DreggError::InvalidInstruction));
    }
    let mut e = load_escrow(escrow, program_id)?;
    if load_pool5_meta(pool, program_id, None)?.pool_id != e.pool_id {
        return Err(invalid());
    }
    let now = Clock::get()?.slot;
    if !dreggference_fiat::cancel(status_of(&e)?, e.endorsed, false, now, e.spec.terms.expiry_slot) {
        return Err(err(DreggError::FiatReclaimRefused));
    }
    let cm = refund_note(&e.spec, &e.nullifier).commitment();
    admit_append(program_id, ledger, pool, None, 0, spend_facts(&e, &cm))?;
    let leaf_index = insert_pool5_leaf(pool, cm)?;
    e.status = status::RECLAIMED;
    store_escrow(escrow, &e)?;
    emit(escrow.address(), sub::RECLAIM, &[0; 32], &cm, leaf_index);
    Ok(())
}
