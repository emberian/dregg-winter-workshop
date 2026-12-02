use crate::wire::*;
use pinocchio::{
    AccountView, Address, ProgramResult,
    cpi::{Seed, Signer},
    error::ProgramError,
    sysvars::{Sysvar, rent::Rent},
};
use pinocchio_system::instructions::CreateAccountAllowPrefund;
use qsag_core::{
    belt_latch::BeltLatchFixedState,
    poseidon2_mpc::{
        HEM_JORTS_CURSOR_BYTES, HEM_JORTS_MAX_LEAVES, HEM_JORTS_PK_BYTES, HemJortsPublicKey,
        HemJortsVerifyCursor,
    },
};
use qsag_fts::Compact1122VerifyCursor;

const BAD: ProgramError = ProgramError::InvalidInstructionData;
const STATE: ProgramError = ProgramError::InvalidAccountData;

fn field<const N: usize>(data: &[u8], offset: usize) -> &[u8; N] {
    // Account sizes and instruction lengths are checked before any fixed-layout access.
    data[offset..offset + N].try_into().unwrap()
}

fn account(a: &AccountView, id: &Address, size: usize, magic: &[u8]) -> ProgramResult {
    if !a.owned_by(id) || a.data_len() != size || !a.try_borrow()?.starts_with(magic) {
        return Err(STATE);
    }
    Ok(())
}

fn create(
    id: &Address,
    payer: &AccountView,
    target: &AccountView,
    seeds: [&[u8]; 3],
    size: usize,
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
    let bump = [bump];
    let seeds = [
        Seed::from(seeds[0]),
        Seed::from(seeds[1]),
        Seed::from(seeds[2]),
        Seed::from(&bump),
    ];
    CreateAccountAllowPrefund::with_minimum_balance(payer, target, size as u64, id, None)?
        .invoke_signed(&[Signer::from(&seeds)])
}

fn save_latch(data: &mut [u8], latch: &BeltLatchFixedState) -> ProgramResult {
    let n = latch.encode_into(&mut data[LATCH..]).ok_or(STATE)?;
    data[LATCH_LEN..LATCH].copy_from_slice(&(n as u16).to_le_bytes());
    Ok(())
}

fn load_latch(data: &[u8]) -> Result<BeltLatchFixedState, ProgramError> {
    let n = usize::from(u16::from_le_bytes(*field(data, LATCH_LEN)));
    BeltLatchFixedState::decode_exact(data.get(LATCH..LATCH + n).ok_or(STATE)?).ok_or(STATE)
}

pub fn process(id: &Address, accounts: &mut [AccountView], ix: &[u8]) -> ProgramResult {
    let (&op, data) = ix.split_first().ok_or(BAD)?;
    match (op, accounts) {
        (INIT_PQ_TREASURY, [payer, vault, system])
            if data.len() == 32 + HEM_JORTS_PK_BYTES
                && system.address() == &pinocchio_system::ID =>
        {
            let genesis = field(data, 0);
            let pk = field(data, 32);
            HemJortsPublicKey::from_bytes_canonical(pk).ok_or(BAD)?;
            create(
                id,
                payer,
                vault,
                [VAULT_SEED, payer.address().as_ref(), genesis],
                VAULT_BYTES,
            )?;
            let domain = migration_domain(genesis, id.as_array(), vault.address().as_array());
            let mut v = vault.try_borrow_mut()?;
            v[..DOMAIN].copy_from_slice(VAULT_MAGIC);
            v[DOMAIN..COMMITTEE].copy_from_slice(&domain);
            v[COMMITTEE..LATCH_LEN].copy_from_slice(pk);
            save_latch(&mut v, &BeltLatchFixedState::new_empty())
        }
        (OPEN_PQ_STAGE, [writer, vault, stage, system])
            if data.len() == 32 && system.address() == &pinocchio_system::ID =>
        {
            account(vault, id, VAULT_BYTES, VAULT_MAGIC)?;
            if data == vault.address().as_ref() || data == stage.address().as_ref() {
                return Err(BAD);
            }
            create(
                id,
                writer,
                stage,
                [
                    STAGE_SEED,
                    vault.address().as_ref(),
                    writer.address().as_ref(),
                ],
                STAGE_BYTES,
            )?;
            let mut s = stage.try_borrow_mut()?;
            s[..VAULT].copy_from_slice(STAGE_MAGIC);
            s[VAULT..WRITER].copy_from_slice(vault.address().as_ref());
            s[WRITER..RECIPIENT].copy_from_slice(writer.address().as_ref());
            s[RECIPIENT..PHASE].copy_from_slice(data);
            Ok(())
        }
        (STAGE_PQ_PAYLOAD_CHUNK, [writer, stage])
            if data.len() > 2 && data.len() <= 2 + MAX_CHUNK =>
        {
            check_writer(id, stage, writer)?;
            let mut s = stage.try_borrow_mut()?;
            if s[PHASE] != WRITING {
                return Err(ProgramError::Custom(ERR_FROZEN));
            }
            let offset = usize::from(u16::from_le_bytes(*field(data, 0)));
            let end = offset + data.len() - 2;
            if end > PAYLOAD_BYTES || field::<2>(&s, WRITTEN) != &data[..2] {
                return Err(BAD);
            }
            s[PAYLOAD + offset..PAYLOAD + end].copy_from_slice(&data[2..]);
            s[WRITTEN..DIGEST].copy_from_slice(&(end as u16).to_le_bytes());
            if end == PAYLOAD_BYTES {
                s[PHASE] = JORTS_INIT;
            }
            Ok(())
        }
        (VERIFY_AND_AUTHORIZE_SPEND, [vault, stage, recipient, refund])
            if data.len() == 1 && (1..=32).contains(&data[0]) =>
        {
            account(vault, id, VAULT_BYTES, VAULT_MAGIC)?;
            account(stage, id, STAGE_BYTES, STAGE_MAGIC)?;
            let mut s = stage.try_borrow_mut()?;
            if &s[VAULT..WRITER] != vault.address().as_ref()
                || &s[WRITER..RECIPIENT] != refund.address().as_ref()
                || &s[RECIPIENT..PHASE] != recipient.address().as_ref()
            {
                return Err(STATE);
            }
            if s[PHASE] == SETTLE {
                settle(vault, recipient, &s)?;
                drop(s);
                close(stage, refund)
            } else {
                advance(
                    vault.address(),
                    &vault.try_borrow()?,
                    &mut s,
                    usize::from(data[0]),
                )
            }
        }
        (CLOSE_PQ_STAGE, [writer, stage]) if data.is_empty() => {
            check_writer(id, stage, writer)?;
            close(stage, writer)
        }
        _ => Err(BAD),
    }
}

fn check_writer(id: &Address, stage: &AccountView, writer: &AccountView) -> ProgramResult {
    account(stage, id, STAGE_BYTES, STAGE_MAGIC)?;
    if !writer.is_signer() || &stage.try_borrow()?[WRITER..RECIPIENT] != writer.address().as_ref() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    Ok(())
}

fn close(stage: &mut AccountView, refund: &mut AccountView) -> ProgramResult {
    credit(refund, stage.lamports())?;
    stage.close()
}

fn credit(to: &mut AccountView, amount: u64) -> ProgramResult {
    to.set_lamports(
        to.lamports()
            .checked_add(amount)
            .ok_or(ProgramError::ArithmeticOverflow)?,
    );
    Ok(())
}

fn leaf(payload: &[u8]) -> u32 {
    u32::from_le_bytes(*field(payload, JORTS + 32))
}

// The only externally writable region is the payload, and only before JORTS_INIT.
// Both signatures cover the same digest; the account stores exactly one live cursor.
#[inline(never)]
fn advance(vault: &Address, v: &[u8], s: &mut [u8], budget: usize) -> ProgramResult {
    let (state, payload) = s.split_at_mut(PAYLOAD);
    let pk = field(v, COMMITTEE);
    let (header, cursor) = state.split_at_mut(CURSOR);
    match header[PHASE] {
        JORTS_INIT => {
            let index = leaf(payload);
            if index as usize >= HEM_JORTS_MAX_LEAVES
                || u64::from(index) < load_latch(v)?.next_epoch
            {
                return Err(ProgramError::Custom(ERR_LEAF));
            }
            let digest = spend_digest(
                field(v, DOMAIN),
                vault.as_array(),
                pk,
                field(header, RECIPIENT),
                index,
                field(payload, 0),
            );
            let c = HemJortsVerifyCursor::init(pk, &digest, field(payload, JORTS))
                .ok_or(ProgramError::Custom(ERR_JORTS))?;
            header[DIGEST..CURSOR].copy_from_slice(&digest);
            cursor[..HEM_JORTS_CURSOR_BYTES].copy_from_slice(&c.to_bytes());
            header[PHASE] = JORTS_STEP;
        }
        JORTS_STEP => {
            let mut c = HemJortsVerifyCursor::from_bytes(field(cursor, 0)).ok_or(STATE)?;
            match c
                .step(
                    pk,
                    field::<32>(header, DIGEST),
                    field(payload, JORTS),
                    budget.min(2),
                )
                .ok_or(ProgramError::Custom(ERR_JORTS))?
            {
                Some(index) if index == leaf(payload) => header[PHASE] = COMPACT_INIT,
                Some(_) => return Err(STATE),
                None => cursor[..HEM_JORTS_CURSOR_BYTES].copy_from_slice(&c.to_bytes()),
            }
        }
        COMPACT_INIT | COMPACT_STEP => {
            let done = compact(
                header[PHASE],
                cursor,
                field(header, DIGEST),
                payload,
                budget,
            )?;
            header[PHASE] = if done { SETTLE } else { COMPACT_STEP };
        }
        _ => return Err(STATE),
    }
    Ok(())
}

#[inline(never)]
fn compact(
    phase: u8,
    state: &mut [u8],
    msg: &[u8; 32],
    payload: &[u8],
    budget: usize,
) -> Result<bool, ProgramError> {
    let seed = field(payload, 8);
    let root = field(payload, 40);
    let sig = field(payload, COMPACT);
    const BAD_SIG: ProgramError = ProgramError::Custom(ERR_COMPACT);
    let mut c = if phase == COMPACT_INIT {
        Compact1122VerifyCursor::init(seed, root, msg, sig).map_err(|_| BAD_SIG)?
    } else {
        Compact1122VerifyCursor::from_bytes(field(state, 0)).ok_or(STATE)?
    };
    if phase == COMPACT_STEP && c.step(seed, root, msg, sig, budget).map_err(|_| BAD_SIG)? {
        return Ok(true);
    }
    c.encode_into(state.try_into().map_err(|_| STATE)?);
    Ok(false)
}

#[inline(never)]
fn settle(vault: &mut AccountView, recipient: &mut AccountView, stage: &[u8]) -> ProgramResult {
    let payload = &stage[PAYLOAD..];
    let amount = u64::from_le_bytes(*field(payload, 0));
    let remaining = vault
        .lamports()
        .checked_sub(amount)
        .ok_or(ProgramError::InsufficientFunds)?;
    if remaining < Rent::get()?.try_minimum_balance(VAULT_BYTES)? {
        return Err(ProgramError::InsufficientFunds);
    }
    // Reload in the settlement transaction: another stage may have consumed this leaf.
    let mut v = vault.try_borrow_mut()?;
    let mut latch = load_latch(&v)?;
    latch
        .bind_consensus_slot(
            6,
            leaf(payload).into(),
            field(stage, DIGEST),
            field(payload, JORTS),
            &[],
        )
        .map_err(|_| ProgramError::Custom(ERR_LEAF))?;
    save_latch(&mut v, &latch)?;
    drop(v);
    vault.set_lamports(remaining);
    credit(recipient, amount)
}
