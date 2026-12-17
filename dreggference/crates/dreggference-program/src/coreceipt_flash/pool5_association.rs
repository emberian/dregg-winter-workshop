// SPDX-License-Identifier: AGPL-3.0-or-later
//! `PUBLISH_POOL5_ASSOCIATION_ROOTS` (`120`) and `VERIFY_POOL5_ASSOCIATION` (`121`): association
//! roots of a pool on chain and the on-chain check of a JoinSplit's association proofs against
//! them ([`dreggference_wire::pool5_association`]).

use super::{
    check_bump, consume_batch, create_pda_account, err, load_pool5_meta_with_prefix,
    require_program_owned, verify_pda, writable_data, AccountView, Address, DreggError,
    ProgramError, ProgramResult,
};
use dreggference_wire::pool5_association::{
    accounts as acc, association_statements_root, decode_publish, joinsplit_links,
    Pool5AssociationRoots, VerifyAssociationArgs, ASSOCIATION_EVENT_TAG, SEED_POOL5_ASSOCIATION,
};
use dreggference_wire::coreceipt_flash::accounts::JOINSPLIT_POOL5;
use pinocchio::cpi::Seed;
use pinocchio::sysvars::instructions::Instructions;

/// `[publisher (signer, w), pool5, roots (w), system]`, body `clean_root || bad_gap_root ||
/// flags`. The publisher's account of the pool, `[SEED_POOL5_ASSOCIATION, pool_id, publisher]`, is
/// created on its first publication; the pair is appended to its ring, after every earlier pair is
/// forgotten when the flags say so.
#[inline(never)]
pub(crate) fn publish(program_id: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != acc::PUBLISH_LEN {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let (clean, bad, revoke) = decode_publish(body).ok_or(err(DreggError::InvalidInstruction))?;
    let publisher = &accounts[acc::PUBLISH_PUBLISHER];
    if !publisher.is_signer() || !publisher.is_writable() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let pool_id = load_pool5_meta_with_prefix(&accounts[acc::PUBLISH_POOL5], program_id, &[])?.pool_id;
    let publisher_key = *publisher.address().as_array();
    let seeds: [&[u8]; 3] = [SEED_POOL5_ASSOCIATION, &pool_id, &publisher_key];
    let mut roots = if accounts[acc::PUBLISH_ROOTS].data_len() == 0 {
        let bump = verify_pda(accounts[acc::PUBLISH_ROOTS].address(), &seeds, program_id)?;
        let bump_s = [bump];
        create_pda_account(
            &accounts[acc::PUBLISH_PUBLISHER],
            &accounts[acc::PUBLISH_ROOTS],
            Pool5AssociationRoots::LEN,
            program_id,
            &[
                Seed::from(SEED_POOL5_ASSOCIATION),
                Seed::from(&pool_id[..]),
                Seed::from(&publisher_key[..]),
                Seed::from(&bump_s),
            ],
        )?;
        Pool5AssociationRoots::new(pool_id, publisher_key, bump)
    } else {
        load_roots(&accounts[acc::PUBLISH_ROOTS], program_id, &pool_id)?
    };
    if roots.publisher != publisher_key {
        return Err(err(DreggError::Unauthorized));
    }
    if revoke {
        roots.revoke_earlier();
    }
    roots.publish(clean, bad).ok_or(err(DreggError::InvalidInstruction))?;
    roots
        .pack(&mut writable_data(&mut accounts[acc::PUBLISH_ROOTS])?)
        .ok_or(err(DreggError::InvalidAccountData))
}

fn load_roots(account: &AccountView, program_id: &Address, pool_id: &[u8; 32]) -> Result<Pool5AssociationRoots, ProgramError> {
    require_program_owned(account, program_id)?;
    let roots = Pool5AssociationRoots::unpack(&account.try_borrow()?).ok_or(err(DreggError::InvalidAccountData))?;
    if &roots.pool_id != pool_id {
        return Err(err(DreggError::InvalidAccountData));
    }
    check_bump(account, program_id, &[SEED_POOL5_ASSOCIATION, pool_id, &roots.publisher], roots.bump)?;
    Ok(roots)
}

/// `[writer (signer, w), zk_stage (w), pool5, roots, zk_verifier, instructions]`, body
/// [`VerifyAssociationArgs`]. Consumes the writer's verified stage of the pool's verifier: a batch
/// of two association proofs under the pool's association key, at the pool's minimum tier, for the pool's
/// scope, the body's two links and a root pair the roots account holds. The links must be those
/// of an `EXECUTE_POOL5_JOINSPLIT` of this program on this pool in the same transaction.
#[inline(never)]
pub(crate) fn verify(program_id: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != acc::VERIFY_LEN {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let args = VerifyAssociationArgs::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
    let meta = load_pool5_meta_with_prefix(&accounts[acc::VERIFY_POOL5], program_id, &[])?;
    let roots = load_roots(&accounts[acc::VERIFY_ROOTS], program_id, &meta.pool_id)?;
    if !roots.holds(&args.clean_root, &args.bad_gap_root) {
        return Err(err(DreggError::Unauthorized));
    }
    joinsplit_in_transaction(program_id, &accounts[acc::VERIFY_INSTRUCTIONS], accounts[acc::VERIFY_POOL5].address(), &args.links)?;
    let statements_root =
        association_statements_root(&meta.pool_scope, &args.links, &args.clean_root, &args.bad_gap_root);
    consume_batch(
        &accounts[acc::VERIFY_WRITER],
        &accounts[acc::VERIFY_ZK_STAGE],
        &accounts[acc::VERIFY_ZK_VERIFIER],
        &meta.verifier_program,
        &meta.association_vk_digest,
        &statements_root,
        meta.min_security_tier,
        2,
    )?;
    emit_verified(&roots.publisher, &args);
    Ok(())
}

/// The transaction holds a top-level `EXECUTE_POOL5_JOINSPLIT` of this program on `pool5` whose
/// single JoinSplit, or one of whose paired JoinSplits, carries exactly `links`.
#[inline(never)]
fn joinsplit_in_transaction(
    program_id: &Address,
    instructions_sysvar: &AccountView,
    pool5: &Address,
    links: &[[u8; 32]; 2],
) -> ProgramResult {
    let instructions = Instructions::try_from(instructions_sysvar)?;
    let current = instructions.load_instruction_at(usize::from(instructions.load_current_index()))?;
    if current.get_program_id() != program_id {
        return Err(err(DreggError::Unauthorized));
    }
    for i in 0..instructions.num_instructions() {
        let ix = instructions.load_instruction_at(i)?;
        if ix.get_program_id() != program_id {
            continue;
        }
        let Some((first, second)) = joinsplit_links(ix.get_instruction_data()) else { continue };
        let on_pool = ix.num_account_metas() > JOINSPLIT_POOL5
            && &ix.get_instruction_account_at(JOINSPLIT_POOL5)?.key == pool5;
        if on_pool && (&first == links || second.as_ref() == Some(links)) {
            return Ok(());
        }
    }
    Err(err(DreggError::Unauthorized))
}

#[inline(never)]
fn emit_verified(publisher: &[u8; 32], args: &VerifyAssociationArgs) {
    let fields: [&[u8]; 6] = [
        ASSOCIATION_EVENT_TAG,
        publisher,
        &args.clean_root,
        &args.bad_gap_root,
        &args.links[0],
        &args.links[1],
    ];
    #[cfg(target_os = "solana")]
    // SAFETY: `fields` is a live array of `&[u8]` fat pointers, the `(addr, len)` layout the
    // `sol_log_data` syscall reads; it is only read for the duration of the call.
    unsafe {
        pinocchio::syscalls::sol_log_data(fields.as_ptr() as *const u8, fields.len() as u64);
    }
    #[cfg(not(target_os = "solana"))]
    let _ = fields;
}
