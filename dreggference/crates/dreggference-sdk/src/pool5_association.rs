// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Instruction builders for the on-chain association check of a `Pool5JoinSplit`
//! ([`dreggference_wire::pool5_association`]).
//!
//! A wallet proves its two association statements (one per JoinSplit input link) as one batch for
//! the `dsig_solana_sbf` verifier with `panzk_zkvm::pool5_joinsplit_poi::prove_pool5_association_sbf`.
//! The relay stages that proof like any other and sends [`ix_verify_pool5_association`] in the
//! transaction of the JoinSplit's `EXECUTE_POOL5_JOINSPLIT`. The roots it names must be in the
//! publisher's account, written by [`ix_publish_pool5_association_roots`]. The circuit key is the
//! one the pool pinned at initialisation,
//! `panzk_zkvm::pool5_joinsplit_poi::pool5_association_sbf_vk` at the depth of the pool's
//! association sets.

use dreggference_wire::pool5_association::{
    accounts as acc, encode_publish, VerifyAssociationArgs, SEED_POOL5_ASSOCIATION,
};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

/// `[SEED_POOL5_ASSOCIATION, pool_id, publisher]`.
pub fn pool5_association_pda(program: &Address, pool_id: &[u8; 32], publisher: &Address) -> (Address, u8) {
    Address::find_program_address(&[SEED_POOL5_ASSOCIATION, pool_id, publisher.as_ref()], program)
}

/// `PUBLISH_POOL5_ASSOCIATION_ROOTS` (`120`): `[publisher (signer, w), pool5, roots (w), system]`.
/// With `revoke_earlier` the account keeps only this pair.
pub fn ix_publish_pool5_association_roots(
    program: &Address,
    publisher: &Address,
    pool5: &Address,
    pool_id: &[u8; 32],
    clean_root: &[u8; 32],
    bad_gap_root: &[u8; 32],
    revoke_earlier: bool,
) -> Instruction {
    let roots = pool5_association_pda(program, pool_id, publisher).0;
    let mut accounts = vec![AccountMeta::new(Address::default(), false); acc::PUBLISH_LEN];
    accounts[acc::PUBLISH_PUBLISHER] = AccountMeta::new(*publisher, true);
    accounts[acc::PUBLISH_POOL5] = AccountMeta::new_readonly(*pool5, false);
    accounts[acc::PUBLISH_ROOTS] = AccountMeta::new(roots, false);
    accounts[acc::PUBLISH_SYSTEM] = AccountMeta::new_readonly(system_program::ID, false);
    Instruction {
        program_id: *program,
        accounts,
        data: encode_publish(clean_root, bad_gap_root, revoke_earlier).to_vec(),
    }
}

/// `VERIFY_POOL5_ASSOCIATION` (`121`): `[writer (signer, w), zk_stage (w), pool5, roots,
/// zk_verifier, instructions sysvar]`. Send it in the transaction of the `EXECUTE_POOL5_JOINSPLIT`
/// whose links `args.links` are.
#[allow(clippy::too_many_arguments)]
pub fn ix_verify_pool5_association(
    program: &Address,
    writer: &Address,
    zk_stage: &Address,
    pool5: &Address,
    roots: &Address,
    verifier: &Address,
    args: &VerifyAssociationArgs,
) -> Instruction {
    let mut accounts = vec![AccountMeta::new(Address::default(), false); acc::VERIFY_LEN];
    accounts[acc::VERIFY_WRITER] = AccountMeta::new(*writer, true);
    accounts[acc::VERIFY_ZK_STAGE] = AccountMeta::new(*zk_stage, false);
    accounts[acc::VERIFY_POOL5] = AccountMeta::new_readonly(*pool5, false);
    accounts[acc::VERIFY_ROOTS] = AccountMeta::new_readonly(*roots, false);
    accounts[acc::VERIFY_ZK_VERIFIER] = AccountMeta::new_readonly(*verifier, false);
    accounts[acc::VERIFY_INSTRUCTIONS] = AccountMeta::new_readonly(crate::instructions_sysvar_address(), false);
    Instruction { program_id: *program, accounts, data: args.encode().to_vec() }
}
