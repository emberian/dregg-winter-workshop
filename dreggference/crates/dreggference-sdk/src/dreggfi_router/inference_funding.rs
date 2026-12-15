// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Inclusion and reserve checks for a Solana Pool5 inference channel.
//! Callers must authenticate the PDA accounts and check the channel nullifier
//! and actual funds at the same bank. The append-only tree alone cannot do so.

use crate::coreceipt_flash::{pool5_asset_vault_pda, pool5_pda};
use dreggference_wire::{
    pool5::{pool5_scope, Pool5AssetVault, Pool5State, POOL5_QUAD_DEPTH},
    pool_spend::{quad_path_root, QuadStep},
};
use solana_address::Address;

/// Deployment and asset selected locally, independently of a worker or opening.
#[derive(Clone, Copy)]
pub struct FundingPool {
    pub program: Address,
    pub pool_id: [u8; 32],
    pub scope: [u8; 32],
    pub asset: [u8; 32],
    pub verifier: Address,
    pub payword_vk: [u8; 32],
}

impl FundingPool {
    pub fn check_genesis(&self, genesis: &[u8; 32]) -> Result<(), &'static str> {
        if pool5_scope(self.program.as_array(), genesis, &self.pool_id) != self.scope {
            return Err("wrong cluster, program or pool scope");
        }
        Ok(())
    }

    /// Check the exact index before hashing. QuadStep::children masks the
    /// position to two bits, and changing the index changes the nullifier.
    pub fn check_opening(
        &self,
        pool_data: &[u8],
        vault_data: &[u8],
        index: u64,
        path: &[QuadStep],
        leaf: &[u8; 32],
        amount: u64,
    ) -> Result<Pool5AssetVault, &'static str> {
        let pool = Pool5State::load(pool_data).ok_or("invalid Pool5 account")?;
        if *pool.pool_id() != self.pool_id
            || pool.bump() != pool5_pda(&self.program, &self.pool_id).1
            || pool.pool_scope(self.program.as_array()) != self.scope
            || pool.verifier_program() != self.verifier.as_array()
            || *pool.payword_vk_digest() != self.payword_vk
            || usize::from(pool.depth()) != POOL5_QUAD_DEPTH
        {
            return Err("unexpected Pool5 deployment or proof parameters");
        }
        if index >= u64::from(pool.next_leaf_index()) || path.len() != POOL5_QUAD_DEPTH {
            return Err("missing channel index or incomplete path");
        }
        for (level, step) in path.iter().enumerate() {
            if step.position != ((index >> (2 * level)) & 3) as u8 {
                return Err("channel path position mismatch");
            }
        }
        if !pool.is_known_root(&quad_path_root(leaf, path)) {
            return Err("unrecognized channel root, refresh the opening");
        }
        let vault = Pool5AssetVault::unpack(vault_data).ok_or("invalid Pool5 asset vault")?;
        if vault.pool_id != self.pool_id
            || vault.asset_mint != self.asset
            || vault.bump != pool5_asset_vault_pda(&self.program, &self.pool_id, &self.asset).1
            || vault.total_inflow.checked_sub(vault.total_outflow) != Some(vault.liability)
            || amount == 0
            || vault.liability < amount
        {
            return Err("wrong or insufficient Pool5 asset reserve");
        }
        Ok(vault)
    }
}
