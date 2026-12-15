// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Read-only lease admission via a trusted localnet/devnet RPC. Confirmed
//! banks can roll back. Recheck on reconnect and retain the last observed
//! slot as the next lower bound. The RPC learns the nullifier PDA and vault
//! queried together, but never the channel secret, salt, terms or path.
use crate::{
    chain::{AccountInfoSummary, ChainClient, RpcChainClient},
    paid_service::LiveLease,
};
use dreggference_sdk::coreceipt_flash::{
    pool5_asset_vault_pda, pool5_nullifier_pda, pool5_pda, pool5_token_vault_pda,
};
pub use dreggference_sdk::dreggfi_router::inference_funding::FundingPool;
use dreggference_wire::{
    pool5::Pool5AssetVault, pool5_payword::Pool5PayWordChannelTerms, pool_spend::QuadStep,
    protocol::NATIVE_SOL_MINT,
};
use solana_address::Address;
use spl_token_2022_interface::{
    extension::StateWithExtensions,
    state::{Account, AccountState},
};

pub trait FundingObserver {
    /// Use independently agreed terms and a wallet-supplied private opening.
    /// Returns the lease and the slot of the single account snapshot.
    #[allow(clippy::too_many_arguments)]
    fn admit(
        &self,
        rpc: &mut RpcChainClient,
        min_slot: u64,
        index: u64,
        terms: Pool5PayWordChannelTerms,
        secret: [u8; 32],
        salt: [u8; 24],
        path: &[QuadStep],
    ) -> Result<(LiveLease, u64), String>;
}

impl FundingObserver for FundingPool {
    fn admit(
        &self,
        rpc: &mut RpcChainClient,
        min_slot: u64,
        index: u64,
        terms: Pool5PayWordChannelTerms,
        secret: [u8; 32],
        salt: [u8; 24],
        path: &[QuadStep],
    ) -> Result<(LiveLease, u64), String> {
        let genesis = rpc.verify_not_mainnet().map_err(|e| e.to_string())?;
        let genesis: Address = genesis.parse().map_err(|_| "invalid RPC genesis hash")?;
        self.check_genesis(genesis.as_array())?;
        let floor = min_slot.max(rpc.get_slot().map_err(|e| e.to_string())?);
        let mut observed = floor;
        let lease = LiveLease::admit_confirmed(
            self.scope,
            self.asset,
            index,
            terms,
            secret,
            salt,
            floor,
            |leaf, nf| {
                let vault_key = pool5_asset_vault_pda(&self.program, &self.pool_id, &self.asset).0;
                let mut keys = vec![
                    pool5_pda(&self.program, &self.pool_id).0,
                    vault_key,
                    pool5_nullifier_pda(&self.program, &self.pool_id, &nf).0,
                ];
                let (token_key, token_bump) =
                    pool5_token_vault_pda(&self.program, &self.pool_id, &self.asset);
                let rent = if self.asset == NATIVE_SOL_MINT {
                    rpc.minimum_balance_for_rent_exemption(Pool5AssetVault::LEN)
                        .map_err(|e| e.to_string())?
                } else {
                    keys.push(token_key);
                    0
                };
                let (slot, accounts) = rpc
                    .confirmed_accounts(&keys, floor)
                    .map_err(|e| e.to_string())?;
                if slot >= terms.expiry_slot {
                    return Err("lease expired at the confirmed bank".into());
                }
                let [Some(pool), Some(reserve), None, token @ ..] = accounts.as_slice() else {
                    return Err(
                        "missing pool or vault, or channel nullifier already present".into(),
                    );
                };
                if pool.owner != self.program || reserve.owner != self.program {
                    return Err("unexpected Pool5 account owner".into());
                }
                let amount = terms
                    .unit_price
                    .checked_mul(terms.max_ticks)
                    .ok_or("invalid amount")?;
                let vault =
                    self.check_opening(&pool.data, &reserve.data, index, path, &leaf, amount)?;
                if self.asset == NATIVE_SOL_MINT {
                    if vault.decimals != 0
                        || vault.token_vault_bump != 0
                        || reserve
                            .lamports
                            .checked_sub(rent)
                            .is_none_or(|v| v < vault.liability)
                    {
                        return Err("insufficient native Pool5 vault balance".into());
                    }
                } else {
                    let [Some(account)] = token else {
                        return Err("missing Pool5 token vault".into());
                    };
                    check_tokens(account, &vault, vault_key, token_bump)?;
                }
                observed = slot;
                Ok(())
            },
        )?;
        Ok((lease, observed))
    }
}

fn check_tokens(
    account: &AccountInfoSummary,
    vault: &Pool5AssetVault,
    authority: Address,
    bump: u8,
) -> Result<(), &'static str> {
    if vault.token_vault_bump != bump
        || (account.owner != spl_token_interface::id()
            && account.owner != spl_token_2022_interface::id())
    {
        return Err("wrong Pool5 token vault bump or program");
    }
    let token = StateWithExtensions::<Account>::unpack(&account.data)
        .map_err(|_| "invalid Pool5 token vault")?
        .base;
    if token.state != AccountState::Initialized
        || token.mint.to_bytes() != vault.asset_mint
        || token.owner != authority
        || token.amount < vault.liability
    {
        return Err("wrong, frozen or insufficient Pool5 token vault");
    }
    Ok(())
}

#[cfg(test)]
mod tests;
