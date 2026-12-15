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
use dreggference_wire::pool5_payword::Pool5PayWordSettleWitness;
use dreggference_wire::{
    pool5::Pool5AssetVault, pool5_payword::Pool5PayWordChannelTerms, pool_spend::QuadStep,
    protocol::NATIVE_SOL_MINT,
};
use panzk_passkey::prf_custody::FaceIdPrfCustody;
use solana_address::Address;
use spl_token_2022_interface::{
    extension::StateWithExtensions,
    state::{Account, AccountState},
};

/// A worker may collect an earned tick even after expiry, until the
/// payer spends the same leaf. This capability cannot start new service.
pub struct CollectionLease {
    lease: LiveLease,
    root: [u8; 32],
    index: u64,
    path: Vec<QuadStep>,
}
impl CollectionLease {
    #[allow(clippy::too_many_arguments)]
    pub fn prepare(
        &self,
        frame: &[u8],
        expected_tick: u64,
        custody: &FaceIdPrfCustody,
        guardian: [u8; 32],
        salt: [u8; 24],
        route: crate::chain::payword::Route,
        recipients: [Option<&dreggference_sdk::dreggfi_router::WalletPublicDescriptor>; 2],
        first_index: u64,
        tier: dsig_solana_wire::pcs::SolanaSecurityTier,
    ) -> Result<crate::paid_service::SettlementPackage, String> {
        let claim = self.lease.collection_witness(
            frame, self.root, self.index, &self.path, custody, guardian, salt, [0; 32],
        )?;
        if expected_tick == 0 || claim.k != expected_tick {
            return Err("payment differs from retained worker frontier".into());
        }
        self.lease
            .prepare_job(route, &claim, recipients, first_index, tier)
    }
}
pub trait FundingObserver {
    /// Use independently agreed terms and a wallet-supplied private opening.
    /// Returns only the authority to prepare a worker claim.
    #[allow(clippy::too_many_arguments)]
    fn for_collection(
        &self,
        rpc: &mut RpcChainClient,
        min_slot: u64,
        index: u64,
        terms: Pool5PayWordChannelTerms,
        secret: [u8; 32],
        salt: [u8; 24],
        path: &[QuadStep],
    ) -> Result<CollectionLease, String>;

    /// Live service additionally requires an unexpired channel.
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

    /// Reopen an unspent channel at expiry using only payer authority.
    /// The private result can be used for a refund proof, never new work.
    #[allow(clippy::too_many_arguments)]
    fn timeout_witness(
        &self,
        rpc: &mut RpcChainClient,
        min_slot: u64,
        index: u64,
        terms: Pool5PayWordChannelTerms,
        secret: [u8; 32],
        salt: [u8; 24],
        path: &[QuadStep],
        custody: &FaceIdPrfCustody,
        guardian: [u8; 32],
        binding: [u8; 32],
    ) -> Result<(Pool5PayWordSettleWitness, u64), String>;
}

impl FundingObserver for FundingPool {
    fn for_collection(
        &self,
        rpc: &mut RpcChainClient,
        min_slot: u64,
        index: u64,
        terms: Pool5PayWordChannelTerms,
        secret: [u8; 32],
        salt: [u8; 24],
        path: &[QuadStep],
    ) -> Result<CollectionLease, String> {
        let mut root = [0; 32];
        let lease = LiveLease::checked_opening(
            self.scope,
            self.asset,
            index,
            terms,
            secret,
            salt,
            |leaf, nf, amount| {
                let slot = check_bank(self, rpc, min_slot, index, path, leaf, nf, amount)?;
                root = dreggference_wire::pool_spend::quad_path_root(&leaf, path);
                Ok(slot)
            },
        )?;
        Ok(CollectionLease {
            lease,
            root,
            index,
            path: path.to_vec(),
        })
    }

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
        LiveLease::admit_confirmed(
            self.scope,
            self.asset,
            index,
            terms,
            secret,
            salt,
            |leaf, nf, amount| check_bank(self, rpc, min_slot, index, path, leaf, nf, amount),
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn timeout_witness(
        &self,
        rpc: &mut RpcChainClient,
        min_slot: u64,
        index: u64,
        terms: Pool5PayWordChannelTerms,
        secret: [u8; 32],
        salt: [u8; 24],
        path: &[QuadStep],
        custody: &FaceIdPrfCustody,
        guardian: [u8; 32],
        binding: [u8; 32],
    ) -> Result<(Pool5PayWordSettleWitness, u64), String> {
        LiveLease::timeout_confirmed(
            self.scope,
            self.asset,
            index,
            terms,
            secret,
            salt,
            path,
            custody,
            guardian,
            binding,
            |leaf, nf, amount| check_bank(self, rpc, min_slot, index, path, leaf, nf, amount),
        )
    }
}

#[allow(clippy::too_many_arguments)]
fn check_bank(
    pool_spec: &FundingPool,
    rpc: &mut RpcChainClient,
    min_slot: u64,
    index: u64,
    path: &[QuadStep],
    leaf: [u8; 32],
    nf: [u8; 32],
    amount: u64,
) -> Result<u64, String> {
    let genesis = rpc.verify_not_mainnet().map_err(|e| e.to_string())?;
    let genesis: Address = genesis.parse().map_err(|_| "invalid RPC genesis hash")?;
    pool_spec.check_genesis(genesis.as_array())?;
    let floor = min_slot.max(rpc.get_slot().map_err(|e| e.to_string())?);
    let vault_key =
        pool5_asset_vault_pda(&pool_spec.program, &pool_spec.pool_id, &pool_spec.asset).0;
    let mut keys = vec![
        pool5_pda(&pool_spec.program, &pool_spec.pool_id).0,
        vault_key,
        pool5_nullifier_pda(&pool_spec.program, &pool_spec.pool_id, &nf).0,
    ];
    let (token_key, token_bump) =
        pool5_token_vault_pda(&pool_spec.program, &pool_spec.pool_id, &pool_spec.asset);
    let rent = if pool_spec.asset == NATIVE_SOL_MINT {
        rpc.minimum_balance_for_rent_exemption(Pool5AssetVault::LEN)
            .map_err(|e| e.to_string())?
    } else {
        keys.push(token_key);
        0
    };
    let (slot, accounts) = rpc
        .confirmed_accounts(&keys, floor)
        .map_err(|e| e.to_string())?;
    let [Some(pool), Some(reserve), None, token @ ..] = accounts.as_slice() else {
        return Err("missing pool or vault, or channel nullifier already present".into());
    };
    if pool.owner != pool_spec.program || reserve.owner != pool_spec.program {
        return Err("unexpected Pool5 account owner".into());
    }
    let vault = pool_spec.check_opening(&pool.data, &reserve.data, index, path, &leaf, amount)?;
    if pool_spec.asset == NATIVE_SOL_MINT {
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
    Ok(slot)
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
