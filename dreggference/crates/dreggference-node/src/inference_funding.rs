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

pub mod deployment;
pub mod deposit;
pub mod wallet;
pub use deployment::Deployment;

/// A worker may collect an earned tick even after expiry, until the
/// payer spends the same leaf. This capability cannot start new service.
pub struct CollectionLease {
    deployment: FundingPool,
    lease: LiveLease,
    root: [u8; 32],
    index: u64,
    path: Vec<QuadStep>,
}
impl CollectionLease {
    /// Bank at which the opening, reserve and unspent status were checked.
    pub fn observed_slot(&self) -> u64 {
        self.lease.reservation_binding().4
    }

    /// Authenticate the route against the independently observed pool.
    pub(crate) fn claim_inputs(
        &self,
        route: crate::chain::payword::Route,
    ) -> Result<(&LiveLease, [u8; 32], &[QuadStep]), String> {
        if route.program != self.deployment.program.to_bytes()
            || route.pool_id != self.deployment.pool_id
            || route.verifier != self.deployment.verifier.to_bytes()
            || self.deployment.payword_vk != crate::chain::payword::sbf_key_digest()
        {
            return Err("collection route differs from observed deployment".into());
        }
        Ok((&self.lease, self.root, &self.path))
    }

    /// The unspent snapshot can restore the payee journal even when expiry
    /// forbids starting a new session. Never expose a live generation handle.
    pub fn recover_worker(
        &self,
        worker: [u8; 32],
        rate: u64,
        journal: &std::path::Path,
    ) -> Result<crate::paid_service::PaidWorker<'static>, String> {
        crate::paid_service::PaidWorker::recover(&self.lease, worker, rate, journal)
    }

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
        let (lease, root, path) = self.claim_inputs(route)?;
        let claim = lease.collection_witness(
            frame, root, self.index, path, custody, guardian, salt, [0; 32],
        )?;
        if expected_tick == 0 || claim.k != expected_tick {
            return Err("payment differs from retained worker frontier".into());
        }
        lease.prepare_job(route, &claim, recipients, first_index, tier, None)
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
            deployment: *self,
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

#[test]
fn worker_claim_survives_restart() {
    use crate::{
        bonsai_engine::{
            meter::{WorkerJournal, WorkerMeter},
            tests::synth_bonsai_model,
        },
        chain::payword::{sbf_key_digest, Route},
        paid_service::{config, PaidWorker},
    };
    use dreggference_sdk::dreggfi_router::DreggFiClientWallet;
    use dreggference_wire::{
        pool5::{pool5_scope, SparsePool5Tree},
        pool5_payword::ShieldedPayWordPayer,
        receipt::sha256,
    };
    use dsig_solana_wire::pcs::SolanaSecurityTier;

    let [payee, buyer] = [10, 11].map(|id| {
        DreggFiClientWallet::from_webauthn_prf([id; 32], None)
            .unwrap()
            .descriptor()
    });
    let custody = FaceIdPrfCustody::from_prf_secret([10; 32]).unwrap();
    let route = Route {
        program: [1; 32],
        pool_id: [2; 32],
        verifier: [3; 32],
        vk: [4; 32],
        recipient: [5; 32],
        recipient_token: None,
        memo_hash: [0; 32],
    };
    let scope = pool5_scope(&route.program, &[6; 32], &route.pool_id);
    let asset = [7; 32];
    let mut buyer_chain = ShieldedPayWordPayer::new(
        [8; 32],
        scope,
        5,
        2,
        500,
        payee.owner_root,
        buyer.owner_root,
    )
    .unwrap();
    let terms = *buyer_chain.terms();
    let secret = [9; 32];
    let salt = [10; 24];
    let leaf = terms.channel_note(asset, 10, &secret, salt).commitment();
    let mut tree = SparsePool5Tree::new(12).unwrap();
    let (idx, root) = tree.insert(leaf).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let journal = dir.path().join("worker");
    let output = dir.path().join("claim");
    let received = |slot| CollectionLease {
        lease: LiveLease::checked_opening(
            scope,
            asset,
            idx.into(),
            terms,
            secret,
            salt,
            |cm, _, amount| {
                assert_eq!((cm, amount), (leaf, 10));
                Ok(slot)
            },
        )
        .unwrap(),
        deployment: FundingPool {
            program: Address::new_from_array(route.program),
            pool_id: route.pool_id,
            scope,
            asset,
            verifier: Address::new_from_array(route.verifier),
            payword_vk: sbf_key_digest(),
        },
        index: idx.into(),
        root,
        path: tree.opening(idx).unwrap().0,
    };
    let (digest, frame) = {
        let mut meter = WorkerMeter::open(
            scope,
            leaf,
            asset,
            payee.owner_root,
            2,
            terms,
            &secret,
            salt,
            WorkerJournal::Create(&journal),
        )
        .unwrap();
        let model = synth_bonsai_model(false, &mut 12345);
        let mut generation = meter.generation(&model, &config(), &[1, 2], 65536).unwrap();
        meter.offer(400).unwrap();
        let (_, bytes) = generation.respond(&mut meter, [51; 32], 400).unwrap();
        (
            sha256(&[&bytes]),
            buyer_chain.issue_tick(1).unwrap().to_wire_bytes(),
        )
    };
    // Crash before ACK. A changed independent receipt must not earn a tick.
    {
        let mut restored = received(401)
            .recover_worker(payee.owner_root, 2, &journal)
            .unwrap();
        assert!(restored.reconcile_payment(&frame, 1, [0; 32]).is_err());
        assert_eq!(restored.voucher().tick, 0);
        assert!(restored.reconcile_payment(&frame, 1, digest).unwrap());
    }
    // Start another response, lose the original ACK and leave the buyer offline.
    {
        let mut meter = WorkerMeter::open(
            scope,
            leaf,
            asset,
            payee.owner_root,
            2,
            terms,
            &secret,
            salt,
            WorkerJournal::ResumeAt(&journal, 1),
        )
        .unwrap();
        let model = synth_bonsai_model(false, &mut 12345);
        let mut generation = meter.generation(&model, &config(), &[1, 2], 65536).unwrap();
        let offer = meter.offer(403).unwrap();
        drop(meter);
        let mut meter = WorkerMeter::open(
            scope,
            leaf,
            asset,
            payee.owner_root,
            2,
            terms,
            &secret,
            salt,
            WorkerJournal::ResumeAt(&journal, 1),
        )
        .unwrap();
        // Saved-offer validation has no cache path and requires no replay.
        let registered = crate::bonsai_engine::StapledReplayModel::commit(&model)
            .unwrap()
            .model_commitment();
        let retry = |prompt: &[u32], root, slot| {
            meter.registered_offer(&model, &config(), prompt, 65536, root, slot)
        };
        assert!(retry(&[2, 1], registered, 403).is_err());
        assert!(retry(&[1, 2], [0; 32], 403).is_err());
        assert!(retry(&[1, 2], registered, 500).is_err());
        assert_eq!(retry(&[1, 2], registered, 403).unwrap(), offer);
        generation.respond(&mut meter, [52; 32], 403).unwrap();
    }
    let claim =
        |worker: &PaidWorker<'_>, receipt: &CollectionLease, payment_digest, payout_salt| {
            worker.prepare_claim(
                receipt,
                1,
                payment_digest,
                &custody,
                [0; 32],
                payout_salt,
                route,
                [Some(&payee), Some(&buyer)],
                1,
                SolanaSecurityTier::Everyday80,
                &output,
                None,
            )
        };
    let original = {
        let receipt = received(500);
        let direct = |route| {
            receipt.prepare(
                &frame,
                1,
                &custody,
                [0; 32],
                [12; 24],
                route,
                [Some(&payee), Some(&buyer)],
                1,
                SolanaSecurityTier::Everyday80,
            )
        };
        for changed in [
            Route {
                program: [21; 32],
                ..route
            },
            Route {
                pool_id: [22; 32],
                ..route
            },
            Route {
                verifier: [23; 32],
                ..route
            },
        ] {
            assert_eq!(
                direct(changed).err().as_deref(),
                Some("collection route differs from observed deployment")
            );
        }
        direct(route).unwrap().job.verify().unwrap();
        let mut worker = receipt
            .recover_worker(payee.owner_root, 2, &journal)
            .unwrap();
        let pending = worker.pending_response().unwrap();
        assert!(worker.reconcile_payment(&frame, 1, [0; 32]).is_err());
        assert!(!worker.reconcile_payment(&frame, 1, digest).unwrap());
        assert_eq!(pending, worker.pending_response().unwrap());
        assert!(claim(&worker, &received(499), digest, [12; 24]).is_err());
        assert!(claim(&worker, &receipt, [0; 32], [12; 24]).is_err());
        assert!(!output.exists());
        let package = claim(&worker, &receipt, digest, [12; 24]).unwrap();
        serde_json::to_vec(&package).unwrap()
    };
    let receipt = received(501);
    let worker = receipt
        .recover_worker(payee.owner_root, 2, &journal)
        .unwrap();
    assert!(claim(&worker, &receipt, digest, [13; 24]).is_err());
    let retry = claim(&worker, &receipt, digest, [12; 24]).unwrap();
    assert_eq!(original, serde_json::to_vec(&retry).unwrap());
}
