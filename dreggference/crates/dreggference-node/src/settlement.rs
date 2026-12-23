// SPDX-License-Identifier: AGPL-3.0-or-later
//! One settlement interface over every layer a `UserVault` can live on.
//!
//! [`SettlementBackend`] is what a payer, a payee or a challenger needs from a settlement layer:
//! open and fund a vault, open a channel to any payee, settle a Merkle `PayWord` voucher, close,
//! and slash a bonded operator for a receipt it signed falsely. Both implementations drive the
//! same vault state machine ([`dreggference_wire::pay_channel`], which is `dregg_tab::vault`) and
//! the same column-scan verifier ([`dreggference_wire::scan_slash`]):
//! * [`SolanaSettlementBackend`] sends `dreggference-program` instructions through any
//!   [`ChainClient`] (JSON-RPC, or the in-process VM of the `litesvm-harness` feature), for SOL
//!   vaults or the vaults of one SPL / Token-2022 mint.
//! * [`SpinedSettlementBackend`] sends vault and bond operations to a `panzk-spined` daemon over
//!   TCP and makes no Solana call.
//!
//! The streaming side is the same for both: the payer emits `DTIK0001` frames from
//! [`channel_payer`], the payee checks them with [`channel_verifier`], and whatever tick the
//! payee has reached settles with one [`SettlementBackend::settle`].

use std::net::SocketAddr;

use dreggference_sdk::bond_dispute::{ix_stream_receipt_sig, ix_worker_receipt_client_sig};
use dreggference_sdk::pay_channel::{
    ix_close_pay_channel, ix_close_vault, ix_open_pay_channel, ix_open_vault,
    ix_request_channel_close, ix_settle_pay_channel, ix_top_up_vault, ix_withdraw_vault_free,
    pay_channel_pda, user_vault_pda, ChannelPayees,
};
use dreggference_sdk::pq_receipt::{
    ix_close_mldsa_receipt_job, ix_open_mldsa_receipt_job, ix_step_mldsa_receipt_job_all,
    ixs_write_mldsa_receipt_job, mldsa_job_pda,
};
use dreggference_sdk::pq_tab::TabToken;
use dreggference_sdk::scan_slash::{
    ix_create_scan_evidence_account, ix_init_scan_evidence, ix_instant_scan_column_slash,
    ix_write_scan_evidence, scan_evidence_account_len, scan_evidence_payload,
};
use dreggference_sdk::{ix_compute_unit_limit, token_2022_program_address};
use dreggference_wire::pay_channel::{
    ChannelTerms, OpenVaultArgs, PayChannel, SettleChannelArgs, Settlement, UserVault, VaultError,
    CHANNEL_CLOSE_GRACE_SLOTS,
};
use dreggference_wire::pq_receipt::{
    job_state, MldsaJobHeader, MldsaJobKind, PqAttestation, MAX_STEP_ROWS,
};
use dreggference_wire::protocol::NATIVE_SOL_MINT;
use dreggference_wire::receipt::{sha256, OpenBondDisputeArgs, TabPayerProof};
use dreggference_wire::scan_slash::SCAN_COMMIT_MIN_AGE_SLOTS;
use dreggference_wire::tab_voucher::merkle::{keccak256_block104, MerkleTabVoucher};
use panzk_zkvm::bushel_host::{
    host_bound_message, principal_account, BondOp, BondOutcome, Digest50, OperatorBond,
    PrincipalId, ScanSlashClaim, ServedModel, SignedBondOp, SignedVaultOp, VaultOp, VaultOutcome,
    VAULT_CLOSE_GRACE_ERAS,
};
use panzk_zkvm::spined::{SpineRpcClient, SpinedError, MLDSA44_AUTH_CONTEXT};
use dsig_mldsa::{ml_dsa_sign_deterministic, MlDsaSigningKey};
use solana_address::Address;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_program_pack::Pack;
use solana_signer::Signer;
use spl_token_2022_interface::state::Mint;
use thiserror::Error;

use crate::chain::{derive_ata, missing_ata_ixs, ChainClient, ChainError};

pub use dreggference_wire::pay_channel::{channel_payer, channel_verifier, release_commitment};

/// A 32-byte account, vault or channel id, in the layer's own naming.
pub type Id32 = [u8; 32];

#[derive(Debug, Error)]
pub enum SettlementError {
    #[error("solana: {0}")]
    Chain(#[from] ChainError),
    #[error("spine: {0}")]
    Spine(#[from] SpinedError),
    #[error("vault state machine: {0:?}")]
    State(VaultError),
    #[error("no such {0}")]
    Missing(&'static str),
    #[error("unexpected answer: {0}")]
    Unexpected(&'static str),
}

impl From<VaultError> for SettlementError {
    fn from(e: VaultError) -> Self {
        Self::State(e)
    }
}

impl From<std::io::Error> for SettlementError {
    fn from(e: std::io::Error) -> Self {
        Self::Spine(SpinedError::from(e))
    }
}

/// The `Ed25519` signatures the Solana program's receipt gate checks beside the `ML-DSA-44`
/// attestation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClassicalReceiptSigs {
    /// The client's, over its query authorization.
    pub client_qauth: [u8; 64],
    /// The worker's, over the receipt attestation; `None` for a `DRGCHN/SRCPT/v2` receipt.
    pub worker_attest: Option<[u8; 64]>,
    /// Opens the receipt's `tab` to the payer the finder share goes to. `None` for a receipt
    /// billed to no tab, whose slash goes to the treasury whole.
    pub tab_payer: Option<TabPayerProof>,
}

/// A receipt its operator signed and the scan opening of one output cell it commits to falsely,
/// as every layer's slash takes it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InstantSlash {
    /// The receipt (whose `worker` is the operator's account on the layer) and what locates its
    /// matrix in the model. Carries no `b*` opening.
    pub dispute: OpenBondDisputeArgs,
    /// The operator's `ML-DSA-44` key and its signature over the receipt's attestation.
    pub attestation: PqAttestation,
    /// [`dreggference_wire::scan_slash::host::build_opening`] of the false cell.
    pub opening: Vec<u8>,
    /// Needed on Solana only.
    pub classical: Option<ClassicalReceiptSigs>,
}

/// A settlement layer, as one party (a payer, a payee, a challenger, or all three) uses it.
pub trait SettlementBackend {
    /// The layer's id: the `settle_dom` of every vault on it.
    fn settle_dom(&self) -> Id32;
    /// This party's account on the layer: the owner of the vaults it opens, and what a payer
    /// names as `payee` to pay it.
    fn account(&self) -> Id32;
    /// The id the vault `(owner, nonce)` has on this layer.
    fn vault_id(&self, owner: &Id32, nonce: &Id32) -> Id32;
    /// The layer's clock, in the unit of [`Self::close_grace`].
    fn now(&mut self) -> Result<u64, SettlementError>;
    /// How long a payee has to settle after a close request.
    fn close_grace(&self) -> u64;
    /// What `account` holds outside any vault, in the unit vaults of this backend count.
    fn balance(&mut self, account: &Id32) -> Result<u64, SettlementError>;

    fn vault(&mut self, vault_id: &Id32) -> Result<Option<UserVault>, SettlementError>;
    fn channel(&mut self, vault_id: &Id32, channel_id: &Id32) -> Result<Option<PayChannel>, SettlementError>;

    /// Open this party's vault `nonce` with `deposit`; returns its id.
    fn open_vault(&mut self, nonce: Id32, deposit: u64) -> Result<Id32, SettlementError>;
    fn top_up(&mut self, vault_id: &Id32, amount: u64) -> Result<(), SettlementError>;
    /// Take `amount` of the vault's free balance; never blocked by open channels.
    fn withdraw_free(&mut self, vault_id: &Id32, amount: u64) -> Result<(), SettlementError>;
    /// Close a vault with no open channel; returns the balance refunded.
    fn close_vault(&mut self, vault_id: &Id32) -> Result<u64, SettlementError>;
    fn open_channel(&mut self, vault_id: &Id32, terms: &ChannelTerms) -> Result<(), SettlementError>;
    /// Settle `voucher` (a cold voucher: it carries its chain's path). With `release` the
    /// channel closes and the rest of its reservation returns to the vault. Anyone may call.
    fn settle(
        &mut self,
        vault_id: &Id32,
        channel_id: &Id32,
        voucher: &MerkleTabVoucher,
        release: Option<Id32>,
    ) -> Result<Settlement, SettlementError>;
    fn request_close(&mut self, vault_id: &Id32, channel_id: &Id32) -> Result<(), SettlementError>;
    /// Close a channel whose grace has passed; returns what went back to the vault.
    fn close_channel(&mut self, vault_id: &Id32, channel_id: &Id32) -> Result<u64, SettlementError>;

    /// Slash the bonded operator that signed `evidence`'s receipt and take the bounty, which is
    /// returned. The operator takes no part and nothing of its bond is held while the layer
    /// judges; a receipt the operator computed correctly is refused.
    fn submit_instant_slash(&mut self, evidence: &InstantSlash) -> Result<u64, SettlementError>;
}

// -----------------------------------------------------------------------------------------------
// Solana
// -----------------------------------------------------------------------------------------------

/// Vaults of `dreggference-program`, as `signer`: SOL vaults, or the vaults of one SPL /
/// Token-2022 mint. A token vault moves tokens through associated token accounts: the signer's
/// for its own deposits and withdrawals, and for a settlement those of the payee, the treasury
/// and the split recipient, which a settlement creates (paid by the signer) when missing.
pub struct SolanaSettlementBackend<C: ChainClient> {
    pub client: C,
    program: Address,
    signer: Keypair,
    /// The mint new vaults hold and [`SettlementBackend::balance`] counts, with its decimals;
    /// `None` for SOL.
    mint: Option<(TabToken, u8)>,
}

impl<C: ChainClient> SolanaSettlementBackend<C> {
    /// A backend whose vaults hold SOL.
    pub fn new(client: C, program: Address, signer: Keypair) -> Self {
        Self { client, program, signer, mint: None }
    }

    /// A backend whose vaults hold `mint`, an SPL or Token-2022 mint (`USDC`, `$DREGG`). Its
    /// token program and decimals are read from the mint account.
    pub fn with_mint(client: C, program: Address, signer: Keypair, mint: Address) -> Result<Self, SettlementError> {
        let token_program = client.get_account_owner(&mint)?.ok_or(SettlementError::Missing("mint"))?;
        let data = client.get_account_data(&mint)?.ok_or(SettlementError::Missing("mint"))?;
        let decimals = data
            .get(..Mint::LEN)
            .and_then(|state| Mint::unpack(state).ok())
            .ok_or(SettlementError::Unexpected("mint account does not decode"))?
            .decimals;
        Ok(Self { client, program, signer, mint: Some((TabToken { mint, token_program }, decimals)) })
    }

    fn send(&mut self, ix: Instruction) -> Result<(), SettlementError> {
        self.client.send_and_confirm(&[ix], &self.signer, &[&self.signer])?;
        Ok(())
    }

    fn loaded(&mut self, vault_id: &Id32) -> Result<UserVault, SettlementError> {
        self.vault(vault_id)?.ok_or(SettlementError::Missing("vault"))
    }

    /// The mint and token program of `vault`; `None` for a SOL vault.
    fn token_of(&self, vault: &UserVault) -> Result<Option<TabToken>, SettlementError> {
        if vault.asset == NATIVE_SOL_MINT {
            return Ok(None);
        }
        if let Some((token, _)) = self.mint.filter(|(token, _)| token.mint.to_bytes() == vault.asset) {
            return Ok(Some(token));
        }
        let mint = Address::new_from_array(vault.asset);
        let token_program = self.client.get_account_owner(&mint)?.ok_or(SettlementError::Missing("mint"))?;
        Ok(Some(TabToken { mint, token_program }))
    }

    /// The token side of an owner or funder instruction on `vault`: its mint and the signer's
    /// token account.
    fn signer_token(&self, vault: &UserVault) -> Result<Option<(TabToken, Address)>, SettlementError> {
        let owner = self.signer.pubkey();
        Ok(self.token_of(vault)?.map(|token| (token, derive_ata(&owner, &token.mint, &token.token_program))))
    }

    fn matching_mldsa_job(
        &self,
        job_address: &Address,
        worker: &Address,
        digest: &[u8; 32],
    ) -> Result<Option<MldsaJobHeader>, SettlementError> {
        let Some(data) = self.client.get_account_data(job_address)? else {
            return Ok(None);
        };
        let header = MldsaJobHeader::unpack(&data)
            .ok_or(SettlementError::Unexpected("ML-DSA-44 job account does not decode"))?;
        if header.kind != MldsaJobKind::StreamReceipt
            || header.owner != self.signer.pubkey().to_bytes()
            || header.operator != worker.to_bytes()
            || header.receipt_digest != *digest
            || header.cluster_genesis != [0u8; 32]
        {
            return Err(SettlementError::Unexpected(
                "existing ML-DSA-44 job does not match this receipt and challenger",
            ));
        }
        Ok(Some(header))
    }

    /// Open or resume the challenger-owned verification job. Writes are idempotent while the job
    /// is `WRITING`; a `RUNNING` or `ACCEPTED` job must never be reopened or have its cursor reset.
    fn drive_mldsa_job(
        &mut self,
        worker: &Address,
        digest: &[u8; 32],
        attestation: &PqAttestation,
    ) -> Result<(), SettlementError> {
        let challenger = self.signer.pubkey();
        let job_address = mldsa_job_pda(&self.program, digest, &challenger);
        let mut state = match self.matching_mldsa_job(&job_address, worker, digest)? {
            Some(header) => header.state,
            None => {
                self.send(ix_open_mldsa_receipt_job(&self.program, &challenger, worker, digest))?;
                job_state::WRITING
            }
        };
        if state == job_state::WRITING {
            for ix in ixs_write_mldsa_receipt_job(
                &self.program,
                &challenger,
                digest,
                attestation,
            ) {
                self.send(ix)?;
            }
        }

        let mut steps = 0u8;
        loop {
            match state {
                job_state::ACCEPTED => return Ok(()),
                job_state::REJECTED => {
                    self.send(ix_close_mldsa_receipt_job(&self.program, &challenger, digest))?;
                    return Err(SettlementError::Unexpected("the attestation is not the operator's"));
                }
                job_state::WRITING | job_state::RUNNING if steps < MAX_STEP_ROWS => {
                    let step = ix_step_mldsa_receipt_job_all(
                        &self.program,
                        &challenger,
                        worker,
                        digest,
                    );
                    self.client.send_and_confirm(
                        &[ix_compute_unit_limit(1_400_000), step],
                        &self.signer,
                        &[&self.signer],
                    )?;
                    steps += 1;
                    state = self
                        .matching_mldsa_job(&job_address, worker, digest)?
                        .ok_or(SettlementError::Missing("ML-DSA-44 job"))?
                        .state;
                }
                _ => {
                    self.send(ix_close_mldsa_receipt_job(&self.program, &challenger, digest))?;
                    return Err(SettlementError::Unexpected("ML-DSA-44 job did not finish"));
                }
            }
        }
    }
}

/// `SETTLE_PAY_CHANNEL` of `args` on the channel `(vault_address, channel_id)`, for a token vault
/// preceded by the creation of each recipient token account it may pay that does not exist yet,
/// funded by `fee_payer` (GLM-PE-U-7). The program pays a token settlement only into existing
/// token accounts owned by the payee, the treasury and the split recipient, so the first USDC
/// settlement to a payee that never held USDC would revert without them. A treasury account is
/// created only when the vault pays a fee (not on a `$DREGG` vault) and a split recipient's only
/// when the channel splits. `channel` is the channel as it is on chain before this settlement.
/// One builder for every path that settles: the vault CLI, a payee's watcher, the backend.
#[allow(clippy::too_many_arguments)]
pub fn settle_pay_channel_ixs<C: ChainClient + ?Sized>(
    chain: &C,
    program: &Address,
    fee_payer: &Address,
    vault_address: &Address,
    vault: &UserVault,
    channel_id: &Id32,
    channel: &PayChannel,
    cfg: &dreggference_wire::protocol::ProtocolConfig,
    token: Option<TabToken>,
    args: &SettleChannelArgs,
) -> Result<Vec<Instruction>, ChainError> {
    let payee = Address::new_from_array(channel.payee);
    let treasury = Address::new_from_array(cfg.builder_treasury);
    let split = (channel.split_bps != 0).then(|| Address::new_from_array(channel.split_recipient));
    // A token vault pays each recipient at its associated token account.
    let pays = |wallet: Address| token.map_or(wallet, |t| derive_ata(&wallet, &t.mint, &t.token_program));
    let payees = ChannelPayees {
        owner: Address::new_from_array(vault.owner),
        payee: pays(payee),
        treasury: pays(treasury),
        split: split.map(pays),
        payee_authority: payee,
    };
    let settle = ix_settle_pay_channel(program, vault_address, channel_id, &payees, args, token);
    let Some(t) = token else {
        return Ok(vec![settle]);
    };
    let mut wallets = vec![payee];
    if vault.asset != cfg.dregg_mint && cfg.treasury_bps != 0 {
        wallets.push(treasury);
    }
    wallets.extend(split);
    // No explicit compute limit: the default budget grows by 200k CU per instruction.
    let mut ixs = missing_ata_ixs(chain, fee_payer, &t.mint, &t.token_program, &wallets)?;
    ixs.push(settle);
    Ok(ixs)
}

impl<C: ChainClient> SettlementBackend for SolanaSettlementBackend<C> {
    fn settle_dom(&self) -> Id32 {
        self.program.to_bytes()
    }

    fn account(&self) -> Id32 {
        self.signer.pubkey().to_bytes()
    }

    fn vault_id(&self, owner: &Id32, nonce: &Id32) -> Id32 {
        user_vault_pda(&self.program, &Address::new_from_array(*owner), nonce).0.to_bytes()
    }

    fn now(&mut self) -> Result<u64, SettlementError> {
        Ok(self.client.get_slot()?)
    }

    fn close_grace(&self) -> u64 {
        CHANNEL_CLOSE_GRACE_SLOTS
    }

    fn balance(&mut self, account: &Id32) -> Result<u64, SettlementError> {
        let account = Address::new_from_array(*account);
        let Some((token, _)) = self.mint else {
            return Ok(self.client.get_lamports(&account)?);
        };
        let token_account = derive_ata(&account, &token.mint, &token.token_program);
        if self.client.get_account_data(&token_account)?.is_none() {
            return Ok(0);
        }
        Ok(self.client.get_token_balance(&token_account)?)
    }

    fn vault(&mut self, vault_id: &Id32) -> Result<Option<UserVault>, SettlementError> {
        let data = self.client.get_account_data(&Address::new_from_array(*vault_id))?;
        Ok(data.as_deref().and_then(UserVault::unpack))
    }

    fn channel(&mut self, vault_id: &Id32, channel_id: &Id32) -> Result<Option<PayChannel>, SettlementError> {
        let vault = Address::new_from_array(*vault_id);
        let address = pay_channel_pda(&self.program, &vault, channel_id).0;
        let data = self.client.get_account_data(&address)?;
        Ok(data.as_deref().and_then(PayChannel::unpack))
    }

    fn open_vault(&mut self, nonce: Id32, deposit: u64) -> Result<Id32, SettlementError> {
        let owner = self.signer.pubkey();
        let (decimals, token) = match self.mint {
            None => (9, None),
            Some((token, decimals)) => {
                (decimals, Some((token, derive_ata(&owner, &token.mint, &token.token_program))))
            }
        };
        let args = OpenVaultArgs { nonce, deposit, decimals };
        self.send(ix_open_vault(&self.program, &owner, &args, token))?;
        Ok(self.vault_id(&owner.to_bytes(), &nonce))
    }

    fn top_up(&mut self, vault_id: &Id32, amount: u64) -> Result<(), SettlementError> {
        let state = self.loaded(vault_id)?;
        let token = self.signer_token(&state)?;
        let vault = Address::new_from_array(*vault_id);
        self.send(ix_top_up_vault(&self.program, &self.signer.pubkey(), &vault, amount, token))
    }

    fn withdraw_free(&mut self, vault_id: &Id32, amount: u64) -> Result<(), SettlementError> {
        let state = self.loaded(vault_id)?;
        let token = self.signer_token(&state)?;
        let vault = Address::new_from_array(*vault_id);
        self.send(ix_withdraw_vault_free(&self.program, &self.signer.pubkey(), &vault, amount, token))
    }

    fn close_vault(&mut self, vault_id: &Id32) -> Result<u64, SettlementError> {
        let state = self.loaded(vault_id)?;
        let refund = state.close()?;
        let token = self.signer_token(&state)?;
        let vault = Address::new_from_array(*vault_id);
        self.send(ix_close_vault(&self.program, &self.signer.pubkey(), &vault, token))?;
        Ok(refund)
    }

    fn open_channel(&mut self, vault_id: &Id32, terms: &ChannelTerms) -> Result<(), SettlementError> {
        let vault = Address::new_from_array(*vault_id);
        self.send(ix_open_pay_channel(&self.program, &self.signer.pubkey(), &vault, terms))
    }

    fn settle(
        &mut self,
        vault_id: &Id32,
        channel_id: &Id32,
        voucher: &MerkleTabVoucher,
        release: Option<Id32>,
    ) -> Result<Settlement, SettlementError> {
        let mut vault = self.loaded(vault_id)?;
        let mut channel = self
            .channel(vault_id, channel_id)?
            .ok_or(SettlementError::Missing("channel"))?;
        if release.is_some() && self.signer.pubkey().to_bytes() != channel.payee {
            return Err(SettlementError::Unexpected("only the channel's payee may settle with its release"));
        }
        let cfg = self.client.fetch_config(&self.program)?;
        let token = self.token_of(&vault)?;
        let before = channel;
        // The program runs this same transition; running it here first gives the outcome and
        // keeps a voucher the program would refuse from costing a transaction.
        let fee_bps = if vault.asset == cfg.dregg_mint { 0 } else { cfg.treasury_bps };
        let settled = vault.settle(
            vault_id,
            &mut channel,
            voucher.tick,
            &voucher.preimage,
            voucher.path(),
            release.as_ref(),
            fee_bps,
            keccak256_block104,
        )?;
        let args = SettleChannelArgs::new(voucher.tick, voucher.preimage, release, voucher.path())
            .ok_or(SettlementError::Unexpected("voucher path longer than a segment allows"))?;
        let address = Address::new_from_array(*vault_id);
        let ixs = settle_pay_channel_ixs(
            &self.client,
            &self.program,
            &self.signer.pubkey(),
            &address,
            &vault,
            channel_id,
            &before,
            &cfg,
            token,
            &args,
        )?;
        self.client.send_and_confirm(&ixs, &self.signer, &[&self.signer])?;
        Ok(settled)
    }

    fn request_close(&mut self, vault_id: &Id32, channel_id: &Id32) -> Result<(), SettlementError> {
        let vault = Address::new_from_array(*vault_id);
        self.send(ix_request_channel_close(&self.program, &self.signer.pubkey(), &vault, channel_id))
    }

    fn close_channel(&mut self, vault_id: &Id32, channel_id: &Id32) -> Result<u64, SettlementError> {
        let vault = self.loaded(vault_id)?;
        let channel = self
            .channel(vault_id, channel_id)?
            .ok_or(SettlementError::Missing("channel"))?;
        let released = channel.unsettled()?;
        let address = Address::new_from_array(*vault_id);
        let owner = Address::new_from_array(vault.owner);
        self.send(ix_close_pay_channel(&self.program, &address, channel_id, &owner))?;
        Ok(released)
    }

    /// Proves the operator's `ML-DSA-44` attestation in a job of this signer's, stages the
    /// evidence in an account of this signer's, waits out the evidence's minimum age, and judges
    /// it with one `INSTANT_SCAN_COLUMN_SLASH`. The finder share arrives in the `$DREGG`
    /// associated token account of the payer of the receipt's tab; the return value is what
    /// that account gained.
    fn submit_instant_slash(&mut self, evidence: &InstantSlash) -> Result<u64, SettlementError> {
        let dispute = &evidence.dispute;
        let sigs = evidence.classical.ok_or(SettlementError::Missing("Ed25519 receipt signatures"))?;
        let receipt_sig = match (dispute.worker_binding, sigs.worker_attest) {
            (Some(_), _) => ix_worker_receipt_client_sig(dispute, &sigs.client_qauth),
            (None, Some(worker_sig)) => ix_stream_receipt_sig(
                &dispute.receipt,
                &worker_sig,
                &dispute.client_pubkey,
                dispute.min_slot,
                &sigs.client_qauth,
            ),
            (None, None) => return Err(SettlementError::Missing("worker Ed25519 signature")),
        };
        let payload = scan_evidence_payload(dispute, &evidence.opening)
            .ok_or(SettlementError::Unexpected("evidence does not frame"))?;
        let challenger = self.signer.pubkey();
        let worker = Address::new_from_array(dispute.receipt.worker);
        let digest = dispute.receipt_digest(sha256);

        self.drive_mldsa_job(&worker, &digest, &evidence.attestation)?;

        let staged = Keypair::new();
        let space = scan_evidence_account_len(&payload);
        let rent = self.client.minimum_balance_for_rent_exemption(space)?;
        self.client.send_and_confirm(
            &[
                ix_create_scan_evidence_account(&self.program, &challenger, &staged.pubkey(), rent, space),
                ix_init_scan_evidence(&self.program, &challenger, &staged.pubkey()),
            ],
            &self.signer,
            &[&self.signer, &staged],
        )?;
        let judgeable = self.client.get_slot()?.saturating_add(SCAN_COMMIT_MIN_AGE_SLOTS);
        for ix in ix_write_scan_evidence(&self.program, &challenger, &staged.pubkey(), &payload) {
            self.send(ix)?;
        }
        self.client.wait_for_slot(judgeable)?;

        let cfg = self.client.fetch_config(&self.program)?;
        let mint = Address::new_from_array(cfg.dregg_mint);
        let token_program = token_2022_program_address();
        let finder = sigs.tab_payer.map(|proof| Address::new_from_array(*proof.payer()));
        let bounty_account = derive_ata(&finder.unwrap_or(challenger), &mint, &token_program);
        let treasury = derive_ata(&Address::new_from_array(cfg.builder_treasury), &mint, &token_program);
        let before = match finder {
            Some(_) => self.client.get_token_balance(&bounty_account)?,
            None => 0,
        };
        let slash = ix_instant_scan_column_slash(
            &self.program,
            &challenger,
            &staged.pubkey(),
            dispute,
            sigs.tab_payer.as_ref(),
            &bounty_account,
            &treasury,
            &mint,
        );
        self.client.send_and_confirm(
            &[ix_compute_unit_limit(1_400_000), receipt_sig, slash],
            &self.signer,
            &[&self.signer],
        )?;
        match finder {
            Some(_) => Ok(self.client.get_token_balance(&bounty_account)?.saturating_sub(before)),
            None => Ok(0),
        }
    }
}

// -----------------------------------------------------------------------------------------------
// panzk-spined
// -----------------------------------------------------------------------------------------------

/// The vault and bond ledgers of a `panzk-spined` daemon, as one enrolled principal. Each call
/// opens its own connection.
pub struct SpinedSettlementBackend {
    daemon: SocketAddr,
    settle_dom: Id32,
    principal: PrincipalId,
    key: MlDsaSigningKey,
}

impl SpinedSettlementBackend {
    /// `settle_dom` is the daemon's genesis `chain_id`; `key` is the `ML-DSA-44` signing key
    /// whose verifying key `principal` is enrolled with.
    pub fn new(daemon: SocketAddr, settle_dom: Id32, principal: PrincipalId, key: MlDsaSigningKey) -> Self {
        Self { daemon, settle_dom, principal, key }
    }

    fn client(&self) -> Result<SpineRpcClient, SettlementError> {
        Ok(SpineRpcClient::connect(self.daemon)?)
    }

    /// This principal's signature on `message`, made for this daemon.
    fn tag(&self, message: &Digest50) -> Result<Vec<u8>, SettlementError> {
        ml_dsa_sign_deterministic(&self.key, &host_bound_message(&self.settle_dom, message), MLDSA44_AUTH_CONTEXT)
            .ok_or(SettlementError::Unexpected("ML-DSA-44 signing failed"))
    }

    /// Sign `op` at this principal's next sequence number and submit it.
    pub fn submit(&mut self, op: VaultOp) -> Result<VaultOutcome, SettlementError> {
        let mut client = self.client()?;
        let signed = if op.needs_authority() {
            let seq = client.query_vault_nonce(self.principal)?;
            let tag = self.tag(&SignedVaultOp::message_of(self.principal, seq, &op))?;
            SignedVaultOp { principal: self.principal, seq, op, tag }
        } else {
            SignedVaultOp::open(op)
        };
        Ok(client.vault_op(&signed)?)
    }

    /// Sign a bond operation at this principal's next sequence number and submit it.
    pub fn submit_bond(&mut self, op: BondOp) -> Result<BondOutcome, SettlementError> {
        let mut client = self.client()?;
        let seq = client.query_vault_nonce(self.principal)?;
        let bytes = op.bytes().ok_or(SettlementError::Unexpected("bond operation too long to frame"))?;
        let tag = self.tag(&SignedBondOp::message_of(self.principal, seq, &bytes))?;
        Ok(client.bond_op(&SignedBondOp { principal: self.principal, seq, op, tag })?)
    }

    /// Move `amount` of this principal's balance into its operator bond, pinning the hash of
    /// its `ML-DSA-44` receipt key and the model it serves. Returns the bonded total.
    pub fn bond_operator(
        &mut self,
        amount: u64,
        mldsa44_pk_hash: Id32,
        model: ServedModel,
    ) -> Result<u64, SettlementError> {
        match self.submit_bond(BondOp::Bond { amount, mldsa44_pk_hash, model })? {
            BondOutcome::Bonded { bonded } => Ok(bonded),
            _ => Err(SettlementError::Unexpected("outcome of Bond")),
        }
    }

    /// The bond of the operator `account`, if it holds one.
    pub fn operator_bond(&mut self, account: &Id32) -> Result<Option<OperatorBond>, SettlementError> {
        Ok(self.client()?.query_operator_bond(account)?)
    }

    fn done(&mut self, op: VaultOp) -> Result<(), SettlementError> {
        match self.submit(op)? {
            VaultOutcome::Done => Ok(()),
            _ => Err(SettlementError::Unexpected("outcome of a vault operation")),
        }
    }
}

impl SettlementBackend for SpinedSettlementBackend {
    fn settle_dom(&self) -> Id32 {
        self.settle_dom
    }

    fn account(&self) -> Id32 {
        principal_account(self.principal)
    }

    fn vault_id(&self, owner: &Id32, nonce: &Id32) -> Id32 {
        dreggference_wire::pay_channel::ledger_vault_id(&self.settle_dom, owner, nonce, keccak256_block104)
    }

    fn now(&mut self) -> Result<u64, SettlementError> {
        Ok(self.client()?.query_state()?.era)
    }

    fn close_grace(&self) -> u64 {
        VAULT_CLOSE_GRACE_ERAS
    }

    fn balance(&mut self, account: &Id32) -> Result<u64, SettlementError> {
        Ok(self.client()?.query_vault_balance(account)?)
    }

    fn vault(&mut self, vault_id: &Id32) -> Result<Option<UserVault>, SettlementError> {
        Ok(self.client()?.query_vault(vault_id)?)
    }

    fn channel(&mut self, vault_id: &Id32, channel_id: &Id32) -> Result<Option<PayChannel>, SettlementError> {
        Ok(self.client()?.query_pay_channel(vault_id, channel_id)?)
    }

    fn open_vault(&mut self, nonce: Id32, deposit: u64) -> Result<Id32, SettlementError> {
        match self.submit(VaultOp::OpenVault { nonce, deposit })? {
            VaultOutcome::VaultOpened { vault_id } => Ok(vault_id),
            _ => Err(SettlementError::Unexpected("outcome of OpenVault")),
        }
    }

    fn top_up(&mut self, vault_id: &Id32, amount: u64) -> Result<(), SettlementError> {
        self.done(VaultOp::TopUp { vault_id: *vault_id, amount })
    }

    fn withdraw_free(&mut self, vault_id: &Id32, amount: u64) -> Result<(), SettlementError> {
        self.done(VaultOp::WithdrawFree { vault_id: *vault_id, amount })
    }

    fn close_vault(&mut self, vault_id: &Id32) -> Result<u64, SettlementError> {
        match self.submit(VaultOp::CloseVault { vault_id: *vault_id })? {
            VaultOutcome::VaultClosed { refund } => Ok(refund),
            _ => Err(SettlementError::Unexpected("outcome of CloseVault")),
        }
    }

    fn open_channel(&mut self, vault_id: &Id32, terms: &ChannelTerms) -> Result<(), SettlementError> {
        self.done(VaultOp::OpenChannel { vault_id: *vault_id, terms: *terms })
    }

    fn settle(
        &mut self,
        vault_id: &Id32,
        channel_id: &Id32,
        voucher: &MerkleTabVoucher,
        release: Option<Id32>,
    ) -> Result<Settlement, SettlementError> {
        let op = VaultOp::Settle {
            vault_id: *vault_id,
            channel_id: *channel_id,
            tick: voucher.tick,
            preimage: voucher.preimage,
            release,
            path: voucher.path().to_vec(),
        };
        match self.submit(op)? {
            VaultOutcome::Settled(settled) => Ok(settled),
            _ => Err(SettlementError::Unexpected("outcome of Settle")),
        }
    }

    fn request_close(&mut self, vault_id: &Id32, channel_id: &Id32) -> Result<(), SettlementError> {
        self.done(VaultOp::RequestClose { vault_id: *vault_id, channel_id: *channel_id })
    }

    fn close_channel(&mut self, vault_id: &Id32, channel_id: &Id32) -> Result<u64, SettlementError> {
        match self.submit(VaultOp::CloseChannel { vault_id: *vault_id, channel_id: *channel_id })? {
            VaultOutcome::ChannelClosed { released } => Ok(released),
            _ => Err(SettlementError::Unexpected("outcome of CloseChannel")),
        }
    }

    /// One bond operation: the daemon checks the operator's `ML-DSA-44` signature against the
    /// key its bond pins and judges the opening against the model it pins. The classical
    /// signatures of `evidence` are not used.
    fn submit_instant_slash(&mut self, evidence: &InstantSlash) -> Result<u64, SettlementError> {
        let dispute = &evidence.dispute;
        if dispute.b_star_opening.is_some() {
            return Err(SettlementError::Unexpected("evidence does not frame"));
        }
        let claim = ScanSlashClaim {
            operator: dispute.receipt.worker,
            receipt: dispute.receipt,
            binding: dispute.worker_binding,
            manifest: dispute.manifest.as_ref().map(|proof| (proof.entry, proof.path.concat())),
            attestation: evidence.attestation,
            opening: evidence.opening.clone(),
        };
        match self.submit_bond(BondOp::ScanSlash(Box::new(claim)))? {
            BondOutcome::Slashed(slashed) => Ok(slashed.bounty),
            _ => Err(SettlementError::Unexpected("outcome of ScanSlash")),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::tab_voucher::merkle::MERKLE_TICK_MAX_WIRE_BYTES;
    use dreggference_wire::tab_voucher::TAB_TICK_WIRE_BYTES;
    use dreggference_wire::col_dispute::dispute58::host::{build_q58_tree, build_w_mat_tree, build_y58_tree};
    use dreggference_wire::col_dispute::dispute58::{
        addq58, eval_case_b_sub16, unpack58_sub16, ScaleMode, Q_STREAM, SUB_CHUNK,
    };
    use dreggference_wire::col_dispute::{ptq1_0_encode, PTQ1_BLOCK_BYTES, TILE};
    use dreggference_wire::mldsa44::MLDSA44_PK_LEN;
    use dreggference_wire::pq_receipt::{ix as pq_ix, job, MldsaJobKind};
    use dreggference_wire::protocol::{compute_slash_split, DEFAULT_SLASH_BPS};
    use dreggference_wire::receipt::StreamReceipt;
    use dreggference_wire::scan_slash::host::{build_opening, ScanWitness};
    use panzk_zkvm::spined::{Spined, SpinedGenesis};
    use dsig_mldsa::{ml_dsa_keygen_from_seed, MlDsaLevel};
    use std::net::TcpListener;
    use crate::chain::{AccountInfoSummary, ProgramAccount, TxReceipt};

    const CONTROLLER: PrincipalId = 10;
    const PAYER: PrincipalId = 1;
    const WORKER: PrincipalId = 2;
    const CHAIN_ID: Id32 = [0x51; 32];

    struct JobChain {
        header: MldsaJobHeader,
        present: bool,
        drop_step_confirmation: bool,
        sent: Vec<Vec<Instruction>>,
    }

    impl JobChain {
        fn opcodes(&self, program: &Address) -> Vec<u8> {
            self.sent
                .iter()
                .flat_map(|tx| tx.iter())
                .filter(|ix| ix.program_id == *program)
                .map(|ix| ix.data[0])
                .collect()
        }
    }

    impl ChainClient for JobChain {
        fn get_slot(&self) -> Result<u64, ChainError> {
            Ok(0)
        }

        fn get_account_info(&self, _address: &Address) -> Result<Option<AccountInfoSummary>, ChainError> {
            Ok(None)
        }

        fn get_account_data(&self, _address: &Address) -> Result<Option<Vec<u8>>, ChainError> {
            if !self.present {
                return Ok(None);
            }
            let mut data = vec![0u8; job::LEN];
            self.header.pack(&mut data).unwrap();
            Ok(Some(data))
        }

        fn get_account_owner(&self, _address: &Address) -> Result<Option<Address>, ChainError> {
            Ok(None)
        }

        fn get_lamports(&self, _address: &Address) -> Result<u64, ChainError> {
            Ok(0)
        }

        fn get_program_accounts(
            &self,
            _program_id: &Address,
            _discriminator: &[u8; 8],
        ) -> Result<Vec<ProgramAccount>, ChainError> {
            Ok(Vec::new())
        }

        fn send_and_confirm(
            &mut self,
            ixs: &[Instruction],
            _payer: &dyn Signer,
            _signers: &[&dyn Signer],
        ) -> Result<TxReceipt, ChainError> {
            let opcode = ixs.last().unwrap().data[0];
            if !matches!(
                opcode,
                pq_ix::OPEN_MLDSA_RECEIPT_JOB
                    | pq_ix::WRITE_MLDSA_RECEIPT_JOB
                    | pq_ix::STEP_MLDSA_RECEIPT_JOB
                    | pq_ix::CLOSE_MLDSA_RECEIPT_JOB
            ) {
                return Err(ChainError::Rpc("evidence staging reached".into()));
            }
            self.sent.push(ixs.to_vec());
            match opcode {
                pq_ix::OPEN_MLDSA_RECEIPT_JOB => {
                    self.present = true;
                    self.header.state = job_state::WRITING;
                }
                pq_ix::WRITE_MLDSA_RECEIPT_JOB => {
                    assert!(self.present && self.header.state == job_state::WRITING);
                }
                pq_ix::STEP_MLDSA_RECEIPT_JOB => {
                    assert!(self.present);
                    self.header.state = job_state::ACCEPTED;
                    if self.drop_step_confirmation {
                        self.drop_step_confirmation = false;
                        return Err(ChainError::Rpc("step confirmation dropped".into()));
                    }
                }
                pq_ix::CLOSE_MLDSA_RECEIPT_JOB => self.present = false,
                other => panic!("unexpected instruction {other}"),
            }
            Ok(TxReceipt {
                signature: String::new(),
                slot: 0,
                compute_units: 0,
                fee_lamports: 0,
                logs: Vec::new(),
            })
        }

        fn request_airdrop(&mut self, _address: &Address, _lamports: u64) -> Result<String, ChainError> {
            unreachable!()
        }
    }

    fn job_backend(
        state: u8,
        present: bool,
    ) -> (SolanaSettlementBackend<JobChain>, Address, Address, [u8; 32]) {
        let program = Address::new_from_array([0xA5; 32]);
        let worker = Address::new_from_array([0x77; 32]);
        let digest = [0xD5; 32];
        let signer = Keypair::new();
        let header = MldsaJobHeader {
            kind: MldsaJobKind::StreamReceipt,
            state,
            bump: 0,
            owner: signer.pubkey().to_bytes(),
            operator: worker.to_bytes(),
            receipt_digest: digest,
            cluster_genesis: [0u8; 32],
        };
        let client = JobChain {
            header,
            present,
            drop_step_confirmation: false,
            sent: Vec::new(),
        };
        (SolanaSettlementBackend::new(client, program, signer), program, worker, digest)
    }

    fn job_evidence(worker: &Address) -> InstantSlash {
        InstantSlash {
            dispute: OpenBondDisputeArgs {
                receipt: StreamReceipt {
                    tab: [0; 32],
                    worker: worker.to_bytes(),
                    model_id: 1,
                    matrix_idx: 0,
                    m_rows: 1,
                    seq: 1,
                    issued_slot: 1,
                    query_root: [1; 32],
                    ksk_root: [2; 32],
                    y_root: [3; 32],
                    b_star_root: [4; 32],
                    fee: 1,
                },
                client_pubkey: [0; 32],
                min_slot: 0,
                worker_binding: None,
                manifest: None,
                h_manifest: None,
                b_star_opening: None,
            },
            attestation: PqAttestation::UNSIGNED,
            opening: Vec::new(),
            classical: Some(ClassicalReceiptSigs {
                client_qauth: [0; 64],
                worker_attest: Some([0; 64]),
                tab_payer: None,
            }),
        }
    }

    #[test]
    fn instant_slash_resumes_the_real_mldsa_job_phase() {
        let attestation = PqAttestation::UNSIGNED;
        let (mut accepted, program, worker, _digest) = job_backend(job_state::ACCEPTED, true);
        let evidence = job_evidence(&worker);
        accepted.client.header.receipt_digest = evidence.dispute.receipt_digest(sha256);
        let error = accepted.submit_instant_slash(&evidence).unwrap_err();
        assert!(matches!(
            error,
            SettlementError::Chain(ChainError::Rpc(ref message))
                if message == "evidence staging reached"
        ));
        assert!(accepted.client.opcodes(&program).is_empty());

        let (mut running, program, worker, digest) = job_backend(job_state::RUNNING, true);
        running.drive_mldsa_job(&worker, &digest, &attestation).unwrap();
        assert_eq!(running.client.opcodes(&program), vec![pq_ix::STEP_MLDSA_RECEIPT_JOB]);

        let (mut lost, program, worker, digest) = job_backend(job_state::RUNNING, true);
        lost.client.drop_step_confirmation = true;
        assert!(lost.drive_mldsa_job(&worker, &digest, &attestation).is_err());
        lost.drive_mldsa_job(&worker, &digest, &attestation).unwrap();
        assert_eq!(lost.client.opcodes(&program), vec![pq_ix::STEP_MLDSA_RECEIPT_JOB]);

        let (mut writing, program, worker, digest) = job_backend(job_state::WRITING, true);
        writing.drive_mldsa_job(&worker, &digest, &attestation).unwrap();
        let opcodes = writing.client.opcodes(&program);
        assert!(!opcodes.contains(&pq_ix::OPEN_MLDSA_RECEIPT_JOB));
        assert_eq!(
            opcodes.iter().filter(|&&op| op == pq_ix::WRITE_MLDSA_RECEIPT_JOB).count(),
            ixs_write_mldsa_receipt_job(
                &program,
                &writing.signer.pubkey(),
                &digest,
                &attestation,
            )
            .len()
        );
        assert_eq!(opcodes.last(), Some(&pq_ix::STEP_MLDSA_RECEIPT_JOB));

        let (mut missing, program, worker, digest) = job_backend(job_state::WRITING, false);
        missing.drive_mldsa_job(&worker, &digest, &attestation).unwrap();
        assert_eq!(missing.client.opcodes(&program).first(), Some(&pq_ix::OPEN_MLDSA_RECEIPT_JOB));

        let (mut mismatched, program, worker, digest) = job_backend(job_state::RUNNING, true);
        mismatched.client.header.operator = [0x99; 32];
        assert!(mismatched.drive_mldsa_job(&worker, &digest, &attestation).is_err());
        assert!(mismatched.client.opcodes(&program).is_empty());
    }

    fn keypair(seed: u8) -> ([u8; MLDSA44_PK_LEN], MlDsaSigningKey) {
        let (pk, sk) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[seed; 32]);
        (pk.try_into().expect("ML-DSA-44 public key length"), sk)
    }

    /// A fresh daemon serving on a local port, with the three principals enrolled, and each
    /// principal's backend. `tag` names the state file.
    fn daemon(tag: &str) -> (std::path::PathBuf, [SpinedSettlementBackend; 3]) {
        let dir = std::env::temp_dir().join(format!("dregg-settlement-{tag}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("state.drgspn");
        let _ = std::fs::remove_file(&path);

        // Each principal is the index its key names; the first controls the meta class.
        let [controller, payer, worker] = [CONTROLLER, PAYER, WORKER].map(|p| keypair(p as u8));
        let mut genesis = SpinedGenesis::new(CHAIN_ID, 0);
        let ids = [&controller, &payer, &worker].map(|(pk, _)| genesis.enroll(*pk));
        genesis.controller = ids[0];
        genesis.nft_depth = 6;
        genesis.tct_log2_capacity = 8;
        Spined::create(&path, &genesis).unwrap();

        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let address = listener.local_addr().unwrap();
        let server_path = path.clone();
        std::thread::spawn(move || {
            let spined = Spined::open(&server_path).unwrap();
            let _ = spined.serve(&listener);
        });
        let backend = |id, (_, sk): ([u8; MLDSA44_PK_LEN], _)| SpinedSettlementBackend::new(address, CHAIN_ID, id, sk);
        (path, [backend(ids[0], controller), backend(ids[1], payer), backend(ids[2], worker)])
    }

    /// What one metered stream did, in the backend's units.
    struct StreamReport {
        vault_id: Id32,
        paid: u64,
        refunded: u64,
        bare_frames: u32,
    }

    /// A payer streams `ticks` paid units of service to a payee over one channel of a fresh
    /// vault: each unit is one `DTIK0001` frame the payee checks before it serves the next. The
    /// payee settles once mid-stream and once, with its release, at the end; the payer then
    /// closes the vault. Written against [`SettlementBackend`] alone.
    fn metered_stream<P: SettlementBackend, W: SettlementBackend>(
        payer: &mut P,
        worker: &mut W,
        deposit: u64,
        unit_price: u64,
        cap_ticks: u32,
        ticks: u32,
    ) -> Result<StreamReport, SettlementError> {
        let dom = payer.settle_dom();
        assert_eq!(dom, worker.settle_dom(), "both parties are on one layer");
        let vault_id = payer.open_vault([0xA1; 32], deposit)?;
        assert_eq!(vault_id, payer.vault_id(&payer.account(), &[0xA1; 32]));

        // The worker commits to its release secret for the channel the payer proposes.
        let channel_id = [0xC4; 32];
        let release = [0x5E; 32];
        let (mut tree, seg_root) = channel_payer(&dom, &vault_id, &channel_id, 6, 10, cap_ticks, [0x77; 32])?;
        let terms = ChannelTerms {
            channel_id,
            payee: worker.account(),
            seg_root,
            release_commit: release_commitment(&vault_id, &channel_id, &release, keccak256_block104),
            split_recipient: [0u8; 32],
            unit_price,
            cap_ticks,
            split_bps: 0,
            log2_len: 6,
            log2_chains: 10,
        };
        payer.open_channel(&vault_id, &terms)?;

        // The worker serves only against the channel the layer shows it.
        let channel = worker.channel(&vault_id, &channel_id)?.ok_or(SettlementError::Missing("channel"))?;
        assert_eq!((channel.payee, channel.seg_root, channel.unit_price), (worker.account(), seg_root, unit_price));
        let mut verifier = channel_verifier(&dom, &vault_id, &channel)?;

        let mut paid = 0u64;
        let mut bare_frames = 0u32;
        let mut wire = [0u8; MERKLE_TICK_MAX_WIRE_BYTES];
        for served in 1..=ticks {
            let tick = tree.next_tick().map_err(VaultError::from)?;
            let len = tick.write_wire_bytes(&mut wire);
            bare_frames += u32::from(len == TAB_TICK_WIRE_BYTES);
            assert_eq!(verifier.verify_wire_tick(&wire[..len]).map_err(VaultError::from)?, 1);
            assert_eq!(verifier.highest_tick(), served);
            if served == ticks / 2 {
                let voucher = verifier.cold_voucher().ok_or(SettlementError::Unexpected("no cold voucher"))?;
                paid += worker.settle(&vault_id, &channel_id, &voucher, None)?.paid;
            }
        }
        let voucher = verifier.cold_voucher().ok_or(SettlementError::Unexpected("no cold voucher"))?;
        let last = worker.settle(&vault_id, &channel_id, &voucher, Some(release))?;
        paid += last.paid;
        assert!(last.released.is_some(), "the release closes the channel");
        assert!(payer.channel(&vault_id, &channel_id)?.is_none());

        let vault = payer.vault(&vault_id)?.ok_or(SettlementError::Missing("vault"))?;
        assert_eq!((vault.reserved_balance, vault.open_channels), (0, 0));
        assert_eq!(vault.free_balance, deposit - paid);
        let refunded = payer.close_vault(&vault_id)?;
        assert!(payer.vault(&vault_id)?.is_none());
        Ok(StreamReport { vault_id, paid, refunded, bare_frames })
    }

    #[test]
    fn a_metered_stream_opens_settles_refunds_and_closes_on_spined_alone() {
        let (path, [mut controller, mut payer, mut worker]) = daemon("stream");
        let (payer_account, worker_account) = (payer.account(), worker.account());

        // Units enter the ledger by the controller's credit, and by nobody else's.
        assert!(payer.submit(VaultOp::Credit { account: payer_account, amount: 1 }).is_err());
        let credit = VaultOp::Credit { account: payer_account, amount: 60_000 };
        assert_eq!(controller.submit(credit).unwrap(), VaultOutcome::Credited);
        assert_eq!(payer.balance(&payer_account).unwrap(), 60_000);

        let (deposit, unit_price, cap_ticks, ticks) = (50_000u64, 2u64, 20_000u32, 1_337u32);
        let report = metered_stream(&mut payer, &mut worker, deposit, unit_price, cap_ticks, ticks).unwrap();

        // The worker was paid for exactly the units it served; everything else came back.
        assert_eq!(report.paid, u64::from(ticks) * unit_price);
        assert_eq!(report.refunded, deposit - report.paid);
        assert_eq!(worker.balance(&worker_account).unwrap(), report.paid);
        assert_eq!(payer.balance(&payer_account).unwrap(), 60_000 - report.paid);
        // All but the first frame of each 64-tick chain is the bare 108 B tick.
        assert_eq!(report.bare_frames, ticks - ticks.div_ceil(64));

        // The daemon's state is its journal: a restart replays to the same ledger.
        let replayed = Spined::open(&path).unwrap();
        let host = replayed.host();
        let ledger = host.bushel_host().pay_vaults();
        assert_eq!(ledger.balance(&worker_account), report.paid);
        assert_eq!(ledger.balance(&payer_account), 60_000 - report.paid);
        assert!(ledger.vault(&report.vault_id).is_none());
        assert_eq!(ledger.total_units(), 60_000);
        let _ = std::fs::remove_dir_all(path.parent().unwrap());
    }

    /// The worker bonds, signs a receipt whose output has one wrong cell, and the payer slashes
    /// it with the scan opening of that cell: one request to the daemon, no Solana call, no
    /// round with the worker. The honest receipt of the same query convicts nobody.
    #[test]
    fn a_false_receipt_is_slashed_on_spined_alone_and_an_honest_one_is_not() {
        let (path, [mut controller, mut payer, mut worker]) = daemon("slash");
        let (payer_account, worker_account) = (payer.account(), worker.account());
        const BOND: u64 = 40_000;
        let credit = VaultOp::Credit { account: worker_account, amount: BOND };
        assert_eq!(controller.submit(credit).unwrap(), VaultOutcome::Credited);

        // A `2 x 256` query against a `256 x 128` ternary matrix, and its honest output.
        let (m, k, n) = (2usize, 256usize, 128usize);
        let mut state = 0x5EED_u64;
        let mut next = || {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            state >> 11
        };
        let cols: Vec<Vec<[u8; PTQ1_BLOCK_BYTES]>> = (0..n)
            .map(|_| {
                (0..k / TILE)
                    .map(|_| {
                        let mut trits = [0i8; 128];
                        for trit in trits.iter_mut() {
                            *trit = (next() % 3) as i8 - 1;
                        }
                        let mut block = ptq1_0_encode(&trits, 0);
                        block[26..28].copy_from_slice(&((next() % 255) as i16 - 127).to_le_bytes());
                        block
                    })
                    .collect()
            })
            .collect();
        let centered: Vec<i64> = (0..m * k).map(|_| (next() % Q_STREAM) as i64 - (Q_STREAM / 2) as i64).collect();
        let (q_tree, q_chunks) = build_q58_tree(&centered, m, k).unwrap();
        let (w_mat, _) = build_w_mat_tree(&cols).unwrap();
        let steps = k / SUB_CHUNK;
        let mut honest = Vec::with_capacity(m * n);
        for row in 0..m {
            for col in &cols {
                let mut acc = 0u64;
                for s in 0..steps {
                    let b = unpack58_sub16(&q_chunks[row * steps + s]).unwrap();
                    acc = addq58(acc, eval_case_b_sub16(&b, &col[s / 8], s % 8, ScaleMode::ColMaxNorm7Int, 0).unwrap());
                }
                honest.push(acc);
            }
        }

        // The worker bonds under its receipt key and the model it serves.
        let (receipt_pk, receipt_sk) = keypair(0x77);
        let model = ServedModel {
            model_id: 9,
            num_layers: 1,
            dim_k: k as u32,
            dim_n: n as u32,
            scale_mode: ScaleMode::ColMaxNorm7Int as u8,
            scale_shift_s: 0,
            w_mat_root: w_mat.root(),
        };
        assert_eq!(worker.bond_operator(BOND, sha256(&[&receipt_pk]), model).unwrap(), BOND);
        assert_eq!(payer.operator_bond(&worker_account).unwrap().map(|bond| bond.bonded), Some(BOND));

        // What the worker signs for an output, and the evidence against cell `(row, col)` of it.
        let evidence = |output: &[u64], seq: u64, row: usize, col: usize| {
            let y_tree = build_y58_tree(output).unwrap();
            let receipt = StreamReceipt {
                tab: [0u8; 32],
                worker: worker_account,
                model_id: model.model_id,
                matrix_idx: 0,
                m_rows: m as u32,
                seq,
                issued_slot: 1,
                query_root: q_tree.root(),
                ksk_root: [0u8; 32],
                y_root: y_tree.root(),
                b_star_root: [0xB5; 32],
                fee: 0,
            };
            let kind = MldsaJobKind::StreamReceipt;
            let message = kind.attest_message(&receipt.digest(sha256));
            let signature = ml_dsa_sign_deterministic(&receipt_sk, &message, kind.ctx()).unwrap();
            let witness = ScanWitness {
                m_rows: m as u32,
                dim_k: k as u32,
                dim_n: n as u32,
                y_tree: &y_tree,
                w_mat_tree: &w_mat,
                w_col: &cols[col],
                q_tree: &q_tree,
                q_chunks: &q_chunks,
            };
            InstantSlash {
                dispute: OpenBondDisputeArgs {
                    receipt,
                    client_pubkey: [0u8; 32],
                    min_slot: 0,
                    worker_binding: None,
                    manifest: None,
                    h_manifest: None,
                    b_star_opening: None,
                },
                attestation: PqAttestation { pk: receipt_pk, signature: signature.try_into().unwrap() },
                opening: build_opening(&witness, row as u32, col as u32, output[row * n + col]).unwrap(),
                classical: None,
            }
        };

        assert!(payer.submit_instant_slash(&evidence(&honest, 1, 1, 5)).is_err(), "an honest receipt is safe");
        let mut lie = honest.clone();
        lie[n + 5] = addq58(lie[n + 5], 1);
        let fraud = evidence(&lie, 2, 1, 5);
        assert!(worker.submit_instant_slash(&fraud).is_err(), "an operator does not collect on itself");
        assert_eq!(worker.operator_bond(&worker_account).unwrap().unwrap().bonded, BOND);

        let (slashed, bounty, _) = compute_slash_split(BOND, DEFAULT_SLASH_BPS).unwrap();
        assert_eq!(payer.submit_instant_slash(&fraud).unwrap(), bounty);
        assert!(bounty > 0);
        assert_eq!(payer.balance(&payer_account).unwrap(), bounty);
        let bond = payer.operator_bond(&worker_account).unwrap().unwrap();
        assert_eq!((bond.bonded, bond.slashes), (BOND - slashed, 1));
        assert!(payer.submit_instant_slash(&fraud).is_err(), "a receipt is slashed once");

        // The slash is in the journal: a restart replays to the same bond and the same bounty.
        let replayed = Spined::open(&path).unwrap();
        let host = replayed.host();
        assert_eq!(host.bushel_host().op_bonds().bond(&worker_account), Some(&bond));
        assert_eq!(host.bushel_host().pay_vaults().balance(&payer_account), bounty);
        drop(host);
        let _ = std::fs::remove_dir_all(path.parent().unwrap());
    }
}
