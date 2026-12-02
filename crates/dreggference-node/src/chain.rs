// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Unified Solana chain client abstraction ([`ChainClient`]) with two real backends:
//! - [`LiteSvmChainClient`]: executes the real compiled SBF `.so` inside Agave's `LiteSVM`.
//! - [`RpcChainClient`]: talks real Solana JSON-RPC 2.0 over HTTP/HTTPS (`http://127.0.0.1:8899`
//!   or `https://api.devnet.solana.com`), strictly refusing Solana Mainnet-Beta.

use std::collections::BTreeSet;
use std::path::Path;
use std::time::{Duration, Instant};

use base64::engine::general_purpose::STANDARD as BASE64;
use base64::Engine;
use dreggference_sdk::{
    config_pda, ed25519_program_address, fba_batch_pda, job_pda, model_pda, operator_bond_pda,
    registry_pda,
};
use dreggference_wire::protocol::{
    FbaBatchRecord, ModelRecord, OperatorBond, OperatorRegistry, PromptJob, ProtocolConfig,
};
use litesvm::LiteSVM;
use serde_json::{json, Value};
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_hash::Hash;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_message::Message;
use solana_program_option::COption;
use solana_program_pack::Pack;
use solana_signer::Signer;
use solana_transaction::Transaction;
use spl_token_2022_interface::state::{
    Account as TokenAccountState, AccountState, Mint as TokenMintState,
};
use thiserror::Error;

/// Canonical Solana Mainnet-Beta genesis hash (strictly blocked by safety rail).
pub const MAINNET_GENESIS_HASH: &str = "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d";

#[derive(Debug, Error)]
pub enum ChainError {
    #[error("mainnet-beta deployment/execution is strictly forbidden: {0}")]
    MainnetForbidden(String),
    #[error("HTTP/RPC transport error: {0}")]
    Http(String),
    #[error("JSON-RPC error: {0}")]
    Rpc(String),
    #[error("transaction failed: {message}\nlogs:\n{logs}")]
    TransactionFailed { message: String, logs: String },
    #[error("account not found: {0}")]
    AccountNotFound(String),
    #[error("account decode error: {0}")]
    Decode(String),
    #[error("confirmation timeout after {0}s for signature {1}")]
    ConfirmTimeout(u64, String),
    #[error("I/O error: {0}")]
    Io(#[from] std::io::Error),
}

#[derive(Clone, Debug)]
pub struct TxReceipt {
    pub signature: String,
    pub slot: u64,
    pub compute_units: u64,
    /// Lamports charged to the fee payer (signature + priority fees).
    pub fee_lamports: u64,
    pub logs: Vec<String>,
}

/// Payout destinations for a token-denominated job settlement (see
/// [`ChainClient::resolve_token_payouts`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TokenPayoutAccounts {
    pub gpu: Address,
    pub custodians: [Address; 3],
    pub treasury: Address,
    pub creator: Address,
    pub mint: Address,
    pub token_program: Address,
}

#[derive(Clone, Debug)]
pub struct ProgramAccount {
    pub address: Address,
    pub data: Vec<u8>,
    pub lamports: u64,
}

/// Chain client interface shared identically by `UserClient`, `CustodianNode`, and `WorkerNode`.
pub trait ChainClient {
    fn get_slot(&self) -> Result<u64, ChainError>;
    fn wait_for_slot(&mut self, target: u64) -> Result<(), ChainError> {
        let start = std::time::Instant::now();
        while self.get_slot()? < target {
            if start.elapsed() > std::time::Duration::from_secs(60) {
                return Err(ChainError::Rpc("slot did not advance".into()));
            }
            std::thread::sleep(std::time::Duration::from_millis(200));
        }
        Ok(())
    }
    fn get_account_data(&self, address: &Address) -> Result<Option<Vec<u8>>, ChainError>;
    /// Owning program of `address`, or `None` when the account does not exist.
    fn get_account_owner(&self, address: &Address) -> Result<Option<Address>, ChainError>;
    fn get_lamports(&self, address: &Address) -> Result<u64, ChainError>;
    fn get_program_accounts(
        &self,
        program_id: &Address,
        discriminator: &[u8; 8],
    ) -> Result<Vec<ProgramAccount>, ChainError>;
    fn send_and_confirm(
        &mut self,
        ixs: &[Instruction],
        payer: &Keypair,
        signers: &[&Keypair],
    ) -> Result<TxReceipt, ChainError>;
    fn request_airdrop(&mut self, address: &Address, lamports: u64) -> Result<String, ChainError>;

    /// Whether the underlying cluster exposes Solana's native `Ed25519SigVerify` precompile
    /// (`true` on `solana-test-validator` and Solana Devnet; `false` on default `LiteSVM`).
    fn supports_ed25519_precompile(&self) -> bool {
        false
    }

    fn get_token_balance(&self, token_account: &Address) -> Result<u64, ChainError> {
        let data = self
            .get_account_data(token_account)?
            .ok_or_else(|| ChainError::AccountNotFound(token_account.to_string()))?;
        if data.len() < TokenAccountState::LEN {
            return Err(ChainError::Decode("token account too short".into()));
        }
        let acc = TokenAccountState::unpack(&data[..TokenAccountState::LEN])
            .map_err(|e| ChainError::Decode(format!("unpack token account: {e:?}")))?;
        Ok(acc.amount)
    }

    fn fetch_config(&self, program_id: &Address) -> Result<ProtocolConfig, ChainError> {
        let (pda, _) = config_pda(program_id);
        let data = self
            .get_account_data(&pda)?
            .ok_or_else(|| ChainError::AccountNotFound(pda.to_string()))?;
        ProtocolConfig::unpack(&data)
            .ok_or_else(|| ChainError::Decode("failed to unpack ProtocolConfig".into()))
    }

    fn fetch_registry(&self, program_id: &Address) -> Result<OperatorRegistry, ChainError> {
        let (pda, _) = registry_pda(program_id);
        let data = self
            .get_account_data(&pda)?
            .ok_or_else(|| ChainError::AccountNotFound(pda.to_string()))?;
        OperatorRegistry::unpack(&data)
            .ok_or_else(|| ChainError::Decode("failed to unpack OperatorRegistry".into()))
    }

    fn fetch_model(&self, program_id: &Address, model_id: u64) -> Result<ModelRecord, ChainError> {
        let (pda, _) = model_pda(program_id, model_id);
        let data = self
            .get_account_data(&pda)?
            .ok_or_else(|| ChainError::AccountNotFound(pda.to_string()))?;
        ModelRecord::unpack(&data)
            .ok_or_else(|| ChainError::Decode(format!("failed to unpack ModelRecord {model_id}")))
    }

    fn fetch_operator_bond(
        &self,
        program_id: &Address,
        operator: &Address,
    ) -> Result<OperatorBond, ChainError> {
        let (pda, _) = operator_bond_pda(program_id, operator);
        let data = self
            .get_account_data(&pda)?
            .ok_or_else(|| ChainError::AccountNotFound(pda.to_string()))?;
        OperatorBond::unpack(&data)
            .ok_or_else(|| ChainError::Decode(format!("failed to unpack OperatorBond {operator}")))
    }

    fn fetch_job(
        &self,
        program_id: &Address,
        job_id: u64,
    ) -> Result<Option<PromptJob>, ChainError> {
        let (pda, _) = job_pda(program_id, job_id);
        match self.get_account_data(&pda)? {
            None => Ok(None),
            Some(data) if data.len() < PromptJob::LEN => Ok(None),
            Some(data) => PromptJob::unpack(&data)
                .map(Some)
                .ok_or_else(|| ChainError::Decode(format!("failed to unpack PromptJob {job_id}"))),
        }
    }

    fn minimum_balance_for_rent_exemption(&self, space: usize) -> Result<u64, ChainError> {
        Ok((space as u64 + 128).saturating_mul(6960))
    }

    /// Resolve the canonical SPL / Token-2022 payout accounts for settling `job`: associated
    /// token accounts of the GPU worker, builder treasury and model creator, and for each
    /// committee member either its auto-compounding bond vault (`$DREGG` only) or its ATA.
    /// The token program is the on-chain owner of `job.payment_mint`.
    fn resolve_token_payouts(
        &self,
        program_id: &Address,
        job: &PromptJob,
    ) -> Result<TokenPayoutAccounts, ChainError> {
        let mint = Address::new_from_array(job.payment_mint);
        let token_program = self
            .get_account_owner(&mint)?
            .ok_or_else(|| ChainError::AccountNotFound(mint.to_string()))?;
        if token_program != dreggference_sdk::token_program_address()
            && token_program != dreggference_sdk::token_2022_program_address()
        {
            return Err(ChainError::Decode(format!(
                "payment mint {mint} is owned by {token_program}, not a token program"
            )));
        }
        let cfg = self.fetch_config(program_id)?;
        let model = self.fetch_model(program_id, job.model_id)?;
        let is_dregg = job.payment_mint == cfg.dregg_mint;
        let gpu_addr = Address::new_from_array(job.gpu_worker);
        let mut custodians = [Address::default(); 3];
        let gpu = if job.is_zero_custodian() {
            let bond = self.fetch_operator_bond(program_id, &gpu_addr)?;
            if is_dregg && bond.can_compound() {
                Address::new_from_array(bond.vault)
            } else {
                derive_ata(&gpu_addr, &mint, &token_program)
            }
        } else {
            for (slot, member) in custodians.iter_mut().zip(job.committee) {
                let member = Address::new_from_array(member);
                let bond = self.fetch_operator_bond(program_id, &member)?;
                *slot = if is_dregg && bond.can_compound() {
                    Address::new_from_array(bond.vault)
                } else {
                    derive_ata(&member, &mint, &token_program)
                };
            }
            derive_ata(&gpu_addr, &mint, &token_program)
        };
        Ok(TokenPayoutAccounts {
            gpu,
            custodians,
            treasury: derive_ata(&Address::new_from_array(cfg.builder_treasury), &mint, &token_program),
            creator: derive_ata(
                &Address::new_from_array(model.creator_royalty_pubkey),
                &mint,
                &token_program,
            ),
            mint,
            token_program,
        })
    }

    fn fetch_fba_batch(
        &self,
        program_id: &Address,
        fba_batch: &Address,
    ) -> Result<Option<FbaBatchRecord>, ChainError> {
        let (pda, _) = fba_batch_pda(program_id, fba_batch);
        match self.get_account_data(&pda)? {
            None => Ok(None),
            Some(data) if data.len() < FbaBatchRecord::LEN => Ok(None),
            Some(data) => FbaBatchRecord::unpack(&data)
                .map(Some)
                .ok_or_else(|| ChainError::Decode("failed to unpack FbaBatchRecord".into())),
        }
    }
}

// ===============================================================================================
// LiteSVM In-Process Real Agave SBF VM Backend
// ===============================================================================================

fn verify_ed25519_precompile_data(data: &[u8]) -> Result<(), ()> {
    if data.len() < 2 {
        return Err(());
    }
    let num_sigs = data[0] as usize;
    if num_sigs == 0 || data[1] != 0 {
        return Err(());
    }
    let header_end = 2usize
        .checked_add(num_sigs.checked_mul(14).ok_or(())?)
        .ok_or(())?;
    if data.len() < header_end {
        return Err(());
    }
    for i in 0..num_sigs {
        let base = 2 + i * 14;
        let sig_off = u16::from_le_bytes(data[base..base + 2].try_into().unwrap()) as usize;
        let sig_ix = u16::from_le_bytes(data[base + 2..base + 4].try_into().unwrap());
        let pk_off = u16::from_le_bytes(data[base + 4..base + 6].try_into().unwrap()) as usize;
        let pk_ix = u16::from_le_bytes(data[base + 6..base + 8].try_into().unwrap());
        let msg_off = u16::from_le_bytes(data[base + 8..base + 10].try_into().unwrap()) as usize;
        let msg_len = u16::from_le_bytes(data[base + 10..base + 12].try_into().unwrap()) as usize;
        let msg_ix = u16::from_le_bytes(data[base + 12..base + 14].try_into().unwrap());
        if sig_ix != u16::MAX || pk_ix != u16::MAX || msg_ix != u16::MAX {
            return Err(());
        }
        let sig_bytes: [u8; 64] = data
            .get(sig_off..sig_off.checked_add(64).ok_or(())?)
            .ok_or(())?
            .try_into()
            .map_err(|_| ())?;
        let pk_bytes: [u8; 32] = data
            .get(pk_off..pk_off.checked_add(32).ok_or(())?)
            .ok_or(())?
            .try_into()
            .map_err(|_| ())?;
        let msg = data
            .get(msg_off..msg_off.checked_add(msg_len).ok_or(())?)
            .ok_or(())?;
        let vk = ed25519_dalek::VerifyingKey::from_bytes(&pk_bytes).map_err(|_| ())?;
        let sig = ed25519_dalek::Signature::from_bytes(&sig_bytes);
        vk.verify_strict(msg, &sig).map_err(|_| ())?;
    }
    Ok(())
}

solana_program_runtime::declare_process_instruction!(
    Ed25519SigVerifyPrecompile,
    2_280,
    |invoke_context| {
        let ix_ctx = invoke_context
            .transaction_context
            .get_current_instruction_context()?;
        let data = ix_ctx.get_instruction_data();
        verify_ed25519_precompile_data(data)
            .map_err(|_| solana_program_runtime::__private::InstructionError::Custom(1))
    }
);

pub struct LiteSvmChainClient {
    pub svm: LiteSVM,
    indexed_accounts: BTreeSet<Address>,
}

impl LiteSvmChainClient {
    pub fn new() -> Self {
        let mut svm = LiteSVM::new();
        // Register Solana's `Ed25519SigVerify` precompile builtin (performing strict Ed25519
        // verification over every `(pubkey, msg, sig)` descriptor, matching live Agave validators).
        use solana_program_runtime::solana_sbpf::program::BuiltinFunctionDefinition;
        svm.add_builtin(
            ed25519_program_address(),
            Ed25519SigVerifyPrecompile::register,
        );
        Self {
            svm,
            indexed_accounts: BTreeSet::new(),
        }
    }

    pub fn load_program_from_file(
        &mut self,
        program_id: Address,
        so_path: &Path,
    ) -> Result<(), ChainError> {
        self.svm
            .add_program_from_file(program_id, so_path)
            .map_err(|e| ChainError::Rpc(format!("load SBF {}: {e:?}", so_path.display())))
    }

    pub fn warp_to_slot(&mut self, slot: u64) {
        let mut clock = self.svm.get_sysvar::<Clock>();
        clock.slot = slot;
        self.svm.set_sysvar::<Clock>(&clock);
    }

    pub fn advance_slots(&mut self, delta: u64) -> u64 {
        let next = self.get_slot().unwrap_or(0).saturating_add(delta);
        self.warp_to_slot(next);
        next
    }

    pub fn set_raw_account(
        &mut self,
        address: Address,
        data: Vec<u8>,
        owner: Address,
    ) -> Result<(), ChainError> {
        let lamports = self
            .svm
            .minimum_balance_for_rent_exemption(data.len())
            .max(1);
        let acc = Account {
            lamports,
            data,
            owner,
            executable: false,
            rent_epoch: 0,
        };
        self.svm
            .set_account(address, acc)
            .map_err(|e| ChainError::Rpc(format!("set_raw_account: {e:?}")))?;
        self.indexed_accounts.insert(address);
        Ok(())
    }

    pub fn create_mint(
        &mut self,
        mint_addr: Address,
        token_program: Address,
        mint_authority: Address,
        decimals: u8,
    ) -> Result<(), ChainError> {
        let mint = TokenMintState {
            mint_authority: COption::Some(mint_authority),
            supply: 1_000_000_000_000_000,
            decimals,
            is_initialized: true,
            freeze_authority: COption::None,
        };
        let mut data = vec![0u8; TokenMintState::LEN];
        TokenMintState::pack(mint, &mut data)
            .map_err(|e| ChainError::Decode(format!("pack mint: {e:?}")))?;
        self.svm
            .set_account(
                mint_addr,
                Account {
                    lamports: 10_000_000,
                    data,
                    owner: token_program,
                    executable: false,
                    rent_epoch: 0,
                },
            )
            .map_err(|e| ChainError::Rpc(format!("set_account mint: {e:?}")))?;
        Ok(())
    }

    pub fn create_token_account(
        &mut self,
        token_program: Address,
        mint: Address,
        owner: Address,
        amount: u64,
    ) -> Result<Address, ChainError> {
        let addr = Address::new_unique();
        self.create_token_account_at(addr, token_program, mint, owner, amount)?;
        Ok(addr)
    }

    pub fn create_token_account_at(
        &mut self,
        addr: Address,
        token_program: Address,
        mint: Address,
        owner: Address,
        amount: u64,
    ) -> Result<(), ChainError> {
        let acc = TokenAccountState {
            mint,
            owner,
            amount,
            delegate: COption::None,
            state: AccountState::Initialized,
            is_native: COption::None,
            delegated_amount: 0,
            close_authority: COption::None,
        };
        let mut data = vec![0u8; TokenAccountState::LEN];
        TokenAccountState::pack(acc, &mut data)
            .map_err(|e| ChainError::Decode(format!("pack token acc: {e:?}")))?;
        self.svm
            .set_account(
                addr,
                Account {
                    lamports: 10_000_000,
                    data,
                    owner: token_program,
                    executable: false,
                    rent_epoch: 0,
                },
            )
            .map_err(|e| ChainError::Rpc(format!("set_account token: {e:?}")))?;
        Ok(())
    }
}

impl Default for LiteSvmChainClient {
    fn default() -> Self {
        Self::new()
    }
}

impl ChainClient for LiteSvmChainClient {
    fn wait_for_slot(&mut self, target: u64) -> Result<(), ChainError> {
        self.svm.warp_to_slot(target);
        Ok(())
    }
    fn get_slot(&self) -> Result<u64, ChainError> {
        Ok(self.svm.get_sysvar::<Clock>().slot)
    }

    fn get_account_data(&self, address: &Address) -> Result<Option<Vec<u8>>, ChainError> {
        Ok(self.svm.get_account(address).map(|a| a.data))
    }

    fn get_account_owner(&self, address: &Address) -> Result<Option<Address>, ChainError> {
        Ok(self.svm.get_account(address).map(|a| a.owner))
    }

    fn get_lamports(&self, address: &Address) -> Result<u64, ChainError> {
        Ok(self
            .svm
            .get_account(address)
            .map(|a| a.lamports)
            .unwrap_or(0))
    }

    fn get_program_accounts(
        &self,
        program_id: &Address,
        discriminator: &[u8; 8],
    ) -> Result<Vec<ProgramAccount>, ChainError> {
        let mut out = Vec::new();
        for addr in &self.indexed_accounts {
            if let Some(acc) = self.svm.get_account(addr) {
                if acc.owner == *program_id
                    && acc.data.len() >= 8
                    && &acc.data[..8] == discriminator
                {
                    out.push(ProgramAccount {
                        address: *addr,
                        data: acc.data,
                        lamports: acc.lamports,
                    });
                }
            }
        }
        Ok(out)
    }

    fn send_and_confirm(
        &mut self,
        ixs: &[Instruction],
        payer: &Keypair,
        signers: &[&Keypair],
    ) -> Result<TxReceipt, ChainError> {
        self.svm.expire_blockhash();
        let bh = self.svm.latest_blockhash();
        let msg = Message::new_with_blockhash(ixs, Some(&payer.pubkey()), &bh);
        let tx = Transaction::new(signers, msg, bh);
        let meta = self
            .svm
            .send_transaction(tx)
            .map_err(|e| ChainError::TransactionFailed {
                message: format!("{:?}", e.err),
                logs: e.meta.logs.join("\n"),
            })?;
        for ix in ixs {
            for acc in &ix.accounts {
                if acc.is_writable {
                    self.indexed_accounts.insert(acc.pubkey);
                }
            }
        }
        Ok(TxReceipt {
            signature: meta.signature.to_string(),
            slot: self.get_slot()?,
            compute_units: meta.compute_units_consumed,
            fee_lamports: meta.fee,
            logs: meta.logs,
        })
    }

    fn request_airdrop(&mut self, address: &Address, lamports: u64) -> Result<String, ChainError> {
        let meta = self
            .svm
            .airdrop(address, lamports)
            .map_err(|e| ChainError::Rpc(format!("airdrop failed: {:?}", e.err)))?;
        Ok(meta.signature.to_string())
    }

    fn supports_ed25519_precompile(&self) -> bool {
        true
    }
}

// ===============================================================================================
// Real Solana JSON-RPC 2.0 Client (Localnet & Devnet; Strictly Blocks Mainnet-Beta)
// ===============================================================================================

pub struct RpcChainClient {
    rpc_url: String,
    agent: ureq::Agent,
    confirm_timeout: Duration,
    verified_non_mainnet: bool,
}

impl RpcChainClient {
    pub fn new(rpc_url: impl Into<String>) -> Result<Self, ChainError> {
        let url = rpc_url.into();
        let lower = url.to_ascii_lowercase();
        if lower.contains("mainnet") {
            return Err(ChainError::MainnetForbidden(url));
        }
        let agent = ureq::AgentBuilder::new()
            .timeout_connect(Duration::from_secs(10))
            .timeout_read(Duration::from_secs(30))
            .timeout_write(Duration::from_secs(15))
            .build();
        Ok(Self {
            rpc_url: url,
            agent,
            confirm_timeout: Duration::from_secs(45),
            verified_non_mainnet: false,
        })
    }

    pub fn rpc_url(&self) -> &str {
        &self.rpc_url
    }

    fn rpc_call(&self, method: &str, params: Value) -> Result<Value, ChainError> {
        let body = json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": method,
            "params": params,
        });
        let resp = self
            .agent
            .post(&self.rpc_url)
            .set("Content-Type", "application/json")
            .send_json(body)
            .map_err(|e| ChainError::Http(format!("{method}: {e}")))?;
        let val: Value = resp
            .into_json()
            .map_err(|e| ChainError::Http(format!("{method} json parse: {e}")))?;
        if let Some(err) = val.get("error") {
            return Err(ChainError::Rpc(format!("{method}: {err}")));
        }
        Ok(val.get("result").cloned().unwrap_or(Value::Null))
    }

    /// Query `getGenesisHash` and strictly refuse Mainnet-Beta.
    pub fn verify_not_mainnet(&mut self) -> Result<String, ChainError> {
        let res = self.rpc_call("getGenesisHash", json!([]))?;
        let genesis = res
            .as_str()
            .ok_or_else(|| ChainError::Rpc("getGenesisHash missing string".into()))?
            .to_string();
        if genesis == MAINNET_GENESIS_HASH {
            return Err(ChainError::MainnetForbidden(format!(
                "cluster genesis hash matches Solana mainnet-beta ({MAINNET_GENESIS_HASH})"
            )));
        }
        self.verified_non_mainnet = true;
        Ok(genesis)
    }

    pub fn get_latest_blockhash(&self) -> Result<Hash, ChainError> {
        let res = self.rpc_call("getLatestBlockhash", json!([{"commitment": "confirmed"}]))?;
        let bh_str = res
            .pointer("/value/blockhash")
            .and_then(|v| v.as_str())
            .ok_or_else(|| ChainError::Rpc(format!("missing blockhash: {res}")))?;
        let bytes = bs58::decode(bh_str)
            .into_vec()
            .map_err(|e| ChainError::Decode(format!("blockhash bs58: {e}")))?;
        let arr: [u8; 32] = bytes
            .try_into()
            .map_err(|_| ChainError::Decode("blockhash len != 32".into()))?;
        Ok(Hash::new_from_array(arr))
    }

    fn wait_confirmation(&self, sig: &str) -> Result<u64, ChainError> {
        let start = Instant::now();
        while start.elapsed() < self.confirm_timeout {
            let res = self.rpc_call(
                "getSignatureStatuses",
                json!([[sig], {"searchTransactionHistory": true}]),
            )?;
            if let Some(status) = res.pointer("/value/0") {
                if !status.is_null() {
                    if let Some(err) = status.get("err") {
                        if !err.is_null() {
                            return Err(ChainError::TransactionFailed {
                                message: format!("{err}"),
                                logs: String::new(),
                            });
                        }
                    }
                    let conf = status
                        .get("confirmationStatus")
                        .and_then(|v| v.as_str())
                        .unwrap_or("");
                    if conf == "confirmed" || conf == "finalized" {
                        let slot = status.get("slot").and_then(|v| v.as_u64()).unwrap_or(0);
                        return Ok(slot);
                    }
                }
            }
            std::thread::sleep(Duration::from_millis(250));
        }
        Err(ChainError::ConfirmTimeout(
            self.confirm_timeout.as_secs(),
            sig.to_string(),
        ))
    }

    fn fetch_tx_meta(&self, sig: &str) -> Result<(u64, u64, Vec<String>), ChainError> {
        let res = self.rpc_call(
            "getTransaction",
            json!([
                sig,
                {
                    "encoding": "json",
                    "commitment": "confirmed",
                    "maxSupportedTransactionVersion": 0
                }
            ]),
        );
        let val = res?;
        let cu = val
            .pointer("/meta/computeUnitsConsumed")
            .and_then(|v| v.as_u64())
            .unwrap_or(0);
        let fee = val
            .pointer("/meta/fee")
            .and_then(|v| v.as_u64())
            .ok_or_else(|| ChainError::Decode(format!("getTransaction {sig}: missing meta.fee")))?;
        let logs = val
            .pointer("/meta/logMessages")
            .and_then(|v| v.as_array())
            .map(|arr| {
                arr.iter()
                    .filter_map(|x| x.as_str().map(ToString::to_string))
                    .collect()
            })
            .unwrap_or_default();
        Ok((cu, fee, logs))
    }
}

impl ChainClient for RpcChainClient {
    fn get_slot(&self) -> Result<u64, ChainError> {
        let res = self.rpc_call("getSlot", json!([{"commitment": "confirmed"}]))?;
        res.as_u64()
            .ok_or_else(|| ChainError::Rpc(format!("getSlot non-u64: {res}")))
    }

    fn get_account_data(&self, address: &Address) -> Result<Option<Vec<u8>>, ChainError> {
        let res = self.rpc_call(
            "getAccountInfo",
            json!([address.to_string(), {"encoding": "base64", "commitment": "confirmed"}]),
        )?;
        let val = res.get("value").unwrap_or(&Value::Null);
        if val.is_null() {
            return Ok(None);
        }
        let b64 = val
            .pointer("/data/0")
            .and_then(|v| v.as_str())
            .ok_or_else(|| ChainError::Decode(format!("missing base64 data: {val}")))?;
        let bytes = BASE64
            .decode(b64)
            .map_err(|e| ChainError::Decode(format!("base64 decode: {e}")))?;
        Ok(Some(bytes))
    }

    fn get_account_owner(&self, address: &Address) -> Result<Option<Address>, ChainError> {
        let res = self.rpc_call(
            "getAccountInfo",
            json!([address.to_string(), {"encoding": "base64", "commitment": "confirmed"}]),
        )?;
        let val = res.get("value").unwrap_or(&Value::Null);
        if val.is_null() {
            return Ok(None);
        }
        let owner = val
            .get("owner")
            .and_then(|v| v.as_str())
            .ok_or_else(|| ChainError::Decode(format!("missing owner: {val}")))?;
        owner
            .parse()
            .map(Some)
            .map_err(|e| ChainError::Decode(format!("parse owner {owner}: {e}")))
    }

    fn get_lamports(&self, address: &Address) -> Result<u64, ChainError> {
        let res = self.rpc_call(
            "getBalance",
            json!([address.to_string(), {"commitment": "confirmed"}]),
        )?;
        Ok(res.pointer("/value").and_then(|v| v.as_u64()).unwrap_or(0))
    }

    fn get_program_accounts(
        &self,
        program_id: &Address,
        discriminator: &[u8; 8],
    ) -> Result<Vec<ProgramAccount>, ChainError> {
        let disc_b58 = bs58::encode(discriminator).into_string();
        let res = self.rpc_call(
            "getProgramAccounts",
            json!([
                program_id.to_string(),
                {
                    "encoding": "base64",
                    "commitment": "confirmed",
                    "filters": [
                        {
                            "memcmp": {
                                "offset": 0,
                                "bytes": disc_b58
                            }
                        }
                    ]
                }
            ]),
        )?;
        let arr = res
            .as_array()
            .ok_or_else(|| ChainError::Rpc(format!("getProgramAccounts non-array: {res}")))?;
        let mut out = Vec::with_capacity(arr.len());
        for entry in arr {
            let pk_str = entry
                .get("pubkey")
                .and_then(|v| v.as_str())
                .ok_or_else(|| ChainError::Decode("missing pubkey".into()))?;
            let address: Address = pk_str
                .parse()
                .map_err(|e| ChainError::Decode(format!("parse pubkey {pk_str}: {e}")))?;
            let lamports = entry
                .pointer("/account/lamports")
                .and_then(|v| v.as_u64())
                .unwrap_or(0);
            let b64 = entry
                .pointer("/account/data/0")
                .and_then(|v| v.as_str())
                .ok_or_else(|| ChainError::Decode("missing account data".into()))?;
            let data = BASE64
                .decode(b64)
                .map_err(|e| ChainError::Decode(format!("base64 decode: {e}")))?;
            out.push(ProgramAccount {
                address,
                data,
                lamports,
            });
        }
        Ok(out)
    }

    fn send_and_confirm(
        &mut self,
        ixs: &[Instruction],
        payer: &Keypair,
        signers: &[&Keypair],
    ) -> Result<TxReceipt, ChainError> {
        if !self.verified_non_mainnet {
            self.verify_not_mainnet()?;
        }
        let bh = self.get_latest_blockhash()?;
        let msg = Message::new_with_blockhash(ixs, Some(&payer.pubkey()), &bh);
        let tx = Transaction::new(signers, msg, bh);
        let raw = bincode::serialize(&tx)
            .map_err(|e| ChainError::Decode(format!("bincode serialize tx: {e}")))?;
        let tx_b64 = BASE64.encode(raw);
        let res = self.rpc_call(
            "sendTransaction",
            json!([
                tx_b64,
                {
                    "encoding": "base64",
                    "skipPreflight": false,
                    "preflightCommitment": "confirmed"
                }
            ]),
        )?;
        let sig = res
            .as_str()
            .ok_or_else(|| ChainError::Rpc(format!("sendTransaction missing sig: {res}")))?
            .to_string();
        let slot = self.wait_confirmation(&sig)?;
        let (compute_units, fee_lamports, logs) = self.fetch_tx_meta(&sig)?;
        Ok(TxReceipt {
            signature: sig,
            slot,
            compute_units,
            fee_lamports,
            logs,
        })
    }

    fn request_airdrop(&mut self, address: &Address, lamports: u64) -> Result<String, ChainError> {
        if !self.verified_non_mainnet {
            self.verify_not_mainnet()?;
        }
        let res = self.rpc_call(
            "requestAirdrop",
            json!([address.to_string(), lamports, {"commitment": "confirmed"}]),
        )?;
        let sig = res
            .as_str()
            .ok_or_else(|| ChainError::Rpc(format!("requestAirdrop missing sig: {res}")))?
            .to_string();
        let _ = self.wait_confirmation(&sig)?;
        Ok(sig)
    }

    fn supports_ed25519_precompile(&self) -> bool {
        true
    }
}

/// Derive the canonical Associated Token Account address for `(owner, mint, token_program)`.
pub fn derive_ata(owner: &Address, mint: &Address, token_program: &Address) -> Address {
    let ata_prog =
        Address::new_from_array(spl_associated_token_account_interface::program::ID.to_bytes());
    Address::find_program_address(
        &[owner.as_ref(), token_program.as_ref(), mint.as_ref()],
        &ata_prog,
    )
    .0
}

/// Load a Solana JSON keypair file (standard `[u8; 64]` JSON array produced by `solana-keygen`).
pub fn load_keypair_file(path: &Path) -> Result<Keypair, ChainError> {
    let text = std::fs::read_to_string(path)?;
    let bytes: Vec<u8> = serde_json::from_str(&text)
        .map_err(|e| ChainError::Decode(format!("keypair JSON {}: {e}", path.display())))?;
    let arr: [u8; 64] = bytes
        .try_into()
        .map_err(|_| ChainError::Decode(format!("keypair {} must be 64 bytes", path.display())))?;
    Keypair::try_from(&arr[..])
        .map_err(|e| ChainError::Decode(format!("invalid keypair {}: {e:?}", path.display())))
}
