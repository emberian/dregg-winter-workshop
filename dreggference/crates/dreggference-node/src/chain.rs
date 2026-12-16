// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Unified Solana chain client abstraction ([`ChainClient`]) with two backends:
//! - [`RpcChainClient`]: talks real Solana JSON-RPC 2.0 over HTTP/HTTPS (`http://127.0.0.1:8899`
//!   or `https://api.devnet.solana.com`), strictly refusing Solana Mainnet-Beta. This is the only
//!   backend in a default build.
//! - `LiteSvmChainClient` (feature `litesvm-harness`): executes compiled SBF `.so` inside Agave's
//!   `LiteSVM`, for tests and local harnesses. The release node does not link the simulator.

use std::path::Path;
use std::time::{Duration, Instant};

use base64::engine::general_purpose::STANDARD as BASE64;
use base64::Engine;
use dreggference_sdk::{
    config_pda, ix_loader_close_buffer, ix_loader_init_buffer,
    ix_loader_write_buffer, loader_program_address, model_pda, operator_bond_pda,
    LOADER_BUFFER_HEADER, LOADER_WRITE_CHUNK,
};
use dreggference_wire::tab_escrow::TabEscrow;
use dreggference_wire::protocol::{
    ModelRecord, OperatorBond, ProtocolConfig,
};
use serde_json::{json, Value};
use solana_address::Address;
use solana_hash::Hash;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_message::Message;
use solana_program_pack::Pack;
use solana_signer::Signer;
use solana_system_interface::instruction as system_ix;
use solana_transaction::Transaction;
use spl_token_2022_interface::state::Account as TokenAccountState;
use thiserror::Error;

#[cfg(feature = "litesvm-harness")]
pub mod artifact_bounty;
#[cfg(feature = "litesvm-harness")]
#[path = "chain_litesvm.rs"]
mod litesvm_backend;
#[cfg(feature = "litesvm-harness")]
pub use litesvm_backend::{LiteSvmChainClient, LiteSvmDisputeExecutor};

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
    /// Duplicate submission alone establishes neither success nor finality.
    #[error("transaction already processed, reconcile the original signature")]
    AlreadyProcessed,
    #[error("transaction failed: {message}\nlogs:\n{logs}")]
    TransactionFailed { message: String, logs: String },
    #[error("account not found: {0}")]
    AccountNotFound(String),
    #[error("account decode error: {0}")]
    Decode(String),
    #[error("confirmation unresolved after {0}s for signature {1}; reconcile before resubmitting")]
    ConfirmTimeout(u64, String),
    #[error("I/O error: {0}")]
    Io(#[from] std::io::Error),
    #[error("transaction signing failed: {0}")]
    Signing(String),
}

#[derive(Clone, Debug)]
pub struct TxReceipt {
    pub signature: String,
    pub slot: u64,
    pub compute_units: u64,
    pub fee_lamports: u64,
    pub logs: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct ProgramAccount {
    pub address: Address,
    pub data: Vec<u8>,
    pub lamports: u64,
}

/// Summary of an on-chain account returned by `getAccountInfo`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AccountInfoSummary {
    pub owner: Address,
    pub lamports: u64,
    pub executable: bool,
    pub data: Vec<u8>,
}

/// Chain client interface shared across CLI, worker, watcher, and integration tests.
pub trait ChainClient {
    fn get_slot(&self) -> Result<u64, ChainError>;
    fn wait_for_slot(&mut self, target: u64) -> Result<(), ChainError> {
        let start = Instant::now();
        while self.get_slot()? < target {
            if start.elapsed() > Duration::from_secs(60) {
                return Err(ChainError::Rpc("slot did not advance".into()));
            }
            std::thread::sleep(Duration::from_millis(200));
        }
        Ok(())
    }
    fn get_account_info(&self, address: &Address) -> Result<Option<AccountInfoSummary>, ChainError>;
    fn get_account_data(&self, address: &Address) -> Result<Option<Vec<u8>>, ChainError>;
    fn get_account_owner(&self, address: &Address) -> Result<Option<Address>, ChainError>;
    fn get_lamports(&self, address: &Address) -> Result<u64, ChainError>;
    fn get_program_accounts(
        &self,
        program_id: &Address,
        discriminator: &[u8; 8],
    ) -> Result<Vec<ProgramAccount>, ChainError>;
    /// Accounts of `program_id` starting with `discriminator` whose data also equals `bytes` at
    /// `offset` for every `(offset, bytes)` in `memcmp`. A JSON-RPC client filters on the server.
    fn get_program_accounts_memcmp(
        &self,
        program_id: &Address,
        discriminator: &[u8; 8],
        memcmp: &[(usize, &[u8])],
    ) -> Result<Vec<ProgramAccount>, ChainError> {
        let mut all = self.get_program_accounts(program_id, discriminator)?;
        all.retain(|a| {
            memcmp
                .iter()
                .all(|(o, b)| a.data.get(*o..o.saturating_add(b.len())) == Some(*b))
        });
        Ok(all)
    }
    /// Pay with `payer` and sign with every key in `signers` (a remote [`Signer`] may refuse,
    /// which fails the call with [`ChainError::Signing`]).
    fn send_and_confirm(
        &mut self,
        ixs: &[Instruction],
        payer: &dyn Signer,
        signers: &[&dyn Signer],
    ) -> Result<TxReceipt, ChainError>;
    fn request_airdrop(&mut self, address: &Address, lamports: u64) -> Result<String, ChainError>;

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

    /// The `DRGTAB01` escrow at `tab`, or `None` if no account (or a shorter one) is there.
    fn fetch_tab(&self, tab: &Address) -> Result<Option<TabEscrow>, ChainError> {
        match self.get_account_data(tab)? {
            None => Ok(None),
            Some(data) if data.len() < TabEscrow::LEN => Ok(None),
            Some(data) => TabEscrow::unpack(&data)
                .map(Some)
                .ok_or_else(|| ChainError::Decode(format!("failed to unpack TabEscrow {tab}"))),
        }
    }

    fn minimum_balance_for_rent_exemption(&self, space: usize) -> Result<u64, ChainError> {
        Ok((space as u64 + 128).saturating_mul(6960))
    }

    /// Stage arbitrary witness bytes into a fresh native `BPFLoaderUpgradeab1e` buffer account
    /// (payload starts at offset [`LOADER_BUFFER_HEADER`] = 37).
    fn upload_loader_buffer(
        &mut self,
        payer: &Keypair,
        payload: &[u8],
    ) -> Result<Keypair, ChainError> {
        let buf = Keypair::new();
        let space = LOADER_BUFFER_HEADER + payload.len();
        let rent = self.minimum_balance_for_rent_exemption(space)?;
        let create = system_ix::create_account(
            &payer.pubkey(),
            &buf.pubkey(),
            rent,
            space as u64,
            &loader_program_address(),
        );
        let init = ix_loader_init_buffer(&buf.pubkey(), &payer.pubkey());
        self.send_and_confirm(&[create, init], payer, &[payer, &buf])?;
        for (idx, chunk) in payload.chunks(LOADER_WRITE_CHUNK).enumerate() {
            let offset = (idx * LOADER_WRITE_CHUNK) as u32;
            let write = ix_loader_write_buffer(&buf.pubkey(), &payer.pubkey(), offset, chunk);
            self.send_and_confirm(&[write], payer, &[payer])?;
        }
        Ok(buf)
    }

    /// Close a native `BPFLoaderUpgradeab1e` buffer back to `payer`, reclaiming 100% rent.
    fn close_loader_buffer(
        &mut self,
        payer: &Keypair,
        buffer: &Address,
    ) -> Result<TxReceipt, ChainError> {
        let close = ix_loader_close_buffer(buffer, &payer.pubkey(), &payer.pubkey());
        self.send_and_confirm(&[close], payer, &[payer])
    }
}

// ===============================================================================================
// Real Solana JSON-RPC 2.0 Client (Localnet & Devnet; Strictly Blocks Mainnet-Beta)
// ===============================================================================================

/// Clones share the same `ureq::Agent` and its reusable connection pool.
#[derive(Clone)]
pub struct RpcChainClient {
    rpc_url: String,
    agent: ureq::Agent,
    confirm_timeout: Duration,
    request_deadline: Option<Instant>,
    verified_non_mainnet: bool,
    /// `SetComputeUnitPrice` (micro-lamports per CU) prepended to every transaction, if set.
    compute_unit_price: Option<u64>,
}

enum SigState {
    Confirmed(u64),
    Processed,
    Unknown,
}

/// A successful send returns a signature to reconcile. Give it one polling
/// budget and a final status read. Only an expired blockhash with no observed
/// execution can yield Ok(None), the sole permission to sign another attempt.
fn confirm_submission(
    sig: &str,
    budget: Duration,
    mut status: impl FnMut() -> Result<SigState, ChainError>,
    valid: impl FnOnce() -> Result<bool, ChainError>,
) -> Result<Option<u64>, ChainError> {
    let start = Instant::now();
    let unresolved = || ChainError::ConfirmTimeout(start.elapsed().as_secs(), sig.to_owned());
    let mut processed = false;
    let mut poll = || match status() {
        Ok(state) => Ok(state),
        Err(e @ ChainError::TransactionFailed { .. }) => Err(e),
        Err(_) => Err(unresolved()),
    };
    while start.elapsed() < budget {
        match poll()? {
            SigState::Confirmed(slot) => return Ok(Some(slot)),
            SigState::Processed => processed = true,
            SigState::Unknown => {}
        }
        std::thread::sleep(Duration::from_millis(500).min(budget.saturating_sub(start.elapsed())));
    }
    let expired = matches!(valid(), Ok(false));
    match poll()? {
        SigState::Confirmed(slot) => Ok(Some(slot)),
        SigState::Unknown if expired && !processed => Ok(None),
        _ => Err(unresolved()),
    }
}

/// Environment variable read by [`RpcChainClient::new`] for a default priority fee.
pub const PRIORITY_FEE_ENV: &str = "DREGG_PRIORITY_FEE_MICROLAMPORTS";

/// `ixs` with a `SetComputeUnitPrice(micro_lamports)` in front, unless the caller already set a
/// price (a second one would make the transaction fail as a duplicate).
pub fn with_priority_fee(ixs: &[Instruction], micro_lamports: Option<u64>) -> Vec<Instruction> {
    let budget = solana_compute_budget_interface::id();
    let has_price = ixs.iter().any(|ix| ix.program_id == budget && ix.data.first() == Some(&3));
    match micro_lamports {
        Some(p) if p > 0 && !has_price => {
            let mut out = Vec::with_capacity(ixs.len() + 1);
            out.push(dreggference_sdk::ix_compute_unit_price(p));
            out.extend_from_slice(ixs);
            out
        }
        _ => ixs.to_vec(),
    }
}

// Inspect the RPC code and typed preflight error, never unrelated digits
// or program logs from the transaction being simulated.
fn already_processed(err: &Value) -> bool {
    if err["code"].as_i64() != Some(-32002) {
        return false;
    }
    match err.pointer("/data/err") {
        Some(Value::String(reason)) => reason == "AlreadyProcessed",
        None | Some(Value::Null) => err["message"].as_str().is_some_and(|text| {
            matches!(text.trim_end_matches('.').to_ascii_lowercase().as_str(),
                "transaction simulation failed: this transaction has already been processed"
                | "transaction simulation failed: transaction already processed")
        }),
        _ => false,
    }
}

fn transient_rpc_error(err: &Value) -> bool {
    matches!(err["code"].as_i64(), Some(429 | -32429 | -32005 | -32016))
        || err["message"].as_str().is_some_and(|text| {
            text.starts_with("Too Many Requests") || text.starts_with("Node is behind")
        })
}

impl RpcChainClient {
    /// Irreversible local retention decisions use a separate, trusted RPC observation.
    /// Keep the confirmed clock for receipt admission and transaction progress.
    pub(crate) fn defense_retention_slot(&self, program: &Address) -> Result<u64, ChainError> {
        use dreggference_wire::protocol::{DEFAULT_DISPUTE_OPEN_SLOTS, MIN_ONCHAIN_CHALLENGE_WINDOW_SLOTS};
        let mut reader = self.clone();
        let deadline = Instant::now() + Duration::from_secs(1);
        reader.request_deadline = Some(reader.request_deadline.map_or(deadline, |d| d.min(deadline)));
        let (address, bump) = config_pda(program);
        let snapshot = |commitment: &str| -> Result<(u64, u64), ChainError> {
            let result = reader.rpc_call("getAccountInfo", json!([
                address.to_string(), {"encoding":"base64", "commitment":commitment}
            ]))?;
            let slot = result.pointer("/context/slot").and_then(Value::as_u64)
                .ok_or_else(|| ChainError::Decode("missing defense config slot".into()))?;
            let value = &result["value"];
            let account = Self::decode_account_info(value)?
                .filter(|a| a.owner == *program && a.lamports > 0 && value["executable"] == false
                    && value["data"][1] == "base64" && a.data.len() == ProtocolConfig::LEN)
                .ok_or_else(|| ChainError::Decode("invalid defense config account".into()))?;
            let config = ProtocolConfig::unpack(&account.data)
                .filter(|cfg| cfg.bump == bump && cfg.challenge_window_slots >= MIN_ONCHAIN_CHALLENGE_WINDOW_SLOTS
                    && ProtocolConfig::min_required_unbond_slots(cfg.challenge_window_slots)
                        .is_some_and(|floor| cfg.unbond_slots >= floor))
                .ok_or_else(|| ChainError::Decode("invalid defense retention policy".into()))?;
            Ok((slot, config.challenge_window_slots))
        };
        // These observations share an RPC trust assumption. Defer through an
        // in-flight policy change instead of combining different schedules.
        let (slot, window) = snapshot("finalized")?;
        let (confirmed, pending) = snapshot("confirmed")?;
        if slot > confirmed || window != pending {
            return Err(ChainError::Rpc("inconsistent defense retention observations".into()));
        }
        // The journal's fixed interval already includes the default open window.
        Ok(slot.saturating_sub(window.saturating_sub(DEFAULT_DISPUTE_OPEN_SLOTS)))
    }

    pub fn new(rpc_url: impl Into<String>) -> Result<Self, ChainError> {
        let url = rpc_url.into();
        if url.to_ascii_lowercase().contains("mainnet") {
            return Err(ChainError::MainnetForbidden(url));
        }
        let agent = ureq::AgentBuilder::new()
            .timeout_connect(Duration::from_secs(15))
            .timeout_read(Duration::from_secs(45))
            .timeout_write(Duration::from_secs(20))
            .build();
        Ok(Self {
            rpc_url: url,
            agent,
            confirm_timeout: Duration::from_secs(75),
            request_deadline: None,
            verified_non_mainnet: false,
            compute_unit_price: std::env::var(PRIORITY_FEE_ENV).ok().and_then(|v| v.trim().parse().ok()),
        })
    }

    /// Prepend `SetComputeUnitPrice(micro_lamports)` to every transaction (`None` or 0: no fee).
    pub fn set_compute_unit_price(&mut self, micro_lamports: Option<u64>) {
        self.compute_unit_price = micro_lamports;
    }

    /// Whether a transaction signed over `bh` can still land.
    fn blockhash_valid(&self, bh: &Hash) -> Result<bool, ChainError> {
        let res = self.rpc_call("isBlockhashValid", json!([bh.to_string(), {"commitment": "processed"}]))?;
        res.pointer("/value")
            .and_then(Value::as_bool)
            .ok_or_else(|| ChainError::Rpc(format!("isBlockhashValid: {res}")))
    }

    pub fn rpc_url(&self) -> &str {
        &self.rpc_url
    }

    /// Read all funding accounts at the same confirmed bank, including
    /// explicit nulls for absent nullifiers. Never infer the slot from getSlot.
    pub(crate) fn confirmed_accounts(
        &self,
        addresses: &[Address],
        min_slot: u64,
    ) -> Result<(u64, Vec<Option<AccountInfoSummary>>), ChainError> {
        let keys: Vec<_> = addresses.iter().map(ToString::to_string).collect();
        let res = self.rpc_call(
            "getMultipleAccounts",
            json!([keys, {"encoding":"base64","commitment":"confirmed","minContextSlot":min_slot}]),
        )?;
        let slot = res.pointer("/context/slot").and_then(Value::as_u64)
            .filter(|slot| *slot >= min_slot)
            .ok_or_else(|| ChainError::Decode("stale or missing confirmed bank slot".into()))?;
        let accounts = Self::decode_escrow_snapshots(&res, addresses.len())?;
        for value in res["value"].as_array().expect("checked account batch") {
            if !value.is_null() && (value["executable"] != false
                || value["data"][1] != "base64"
                || !value["lamports"].as_u64().is_some_and(|n| n > 0))
            {
                return Err(ChainError::Decode("invalid confirmed data account".into()));
            }
        }
        Ok((slot, accounts))
    }

    /// Read one ordered batch of escrow snapshots for worker recovery.
    /// Reject a shortened result rather than shifting the remaining accounts.
    pub(crate) fn escrow_snapshots(&self, tabs: &[Address]) -> Result<Vec<Option<AccountInfoSummary>>, ChainError> {
        let keys: Vec<_> = tabs.iter().map(ToString::to_string).collect();
        let res = self.rpc_call(
            "getMultipleAccounts",
            json!([keys, {"encoding": "base64", "commitment": "confirmed"}]),
        )?;
        Self::decode_escrow_snapshots(&res, tabs.len())
    }

    fn decode_escrow_snapshots(res: &Value, expected: usize) -> Result<Vec<Option<AccountInfoSummary>>, ChainError> {
        let values = res.get("value").and_then(Value::as_array)
            .filter(|v| v.len() == expected)
            .ok_or_else(|| ChainError::Decode("wrong number of escrow snapshots".into()))?;
        values.iter().map(Self::decode_account_info).collect()
    }

    fn decode_account_info(val: &Value) -> Result<Option<AccountInfoSummary>, ChainError> {
        if val.is_null() {
            return Ok(None);
        }
        let owner_str = val
            .get("owner")
            .and_then(|v| v.as_str())
            .ok_or_else(|| ChainError::Decode(format!("missing owner: {val}")))?;
        let owner = owner_str
            .parse()
            .map_err(|e| ChainError::Decode(format!("parse owner {owner_str}: {e}")))?;
        let lamports = val.get("lamports").and_then(|v| v.as_u64()).unwrap_or(0);
        let executable = val.get("executable").and_then(|v| v.as_bool()).unwrap_or(false);
        let b64 = val
            .pointer("/data/0")
            .and_then(|v| v.as_str())
            .ok_or_else(|| ChainError::Decode(format!("missing base64 data: {val}")))?;
        let data = BASE64
            .decode(b64)
            .map_err(|e| ChainError::Decode(format!("base64 decode: {e}")))?;
        Ok(Some(AccountInfoSummary {
            owner,
            lamports,
            executable,
            data,
        }))
    }

    fn rpc_call(&self, method: &str, params: Value) -> Result<Value, ChainError> {
        let body = json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": method,
            "params": params,
        });
        let remaining = || -> Result<Option<Duration>, ChainError> {
            match self.request_deadline {
                None => Ok(None),
                Some(end) => end.checked_duration_since(Instant::now())
                    .filter(|d| !d.is_zero()).map(Some)
                    .ok_or_else(|| ChainError::Rpc("RPC deadline reached, retain pending journal".into())),
            }
        };
        let backoff = |ms| -> Result<(), ChainError> {
            let delay = Duration::from_millis(ms);
            std::thread::sleep(remaining()?.map_or(delay, |left| left.min(delay)));
            Ok(())
        };
        let mut backoff_ms = 500u64;
        for attempt in 0..7 {
            let mut request = self.agent.post(&self.rpc_url).set("Content-Type", "application/json");
            if let Some(left) = remaining()? {
                request = request.timeout(left);
            }
            let resp = match request.send_json(body.clone()) {
                Ok(r) => r,
                Err(ureq::Error::Status(code, r))
                    if matches!(code, 429 | 500 | 502 | 503 | 504) && attempt < 6 =>
                {
                    let _ = r.into_string();
                    backoff(backoff_ms)?;
                    backoff_ms = (backoff_ms * 2).min(8_000);
                    continue;
                }
                Err(ureq::Error::Transport(_)) if attempt < 6 => {
                    backoff(backoff_ms)?;
                    backoff_ms = (backoff_ms * 2).min(8_000);
                    continue;
                }
                // ureq's Display includes the URL, which may carry an RPC credential.
                Err(ureq::Error::Status(code, _)) => return Err(ChainError::Http(format!("{method}: HTTP {code}"))),
                Err(ureq::Error::Transport(e)) => return Err(ChainError::Http(format!("{method}: {:?}", e.kind()))),
            };
            let val: Value = resp
                .into_json()
                .map_err(|e| ChainError::Http(format!("{method} json parse: {e}")))?;
            if let Some(err) = val.get("error") {
                if method == "sendTransaction" && already_processed(err) {
                    return Err(ChainError::AlreadyProcessed);
                }
                if transient_rpc_error(err) && attempt < 6 {
                    backoff(backoff_ms)?;
                    backoff_ms = (backoff_ms * 2).min(8_000);
                    continue;
                }
                return Err(ChainError::Rpc(format!("{method}: {err}")));
            }
            return Ok(val.get("result").cloned().unwrap_or(Value::Null));
        }
        Err(ChainError::Rpc(format!("{method}: retry budget exhausted")))
    }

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

    /// One status read of `sig`; an error if it executed and failed.
    fn signature_state(&self, sig: &str) -> Result<SigState, ChainError> {
        let res = self.rpc_call("getSignatureStatuses", json!([[sig], {"searchTransactionHistory": true}]))?;
        let status = res.pointer("/value/0").ok_or_else(|| ChainError::Decode("missing signature status".into()))?;
        if status.is_null() {
            return Ok(SigState::Unknown);
        }
        if let Some(err) = status.get("err").filter(|e| !e.is_null()) {
            return Err(ChainError::TransactionFailed { message: format!("{err}"), logs: String::new() });
        }
        let conf = status.get("confirmationStatus").and_then(Value::as_str).unwrap_or("");
        Ok(if conf == "confirmed" || conf == "finalized" {
            SigState::Confirmed(status.get("slot").and_then(Value::as_u64).unwrap_or(0))
        } else {
            SigState::Processed
        })
    }

    fn fetch_tx_meta(&self, sig: &str) -> Result<(u64, u64, Vec<String>), ChainError> {
        for attempt in 0..12 {
            let val = self.rpc_call(
                "getTransaction",
                json!([
                    sig,
                    {
                        "encoding": "json",
                        "commitment": "confirmed",
                        "maxSupportedTransactionVersion": 0
                    }
                ]),
            )?;
            if val.is_null() {
                if attempt < 11 {
                    std::thread::sleep(Duration::from_millis(400));
                    continue;
                }
                return Err(ChainError::Rpc(format!("getTransaction null for {sig}")));
            }
            let cu = val
                .pointer("/meta/computeUnitsConsumed")
                .and_then(|v| v.as_u64())
                .unwrap_or(0);
            let fee = val
                .pointer("/meta/fee")
                .and_then(|v| v.as_u64())
                .unwrap_or(5_000);
            let logs = val
                .pointer("/meta/logMessages")
                .and_then(|v| v.as_array())
                .map(|arr| {
                    arr.iter()
                        .filter_map(|x| x.as_str().map(ToString::to_string))
                        .collect()
                })
                .unwrap_or_default();
            return Ok((cu, fee, logs));
        }
        Err(ChainError::Rpc(format!("getTransaction timeout for {sig}")))
    }
}

impl ChainClient for RpcChainClient {
    fn wait_for_slot(&mut self, target: u64) -> Result<(), ChainError> {
        let start = Instant::now();
        while self.get_slot()? < target {
            if start.elapsed() > Duration::from_secs(180) {
                return Err(ChainError::Rpc("slot did not advance".into()));
            }
            std::thread::sleep(Duration::from_millis(600));
        }
        Ok(())
    }

    fn upload_loader_buffer(
        &mut self,
        payer: &Keypair,
        payload: &[u8],
    ) -> Result<Keypair, ChainError> {
        if !self.verified_non_mainnet {
            self.verify_not_mainnet()?;
        }
        let buf = Keypair::new();
        let space = LOADER_BUFFER_HEADER + payload.len();
        let rent = self.minimum_balance_for_rent_exemption(space)?;
        let create = system_ix::create_account(
            &payer.pubkey(),
            &buf.pubkey(),
            rent,
            space as u64,
            &loader_program_address(),
        );
        let init = ix_loader_init_buffer(&buf.pubkey(), &payer.pubkey());
        self.send_and_confirm(&[create, init], payer, &[payer, &buf])?;

        let chunks: Vec<(u32, &[u8])> = payload
            .chunks(LOADER_WRITE_CHUNK)
            .enumerate()
            .map(|(idx, c)| ((idx * LOADER_WRITE_CHUNK) as u32, c))
            .collect();

        // Pipeline write chunks in modest batches so Devnet confirms ~170 writes in ~25s
        // without hitting public RPC rate limits.
        const BATCH_SIZE: usize = 8;
        let is_local = self.rpc_url.contains("127.0.0.1") || self.rpc_url.contains("localhost");
        let send_gap_ms = if is_local { 5 } else { 110 };

        for batch in chunks.chunks(BATCH_SIZE) {
            let mut remaining: Vec<(u32, &[u8])> = batch.to_vec();
            for round in 0..4 {
                if remaining.is_empty() {
                    break;
                }
                let bh = self.get_latest_blockhash()?;
                let mut pending: Vec<(String, (u32, &[u8]))> = Vec::with_capacity(remaining.len());
                for &(offset, chunk) in &remaining {
                    let ix = ix_loader_write_buffer(&buf.pubkey(), &payer.pubkey(), offset, chunk);
                    let msg = Message::new_with_blockhash(&[ix], Some(&payer.pubkey()), &bh);
                    let tx = Transaction::new(&[payer], msg, bh.clone());
                    let wire = bincode::serialize(&tx)
                        .map_err(|e| ChainError::Decode(format!("serialize tx: {e}")))?;
                    let b64 = BASE64.encode(wire);
                    let res = self.rpc_call(
                        "sendTransaction",
                        json!([b64, {"encoding": "base64", "preflightCommitment": "confirmed", "skipPreflight": true}]),
                    )?;
                    let sig = res
                        .as_str()
                        .ok_or_else(|| ChainError::Rpc(format!("sendTransaction non-string: {res}")))?
                        .to_string();
                    pending.push((sig, (offset, chunk)));
                    std::thread::sleep(Duration::from_millis(send_gap_ms));
                }

                let start = Instant::now();
                let mut still_waiting = pending;
                while !still_waiting.is_empty() && start.elapsed() < Duration::from_secs(30) {
                    std::thread::sleep(Duration::from_millis(if is_local { 150 } else { 550 }));
                    let sigs: Vec<&str> = still_waiting.iter().map(|(s, _)| s.as_str()).collect();
                    let res = self.rpc_call(
                        "getSignatureStatuses",
                        json!([sigs, {"searchTransactionHistory": false}]),
                    )?;
                    let Some(vals) = res.get("value").and_then(|v| v.as_array()) else {
                        continue;
                    };
                    let mut next_waiting = Vec::new();
                    for (entry, st) in still_waiting.into_iter().zip(vals.iter()) {
                        if !st.is_null() {
                            if let Some(err) = st.get("err") {
                                if !err.is_null() {
                                    return Err(ChainError::TransactionFailed {
                                        message: format!("buffer write offset {}: {err}", entry.1 .0),
                                        logs: String::new(),
                                    });
                                }
                            }
                            let conf = st
                                .get("confirmationStatus")
                                .and_then(|v| v.as_str())
                                .unwrap_or("");
                            if conf == "confirmed" || conf == "finalized" {
                                continue;
                            }
                        }
                        next_waiting.push(entry);
                    }
                    still_waiting = next_waiting;
                }
                remaining = still_waiting.into_iter().map(|(_, item)| item).collect();
                if !remaining.is_empty() && round == 3 {
                    return Err(ChainError::Rpc(format!(
                        "loader buffer write timed out with {} unconfirmed chunk(s)",
                        remaining.len()
                    )));
                }
            }
        }
        Ok(buf)
    }
    fn get_slot(&self) -> Result<u64, ChainError> {
        let res = self.rpc_call("getSlot", json!([{"commitment": "confirmed"}]))?;
        res.as_u64()
            .ok_or_else(|| ChainError::Rpc(format!("getSlot non-u64: {res}")))
    }

    fn get_account_info(&self, address: &Address) -> Result<Option<AccountInfoSummary>, ChainError> {
        let res = self.rpc_call(
            "getAccountInfo",
            json!([address.to_string(), {"encoding": "base64", "commitment": "confirmed"}]),
        )?;
        Self::decode_account_info(res.get("value").unwrap_or(&Value::Null))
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
        self.get_program_accounts_memcmp(program_id, discriminator, &[])
    }

    fn get_program_accounts_memcmp(
        &self,
        program_id: &Address,
        discriminator: &[u8; 8],
        memcmp: &[(usize, &[u8])],
    ) -> Result<Vec<ProgramAccount>, ChainError> {
        let mut filters = vec![json!({"memcmp": {
            "offset": 0,
            "bytes": bs58::encode(discriminator).into_string(),
        }})];
        for (offset, bytes) in memcmp {
            filters.push(json!({"memcmp": {
                "offset": offset,
                "bytes": bs58::encode(bytes).into_string(),
            }}));
        }
        let res = self.rpc_call(
            "getProgramAccounts",
            json!([
                program_id.to_string(),
                {
                    "encoding": "base64",
                    "commitment": "confirmed",
                    "filters": filters,
                }
            ]),
        )?;
        let arr = res
            .as_array()
            .ok_or_else(|| ChainError::Rpc(format!("getProgramAccounts non-array: {res}")))?;
        let mut out = Vec::with_capacity(arr.len());
        for item in arr {
            let pk_str = item
                .get("pubkey")
                .and_then(|v| v.as_str())
                .ok_or_else(|| ChainError::Decode("missing pubkey".into()))?;
            let address: Address = pk_str
                .parse()
                .map_err(|e| ChainError::Decode(format!("parse pubkey {pk_str}: {e}")))?;
            let b64 = item
                .pointer("/account/data/0")
                .and_then(|v| v.as_str())
                .ok_or_else(|| ChainError::Decode("missing base64".into()))?;
            let data = BASE64
                .decode(b64)
                .map_err(|e| ChainError::Decode(format!("base64 decode: {e}")))?;
            let lamports = item
                .pointer("/account/lamports")
                .and_then(|v| v.as_u64())
                .unwrap_or(0);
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
        payer: &dyn Signer,
        signers: &[&dyn Signer],
    ) -> Result<TxReceipt, ChainError> {
        if !self.verified_non_mainnet {
            self.verify_not_mainnet()?;
        }
        let ixs = with_priority_fee(ixs, self.compute_unit_price);
        let mut last_err = None;
        for attempt in 0..3 {
            let bh = self.get_latest_blockhash()?;
            let msg = Message::new_with_blockhash(&ixs, Some(&payer.pubkey()), &bh);
            let mut tx = Transaction::new_unsigned(msg);
            tx.try_sign(signers, bh.clone()).map_err(|e| ChainError::Signing(e.to_string()))?;
            let wire = bincode::serialize(&tx)
                .map_err(|e| ChainError::Decode(format!("serialize tx: {e}")))?;
            let b64 = BASE64.encode(wire);
            let res = match self.rpc_call(
                "sendTransaction",
                json!([b64, {"encoding": "base64", "preflightCommitment": "confirmed", "skipPreflight": false}]),
            ) {
                Ok(r) => r,
                Err(ChainError::Rpc(msg))
                    if (msg.contains("Blockhash not found")
                        || msg.contains("block height exceeded"))
                        && attempt < 2 =>
                {
                    last_err = Some(ChainError::Rpc(msg));
                    std::thread::sleep(Duration::from_millis(600));
                    continue;
                }
                // Preflight simulated the transaction and the runtime or program refused it.
                Err(ChainError::Rpc(msg)) if msg.contains("Transaction simulation failed") => {
                    return Err(ChainError::TransactionFailed {
                        message: msg,
                        logs: String::new(),
                    })
                }
                Err(e) => return Err(e),
            };
            let sig = res
                .as_str()
                .ok_or_else(|| ChainError::Rpc(format!("sendTransaction non-string: {res}")))?
                .to_string();
            let slot = confirm_submission(
                &sig, self.confirm_timeout, || self.signature_state(&sig),
                || self.blockhash_valid(&bh),
            )?;
            match slot {
                Some(slot) => {
                    let (cu, fee, logs) =
                        self.fetch_tx_meta(&sig).unwrap_or((0, 5_000, Vec::new()));
                    return Ok(TxReceipt {
                        signature: sig,
                        slot,
                        compute_units: cu,
                        fee_lamports: fee,
                        logs,
                    });
                }
                None => {
                    last_err = Some(ChainError::ConfirmTimeout(self.confirm_timeout.as_secs(), sig));
                    continue;
                }
            }
        }
        Err(last_err.unwrap_or_else(|| ChainError::Rpc("send_and_confirm exhausted".into())))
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
            .ok_or_else(|| ChainError::Rpc(format!("requestAirdrop non-string: {res}")))?
            .to_string();
        // An airdrop has no locally known blockhash or automatic retry.
        confirm_submission(&sig, self.confirm_timeout, || self.signature_state(&sig), || Ok(true))?;
        Ok(sig)
    }

    fn minimum_balance_for_rent_exemption(&self, space: usize) -> Result<u64, ChainError> {
        let res = self.rpc_call("getMinimumBalanceForRentExemption", json!([space]))?;
        res.as_u64()
            .ok_or_else(|| ChainError::Rpc(format!("rent non-u64: {res}")))
    }
}

/// Derive the canonical Associated Token Account address for `(owner, mint, token_program)`.
pub fn derive_ata(owner: &Address, mint: &Address, token_program: &Address) -> Address {
    dreggference_sdk::associated_token_address(owner, mint, token_program)
}

/// The idempotent `CreateIdempotent` instructions, `payer` funding, for every distinct wallet of
/// `wallets` whose associated token account for `mint` does not exist on chain yet (GLM-PE-U-7).
///
/// The program pays a token claim or channel settlement only into an existing token account
/// owned by each recipient, so the first SPL / Token-2022 payout on a new mint (a USDC claim to a
/// treasury, model creator or worker that never held USDC) would otherwise revert. Prepended to
/// that first payout's transaction, they make it land; every later probe finds the accounts and
/// returns nothing, and if a racing transaction creates one first the instruction is a no-op.
pub fn missing_ata_ixs<C: ChainClient + ?Sized>(
    chain: &C,
    payer: &Address,
    mint: &Address,
    token_program: &Address,
    wallets: &[Address],
) -> Result<Vec<Instruction>, ChainError> {
    let mut seen: Vec<Address> = Vec::with_capacity(wallets.len());
    let mut ixs = Vec::new();
    for wallet in wallets {
        if seen.contains(wallet) {
            continue;
        }
        seen.push(*wallet);
        if chain.get_account_data(&derive_ata(wallet, mint, token_program))?.is_none() {
            ixs.push(dreggference_sdk::ix_create_associated_token_account_idempotent(
                payer,
                wallet,
                mint,
                token_program,
            ));
        }
    }
    Ok(ixs)
}

/// Compute units one associated token account creation may take inside a payout transaction
/// (`CreateIdempotent` on a Token-2022 mint, including its `GetAccountDataSize` and
/// `InitializeImmutableOwner` CPIs, measures well under this).
pub const ATA_CREATE_COMPUTE_UNITS: u32 = 40_000;

/// Load a Solana JSON keypair file (64-element byte array).
pub fn load_keypair_file(path: &Path) -> Result<Keypair, ChainError> {
    let raw = std::fs::read_to_string(path)?;
    let bytes: Vec<u8> =
        serde_json::from_str(&raw).map_err(|e| ChainError::Decode(format!("keypair JSON: {e}")))?;
    let arr: [u8; 64] = bytes
        .try_into()
        .map_err(|_| ChainError::Decode("keypair JSON must contain 64 bytes".into()))?;
    Keypair::try_from(&arr[..]).map_err(|e| ChainError::Decode(format!("invalid keypair: {e}")))
}

#[cfg(test)]
mod priority_fee_tests {
    use super::*;

    #[test]
    fn priority_fee_is_prepended_once_and_never_duplicated() {
        let ix = system_ix::transfer(&Address::new_unique(), &Address::new_unique(), 1);
        assert_eq!(with_priority_fee(&[ix.clone()], None), vec![ix.clone()]);
        assert_eq!(with_priority_fee(&[ix.clone()], Some(0)), vec![ix.clone()]);
        let priced = with_priority_fee(&[ix.clone()], Some(1_000));
        assert_eq!(priced, vec![dreggference_sdk::ix_compute_unit_price(1_000), ix.clone()]);
        assert_eq!(with_priority_fee(&priced, Some(5)), priced, "a caller-set price is kept, not doubled");
        let limit_only = vec![dreggference_sdk::ix_compute_unit_limit(200_000), ix.clone()];
        assert_eq!(with_priority_fee(&limit_only, Some(7)).len(), 3, "a CU limit is not a price");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unresolved_confirmation_keeps_signature_and_never_resigns_processed() {
        let mut reads = 0;
        let result = confirm_submission("original", Duration::ZERO, || {
            reads += 1;
            Ok(SigState::Processed)
        }, || Ok(false));
        assert!(matches!(result, Err(ChainError::ConfirmTimeout(_, sig)) if sig == "original"));
        assert_eq!(reads, 1);
        let unknown = || Ok(SigState::Unknown);
        let once = |valid| confirm_submission("original", Duration::ZERO, unknown, || valid);
        assert!(matches!(once(Ok(true)), Err(ChainError::ConfirmTimeout(..))));
        assert!(matches!(once(Err(ChainError::Rpc("offline".into()))), Err(ChainError::ConfirmTimeout(..))));
        assert_eq!(once(Ok(false)).unwrap(), None);
        assert_eq!(
            confirm_submission("original", Duration::ZERO, || Ok(SigState::Confirmed(42)), || Ok(false)).unwrap(),
            Some(42)
        );
    }

    #[test]
    fn compacted_voucher_snapshot_order_and_count() {
        let owner = Address::new_unique();
        let batch = json!({"value": [null, {
            "owner": owner.to_string(), "lamports": 1, "executable": false,
            "data": [BASE64.encode([2, 3, 4]), "base64"]
        }]});
        let decoded = RpcChainClient::decode_escrow_snapshots(&batch, 2).unwrap();
        assert!(decoded[0].is_none());
        let info = decoded[1].as_ref().unwrap();
        assert_eq!(info.owner, owner);
        assert_eq!(info.data, [2, 3, 4]);
        assert!(RpcChainClient::decode_escrow_snapshots(&batch, 3).is_err());
        assert!(RpcChainClient::decode_escrow_snapshots(&batch, 1).is_err());
    }

    #[test]
    fn ata_program_and_address_match_the_associated_token_interface() {
        let iface = Address::new_from_array(spl_associated_token_account_interface::program::ID.to_bytes());
        assert_eq!(dreggference_sdk::associated_token_program_address(), iface);
        let (owner, mint) = (Address::new_unique(), Address::new_unique());
        for token_program in [
            dreggference_sdk::token_program_address(),
            dreggference_sdk::token_2022_program_address(),
        ] {
            let want = Address::find_program_address(
                &[owner.as_ref(), token_program.as_ref(), mint.as_ref()],
                &iface,
            )
            .0;
            assert_eq!(derive_ata(&owner, &mint, &token_program), want);
            let ix = dreggference_sdk::ix_create_associated_token_account_idempotent(
                &owner,
                &owner,
                &mint,
                &token_program,
            );
            assert_eq!(ix.program_id, iface);
            assert_eq!(ix.data, vec![1], "CreateIdempotent, never the failing Create");
            assert_eq!(ix.accounts[1].pubkey, want);
            assert!(ix.accounts[0].is_signer && ix.accounts[0].is_writable);
            assert_eq!(ix.accounts[5].pubkey, token_program);
        }
    }

    /// Accounts by address; nothing else is read by [`missing_ata_ixs`].
    struct Accounts(std::collections::HashMap<Address, Vec<u8>>);

    impl ChainClient for Accounts {
        fn get_slot(&self) -> Result<u64, ChainError> {
            Ok(0)
        }
        fn get_account_info(&self, _: &Address) -> Result<Option<AccountInfoSummary>, ChainError> {
            unreachable!("not probed")
        }
        fn get_account_data(&self, address: &Address) -> Result<Option<Vec<u8>>, ChainError> {
            Ok(self.0.get(address).cloned())
        }
        fn get_account_owner(&self, _: &Address) -> Result<Option<Address>, ChainError> {
            unreachable!("not probed")
        }
        fn get_lamports(&self, _: &Address) -> Result<u64, ChainError> {
            unreachable!("not probed")
        }
        fn get_program_accounts(&self, _: &Address, _: &[u8; 8]) -> Result<Vec<ProgramAccount>, ChainError> {
            unreachable!("not probed")
        }
        fn send_and_confirm(&mut self, _: &[Instruction], _: &dyn solana_signer::Signer, _: &[&dyn solana_signer::Signer]) -> Result<TxReceipt, ChainError> {
            unreachable!("nothing is sent")
        }
        fn request_airdrop(&mut self, _: &Address, _: u64) -> Result<String, ChainError> {
            unreachable!("nothing is sent")
        }
    }

    #[test]
    fn first_claim_creates_only_the_missing_recipient_token_accounts_once() {
        let (payer, mint) = (Address::new_unique(), Address::new_unique());
        let token_program = dreggference_sdk::token_2022_program_address();
        let (worker, treasury, royalty) = (Address::new_unique(), Address::new_unique(), Address::new_unique());
        let mut chain = Accounts(Default::default());
        chain.0.insert(derive_ata(&worker, &mint, &token_program), vec![0; 165]);
        // Treasury and royalty never held this mint; the royalty key doubles as the treasury here.
        let ixs = missing_ata_ixs(&chain, &payer, &mint, &token_program, &[worker, treasury, royalty, treasury])
            .unwrap();
        let created: Vec<Address> = ixs.iter().map(|ix| ix.accounts[2].pubkey).collect();
        assert_eq!(created, vec![treasury, royalty], "the worker's existing ATA is left alone, no duplicate");
        assert!(ixs.iter().all(|ix| ix.data == vec![1] && ix.accounts[0].pubkey == payer));
        // Once they exist, the next claim prepends nothing.
        for w in [treasury, royalty] {
            chain.0.insert(derive_ata(&w, &mint, &token_program), vec![0; 165]);
        }
        assert!(missing_ata_ixs(&chain, &payer, &mint, &token_program, &[worker, treasury, royalty])
            .unwrap()
            .is_empty());
    }

    #[test]
    fn rpc_client_strictly_blocks_mainnet_urls() {
        assert!(matches!(
            RpcChainClient::new("https://api.mainnet-beta.solana.com"),
            Err(ChainError::MainnetForbidden(_))
        ));
        assert!(RpcChainClient::new("http://127.0.0.1:8899").is_ok());
        assert!(RpcChainClient::new("https://api.devnet.solana.com").is_ok());
    }
}

pub mod payword;
