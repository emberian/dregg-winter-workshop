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
    fn send_and_confirm(
        &mut self,
        ixs: &[Instruction],
        payer: &Keypair,
        signers: &[&Keypair],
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
    verified_non_mainnet: bool,
}

impl RpcChainClient {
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
        let mut backoff_ms = 500u64;
        for attempt in 0..7 {
            let resp = match self
                .agent
                .post(&self.rpc_url)
                .set("Content-Type", "application/json")
                .send_json(body.clone())
            {
                Ok(r) => r,
                Err(ureq::Error::Status(code, r))
                    if matches!(code, 429 | 500 | 502 | 503 | 504) && attempt < 6 =>
                {
                    let _ = r.into_string();
                    std::thread::sleep(Duration::from_millis(backoff_ms));
                    backoff_ms = (backoff_ms * 2).min(8_000);
                    continue;
                }
                Err(ureq::Error::Transport(_)) if attempt < 6 => {
                    std::thread::sleep(Duration::from_millis(backoff_ms));
                    backoff_ms = (backoff_ms * 2).min(8_000);
                    continue;
                }
                Err(e) => return Err(ChainError::Http(format!("{method}: {e}"))),
            };
            let val: Value = resp
                .into_json()
                .map_err(|e| ChainError::Http(format!("{method} json parse: {e}")))?;
            if let Some(err) = val.get("error") {
                let err_str = err.to_string();
                if (err_str.contains("429")
                    || err_str.contains("Too Many Requests")
                    || err_str.contains("Node is behind"))
                    && attempt < 6
                {
                    std::thread::sleep(Duration::from_millis(backoff_ms));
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
                        return Ok(status.get("slot").and_then(|v| v.as_u64()).unwrap_or(0));
                    }
                }
            }
            std::thread::sleep(Duration::from_millis(500));
        }
        Err(ChainError::ConfirmTimeout(
            self.confirm_timeout.as_secs(),
            sig.to_string(),
        ))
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
        let val = res.get("value").unwrap_or(&Value::Null);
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
        payer: &Keypair,
        signers: &[&Keypair],
    ) -> Result<TxReceipt, ChainError> {
        if !self.verified_non_mainnet {
            self.verify_not_mainnet()?;
        }
        let mut last_err = None;
        for attempt in 0..3 {
            let bh = self.get_latest_blockhash()?;
            let msg = Message::new_with_blockhash(ixs, Some(&payer.pubkey()), &bh);
            let tx = Transaction::new(signers, msg, bh);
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
            match self.wait_confirmation(&sig) {
                Ok(slot) => {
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
                Err(ChainError::ConfirmTimeout(_, _)) if attempt < 2 => {
                    last_err = Some(ChainError::ConfirmTimeout(
                        self.confirm_timeout.as_secs(),
                        sig,
                    ));
                    continue;
                }
                Err(e) => return Err(e),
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
        let _ = self.wait_confirmation(&sig)?;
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
    let ata_prog = Address::new_from_array(spl_associated_token_account_interface::program::ID.to_bytes());
    Address::find_program_address(
        &[owner.as_ref(), token_program.as_ref(), mint.as_ref()],
        &ata_prog,
    )
    .0
}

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
mod tests {
    use super::*;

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
