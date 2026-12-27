// SPDX-License-Identifier: AGPL-3.0-or-later
//! Only words opened against Seen can release money. The RPC's latest
//! state and transaction receipts are hints for scheduling calls.
use std::time::{Duration, Instant};

use dreggference_wire::solana_fill::evidence::state::{code_hash, storage_word};
use panzk_zkvm::solana_squared::market_evidence::Seen;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use super::admission::{GAS_LIMIT, call, word};
use super::{Address, Word};
use crate::chain_relayer::{Http, bytes, hex0, small, unhex};

#[derive(Clone, Copy, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Contract {
    pub address: Address,
    pub code_hash: Word,
}

pub(super) struct Evm {
    pub chain: u64,
    pub from: Address,
    pub max_fee: u64,
    pub url: String,
    pub http: Http,
}

impl Evm {
    fn rpc(&self, method: &str, params: Value) -> Result<Value, String> {
        self.http.call(&self.url, method, params).map_err(|e| format!("{method}: {e}"))
    }

    pub fn check_chain(&self) -> Result<(), String> {
        let chain = small(&self.rpc("eth_chainId", json!([]))?, "chain id").map_err(|e| e.to_string())?;
        if self.chain != chain {
            return Err(format!("expected chain {}, got {chain}", self.chain));
        }
        Ok(())
    }

    pub fn proven(&self, seen: &Seen, contract: Contract, slot: Word) -> Result<Word, String> {
        let (at, state) = seen.evm.get(&self.chain).and_then(|b| b.iter().last()).ok_or("no final execution block")?;
        let (account, paths) = self.http.proof(&self.url, &contract.address, &[slot], at).map_err(|e| e.to_string())?;
        if code_hash(state, &contract.address, &account)? != contract.code_hash {
            return Err("wrong contract code at finalized head".into());
        }
        Ok(storage_word(state, &contract.address, &slot, &account, &paths[0])?)
    }

    pub fn latest(&self, address: Address, slot: Word) -> Result<Word, String> {
        let v = self.rpc("eth_getStorageAt", json!([hex0(&address), hex0(&slot), "latest"]))?;
        bytes(&v, "storage").map_err(|e| e.to_string())
    }

    /// The time of the last block.
    pub fn now(&self) -> Result<u64, String> {
        let v = self.rpc("eth_getBlockByNumber", json!(["latest", false]))?;
        small(&v["timestamp"], "a block's time").map_err(|e| e.to_string())
    }

    fn tx(&self, to: Address, data: &[u8], value: u128, gas: u64) -> Value {
        json!({"from":hex0(&self.from), "to":hex0(&to), "data":hex0(data), "value":format!("{value:#x}"), "gas":format!("{gas:#x}")})
    }

    pub fn preview(&self, to: Address, data: &[u8]) -> Result<Vec<u8>, String> {
        let v = self.rpc("eth_call", json!([self.tx(to, data, 0, GAS_LIMIT), "latest"]))?;
        unhex(&v, "call result").map_err(|e| e.to_string())
    }

    pub fn marked(&self, gate: Address, signature: &str, key: Word) -> Result<bool, String> {
        let state = self.preview(gate, &call(signature, &[key]))?;
        if state == word(0) || state == word(1) {
            Ok(state == word(1))
        } else {
            Err("gate did not return a boolean".into())
        }
    }

    /// An operator-controlled signing RPC. Never send a user-provided
    /// transaction, call target, gas budget or access list.
    pub fn send(&self, to: Address, data: &[u8], value: u128, gas: u64) -> Result<(), String> {
        self.check_chain()?;
        let mut tx = self.tx(to, data, value, gas);
        let price = small(&self.rpc("eth_gasPrice", json!([]))?, "gas price").map_err(|e| e.to_string())?;
        if price > self.max_fee {
            return Err("gas price above solver limit".into());
        }
        tx["chainId"] = json!(format!("{:#x}", self.chain));
        tx["type"] = json!("0x2");
        tx["maxFeePerGas"] = json!(format!("{:#x}", self.max_fee));
        tx["maxPriorityFeePerGas"] = json!(format!("{:#x}", price.min(1_000_000_000)));
        tx["accessList"] = json!([]);
        self.rpc("eth_call", json!([tx, "pending"]))?;
        let id = self.rpc("eth_sendTransaction", json!([tx]))?;
        let hash = bytes::<32>(&id, "transaction hash").map_err(|e| e.to_string())?;
        eprintln!("chain {} submitted {}", self.chain, hex0(&hash));
        let start = Instant::now();
        loop {
            let r = self.rpc("eth_getTransactionReceipt", json!([id]))?;
            if !r.is_null() {
                if r["transactionHash"] != id || r["status"] != "0x1" {
                    return Err(format!("transaction {id} did not succeed"));
                }
                return Ok(());
            }
            if start.elapsed() >= Duration::from_secs(90) {
                return Err(format!("transaction {id} still pending"));
            }
            std::thread::sleep(Duration::from_millis(500));
        }
    }
}
