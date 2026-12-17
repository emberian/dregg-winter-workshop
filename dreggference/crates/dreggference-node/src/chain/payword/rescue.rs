//! Two preauthorized System transfers for the private departure harness.
//!
//! The controller checks the paired reserve and job commitments first. Keep
//! the resulting pin independently, then drop the signer. A signed file is
//! spend-capable until its blockhash expires. The two recipients need not
//! cooperate, and Solana does not enforce the controller's dispatch order.
//! Recovery requires trusted confirmed RPC history. There is deliberately
//! no replacement signature or refund of capacity for an unknown outcome.
pub use super::Progress;
use super::{bad, broadcast_wire, risk::SIGNATURE_FEE as FEE, Session};
use crate::chain::{ChainError, RpcChainClient};
use base64::{engine::general_purpose::STANDARD as BASE64, Engine};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use solana_address::Address;
use solana_hash::Hash;
use solana_message::Message;
use solana_signer::Signer;
use solana_system_interface::instruction::transfer;
use solana_transaction::Transaction;
use std::{fs::File, io::Write, path::Path};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Assignment {
    pub job: [u8; 32],
    pub destination: Address,
    /// Net amount, excluding the signature fee in the reserve ticket.
    pub amount: u64,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Wires {
    slot: u64,
    floor: u64,
    block: [u8; 32],
    last_valid: u64,
    bytes: [String; 2],
}

pub struct Pair {
    payer: Address,
    genesis: [u8; 32],
    capital: u64,
    assignments: [Assignment; 2],
    signatures: [String; 2],
    wires: Wires,
    opened: bool,
}

fn network(rpc: &RpcChainClient, genesis: [u8; 32]) -> Result<(), ChainError> {
    if !rpc
        .rpc_url()
        .strip_prefix("http://")
        .and_then(|v| v.parse::<std::net::SocketAddrV4>().ok())
        .is_some_and(|v| v.ip().is_loopback())
        || rpc.rpc_call("getGenesisHash", json!([]))? != bs58::encode(genesis).into_string()
    {
        return Err(bad("expected the enrolled loopback bank"));
    }
    Ok(())
}

fn check_terms(
    payer: Address,
    assignments: &[Assignment; 2],
    capital: u64,
    floor: u64,
) -> Result<(), ChainError> {
    let [a, b] = assignments;
    if floor == 0
        || payer == Address::default()
        || a.job == b.job
        || a.destination == b.destination
        || assignments.iter().any(|x| {
            x.destination == payer || x.destination == Address::default() || x.amount < floor
        })
        || a.amount
            .checked_add(b.amount)
            .and_then(|s| s.checked_add(2 * FEE))
            .and_then(|s| s.checked_add(floor))
            != Some(capital)
    {
        return Err(bad("invalid paired rescue terms or capital"));
    }
    Ok(())
}

fn message(payer: Address, a: Assignment, block: &Hash) -> Message {
    Message::new_with_blockhash(
        &[transfer(&payer, &a.destination, a.amount)],
        Some(&payer),
        block,
    )
}

fn accounts(
    rpc: &RpcChainClient,
    keys: &[Address],
    min: u64,
    expected: u64,
    dispatched: Option<u64>,
) -> Result<Option<u64>, ChainError> {
    let (slot, rows) = rpc.confirmed_accounts(keys, min)?;
    if let Some(amount) = dispatched {
        // A confirmed bank may show the transfer before transaction history
        // catches up. This is neither a receipt nor a reason to send again.
        if rows[0]
            .as_ref()
            .is_some_and(|a| a.lamports == expected - amount - FEE)
            && rows[1].as_ref().is_some_and(|a| a.lamports == amount)
        {
            return Ok(None);
        }
    }
    if !rows[0].as_ref().is_some_and(|a| {
        a.owner == Address::default() && a.data.is_empty() && a.lamports == expected
    }) || rows[1..].iter().any(Option::is_some)
    {
        return Err(bad("unexpected rescue balance or destination"));
    }
    Ok(Some(slot))
}

fn fee(rpc: &RpcChainClient, slot: u64, tx: &Transaction) -> Result<(), ChainError> {
    let quote = rpc.rpc_call(
        "getFeeForMessage",
        json!([BASE64.encode(tx.message_data()),
        {"commitment":"confirmed","minContextSlot":slot}]),
    )?;
    if quote["value"].as_u64() != Some(FEE) {
        return Err(bad("rescue fee changed or unavailable"));
    }
    Ok(())
}

impl Pair {
    /// Use a dedicated payer exactly funded for both assigned transfers.
    /// Both messages are priced before the first signing request.
    pub fn prepare(
        rpc: &RpcChainClient,
        payer: &dyn Signer,
        genesis: [u8; 32],
        capital: u64,
        assignments: [Assignment; 2],
    ) -> Result<Self, ChainError> {
        network(rpc, genesis)?;
        let address = payer
            .try_pubkey()
            .map_err(|e| ChainError::Signing(e.to_string()))?;
        let floor = rpc
            .rpc_call("getMinimumBalanceForRentExemption", json!([0]))?
            .as_u64()
            .ok_or_else(|| bad("rescue rent floor"))?;
        check_terms(address, &assignments, capital, floor)?;
        let slot = accounts(
            rpc,
            &[
                address,
                assignments[0].destination,
                assignments[1].destination,
            ],
            0,
            capital,
            None,
        )?
        .ok_or_else(|| bad("rescue preflight missing"))?;
        let (block, last_valid) = Session::default().blockhash(rpc, slot, None)?;
        let mut txs = assignments.map(|a| Transaction::new_unsigned(message(address, a, &block)));
        for tx in &txs {
            fee(rpc, slot, tx)?;
        }
        for tx in &mut txs {
            tx.try_sign(&[payer], block.clone())
                .map_err(|e| ChainError::Signing(e.to_string()))?;
            tx.verify().map_err(|_| bad("invalid rescue signature"))?;
        }
        let encode = |tx: &Transaction| {
            wincode::serialize(tx)
                .map(|raw| BASE64.encode(raw))
                .map_err(|_| bad("rescue wire encoding"))
        };
        Ok(Self {
            payer: address,
            genesis,
            capital,
            assignments,
            signatures: txs.each_ref().map(|tx| tx.signatures[0].to_string()),
            wires: Wires {
                slot,
                floor,
                block: block.to_bytes(),
                last_valid,
                bytes: [encode(&txs[0])?, encode(&txs[1])?],
            },
            opened: false,
        })
    }

    fn pin(
        payer: Address,
        genesis: [u8; 32],
        capital: u64,
        assignments: &[Assignment; 2],
        raw: &[u8],
    ) -> [u8; 32] {
        let mut digest = Sha256::new();
        digest.update(b"dww/rescue-pair/v1\0");
        digest.update(payer.as_ref());
        digest.update(genesis);
        digest.update(capital.to_le_bytes());
        for a in assignments {
            digest.update(a.job);
            digest.update(a.destination.as_ref());
            digest.update(a.amount.to_le_bytes());
        }
        digest.update(raw);
        digest.finalize().into()
    }

    pub fn save(&self, path: &Path) -> Result<[u8; 32], ChainError> {
        let raw = serde_json::to_vec(&self.wires).map_err(|_| bad("rescue encode"))?;
        let dir = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let mut tmp = tempfile::NamedTempFile::new_in(dir)?;
        tmp.write_all(&raw)?;
        tmp.as_file().sync_all()?;
        tmp.persist_noclobber(path).map_err(|e| e.error)?;
        File::open(dir)?.sync_all()?;
        Ok(Self::pin(
            self.payer,
            self.genesis,
            self.capital,
            &self.assignments,
            &raw,
        ))
    }

    pub fn open(
        path: &Path,
        pin: [u8; 32],
        payer: Address,
        genesis: [u8; 32],
        capital: u64,
        assignments: [Assignment; 2],
    ) -> Result<Self, ChainError> {
        let raw = std::fs::read(path)?;
        if pin != Self::pin(payer, genesis, capital, &assignments, &raw) {
            return Err(bad("rescue pair pin mismatch"));
        }
        let wires: Wires = serde_json::from_slice(&raw).map_err(|_| bad("invalid rescue pair"))?;
        check_terms(payer, &assignments, capital, wires.floor)?;
        let mut signatures = [String::new(), String::new()];
        for (i, a) in assignments.iter().enumerate() {
            let tx = Self::decode(&wires.bytes[i])?;
            if tx.message != message(payer, *a, &Hash::new_from_array(wires.block)) {
                return Err(bad("rescue wire does not match assignment"));
            }
            tx.verify().map_err(|_| bad("invalid rescue signature"))?;
            signatures[i] = tx.signatures[0].to_string();
        }
        Ok(Self {
            payer,
            genesis,
            capital,
            assignments,
            signatures,
            wires,
            opened: true,
        })
    }

    fn decode(bytes: &str) -> Result<Transaction, ChainError> {
        let raw = BASE64
            .decode(bytes)
            .map_err(|_| bad("rescue packet base64"))?;
        if raw.len() != 215 || raw[0] != 1 {
            return Err(bad("expected single-signature rescue transfer"));
        }
        wincode::deserialize(&raw).map_err(|_| bad("rescue transaction"))
    }

    pub fn signature(&self, index: usize) -> Result<&str, ChainError> {
        self.signatures
            .get(index)
            .map(String::as_str)
            .ok_or_else(|| bad("unknown rescue assignment"))
    }

    fn balance(&self, i: usize) -> u64 {
        if i == 0 {
            self.capital
        } else {
            self.capital - self.assignments[0].amount - FEE
        }
    }

    fn landed(&self, rpc: &RpcChainClient, i: usize) -> Result<Option<u64>, ChainError> {
        let tx = rpc.rpc_call(
            "getTransaction",
            json!([self.signatures[i],
            {"commitment":"confirmed","encoding":"base64"}]),
        )?;
        if tx.is_null() {
            return Ok(None);
        }
        let slot = tx["slot"]
            .as_u64()
            .filter(|s| *s >= self.wires.slot)
            .ok_or_else(|| bad("rescue confirmation slot"))?;
        let meta = &tx["meta"];
        let pre = self.balance(i);
        let amount = self.assignments[i].amount;
        if tx["transaction"] != json!([self.wires.bytes[i], "base64"])
            || meta.get("err") != Some(&Value::Null)
            || meta["fee"] != FEE
            || meta["preBalances"][0] != pre
            || meta["preBalances"][1] != 0
            || meta["postBalances"][0] != pre - amount - FEE
            || meta["postBalances"][1] != amount
        {
            return Err(bad("rescue settlement differs from signed assignment"));
        }
        Ok(Some(slot))
    }

    /// Always reconcile first, even after expiry. A missing status never
    /// authorizes a replacement signature or returns funds to the reserve.
    pub fn step(&self, rpc: &RpcChainClient, index: usize) -> Result<Progress, ChainError> {
        if !self.opened {
            return Err(bad("persist and reopen rescue pair before dispatch"));
        }
        let signature = self.signature(index)?.to_owned();
        network(rpc, self.genesis)?;
        let min = if index == 1 {
            self.landed(rpc, 0)?
                .ok_or_else(|| bad("first rescue transfer unresolved"))?
        } else {
            self.wires.slot
        };
        if let Some(slot) = self.landed(rpc, index)? {
            if slot < min {
                return Err(bad("rescue order mismatch"));
            }
            return Ok(Progress::Confirmed { signature, slot });
        }
        let valid = rpc.rpc_call(
            "isBlockhashValid",
            json!([Hash::new_from_array(self.wires.block).to_string(),
            {"commitment":"confirmed","minContextSlot":min}]),
        )?;
        if !valid["value"]
            .as_bool()
            .ok_or_else(|| bad("rescue blockhash status"))?
        {
            let height = rpc
                .rpc_call("getBlockHeight", json!([{"commitment":"finalized"}]))?
                .as_u64()
                .ok_or_else(|| bad("rescue finalized height"))?;
            if height > self.wires.last_valid {
                return Err(bad(
                    "rescue expired with unknown outcome; retain both tickets",
                ));
            }
            return Ok(Progress::Pending(signature));
        }
        let Some(slot) = accounts(
            rpc,
            &[self.payer, self.assignments[index].destination],
            min,
            self.balance(index),
            Some(self.assignments[index].amount),
        )?
        else {
            return Ok(Progress::Pending(signature));
        };
        fee(rpc, slot, &Self::decode(&self.wires.bytes[index])?)?;
        broadcast_wire(rpc, &self.wires.bytes[index], &signature)
    }
}

#[cfg(test)]
mod tests;
