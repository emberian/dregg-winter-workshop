// SPDX-License-Identifier: AGPL-3.0-or-later
//! A Solana JSON-RPC endpoint whose ledger is an in-process `LiteSVM` running the compiled SBF
//! programs. Everything the node reads or sends through `RpcChainClient` (a worker's
//! `--rpc-url`, the court watcher, a CLI client) lands on the same VM the test drives directly,
//! so a production entry point that reads the chain over HTTP sees the real program state.
//!
//! Served methods are the ones `chain::RpcChainClient` and the journaled Pool5 driver
//! (`chain::payword`) call: `getSlot`, `getAccountInfo`, `getMultipleAccounts` (with
//! `dataSlice` and `minContextSlot`), `getBalance`, `getProgramAccounts` (with `memcmp`
//! filters), `getLatestBlockhash`, `isBlockhashValid`, `getBlockHeight`, `getGenesisHash`,
//! `getMinimumBalanceForRentExemption`, `sendTransaction` (legacy, `v0` and `v1`),
//! `getSignatureStatuses`, `getTransaction` and `requestAirdrop`. Any other method is a JSON-RPC
//! error, so a new call the node starts making shows up as a test failure, not a silent default.
//!
//! The VM accepts only its latest blockhash. Each `getLatestBlockhash` answers a fresh one, so a
//! client that signs again after reading a new hash gets a new signature, and a client may send
//! several transactions under the hash it last read.

use std::collections::BTreeSet;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
use std::sync::{Arc, Mutex, MutexGuard};

use base64::engine::general_purpose::STANDARD as BASE64;
use base64::Engine;
use dreggference_node::chain::{ChainClient, LiteSvmChainClient};
use serde_json::{json, Value};
use solana_address::Address;
use solana_signature::Signature;
use solana_transaction::versioned::VersionedTransaction;

/// The genesis hash the bridge reports for its cluster.
pub const GENESIS: [u8; 32] = [0x11; 32];

/// The VM and the accounts written through the bridge (`getProgramAccounts` scans these as well
/// as the ones `LiteSvmChainClient` indexed itself).
pub struct Ledger {
    pub chain: LiteSvmChainClient,
    touched: BTreeSet<Address>,
}

#[derive(Clone)]
pub struct LiteSvmRpc {
    ledger: Arc<Mutex<Ledger>>,
    url: String,
}

impl LiteSvmRpc {
    /// Serve `chain` on an ephemeral `127.0.0.1` port.
    pub fn serve(chain: LiteSvmChainClient) -> Self {
        let ledger = Arc::new(Mutex::new(Ledger {
            chain,
            touched: BTreeSet::new(),
        }));
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind JSON-RPC bridge");
        let url = format!("http://{}", listener.local_addr().unwrap());
        let served = ledger.clone();
        std::thread::spawn(move || {
            for conn in listener.incoming() {
                let Ok(conn) = conn else { break };
                let ledger = served.clone();
                std::thread::spawn(move || serve_connection(conn, &ledger));
            }
        });
        Self { ledger, url }
    }

    pub fn url(&self) -> &str {
        &self.url
    }

    /// Exclusive access to the VM, for the test's own transactions and clock warps. Do not hold it
    /// across a call into a worker: the worker reads the chain through this bridge.
    pub fn lock(&self) -> MutexGuard<'_, Ledger> {
        self.ledger.lock().unwrap_or_else(|e| e.into_inner())
    }
}

fn serve_connection(conn: std::net::TcpStream, ledger: &Mutex<Ledger>) {
    let mut reader = BufReader::new(conn);
    // `ureq` keeps connections alive: answer requests until the peer closes.
    loop {
        let mut content_len = None;
        let mut saw_request_line = false;
        loop {
            let mut header = String::new();
            match reader.read_line(&mut header) {
                Ok(0) | Err(_) => return,
                Ok(_) => {}
            }
            if header == "\r\n" {
                if saw_request_line {
                    break;
                }
                continue;
            }
            saw_request_line = true;
            if let Some(v) = header.to_ascii_lowercase().strip_prefix("content-length:") {
                content_len = v.trim().parse::<usize>().ok();
            }
        }
        let Some(len) = content_len else { return };
        let mut body = vec![0u8; len];
        if reader.read_exact(&mut body).is_err() {
            return;
        }
        let reply = match serde_json::from_slice::<Value>(&body) {
            Ok(req) => {
                let id = req["id"].clone();
                let method = req["method"].as_str().unwrap_or_default().to_string();
                let mut guard = ledger.lock().unwrap_or_else(|e| e.into_inner());
                match dispatch(&mut guard, &method, &req["params"]) {
                    Ok(result) => json!({"jsonrpc": "2.0", "id": id, "result": result}),
                    Err((code, message)) => {
                        json!({"jsonrpc": "2.0", "id": id, "error": {"code": code, "message": message}})
                    }
                }
            }
            Err(e) => json!({"jsonrpc": "2.0", "id": null, "error": {"code": -32700, "message": e.to_string()}}),
        };
        let raw = serde_json::to_vec(&reply).unwrap();
        let conn = reader.get_mut();
        let head = format!(
            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n",
            raw.len()
        );
        if conn.write_all(head.as_bytes()).and_then(|_| conn.write_all(&raw)).is_err() {
            return;
        }
    }
}

type RpcResult = Result<Value, (i64, String)>;

fn address_param(params: &Value, i: usize) -> Result<Address, (i64, String)> {
    params[i]
        .as_str()
        .and_then(|s| s.parse().ok())
        .ok_or((-32602, format!("param {i} is not a base58 address")))
}

fn account_json(owner: &Address, lamports: u64, executable: bool, data: &[u8]) -> Value {
    json!({
        "data": [BASE64.encode(data), "base64"],
        "executable": executable,
        "lamports": lamports,
        "owner": owner.to_string(),
        "rentEpoch": 0,
        "space": data.len(),
    })
}

fn dispatch(ledger: &mut Ledger, method: &str, params: &Value) -> RpcResult {
    let slot = ledger.chain.get_slot().map_err(|e| (-32603, e.to_string()))?;
    let ctx = json!({"slot": slot});
    match method {
        "getSlot" => Ok(json!(slot)),
        "getGenesisHash" => Ok(json!(Address::new_from_array(GENESIS).to_string())),
        "getLatestBlockhash" => {
            ledger.chain.svm.expire_blockhash();
            Ok(json!({
                "context": ctx,
                "value": {
                    "blockhash": ledger.chain.svm.latest_blockhash().to_string(),
                    "lastValidBlockHeight": slot + 150,
                }
            }))
        }
        "isBlockhashValid" => {
            let valid = params[0].as_str() == Some(ledger.chain.svm.latest_blockhash().to_string().as_str());
            Ok(json!({"context": ctx, "value": valid}))
        }
        "getBlockHeight" => Ok(json!(slot)),
        "getMultipleAccounts" => {
            if params[1]["minContextSlot"].as_u64().is_some_and(|min| min > slot) {
                return Err((-32016, "Minimum context slot has not been reached".to_string()));
            }
            let slice = &params[1]["dataSlice"];
            let (offset, length) = (slice["offset"].as_u64(), slice["length"].as_u64());
            let mut value = Vec::new();
            for (i, _) in params[0].as_array().cloned().unwrap_or_default().iter().enumerate() {
                let address = address_param(&params[0], i)?;
                let account = ledger.chain.get_account_info(&address).map_err(|e| (-32603, e.to_string()))?;
                value.push(match account {
                    None => Value::Null,
                    Some(a) => {
                        let data = match (offset, length) {
                            (Some(o), Some(l)) => {
                                let start = (o as usize).min(a.data.len());
                                &a.data[start..(start + l as usize).min(a.data.len())]
                            }
                            _ => &a.data[..],
                        };
                        account_json(&a.owner, a.lamports, a.executable, data)
                    }
                });
            }
            Ok(json!({"context": ctx, "value": value}))
        }
        "getMinimumBalanceForRentExemption" => {
            let space = params[0].as_u64().ok_or((-32602, "space".to_string()))?;
            Ok(json!(ledger.chain.svm.minimum_balance_for_rent_exemption(space as usize)))
        }
        "getAccountInfo" => {
            let address = address_param(params, 0)?;
            let value = ledger
                .chain
                .get_account_info(&address)
                .map_err(|e| (-32603, e.to_string()))?
                .map(|a| account_json(&a.owner, a.lamports, a.executable, &a.data));
            Ok(json!({"context": ctx, "value": value}))
        }
        "getBalance" => {
            let address = address_param(params, 0)?;
            let lamports = ledger.chain.get_lamports(&address).map_err(|e| (-32603, e.to_string()))?;
            Ok(json!({"context": ctx, "value": lamports}))
        }
        "getProgramAccounts" => {
            let program = address_param(params, 0)?;
            let mut filters = Vec::new();
            for f in params[1]["filters"].as_array().cloned().unwrap_or_default() {
                let offset = f["memcmp"]["offset"].as_u64().ok_or((-32602, "memcmp offset".to_string()))?;
                let bytes = bs58::decode(f["memcmp"]["bytes"].as_str().unwrap_or_default())
                    .into_vec()
                    .map_err(|e| (-32602, e.to_string()))?;
                filters.push((offset as usize, bytes));
            }
            let mut out = Vec::new();
            let known: BTreeSet<Address> = ledger
                .chain
                .indexed_addresses()
                .chain(ledger.touched.iter().copied())
                .collect();
            for address in known {
                let Some(acc) = ledger.chain.svm.get_account(&address) else { continue };
                if acc.owner != program {
                    continue;
                }
                if filters
                    .iter()
                    .all(|(o, b)| acc.data.get(*o..o.saturating_add(b.len())) == Some(b.as_slice()))
                {
                    out.push(json!({
                        "pubkey": address.to_string(),
                        "account": account_json(&acc.owner, acc.lamports, acc.executable, &acc.data),
                    }));
                }
            }
            Ok(json!(out))
        }
        "sendTransaction" => {
            let wire = BASE64
                .decode(params[0].as_str().unwrap_or_default())
                .map_err(|e| (-32602, e.to_string()))?;
            // The wire format of every message version (legacy, `v0`, `v1`) is wincode's.
            let tx: VersionedTransaction =
                wincode::deserialize(&wire).map_err(|_| (-32602, "undecodable transaction".to_string()))?;
            let writable: Vec<Address> = tx
                .message
                .static_account_keys()
                .iter()
                .enumerate()
                .filter(|(i, _)| {
                    tx.message
                        .is_maybe_writable_with_reserved_addresses(*i, None::<&BTreeSet<Address>>)
                })
                .map(|(_, k)| *k)
                .collect();
            match ledger.chain.svm.send_transaction(tx) {
                Ok(meta) => {
                    ledger.touched.extend(writable);
                    Ok(json!(meta.signature.to_string()))
                }
                Err(e) => Err((
                    -32002,
                    format!(
                        "Transaction simulation failed: {:?}\n{}",
                        e.err,
                        e.meta.logs.join("\n")
                    ),
                )),
            }
        }
        "requestAirdrop" => {
            let address = address_param(params, 0)?;
            let lamports = params[1].as_u64().ok_or((-32602, "lamports".to_string()))?;
            let meta = ledger
                .chain
                .svm
                .airdrop(&address, lamports)
                .map_err(|e| (-32603, format!("{:?}", e.err)))?;
            Ok(json!(meta.signature.to_string()))
        }
        "getSignatureStatuses" => {
            let sigs = params[0].as_array().cloned().unwrap_or_default();
            let value: Vec<Value> = sigs
                .iter()
                .map(|s| {
                    let sig: Option<Signature> = s.as_str().and_then(|s| s.parse().ok());
                    match sig.and_then(|sig| ledger.chain.svm.get_transaction(&sig).cloned()) {
                        Some(Ok(_)) => json!({"slot": slot, "confirmations": null, "err": null, "confirmationStatus": "finalized"}),
                        Some(Err(e)) => json!({"slot": slot, "confirmations": null, "err": format!("{:?}", e.err), "confirmationStatus": "finalized"}),
                        None => Value::Null,
                    }
                })
                .collect();
            Ok(json!({"context": ctx, "value": value}))
        }
        "getTransaction" => {
            let sig: Signature = params[0]
                .as_str()
                .and_then(|s| s.parse().ok())
                .ok_or((-32602, "signature".to_string()))?;
            Ok(match ledger.chain.svm.get_transaction(&sig) {
                Some(Ok(meta)) => json!({"slot": slot, "meta": {
                    "err": null,
                    "fee": meta.fee,
                    "computeUnitsConsumed": meta.compute_units_consumed,
                    "logMessages": meta.logs,
                }}),
                Some(Err(e)) => json!({"slot": slot, "meta": {
                    "err": format!("{:?}", e.err),
                    "fee": e.meta.fee,
                    "computeUnitsConsumed": e.meta.compute_units_consumed,
                    "logMessages": e.meta.logs,
                }}),
                None => Value::Null,
            })
        }
        other => Err((-32601, format!("LiteSVM bridge does not serve {other}"))),
    }
}
