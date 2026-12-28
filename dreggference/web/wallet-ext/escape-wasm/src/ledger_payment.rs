// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read a CLI request, optionally its answer, and the public state. The
//! trust inputs come separately from the participant's local setup and a
//! direct finalized RPC read. No wallet secret or signing operation here.

use crate::frozen_reader::{Ledger, VkAccount, net};
use dsig_solana_wire::{
    bridge_vault as vault,
    claim_run::{Reader, child},
    ledger_run::{Dg as Root, KEY_DEPTH, ZERO, compress, wide},
    wind_out,
};
use serde::Deserialize;
use serde_json::{Value, json};

fn h(a: Root, b: Root) -> Root {
    compress(&a, &b)
}
#[path = "../../../../../panzk/crates/panzk-orders/src/solana_squared/step/keys.rs"]
#[allow(dead_code)]
mod keys;
use keys::{Signature, sig_ok};
#[path = "../../../../../panzk/crates/solana-squared-runtime/src/ledger_payment_wire.rs"]
mod wire;
use wire::{Answer, RequestFile, address, hex_of, transfer};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Pin {
    kind: String,
    ledger: String,
    vault: String,
    bridge: String,
    parent: String,
    execution: String,
    tree: String,
    program: String,
}

#[derive(Deserialize)]
struct Snapshot {
    address: String,
    instance: String,
    code: String,
    commitment: String,
    state_hex: String,
}

impl Snapshot {
    fn open(&self, key: &Root, instance: &Root, tree: &str, commitment: &[u8; 50]) -> Result<Ledger, String> {
        if self.address != hex_of(key) || self.instance != hex_of(instance) || self.code != tree || self.commitment != hex::encode(commitment) {
            return Err("The node returned a different child, proof tree or commitment.".into());
        }
        // Kept::write. Read only this ledger's length-delimited snapshot
        // after its batch count. Never descend into a supplied subtree.
        let bytes = hex::decode(&self.state_hex).map_err(|_| "Invalid child state.")?;
        let (size, rest) = bytes.get(8..).and_then(|b| b.split_first_chunk::<4>()).ok_or("Truncated child state.")?;
        rest.get(..u32::from_le_bytes(*size) as usize)
            .and_then(Ledger::from_snapshot_bytes)
            .filter(|l| wide(&l.root()) == *commitment)
            .ok_or_else(|| "The supplied ledger does not open under its parent.".into())
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Input {
    // Preserve the original text, including duplicate fields, until serde
    // checks each file against its exact schema.
    pin: String,
    request: String,
    answer: Option<String>,
    vault: String,
    owner: String,
    executable: bool,
    opening: String,
    snapshots: Vec<Snapshot>,
}

fn file<T: serde::de::DeserializeOwned>(text: &str) -> Result<T, String> {
    if text.len() > 65536 {
        return Err("A ledger payment file exceeds 64 KiB.".into());
    }
    serde_json::from_str(text).map_err(|e| format!("Invalid ledger payment file ({e})."))
}

/// The only possible submission is built here after checking both
/// signatures. Keep the body as text to preserve u64 values through JS.
pub fn check(input: Input, b: &[u8]) -> Result<Value, String> {
    let pin: Pin = file(&input.pin)?;
    if pin.kind != "solana-squared-ledger-pin-v1"
        || pin.vault != input.vault
        || pin.bridge != input.owner
        || input.executable
        || b.len() != vault::VAULT_SPACE
        || !b.starts_with(vault::VAULT_SEED)
        || b[vault::V_FROZEN] != 0
        || pin.execution != hex::encode(&b[vault::V_EXECUTION..vault::V_EXECUTION + 32])
        || address(&pin.execution)? == ZERO
    {
        return Err("The finalized vault does not match your active proof network.".into());
    }
    let keys = pin.ledger.split('/').map(address).collect::<Result<Vec<_>, _>>()?;
    if !(1..=wind_out::MAX_WAY).contains(&keys.len()) || keys.len() != input.snapshots.len() {
        return Err("Supply exactly the ledgers in your pinned path.".into());
    }
    let word = |at| u64::from_le_bytes(b[at..at + 8].try_into().expect("vault word"));
    let proof = hex::decode(&input.opening).map_err(|_| "Invalid parent opening.")?;
    let mut r = Reader(proof.strip_prefix(&[wind_out::ONE_TIME]).ok_or("Missing parent opening.")?);
    let [key, vk, tag, floor, commitment, _] = wind_out::account(&b[vault::V_STATE..vault::V_LAST_BATCH], word(vault::V_INBOX), &mut r)
        .map_err(|_| "The opening does not match the finalized vault. Wait for settlement or try a different node.")?;
    let code = child::vk(&address(&pin.program)?, &address(&pin.tree)?);
    if !r.0.is_empty() || key != keys[0] || vk != code || tag[0] != 5 || floor != ZERO {
        return Err("The parent does not hold this child under the pinned code.".into());
    }
    let mut instance = child::name(&address(&pin.parent)?, &key);
    let mut ledger = input.snapshots[0].open(&key, &instance, &pin.tree, &wide(&commitment))?;
    for (key, snapshot) in keys.iter().zip(&input.snapshots).skip(1) {
        let account = ledger.get(key).and_then(|a| a.as_vk()).filter(|a| a.vk == wide(&code) && a.floor.is_none()).ok_or("Wrong nested ledger key.")?;
        instance = child::name(&instance, key);
        ledger = snapshot.open(key, &instance, &pin.tree, &account.commitment)?;
    }

    let request: RequestFile = file(&input.request)?;
    let t = transfer(&pin.execution, &pin.ledger, &instance, &request.terms)?;
    let settled = ledger.is_done(&t.tx);
    if !settled {
        t.pending(&ledger)?;
    }
    t.verify(&ledger, &instance, 1, &request.credit_hex, settled)?;
    let mut body = None;
    let state = if let Some(text) = &input.answer {
        let answer: Answer = file(text)?;
        if answer.transaction != hex_of(&t.tx) {
            return Err("The answer is for a different request.".into());
        }
        t.verify(&ledger, &instance, 0, &answer.debit_hex, settled)?;
        if settled {
            "settled"
        } else {
            let leg = |i: usize, auth: &str| {
                json!({
                    "account": t.keys[i], "new_commitment": [1,0,0,0], "lamports": t.moves[i],
                    "auth_hex": auth, "signer_pubkey_hex": null
                })
            };
            body = Some(
                json!({"act": "move", "salt": t.salt, "legs": [leg(0, &answer.debit_hex), leg(1, &request.credit_hex)],
                "fee": t.fee, "exits": []})
                .to_string(),
            );
            "authorized"
        }
    } else if settled {
        return Err("Add the payer’s answer to check both signatures and the receipt.".into());
    } else {
        "request"
    };
    Ok(json!({"state":state, "terms":request.terms, "body":body, "transaction":hex_of(&t.tx),
        "total":t.moves[0].unsigned_abs().to_string(), "parentSequence":word(vault::V_SEQ).to_string()}))
}
