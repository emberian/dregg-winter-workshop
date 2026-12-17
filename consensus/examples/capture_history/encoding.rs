//! Osaka header and receipt encoding for the fixed two-block fixture.
use super::{archive::Result, quantity};
use serde_json::Value;
use sha3::{Digest, Keccak256};

pub type Bytes = Vec<u8>;

pub fn hash(data: &[u8]) -> Bytes {
    Keccak256::digest(data).to_vec()
}

pub fn raw(v: &Value) -> Result<Bytes> {
    Ok(hex::decode(
        v.as_str()
            .and_then(|s| s.strip_prefix("0x"))
            .ok_or("expected hex")?,
    )?)
}

fn number(n: u64) -> Bytes {
    n.to_be_bytes()
        .into_iter()
        .skip_while(|b| *b == 0)
        .collect()
}

fn frame(tag: u8, body: &[u8]) -> Bytes {
    let mut out = if body.len() < 56 {
        vec![tag + body.len() as u8]
    } else {
        let width = number(body.len() as u64);
        let mut out = vec![tag + 55 + width.len() as u8];
        out.extend(width);
        out
    };
    out.extend(body);
    out
}

pub fn bytes(data: &[u8]) -> Bytes {
    if data.len() == 1 && data[0] < 128 {
        return data.to_vec();
    }
    frame(128, data)
}

pub fn list(items: &[Bytes]) -> Bytes {
    frame(192, &items.concat())
}

pub fn path(nodes: &Value) -> Result<Bytes> {
    let entries = nodes
        .as_array()
        .ok_or("expected proof path")?
        .iter()
        .map(|n| Ok(bytes(&raw(n)?)))
        .collect::<Result<Vec<_>>>()?;
    Ok(list(&entries))
}

pub fn header(block: &Value, height: u64) -> Result<Bytes> {
    let fields = "parentHash sha3Uncles miner stateRoot transactionsRoot receiptsRoot logsBloom \
        difficulty number gasLimit gasUsed timestamp extraData mixHash nonce baseFeePerGas \
        withdrawalsRoot blobGasUsed excessBlobGas parentBeaconBlockRoot requestsHash";
    let mut encoded = Vec::new();
    for (i, field) in fields.split_whitespace().enumerate() {
        let value = if matches!(i, 7..=11 | 15 | 17 | 18) {
            number(quantity(&block[field])?)
        } else {
            raw(&block[field])?
        };
        encoded.push(bytes(&value));
    }
    let h = list(&encoded);
    if quantity(&block["number"])? != height || hash(&h) != raw(&block["hash"])? {
        return Err("Osaka header mismatch".into());
    }
    Ok(h)
}

fn receipt(r: &Value) -> Result<Bytes> {
    if quantity(&r["type"])? != 2 || quantity(&r["status"])? != 1 {
        return Err("expected successful type-2 receipt".into());
    }
    let mut logs = Vec::new();
    for log in r["logs"].as_array().ok_or("missing logs")? {
        logs.push(list(&[
            bytes(&raw(&log["address"])?),
            path(&log["topics"])?,
            bytes(&raw(&log["data"])?),
        ]));
    }
    let mut encoded = vec![2];
    encoded.extend(list(&[
        bytes(&[1]),
        bytes(&number(quantity(&r["cumulativeGasUsed"])?)),
        bytes(&raw(&r["logsBloom"])?),
        list(&logs),
    ]));
    Ok(encoded)
}

fn branch(children: &[(usize, &Bytes)]) -> Bytes {
    let mut nodes = vec![bytes(&[]); 17];
    for &(slot, node) in children {
        nodes[slot] = bytes(&hash(node));
    }
    list(&nodes)
}

/// The solver sends one or two plain transfers before its vault call.
/// RLP transaction indices 0, 1 and 2 have nibble paths 80, 01 and 02.
/// Each receipt contains a 256-byte bloom so every trie child is hashed.
pub fn final_receipt_path(block: &Value, receipts: &[Value]) -> Result<Bytes> {
    let txs = block["transactions"]
        .as_array()
        .ok_or("missing transactions")?;
    if txs.len() != receipts.len() || !matches!(txs.len(), 2 | 3) {
        return Err("unexpected Osaka transaction batch".into());
    }
    let mut leaves = Vec::new();
    for (i, r) in receipts.iter().enumerate() {
        if quantity(&r["transactionIndex"])? != i as u64
            || r["transactionHash"] != txs[i]
            || r["blockHash"] != block["hash"]
        {
            return Err("unexpected receipt order".into());
        }
        let suffix = match (i, txs.len()) {
            (0, _) => 0x30,
            (1, 2) => 0x31,
            _ => 0x20,
        };
        leaves.push(list(&[bytes(&[suffix]), bytes(&receipt(r)?)]));
    }
    let mut nodes = if txs.len() == 3 {
        vec![
            branch(&[(1, &leaves[1]), (2, &leaves[2])]),
            leaves[2].clone(),
        ]
    } else {
        vec![leaves[1].clone()]
    };
    let root = branch(&[(8, &leaves[0]), (0, &nodes[0])]);
    if hash(&root) != raw(&block["receiptsRoot"])? {
        return Err("receipt trie root mismatch".into());
    }
    nodes.insert(0, root);
    Ok(list(&nodes.iter().map(|n| bytes(n)).collect::<Vec<_>>()))
}
