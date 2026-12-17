//! Open a compact footer at a receiver-selected block. The caller authenticates
//! the slot, shred version and block ID separately (e.g. with frozen-cert).
use checkpoint_relay::footer;
use serde::Deserialize;
use serde_json::{json, Value};
use std::io::{self, Read};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    slot: u64,
    version: u16,
    block: String,
    footer: Value,
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    // At most 1021 prefix hashes plus five compact shred paths.
    const LIMIT: u64 = 1 << 17;
    let mut raw = Vec::new();
    io::stdin().take(LIMIT + 1).read_to_end(&mut raw)?;
    if raw.len() > LIMIT as usize {
        return Err("footer request too large".into());
    }
    let Request {
        slot,
        version,
        block,
        footer,
    } = serde_json::from_slice(&raw)?;
    let mut id = [0; 32];
    hex::decode_to_slice(block, &mut id)?;
    let opened = footer::open(slot, version, id, &footer)?;
    // The Lean oracle test also needs the FEC immediately before the marker.
    let prefix = footer["prefix"].as_array().ok_or("missing prefix")?;
    let index = (prefix.len() as u32 + 1) * 32 - 1;
    let (prev, _) = footer::packet_root(slot, version, index, &footer["shreds"][0], Some(0x40))?;
    println!(
        "{}",
        json!({
            "bank": hex::encode(opened.bank),
            "last": hex::encode(opened.last),
            "parent_slot": opened.parent_slot,
            "parent": hex::encode(opened.parent),
            "producer_ns": opened.producer_ns,
            "prev": hex::encode(prev),
        })
    );
    Ok(())
}
