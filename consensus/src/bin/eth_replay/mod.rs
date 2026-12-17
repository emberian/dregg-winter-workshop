//! Strict Fulu updates for the native checkpoint writer and offline replay.
//! The receiver supplies the anchor and cutoff. Only the CLI fixes the
//! historical mainnet checkpoint and transaction question.
//! Trust requires a fresh independent checkpoint, Ethereum sync-committee/PoP
//! assumptions and data availability; this historical replay establishes no live freshness.
mod bls;
mod lean;
mod rlp;
use bls::Key;
use serde_json::Value;
use sha2::{Digest, Sha256};
use sha3::Keccak256;
type Check<T> = Result<T, &'static str>;
type Word = [u8; 32];
const ANCHOR: u64 = 15867904;
const OBSERVED: u64 = 15879380;
#[cfg(not(target_arch = "wasm32"))]
const PERIOD: u64 = 8192;
pub const UPDATE_LIMIT: usize = 192 * 1024;
const CHECKPOINT: &str = "173df03aed0a96410ca4008cfd5b571d7ec951c0fe5ebbf6bd1fc63f8e0b4e44";
const GENESIS: &str = "4b363db94e286120d76eb905340fdd4e54bfe9f06bf33ff6cf5ad27f511bfe95";
const TX: &str = "b9464fb6d3fdd4539d7fae7f3d854cf94eda093b65b06079b5eb289a4db0b143";
fn require(b: bool, e: &'static str) -> Check<()> {
    if b {
        Ok(())
    } else {
        Err(e)
    }
}
fn hex(s: &str) -> Check<Vec<u8>> {
    hex::decode(s).map_err(|_| "hex")
}
fn bytes(v: &Value, n: usize) -> Check<Vec<u8>> {
    let s = v.as_str().ok_or("string")?;
    let b = hex(s.strip_prefix("0x").ok_or("hex prefix")?)?;
    require(b.len() == n, "size")?;
    Ok(b)
}
fn word(v: &Value) -> Check<Word> {
    Ok(bytes(v, 32)?.try_into().unwrap())
}
fn fixed(s: &str) -> Word {
    hex(s).unwrap().try_into().unwrap()
}
fn number(v: &Value) -> Check<u64> {
    v.as_str()
        .ok_or("integer string")?
        .parse()
        .map_err(|_| "uint64")
}
fn chunk(n: u64) -> Word {
    let mut w = [0; 32];
    w[..8].copy_from_slice(&n.to_le_bytes());
    w
}
fn padded(b: &[u8]) -> Word {
    let mut w = [0; 32];
    w[..b.len()].copy_from_slice(b);
    w
}
fn pair(a: Word, b: Word) -> Word {
    let mut h = Sha256::new();
    h.update(a);
    h.update(b);
    h.finalize().into()
}
fn keccak(b: &[u8]) -> Word {
    Keccak256::digest(b).into()
}
fn tree(mut leaves: Vec<Word>) -> Word {
    leaves.resize(leaves.len().next_power_of_two(), [0; 32]);
    while leaves.len() > 1 {
        let parents = leaves.len() / 2;
        for i in 0..parents {
            leaves[i] = pair(leaves[2 * i], leaves[2 * i + 1]);
        }
        leaves.truncate(parents);
    }
    leaves[0]
}
fn array(v: &Value) -> Check<&Vec<Value>> {
    v.as_array().ok_or("array")
}
fn branch(mut leaf: Word, path: &Value, mut index: u64, root: Word) -> Check<()> {
    let path = array(path)?;
    require(path.len() == (63 - index.leading_zeros()) as usize, "depth")?;
    for s in path {
        let s = word(s)?;
        leaf = if index & 1 == 1 {
            pair(s, leaf)
        } else {
            pair(leaf, s)
        };
        index >>= 1;
    }
    require(leaf == root, "branch")
}
fn keyroot(k: &[u8]) -> Word {
    pair(padded(&k[..32]), padded(&k[32..]))
}
fn committee(d: &Value, state: Word, name: &str, index: u64) -> Check<Vec<Key>> {
    let c = &d[name];
    let values = array(&c["pubkeys"])?;
    require(values.len() == 512, "committee size")?;
    let raw = values
        .iter()
        .map(|v| bytes(v, 48))
        .collect::<Check<Vec<_>>>()?;
    let root = pair(
        tree(raw.iter().map(|k| keyroot(k)).collect()),
        keyroot(&bytes(&c["aggregate_pubkey"], 48)?),
    );
    branch(root, &d[format!("{name}_branch")], index, state)?;
    bls::decode(&raw)
}
fn uint256(v: &Value) -> Check<Word> {
    let s = v.as_str().ok_or("uint256 string")?;
    require(!s.is_empty(), "uint256")?;
    let mut out = [0u8; 32];
    for c in s.bytes() {
        require(c.is_ascii_digit(), "uint256")?;
        let mut carry = u16::from(c - b'0');
        for b in &mut out {
            carry += u16::from(*b) * 10;
            *b = carry as u8;
            carry >>= 8;
        }
        require(carry == 0, "uint256 overflow")?;
    }
    Ok(out)
}
fn payload(e: &Value) -> Check<Word> {
    let bloom = bytes(&e["logs_bloom"], 256)?;
    let extra = hex(e["extra_data"]
        .as_str()
        .ok_or("extra_data")?
        .strip_prefix("0x")
        .ok_or("hex prefix")?)?;
    require(extra.len() <= 32, "extra_data length")?;
    Ok(tree(vec![
        word(&e["parent_hash"])?,
        padded(&bytes(&e["fee_recipient"], 20)?),
        word(&e["state_root"])?,
        word(&e["receipts_root"])?,
        tree(bloom.as_chunks::<32>().0.to_vec()),
        word(&e["prev_randao"])?,
        chunk(number(&e["block_number"])?),
        chunk(number(&e["gas_limit"])?),
        chunk(number(&e["gas_used"])?),
        chunk(number(&e["timestamp"])?),
        pair(padded(&extra), chunk(extra.len() as u64)),
        uint256(&e["base_fee_per_gas"])?,
        word(&e["block_hash"])?,
        word(&e["transactions_root"])?,
        word(&e["withdrawals_root"])?,
        chunk(number(&e["blob_gas_used"])?),
        chunk(number(&e["excess_blob_gas"])?),
    ]))
}
fn header(h: &Value) -> Check<Word> {
    let b = &h["beacon"];
    branch(
        payload(&h["execution"])?,
        &h["execution_branch"],
        25,
        word(&b["body_root"])?,
    )?;
    Ok(tree(vec![
        chunk(number(&b["slot"])?),
        chunk(number(&b["proposer_index"])?),
        word(&b["parent_root"])?,
        word(&b["state_root"])?,
        word(&b["body_root"])?,
    ]))
}
fn fulu(w: &Value) -> Check<&Value> {
    require(w["version"] == "fulu", "fork")?;
    Ok(&w["data"])
}
/// Receiver-owned finalized beacon checkpoint, genesis validators root and
/// cutoff. Limit acceptance to the Fulu fork and a short trusted interval.
#[derive(Debug, Clone, Copy)]
pub struct Anchor {
    pub beacon: Word,
    pub slot: u64,
    pub genesis: Word,
    pub observed: u64,
}

pub fn historical_mainnet() -> Anchor {
    Anchor {
        beacon: fixed(CHECKPOINT),
        slot: ANCHOR,
        genesis: fixed(GENESIS),
        observed: OBSERVED,
    }
}

fn bootstrap(w: &Value, pin: Anchor) -> Check<Vec<Key>> {
    let d = fulu(w)?;
    let h = &d["header"];
    require(header(h)? == pin.beacon, "anchor")?;
    require(number(&h["beacon"]["slot"])? == pin.slot, "slot")?;
    committee(
        d,
        word(&h["beacon"]["state_root"])?,
        "current_sync_committee",
        86,
    )
}
struct Advance<'a> {
    slot: u64,
    execution: &'a Value,
    next: Option<Vec<Key>>,
    participants: usize,
}
fn advance<'a>(
    w: &'a Value,
    previous: u64,
    keys: &[Key],
    stage: u8,
    pin: Anchor,
) -> Check<Advance<'a>> {
    let fork_check = require(w["version"] == "fulu", "fork");
    let d = &w["data"];
    let a = &d["attested_header"];
    let f = &d["finalized_header"];
    let sig = number(&d["signature_slot"])?;
    let att = number(&a["beacon"]["slot"])?;
    let fin = number(&f["beacon"]["slot"])?;
    let finalized_check = (|| {
        branch(
            header(f)?,
            &d["finality_branch"],
            169,
            word(&a["beacon"]["state_root"])?,
        )
    })();
    let next = if stage == 1 {
        committee(
            d,
            word(&a["beacon"]["state_root"])?,
            "next_sync_committee",
            87,
        )
        .map(Some)
    } else {
        require(
            d.get("next_sync_committee").is_none() && d.get("next_sync_committee_branch").is_none(),
            "finality projection",
        )
        .map(|()| None)
    };
    let bits = bytes(&d["sync_aggregate"]["sync_committee_bits"], 64)?;
    let participating: Vec<_> = keys
        .iter()
        .enumerate()
        .filter(|(i, _)| bits[i / 8] & (1 << (i % 8)) != 0)
        .map(|(_, k)| k)
        .collect();
    let fork = pair(padded(&[6, 0, 0, 0]), pin.genesis);
    let mut domain = [0; 32];
    domain[0] = 7;
    domain[4..].copy_from_slice(&fork[..28]);
    let attested_check = header(a);
    let aggregate_check = (|| {
        let msg = pair(*attested_check.as_ref().map_err(|e| *e)?, domain);
        let signature = bytes(&d["sync_aggregate"]["sync_committee_signature"], 96)?;
        bls::verify(&participating, &msg, &signature)
    })();
    lean::authorize(
        pin,
        lean::Observation {
            previous,
            stage,
            signature: sig,
            attested: att,
            finalized: fin,
            participants: participating.len() as u64,
        },
        [
            fork_check,
            finalized_check,
            attested_check.map(|_| ()),
            aggregate_check,
            next.as_ref().map(|_| ()).map_err(|e| *e),
        ],
    )?;
    Ok(Advance {
        slot: fin,
        execution: &f["execution"],
        next: next?,
        participants: participating.len(),
    })
}
/// Returned only after authenticating the finalized SSZ branch, execution
/// payload and aggregate signature. An attested execution hash is insufficient.
#[derive(Debug)]
pub struct Finalized {
    pub participants: usize,
    pub slot: u64,
    pub beacon: Word,
    pub block: Word,
}

fn checked<'a>(pin: Anchor, d: &'a Value) -> Check<(Option<Advance<'a>>, Advance<'a>)> {
    let keys = bootstrap(&d["bootstrap"], pin)?;
    let first = d
        .get("update")
        .map(|w| advance(w, pin.slot, &keys, 1, pin))
        .transpose()?;
    let last = match &first {
        Some(first) => advance(
            &d["finality"],
            first.slot,
            first.next.as_ref().ok_or("handoff")?,
            2,
            pin,
        )?,
        None => advance(&d["finality"], pin.slot, &keys, 0, pin)?,
    };
    Ok((first, last))
}

pub fn finalized(pin: Anchor, evidence: &[u8]) -> Check<Finalized> {
    require(evidence.len() <= UPDATE_LIMIT, "update budget")?;
    let d: Value = serde_json::from_slice(evidence).map_err(|_| "update JSON")?;
    let (_, last) = checked(pin, &d)?;
    Ok(Finalized {
        slot: last.slot,
        beacon: header(&d["finality"]["data"]["finalized_header"])?,
        participants: last.participants,
        block: word(&last.execution["block_hash"])?,
    })
}

fn be_u64(b: &[u8]) -> Check<u64> {
    require(
        b.len() <= 8 && b.first() != Some(&0),
        "noncanonical integer",
    )?;
    Ok(b.iter().fold(0, |v, &x| v * 256 + u64::from(x)))
}
fn parent(e: &Value, hs: &Value) -> Check<Vec<Vec<u8>>> {
    let hs = array(hs)?;
    require(hs.len() == 2, "ancestry length")?;
    let mut expected = word(&e["block_hash"])?;
    let height = number(&e["block_number"])?;
    let time = number(&e["timestamp"])?;
    let mut result = Vec::new();
    for (i, h) in hs.iter().enumerate() {
        let raw = hex(h.as_str().ok_or("header hex")?)?;
        require(keccak(&raw) == expected, "execution hash")?;
        let fields = rlp::Item::parse(&raw)?.fields::<21>()?;
        require(
            be_u64(fields[8].bytes()?)? == height.checked_sub(i as u64).ok_or("height")?,
            "Osaka height",
        )?;
        let t = be_u64(fields[11].bytes()?)?;
        require(if i == 0 { t == time } else { t < time }, "execution time")?;
        expected = fields[0].bytes()?.try_into().map_err(|_| "parent hash")?;
        result = fields
            .iter()
            .map(|f| f.bytes().map(Vec::from))
            .collect::<Check<_>>()?;
    }
    Ok(result)
}
fn open(root: &[u8], p: &Value) -> Check<Vec<u8>> {
    let nodes = array(p)?
        .iter()
        .map(|n| hex(n.as_str().ok_or("proof hex")?))
        .collect::<Check<Vec<_>>>()?;
    let refs: Vec<_> = nodes.iter().map(Vec::as_slice).collect();
    Ok(
        rlp::lookup(root.try_into().map_err(|_| "trie root")?, &[2], &refs)?
            .ok_or("absent transaction")?
            .to_vec(),
    )
}
struct Transfer {
    value: u64,
    recipient: [u8; 20],
    transaction: Word,
}
fn transfer(fields: &[Vec<u8>], d: &Value) -> Check<Transfer> {
    let tx = open(&fields[4], &d["transaction"])?;
    let receipt = open(&fields[5], &d["receipt"])?;
    require(
        keccak(&tx) == fixed(TX) && tx.first() == Some(&2) && receipt.first() == Some(&2),
        "transaction",
    )?;
    let body = rlp::Item::parse(&tx[1..])?.fields::<12>()?;
    require(
        body[0].bytes()? == [1] && body[5].bytes()?.len() == 20 && body[7].bytes()?.is_empty(),
        "mainnet call",
    )?;
    let status = rlp::Item::parse(&receipt[1..])?.fields::<4>()?;
    require(status[0].bytes()? == [1], "execution status")?;
    Ok(Transfer {
        value: be_u64(body[6].bytes()?)?,
        recipient: body[5].bytes()?.try_into().map_err(|_| "recipient")?,
        transaction: keccak(&tx),
    })
}
#[cfg(not(target_arch = "wasm32"))]
fn replay(d: &Value) -> Check<String> {
    let (first, last) = checked(historical_mainnet(), d)?;
    let first = first.ok_or("handoff")?;
    let p = parent(last.execution, &d["headers"])?;
    let value = transfer(&p, d)?.value;
    Ok(format!("Finalized beacon slots {} ({}/512), {} ({}/512)\nFinalized EL {} {}\nEL {} index 2, success, {} wei",first.slot,first.participants,last.slot,last.participants,number(&last.execution["block_number"])?,last.execution["block_hash"].as_str().ok_or("block hash")?,be_u64(&p[8])?,value))
}

/// Verify an uploaded historical capture under the receiver-owned mainnet
/// checkpoint, including both updates, execution ancestry and the pinned
/// transaction/receipt openings. The fixture supplies evidence, not trust roots.
/// Amounts are decimal strings to avoid JavaScript integer precision loss.
/// All output hashes and addresses are lowercase hex without a prefix.
pub fn browser(evidence: &[u8]) -> Result<Value, String> {
    require(evidence.len() <= UPDATE_LIMIT, "update budget")?;
    let d: Value = serde_json::from_slice(evidence).map_err(|_| "update JSON")?;
    let pin = historical_mainnet();
    let (first, last) = checked(pin, &d)?;
    let first = first.ok_or("handoff")?;
    let parent_fields = parent(last.execution, &d["headers"])?;
    let transfer = transfer(&parent_fields, &d)?;
    let parent_raw = hex(d["headers"][1].as_str().ok_or("header hex")?)?;
    let update_details = |wrapper: &Value, update: &Advance<'_>| -> Check<Value> {
        let data = &wrapper["data"];
        let attested = number(&data["attested_header"]["beacon"]["slot"])?;
        Ok(serde_json::json!({
            "finalizedSlot": update.slot,
            "beaconRoot": hex::encode(header(&data["finalized_header"])?),
            "attestedSlot": attested,
            "signatureSlot": number(&data["signature_slot"])?,
            "attestationGap": attested.checked_sub(update.slot).ok_or("slots")?,
            "bitmap": hex::encode(bytes(&data["sync_aggregate"]["sync_committee_bits"], 64)?),
            "participants": update.participants,
            "memberCount": 512
        }))
    };
    Ok(serde_json::json!({
        "profile": "historical-mainnet-fulu",
        "checkpoint": {
            "slot": pin.slot,
            "beaconRoot": hex::encode(pin.beacon),
            "observedSlot": pin.observed
        },
        "updates": [
            update_details(&d["update"], &first)?,
            update_details(&d["finality"], &last)?
        ],
        "execution": {
            "blockNumber": number(&last.execution["block_number"])?,
            "blockHash": hex::encode(word(&last.execution["block_hash"])?)
        },
        "transfer": {
            "blockNumber": be_u64(&parent_fields[8])?,
            "blockHash": hex::encode(keccak(&parent_raw)),
            "transactionHash": hex::encode(transfer.transaction),
            "index": 2,
            "status": 1,
            "valueWei": transfer.value.to_string(),
            "recipient": hex::encode(transfer.recipient)
        }
    }))
}

#[cfg(not(target_arch = "wasm32"))]
fn controls(d: &Value) -> Check<()> {
    let zero = Value::String(format!("0x{}", "00".repeat(32)));
    let edits: [(&str, &str); 8] = [
        ("/bootstrap/data/header/beacon/parent_root", "anchor"),
        ("/bootstrap/data/current_sync_committee_branch/0", "branch"),
        ("/update/data/next_sync_committee_branch/0", "branch"),
        ("/update/data/finality_branch", "depth"),
        ("/update/data/signature_slot", "period"),
        ("/update/data/signature_slot", "slots"),
        ("/update/data/sync_aggregate/sync_committee_bits", "quorum"),
        (
            "/finality/data/finalized_header/execution/block_hash",
            "branch",
        ),
    ];
    for (i, (path, want)) in edits.iter().enumerate() {
        let mut bad = d.clone();
        let v = bad.pointer_mut(path).ok_or("control path")?;
        match i {
            3 => {
                v.as_array_mut().ok_or("control array")?.pop();
            }
            4 => *v = Value::String((ANCHOR + PERIOD).to_string()),
            5 => *v = Value::String((OBSERVED + 1).to_string()),
            6 => {
                let mut bits = [0; 64];
                for j in 0..341 {
                    bits[j / 8] |= 1 << (j % 8);
                }
                *v = Value::String(format!("0x{}", hex::encode(bits)));
            }
            _ => *v = zero.clone(),
        };
        require(
            replay(&bad).err() == Some(*want),
            "negative control classification",
        )?;
    }
    let pin = historical_mainnet();
    let keys = bootstrap(&d["bootstrap"], pin)?;
    let first = advance(&d["update"], ANCHOR, &keys, 1, pin)?;
    require(
        matches!(
            advance(&d["finality"], first.slot, &keys, 2, pin),
            Err("aggregate")
        ),
        "old committee control",
    )?;
    let mut bad = d.clone();
    bad["headers"].as_array_mut().ok_or("headers")?.reverse();
    require(
        replay(&bad).err() == Some("execution hash"),
        "ancestry control",
    )?;
    for name in ["transaction", "receipt"] {
        let mut bad = d.clone();
        bad[name].as_array_mut().ok_or("proof")?.pop();
        require(
            replay(&bad).err() == Some("missing trie node"),
            "trie control",
        )?;
    }
    Ok(())
}
#[cfg(not(target_arch = "wasm32"))]
pub fn run() -> Result<(), String> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args == ["--bls"] {
        return bls::stdin();
    }
    if args.iter().any(|a| a != "--controls") {
        return Err("usage: eth-replay [--controls | --bls]".into());
    }
    let d: Value = serde_json::from_str(include_str!("../../../research/eth/mainnet.json"))
        .map_err(|e| e.to_string())?;
    println!("{}", replay(&d)?);
    if !args.is_empty() {
        controls(&d)?;
        println!("12 negative controls passed");
    }
    Ok(())
}
#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;
    fn fixture() -> Value {
        serde_json::from_str(include_str!("../../../research/eth/mainnet.json")).unwrap()
    }
    #[test]
    fn pinned_fulu_and_controls() {
        let d = fixture();
        assert_eq!(replay(&d).unwrap(), "Finalized beacon slots 15870336 (512/512), 15876128 (511/512)\nFinalized EL 26635692 0x86df9345961b5da27d7f75a1db0d95f1d04e2c28d6aaaf9d6d6c34da695054b3\nEL 26635691 index 2, success, 180971000000000000 wei");
        controls(&d).unwrap();
    }
    #[test]
    fn signed_header_and_signature_are_checked() {
        let mut d = fixture();
        d["finality"]["data"]["attested_header"]["beacon"]["proposer_index"] =
            Value::String("1".into());
        assert_eq!(replay(&d).unwrap_err(), "aggregate");
        let mut d = fixture();
        d["finality"]["data"]["sync_aggregate"]["sync_committee_signature"] =
            Value::String(format!("0x{}", "00".repeat(96)));
        assert_eq!(replay(&d).unwrap_err(), "aggregate");
    }
    #[test]
    fn extra_nodes_and_fork_confusion_are_rejected() {
        for proof in ["transaction", "receipt"] {
            let mut d = fixture();
            let extra = d[proof][0].clone();
            d[proof].as_array_mut().unwrap().push(extra);
            assert_eq!(replay(&d).unwrap_err(), "unused trie node");
        }
        let mut d = fixture();
        d["finality"]["version"] = Value::String("electra".into());
        assert_eq!(replay(&d).unwrap_err(), "fork");
        let mut d = fixture();
        d["finality"]["data"]["next_sync_committee"] = Value::Null;
        assert_eq!(replay(&d).unwrap_err(), "finality projection");
    }
    #[test]
    fn canonical_rlp() {
        assert!(rlp::Item::parse(&[0x81, 0]).is_err());
        assert!(rlp::Item::parse(&[0xb8, 1, 0]).is_err());
        assert!(rlp::Item::parse(&[0x80, 0]).is_err());
    }
    #[test]
    fn decimal_uint256() {
        assert_eq!(uint256(&Value::String("256".into())).unwrap()[..2], [0, 1]);
        assert!(uint256(&Value::String("9".repeat(79))).is_err());
    }
}
