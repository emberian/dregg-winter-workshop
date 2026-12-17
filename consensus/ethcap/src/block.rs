//! The block's own data: headers, receipts and withdrawals, their encodings and the roots
//! header N commits to them; the blob fee schedule; the fork at a timestamp.

use crate::rlp::{self, Item};
use crate::trie::{h256, hex, keccak, unhex, H256};
use serde_json::Value;

/// Header fields in their canonical order, with whether each is an integer.
const HEADER_FIELDS: &[(&str, bool)] = &[
    ("parentHash", false),
    ("sha3Uncles", false),
    ("miner", false),
    ("stateRoot", false),
    ("transactionsRoot", false),
    ("receiptsRoot", false),
    ("logsBloom", false),
    ("difficulty", true),
    ("number", true),
    ("gasLimit", true),
    ("gasUsed", true),
    ("timestamp", true),
    ("extraData", false),
    ("mixHash", false),
    ("nonce", false),
    ("baseFeePerGas", true),
    ("withdrawalsRoot", false),
    ("blobGasUsed", true),
    ("excessBlobGas", true),
    ("parentBeaconBlockRoot", false),
    ("requestsHash", false),
];

/// The RLP of a header given as the JSON of `eth_getBlockByNumber`. Optional trailing fields
/// are included up to the last one present; a field name this list does not know is an error,
/// since it would change the hash.
pub fn header_rlp(h: &Value) -> Result<Vec<u8>, String> {
    let obj = h.as_object().ok_or("header is not an object")?;
    let known: std::collections::BTreeSet<&str> = HEADER_FIELDS.iter().map(|f| f.0).collect();
    let body_keys = [
        "hash", "size", "totalDifficulty", "transactions", "uncles", "withdrawals", "sealFields",
    ];
    for k in obj.keys() {
        if !known.contains(k.as_str()) && !body_keys.contains(&k.as_str()) {
            return Err(format!("header field {k} is not in the encoding this tool knows"));
        }
    }
    let mut items = Vec::new();
    for (name, int) in HEADER_FIELDS {
        let Some(v) = obj.get(*name) else {
            if items.len() < 15 {
                return Err(format!("header lacks {name}"));
            }
            break;
        };
        let b = unhex(v.as_str().ok_or_else(|| format!("{name} is not a string"))?)?;
        items.push(Item::Bytes(if *int { rlp::trim(&b).to_vec() } else { b }));
    }
    Ok(rlp::encode(&Item::List(items)))
}

/// Decoded header fields by name (byte strings as in the encoding).
pub struct Header {
    pub hash: H256,
    pub fields: Vec<Vec<u8>>,
}

impl Header {
    pub fn decode(enc: &[u8]) -> Result<Header, String> {
        let it = rlp::decode(enc)?;
        let l = it.list()?;
        if l.len() > HEADER_FIELDS.len() || l.len() < 15 {
            return Err(format!("header with {} fields", l.len()));
        }
        let fields = l.iter().map(|x| x.bytes().map(<[u8]>::to_vec)).collect::<Result<_, _>>()?;
        Ok(Header { hash: keccak(enc), fields })
    }
    fn idx(name: &str) -> usize {
        HEADER_FIELDS.iter().position(|f| f.0 == name).unwrap()
    }
    pub fn field(&self, name: &str) -> Result<&[u8], String> {
        self.fields.get(Self::idx(name)).map(Vec::as_slice).ok_or_else(|| format!("header has no {name}"))
    }
    pub fn h256(&self, name: &str) -> Result<H256, String> {
        self.field(name)?.try_into().map_err(|_| format!("{name} is not 32 bytes"))
    }
    pub fn u64(&self, name: &str) -> Result<u64, String> {
        let b = self.field(name)?;
        if b.len() > 8 {
            return Err(format!("{name} is wider than 8 bytes"));
        }
        Ok(b.iter().fold(0, |a, &x| (a << 8) | x as u64))
    }
    pub fn len(&self) -> usize {
        self.fields.len()
    }
}

pub fn bloom_add(bloom: &mut [u8; 256], x: &[u8]) {
    let h = keccak(x);
    for i in [0, 2, 4] {
        let bit = (((h[i] as usize) << 8) | h[i + 1] as usize) & 2047;
        bloom[255 - bit / 8] |= 1 << (bit % 8);
    }
}

pub struct Log {
    pub address: Vec<u8>,
    pub topics: Vec<Vec<u8>>,
    pub data: Vec<u8>,
}

pub struct Receipt {
    pub ty: u8,
    pub status: u8,
    pub cumulative_gas: u64,
    pub logs: Vec<Log>,
}

impl Receipt {
    pub fn bloom(&self) -> [u8; 256] {
        let mut b = [0u8; 256];
        for l in &self.logs {
            bloom_add(&mut b, &l.address);
            for t in &l.topics {
                bloom_add(&mut b, t);
            }
        }
        b
    }
    /// The encoding the receipts root commits to (EIP-2718 envelope for typed transactions).
    pub fn encode(&self) -> Vec<u8> {
        let logs = Item::List(
            self.logs
                .iter()
                .map(|l| {
                    Item::List(vec![
                        Item::Bytes(l.address.clone()),
                        Item::List(l.topics.iter().map(|t| Item::Bytes(t.clone())).collect()),
                        Item::Bytes(l.data.clone()),
                    ])
                })
                .collect(),
        );
        let status = if self.status == 1 { vec![1] } else { vec![] };
        let body = rlp::encode(&Item::List(vec![
            Item::Bytes(status),
            Item::Bytes(rlp::trim(&self.cumulative_gas.to_be_bytes()).to_vec()),
            Item::Bytes(self.bloom().to_vec()),
            logs,
        ]));
        if self.ty == 0 {
            body
        } else {
            let mut out = vec![self.ty];
            out.extend(body);
            out
        }
    }
    pub fn to_json(&self) -> Value {
        serde_json::json!({
            "type": self.ty,
            "status": self.status,
            "cumulativeGasUsed": self.cumulative_gas,
            "logs": self.logs.iter().map(|l| serde_json::json!({
                "address": hex(&l.address),
                "topics": l.topics.iter().map(|t| hex(t)).collect::<Vec<_>>(),
                "data": hex(&l.data),
            })).collect::<Vec<_>>(),
        })
    }
    /// From the recording's form, or from `eth_getBlockReceipts` (hex quantities).
    pub fn from_json(v: &Value) -> Result<Receipt, String> {
        let num = |k: &str| -> Result<u64, String> {
            match v.get(k) {
                Some(Value::Number(n)) => n.as_u64().ok_or_else(|| format!("receipt {k}")),
                Some(Value::String(s)) => u64::from_str_radix(s.trim_start_matches("0x"), 16).map_err(|e| format!("receipt {k}: {e}")),
                _ => Err(format!("receipt lacks {k}")),
            }
        };
        let logs = v
            .get("logs")
            .and_then(Value::as_array)
            .ok_or("receipt lacks logs")?
            .iter()
            .map(|l| -> Result<Log, String> {
                let s = |k: &str| l.get(k).and_then(Value::as_str).ok_or_else(|| format!("log lacks {k}"));
                Ok(Log {
                    address: unhex(s("address")?)?,
                    topics: l
                        .get("topics")
                        .and_then(Value::as_array)
                        .ok_or("log lacks topics")?
                        .iter()
                        .map(|t| h256(t.as_str().unwrap_or("")).map(|h| h.to_vec()))
                        .collect::<Result<_, _>>()?,
                    data: unhex(s("data")?)?,
                })
            })
            .collect::<Result<_, _>>()?;
        Ok(Receipt { ty: num("type")? as u8, status: num("status")? as u8, cumulative_gas: num("cumulativeGasUsed")?, logs })
    }
}

/// A withdrawal: index, validator index, address, amount in gwei.
pub struct Withdrawal {
    pub index: u64,
    pub validator: u64,
    pub address: Vec<u8>,
    pub amount: u64,
}

impl Withdrawal {
    pub fn encode(&self) -> Vec<u8> {
        let u = |x: u64| Item::Bytes(rlp::trim(&x.to_be_bytes()).to_vec());
        rlp::encode(&Item::List(vec![u(self.index), u(self.validator), Item::Bytes(self.address.clone()), u(self.amount)]))
    }
    pub fn to_json(&self) -> Value {
        serde_json::json!({"index": self.index, "validator": self.validator, "address": hex(&self.address), "amount": self.amount})
    }
    pub fn from_json(v: &Value) -> Result<Withdrawal, String> {
        let num = |k: &str| -> Result<u64, String> {
            match v.get(k) {
                Some(Value::Number(n)) => n.as_u64().ok_or_else(|| format!("withdrawal {k}")),
                Some(Value::String(s)) => u64::from_str_radix(s.trim_start_matches("0x"), 16).map_err(|e| format!("withdrawal {k}: {e}")),
                _ => Err(format!("withdrawal lacks {k}")),
            }
        };
        let validator = num("validator").or_else(|_| num("validatorIndex"))?;
        let address = unhex(v.get("address").and_then(Value::as_str).ok_or("withdrawal lacks address")?)?;
        Ok(Withdrawal { index: num("index")?, validator, address, amount: num("amount")? })
    }
}

/// Mainnet forks by activation timestamp, newest first, with their blob schedule
/// (target, max, base fee update fraction) where it changed.
pub const MAINNET_FORKS: &[(&str, u64, Option<(u64, u64, u128)>)] = &[
    ("bpo2", 1767747671, Some((14, 21, 11684671))),
    ("bpo1", 1765290071, Some((10, 15, 8346193))),
    ("osaka", 1764798551, Some((6, 9, 5007716))),
    ("prague", 1746612311, Some((6, 9, 5007716))),
    ("cancun", 1710338135, Some((3, 6, 3338477))),
];

pub fn fork_at(timestamp: u64) -> Result<&'static str, String> {
    MAINNET_FORKS.iter().find(|f| timestamp >= f.1).map(|f| f.0).ok_or_else(|| "a timestamp before Cancun".into())
}

fn blob_schedule(timestamp: u64) -> Option<(u64, u64, u128)> {
    MAINNET_FORKS.iter().find(|f| timestamp >= f.1).and_then(|f| f.2)
}

fn fake_exponential(factor: u128, numerator: u128, denominator: u128) -> u128 {
    let mut i = 1u128;
    let mut output = 0u128;
    let mut acc = factor * denominator;
    while acc > 0 {
        output += acc;
        acc = acc * numerator / (denominator * i);
        i += 1;
    }
    output / denominator
}

/// The excess blob gas a child of `parent` must carry, by EIP-4844 as amended by EIP-7918
/// (Osaka and later), with the schedule active at the child's timestamp.
pub fn child_excess_blob_gas(parent: &Header, child_timestamp: u64) -> Result<u64, String> {
    const GAS_PER_BLOB: u128 = 1 << 17;
    const BLOB_BASE_COST: u128 = 1 << 13;
    let (target, max, _) = blob_schedule(child_timestamp).ok_or("no blob schedule")?;
    let (_, _, parent_fraction) = blob_schedule(parent.u64("timestamp")?).ok_or("no blob schedule")?;
    let excess = parent.u64("excessBlobGas")? as u128;
    let used = parent.u64("blobGasUsed")? as u128;
    let target_gas = target as u128 * GAS_PER_BLOB;
    if excess + used < target_gas {
        return Ok(0);
    }
    let osaka = child_timestamp >= MAINNET_FORKS.iter().find(|f| f.0 == "osaka").unwrap().1;
    if osaka {
        let base_fee = parent.u64("baseFeePerGas")? as u128;
        let blob_fee = fake_exponential(1, excess, parent_fraction);
        if BLOB_BASE_COST * base_fee > GAS_PER_BLOB * blob_fee {
            return Ok((excess + used * (max - target) as u128 / max as u128) as u64);
        }
    }
    Ok((excess + used - target_gas) as u64)
}
