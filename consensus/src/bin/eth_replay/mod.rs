//! Strict sync-committee light-client updates under a receiver-supplied
//! anchor. The receiver chooses the network (fork layout, signing version,
//! fork slot, trust window, genesis validators root), the finalized beacon
//! root and slot it trusts, and the observation slot. Nothing in an update
//! selects any of them. Trust requires a fresh independent checkpoint,
//! Ethereum's sync-committee and proof-of-possession assumptions and data
//! availability. The historical mainnet capture and its transfer question
//! are a named test fixture of the CLI, not a trust root.
mod bls;
mod lean;
#[cfg(not(target_arch = "wasm32"))]
pub mod onchain;
#[cfg(not(target_arch = "wasm32"))]
mod rlp;
use bls::Key;
use serde_json::Value;
use sha2::{Digest, Sha256};
#[cfg(not(target_arch = "wasm32"))]
use sha3::Keccak256;
type Check<T> = Result<T, &'static str>;
type Word = [u8; 32];
#[cfg(not(target_arch = "wasm32"))]
const PERIOD: u64 = 8192;
pub const UPDATE_LIMIT: usize = 192 * 1024;
const SLOT_SECONDS: u64 = 12;

/// The light-client container layout of one consensus fork: the JSON
/// version label, and the generalized indices of the current and next
/// sync committee and the finalized root in the attested state, and of
/// the execution block hash in the block body.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fork {
    /// Electra and Fulu: the header carries the full execution payload
    /// header, opened at index 25 of the body.
    Fulu,
    /// Gloas: the header carries only the execution block hash, the bid's
    /// parent block hash, opened at index 2856 of the body.
    Gloas,
}

impl Fork {
    pub fn label(self) -> &'static str {
        match self {
            Fork::Fulu => "fulu",
            Fork::Gloas => "gloas",
        }
    }
    fn current(self) -> u64 {
        match self {
            Fork::Fulu => 86,
            Fork::Gloas => 2945,
        }
    }
    fn next(self) -> u64 {
        match self {
            Fork::Fulu => 87,
            Fork::Gloas => 2946,
        }
    }
    fn finality(self) -> u64 {
        match self {
            Fork::Fulu => 169,
            Fork::Gloas => 735,
        }
    }
}

/// One network as the receiver enrolls it. `fork_slot` is the first slot
/// of the signing fork's first epoch; every signature slot must follow it,
/// so `version` is what the committee signed under. `window` bounds how
/// far past the installed head the observation slot may lie.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Network {
    pub fork: Fork,
    pub version: [u8; 4],
    pub fork_slot: u64,
    pub window: u64,
    pub genesis: Word,
    pub genesis_time: u64,
}

impl Network {
    /// Ethereum Sepolia under Gloas (fork epoch 353024, version 0x90000076),
    /// read from its beacon API spec and genesis on 2026-12-17.
    pub const SEPOLIA: Network = Network {
        fork: Fork::Gloas,
        version: [0x90, 0, 0, 0x76],
        fork_slot: 353_024 * 32,
        window: 16_384,
        genesis: hex_word("d8ea171f3c94aea21ebc42a1ed61052acf3f9209c00e4efbaaddac09ed9b8078"),
        genesis_time: 1_655_733_600,
    };
    /// Ethereum mainnet under Fulu (fork epoch 411392, version 0x06000000).
    pub const MAINNET: Network = Network {
        fork: Fork::Fulu,
        version: [6, 0, 0, 0],
        fork_slot: 411_392 * 32,
        window: 16_384,
        genesis: hex_word("4b363db94e286120d76eb905340fdd4e54bfe9f06bf33ff6cf5ad27f511bfe95"),
        genesis_time: 1_606_824_023,
    };

    pub fn named(name: &str) -> Option<Network> {
        match name {
            "sepolia" => Some(Network::SEPOLIA),
            "mainnet" => Some(Network::MAINNET),
            _ => None,
        }
    }

    /// The slot in progress at a Unix time, or none before genesis.
    pub fn slot_at(self, unix: u64) -> Option<u64> {
        Some(unix.checked_sub(self.genesis_time)? / SLOT_SECONDS)
    }
}

const fn hex_word(s: &str) -> Word {
    let s = s.as_bytes();
    let mut out = [0; 32];
    let mut i = 0;
    while i < 32 {
        out[i] = nibble(s[2 * i]) << 4 | nibble(s[2 * i + 1]);
        i += 1;
    }
    out
}
const fn nibble(c: u8) -> u8 {
    match c {
        b'0'..=b'9' => c - b'0',
        b'a'..=b'f' => c - b'a' + 10,
        _ => panic!("lowercase hex"),
    }
}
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
#[cfg(not(target_arch = "wasm32"))]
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
    Ok(tree(payload_leaves(e)?))
}
/// The 17 field roots of an execution payload header, in SSZ order.
fn payload_leaves(e: &Value) -> Check<Vec<Word>> {
    let bloom = bytes(&e["logs_bloom"], 256)?;
    let extra = hex(e["extra_data"]
        .as_str()
        .ok_or("extra_data")?
        .strip_prefix("0x")
        .ok_or("hex prefix")?)?;
    require(extra.len() <= 32, "extra_data length")?;
    Ok(vec![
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
    ])
}
/// The beacon root of a light-client header, after opening its execution
/// block hash in the body under the fork's layout.
fn header(h: &Value, fork: Fork) -> Check<Word> {
    let b = &h["beacon"];
    let (leaf, index) = match fork {
        Fork::Fulu => (payload(&h["execution"])?, 25),
        Fork::Gloas => (word(&h["execution_block_hash"])?, 2856),
    };
    branch(leaf, &h["execution_branch"], index, word(&b["body_root"])?)?;
    Ok(tree(vec![
        chunk(number(&b["slot"])?),
        chunk(number(&b["proposer_index"])?),
        word(&b["parent_root"])?,
        word(&b["state_root"])?,
        word(&b["body_root"])?,
    ]))
}
/// The execution block hash a checked header commits to.
fn block_hash(h: &Value, fork: Fork) -> Check<Word> {
    match fork {
        Fork::Fulu => word(&h["execution"]["block_hash"]),
        Fork::Gloas => word(&h["execution_block_hash"]),
    }
}
fn versioned(w: &Value, fork: Fork) -> Check<&Value> {
    require(w["version"] == fork.label(), "fork")?;
    Ok(&w["data"])
}
/// Receiver-owned finalized beacon checkpoint, its network and the
/// observation slot. Acceptance is limited to the network's signing fork
/// and its trust window.
#[derive(Debug, Clone, Copy)]
pub struct Anchor {
    pub beacon: Word,
    pub slot: u64,
    pub observed: u64,
    pub network: Network,
}

impl Anchor {
    /// A checkpoint the receiver trusts, observed at a Unix time it chooses
    /// (the time of the check; for a recorded capture, the capture time).
    pub fn dated(network: Network, beacon: Word, slot: u64, unix: u64) -> Check<Anchor> {
        let observed = network.slot_at(unix).ok_or("date before genesis")?;
        require(slot < observed, "anchor after observation")?;
        Ok(Anchor {
            beacon,
            slot,
            observed,
            network,
        })
    }
}

/// Named test fixture: the mainnet checkpoint of the historical capture
/// consensus/research/eth/mainnet.json, observed at slot 15879380.
pub fn historical_mainnet() -> Anchor {
    Anchor {
        beacon: hex_word("173df03aed0a96410ca4008cfd5b571d7ec951c0fe5ebbf6bd1fc63f8e0b4e44"),
        slot: 15_867_904,
        observed: 15_879_380,
        network: Network::MAINNET,
    }
}

fn bootstrap(w: &Value, pin: Anchor) -> Check<Vec<Key>> {
    let fork = pin.network.fork;
    let d = versioned(w, fork)?;
    let h = &d["header"];
    require(header(h, fork)? == pin.beacon, "anchor")?;
    require(number(&h["beacon"]["slot"])? == pin.slot, "slot")?;
    committee(
        d,
        word(&h["beacon"]["state_root"])?,
        "current_sync_committee",
        fork.current(),
    )
}
struct Advance<'a> {
    slot: u64,
    attested: u64,
    signature: u64,
    beacon: Word,
    block: Word,
    finalized: &'a Value,
    bits: Vec<u8>,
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
    let fork = pin.network.fork;
    let fork_check = require(w["version"] == fork.label(), "fork");
    let d = &w["data"];
    let a = &d["attested_header"];
    let f = &d["finalized_header"];
    let sig = number(&d["signature_slot"])?;
    let att = number(&a["beacon"]["slot"])?;
    let fin = number(&f["beacon"]["slot"])?;
    let finalized_root = header(f, fork);
    let finalized_check = (|| {
        branch(
            *finalized_root.as_ref().map_err(|e| *e)?,
            &d["finality_branch"],
            fork.finality(),
            word(&a["beacon"]["state_root"])?,
        )
    })();
    let next = if stage == 1 {
        committee(
            d,
            word(&a["beacon"]["state_root"])?,
            "next_sync_committee",
            fork.next(),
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
    let version = pair(padded(&pin.network.version), pin.network.genesis);
    let mut domain = [0; 32];
    domain[0] = 7;
    domain[4..].copy_from_slice(&version[..28]);
    let attested_check = header(a, fork);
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
        attested: att,
        signature: sig,
        beacon: finalized_root?,
        block: block_hash(f, fork)?,
        finalized: f,
        bits,
        next: next?,
        participants: participating.len(),
    })
}
/// Returned only after authenticating the finalized SSZ branch, the
/// execution opening and the aggregate signature. An attested execution
/// hash is insufficient.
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

/// Check a bootstrap for the anchor, an optional handoff update in the
/// anchor's period, and a finality update.
pub fn finalized(pin: Anchor, evidence: &[u8]) -> Check<Finalized> {
    require(evidence.len() <= UPDATE_LIMIT, "update budget")?;
    let d: Value = serde_json::from_slice(evidence).map_err(|_| "update JSON")?;
    let (_, last) = checked(pin, &d)?;
    Ok(Finalized {
        slot: last.slot,
        beacon: last.beacon,
        participants: last.participants,
        block: last.block,
    })
}

/// The finalized details a receiver shows: anchor, each update and the
/// finalized execution block. Hashes are lowercase hex without a prefix.
fn report(pin: Anchor, first: Option<&Advance<'_>>, last: &Advance<'_>) -> Value {
    let update = |u: &Advance<'_>| {
        serde_json::json!({
            "finalizedSlot": u.slot,
            "beaconRoot": hex::encode(u.beacon),
            "attestedSlot": u.attested,
            "signatureSlot": u.signature,
            "attestationGap": u.attested - u.slot,
            "bitmap": hex::encode(&u.bits),
            "participants": u.participants,
            "memberCount": 512
        })
    };
    let network = pin.network;
    serde_json::json!({
        "profile": network.fork.label(),
        "checkpoint": {
            "slot": pin.slot,
            "beaconRoot": hex::encode(pin.beacon),
            "observedSlot": pin.observed,
            "window": network.window,
            "forkSlot": network.fork_slot,
            "version": hex::encode(network.version),
            "genesis": hex::encode(network.genesis)
        },
        "updates": first.into_iter().chain([last]).map(update).collect::<Vec<_>>(),
        "execution": {
            "blockNumber": last.finalized["execution"]["block_number"]
                .as_str()
                .and_then(|n| n.parse::<u64>().ok()),
            "blockHash": hex::encode(last.block)
        }
    })
}

/// The receiver's anchor as the browser supplies it: a named network, the
/// beacon root and slot it trusts, and the Unix time of the observation.
pub fn anchor(v: &Value) -> Check<Anchor> {
    let network = Network::named(v["network"].as_str().ok_or("network")?).ok_or("network")?;
    let beacon = bytes(&Value::String(format!("0x{}", v["beaconRoot"].as_str().ok_or("beacon root")?)), 32)?;
    Anchor::dated(
        network,
        beacon.try_into().unwrap(),
        v["slot"].as_u64().ok_or("anchor slot")?,
        v["observedAt"].as_u64().ok_or("observation time")?,
    )
}

/// Verify a capture `{"anchor": ..., "evidence": {bootstrap, update?, finality}}`.
/// Every trust input comes from the anchor; the evidence supplies none.
pub fn browser(input: &[u8]) -> Result<Value, String> {
    require(input.len() <= UPDATE_LIMIT + 4096, "update budget")?;
    let d: Value = serde_json::from_slice(input).map_err(|_| "capture JSON")?;
    let pin = anchor(&d["anchor"])?;
    let (first, last) = checked(pin, &d["evidence"])?;
    Ok(report(pin, first.as_ref(), &last))
}

#[cfg(not(target_arch = "wasm32"))]
fn be_u64(b: &[u8]) -> Check<u64> {
    require(
        b.len() <= 8 && b.first() != Some(&0),
        "noncanonical integer",
    )?;
    Ok(b.iter().fold(0, |v, &x| v * 256 + u64::from(x)))
}
#[cfg(not(target_arch = "wasm32"))]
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
#[cfg(not(target_arch = "wasm32"))]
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
/// Named test fixture: the transaction the historical capture opens.
#[cfg(not(target_arch = "wasm32"))]
const TX: Word = hex_word("b9464fb6d3fdd4539d7fae7f3d854cf94eda093b65b06079b5eb289a4db0b143");
#[cfg(not(target_arch = "wasm32"))]
fn transfer(fields: &[Vec<u8>], d: &Value) -> Check<u64> {
    let tx = open(&fields[4], &d["transaction"])?;
    let receipt = open(&fields[5], &d["receipt"])?;
    require(
        keccak(&tx) == TX && tx.first() == Some(&2) && receipt.first() == Some(&2),
        "transaction",
    )?;
    let body = rlp::Item::parse(&tx[1..])?.fields::<12>()?;
    require(
        body[0].bytes()? == [1] && body[5].bytes()?.len() == 20 && body[7].bytes()?.is_empty(),
        "mainnet call",
    )?;
    let status = rlp::Item::parse(&receipt[1..])?.fields::<4>()?;
    require(status[0].bytes()? == [1], "execution status")?;
    be_u64(body[6].bytes()?)
}
/// The historical mainnet capture: handoff, finality, execution ancestry
/// and the pinned transaction, under the named fixture anchor.
#[cfg(not(target_arch = "wasm32"))]
fn replay(d: &Value) -> Check<String> {
    let (first, last) = checked(historical_mainnet(), d)?;
    let first = first.ok_or("handoff")?;
    let execution = &last.finalized["execution"];
    let p = parent(execution, &d["headers"])?;
    let value = transfer(&p, d)?;
    Ok(format!("Finalized beacon slots {} ({}/512), {} ({}/512)\nFinalized EL {} 0x{}\nEL {} index 2, success, {} wei",first.slot,first.participants,last.slot,last.participants,number(&execution["block_number"])?,hex::encode(last.block),be_u64(&p[8])?,value))
}

#[cfg(not(target_arch = "wasm32"))]
fn controls(d: &Value) -> Check<()> {
    let pin = historical_mainnet();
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
            4 => *v = Value::String((pin.slot + PERIOD).to_string()),
            5 => *v = Value::String((pin.observed + 1).to_string()),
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
    let keys = bootstrap(&d["bootstrap"], pin)?;
    let first = advance(&d["update"], pin.slot, &keys, 1, pin)?;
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

    /// Sepolia under Gloas, captured from a public beacon API on
    /// 2026-12-17 at 08:54:51 UTC: the bootstrap of the finalized checkpoint
    /// at slot 11812896 and the finality update served at that moment.
    const SEPOLIA: &str = include_str!("../../../research/eth/sepolia-2026-12-17.json");
    const SEPOLIA_ROOT: Word =
        hex_word("a2949c336ef7afdec35c5856885977562dfc569fd57184915bb1c72c1fef15f9");
    const SEPOLIA_SLOT: u64 = 11_812_896;
    const CAPTURED_AT: u64 = 1_797_497_691;

    fn sepolia() -> (Anchor, Value) {
        let pin = Anchor::dated(Network::SEPOLIA, SEPOLIA_ROOT, SEPOLIA_SLOT, CAPTURED_AT).unwrap();
        (pin, serde_json::from_str(SEPOLIA).unwrap())
    }

    #[test]
    fn sepolia_gloas_capture_finalizes_under_a_dated_anchor() {
        let (pin, d) = sepolia();
        assert_eq!(pin.observed, 11_813_674);
        let f = finalized(pin, SEPOLIA.as_bytes()).unwrap();
        assert_eq!(f.slot, 11_813_600);
        assert!(f.participants >= 342);
        assert_eq!(
            f.block,
            word(&d["finality"]["data"]["finalized_header"]["execution_block_hash"]).unwrap()
        );
        let input = serde_json::json!({
            "anchor": {"network": "sepolia", "beaconRoot": hex::encode(SEPOLIA_ROOT),
                "slot": SEPOLIA_SLOT, "observedAt": CAPTURED_AT},
            "evidence": d
        });
        let report = browser(input.to_string().as_bytes()).unwrap();
        assert_eq!(report["profile"], "gloas");
        assert_eq!(report["updates"][0]["finalizedSlot"], 11_813_600);
        assert_eq!(report["execution"]["blockNumber"], Value::Null);
    }

    #[test]
    fn sepolia_receiver_inputs_decide() {
        let (pin, d) = sepolia();
        let bytes = d.to_string();
        // Another anchor root, an anchor one slot off, the mainnet network,
        // an observation before the signature, and one long after the window.
        let other = Anchor { beacon: [1; 32], ..pin };
        assert_eq!(finalized(other, bytes.as_bytes()).unwrap_err(), "anchor");
        let shifted = Anchor { slot: pin.slot + 1, ..pin };
        assert_eq!(finalized(shifted, bytes.as_bytes()).unwrap_err(), "slot");
        let mainnet = Anchor { network: Network { genesis: Network::SEPOLIA.genesis, ..Network::MAINNET }, ..pin };
        assert_eq!(finalized(mainnet, bytes.as_bytes()).unwrap_err(), "fork");
        let early = Anchor { observed: 11_813_673, ..pin };
        assert_eq!(finalized(early, bytes.as_bytes()).unwrap_err(), "slots");
        let late = Anchor { observed: pin.slot + 16_385, ..pin };
        assert_eq!(finalized(late, bytes.as_bytes()).unwrap_err(), "trust interval");
        let narrow = Anchor { network: Network { window: 700, ..Network::SEPOLIA }, ..pin };
        assert_eq!(finalized(narrow, bytes.as_bytes()).unwrap_err(), "trust interval");
        // The Fulu signing version under the same genesis root.
        let version = Anchor { network: Network { version: [0x90, 0, 0, 0x75], ..Network::SEPOLIA }, ..pin };
        assert_eq!(finalized(version, bytes.as_bytes()).unwrap_err(), "aggregate");
        let late_fork = Anchor { network: Network { fork_slot: 11_813_674, ..Network::SEPOLIA }, ..pin };
        assert_eq!(finalized(late_fork, bytes.as_bytes()).unwrap_err(), "domain fork");
    }

    #[test]
    fn sepolia_openings_are_checked() {
        let (pin, d) = sepolia();
        let zero = Value::String(format!("0x{}", "00".repeat(32)));
        for (path, want) in [
            ("/bootstrap/data/current_sync_committee_branch/3", "branch"),
            ("/finality/data/finality_branch/2", "branch"),
            ("/finality/data/finalized_header/execution_block_hash", "branch"),
            ("/finality/data/attested_header/execution_branch/0", "branch"),
        ] {
            let mut bad = d.clone();
            *bad.pointer_mut(path).unwrap() = zero.clone();
            assert_eq!(finalized(pin, bad.to_string().as_bytes()).unwrap_err(), want, "{path}");
        }
        let mut bad = d.clone();
        bad["finality"]["data"]["sync_aggregate"]["sync_committee_bits"] =
            Value::String(format!("0x{}", "ff".repeat(64)));
        assert_eq!(finalized(pin, bad.to_string().as_bytes()).unwrap_err(), "aggregate");
    }
}
