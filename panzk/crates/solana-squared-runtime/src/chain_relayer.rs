// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whoever brings a network what other chains made final: a loop beside a node, with the endpoints that its operator names in `[relayer]` ([`RelayerConfig`]).
//!
//! **It decides nothing, and has no key.** What it reads of an endpoint it makes an action of ([`Anchor`]), and it asks [`Followed::take`] first, by the ledger's own state, what every node will
//! ask of it in the batch. An endpoint that lies costs its operator a request. Two relayers do no harm: what one brought is refused to the other, here, before it is sent.
//!
//! At each look ([`ChainRelayer::tick`]), for each chain that the network follows:
//!
//! * **Ethereum**: the finality update of a beacon node, and the best update of the period while the next committee is not known; and the header of the block that is final by it;
//! * **Base** and **Robinhood Chain**: what their contracts hold for final in the last state of Ethereum's that the ledger has, by `eth_getProof`, with the block's header;
//! * **what open markets ask**: the headers from a final block down to one that a market's rule reads, and the proof of the word it reads there. So a market is settled by whoever runs this;
//! * **Solana**: the anchors of the slots that the network's configuration names, by their digests. Of other slots a node could check nothing ([`crate::chains`]).
//!
//! An endpoint that fails is asked again after twice as long each time, up to `most_wait_ms`, and the others are not held up. No answer over `most_bytes` is read. An endpoint's address often has
//! a key in it, so none is ever printed, and `[relayer]` is in a node's own file and never in the network's manifest, which is public.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::io::Read as _;
use std::time::{Duration, Instant};

use dreggference_wire::solana_fill::evidence::state::{header, storage_word};
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};
use panzk_zkvm::solana_slot::account_proof::LightClientSlotAnchor;
use panzk_zkvm::solana_squared::l2_rollup_finality::{Anchor as Settled, ArbitrumOrbitConfirmProof, CLONE, OpStackAnchorProof, OpStackConfig, Rollup, Settlement};
use panzk_zkvm::solana_squared::market_evidence::{Shown, Slots};
use panzk_zkvm::solana_squared::market_rule::{Feed, Rule};
use panzk_zkvm::solana_squared::step::Root;
use panzk_zkvm::solana_squared::step::claims::key_of;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::bounty::{At, Desk, text};
use crate::chain_heads::{Beacon, COMMITTEE, HEADER, Layout, NoStep, PERIOD, RollupProof, Step, Trust, Word, committee_root, leaf, pair, tree};
use crate::chains::{Anchor, Followed, MOST_ANCHOR, MOST_BLOCKS, MOST_HEADERS, Pins, Refused, Watched, anchor_digest};
use crate::claims::Act;
use crate::cohort_feeds::Chain;
use crate::config::{NetworkManifest, decode_hex_exact};
use crate::markets::MarketAct;
use crate::wire::BinReader;

/// Steps of the light client, runs of headers, proofs for markets and slots that one look brings.
const MOST_STEPS: usize = 8;
const MOST_RUNS: usize = 8;
const MOST_SHOWS: usize = 16;
const MOST_SLOTS: usize = 64;
/// The bytes of a file of anchors.
const MOST_ANCHORS: u64 = 8 << 20;
/// Blocks that one request asks for.
const TOGETHER: u64 = 32;
/// How often one proof for a market is handed in where the node refuses it.
const TRIES: u8 = 3;
const PATIENCE: Duration = Duration::from_secs(20);

// --- What the operator names ---

/// Where a chain of Ethereum's kind is read: JSON-RPC with `eth_getProof`, and for the chain whose committee signs a beacon node.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EthereumSource {
    pub chain_id: u64,
    pub rpc_url: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub beacon_url: Option<String>,
}

/// Where the anchors of Solana's slots are: the bytes of each at `<anchors_url>/<its digest in hexadecimal>`, and all of them in a row at `<anchors_url>/slots.anchors`, which who makes a
/// network reads ([`anchors`]). `slot-receipt stream --export-account-proof <dir>` writes both, of slots whose receipts it checked.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SolanaSource {
    pub genesis_hex: String,
    pub anchors_url: String,
}

fn poll_ms() -> u64 {
    12_000
}

fn most_wait_ms() -> u64 {
    600_000
}

fn most_bytes() -> u64 {
    4 << 20
}

/// `[relayer]` in a node's file.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RelayerConfig {
    /// The node that takes what is brought. By default the one that the network's manifest names for reading.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub node_url: Option<String>,
    #[serde(default = "poll_ms")]
    pub poll_interval_ms: u64,
    /// The longest that an endpoint which fails is left alone.
    #[serde(default = "most_wait_ms")]
    pub most_wait_ms: u64,
    /// The longest answer that is read.
    #[serde(default = "most_bytes")]
    pub most_bytes: u64,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub ethereum: Vec<EthereumSource>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub solana: Vec<SolanaSource>,
}

impl RelayerConfig {
    /// That the network follows every chain named here, and that a rollup's proofs can be read where it settles.
    pub fn check(&self, pins: &Pins) -> Result<(), String> {
        for s in &self.ethereum {
            if !pins.follows(&Chain::Ethereum(s.chain_id)) {
                return Err(format!("relayer: {}", Refused::NotFollowed(Chain::Ethereum(s.chain_id))));
            }
            if let Some(r) = pins.rollup(s.chain_id).filter(|r| self.source(r.parent).is_none()) {
                return Err(format!("relayer: chain {} is read in the state of chain {}, for which there is no endpoint", s.chain_id, r.parent));
            }
        }
        for s in &self.solana {
            let chain = Chain::Solana(decode_hex_exact("genesis_hex", &s.genesis_hex)?);
            if !pins.follows(&chain) {
                return Err(format!("relayer: {}", Refused::NotFollowed(chain)));
            }
        }
        Ok(())
    }

    fn source(&self, chain: u64) -> Option<&EthereumSource> {
        self.ethereum.iter().find(|s| s.chain_id == chain)
    }

    fn every(&self) -> Duration {
        Duration::from_millis(self.poll_interval_ms.max(100))
    }
}

// --- What is refused ---

/// Why nothing was handed in.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RelayerRefusal {
    /// The endpoint gave no answer, or an error.
    NoAnswer(String),
    /// More bytes than are read of one answer.
    TooLarge(u64),
    /// Not what was asked for.
    Malformed(&'static str),
    /// The endpoint is of another chain.
    OtherChain { wanted: u64, said: u64 },
    /// The endpoint does not have it, or not yet.
    NotThere(&'static str),
    /// Every node would refuse it.
    Unproved(Refused),
    /// It was handed in, and the ledger does not have it yet.
    Waits,
    /// What the node said of it.
    Node(String),
}

use RelayerRefusal::{Malformed, NoAnswer, NotThere, Unproved};

impl fmt::Display for RelayerRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NoAnswer(why) => write!(f, "no answer: {why}"),
            RelayerRefusal::TooLarge(most) => write!(f, "an answer of more than {most} bytes"),
            Malformed(what) => write!(f, "the endpoint gave something that is not {what}"),
            RelayerRefusal::OtherChain { wanted, said } => write!(f, "the endpoint is of chain {said}, and not of {wanted}"),
            NotThere(what) => write!(f, "the endpoint has no {what}"),
            Unproved(r) => write!(f, "{r}"),
            RelayerRefusal::Waits => write!(f, "it was handed in, and is not in the ledger yet"),
            RelayerRefusal::Node(why) => write!(f, "the node: {why}"),
        }
    }
}

type Got<T> = Result<T, RelayerRefusal>;

/// What one look brought.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Did {
    /// The light client of the chain is at this finalized slot.
    Step { chain: u64, slot: u64 },
    /// The blocks `from` down to `to`.
    Blocks { chain: u64, from: u64, to: u64 },
    Slot { genesis: [u8; 32], slot: u64 },
    /// A word that a market reads, at the block `time`.
    Showed { market: Root, chain: u64, time: u64 },
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Tick {
    pub did: Vec<Did>,
    pub refused: Vec<(Chain, RelayerRefusal)>,
}

// --- What endpoints say ---

pub(crate) fn unhex(v: &Value, what: &'static str) -> Got<Vec<u8>> {
    v.as_str().and_then(|s| s.strip_prefix("0x")).and_then(|s| hex::decode(s).ok()).ok_or(Malformed(what))
}

pub(crate) fn bytes<const N: usize>(v: &Value, what: &'static str) -> Got<[u8; N]> {
    unhex(v, what)?.try_into().map_err(|_| Malformed(what))
}

/// A number of JSON-RPC, as its bytes without leading zeros.
fn quantity(v: &Value, what: &'static str) -> Got<Vec<u8>> {
    let s = v.as_str().and_then(|s| s.strip_prefix("0x")).filter(|s| !s.is_empty() && s.len() <= 64).ok_or(Malformed(what))?;
    let b = hex::decode(if s.len() % 2 == 1 { format!("0{s}") } else { s.into() }).map_err(|_| Malformed(what))?;
    Ok(b.into_iter().skip_while(|x| *x == 0).collect())
}

pub(crate) fn small(v: &Value, what: &'static str) -> Got<u64> {
    let b = quantity(v, what)?;
    if b.len() > 8 { Err(Malformed(what)) } else { Ok(b.iter().fold(0, |n, x| n << 8 | u64::from(*x))) }
}

/// A number of the beacon node's, which writes them in tens.
fn tens(v: &Value, what: &'static str) -> Got<u64> {
    v.as_str().and_then(|s| s.parse().ok()).ok_or(Malformed(what))
}

fn list(v: &Value, what: &'static str) -> Got<Vec<Vec<u8>>> {
    v.as_array().ok_or(Malformed(what))?.iter().map(|x| unhex(x, what)).collect()
}

fn path(v: &Value) -> Got<Vec<Word>> {
    let what = "an opening of a beacon root";
    v.as_array().filter(|l| l.len() <= 64).ok_or(Malformed(what))?.iter().map(|x| bytes(x, what)).collect()
}

fn framed(short: u8, body: &[u8]) -> Vec<u8> {
    let head = if body.len() < 56 {
        vec![short + body.len() as u8]
    } else {
        let n: Vec<u8> = body.len().to_be_bytes().into_iter().skip_while(|x| *x == 0).collect();
        [vec![short + 55 + n.len() as u8], n].concat()
    };
    [&head[..], body].concat()
}

fn item(b: &[u8]) -> Vec<u8> {
    if matches!(b, [x] if *x < 0x80) { b.to_vec() } else { framed(0x80, b) }
}

/// What a header has after its first fifteen fields, each since some fork, in their order.
const LATER: [(&str, bool); 8] = [
    ("baseFeePerGas", true),
    ("withdrawalsRoot", false),
    ("blobGasUsed", true),
    ("excessBlobGas", true),
    ("parentBeaconBlockRoot", false),
    ("requestsHash", false),
    ("blockAccessListHash", false),
    ("slotNumber", true),
];

/// The header of a block of JSON-RPC and its hash. It is the block's only when that is the hash asked for, so a field of a fork to come makes it another, and never a wrong one.
fn header_of(v: &Value) -> Got<(Vec<u8>, Word)> {
    const WHAT: &str = "a block";
    let first = [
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
    ];
    let one = |(name, number): &(&str, bool)| Ok(item(&if *number { quantity(&v[*name], WHAT)? } else { unhex(&v[*name], WHAT)? }));
    let mut fields = first.iter().map(one).collect::<Got<Vec<_>>>()?;
    for f in LATER.iter().filter(|f| !v[f.0].is_null()) {
        fields.push(one(f)?);
    }
    let raw = framed(0xc0, &fields.concat());
    let hash = HostKeccak256.keccak256(&raw);
    if bytes::<32>(&v["hash"], WHAT)? != hash {
        return Err(Malformed("a block with its hash"));
    }
    Ok((raw, hash))
}

fn chunk(n: u64) -> Word {
    leaf(&n.to_le_bytes())
}

/// A number of up to 256 bits in tens, as a leaf.
fn wide_tens(v: &Value) -> Got<Word> {
    const WHAT: &str = "a base fee";
    let mut out = [0u8; 32];
    for c in v.as_str().filter(|s| !s.is_empty()).ok_or(Malformed(WHAT))?.bytes() {
        let mut carry = u16::from(c.checked_sub(b'0').filter(|d| *d < 10).ok_or(Malformed(WHAT))?);
        for b in &mut out {
            carry += u16::from(*b) * 10;
            *b = carry as u8;
            carry >>= 8;
        }
        if carry != 0 {
            return Err(Malformed(WHAT));
        }
    }
    Ok(out)
}

/// The roots of the fields of an execution payload's header.
fn payload(e: &Value) -> Got<Vec<Word>> {
    const WHAT: &str = "the header of an execution payload";
    let word = |n: &str| bytes::<32>(&e[n], WHAT);
    let num = |n: &str| tens(&e[n], WHAT).map(chunk);
    let extra = unhex(&e["extra_data"], WHAT)?;
    if extra.len() > 32 {
        return Err(Malformed(WHAT));
    }
    Ok(vec![
        word("parent_hash")?,
        leaf(&bytes::<20>(&e["fee_recipient"], WHAT)?),
        word("state_root")?,
        word("receipts_root")?,
        tree(bytes::<256>(&e["logs_bloom"], WHAT)?.as_chunks::<32>().0.to_vec()),
        word("prev_randao")?,
        num("block_number")?,
        num("gas_limit")?,
        num("gas_used")?,
        num("timestamp")?,
        pair(&leaf(&extra), &chunk(extra.len() as u64)),
        wide_tens(&e["base_fee_per_gas"])?,
        word("block_hash")?,
        word("transactions_root")?,
        word("withdrawals_root")?,
        num("blob_gas_used")?,
        num("excess_blob_gas")?,
    ])
}

/// A header of a light client's update.
fn beacon(h: &Value, t: &Trust) -> Got<Beacon> {
    const WHAT: &str = "a beacon header";
    let b = &h["beacon"];
    let slot = tens(&b["slot"], WHAT)?;
    let l = t.header_layout(slot).ok_or(Unproved(Refused::Step(NoStep::Fork)))?;
    let head = [
        &slot.to_le_bytes()[..],
        &tens(&b["proposer_index"], WHAT)?.to_le_bytes(),
        &bytes::<32>(&b["parent_root"], WHAT)?,
        &bytes::<32>(&b["state_root"], WHAT)?,
        &bytes::<32>(&b["body_root"], WHAT)?,
    ]
    .concat();
    let mut way = vec![];
    let block = match l {
        Layout::Gloas => bytes(&h["execution_block_hash"], WHAT)?,
        // The hash is the payload's field 12, whose root is in the body.
        Layout::Fulu => {
            let mut level = payload(&h["execution"])?;
            level.resize(32, [0; 32]);
            let (block, mut at) = (level[12], 12);
            while level.len() > 1 {
                way.push(level[at ^ 1]);
                level = level.as_chunks::<2>().0.iter().map(|[a, b]| pair(a, b)).collect();
                at /= 2;
            }
            block
        }
    };
    way.extend(path(&h["execution_branch"])?);
    Ok(Beacon { header: <[u8; HEADER]>::try_from(head).map_err(|_| Malformed(WHAT))?, block, path: way })
}

/// The compressed keys of a committee, and the key of all.
fn committee(c: &Value) -> Got<Box<[u8; COMMITTEE]>> {
    const WHAT: &str = "a sync committee";
    let mut all = list(&c["pubkeys"], WHAT)?;
    all.push(unhex(&c["aggregate_pubkey"], WHAT)?);
    if all.iter().any(|k| k.len() != 48) {
        return Err(Malformed(WHAT));
    }
    all.concat().into_boxed_slice().try_into().map_err(|_| Malformed(WHAT))
}

fn signed_at(update: &Value) -> Got<u64> {
    tens(&update["data"]["signature_slot"], "an update of a light client")
}

/// The step that an update is, which the committee with `keys` signed.
fn step(update: &Value, keys: Box<[u8; COMMITTEE]>, t: &Trust) -> Got<Step> {
    const WHAT: &str = "an update of a light client";
    let (d, at) = (&update["data"], signed_at(update)?);
    t.layout(at).ok_or(Unproved(Refused::Step(NoStep::Fork)))?;
    let next = match &d["next_sync_committee"] {
        Value::Null => None,
        c => Some((committee_root(&*committee(c)?), path(&d["next_sync_committee_branch"])?)),
    };
    Ok(Step {
        keys,
        attested: beacon(&d["attested_header"], t)?,
        finalized: beacon(&d["finalized_header"], t)?,
        finality: path(&d["finality_branch"])?,
        next,
        bits: bytes(&d["sync_aggregate"]["sync_committee_bits"], WHAT)?,
        signature: bytes(&d["sync_aggregate"]["sync_committee_signature"], WHAT)?,
        signed_at: at,
    })
}

/// Endpoints over HTTP.
pub(crate) struct Http {
    agent: ureq::Agent,
    most: u64,
}

impl Http {
    pub(crate) fn new(most: u64) -> Self {
        Self { agent: ureq::AgentBuilder::new().timeout(PATIENCE).redirects(0).build(), most }
    }

    /// The answer, where there is one. What is said of a failure names no address.
    fn read(&self, r: Result<ureq::Response, ureq::Error>) -> Got<Option<Vec<u8>>> {
        let r = match r {
            Ok(r) => r,
            Err(ureq::Error::Status(404, _)) => return Ok(None),
            Err(ureq::Error::Status(s, _)) => return Err(NoAnswer(format!("HTTP {s}"))),
            Err(ureq::Error::Transport(t)) => return Err(NoAnswer(t.kind().to_string())),
        };
        let mut b = vec![];
        r.into_reader().take(self.most.saturating_add(1)).read_to_end(&mut b).map_err(|e| NoAnswer(e.kind().to_string()))?;
        if b.len() as u64 > self.most { Err(RelayerRefusal::TooLarge(self.most)) } else { Ok(Some(b)) }
    }

    fn get(&self, url: &str) -> Got<Option<Vec<u8>>> {
        self.read(self.agent.get(url).set("Accept", "application/json, application/octet-stream").call())
    }

    fn json(&self, url: &str) -> Got<Option<Value>> {
        self.get(url)?.map(|b| serde_json::from_slice(&b).map_err(|_| Malformed("JSON"))).transpose()
    }

    fn post(&self, url: &str, body: &Value) -> Got<Value> {
        let sent = self.agent.post(url).set("Content-Type", "application/json").send_string(&body.to_string());
        serde_json::from_slice(&self.read(sent)?.ok_or(NotThere("JSON-RPC"))?).map_err(|_| Malformed("JSON"))
    }

    fn result(v: &mut Value) -> Got<Value> {
        match &v["error"] {
            Value::Null => Ok(v.get_mut("result").map(Value::take).unwrap_or_default()),
            e => Err(NoAnswer(e["message"].as_str().unwrap_or("an error").chars().take(200).collect())),
        }
    }

    pub(crate) fn call(&self, url: &str, method: &str, params: Value) -> Got<Value> {
        Self::result(&mut self.post(url, &json!({ "jsonrpc": "2.0", "id": 1, "method": method, "params": params }))?)
    }

    /// The block with a hash, or with a number.
    fn block(&self, url: &str, method: &str, at: String) -> Got<Option<Value>> {
        Ok(Some(self.call(url, method, json!([at, false]))?).filter(|v| !v.is_null()))
    }

    pub(crate) fn header(&self, url: &str, hash: &Word) -> Got<Option<Vec<u8>>> {
        let Some(v) = self.block(url, "eth_getBlockByHash", hex0(hash))? else { return Ok(None) };
        let (raw, said) = header_of(&v)?;
        if said == *hash { Ok(Some(raw)) } else { Err(Malformed("the block that was asked for")) }
    }

    /// The headers of `count` blocks from the one numbered `top` down.
    fn headers(&self, url: &str, top: u64, count: u64) -> Got<Vec<Vec<u8>>> {
        let mut out = vec![];
        for first in (0..count).step_by(TOGETHER as usize) {
            let ids = first..count.min(first + TOGETHER);
            let asks: Vec<Value> = ids.clone().map(|i| json!({ "jsonrpc": "2.0", "id": i, "method": "eth_getBlockByNumber", "params": [format!("{:#x}", top - i), false] })).collect();
            let mut said = self.post(url, &asks.into())?;
            let mut by: BTreeMap<u64, &mut Value> = said.as_array_mut().ok_or(Malformed("answers to several requests"))?.iter_mut().filter_map(|v| Some((v["id"].as_u64()?, v))).collect();
            for i in ids {
                let v = Self::result(by.get_mut(&i).ok_or(NotThere("answer to each request"))?)?;
                out.push(header_of(&v)?.0);
            }
        }
        Ok(out)
    }

    /// The nodes to an account, and to each of `slots` in its storage, after the block `at`.
    pub(crate) fn proof(&self, url: &str, account: &[u8; 20], slots: &[Word], at: u64) -> Got<(Vec<Vec<u8>>, Vec<Vec<Vec<u8>>>)> {
        const WHAT: &str = "a proof of an account";
        let v = self.call(url, "eth_getProof", json!([hex0(account), slots.iter().map(|s| hex0(s)).collect::<Vec<_>>(), format!("{at:#x}")]))?;
        let storage = v["storageProof"].as_array().filter(|l| l.len() == slots.len()).ok_or(Malformed(WHAT))?;
        Ok((list(&v["accountProof"], WHAT)?, storage.iter().map(|s| list(&s["proof"], WHAT)).collect::<Got<_>>()?))
    }
}

pub(crate) fn hex0(b: &[u8]) -> String {
    format!("0x{}", hex::encode(b))
}

// --- The ledger ---

/// A market that has no outcome yet.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Open {
    pub market: Root,
    pub rule: Rule,
}

/// The ledger that chains are brought to.
pub trait Ledger {
    /// Its instance.
    fn here(&self) -> Root;
    fn followed(&self) -> Result<Followed, String>;
    fn open(&self) -> Result<Vec<Open>, String>;
    /// Hand in an act, and wait for its batch.
    fn hand_in(&self, act: Act) -> Result<(), String>;
}

/// A node of a network, over HTTP.
pub(crate) struct Node(pub(crate) Desk);

impl Ledger for Node {
    fn here(&self) -> Root {
        self.0.inst
    }

    fn followed(&self) -> Result<Followed, String> {
        let v = self.0.ask("/chains", None)?;
        // A network that has no markets follows nothing.
        let b = hex::decode(text(&v, "followed_hex")?).map_err(|e| format!("what the network follows: {e}"))?;
        let mut r = BinReader::new(&b);
        Followed::read(&mut r).ok_or_else(|| "what the network follows is of another version than this program".into())
    }

    fn open(&self) -> Result<Vec<Open>, String> {
        let v = self.0.ask("/markets", None)?;
        let one = |c: &Value| {
            let of = &c["of"];
            let rule = hex::decode(text(of, "rule")?).map_err(|e| format!("a market's rule: {e}"))?;
            Ok(Open { market: key_of(&decode_hex_exact("a market's address", text(of, "address")?)?), rule: Rule::read(&mut &rule[..]).ok_or("not a market's rule")? })
        };
        v["claims"].as_array().into_iter().flatten().filter(|c| c["outcome"].is_null()).map(one).collect()
    }

    fn hand_in(&self, act: Act) -> Result<(), String> {
        let body = serde_json::to_value(MarketAct::Claims { of: act }).map_err(|e| e.to_string())?;
        self.0.ask("/market", Some(&body)).map(drop)
    }
}

// --- The relayer ---

/// How often in a row a source failed, and from when it is asked again.
#[derive(Clone, Copy, Debug)]
struct Rest {
    fails: u32,
    until: Instant,
}

pub struct ChainRelayer<L> {
    cfg: RelayerConfig,
    pins: Pins,
    pub ledger: L,
    http: Http,
    rests: BTreeMap<Chain, Rest>,
    /// Endpoints that said which chain they are of.
    known: BTreeSet<u64>,
    /// The keys of committees by their roots.
    keys: BTreeMap<Word, Box<[u8; COMMITTEE]>>,
    /// Checkpoints that the ledger has, what each rollup's contract held for final when that was last brought, and the anchors of slots by their digests.
    had: BTreeMap<(u64, Word), u64>,
    last: BTreeMap<u64, (Word, u64, Word)>,
    watched: Watched,
    slots: BTreeMap<Word, (u64, Vec<u8>)>,
    /// What was handed in and is not seen in the ledger yet.
    sent: BTreeSet<[u8; 32]>,
    /// Proofs for markets that were handed in, and how often one was refused.
    shown: BTreeMap<(Root, Feed, u64), u8>,
}

impl<L: Ledger> ChainRelayer<L> {
    pub fn new(cfg: RelayerConfig, pins: Pins, ledger: L) -> Result<Self, String> {
        cfg.check(&pins)?;
        let http = Http { agent: ureq::AgentBuilder::new().timeout(PATIENCE).build(), most: cfg.most_bytes };
        Ok(ChainRelayer {
            cfg,
            pins,
            ledger,
            http,
            rests: BTreeMap::new(),
            known: BTreeSet::new(),
            keys: BTreeMap::new(),
            had: BTreeMap::new(),
            watched: Watched::default(),
            last: BTreeMap::new(),
            slots: BTreeMap::new(),
            sent: BTreeSet::new(),
            shown: BTreeMap::new(),
        })
    }

    /// One look at every chain whose endpoint is not at rest at `now`.
    pub fn tick(&mut self, now: Instant) -> Tick {
        self.tick_with_clock(now, || now)
    }

    fn tick_with_clock(&mut self, now: Instant, clock: impl Fn() -> Instant) -> Tick {
        let mut t = Tick::default();
        let own = Chain::Ledger(self.ledger.here());
        if !self.is_due(&own, now) {
            return t;
        }
        let state = self.ledger.followed().and_then(|f| Ok((f, self.ledger.open()?)));
        let (mut held, open) = match state {
            Ok(x) => x,
            Err(e) => {
                self.came_to(own, clock(), Err(RelayerRefusal::Node(e)), &mut t);
                return t;
            }
        };
        self.came_to(own, clock(), Ok(()), &mut t);
        self.watched = Watched::of(open.iter().map(|o| &o.rule));
        self.shown.retain(|k, _| open.iter().any(|o| o.market == k.0));
        // A rollup after the chain in whose state it is read.
        let (rollups, first): (Vec<_>, Vec<_>) = self.cfg.ethereum.iter().cloned().partition(|s| self.pins.rollup(s.chain_id).is_some());
        for s in first.into_iter().chain(rollups) {
            let chain = Chain::Ethereum(s.chain_id);
            if self.is_due(&chain, now) {
                let r = self.ethereum(&s, &mut held, &open, &mut t);
                self.came_to(chain, clock(), r, &mut t);
            }
        }
        for s in self.cfg.solana.clone() {
            let Ok(genesis) = decode_hex_exact("genesis_hex", &s.genesis_hex) else { continue };
            let chain = Chain::Solana(genesis);
            if self.is_due(&chain, now) {
                let r = self.solana(&genesis, &s.anchors_url, &mut held, &mut t);
                self.came_to(chain, clock(), r, &mut t);
            }
        }
        t
    }

    fn is_due(&self, c: &Chain, now: Instant) -> bool {
        self.rests.get(c).is_none_or(|r| r.until <= now)
    }

    fn came_to(&mut self, c: Chain, now: Instant, r: Got<()>, t: &mut Tick) {
        let Err(why) = r else {
            self.rests.remove(&c);
            return;
        };
        let fails = self.rests.get(&c).map_or(0, |r| r.fails).saturating_add(1);
        let wait = self.cfg.every().saturating_mul(1 << fails.min(16)).min(Duration::from_millis(self.cfg.most_wait_ms));
        self.rests.insert(c, Rest { fails, until: now + wait });
        t.refused.push((c, why));
    }

    /// Hand in `a`, where the ledger as it is `held` would take it, without cloning `Followed`.
    fn bring(&mut self, held: &mut Followed, a: Anchor) -> Got<Value> {
        let prepared = held.prepare(&self.pins, &a).map_err(Unproved)?;
        let mut h = blake3::Hasher::new();
        serde_json::to_writer(&mut h, &a).map_err(|_| Malformed("an action"))?;
        let name = *h.finalize().as_bytes();
        // The node took it, and its state is without it. It is handed in again when the source has rested.
        if self.sent.remove(&name) {
            return Err(RelayerRefusal::Waits);
        }
        self.ledger.hand_in(Act::Follow { of: a }).map_err(RelayerRefusal::Node)?;
        if self.sent.len() >= 1_024 {
            self.sent.clear();
        }
        self.sent.insert(name);
        Ok(held.apply(prepared, &self.watched))
    }

    fn ethereum(&mut self, s: &EthereumSource, held: &mut Followed, open: &[Open], t: &mut Tick) -> Got<()> {
        if !self.known.contains(&s.chain_id) {
            let said = small(&self.http.call(&s.rpc_url, "eth_chainId", json!([]))?, "a chain's id")?;
            if said != s.chain_id {
                return Err(RelayerRefusal::OtherChain { wanted: s.chain_id, said });
            }
            self.known.insert(said);
        }
        let heads = match self.pins.rollup(s.chain_id) {
            Some(r) => self.rollup(r, s, held, t),
            None => self.checkpoints(s, held, t).and_then(|()| self.light(s, held, t)),
        };
        // Markets are served by what the ledger has, whether or not there is something new.
        let runs = self.runs(s, held, t);
        let shows = self.shows(s, held, open, t);
        heads.and(runs).and(shows)
    }

    fn blocks(chain: u64, told: &Value, t: &mut Tick) {
        let n = |k: &str| told[k].as_str().and_then(|s| s.parse().ok());
        if let Some((from, to)) = n("from").zip(n("to")) {
            t.did.push(Did::Blocks { chain, from, to });
        }
    }

    /// A full window may still hold a few old samples below its normal cutoff.
    /// Do not resubmit a checkpoint that would immediately be dropped again.
    fn covered(&self, held: &Followed, id: u64, hash: &Word, n: u64) -> bool {
        let Some(e) = held.ethereum.get(&id) else { return false };
        if let Some(known) = e.blocks.block_hash(n) {
            return known == hash;
        }
        if e.blocks.len() < MOST_BLOCKS {
            return false;
        }
        let asked = self.watched.heights(id);
        let watched = |height| asked.is_some_and(|set| set.contains(&height));
        // Below the entire window prepare refuses the header, even for a newly opened market.
        let needed = watched(n);
        !e.blocks.iter().take_while(|(height, _)| *height < n).any(|(height, _)| needed || !watched(height))
    }

    /// The blocks that the configuration names.
    fn checkpoints(&mut self, s: &EthereumSource, held: &mut Followed, t: &mut Tick) -> Got<()> {
        let id = s.chain_id;
        let pins: Vec<Word> = self.pins.blocks(id).copied().collect();
        for hash in pins {
            if self.had.get(&(id, hash)).is_some_and(|&n| self.covered(held, id, &hash, n)) {
                continue;
            }
            let raw = self.http.header(&s.rpc_url, &hash)?.ok_or(NotThere("block that the configuration names"))?;
            let h = header(&raw, &hash).map_err(|_| Malformed("a header"))?;
            if !self.covered(held, id, &hash, h.number) {
                let told = self.bring(held, Anchor::Ethereum { chain_id: id, under_hex: hex::encode(hash), headers_hex: vec![hex::encode(raw)] })?;
                Self::blocks(id, &told, t);
            }
            self.had.insert((id, hash), h.number);
        }
        Ok(())
    }

    /// The best update of a period, and the keys of the committee that it names for the period after.
    fn update(&mut self, beacon: &str, period: u64) -> Got<Option<Value>> {
        let said = self.http.json(&format!("{beacon}/eth/v1/beacon/light_client/updates?start_period={period}&count=1"))?;
        let Some(u) = said.and_then(|mut v| v.get_mut(0).map(Value::take)).filter(|u| !u.is_null()) else { return Ok(None) };
        let keys = committee(&u["data"]["next_sync_committee"])?;
        if self.keys.len() >= 8 {
            self.keys.clear();
        }
        self.keys.insert(committee_root(&keys), keys);
        Ok(Some(u))
    }

    /// The keys of the committee with the root `root`, which signs in `period`.
    fn keys(&mut self, beacon: &str, root: &Word, period: u64) -> Got<Box<[u8; COMMITTEE]>> {
        if !self.keys.contains_key(root) {
            self.update(beacon, period.checked_sub(1).ok_or(NotThere("committee before the first period"))?)?;
        }
        self.keys.get(root).cloned().ok_or(Unproved(Refused::Step(NoStep::Committee)))
    }

    /// Bring the step that `update` is, with the header of the block that it makes final.
    fn step(&mut self, s: &EthereumSource, beacon: &str, held: &mut Followed, update: &Value, signer: (Word, u64), t: &mut Tick) -> Got<()> {
        let keys = self.keys(beacon, &signer.0, signer.1)?;
        let trust = self.pins.light(s.chain_id).ok_or(NotThere("light client in the configuration"))?;
        let of = step(update, keys, trust)?;
        let before = held.light(&self.pins, s.chain_id).cloned();
        // Nothing more is asked for a step that no node takes.
        if let Some(l) = &before {
            of.check(trust, l).map_err(|e| Unproved(Refused::Step(e)))?;
        }
        let new = before.is_none_or(|l| l.slot < of.finalized.slot());
        let head = if new { self.http.header(&s.rpc_url, &of.finalized.block)? } else { None };
        // A period's best update is there for the committee that it names. The newest is there for its block.
        if new && head.is_none() && of.next.is_none() {
            return Err(NotThere("block that is final"));
        }
        let told = self.bring(held, Anchor::Beacon { chain_id: s.chain_id, step_hex: hex::encode(of.to_bytes()), headers_hex: head.iter().map(hex::encode).collect() })?;
        t.did.push(Did::Step { chain: s.chain_id, slot: held.light(&self.pins, s.chain_id).map_or(0, |l| l.slot) });
        Self::blocks(s.chain_id, &told, t);
        Ok(())
    }

    /// The light client, from where the ledger is to the newest finality.
    fn light(&mut self, s: &EthereumSource, held: &mut Followed, t: &mut Tick) -> Got<()> {
        let Some(beacon) = s.beacon_url.as_ref().map(|u| u.trim_end_matches('/').to_string()) else { return Ok(()) };
        for _ in 0..MOST_STEPS {
            let Some(l) = held.light(&self.pins, s.chain_id).cloned() else { return Ok(()) };
            let period = l.period();
            if l.next.is_none()
                && let Some(u) = self.update(&beacon, period)?
            {
                match self.step(s, &beacon, held, &u, (l.committee, period), t) {
                    Ok(()) => continue,
                    // At the beginning of a period nothing in it is final yet.
                    Err(Unproved(Refused::Step(NoStep::SLOTS))) => {}
                    // What is wrong with this one is no reason to leave out the newest.
                    Err(e @ Unproved(_)) => t.refused.push((Chain::Ethereum(s.chain_id), e)),
                    Err(e) => return Err(e),
                }
            }
            let newest = self.http.json(&format!("{beacon}/eth/v1/beacon/light_client/finality_update"))?.ok_or(NotThere("finality update"))?;
            let slot = tens(&newest["data"]["finalized_header"]["beacon"]["slot"], "a finality update")?;
            if slot <= l.slot {
                return Ok(());
            }
            let signed = signed_at(&newest)? / PERIOD;
            if signed == period {
                return self.step(s, &beacon, held, &newest, (l.committee, period), t);
            }
            let next = l.next.ok_or(NotThere("update that names the next committee"))?;
            if signed == period + 1 {
                // Signed in the new period, and final in the old one: two epochs on both are in the new.
                return if slot / PERIOD == period { Ok(()) } else { self.step(s, &beacon, held, &newest, (next, period + 1), t) };
            }
            let between = self.update(&beacon, period + 1)?.ok_or(NotThere("update of the period after"))?;
            self.step(s, &beacon, held, &between, (next, period + 1), t)?;
        }
        Ok(())
    }

    /// What the contract of `r` holds for final in the last state that the ledger has of the chain it settles to.
    fn rollup(&mut self, r: &'static Rollup, s: &EthereumSource, held: &mut Followed, t: &mut Tick) -> Got<()> {
        // Nothing of that chain is followed yet.
        let Some((at, state)) = held.highest(r.parent).map(|(n, s)| (n, *s)) else { return Ok(()) };
        let l1 = self.cfg.source(r.parent).ok_or(NotThere("source for the chain that it settles to"))?.rpc_url.clone();
        let (contract, logic, place) = match &r.settlement {
            Settlement::OpStack { registry, logic, anchor, .. } => (registry, logic, anchor),
            Settlement::Orbit { rollup, logic, confirmed } => (rollup, logic, confirmed),
        };
        let slots: Vec<Word> = logic.iter().map(|w| w.0).chain([*place]).collect();
        let (account, mut paths) = self.http.proof(&l1, contract, &slots, at)?;
        let last = paths.pop().ok_or(Malformed("a proof of an account"))?;
        let word = storage_word(&state, contract, place, &account, &last).map_err(|e| Unproved(Refused::Rollup(e.into())))?;
        if self.last.get(&r.chain).is_some_and(|(previous, n, hash)| {
            *previous == word && held.ethereum.get(&r.chain).is_some_and(|e| e.blocks.block_hash(*n) == Some(hash))
        }) {
            return Ok(());
        }
        let proof = match r.settlement {
            Settlement::OpStack { config, .. } => Settled::OpStack(self.op_stack(&l1, &s.rpc_url, at, contract, &config, account, paths, last, &word)?),
            Settlement::Orbit { .. } => Settled::Orbit(self.orbit(&l1, &s.rpc_url, contract, at, account, paths, last, &word)?),
        };
        let hash = match &proof {
            Settled::OpStack(p) => p.block_hash,
            Settled::Orbit(p) => p.block_hash,
        };
        let number = match self.bring(held, Anchor::Rollup { chain_id: r.chain, at, proof: RollupProof::of(&proof), headers_hex: vec![] }) {
            Ok(told) => {
                Self::blocks(r.chain, &told, t);
                told["from"].as_str().and_then(|n| n.parse::<u64>().ok()).ok_or(Malformed("the anchored block number"))?
            }
            Err(Unproved(Refused::Again { number, .. })) => number,
            Err(e) => return Err(e),
        };
        self.last.insert(r.chain, (word, number, hash));
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn op_stack(&self, l1: &str, l2: &str, at: u64, registry: &[u8; 20], config: &OpStackConfig, account: Vec<Vec<u8>>, logic: Vec<Vec<Vec<u8>>>, anchor: Vec<Vec<u8>>, word: &Word) -> Got<OpStackAnchorProof> {
        const WHAT: &str = "the code of an anchor game";
        let game: [u8; 20] = word[12..].try_into().map_err(|_| Malformed(WHAT))?;
        let code = unhex(&self.http.call(l1, "eth_getCode", json!([hex0(&game), format!("{at:#x}")]))?, WHAT)?;
        // Its arguments: who made it, its claim, the last block of Ethereum before it, and the number of the block that the claim is of.
        let number = code.get(CLONE + 20 + 64..CLONE + 20 + 96).filter(|w| w[..24] == [0; 24]).ok_or(Malformed(WHAT))?;
        let number = number[24..].iter().fold(0u64, |n, b| n << 8 | u64::from(*b));
        let block = self.http.block(l2, "eth_getBlockByNumber", format!("{number:#x}"))?.ok_or(NotThere("block that the game claims"))?;
        let (header, block_hash) = header_of(&block)?;
        let (_, mut validity) = self.http.proof(l1, registry, &OpStackConfig::registry_slots(*word), at)?;
        let (game, created) = self.http.proof(l1, &game, &[[0; 32]], at)?;
        validity.extend(created);
        for (address, slots) in [(&config.system, &OpStackConfig::system_slots()[..]), (&config.superchain, &config.superchain_slots()[..])] {
            let (account, paths) = self.http.proof(l1, address, slots, at)?;
            validity.push(account);
            validity.extend(paths);
        }
        let parent = self.http.block(l1, "eth_getBlockByNumber", format!("{at:#x}"))?.ok_or(NotThere("parent of an anchor"))?;
        Ok(OpStackAnchorProof {
            account,
            logic,
            anchor,
            game,
            validity: validity.try_into().map_err(|_| Malformed("anchor validity paths"))?,
            parent_header: header_of(&parent)?.0,
            code,
            state_root: bytes(&block["stateRoot"], "a block")?,
            // A header of the chain has the root of that contract's storage in the place of the withdrawals.
            message_passer_root: bytes(&block["withdrawalsRoot"], "a block")?,
            block_hash,
            header,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn orbit(&self, l1: &str, l2: &str, rollup: &[u8; 20], at: u64, account: Vec<Vec<u8>>, logic: Vec<Vec<Vec<u8>>>, confirmed: Vec<Vec<u8>>, word: &Word) -> Got<ArbitrumOrbitConfirmProof> {
        const WHAT: &str = "the record of an assertion";
        let asks = [&HostKeccak256.keccak256(b"getAssertionCreationBlockForLogLookup(bytes32)")[..4], word].concat();
        let made = self.http.call(l1, "eth_call", json!([{ "to": hex0(rollup), "data": hex0(&asks) }, format!("{at:#x}")]))?;
        let made = format!("{:#x}", small(&made, WHAT)?);
        let logs = self.http.call(l1, "eth_getLogs", json!([{ "address": hex0(rollup), "fromBlock": made, "toBlock": made, "topics": [null, hex0(word)] }]))?;
        // `AssertionCreated`: what was asserted before, the state then, the state after, and the inbox. Its topics are the event, the assertion and the one before.
        let (log, data) = logs
            .as_array()
            .into_iter()
            .flatten()
            .find_map(|l| unhex(&l["data"], WHAT).ok().filter(|d| d.len() >= 20 * 32).map(|d| (l, d)))
            .ok_or(NotThere("record of the assertion"))?;
        let w = |i: usize| -> Word { data.as_chunks::<32>().0[i] };
        let int = |i: usize| if w(i)[..24] == [0; 24] { Ok(w(i)[24..].iter().fold(0u64, |n, b| n << 8 | u64::from(*b))) } else { Err(Malformed(WHAT)) };
        let block_hash = w(13);
        Ok(ArbitrumOrbitConfirmProof {
            account,
            logic,
            confirmed,
            parent_assertion: bytes(&log["topics"][2], WHAT)?,
            block_hash,
            send_root: w(14),
            inbox_position: int(15)?,
            position_in_message: int(16)?,
            end_history_root: w(18),
            inbox_acc: w(19),
            header: self.http.header(l2, &block_hash)?.ok_or(NotThere("block that is asserted"))?,
        })
    }

    /// Headers from the blocks that the ledger has down to those that markets ask.
    fn runs(&mut self, s: &EthereumSource, held: &mut Followed, t: &mut Tick) -> Got<()> {
        let id = s.chain_id;
        let max_batch = MOST_HEADERS.min(MOST_BLOCKS / 2) as u64;
        for _ in 0..MOST_RUNS {
            let Some(e) = held.ethereum.get(&id) else { return Ok(()) };
            let Some(asked) = self.watched.heights(id) else { return Ok(()) };
            // Rebuild both ordered indexes after each successful bring.
            let mut below: Vec<_> = e.below.iter().map(|(hash, n)| (*n, *hash)).collect();
            below.sort_unstable();
            let heights: Vec<_> = e.blocks.iter().map(|(n, _)| n).collect();
            let way = |at: &u64| {
                let i = below.partition_point(|(n, _)| n < at);
                let &(top, under) = below.get(i)?;
                let count = top.checked_sub(*at)?.checked_add(1)?;
                let above = heights.len() - heights.partition_point(|n| n <= at);
                (count <= MOST_BLOCKS.saturating_sub(above) as u64).then_some((under, top, count))
            };
            let next = asked.iter().filter(|n| e.blocks.state_root(**n).is_none()).filter_map(way).min_by_key(|w| w.2);
            let Some((under, top, count)) = next else { return Ok(()) };
            let raw = self.http.headers(&s.rpc_url, top, count.min(max_batch))?;
            let told = self.bring(held, Anchor::Ethereum { chain_id: id, under_hex: hex::encode(under), headers_hex: raw.iter().map(hex::encode).collect() })?;
            Self::blocks(id, &told, t);
        }
        Ok(())
    }

    /// The words that markets read, at the blocks that the ledger has.
    fn shows(&mut self, s: &EthereumSource, held: &Followed, open: &[Open], t: &mut Tick) -> Got<()> {
        let Some(e) = held.ethereum.get(&s.chain_id) else { return Ok(()) };
        let mut left = MOST_SHOWS;
        for o in open {
            for p in o.rule.paths() {
                let Feed::Evm { chain, account, slot } = &p.feed else { continue };
                for time in p.window.times().filter(|n| *chain == s.chain_id && e.blocks.state_root(*n).is_some()) {
                    let name = (o.market, p.feed.clone(), time);
                    if left == 0 {
                        return Ok(());
                    }
                    if self.shown.get(&name).is_some_and(|n| *n >= TRIES) {
                        continue;
                    }
                    left -= 1;
                    let (account, mut storage) = self.http.proof(&s.rpc_url, account, &[*slot], time)?;
                    let shown = Shown::Evm { feed: p.feed.clone(), time, account, storage: storage.pop().unwrap_or_default() };
                    held.shows(&o.rule, &self.ledger.here(), &shown).map_err(Unproved)?;
                    let mut b = vec![];
                    shown.write(&mut b);
                    match self.ledger.hand_in(Act::Show { market: o.market, shown_hex: hex::encode(b) }) {
                        Ok(()) => {
                            self.shown.insert(name, TRIES);
                            t.did.push(Did::Showed { market: o.market, chain: s.chain_id, time });
                        }
                        // Somebody else may have shown it.
                        Err(why) => {
                            *self.shown.entry(name).or_default() += 1;
                            return Err(RelayerRefusal::Node(why));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// The slots that the configuration names, each after the one before.
    fn solana(&mut self, genesis: &[u8; 32], url: &str, held: &mut Followed, t: &mut Tick) -> Got<()> {
        let have: BTreeSet<Word> = held.solana.get(genesis).into_iter().flat_map(|s| s.iter()).map(|a| anchor_digest(&a.to_bytes())).collect();
        let new: Vec<Word> = self.pins.slots(genesis).filter(|d| !have.contains(*d)).copied().collect();
        for d in new.iter().filter(|d| !self.slots.contains_key(*d)).take(MOST_SLOTS).copied().collect::<Vec<_>>() {
            let b = self.http.get(&format!("{}/{}", url.trim_end_matches('/'), hex::encode(d)))?.ok_or(NotThere("slot that the configuration names"))?;
            let named = anchor_digest(&b);
            if named != d {
                return Err(Unproved(Refused::NotFinal { chain: Chain::Solana(*genesis), named }));
            }
            let a = Some(&b).filter(|b| b.len() <= MOST_ANCHOR).and_then(|b| LightClientSlotAnchor::from_bytes(b).ok()).ok_or(Malformed("the anchor of a slot"))?;
            self.slots.insert(d, (a.slot, b));
        }
        // The first that is brought decides which can be brought after it, so all are there before.
        let mut all: Vec<(u64, Word)> = new.iter().filter_map(|d| self.slots.get(d).map(|s| (s.0, *d))).collect();
        if all.len() < new.len() && have.is_empty() {
            return Ok(());
        }
        all.sort_unstable();
        for (slot, d) in all.into_iter().take(MOST_SLOTS) {
            let Some((_, b)) = self.slots.get(&d) else { continue };
            let a = Anchor::Solana { genesis_hex: hex::encode(genesis), anchor_hex: hex::encode(b) };
            self.bring(held, a)?;
            self.slots.remove(&d);
            t.did.push(Did::Slot { genesis: *genesis, slot });
        }
        Ok(())
    }
}

/// The slots that `<url>/slots.anchors` has, for a network that is to name them ([`crate::chains::SolanaConfig::of`]). They are the word of whoever has that address.
pub fn anchors(url: &str) -> Result<Slots, String> {
    let why = |e: String| format!("the anchors of Solana's slots: {e}");
    let b = Http::new(MOST_ANCHORS).get(&format!("{}/slots.anchors", url.trim_end_matches('/'))).map_err(|e| why(e.to_string()))?;
    let b = b.ok_or_else(|| why("no slots.anchors there".into()))?;
    let mut rest = &b[..];
    Slots::read(&mut rest).filter(|s| rest.is_empty() && s.span().is_some()).ok_or_else(|| why("not the anchors of slots in a row".into()))
}

/// Look again and again until `stops` says so, in a thread of its own. What goes wrong is printed, and the node goes on without it.
pub fn stand(cfg: RelayerConfig, manifest: &NetworkManifest, at: At, stops: impl Fn() -> bool + Send + 'static) -> Result<(), String> {
    let chains = &manifest.genesis_markets.as_ref().ok_or("relayer: a network without markets follows no chain")?.chains;
    let every = cfg.every();
    let mut r = ChainRelayer::new(cfg, Pins::of(chains)?, Node(Desk::new(&at)?))?;
    let run = move || {
        while !stops() {
            let t = r.tick_with_clock(Instant::now(), Instant::now);
            t.did.iter().for_each(|d| eprintln!("[relayer] {d:?}"));
            t.refused.iter().for_each(|(c, why)| eprintln!("[relayer] {c:?}: {why}"));
            let from = Instant::now();
            while from.elapsed() < every && !stops() {
                std::thread::sleep(Duration::from_millis(100));
            }
        }
    };
    std::thread::Builder::new().name("ssq-relayer".into()).spawn(run).map(drop).map_err(|e| format!("relayer: {e}"))
}

#[cfg(all(test, feature = "litesvm-backend"))]
#[path = "chain_relayer_tests.rs"]
mod tests;
