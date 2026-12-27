// SPDX-License-Identifier: AGPL-3.0-or-later
//! With SSQ_COMPACT_ROUTE, three paid DRGHOR03 hops with dual-MAC replies (see compact).
//! Legacy requests of wallets through two relays, so that the node does not learn a wallet's address and the relays do not learn what it asks.
//!
//! ```text
//! wallet ──▶ gateway ──▶ ingress relay ──▶ egress relay ──▶ node's onion listener
//!            (local)     sees the wallet    sees the node    sees the egress relay
//! ```
//!
//! The path is a [`dregg_onion::blind_stream`], one stream a request. Inside it a request is sealed to the node's own key, and the
//! answer under a key of that request, so the egress relay carries both without reading or changing them. Lengths are filled up to one of
//! a few sizes ([`filled`]). The first request size holds a proved trade of notes, a sealed envelope and a lookup. A relay sees the size class.
//! The ingress relay sees when the wallet connects and how long the node takes. A trade waits for certification. A lookup can return at once.
//! Who watches both relays can match streams by their times.
//!
//! **Whose relays.** A network says in its manifest which two there are ([`RelayPath`]), and each is vouched for by the key of another seat of the committee, neither of them the
//! operator's ([`OnionRoute::of`]). So one seat alone has both ends only if it holds another's key. That two seats are two people is as true as it is of the committee.
//!
//! **Solana.** The gateway takes the wallet's calls of Solana's RPC too (`POST /solana`), and the node makes them ([`crate::l1_snapshot`]): so the RPC's operator sees the node and
//! not the wallet. The gateway says that it is one at `GET /relays`, by which a wallet knows to ask nobody else.
//!
//! A request is `MAGIC || capsule || length (u32) || sealed`, its answer `length (u32) || sealed`. The node takes a request once: it
//! carries the wallet's clock, and the node remembers the capsules of the time it accepts. Its key is long-term: who gets it later
//! can read the requests that an egress relay recorded.
//!
//! The gateway ([`run_gateway`]) speaks the node's own HTTP on this machine, so a wallet uses it by its address alone. `/peer` and
//! `/ws` are not served this way.

use std::collections::HashMap;
use std::convert::Infallible;
use std::io::Read as _;
use std::path::Path;
use std::sync::{Arc, Mutex};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use bytes::Bytes;
use dregg_onion::blind_stream::{
    BlindEgressRelay, BlindIngressRelay, BlindRelayHandle, BlindRelayPolicy, BlindRoute, BlindStreamClient, BlindStreamConfig, decode_public_key,
    encode_public_key,
};
use dregg_onion::hornet::{
    SETUP_CAPSULE_LEN, WORKER_E2E_OVERHEAD, WorkerKeypair, WorkerPublicKey, WorkerSessionCapsule, decapsulate_worker_session_key,
    encapsulate_worker_session_key, open_worker_payload, seal_worker_payload,
};
use http_body_util::{BodyExt as _, Limited};
use ed25519_dalek::{Signature, Signer as _, SigningKey, VerifyingKey};
use hyper::body::Incoming;
use hyper::service::service_fn;
use hyper::{Method, Request, StatusCode};
use hyper_util::rt::{TokioIo, TokioTimer};
use panzk_zkvm::solana_squared::operator::roster_root;
use serde::{Deserialize, Serialize};
use tokio::io::{AsyncReadExt as _, AsyncWriteExt as _};
use tokio::net::{TcpListener, TcpStream};
use tokio::sync::{Semaphore, watch};

use crate::config::NetworkManifest;
use crate::net::{ANSWER_TIMEOUT, MAX_BODY, Server, refuse, reply, set};

#[path = "onion_compact.rs"]
pub(crate) mod compact;

#[path = "onion_discovery.rs"]
pub mod discovery;

#[path = "onion_slots.rs"]
mod slots;

const MAGIC: &[u8; 8] = b"SSQONIO1";
/// Which side a sealed text is of, in the place of [`seal_worker_payload`]'s tick.
const ASKED: u64 = 0;
const ANSWERED: u64 = 1;
/// A lookup, a send, a shielded exit, a renewal and a packed private swap
/// (with L1 spend and admission proofs) use the same 1 MiB first bucket on
/// both Everyday80 and Standard128. Both relay routes use this request codec.
const LEAST_REQUEST: usize = 1 << 20;
const LEAST_ANSWER: usize = 512 << 10;
/// Each size has this many times the one before.
const STEP: usize = 4;
/// What a text has beside its body: a path of at most 64 KiB, and lengths.
const BESIDE: usize = 128 << 10;
/// The largest answer: the ledger's state and proofs of it, in hex.
const MAX_ANSWER: usize = 64 << 20;
/// How far a wallet's clock may be from the node's.
const CLOCK_SKEW: u64 = 120;
/// Requests remembered at once. While so many are fresh, others are refused.
const MAX_SEEN: usize = 1 << 16;
const MAX_STREAMS: usize = 256;
const READ_TIMEOUT: Duration = Duration::from_secs(60);
/// What goes behind the handshake's first message without waiting for its answer.
const EARLY: usize = 256 << 10;

fn now() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs())
}

/// The size that a text of `len` bytes is filled up to: `least`, [`STEP`] times that, and so on, and `most` at last.
fn filled(len: usize, least: usize, most: usize) -> usize {
    std::iter::successors(Some(least), |s| s.checked_mul(STEP)).find(|s| *s >= len).map_or(most, |s| s.min(most)).max(len)
}

/// `head || length (u32) || body`, and zeros up to the size for bodies of at most `most` bytes.
fn padded(mut head: Vec<u8>, body: &[u8], least: usize, most: usize) -> Vec<u8> {
    let len = filled(head.len() + 4 + body.len(), least, most + BESIDE);
    head.reserve_exact(len - head.len());
    head.extend_from_slice(&(body.len() as u32).to_le_bytes());
    head.extend_from_slice(body);
    head.resize(len, 0);
    head
}

/// The largest sealed text with a body of `most` bytes.
fn most_sealed(most: usize) -> usize {
    most + BESIDE + WORKER_E2E_OVERHEAD
}

/// Reads what [`padded`] wrote.
struct Fields<'a>(&'a [u8]);

impl<'a> Fields<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let (a, rest) = self.0.split_at_checked(n)?;
        self.0 = rest;
        Some(a)
    }

    fn array<const N: usize>(&mut self) -> Option<[u8; N]> {
        self.take(N)?.try_into().ok()
    }

    fn body(&mut self) -> Option<&'a [u8]> {
        let n = u32::from_le_bytes(self.array()?) as usize;
        self.take(n)
    }
}

/// Inside the sealed request only, POST kind 2 carries the long single-case hex
/// strings of a swap as bytes. Each record has a u32 byte count, with bit 31 set
/// for binary and bit 30 for uppercase. Literal gaps keep the exact HTTP body, including whitespace.
/// Only one record can refer to the public epoch key. All other records
/// expand by at most two. The original HTTP body limit applies after expansion.
const HEX_RUN: u32 = 1 << 31;
const UPPER: u32 = 1 << 30;
// Zero is never a literal length. Follow it with the hash of the exact hex text.
const EPOCH_KEY: u32 = 0;

fn swap_path(target: &str) -> bool {
    matches!(target.split('?').next(), Some("/swap" | "/swap/keeper"))
}

fn pack_swap(body: &[u8]) -> Option<Vec<u8>> {
    fn literal(out: &mut Vec<u8>, part: &[u8]) {
        if !part.is_empty() {
            out.extend_from_slice(&(part.len() as u32).to_le_bytes());
            out.extend_from_slice(part);
        }
    }
    // The browser also journals the key used to encrypt the order. Reference
    // only that top-level field, never a lookalike in the spend or a memo.
    #[derive(Deserialize)]
    struct Hint<'a> {
        #[serde(rename = "epochKey", alias = "epoch_key")]
        key: &'a str,
    }
    let key = serde_json::from_slice::<Hint<'_>>(body).ok().map(|h| h.key.as_bytes());
    let mut out = Vec::new();
    let (mut first, mut at) = (0, 0);
    for part in body.split(|&b| b == b'"') {
        if part.starts_with(b"464c4f574b455931") && key.is_some_and(|k| std::ptr::eq(k, part)) {
            literal(&mut out, &body[first..at]);
            out.extend_from_slice(&EPOCH_KEY.to_le_bytes());
            out.extend_from_slice(blake3::hash(part).as_bytes());
            first = at + part.len();
        } else if part.len() >= 128 && part.len() % 2 == 0 && part.iter().all(u8::is_ascii_hexdigit) {
            let upper = part.iter().any(u8::is_ascii_uppercase);
            if upper && part.iter().any(u8::is_ascii_lowercase) {
                at += part.len() + 1;
                continue;
            }
            literal(&mut out, &body[first..at]);
            let n = part.len() / 2;
            let flags = if upper { HEX_RUN | UPPER } else { HEX_RUN };
            out.extend_from_slice(&(flags | n as u32).to_le_bytes());
            let start = out.len();
            out.resize(start + n, 0);
            hex::decode_to_slice(part, &mut out[start..]).ok()?;
            first = at + part.len();
        }
        at += part.len() + 1;
    }
    if first == 0 { return None; }
    literal(&mut out, &body[first..]);
    (out.len() < body.len()).then_some(out)
}

fn unpack_swap(encoded: &[u8], mut epoch: Option<&str>) -> Option<Vec<u8>> {
    let mut r = Fields(encoded);
    let mut body = Vec::new();
    while !r.0.is_empty() {
        let tag = u32::from_le_bytes(r.array()?);
        if tag == EPOCH_KEY {
            let key = epoch.take()?.as_bytes();
            if key.len() > MAX_BODY - body.len() || &r.array::<32>()? != blake3::hash(key).as_bytes() {
                return None;
            }
            body.extend_from_slice(key);
            continue;
        }
        let part = r.take((tag & !(HEX_RUN | UPPER)) as usize)?;
        if tag & (HEX_RUN | UPPER) == UPPER { return None; }
        let binary = tag & HEX_RUN != 0;
        let size = part.len().checked_mul(if binary { 2 } else { 1 })?;
        if size == 0 || size > MAX_BODY - body.len() { return None; }
        if binary {
            let start = body.len();
            body.resize(start + size, 0);
            hex::encode_to_slice(part, &mut body[start..]).ok()?;
            if tag & UPPER != 0 { body[start..].make_ascii_uppercase(); }
        } else {
            body.extend_from_slice(part);
        }
    }
    Some(body)
}

/// One request of a wallet: `GET` without a body, `POST` with one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OnionRequest {
    pub post: bool,
    /// The path and query, as in a URL.
    pub target: String,
    pub body: Vec<u8>,
}

impl OnionRequest {
    fn encode(&self, unix_s: u64, least: usize) -> Result<Vec<u8>, String> {
        let len = u16::try_from(self.target.len()).map_err(|_| "a path that is too long".to_string())?;
        if self.body.len() > MAX_BODY {
            return Err(format!("a body of more than {} MiB", MAX_BODY >> 20));
        }
        let mut head = unix_s.to_le_bytes().to_vec();
        let packed = if self.post && swap_path(&self.target) && self.body.len() + 15 + self.target.len() > least {
            pack_swap(&self.body)
        } else { None };
        head.push(if packed.is_some() { 2 } else { u8::from(self.post) });
        head.extend_from_slice(&len.to_le_bytes());
        head.extend_from_slice(self.target.as_bytes());
        Ok(padded(head, packed.as_deref().unwrap_or(&self.body), least, MAX_BODY))
    }

    fn decode(plain: &[u8], epoch: Option<&str>) -> Option<(u64, Self)> {
        let mut r = Fields(plain);
        let unix_s = u64::from_le_bytes(r.array()?);
        let [kind] = r.array()?;
        let len = u16::from_le_bytes(r.array()?) as usize;
        let target = std::str::from_utf8(r.take(len)?).ok()?.to_string();
        let data = r.body()?;
        if data.len() > MAX_BODY || r.0.iter().any(|&x| x != 0) { return None; }
        let (post, body) = match kind {
            0 | 1 => (kind == 1, data.to_vec()),
            2 if swap_path(&target) => (true, unpack_swap(data, epoch)?),
            _ => return None,
        };
        Some((unix_s, OnionRequest { post, target, body }))
    }
}

// --- Keys ---

/// The node's key of the seed in `path` ([`crate::config::load_secret_32`]).
pub fn load_key(path: &Path) -> Result<WorkerKeypair, String> {
    Ok(WorkerKeypair::from_seed(&crate::config::load_secret_32(path)?))
}

pub fn public_hex(k: &WorkerPublicKey) -> String {
    hex::encode(encode_public_key(k))
}

/// The key that [`public_hex`] wrote; `name` is what an error calls it.
fn public_key(name: &str, s: &str) -> Result<WorkerPublicKey, String> {
    let bytes = hex::decode(s.trim()).map_err(|e| format!("{name}: {e}"))?;
    decode_public_key(&bytes).map_err(|e| format!("{name}: {e}"))
}

// --- Whose they are ---

/// One of the two relays that a network names, and which seat of its committee vouches for it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Relay {
    /// Of [`crate::config::NetworkManifest::members`].
    pub seat: u32,
    /// `<host>:<port>` as the hop before resolves it. Nobody signs it: at a wrong address there is nobody with the key, and then nothing arrives.
    pub addr: String,
    pub key_hex: String,
    /// The seat's Ed25519 key over [`statement`].
    pub signature_hex: String,
}

/// Where the node takes what the second relay brings. The operator vouches for its key.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Door {
    pub addr: String,
    pub key_hex: String,
    pub signature_hex: String,
}

/// The way by which wallets reach a network's node without showing it their address.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RelayPath {
    pub first: Relay,
    pub second: Relay,
    pub door: Door,
}

impl RelayPath {
    /// Whether some of it is where only its own machine reaches.
    pub fn is_local(&self) -> bool {
        [&self.first.addr, &self.second.addr, &self.door.addr].iter().any(|a| host(a).1)
    }
}

/// A key's place on the way.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place {
    First = 0,
    Second = 1,
    Door = 2,
}

/// What is signed for the key at `place` of the way into the ledger of `vault`.
fn statement(vault: &[u8; 32], place: Place, key: &WorkerPublicKey) -> Vec<u8> {
    [b"SSQRELY1".as_slice(), vault, &[place as u8], &encode_public_key(key)].concat()
}

/// The signature of `by`, in hex, for the key at `place`.
pub fn vouch(by: &SigningKey, vault: &[u8; 32], place: Place, key: &WorkerPublicKey) -> String {
    hex::encode(by.sign(&statement(vault, place, key)).to_bytes())
}

fn vouched(name: &str, by: &[u8; 32], vault: &[u8; 32], place: Place, key_hex: &str, signature_hex: &str) -> Result<(), String> {
    let (key, signature) = (public_key(name, key_hex)?, crate::config::decode_hex_exact::<64>(name, signature_hex)?);
    let by = VerifyingKey::from_bytes(by).map_err(|_| format!("{name}: the key that vouches for it is none"))?;
    by.verify_strict(&statement(vault, place, &key), &Signature::from_bytes(&signature)).map_err(|_| format!("{name}: it is not vouched for by whom the manifest says"))
}

/// The host of `<host>:<port>`, and whether it is this machine.
fn host(addr: &str) -> (&str, bool) {
    let h = addr.rsplit_once(':').map_or(addr, |(h, _)| h).trim_matches(['[', ']']);
    (h, h == "localhost" || h.parse::<std::net::IpAddr>().is_ok_and(|ip| ip.is_loopback()))
}

// --- A relay ---

/// One of the two relays, on `listener` until the handle is dropped. It passes streams on to the addresses in `next` and to no other.
/// With keys in `ingress` it is the second relay, which takes streams from the first relays of those keys alone; without, the first.
pub fn spawn_relay(key: WorkerKeypair, listener: std::net::TcpListener, next: Vec<String>, ingress: &[String]) -> Result<BlindRelayHandle, String> {
    if next.is_empty() {
        return Err("a relay that may pass nothing on: name the next hop".into());
    }
    let policy = BlindRelayPolicy::only(next);
    if ingress.is_empty() {
        BlindIngressRelay::new(key, policy).spawn(listener)
    } else {
        let from = ingress.iter().map(|k| public_key("a first relay's key", k)).collect::<Result<Vec<_>, _>>()?;
        from.into_iter().fold(BlindEgressRelay::new(key, policy), BlindEgressRelay::with_ingress).spawn(listener)
    }
    .map_err(|e| format!("the relay: {e}"))
}

// --- The wallet's side ---

/// How a wallet reaches a node, as a TOML file. The addresses are as the hop before each resolves them; the keys are what
/// `solana-squared onion-key` prints for each of the three, and have to come from somebody the wallet trusts for them.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OnionRoute {
    pub ingress_addr: String,
    pub ingress_key_hex: String,
    pub egress_addr: String,
    pub egress_key_hex: String,
    pub node_addr: String,
    pub node_key_hex: String,
}

impl OnionRoute {
    pub fn load(path: &Path) -> Result<Self, String> {
        let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        toml::from_str(&text).map_err(|e| format!("{}: {e}", path.display()))
    }

    /// The way that the manifest `m` names, if nobody has both ends of it: its relays are vouched for by two seats, neither of them the operator, who has the node; and they are on two
    /// machines, unless all of it is on this one.
    pub fn of(m: &NetworkManifest) -> Result<Self, String> {
        let p = m.relays.as_ref().ok_or("this network names no relays")?;
        let (vault, seats, operator) = (m.vault_address()?, m.member_pubkeys()?, m.operator_pubkey()?);
        if roster_root(&seats, &m.stakes()) != m.handoff()?.members_root {
            return Err("the manifest's members are not the committee that its entry names".into());
        }
        let seat = |r: &Relay| seats.get(r.seat as usize).ok_or_else(|| format!("no seat {}", r.seat));
        let (first, second) = (seat(&p.first)?, seat(&p.second)?);
        if first == second || *first == operator || *second == operator {
            return Err("one key vouches for both ends of the way through the relays: whoever has it sees who asks and what node is asked".into());
        }
        vouched("the first relay", first, &vault, Place::First, &p.first.key_hex, &p.first.signature_hex)?;
        vouched("the second relay", second, &vault, Place::Second, &p.second.key_hex, &p.second.signature_hex)?;
        vouched("the node", &operator, &vault, Place::Door, &p.door.key_hex, &p.door.signature_hex)?;
        let hosts = [host(&p.first.addr), host(&p.second.addr), host(&p.door.addr)];
        if !hosts.iter().all(|h| h.1) && (hosts[0].0 == hosts[1].0 || hosts[1].0 == hosts[2].0 || hosts[0].0 == hosts[2].0) {
            return Err("two of the relays and the node are on one machine, which sees who asks and what node is asked".into());
        }
        Ok(OnionRoute {
            ingress_addr: p.first.addr.clone(),
            ingress_key_hex: p.first.key_hex.clone(),
            egress_addr: p.second.addr.clone(),
            egress_key_hex: p.second.key_hex.clone(),
            node_addr: p.door.addr.clone(),
            node_key_hex: p.door.key_hex.clone(),
        })
    }
}

/// Asks a node through its relays, a new stream for each request.
pub struct OnionClient {
    // Fixed by the network before the first request, never by the order.
    request_min: usize,
    compact: Option<compact::Route>,
    sync_mirrors: Vec<String>,
    route: OnionRoute,
    anchor: Option<dsig_solana_wire::bridge_vault::Handoff>,
    slots: Option<slots::Pins>,
    ingress: WorkerPublicKey,
    egress: WorkerPublicKey,
    node: WorkerPublicKey,
}

fn env_sync_mirrors() -> Vec<String> {
    std::env::var("SSQ_SYNC_MIRRORS")
        .ok()
        .map(|raw| raw.split(',').map(|s| s.trim().to_string()).filter(|s| !s.is_empty()).collect())
        .unwrap_or_default()
}

impl OnionClient {
    pub fn new(route: OnionRoute) -> Result<Self, String> {
        let ingress = public_key("ingress_key_hex", &route.ingress_key_hex)?;
        let egress = public_key("egress_key_hex", &route.egress_key_hex)?;
        let node = public_key("node_key_hex", &route.node_key_hex)?;
        let keys = [&ingress, &egress, &node].map(encode_public_key);
        if keys[0] == keys[1] || keys[0] == keys[2] || keys[1] == keys[2] {
            return Err("the relays and node need three different keys".into());
        }
        let compact = compact::Route::load()?;
        let sync_mirrors = compact
            .as_ref()
            .filter(|r| !r.sync_mirrors.is_empty())
            .map(|r| r.sync_mirrors.clone())
            .unwrap_or_else(env_sync_mirrors);
        Ok(OnionClient { request_min: LEAST_REQUEST, compact, sync_mirrors, ingress, egress, node, route, anchor: None, slots: None })
    }

    /// Pin local independent mirror gateway URLs onto this onion gateway (2-hop or 3-hop).
    pub fn with_sync_mirrors(mut self, mirrors: Vec<String>) -> Self {
        if !mirrors.is_empty() {
            self.sync_mirrors = mirrors;
        }
        self
    }

    /// With a network file, the CLI gateway checks the read quorum locally too.
    pub fn for_network(m: &NetworkManifest) -> Result<Self, String> {
        Self::with_verified_slots(m, None)
    }

    /// Supply a local export from a trusted SlotReceipt receiver for a second
    /// check of all live accounts at the receiver's tip.
    pub fn with_verified_slots(m: &NetworkManifest, file: Option<&Path>) -> Result<Self, String> {
        let mut client = Self::new(OnionRoute::of(m)?)?;
        if let Some(path) = file {
            client.slots = Some(slots::Pins::open(path, m.program_id()?)?);
        }
        let anchor = m.handoff()?;
        if anchor.instance != m.vault_address()? { return Err("committee for another vault".into()) }
        client.anchor = Some(anchor);
        Ok(client)
    }

    /// Ask, and wait for the status and body of the answer. After an error the request may still have been carried out. Blocks.
    pub fn call(&self, req: &OnionRequest) -> Result<(u16, Vec<u8>), String> {
        let (status, body) = match &self.compact {
            Some(route) => route.call(self, req)?,
            None => self.stream(req)?,
        };
        if status == 200 && !req.post && req.target.split('?').next() == Some("/v1/oblivious/l1-snapshot")
            && let Some(anchor) = &self.anchor
        {
            let v: serde_json::Value = serde_json::from_slice(&body).map_err(|e| e.to_string())?;
            crate::journey::verify_snapshot(anchor, &v["ok"])?;
            if let Some(slots) = &self.slots {
                slots.check(&anchor.instance, &v["ok"])?;
            }
        }
        if status == 200 && !req.post && req.target == "/network" {
            let mut v: serde_json::Value = serde_json::from_slice(&body).map_err(|e| e.to_string())?;
            if let Some(ok) = v.get_mut("ok").and_then(|v| v.as_object_mut()) {
                // Never accept remote-supplied mirror URLs; only local gateway config may supply them.
                ok.remove("syncMirrors");
                let mirrors = self
                    .compact
                    .as_ref()
                    .filter(|r| !r.sync_mirrors.is_empty())
                    .map(|r| &r.sync_mirrors)
                    .unwrap_or(&self.sync_mirrors);
                if !mirrors.is_empty() {
                    ok.insert("syncMirrors".into(), serde_json::json!(mirrors));
                }
            }
            return Ok((status, v.to_string().into_bytes()));
        }
        Ok((status, body))
    }

    fn stream(&self, req: &OnionRequest) -> Result<(u16, Vec<u8>), String> {
        let (capsule, key) = encapsulate_worker_session_key(&self.node, 0).map_err(|e| format!("the node's key: {e}"))?;
        let (least, _) = compact::geometry(req, self.request_min);
        let sealed = seal_worker_payload(&key, ASKED, 0, &req.encode(now(), least)?).map_err(|e| e.to_string())?;
        let mut wire = Vec::with_capacity(MAGIC.len() + SETUP_CAPSULE_LEN + 4 + sealed.len());
        wire.extend_from_slice(MAGIC);
        wire.extend_from_slice(&capsule.mlkem_ct);
        wire.extend_from_slice(&capsule.ephem_dh);
        wire.extend_from_slice(&(sealed.len() as u32).to_le_bytes());
        wire.extend_from_slice(&sealed);

        let route = BlindRoute {
            ingress_addr: &self.route.ingress_addr,
            ingress_pk: &self.ingress,
            egress_addr: &self.route.egress_addr,
            egress_pk: &self.egress,
            worker_addr: &self.route.node_addr,
        };
        let (early, rest) = wire.split_at(wire.len().min(EARLY));
        let failed = |e: &dyn std::fmt::Display| format!("the relays: {e}");
        let mut stream = BlindStreamClient::connect_with_early_data(&route, &BlindStreamConfig::default(), early).map_err(|e| failed(&e))?;
        stream.set_read_timeout(Some(ANSWER_TIMEOUT + READ_TIMEOUT)).map_err(|e| failed(&e))?;
        stream.send(rest).map_err(|e| failed(&e))?;
        let mut len = [0u8; 4];
        stream.read_exact(&mut len).map_err(|e| failed(&e))?;
        let len = u32::from_le_bytes(len) as usize;
        if len > most_sealed(MAX_ANSWER) {
            return Err("an answer that is too large".into());
        }
        let mut sealed = Vec::new();
        stream.take(len as u64).read_to_end(&mut sealed).map_err(|e| failed(&e))?;
        let plain = open_worker_payload(&key, ANSWERED, 0, &sealed).map_err(|_| "an answer that is not the node's".to_string())?;
        let mut r = Fields(&plain);
        let read = r.array().map(u16::from_le_bytes).zip(r.body());
        let (status, body) = read.ok_or("an answer that cannot be read")?;
        Ok((status, body.to_vec()))
    }
}

// --- The node's side ---

/// The capsules of the requests taken lately, with the wallet's clock in each.
struct Seen {
    /// Requests of an earlier run are not remembered, so nothing older than this one is taken.
    since: u64,
    capsules: HashMap<[u8; 32], u64>,
}

impl Seen {
    fn admit(&mut self, capsule: [u8; 32], stamp: u64, now: u64) -> Result<(), &'static str> {
        if stamp < self.since || stamp.abs_diff(now) > CLOCK_SKEW {
            return Err("the wallet's clock and the node's are too far apart");
        }
        if self.capsules.len() >= MAX_SEEN {
            self.capsules.retain(|_, t| t.abs_diff(now) <= CLOCK_SKEW);
            if self.capsules.len() >= MAX_SEEN {
                return Err("too many requests at once");
            }
        }
        match self.capsules.insert(capsule, stamp) {
            None => Ok(()),
            Some(_) => Err("a request that came before"),
        }
    }
}

struct Listener {
    epoch: Option<String>,
    key: WorkerKeypair,
    seen: Mutex<Seen>,
    server: Arc<Server>,
}

impl Listener {
    /// Answer the one request of a connection. A request that does not open gets no answer: there is no key to seal one under.
    async fn serve(&self, mut conn: TcpStream) -> Option<()> {
        let mut protocol = [0; 8];
        tokio::time::timeout(READ_TIMEOUT, conn.read_exact(&mut protocol)).await.ok()?.ok()?;
        if &protocol == compact::MAGIC { return self.compact(conn).await; }
        let read = async {
            let mut head = [0u8; 8 + SETUP_CAPSULE_LEN + 4];
            head[..8].copy_from_slice(&protocol);
            conn.read_exact(&mut head[8..]).await.ok()?;
            let mut r = Fields(&head);
            if r.array::<8>()? != *MAGIC {
                return None;
            }
            let capsule = WorkerSessionCapsule { mlkem_ct: r.array()?, ephem_dh: r.array()? };
            let len = u32::from_le_bytes(r.array()?) as usize;
            if len > most_sealed(MAX_BODY) {
                return None;
            }
            let key = decapsulate_worker_session_key(&self.key, &capsule, 0).ok()?;
            let mut sealed = Vec::new();
            (&mut conn).take(len as u64).read_to_end(&mut sealed).await.ok()?;
            let (stamp, req) = OnionRequest::decode(&open_worker_payload(&key, ASKED, 0, &sealed).ok()?, self.epoch.as_deref())?;
            Some((key, *blake3::hash(&head[8..8 + SETUP_CAPSULE_LEN]).as_bytes(), stamp, req))
        };
        let (key, id, stamp, req) = tokio::time::timeout(READ_TIMEOUT, read).await.ok()??;
        let fresh = self.seen.lock().expect("no holder panics").admit(id, stamp, now());
        let answer = match fresh {
            Ok(()) => self.server.answer_onion(conn.peer_addr().ok()?.ip(), req).await,
            Err(why) => refuse(StatusCode::CONFLICT, why),
        };
        let status = answer.status().as_u16();
        let body = answer.into_body().collect().await.ok()?.to_bytes();
        let (status, body) = if body.len() > MAX_ANSWER { (StatusCode::BAD_GATEWAY.as_u16(), Bytes::from_static(b"{\"error\":\"an answer that is too large for the relays\"}")) } else { (status, body) };
        let sealed = seal_worker_payload(&key, ANSWERED, 0, &padded(status.to_le_bytes().to_vec(), &body, LEAST_ANSWER, MAX_ANSWER)).ok()?;
        let write = async {
            conn.write_all(&(sealed.len() as u32).to_le_bytes()).await?;
            conn.write_all(&sealed).await?;
            conn.shutdown().await
        };
        tokio::time::timeout(READ_TIMEOUT, write).await.ok()?.ok()
    }
}

/// Take requests from egress relays on `listener` until `stop`.
pub(crate) async fn serve(listener: TcpListener, key: WorkerKeypair, server: Arc<Server>, epoch: Option<String>, mut stop: watch::Receiver<bool>) {
    let onion = Arc::new(Listener { key, server, epoch, seen: Mutex::new(Seen { since: now(), capsules: HashMap::new() }) });
    let room = Arc::new(Semaphore::new(MAX_STREAMS));
    let mut open = tokio::task::JoinSet::new();
    loop {
        while open.try_join_next().is_some() {}
        tokio::select! {
            () = set(&mut stop) => return,
            r = async { (room.clone().acquire_owned().await, listener.accept().await) } => match r {
                (Ok(permit), Ok((conn, _))) => {
                    let onion = onion.clone();
                    open.spawn(async move {
                        let _permit = permit;
                        let _ = conn.set_nodelay(true);
                        onion.serve(conn).await;
                    });
                }
                _ => tokio::time::sleep(Duration::from_millis(20)).await,
            },
        }
    }
}

// --- The gateway on the wallet's machine ---

/// Serve a node's HTTP on `listener`, asking the node through `client`'s relays. The listener has to be on this machine: what a
/// wallet says to the gateway is not encrypted.
pub async fn run_gateway(listener: TcpListener, client: OnionClient) -> Result<(), String> {
    let addr = listener.local_addr().map_err(|e| e.to_string())?;
    if !addr.ip().is_loopback() {
        return Err(format!("{addr}: a gateway listens on this machine only"));
    }
    let client = Arc::new(client);
    let room = Arc::new(Semaphore::new(MAX_STREAMS));
    loop {
        let permit = room.clone().acquire_owned().await.expect("the semaphore stays open");
        let Ok((conn, _)) = listener.accept().await else {
            tokio::time::sleep(Duration::from_millis(20)).await;
            continue;
        };
        let client = client.clone();
        tokio::spawn(async move {
            let _permit = permit;
            let service = service_fn(move |req| {
                let client = client.clone();
                async move { Ok::<_, Infallible>(pass_on(client, req).await) }
            });
            // An error is the wallet's.
            let _ = hyper::server::conn::http1::Builder::new().timer(TokioTimer::new()).serve_connection(TokioIo::new(conn), service).await;
        });
    }
}

async fn pass_on(client: Arc<OnionClient>, req: Request<Incoming>) -> hyper::Response<http_body_util::Full<Bytes>> {
    let post = match *req.method() {
        Method::OPTIONS => return reply(StatusCode::NO_CONTENT, Vec::new(), true),
        Method::GET => false,
        Method::POST => true,
        _ => return refuse(StatusCode::METHOD_NOT_ALLOWED, "GET or POST"),
    };
    let target = req.uri().path_and_query().map_or("/", |t| t.as_str()).to_string();
    // What this is, which the node cannot say.
    if target == "/relays" {
        let hops = if client.compact.is_some() { 3 } else { 2 };
        let path = serde_json::json!({
            "ok": {
                "relays": hops,
                "healthy": true,
                "worker": hex::encode(client.node.ek_hash()),
            }
        });
        return reply(StatusCode::OK, path.to_string().into_bytes(), true);
    }
    let body = match Limited::new(req.into_body(), MAX_BODY).collect().await {
        Ok(b) => b.to_bytes().to_vec(),
        Err(e) => return refuse(StatusCode::BAD_REQUEST, &format!("the body: {e}")),
    };
    let asked = tokio::task::spawn_blocking(move || client.call(&OnionRequest { post, target, body })).await;
    match asked.map_err(|e| e.to_string()).and_then(|r| r) {
        Ok((status, body)) => reply(StatusCode::from_u16(status).unwrap_or(StatusCode::BAD_GATEWAY), body, true),
        Err(e) => refuse(StatusCode::BAD_GATEWAY, &e),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_large_swap_round_trips_in_the_lookup_bucket() {
        let key = format!("464c4f574b455931{}", "ff".repeat(102_604));
        let lookup = OnionRequest { post: false, target: "/health".into(), body: vec![] };
        let bucket = lookup.encode(42, LEAST_REQUEST).unwrap().len();
        assert_eq!(bucket, LEAST_REQUEST);
        // Proof-settled Everyday80 (~591 KiB packed) and Standard128 (~991 KiB packed) both share the 1 MiB bucket.
        for (spend, ct, admit) in [(181_064, 88_200, 321_936), (454_944, 88_200, 443_240)] {
            let text = format!(
                r#"{{ "epochKey":"{key}", "spend":"{}", "flowCiphertext":"{}", "flowAdmit":"{}", "extra":"ABC" }}"#,
                "EF".repeat(spend), "01".repeat(ct), "bc".repeat(admit),
            );
            let ask = OnionRequest { post: true, target: "/swap".into(), body: text.into_bytes() };
            let plain = ask.encode(42, LEAST_REQUEST).unwrap();
            assert_eq!(plain.len(), bucket);
            assert_eq!(plain[8], 2);
            assert!(OnionRequest::decode(&plain, None).is_none());
            assert!(OnionRequest::decode(&plain, Some("other key")).is_none());
            assert_eq!(OnionRequest::decode(&plain, Some(&key)), Some((42, ask)));
            let mut bad = plain;
            bad[20..24].copy_from_slice(&u32::MAX.to_le_bytes());
            assert!(OnionRequest::decode(&bad, Some(&key)).is_none());
        }
        assert!(unpack_swap(&[1, 0, 0, 128], None).is_none());
        assert!(unpack_swap(&[0; 4], None).is_none());
        let n = MAX_BODY / 2 + 1;
        let mut large = (HEX_RUN | n as u32).to_le_bytes().to_vec();
        large.resize(n + 4, 0);
        assert!(unpack_swap(&large, None).is_none());
    }

    #[test]
    fn a_request_reads_back_and_its_length_says_little() {
        let mut lens = std::collections::BTreeSet::new();
        // The header takes 15 bytes plus the path. Check the exact boundary.
        for n in [0, 1, 2 * 2_432 + 70_000, LEAST_REQUEST / 2, LEAST_REQUEST - 24] {
            let r = OnionRequest { post: n > 0, target: "/swap?x=1".into(), body: vec![7; n] };
            let plain = r.encode(9, LEAST_REQUEST).unwrap();
            assert_eq!(OnionRequest::decode(&plain, None), Some((9, r)));
            assert_eq!(OnionRequest::decode(&plain[..20], None), None);
            lens.insert(plain.len());
        }
        assert_eq!(lens.into_iter().collect::<Vec<_>>(), [LEAST_REQUEST]);
        let over = OnionRequest { post: true, target: "/swap?x=1".into(), body: vec![7; LEAST_REQUEST - 23] };
        assert_eq!(over.encode(9, LEAST_REQUEST).unwrap().len(), STEP * LEAST_REQUEST);
        assert!(OnionRequest { post: true, target: "/submit".into(), body: vec![0; MAX_BODY + 1] }.encode(0, LEAST_REQUEST).is_err());
        let most = OnionRequest { post: true, target: "x".repeat(u16::MAX as usize), body: vec![0; MAX_BODY] }.encode(0, LEAST_REQUEST).unwrap();
        assert!(most.len() + WORKER_E2E_OVERHEAD <= most_sealed(MAX_BODY));
        // Of all lengths there are a few, and none is longer than what the other side reads.
        let sizes: std::collections::BTreeSet<_> = (0..=MAX_ANSWER + BESIDE).step_by(99_991).map(|n| filled(n, LEAST_ANSWER, MAX_ANSWER + BESIDE)).collect();
        assert_eq!(sizes.into_iter().collect::<Vec<_>>(), [LEAST_ANSWER, LEAST_ANSWER << 2, LEAST_ANSWER << 4, LEAST_ANSWER << 6, MAX_ANSWER + BESIDE]);
    }

    /// A wallet goes by the network's relays only where two seats vouch for them, neither of them the operator's.
    #[test]
    fn relays_are_of_two_seats() {
        use crate::cli::{KeygenOptions, generate_cluster_configs};
        let dir = tempfile::tempdir().unwrap();
        let of = |name: &str, n: u32, f: u32, producers: Vec<u64>| {
            let o = KeygenOptions { committee_size: n, fault_bound: f, producers, seats: 5, max_seqs: 1, max_rounds: 1, ticket_bits: 1, ..KeygenOptions::new(dir.path().join(name)) };
            generate_cluster_configs(&o).unwrap()
        };
        assert!(of("alone", 1, 0, vec![]).manifest.relays.is_none());
        for (name, producers) in [("one", vec![]), ("many", vec![30, 25, 25, 20])] {
            let made = of(name, 4, 1, producers);
            let shown = made.manifest.for_strangers();
            assert!(NetworkManifest { public_url: Some("https://net.example/node".into()), ..made.manifest.clone() }.for_strangers().relays.is_none(), "all of it is on this machine");
            let route = OnionRoute::of(&shown).unwrap();
            OnionClient::new(route.clone()).unwrap();
            let empty = dir.path().join("no-anchors");
            std::fs::write(&empty, [0; 4]).unwrap();
            assert!(OnionClient::with_verified_slots(&shown, Some(&empty)).is_err());
            let c = crate::config::RoleConfig::load(&made.light_client).unwrap();
            assert_eq!(public_hex(&load_key(&c.onion_key_file.unwrap()).unwrap().public), route.node_key_hex);
            assert_eq!(c.onion_bind_addr.unwrap(), route.node_addr);

            let seat = |i: u32| crate::config::load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap();
            let operator = crate::config::load_ed25519_signing_key(made.keys_dir.join("operator.key")).unwrap();
            let vault = shown.vault_address().unwrap();
            let no = |change: &dyn Fn(&mut NetworkManifest), why: &str| {
                let mut m = shown.clone();
                change(&mut m);
                let e = OnionRoute::of(&m).unwrap_err();
                assert!(e.contains(why), "{e}");
            };
            let resigned = |r: &mut Relay, by: &SigningKey, place: Place| r.signature_hex = vouch(by, &vault, place, &public_key("", &r.key_hex).unwrap());
            // One seat vouches for both, and does it well.
            no(&|m| { let r = &mut m.relays.as_mut().unwrap().second; r.seat = 1; resigned(r, &seat(1), Place::Second) }, "one key vouches for both");
            // The operator, who has the node, is a relay.
            no(&|m| {
                m.operator_pubkey_hex = m.members[1].ed25519_pubkey_hex.clone();
                let d = &mut m.relays.as_mut().unwrap().door;
                d.signature_hex = vouch(&seat(1), &vault, Place::Door, &public_key("", &d.key_hex).unwrap());
            }, "one key vouches for both");
            // Another's signature, a key in another's place, one from another network, and a committee that is not the network's.
            no(&|m| resigned(&mut m.relays.as_mut().unwrap().first, &seat(3), Place::First), "the first relay: it is not vouched for");
            no(&|m| resigned(&mut m.relays.as_mut().unwrap().first, &seat(1), Place::Second), "the first relay: it is not vouched for");
            no(&|m| { let d = &mut m.relays.as_mut().unwrap().door; d.signature_hex = vouch(&operator, &[7; 32], Place::Door, &public_key("", &d.key_hex).unwrap()) }, "the node: it is not vouched for");
            no(&|m| m.members[1].ed25519_pubkey_hex = hex::encode([5; 32]), "not the committee");
            no(&|m| { let p = m.relays.as_mut().unwrap(); (p.first.addr, p.second.addr) = ("a.example:1".into(), "a.example:2".into()) }, "on one machine");
            no(&|m| m.relays = None, "names no relays");
        }
    }

    #[test]
    fn hosts_are_told_apart() {
        assert_eq!((host("127.0.0.1:1"), host("[::1]:2"), host("localhost:3")), (("127.0.0.1", true), ("::1", true), ("localhost", true)));
        assert_eq!((host("relay.example:7101"), host("192.0.2.1:9")), (("relay.example", false), ("192.0.2.1", false)));
    }

    #[test]
    fn a_request_is_taken_once_and_near_its_time() {
        let mut s = Seen { since: 1_000, capsules: HashMap::new() };
        assert!(s.admit([1; 32], 999, 1_001).is_err(), "of an earlier run");
        s.admit([1; 32], 1_000, 1_001).unwrap();
        assert!(s.admit([1; 32], 1_000, 1_002).is_err());
        assert!(s.admit([2; 32], 1_000, 1_000 + CLOCK_SKEW + 1).is_err());
        assert!(s.admit([3; 32], 1_000 + CLOCK_SKEW + 1, 1_000).is_err());
        for i in 0..MAX_SEEN as u64 {
            let mut id = [9; 32];
            id[..8].copy_from_slice(&i.to_le_bytes());
            let _ = s.admit(id, 1_001, 1_001);
        }
        assert!(s.admit([4; 32], 1_001, 1_001).is_err(), "full of fresh ones");
        s.admit([4; 32], 1_200, 1_200).unwrap();
    }
}
