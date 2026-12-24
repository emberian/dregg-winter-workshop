// SPDX-License-Identifier: AGPL-3.0-or-later
//! Requests of wallets through two relays, so that the node does not learn a wallet's address and the relays do not learn what it asks.
//!
//! ```text
//! wallet ──▶ gateway ──▶ ingress relay ──▶ egress relay ──▶ node's onion listener
//!            (local)     sees the wallet    sees the node    sees the egress relay
//! ```
//!
//! The path is a [`dregg_onion::blind_stream`], one stream a request. Inside it a request is sealed to the node's own key, and the
//! answer under a key of that request, so the egress relay carries both without reading or changing them. Lengths are rounded up to a
//! power of two. What is left to see is that a wallet talks to an ingress relay, when, and roughly how much; who watches both relays
//! can match streams by their times.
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
use hyper::body::Incoming;
use hyper::service::service_fn;
use hyper::{Method, Request, StatusCode};
use hyper_util::rt::{TokioIo, TokioTimer};
use serde::{Deserialize, Serialize};
use tokio::io::{AsyncReadExt as _, AsyncWriteExt as _};
use tokio::net::{TcpListener, TcpStream};
use tokio::sync::{Semaphore, watch};

use crate::net::{ANSWER_TIMEOUT, MAX_BODY, Server, refuse, reply, set};

const MAGIC: &[u8; 8] = b"SSQONIO1";
/// Which side a sealed text is of, in the place of [`seal_worker_payload`]'s tick.
const ASKED: u64 = 0;
const ANSWERED: u64 = 1;
/// The least a sealed text is padded to.
const LEAST: usize = 4 << 10;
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

/// `head || length (u32) || body`, padded with zeros to a power of two.
fn padded(mut head: Vec<u8>, body: &[u8]) -> Vec<u8> {
    let len = (head.len() + 4 + body.len()).max(LEAST).next_power_of_two();
    head.reserve_exact(len - head.len());
    head.extend_from_slice(&(body.len() as u32).to_le_bytes());
    head.extend_from_slice(body);
    head.resize(len, 0);
    head
}

/// The largest sealed text with a body of `most` bytes.
fn most_sealed(most: usize) -> usize {
    (most + (128 << 10)).next_power_of_two() + WORKER_E2E_OVERHEAD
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

/// One request of a wallet: `GET` without a body, `POST` with one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OnionRequest {
    pub post: bool,
    /// The path and query, as in a URL.
    pub target: String,
    pub body: Vec<u8>,
}

impl OnionRequest {
    fn encode(&self, unix_s: u64) -> Result<Vec<u8>, String> {
        let len = u16::try_from(self.target.len()).map_err(|_| "a path that is too long".to_string())?;
        if self.body.len() > MAX_BODY {
            return Err(format!("a body of more than {} MiB", MAX_BODY >> 20));
        }
        let mut head = unix_s.to_le_bytes().to_vec();
        head.push(u8::from(self.post));
        head.extend_from_slice(&len.to_le_bytes());
        head.extend_from_slice(self.target.as_bytes());
        Ok(padded(head, &self.body))
    }

    fn decode(plain: &[u8]) -> Option<(u64, Self)> {
        let mut r = Fields(plain);
        let unix_s = u64::from_le_bytes(r.array()?);
        let post = match r.array::<1>()? {
            [0] => false,
            [1] => true,
            _ => return None,
        };
        let len = u16::from_le_bytes(r.array()?) as usize;
        let target = std::str::from_utf8(r.take(len)?).ok()?.to_string();
        Some((unix_s, OnionRequest { post, target, body: r.body()?.to_vec() }))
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
}

/// Asks a node through its relays, a new stream for each request.
pub struct OnionClient {
    route: OnionRoute,
    ingress: WorkerPublicKey,
    egress: WorkerPublicKey,
    node: WorkerPublicKey,
}

impl OnionClient {
    pub fn new(route: OnionRoute) -> Result<Self, String> {
        let ingress = public_key("ingress_key_hex", &route.ingress_key_hex)?;
        let egress = public_key("egress_key_hex", &route.egress_key_hex)?;
        let node = public_key("node_key_hex", &route.node_key_hex)?;
        Ok(OnionClient { ingress, egress, node, route })
    }

    /// Ask, and wait for the status and body of the answer. After an error the request may still have been carried out. Blocks.
    pub fn call(&self, req: &OnionRequest) -> Result<(u16, Vec<u8>), String> {
        let (capsule, key) = encapsulate_worker_session_key(&self.node, 0).map_err(|e| format!("the node's key: {e}"))?;
        let sealed = seal_worker_payload(&key, ASKED, 0, &req.encode(now())?).map_err(|e| e.to_string())?;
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
        read.map(|(status, body)| (status, body.to_vec())).ok_or_else(|| "an answer that cannot be read".into())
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
    key: WorkerKeypair,
    seen: Mutex<Seen>,
    server: Arc<Server>,
}

impl Listener {
    /// Answer the one request of a connection. A request that does not open gets no answer: there is no key to seal one under.
    async fn serve(&self, mut conn: TcpStream) -> Option<()> {
        let read = async {
            let mut head = [0u8; 8 + SETUP_CAPSULE_LEN + 4];
            conn.read_exact(&mut head).await.ok()?;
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
            let (stamp, req) = OnionRequest::decode(&open_worker_payload(&key, ASKED, 0, &sealed).ok()?)?;
            Some((key, *blake3::hash(&head[8..8 + SETUP_CAPSULE_LEN]).as_bytes(), stamp, req))
        };
        let (key, id, stamp, req) = tokio::time::timeout(READ_TIMEOUT, read).await.ok()??;
        let fresh = self.seen.lock().expect("no holder panics").admit(id, stamp, now());
        let answer = match fresh {
            Ok(()) => self.server.answer_onion(req).await,
            Err(why) => refuse(StatusCode::CONFLICT, why),
        };
        let status = answer.status().as_u16();
        let body = answer.into_body().collect().await.ok()?.to_bytes();
        let sealed = seal_worker_payload(&key, ANSWERED, 0, &padded(status.to_le_bytes().to_vec(), &body)).ok()?;
        let write = async {
            conn.write_all(&(sealed.len() as u32).to_le_bytes()).await?;
            conn.write_all(&sealed).await?;
            conn.shutdown().await
        };
        tokio::time::timeout(READ_TIMEOUT, write).await.ok()?.ok()
    }
}

/// Take requests from egress relays on `listener` until `stop`.
pub(crate) async fn serve(listener: TcpListener, key: WorkerKeypair, server: Arc<Server>, mut stop: watch::Receiver<bool>) {
    let onion = Arc::new(Listener { key, server, seen: Mutex::new(Seen { since: now(), capsules: HashMap::new() }) });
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
    fn a_request_reads_back_and_its_length_says_little() {
        let mut lens = std::collections::BTreeSet::new();
        for n in [0, 1, 100, 3_000] {
            let r = OnionRequest { post: n > 0, target: "/swap?x=1".into(), body: vec![7; n] };
            let plain = r.encode(9).unwrap();
            assert_eq!(OnionRequest::decode(&plain), Some((9, r)));
            assert_eq!(OnionRequest::decode(&plain[..20]), None);
            lens.insert(plain.len());
        }
        assert_eq!(lens.into_iter().collect::<Vec<_>>(), [LEAST]);
        assert!(OnionRequest { post: true, target: "/submit".into(), body: vec![0; MAX_BODY + 1] }.encode(0).is_err());
        let most = OnionRequest { post: true, target: "x".repeat(u16::MAX as usize), body: vec![0; MAX_BODY] }.encode(0).unwrap();
        assert!(most.len() + WORKER_E2E_OVERHEAD <= most_sealed(MAX_BODY));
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
