// SPDX-License-Identifier: AGPL-3.0-or-later
//! A local receipt is a lookup hint, never evidence of a spend. Only the
//! sequencer's certified/settled callback can add an included answer.
//! The HTTP digest covers even a keeper opening, the producer fingerprint
//! covers exactly the public order. Neither is a credential.
use super::{CoreCmd, MempoolAction, NodeCore, Reply, RpcRequest, RpcResponse, Server, StatusCode, aside, refuse, reply, reply_bytes};
use crate::core::MAY_HAVE_RUN;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest as _, Sha256};
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    sync::{Arc, Mutex},
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};
use tokio::sync::{mpsc, oneshot, watch};

type Key = [u8; 32];
pub const STATUS: &str = "/swap/status";
pub const LOOKUP_BYTES: usize = 128;
const GRACE: Duration = Duration::from_millis(150);
const PENDING: usize = 256;
const IN_FLIGHT_BYTES: usize = 128 << 20;
const HISTORY: usize = 2048;
const LIFETIME: u64 = 3600;
const MAX_RESULT: usize = 2048;
const MAX_SNAPSHOT: u64 = 8 << 20;

/// Use the actual POST bytes. This also works if the first response is lost.
pub fn receipt(vault: &Key, path: &str, body: &[u8]) -> String {
    hex::encode(key(vault, path, body))
}

fn key(vault: &Key, path: &str, body: &[u8]) -> Key {
    Sha256::new()
        .chain_update(b"SSQSWAP1")
        .chain_update(vault)
        .chain_update(path.as_bytes())
        .chain_update([0])
        .chain_update(body)
        .finalize()
        .into()
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Lookup {
    receipt: String,
}

pub(crate) fn lookup(bytes: &[u8]) -> Option<Key> {
    if bytes.len() > LOOKUP_BYTES {
        return None;
    }
    let q: Lookup = serde_json::from_slice(bytes).ok()?;
    let mut k = [0; 32];
    hex::decode_to_slice(&q.receipt, &mut k).ok()?;
    (hex::encode(k) == q.receipt).then_some(k)
}

fn now() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).unwrap_or_default().as_secs()
}

#[derive(Clone, Serialize, Deserialize)]
enum Target {
    // Never expose this fingerprint on HTTP.
    Public(Key),
    // At a light client collecting a delegated payout, only the stripped
    // order went upstream. The keeper receipt stays here.
    Forward(Key),
}

#[derive(Clone, Serialize, Deserialize)]
struct Included {
    seq: u64,
    result: Value,
}

#[derive(Clone, Serialize, Deserialize)]
struct Entry<T> {
    at: u64,
    value: T,
}

impl<T> Entry<T> {
    fn live(&self, t: u64) -> bool {
        self.at <= t && t - self.at < LIFETIME
    }
}

type Table<T> = BTreeMap<Key, Entry<T>>;

fn put<T>(table: &mut Table<T>, id: Key, value: T, t: u64) {
    if table.len() >= HISTORY && !table.contains_key(&id) {
        if let Some(old) = table.iter().min_by_key(|(_, e)| e.at).map(|(k, _)| *k) {
            table.remove(&old);
        }
    }
    table.insert(id, Entry { at: t, value });
}

#[derive(Serialize, Deserialize)]
struct Snapshot {
    vault: Key,
    bindings: Vec<(Key, Entry<Target>)>,
    included: Vec<(Key, Entry<Included>)>,
}

struct Flight {
    started: Instant,
    prior_unknown: bool,
    bytes: usize,
    answer: oneshot::Receiver<RpcResponse>,
}

#[derive(Default)]
struct State {
    bindings: Table<Target>,
    included: Table<Included>,
    // The bounded set of receivers replaces open HTTP requests. A closed
    // receiver, timeout or restart means unknown, never a refusal.
    pending: BTreeMap<Key, Flight>,
    refused: Table<String>,
    dirty: bool,
}

#[derive(Clone, Default)]
pub(crate) struct Desk(Arc<Mutex<State>>);

#[derive(Debug)]
enum Progress {
    Received,
    Unknown,
    Rejected(String),
    Included(u64, Value),
    Forward(Key),
}

fn pending(id: Key, state: &str) -> Reply {
    reply(StatusCode::ACCEPTED, json!({"pending":{"state":state,"receipt":hex::encode(id)}}).to_string().into_bytes(), true)
}

// Only the locally constructed, receipt-bound refusal carries this
// marker. A remote HTTP status or an unbound error alone never does.
#[derive(Clone, Copy)]
struct Refused(Key);

pub(super) fn definite_refusal(r: &Reply, id: Key) -> bool {
    matches!(r.status(), StatusCode::BAD_REQUEST | StatusCode::TOO_MANY_REQUESTS) && r.extensions().get::<Refused>().is_some_and(|r| r.0 == id)
}

impl Progress {
    fn answer(self, id: Key) -> Reply {
        let receipt = hex::encode(id);
        match self {
            Self::Received => pending(id, "received"),
            Self::Unknown | Self::Forward(_) => pending(id, "unknown"),
            Self::Rejected(error) => {
                let mut r =
                    reply(StatusCode::BAD_REQUEST, json!({"error":error,"receipt":receipt,"state":"rejected"}).to_string().into_bytes(), true);
                r.extensions_mut().insert(Refused(id));
                r
            }
            Self::Included(seq, ok) => {
                reply(StatusCode::OK, json!({"ok":ok,"receipt":receipt,"state":"included","seq":seq.to_string()}).to_string().into_bytes(), true)
            }
        }
    }
}

impl State {
    fn reap(&mut self, t: u64) {
        self.pending.retain(|id, f| match f.answer.try_recv() {
            Ok(RpcResponse::Err(e)) if !f.prior_unknown && !e.starts_with(MAY_HAVE_RUN) && e.len() <= MAX_RESULT => {
                if let Some(Entry { value: Target::Public(k), .. }) = self.bindings.get(id)
                    && !self.included.contains_key(k)
                {
                    put(&mut self.refused, *id, e, t);
                }
                false
            }
            Err(oneshot::error::TryRecvError::Empty) => f.started.elapsed().as_secs() < LIFETIME,
            // The actual positive answer comes only from the batch callback.
            _ => false,
        });
    }

    fn progress(&self, id: &Key, t: u64) -> Progress {
        if let Some(e) = self.bindings.get(id).filter(|e| e.live(t)) {
            match &e.value {
                Target::Forward(k) => return Progress::Forward(*k),
                Target::Public(k) => {
                    if let Some(e) = self.included.get(k).filter(|e| e.live(t)) {
                        return Progress::Included(e.value.seq, e.value.result.clone());
                    }
                }
            }
        }
        if self.pending.contains_key(id) {
            return Progress::Received;
        }
        if self.bindings.get(id).is_some_and(|e| e.live(t))
            && let Some(e) = self.refused.get(id).filter(|e| e.live(t))
        {
            return Progress::Rejected(e.value.clone());
        }
        Progress::Unknown
    }
}

impl Desk {
    fn lock(&self) -> std::sync::MutexGuard<'_, State> {
        self.0.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Called only for a quorum-certified batch or one already settled.
    /// Ignore late older evidence and preserve the first resting batch.
    pub(crate) fn included(&self, public: Key, seq: u64, result: &Value) {
        if !order_result(result) || result.to_string().len() > MAX_RESULT {
            return;
        }
        let mut s = self.lock();
        let t = now();
        if let Some(old) = s.included.get(&public).filter(|e| e.live(t)) {
            if old.value.seq >= seq || result["waits"] == true {
                return;
            }
        }
        // Never resurrect an older refusal after dropping this inclusion.
        let State { refused, bindings, .. } = &mut *s;
        refused.retain(|id, _| !matches!(bindings.get(id).map(|e| &e.value), Some(Target::Public(k)) if k == &public));
        put(&mut s.included, public, Included { seq, result: result.clone() }, t);
        s.dirty = true;
    }

    #[cfg(test)]
    pub(crate) fn reported(&self, public: Key) -> Option<(u64, Value)> {
        self.lock().included.get(&public).map(|e| (e.value.seq, e.value.result.clone()))
    }

    fn progress(&self, id: Key) -> Progress {
        let mut s = self.lock();
        let t = now();
        s.reap(t);
        s.progress(&id, t)
    }

    fn gateway_query(&self, id: Key) -> Option<(Key, bytes::Bytes)> {
        let Progress::Forward(inner) = self.progress(id) else { return None };
        Some((inner, json!({"receipt":hex::encode(inner)}).to_string().into()))
    }

    fn bind_gateway(&self, outer: Key, inner: Key) {
        let mut s = self.lock();
        put(&mut s.bindings, outer, Target::Forward(inner), now());
        s.dirty = true;
    }

    fn submit(&self, core: &mpsc::Sender<CoreCmd>, id: Key, public: Key, bytes: usize, action: MempoolAction) -> Result<Progress, Reply> {
        let mut s = self.lock();
        let t = now();
        s.reap(t);
        if s.pending.contains_key(&id) {
            return Ok(s.progress(&id, t));
        }
        if let Some(e) = s.included.get(&public).filter(|e| e.live(t)) {
            let r = Progress::Included(e.value.seq, e.value.result.clone());
            put(&mut s.bindings, id, Target::Public(public), t);
            s.dirty = true;
            return Ok(r);
        }
        let busy = || {
            // This process knows no command has been sent. An upstream
            // 429 cannot carry this local extension back over HTTP.
            let mut r = refuse(StatusCode::TOO_MANY_REQUESTS, "swap queue busy");
            r.extensions_mut().insert(Refused(id));
            r
        };
        if s.pending.len() >= PENDING || s.pending.values().map(|f| f.bytes).sum::<usize>().saturating_add(bytes) > IN_FLIGHT_BYTES {
            return Err(busy());
        }
        let slot = core.try_reserve().map_err(|e| match e {
            mpsc::error::TrySendError::Full(_) => busy(),
            mpsc::error::TrySendError::Closed(_) => refuse(StatusCode::SERVICE_UNAVAILABLE, "the node is stopping"),
        })?;
        let (reply, answer) = oneshot::channel();
        let prior_unknown = s.bindings.get(&id).is_some_and(|e| e.live(t)) && !s.refused.get(&id).is_some_and(|e| e.live(t));
        s.refused.remove(&id);
        put(&mut s.bindings, id, Target::Public(public), t);
        s.dirty = true;
        s.pending.insert(id, Flight { started: Instant::now(), prior_unknown, bytes, answer });
        slot.send(CoreCmd::Rpc { req: RpcRequest::SubmitAction { action }, reply });
        Ok(Progress::Received)
    }
}

// A bounded, disposable local index, separate from the WAL. A torn write,
// cache miss, or restart before the next flush cannot authorize a retry.
// No packets, capabilities, proof bytes, errors or wallet records on disk.
impl Desk {
    pub(super) fn open(dir: &Path, vault: Key) -> Self {
        let path = dir.join("swap-receipts-v1.json");
        let loaded = std::fs::metadata(&path)
            .ok()
            .filter(|m| m.len() <= MAX_SNAPSHOT)
            .and_then(|_| std::fs::read(&path).ok())
            .and_then(|b| serde_json::from_slice::<Snapshot>(&b).ok())
            .filter(|v| v.vault == vault && v.included.len() <= HISTORY && v.bindings.len() <= HISTORY);
        let mut s = State::default();
        if let Some(v) = loaded {
            let t = now();
            let saved = v.bindings.len() + v.included.len();
            s.bindings.extend(v.bindings.into_iter().filter(|(_, e)| e.live(t)));
            s.included.extend(
                v.included
                    .into_iter()
                    .filter(|(_, e)| e.live(t) && order_result(&e.value.result) && e.value.result.to_string().len() <= MAX_RESULT),
            );
            s.dirty = saved != s.bindings.len() + s.included.len();
        }
        Self(Arc::new(Mutex::new(s)))
    }

    fn snapshot(&self, vault: Key) -> Option<Snapshot> {
        let mut s = self.lock();
        let t = now();
        s.reap(t);
        let size = s.bindings.len() + s.included.len();
        s.bindings.retain(|_, e| e.live(t));
        s.included.retain(|_, e| e.live(t));
        s.refused.retain(|_, e| e.live(t));
        if !std::mem::take(&mut s.dirty) && s.bindings.len() + s.included.len() == size {
            return None;
        }
        Some(Snapshot {
            vault,
            bindings: s.bindings.iter().map(|(k, v)| (*k, v.clone())).collect(),
            included: s.included.iter().map(|(k, v)| (*k, v.clone())).collect(),
        })
    }

    pub(super) async fn save(self, dir: PathBuf, vault: Key, mut stop: watch::Receiver<bool>) {
        loop {
            tokio::select! {
                () = super::set(&mut stop) => {}
                () = tokio::time::sleep(Duration::from_secs(1)) => {}
            }
            let ending = *stop.borrow();
            if let Some(snapshot) = self.snapshot(vault) {
                let dir = dir.clone();
                if !matches!(aside(move || snapshot.write(&dir)).await, Ok(Ok(()))) {
                    self.lock().dirty = true;
                    eprintln!("could not save local swap receipts");
                }
            }
            if ending {
                return;
            }
        }
    }
}

impl Snapshot {
    fn write(&self, dir: &Path) -> Result<(), String> {
        let bytes = serde_json::to_vec(self).map_err(|e| e.to_string())?;
        if bytes.len() as u64 > MAX_SNAPSHOT {
            return Err("receipt index too large".into());
        }
        let tmp = dir.join("swap-receipts-v1.new");
        crate::config::write_private(&tmp, &bytes)?;
        std::fs::rename(tmp, dir.join("swap-receipts-v1.json")).map_err(|e| e.to_string())
    }
}

impl Server {
    pub(super) async fn swap_status(&self, body: &[u8]) -> Reply {
        let Some(id) = lookup(body) else {
            return refuse(StatusCode::BAD_REQUEST, "expected a swap receipt");
        };
        self.follow_swap(id).await
    }

    pub(super) async fn follow_swap(&self, id: Key) -> Reply {
        if !self.gateway() {
            return self.swaps.progress(id).answer(id);
        }
        let Some((inner, q)) = self.swaps.gateway_query(id) else {
            return Progress::Unknown.answer(id);
        };
        let (status, b) = self.sequencers.swap_status(q).await;
        forwarded(id, inner, status, b)
    }

    /// A delegated collector submits the stripped order through the same
    /// producer path. Do not let its opening or outer digest follow it.
    pub(super) async fn swap(&self, body: Vec<u8>, action: MempoolAction, delegated: Option<Key>) -> Reply {
        let inner = key(&self.vault, "/swap", &body);
        let id = delegated.unwrap_or(inner);
        if self.gateway() {
            // Remember ordinary identity routes too. A missing route
            // cannot distinguish a public receipt from a keeper digest.
            self.swaps.bind_gateway(id, inner);
            let pinned = !crate::upstream::once(&action);
            drop(action);
            let (status, b) = self.sequencers.submit_swap("/swap", body.into(), pinned).await;
            return forwarded(id, inner, status, b);
        }
        if self.role != crate::config::RoleKind::Sequencer {
            return refuse(StatusCode::BAD_REQUEST, "the sequencer takes orders");
        }
        if !valid_opening(self.swap_pool.as_deref(), &action) {
            return Progress::Rejected("invalid keeper opening for this order".into()).answer(id);
        }
        let Some(public) = NodeCore::swap_fingerprint(&self.vault, &action) else {
            return refuse(StatusCode::BAD_REQUEST, "invalid order");
        };
        let bytes = body.len();
        drop(body);
        self.swaps.arrive(&self.core, id, public, bytes, action).await
    }
}

impl Desk {
    pub(super) async fn arrive(&self, core: &mpsc::Sender<CoreCmd>, id: Key, public: Key, bytes: usize, action: MempoolAction) -> Reply {
        match self.submit(core, id, public, bytes, action) {
            Ok(Progress::Received) => {
                // One short grace period for a definitive refusal, independent
                // of block production. No detached waiter survives the HTTP call.
                tokio::time::sleep(GRACE).await;
                self.progress(id).answer(id)
            }
            Ok(other) => other.answer(id),
            Err(r) => r,
        }
    }
}

// Public replay without the opening can recover a prior answer. But check
// every supplied opening before matching any cached public fingerprint.
// Expiry matters only to a new offer, never to reading an earlier result.
fn valid_opening(pool: Option<&crate::book::PoolEnv>, action: &MempoolAction) -> bool {
    let MempoolAction::FlowCurveOrder { keeper_cap_hex: Some(raw), .. } = action else { return true };
    pool.and_then(|p| super::flow_collection::checked_escrow(p, raw)).is_some_and(|cm| crate::book::intent_of(action) == Some(cm))
}

// These are the mutually exclusive answers produced by the order book.
// Reject empty acknowledgements, conflicting fields and queue metadata.
pub(crate) fn order_result(v: &Value) -> bool {
    if !v.is_object() || ["pending", "error", "taken", "receipt"].iter().any(|k| v.get(*k).is_some()) {
        return false;
    }
    let commitment = |s: &str| s.len() == 64 && s.bytes().all(|x| x.is_ascii_hexdigit() && !x.is_ascii_uppercase());
    match (v.get("waits"), v.get("pendingSelfSettle"), v.get("money"), v.get("goods")) {
        (Some(wait), None, None, None) => {
            (wait.as_bool() == Some(true) && v.get("met").is_none_or(|m| m.as_bool() == Some(false)))
                || (wait.as_bool() == Some(false) && v["met"] == false)
        }
        (None, Some(pending), None, None) => {
            pending.as_bool() == Some(true) && v.get("escrowCm").is_none_or(|x| x.as_str().is_some_and(commitment))
        }
        (None, None, Some(Value::String(money)), Some(Value::String(goods))) => commitment(money) && commitment(goods) && money != goods,
        _ => false,
    }
}

fn forwarded(id: Key, inner: Key, status: StatusCode, bytes: bytes::Bytes) -> Reply {
    let unknown = || Progress::Unknown.answer(id);
    if bytes.len() > 4096 {
        return unknown();
    }
    let Ok(mut v) = serde_json::from_slice::<Value>(&bytes) else { return unknown() };
    let matches = |p: &Value| p["receipt"] == hex::encode(inner);
    match status {
        StatusCode::ACCEPTED if matches(&v["pending"]) && v.get("ok").is_none() && v["pending"]["state"] == "received" => {
            Progress::Received.answer(id)
        }
        StatusCode::OK
            if matches(&v) && v["state"] == "included" && order_result(&v["ok"]) && v.get("pending").is_none() && v.get("error").is_none() =>
        {
            let Some(seq) = v["seq"].as_str().and_then(|s| s.parse().ok()) else { return unknown() };
            Progress::Included(seq, v["ok"].take()).answer(id)
        }
        StatusCode::BAD_REQUEST if matches(&v) && v["state"] == "rejected" && v.get("ok").is_none() && v.get("pending").is_none() => {
            if let Some(e) = v["error"].as_str().filter(|e| !e.starts_with(MAY_HAVE_RUN)) {
                Progress::Rejected(e.to_string()).answer(id)
            } else {
                unknown()
            }
        }
        StatusCode::TOO_MANY_REQUESTS
            if id == inner
                && v["error"].as_str().is_some_and(|e| !e.starts_with(MAY_HAVE_RUN))
                && v.as_object().is_some_and(|o| o.len() == 1) =>
        {
            reply_bytes(status, bytes, true)
        }
        _ => unknown(),
    }
}

pub(super) fn keeper_id(vault: &Key, body: &[u8]) -> Key {
    key(vault, "/swap/keeper", body)
}

/// A blocking caller's next step, with the original submission consumed
/// before I/O. Only a busy door which refused before enqueue can be tried
/// again, byte for byte. Polling does not send the signed order.
pub struct Packet {
    receipt: String,
    unsent: Option<Vec<u8>>,
    ambiguous: bool,
    next: Instant,
    delay: Duration,
    http: ureq::Agent,
}

#[derive(Debug, PartialEq)]
pub enum Observation {
    Busy,
    Received,
    Unknown,
    Rejected(String),
    Included { seq: u64, result: Value },
}

impl Packet {
    pub fn new(vault: &Key, body: &Value) -> Self {
        let bytes = body.to_string().into_bytes();
        let id = key(vault, "/swap", &bytes);
        Self {
            receipt: hex::encode(id),
            unsent: Some(bytes),
            ambiguous: false,
            next: Instant::now(),
            // Spread a burst of simultaneous arrivals across polls.
            delay: Duration::from_millis(300 + u64::from(id[0])),
            http: ureq::AgentBuilder::new().redirects(0).build(),
        }
    }

    pub fn sent(&self) -> bool {
        self.unsent.is_none()
    }

    pub fn advance(&mut self, base: &str) -> Observation {
        if Instant::now() < self.next {
            return if self.sent() { Observation::Unknown } else { Observation::Busy };
        }
        let http = self.http.clone();
        let result = self.step(|path, body| {
            let url = format!("{}{path}", base.trim_end_matches('/'));
            let req = http.post(&url).timeout(Duration::from_secs(6)).set("Content-Type", "application/json");
            let r = match req.send_bytes(body) {
                Ok(r) | Err(ureq::Error::Status(_, r)) => r,
                Err(_) => return None,
            };
            let status = r.status();
            use std::io::Read as _;
            let mut bytes = Vec::new();
            r.into_reader().take(4097).read_to_end(&mut bytes).ok()?;
            if bytes.len() > 4096 {
                return None;
            }
            Some((status, serde_json::from_slice(&bytes).ok()?))
        });
        let busy = matches!(result, Observation::Busy);
        self.next = Instant::now() + if busy { self.delay.max(Duration::from_secs(2)) } else { self.delay };
        self.delay = (self.delay * 2).min(Duration::from_secs(5));
        result
    }

    fn step(&mut self, send: impl FnOnce(&str, &[u8]) -> Option<(u16, Value)>) -> Observation {
        let original = self.unsent.take();
        let r = match &original {
            Some(bytes) => send("/swap", bytes),
            None => send(STATUS, json!({"receipt":self.receipt}).to_string().as_bytes()),
        };
        match r {
            Some((429, v))
                if original.is_some()
                    && v.as_object().is_some_and(|o| o.len() == 1)
                    && matches!(
                        v["error"].as_str(),
                        Some(
                            "swap queue busy"
                                | "too many actions from your address: wait some minutes"
                                | "too many from the network that your address is in: wait some minutes"
                                | "the network is busy: try again in a minute"
                                | "you are sending too much at once: wait until some of it is here"
                                | "too much is being sent here: try again in a minute"
                        )
                    ) =>
            {
                self.unsent = original;
                return Observation::Busy;
            }
            Some((202, v))
                if v.get("ok").is_none()
                    && v.get("error").is_none()
                    && v["pending"]["receipt"] == self.receipt
                    && v["pending"]["state"] == "received" =>
            {
                return Observation::Received;
            }
            Some((400, v))
                if !self.ambiguous
                    && v.get("ok").is_none()
                    && v.get("pending").is_none()
                    && v["receipt"] == self.receipt
                    && v["state"] == "rejected" =>
            {
                if let Some(e) = v["error"].as_str().filter(|s| !s.starts_with(MAY_HAVE_RUN)) {
                    return Observation::Rejected(e.into());
                }
            }
            Some((200, mut v))
                if v["receipt"] == self.receipt
                    && v["state"] == "included"
                    && v.get("error").is_none()
                    && v.get("pending").is_none()
                    && order_result(&v["ok"]) =>
            {
                if let Some(seq) = v["seq"].as_str().and_then(|s| s.parse::<u64>().ok()) {
                    return Observation::Included { seq, result: v["ok"].take() };
                }
            }
            _ => {}
        }
        self.ambiguous = true;
        Observation::Unknown
    }
}

#[cfg(test)]
mod tests;
