// SPDX-License-Identifier: AGPL-3.0-or-later
//! Nodes that can take each other's place: the producers behind a light client, and the nodes behind a front. While the first is away, or has begun again and is not ready, what was for it goes to the
//! next, and nobody who asks has to know which are up.
//!
//! **Who is asked.** Each node is looked at every [`EVERY`]: whether it answers, whether it is ready, and how many batches it shows. They are asked in the order that they are named in, but one that is away,
//! behind or not ready comes after those that are none of that ([`Nodes::order`]). A node that has bound its port and still reads its log takes connections and answers nothing: it counts as away.
//!
//! **An action runs once.** One that found nobody at the address was not heard there, and goes to the next. One that was sent and has no answer may have run. It goes to the next only where the ledger
//! itself takes the same bytes once ([`once`]), which is what each producer relies on when it passes an action on to all the others. What the next one refuses then may be refused because it ran, so its
//! sender is told [`MAY_HAVE_RUN`], and never that it was refused. Anything else is not sent again, and its sender is told the same.
//!
//! **How far.** Whoever was shown the state after a batch is not shown an older one where another node has it ([`Nodes::bar`]). A node can say that it has more batches than there are; of three nodes or
//! more what one says alone is not believed, so it draws nobody away from the others by that.

use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use bytes::Bytes;
use hyper::{Method, StatusCode, header};
use serde_json::{Value, json};

use crate::core::MAY_HAVE_RUN;
use crate::wire::MempoolAction;

/// How often each node is looked at.
const EVERY: Duration = Duration::from_millis(500);
/// How long it may take to say that it is there. That takes a node nothing, whatever it is at.
const HEALTH: Duration = Duration::from_secs(2);
/// And how it stands: its state machine may be in the middle of a batch.
const STANDS: Duration = Duration::from_secs(12);
/// So many looks in a row without an answer, and a node that takes connections is away.
const MISSED: u32 = 2;
/// Producers have a batch one after the other: one that is so many behind the others still goes on with them, and takes an action.
const ABREAST: u64 = 2;
/// What is said when no node had the request: it came to nothing, and may be sent again as it is.
pub const NOBODY: &str = "no node behind this one answers";
/// What a node without the faucet's key says to who asks it for a payment (`Draft::item` in `book.rs`).
pub(crate) const NO_FAUCET: &str = "this node has no faucet";

#[derive(Clone, Copy, Default)]
struct Seen {
    /// Before the first look it is taken to be there.
    away: bool,
    missed: u32,
    /// `None` until it said so.
    ready: Option<bool>,
    batches: Option<u64>,
}

/// What came of one request to one node.
enum Came {
    Answer(StatusCode, Bytes),
    /// The node had no part of it.
    Never(&'static str),
    /// The node may have it.
    Lost(&'static str),
}

pub struct Nodes {
    urls: Vec<String>,
    http: reqwest::Client,
    /// The largest answer that is taken.
    most: usize,
    seen: Mutex<Vec<Seen>>,
    /// The most batches that an answer had which was passed on.
    shown: AtomicU64,
    // A hint for read-only polling. Never changes where a keeper packet goes.
    swap_routes: Mutex<std::collections::BTreeMap<[u8; 32], (usize, std::time::Instant)>>,
}

/// Whether the ledger takes these bytes once, whichever node has them and however many do. Each producer passes these on to all the others by itself, so that two of them have one is nothing new.
pub fn once(a: &MempoolAction) -> bool {
    match a {
        // Its address is made of what is in it, and then there is an account there.
        MempoolAction::CreateAccount { .. } => true,
        // Signed for the account's nonce, which each of them moves. A change of key and what is done with the next key run together or not at all.
        MempoolAction::TransferOrExit { .. } | MempoolAction::ChangeKey { .. } | MempoolAction::Shield { .. } | MempoolAction::BountyFund { .. } | MempoolAction::FissionOrder { .. } => true,
        // A ticket opens one envelope. The payment inside has its nonce besides.
        MempoolAction::SealedGgEnvelope { .. } => true,
        // They spend notes, and a note's nullifier is taken once.
        MempoolAction::ShieldedExit { .. } | MempoolAction::ShieldedRenew { .. } | MempoolAction::PayWordOpen { .. } | MempoolAction::PayWordSettle { .. } | MempoolAction::ShieldedConsolidate { .. } => true,
        // The ledger does each transaction once, by its digest, and a message's is of all its bytes.
        MempoolAction::Message { .. } => true,
        // Its proof states the account's count, which the leg moves.
        MempoolAction::PortTurn { .. } => true,
        // Its payer signed for one count, and its address is taken once.
        MempoolAction::DeployProgram { .. } => true,
        // Its launch has a count, which each of them moves.
        MempoolAction::Launchpad { .. } => true,
        // Its escrow is there once.
        MempoolAction::FlowSelfSettle { .. } => true,
        // It spends a note too, and is in one sum. One that brings its opening for a keeper would be read by a second node.
        MempoolAction::FlowCurveOrder { keeper_cap_hex, .. } => keeper_cap_hex.is_none(),
        // The faucet's and the house's payments are signed by the node that has their key, and a second request is a second payment. An agent can be moved again. Of the others nobody has
        // said yet why once is all.
        _ => false,
    }
}

fn failure(why: &str) -> (StatusCode, Bytes) {
    (StatusCode::BAD_GATEWAY, json!({ "error": why }).to_string().into())
}

/// What the sender of an action is told that a node had and did not answer, as a producer says it of its own.
fn lost(why: &str) -> String {
    format!("{MAY_HAVE_RUN}: a node had it, and {why}. Look at the account before it is signed again.")
}

pub(crate) fn error_of(b: &[u8]) -> Option<String> {
    #[derive(serde::Deserialize)]
    struct Says {
        error: Option<String>,
    }
    serde_json::from_slice::<Says>(b).ok()?.error
}

/// Producers keep only recent batches. A light client may also have the
/// blind directory gateway. A producer ahead of it can answer /state but
/// return 404 for the public parameters. Keep other refusals, including 429.
fn served_by_some(path: &str, status: StatusCode) -> bool {
    (path == crate::net::blind_names::PARAMS && status == StatusCode::NOT_FOUND)
        || ["/light/batch/", "/studio/proof/"].iter().any(|p| path.starts_with(p))
}

fn number(v: &Value) -> Option<u64> {
    v.as_u64().or_else(|| v.as_str()?.parse().ok())
}

/// How many batches there were when this answer to a look at `path` was made, where it says so.
fn batches_in(path: &str, b: &[u8]) -> Option<u64> {
    #[derive(serde::Deserialize)]
    struct Of {
        batches: Option<Value>,
        seq: Option<Value>,
    }
    #[derive(serde::Deserialize)]
    struct Answer {
        ok: Option<Of>,
    }
    let path = path.split('?').next()?;
    let account = path.starts_with("/light/account/") || path.starts_with("/light/agent/");
    if !account && !matches!(path, "/state" | "/status") {
        return None;
    }
    let of = serde_json::from_slice::<Answer>(b).ok()?.ok?;
    // An account's is the number of the last one.
    if account { number(&of.seq?)?.checked_add(1) } else { number(&of.batches?) }
}

fn swap_id(body: &[u8]) -> Option<[u8; 32]> {
    if body.len() > 4096 { return None; }
    let v: Value = serde_json::from_slice(body).ok()?;
    let id = v.get("pending").unwrap_or(&v).get("receipt")?.as_str()?;
    let mut key = [0; 32];
    hex::decode_to_slice(id, &mut key).ok()?;
    Some(key)
}

impl Nodes {
    /// `urls`: in the order that they are asked in.
    pub fn new(urls: Vec<String>, http: reqwest::Client, most: usize) -> Arc<Self> {
        let seen = Mutex::new(vec![Seen::default(); urls.len()]);
        Arc::new(Nodes { urls, http, most, seen, shown: AtomicU64::new(0), swap_routes: Default::default() })
    }

    pub fn is_empty(&self) -> bool {
        self.urls.is_empty()
    }

    fn seen(&self) -> std::sync::MutexGuard<'_, Vec<Seen>> {
        self.seen.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Look at them for as long as somebody has them. One that has no other in its place is asked whatever is the matter with it, and nobody looks.
    pub fn watch(self: &Arc<Self>) {
        if self.urls.len() < 2 {
            return;
        }
        for i in 0..self.urls.len() {
            let (there, stands) = (Arc::downgrade(self), Arc::downgrade(self));
            tokio::spawn(async move {
                while let Some(n) = there.upgrade() {
                    n.is_there(i).await;
                    drop(n);
                    tokio::time::sleep(EVERY).await;
                }
            });
            tokio::spawn(async move {
                while let Some(n) = stands.upgrade() {
                    n.how_it_stands(i).await;
                    drop(n);
                    tokio::time::sleep(2 * EVERY).await;
                }
            });
        }
    }

    async fn is_there(&self, i: usize) {
        let r = self.http.get(format!("{}/health", self.urls[i])).timeout(HEALTH).send().await;
        let s = &mut self.seen()[i];
        match r {
            Ok(r) if r.status().is_success() => (s.away, s.missed) = (false, 0),
            Err(e) if e.is_timeout() && !e.is_connect() && !s.away => {
                s.missed += 1;
                s.away = s.missed >= MISSED;
            }
            _ => s.away = true,
        }
        if s.away {
            // It says anew how it stands when it is back.
            (s.ready, s.batches) = (Some(false), None);
        }
    }

    async fn how_it_stands(&self, i: usize) {
        if self.seen()[i].away {
            return;
        }
        let get = |path: &str| self.http.get(format!("{}{path}", self.urls[i])).timeout(STANDS).send();
        let ready = get("/ready").await.map(|r| r.status().is_success());
        let batches = match get("/status").await {
            Ok(r) if r.status().is_success() => self.whole(r).await.and_then(|b| batches_in("/status", &b)),
            _ => None,
        };
        let s = &mut self.seen()[i];
        if !s.away {
            (s.ready, s.batches) = (ready.ok().or(s.ready), batches.or(s.batches));
        }
    }

    /// The batches that a node has to show for its answer to be no older than one that was passed on.
    fn bar(&self) -> u64 {
        let mut said: Vec<u64> = self.seen().iter().filter(|s| !s.away).filter_map(|s| s.batches).collect();
        said.sort_unstable_by(|a, b| b.cmp(a));
        let believed = if self.urls.len() > 2 { said.get(1).or(said.first()) } else { said.first() };
        self.shown.load(Ordering::Relaxed).min(believed.copied().unwrap_or(u64::MAX))
    }

    /// Whom to ask, in this order. `slack`: so many batches too few are not behind.
    fn order(&self, slack: u64) -> Vec<usize> {
        let (bar, seen) = (self.bar(), self.seen());
        let mut all: Vec<usize> = (0..self.urls.len()).collect();
        all.sort_by_key(|i| {
            let s = seen[*i];
            (s.away, s.batches.is_some_and(|n| n.saturating_add(slack) < bar), s.ready == Some(false))
        });
        all
    }

    /// Who is asked first now, for whoever keeps a connection.
    pub fn first(&self) -> &str {
        &self.urls[self.order(0)[0]]
    }

    async fn whole(&self, mut r: reqwest::Response) -> Option<Bytes> {
        let mut out = Vec::new();
        loop {
            match r.chunk().await {
                Ok(Some(c)) if out.len() + c.len() <= self.most => out.extend_from_slice(&c),
                Ok(None) => return Some(out.into()),
                _ => return None,
            }
        }
    }

    /// Until node `i`, which was there, is away.
    async fn leaves(&self, i: usize) {
        if self.urls.len() < 2 || self.seen()[i].away {
            return std::future::pending().await;
        }
        while !self.seen()[i].away {
            tokio::time::sleep(EVERY / 5).await;
        }
    }

    async fn one(&self, i: usize, method: Method, path: &str, body: Bytes, wait: Duration) -> Came {
        const WENT: &str = "it went away before it answered";
        let req = self.http.request(method, format!("{}{path}", self.urls[i])).timeout(wait).header(header::CONTENT_TYPE, "application/json").body(body);
        let asked = async {
            let r = match req.send().await {
                Ok(r) => r,
                // One that did not take the connection has not had the request either.
                Err(e) if e.is_connect() => return Came::Never("it does not answer"),
                Err(e) if e.is_timeout() => return Came::Lost("it did not answer in time"),
                Err(_) => return Came::Lost(WENT),
            };
            let status = r.status();
            match self.whole(r).await {
                Some(b) if status == StatusCode::BAD_GATEWAY && error_of(&b).is_some_and(|e| e.starts_with(NOBODY)) => Came::Never("it finds no other"),
                Some(b) => Came::Answer(status, b),
                None => Came::Lost("its answer broke off"),
            }
        };
        tokio::select! {
            came = asked => came,
            () = self.leaves(i) => Came::Lost(WENT),
        }
    }

    /// Ask the first alone: what only it can answer, or the others are not to know.
    pub async fn only(&self, method: Method, path: &str, body: Bytes, wait: Duration) -> (StatusCode, Bytes) {
        let moves = method != Method::GET;
        // It may have its port already and answer nothing for as long as it reads its log.
        if self.seen()[0].away {
            return failure(&format!("{NOBODY}: the one that this is for is away"));
        }
        match self.one(0, method, path, body, wait).await {
            Came::Answer(s, b) => (s, b),
            Came::Never(e) => failure(&format!("{NOBODY}: {e}")),
            Came::Lost(e) if moves => failure(&lost(e)),
            Came::Lost(e) => failure(&format!("a node was asked, and {e}")),
        }
    }

    /// Ask for what moves nothing: of the first that has it, and shows no less than was shown before.
    pub async fn look(&self, path: &str, wait: Duration) -> (StatusCode, Bytes) {
        let (mut why, mut older, mut trouble) = (NOBODY.to_string(), None::<(u64, StatusCode, Bytes)>, None);
        for i in self.order(0) {
            match self.one(i, Method::GET, path, Bytes::new(), wait).await {
                // It is the node's own trouble, or it does not have the ledger yet, or not what another keeps for longer.
                Came::Answer(status, b) if status.is_server_error() || !status.is_success() && (served_by_some(path, status) || error_of(&b).is_some_and(|e| e.starts_with(crate::health::LACKS))) => {
                    trouble.get_or_insert((status, b));
                }
                Came::Answer(status, b) => {
                    let has = batches_in(path, &b);
                    if let Some(n) = has.filter(|n| *n < self.bar()) {
                        if older.as_ref().is_none_or(|o| o.0 < n) {
                            older = Some((n, status, b));
                        }
                        continue;
                    }
                    self.shown.fetch_max(has.unwrap_or(0), Ordering::Relaxed);
                    return (status, b);
                }
                Came::Never(e) | Came::Lost(e) => why = format!("{NOBODY}: {e}"),
            }
        }
        older.map(|(_, status, b)| (status, b)).or(trouble).unwrap_or_else(|| failure(&why))
    }

    /// Stop at the first node that may have seen the packet. A second
    /// producer rejecting it would say nothing about the first. Only a
    /// definite non-delivery of an unopened packet allows another attempt.
    pub async fn submit_swap(&self, path: &str, body: Bytes, pinned: bool) -> (StatusCode, Bytes) {
        let send = async {
            let order = if pinned { vec![0] } else { self.order(ABREAST) };
            for i in order {
                if i >= self.urls.len() { break; }
                match self.one(i, Method::POST, path, body.clone(), Duration::from_secs(3)).await {
                    Came::Never(_) => continue,
                    Came::Lost(e) => return failure(&lost(e)),
                    Came::Answer(status, b) => {
                        if let Some(id) = swap_id(&b) {
                            let mut routes = self.swap_routes.lock().unwrap_or_else(|e| e.into_inner());
                            routes.retain(|_, (_, at)| at.elapsed() < Duration::from_secs(3600));
                            if routes.len() >= 2048 {
                                if let Some(k) = routes.iter().min_by_key(|(_, (_, at))| *at).map(|(k, _)| *k) {
                                    routes.remove(&k);
                                }
                            }
                            routes.insert(id, (i, std::time::Instant::now()));
                        }
                        return (status, b);
                    }
                }
            }
            failure(NOBODY)
        };
        tokio::time::timeout(Duration::from_secs(4), send).await.unwrap_or_else(|_| failure(&lost("no swap receipt in time")))
    }

    /// This can send only a 32-byte digest, never an order. Look first
    /// where it went. A lost first response or a restarted gateway has no
    /// route hint, so continue past unknowns within a single time budget.
    pub async fn swap_status(&self, body: Bytes) -> (StatusCode, Bytes) {
        let Some(id) = crate::net::swap::lookup(&body) else {
            return (StatusCode::BAD_REQUEST, Bytes::from_static(br#"{"error":"expected a swap receipt"}"#));
        };
        let pinned = self.swap_routes.lock().unwrap_or_else(|e| e.into_inner()).get(&id)
            .filter(|(_, at)| at.elapsed() < Duration::from_secs(3600)).map(|(i, _)| *i);
        let mut order = self.order(ABREAST);
        order.sort_by_key(|i| Some(*i) != pinned);
        let ask = async {
            for i in order {
                let Came::Answer(status, b) = self.one(i, Method::POST, crate::net::swap::STATUS, body.clone(), Duration::from_secs(1)).await else { continue };
                if swap_id(&b) != Some(id) { continue; }
                let Ok(v) = serde_json::from_slice::<Value>(&b) else { continue };
                if status == StatusCode::OK && v["state"] == "included" && crate::net::swap::order_result(&v["ok"])
                    || status == StatusCode::ACCEPTED && v["pending"]["state"] == "received"
                    || status == StatusCode::BAD_REQUEST && v["state"] == "rejected" && pinned == Some(i)
                {
                    return Some((status, b));
                }
            }
            None
        };
        tokio::time::timeout(Duration::from_secs(2), ask).await.ok().flatten().unwrap_or_else(|| {
            (StatusCode::ACCEPTED, json!({"pending":{"receipt":hex::encode(id),"state":"unknown"}}).to_string().into())
        })
    }

    /// Hand in an action. `again`: whether the ledger takes these bytes once ([`once`]), which is asked only when an answer is lost.
    pub async fn act(&self, path: &str, body: Bytes, wait: Duration, again: impl Fn() -> bool) -> (StatusCode, Bytes) {
        let (mut nobody, mut gone) = (NOBODY.to_string(), None);
        for i in self.order(ABREAST) {
            match self.one(i, Method::POST, path, body.clone(), wait).await {
                Came::Never(e) => nobody = format!("{NOBODY}: {e}"),
                Came::Lost(e) if !again() => return failure(&lost(e)),
                Came::Lost(e) => gone = Some(e),
                // A node that stops says the same to those whose action it has and to those whose action it has not.
                Came::Answer(StatusCode::SERVICE_UNAVAILABLE, _) if again() => gone = Some("it stopped"),
                Came::Answer(status, b) => {
                    // Whoever hears that it was refused signs another in its place, or forgets what it kept for it, and this one may have run where nobody said so.
                    return match gone.zip(error_of(&b).filter(|e| !e.starts_with(MAY_HAVE_RUN))) {
                        Some((g, e)) => failure(&format!("{} Here it is refused: {e}", lost(g))),
                        None => (status, b),
                    };
                }
            }
        }
        failure(&gone.map_or(nobody, lost))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use std::net::SocketAddr;

    use http_body_util::BodyExt as _;
    use tokio::net::TcpListener;

    use crate::front::listen;
    use crate::net::reply;

    const WAIT: Duration = Duration::from_secs(20);

    fn http() -> reqwest::Client {
        reqwest::Client::builder().connect_timeout(Duration::from_secs(2)).no_proxy().build().unwrap()
    }

    fn url(at: SocketAddr) -> String {
        format!("http://{at}")
    }

    /// A node that shows `batches` and answers every action with `says`, and the actions that it had. With no word for them it hangs up on each once it has read it.
    async fn node(batches: u64, says: Option<(u16, &'static str)>) -> (String, Arc<Mutex<Vec<Bytes>>>) {
        let (l, had) = (TcpListener::bind("127.0.0.1:0").await.unwrap(), Arc::<Mutex<Vec<Bytes>>>::default());
        let (at, kept) = (url(l.local_addr().unwrap()), had.clone());
        tokio::spawn(listen(l, 64, move |_, req| {
            let had = kept.clone();
            async move {
                if req.method() == Method::GET {
                    let v = match req.uri().path() {
                        "/state" | "/status" => json!({ "ok": { "batches": batches.to_string() } }),
                        _ => json!({ "ok": {} }),
                    };
                    return reply(StatusCode::OK, v.to_string().into_bytes(), true);
                }
                let b = req.into_body().collect().await.unwrap().to_bytes();
                had.lock().unwrap().push(b);
                // The connection is dropped with the task.
                let (status, text) = says.unwrap_or_else(|| panic!("this node goes away with what it was given, as the test wants"));
                reply(StatusCode::from_u16(status).unwrap(), text.as_bytes().to_vec(), true)
            }
        }));
        (at, had)
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn swap_loss_does_not_repeat_a_packet_or_turn_into_another_producers_refusal() {
        let (a, had_a) = node(1, None).await;
        let (b, had_b) = node(1, NO).await;
        let nodes = Nodes::new(vec![a, b], http(), 4096);
        for pinned in [false, true] {
            let body = Bytes::from_static(b"one signed packet");
            let (s, r) = nodes.submit_swap("/swap", body, pinned).await;
            assert_eq!(s, 502);
            assert!(said(&r).starts_with(MAY_HAVE_RUN));
        }
        assert_eq!(had_a.lock().unwrap().len(), 2);
        assert!(had_b.lock().unwrap().is_empty());
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn swap_status_follows_exact_bytes_after_route_change() {
        const PENDING: &str = r#"{"pending":{"receipt":"abababababababababababababababababababababababababababababababab","state":"received"}}"#;
        let (a, had_a) = node(1, NO).await;
        let (b, had_b) = node(2, Some((202, PENDING))).await;
        let nodes = Nodes::new(vec![a,b], http(), 4096);
        nodes.seen()[0].away = true;
        let packet = Bytes::from_static(b"{  \"spend\":\"01\" }");
        let (s, r) = nodes.submit_swap("/swap", packet.clone(), false).await;
        assert_eq!(s, 202);
        assert_eq!(r.as_ref(), PENDING.as_bytes());
        nodes.seen()[0].away = false;
        let query: Bytes = json!({"receipt":"ab".repeat(32)}).to_string().into();
        assert_eq!(nodes.swap_status(query.clone()).await, (s,r));
        assert!(had_a.lock().unwrap().is_empty());
        assert_eq!(*had_b.lock().unwrap(), vec![packet, query]);
        assert_eq!(nodes.swap_status(Bytes::from_static(b"{}")).await.0, 400);
        assert_eq!(had_b.lock().unwrap().len(), 2);
    }

    /// An address where nobody listens.
    async fn nobody() -> String {
        url(TcpListener::bind("127.0.0.1:0").await.unwrap().local_addr().unwrap())
    }

    fn said(b: &[u8]) -> String {
        error_of(b).unwrap_or_default()
    }

    const RAN: Option<(u16, &str)> = Some((200, r#"{"ok":{"seq":7}}"#));
    const NO: Option<(u16, &str)> = Some((400, r#"{"error":"the signature is of another nonce"}"#));

    /// What a node had and did not answer goes to the next as it was signed, and a refusal there is none: it may be refused because it ran.
    #[tokio::test(flavor = "multi_thread")]
    async fn a_lost_action_is_sent_again_as_it_was_and_never_said_to_be_refused() {
        let body = Bytes::from_static(b"signed once");
        for (next, status, tells) in [(RAN, 200, ""), (NO, 502, "Here it is refused: the signature is of another nonce")] {
            let ((a, had_a), (b, had_b)) = (node(1, None).await, node(1, next).await);
            let (s, r) = Nodes::new(vec![a, b], http(), 1 << 20).act("/submit", body.clone(), WAIT, || true).await;
            assert_eq!(s.as_u16(), status);
            assert_eq!((&*had_a.lock().unwrap(), &*had_b.lock().unwrap()), (&vec![body.clone()], &vec![body.clone()]));
            assert!(said(&r).ends_with(tells) && (tells.is_empty() || said(&r).starts_with(MAY_HAVE_RUN)), "{}", said(&r));
        }
        // Nobody else is there to ask.
        let (s, r) = Nodes::new(vec![node(1, None).await.0, nobody().await], http(), 1 << 20).act("/submit", body.clone(), WAIT, || true).await;
        assert!(s == 502 && said(&r).starts_with(MAY_HAVE_RUN), "{}", said(&r));
        // One that would run twice goes nowhere else.
        let ((a, had_a), (b, had_b)) = (node(1, None).await, node(1, RAN).await);
        let (s, r) = Nodes::new(vec![a, b], http(), 1 << 20).act("/faucet", body, WAIT, || false).await;
        assert!(s == 502 && said(&r).starts_with(MAY_HAVE_RUN), "{}", said(&r));
        assert_eq!((had_a.lock().unwrap().len(), had_b.lock().unwrap().len()), (1, 0));
    }

    /// What found nobody at the first address was heard by nobody there: whatever it is it goes on, and what the next one says of it is so.
    #[tokio::test(flavor = "multi_thread")]
    async fn what_nobody_had_goes_on_and_a_refusal_is_one() {
        for (next, status, tells) in [(RAN, 200, ""), (NO, 400, "the signature is of another nonce")] {
            let (b, had) = node(1, next).await;
            let (s, r) = Nodes::new(vec![nobody().await, b], http(), 1 << 20).act("/faucet", Bytes::from_static(b"x"), WAIT, || false).await;
            assert_eq!((s.as_u16(), said(&r).as_str(), had.lock().unwrap().len()), (status, tells, 1));
        }
        let (s, r) = Nodes::new(vec![nobody().await, nobody().await], http(), 1 << 20).act("/submit", Bytes::new(), WAIT, || true).await;
        assert!(s == 502 && said(&r).starts_with(NOBODY), "{}", said(&r));
        // A light client that says so of its producers has not had it run either.
        let (a, _) = node(1, Some((502, r#"{"error":"no node behind this one answers: it does not answer"}"#))).await;
        let (s, _) = Nodes::new(vec![a, node(1, RAN).await.0], http(), 1 << 20).act("/faucet", Bytes::new(), WAIT, || false).await;
        assert_eq!(s, 200);
    }

    #[tokio::test]
    async fn a_producer_without_a_directory_gateway_does_not_hide_the_parameters() {
        use crate::net::blind_names::PARAMS;
        let producer = async |status| {
            let l = TcpListener::bind("127.0.0.1:0").await.unwrap();
            let at = url(l.local_addr().unwrap());
            tokio::spawn(listen(l, 8, move |_, _| async move {
                reply(status, br#"{"error":"no such directory service"}"#.to_vec(), true)
            }));
            at
        };
        let gateway = node(5, None).await.0;
        let ahead = producer(StatusCode::NOT_FOUND).await;
        let n = Nodes::new(vec![gateway.clone(), ahead.clone()], http(), 4096);
        n.seen()[0].batches = Some(5);
        n.seen()[1].batches = Some(6);
        n.shown.store(6, Ordering::Relaxed);
        assert_eq!(n.first(), ahead);
        let (status, answer) = n.look(PARAMS, WAIT).await;
        assert_eq!(status, StatusCode::OK);
        assert_eq!(answer.as_ref(), br#"{"ok":{}}"#);
        assert_eq!(n.look("/names", WAIT).await.0, StatusCode::NOT_FOUND);
        let missing = Nodes::new(vec![ahead], http(), 4096);
        assert_eq!(missing.look(PARAMS, WAIT).await.0, StatusCode::NOT_FOUND);
        let busy = producer(StatusCode::TOO_MANY_REQUESTS).await;
        let limited = Nodes::new(vec![busy, gateway], http(), 4096);
        assert_eq!(limited.look(PARAMS, WAIT).await.0, StatusCode::TOO_MANY_REQUESTS);
    }

    /// Whoever was shown a state is not shown an older one by a node that began again; and one node's word for a number that no other has draws nobody to it.
    #[tokio::test(flavor = "multi_thread")]
    async fn nobody_is_shown_less_than_before_and_one_liar_is_not_believed() {
        let shows = async |n: &Arc<Nodes>| batches_in("/state", &n.look("/state", WAIT).await.1).unwrap();
        let known = async |n: &Arc<Nodes>| for i in 0..n.urls.len() { n.is_there(i).await; n.how_it_stands(i).await; };
        let (old, new, also) = (node(5, RAN).await.0, node(9, RAN).await.0, node(9, RAN).await.0);
        let n = Nodes::new(vec![old.clone(), new.clone(), also.clone()], http(), 1 << 20);
        known(&n).await;
        // The first is first until somebody saw more than it has.
        assert_eq!(shows(&n).await, 5);
        n.shown.store(9, Ordering::Relaxed);
        assert_eq!((shows(&n).await, n.first()), (9, new.as_str()));
        // Where they were not looked at yet, the answer says it.
        let fresh = Nodes::new(vec![old.clone(), new.clone(), also.clone()], http(), 1 << 20);
        fresh.shown.store(9, Ordering::Relaxed);
        assert_eq!(shows(&fresh).await, 9);
        // An answer that is older is better than none.
        let alone = Nodes::new(vec![old.clone(), nobody().await, nobody().await], http(), 1 << 20);
        alone.shown.store(9, Ordering::Relaxed);
        assert_eq!(shows(&alone).await, 5);

        let liar = node(1 << 60, RAN).await.0;
        let n = Nodes::new(vec![new.clone(), also, liar], http(), 1 << 20);
        known(&n).await;
        n.shown.store(1 << 60, Ordering::Relaxed);
        assert_eq!((shows(&n).await, n.first()), (9, new.as_str()));
    }

    /// A node that has its port and answers nothing, as one that starts, holds up nobody for longer than it takes to see that, and is the last to be asked from then on.
    #[tokio::test(flavor = "multi_thread")]
    async fn a_node_that_starts_holds_nobody_up() {
        let starts = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let ((b, had), at) = (node(3, RAN).await, url(starts.local_addr().unwrap()));
        let n = Nodes::new(vec![at, b.clone()], http(), 1 << 20);
        n.watch();
        let begun = std::time::Instant::now();
        let (looked, acted) = tokio::join!(n.look("/state", Duration::from_secs(300)), n.act("/submit", Bytes::from_static(b"x"), Duration::from_secs(300), || true));
        assert!(looked.0 == 200 && acted.0 == 200 && begun.elapsed() < Duration::from_secs(15), "{:?}", begun.elapsed());
        assert_eq!(n.first(), b);
        let begun = std::time::Instant::now();
        assert_eq!(n.act("/submit", Bytes::from_static(b"y"), WAIT, || true).await.0, 200);
        assert!(begun.elapsed() < Duration::from_secs(2), "{:?}", begun.elapsed());
        // What only the first can answer is not waited for either, and goes to no other.
        let (s, r) = n.only(Method::POST, "/quote", Bytes::from_static(b"z"), Duration::from_secs(300)).await;
        assert!(s == 502 && said(&r).starts_with(NOBODY) && begun.elapsed() < Duration::from_secs(2), "{}", said(&r));
        assert_eq!(had.lock().unwrap().len(), 2);
    }

    /// A payment that a producer makes, which it keeps from the others, and what a second node would read, are not sent again.
    #[test]
    fn what_a_second_node_would_pay_again_or_read_is_not_sent_again() {
        let a = |v: Value| serde_json::from_value::<MempoolAction>(v).unwrap();
        assert!(once(&a(json!({ "kind": "sealed_gg_envelope", "envelope_wire_hex": "" }))));
        assert!(once(&a(json!({ "kind": "create_account", "vk": [1, 2, 3, 4], "commitment": [0, 0, 0, 0], "signer_pubkey_hex": null }))));
        for v in [json!({ "kind": "shielded_faucet", "payment_address_hex": "" }), json!({ "kind": "reserve_blind_ticket", "payer_hex": "", "signature_hex": "" })] {
            assert!(!once(&a(v.clone())), "{v}");
        }
    }
}
