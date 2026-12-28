// SPDX-License-Identifier: AGPL-3.0-or-later
//! HTTP/JSON-RPC and WebSocket transport that drives a [`NodeCore`].
//!
//! The state machine runs on a thread of its own and takes events from one bounded queue, so no lock is held while a batch is
//! checked. Prover attribution is committed on this thread. Messages go by two ordered queues a peer ([`is_bulk`]), L1 transactions and
//! observations by one L1 thread (so a snapshot is never older than the one before it), proofs by one prover thread. Proofs that others sent are
//! checked by threads of their own ([`panzk_zkvm::checked`]), each once: what they are in waits for that, and votes and ticks do not. How much one address
//! may have in line is counted at the front ([`crate::front`]) or, for a member outside, here at its socket.
//!
//! **Peers.** A message is a `POST /peer` of `{"from": PeerId, "msg": WireMsg}`. What the receiver's state machine answers its sender
//! at once goes back in the response, and the sender takes it as a message of that peer. So a peer that nobody can connect to, such
//! as a prover behind a NAT, gets its jobs in the answers to its polls. `from` is what the sender says: votes, headers, releases and
//! promises carry their own signatures, and `auth_token` keeps strangers from the endpoint. Who has a seat of the committee and is not the operator signs what it sends ([`crate::peers`]).
//!
//! **Provers outside.** `GET /v1/prover/lease` and `POST /v1/prover/submit`, signed by the prover's key, which may be any ([`crate::prove`]).
//!
//! **Wallets.** `/network`, `/state`, `/next`, `/quote`, `/faucet`, `/swap`, `/renew` and `/exit` take and give the JSON of the Solana² Cipherclerk and the
//! web desk: bytes in hex (see [`state_light`] for large packages), 64-bit numbers in decimal strings, `{"ok": …}` or `{"error": "…"}`. A light client passes what
//! changes the ledger on to the sequencer and answers the rest itself.
//!
//! **Credentials.** What the ledger's doors have is under `/credentials` ([`crate::doors`]). Whoever wants to be enrolled or paid is passed on to the node with the issuer ([`crate::credentials`]).
//!
//! **Operators.** `/health` answers while the process runs, `/ready` when it can do its work and otherwise with 503 and why ([`crate::health`]), `/status`
//! says how it stands, and `/metrics` says it to Prometheus.

use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::hash::{Hash as _, Hasher as _};
use std::convert::Infallible;
use std::net::{IpAddr, SocketAddr};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::mpsc as std_mpsc;
use std::sync::{Arc, Mutex, RwLock};
use std::time::{Duration, Instant};

use bytes::Bytes;
use ed25519_dalek::SigningKey;
use futures_util::{SinkExt as _, StreamExt as _};
use http_body_util::{BodyExt as _, Full, LengthLimitError, Limited};
use hyper::body::Incoming;
use hyper::header::{self, HeaderMap, HeaderValue};
use hyper::service::service_fn;
use hyper::{Method, Request, Response, StatusCode};
use hyper_util::rt::{TokioIo, TokioTimer};
use panzk_zkvm::solana_squared::step::{Root, step_book};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use tokio::net::TcpListener;
use tokio::sync::{Semaphore, broadcast, mpsc, oneshot, watch};
use tokio::task::JoinSet;
use tokio_tungstenite::WebSocketStream;
use tokio_tungstenite::tungstenite::Message;
use tokio_tungstenite::tungstenite::handshake::derive_accept_key;
use tokio_tungstenite::tungstenite::protocol::{Role, WebSocketConfig};

use crate::config::{NetworkManifest, RoleConfig, RoleKind};
use crate::core::{BroadcastTarget, Checks, Making, NodeCore, NodeEffect, NodeIn, execute_prover_job};
use crate::health::{Alarms, L1Watch, metrics, unready};
use crate::l1_snapshot::L1Desk;
use crate::l1::{L1Action, L1Adapter as _, SolanaRpcL1Client};
use crate::names_desk::No;
use crate::rehearse_config::Part;
use crate::studio_desk::{Proofs, is_process};
use crate::{front, peers, upstream};
use crate::prove::{self, Asker, Lease, Outsiders};
use crate::prover_market::Event;
use crate::seats::{Holder, Sitting};
use crate::terms::KeyJob;
use crate::wire::{DoorsQuery, MempoolAction, PeerId, ProverJob, ProverOutput, RpcRequest, RpcResponse, ShieldedRecordWire, WireMsg, WsEvent};

#[path = "peer_frame.rs"]
mod frame;
pub mod state_light;
pub use frame::Receiver;
#[path = "flow_collection.rs"]
mod flow_collection;
pub mod swap;

/// The largest request body: a `.zolean` certificate or a batch's proofs, in hex.
pub const MAX_BODY: usize = 16 << 20;
/// The largest message of a peer: a batch for its members has the actions as they were sent and the proofs made of them, in hex.
pub const MAX_PEER_BODY: usize = 64 << 20;
/// The largest answer taken from a peer.
const MAX_REPLY: usize = 64 << 20;
/// How often a prover outside that waits for a job is looked for one.
const LEASE_POLL: Duration = Duration::from_millis(250);
/// Threads that check proofs, at most.
const CHECKERS: usize = 4;
/// Events that wait for the state machine before senders wait.
const CORE_QUEUE: usize = 1_024;
/// Messages that wait in one queue of a peer. More are dropped, as a network would: the protocol's timers send again.
const PEER_QUEUE: usize = 1_024;
/// A message that waited so long for the ones before it is not sent. What it says is of a round that is over, and one to a peer that is away is lost sooner: whoever lacks something asks for it.
const STALE: Duration = Duration::from_secs(10);
/// How often a node says of a peer that it is behind.
const SAYS_BEHIND: Duration = Duration::from_secs(10);
const MAX_CONNECTIONS: usize = 1_024;
const HEADER_TIMEOUT: Duration = Duration::from_secs(10);
const BODY_TIMEOUT: Duration = Duration::from_secs(60);
/// How long a request may wait for the batch it is in.
pub(crate) const ANSWER_TIMEOUT: Duration = Duration::from_secs(300);
/// How often a node with the issuer looks whether it has something to say.
const SPEAKS: Duration = Duration::from_secs(5);
const CONNECT_TIMEOUT: Duration = Duration::from_secs(2);
/// Tries of one message to a peer that does not answer the connection.
const TRIES: u32 = 4;
/// How long a state machine that checks a batch may take to say how it stands.
const STATUS_TIMEOUT: Duration = Duration::from_secs(10);
/// How long a gateway waits to see a batch that the sequencer says is settled.
const CATCH_UP: Duration = Duration::from_secs(20);

// --- The state machine's thread ---

/// Who waits for what the state machine answers a peer.
struct PeerReply {
    tx: oneshot::Sender<Result<Vec<WireMsg>, String>>,
    /// Present only for a signed proof submission. Travels with the reply
    /// through each round of deferred checks.
    prover: Option<Asker>,
}

enum CoreCmd {
    Event(NodeIn),
    Peer { from: PeerId, msg: WireMsg, reply: PeerReply },
    Rpc { req: RpcRequest, reply: oneshot::Sender<RpcResponse> },
    AgentOpening { key: Root, reply: oneshot::Sender<RpcResponse> },
    Stop,
}

struct Listener {
    tx: oneshot::Sender<RpcResponse>,
    gossiped: bool,
}

impl Listener {
    fn answer(self, response: RpcResponse) {
        // Even a plain later refusal from this producer says nothing
        // about another producer that already received the same order.
        let response = match response {
            RpcResponse::Err(e) if self.gossiped && !e.starts_with(crate::core::MAY_HAVE_RUN) =>
                RpcResponse::Err(format!("{}: other producers have this order", crate::core::MAY_HAVE_RUN)),
            other => other,
        };
        let _ = self.tx.send(response);
    }
}

/// What [`NodeEffect`]s are carried out with. Proofs wait for local storage.
struct Effects {
    role: RoleKind,
    /// The key that this node's stake signs with.
    #[cfg(feature = "liars")]
    stakes_key: Option<SigningKey>,
    me: PeerId,
    committee: Vec<u32>,
    producers: u32,
    watchtowers: u32,
    outboxes: HashMap<PeerId, Queue>,
    seats: Seated,
    ws: broadcast::Sender<WsEvent>,
    alarms: Arc<Alarms>,
    l1: std_mpsc::Sender<L1Action>,
    look: Arc<AtomicBool>,
    prover: std_mpsc::Sender<ProverJob>,
    /// The thread that proves a batch for its members, beside a long proof on the other.
    batch_prover: std_mpsc::Sender<ProverJob>,
    slots: std_mpsc::Sender<Box<Making>>,
    /// A member's keys of an epoch, and those of a slab of tickets.
    keys: [std_mpsc::Sender<Box<KeyJob>>; 2],
    checks: std_mpsc::Sender<(u64, Checks)>,
    till: Option<Box<dyn Fn(crate::prover_market::Event<u32>, Option<crate::prove::Asker>) -> Result<(), String> + Send + Sync>>,
    /// Peers that wait for the answer to a message whose proofs are being checked, by the number of the checks.
    unchecked: HashMap<u64, (PeerId, PeerReply)>,
    pending: HashMap<u64, Listener>,
}

/// A message to one peer or to several, which share it. The first that sends it writes it, and from then on only what was written is kept. One
/// with orders by reference ([`frame`]) keeps its source as well, for a peer that lacks some of them.
struct Said {
    /// Whether it goes by the queue of [`is_bulk`].
    bulk: bool,
    /// [`says`].
    says: Option<Says>,
    body: Mutex<Body>,
}

enum Body {
    Msg(WireMsg),
    Written(Result<Bytes, String>),
    // Keep the cheap shared payload handles until the last recipient has
    // either acknowledged its references or fetched what was missing.
    Framed(WireMsg, Bytes),
    Fetch(Bytes),
}

impl Said {
    fn new(msg: WireMsg) -> Arc<Self> {
        Arc::new(Said { bulk: is_bulk(&msg), says: says(&msg), body: Mutex::new(Body::Msg(msg)) })
    }

    /// The body of `POST /peer`. Its signature is another for each peer, and is no part of it.
    fn body(&self, from: PeerId) -> Result<Bytes, String> {
        let mut b = self.body.lock().unwrap_or_else(|e| e.into_inner());
        let written = match &*b {
            Body::Written(w) => return w.clone(),
            Body::Framed(_, bytes) | Body::Fetch(bytes) => return Ok(bytes.clone()),
            Body::Msg(msg @ (WireMsg::FetchBody { .. } | WireMsg::SampleDa { .. })) => {
                let bytes = Self::json(from, msg)?;
                *b = Body::Fetch(bytes.clone());
                return Ok(bytes);
            }
            Body::Msg(msg) if frame::hot(msg) => {
                let bytes = frame::encode(Some(from), vec![msg.clone()], frame::Include::References)?;
                let Body::Msg(msg) = std::mem::replace(&mut *b, Body::Written(Ok(Bytes::new()))) else { unreachable!() };
                *b = Body::Framed(msg, bytes.clone());
                return Ok(bytes);
            }
            Body::Msg(msg) => Self::json(from, msg),
        };
        *b = Body::Written(written.clone());
        written
    }

    fn json(from: PeerId, msg: &WireMsg) -> Result<Bytes, String> {
        let b = serde_json::to_vec(&peers::Out { from, msg }).map_err(|e| e.to_string())?;
        if b.len() > MAX_PEER_BODY {
            return Err("legacy peer message too large".into());
        }
        Ok(b.into())
    }

    fn retry(&self, from: PeerId, include: Option<(frame::Include<'_>, bool)>) -> Result<Bytes, String> {
        let b = self.body.lock().unwrap_or_else(|e| e.into_inner());
        let Body::Framed(msg, _) = &*b else { return Err("no retry for this message".into()) };
        match include {
            Some((how, v2)) => frame::encode_version(Some(from), vec![msg.clone()], how, v2),
            None => Self::json(from, msg),
        }
    }
}

/// What waits to be sent to a peer, each with when it was said, and how many did not fit: what a round is made of, and what [`is_bulk`].
#[derive(Clone)]
struct Queue {
    tx: [mpsc::Sender<Waits>; 2],
    lost: Arc<[AtomicU64; 2]>,
    /// What waits, or was sent and has no answer yet.
    there: Arc<Mutex<HashSet<Says>>>,
}

type Waits = (Instant, Arc<Said>, Option<Place>);

/// A two-gear proposal may be retried several times while the peer is
/// still checking the first copy. Keep distinct evidence in the same
/// round independent. Large public and availability payloads are shared.
#[derive(Clone, PartialEq, Eq)]
struct Says {
    key: (u8, u64, u64),
    proposal: Option<Arc<ProposalCall>>,
}

#[derive(PartialEq, Eq)]
struct ProposalCall {
    block: String,
    body: Option<crate::wire::BodyWire>,
    polka: Option<String>,
    reports: Vec<crate::wire::ViewWord>,
    signature: String,
}

impl std::hash::Hash for Says {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        // Compare the complete call on a match, without hashing a
        // multi-megabyte body for each recipient and every retry.
        self.key.hash(h);
    }
}

/// A member checks the proofs of a batch for as long as it takes, twenty seconds for five private orders, and is asked for its word of it twice a second, with a strip of 19 MB each time.
/// One of each is enough: another is taken when that one was answered, or was too old to be sent.
fn says(m: &WireMsg) -> Option<Says> {
    let key = match m {
        WireMsg::ProposeBlock { number, round, block_hex, body, polka_hex, proof: Some(proof) } => {
            return Some(Says {
                key: (4, *number, *round),
                proposal: Some(Arc::new(ProposalCall {
                    block: block_hex.clone(), body: body.clone(), polka: polka_hex.clone(),
                    reports: proof.reports.clone(), signature: proof.signature_hex.clone(),
                })),
            });
        }
        WireMsg::PublishDaStrip { seq, .. } => (0, *seq, 0),
        WireMsg::CertifySettledBatch { at_seq, .. } => (1, *at_seq, 0),
        WireMsg::RequestTicketRelease { batch_wire_hex, public_hex, .. } => {
            let mut h = std::hash::DefaultHasher::new();
            batch_wire_hex.hash(&mut h);
            (2, h.finish(), public_hex.is_some().into())
        }
        WireMsg::FetchTicketColumn { slab, ticket, of } => (3, u64::from(*slab) << 32 | u64::from(*ticket), of.map_or(0, |m| 1 + u64::from(m))),
        _ => return None,
    };
    Some(Says { key, proposal: None })
}

/// The place of a message in [`Queue::there`], for as long as it is in the queue or with its peer.
struct Place(Arc<Mutex<HashSet<Says>>>, Says);

impl Drop for Place {
    fn drop(&mut self) {
        self.0.lock().unwrap_or_else(|e| e.into_inner()).remove(&self.1);
    }
}

impl Queue {
    fn put(&self, at: Instant, msg: Arc<Said>) {
        let of = usize::from(msg.bulk);
        let place = if let Some(s) = &msg.says {
            if !self.there.lock().unwrap_or_else(|e| e.into_inner()).insert(s.clone()) {
                return;
            }
            Some(Place(self.there.clone(), s.clone()))
        } else {
            None
        };
        if self.tx[of].try_send((at, msg, place)).is_err() {
            self.lost[of].fetch_add(1, Ordering::Relaxed);
        }
    }
}

/// What no round waits for and takes long: it is large, or its answer is, or a peer answers it when it has checked its proofs, or it is one of thousands, as the questions for tickets' keys
/// are that a member answers when it has made them. It has a queue of its own, or a vote behind it would come when its round is over. A proposal is none, however large: a certificate that overtook what it is of would have its member ask for the chain.
/// Nor is a request to open a batch, which would wait here for the batch before it to be settled.
fn is_bulk(m: &WireMsg) -> bool {
    use WireMsg::*;
    matches!(
        m,
        CertifySettledBatch { .. } | PublishDaStrip { .. } | SampleDa { .. } | DaSampleReply { .. } | OpenedBatch { .. } | FetchOpened { .. } | GossipAction { .. }
            | ChainBlocks { .. } | FetchChain { .. } | BatchBody { .. } | FetchBody { .. } | FetchWhole { .. } | StatePart { .. } | FetchStatePart { .. }
            | Statements { .. } | FetchStatements { .. } | Handoffs { .. } | FetchHandoffs { .. } | AdmissionReply { .. } | FetchAdmission { .. }
            | ProverJobAssigned { .. } | SubmitProverOutput { .. } | PollProverJob { .. } | PollBatchProof { .. } | FetchTicketColumn { .. } | TicketColumn { .. }
            | FetchWindowColumns { .. } | WindowColumns { .. } | FetchSealedEntry { .. } | SealedEntry { .. }
    )
}

/// Where the members' nodes are, and who speaks for them.
struct Seated {
    /// The members' queues at the addresses of the manifest, and the seats that went to addresses of their own.
    first: HashMap<PeerId, Queue>,
    at: HashMap<u32, Holder>,
    known: Known,
    /// With a client that goes to addresses which others name ([`peers::client`]).
    opens: Opens,
    /// Solana is on this machine, and then the members may be too.
    local: bool,
    rt: tokio::runtime::Handle,
}

/// The keys whose signatures a node takes, and whom each speaks for.
type Known = Arc<RwLock<peers::Directory>>;

impl Effects {
    /// Members' seats went to others: from now on their nodes are where those say, and it is their keys that speak for the seats.
    fn sit(&mut self, s: Sitting) {
        {
            let mut known = self.seats.known.write().unwrap_or_else(|e| e.into_inner());
            known.committee(s.keys.iter().map(|(i, k)| (*i, *k)));
        }
        let at: HashMap<u32, Holder> = s.at.into_iter().collect();
        for i in self.seats.at.keys().chain(at.keys()).copied().collect::<BTreeSet<u32>>() {
            let peer = PeerId::Committee(i);
            if at.get(&i) == self.seats.at.get(&i) || peer == self.me {
                continue;
            }
            let queue = match at.get(&i) {
                None => self.seats.first.get(&peer).cloned(),
                Some(h) if self.seats.local || peers::is_outside(&h.endpoint) => {
                    eprintln!("[{}] seat {i} of the committee is at {}", self.role.as_str(), h.endpoint);
                    Some(self.seats.opens.outbox(&self.seats.rt, peer, Way { url: format!("{}/peer", h.endpoint), is: peer, own: false }))
                }
                Some(h) => {
                    eprintln!("[{}] seat {i} of the committee says it is at {}, which is nowhere outside: nothing is sent there", self.role.as_str(), h.endpoint);
                    None
                }
            };
            drop(self.outboxes.remove(&peer));
            self.outboxes.extend(queue.map(|q| (peer, q)));
        }
        self.seats.at = at;
    }

    fn send(&self, to: PeerId, msg: WireMsg) {
        #[cfg(feature = "liars")]
        self.lie(to, &msg);
        self.queue(to, Said::new(msg));
    }

    /// What a member that lies says to `to` before it says `msg`.
    #[cfg(feature = "liars")]
    fn lie(&self, to: PeerId, msg: &WireMsg) {
        if let Some(other) = crate::liar::second(crate::liar::of_this_process(), self.stakes_key.as_ref(), to, msg) {
            // It says two things of one batch, and both are to go out.
            self.queue(to, Arc::new(Said { bulk: is_bulk(&other), says: None, body: Mutex::new(Body::Msg(other)) }));
        }
    }

    fn queue(&self, to: PeerId, msg: Arc<Said>) {
        match self.outboxes.get(&to) {
            Some(q) => q.put(Instant::now(), msg),
            None => eprintln!("[{}] no address for {to:?}: a message to it is dropped", self.role.as_str()),
        }
    }

    /// Carry out `effects`. What is for `asker` is returned.
    fn run(&mut self, effects: Vec<NodeEffect>, asker: Option<PeerId>, prover: Option<Asker>) -> Vec<WireMsg> {
        let mut answers = Vec::new();
        for e in effects {
            match e {
                #[cfg(feature = "liars")]
                NodeEffect::Send { msg, .. } if crate::liar::keeps(crate::liar::of_this_process(), &msg) => {}
                NodeEffect::Send { to, msg } => {
                    let of = part_of(&msg);
                    if Some(to) == asker {
                        answers.push(msg)
                    } else {
                        self.send(to, msg)
                    }
                    // Said once it is out: what this node did of a batch is then to be read in its log, whatever becomes of it.
                    if let Some(line) = of {
                        eprintln!("[{}] {line}", self.role.as_str());
                    }
                }
                NodeEffect::Broadcast { target, msg } => {
                    let to: Vec<PeerId> = match target {
                        BroadcastTarget::AllCommittee => self.committee.iter().map(|i| PeerId::Committee(*i)).collect(),
                        BroadcastTarget::AllProducers => (0..self.producers).map(PeerId::Producer).collect(),
                        BroadcastTarget::AllWatchtowers => (0..self.watchtowers).map(PeerId::Watchtower).collect(),
                        BroadcastTarget::AllLightClients => vec![PeerId::LightClient(0)],
                        // Provers poll.
                        BroadcastTarget::AllProvers => Vec::new(),
                    };
                    let to = to.into_iter().filter(|p| *p != self.me);
                    #[cfg(feature = "liars")]
                    let to = to.inspect(|p| self.lie(*p, &msg)).collect::<Vec<_>>().into_iter();
                    let msg = Said::new(msg);
                    to.for_each(|p| self.queue(p, msg.clone()));
                }
                NodeEffect::RpcReply { req_id, resp } => {
                    if let Some(reply) = self.pending.remove(&req_id) {
                        // Whoever asked may have gone.
                        reply.answer(resp);
                    }
                }
                NodeEffect::WsBroadcast(ev) => {
                    if let WsEvent::WatchtowerAlert { kind, detail } = &ev {
                        if self.alarms.raise(kind, detail) {
                            eprintln!("[{}] ALARM {kind}: {detail}", self.role.as_str());
                        }
                    }
                    // An error says that nobody listens.
                    let _ = self.ws.send(ev);
                }
                NodeEffect::RunProverJob(job) => {
                    let _ = if matches!(job, ProverJob::OffchainStepBatch { .. }) { &self.batch_prover } else { &self.prover }.send(job);
                }
                NodeEffect::ProveSlot(making) => {
                    let _ = self.slots.send(making);
                }
                NodeEffect::LookAtL1 => self.look.store(true, Ordering::Relaxed),
                NodeEffect::MakeKeys(job) => {
                    let _ = self.keys[usize::from(job.slab.is_some() || job.forced.is_some())].send(job);
                }
                NodeEffect::Sitting(s) => self.sit(s),
                NodeEffect::Check { id, jobs } => {
                    let _ = self.checks.send((id, jobs));
                }
                NodeEffect::SubmitL1(action) => {
                    let _ = self.l1.send(action);
                }
                NodeEffect::Proofs(e) => {
                    if let Some(till) = &self.till {
                        // A failed commit ends the core before either the following
                        // L1 submission or the peer's success response can leave.
                        till(e, prover).expect("cannot persist prover attribution");
                    }
                }
            }
        }
        answers
    }
}

/// Take a peer's message, and answer it: at once, or when its proofs are checked.
fn peer(core: &mut NodeCore, fx: &mut Effects, input: NodeIn, from: PeerId, reply: PeerReply) {
    match core.handle(input) {
        Ok(effects) => {
            let waits = effects.iter().find_map(|e| if let NodeEffect::Check { id, .. } = e { Some(*id) } else { None });
            if let Some(p) = reply.prover
                && waits.is_none()
                && !effects.iter().any(|e| matches!(e, NodeEffect::Proofs(Event::Proved { by, .. }) if *by == p.id))
            {
                // A duplicate of an in-flight check or an obsolete job can
                // produce no effects. It has earned no acknowledgement.
                let _ = reply.tx.send(Err("proof already pending or no longer needed".into()));
                return;
            }
            let answers = fx.run(effects, Some(from), reply.prover);
            if let Some(id) = waits.filter(|_| answers.is_empty()) {
                fx.unchecked.insert(id, (from, reply));
                return;
            }
            // The connection is gone: what has an address still gets it.
            if let Err(Ok(unsent)) = reply.tx.send(Ok(answers)) {
                unsent.into_iter().for_each(|m| fx.send(from, m));
            }
        }
        Err(e) => {
            eprintln!("[{}] a message of {from:?}: {e}", fx.role.as_str());
            let _ = reply.tx.send(Err(e));
        }
    }
}

fn progress_to(core: mpsc::Sender<CoreCmd>) -> impl Fn(NodeIn) -> bool {
    move |event| core.try_send(CoreCmd::Event(event)).is_ok()
}

/// A full core queue never blocks the daemon's prover. The next completed
/// step retries a dropped report. Only the worker decides when to renew.
fn progress_reporter(job_id: u64, elapsed: impl Fn() -> Duration, report: impl Fn(NodeIn) -> bool) -> impl Fn() {
    let sent = std::cell::Cell::new(None::<Duration>);
    move || {
        let now = elapsed();
        if sent.get().is_none_or(|last| now.saturating_sub(last) >= Duration::from_millis(500))
            && report(NodeIn::ProverProgress { job_id })
        {
            sent.set(Some(now));
        }
    }
}

/// Run the prover thread's job with the daemon's or the simulator's clock and
/// event queue. Other roles can also run jobs, but hold no prover lease.
pub fn run_prover_job(
    role: RoleKind, job: &ProverJob, profile: dsig_binfield::BinZkProfile, prover_id: u32, gpu: bool,
    elapsed: impl Fn() -> Duration + 'static, report: impl Fn(NodeIn) -> bool + 'static,
) -> Result<ProverOutput, String> {
    let prove = || execute_prover_job(job, profile, prover_id, gpu);
    if role == RoleKind::Prover {
        dsig_field::watchdog::scope(progress_reporter(job.id(), elapsed, report), prove)
    } else {
        prove()
    }
}

fn core_loop(
    core: &mut NodeCore,
    fx: &mut Effects,
    rx: &mut mpsc::Receiver<CoreCmd>,
    studio: &watch::Sender<Arc<panzk_zkvm::solana_squared::collection::Book>>,
) {
    let mut next_id = 0u64;
    let failed = |role: RoleKind, e: &str| eprintln!("[{}] {e}", role.as_str());
    let publish_studio = |core: &NodeCore| {
        let now = core.studio_snapshot();
        if !Arc::ptr_eq(&*studio.borrow(), &now) {
            studio.send_replace(now);
        }
    };
    while let Some(cmd) = rx.blocking_recv() {
        match cmd {
            CoreCmd::Stop => return,
            CoreCmd::Event(NodeIn::Checked { id }) if fx.unchecked.contains_key(&id) => {
                let (from, reply) = fx.unchecked.remove(&id).expect("it is there");
                peer(core, fx, NodeIn::Checked { id }, from, reply);
                publish_studio(core);
            }
            CoreCmd::Event(input) => {
                match core.handle(input) {
                    Ok(effects) => {
                        let end = effects.iter().find_map(|e| match e {
                            NodeEffect::Proofs(Event::Settled { next }) if fx.till.is_some() => Some(*next),
                            _ => None,
                        });
                        drop(fx.run(effects, None, None));
                        if let Some(next) = end
                            && let Err(e) = core.recorded_frontier(next)
                        {
                            failed(fx.role, &e);
                        }
                    }
                    Err(e) => failed(fx.role, &e),
                }
                publish_studio(core);
            }
            CoreCmd::Peer { from, msg, reply } => {
                peer(core, fx, NodeIn::Net { from, msg }, from, reply);
                publish_studio(core);
            }
            CoreCmd::AgentOpening { key, reply } => {
                let _ = reply.send(core.agent_opening(&key).map_or_else(RpcResponse::Err, RpcResponse::Ok));
            }
            CoreCmd::Rpc { mut req, reply } => {
                // Producers already gossip the whole order to each other.
                // Warm seats once on submission, without the keeper capability.
                let prime = match &mut req {
                    RpcRequest::SubmitAction { action } if matches!(fx.me, PeerId::Producer(_) | PeerId::Sequencer) => frame::public_order(action),
                    _ => None,
                };
                next_id += 1;
                fx.pending.retain(|_, r| !r.tx.is_closed());
                let swap = matches!(&req, RpcRequest::SubmitAction { action: MempoolAction::FlowCurveOrder { .. } });
                fx.pending.insert(next_id, Listener { tx: reply, gossiped: false });
                match core.handle(NodeIn::ClientRpc { req_id: next_id, req }) {
                    Ok(effects) => {
                        if swap && effects.iter().any(|effect| matches!(effect, NodeEffect::Broadcast {
                            target: BroadcastTarget::AllProducers,
                            msg: WireMsg::GossipAction { action: MempoolAction::FlowCurveOrder { .. }, signed: None }
                        })) {
                            if let Some(listener) = fx.pending.get_mut(&next_id) { listener.gossiped = true; }
                        }
                        if let Some(order) = prime
                            && !effects.iter().any(|e| matches!(e, NodeEffect::RpcReply { req_id, resp: RpcResponse::Err(_) } if *req_id == next_id))
                            && let Ok(bytes) = frame::prime(fx.me, &order)
                        {
                            fx.seats.opens.orders.lock().unwrap_or_else(|e| e.into_inner()).keep(order);
                            let msg = Arc::new(Said { bulk: true, says: None, body: Mutex::new(Body::Written(Ok(bytes))) });
                            for i in &fx.committee {
                                fx.queue(PeerId::Committee(*i), msg.clone());
                            }
                        }
                        drop(fx.run(effects, None, None));
                    }
                    Err(e) => {
                        if let Some(reply) = fx.pending.remove(&next_id) {
                            // Internal core failure is different from a normal
                            // refusal effect. It may follow a partial mutation.
                            let why = if swap { format!("{}: the producer stopped before replying", crate::core::MAY_HAVE_RUN) } else { e };
                            reply.answer(RpcResponse::Err(why));
                        }
                    }
                }
                publish_studio(core);
            }
        }
    }
}

/// Tells that a thread is over, however it ends.
struct Ended(Arc<watch::Sender<bool>>);

impl Drop for Ended {
    fn drop(&mut self) {
        self.0.send_replace(true);
    }
}

/// A thread that the node cannot do its work without: when it ends, the node has.
fn thread(name: &str, ended: &Arc<watch::Sender<bool>>, f: impl FnOnce() + Send + 'static) -> Result<(), String> {
    let ended = Ended(ended.clone());
    let run = move || {
        let _ended = ended;
        f();
    };
    std::thread::Builder::new().name(name.into()).stack_size(64 << 20).spawn(run).map(drop).map_err(|e| format!("a thread: {e}"))
}

// --- L1 ---

/// How often each node looks at an L1 that is not on its machine, at least. A slot takes 0.4 s, and a provider counts the calls.
pub(crate) const REMOTE_L1: Duration = Duration::from_secs(2);

/// Entries of the vault's log whose seals a watchtower reads on L1 after one look at it, and how far back it begins.
const SEALS_AT_ONCE: u64 = 64;

/// The first and the last batch that `a` settles.
fn settles(a: &L1Action) -> Option<(u64, u64)> {
    match a {
        L1Action::SettleExternal { frame, .. } => Some((frame.batch, frame.batch)),
        L1Action::SettleTrustlessProof { header, between, .. } => Some((header.seq - between.len() as u64, header.seq)),
        L1Action::SettleLastProof { header, .. } => Some((header.seq, header.seq)),
        _ => None,
    }
}

/// Observe the vault, which has to have been opened for `name`, every `every`, and after each thing that is done there. What the state machine submits is carried out beside that, one after another: a batch
/// takes minutes to settle on a real cluster, and meanwhile deposits come in and leases end.
fn l1_loop(
    role: RoleKind, client: &SolanaRpcL1Client, name: &[u8; 32], every: Duration, actions: std_mpsc::Receiver<L1Action>, core: &mpsc::Sender<CoreCmd>,
    slot: &watch::Sender<u64>, ws: &broadcast::Sender<WsEvent>, watch: &L1Watch, alarms: &Alarms,
    budget: Option<(u64, &crate::config::L1ExecutionKind)>,
) {
    let mut reserve = None;
    let (did, done) = std_mpsc::channel();
    std::thread::scope(|s| {
        s.spawn(move || l1_actions(role, client, &actions, core, slot, ws, (watch, alarms), &did));
        let mut down: Option<String> = None;
        // The first entry of the vault's log whose seals a watchtower has not read on L1 yet.
        let mut unread: Option<u64> = None;
        loop {
            match client.observe_vault() {
                Ok(snap) => {
                    // A vault is opened once, so this will not pass: the node ends.
                    if let Err(e) = crate::l1::is_opened_for(name, &snap) {
                        eprintln!("[{}] {e}", role.as_str());
                        let _ = core.blocking_send(CoreCmd::Stop);
                        return;
                    }
                    watch.answered();
                    if down.take().is_some() {
                        eprintln!("[{}] L1 answers again", role.as_str());
                    }
                    slot.send_modify(|was| *was = (*was).max(snap.slot));
                    // What it does not say now it is asked for at the next look.
                    if watch.wants_payer() {
                        if let Some((daily, execution)) = budget {
                            reserve = reserve.or_else(|| client.needs_to_settle(execution).ok());
                            if let (Some(rent), Ok((liquid, held))) = (reserve, client.settler_funds()) {
                                watch.settler_has(liquid, held, rent, daily);
                            } else if let Some(Ok(n)) = client.payer_lamports() {
                                watch.payer_has(n);
                            }
                        } else if let Some(Ok(n)) = client.payer_lamports() {
                            watch.payer_has(n);
                        }
                    }
                    let sealed = snap.log_seq;
                    if core.blocking_send(CoreCmd::Event(NodeIn::L1Observed(snap))).is_err() {
                        return;
                    }
                    if role == RoleKind::Watchtower {
                        let from = unread.get_or_insert(sealed.saturating_sub(SEALS_AT_ONCE));
                        for n in *from..sealed.min(*from + SEALS_AT_ONCE) {
                            // What L1 does not say now it is asked for at the next look.
                            let Ok(shown) = client.seals_shown(n) else { break };
                            for (seal, by) in shown {
                                let msg = WireMsg::anchor_signed(&seal, &by);
                                if core.blocking_send(CoreCmd::Event(NodeIn::Net { from: PeerId::Watchtower(0), msg })).is_err() {
                                    return;
                                }
                            }
                            *from = n + 1;
                        }
                    }
                }
                Err(e) => {
                    watch.silent(&e);
                    if down.as_ref() != Some(&e) {
                        eprintln!("[{}] L1 does not answer: {e}", role.as_str());
                        down = Some(e);
                    }
                }
            }
            if !watch.rests(every, &done) {
                return;
            }
        }
    });
}

/// Carry out what the state machine submits, until it ends.
fn l1_actions(
    role: RoleKind, client: &SolanaRpcL1Client, actions: &std_mpsc::Receiver<L1Action>, core: &mpsc::Sender<CoreCmd>, slot: &watch::Sender<u64>,
    ws: &broadcast::Sender<WsEvent>, (watch, alarms): (&L1Watch, &Alarms), did: &std_mpsc::Sender<()>,
) {
    let mut waiting: VecDeque<L1Action> = VecDeque::new();
    while let Some(action) = waiting.pop_front().or_else(|| actions.recv().ok()) {
        let settled = settles(&action);
        let name = name_of(&action);
        watch.begins(name);
        let did_it = client.execute_action(&action);
        // Nothing settles until somebody pays, and nobody who only sees batches wait knows whom.
        if let Some(detail) = watch.ends(&did_it) {
            let kind = "settler_purse";
            if alarms.raise(kind, &detail) {
                eprintln!("[{}] ALARM {kind}: {detail}", role.as_str());
            }
            let _ = ws.send(WsEvent::WatchtowerAlert { kind: kind.into(), detail });
        }
        match did_it {
            Ok(units) => {
                if let Some((first_seq, seq)) = settled {
                    let _ = ws.send(WsEvent::BatchSettledOnL1 { first_seq, seq, l1_slot: *slot.borrow(), units });
                }
            }
            Err(e) => {
                eprintln!("[{}] L1 did not take {name}: {e}", role.as_str());
                // While L1 does not answer it has refused nothing, and what it settled all the same is no refusal.
                if let Some((first, last)) = settled
                    && client.observe_vault().is_ok_and(|v| v.seq <= first)
                {
                    let _ = core.blocking_send(CoreCmd::Event(NodeIn::L1Refused { first, last }));
                }
            }
        }
        // Meanwhile a settlement was asked for again and again. If it is still wanted after the next look, it is once more.
        for a in actions.try_iter() {
            let of = settles(&a);
            if of.is_none() || of != settled && waiting.iter().all(|w| settles(w) != of) {
                waiting.push_back(a);
            }
        }
        if did.send(()).is_err() {
            return;
        }
    }
}

/// What `msg` hands out of a batch that is not settled, where it is a member's vote or a prover's proof.
fn part_of(msg: &WireMsg) -> Option<String> {
    match msg {
        WireMsg::CastVote { vote_wire_hex } => {
            let b = crate::wire::decode_vote(&hex::decode(vote_wire_hex).ok()?)?.ballot;
            Some(Part::Vote.line(b.lane.seq, &format!(", round {}: {:?}", b.lane.round, b.phase)))
        }
        WireMsg::SubmitProverOutput { output: ProverOutput::OffchainStepBatch { seq, .. } } => Some(Part::Proof.line(*seq, "")),
        WireMsg::SubmitProverOutput { output: ProverOutput::L1TransparentSpan { last_seq, .. } } => Some(Part::Proof.line(*last_seq, ", for L1")),
        _ => None,
    }
}

fn name_of(a: &L1Action) -> &'static str {
    match a {
        #[cfg(feature = "node-tests")]
        L1Action::SimulatedCheck { .. } => "SimulatedCheck",
        L1Action::SettlePending => "SettlePending",
        L1Action::SettleExternal { .. } => "SettleExternal",
        L1Action::SettleReceipt { .. } => "SettleReceipt",
        L1Action::EscapeFrozen { .. } => "EscapeFrozen",
        L1Action::AnchorMicroBatch { .. } => "AnchorMicroBatch",
        L1Action::Certify { .. } => "Certify",
        L1Action::Remeasure => "Remeasure",
        L1Action::PrepareTrustlessProof { .. } => "PrepareTrustlessProof",
        L1Action::SettleTrustlessProof { .. } => "SettleTrustlessProof",
        L1Action::SettleLastProof { .. } => "SettleLastProof",
        L1Action::Tidy => "Tidy",
        L1Action::ClaimExit { .. } => "ClaimExit",
        L1Action::LandAccount { .. } => "LandAccount",
        L1Action::FetchToken { .. } => "FetchToken",
        L1Action::Slash { .. } => "Slash",
        L1Action::WindOut => "WindOut",
        L1Action::LandEscaped { .. } => "LandEscaped",
        L1Action::ReclaimDeposit { .. } => "ReclaimDeposit",
        L1Action::EscapeAccount { .. } => "EscapeAccount",
        L1Action::EscapeUnmade { .. } => "EscapeUnmade",
        L1Action::EscapeAccountBelow { .. } => "EscapeAccountBelow",
        L1Action::HandoffCommittee { .. } => "HandoffCommittee",
    }
}

// --- Messages to peers ---

/// The body of `POST /peer`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PeerEnvelope {
    pub from: PeerId,
    pub msg: WireMsg,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum PeerBody {
    Envelope(PeerEnvelope),
    Pair(PeerId, WireMsg),
}

#[derive(Serialize, Deserialize)]
struct Success<T> {
    ok: T,
}

pub(crate) fn base_url(u: &str) -> String {
    let u = u.trim().trim_end_matches('/');
    if u.contains("://") { u.to_string() } else { format!("http://{u}") }
}

/// How a peer is reached: where it takes messages, who it is that answers there, and whether that is a process of the same operator.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Way {
    url: String,
    is: PeerId,
    own: bool,
}

/// Where each peer that has an address takes messages. A node outside has the network's front alone: the sequencer is behind it, and for the members it asks the light client, which has what they have.
fn addresses(m: &NetworkManifest, outside: bool) -> HashMap<PeerId, Way> {
    let at = |p: PeerId, u: &str| (!u.trim().is_empty()).then(|| (p, Way { url: format!("{}/peer", base_url(u)), is: p, own: true }));
    let light = PeerId::LightClient(0);
    if outside {
        let url = base_url(&m.sequencer_url);
        let shown = Way { url: format!("{url}/peer/light-client"), is: light, own: false };
        let mut a = HashMap::from([(PeerId::Sequencer, Way { url: format!("{url}/peer"), is: PeerId::Sequencer, own: false }), (light, shown.clone())]);
        a.extend(m.members.iter().map(|e| (PeerId::Committee(e.index), shown.clone())));
        return a;
    }
    let mut a: HashMap<PeerId, Way> = [at(PeerId::Sequencer, &m.sequencer_url), at(light, &m.light_client_url)].into_iter().flatten().collect();
    if let Some(p) = &m.producers {
        a.remove(&PeerId::Sequencer);
        a.extend(p.list.iter().enumerate().filter_map(|(i, e)| at(PeerId::Producer(i as u32), &e.endpoint)));
    }
    a.extend(m.members.iter().filter_map(|e| at(PeerId::Committee(e.index), &e.endpoint)));
    a.extend(m.watchtower_urls.iter().enumerate().filter_map(|(i, u)| at(PeerId::Watchtower(i as u32), u)));
    a
}

async fn read_limited(mut r: reqwest::Response) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    while let Some(c) = r.chunk().await.map_err(|e| e.to_string())? {
        if out.len() + c.len() > MAX_REPLY {
            return Err("an answer that is too large".into());
        }
        out.extend_from_slice(&c);
    }
    Ok(out)
}

/// What a node opens the ways to its peers with.
#[derive(Clone)]
struct Opens {
    orders: Arc<Mutex<frame::Cache>>,
    me: PeerId,
    vault: [u8; 32],
    /// What the processes of one operator know each other by, and the key of this node's own part in the network, by which everybody else knows it.
    token: Option<String>,
    key: Option<Arc<SigningKey>>,
    http: reqwest::Client,
    core: mpsc::Sender<CoreCmd>,
    stop: watch::Receiver<bool>,
}

impl Opens {
    /// The queues of what is sent to `to`, until the node stops or they are dropped.
    fn outbox(&self, rt: &tokio::runtime::Handle, to: PeerId, way: Way) -> Queue {
        let ((round, rounds), (bulk, bulks)) = (mpsc::channel(PEER_QUEUE), mpsc::channel(PEER_QUEUE));
        let q = Queue { tx: [round, bulk], lost: Arc::default(), there: Arc::default() };
        let lost = q.lost.clone();
        let (out, mut stopping) = (Outbox { to, way, by: self.clone() }, self.stop.clone());
        rt.spawn(async move {
            tokio::select! { () = set(&mut stopping) => {}, _ = async { tokio::join!(out.run(rounds, &lost[0]), out.run(bulks, &lost[1])) } => {} }
        });
        q
    }
}

struct Outbox {
    to: PeerId,
    way: Way,
    by: Opens,
}

impl Outbox {
    /// Send a peer the messages of one queue in order, and take what it answers.
    async fn run(&self, mut rx: mpsc::Receiver<Waits>, lost: &AtomicU64) {
        let (mut stale, mut said, mut last) = (0u64, None::<Instant>, None::<(usize, String, Duration)>);
        while let Some((at, msg, _place)) = rx.recv().await {
            let waited = at.elapsed();
            if waited > STALE || lost.load(Ordering::Relaxed) > 0 {
                stale += u64::from(waited > STALE);
                if said.is_none_or(|t| t.elapsed() > SAYS_BEHIND) {
                    said = Some(Instant::now());
                    let full = lost.swap(0, Ordering::Relaxed);
                    let why = last.as_ref().map_or(String::new(), |(bytes, kind, took)| format!("; the last one sent, {kind} of {bytes} bytes, took {} ms", took.as_millis()));
                    eprintln!("{:?} is behind: {stale} messages to it were too old to send and {full} did not fit, {} wait{why}", self.to, rx.len());
                    stale = 0;
                }
            }
            if waited > STALE {
                continue;
            }
            let begun = Instant::now();
            let body = match msg.body(self.by.me) {
                Ok(b) => b,
                Err(e) => {
                    eprintln!("a message to {:?} cannot be written: {e}", self.to);
                    continue;
                }
            };
            let sent = self.deliver(&msg, body.clone()).await;
            let head = String::from_utf8_lossy(&body[..body.len().min(200)]);
            let kind = head.split_once("\"type\":\"").and_then(|h| h.1.split('"').next()).unwrap_or("a message");
            last = Some((body.len(), kind.into(), begun.elapsed()));
            match sent {
                Ok(answers) => {
                    for msg in answers {
                        if self.by.core.send(CoreCmd::Event(NodeIn::Net { from: self.to, msg })).await.is_err() {
                            return;
                        }
                    }
                }
                Err(e) => eprintln!("a message to {:?} is lost: {e}", self.to),
            }
        }
    }

    async fn deliver(&self, msg: &Said, mut body: Bytes) -> Result<Vec<WireMsg>, String> {
        let mut retries = 0;
        let mut full = false;
        loop {
            let (status, bytes) = self.post(&body, full).await?;
            if status.is_success() {
                if frame::content_type(&bytes).is_some() {
                    let answer = frame::decode(&bytes, None, &mut self.by.orders.lock().unwrap_or_else(|e| e.into_inner()));
                    match answer {
                        Some(frame::Read::Answer(answer)) => return Ok(answer),
                        Some(frame::Read::Missing(_)) if !full && matches!(&*msg.body.lock().unwrap_or_else(|e| e.into_inner()), Body::Fetch(_)) => {
                            // Repeat only read-only requests. The response
                            // to the second fetch must stand on its own.
                            full = true;
                            continue;
                        }
                        _ => return Err("malformed peer answer".into()),
                    }
                }
                return serde_json::from_slice::<Success<Vec<WireMsg>>>(&bytes).map(|a| a.ok).map_err(|e| format!("its answer: {e}"));
            }
            if status == StatusCode::UNSUPPORTED_MEDIA_TYPE && frame::content_type(&body).is_some() {
                // A v1 peer may have room for a binary body but not its
                // hex envelope. Only fall back to JSON after v1 declines.
                let v1 = (frame::content_type(&body) == Some(frame::MIME)).then(|| {
                    let include = if retries == 0 { frame::Include::References } else { frame::Include::All };
                    (include, false)
                });
                body = msg.retry(self.by.me, v1)?;
                continue;
            }
            if status == StatusCode::PRECONDITION_REQUIRED && frame::content_type(&body).is_some() && retries < 2 {
                // One selective repair. If eviction raced it, send the
                // self-contained message once. Each POST is signed anew.
                if bytes.is_empty() || bytes.len() > 4096 * 32 || bytes.len() % 32 != 0 {
                    return Err("malformed order request".into());
                }
                let ids = bytes.as_chunks::<32>().0.iter().copied().collect();
                let include = if retries == 0 { frame::Include::Missing(&ids) } else { frame::Include::All };
                let v2 = frame::content_type(&body) == Some(frame::MIME);
                body = msg.retry(self.by.me, Some((include, v2)))?;
                retries += 1;
                continue;
            }
            return Err(format!("{status}: {}", String::from_utf8_lossy(&bytes[..bytes.len().min(300)])));
        }
    }

    async fn post(&self, body: &Bytes, full: bool) -> Result<(StatusCode, Vec<u8>), String> {
        let mut wait = Duration::from_millis(50);
        let mut tried = 0;
        let r = loop {
            let mut req = self.by.http.post(&self.way.url)
                .header(header::CONTENT_TYPE, frame::content_type(body).unwrap_or("application/json"))
                .header(header::ACCEPT, if full { frame::FULL } else { frame::MIME }).body(body.clone());
            // The token goes to nobody else's process; when no shared bearer token is configured, seats sign `/peer` with Ed25519 `peers::sign`.
            if let Some(t) = self.by.token.as_ref().filter(|_| self.way.own) {
                req = req.bearer_auth(t);
            } else if let Some(k) = self.by.key.as_ref() {
                req = req.header(header::AUTHORIZATION, peers::sign(k, &self.by.vault, self.by.me, self.way.is, body));
            }
            match req.send().await {
                Ok(r) => break r,
                // Nothing was delivered.
                Err(e) if e.is_connect() && tried + 1 < TRIES => {
                    tried += 1;
                    tokio::time::sleep(wait).await;
                    wait *= 4;
                }
                Err(e) => return Err(e.to_string()),
            }
        };
        let status = r.status();
        let bytes = read_limited(r).await?;
        Ok((status, bytes))
    }
}

// --- The JSON of wallets ---

/// A 64-bit number, as a decimal string (what wallets write) or a JSON integer.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Num(pub(crate) u64);

impl<'de> Deserialize<'de> for Num {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(untagged)]
        enum Either {
            Number(u64),
            Text(String),
        }
        match Either::deserialize(d) {
            Ok(Either::Number(n)) => Ok(Num(n)),
            Ok(Either::Text(s)) if !s.is_empty() && s.bytes().all(|c| c.is_ascii_digit()) => s.parse().map(Num).map_err(|_| serde::de::Error::custom("not a 64-bit number")),
            _ => Err(serde::de::Error::custom("not a 64-bit number")),
        }
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct WalletRecord {
    commitment: String,
    leaf_index: Num,
    ciphertext: String,
    body: String,
    #[serde(default)]
    sealed: Option<String>,
}

impl From<WalletRecord> for ShieldedRecordWire {
    fn from(r: WalletRecord) -> Self {
        ShieldedRecordWire { commitment_hex: r.commitment, leaf_index: r.leaf_index.0, ciphertext_hex: r.ciphertext, body_hex: r.body, sealed_hex: r.sealed }
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct FlowSwapRequest {
    #[serde(default)]
    venue_id: String,
    until: Num,
    spend: String,
    #[serde(alias = "flow_ciphertext")]
    flow_ciphertext: String,
    #[serde(alias = "flow_admit", alias = "flow_admit_hex")]
    flow_admit: String,
    payout: WalletRecord,
    #[serde(default)]
    change: Option<WalletRecord>,
    #[serde(default, alias = "keeper_cap")]
    keeper_cap: Option<String>,
    /// Wallets say what they encrypted to. Nothing goes by it: the network's key is the manifest's.
    #[allow(dead_code)]
    #[serde(default, alias = "epoch_key")]
    epoch_key: Option<String>,
    /// Owner-bound privacy crowd rule (`private` default, `trade_now`, or `public_maker`).
    #[serde(default, with = "crate::inputs::crowd_serde")]
    crowd: panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct FlowSelfSettleRequest {
    #[serde(alias = "escrow_cm")]
    escrow_cm: String,
    #[serde(alias = "money_record")]
    money_record: WalletRecord,
    #[serde(alias = "goods_record")]
    goods_record: WalletRecord,
    proof: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ExitRequest {
    to: String,
    lamports: Num,
    fee: Num,
    spend: String,
    #[serde(default)]
    change: Option<WalletRecord>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RenewRequest {
    spend: String,
    kept: WalletRecord,
    rest: WalletRecord,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct PayWordOpenRequest {
    spend: String,
    #[serde(default)]
    channel_record: Option<WalletRecord>,
    #[serde(default)]
    change_record: Option<WalletRecord>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct PayWordSettleRequest {
    settlement: String,
    #[serde(default)]
    payee_record: Option<WalletRecord>,
    #[serde(default)]
    refund_record: Option<WalletRecord>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ConsolidateRequest {
    consolidation: String,
    kept: WalletRecord,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct FaucetRequest {
    address: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct QuoteRequest {
    sell: bool,
    amount: Num,
}

/// What an identity would say to a verifier and its certificate. With no address it is a wallet's. With `programs` and `same`, their certificate, what it would say
/// to an improvement.
#[derive(Deserialize)]
struct VerifierRequest {
    #[serde(default)]
    address: Option<String>,
    verifier: String,
    certificate: String,
    #[serde(default)]
    programs: Option<String>,
    /// Whom the certificate `same` names.
    #[serde(default)]
    finder: String,
    #[serde(default)]
    same: String,
}

/// What a contract with a bounty would say to a circuit and its certificate.
#[derive(Deserialize)]
struct JudgeRequest {
    address: String,
    circuit: String,
    certificate: String,
}

#[derive(Deserialize)]
struct PromiseRequest {
    #[serde(alias = "instance", alias = "instanceHex")]
    instance_hex: String,
    slot: Num,
    seq: Num,
    #[serde(alias = "digest", alias = "digestHex")]
    digest_hex: String,
    #[serde(alias = "signature", alias = "signatureHex")]
    signature_hex: String,
}

fn parse<'a, T: Deserialize<'a>>(b: &'a [u8]) -> Result<T, String> {
    serde_json::from_slice(b).map_err(|e| format!("the request: {e}"))
}

fn swap_action(r: FlowSwapRequest) -> MempoolAction {
    MempoolAction::FlowCurveOrder {
        venue_id_hex: r.venue_id,
        until: r.until.0,
        spend_wire_hex: r.spend,
        flow_ciphertext_wire_hex: r.flow_ciphertext,
        flow_admit_hex: Some(r.flow_admit),
        payout: r.payout.into(),
        change: r.change.map(Into::into),
        keeper_cap_hex: r.keeper_cap,
        crowd: r.crowd,
    }
}

pub(crate) fn flow_self_settle_action(bytes: &[u8]) -> Result<MempoolAction, String> {
    let r: FlowSelfSettleRequest = parse(bytes)?;
    Ok(MempoolAction::FlowSelfSettle {
        escrow_cm_hex: r.escrow_cm,
        money_record: r.money_record.into(),
        goods_record: r.goods_record.into(),
        proof_hex: r.proof,
    })
}

fn payword_open_action(r: PayWordOpenRequest) -> MempoolAction {
    MempoolAction::PayWordOpen {
        spend_wire_hex: r.spend,
        channel_record: r.channel_record.map(Into::into),
        change_record: r.change_record.map(Into::into),
    }
}

fn payword_settle_action(r: PayWordSettleRequest) -> MempoolAction {
    MempoolAction::PayWordSettle {
        settlement_wire_hex: r.settlement,
        payee_record: r.payee_record.map(Into::into),
        refund_record: r.refund_record.map(Into::into),
    }
}

fn renew_action(r: RenewRequest) -> MempoolAction {
    MempoolAction::ShieldedRenew { spend_wire_hex: r.spend, kept: r.kept.into(), rest: r.rest.into() }
}

fn consolidate_action(r: ConsolidateRequest) -> MempoolAction {
    MempoolAction::ShieldedConsolidate { consolidation_wire_hex: r.consolidation, kept: r.kept.into() }
}

fn exit_action(r: ExitRequest) -> MempoolAction {
    MempoolAction::ShieldedExit { to_hex: r.to, lamports: r.lamports.0, fee: r.fee.0, spend_wire_hex: r.spend, change: r.change.map(Into::into) }
}

/// The key of an account in a path: its four words, little-endian.
fn root_of_hex(s: &str) -> Result<Root, String> {
    let b = crate::config::decode_hex_exact::<32>("account", s)?;
    Ok(std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes"))))
}

fn query<'a>(q: Option<&'a str>, name: &str) -> Result<&'a str, String> {
    q.unwrap_or("").split('&').filter_map(|p| p.split_once('=')).find(|(k, _)| *k == name).map(|(_, v)| v).ok_or_else(|| format!("no {name} in the query"))
}

pub(crate) fn query_num<T: std::str::FromStr>(q: Option<&str>, name: &str) -> Result<T, String> {
    query(q, name)?.parse().map_err(|_| format!("{name} is not a number of its size"))
}

fn fee_request(q: Option<&str>) -> Result<RpcRequest, String> {
    let n = |name| query(q, name).ok().map(|_| query_num::<u64>(q, name)).transpose();
    Ok(RpcRequest::FeeQuote {
        bytes: n("bytes")?.unwrap_or(0), trace_bits: n("trace_bits")?.unwrap_or(0),
        tip: n("tip")?.unwrap_or(0), risk: n("risk")?,
        sealed: match query(q, "sealed").ok() {
            None | Some("false" | "0") => false,
            Some("true" | "1") => true,
            _ => return Err("sealed must be true or false".into()),
        },
    })
}

// --- The server ---

/// Until the flag is up, or its other side is gone.
pub(crate) async fn set(flag: &mut watch::Receiver<bool>) {
    let _ = flag.wait_for(|f| *f).await;
}

pub type Reply = Response<Full<Bytes>>;

#[path = "note_sync.rs"]
pub(crate) mod note_sync;
pub(crate) mod blind_names;

fn public_v2_ask(path: &str) -> Option<&str> {
    path.strip_prefix("/names/v2/ask/")
        .filter(|h| h.len() == 64 && h.bytes().all(|c| c.is_ascii_hexdigit()))
}

pub(crate) struct Server {
    program_calls: bool,
    /// The ledger's instance, which a turn of a wallet's port is signed for.
    inst: panzk_zkvm::solana_squared::step::Root,
    collection: Option<Arc<flow_collection::Collection>>,
    swaps: swap::Desk,
    swap_pool: Option<Arc<crate::book::PoolEnv>>,
    role: RoleKind,
    me: PeerId,
    vault: [u8; 32],
    token: Option<String>,
    /// [`RoleConfig::outside`], and whose signatures are taken.
    outside: bool,
    known: Known,
    /// The signed messages it took.
    heard: Mutex<peers::Heard>,
    door: MemberDoor,
    orders: Arc<Mutex<frame::Cache>>,
    /// Of a node that makes batches: who asks it for jobs and brings proofs.
    provers: Option<Outsiders>,
    profile: String,
    /// Who takes what a gateway passes on.
    sequencers: Arc<upstream::Nodes>,
    /// The answer to `GET /manifest`.
    manifest: Bytes,
    /// Who answers for `/layers` ([`crate::layers`]).
    layers: Option<String>,
    /// Who answers for `/explore` ([`crate::explorer`]).
    explorer: Option<String>,
    http: reqwest::Client,
    core: mpsc::Sender<CoreCmd>,
    ws: broadcast::Sender<WsEvent>,
    l1: Arc<L1Watch>,
    /// Its directory, for what is left of the disk.
    dir: std::path::PathBuf,
    alarms: Arc<Alarms>,
    /// What provers outside have earned, where the node pays them.
    earned: Option<Box<dyn Fn() -> Value + Send + Sync>>,
    stop: watch::Receiver<bool>,
    v2_mirror: Arc<crate::names_desk::v2::PublicMirror>,
    local_names: Option<Arc<crate::names_desk::v2::Local>>,
    blind_gateway: Option<Arc<blind_names::Gateway>>,
    proofs: Arc<Proofs>,
    studio: watch::Receiver<Arc<panzk_zkvm::solana_squared::collection::Book>>,
    credentials: Option<Arc<crate::credentials::Desk>>,
    solana: Arc<L1Desk>,
    relay: crate::front::RelayLimits,
}

fn binary_reply(status: StatusCode, body: Bytes) -> Reply {
    let mime = frame::content_type(&body).unwrap_or(frame::MIME);
    let mut response = reply_bytes(status, body, false);
    response.headers_mut().insert(header::CONTENT_TYPE, header::HeaderValue::from_static(mime));
    response
}

pub(crate) fn reply_bytes(status: StatusCode, body: Bytes, any_origin: bool) -> Reply {
    let mut r = Response::new(Full::new(body));
    *r.status_mut() = status;
    let h = r.headers_mut();
    h.insert(header::CONTENT_TYPE, HeaderValue::from_static("application/json"));
    h.insert(header::CACHE_CONTROL, HeaderValue::from_static("no-store"));
    if any_origin {
        h.insert(header::ACCESS_CONTROL_ALLOW_ORIGIN, HeaderValue::from_static("*"));
        h.insert(header::ACCESS_CONTROL_ALLOW_METHODS, HeaderValue::from_static("GET, POST, OPTIONS"));
        h.insert(header::ACCESS_CONTROL_ALLOW_HEADERS, HeaderValue::from_static("Content-Type, Authorization"));
    }
    r
}

pub fn reply(status: StatusCode, body: Vec<u8>, any_origin: bool) -> Reply {
    reply_bytes(status, Bytes::from(body), any_origin)
}

pub fn refuse(status: StatusCode, why: &str) -> Reply {
    reply(status, json!({ "error": why }).to_string().into_bytes(), true)
}

fn octets_bytes(b: Bytes) -> Reply {
    let mut r = reply_bytes(StatusCode::OK, b, true);
    r.headers_mut().insert(header::CONTENT_TYPE, HeaderValue::from_static("application/octet-stream"));
    r
}

fn octets(b: Vec<u8>) -> Reply {
    octets_bytes(Bytes::from(b))
}

/// Run what takes long beside the server's threads.
async fn aside<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> Result<T, Reply> {
    tokio::task::spawn_blocking(f).await.map_err(|_| refuse(StatusCode::INTERNAL_SERVER_ERROR, "it broke off"))
}

/// Serialize directly into the response buffer, including proof jobs and cached snapshots.
fn success(ok: impl Serialize, any_origin: bool) -> Reply {
    match serde_json::to_vec(&Success { ok }) {
        Ok(b) => reply(StatusCode::OK, b, any_origin),
        Err(e) => reply(StatusCode::INTERNAL_SERVER_ERROR, json!({ "error": e.to_string() }).to_string().into_bytes(), any_origin),
    }
}

fn answer(r: RpcResponse) -> Reply {
    match r {
        RpcResponse::Ok(v) => success(v, true),
        RpcResponse::Err(e) => refuse(StatusCode::BAD_REQUEST, &e),
    }
}

/// Equal, in a time that does not tell where they differ.
fn same(a: &[u8], b: &[u8]) -> bool {
    a.len() == b.len() && a.iter().zip(b).fold(0u8, |d, (x, y)| d | (x ^ y)) == 0
}

/// Keep all three pieces of admission evidence together even on a light
/// client whose certified head is behind the producer. Old producers had
/// no Flow field. An explicit null is different from an absent field.
fn next_proposal(status: &Value) -> Option<Value> {
    let seq = status.get("next_seq")?.as_u64()?.to_string();
    let slot = status.get("next_slot")?.as_u64()?.to_string();
    let mut next = json!({ "seq": seq, "slot": slot, "sealed_round": status.get("sealed_round") });
    if let Some(window) = status.get("flow_window") {
        // A stale window must not disable unrelated transfers or turn into
        // permission for a private order by looking like an older producer.
        next["flow_window"] = if window.get("next_seq").and_then(Value::as_str) == Some(seq.as_str()) {
            window.clone()
        } else {
            Value::Null
        };
    }
    Some(next)
}

impl Server {
    async fn ask(&self, req: RpcRequest) -> Result<RpcResponse, Reply> {
        self.ask_core(|reply| CoreCmd::Rpc { req, reply }).await
    }

    async fn ask_core(&self, make: impl FnOnce(oneshot::Sender<RpcResponse>) -> CoreCmd) -> Result<RpcResponse, Reply> {
        let (reply, got) = oneshot::channel();
        let gone = || refuse(StatusCode::SERVICE_UNAVAILABLE, "the node is stopping");
        self.core.send(make(reply)).await.map_err(|_| gone())?;
        match tokio::time::timeout(ANSWER_TIMEOUT, got).await {
            Ok(r) => r.map_err(|_| gone()),
            Err(_) => Err(refuse(StatusCode::GATEWAY_TIMEOUT, "no answer yet: the request may still be carried out")),
        }
    }

    /// How this node stands, with what its L1 thread is at.
    async fn status(&self) -> Result<Value, Reply> {
        let busy = || refuse(StatusCode::SERVICE_UNAVAILABLE, "the state machine is busy");
        match tokio::time::timeout(STATUS_TIMEOUT, self.ask(RpcRequest::Status)).await.map_err(|_| busy())?? {
            RpcResponse::Ok(mut v) => {
                v["l1"] = self.l1.to_json();
                v["disk"] = crate::health::disk(&self.dir).unwrap_or_default();
                v["alarms"] = self.alarms.to_json();
                v["till"] = self.earned.as_ref().map_or(Value::Null, |t| t());
                v["unix_us"] = json!(crate::peers::now());
                Ok(v)
            }
            RpcResponse::Err(e) => Err(refuse(StatusCode::INTERNAL_SERVER_ERROR, &e)),
        }
    }

    /// The number and the slot of the batch that an action sent now goes into, and where the sealed orders for it stand. An account's signature is for one slot, and the last
    /// certified state may be behind.
    async fn next(&self) -> Reply {
        let status = if self.gateway() {
            let (_, b) = self.sequencers.look("/status", ANSWER_TIMEOUT).await;
            serde_json::from_slice::<Value>(&b).ok().and_then(|mut v| Some(v.get_mut("ok")?.take()))
        } else {
            self.status().await.ok()
        };
        match status.as_ref().and_then(next_proposal) {
            Some(next) => answer(RpcResponse::Ok(next)),
            _ => refuse(StatusCode::SERVICE_UNAVAILABLE, "the sequencer does not say which batch is next"),
        }
    }

    async fn ready(&self) -> Reply {
        match self.status().await {
            Ok(v) => match unready(self.role, &self.l1, &v) {
                why if why.is_empty() => answer(RpcResponse::Ok(json!({ "ready": true, "role": self.role.as_str() }))),
                why => refuse(StatusCode::SERVICE_UNAVAILABLE, &why.join("; ")),
            },
            Err(r) => r,
        }
    }

    async fn metrics(&self) -> Reply {
        // One that does not answer in time is not ready, and that is what there is to say of it.
        let (why, v) = match self.status().await {
            Ok(v) => (unready(self.role, &self.l1, &v), v),
            Err(_) => (vec!["busy".into()], json!({ "l1": self.l1.to_json(), "alarms": self.alarms.to_json() })),
        };
        let mut r = reply(StatusCode::OK, metrics(self.role, &why, &v).into_bytes(), true);
        r.headers_mut().insert(header::CONTENT_TYPE, HeaderValue::from_static("text/plain; version=0.0.4"));
        r
    }

    async fn asked(&self, req: RpcRequest) -> Reply {
        self.ask(req).await.map_or_else(|r| r, answer)
    }

    /// What the sequencer says to a look at `path`.
    async fn sequencer_says(&self, path: &str) -> Reply {
        let (status, b) = self.sequencers.look(path, ANSWER_TIMEOUT).await;
        reply_bytes(status, b, true)
    }

    /// Pass a request on, as it came, to the process at `at`, which is no node.
    async fn pass(&self, at: &str, method: Method, path: &str, body: Vec<u8>) -> (StatusCode, Vec<u8>) {
        let failed = |e: String| (StatusCode::BAD_GATEWAY, json!({ "error": format!("whoever answers for this: {e}") }).to_string().into_bytes());
        match self.http.request(method, format!("{at}{path}")).timeout(ANSWER_TIMEOUT).header(header::CONTENT_TYPE, "application/json").body(body).send().await {
            Ok(r) => {
                let status = r.status();
                read_limited(r).await.map_or_else(failed, |b| (status, b))
            }
            Err(e) => failed(e.to_string()),
        }
    }

    /// Wait until this node has seen every batch the sequencer has, so that a wallet that reads `/state` next finds its notes. Both say how many in their status, whose size has nothing to do with
    /// how many notes there are.
    async fn catch_up(&self) {
        let end = Instant::now() + CATCH_UP;
        let mut want = None;
        while Instant::now() < end {
            if want.is_none() {
                let (_, b) = self.sequencers.look("/status", ANSWER_TIMEOUT).await;
                want = serde_json::from_slice::<Value>(&b).ok().and_then(|v| v["ok"]["batches"].as_u64());
            }
            if let Some(want) = want {
                match self.ask(RpcRequest::Status).await {
                    Ok(RpcResponse::Ok(v)) if v["batches"].as_u64().is_some_and(|n| n >= want) => return,
                    Err(_) => return,
                    _ => {}
                }
            }
            tokio::time::sleep(Duration::from_millis(50)).await;
        }
    }

    fn authorized(&self, h: &HeaderMap) -> bool {
        let Some(want) = &self.token else { return true };
        let got = h.get(header::AUTHORIZATION).and_then(|v| v.to_str().ok()).and_then(|v| v.strip_prefix("Bearer "));
        got.is_some_and(|g| same(g.as_bytes(), want.as_bytes()))
    }

    /// Who sends a message to `/peer`, as far as its header says: read before its body is.
    fn speaker(&self, h: &HeaderMap) -> Result<Speaker, String> {
        match h.get(header::AUTHORIZATION).and_then(|v| v.to_str().ok()).filter(|a| a.starts_with(peers::SCHEME)) {
            Some(a) => self.known.read().unwrap_or_else(|e| e.into_inner()).signer(&self.vault, self.me, a).map(Speaker::Signed),
            None if self.outside => Ok(Speaker::Nobody),
            None if self.authorized(h) => Ok(Speaker::Own),
            None => Err("no such peer".into()),
        }
    }

    async fn peer(&self, by: Speaker, headers: &HeaderMap, body: &[u8]) -> Reply {
        // A web page can send this type only where the answer to a preflight allows it, and here it does not.
        let json_type = headers.get(header::CONTENT_TYPE).and_then(|v| v.to_str().ok()).is_some_and(|v| v.starts_with("application/json"));
        let version = frame::content_type(body);
        let framed = version.is_some();
        if !json_type && !version.is_some_and(|mime| headers.get(header::CONTENT_TYPE).is_some_and(|v| v == mime)) {
            return reply(StatusCode::UNSUPPORTED_MEDIA_TYPE, json!({ "error": "unsupported peer message type" }).to_string().into_bytes(), false);
        }
        let (from, mut msg) = if framed {
            let Some(sender) = frame::sender(body) else { return refuse(StatusCode::BAD_REQUEST, "missing peer") };
            match by {
                Speaker::Own => {}
                Speaker::Signed(s) if s.from == sender && s.sent(body) => {
                    if let Err(why) = self.heard.lock().unwrap_or_else(|e| e.into_inner()).take(&s) {
                        return refuse(StatusCode::CONFLICT, &why);
                    }
                }
                _ => return refuse(StatusCode::UNAUTHORIZED, "a frame needs its peer's word"),
            }
            let decoded = frame::decode(body, Some(sender), &mut self.orders.lock().unwrap_or_else(|e| e.into_inner()));
            match decoded {
                Some(frame::Read::Primed) => return success(Vec::<WireMsg>::new(), false),
                Some(frame::Read::Missing(ids)) => {
                    let bytes = ids.into_iter().flatten().collect();
                    return binary_reply(StatusCode::PRECONDITION_REQUIRED, bytes);
                }
                Some(frame::Read::Message(p, msg)) => (p, msg),
                _ => return refuse(StatusCode::BAD_REQUEST, "invalid peer frame"),
            }
        } else {
            match self.legacy_peer(by, body) { Ok(pair) => pair, Err(r) => return r }
        };
        if let WireMsg::GossipAction { action, .. } = &mut msg
            && matches!(from, PeerId::Producer(_))
            && let Some(order) = frame::public_order(action)
        {
            self.orders.lock().unwrap_or_else(|e| e.into_inner()).keep(order);
        }
        let accepts = headers.get(header::ACCEPT);
        let v2 = accepts.is_some_and(|v| v == frame::MIME || v == frame::FULL);
        let compact = if accepts.is_some_and(|v| v == frame::MIME || v == frame::OLD) && matches!(msg, WireMsg::FetchBody { .. } | WireMsg::SampleDa { .. }) {
            Some(frame::Include::References)
        } else if framed || v2 || accepts.is_some_and(|v| v == frame::OLD || v == frame::OLD_FULL) {
            Some(frame::Include::All)
        } else {
            None
        };
        self.dispatch_peer(from, msg, compact, v2).await
    }

    fn legacy_peer(&self, by: Speaker, body: &[u8]) -> Result<(PeerId, WireMsg), Reply> {
        let read = parse::<PeerBody>(body).map(|b| match b {
            PeerBody::Envelope(PeerEnvelope { from, msg }) | PeerBody::Pair(from, msg) => (from, msg),
        });
        let (from, msg) = match read.or_else(|e| match serde_json::from_slice(body) {
            Ok(RpcRequest::PeerMessage { from, msg }) => Ok((from, msg)),
            _ => Err(e),
        }) {
            Ok(x) => x,
            Err(e) => return Err(reply(StatusCode::BAD_REQUEST, json!({ "error": e }).to_string().into_bytes(), false)),
        };
        let no = |why: &str| reply(StatusCode::UNAUTHORIZED, json!({ "error": why }).to_string().into_bytes(), false);
        let from = match by {
            Speaker::Own => from,
            Speaker::Signed(s) if !s.sent(body) => return Err(no("another body than the one that is signed")),
            Speaker::Signed(s) if s.from == from => match self.heard.lock().unwrap_or_else(|e| e.into_inner()).take(&s) {
                Ok(()) => from,
                // Who brings another's message once more has a stranger's word: what everybody may ask is answered as to anybody, and nothing else is done or told again.
                Err(_) if peers::is_open(&msg) => PeerId::LightClient(u32::MAX),
                Err(why) => return Err(reply(StatusCode::CONFLICT, json!({ "error": why }).to_string().into_bytes(), false)),
            },
            Speaker::Signed(_) => return Err(no("signed for another peer than it says it is of")),
            // Nobody's place in the network: the answer goes back by this connection and no other.
            Speaker::Nobody if peers::is_open(&msg) => PeerId::LightClient(u32::MAX),
            Speaker::Nobody => return Err(no("this node is told such things by the members and the sequencer, who sign them")),
        };
        Ok((from, msg))
    }

    async fn dispatch_peer(&self, from: PeerId, msg: WireMsg, compact: Option<frame::Include<'static>>, v2: bool) -> Reply {
        let (tx, got) = oneshot::channel();
        if self.core.send(CoreCmd::Peer { from, msg, reply: PeerReply { tx, prover: None } }).await.is_err() {
            return reply(StatusCode::SERVICE_UNAVAILABLE, json!({ "error": "the node is stopping" }).to_string().into_bytes(), false);
        }
        match got.await {
            Ok(Ok(answers)) if compact.is_some() && answers.iter().any(frame::hot) => match frame::encode_version(None, answers, compact.expect("binary reply"), v2) {
                Ok(b) => binary_reply(StatusCode::OK, b),
                Err(e) => refuse(StatusCode::INTERNAL_SERVER_ERROR, &e),
            },
            Ok(Ok(answers)) => success(answers, false),
            Ok(Err(why)) => reply(StatusCode::BAD_REQUEST, json!({ "error": why }).to_string().into_bytes(), false),
            Err(_) => reply(StatusCode::SERVICE_UNAVAILABLE, json!({ "error": "the node is stopping" }).to_string().into_bytes(), false),
        }
    }

    /// A message of a prover outside, and what the state machine answers it.
    async fn of_prover(&self, by: Asker, msg: WireMsg) -> Result<Vec<WireMsg>, Reply> {
        let gone = || refuse(StatusCode::SERVICE_UNAVAILABLE, "the node is stopping");
        let (tx, got) = oneshot::channel();
        let prover = matches!(msg, WireMsg::SubmitProverOutput { .. }).then_some(by);
        self.core.send(CoreCmd::Peer { from: by.peer(), msg, reply: PeerReply { tx, prover } }).await.map_err(|_| gone())?;
        got.await.map_err(|_| gone())?.map_err(|e| refuse(StatusCode::UNPROCESSABLE_ENTITY, &e))
    }

    /// `GET` [`prove::LEASE_PATH`]: a job, as soon as there is one.
    async fn lease(&self, by: Asker, q: Option<&str>) -> Reply {
        let (book, theirs) = (hex::encode(step_book().book_digest()), query(q, "book").unwrap_or("none that it names"));
        if theirs != book {
            return refuse(StatusCode::CONFLICT, &format!("this network's ledger is of the step book {book}, and the prover's program has {theirs}: prove with a build of the network's own commit"));
        }
        // Half open, as a span of the log is.
        let within = match (query(q, "start_seq"), query(q, "end_seq")) {
            (Err(_), Err(_)) => None,
            (Ok(a), Ok(b)) => match (a.parse::<u64>(), b.parse::<u64>()) {
                (Ok(a), Ok(b)) if a < b => Some((a, b - 1)),
                _ => return refuse(StatusCode::BAD_REQUEST, "start_seq and end_seq are the numbers of a batch and of one after it"),
            },
            _ => return refuse(StatusCode::BAD_REQUEST, "start_seq and end_seq go together"),
        };
        let beside = query(q, "beside") == Ok("1");
        let wait = query_num(q, "wait_ms").map_or(Duration::ZERO, Duration::from_millis).min(prove::MOST_WAIT);
        let (end, mut stop) = (Instant::now() + wait, self.stop.clone());
        loop {
            let job = match self.of_prover(by, if beside { WireMsg::PollBatchProof { prover_id: by.id } } else { WireMsg::PollProverJob { prover_id: by.id, within } }).await {
                Ok(m) => m.into_iter().find_map(|m| if let WireMsg::ProverJobAssigned { job } = m { job } else { None }),
                Err(r) => return r,
            };
            if job.is_some() || Instant::now() >= end {
                return success(Lease { prover_id: by.id, profile: self.profile.clone(), job }, false);
            }
            tokio::select! {
                () = set(&mut stop) => return refuse(StatusCode::SERVICE_UNAVAILABLE, "the node is stopping"),
                () = tokio::time::sleep(LEASE_POLL) => {}
            }
        }
    }

    /// `POST` [`prove::SUBMIT_PATH`]: a proof, which the state machine checks before it answers.
    async fn proved(&self, by: Asker, body: &[u8]) -> Reply {
        if !by.sent(body) {
            return refuse(StatusCode::UNAUTHORIZED, "another body than the one that is signed");
        }
        match parse::<ProverOutput>(body) {
            Ok(output) => self.of_prover(by, WireMsg::SubmitProverOutput { output }).await.map_or_else(|r| r, |_| answer(RpcResponse::Ok(json!("accepted")))),
            Err(e) => refuse(StatusCode::BAD_REQUEST, &e),
        }
    }

    /// Whether the sequencer has to be asked, because this node only serves wallets.
    fn gateway(&self) -> bool {
        self.role == RoleKind::LightClient
    }

    /// What is under `/credentials`.
    async fn credentials(&self, method: &Method, path: &str, body: Vec<u8>) -> Reply {
        let what = path.strip_prefix("/credentials").unwrap_or("");
        if method == Method::GET {
            let what = match what {
                "" => DoorsQuery::All,
                "/tree" => DoorsQuery::Tree,
                w => match w.strip_prefix("/claim/") {
                    Some(tag) => DoorsQuery::Claim { tag_hex: tag.into() },
                    None => return refuse(StatusCode::NOT_FOUND, "no such thing here"),
                },
            };
            // What the faucet pays only the node beside it knows.
            if what == DoorsQuery::All && self.gateway() && !self.sequencers.is_empty() {
                let (status, b) = self.sequencers.only(Method::GET, path, Bytes::new(), ANSWER_TIMEOUT).await;
                if status.is_success() {
                    return reply_bytes(status, b, true);
                }
            }
            let all = what == DoorsQuery::All;
            return match self.ask(RpcRequest::GetDoors { what }).await {
                Ok(RpcResponse::Ok(mut v)) if all && !v.is_null() => {
                    if let Some(d) = &self.credentials {
                        v["faucet"]["lamports"] = d.pays().await;
                    }
                    answer(RpcResponse::Ok(v))
                }
                r => r.map_or_else(|r| r, answer),
            };
        }
        match what {
            "/vote" => self.act(path, body, crate::credentials::vote).await,
            "/enroll" | "/claim" if self.gateway() => {
                // The issuer is beside the first sequencer.
                let (status, b) = self.sequencers.only(method.clone(), path, body.into(), ANSWER_TIMEOUT).await;
                if status.is_success() {
                    self.catch_up().await;
                }
                reply_bytes(status, b, true)
            }
            "/enroll" | "/claim" => {
                let Some(desk) = &self.credentials else { return refuse(StatusCode::NOT_FOUND, "this node has no issuer of credentials") };
                match if what == "/enroll" { self.enroll(desk, body).await } else { self.claim(desk, body).await } {
                    Ok(v) => answer(RpcResponse::Ok(v)),
                    Err(e) => refuse(StatusCode::BAD_REQUEST, &e),
                }
            }
            _ => refuse(StatusCode::NOT_FOUND, "no such thing here"),
        }
    }

    /// Ask the state machine, where an answer that is no JSON is an error too.
    async fn asks(&self, req: RpcRequest) -> Result<Value, String> {
        match self.ask(req).await {
            Ok(RpcResponse::Ok(v)) => Ok(v),
            Ok(RpcResponse::Err(e)) => Err(e),
            Err(r) => Err(format!("the node does not answer ({})", r.status())),
        }
    }

    /// Have the ledger know what the issuer has to say, if it does not.
    /// Loops until the issuer has nothing further to publish (so a retried pending word that
    /// commits an earlier enrollment immediately yields a fresh word at `issuer_nonce + 1`).
    pub(crate) async fn issuer_speaks(&self, desk: &crate::credentials::Desk) -> Result<Value, String> {
        let _one = desk.speaks.lock().await;
        let mut last = Value::Null;
        for _ in 0..6 {
            let at = serde_json::from_value(self.asks(RpcRequest::GetDoors { what: DoorsQuery::Issued }).await?).map_err(|e| e.to_string())?;
            let Some(action) = desk.next(at).await? else {
                return Ok(last);
            };
            match self.asks(RpcRequest::SubmitAction { action }).await {
                Ok(v) => last = v,
                Err(_) => continue,
            }
        }
        // Final attempt surfaces the error if still unable to advance.
        let at = serde_json::from_value(self.asks(RpcRequest::GetDoors { what: DoorsQuery::Issued }).await?).map_err(|e| e.to_string())?;
        match desk.next(at).await? {
            Some(action) => self.asks(RpcRequest::SubmitAction { action }).await,
            None => Ok(last),
        }
    }

    /// Whether the ledger has the directory's setup. Where it has not, hand it in.
    async fn sets_up_the_directory(&self, op: &crate::names::v2::Op) -> Result<bool, String> {
        if !self.asks(RpcRequest::GetNames { whole: false }).await?["v2"].is_null() {
            return Ok(true);
        }
        let action = MempoolAction::Name { tx_hex: hex::encode(op.encode()) };
        self.asks(RpcRequest::SubmitAction { action }).await.map(|_| false)
    }

    /// Enroll somebody. The answer is there when the ledger has them.
    async fn enroll(&self, desk: &crate::credentials::Desk, body: Vec<u8>) -> Result<Value, String> {
        let slot = desk.enroll(body).await?;
        self.issuer_speaks(desk).await?;
        let told = self.asks(RpcRequest::GetDoors { what: DoorsQuery::All }).await?;
        Ok(json!({ "slot": slot.to_string(), "era": told["era"] }))
    }

    /// Have the ledger take a claim, and the faucet pay it. Whoever claimed and was not paid claims again for the same address.
    async fn claim(&self, desk: &crate::credentials::Desk, body: Vec<u8>) -> Result<Value, String> {
        if !desk.pays_claims() {
            return Err("nothing is paid for claims here".into());
        }
        let c = crate::credentials::claim(&body)?;
        if let Err(e) = self.asks(RpcRequest::SubmitAction { action: c.action }).await {
            let owed = self.asks(RpcRequest::GetDoors { what: DoorsQuery::Claim { tag_hex: c.tag.clone() } }).await;
            if !crate::credentials::acted(&e) || owed.is_ok_and(|o| o["to"] != c.to.as_str()) {
                return Err(e);
            }
        }
        desk.pay(c.tag).await
    }

    async fn rpc(&self, body: Vec<u8>) -> Reply {
        let req = match parse::<RpcRequest>(&body) {
            Ok(RpcRequest::PeerMessage { .. }) => return refuse(StatusCode::BAD_REQUEST, "messages of peers go to /peer"),
            Ok(r) => r,
            Err(e) => return refuse(StatusCode::BAD_REQUEST, &e),
        };
        if self.gateway() && matches!(req, RpcRequest::SubmitAction { .. } | RpcRequest::GetTicketKeys { .. }) {
            // The keys of a ticket are the same however often they are asked for.
            let again = || if let RpcRequest::SubmitAction { action } = &req { upstream::once(action) } else { true };
            let (status, b) = self.sequencers.act("/rpc", body.into(), ANSWER_TIMEOUT, again).await;
            return reply_bytes(status, b, true);
        }
        match self.ask(req).await {
            Ok(r) => match serde_json::to_vec(&r) {
                Ok(b) => reply(StatusCode::OK, b, true),
                Err(e) => refuse(StatusCode::INTERNAL_SERVER_ERROR, &e.to_string()),
            },
            Err(r) => r,
        }
    }

    /// An action for the sequencer, of a request that `read` understands.
    async fn act(&self, path: &str, body: Vec<u8>, read: impl FnOnce(&[u8]) -> Result<MempoolAction, String>) -> Reply {
        let action = match read(&body) {
            Ok(a) => a,
            Err(e) => return refuse(StatusCode::BAD_REQUEST, &e),
        };
        if !self.gateway() {
            return self.asked(RpcRequest::SubmitAction { action }).await;
        }
        let mint = Proofs::of(&action);
        let (status, b) = self.sequencers.act(path, body.into(), ANSWER_TIMEOUT, || upstream::once(&action)).await;
        if status.is_success() && let Some(m) = mint {
            let proofs = self.proofs.clone();
            // The piece is minted whether or not this disk takes its proof.
            if let Ok(Err(e)) = aside(move || proofs.keep(&m)).await {
                eprintln!("the proof of a piece is not kept: {e}");
            }
        }
        // A receipt is a promise; the others are answered when their batch is there.
        if status.is_success() && !matches!(path, "/submit" | "/improve") {
            self.catch_up().await;
        }
        reply_bytes(status, b, true)
    }

    // --- Names ([`crate::names_desk`]) ---

    /// The directory as the last certified batch left it. With `whole`, its records too.
    async fn directory(&self, whole: bool) -> Result<Value, Reply> {
        match self.ask(RpcRequest::GetNames { whole }).await? {
            RpcResponse::Ok(v) => Ok(v),
            RpcResponse::Err(e) => Err(refuse(StatusCode::INTERNAL_SERVER_ERROR, &e)),
        }
    }

    async fn names_v2(&self, method: &Method, path: &str, body: Vec<u8>, permit: Option<tokio::sync::OwnedSemaphorePermit>) -> Result<Reply, Reply> {
        let Some(local) = self.local_names.clone() else {
            return Err(refuse(StatusCode::NOT_FOUND, "experimental naming is disabled"));
        };
        let post = matches!(path.split('/').next(), Some("ask" | "query" | "release" | "blame")) || path.starts_with("toprf/");
        if (post && method != Method::POST) || (!post && method != Method::GET) {
            return Err(refuse(StatusCode::METHOD_NOT_ALLOWED, "wrong directory method"));
        }
        let full = matches!(path.split('/').next(), Some("release" | "blame" | "escrow" | "approval"));
        let mirror = matches!(path.split('/').next(), Some("snapshot" | "tables" | "ask" | "query"));
        let mut value = self.directory(full).await?;
        if mirror && !local.cached(&value["v2"]) { value = self.directory(true).await?; }
        local.check_view(&value).map_err(|e| refuse(StatusCode::CONFLICT, &e))?;
        if path.is_empty() { return Ok(answer(RpcResponse::Ok(value))); }
        let path = path.to_owned();
        let served = aside(move || {
            // A disconnected client must not release capacity while its
            // blocking verification still holds a request and the seat log.
            let _permit = permit;
            local.serve(&value["v2"], &path, &body)
        }).await?;
        served.map(octets).map_err(|e| refuse(StatusCode::BAD_REQUEST, &e))
    }

    /// Public certified `DRGACT05` descriptor for `GET /names/v2/snapshot`.
    async fn v2_snapshot(&self) -> Result<Reply, Reply> {
        let mut value = self.directory(false).await?;
        if value["v2"].is_null() {
            return Err(refuse(StatusCode::NOT_FOUND, "no v2 directory on this network"));
        }
        if !self.v2_mirror.cached_snapshot(&value["v2"]) {
            value = self.directory(true).await?;
            if value["v2"].is_null() {
                return Err(refuse(StatusCode::NOT_FOUND, "no v2 directory on this network"));
            }
        }
        let mirror = self.v2_mirror.clone();
        aside(move || mirror.snapshot(&value["v2"]))
            .await?
            .map(octets)
            .map_err(|e| refuse(StatusCode::INTERNAL_SERVER_ERROR, &e))
    }

    /// Stateless single-shot 3-table vPIR query for `POST /names/v2/ask/<64-hex-snapshot>`.
    async fn v2_ask(&self, digest: &str, body: Vec<u8>) -> Result<Reply, Reply> {
        let mut value = self.directory(false).await?;
        if value["v2"].is_null() {
            return Err(refuse(StatusCode::NOT_FOUND, "no v2 directory on this network"));
        }
        if !self.v2_mirror.cached_mirror(&value["v2"]) {
            value = self.directory(true).await?;
            if value["v2"].is_null() {
                return Err(refuse(StatusCode::NOT_FOUND, "no v2 directory on this network"));
            }
        }
        let (mirror, digest) = (self.v2_mirror.clone(), digest.to_owned());
        match aside(move || mirror.ask(&value["v2"], &digest, &body)).await? {
            Ok(b) => Ok(octets(b)),
            Err(No::Again) => Err(refuse(StatusCode::CONFLICT, "the directory has changed: ask for its snapshot again")),
            Err(No::Bad(e)) => Err(refuse(StatusCode::BAD_REQUEST, &e)),
        }
    }

    /// The same certified arrays as /state, without serializing the note history.
    async fn desk_list(&self, field: &str) -> Result<Vec<Value>, Reply> {
        match self.ask(RpcRequest::GetDeskStateSince { leaves: usize::MAX, spent: usize::MAX, records: usize::MAX }).await? {
            RpcResponse::Ok(mut v) => {
                let mut take = |name: &str| v.get_mut(name).and_then(Value::as_array_mut).map(std::mem::take).unwrap_or_default();
                if field == "bounties" {
                    let mut entries = take("contracts");
                    entries.extend(take("brains"));
                    Ok(entries)
                } else {
                    Ok(take(field))
                }
            }
            r => Err(answer(r)),
        }
    }

    /// The studio ([`crate::studio_desk`]): reads the cached `Arc<Book>` snapshot directly with zero core-thread hex serialization.
    async fn studio(&self, path: &str) -> Reply {
        match path {
            "" => self.asked(RpcRequest::GetStudio { whole: false }).await,
            "/whole" => {
                let book = self.studio.borrow().clone();
                if let Some(b) = self.proofs.cached_whole(&book) {
                    return octets_bytes(b);
                }
                let proofs = self.proofs.clone();
                match aside(move || proofs.sync_and_whole(&book)).await {
                    Ok(Ok(b)) => octets_bytes(b),
                    Ok(Err(e)) => refuse(StatusCode::INTERNAL_SERVER_ERROR, &e),
                    Err(r) => r,
                }
            }
            "/showcase" => {
                let book = self.studio.borrow().clone();
                if let Some(b) = self.proofs.cached_showcase(&book) {
                    return reply_bytes(StatusCode::OK, b, false);
                }
                let proofs = self.proofs.clone();
                match aside(move || proofs.sync_and_showcase(&book)).await {
                    Ok(Ok(b)) => reply_bytes(StatusCode::OK, b, false),
                    Ok(Err(e)) => {
                        eprintln!("the archive of the studio's shown pieces is behind: {e}");
                        let p = self.proofs.clone();
                        match aside(move || p.studio_store().public_showcase()).await {
                            Ok(list) => success(list, false),
                            Err(r) => r,
                        }
                    }
                    Err(r) => r,
                }
            }
            _ => if let Some(id) = path.strip_prefix("/piece/").filter(|id| crate::studio_desk::is_studio_id(id)).map(String::from) {
                let book = self.studio.borrow().clone();
                if let Some(cached) = self.proofs.cached_piece(&book, &id) {
                    return match cached {
                        Some(b) => octets_bytes(b),
                        None => refuse(StatusCode::NOT_FOUND, "no shown studio piece of that id"),
                    };
                }
                let proofs = self.proofs.clone();
                // A piece whose picture is not shown is not here to be had: what there is of it is in the book, for its holder's wallet.
                match aside(move || {
                    let res = proofs.sync_and_piece(&book, &id);
                    (id, res)
                })
                .await
                {
                    Ok((_, Ok(Some(b)))) => octets_bytes(b),
                    Ok((_, Ok(None))) => refuse(StatusCode::NOT_FOUND, "no shown studio piece of that id"),
                    Ok((id, Err(e))) => {
                        eprintln!("the archive of the studio's shown pieces is behind: {e}");
                        let p = self.proofs.clone();
                        match aside(move || p.served_piece(&id)).await {
                            Ok(Some(b)) => octets(b),
                            Ok(None) => refuse(StatusCode::NOT_FOUND, "no shown studio piece of that id"),
                            Err(r) => r,
                        }
                    }
                    Err(r) => r,
                }
            } else {
                match path.strip_prefix("/proof/").filter(|p| is_process(p)).map(String::from) {
                    Some(p) => {
                        let proofs = self.proofs.clone();
                        match aside(move || proofs.get(&p)).await {
                            Ok(Some(b)) => octets(b),
                            Ok(None) => refuse(StatusCode::NOT_FOUND, "this node has no proof of that piece"),
                            Err(r) => r,
                        }
                    }
                    None => refuse(StatusCode::NOT_FOUND, "no such thing here"),
                }
            },
        }
    }

    /// An agent, with its account as [`RpcRequest::GetAccountLightProof`] has it: whoever asks can check that the commitment there is of this agent and no other.
    async fn agent(&self, address: &str) -> Reply {
        let account_key = match root_of_hex(address) {
            Ok(k) => k,
            Err(e) => return refuse(StatusCode::BAD_REQUEST, &e),
        };
        self.ask_core(|reply| CoreCmd::AgentOpening { key: account_key, reply }).await.map_or_else(|r| r, answer)
    }

    async fn route(&self, method: &Method, path: &str, q: Option<&str>, body: Vec<u8>, permit: Option<tokio::sync::OwnedSemaphorePermit>) -> Reply {
        let bad = |e: String| refuse(StatusCode::BAD_REQUEST, &e);
        use solana_squared_wire::launchpad as lp;
        if method == Method::GET && path == lp::VENUES {
            if q.is_some() || !body.is_empty() {
                return bad("Invalid launchpad request.".into());
            }
            return self.asked(RpcRequest::GetLaunchpad).await;
        }
        if method == Method::POST && path == lp::PREPARE {
            if q.is_some() || body.len() > front::post_limit(path) { return bad("Invalid launchpad request.".into()); }
            let Ok(ask) = serde_json::from_slice(&body) else { return bad("Invalid launchpad request.".into()); };
            return self.asked(RpcRequest::PrepareLaunchpad { ask }).await;
        }
        if method == Method::POST && matches!(path, lp::CREATE | lp::OPEN | lp::CLOSE | lp::TRADE | lp::RELEASE | lp::REDEEM) {
            if q.is_some() || body.len() > front::post_limit(path) {
                return bad("Invalid launchpad request.".into());
            }
            return self.act(path, body, |b| crate::book::launchpad::Request::parse(path, b)).await;
        }
        if path.starts_with("/sync/") {
            return self.sync_request(method, path, q, body).await;
        }
        if (method == Method::GET && path == blind_names::PARAMS)
            || (method == Method::POST && blind_names::limit(path).is_some()) {
            return self.blind_names(path, body).await.unwrap_or_else(|e| e);
        }
        // /names already includes the public v2 metadata and its account
        // proof. A provisioned seat additionally checks the pinned view.
        if method == Method::GET && path == "/names/v2" && self.local_names.is_none() {
            return self.asked(RpcRequest::GetNames { whole: false }).await;
        }
        if method == Method::GET && path == "/names/v2/snapshot" && self.local_names.is_none() {
            return self.v2_snapshot().await.unwrap_or_else(|r| r);
        }
        if method == Method::POST && self.local_names.is_none()
            && let Some(digest) = public_v2_ask(path)
        {
            return self.v2_ask(digest, body).await.unwrap_or_else(|r| r);
        }
        if path == "/names/v2" || path.starts_with("/names/v2/") {
            let sub = path.strip_prefix("/names/v2/").unwrap_or("");
            if method == Method::POST && sub == "submit" {
                return self.act(path, body, |b| {
                    use crate::names::v2::Op;
                    let op: Op = parse(b)?;
                    Ok(MempoolAction::Name { tx_hex: hex::encode(op.encode()) })
                }).await;
            }
            return self.names_v2(method, sub, body, permit).await.unwrap_or_else(|r| r);
        }
        if path == "/layers" || path.starts_with("/layers/") {
            let Some(at) = &self.layers else { return refuse(StatusCode::NOT_FOUND, "nothing shows the layers of this network") };
            let (status, b) = self.pass(at, method.clone(), path, body).await;
            return reply(status, b, true);
        }
        if method == Method::GET && crate::explorer::asked(path) {
            let Some(at) = &self.explorer else { return refuse(StatusCode::NOT_FOUND, "nobody keeps an index of this network") };
            let (status, b) = self.pass(at, Method::GET, path, Vec::new()).await;
            return reply(status, b, true);
        }
        if path == "/credentials" || path.starts_with("/credentials/") {
            return self.credentials(method, path, body).await;
        }
        if method == Method::GET {
            if let Some(key) = path.strip_prefix("/programs/") {
                let tx = match q.map(|s| root_of_hex(s.strip_prefix("tx=").unwrap_or(""))).transpose() {
                    Ok(t) => t,
                    Err(e) => return bad(e),
                };
                return match root_of_hex(key) {
                    Ok(account_key) => self.asked(RpcRequest::GetProgram { account_key, tx }).await,
                    Err(e) => bad(e),
                };
            }
            if let Some(key) = crate::front::deployed_at(path) {
                return match root_of_hex(key) {
                    Ok(address) => self.asked(RpcRequest::GetDeployment { address }).await,
                    Err(e) => bad(e),
                };
            }
            if let Some(n) = path.strip_prefix("/messages/") {
                return match n.parse() {
                    Ok(entry) => self.asked(RpcRequest::GetMessage { entry }).await,
                    Err(_) => bad("an entry's number".into()),
                };
            }
            if let Some(key) = path.strip_prefix("/light/account/") {
                return match root_of_hex(key) {
                    Ok(account_key) => self.asked(RpcRequest::GetAccountLightProof { account_key }).await,
                    Err(e) => bad(e),
                };
            }
            if let Some(n) = path.strip_prefix("/child/") {
                return match n.parse() {
                    Ok(child) => self.asked(RpcRequest::GetChild { child }).await,
                    Err(_) => bad("a child's number".into()),
                };
            }
            if let Some(p) = path.strip_prefix("/ledger/") {
                return match p.split('/').take(dsig_solana_wire::wind_out::MAX_WAY + 1).map(root_of_hex).collect() {
                    Ok(path) => self.asked(RpcRequest::GetLedger { path }).await,
                    Err(e) => bad(e),
                };
            }
            if let Some((number, key)) = path.strip_prefix("/light/certified/").and_then(|p| p.split_once('/')) {
                return match (number.parse(), root_of_hex(key)) {
                    (Ok(number), Ok(account_key)) => self.asked(RpcRequest::GetCertifiedAccount { number, account_key }).await,
                    (_, Err(e)) => bad(e),
                    (Err(_), _) => bad("a statement's number".into()),
                };
            }
            if let Some(key) = path.strip_prefix("/agents/brain/") {
                return self.asked(RpcRequest::GetAgentBrain { key_hex: key.into() }).await;
            }
            if let Some(slot) = path.strip_prefix("/agents/beacon/") {
                return match slot.parse() {
                    Ok(slot) => self.asked(RpcRequest::GetAgentBeacon { slot }).await,
                    Err(_) => bad("a slot's number".into()),
                };
            }
            if let Some(address) = path.strip_prefix("/light/agent/") {
                return self.agent(address).await;
            }
            if let Some(seq) = path.strip_prefix("/light/batch/") {
                return match seq.parse() {
                    Ok(seq) if q == Some("package=1") => self.ask(RpcRequest::GetBatch { seq }).await
                        .map_or_else(|r| r, |r| answer(state_light::project(r))),
                    Ok(seq) => self.asked(RpcRequest::GetBatch { seq }).await,
                    Err(_) => bad("a batch's number".into()),
                };
            }
            if let Some(of) = path.strip_prefix("/studio").filter(|p| p.is_empty() || p.starts_with('/')) {
                return self.studio(of).await;
            }
            return match path {
                "/names" => self.asked(RpcRequest::GetNames { whole: false }).await,
                "/health" if self.core.is_closed() => refuse(StatusCode::SERVICE_UNAVAILABLE, "the node is stopping"),
                "/health" => answer(RpcResponse::Ok(json!({ "status": "ready", "role": self.role.as_str() }))),
                "/ready" => self.ready().await,
                "/status" => self.status().await.map_or_else(|r| r, |v| answer(RpcResponse::Ok(v))),
                "/metrics" => self.metrics().await,
                "/manifest" => reply_bytes(StatusCode::OK, self.manifest.clone(), true),
                "/network" => self.asked(RpcRequest::GetNetwork).await,
                "/next" => self.next().await,
                "/fees/quote" if self.gateway() => {
                    let target = q.map_or_else(|| path.to_string(), |args| format!("{path}?{args}"));
                    self.sequencer_says(&target).await
                }
                "/fees/quote" => match fee_request(q) {
                    Ok(request) => self.asked(request).await,
                    Err(e) => bad(e),
                },
                "/state" => match (query_num(q, "leaves"), query_num(q, "spent"), query_num(q, "records")) {
                    (Ok(leaves), Ok(spent), Ok(records)) => self.asked(RpcRequest::GetDeskStateSince { leaves, spent, records }).await,
                    _ => self.ask(RpcRequest::GetDeskState).await
                        .map_or_else(|r| r, |r| answer(state_light::compact(r))),
                },
                "/light/notes" => {
                    let had = ["leaves", "spent", "records"].map(|n| query_num(q, n).unwrap_or(0));
                    self.asked(RpcRequest::GetNoteHistory { had }).await
                }
                "/pool/buckets" => match query_num(q, "from").and_then(|from| Ok((from, query_num(q, "to")?))) {
                    Ok((from, to)) => self.asked(RpcRequest::GetPoolBuckets { from, to }).await,
                    Err(e) => bad(e),
                },
                "/v1/oblivious/l1-snapshot" => self.l1_snapshot().await,
                crate::l1_snapshot::WITNESS if self.role == RoleKind::Committee && q.is_none() && body.is_empty() => {
                    let desk = self.solana.clone();
                    match aside(move || desk.sign()).await {
                        Ok(Ok(b)) => octets(b),
                        Ok(Err(e)) => refuse(StatusCode::BAD_GATEWAY, &e),
                        Err(r) => r,
                    }
                }
                "/markets" => self.asked(RpcRequest::GetMarkets).await,
                "/claims" => self.asked(RpcRequest::GetClaims).await,
                crate::front::DEPLOYED => self.asked(RpcRequest::GetDeployments).await,
                "/chains" => self.asked(RpcRequest::GetChains).await,
                "/bounties" => self.desk_list("bounties").await.map_or_else(|r| r, |v| answer(RpcResponse::Ok(v.into()))),
                "/agents" => self.desk_list("agents").await.map_or_else(|r| r, |v| answer(RpcResponse::Ok(v.into()))),
                // As the members' tickets' keys, these are checked by whoever seals to them.
                "/slot-keys" if self.gateway() => self.sequencer_says("/slot-keys").await,
                "/slot-keys" => self.asked(RpcRequest::GetSlotColumns).await,
                "/forced-windows" => match query(q, "window").ok().map(|_| query_num(q, "window")).transpose() {
                    Ok(window) if self.gateway() => self.sequencer_says(&window.map_or("/forced-windows".into(), |w: u64| format!("/forced-windows?window={w}"))).await,
                    Ok(window) => self.asked(RpcRequest::GetWindowColumns { window }).await,
                    Err(e) => bad(e),
                },
                // The same: each member's key is checked against the root that the wallet pinned.
                "/ggm/ticket" => match query(q, "owner").map(str::to_string) {
                    // The key is its sender's for this ticket alone, and the members' word of it is checked by whoever seals.
                    Ok(owner_hex) if owner_hex.len() != 64 || !owner_hex.bytes().all(|b| b.is_ascii_hexdigit()) => bad(format!("owner: 32 bytes in hex, and not {owner_hex:?}")),
                    Ok(owner_hex) if self.gateway() => self.sequencer_says(&format!("/ggm/ticket?owner={owner_hex}")).await,
                    Ok(owner_hex) => self.asked(RpcRequest::GetTicket { owner_hex }).await,
                    Err(_) => bad("a ticket is given to a key: ask with ?owner=<32 bytes in hex>, a key made for this ticket alone, and sign the envelope with it".to_string()),
                },
                "/ticket-keys" => {
                    let read = || Ok::<_, String>((query_num(q, "seq")?, query_num(q, "round")?, query_num(q, "ticket")?));
                    match read() {
                        // The keys are checked against the members' roots by whoever seals to them.
                        Ok((seq, round, ticket)) if self.gateway() => {
                            let (seq, round, ticket): (u64, u8, u32) = (seq, round, ticket);
                            self.sequencer_says(&format!("/ticket-keys?seq={seq}&round={round}&ticket={ticket}")).await
                        }
                        Ok((seq, round, ticket)) => self.asked(RpcRequest::GetTicketKeys { seq, round, ticket }).await,
                        Err(e) => bad(e),
                    }
                }
                _ => refuse(StatusCode::NOT_FOUND, "no such thing here"),
            };
        }
        if method != Method::POST {
            return refuse(StatusCode::METHOD_NOT_ALLOWED, "GET or POST");
        }
        match path {
            "/rpc" => self.rpc(body).await,
            "/messages/check" => {
                #[derive(serde::Deserialize)]
                struct Asks { message_hex: String, #[serde(default)] lamports: u64 }
                match serde_json::from_slice::<Asks>(&body) {
                    Ok(a) => self.asked(RpcRequest::CheckMessage { message_hex: a.message_hex, lamports: a.lamports }).await,
                    Err(e) => bad(e.to_string()),
                }
            }
            "/custody" => self.act(path, body, |b| Ok(MempoolAction::WalletAuthority { turn_hex: hex::encode(b) })).await,
            "/custody/port" | "/custody/port/prove" if !self.program_calls => bad("a wallet's port requires an L1 proof network with recursive roots".into()),
            "/praod/prepare" if !self.program_calls => bad("a payment floor requires an L1 proof network with recursive roots".into()),
            // Whether the proof is of this turn is asked where a batch takes it.
            "/custody/port" => self.act(path, body, |b| parse::<crate::book::port::Call>(b).and_then(|c| c.action())).await,
            // Nothing of the node's is in the proof, and nothing of the wallet's but what its devices signed.
            "/custody/port/prove" => {
                let inst = self.inst;
                let made = aside(move || parse::<crate::book::port::SignedTurn>(&body).and_then(|t| t.prove(&inst, crate::cli::fresh_secret()?))).await;
                match made {
                    Ok(Ok(call)) => success(call, true),
                    Ok(Err(e)) => bad(e),
                    Err(r) => r,
                }
            }
            "/quote" => match parse::<QuoteRequest>(&body) {
                Ok(r) => self.asked(RpcRequest::QuoteAmm { sell: r.sell, amount: r.amount.0 }).await,
                Err(e) => bad(e),
            },
            // An improvement of a contract has a certificate in it, for which the front has another limit.
            "/markets/quote" => match parse(&body) {
                Ok(of) => self.asked(RpcRequest::QuoteMarket { of }).await,
                Err(e) => bad(e),
            },
            "/market" => self.act(path, body, |b| parse(b).map(|act| MempoolAction::Market { act })).await,
            "/programs/deploy" | "/programs/call" | "/evm/create" | "/evm/step" => {
                if !self.program_calls {
                    return bad("programs require an L1 proof network with recursive roots".into());
                }
                let (vault, route) = (self.vault, path.to_owned());
                let checked = aside(move || {
                    let a = parse::<crate::programs::Signed>(&body).and_then(|s| s.action(vault, &route));
                    (body, a)
                }).await;
                match checked {
                    Ok((body, action)) => self.act(path, body, |_| action).await,
                    Err(r) => r,
                }
            }
            // Reading a file as the loader does takes a while, and asks nothing of the ledger.
            crate::front::DEPLOY_CHECK => match aside(move || parse::<crate::book::deployments::Question>(&body).and_then(|q| q.answer())).await {
                Ok(Ok(v)) => success(v, true),
                Ok(Err(e)) => bad(e),
                Err(r) => r,
            },
            crate::front::DEPLOY => self.act(path, body, |b| match parse::<MempoolAction>(b)? {
                a if matches!(a.does(), MempoolAction::DeployProgram { .. }) => Ok(a),
                _ => Err("not a deployment of a program".into()),
            }).await,
            "/submit" | "/improve" => self.act(path, body, |b| parse(b)).await,
            "/focil" => match parse(&body) {
                Ok(action) => self.asked(RpcRequest::ListAction { action }).await,
                Err(e) => bad(e),
            },
            "/faucet" => self.act(path, body, |b| parse::<FaucetRequest>(b).map(|r| MempoolAction::ShieldedFaucet { payment_address_hex: r.address })).await,
            "/swap/keeper" => self.delegate_flow(body).await.unwrap_or_else(|r| r),
            "/swap" => match parse(&body).map(swap_action) {
                Ok(action) => self.swap(body, action, None).await,
                Err(_) => bad("invalid swap request".into()),
            },
            swap::STATUS => self.swap_status(&body).await,
            "/flow-settle" | "/swap/settle" => self.act(path, body, flow_self_settle_action).await,
            "/exit" => self.act(path, body, |b| parse(b).map(exit_action)).await,
            "/payword-open" => self.act(path, body, |b| parse(b).map(payword_open_action)).await,
            "/payword-settle" => self.act(path, body, |b| parse(b).map(payword_settle_action)).await,
            "/renew" => self.act(path, body, |b| parse(b).map(renew_action)).await,
            "/consolidate" => self.act(path, body, |b| parse(b).map(consolidate_action)).await,
            "/praod/prepare" => {
                if body.len() > 8192 { return bad("payment request exceeds 8 KiB".into()) }
                let job = match parse::<crate::treasury::praod::Prepare>(&body) {
                    Ok(r) => r,
                    Err(e) => return bad(e),
                };
                let inst = self.inst;
                match aside(move || job.prove(inst)).await {
                    Ok(Ok(v)) => success(v, true),
                    Ok(Err(e)) => bad(e),
                    Err(reply) => reply,
                }
            }
            "/verifier/check" => match parse::<VerifierRequest>(&body) {
                Ok(r) => self.asked(RpcRequest::JudgeVerifier { address_hex: r.address, verifier_hex: r.verifier, zolean_cert_hex: r.certificate, over: r.programs.map(|p| [p, r.finder, r.same]) }).await,
                Err(e) => bad(e),
            },
            "/improve/check" => match parse::<JudgeRequest>(&body) {
                Ok(r) => self.asked(RpcRequest::JudgeImprovement { address_hex: r.address, next_circuit_code_hex: r.circuit, zolean_cert_hex: r.certificate }).await,
                Err(e) => bad(e),
            },
            "/watchtower/preconf" => match parse::<PromiseRequest>(&body) {
                Ok(r) => {
                    let req = RpcRequest::ReportPreconf { instance_hex: r.instance_hex, slot: r.slot.0, seq: r.seq.0, digest_hex: r.digest_hex, signature_hex: r.signature_hex };
                    self.asked(req).await
                }
                Err(e) => bad(e),
            },
            _ => refuse(StatusCode::NOT_FOUND, "no such thing here"),
        }
    }

    /// The vault on L1 with what its last batches pay, and the certified header of the last ([`crate::l1_snapshot`]).
    async fn l1_snapshot(&self) -> Reply {
        let desk = self.solana.clone();
        let seen = match aside(move || desk.look()).await {
            Ok(Ok(s)) => s,
            Ok(Err(e)) => return refuse(StatusCode::BAD_GATEWAY, &format!("L1: {e}")),
            Err(r) => return r,
        };
        let witnesses = match self.solana.witnesses(&seen).await {
            Ok(w) => w,
            Err(e) => return refuse(StatusCode::SERVICE_UNAVAILABLE, e),
        };
        let light_hex = match seen.head.settled.checked_sub(1).filter(|_| !seen.head.clean) {
            // It has settled nothing.
            None => String::new(),
            Some(last) => match self.ask(RpcRequest::GetBatch { seq: last }).await.map(|r| match r {
                RpcResponse::Ok(b) => crate::follow::package_of(&b),
                RpcResponse::Err(e) => Err(e),
            }) {
                Ok(Ok(b)) => hex::encode(b),
                Ok(Err(e)) => return refuse(StatusCode::SERVICE_UNAVAILABLE, &e),
                Err(r) => return r,
            },
        };
        success(seen.with_header(&light_hex, witnesses), true)
    }

    /// The answer to a request that came through relays ([`crate::onion`]).
    pub(crate) async fn answer_onion(&self, egress: std::net::IpAddr, r: crate::onion::OnionRequest) -> Reply {
        let method = if r.post { Method::POST } else { Method::GET };
        if self.outside {
            return refuse(StatusCode::NOT_FOUND, "a member outside serves no wallets");
        }
        let admitted = match self.relay.admit(egress, &r) {
            Ok(a) => a,
            Err(e) => return e,
        };
        let target = admitted.target.as_str();
        let (path, q) = target.split_once('?').map_or((target, None), |(p, q)| (p, Some(q)));
        // Others ask Solana themselves, or the faucet by the front, which counts by address.
        if r.post && path == "/solana" {
            let (desk, body) = (self.solana.clone(), r.body);
            return match aside(move || desk.call(&body)).await {
                Ok(Ok(v)) => reply(StatusCode::OK, v.to_string().into_bytes(), true),
                Ok(Err(e)) => refuse(StatusCode::BAD_REQUEST, &e),
                Err(r) => r,
            };
        }
        self.route(&method, path, q, r.body, None).await
    }

    async fn serve(&self, socket: Arc<Socket>, mut req: Request<Incoming>) -> Reply {
        let path = req.uri().path().to_string();
        if req.method() == Method::OPTIONS {
            return reply(StatusCode::NO_CONTENT, Vec::new(), path != "/peer");
        }
        let public_directory = (req.method() == Method::GET && matches!(path.as_str(), "/names/v2" | "/names/v2/snapshot" | blind_names::PARAMS))
            || (req.method() == Method::POST && (path == "/names/v2/submit" || public_v2_ask(&path).is_some() || blind_names::limit(&path).is_some()));
        if path.starts_with("/names/v2") && !public_directory
            && (self.local_names.is_none() || !self.authorized(req.headers())) {
            return refuse(StatusCode::NOT_FOUND, "no such endpoint");
        }
        // Its address is everybody's, and it serves no wallets.
        let da = (req.method() == Method::GET).then(|| crate::da::request(&path, req.uri().query())).flatten();
        if self.outside && da.is_none() && path != "/peer" && !matches!(path.as_str(), "/health" | "/ready" | "/status" | crate::l1_snapshot::WITNESS | note_sync::WITNESS) {
            return refuse(StatusCode::NOT_FOUND, "this is the node of a member of the committee: the network's front serves wallets");
        }
        if path == "/ws" && req.method() == Method::GET {
            return websocket(&mut req, self.ws.subscribe(), self.stop.clone(), socket);
        }
        // Before its body is read.
        let speaker = match (path == "/peer" && req.method() == Method::POST).then(|| self.speaker(req.headers())).transpose() {
            Ok(s) => s,
            Err(e) => return reply(StatusCode::UNAUTHORIZED, json!({ "error": e }).to_string().into_bytes(), false),
        };
        let prover = matches!((req.method(), path.as_str()), (&Method::GET, prove::LEASE_PATH) | (&Method::POST, prove::SUBMIT_PATH));
        let asker = if prover {
            let said = req.headers().get(header::AUTHORIZATION).and_then(|v| v.to_str().ok());
            let target = req.uri().path_and_query().map_or(path.as_str(), |t| t.as_str());
            let Some(provers) = &self.provers else { return refuse(StatusCode::NOT_FOUND, "this node makes no batches, and has no jobs for provers") };
            match provers.asker(said, req.method().as_str(), target) {
                Ok(a) => Some(a),
                Err(e) => return refuse(StatusCode::UNAUTHORIZED, &e),
            }
        } else {
            None
        };
        let most = if self.outside {
            // Only a verified signature can move the connection to a seat's own allowance.
            let peer = match &speaker {
                Some(Speaker::Signed(s)) => Some(s.from),
                _ => None,
            };
            match self.door.admit(&socket, peer) {
                Ok(most) => outside_body_limit(most, self.role, &req),
                Err(why) => return refuse(StatusCode::TOO_MANY_REQUESTS, why),
            }
        } else if path == swap::STATUS {
            swap::LOOKUP_BYTES
        } else if path == "/peer" || prover {
            MAX_PEER_BODY
        } else if let Some(limit) = blind_names::limit(&path) {
            limit
        } else if let Some(sub) = path.strip_prefix("/names/v2/") {
            match sub.split('/').next() {
                Some("submit") => oblivious_naming::MAX_TX_BYTES,
                Some("toprf") if sub.starts_with("toprf/") => oblivious_naming::toprf::MAX_REQUEST_BYTES,
                Some("ask" | "query") => crate::names_desk::MOST_ASK,
                Some("release") => dsig_realcrypto::mldsa65::SIG_BYTES,
                Some("blame") => 128 << 10,
                _ => 0,
            }
        } else if path == "/names/v2" { 0 } else { MAX_BODY };
        let too_large = || refuse(StatusCode::PAYLOAD_TOO_LARGE, &format!("a body of more than {most} bytes"));
        let length = req.headers().get(header::CONTENT_LENGTH).and_then(|v| v.to_str().ok()).and_then(|v| v.parse::<u64>().ok());
        if length.is_some_and(|n| n > most as u64) {
            return too_large();
        }
        // A private gateway can also be reached without the web front.
        // Bound large swap uploads before reading or decoding any proofs.
        let _swap_upload = if matches!(path.as_str(), "/swap" | "/swap/keeper") {
            static UPLOADS: Semaphore = Semaphore::const_new(128 << 20);
            let Ok(permit) = UPLOADS.try_acquire_many(length.unwrap_or(most as u64).max(1) as u32) else {
                return refuse(StatusCode::TOO_MANY_REQUESTS, "swap queue busy");
            };
            Some(permit)
        } else { None };
        // Limit in-flight uploads before collecting bodies. The member also
        // limits evaluation separately in note_sync::sync_request.
        let upload = if self.outside && most == WITNESS_BODY && length.is_none_or(|n| n > QUESTION as u64) {
            match WITNESS_UPLOADS.try_acquire() {
                Ok(slot) => Some(slot),
                Err(_) => return refuse(StatusCode::TOO_MANY_REQUESTS, "note witness busy"),
            }
        } else { None };
        let admission = if path.starts_with("/names/v2/toprf/") {
            match self.local_names.as_ref().and_then(|local| local.evaluation.clone().try_acquire_owned().ok()) {
                Some(permit) => Some(permit),
                None => return refuse(StatusCode::TOO_MANY_REQUESTS, "directory seat busy"),
            }
        } else { None };
        let (parts, body) = req.into_parts();
        let body = match tokio::time::timeout(BODY_TIMEOUT, Limited::new(body, most).collect()).await {
            Ok(Ok(b)) => b.to_bytes().to_vec(),
            Ok(Err(e)) if e.downcast_ref::<LengthLimitError>().is_some() => return too_large(),
            Ok(Err(e)) => return refuse(StatusCode::BAD_REQUEST, &format!("the body: {e}")),
            Err(_) => return refuse(StatusCode::REQUEST_TIMEOUT, "the body did not come"),
        };
        drop(upload);
        if let Some(by) = speaker {
            return self.peer(by, &parts.headers, &body).await;
        }
        if let Some((seq, request)) = da {
            use crate::da::Refused;
            let dir = self.dir.join("batches");
            let ticks = match parts.headers.get("x-zoda-tick") {
                None => body,
                Some(value) => match hex::decode(value.as_bytes()) {
                    Ok(bytes) if body.is_empty() => bytes,
                    _ => return refuse(StatusCode::BAD_REQUEST, "invalid PayWord frame"),
                },
            };
            return match aside(move || crate::da::serve(&dir, seq, request, &ticks)).await {
                Ok(Ok(bytes)) => octets(bytes),
                Ok(Err(Refused::Missing)) => refuse(StatusCode::NOT_FOUND, "no such stripe here"),
                Ok(Err(Refused::Payment)) => refuse(StatusCode::PAYMENT_REQUIRED, "one PayWord tick per stripe"),
                Ok(Err(Refused::Storage)) => refuse(StatusCode::SERVICE_UNAVAILABLE, "stripe storage unavailable"),
                Err(reply) => reply,
            };
        }
        match asker {
            Some(by) if parts.method == Method::GET => self.lease(by, parts.uri.query()).await,
            Some(by) => self.proved(by, &body).await,
            None => self.route(&parts.method, &path, parts.uri.query(), body, admission).await,
        }
    }
}

/// Before the headers, count by address. Then count signed requests by their authenticated
/// seat, and unsigned ones separately by address. A stalled body or reply occupies its
/// place until the socket closes. Outside serves one request per connection.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Source {
    Header(IpAddr),
    Public(IpAddr),
    Seat(PeerId),
}

struct Socket {
    _room: tokio::sync::OwnedSemaphorePermit,
    who: IpAddr,
    place: Mutex<Option<front::Connection<Source>>>,
}

#[derive(Default)]
struct MemberDoor {
    connected: front::Connected<Source>,
    public: Mutex<front::Known>,
}

/// Open questions (`peers::is_open`) fit even with full-width numbers and the JSON envelope.
const QUESTION: usize = 1024;

/// collect_read posts a packed query, 32 challenge bytes and an 8-byte
/// minute. The receiver checks the exact size against its own archive.
const WITNESS_BODY: usize = 512 << 10;
static WITNESS_UPLOADS: Semaphore = Semaphore::const_new(4);

/// Keep the public connection and rate limits for this member RPC. The
/// large body is only for a committee member's projection attestations.
fn outside_body_limit<B>(admitted: usize, role: RoleKind, req: &Request<B>) -> usize {
    if role == RoleKind::Committee && req.method() == Method::POST
        && req.uri().path() == note_sync::WITNESS && req.uri().query().is_none()
    {
        WITNESS_BODY
    } else {
        admitted
    }
}

/// A peer sends from two queues, each in order, with room for the connections of one that began again.
const PER_SEAT: usize = 4;

impl MemberDoor {
    fn admit(&self, socket: &Socket, peer: Option<PeerId>) -> Result<usize, &'static str> {
        let (source, count, bytes) = match peer {
            Some(id) => (Source::Seat(id), PER_SEAT, MAX_PEER_BODY),
            None => (Source::Public(socket.who), front::CONNECTIONS, QUESTION),
        };
        let place = self.connected.one(source, count).ok_or("too many connections at once")?;
        if peer.is_none() {
            let mut public = self.public.lock().unwrap_or_else(|e| e.into_inner());
            public.admit(&front::Limits::default(), socket.who, front::What::Look, Instant::now())?;
        }
        *socket.place.lock().unwrap_or_else(|e| e.into_inner()) = Some(place);
        Ok(bytes)
    }
}

/// Whose word a message to `/peer` is.
enum Speaker {
    /// A process of this operator's, which has the token.
    Own,
    /// Who has a key that the network knows.
    Signed(peers::Signed),
    Nobody,
}

/// Open a WebSocket that gets every one of `events`, one JSON text a frame. `seat` is held for as long as it is open.
pub fn websocket<S: Send + 'static>(req: &mut Request<Incoming>, events: broadcast::Receiver<WsEvent>, stop: watch::Receiver<bool>, seat: S) -> Reply {
    let has = |name: header::HeaderName, token: &str| {
        let v = req.headers().get(name).and_then(|v| v.to_str().ok()).unwrap_or("");
        v.split(',').any(|t| t.trim().eq_ignore_ascii_case(token))
    };
    let key = req.headers().get(header::SEC_WEBSOCKET_KEY).cloned();
    let (true, true, Some(key)) = (has(header::CONNECTION, "upgrade"), has(header::UPGRADE, "websocket"), key) else {
        return refuse(StatusCode::BAD_REQUEST, "not a WebSocket handshake");
    };
    if !has(header::SEC_WEBSOCKET_VERSION, "13") {
        let mut r = refuse(StatusCode::UPGRADE_REQUIRED, "WebSocket version 13");
        r.headers_mut().insert(header::SEC_WEBSOCKET_VERSION, HeaderValue::from_static("13"));
        return r;
    }
    let Ok(accept) = HeaderValue::from_str(&derive_accept_key(key.as_bytes())) else {
        return refuse(StatusCode::BAD_REQUEST, "the handshake's key");
    };
    let upgraded = hyper::upgrade::on(req);
    tokio::spawn(async move {
        let _seat = seat;
        if let Ok(io) = upgraded.await {
            let config = WebSocketConfig::default().max_message_size(Some(64 << 10)).max_frame_size(Some(64 << 10));
            stream_events(WebSocketStream::from_raw_socket(TokioIo::new(io), Role::Server, Some(config)).await, events, stop).await;
        }
    });
    let mut r = Response::new(Full::new(Bytes::new()));
    *r.status_mut() = StatusCode::SWITCHING_PROTOCOLS;
    let h = r.headers_mut();
    h.insert(header::CONNECTION, HeaderValue::from_static("Upgrade"));
    h.insert(header::UPGRADE, HeaderValue::from_static("websocket"));
    h.insert(header::SEC_WEBSOCKET_ACCEPT, accept);
    r
}

async fn stream_events(mut ws: WebSocketStream<TokioIo<hyper::upgrade::Upgraded>>, mut events: broadcast::Receiver<WsEvent>, mut stop: watch::Receiver<bool>) {
    let mut alive = tokio::time::interval(Duration::from_secs(20));
    loop {
        tokio::select! {
            () = set(&mut stop) => {
                let _ = ws.close(None).await;
                return;
            }
            _ = alive.tick() => {
                if ws.send(Message::Ping(Bytes::new())).await.is_err() {
                    return;
                }
            }
            ev = events.recv() => match ev {
                Ok(ev) => {
                    let Ok(text) = serde_json::to_string(&ev) else { continue };
                    if ws.send(Message::text(text)).await.is_err() {
                        return;
                    }
                }
                // It reads too slowly: it goes on from the oldest event there is.
                Err(broadcast::error::RecvError::Lagged(_)) => {}
                Err(broadcast::error::RecvError::Closed) => return,
            },
            // Reading answers pings and closes.
            m = ws.next() => match m {
                Some(Ok(Message::Close(_))) | Some(Err(_)) | None => return,
                Some(Ok(_)) => {}
            },
        }
    }
}

async fn accept_loop(listener: TcpListener, server: Arc<Server>, mut stop: watch::Receiver<bool>) {
    let room = Arc::new(Semaphore::new(MAX_CONNECTIONS));
    let mut open = JoinSet::new();
    loop {
        while open.try_join_next().is_some() {}
        let (permit, stream, from) = tokio::select! {
            () = set(&mut stop) => break,
            r = async {
                let permit = room.clone().acquire_owned().await.expect("the semaphore stays open");
                (permit, listener.accept().await)
            } => match r {
                (permit, Ok((stream, from))) => (permit, stream, from),
                // Out of descriptors, or a connection that ended early.
                (_, Err(_)) => { tokio::time::sleep(Duration::from_millis(20)).await; continue }
            },
        };
        let (outside, who) = (server.outside, front::known_as(from.ip()));
        let place = if outside {
            let Some(p) = server.door.connected.one(Source::Header(who), front::CONNECTIONS) else { continue };
            Some(p)
        } else { None };
        let socket = Arc::new(Socket { _room: permit, who, place: Mutex::new(place) });
        let _ = stream.set_nodelay(true);
        let server = server.clone();
        open.spawn(async move {
            let service = service_fn(move |req| {
                let (server, socket) = (server.clone(), socket.clone());
                async move { Ok::<_, Infallible>(server.serve(socket, req).await) }
            });
            let mut http = hyper::server::conn::http1::Builder::new();
            http.timer(TokioTimer::new()).header_read_timeout(HEADER_TIMEOUT).keep_alive(!outside);
            // An error is the other side's.
            let _ = http.serve_connection(TokioIo::new(stream), service).with_upgrades().await;
        });
    }
    // Answers under way have a moment to leave.
    let _ = tokio::time::timeout(Duration::from_secs(1), async { while open.join_next().await.is_some() {} }).await;
}

// --- The daemon ---

/// A node that runs in this process.
pub struct Daemon {
    pub addr: SocketAddr,
    /// Where requests that come through relays are taken, when the node takes any.
    pub onion_addr: Option<SocketAddr>,
    stop: watch::Sender<bool>,
    core: mpsc::Sender<CoreCmd>,
    ended: watch::Receiver<bool>,
    /// The state machine's thread is over, and its log is another's to open.
    closed: watch::Receiver<bool>,
    tasks: JoinSet<()>,
}

impl Daemon {
    /// Until one of the node's threads ends, which each does by itself only on a panic: the state machine's, L1's, or one that proves or makes keys. Without any of them the
    /// node would answer and do nothing.
    pub async fn ended(&mut self) {
        set(&mut self.ended).await;
    }

    pub async fn shutdown(mut self) {
        self.stop.send_replace(true);
        let _ = tokio::time::timeout(Duration::from_secs(5), async {
            let _ = self.core.send(CoreCmd::Stop).await;
            set(&mut self.closed).await;
        })
        .await;
        let _ = tokio::time::timeout(Duration::from_secs(3), async { while self.tasks.join_next().await.is_some() {} }).await;
    }
}

/// The three handles created from a single prover journal.
pub struct Payments {
    pub record: Box<dyn Fn(crate::prover_market::Event<u32>, Option<crate::prove::Asker>) -> Result<(), String> + Send + Sync>,
    pub report: Box<dyn Fn() -> Value + Send + Sync>,
    pub pay: Box<dyn FnOnce() + Send>,
}
pub type OpenPayments = fn(&RoleConfig, &NetworkManifest) -> Result<Payments, String>;

#[cfg(test)]
include!("../../solana-squared-node/src/daemon.rs");

// Both kinds of slot orders can owe a refund when several orders
// share the cost of one publication. This is independent of prover pay.
fn open_till(open: OpenPayments, cfg: &RoleConfig, m: &NetworkManifest) -> Result<Option<Payments>, String> {
    let owes = m.tibe_master_pk.is_some() || m.slot_keys.is_some() || cfg.provers_share_fees || cfg.prover_lamports > 0;
    (cfg.role == RoleKind::Sequencer && owes).then(|| open(cfg, m)).transpose()
}

pub async fn start_daemon(
    open: OpenPayments,
    mut cfg: RoleConfig, manifest: NetworkManifest,
    seat: Option<oblivious_naming::silent_preonboard::SilentPreOnboardSeat>,
) -> Result<Daemon, String> {
    let role = cfg.role;
    // The last proof of a custody vault holds a device of its own and has no way back to the processor, so that is only by the config's word.
    if role == RoleKind::Prover && !cfg.gpu && !manifest.execution.custody_room() {
        cfg.gpu = tokio::task::spawn_blocking(crate::core::card_here).await.map_err(|e| e.to_string())?;
    }
    // Before anybody can reach it: that this program makes the network's ledger, and the proofs that its vault takes.
    let name = crate::l1::execution_name(&manifest)?;
    // The sequencer takes proofs without their key, and has it from here.
    if matches!(role, RoleKind::Prover | RoleKind::Sequencer) {
        let (m, gpu) = (manifest.clone(), cfg.gpu);
        tokio::task::spawn_blocking(move || crate::core::check_keys(&m, role, gpu)).await.map_err(|e| e.to_string())??;
    } else if let Err(e) = crate::core::tree_keys() {
        // Every node checks the proofs of ledgers inside this one, and makes none.
        eprintln!("ledgers inside this one cannot be checked here: {e}");
    }
    if role == RoleKind::Prover && manifest.execution.takes_roots() {
        crate::core::folds_slowly().inspect(|s| eprintln!("[prover] {s}"));
    }
    // Before anybody can have sent this life of the node something.
    let heard = Mutex::<peers::Heard>::default();
    let listener = TcpListener::bind(&cfg.bind_addr).await.map_err(|e| format!("{}: {e}", cfg.bind_addr))?;
    let addr = listener.local_addr().map_err(|e| e.to_string())?;
    let names_v2_dir = cfg.directory_dir.clone().unwrap_or_else(|| cfg.wal_dir.join("names-v2"));
    let has_v2_seat = names_v2_dir.join("seat.bin").is_file();
    let has_v2_gateway = names_v2_dir.join("seats.json").is_file();
    if cfg.directory_dir.is_some() && !has_v2_seat && !has_v2_gateway {
        return Err(format!("configured directory_dir {} has neither seat.bin nor seats.json", names_v2_dir.display()));
    }
    // A share of the directory's key answers its own machine and whoever has the network's token, and nobody else yet.
    let among_peers = addr.ip().is_loopback() && !cfg.outside && cfg.auth_token.as_deref().is_some_and(|s| !s.trim().is_empty());
    if has_v2_seat && !among_peers {
        eprintln!("[names] this node's share of the directory's key answers no look-up: the node serves an address outside of this machine, or has no auth_token");
    }
    let local_names = if has_v2_seat && among_peers {
        let scope = crate::names::Names::scope(&manifest.step_chain()?.instance());
        Some(Arc::new(crate::names_desk::v2::Local::provisioned(&names_v2_dir, scope, seat)?))
    } else {
        if seat.is_some() { return Err("release seat supplied to a disabled responder".into()); }
        None
    };
    let onion = match (&cfg.onion_bind_addr, &cfg.onion_key_file) {
        (Some(bind), Some(key)) => Some((TcpListener::bind(bind).await.map_err(|e| format!("{bind}: {e}"))?, crate::onion::load_key(key)?)),
        (None, None) => None,
        _ => return Err("onion_bind_addr and onion_key_file go together".into()),
    };
    let onion_addr = onion.as_ref().map(|(l, _)| l.local_addr()).transpose().map_err(|e| e.to_string())?;
    let makes = role == RoleKind::Sequencer;
    if makes && cfg.auth_token.is_none() && !cfg.outside {
        return Err("whoever makes batches takes proofs from provers outside the network, and without an auth_token or outside = true everybody outside is a peer".into());
    }
    let provers = makes.then(|| Outsiders::of(manifest.vault_address()?, &cfg.prover_keys)).transpose()?;
    let http = reqwest::Client::builder().connect_timeout(CONNECT_TIMEOUT).timeout(ANSWER_TIMEOUT).build().map_err(|e| format!("the HTTP client: {e}"))?;
    let credentials = match &cfg.credentials {
        Some(_) if role != RoleKind::Sequencer => return Err("credentials are the sequencer's".into()),
        Some(c) => Some(crate::credentials::Desk::open(c, &manifest, http.clone())?),
        None => None,
    };
    let (core_tx, mut core_rx) = mpsc::channel(CORE_QUEUE);
    let swaps = swap::Desk::open(&cfg.wal_dir, manifest.vault_address()?);
    let core_swaps = swaps.clone();
    let (ws, _) = broadcast::channel(4_096);
    let (stop, stopping) = watch::channel(false);
    let (ended_tx, ended) = watch::channel(false);
    let ended_tx = Arc::new(ended_tx);
    let (closed_tx, closed) = watch::channel(false);
    let (l1_tx, l1_rx) = std_mpsc::channel();
    let (prover_tx, prover_rx) = std_mpsc::channel::<ProverJob>();
    let (batch_prover_tx, batch_prover_rx) = std_mpsc::channel::<ProverJob>();
    let (slots_tx, slots_rx) = std_mpsc::channel::<Box<Making>>();
    let (keys_tx, keys_rx) = std_mpsc::channel::<Box<KeyJob>>();
    let (slabs_tx, slabs_rx) = std_mpsc::channel::<Box<KeyJob>>();
    let (checks_tx, checks_rx) = std_mpsc::channel::<(u64, Checks)>();
    let mut earned = None;
    let (recorder, payments) = if let Some(Payments { record, report, pay }) = open_till(open, &cfg, &manifest)? {
        earned = Some(report);
        (Some(record), Some(pay))
    } else {
        (None, None)
    };
    let slot = Arc::new(watch::Sender::new(0u64));
    let every = Duration::from_millis(cfg.poll_interval_ms.max(10));

    // The state machine, which reads its log first.
    let (ready_tx, ready) = oneshot::channel();
    let alarms = Arc::<Alarms>::default();
    let (core_cfg, core_manifest, core_ws, core_alarms) = (cfg.clone(), manifest.clone(), ws.clone(), alarms.clone());
    let queues: Arc<Mutex<HashMap<PeerId, Queue>>> = Arc::default();
    let core_queues = queues.clone();
    let look = Arc::new(AtomicBool::new(false));
    let core_look = look.clone();
    let (go_tx, go) = std_mpsc::channel::<Opens>();
    let known: Known = Arc::default();
    {
        let mut known = known.write().unwrap_or_else(|e| e.into_inner());
        if let Some(p) = &manifest.producers {
            for (i, entry) in p.list.iter().enumerate() {
                known.add(PeerId::Producer(i as u32), crate::config::decode_hex_exact("producer ed25519_pubkey_hex", &entry.ed25519_pubkey_hex)?);
            }
        } else {
            known.add(PeerId::Sequencer, manifest.operator_pubkey()?);
        }
        known.committee((0..).zip(manifest.member_pubkeys()?));
    }
    let (core_known, rt, local) = (known.clone(), tokio::runtime::Handle::current(), crate::l1::is_local(&manifest.l1_rpc_url));
    let to_strangers = if local { http.clone() } else { peers::client(CONNECT_TIMEOUT, ANSWER_TIMEOUT)? };
    thread(&format!("ssq-{}", role.as_str()), &ended_tx, move || {
        let _closed = Ended(Arc::new(closed_tx));
        let mut core = match NodeCore::open(&core_cfg, &core_manifest) {
            Ok(c) => c,
            Err(e) => return drop(ready_tx.send(Err(e))),
        };
        core.attach_swap_receipts(core_swaps);
        core.check_beside();
        let (studio_tx, studio_rx) = watch::channel(core.studio_snapshot());
        let _ = ready_tx.send(Ok((core.peer_id, studio_rx)));
        let Ok(opens) = go.recv() else { return };
        let outboxes = std::mem::take(&mut *core_queues.lock().expect("no holder panics"));
        let me = core.peer_id;
        // A node outside reaches one and the same process for all members.
        let members = core_manifest.members.iter().map(|m| m.index);
        let mut fx = Effects {
            role,
            #[cfg(feature = "liars")]
            stakes_key: core_cfg.secret_key_file.as_ref().and_then(|p| crate::config::load_ed25519_signing_key(p).ok()),
            me,
            committee: if core_cfg.outside { members.filter(|i| PeerId::Committee(*i) != me).take(1).collect() } else { members.collect() },
            seats: Seated { first: outboxes.clone(), at: HashMap::new(), known: core_known, opens: Opens { http: to_strangers, ..opens }, local, rt },
            watchtowers: core_manifest.watchtower_urls.len() as u32,
            outboxes,
            ws: core_ws,
            alarms: core_alarms,
            l1: l1_tx,
            look: core_look,
            producers: core_manifest.producers.as_ref().map_or(0, |p| p.list.len() as u32),
            prover: prover_tx,
            batch_prover: batch_prover_tx,
            slots: slots_tx,
            keys: [keys_tx, slabs_tx],
            checks: checks_tx,
            till: recorder,
            unchecked: HashMap::new(),
            pending: HashMap::new(),
        };
        core_loop(&mut core, &mut fx, &mut core_rx, &studio_tx);
    })?;
    let (me, studio): (PeerId, watch::Receiver<Arc<panzk_zkvm::solana_squared::collection::Book>>) =
        ready.await.map_err(|_| "the node's thread ended at its start".to_string())??;

    let mut tasks = JoinSet::new();
    // The key by which others know this node: the operator's, or its seat's.
    let own_key = cfg.secret_key_file.as_ref().filter(|_| matches!(role, RoleKind::Sequencer | RoleKind::Committee)).map(crate::config::load_ed25519_signing_key).transpose()?;
    let orders = Arc::<Mutex<frame::Cache>>::default();
    let opens = Opens { orders: orders.clone(), me, vault: manifest.vault_address()?, token: cfg.auth_token.clone(), key: own_key.map(Arc::new), http: http.clone(), core: core_tx.clone(), stop: stopping.clone() };
    for (to, way) in addresses(&manifest, cfg.outside).into_iter().filter(|(p, _)| *p != me) {
        let tx = opens.outbox(&tokio::runtime::Handle::current(), to, way);
        queues.lock().expect("no holder panics").insert(to, tx);
    }
    let witness = opens.key.clone().filter(|_| role == RoleKind::Committee);
    let _ = go_tx.send(opens);

    // L1. The client may block, and is made, used and dropped on its own thread.
    let (l1_cfg, l1_manifest, l1_core, l1_slot, l1_ws, l1_alarms) = (cfg.clone(), manifest.clone(), core_tx.clone(), slot.clone(), ws.clone(), alarms.clone());
    let looks = if crate::l1::is_local(&crate::l1::rpc_url(&manifest)) { every } else { every.max(REMOTE_L1) };
    let l1_watch = Arc::new(L1Watch::new(looks, look));
    let watching = l1_watch.clone();
    let (made_tx, made) = oneshot::channel();
    thread("ssq-l1", &ended_tx, move || {
        let operator = l1_cfg.secret_key_file.as_deref().filter(|_| role == RoleKind::Sequencer);
        match SolanaRpcL1Client::from_manifest(&l1_manifest, l1_cfg.payer_key_file.as_deref(), operator) {
            Ok(client) => {
                let _ = made_tx.send(Ok(()));
                let budget = l1_cfg.producer_index.and_then(|i| crate::bill::fees_per_day(&l1_manifest, i as usize)).map(|d| (d, &l1_manifest.execution));
                l1_loop(role, &client, &name, looks, l1_rx, &l1_core, &l1_slot, &l1_ws, &watching, &l1_alarms, budget);
            }
            Err(e) => drop(made_tx.send(Err(e))),
        }
    })?;
    if let Err(e) = made.await.map_err(|_| "the L1 thread ended at its start".to_string()).and_then(|r| r) {
        let _ = core_tx.send(CoreCmd::Stop).await;
        return Err(format!("the L1 client: {e}"));
    }

    // The second makes only what members wait for, beside a long proof on the first, and leaves the device to that. The state machine gives the first nothing while the second is at work.
    let long = Arc::new(AtomicBool::new(false));
    for (name, jobs, batch) in [("ssq-prover", prover_rx, false), ("ssq-batch", batch_prover_rx, true)] {
        let (device, profile, prover_id, prover_core, long) = (cfg.gpu, manifest.bin_profile(), cfg.prover_id.unwrap_or(0), core_tx.clone(), long.clone());
        thread(name, &ended_tx, move || {
            while let Ok(job) = jobs.recv() {
                if !batch {
                    long.store(true, Ordering::Release);
                }
                let gpu = device && !(batch && long.load(Ordering::Acquire));
                let (what, start) = (crate::prove::name_of(&job), Instant::now());
                let result = run_prover_job(role, &job, profile, prover_id, gpu, move || start.elapsed(), progress_to(prover_core.clone()));
                if !batch {
                    long.store(false, Ordering::Release);
                }
                let came = match result {
                    Ok(out) => {
                        println!("[{}] {what}: proved in {:.1} s", role.as_str(), start.elapsed().as_secs_f64());
                        NodeIn::ProverCompleted(out)
                    }
                    Err(e) => {
                        eprintln!("[{}] {what}: not proved: {e}", role.as_str());
                        NodeIn::ProverFailed { job_id: job.id() }
                    }
                };
                if prover_core.blocking_send(CoreCmd::Event(came)).is_err() {
                    return;
                }
            }
        })?;
    }

    // What provers outside have earned, and their pay.
    if let Some(pay) = payments {
        thread("ssq-till", &ended_tx, pay)?;
    }

    // A member's keys of the epoch that comes, and its keys of tickets, which wait for no epoch's: a member that has just started again opens nothing without them.
    for (name, jobs) in [("ssq-keys", keys_rx), ("ssq-tickets", slabs_rx)] {
        let keys_core = core_tx.clone();
        thread(name, &ended_tx, move || {
            while let Ok(job) = jobs.recv() {
                // It asks once, so an error, of the disk that has the secret, is tried again.
                let keys = loop {
                    match job.run() {
                        Ok(keys) => break keys,
                        Err(e) => eprintln!("[{}] {e}", role.as_str()),
                    }
                    std::thread::sleep(Duration::from_secs(10));
                    if keys_core.is_closed() {
                        return;
                    }
                };
                if keys_core.blocking_send(CoreCmd::Event(NodeIn::KeysMade(keys))).is_err() {
                    return;
                }
            }
        })?;
    }

    // The proofs of the slots a producer wins, which nobody else may make.
    let slot_core = core_tx.clone();
    thread("ssq-slots", &ended_tx, move || {
        while let Ok(m) = slots_rx.recv() {
            let done = NodeIn::SlotProved { seq: m.seq, slot: m.slot(), proof: m.prove() };
            if slot_core.blocking_send(CoreCmd::Event(done)).is_err() {
                return;
            }
        }
    })?;

    // Proofs that somebody sent are checked beside the state machine, so votes and ticks do not wait for them.
    let checks_rx = Arc::new(Mutex::new(checks_rx));
    for i in 0..std::thread::available_parallelism().map_or(1, |n| (n.get() / 4).clamp(1, CHECKERS)) {
        let (rx, core) = (checks_rx.clone(), core_tx.clone());
        thread(&format!("ssq-checks-{i}"), &ended_tx, move || {
            loop {
                let next = rx.lock().unwrap_or_else(|e| e.into_inner()).recv();
                let Ok((id, jobs)) = next else { return };
                jobs.run();
                if core.blocking_send(CoreCmd::Event(NodeIn::Checked { id })).is_err() {
                    return;
                }
            }
        })?;
    }

    // A full remote vault read can be two seconds apart. Track the
    // confirmed clock separately for proposals, votes and fallback draws.
    // Never extrapolate a slot from host time. The normal vault observations
    // still govern the stake tables, queue, lease and permissionless escape.
    if manifest.two_gear.is_some() && matches!(role, RoleKind::Sequencer | RoleKind::Committee)
        && !crate::l1::is_local(&crate::l1::rpc_url(&manifest))
    {
        let rpc = Arc::new(crate::l1::HttpRpc::new(crate::l1::rpc_url(&manifest)));
        let (clock, mut stop_clock) = (slot.clone(), stopping.clone());
        tasks.spawn(async move {
            let mut timer = tokio::time::interval(Duration::from_millis(300));
            timer.set_missed_tick_behavior(tokio::time::MissedTickBehavior::Delay);
            loop {
                tokio::select! { () = set(&mut stop_clock) => return, _ = timer.tick() => {} }
                let client = rpc.clone();
                if let Ok(Ok(s)) = aside(move || client.call("getSlot", serde_json::json!([{"commitment":"confirmed"}]))).await
                    && let Some(s) = s.as_u64()
                {
                    clock.send_modify(|was| *was = (*was).max(s));
                }
            }
        });
    }

    let (tick_core, mut tick_stop, start) = (core_tx.clone(), stopping.clone(), Instant::now());
    tasks.spawn(async move {
        let mut timer = tokio::time::interval(every);
        // A state machine that was busy gets one tick for all it missed.
        timer.set_missed_tick_behavior(tokio::time::MissedTickBehavior::Delay);
        loop {
            tokio::select! { () = set(&mut tick_stop) => return, _ = timer.tick() => {} }
            let tick = NodeIn::Tick { now_ms: start.elapsed().as_millis() as u64, l1_slot: *slot.borrow() };
            if tick_core.send(CoreCmd::Event(tick)).await.is_err() {
                return;
            }
        }
    });

    let sequencers = match &manifest.producers {
        Some(p) => p.list.iter().map(|e| base_url(&e.endpoint)).collect(),
        None => vec![base_url(&manifest.sequencer_url)],
    };
    let forwarding = reqwest::Client::builder().connect_timeout(CONNECT_TIMEOUT)
        .redirect(reqwest::redirect::Policy::none()).build().map_err(|e| e.to_string())?;
    let sequencers = upstream::Nodes::new(sequencers, forwarding, MAX_REPLY);
    if role == RoleKind::LightClient {
        sequencers.watch();
    }
    let proofs = Arc::new(Proofs::new(cfg.wal_dir.join("pieces")));
    let issuer = credentials.clone();
    let directory_setup = match &cfg.directory_setup {
        Some(f) if makes => Some(crate::names::v2::Op::from_file(f)?),
        _ => None,
    };
    let shown = Bytes::from(serde_json::to_vec(&Success { ok: manifest.for_strangers() }).map_err(|e| e.to_string())?);
    let swap_pool = if matches!(role, RoleKind::LightClient | RoleKind::Sequencer) {
        tasks.spawn(swaps.clone().save(cfg.wal_dir.clone(), manifest.vault_address()?, stopping.clone()));
        crate::book::PoolEnv::of(&manifest)?.map(Arc::new)
    } else { None };
    let collection = if let Some(pool) = &swap_pool {
        flow_collection::Collection::open(&manifest, pool.clone(), &cfg.wal_dir)?
    } else {
        None
    };
    let blind_gateway = blind_names::Gateway::load_dir(&names_v2_dir)?.map(Arc::new);
    let server = Arc::new(Server { swaps, swap_pool, blind_gateway, program_calls: manifest.execution.program_calls(), inst: manifest.step_chain()?.instance(), collection, heard, orders, door: MemberDoor::default(), role, me, vault: manifest.vault_address()?, token: cfg.auth_token, outside: cfg.outside, known, provers, profile: manifest.profile.clone(), sequencers, manifest: shown, layers: manifest.layers_url.clone(), explorer: manifest.explorer_url.clone(), http, core: core_tx.clone(), ws, l1: l1_watch, dir: cfg.wal_dir.clone(), alarms, earned, stop: stopping.clone(), v2_mirror: Arc::default(), local_names, proofs, studio, credentials, relay: Default::default(), solana: Arc::new(L1Desk::new(manifest.clone(), witness)) });
    if let Some(collection) = server.collection.clone() {
        tasks.spawn(collection.run(server.clone()));
    }
    if let Some((listener, key)) = onion {
        let epoch = manifest.genesis_pool.as_ref().and_then(|pool| pool.flow_epoch_key_hex.as_ref())
            .map(|key| key.to_ascii_lowercase());
        tasks.spawn(crate::onion::serve(listener, key, server.clone(), epoch, stopping.clone()));
    }
    if let Some(op) = directory_setup {
        let (server, mut stopping) = (server.clone(), stopping.clone());
        tasks.spawn(async move {
            let mut said = String::new();
            while !*stopping.borrow() {
                match server.sets_up_the_directory(&op).await {
                    Ok(true) => return,
                    Ok(false) => {}
                    Err(e) if e == said => {}
                    Err(e) => {
                        eprintln!("the directory's setup is not in the ledger yet: {e}");
                        said = e;
                    }
                }
                tokio::select! {
                    () = tokio::time::sleep(Duration::from_secs(2)) => {}
                    () = set(&mut stopping) => {}
                }
            }
        });
    }
    if let Some(desk) = issuer {
        let (server, mut stopping) = (server.clone(), stopping.clone());
        tasks.spawn(async move {
            // The first word, that of each day, and what the operator orders.
            while !*stopping.borrow() {
                if let Err(e) = server.issuer_speaks(&desk).await {
                    eprintln!("the issuer's word is not in the ledger yet: {e}");
                }
                tokio::select! {
                    () = tokio::time::sleep(SPEAKS) => {}
                    () = set(&mut stopping) => {}
                }
            }
        });
    }
    {
        // The archive follows studio Arc<Book> state transitions directly, without polling or hex-encoding canvases.
        let (proofs, mut studio, mut stopping) = (server.proofs.clone(), server.studio.clone(), stopping.clone());
        tasks.spawn(async move {
            loop {
                let book = studio.borrow_and_update().clone();
                let p = proofs.clone();
                if let Ok(Err(e)) = aside(move || p.sync_book_arc(&book)).await {
                    eprintln!("the archive of the studio's shown pieces is behind: {e}");
                }
                tokio::select! {
                    () = set(&mut stopping) => return,
                    r = studio.changed() => if r.is_err() { return; },
                }
            }
        });
    }
    if let Some(r) = &cfg.relayer {
        // It asks as somebody outside does, and a node goes on when it cannot.
        let at = crate::bounty::At { network: cfg.network_manifest.clone(), node: r.node_url.clone() };
        let (of, r, network, stops) = (tokio::runtime::Handle::current(), r.clone(), manifest.clone(), stopping.clone());
        of.spawn_blocking(move || crate::chain_relayer::stand(r, &network, at, move || *stops.borrow())).await.map_err(|e| e.to_string())??;
    }
    tasks.spawn(accept_loop(listener, server, stopping));
    Ok(Daemon { addr, onion_addr, stop, core: core_tx, ended, closed, tasks })
}

async fn stop_signal() -> Result<(), String> {
    #[cfg(unix)]
    {
        use tokio::signal::unix::{SignalKind, signal};
        let mut term = signal(SignalKind::terminate()).map_err(|e| e.to_string())?;
        tokio::select! {
            r = tokio::signal::ctrl_c() => r.map_err(|e| e.to_string()),
            _ = term.recv() => Ok(()),
        }
    }
    #[cfg(not(unix))]
    tokio::signal::ctrl_c().await.map_err(|e| e.to_string())
}

/// Run a node until `SIGINT` or `SIGTERM`. An error when one of its threads ends before that: what it promised is in its log, and it
/// can be started again.
pub async fn run_with_payments(open: OpenPayments, role_cfg: RoleConfig, manifest: NetworkManifest) -> Result<(), String> {
    let role = role_cfg.role.as_str();
    let mut node = start_daemon(open, role_cfg, manifest, None).await?;
    eprintln!("[{role}] serving http://{}", node.addr);
    if let Some(at) = node.onion_addr {
        eprintln!("[{role}] serving relays at {at}");
    }
    tokio::select! {
        r = stop_signal() => {
            r?;
            eprintln!("[{role}] stopping");
            node.shutdown().await;
            Ok(())
        }
        () = node.ended() => Err(format!("a thread of the {role} ended, which the log says more of: it has to be started again")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lattice_orders_keep_refunds_even_without_prover_pay() {
        use crate::cli::{KeygenOptions, generate_cluster_configs};
        use crate::prover_market::Event;
        use crate::till::{Till, open_payments};
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions {
            max_seqs: 2, max_rounds: 1, ticket_bits: 1, pool: false, tickets: 4,
            ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        let mut cfg = RoleConfig::load(&made.sequencer).unwrap();
        cfg.wal_dir = dir.path().join("maker");
        let mut manifest = made.manifest;
        assert!(manifest.slot_keys.is_none() && manifest.tibe_master_pk.is_some());
        // Generated roles pay a flat fee. Exercise the supported unpaid
        // configuration where refunds alone require opening the journal.
        cfg.prover_lamports = 0;
        cfg.provers_share_fees = false;
        let journal = cfg.wal_dir.join("provers");
        let member = RoleConfig::load(&made.committee[0]).unwrap();
        assert!(open_till(open_payments, &member, &manifest).unwrap().is_none());

        // Exercise the daemon's recorder. The amounts must survive a
        // restart before settlement and an identical replay afterwards.
        let amounts = std::collections::BTreeMap::from([([7; 32], 964), ([8; 32], 965)]);
        for settled in [false, true, true] {
            let till = open_till(open_payments, &cfg, &manifest).unwrap().expect("refund journal");
            for event in crate::prover_market::credits(0, &amounts) {
                (till.record)(event, None).unwrap();
            }
            if settled {
                (till.record)(Event::Settled { next: 1 }, None).unwrap();
            }
            drop(till);
            let t = Till::open(&journal).unwrap();
            for (who, amount) in &amounts {
                assert_eq!(t.owes(who), if settled { *amount } else { 0 });
            }
        }
        manifest.tibe_master_pk = None;
        assert!(open_till(open_payments, &cfg, &manifest).unwrap().is_none());
        cfg.prover_lamports = 1;
        assert!(open_till(open_payments, &cfg, &manifest).unwrap().is_some());
    }

    #[test]
    fn next_proposal_keeps_private_refusal_on_the_producers_sequence() {
        let mut status = json!({
            "certified_seq": 61, "next_seq": 79, "next_slot": 9007199254740993u64,
            "sealed_round": {"batch": 79}, "l1_seq": 12,
        });
        assert_eq!(next_proposal(&status).unwrap(), json!({
            "seq":"79", "slot":"9007199254740993", "sealed_round":{"batch":79},
        }));
        status["flow_window"] = json!({"first":"0", "end_exclusive":"64",
            "next_seq":"79", "covered":false, "refused":crate::inputs::NO_PAD});
        let next = next_proposal(&status).unwrap();
        assert_eq!(next["flow_window"], status["flow_window"]);
        assert!(next.get("l1_seq").is_none());
        status["next_seq"] = json!(80);
        let later = next_proposal(&status).unwrap();
        assert_eq!(later["seq"], "80");
        assert_eq!(later.get("flow_window"), Some(&Value::Null));
        status["next_seq"] = Value::Null;
        assert!(next_proposal(&status).is_none());
    }

    #[test]
    fn prover_progress_retries_a_full_queue_only_on_more_work() {
        use dsig_field::watchdog::{pulse, scope};
        let (tx, mut rx) = mpsc::channel(1);
        assert!(tx.try_send(CoreCmd::Stop).is_ok());
        let report = progress_reporter(17, || Duration::ZERO, progress_to(tx));
        scope(report, || {
            pulse();
            assert!(matches!(rx.try_recv(), Ok(CoreCmd::Stop)));
            assert!(rx.try_recv().is_err());
            pulse();
            assert!(matches!(rx.try_recv(), Ok(CoreCmd::Event(NodeIn::ProverProgress { job_id: 17 }))));
            pulse();
            assert!(rx.try_recv().is_err(), "coalesce work at the same instant");
        });
        pulse();
        assert!(rx.try_recv().is_err());
    }

    #[test]
    fn action_names_match_the_first_word_of_debug() {
        use crate::l1::{Evidence, Warrant, clean::Frame};
        use dsig_solana_wire::{bridge_vault as vault, finality::{AnchorSeal, Final}};
        use panzk_zkvm::solana_squared::operator::Certificate;
        use L1Action::*;

        let key = [0; 32];
        let frame = Frame { batch: 0, statement: vault::SettleStatementV3::from_bytes(&[0; 256]).unwrap(), rotation: None };
        let seal = AnchorSeal { vault: key, log_seq: 0, inputs_root: key, zoda_da_root: key };
        let header = vault::Header::from_bytes(&[0; vault::HEADER_BYTES]);
        let cert = || Warrant::Stake { block: key };
        let actions = [
            SettlePending,
            SettleExternal { frame, proof: vec![], state_size: 0, pair: None },
            SettleReceipt { frame, receipt: key },
            EscapeFrozen { receipt: key, destination: None },
            AnchorMicroBatch { seal, signers: vec![] },
            Certify { statement: Final::genesis(key, key), signatures: vec![] },
            Remeasure,
            SettleTrustlessProof {
                header, cert: cert(), between: vec![], vk_words: vec![], book_words: vec![], proof_words: vec![],
                deposits: vec![], exits: vec![], shown: None, keep: false,
            },
            SettleLastProof {
                header, cert: cert(), deposits: vec![], exits: vec![],
                proof: crate::l1::last_proof::LastProof { program: key, circuit: key, state: 0, bytes: vec![] },
            },
            Tidy,
            ClaimExit { first: 0, exits: vec![], index: 0 },
            LandAccount { first: 0, exits: vec![], index: 0, owner: key, data: vec![] },
            FetchToken { account: key },
            Slash { staker: key, evidence: Evidence::DoubleSeal([(seal, [0; 64]); 2]) },
            WindOut,
            LandEscaped { account: key, escape_data: vec![], owner: key, data: vec![] },
            ReclaimDeposit { index: 0, recipient: key },
            EscapeAccount { key, recipient: key, escape_data: vec![], ed25519_consent: None, onetime_consent_run: None },
            EscapeUnmade { key, recipient: key, escape_data: vec![], ed25519_consent: None, onetime_consent_run: None },
            EscapeAccountBelow { way: vec![], account: key, recipient: key, escape_data: vec![], ed25519_consent: None, onetime_consent_run: None },
            HandoffCommittee {
                next: vault::Handoff::from_body(key, &[0; vault::HANDOFF_BODY]),
                cert: Certificate { members: vec![], stakes: vec![], signatures: vec![] },
            },
        ];
        for action in &actions {
            assert_eq!(name_of(action), format!("{action:?}").split_whitespace().next().unwrap());
        }
    }

    #[tokio::test]
    async fn success_envelopes_preserve_the_wire_values() {
        let read = async |r: Reply, public: bool| {
            assert_eq!(r.status(), StatusCode::OK);
            assert_eq!(r.headers().contains_key(header::ACCESS_CONTROL_ALLOW_ORIGIN), public);
            let b = r.into_body().collect().await.unwrap().to_bytes();
            serde_json::from_slice::<Value>(&b).unwrap()
        };
        let state = json!({ "batches": "41", "records": ["ab".repeat(1584)] });
        let expected = json!({ "ok": state });
        assert_eq!(read(answer(RpcResponse::Ok(state)), true).await, expected);
        let job = ProverJob::Fold {
            job_id: 7, first_seq: 0, mid_seq: 1, last_seq: 1,
            halves: [(vec![1], vec![2; 330_000]), (vec![3], vec![4; 330_000])],
        };
        for msgs in [vec![], vec![WireMsg::ProverJobAssigned { job: Some(job) }]] {
            let expected = json!({ "ok": msgs });
            assert_eq!(read(success(msgs, false), false).await, expected);
        }
        let lease = Lease { prover_id: 8, profile: "test".into(), job: None };
        assert_eq!(read(success(&lease, false), false).await, json!({ "ok": lease }));
        let snapshot = crate::l1_snapshot::Snapshot::fixture();
        for header in ["11", "22"] {
            let expected = json!({ "ok": { "from": "1", "settled": "100", "vault_hex": "ab", "inbox": [], "witness_hex": "33", "records": [{"seq":"99","data_hex":"cd"}], "light_hex": header } });
            assert_eq!(read(success(snapshot.with_header(header, "33"), true), true).await, expected);
        }
    }

    #[test]
    fn packed_peer_body_and_certificate_round_trip_across_versions() {
        let from = PeerId::Producer(1);
        for spelling in ["aabb", " AaBB "] {
            let wire = WireMsg::FlowPaidIs {
                seq: 3, batch_root_hex: "aa".into(),
                paid_hex: serde_json::from_value(json!(spelling)).unwrap(),
            };
            let b = frame::encode(Some(from), vec![wire], frame::Include::All).unwrap();
            let mut cache = frame::Cache::default();
            let Some(frame::Read::Message(_, WireMsg::FlowPaidIs { paid_hex, .. })) = frame::decode(&b, Some(from), &mut cache) else { panic!("payment missing") };
            assert_eq!(serde_json::to_value(paid_hex).unwrap(), spelling);
        }
        let p = crate::book::PublicPart {
            keys: vec![vec![0xef; 32_768].into()], flow_paid_hex: Some(vec![0xfe; 32_768].into()),
            opened_ggm_hex: vec![vec![0xff; 65_536].into()], ..Default::default()
        };
        let mut public = p.to_bytes();
        public.extend_from_slice(b"  ");
        let seal = crate::anchor::SealWire::QAx {
            qax_cert_hex: vec![7; 32_768].into(), roster_or_qax_root_hex: "ab".into(), signed_stake: 3, active_stake: 4,
        };
        let body = crate::wire::BodyWire {
            public_hex: public.into(), batch_wire_hex: "01".into(), availability_wire_hex: vec![1, 2].into(),
            shows: crate::inputs::Shows { seal: Some(seal), ..Default::default() },
        };
        let msg = WireMsg::BatchBody { body: body.clone() };
        let encode = |v2| frame::encode_version(Some(from), vec![msg.clone()], frame::Include::All, v2).unwrap();
        let (old, new) = (encode(false), encode(true));
        assert!(new.len() * 10 < old.len() * 6);
        for b in [old, new] {
            assert_eq!(frame::sender(&b), Some(from));
            let mut cache = frame::Cache::default();
            let Some(frame::Read::Message(_, WireMsg::BatchBody { body: received })) = frame::decode(&b, Some(from), &mut cache) else { panic!("body missing") };
            assert_eq!(body, received);
            assert!(frame::decode(&b[..b.len() - 1], Some(from), &mut cache).is_none());
            assert!(frame::decode(&b, Some(PeerId::Sequencer), &mut cache).is_none());
        }
    }

    #[tokio::test]
    async fn peer_flow_miss_is_repaired_before_dispatch_and_legacy_peer_gets_json() {
        use std::io::{BufRead as _, Read as _, Write as _};
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}/peer", listener.local_addr().unwrap());
        let original = br#"{"kind":"flow_curve_order","spend_wire_hex":"0123"}"#.to_vec();
        let msg = Said::new(WireMsg::RequestTicketRelease { batch_wire_hex: "01".into(), lock_cert_hex: "02".into(), public_hex: Some(original.clone().into()) });
        let from = PeerId::Sequencer;
        let wire = msg.body(from).unwrap();
        assert_eq!(wire.as_ptr(), msg.body(from).unwrap().as_ptr());
        let other = std::thread::spawn(move || {
            let mut cache = frame::Cache::default();
            for i in 0..5 {
                let (conn, _) = listener.accept().unwrap();
                let mut r = std::io::BufReader::new(conn);
                let mut len = 0;
                loop {
                    let mut line = String::new();
                    assert_ne!(r.read_line(&mut line).unwrap(), 0);
                    if line == "\r\n" { break }
                    if let Some(n) = line.to_ascii_lowercase().strip_prefix("content-length:") {
                        len = n.trim().parse().unwrap();
                    }
                }
                let mut b = vec![0; len];
                r.read_exact(&mut b).unwrap();
                let (status, reply) = match i {
                    0 => {
                        let Some(frame::Read::Missing(ids)) = frame::decode(&b, Some(from), &mut cache) else { panic!("expected a miss") };
                        ("428 Precondition Required", ids.into_iter().flatten().collect::<Vec<u8>>())
                    }
                    1 => {
                        let Some(frame::Read::Message(_, WireMsg::RequestTicketRelease { public_hex: Some(public), .. })) = frame::decode(&b, Some(from), &mut cache) else { panic!("expected the repaired message") };
                        assert_eq!(public.as_slice(), original);
                        ("200 OK", br#"{"ok":[]}"#.to_vec())
                    }
                    2 | 3 => {
                        assert_eq!(frame::content_type(&b), Some(if i == 2 { frame::MIME } else { frame::OLD }));
                        ("415 Unsupported Media Type", vec![])
                    }
                    _ => {
                        let PeerEnvelope { msg: WireMsg::RequestTicketRelease { public_hex: Some(public), .. }, .. } = serde_json::from_slice(&b).unwrap() else { panic!("expected JSON") };
                        assert_eq!(public.as_slice(), original);
                        ("200 OK", br#"{"ok":[]}"#.to_vec())
                    }
                };
                write!(r.get_mut(), "HTTP/1.1 {status}\r\ncontent-length: {}\r\nconnection: close\r\n\r\n", reply.len()).unwrap();
                r.get_mut().write_all(&reply).unwrap();
            }
        });
        let (core, _rx) = mpsc::channel(1);
        let (_stop, stop) = watch::channel(false);
        let by = Opens { orders: Arc::default(), me: from, vault: [0; 32], token: None, key: None, http: reqwest::Client::new(), core, stop };
        let to = PeerId::Committee(1);
        let out = Outbox { by, to, way: Way { url, is: to, own: true } };
        for _ in 0..2 {
            assert!(out.deliver(&msg, wire.clone()).await.unwrap().is_empty());
        }
        other.join().unwrap();
    }

    #[test]
    fn peer_flow_burst_is_bounded_and_recovers_missing_orders() {
        frame::burst();
    }

    #[tokio::test]
    async fn outside_member_accepts_packed_note_witness_only_on_its_post_route() {
        use oblivious_naming::remote::notes::NoteSketch;
        use panzk_zkvm::solana_squared::shielded_note::sync::PATH_WIDTH;

        let limit = |role, method: Method, path: &str| {
            let req = Request::builder().method(method).uri(path).body(()).unwrap();
            outside_body_limit(QUESTION, role, &req)
        };
        let member = RoleKind::Committee;
        let most = limit(member, Method::POST, note_sync::WITNESS);
        // NoteSketch doubles the number of blocks above 1024, 4096
        // and 16384 rows. Check the largest queries before each jump.
        for rows in [1, 1024, 1025, 4096, 16384, (64 << 20) / PATH_WIDTH] {
            let sketch = NoteSketch::new(&[1; 32], rows, PATH_WIDTH).unwrap();
            let len = sketch.query_len() + 32 + 8;
            assert!(len > QUESTION && len <= most, "{rows} rows need {len} bytes");
            let body = Full::new(Bytes::from(vec![0; len]));
            assert_eq!(Limited::new(body, most).collect().await.unwrap().to_bytes().len(), len);
        }
        let over = Full::new(Bytes::from(vec![0; most + 1]));
        assert!(Limited::new(over, most).collect().await.is_err());
        assert_eq!(limit(member, Method::GET, note_sync::WITNESS), QUESTION);
        assert_eq!(limit(RoleKind::Sequencer, Method::POST, note_sync::WITNESS), QUESTION);
        for path in ["/peer", "/sync/witness?x=1", "/sync/probe/0", crate::l1_snapshot::WITNESS] {
            assert_eq!(limit(member, Method::POST, path), QUESTION);
        }
    }

    #[test]
    fn seats_on_one_host_have_independent_room() {
        let door = MemberDoor::default();
        let room = Arc::new(Semaphore::new(MAX_CONNECTIONS));
        let who = "127.0.0.1".parse().unwrap();
        let open = |peer| {
            let p = door.connected.one(Source::Header(who), front::CONNECTIONS).unwrap();
            let socket = Socket { _room: room.clone().try_acquire_owned().unwrap(), who, place: Mutex::new(Some(p)) };
            let bytes = door.admit(&socket, peer)?;
            assert_eq!(bytes, if peer.is_some() { MAX_PEER_BODY } else { QUESTION });
            Ok::<_, &'static str>(socket)
        };
        let public: Vec<_> = (0..front::CONNECTIONS).map(|_| open(None).unwrap()).collect();
        assert!(open(None).is_err());
        let seat = Some(PeerId::Committee(0));
        let mut held: Vec<_> = (0..PER_SEAT).map(|_| open(seat).unwrap()).collect();
        assert!(open(seat).is_err());
        let _others: Vec<_> = (1..=40).map(|i| open(Some(PeerId::Committee(i))).unwrap()).collect();
        held.pop();
        assert!(open(seat).is_ok());
        drop(public);
        assert!(open(None).is_ok());
    }

    #[test]
    fn flow_admission_is_required_even_with_a_keeper() {
        let mut body = json!({
            "until": "1", "spend": "00", "flowCiphertext": "01", "keeperCap": "02",
            "payout": { "commitment": "04", "leafIndex": "0", "ciphertext": "05", "body": "06" }
        });
        let read = |v: &Value| parse(v.to_string().as_bytes()).map(swap_action);
        assert!(read(&body).is_err());
        body["flowAdmit"] = json!("07");
        let MempoolAction::FlowCurveOrder { flow_admit_hex, keeper_cap_hex, .. } = read(&body).unwrap() else { panic!() };
        assert_eq!(flow_admit_hex.as_deref(), Some("07"));
        assert_eq!(keeper_cap_hex.as_deref(), Some("02"));
    }

    #[test]
    fn a_message_to_several_peers_is_written_once_and_kept_once() {
        let msg = WireMsg::Handoffs { steps_hex: "ab".repeat(1 << 10) };
        let plain = serde_json::to_vec(&peers::Out { from: PeerId::Sequencer, msg: &msg }).unwrap();
        let said = Said::new(msg);
        let bodies: Vec<Bytes> = (0..3).map(|_| said.body(PeerId::Sequencer).unwrap()).collect();
        assert!(bodies.iter().all(|b| *b == plain && b.as_ptr() == bodies[0].as_ptr()));
        assert!(matches!(&*said.body.lock().unwrap(), Body::Written(Ok(_))), "the message is not kept beside its bytes");
    }

    /// A peer that reads what comes and tells of it. It answers blocks of the chain when `lets` says so.
    fn listens(rt: &tokio::runtime::Runtime, lets: std_mpsc::Receiver<()>) -> (Queue, std_mpsc::Receiver<String>, watch::Sender<bool>) {
        listening_peer(rt, lets, false)
    }

    fn listening_peer(rt: &tokio::runtime::Runtime, lets: std_mpsc::Receiver<()>, reject_first: bool)
        -> (Queue, std_mpsc::Receiver<String>, watch::Sender<bool>)
    {
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}/peer", listener.local_addr().unwrap());
        let (got_tx, got) = std_mpsc::channel::<String>();
        let lets = Arc::new(Mutex::new(lets));
        std::thread::spawn(move || {
            use std::io::{BufRead as _, Read as _, Write as _};
            let mut first = reject_first;
            for conn in listener.incoming() {
                let reject = std::mem::take(&mut first);
                let (got_tx, lets) = (got_tx.clone(), lets.clone());
                std::thread::spawn(move || {
                    let mut r = std::io::BufReader::new(conn.unwrap());
                    let mut len = 0;
                    loop {
                        let mut l = String::new();
                        if r.read_line(&mut l).unwrap() == 0 || l == "\r\n" {
                            break;
                        }
                        if let Some(n) = l.to_ascii_lowercase().strip_prefix("content-length:") {
                            len = n.trim().parse().unwrap();
                        }
                    }
                    let mut b = vec![0; len];
                    r.read_exact(&mut b).unwrap();
                    let said = String::from_utf8(b).unwrap();
                    let waits = reject || said.contains("chain_blocks");
                    let _ = got_tx.send(said);
                    if waits {
                        let _ = lets.lock().unwrap().recv();
                    }
                    if reject {
                        let _ = r.get_mut().write_all(b"HTTP/1.1 503 Unavailable\r\ncontent-length: 0\r\nconnection: close\r\n\r\n");
                        return;
                    }
                    let _ = r.get_mut().write_all(b"HTTP/1.1 200 OK\r\ncontent-length: 9\r\nconnection: close\r\n\r\n{\"ok\":[]}");
                });
            }
        });
        let (core, _cmds) = mpsc::channel(1);
        let (stops, stop) = watch::channel(false);
        let opens = Opens { orders: Arc::default(), me: PeerId::Sequencer, vault: [0; 32], token: None, key: None, http: reqwest::Client::new(), core, stop };
        (opens.outbox(rt.handle(), PeerId::Committee(0), Way { url, is: PeerId::Committee(0), own: false }), got, stops)
    }

    fn one_worker() -> tokio::runtime::Runtime {
        tokio::runtime::Builder::new_multi_thread().worker_threads(1).enable_all().build().unwrap()
    }

    /// What was said to a peer long ago is not sent before what is said now.
    #[test]
    fn a_peer_that_was_behind_is_told_what_is_said_now() {
        let (rt, (_lets, waits)) = (one_worker(), std_mpsc::channel());
        let (q, got, _stops) = listens(&rt, waits);
        let long_ago = Instant::now().checked_sub(2 * STALE).unwrap();
        for i in 0..40 {
            q.put(long_ago, Said::new(WireMsg::FetchHandoffs { from: i }));
        }
        q.put(Instant::now(), Said::new(WireMsg::FetchHandoffs { from: 40 }));
        let first = got.recv_timeout(Duration::from_secs(20)).unwrap();
        assert!(first.contains("fetch_handoffs") && first.contains("40"), "{first}");
        assert!(got.recv_timeout(Duration::from_millis(300)).is_err());
    }

    /// A member that is long about its word is asked for it twice a second, and has each question once until it answers.
    #[test]
    fn what_waits_for_a_peer_already_is_not_put_there_again() {
        let (rt, (lets, waits)) = (one_worker(), std_mpsc::channel());
        let (q, got, _stops) = listens(&rt, waits);
        let next = || got.recv_timeout(Duration::from_secs(20)).expect("a message");
        let ask = |ticket| q.put(Instant::now(), Said::new(WireMsg::FetchTicketColumn { slab: 0, ticket, of: None }));
        q.put(Instant::now(), Said::new(WireMsg::ChainBlocks { blocks_hex: vec![], locks_hex: vec![], begins: false }));
        assert!(next().contains("chain_blocks"));
        for _ in 0..40 {
            ask(7);
            ask(8);
        }
        assert_eq!((q.tx[1].max_capacity() - q.tx[1].capacity(), q.there.lock().unwrap().len()), (2, 2));
        lets.send(()).unwrap();
        assert!(next().contains("7") && next().contains("8"));
        assert!(got.recv_timeout(Duration::from_millis(300)).is_err());
        // It has answered: the same may be asked again. One that is too old to be sent keeps no place either.
        assert!(q.there.lock().unwrap().is_empty());
        q.put(Instant::now().checked_sub(2 * STALE).unwrap(), Said::new(WireMsg::FetchTicketColumn { slab: 0, ticket: 9, of: None }));
        std::thread::sleep(Duration::from_millis(300));
        ask(9);
        assert!(next().contains("9"));
    }

    /// A real peer can read a proposal and fail to answer it. Only the
    /// retransmissions requested after that failure should need a new POST.
    #[test]
    fn a_failed_delivery_frees_the_proposal_for_the_next_retry() {
        for suppress in [false, true] {
            let (rt, (lets, waits)) = (one_worker(), std_mpsc::channel());
            let (q, got, _stops) = listening_peer(&rt, waits, true);
            let next = || got.recv_timeout(Duration::from_secs(20)).expect("a message");
            let proposal = || {
                let mut call = Said::new(WireMsg::ProposeBlock {
                    number: 7, round: 3, block_hex: "ab".into(), body: None, polka_hex: None,
                    proof: Some(crate::wire::ViewProof { reports: vec![], signature_hex: "cd".into() }),
                });
                // Compare the same transport with and without the per-peer place.
                if !suppress { Arc::get_mut(&mut call).unwrap().says = None; }
                call
            };
            q.put(Instant::now(), proposal());
            let first = next();
            assert!(first.contains("propose_block"));
            for _ in 0..20 { q.put(Instant::now(), proposal()); }
            q.put(Instant::now(), Said::new(WireMsg::PolkaReached { polka_cert_hex: "ef".into() }));
            assert_eq!(q.tx[0].max_capacity() - q.tx[0].capacity(), if suppress { 1 } else { 21 });
            lets.send(()).unwrap();
            let mut ahead = 0;
            loop {
                let msg = next();
                if msg.contains("polka_reached") { break; }
                assert_eq!(msg, first);
                ahead += 1;
            }
            println!("Identical proposal POSTs ahead of the certificate (suppression={suppress}): {ahead}");
            assert_eq!(ahead, if suppress { 0 } else { 20 });
            assert!(q.there.lock().unwrap().is_empty());
            q.put(Instant::now(), proposal());
            assert_eq!(next(), first);
        }
    }

    /// Hold a delivery open exactly as Outbox::run does across its await.
    /// Neither the second peer nor a different view shares this place.
    #[test]
    fn a_certificate_does_not_queue_behind_retries_of_the_same_proposal() {
        let pair = |room| {
            let (round, rx) = mpsc::channel(room);
            let (bulk, _) = mpsc::channel(1);
            (Queue { tx: [round, bulk], lost: Arc::default(), there: Arc::default() }, rx)
        };
        let (q, mut rx) = pair(8);
        let public = vec![3; 1 << 20];
        let proposal = |round: u64, block: u8, data: &[u8], prior: Option<String>| WireMsg::ProposeBlock {
            number: 7, round, block_hex: hex::encode([block]),
            body: Some(crate::wire::BodyWire {
                batch_wire_hex: "ab".into(), availability_wire_hex: vec![2].into(),
                public_hex: data.to_vec().into(), shows: Default::default(),
            }),
            polka_hex: prior,
            proof: Some(crate::wire::ViewProof { reports: vec![], signature_hex: "cd".into() }),
        };
        let retry = || Said::new(proposal(3, 1, &public, None));
        let put = |msg| q.put(Instant::now(), msg);
        put(retry());
        let active = rx.try_recv().unwrap();
        let (elsewhere, mut other) = pair(1);
        elsewhere.put(Instant::now(), retry());
        assert!(other.try_recv().is_ok());
        for _ in 0..20 { put(retry()); }
        let certificate = Said::new(WireMsg::PolkaReached { polka_cert_hex: "ef".into() });
        put(certificate.clone());
        assert_eq!(q.lost[0].load(Ordering::Relaxed), 0, "a retry displaced the certificate");
        assert!(Arc::ptr_eq(&rx.try_recv().unwrap().1, &certificate));
        assert!(rx.try_recv().is_err());

        let mut evidence = proposal(3, 1, &public, None);
        let WireMsg::ProposeBlock { proof: Some(proof), .. } = &mut evidence else { unreachable!() };
        proof.signature_hex = "dc".into();
        let mut later = proposal(3, 1, &public, None);
        let WireMsg::ProposeBlock { number, .. } = &mut later else { unreachable!() };
        *number += 1;
        let mut absent = proposal(3, 1, &public, None);
        let WireMsg::ProposeBlock { body, .. } = &mut absent else { unreachable!() };
        *body = None;
        for msg in [
            later,
            absent,
            proposal(4, 1, &public, None),
            proposal(3, 2, &public, None),
            proposal(3, 1, &[4], None),
            proposal(3, 1, &public, Some("01".into())),
            evidence,
        ] {
            let fresh = Said::new(msg);
            put(fresh.clone());
            assert!(Arc::ptr_eq(&rx.try_recv().unwrap().1, &fresh));
        }
        put(retry());
        assert!(rx.try_recv().is_err());
        drop(active);
        assert!(q.there.lock().unwrap().is_empty());
        put(retry());
        assert!(rx.try_recv().is_ok());
    }

    /// Neither blocks of four megabytes that a peer does not answer nor thousands of questions hold up a vote, what is behind them waits its turn, and a certificate stays behind the proposal that it is of.
    #[test]
    fn votes_do_not_wait_for_what_is_large() {
        let (rt, (lets, waits)) = (one_worker(), std_mpsc::channel());
        let (q, got, _stops) = listens(&rt, waits);
        let next = || got.recv_timeout(Duration::from_secs(20)).expect("a message");
        let blocks = |begins| WireMsg::ChainBlocks { blocks_hex: vec!["ab".repeat(2 << 20)], locks_hex: vec![], begins };
        q.put(Instant::now(), Said::new(blocks(false)));
        q.put(Instant::now(), Said::new(blocks(true)));
        assert!(next().contains("chain_blocks"));
        // The peer has the first and is silent, and more is asked of it than there is room for.
        for ticket in 0..2 * PEER_QUEUE as u32 {
            q.put(Instant::now(), Said::new(WireMsg::FetchTicketColumn { slab: 0, ticket, of: None }));
        }
        let block_hex = "cd".repeat(1 << 20);
        q.put(Instant::now(), Said::new(WireMsg::ProposeBlock { number: 7, round: 0, block_hex, body: None, polka_hex: None, proof: None }));
        q.put(Instant::now(), Said::new(WireMsg::PolkaReached { polka_cert_hex: "ef".into() }));
        for i in 0..100 {
            q.put(Instant::now(), Said::new(WireMsg::CastVote { vote_wire_hex: format!("{i:04x}") }));
        }
        assert!(next().contains("propose_block"));
        assert!(next().contains("polka_reached"));
        for i in 0..100 {
            let vote = next();
            assert!(vote.contains("cast_vote") && vote.contains(&format!("{i:04x}")), "{}", &vote[..vote.len().min(200)]);
        }
        assert!(got.try_recv().is_err(), "the second blocks went before the first were answered");
        lets.send(()).unwrap();
        assert!(next().contains("chain_blocks"));
        assert_eq!(q.lost[0].load(Ordering::Relaxed), 0);
    }

    /// A node whose prover, or whoever makes its keys or its slots, is gone answers everything and does nothing. So a thread that panics ends the node, and whoever runs it starts it again.
    #[test]
    fn a_thread_that_panics_is_the_nodes_end() {
        let (tx, ended) = watch::channel(false);
        let tx = Arc::new(tx);
        let (go, goes) = std_mpsc::channel::<()>();
        thread("works", &tx, move || { let _ = goes.recv(); }).unwrap();
        assert!(!*ended.borrow());
        thread("panics", &tx, || panic!("a proof that cannot be made")).unwrap();
        let mut waits = ended.clone();
        let rt = tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap();
        rt.block_on(async { tokio::time::timeout(Duration::from_secs(10), set(&mut waits)).await }).expect("the other thread still runs, and the node has ended");
        drop(go);
    }
}
