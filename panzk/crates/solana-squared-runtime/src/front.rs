// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared front`: what strangers reach of a network. It serves a built web app at `/` and, under `/node`, what a browser needs of the node that
//! serves wallets: to look, to hand in an action, and to ask the faucet. It holds no key and no state, and it is the one process with a public address.
//!
//! **Named or not there.** A request is passed on when [`looks`] or [`acts`] names it. `/peer`, `/rpc`, `/metrics` and what a node
//! may add later answer 404 here. Provers reach the sequencer through it, by the two paths of [`crate::prove`], where the configuration says which node that is ([`FrontConfig::sequencer`]). So does a member of the committee who is not the operator, by the messages that it signs ([`crate::peers`]): `/peer` is
//! the sequencer's there and `/peer/light-client` that of the node that serves wallets. Without a peer's signature neither is there.
//! An action goes on only if it is of a kind in [`KINDS`]: none of them costs the sequencer more than some hashes, the check of
//! one proof and one run of the ledger's program. One costs more: a crank of an agent whose mind is a brain, with no thought shown, has the producer run and prove that brain, once for
//! each episode ([`crate::agent::Thoughts`]).
//!
//! **More networks.** One site can have several ([`FrontConfig::also`]): the first is at `/node`, another at `/<its place>/node`, and `GET /networks` says which there are.
//! They share nothing but the address: each has limits of its own, and its page at its place, `/` or `/<its place>/`. A page signs what the nodes of its own commit take, so networks
//! of different commits are on one site when each has the page of its commit ([`Also::web_root`]).
//!
//! **A node that is away.** What the node that serves wallets does not answer goes to the next of [`FrontConfig::others`], so that one of them may be away and nobody notices ([`crate::upstream`]): a look to any that shows
//! no less than was shown before, and an action so that it cannot run twice.
//!
//! **Limits.** Each address (of IPv6, each /64) has a number of looks, actions, sockets and faucet payments, and the 65,536 of a /48, which one customer can have, have as many actions and payments
//! together as [`NETWORK`] addresses. All of them together have a number of actions a
//! minute, since each batch costs the operator a proof, fees on L1 and one of the committee's keys. What is refused for one of these limits is not counted on the others. A look that many want at once is asked of the node once a
//! second, and events come from one socket for all.
//!
//! **Slow senders.** What a body holds is counted before a byte of it is read: each address has [`BODIES`] at once, each /48 as many as [`NETWORK`] addresses, and all together have [`BYTES`]. An address that
//! connects by itself has [`CONNECTIONS`]. So nobody keeps the others out by requests that never end, and no request makes this process larger than it may be.
//!
//! **Who asks.** The address is the connection's, or, of a connection from one of `behind`, the last that a proxy put into `X-Forwarded-For`. It is kept in
//! memory for as long as its limits need it, and in no log.

use solana_squared_wire::launchpad;
use std::collections::HashMap;
use std::convert::Infallible;
use std::net::{IpAddr, Ipv6Addr, SocketAddr};
use std::path::PathBuf;
#[cfg(test)]
use std::path::Path;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

#[cfg(test)]
use bytes::Bytes;
#[cfg(test)]
use futures_util::StreamExt as _;
#[cfg(test)]
use http_body_util::{BodyExt as _, Full, Limited};
use hyper::body::Incoming;
use hyper::header::{self, HeaderValue};
#[cfg(test)]
use hyper::header::{HeaderMap, HeaderName};
use hyper::service::service_fn;
use hyper::{Method, Request, StatusCode};
#[cfg(test)]
use hyper::Response;
use hyper_util::rt::{TokioIo, TokioTimer};
use serde::Deserialize;
use tokio::net::TcpListener;
#[cfg(test)]
use tokio::net::TcpStream;
use tokio::sync::{OwnedSemaphorePermit, Semaphore};
#[cfg(test)]
use tokio::sync::{broadcast, watch};

use crate::net::{Reply, refuse};
#[cfg(test)]
use crate::net::{reply, websocket};
pub use crate::upstream::{NOBODY, Nodes, once};
use crate::upstream::{NO_FAUCET, error_of};
use crate::prove;
#[cfg(test)]
use crate::peers;
#[cfg(test)]
use crate::wire::WsEvent;

/// `front.toml`.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FrontConfig {
    pub bind_addr: String,
    /// The built web app. It is read once, at the start.
    pub web_root: PathBuf,
    /// The node that serves wallets, and the faucet if there is one: on this machine or its private network.
    pub node: String,
    /// Nodes that are asked in its place, in this order, while it is away, behind or not ready: other light clients, and the producers. They then have what strangers ask, and not who asks ([`elsewhere`]).
    #[serde(default)]
    pub others: Vec<String>,
    #[serde(default)]
    pub faucet: Option<String>,
    /// Who makes the calls of Solana's RPC for wallets, where it is not the faucet: a node with a pool has a faucet of its own.
    #[serde(default)]
    pub solana: Option<String>,
    /// Who keeps the index of the explorer ([`crate::explorer`]), where the node does not pass `/explore` on to it itself.
    #[serde(default)]
    pub explorer: Option<String>,
    /// A follower serving the live recovery file at `/exit.ssq`.
    #[serde(default)]
    pub follower: Option<String>,
    /// The sequencer, for provers outside: they sign for themselves, and any key may ([`crate::prove`]).
    #[serde(default)]
    pub sequencer: Option<String>,
    /// Proxies whose word on who asks is taken.
    #[serde(default)]
    pub behind: Vec<IpAddr>,
    #[serde(default)]
    pub limits: Limits,
    /// The site's address as visitors have it, such as `https://solana2.example`. With it the page of a studio piece names itself and its picture
    /// whole, which is what those who show a preview of a link want. Without it they are paths.
    #[serde(default)]
    pub public_origin: Option<String>,
    /// Other networks that the site shows.
    #[serde(default)]
    pub also: Vec<Also>,
}

/// Another network of the same site.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Also {
    /// Its place: `/programs` has the network under `/programs/node`, and its page at `/programs/`.
    pub at: String,
    /// The web app of this network's commit, where that is another than the first network's.
    #[serde(default)]
    pub web_root: Option<PathBuf>,
    pub node: String,
    /// As [`FrontConfig::others`].
    #[serde(default)]
    pub others: Vec<String>,
    #[serde(default)]
    pub faucet: Option<String>,
    /// Who makes the calls of Solana's RPC for wallets, where it is not the faucet: a node with a pool has a faucet of its own.
    #[serde(default)]
    pub solana: Option<String>,
    /// Who keeps the index of the explorer ([`crate::explorer`]), where the node does not pass `/explore` on to it itself.
    #[serde(default)]
    pub explorer: Option<String>,
    /// A follower serving the live recovery file at `/exit.ssq`.
    #[serde(default)]
    pub follower: Option<String>,
    /// The sequencer, for provers outside.
    #[serde(default)]
    pub sequencer: Option<String>,
    #[serde(default)]
    pub limits: Limits,
}

/// How much is let through.
#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Limits {
    /// Looks of one address in ten seconds.
    pub looks: u32,
    /// Actions of one address in ten minutes, and of all in a minute.
    pub actions: u32,
    pub all_actions: u32,
    /// Calls of Solana's RPC of one address in ten seconds, and in a day: all addresses share what the faucet's process makes in one
    /// ([`crate::faucet`]), so one of them gets a twentieth of it.
    pub solana: u32,
    pub solana_day: u32,
    /// Faucet payments one address is let ask for in a day.
    pub faucet: u32,
    /// Keys for private look-ups of names that one address may leave in ten minutes, and as many proofs of a wallet's turns that it may ask for; all of both in a minute; and queries under the keys, each of
    /// which reads a whole table.
    pub keys: u32,
    pub all_keys: u32,
    pub queries: u32,
    pub all_queries: u32,
    /// Messages of members that one address may send in ten seconds.
    pub peers: u32,
    /// Proofs that one address may send in ten minutes. A batch has two.
    pub proofs: u32,
    /// Open sockets for events of one address, and of all; and as many requests of provers that wait for a job.
    pub sockets: usize,
    pub all_sockets: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Limits { looks: 200, actions: 20, all_actions: 60, solana: 40, solana_day: 5_000, faucet: 3, keys: 6, all_keys: 12, queries: 120, all_queries: 240, peers: 400, proofs: 200, sockets: 4, all_sockets: 500 }
    }
}

/// The kinds of action that strangers may hand in ([`crate::wire::MempoolAction`]).
const KINDS: [&str; 17] = [
    "treasury_open",
    "agile_move", "change_key", "create_account", "transfer_or_exit", "tokens_out", "shield", "fission_order", "message", "bounty_fund", "agent_create", "agent_move", "name", "piece",
    "submit_blind_order", "sealed_gg_envelope", "flow_self_settle",
];
/// The other kinds, and why `/submit` does not take them here. A new kind of action is in one of the two lists, or the test below fails.
const NOT_HERE: [(&str, &str); 34] = [
    ("launchpad", "submit a funded request under /v1/launchpad"),
    ("deploy_program", "a program is deployed at /solana/programs/deploy"),
    ("land_note", "send the invoice to a node of the network"),
    ("reverse_order_fund", "send the order to a node of the network"),
    ("reverse_order_settle", "send the evidence to a node of the network"),
    ("kernel_bounty_create", "send the contract to a node of the network"),
    ("kernel_bounty_fund", "send funding to a node of the network"),
    ("kernel_bounty_pay", "send the payment to a node of the network"),
    ("kernel_bounty_refund", "send the refund to a node of the network"),
    ("kernel_bounty_improve", "submit a sealed offer through hunt-bounties"),
    ("shielded_faucet", "the faucet pays at /faucet"),
    ("flow_curve_order", "a confidential flow-curve trade goes to /swap"),
    ("shielded_renew", "a renewal of notes goes to /renew"),
    ("shielded_consolidate", "a consolidation of notes goes to /consolidate"),
    ("shielded_exit", "an exit of a note goes to /exit"),
    ("shielded_tokens_out", "this front does not pass it on: it goes to a node of the network"),
    // Nobody signs or pays for it, and the registry keeps it for good.
    ("bridge_mint", "send the mint to a node of the network"),
    ("market", "what a market takes goes to /market"),
    ("bounty_improve", "an improvement goes to /improve"),
    ("agile_create", "an account with a verifier goes to /improve"),
    ("pay_word_open", "open a streaming tab at /payword-open"),
    ("pay_word_settle", "close a streaming tab at /payword-settle"),
    ("settle_child", "a child's batch goes to /improve"),
    ("settle_below", "the batch of a ledger below goes to /improve"),
    ("door", "a claim, a vote and an enrolment go to /credentials"),
    ("across_instances", "the public front accepts fixed Mosaic venues with signed payment legs"),
    ("reserve_blind_ticket", "this front does not pass it on: it goes to a node of the network"),
    ("treasury_create", "this front does not pass it on: it goes to a node of the network"),
    ("treasury_pay", "this front does not pass it on: it goes to a node of the network"),
    ("treasury_upgrade", "this front does not pass it on: it goes to a node of the network"),
    ("bounty_create", "this front does not pass it on: it goes to a node of the network"),
    ("bounty_pay", "this front does not pass it on: it goes to a node of the network"),
    ("wallet_authority", "this front does not pass it on: it goes to a node of the network"),
    ("port_turn", "a turn of a wallet's port goes to /custody/port"),
];
/// The largest action: a transfer with two one-time signatures in hex is 67 KB, a spend of notes 210 KB, and a bound Studio
/// mint carries both the collection proof (~1.05 MB hex) and its hiding word-circuit proof (~0.95 MB hex).
pub const MOST: usize = 4 << 20;
/// A ticket that is used once. Each asker has one of its own, and each that is given is gone, so it is counted as an action is.
pub const TICKET: &str = "/ggm/ticket";
/// Response header added to `GET /status` when the front has a configured follower serving `/exit.ssq`.
pub const EXIT_HEADER: &str = "x-solana2-exit";
/// Leading bytes expected of a valid `/exit.ssq` snapshot from the follower.
pub const EXIT_MAGIC: &[u8] = crate::exit_file::MAGIC;
/// Concurrent upstream fetches of `/exit.ssq` allowed at once.
pub const EXIT_FETCHES: usize = 4;
/// A turn of a wallet's port with its proof ([`crate::book::port::Call`]), and the proof of one that its devices signed, which the node works on
/// for seconds.
const PORT: &str = "/custody/port";
const PROVE: &str = "/custody/port/prove";
/// The Solana programs that were deployed on the ledger; one of them is at its address after this.
pub const DEPLOYED: &str = "/solana/programs";
/// What a program's file would be here ([`crate::book::deployments::Question`]), and its deployment.
pub const DEPLOY_CHECK: &str = "/solana/programs/check";
pub const DEPLOY: &str = "/solana/programs/deploy";

/// The address in the path of one program.
pub fn deployed_at(path: &str) -> Option<&str> {
    path.strip_prefix(DEPLOYED)?.strip_prefix('/').filter(|k| k.len() == 64 && k.bytes().all(|c| c.is_ascii_hexdigit()))
}

/// An Agile move submits both the admission and its equivalence or migration proof in hex.
const MOST_IMPROVEMENT: usize = crate::net::MAX_BODY;
/// The longest file in hex, and its payment.
const MOST_DEPLOYMENT: usize = 2 * panzk_zkvm::solana_squared::deployed::MOST_ELF + (256 << 10);
/// The limit for concurrent bodies from one address and for a standalone certificate check.
/// A larger improvement must be the only request body from that address.
const BODY_SHARE: usize = 8 << 20;
/// The largest proof of a prover outside: that for the committee has the proofs of the batch's claims beside it.
pub const MOST_PROOF: usize = 8 << 20;
/// Improvements at once, of everybody.
pub const IMPROVEMENTS: usize = 4;
/// Bodies that one address may be sending at once, a browser having six connections to a host, and together of no more bytes than the largest that is taken.
const BODIES: usize = 8;
/// The bytes of all bodies that are being sent, or are here until the node has answered.
const BYTES: usize = 256 << 20;
/// Connections of one address that is not a proxy of ours.
pub const CONNECTIONS: usize = 32;
/// The largest answer of the node.
pub const MOST_ANSWER: usize = 32 << 20;
/// Requests at once, of everybody.
pub const ROOM: usize = 512;
/// How long an answer to a look is good for everybody who asks the same.
pub const FRESH: Duration = Duration::from_secs(1);
/// Answers to looks that are kept.
pub const KEPT: usize = 256;
pub const LOOK: Duration = Duration::from_secs(20);
pub const ACT: Duration = Duration::from_secs(300);
/// The body of a slow sender.
pub const PATIENCE: Duration = Duration::from_secs(30);
/// Addresses whose limits are remembered at once.
const MOST_KNOWN: usize = 100_000;

/// What follows `<at>/node` in `path`.
pub fn under<'a>(at: &str, path: &'a str) -> Option<&'a str> {
    path.strip_prefix(at)?.strip_prefix("/node").filter(|p| p.is_empty() || p.starts_with('/'))
}

fn is_v2_ask(path: &str) -> bool {
    path.strip_prefix("/names/v2/ask/").is_some_and(|h| h.len() == 64 && h.bytes().all(|c| c.is_ascii_hexdigit()))
}

/// Whether `GET /node<path>` is somebody's look at the ledger.
pub fn looks(path: &str) -> bool {
    if crate::net::note_sync::public(path, false) { return true; }
    let tail = |head: &str| path.strip_prefix(head);
    let named = |s: &str| matches!(s.len(), 1..=16) && s.bytes().all(|c| c.is_ascii_hexdigit());
    path == launchpad::VENUES || matches!(path, "/layers" | "/fees/quote" | "/network" | "/manifest" | "/light/notes" | "/exit.ssq" | "/state" | "/pool/buckets" | "/v1/oblivious/l1-snapshot" | "/markets" | "/claims" | DEPLOYED | "/chains" | "/bounties" | "/agents" | "/status" | "/next" | "/slot-keys" | "/ggm/ticket" | "/health" | "/faucet" | "/names" | "/names/v2" | "/names/v2/snapshot" | crate::net::blind_names::PARAMS | "/studio" | "/studio/whole" | "/credentials" | "/credentials/tree")
        || crate::faucet::asked_for(path).is_some()
        || deployed_at(path).is_some()
        || crate::explorer::asked(path)
        || tail("/studio/proof/").is_some_and(crate::studio_desk::is_process)
        || tail("/light/account/").or_else(|| tail("/programs/")).or_else(|| tail("/light/agent/")).is_some_and(|k| k.len() == 64 && k.bytes().all(|c| c.is_ascii_hexdigit()))
        || tail("/agents/brain/").is_some_and(|k| k.len() == 100 && k.bytes().all(|c| c.is_ascii_hexdigit()))
        || tail("/agents/beacon/").is_some_and(|n| matches!(n.len(), 1..=19) && n.bytes().all(|c| c.is_ascii_digit()))
        || tail("/ledger/").is_some_and(|p| p.split('/').count() <= dsig_solana_wire::wind_out::MAX_WAY && p.split('/').all(|k| k.len() == 64 && k.bytes().all(|c| c.is_ascii_hexdigit())))
        || path == "/forced-windows"
        || tail("/messages/").is_some_and(|n| matches!(n.len(), 1..=19) && n.bytes().all(|c| c.is_ascii_digit()))
        || tail("/child/").is_some_and(|n| matches!(n.as_bytes(), [b'0'..=b'9']))
        || tail("/layers/trips/").or(tail("/layers/swaps/")).is_some_and(named)
        || tail("/light/batch/").is_some_and(|n| matches!(n.len(), 1..=19) && n.bytes().all(|c| c.is_ascii_digit()))
}

/// Only forward the query fields each read understands. A program read
/// can ask whether one transaction is in the settled ledger.
pub fn asked_for(path: &str, query: Option<&str>) -> Option<String> {
    // Numbers under these names, in this order, and nothing else.
    let numbers = |names: &[&str]| -> Option<String> {
        let (mut parts, mut out) = (query?.split('&'), Vec::new());
        for name in names {
            let n: u64 = parts.next()?.strip_prefix(name)?.strip_prefix('=')?.parse().ok()?;
            out.push(format!("{name}={n}"));
        }
        parts.next().is_none().then(|| format!("{path}?{}", out.join("&")))
    };
    match path {
        p if p.starts_with("/programs/") && query.is_some() => {
            let tx = query?.strip_prefix("tx=").filter(|s| s.len() == 64 && s.bytes().all(|c| c.is_ascii_hexdigit()))?;
            Some(format!("{path}?tx={tx}"))
        }
        // A bare request selects the current window. Never turn a malformed
        // request for a particular window into a request for a different key.
        "/forced-windows" if query.is_some() => numbers(&["window"]),
        "/pool/buckets" => numbers(&["from", "to"]),
        // Do not let wallet-supplied fields ride along with this fixed projection.
        p if p.starts_with("/light/batch/") && query == Some("package=1") => Some(format!("{p}?package=1")),
        // All of it is an answer to any question about it.
        "/state" | "/light/notes" => Some(numbers(&["leaves", "spent", "records"]).unwrap_or_else(|| path.into())),
        // A ticket is asked for under a key, which its sender made for that ticket alone, and nothing else.
        TICKET => {
            let owner = query?.strip_prefix("owner=").filter(|k| k.len() == 64 && k.bytes().all(|c| c.is_ascii_hexdigit()))?;
            Some(format!("{path}?owner={owner}"))
        }
        _ => Some(path.into()),
    }
}

/// Whether `POST /node<path>` is passed on, when its body is in order ([`acts`]).
pub fn takes(path: &str) -> bool {
    if launches(path) { return true; }
    if crate::net::blind_names::limit(path).is_some() { return true; }
    if crate::net::note_sync::public(path, true) { return true; }
    if is_v2_ask(path) { return true; }
    crate::faucet::asked_for(path).is_some() || matches!(path, "/submit" | "/swap" | "/swap/keeper" | crate::net::swap::STATUS | "/flow-settle" | "/renew" | "/payword-open" | "/payword-settle" | "/consolidate" | "/exit" | "/faucet" | "/faucet/stake" | "/improve" | "/improve/check" | "/verifier/check" | "/praod/prepare" | "/messages/check" | "/market" | "/markets/quote" | "/programs/deploy" | "/programs/call" | "/evm/create" | "/evm/step" | DEPLOY | DEPLOY_CHECK | PORT | PROVE | "/quote" | "/solana" | "/names/v2/submit" | "/credentials/enroll" | "/credentials/claim" | "/credentials/vote")
}

/// The acts of a token launch, and what a wallet asks before it signs one.
fn launches(path: &str) -> bool {
    matches!(path, launchpad::PREPARE | launchpad::CREATE | launchpad::OPEN | launchpad::CLOSE | launchpad::TRADE | launchpad::RELEASE | launchpad::REDEEM)
}

/// Whom a member's message goes to, of the sequencer and the node that serves wallets.
pub fn peered<'a>(method: &Method, path: &str, sequencer: &'a str, node: &'a str) -> Option<&'a str> {
    match path {
        "/peer" if method == Method::POST => Some(sequencer),
        "/peer/light-client" if method == Method::POST => Some(node),
        _ => None,
    }
}

/// Whether a prover outside asks this of the sequencer.
pub fn proves(method: &Method, path: &str) -> bool {
    matches!((method, path), (&Method::GET, prove::LEASE_PATH) | (&Method::POST, prove::SUBMIT_PATH))
}

/// Whether `POST /node<path>` is a step of what [`crate::layers`] shows.
pub fn shows(path: &str) -> bool {
    match path.strip_prefix("/layers/").map(|p| p.split('/').collect::<Vec<_>>()).as_deref() {
        Some(["trips" | "swaps"]) => true,
        Some(["trips", id, "down" | "count" | "touch" | "vanish" | "home"] | ["swaps", id, "next"]) => id.len() == 16 && id.bytes().all(|c| c.is_ascii_hexdigit()),
        _ => false,
    }
}

/// Whether `POST /node<path>` with this body is something that strangers do here.
fn acts(path: &str, body: &[u8]) -> Result<(), &'static str> {
    /// Whether a JSON value is an object containing a non-null `brain` field, without building a DOM tree.
    struct WhatHasBrain(bool);

    impl<'de> Deserialize<'de> for WhatHasBrain {
        fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            struct Visit;
            impl<'de> serde::de::Visitor<'de> for Visit {
                type Value = WhatHasBrain;
                fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                    f.write_str("any JSON value")
                }
                fn visit_bool<E>(self, _: bool) -> Result<Self::Value, E> { Ok(WhatHasBrain(false)) }
                fn visit_i64<E>(self, _: i64) -> Result<Self::Value, E> { Ok(WhatHasBrain(false)) }
                fn visit_u64<E>(self, _: u64) -> Result<Self::Value, E> { Ok(WhatHasBrain(false)) }
                fn visit_f64<E>(self, _: f64) -> Result<Self::Value, E> { Ok(WhatHasBrain(false)) }
                fn visit_str<E>(self, _: &str) -> Result<Self::Value, E> { Ok(WhatHasBrain(false)) }
                fn visit_unit<E>(self) -> Result<Self::Value, E> { Ok(WhatHasBrain(false)) }
                fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
                    while seq.next_element::<serde::de::IgnoredAny>()?.is_some() {}
                    Ok(WhatHasBrain(false))
                }
                fn visit_map<A: serde::de::MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
                    let mut has_brain = false;
                    while let Some(k) = map.next_key::<std::borrow::Cow<'de, str>>()? {
                        if k == "brain" {
                            has_brain = map.next_value::<Option<serde::de::IgnoredAny>>()?.is_some();
                        } else {
                            let _ = map.next_value::<serde::de::IgnoredAny>()?;
                        }
                    }
                    Ok(WhatHasBrain(has_brain))
                }
            }
            d.deserialize_any(Visit)
        }
    }

    #[derive(Deserialize)]
    struct Kind {
        kind: String,
        /// Every node keeps a brain for good, so whoever runs the network says which.
        brain: Option<serde::de::IgnoredAny>,
        /// A move of an agent may bring one too.
        what: Option<WhatHasBrain>,
        /// What is done once an account has its next key.
        then: Option<Box<Kind>>,
    }
    // Every part of it is asked for.
    fn all(k: &Kind, good: impl Fn(&Kind) -> bool + Copy) -> bool {
        (k.kind == "change_key" || k.then.is_none()) && if let Some(t) = &k.then { all(t, good) } else { good(k) }
    }
    match path {
        "/faucet" | "/faucet/stake" | "/swap" | "/swap/keeper" | "/flow-settle" | "/renew" | "/payword-open" | "/payword-settle" | "/consolidate" | "/exit" | "/improve/check" | "/verifier/check" | "/praod/prepare" | "/market" | "/programs/deploy" | "/programs/call" | "/evm/create" | "/evm/step" | "/messages/check" | DEPLOY_CHECK | PORT | PROVE => Ok(()),
        DEPLOY => match serde_json::from_slice::<Kind>(body) {
            Ok(k) if all(&k, |k| k.kind == "deploy_program") => Ok(()),
            _ => Err("not a deployment of a program"),
        },
        "/credentials/enroll" | "/credentials/claim" | "/credentials/vote" => Ok(()),
        // Signed records only. No seat RPC or network setup through the browser's directory route.
        "/names/v2/submit" => {
            use crate::names::v2::Op;
            match serde_json::from_slice::<Op>(body) {
                Ok(op @ Op::Register { .. })
                    if op.encode().len() <= oblivious_naming::MAX_TX_BYTES => Ok(()),
                _ => Err("expected a directory action"),
            }
        }
        p if shows(p) => Ok(()),
        p if launches(p) => Ok(()),
        "/submit" => match serde_json::from_slice::<Kind>(body) {
            Ok(k) if k.kind == "across_instances" && k.then.is_none() => {
                use crate::wire::{AcrossProof, MempoolAction};
                let Ok(MempoolAction::AcrossInstances { legs, .. }) = serde_json::from_slice(body) else { return Err("not a venue order") };
                let mut seen = [false; 4];
                let mut contract = false;
                for leg in legs {
                    match leg.shown {
                        AcrossProof::Mosaic(order) => {
                            let tag = order.get(..2).and_then(|s| u8::from_str_radix(s, 16).ok()).ok_or("missing venue")?;
                            let slot = seen.get_mut(tag as usize).ok_or("unknown venue")?;
                            if order.len() > 2048 || std::mem::replace(slot, true) {
                                return Err("one fixed order per venue");
                            }
                        }
                        AcrossProof::Contract { .. } if !std::mem::replace(&mut contract, true) => {}
                        AcrossProof::OneTime(_) | AcrossProof::Signed { .. } => {}
                        _ => return Err("only signed payments beside a venue order or a contract's move"),
                    }
                }
                if contract != seen.contains(&true) { Ok(()) } else { Err("neither a venue order nor a contract's move, or both") }
            }
            Ok(k) if all(&k, |k| KINDS.contains(&k.kind.as_str()) && k.brain.is_none() && k.what.as_ref().is_none_or(|w| !w.0)) => Ok(()),
            Ok(k) => Err(NOT_HERE.iter().find(|(n, _)| *n == k.kind).map_or("not an action that this network takes from outside", |(_, why)| *why)),
            Err(_) => Err("not an action"),
        },
        "/improve" => match serde_json::from_slice::<Kind>(body) {
            Ok(k) if all(&k, |k| k.kind == "across_instances") => {
                use crate::wire::MempoolAction;
                let action = serde_json::from_slice::<MempoolAction>(body).map_err(|_| "invalid contract transaction")?;
                let tx = match &action {
                    MempoolAction::ChangeKey { then: Some(inner), .. } => inner.as_ref(),
                    _ => &action,
                };
                if crate::treasury::paired(tx) { Ok(()) } else { Err("expected a contract proof and its signed payment") }
            }
            Ok(k) if all(&k, |k| matches!(k.kind.as_str(), "bounty_improve" | "agile_create" | "agile_move" | "settle_child" | "settle_below")) => Ok(()),
            _ => Err("nothing here that has a certificate or a proof"),
        },
        _ => Err("no such thing here"),
    }
}

/// Whether another node may have what is sent to `path`, when the one that serves wallets has not. It has not what one node keeps for its sender (a reader's key), what tells the one that it is sent to more than an
/// action tells everybody (a quote's side and amount, an order's opening for a keeper), nor what the issuer or the faucet of one node does.
pub fn elsewhere(path: &str, body: &[u8]) -> bool {
    match path {
        "/submit" | "/improve" | "/improve/check" | "/verifier/check" | "/praod/prepare" | "/market" | "/programs/deploy" | "/programs/call" | "/evm/create" | "/evm/step" | DEPLOY | PORT | PROVE | "/renew" | "/payword-open" | "/payword-settle" | "/consolidate" | "/exit" | "/flow-settle" => true,
        "/swap" => !opened(body),
        _ => false,
    }
}

/// Whether a private order comes with its opening, or cannot be read.
/// Scans only the top-level `keeper_cap` / `keeperCap` fields without building a JSON DOM tree
/// over multi-hundred-KiB proof strings.
pub fn opened(body: &[u8]) -> bool {
    struct Opened(bool);
    impl<'de> Deserialize<'de> for Opened {
        fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            struct Visit;
            impl<'de> serde::de::Visitor<'de> for Visit {
                type Value = Opened;
                fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                    f.write_str("a swap request object")
                }
                fn visit_bool<E>(self, _: bool) -> Result<Self::Value, E> { Ok(Opened(false)) }
                fn visit_i64<E>(self, _: i64) -> Result<Self::Value, E> { Ok(Opened(false)) }
                fn visit_u64<E>(self, _: u64) -> Result<Self::Value, E> { Ok(Opened(false)) }
                fn visit_f64<E>(self, _: f64) -> Result<Self::Value, E> { Ok(Opened(false)) }
                fn visit_str<E>(self, _: &str) -> Result<Self::Value, E> { Ok(Opened(false)) }
                fn visit_unit<E>(self) -> Result<Self::Value, E> { Ok(Opened(false)) }
                fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
                    while seq.next_element::<serde::de::IgnoredAny>()?.is_some() {}
                    Ok(Opened(false))
                }
                fn visit_map<A: serde::de::MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
                    let (mut snake, mut camel) = (false, false);
                    while let Some(k) = map.next_key::<std::borrow::Cow<'de, str>>()? {
                        if k == "keeper_cap" {
                            snake |= map.next_value::<Option<serde::de::IgnoredAny>>()?.is_some();
                        } else if k == "keeperCap" {
                            camel |= map.next_value::<Option<serde::de::IgnoredAny>>()?.is_some();
                        } else {
                            let _ = map.next_value::<serde::de::IgnoredAny>()?;
                        }
                    }
                    Ok(Opened(snake || camel))
                }
            }
            d.deserialize_any(Visit)
        }
    }
    serde_json::from_slice::<Opened>(body).map_or(true, |o| o.0)
}

/// Whether the ledger takes this once, however many nodes have it ([`once`]).
pub fn runs_once(path: &str, body: &[u8]) -> bool {
    match path {
        launchpad::CREATE | launchpad::OPEN | launchpad::CLOSE | launchpad::TRADE | launchpad::RELEASE | launchpad::REDEEM => true,
        "/submit" => serde_json::from_slice(body).is_ok_and(|a| once(&a)),
        "/swap" => !opened(body),
        // They spend a note or an escrow, or move nothing.
        "/renew" | "/payword-open" | "/payword-settle" | "/consolidate" | "/exit" | "/flow-settle" | "/improve/check" | "/verifier/check" | "/praod/prepare" => true,
        // Its proof is for one count of the account, and a proof that is asked for twice is made twice and moves nothing.
        PORT | PROVE => true,
        _ => false,
    }
}

fn improves(path: &str) -> bool {
    path.starts_with("/improve") || path == "/verifier/check" || matches!(path, "/praod/prepare" | "/programs/deploy" | "/programs/call" | "/evm/create" | "/evm/step" | DEPLOY | DEPLOY_CHECK | PORT)
}

pub fn post_limit(path: &str) -> usize {
    if let Some(n) = crate::net::blind_names::limit(path) { return n; }
    match path {
        "/improve" | "/programs/deploy" | "/programs/call" | "/evm/create" | "/evm/step" | PORT => MOST_IMPROVEMENT,
        launchpad::PREPARE => 8192,
        launchpad::TRADE | launchpad::RELEASE | launchpad::REDEEM => 32 * 1024,
        DEPLOY | DEPLOY_CHECK => MOST_DEPLOYMENT,
        crate::net::swap::STATUS => crate::net::swap::LOOKUP_BYTES,
        _ if improves(path) => BODY_SHARE,
        p if crate::net::note_sync::public(p, true) => crate::names_desk::MOST_ASK,
        p if is_v2_ask(p) => crate::names_desk::MOST_ASK,
        "/names/v2/submit" => oblivious_naming::MAX_TX_BYTES,
        _ => MOST,
    }
}

/// Both public transports judge exactly the bytes they will dispatch.
pub fn checked_post(path: &str, body: &[u8], improving: &Arc<Semaphore>) -> Result<(What, Option<OwnedSemaphorePermit>), Reply> {
    let improves = improves(path);
    let what = match path {
        crate::net::swap::STATUS => {
            if crate::net::swap::lookup(body).is_none() {
                return Err(refuse(StatusCode::BAD_REQUEST, "expected a swap receipt"));
            }
            What::Look
        }
        "/quote" | "/markets/quote" => What::Look,
        // It costs the network nothing: the two networks of a swap are the demonstration's own.
        p if p.starts_with("/layers/swaps") => What::Look,
        p if crate::net::note_sync::public(p, true) => What::Query,
        p if is_v2_ask(p) => What::Query,
        launchpad::PREPARE => What::Query,
        crate::net::blind_names::EVAL | crate::net::blind_names::PROFILE => What::Query,
        crate::net::blind_names::TICKET => What::Ticket,
        PROVE => What::Prove,
        // An issuer for tests enrolls whoever asks, so that is what an address is let do a few times. A claim is a credential's, once a day from anywhere.
        "/credentials/enroll" => What::Faucet,
        "/solana" => What::Solana,
        p if p.starts_with("/pay/") => What::Solana,
        "/faucet" | "/faucet/stake" => What::Faucet,
        _ => What::Act,
    };
    // The sequencer works on one for seconds. Whoever still sends one keeps nobody from this.
    let seat = improves.then(|| improving.clone().try_acquire_owned()).transpose();
    let Ok(seat) = seat else {
        return Err(refuse(StatusCode::SERVICE_UNAVAILABLE, "others are sending improvements: try again in a minute"));
    };
    // What is not taken here uses up nobody's share.
    if let Err(why) = if matches!(what, What::Look | What::Solana | What::Prove | What::Query | What::Ticket) { Ok(()) } else { acts(path, body) } {
        return Err(refuse(StatusCode::BAD_REQUEST, why));
    }
    Ok((what, seat))
}

/// The node sees an egress address only. All wallets reaching it by that egress
/// share one address's allowance. Never take a wallet identifier from the request.
pub(crate) struct RelayLimits {
    known: Mutex<Known>,
    improving: Arc<Semaphore>,
}

impl Default for RelayLimits {
    fn default() -> Self {
        Self { known: Mutex::default(), improving: Arc::new(Semaphore::new(IMPROVEMENTS)) }
    }
}

pub(crate) struct Admitted<'a> {
    pub target: String,
    _body: Option<Body<'a>>,
    _seat: Option<OwnedSemaphorePermit>,
}

impl RelayLimits {
    pub(crate) fn admit(&self, egress: IpAddr, r: &crate::onion::OnionRequest) -> Result<Admitted<'_>, Reply> {
        let who = known_as(egress);
        let (path, q) = r.target.split_once('?').map_or((r.target.as_str(), None), |(p, q)| (p, Some(q)));
        let missing = || refuse(StatusCode::NOT_FOUND, "no such thing here");
        let mut admitted = Admitted { target: path.into(), _body: None, _seat: None };
        let what = if r.post {
            if !shows(path) && !takes(path) {
                return Err(missing());
            }
            let bytes = r.body.len();
            if bytes > post_limit(path) {
                return Err(refuse(StatusCode::PAYLOAD_TOO_LARGE, "a body that is too large"));
            }
            self.known.lock().unwrap_or_else(|e| e.into_inner()).open(who, bytes).map_err(busy)?;
            admitted._body = Some(Body { known: &self.known, who, bytes });
            let (what, seat) = checked_post(path, &r.body, &self.improving)?;
            admitted._seat = seat;
            what
        } else if !r.body.is_empty() {
            return Err(refuse(StatusCode::BAD_REQUEST, "a look has no body"));
        } else if path == "/ticket-keys" {
            // The node reads and bounds the three numbers and reconstructs the query.
            admitted.target = r.target.clone();
            What::Ticket
        } else if looks(path) {
            admitted.target = asked_for(path, q).ok_or_else(|| refuse(StatusCode::BAD_REQUEST, "invalid query"))?;
            if path == TICKET { What::Ticket } else { What::Look }
        } else {
            return Err(missing());
        };
        self.known.lock().unwrap_or_else(|e| e.into_inner()).admit(&Limits::default(), who, what, Instant::now()).map_err(busy)?;
        Ok(admitted)
    }
}

// --- Limits ---

/// So many in a time, refilled evenly.
#[derive(Clone, Copy)]
struct Bucket {
    left: f64,
    at: Instant,
}

impl Bucket {
    /// Whether there is one to take at `now`.
    fn has(&mut self, most: u32, span: Duration, now: Instant) -> bool {
        let gained = now.duration_since(self.at).as_secs_f64() / span.as_secs_f64() * f64::from(most);
        (self.left, self.at) = ((self.left + gained).min(f64::from(most)), now);
        self.left >= 1.0
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum What {
    Look,
    Solana,
    SolanaDay,
    Act,
    Faucet,
    /// The proof of a turn of a wallet's port.
    Prove,
    Query,
    Proof,
    Peer,
    Ticket,
}

const SPAN: fn(What) -> Duration = |w| match w {
    What::Look | What::Peer => Duration::from_secs(10),
    What::Solana => Duration::from_secs(10),
    What::Act | What::Prove | What::Query | What::Proof | What::Ticket => Duration::from_secs(600),
    What::Faucet | What::SolanaDay => Duration::from_secs(86_400),
};

/// Whether the faucet's answer `b` says that nobody heard who asked, or that there is no faucet: then nothing was paid.
pub fn nobody_paid(b: &[u8]) -> bool {
    error_of(b).is_some_and(|e| e.starts_with(NOBODY) || e == NO_FAUCET)
}

#[derive(Default)]
pub struct Known {
    /// By the address, or with `true` by the network that it is in ([`network_of`]).
    each: HashMap<(IpAddr, bool, What), Bucket>,
    all: Option<Bucket>,
    all_keys: Option<Bucket>,
    all_queries: Option<Bucket>,
    all_tickets: Option<Bucket>,
    /// Of each address, for events, or with `true` for a prover's job.
    pub sockets: HashMap<(IpAddr, bool), usize>,
    /// Bodies that are being sent, by address and by network as in `each`, and the bytes set aside for all of them.
    bodies: HashMap<(IpAddr, bool), (usize, usize)>,
    bytes: usize,
}

/// When the last share of a bucket of kind `w` is back, so that nothing is lost by forgetting it.
fn spent_until(w: What, b: &Bucket) -> Instant {
    b.at + SPAN(w)
}

impl Known {
    pub fn admit(&mut self, l: &Limits, who: IpAddr, what: What, now: Instant) -> Result<(), &'static str> {
        if self.each.len() >= MOST_KNOWN {
            self.each.retain(|(_, _, w), b| now.duration_since(b.at) < SPAN(*w));
            // Whoever comes is counted. Those go whose shares are soonest whole again, many at once, so that this is done once in many requests.
            if self.each.len() >= MOST_KNOWN {
                let mut ends: Vec<Instant> = self.each.iter().map(|((_, _, w), b)| spent_until(*w, b)).collect();
                let last = *ends.select_nth_unstable(MOST_KNOWN / 8).1;
                self.each.retain(|(_, _, w), b| spent_until(*w, b) > last);
            }
        }
        let (most, no) = match what {
            What::Look => (l.looks, "you ask too often: wait some seconds"),
            What::Solana => (l.solana, "you ask Solana too often: wait some seconds"),
            What::SolanaDay => (l.solana_day, "you have asked Solana all that one address may in a day here"),
            What::Act => (l.actions, "too many actions from your address: wait some minutes"),
            What::Ticket => (l.actions, "too many tickets for your address: wait some minutes"),
            What::Peer => (l.peers, "too many messages from your address: wait some seconds"),
            What::Proof => (l.proofs, "too many proofs from your address: wait some minutes"),
            What::Query => (l.queries, "too many look-ups from your address: wait some minutes"),
            What::Prove => (l.keys, "too many proofs of a wallet's turns asked from your address: wait some minutes"),
            What::Faucet => (l.faucet, "too many requests to the faucet from your address: come back tomorrow"),
        };
        let mut all = match what {
            What::Look | What::Solana | What::SolanaDay | What::Proof | What::Peer => None,
            What::Prove => Some((&mut self.all_keys, l.all_keys)),
            What::Query => Some((&mut self.all_queries, l.all_queries)),
            What::Ticket => Some((&mut self.all_tickets, l.all_actions)),
            What::Act | What::Faucet => Some((&mut self.all, l.all_actions)),
        };
        let network = network_of(who).filter(|_| all.is_some()).map(|n| ((n, true, what), most.saturating_mul(NETWORK), "too many from the network that your address is in: wait some minutes"));
        let day = (what == What::Solana).then_some(((who, false, What::SolanaDay), l.solana_day, "you have asked Solana all that one address may in a day here"));
        let days = network_of(who).filter(|_| day.is_some()).map(|n| ((n, true, What::SolanaDay), l.solana_day.saturating_mul(NETWORK), "the network that your address is in has asked Solana all that it may in a day here"));
        let of = [Some(((who, false, what), most, no)), network, day, days];
        // Nothing is taken anywhere unless there is one everywhere.
        for (key, most, no) in of.iter().flatten() {
            if !self.each.entry(*key).or_insert(Bucket { left: f64::from(*most), at: now }).has(*most, SPAN(key.2), now) {
                return Err(no);
            }
        }
        if let Some((all, most)) = &mut all {
            let b = all.get_or_insert(Bucket { left: f64::from(*most), at: now });
            if !b.has(*most, Duration::from_secs(60), now) {
                return Err("the network is busy: try again in a minute");
            }
            b.left -= 1.0;
        }
        for (key, ..) in of.iter().flatten() {
            self.each.get_mut(key).expect("looked at above").left -= 1.0;
        }
        Ok(())
    }

    /// Nobody was there who could pay `who`: that was none of the day's payments. An answer that was lost is one, for it may have been paid. The minute's share of everybody stays taken.
    pub fn unpaid(&mut self, who: IpAddr) {
        for key in [Some((who, false, What::Faucet)), network_of(who).map(|n| (n, true, What::Faucet))].into_iter().flatten() {
            if let Some(b) = self.each.get_mut(&key) {
                b.left += 1.0;
            }
        }
    }
}

impl Known {
    /// Set `bytes` aside for a body that `who` is about to send.
    fn open(&mut self, who: IpAddr, bytes: usize) -> Result<(), &'static str> {
        let of = [Some(((who, false), 1)), network_of(who).map(|n| ((n, true), NETWORK as usize))];
        let full = |(k, times): &((IpAddr, bool), usize)| self.bodies.get(k).is_some_and(|(n, b)| n + 1 > times * BODIES || b + bytes > times * BODY_SHARE);
        if of.iter().flatten().any(full) {
            return Err("you are sending too much at once: wait until some of it is here");
        }
        if self.bytes + bytes > BYTES {
            return Err("too much is being sent here: try again in a minute");
        }
        self.bytes += bytes;
        for (k, _) in of.iter().flatten() {
            let all = self.bodies.entry(*k).or_default();
            *all = (all.0 + 1, all.1 + bytes);
        }
        Ok(())
    }

    fn shut(&mut self, who: IpAddr, bytes: usize) {
        self.bytes -= bytes;
        for k in [Some((who, false)), network_of(who).map(|n| (n, true))].into_iter().flatten() {
            if let Some(all) = self.bodies.get_mut(&k) {
                *all = (all.0 - 1, all.1 - bytes);
                if all.0 == 0 {
                    self.bodies.remove(&k);
                }
            }
        }
    }
}

/// The room of one body, for as long as it is here.
pub struct Body<'a> {
    known: &'a Mutex<Known>,
    who: IpAddr,
    bytes: usize,
}

impl<'a> Body<'a> {
    pub fn reserve(known: &'a Mutex<Known>, who: IpAddr, bytes: usize) -> Result<Self, &'static str> {
        known.lock().unwrap_or_else(|e| e.into_inner()).open(who, bytes)?;
        Ok(Body { known, who, bytes })
    }
}

impl Drop for Body<'_> {
    fn drop(&mut self) {
        self.known.lock().unwrap_or_else(|e| e.into_inner()).shut(self.who, self.bytes);
    }
}

/// Whose limits an address has: of IPv6 a customer has at least a /64.
pub fn known_as(ip: IpAddr) -> IpAddr {
    match ip.to_canonical() {
        IpAddr::V6(a) => IpAddr::V6(Ipv6Addr::from_bits(a.to_bits() >> 64 << 64)),
        v4 => v4,
    }
}

/// How many addresses' actions, payments and private look-ups the addresses of one /48 have together.
const NETWORK: u32 = 4;

/// The /48 that an address of IPv6 is in.
fn network_of(ip: IpAddr) -> Option<IpAddr> {
    match ip {
        IpAddr::V6(a) => Some(IpAddr::V6(Ipv6Addr::from_bits(a.to_bits() >> 80 << 80))),
        IpAddr::V4(_) => None,
    }
}

/// The connections of each address, of those that have a number of them.
#[derive(Clone)]
pub(crate) struct Connected<K = IpAddr>(Arc<Mutex<HashMap<K, usize>>>);

impl<K> Default for Connected<K> {
    fn default() -> Self {
        Self(Arc::default())
    }
}

pub(crate) struct Connection<K: Eq + std::hash::Hash = IpAddr>(Connected<K>, K);

impl<K: Copy + Eq + std::hash::Hash> Connected<K> {
    /// One more of `who`, unless it has `most`.
    pub(crate) fn one(&self, who: K, most: usize) -> Option<Connection<K>> {
        let mut k = self.0.lock().unwrap_or_else(|e| e.into_inner());
        let n = k.entry(who).or_default();
        (*n < most).then(|| {
            *n += 1;
            Connection(self.clone(), who)
        })
    }
}

impl<K: Eq + std::hash::Hash> Drop for Connection<K> {
    fn drop(&mut self) {
        let mut k = self.0.0.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(n) = k.get_mut(&self.1) {
            *n -= 1;
            if *n == 0 {
                k.remove(&self.1);
            }
        }
    }
}

/// Serve HTTP/1.1 on `listener` with `answer`, at most `most` connections at once, and of one address no more than `each` says; one over that is closed unanswered.
pub async fn listen_to_each<F>(listener: TcpListener, most: usize, each: impl Fn(IpAddr) -> usize, answer: impl Fn(IpAddr, Request<Incoming>) -> F + Clone + Send + Sync + 'static)
where
    F: Future<Output = Reply> + Send + 'static,
{
    let (room, connected) = (Arc::new(Semaphore::new(most)), Connected::default());
    loop {
        let permit: OwnedSemaphorePermit = room.clone().acquire_owned().await.expect("the semaphore stays open");
        let Ok((conn, from)) = listener.accept().await else {
            tokio::time::sleep(Duration::from_millis(20)).await;
            continue;
        };
        let who = known_as(from.ip());
        let Some(one) = connected.one(who, each(who)) else { continue };
        let (answer, from): (_, SocketAddr) = (answer.clone(), from);
        tokio::spawn(async move {
            let _held = (permit, one);
            let _ = conn.set_nodelay(true);
            let service = service_fn(move |req| {
                let reply = answer(from.ip(), req);
                async move { Ok::<_, Infallible>(reply.await) }
            });
            let mut http = hyper::server::conn::http1::Builder::new();
            http.timer(TokioTimer::new()).header_read_timeout(Duration::from_secs(10));
            // An error is the other side's.
            let _ = http.serve_connection(TokioIo::new(conn), service).with_upgrades().await;
        });
    }
}

/// The same for a process that only ours connect to.
pub async fn listen<F>(listener: TcpListener, most: usize, answer: impl Fn(IpAddr, Request<Incoming>) -> F + Clone + Send + Sync + 'static)
where
    F: Future<Output = Reply> + Send + 'static,
{
    listen_to_each(listener, most, |_| usize::MAX, answer).await;
}

/// Too much is asked for now, and may be asked again.
pub fn busy(why: &str) -> Reply {
    let mut r = refuse(StatusCode::TOO_MANY_REQUESTS, why);
    r.headers_mut().insert(header::RETRY_AFTER, HeaderValue::from_static("10"));
    r
}

#[cfg(test)]
include!("../../solana-squared-web/src/server.rs");

#[cfg(test)]
mod tests {
    use super::*;

    use crate::onion::OnionRequest;

    #[test]
    fn swap_receipts_are_small_read_only_posts_on_both_transports() {
        let p = crate::net::swap::STATUS;
        let limits = RelayLimits::default();
        let who = "127.0.0.1".parse().unwrap();
        assert!(takes(p) && !looks(p) && !looks("/swap/status/1"));
        let q = |body| OnionRequest { post: true, target: p.into(), body };
        let id = "ab".repeat(32);
        let valid = format!(r#"{{"receipt":"{id}"}}"#).into_bytes();
        assert!(matches!(checked_post(p, &valid, &limits.improving), Ok((What::Look, None))));
        assert!(limits.admit(who, &q(valid)).is_ok());
        for invalid in [vec![0; 129], b"{}".to_vec(), format!(r#"{{"receipt":"{id}","keeperCap":"secret"}}"#).into_bytes()] {
            assert!(limits.admit(who, &q(invalid)).is_err());
        }
        assert!(!elsewhere("/swap", br#"{"keeperCap":"secret","keeperCap":null}"#));
    }

    #[test]
    fn program_routes_only_forward_exact_receipt_queries() {
        let address = "cd".repeat(32);
        let path = format!("/programs/{address}");
        let query = format!("tx={}", "ef".repeat(32));
        assert!(looks(&path));
        assert!(!looks(&format!("{path}/")));
        assert_eq!(asked_for(&path, Some(&query)), Some(format!("{path}?{query}")));
        assert!(asked_for(&path, Some(&format!("{query}&x=1"))).is_none());
        for route in ["/programs/deploy", "/programs/call", "/evm/create", "/evm/step"] {
            assert!(takes(route) && improves(route));
            assert_eq!(post_limit(route), crate::net::MAX_BODY);
        }
    }

    #[test]
    fn exit_file_route_is_read_only_and_config_accepts_follower() {
        assert!(looks("/exit.ssq") && !takes("/exit.ssq") && !shows("/exit.ssq"));
        for bad in ["/exit.ssq/", "/exit.ssq/extra", "/node/exit.ssq"] {
            assert!(!looks(bad) && !takes(bad), "{bad}");
        }
        let plain: FrontConfig = toml::from_str(r#"
bind_addr = "127.0.0.1:47931"
web_root = "/tmp/web"
node = "http://127.0.0.1:8080"
"#).unwrap();
        assert_eq!(plain.follower, None);
        let with_follower: FrontConfig = toml::from_str(r#"
bind_addr = "127.0.0.1:47931"
web_root = "/tmp/web"
node = "http://127.0.0.1:8080"
follower = "http://127.0.0.1:18993"

[[also]]
at = "/play"
node = "http://127.0.0.1:8081"
follower = "http://127.0.0.1:18994"
"#).unwrap();
        assert_eq!(with_follower.follower.as_deref(), Some("http://127.0.0.1:18993"));
        assert_eq!(with_follower.also[0].follower.as_deref(), Some("http://127.0.0.1:18994"));
    }

    #[test]
    fn relay_shares_by_egress_and_holds_improvement_permits() {
        let limits = RelayLimits::default();
        let a = "192.0.2.1".parse().unwrap();
        let b = "192.0.2.2".parse().unwrap();
        let request = |path: &str| OnionRequest { target: path.into(), post: true, body: vec![] };
        let mut held: Vec<_> = (0..IMPROVEMENTS).map(|_| limits.admit(a, &request("/improve/check")).unwrap()).collect();
        assert_eq!(limits.admit(b, &request("/verifier/check")).err().unwrap().status(), StatusCode::SERVICE_UNAVAILABLE);
        held.pop();
        assert!(limits.admit(b, &request("/verifier/check")).is_ok());
        drop(held);
        for _ in 0..Limits::default().faucet {
            assert!(limits.admit(a, &request("/faucet")).is_ok());
        }
        assert_eq!(limits.admit("::ffff:192.0.2.1".parse().unwrap(), &request("/credentials/enroll")).err().unwrap().status(), StatusCode::TOO_MANY_REQUESTS);
        assert!(limits.admit(b, &request("/faucet")).is_ok());
        assert!(limits.known.lock().unwrap().bodies.is_empty());
        // Bound Studio Bloom mints carry both given_hex (~1.05 MB) and word_proof_hex (~0.95 MB, up to ~2.4 MB at Standard128).
        let bound_mint = OnionRequest {
            body: format!(r#"{{"kind":"piece","given_hex":"{}","word_proof_hex":"{}"}}"#, "0".repeat(1_200_000), "0".repeat(1_000_000)).into_bytes(),
            ..request("/submit")
        };
        assert!(bound_mint.body.len() > (2 << 20) && bound_mint.body.len() < MOST);
        assert!(limits.admit(a, &bound_mint).is_ok());
        let big = OnionRequest { body: vec![0; MOST + 1], ..request("/swap") };
        assert_eq!(limits.admit(a, &big).err().unwrap().status(), StatusCode::PAYLOAD_TOO_LARGE);
    }

    #[test]
    fn what_the_wallet_asks_is_let_through() {
        let node = std::fs::read_to_string(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dreggference/web/wallet-ext/src/node.ts")).unwrap();
        let desk = node.lines().find(|l| l.trim_start().starts_with("desk<")).expect("the wallet's desk calls");
        let sent: Vec<&str> = desk.split('"').skip(1).step_by(2).filter(|p| p.starts_with('/')).collect();
        assert!(sent.len() >= 5 && sent.contains(&"/swap"), "{sent:?}");
        for p in &sent {
            assert!(takes(p) && acts(p, b"{}").is_ok(), "the wallet sends {p}, which the front does not pass on");
        }
        // The first word of each other call. One that ends with a slash is of a page of its own, whose rules are tested where they are.
        let asked: Vec<&str> = node.split("#ask").skip(1).filter_map(|c| c.split_once("(\"/").map(|(before, rest)| (before, rest.split(['"', '?']).next().unwrap()))).filter(|(before, _)| !before.contains('(')).map(|(_, p)| p).collect();
        assert!(asked.len() > 15, "{asked:?}");
        for p in asked.iter().filter(|p| !p.ends_with('/')) {
            let p = format!("/{p}");
            assert!(looks(&p) || takes(&p), "the wallet asks {p}, which the front does not pass on");
        }
    }

    /// The columns of docs/guide/http-api.md that say what is let through, against what is.
    #[test]
    fn guide_says_what_strangers_may_ask() {
        let page = std::fs::read_to_string(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../docs/guide/http-api.md")).unwrap();
        let (mut asked, mut wrong) = (0, vec![]);
        for row in page.lines().filter(|l| l.starts_with("| `")) {
            let cells: Vec<&str> = row.split(" | ").map(|c| c.trim_matches(|c| "| ".contains(c))).collect();
            let (&names, Some(&front)) = (&cells[0], cells.get(1)) else { continue };
            let said: Vec<&str> = names.split('`').skip(1).step_by(2).collect();
            if !["yes", "no"].contains(&front) || (said.iter().all(|s| !s.contains('/'))) {
                continue;
            }
            // `GET`, `POST /x` is a row of both; the names after the first have its method.
            let (get, post) = (names.contains("GET"), names.contains("POST"));
            for path in said.iter().filter_map(|s| s.find('/').map(|i| &s[i..])) {
                let steps = ["down", "count", "touch", "vanish", "home"];
                for step in steps {
                    let path = path.split('?').next().unwrap().replace("<step>", step).replace("<id>", "0123456789abcdef").replace("<64 hex>", &"ab".repeat(32)).replace("<100 hex>", &"ab".repeat(50));
                    let path = path.replace("<number>/<", "1/<").replace("<number>", "1").replace("<n>", "1").replace("<entry>", "1").replace("<from>", "1").replace("<text>", "1").replace("<account>", &solana_address::Address::new_from_array([7; 32]).to_string()).replace("<lamports>", "1");
                    asked += 1;
                    if front == "yes" && path != "/ws" && ((get && !looks(&path)) || (post && !takes(&path) && !shows(&path))) {
                        wrong.push(format!("does not pass {path}: {row}"));
                    }
                    if front == "no" && (looks(&path) || takes(&path) || shows(&path)) {
                        wrong.push(format!("passes {path}: {row}"));
                    }
                }
            }
        }
        assert!(asked > 60, "{asked} paths found");
        for kind in KINDS.iter().filter(|k| !page.contains(&format!("`{k}`"))) {
            wrong.push(format!("the page has no action {kind}"));
        }
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    }

    /// Serde names every kind there is when it is given one that is not.
    #[test]
    fn every_kind_of_action_is_let_in_or_kept_out_by_name() {
        let told = serde_json::from_str::<crate::wire::MempoolAction>(r#"{"kind":"none of them"}"#).unwrap_err().to_string();
        let mut there: Vec<&str> = told.split_once("expected one of").expect("the kinds").1.split('`').skip(1).step_by(2).collect();
        let mut named: Vec<&str> = KINDS.into_iter().chain(NOT_HERE.iter().map(|(n, _)| *n)).collect();
        there.sort_unstable();
        named.sort_unstable();
        assert_eq!(there, named);
    }

    #[test]
    fn streaming_front_filters_match_value_semantics() {
        let big = "ab".repeat(512 << 10);
        assert!(!opened(format!(r#"{{"spend":"{big}","flow_admit":"{big}"}}"#).as_bytes()));
        assert!(!opened(br#"{"keeper_cap":null,"keeperCap":null}"#));
        assert!(opened(format!(r#"{{"spend":"{big}","keeper_cap":"deadbeef"}}"#).as_bytes()));
        assert!(opened(format!(r#"{{"spend":"{big}","keeperCap":"deadbeef"}}"#).as_bytes()));
        assert!(opened(br#"{"keeper_cap":null,"keeperCap":"01"}"#));
        assert!(opened(br#"not json"#));
        assert!(!opened(br#"123"#));

        assert!(acts("/submit", format!(r#"{{"kind":"agent_move","what":{{"move":"crank","shown_hex":"{big}"}}}}"#).as_bytes()).is_ok());
        assert!(acts("/submit", br#"{"kind":"agent_move","what":{"move":"adopt","brain":null}}"#).is_ok());
        assert!(acts("/submit", br#"{"kind":"agent_move","what":123}"#).is_ok());
        assert!(acts("/submit", br#"{"kind":"agent_move","what":{"move":"adopt","brain":{"slbc_hex":"00"}}}"#).is_err());
        assert!(acts("/submit", br#"{"kind":"agent_create","brain":{"slbc_hex":"00"}}"#).is_err());
    }

    #[test]
    fn the_public_treasury_uses_the_small_open_and_bounded_proof_routes() {
        use crate::wire::{AcrossLeg, AcrossProof, MempoolAction};
        let owner = hex::encode([1; 32]);
        let open = serde_json::json!({"kind":"treasury_open", "owner":owner, "unit":1, "share":5,
            "rows":4, "number":1, "reward":2, "flexible":false});
        let open = serde_json::to_vec(&open).unwrap();
        assert!(acts("/submit", &open).is_ok() && acts("/improve", &open).is_err());
        assert_eq!((post_limit("/submit"), post_limit("/improve")), (4 << 20, 16 << 20));
        let leg = |id, n, shown| AcrossLeg { account: [id; 4], commitment: [2; 4], lamports: n, asset: 0, amount: 0, shown };
        let paid = leg(1, 1, AcrossProof::OneTime("00".into()));
        let with = |p| MempoolAction::AcrossInstances { salt: [0; 4], legs: vec![paid.clone(), leg(2, -1, p)], fee: 0 };
        let payment = with(AcrossProof::Contract { opening_hex: "01".into(), proof_hex: "02".into() });
        let wrapped = |a| MempoolAction::ChangeKey { account: [1; 4], next: [3; 4], auth_hex: "00".into(), then: Some(Box::new(a)) };
        let takes = |a| acts("/improve", &serde_json::to_vec(&a).unwrap()).is_ok();
        assert!(takes(payment.clone()) && takes(wrapped(payment.clone())));
        assert!(!takes(wrapped(wrapped(payment))));
        let raw = with(AcrossProof::Proven("00".into()));
        assert!(!takes(raw.clone()) && !takes(wrapped(raw)));
    }

    #[test]
    fn mosaic_venues_allow_only_the_fixed_orders_and_payments() {
        use crate::wire::{AcrossLeg, AcrossProof, MempoolAction};
        let accepts = |shown: Vec<AcrossProof>| {
            let legs = shown.into_iter().map(|shown| AcrossLeg {
                account: [1; 4], commitment: [2; 4], lamports: 0, asset: 0, amount: 0, shown,
            }).collect();
            let body = serde_json::to_vec(&MempoolAction::AcrossInstances { salt: [0; 4], legs, fee: 0 }).unwrap();
            acts("/submit", &body).is_ok()
        };
        let order = AcrossProof::Mosaic("01".into());
        let pay = AcrossProof::OneTime("00".into());
        assert!(accepts(vec![order.clone(), pay.clone()]));
        assert!(!accepts(vec![pay.clone()]));
        assert!(!accepts(vec![order.clone(), order.clone()]));
        assert!(!accepts(vec![order.clone(), AcrossProof::Book("00".into())]));
        let contract = AcrossProof::Contract { opening_hex: "00".into(), proof_hex: "00".into() };
        assert!(accepts(vec![contract.clone(), pay]));
        assert!(!accepts(vec![contract.clone(), contract.clone()]));
        assert!(!accepts(vec![order, contract]));
        assert!(!accepts(vec![AcrossProof::Mosaic("04".into())]));
    }

    #[test]
    fn strangers_get_what_is_named_and_nothing_else() {
        let k = "ab".repeat(32);
        let submit = "/names/v2/submit";
        assert!(looks("/names/v2") && !takes("/names/v2"));
        assert!(looks("/names/v2/snapshot") && !takes("/names/v2/snapshot"));
        let v2_ask = format!("/names/v2/ask/{k}");
        assert!(takes(&v2_ask) && !looks(&v2_ask) && post_limit(&v2_ask) == crate::names_desk::MOST_ASK);
        assert!(looks("/names/v2/params") && takes("/names/v2/blind-eval") && takes("/names/v2/ticket"));
        assert!(!takes("/names/v2/toprf/anything") && !takes("/names/v2/release"));
        assert!(takes(submit) && !looks(submit));
        assert_eq!(post_limit(submit), oblivious_naming::MAX_TX_BYTES);
        assert!(acts(submit, br#"{"op":"register","record":"aa","signature":"bb","attestation":"cc"}"#).is_ok());
        assert!(acts(submit, br#"{"op":"register","record":"aa","signature":"bb","extra":true}"#).is_err());
        assert!(acts(submit, br#"{"op":"configure"}"#).is_err());
        for p in ["/names/v2/", "/names/v2/submit/", "/names/v2/toprf", "/names/v2/release/00",
                  "/names/v2/blame/00", "/names/v2/approval/00", "/names/v2/escrow/00",
                  "/names/v2/ask", "/names/v2/ask/", "/names/v2/ask/zz",
                  &format!("/names/v2/ask/{k}/opening"), &format!("/names/v2/ask/{k}/register")] {
            assert!(!looks(p) && !takes(p), "{p}");
        }
        for p in ["/network", "/manifest", "/state", "/bounties", "/pool/buckets", "/status", "/next", "/faucet", "/names", "/studio", "/studio/whole", &format!("/studio/proof/{}", "ab".repeat(50)), "/child/0", "/layers", "/layers/trips/0123456789abcdef", "/light/batch/0", &format!("/light/account/{k}")] {
            assert!(looks(p), "{p}");
        }
        for p in ["/bounties/", "/bounties/fund", "/child/", "/child/00", "/layers/", "/layers/trips/", "/layers/trips/zz", "/peer", "/rpc", "/names/", "/names/key", "/names/ask", "/names/whole", "/names/letters/0", "/studio/", "/studio/proof/", "/studio/proof/../names", "/metrics", "/ready", "/v1/prover/lease", "/ticket-keys", "/", "", "/network/", "//network", "/light/batch/", "/light/batch/-1", "/light/batch/1/../2", "/light/account/zz", &format!("/light/account/{k}/x")] {
            assert!(!looks(p), "{p}");
        }
        let batch = "/light/batch/12";
        assert_eq!(asked_for(batch, Some("package=1")).as_deref(), Some("/light/batch/12?package=1"));
        for q in [None, Some("package=0"), Some("package=1&owner=x"), Some("package=1&package=1")] {
            assert_eq!(asked_for(batch, q).as_deref(), Some(batch));
        }
        let windows = "/forced-windows";
        assert!(looks(windows) && !takes(windows) && !looks("/forced-windows/"));
        assert_eq!(asked_for(windows, None).as_deref(), Some(windows));
        assert_eq!(asked_for(windows, Some("window=07")).as_deref(), Some("/forced-windows?window=7"));
        for q in ["", "window=-1", "window=18446744073709551616", "window=1&window=2", "window=4&owner=x", "epoch=4"] {
            assert!(asked_for(windows, Some(q)).is_none(), "{q:?}");
        }
        assert!(looks("/messages/0") && !looks("/messages/<entry>") && !looks("/messages/1/extra"));
        // Two epochs, and nothing a wallet could say of itself.
        assert_eq!(asked_for("/pool/buckets", Some("from=3&to=+9")).as_deref(), Some("/pool/buckets?from=3&to=9"));
        for q in [None, Some(""), Some("from=3"), Some("to=9&from=3"), Some("from=3&to=9&nullifier=00"), Some("from=3&to=-1")] {
            assert!(asked_for("/pool/buckets", q).is_none(), "{q:?}");
        }
        assert_eq!(asked_for("/state", Some("leaves=3&spent=4&records=5")).as_deref(), Some("/state?leaves=3&spent=4&records=5"));
        for q in [None, Some("from=3"), Some("leaves=3&spent=4"), Some("leaves=3&spent=4&records=5&mine=6")] {
            assert_eq!(asked_for("/state", q).as_deref(), Some("/state"));
        }
        assert_eq!(asked_for("/next", Some("leaves=3&spent=4&records=5")).as_deref(), Some("/next"));
        // A ticket is asked for under a key and nothing else, and no two who ask are answered with one.
        let key = "5a".repeat(32);
        assert_eq!(asked_for(TICKET, Some(&format!("owner={key}"))), Some(format!("{TICKET}?owner={key}")));
        for q in [None, Some(""), Some("owner="), Some("owner=5a"), Some(&format!("owner={key}&x=1")[..]), Some(&format!("owner={}", "zz".repeat(32))[..]), Some(&format!("x=1&owner={key}")[..])] {
            assert!(asked_for(TICKET, q).is_none(), "{q:?}");
        }
        for p in ["/explore", "/explore/vault", "/explore/moves", "/explore/moves/12", "/explore/batches/9", "/explore/batch/0", &format!("/explore/account/{k}"), "/explore/find/39nDt8LX"] {
            assert!(looks(p), "{p}");
        }
        for p in ["/explorer", "/explore/", "/explore/batch/", "/explore/batch/x", "/explore/account/zz", "/explore/find/", "/explore/find/a/b", "/explore/find/..", &format!("/explore/find/{}", "a".repeat(101))] {
            assert!(!looks(p), "{p}");
        }
        // A prover's two requests, each by its own method, and nothing beside them.
        assert!(proves(&Method::GET, "/v1/prover/lease") && proves(&Method::POST, "/v1/prover/submit"));
        for (m, p) in [(Method::POST, "/v1/prover/lease"), (Method::GET, "/v1/prover/submit"), (Method::GET, "/v1/prover/"), (Method::POST, "/peer")] {
            assert!(!proves(&m, p) && !looks(p) && !takes(p), "{p}");
        }
        // A member's messages go to one of two nodes.
        let of = |m: Method, p: &str| peered(&m, p, "sequencer", "light");
        assert_eq!([of(Method::POST, "/peer"), of(Method::POST, "/peer/light-client"), of(Method::GET, "/peer"), of(Method::POST, "/peer/"), of(Method::POST, "/peer/committee-0")], [Some("sequencer"), Some("light"), None, None, None]);
        for p in ["/peer", "/peer/light-client"] {
            assert!(!looks(p) && !takes(p), "{p}");
        }
        assert!(looks(DEPLOYED) && looks(&format!("{DEPLOYED}/{k}")) && !looks(DEPLOY) && !looks(DEPLOY_CHECK) && takes(DEPLOY) && takes(DEPLOY_CHECK));
        assert!(acts(DEPLOY, br#"{"kind":"deploy_program"}"#).is_ok() && acts(DEPLOY, br#"{"kind":"message"}"#).is_err() && acts("/submit", br#"{"kind":"deploy_program"}"#).is_err());
        assert!(looks("/markets") && !looks("/markets/quote") && acts("/market", b"{}").is_ok());
        assert!(acts("/submit", br#"{"kind":"transfer_or_exit","lamports":1}"#).is_ok() && acts("/submit", br#"{"kind":"shield","notes":[]}"#).is_ok() && acts("/submit", br#"{"kind":"name","tx_hex":""}"#).is_ok() && acts("/submit", br#"{"kind":"piece","given_hex":""}"#).is_ok());
        for p in ["/credentials", "/credentials/tree"] {
            assert!(looks(p) && acts(p, b"{}").is_err(), "{p}");
        }
        for p in ["/credentials/enroll", "/credentials/claim", "/credentials/vote"] {
            assert!(!looks(p) && acts(p, b"{}").is_ok(), "{p}");
        }
        // The faucet's own question, and what is not there.
        for p in ["/credentials/check", "/credentials/", "/credentials/tree/0", "/credentials/sets", "/credentials/journal"] {
            assert!(!looks(p) && acts(p, b"{}").is_err(), "{p}");
        }
        // What the rules name has a way through, and what they do not has none.
        for p in ["/submit", "/swap", "/swap/keeper", "/flow-settle", "/renew", "/payword-open", "/payword-settle", "/exit", "/faucet", "/improve", "/improve/check", "/quote", "/solana"] {
            assert!(takes(p), "{p}");
        }
        for p in ["/rpc", "/peer", "/v1/prover/submit", "/improve/", "/watchtower/preconf", "/pool/buckets"] {
            assert!(!takes(p), "{p}");
        }
        assert!(["/layers/trips", "/layers/swaps", "/layers/trips/0123456789abcdef/vanish", "/layers/swaps/0123456789abcdef/next"].iter().all(|p| acts(p, b"").is_ok()));
        // A certificate has a way of its own, and nothing else does.
        assert!(acts("/improve", br#"{"kind":"bounty_improve"}"#).is_ok() && acts("/improve/check", b"{}").is_ok());
        // Anybody may bring an account home out of a child, by a batch with its proof.
        assert!(acts("/improve", br#"{"kind":"settle_child"}"#).is_ok() && acts("/submit", br#"{"kind":"settle_child"}"#).is_err());
        assert!(acts("/improve", br#"{"kind":"agile_create"}"#).is_ok() && acts("/verifier/check", b"{}").is_ok() && acts("/submit", br#"{"kind":"agile_create"}"#).is_err());
        assert!(acts("/submit", br#"{"kind":"tokens_out","amount":1}"#).is_ok() && acts("/submit", br#"{"kind":"change_key","then":{"kind":"tokens_out"}}"#).is_ok());
        assert!(acts("/submit", br#"{"kind":"bridge_mint"}"#).is_err() && acts("/submit", br#"{"kind":"shielded_tokens_out"}"#).is_err());
        assert!(acts("/improve", br#"{"kind":"transfer_or_exit"}"#).is_err() && acts("/submit", br#"{"kind":"bounty_improve"}"#).is_err());
        // A change of key brings what it brings, and no more than that may go by itself.
        assert!(acts("/submit", br#"{"kind":"change_key"}"#).is_ok() && acts("/submit", br#"{"kind":"change_key","then":{"kind":"transfer_or_exit"}}"#).is_ok());
        assert!(acts("/submit", br#"{"kind":"change_key","then":{"kind":"settle_child"}}"#).is_err() && acts("/submit", br#"{"kind":"change_key","then":{"kind":"agent_create","brain":{}}}"#).is_err());
        assert!(acts("/improve", br#"{"kind":"change_key","then":{"kind":"bounty_improve"}}"#).is_ok() && acts("/improve", br#"{"kind":"change_key"}"#).is_err());
        assert!(acts("/submit", br#"{"kind":"name","then":{"kind":"name"}}"#).is_err());
        assert!(looks(&format!("/agents/brain/{}", "ab".repeat(50))) && !looks("/agents/brain/ab") && !looks("/agents/brain"));
        assert!(acts("/submit", br#"{"kind":"agent_move","what":{"move":"adopt","mind_hex":"00"}}"#).is_ok());
        assert!(acts("/submit", br#"{"kind":"agent_move","what":{"move":"adopt","mind_hex":"00","brain":{"slbc_hex":""}}}"#).is_err());
        assert!(looks("/agents") && looks(&format!("/light/agent/{}", "ab".repeat(32))) && !looks("/light/agent/1"));
        assert!(acts("/submit", br#"{"kind":"agent_create","mind_hex":"00"}"#).is_ok() && acts("/submit", br#"{"kind":"agent_create","brain":{"slbc_hex":""}}"#).is_err());
        for (p, b) in [("/submit", r#"{"kind":"treasury_create"}"#), ("/submit", r#"{"kind":"shielded_faucet"}"#), ("/submit", "[]"), ("/rpc", "{}"), ("/peer", "{}"), ("/v1/prover/submit", "{}"), ("/layers", ""), ("/layers/trips/0123456789abcdef", ""), ("/layers/trips/../down", ""), ("/layers/swaps/0123456789abcdef/down", ""), ("/layers/orders", ""), ("/layers/orders/0123456789abcdef/fill", "")] {
            assert!(acts(p, b.as_bytes()).is_err(), "{p} {b}");
        }
    }

    #[test]
    fn an_address_has_its_share_and_all_have_theirs() {
        let (l, now, mut k) = (Limits { actions: 2, all_actions: 3, ..Limits::default() }, Instant::now(), Known::default());
        let ip = |n: u8| IpAddr::from([10, 0, 0, n]);
        for _ in 0..2 {
            k.admit(&l, ip(1), What::Act, now).unwrap();
        }
        assert!(k.admit(&l, ip(1), What::Act, now).unwrap_err().contains("your address"));
        k.admit(&l, ip(2), What::Act, now).unwrap();
        assert!(k.admit(&l, ip(3), What::Act, now).unwrap_err().contains("busy"));
        k.admit(&l, ip(3), What::Look, now).unwrap();
        // Half of ten minutes gives one of two back, and a minute all of everybody's.
        // The third had nothing taken from it by that: a minute later it has both of its own.
        for _ in 0..2 {
            k.admit(&l, ip(3), What::Act, now + Duration::from_secs(60)).unwrap();
        }
        // A /48 has the actions of four addresses, whichever of its own it comes from.
        let (l, mut n) = (Limits { all_actions: 100, ..l }, Known::default());
        let six = |net: u16, sub: u16| known_as(IpAddr::V6(Ipv6Addr::new(0x2001, 0xdb8, net, sub, 0, 0, 0, 1)));
        for i in 0..8 {
            n.admit(&l, six(0, i), What::Act, now).unwrap();
        }
        assert!(n.admit(&l, six(0, 9), What::Act, now).unwrap_err().contains("the network that your address is in"));
        n.admit(&l, six(0, 9), What::Look, now).unwrap();
        n.admit(&l, six(1, 0), What::Act, now).unwrap();
        k.admit(&l, ip(1), What::Act, now + Duration::from_secs(301)).unwrap();
        assert!(k.admit(&l, ip(1), What::Act, now + Duration::from_secs(302)).is_err());
    }

    /// An address that has asked little is answered, however many others have come: the table of addresses is kept small by forgetting those whose shares are soonest whole again.
    #[test]
    fn a_crowd_keeps_nobody_out() {
        let (mut k, l, now) = (Known::default(), Limits { all_actions: u32::MAX, ..Limits::default() }, Instant::now());
        let spent = IpAddr::from([9, 9, 9, 9]);
        for _ in 0..l.faucet {
            k.admit(&l, spent, What::Faucet, now).unwrap();
        }
        for n in 0..MOST_KNOWN as u32 + 5_000 {
            k.admit(&l, IpAddr::from((0x0A00_0000 + n).to_be_bytes()), What::Look, now).unwrap();
            assert!(k.each.len() <= MOST_KNOWN);
        }
        k.admit(&l, IpAddr::from([8, 8, 8, 8]), What::Act, now).unwrap();
        assert!(k.admit(&l, spent, What::Faucet, now).is_err(), "a crowd of looks gives nobody a new day at the faucet");
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn only_what_the_faucet_may_have_paid_counts_against_a_day() {
        use tokio::io::{AsyncReadExt as _, AsyncWriteExt as _};
        let ours = IpAddr::from([127, 0, 0, 1]);
        let says = Arc::new(Mutex::new((StatusCode::BAD_REQUEST, String::new())));
        let faucet = TcpListener::bind((ours, 0)).await.unwrap();
        let paying = format!("http://{}", faucet.local_addr().unwrap());
        let now = says.clone();
        tokio::spawn(listen(faucet, 16, move |_, _| {
            let (status, b) = now.lock().unwrap().clone();
            async move { passed(status, b.into()) }
        }));
        let front = async |faucet: &str| {
            let a = Also { at: String::new(), web_root: None, node: "http://127.0.0.1:9".into(), others: vec![], faucet: Some(faucet.into()), solana: None, explorer: None, follower: None, sequencer: None, limits: Limits::default() };
            let (running, stop) = watch::channel(false);
            let front = Arc::new(Front::new(&a, &[ours], reqwest::Client::builder().no_proxy().build().unwrap(), stop));
            let site = Arc::new(Site { apps: vec![], networks: vec![(String::new(), front)], origin: None });
            let listener = TcpListener::bind((ours, 0)).await.unwrap();
            let at = listener.local_addr().unwrap();
            tokio::spawn(listen_to_each(listener, 64, |_| usize::MAX, move |from, req| site.clone().serve(from, req)));
            (at, running)
        };
        let ask = async |at: SocketAddr, who: &str| {
            let (mut c, body) = (TcpStream::connect(at).await.unwrap(), r#"{"address":"00"}"#);
            c.write_all(format!("POST /node/faucet HTTP/1.1\r\nHost: x\r\nX-Forwarded-For: {who}\r\nContent-Length: {}\r\n\r\n{body}", body.len()).as_bytes()).await.unwrap();
            let mut b = [0; 12];
            tokio::time::timeout(Duration::from_secs(20), c.read_exact(&mut b)).await.expect("an answer").unwrap();
            String::from_utf8_lossy(&b[9..]).to_string()
        };
        let say = |status: StatusCode, what: &str, why: &str| *says.lock().unwrap() = (status, serde_json::json!({ what: why }).to_string());

        // The faucet is not there, or its node is not, or has no key for it: nobody is a payment poorer.
        let (nowhere, _a) = front("http://127.0.0.1:9").await;
        let (at, _b) = front(&paying).await;
        for _ in 0..5 {
            assert_eq!(ask(nowhere, "1.1.1.1").await, "502");
            say(StatusCode::BAD_REQUEST, "error", &format!("{NOBODY}: connection refused"));
            assert_eq!(ask(at, "1.1.1.1").await, "400");
            say(StatusCode::BAD_REQUEST, "error", NO_FAUCET);
            assert_eq!(ask(at, "1.1.1.1").await, "400");
        }
        // Paid, and three of a day.
        say(StatusCode::OK, "ok", "paid");
        for _ in 0..Limits::default().faucet {
            assert_eq!(ask(at, "1.1.1.1").await, "200");
        }
        assert_eq!(ask(at, "1.1.1.1").await, "429");
        // What was refused counts, and what may have been paid.
        for (who, why) in [("2.2.2.2", "not an address"), ("3.3.3.3", "the node: timed out reading response")] {
            say(StatusCode::BAD_REQUEST, "error", why);
            for _ in 0..Limits::default().faucet {
                assert_eq!(ask(at, who).await, "400");
            }
            assert_eq!(ask(at, who).await, "429");
        }
    }

    /// Whoever sends slowly, or says that much will come, has its own share of the room and no more; and what it had is there again when it ends.
    #[tokio::test(flavor = "multi_thread")]
    async fn slow_senders_leave_room_for_the_others() {
        use tokio::io::{AsyncReadExt as _, AsyncWriteExt as _};
        let ours = IpAddr::from([127, 0, 0, 1]);
        // Nobody listens there: a request that is let through is answered with 502.
        let a = Also { at: String::new(), web_root: None, node: "http://127.0.0.1:9".into(), others: vec![], faucet: None, solana: None, explorer: None, follower: None, sequencer: None, limits: Limits::default() };
        let (_running, stop) = watch::channel(false);
        let front = Arc::new(Front::new(&a, &[ours], reqwest::Client::builder().no_proxy().build().unwrap(), stop));
        let site = Arc::new(Site { apps: vec![], networks: vec![(String::new(), front.clone())], origin: None });
        let listener = TcpListener::bind((ours, 0)).await.unwrap();
        let at = listener.local_addr().unwrap();
        tokio::spawn(listen_to_each(listener, 64, |_| usize::MAX, move |from, req| site.clone().serve(from, req)));
        let send = async |who: &str, path: &str, says: usize, body: &str| {
            let mut c = TcpStream::connect(at).await.unwrap();
            c.write_all(format!("POST /node{path} HTTP/1.1\r\nHost: x\r\nX-Forwarded-For: {who}\r\nContent-Length: {says}\r\n\r\n{body}").as_bytes()).await.unwrap();
            c
        };
        let status = async |mut c: TcpStream| {
            let mut b = [0; 12];
            tokio::time::timeout(Duration::from_secs(20), c.read_exact(&mut b)).await.expect("an answer").unwrap();
            String::from_utf8_lossy(&b[9..]).to_string()
        };
        let mut slow = vec![];
        for _ in 0..BODIES {
            slow.push(send("1.1.1.1", "/quote", 100, "{").await);
        }
        while front.known().bodies.get(&(IpAddr::from([1, 1, 1, 1]), false)).is_none_or(|b| b.0 < BODIES) {
            tokio::time::sleep(Duration::from_millis(5)).await;
        }
        assert_eq!(status(send("1.1.1.1", "/quote", 2, "{}").await).await, "429");
        assert_eq!(status(send("2.2.2.2", "/quote", 2, "{}").await).await, "502");
        // Four that never send their improvement do not shut that way for a fifth.
        for n in 0..IMPROVEMENTS {
            slow.push(send(&format!("3.3.3.{n}"), "/improve", MOST_IMPROVEMENT, "{").await);
        }
        while front.known().bytes < IMPROVEMENTS * MOST_IMPROVEMENT {
            tokio::time::sleep(Duration::from_millis(5)).await;
        }
        // A single large certificate pair fits. No second body fits beside it.
        assert_eq!(status(send("3.3.3.0", "/quote", 2, "{}").await).await, "429");
        assert_eq!(status(send("4.4.4.4", "/improve", MOST_IMPROVEMENT + 1, "{").await).await, "413");
        assert_eq!(status(send("4.4.4.4", "/improve/check", BODY_SHARE + 1, "{").await).await, "413");
        let bounty = r#"{"kind":"bounty_improve"}"#;
        assert_eq!(status(send("4.4.4.4", "/improve", bounty.len(), bounty).await).await, "502");
        assert_eq!(status(send("5.5.5.5", "/quote", MOST + 1, "{").await).await, "413");
        drop(slow);
        while front.known().bytes > 0 {
            tokio::time::sleep(Duration::from_millis(5)).await;
        }
        assert_eq!(status(send("1.1.1.1", "/quote", 2, "{}").await).await, "502");
        assert!(front.known().bodies.is_empty());
    }

    /// What two ask for in one moment is one answer, but a ticket is each asker's own: of two envelopes under one the second is never opened, and the keys that open the first open it too.
    #[tokio::test(flavor = "multi_thread")]
    async fn no_two_are_given_one_ticket() {
        let ours = IpAddr::from([127, 0, 0, 1]);
        let node = TcpListener::bind((ours, 0)).await.unwrap();
        let at = node.local_addr().unwrap();
        let given = Arc::new(std::sync::atomic::AtomicU32::new(0));
        tokio::spawn(listen(node, 16, move |_, _| {
            let n = given.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            async move { passed(StatusCode::OK, n.to_string().into()) }
        }));
        let a = Also { at: String::new(), web_root: None, node: format!("http://{at}"), others: vec![], faucet: None, solana: None, explorer: None, follower: None, sequencer: None, limits: Limits::default() };
        let (_running, stop) = watch::channel(false);
        let front = Front::new(&a, &[], reqwest::Client::builder().no_proxy().build().unwrap(), stop);
        let both = async |path: &str| {
            let (a, b) = tokio::join!(front.look_bytes(path), front.look_bytes(path));
            (a.unwrap(), b.unwrap())
        };
        // The clock may pass from one moment to the next between two looks, and not at each of three.
        let mut shared = false;
        for _ in 0..3 {
            let (a, b) = both("/status").await;
            shared |= a == b;
        }
        assert!(shared);
        let (a, b) = both(TICKET).await;
        assert_ne!(a, b);
        let (a, b) = both(&format!("{TICKET}?owner={}", "5a".repeat(32))).await;
        assert_ne!(a, b);
        let (l, now, mut k) = (Limits { actions: 2, ..Limits::default() }, Instant::now(), Known::default());
        assert_eq!((0..5).filter(|_| k.admit(&l, ours, What::Ticket, now).is_ok()).count(), 2);
        k.admit(&l, ours, What::Act, now).unwrap();
    }

    #[test]
    fn an_address_has_so_many_connections() {
        let (c, who) = (Connected::default(), IpAddr::from([1, 1, 1, 1]));
        let mut held: Vec<Connection> = (0..CONNECTIONS).map(|_| c.one(who, CONNECTIONS).unwrap()).collect();
        assert!(c.one(who, CONNECTIONS).is_none() && c.one(IpAddr::from([2, 2, 2, 2]), CONNECTIONS).is_some());
        held.pop();
        assert!(c.one(who, CONNECTIONS).is_some());
    }

    /// One address that asks as fast as it may is done long before the day's calls of all are, and the others go on.
    #[test]
    fn one_address_has_a_share_of_the_days_calls_of_solana() {
        let (l, begun, mut k) = (Limits::default(), Instant::now(), Known::default());
        let ip = |n: u8| IpAddr::from([10, 0, 0, n]);
        let made = (0..86_400 / 10).map(|t| begun + Duration::from_secs(10 * t)).map(|now| (0..l.solana).filter(|_| k.admit(&l, ip(1), What::Solana, now).is_ok()).count()).sum::<usize>();
        assert!((l.solana_day as usize..=2 * l.solana_day as usize).contains(&made), "{made}");
        assert!(made * 10 <= crate::faucet::CALLS_A_DAY as usize);
        k.admit(&l, ip(2), What::Solana, begun + Duration::from_secs(86_400)).unwrap();
        // Nor does somebody with a /48 have a share for each /64 of it.
        let six = |sub: u16| known_as(IpAddr::V6(Ipv6Addr::new(0x2001, 0xdb8, 0, sub, 0, 0, 0, 1)));
        let few = Limits { solana_day: 2, ..l };
        assert_eq!((0..100).filter(|s| k.admit(&few, six(*s), What::Solana, begun).is_ok()).count(), 2 * NETWORK as usize);
    }
}
