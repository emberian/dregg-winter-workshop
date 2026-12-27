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

use std::collections::HashMap;
use std::convert::Infallible;
use std::net::{IpAddr, Ipv6Addr, SocketAddr};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use bytes::Bytes;
use futures_util::StreamExt as _;
use http_body_util::{BodyExt as _, Full, Limited};
use hyper::body::Incoming;
use hyper::header::{self, HeaderMap, HeaderName, HeaderValue};
use hyper::service::service_fn;
use hyper::{Method, Request, Response, StatusCode};
use hyper_util::rt::{TokioIo, TokioTimer};
use serde::Deserialize;
use tokio::net::{TcpListener, TcpStream};
use tokio::sync::{OwnedSemaphorePermit, Semaphore, broadcast, watch};

use crate::net::{Reply, refuse, reply, websocket};
use crate::upstream::{Nodes, once};
use crate::{peers, prove};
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
    /// The sequencer, for provers outside: they sign for themselves, and it says who may ([`crate::config::NetworkManifest::any_prover`]).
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
    /// Keys for private look-ups of names that one address may leave in ten minutes, and all in a minute; and queries under them, each of which reads a whole table.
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
const KINDS: [&str; 18] = [
    "agile_move", "change_key", "create_account", "transfer_or_exit", "tokens_out", "shield", "fission_order", "message", "bounty_fund", "agent_create", "agent_move", "name", "name_letter", "name_v2", "piece",
    "submit_blind_order", "sealed_gg_envelope", "flow_self_settle",
];
/// The other kinds, and why `/submit` does not take them here. A new kind of action is in one of the two lists, or the test below fails.
const NOT_HERE: [(&str, &str); 32] = [
    ("evm_account_create", "create the account at /evm/create"),
    ("evm_account_step", "advance the account at /evm/step"),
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
    ("settle_child", "a child's batch goes to /improve"),
    ("settle_below", "the batch of a ledger below goes to /improve"),
    ("door", "a claim, a vote and an enrolment go to /credentials"),
    ("across_instances", "the public front accepts fixed Mosaic venues with signed payment legs"),
    ("reserve_blind_ticket", "this front does not pass it on: it goes to a node of the network"),
    ("private_l3_settle", "no command sends this: it goes to a node of the network"),
    ("treasury_create", "this front does not pass it on: it goes to a node of the network"),
    ("treasury_pay", "this front does not pass it on: it goes to a node of the network"),
    ("treasury_upgrade", "this front does not pass it on: it goes to a node of the network"),
    ("bounty_create", "this front does not pass it on: it goes to a node of the network"),
    ("bounty_pay", "this front does not pass it on: it goes to a node of the network"),
    ("wallet_authority", "this front does not pass it on: it goes to a node of the network"),
];
/// The largest action: a transfer with two one-time signatures in hex is 67 KB, a spend of notes 210 KB, and the mint of a
/// piece 0.9 to 1.05 MB. A trade in a gated pool is 890 KB: its spend, and the four proofs of its admission.
const MOST: usize = 2 << 20;
/// A ticket that is used once. Each asker has one of its own, and each that is given is gone, so it is counted as an action is.
const TICKET: &str = "/ggm/ticket";
/// A reader's key for private look-ups of names, which the node works on for seconds.
const KEY: &str = "/names/key";
/// An Agile move submits both the admission and its equivalence or migration proof in hex.
const MOST_IMPROVEMENT: usize = crate::net::MAX_BODY;
/// The limit for concurrent bodies from one address and for a standalone certificate check.
/// A larger improvement must be the only request body from that address.
const BODY_SHARE: usize = 8 << 20;
/// The largest proof of a prover outside: that for the committee has the proofs of the batch's claims beside it.
const MOST_PROOF: usize = 8 << 20;
/// Improvements at once, of everybody.
const IMPROVEMENTS: usize = 4;
/// Bodies that one address may be sending at once, a browser having six connections to a host, and together of no more bytes than the largest that is taken.
const BODIES: usize = 8;
/// The bytes of all bodies that are being sent, or are here until the node has answered.
const BYTES: usize = 256 << 20;
/// Connections of one address that is not a proxy of ours.
pub(crate) const CONNECTIONS: usize = 32;
/// The largest answer of the node.
const MOST_ANSWER: usize = 32 << 20;
/// Requests at once, of everybody.
const ROOM: usize = 512;
/// How long an answer to a look is good for everybody who asks the same.
const FRESH: Duration = Duration::from_secs(1);
/// Answers to looks that are kept.
const KEPT: usize = 256;
const LOOK: Duration = Duration::from_secs(20);
const ACT: Duration = Duration::from_secs(300);
/// The body of a slow sender.
const PATIENCE: Duration = Duration::from_secs(30);
/// Addresses whose limits are remembered at once.
const MOST_KNOWN: usize = 100_000;

/// What follows `<at>/node` in `path`.
fn under<'a>(at: &str, path: &'a str) -> Option<&'a str> {
    path.strip_prefix(at)?.strip_prefix("/node").filter(|p| p.is_empty() || p.starts_with('/'))
}

/// Whether `GET /node<path>` is somebody's look at the ledger.
fn looks(path: &str) -> bool {
    if crate::net::note_sync::public(path, false) { return true; }
    let tail = |head: &str| path.strip_prefix(head);
    let named = |s: &str| matches!(s.len(), 1..=16) && s.bytes().all(|c| c.is_ascii_hexdigit());
    matches!(path, "/layers" | "/fees/quote" | "/network" | "/manifest" | "/light/notes" | "/state" | "/pool/buckets" | "/v1/oblivious/l1-snapshot" | "/markets" | "/claims" | "/evm" | "/chains" | "/bounties" | "/agents" | "/status" | "/next" | "/slot-keys" | "/ggm/ticket" | "/health" | "/faucet" | "/names" | "/names/v2" | "/names/whole" | "/names/tables" | "/studio" | "/studio/whole" | "/credentials" | "/credentials/tree" | "/credentials/sets")
        || crate::faucet::asked_for(path).is_some()
        || crate::explorer::asked(path)
        || tail("/studio/proof/").is_some_and(crate::studio_desk::is_process)
        || tail("/light/account/").or_else(|| tail("/programs/")).or_else(|| tail("/light/agent/")).is_some_and(|k| k.len() == 64 && k.bytes().all(|c| c.is_ascii_hexdigit()))
        || tail("/agents/brain/").is_some_and(|k| k.len() == 100 && k.bytes().all(|c| c.is_ascii_hexdigit()))
        || tail("/names/letters/").is_some_and(|n| matches!(n.len(), 1..=19) && n.bytes().all(|c| c.is_ascii_digit()))
        || tail("/ledger/").is_some_and(|p| p.split('/').count() <= dsig_solana_wire::wind_out::MAX_WAY && p.split('/').all(|k| k.len() == 64 && k.bytes().all(|c| c.is_ascii_hexdigit())))
        || tail("/child/").is_some_and(|n| matches!(n.as_bytes(), [b'0'..=b'9']))
        || tail("/layers/trips/").or(tail("/layers/orders/")).or(tail("/layers/swaps/")).is_some_and(named)
        || tail("/light/batch/").is_some_and(|n| matches!(n.len(), 1..=19) && n.bytes().all(|c| c.is_ascii_digit()))
}

/// Only forward the query fields each read understands. A program read
/// can ask whether one transaction is in the settled ledger.
fn asked_for(path: &str, query: Option<&str>) -> Option<String> {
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
        "/pool/buckets" => numbers(&["from", "to"]),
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
fn takes(path: &str) -> bool {
    if crate::net::note_sync::public(path, true) { return true; }
    crate::faucet::asked_for(path).is_some() || matches!(path, "/submit" | "/swap" | "/swap/keeper" | "/flow-settle" | "/renew" | "/consolidate" | "/exit" | "/faucet" | "/faucet/stake" | "/improve" | "/improve/check" | "/verifier/check" | "/market" | "/markets/quote" | "/programs/deploy" | "/programs/call" | "/evm/create" | "/evm/step" | "/quote" | "/solana" | KEY | "/names/ask" | "/names/v2/submit" | "/credentials/enroll" | "/credentials/claim" | "/credentials/vote")
}

/// Whom a member's message goes to, of the sequencer and the node that serves wallets.
fn peered<'a>(method: &Method, path: &str, sequencer: &'a str, node: &'a str) -> Option<&'a str> {
    match path {
        "/peer" if method == Method::POST => Some(sequencer),
        "/peer/light-client" if method == Method::POST => Some(node),
        _ => None,
    }
}

/// Whether a prover outside asks this of the sequencer.
fn proves(method: &Method, path: &str) -> bool {
    matches!((method, path), (&Method::GET, prove::LEASE_PATH) | (&Method::POST, prove::SUBMIT_PATH))
}

/// Whether `POST /node<path>` is a step of what [`crate::layers`] shows.
fn shows(path: &str) -> bool {
    match path.strip_prefix("/layers/").map(|p| p.split('/').collect::<Vec<_>>()).as_deref() {
        Some(["trips" | "orders" | "swaps"]) => true,
        Some(["trips", id, "down" | "count" | "touch" | "vanish" | "home"] | ["orders", id, "fill" | "expire"] | ["swaps", id, "next"]) => id.len() == 16 && id.bytes().all(|c| c.is_ascii_hexdigit()),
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
        "/faucet" | "/faucet/stake" | "/swap" | "/swap/keeper" | "/flow-settle" | "/renew" | "/consolidate" | "/exit" | "/improve/check" | "/verifier/check" | "/market" | "/programs/deploy" | "/programs/call" | "/evm/create" | "/evm/step" => Ok(()),
        "/credentials/enroll" | "/credentials/claim" | "/credentials/vote" => Ok(()),
        // Signed records and on-boarding actions only. No seat RPC or
        // network setup through the browser's directory route.
        "/names/v2/submit" => {
            use crate::names::v2::Op;
            match serde_json::from_slice::<Op>(body) {
                Ok(op @ (Op::Register { .. } | Op::Lock { .. } | Op::Approve { .. } | Op::Graduate { .. }))
                    if op.encode().len() <= oblivious_naming::MAX_TX_BYTES => Ok(()),
                _ => Err("expected a directory action"),
            }
        }
        p if shows(p) => Ok(()),
        "/submit" => match serde_json::from_slice::<Kind>(body) {
            Ok(k) if k.kind == "across_instances" && k.then.is_none() => {
                use crate::wire::{AcrossProof, MempoolAction};
                let Ok(MempoolAction::AcrossInstances { legs, .. }) = serde_json::from_slice(body) else { return Err("not a venue order") };
                let mut seen = [false; 4];
                for leg in legs {
                    match leg.shown {
                        AcrossProof::Mosaic(order) => {
                            let tag = order.get(..2).and_then(|s| u8::from_str_radix(s, 16).ok()).ok_or("missing venue")?;
                            let slot = seen.get_mut(tag as usize).ok_or("unknown venue")?;
                            if order.len() > 2048 || std::mem::replace(slot, true) {
                                return Err("one fixed order per venue");
                            }
                        }
                        AcrossProof::OneTime(_) | AcrossProof::Signed { .. } => {}
                        _ => return Err("only signed payments beside a venue order"),
                    }
                }
                if seen.contains(&true) { Ok(()) } else { Err("no venue order") }
            }
            Ok(k) if all(&k, |k| KINDS.contains(&k.kind.as_str()) && k.brain.is_none() && k.what.as_ref().is_none_or(|w| !w.0)) => Ok(()),
            Ok(k) => Err(NOT_HERE.iter().find(|(n, _)| *n == k.kind).map_or("not an action that this network takes from outside", |(_, why)| *why)),
            Err(_) => Err("not an action"),
        },
        "/improve" => match serde_json::from_slice::<Kind>(body) {
            Ok(k) if all(&k, |k| matches!(k.kind.as_str(), "bounty_improve" | "agile_create" | "agile_move" | "settle_child" | "settle_below")) => Ok(()),
            _ => Err("nothing here that has a certificate or a proof"),
        },
        _ => Err("no such thing here"),
    }
}

/// Whether another node may have what is sent to `path`, when the one that serves wallets has not. It has not what one node keeps for its sender (a reader's key), what tells the one that it is sent to more than an
/// action tells everybody (a quote's side and amount, an order's opening for a keeper), nor what the issuer or the faucet of one node does.
fn elsewhere(path: &str, body: &[u8]) -> bool {
    match path {
        "/submit" | "/improve" | "/improve/check" | "/verifier/check" | "/market" | "/programs/deploy" | "/programs/call" | "/evm/create" | "/evm/step" | "/renew" | "/consolidate" | "/exit" | "/flow-settle" => true,
        "/swap" => !opened(body),
        _ => false,
    }
}

/// Whether a private order comes with its opening, or cannot be read.
/// Scans only the top-level `keeper_cap` / `keeperCap` fields without building a JSON DOM tree
/// over multi-hundred-KiB proof strings.
fn opened(body: &[u8]) -> bool {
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
                            snake = map.next_value::<Option<serde::de::IgnoredAny>>()?.is_some();
                        } else if k == "keeperCap" {
                            camel = map.next_value::<Option<serde::de::IgnoredAny>>()?.is_some();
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
fn runs_once(path: &str, body: &[u8]) -> bool {
    match path {
        "/submit" => serde_json::from_slice(body).is_ok_and(|a| once(&a)),
        "/swap" => !opened(body),
        // They spend a note or an escrow, or move nothing.
        "/renew" | "/consolidate" | "/exit" | "/flow-settle" | "/improve/check" | "/verifier/check" => true,
        _ => false,
    }
}

fn improves(path: &str) -> bool {
    path.starts_with("/improve") || path == "/verifier/check" || matches!(path, "/programs/deploy" | "/programs/call" | "/evm/create" | "/evm/step")
}

fn post_limit(path: &str) -> usize {
    match path {
        "/improve" | "/programs/deploy" | "/programs/call" | "/evm/create" | "/evm/step" => MOST_IMPROVEMENT,
        _ if improves(path) => BODY_SHARE,
        KEY => crate::names_desk::MOST_KEY,
        p if crate::net::note_sync::public(p, true) => crate::names_desk::MOST_ASK,
        "/names/ask" => crate::names_desk::MOST_ASK,
        "/names/v2/submit" => oblivious_naming::MAX_TX_BYTES,
        _ => MOST,
    }
}

/// Both public transports judge exactly the bytes they will dispatch.
fn checked_post(path: &str, body: &[u8], improving: &Arc<Semaphore>) -> Result<(What, Option<OwnedSemaphorePermit>), Reply> {
    let improves = improves(path);
    let what = match path {
        "/quote" | "/markets/quote" => What::Look,
        // It costs the network nothing: the two networks of a swap are the demonstration's own.
        p if p.starts_with("/layers/swaps") => What::Look,
        p if crate::net::note_sync::public(p, true) => What::Query,
        "/names/ask" => What::Query,
        KEY => What::Key,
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
    if let Err(why) = if matches!(what, What::Look | What::Solana | What::Key | What::Query) { Ok(()) } else { acts(path, body) } {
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
            // The legacy wallet's health probe is the only raw RPC method here.
            if path != "/rpc" && !shows(path) && !takes(path) {
                return Err(missing());
            }
            let bytes = r.body.len();
            if bytes > post_limit(path) {
                return Err(refuse(StatusCode::PAYLOAD_TOO_LARGE, "a body that is too large"));
            }
            self.known.lock().unwrap_or_else(|e| e.into_inner()).open(who, bytes).map_err(busy)?;
            admitted._body = Some(Body { known: &self.known, who, bytes });
            if path == "/rpc" {
                if !matches!(serde_json::from_slice(&r.body), Ok(crate::wire::RpcRequest::Health)) {
                    return Err(missing());
                }
                What::Look
            } else {
                let (what, seat) = checked_post(path, &r.body, &self.improving)?;
                admitted._seat = seat;
                what
            }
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
pub(crate) enum What {
    Look,
    Solana,
    SolanaDay,
    Act,
    Faucet,
    Key,
    Query,
    Proof,
    Peer,
    Ticket,
}

const SPAN: fn(What) -> Duration = |w| match w {
    What::Look | What::Peer => Duration::from_secs(10),
    What::Solana => Duration::from_secs(10),
    What::Act | What::Key | What::Query | What::Proof | What::Ticket => Duration::from_secs(600),
    What::Faucet | What::SolanaDay => Duration::from_secs(86_400),
};

#[derive(Default)]
pub(crate) struct Known {
    /// By the address, or with `true` by the network that it is in ([`network_of`]).
    each: HashMap<(IpAddr, bool, What), Bucket>,
    all: Option<Bucket>,
    all_keys: Option<Bucket>,
    all_queries: Option<Bucket>,
    all_tickets: Option<Bucket>,
    /// Of each address, for events, or with `true` for a prover's job.
    sockets: HashMap<(IpAddr, bool), usize>,
    /// Bodies that are being sent, by address and by network as in `each`, and the bytes set aside for all of them.
    bodies: HashMap<(IpAddr, bool), (usize, usize)>,
    bytes: usize,
}

/// When the last share of a bucket of kind `w` is back, so that nothing is lost by forgetting it.
fn spent_until(w: What, b: &Bucket) -> Instant {
    b.at + SPAN(w)
}

impl Known {
    pub(crate) fn admit(&mut self, l: &Limits, who: IpAddr, what: What, now: Instant) -> Result<(), &'static str> {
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
            What::Key => (l.keys, "too many keys for private look-ups from your address: wait some minutes"),
            What::Faucet => (l.faucet, "too many requests to the faucet from your address: come back tomorrow"),
        };
        let mut all = match what {
            What::Look | What::Solana | What::SolanaDay | What::Proof | What::Peer => None,
            What::Key => Some((&mut self.all_keys, l.all_keys)),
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
struct Body<'a> {
    known: &'a Mutex<Known>,
    who: IpAddr,
    bytes: usize,
}

impl Drop for Body<'_> {
    fn drop(&mut self) {
        self.known.lock().unwrap_or_else(|e| e.into_inner()).shut(self.who, self.bytes);
    }
}

/// Whose limits an address has: of IPv6 a customer has at least a /64.
pub(crate) fn known_as(ip: IpAddr) -> IpAddr {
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

fn who(peer: IpAddr, headers: &HeaderMap, behind: &[IpAddr]) -> IpAddr {
    let said = || headers.get_all("x-forwarded-for").iter().next_back()?.to_str().ok()?.rsplit(',').next()?.trim().parse().ok();
    known_as(if behind.contains(&peer.to_canonical()) { said().unwrap_or(peer) } else { peer })
}

// --- The web app ---

struct File {
    mime: &'static str,
    body: Bytes,
    /// The same bytes under Brotli, where the web build left `<name>.br` beside the file. Our modules are a third smaller so than under the gzip that a proxy makes on the way.
    br: Option<Bytes>,
}

/// Whether a browser takes Brotli: it names it, and not with a weight of zero.
fn takes_brotli(headers: &HeaderMap) -> bool {
    let said = headers.get_all(header::ACCEPT_ENCODING).iter().filter_map(|v| v.to_str().ok()).flat_map(|v| v.split(','));
    said.map(|e| e.split_once(';').unwrap_or((e, ""))).any(|(name, q)| {
        let q = q.trim().trim_start_matches("q=").parse::<f32>().unwrap_or(1.0);
        name.trim().eq_ignore_ascii_case("br") && q > 0.0
    })
}

fn mime(p: &Path) -> &'static str {
    match p.extension().and_then(|e| e.to_str()).unwrap_or("") {
        "html" => "text/html; charset=utf-8",
        "js" => "text/javascript",
        "css" => "text/css",
        "wasm" => "application/wasm",
        "svg" => "image/svg+xml",
        "png" => "image/png",
        "json" => "application/json",
        "txt" => "text/plain; charset=utf-8",
        _ => "application/octet-stream",
    }
}

/// Every file under `root`, by its path from there. A path that is not among them is not there, whatever is on the disk.
fn site(root: &Path) -> Result<HashMap<String, File>, String> {
    let (mut files, mut dirs) = (HashMap::new(), vec![root.to_path_buf()]);
    while let Some(dir) = dirs.pop() {
        for e in std::fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))? {
            let e = e.map_err(|e| e.to_string())?;
            let (path, kind) = (e.path(), e.file_type().map_err(|e| e.to_string())?);
            if kind.is_dir() {
                dirs.push(path);
            } else if kind.is_file() {
                let name = path.strip_prefix(root).ok().and_then(|p| p.to_str()).ok_or("a file whose name is no text")?;
                let body = std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?.into();
                files.insert(format!("/{name}"), File { mime: mime(&path), body, br: None });
            }
        }
    }
    let packed: Vec<String> = files.keys().filter(|n| n.strip_suffix(".br").is_some_and(|n| files.contains_key(n))).cloned().collect();
    for name in packed {
        let br = files.remove(&name).map(|f| f.body);
        files.get_mut(name.trim_end_matches(".br")).expect("the file beside it").br = br;
    }
    if !files.contains_key("/index.html") {
        return Err(format!("{} has no index.html", root.display()));
    }
    Ok(files)
}

// --- The server ---

type Kept = Arc<tokio::sync::Mutex<Option<(Instant, StatusCode, Bytes)>>>;

/// The files of a web app, by their paths in it.
type App = Arc<HashMap<String, File>>;

/// The networks by their places, of which the first one's is empty, and the web app at each place.
struct Site {
    apps: Vec<(String, App)>,
    networks: Vec<(String, Arc<Front>)>,
    /// [`FrontConfig::public_origin`].
    origin: Option<String>,
}

/// One network.
struct Front {
    node: String,
    /// It, and the others.
    nodes: Arc<Nodes>,
    faucet: Option<String>,
    solana: Option<String>,
    explorer: Option<String>,
    sequencer: Option<String>,
    behind: Vec<IpAddr>,
    limits: Limits,
    http: reqwest::Client,
    known: Mutex<Known>,
    kept: Mutex<HashMap<String, (Instant, Kept)>>,
    studio_pngs: Mutex<HashMap<String, Bytes>>,
    improving: Arc<Semaphore>,
    events: broadcast::Sender<WsEvent>,
    stop: watch::Receiver<bool>,
}

/// What a node answers `req` with this body.
async fn answered(req: reqwest::RequestBuilder, body: Bytes) -> (StatusCode, Bytes) {
    let failed = |why: &str| (StatusCode::BAD_GATEWAY, Bytes::from(serde_json::json!({ "error": why }).to_string()));
    let Ok(mut r) = req.header(header::CONTENT_TYPE, "application/json").body(body).send().await else { return failed("the node does not answer") };
    let (status, mut out) = (r.status(), Vec::new());
    loop {
        match r.chunk().await {
            Ok(Some(c)) if out.len() + c.len() <= MOST_ANSWER => out.extend_from_slice(&c),
            Ok(None) => return (status, out.into()),
            _ => return failed("the node's answer broke off"),
        }
    }
}

/// One of an address's sockets, until it is dropped.
struct Seat {
    front: Arc<Front>,
    who: (IpAddr, bool),
}

impl Drop for Seat {
    fn drop(&mut self) {
        let mut k = self.front.known.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(n) = k.sockets.get_mut(&self.who) {
            *n -= 1;
            if *n == 0 {
                k.sockets.remove(&self.who);
            }
        }
    }
}

impl Front {
    fn new(a: &Also, behind: &[IpAddr], http: reqwest::Client, stop: watch::Receiver<bool>) -> Self {
        Front {
            node: a.node.clone(),
            nodes: Nodes::new(std::iter::once(&a.node).chain(&a.others).cloned().collect(), http.clone(), MOST_ANSWER),
            faucet: a.faucet.clone(),
            solana: a.solana.clone(),
            explorer: a.explorer.clone(),
            sequencer: a.sequencer.clone(),
            behind: behind.to_vec(),
            limits: a.limits,
            http,
            known: Mutex::default(),
            kept: Mutex::default(),
            studio_pngs: Mutex::default(),
            improving: Arc::new(Semaphore::new(IMPROVEMENTS)),
            events: broadcast::channel(256).0,
            stop,
        }
    }

    fn known(&self) -> std::sync::MutexGuard<'_, Known> {
        self.known.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn admit(&self, who: IpAddr, what: What) -> Result<(), Reply> {
        self.known().admit(&self.limits, who, what, Instant::now()).map_err(busy)
    }

    /// Who has what is under `path`, where that is another process than a node.
    fn beside(&self, path: &str) -> Option<&String> {
        match path {
            "/faucet" | "/faucet/stake" => self.faucet.as_ref(),
            p if p.starts_with("/pay/") => self.faucet.as_ref(),
            "/solana" => self.solana.as_ref().or(self.faucet.as_ref()),
            p if p.starts_with("/explore") => self.explorer.as_ref(),
            _ => None,
        }
    }

    async fn ask(&self, method: Method, path: &str, body: Bytes, wait: Duration) -> (StatusCode, Bytes) {
        if let Some(at) = self.beside(path) {
            return answered(self.http.request(method, format!("{at}{path}")).timeout(wait), body).await;
        }
        if method == Method::GET {
            return self.nodes.look(path, wait).await;
        }
        if !elsewhere(path, &body) {
            return self.nodes.only(method, path, body, wait).await;
        }
        // For `/swap`, `elsewhere` already verified `!opened(&body)`; avoid reparsing multi-MB proofs.
        let same = body.clone();
        self.nodes.act(path, body, wait, || path == "/swap" || runs_once(path, &same)).await
    }

    /// A look, asked of the node once for all who want it within [`FRESH`].
    async fn look(&self, path: &str) -> Reply {
        // The slot an action goes into has to be the one there is now, and a ticket is given to nobody else.
        if path == "/next" || path.split('?').next() == Some(TICKET) {
            let (status, b) = self.ask(Method::GET, path, Bytes::new(), LOOK).await;
            return passed(status, b);
        }
        let slot = {
            let (mut kept, now) = (self.kept.lock().unwrap_or_else(|e| e.into_inner()), Instant::now());
            if kept.len() >= KEPT {
                kept.retain(|_, k| now.duration_since(k.0) < FRESH || Arc::strong_count(&k.1) > 1);
            }
            let k = kept.entry(path.into()).or_insert_with(|| (now, Kept::default()));
            k.0 = now;
            k.1.clone()
        };
        let mut at = slot.lock().await;
        if let Some((when, status, b)) = at.as_ref()
            && when.elapsed() < FRESH
        {
            return passed(*status, b.clone());
        }
        // The tables of names take seconds to make after each change.
        let (status, b) = self.ask(Method::GET, path, Bytes::new(), if path == "/names/tables" { ACT } else { LOOK }).await;
        *at = Some((Instant::now(), status, b.clone()));
        passed(status, b)
    }

    async fn look_bytes(&self, path: &str) -> Option<Bytes> {
        let r = self.look(path).await;
        if r.status() != StatusCode::OK {
            return None;
        }
        r.into_body().collect().await.ok().map(|c| c.to_bytes())
    }

    /// The studio piece that `id` names: a shown one from the node's archive, and otherwise, shown or not, from the book. What the node answers
    /// with is held to the id: its name is computed from its bytes, and a piece that the id does not name, or that is not shown, is not taken.
    async fn studio_piece(&self, id: &str) -> Option<crate::studio_desk::StoredPiece> {
        if let Some(b) = self.look_bytes(&format!("/studio/piece/{id}")).await
            && let Some(piece) = crate::studio_desk::StoredPiece::from_bytes(&b).filter(|p| p.record.shown && crate::studio_desk::names(p, id))
        {
            return Some(piece);
        }
        let whole = self.look_bytes("/studio/whole").await?;
        let book = panzk_zkvm::solana_squared::collection::Book::from_bytes(&whole)?;
        crate::studio_desk::resolve_in_book(&book, id)
    }

    /// The picture of a shown piece as a PNG, kept under the piece's name: a piece of another canvas has another name.
    fn studio_png(&self, piece: &crate::studio_desk::StoredPiece) -> Option<Bytes> {
        if !piece.record.shown {
            return None;
        }
        if let Some(cached) = self.studio_pngs.lock().unwrap_or_else(|e| e.into_inner()).get(&piece.content_id).cloned() {
            return Some(cached);
        }
        let png = Bytes::from(crate::studio_desk::render_piece_png(piece, crate::studio_desk::PNG_SCALE)?);
        let mut cache = self.studio_pngs.lock().unwrap_or_else(|e| e.into_inner());
        if cache.len() >= KEPT {
            cache.clear();
        }
        cache.insert(piece.content_id.clone(), png.clone());
        Some(png)
    }

    fn seat(self: &Arc<Self>, who: IpAddr, proves: bool) -> Result<Seat, Reply> {
        let (mut k, who) = (self.known(), (who, proves));
        let (all, mine) = (k.sockets.iter().filter(|(w, _)| w.1 == proves).map(|(_, n)| n).sum::<usize>(), k.sockets.get(&who).copied().unwrap_or(0));
        if mine >= self.limits.sockets || all >= self.limits.all_sockets {
            return Err(refuse(StatusCode::TOO_MANY_REQUESTS, if proves { "too many provers wait here" } else { "too many sockets" }));
        }
        k.sockets.insert(who, mine + 1);
        Ok(Seat { front: self.clone(), who })
    }

    fn listen(self: &Arc<Self>, who: IpAddr, req: &mut Request<Incoming>) -> Reply {
        match self.seat(who, false) {
            Ok(seat) => websocket(req, self.events.subscribe(), self.stop.clone(), seat),
            Err(r) => r,
        }
    }

    /// What a prover outside asks of the sequencer, as it signed it. The sequencer judges the signature before it reads the body, and so does nobody here.
    async fn prover(self: &Arc<Self>, to: &str, path: &str, who: IpAddr, req: Request<Incoming>) -> Reply {
        let submits = *req.method() == Method::POST;
        let _seat = match self.admit(who, if submits { What::Proof } else { What::Look }).and_then(|()| if submits { Ok(None) } else { self.seat(who, true).map(Some) }) {
            Ok(s) => s,
            Err(r) => return r,
        };
        // The signed target starts after the matched mount. Keep the query exactly as sent.
        let url = match req.uri().query() {
            Some(q) => format!("{to}{path}?{q}"),
            None => format!("{to}{path}"),
        };
        let wait = if submits { ACT } else { prove::MOST_WAIT + LOOK };
        self.signed(url, who, req, MOST_PROOF, wait).await
    }

    /// Pass on what whoever sent it signed. The node at `url` judges the signature before it reads the body, and nobody here does.
    async fn signed(self: &Arc<Self>, url: String, who: IpAddr, req: Request<Incoming>, most: usize, wait: Duration) -> Reply {
        let Some(said) = req.headers().get(header::AUTHORIZATION).cloned() else { return refuse(StatusCode::UNAUTHORIZED, "this takes signed requests alone") };
        let (method, says) = (req.method().clone(), req.headers().get(header::CONTENT_LENGTH).map(|v| v.to_str().ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(usize::MAX)));
        let bytes = says.unwrap_or(if method == Method::POST { most } else { 0 });
        if bytes > most {
            return refuse(StatusCode::PAYLOAD_TOO_LARGE, "a body that is too large");
        }
        if let Err(why) = self.known().open(who, bytes) {
            return busy(why);
        }
        let _body = Body { known: &self.known, who, bytes };
        let body = match tokio::time::timeout(PATIENCE, Limited::new(req.into_body(), most).collect()).await {
            Ok(Ok(b)) => b.to_bytes(),
            Ok(Err(_)) => return refuse(StatusCode::PAYLOAD_TOO_LARGE, "a body that broke off, or is too large"),
            Err(_) => return refuse(StatusCode::REQUEST_TIMEOUT, "the body did not come"),
        };
        let (status, b) = answered(self.http.request(method, url).timeout(wait).header(header::AUTHORIZATION, said), body).await;
        passed(status, b)
    }

    /// A message of a member who is not the operator.
    async fn peer(self: &Arc<Self>, to: &str, who: IpAddr, req: Request<Incoming>) -> Reply {
        // The operator's own processes have a token, and do not come this way.
        if !req.headers().get(header::AUTHORIZATION).and_then(|v| v.to_str().ok()).is_some_and(|a| a.starts_with(peers::SCHEME)) {
            return refuse(StatusCode::NOT_FOUND, "no such thing here");
        }
        match self.admit(who, What::Peer) {
            Ok(()) => self.signed(format!("{to}/peer"), who, req, MOST, ACT).await,
            Err(r) => r,
        }
    }

    /// `<place>/node<path>`.
    async fn serve(self: Arc<Self>, path: &str, peer: IpAddr, mut req: Request<Incoming>) -> Reply {
        let who = who(peer, req.headers(), &self.behind);
        if let Some(to) = self.sequencer.as_ref().filter(|_| proves(req.method(), path)) {
            return self.prover(to, path, who, req).await;
        }
        if let Some(to) = self.sequencer.as_ref().and_then(|s| peered(req.method(), path, s, &self.node)) {
            return self.peer(to, who, req).await;
        }
        match *req.method() {
            Method::OPTIONS => reply(StatusCode::NO_CONTENT, Vec::new(), true),
            Method::GET if path == "/ws" => match self.admit(who, What::Look) {
                Ok(()) => self.listen(who, &mut req),
                Err(r) => r,
            },
            Method::GET if looks(path) => match self.admit(who, if path == TICKET { What::Ticket } else { What::Look }) {
                Ok(()) => match asked_for(path, req.uri().query()) {
                    Some(of) => self.look(&of).await,
                    None if path == TICKET => refuse(StatusCode::BAD_REQUEST, "owner=<32 bytes in hex>: a ticket is given to a key that its sender made for it alone"),
                    None => refuse(StatusCode::BAD_REQUEST, "from=<epoch>&to=<epoch>"),
                },
                Err(r) => r,
            },
            Method::POST if shows(path) || takes(path) => {
                let most = post_limit(path);
                // What a sender says of the length holds: hyper reads no more than that. Without it the body may be the longest.
                let says = req.headers().get(header::CONTENT_LENGTH).map(|v| v.to_str().ok().and_then(|v| v.parse::<usize>().ok()).unwrap_or(usize::MAX));
                let bytes = says.unwrap_or(most);
                if bytes > most {
                    return refuse(StatusCode::PAYLOAD_TOO_LARGE, "a body that is too large");
                }
                if let Err(why) = self.known().open(who, bytes) {
                    return busy(why);
                }
                let _body = Body { known: &self.known, who, bytes };
                let body = match tokio::time::timeout(PATIENCE, Limited::new(req.into_body(), most).collect()).await {
                    Ok(Ok(b)) => b.to_bytes(),
                    Ok(Err(_)) => return refuse(StatusCode::PAYLOAD_TOO_LARGE, "a body that broke off, or is too large"),
                    Err(_) => return refuse(StatusCode::REQUEST_TIMEOUT, "the body did not come"),
                };
                let (what, _seat) = match checked_post(path, &body, &self.improving) {
                    Ok(p) => p,
                    Err(r) => return r,
                };
                if let Err(r) = self.admit(who, what) {
                    return r;
                }
                let (status, b) = self.ask(Method::POST, path, body, if matches!(what, What::Look | What::Solana) { LOOK } else { ACT }).await;
                passed(status, b)
            }
            _ => refuse(StatusCode::NOT_FOUND, "no such thing here"),
        }
    }
}

impl Site {
    /// The app that has `path`, its place, and the path in it. The first one's place is empty and has what no other has.
    fn app<'a>(&self, path: &'a str) -> Option<(&str, &App, &'a str)> {
        self.apps.iter().filter_map(|(at, app)| Some((at.as_str(), app, path.strip_prefix(at.as_str()).filter(|p| p.is_empty() || p.starts_with('/'))?))).max_by_key(|(at, ..)| at.len())
    }

    fn file(&self, path: &str, asked: &HeaderMap) -> Reply {
        let Some((at, app, path)) = self.app(path) else { return refuse(StatusCode::NOT_FOUND, "no such thing here") };
        let Some(f) = app.get(if path == "/" { "/index.html" } else { path }) else {
            // The app is one page, whose parts are behind its `#`: whoever asks for a part by its path is sent there, and the app says if it has none. A file that is not here is only that.
            let part = path.trim_start_matches('/');
            let to = (part.rsplit('/').next().is_some_and(|last| !last.contains('.')) && part.bytes().all(|b| b.is_ascii_alphanumeric() || b"-_/".contains(&b)))
                .then(|| if part.is_empty() { format!("{at}/") } else { format!("{at}/#/{part}") });
            let mut r = Response::new(Full::new(if to.is_some() { Bytes::new() } else { Bytes::from_static(b"Not found.\n") }));
            *r.status_mut() = if to.is_some() { StatusCode::TEMPORARY_REDIRECT } else { StatusCode::NOT_FOUND };
            r.headers_mut().insert(header::CONTENT_TYPE, HeaderValue::from_static("text/plain; charset=utf-8"));
            r.headers_mut().insert(header::CACHE_CONTROL, HeaderValue::from_static("no-cache"));
            if let Some(to) = to.and_then(|t| HeaderValue::from_str(&t).ok()) {
                r.headers_mut().insert(header::LOCATION, to);
            }
            return guarded(r);
        };
        let packed = f.br.as_ref().filter(|_| takes_brotli(asked));
        let mut r = Response::new(Full::new(packed.unwrap_or(&f.body).clone()));
        r.headers_mut().insert(header::CONTENT_TYPE, HeaderValue::from_static(f.mime));
        if packed.is_some() {
            r.headers_mut().insert(header::CONTENT_ENCODING, HeaderValue::from_static("br"));
        }
        if f.br.is_some() {
            r.headers_mut().insert(header::VARY, HeaderValue::from_static("accept-encoding"));
        }
        // The bundler puts a digest of its bytes into the name of each file there.
        let cache = if path.starts_with("/assets/") { "public, max-age=31536000, immutable" } else { "no-cache" };
        r.headers_mut().insert(header::CACHE_CONTROL, HeaderValue::from_static(cache));
        guarded(r)
    }

    /// The network that has `path`, and the path there.
    fn network<'a>(&self, path: &'a str) -> Option<(&Arc<Front>, &'a str)> {
        self.networks.iter().find_map(|(at, f)| Some((f, under(at, path)?)))
    }

    /// `GET /networks`: where each is, and what its node says of it at `/network`, which is null while it does not answer.
    async fn all(&self) -> Reply {
        let one = |(at, f): &(String, Arc<Front>)| {
            let (at, f) = (format!("{at}/node"), f.clone());
            async move {
                let b = f.look("/network").await.into_body().collect().await.map(|b| b.to_bytes()).unwrap_or_default();
                let v: serde_json::Value = serde_json::from_slice(&b).unwrap_or_default();
                serde_json::json!({ "at": at, "network": v["ok"] })
            }
        };
        let all = futures_util::future::join_all(self.networks.iter().map(one)).await;
        passed(StatusCode::OK, serde_json::json!({ "ok": all }).to_string().into())
    }

    async fn studio_ssr(&self, peer: IpAddr, headers: &HeaderMap, full_path: &str) -> Option<Reply> {
        let (at, app, inner) = self.app(full_path)?;
        let tail = inner.strip_prefix("/studio/")?;
        let (id, want_png) = match tail.strip_suffix(".png") {
            Some(id) => (id, true),
            None => (tail, false),
        };
        if !crate::studio_desk::is_studio_id(id) {
            return None;
        }
        let front = self.networks.iter().find(|(a, _)| a == at).map(|(_, f)| f);
        if let Some(f) = front {
            let caller = who(peer, headers, &f.behind);
            if let Err(r) = f.admit(caller, What::Look) {
                return Some(guarded(r));
            }
        }
        let piece = match front {
            Some(f) => f.studio_piece(id).await,
            None => None,
        };
        if want_png {
            let Some(p) = piece.filter(|p| p.record.shown) else {
                return Some(guarded(refuse(StatusCode::NOT_FOUND, "no public studio piece of that id")));
            };
            let png = match front {
                Some(f) => f.studio_png(&p),
                None => crate::studio_desk::render_piece_png(&p, crate::studio_desk::PNG_SCALE).map(Bytes::from),
            };
            let Some(png) = png else {
                return Some(guarded(refuse(StatusCode::NOT_FOUND, "no public studio piece of that id")));
            };
            let mut r = Response::new(Full::new(png));
            r.headers_mut().insert(header::CONTENT_TYPE, HeaderValue::from_static("image/png"));
            // Under the piece's own name the picture never changes. Under its number, or part of a digest, it is another once the piece moves.
            let cache = if id == p.content_id { "public, max-age=86400, immutable" } else { "no-cache" };
            r.headers_mut().insert(header::CACHE_CONTROL, HeaderValue::from_static(cache));
            return Some(guarded(r));
        }
        let index_html = std::str::from_utf8(&app.get("/index.html")?.body).ok()?;
        let html = crate::studio_desk::render_studio_ssr_html(index_html, at, id, piece.as_ref(), self.origin.as_deref());
        let mut r = Response::new(Full::new(Bytes::from(html)));
        r.headers_mut().insert(header::CONTENT_TYPE, HeaderValue::from_static("text/html; charset=utf-8"));
        r.headers_mut().insert(header::CACHE_CONTROL, HeaderValue::from_static("no-cache"));
        Some(guarded(r))
    }

    async fn serve(self: Arc<Self>, peer: IpAddr, req: Request<Incoming>) -> Reply {
        let path = req.uri().path().to_string();
        if let Some((front, path)) = self.network(&path) {
            return front.clone().serve(path, peer, req).await;
        }
        if !matches!(*req.method(), Method::GET | Method::HEAD) {
            return guarded(refuse(StatusCode::METHOD_NOT_ALLOWED, "GET"));
        }
        if path == "/networks" {
            self.all().await
        } else if let Some(r) = self.studio_ssr(peer, req.headers(), &path).await {
            r
        } else {
            self.file(&path, req.headers())
        }
    }
}

/// Too much is asked for now, and may be asked again.
fn busy(why: &str) -> Reply {
    let mut r = refuse(StatusCode::TOO_MANY_REQUESTS, why);
    r.headers_mut().insert(header::RETRY_AFTER, HeaderValue::from_static("10"));
    r
}

fn passed(status: StatusCode, b: Bytes) -> Reply {
    let mut r = reply(status, Vec::new(), true);
    *r.body_mut() = Full::new(b);
    r
}

/// What a browser is told of a page of ours. The page's own policy is in its HTML.
fn guarded(mut r: Reply) -> Reply {
    const SAYS: [(HeaderName, &str); 5] = [
        (header::X_CONTENT_TYPE_OPTIONS, "nosniff"),
        (header::REFERRER_POLICY, "no-referrer"),
        (header::CONTENT_SECURITY_POLICY, "frame-ancestors 'none'"),
        (HeaderName::from_static("cross-origin-opener-policy"), "same-origin"),
        // With the one above, a worker may wait for the GPU (`dreggference/web/webgpu-prover`).
        (HeaderName::from_static("cross-origin-embedder-policy"), "require-corp"),
    ];
    for (k, v) in SAYS {
        r.headers_mut().insert(k, HeaderValue::from_static(v));
    }
    r
}

/// Pass the node's events on to everybody who listens, from one socket. What was looked at before an event may be otherwise after it, so nothing of that is kept.
async fn relay(f: Arc<Front>) {
    loop {
        let host = f.nodes.first().trim_start_matches("http://").to_string();
        if let Ok(tcp) = TcpStream::connect(&host).await
            && let Ok((mut ws, _)) = tokio_tungstenite::client_async(format!("ws://{host}/ws"), tcp).await
        {
            // The node pings every twenty seconds.
            while let Ok(Some(Ok(m))) = tokio::time::timeout(Duration::from_secs(60), ws.next()).await {
                if let Some(e) = m.to_text().ok().and_then(|t| serde_json::from_str(t).ok()) {
                    f.kept.lock().unwrap_or_else(|e| e.into_inner()).clear();
                    let _ = f.events.send(e);
                }
            }
        }
        tokio::time::sleep(Duration::from_secs(2)).await;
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
async fn listen_to_each<F>(listener: TcpListener, most: usize, each: impl Fn(IpAddr) -> usize, answer: impl Fn(IpAddr, Request<Incoming>) -> F + Clone + Send + Sync + 'static)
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
pub(crate) async fn listen<F>(listener: TcpListener, most: usize, answer: impl Fn(IpAddr, Request<Incoming>) -> F + Clone + Send + Sync + 'static)
where
    F: Future<Output = Reply> + Send + 'static,
{
    listen_to_each(listener, most, |_| usize::MAX, answer).await;
}

/// Serve until the process ends. It reads the web app, takes its address, gives up everything else ([`crate::confine`]), and only then listens to anybody.
pub fn run(c: FrontConfig) -> Result<(), String> {
    let plain = |u: &str| {
        let u = u.trim_end_matches('/').to_string();
        if u.starts_with("http://") { Ok(u) } else { Err(format!("{u}: a node on this machine or its private network, as http://<host>:<port>")) }
    };
    let mut also = vec![Also { at: String::new(), web_root: None, node: c.node, others: c.others, faucet: c.faucet, solana: c.solana, explorer: c.explorer, sequencer: c.sequencer, limits: c.limits }];
    also.extend(c.also);
    for (n, a) in also.iter_mut().enumerate() {
        a.node = plain(&a.node)?;
        for u in a.others.iter_mut().chain(&mut a.faucet).chain(&mut a.solana).chain(&mut a.explorer).chain(&mut a.sequencer) {
            *u = plain(u)?;
        }
        let name = a.at.strip_prefix('/').unwrap_or("");
        if n > 0 && (name.is_empty() || matches!(name, "node" | "networks" | "assets") || !name.bytes().all(|b| b.is_ascii_lowercase() || b == b'-')) {
            return Err(format!("{:?} is no place for a network: a / and a word of small letters", a.at));
        }
    }
    if also.iter().enumerate().any(|(n, a)| also[..n].iter().any(|b| b.at == a.at)) {
        return Err("two networks at one place".into());
    }
    let ports = also.iter().flat_map(|a| std::iter::once(&a.node).chain(&a.others).chain(&a.faucet).chain(&a.solana).chain(&a.explorer).chain(&a.sequencer)).map(|u| at(u).map(|a| a.port())).collect::<Result<Vec<_>, _>>()?;
    let confines = crate::confine::confines();
    // It stays up for as long as this runs.
    let (_running, stop) = watch::channel(false);
    for_strangers(&c.bind_addr, cfg!(debug_assertions))?;
    if let Some(o) = &c.public_origin
        && crate::studio_desk::origin_of(Some(o.as_str())).is_none()
    {
        return Err(format!("{o:?} is no origin: https://<host>, and a port if it has one"));
    }
    let first = Arc::new(site(&c.web_root)?);
    let apps = also.iter().map(|a| Ok((a.at.clone(), match &a.web_root { Some(root) => Arc::new(site(root)?), None => first.clone() }))).collect::<Result<Vec<_>, String>>()?;
    let listener = std::net::TcpListener::bind(&c.bind_addr).and_then(|l| l.set_nonblocking(true).map(|()| l)).map_err(|e| format!("{}: {e}", c.bind_addr))?;
    crate::confine::may_listen(listener.local_addr().map_err(|e| e.to_string())?.ip(), &c.behind, confines)?;
    if confines {
        crate::confine::confine(&ports)?;
    } else {
        eprintln!("not confined, for this system has no Landlock 4 (Linux 6.7): it serves this machine alone");
    }
    eprintln!("serving {} files and {} at http://{}", apps.iter().map(|(_, a)| a.len()).sum::<usize>(), also.iter().map(|a| a.node.as_str()).collect::<Vec<_>>().join(" and "), c.bind_addr);
    let http = reqwest::Client::builder().connect_timeout(Duration::from_secs(2)).no_proxy().build().map_err(|e| e.to_string())?;
    let sockets: usize = also.iter().map(|a| 2 * a.limits.all_sockets).sum();
    let networks = also.into_iter().map(|a| {
        let front = Front::new(&a, &c.behind, http.clone(), stop.clone());
        (a.at, Arc::new(front))
    });
    let site = Arc::new(Site { apps, networks: networks.collect(), origin: c.public_origin.clone() });
    tokio::runtime::Builder::new_multi_thread().enable_all().build().map_err(|e| format!("tokio: {e}"))?.block_on(async {
        let listener = TcpListener::from_std(listener).map_err(|e| e.to_string())?;
        for (_, f) in &site.networks {
            f.nodes.watch();
            tokio::spawn(relay(f.clone()));
        }
        // Everybody's connections come from a proxy of ours, if there is one, and the address that asks is known with the request.
        let behind = c.behind.clone();
        let each = move |who| if behind.iter().any(|b| known_as(*b) == who) { usize::MAX } else { CONNECTIONS };
        listen_to_each(listener, ROOM + sockets, each, move |from, req| site.clone().serve(from, req)).await;
        Ok(())
    })
}

/// The address in a URL of the configuration: numbers, since a confined process can look up no name.
fn at(url: &str) -> Result<SocketAddr, String> {
    url.trim_start_matches("http://").parse().map_err(|_| format!("{url}: http://<IP address>:<port>"))
}

/// Whether a build may stand before strangers at `bind`. One with debug assertions, as `cargo test`, `cargo build` and the test profile make it, stops at checks that are for its
/// authors, and it is slow; such a build serves this machine alone. The nodes behind are of the same build.
fn for_strangers(bind: &str, debug: bool) -> Result<(), String> {
    let here = bind.parse::<std::net::SocketAddr>().map_or(bind.starts_with("localhost:"), |a| a.ip().is_loopback());
    if debug && !here {
        return Err(format!("{bind}: this is a test build, with debug assertions. Build what others use with `cargo build --release --locked -p solana-squared-node`, or serve this machine alone, at 127.0.0.1"));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::onion::OnionRequest;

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
        let big = OnionRequest { body: vec![0; MOST + 1], ..request("/swap") };
        assert_eq!(limits.admit(a, &big).err().unwrap().status(), StatusCode::PAYLOAD_TOO_LARGE);
    }

    #[test]
    fn a_test_build_serves_its_own_machine_alone() {
        for (bind, here) in [("127.0.0.1:47931", true), ("[::1]:80", true), ("localhost:80", true), ("0.0.0.0:80", false), ("100.64.0.7:47931", false), ("example.org:80", false)] {
            assert_eq!(for_strangers(bind, true).is_ok(), here, "{bind}");
            assert!(for_strangers(bind, false).is_ok(), "{bind}");
        }
    }

    /// Everything that the wallet asks of a node goes by here on a public site: a path that it names and this does not pass is a button that fails there and works on a developer's
    /// own network. The paths are read out of the wallet's `Node`.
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
                let steps: &[&str] = if path.starts_with("/layers/trips/<id>/<step>") { &["down", "count", "touch", "vanish", "home"] } else { &["fill", "expire"] };
                for step in steps {
                    let path = path.split('?').next().unwrap().replace("<step>", step).replace("<id>", "0123456789abcdef").replace("<64 hex>", &"ab".repeat(32)).replace("<100 hex>", &"ab".repeat(50));
                    let path = path.replace("<number>/<", "1/<").replace("<number>", "1").replace("<n>", "1").replace("<from>", "1").replace("<text>", "1").replace("<account>", &solana_address::Address::new_from_array([7; 32]).to_string()).replace("<lamports>", "1");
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
        assert!(!accepts(vec![pay]));
        assert!(!accepts(vec![order.clone(), order.clone()]));
        assert!(!accepts(vec![order, AcrossProof::Book("00".into())]));
        assert!(!accepts(vec![AcrossProof::Mosaic("04".into())]));
    }

    #[test]
    fn strangers_get_what_is_named_and_nothing_else() {
        let k = "ab".repeat(32);
        let submit = "/names/v2/submit";
        assert!(looks("/names/v2") && !takes("/names/v2"));
        assert!(takes(submit) && !looks(submit));
        assert_eq!(post_limit(submit), oblivious_naming::MAX_TX_BYTES);
        assert!(acts(submit, br#"{"op":"register","record":"aa","signature":"bb","attestation":"cc"}"#).is_ok());
        assert!(acts(submit, br#"{"op":"register","record":"aa","signature":"bb","extra":true}"#).is_err());
        assert!(acts(submit, br#"{"op":"configure"}"#).is_err());
        for p in ["/names/v2/", "/names/v2/submit/", "/names/v2/toprf", "/names/v2/release/00",
                  "/names/v2/blame/00", "/names/v2/approval/00", "/names/v2/escrow/00"] {
            assert!(!looks(p) && !takes(p), "{p}");
        }
        for p in ["/network", "/manifest", "/state", "/bounties", "/pool/buckets", "/status", "/next", "/faucet", "/names", "/names/whole", "/names/tables", "/names/letters/0", "/studio", "/studio/whole", &format!("/studio/proof/{}", "ab".repeat(50)), "/child/0", "/layers", "/layers/trips/0123456789abcdef", "/light/batch/0", &format!("/light/account/{k}")] {
            assert!(looks(p), "{p}");
        }
        for p in ["/bounties/", "/bounties/fund", "/child/", "/child/00", "/layers/", "/layers/trips/", "/layers/trips/zz", "/peer", "/rpc", "/names/", "/names/key", "/names/letters/x", "/studio/", "/studio/proof/", "/studio/proof/../names", "/metrics", "/ready", "/v1/prover/lease", "/ticket-keys", "/", "", "/network/", "//network", "/light/batch/", "/light/batch/-1", "/light/batch/1/../2", "/light/account/zz", &format!("/light/account/{k}/x")] {
            assert!(!looks(p), "{p}");
        }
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
        assert!(looks("/markets") && !looks("/markets/quote") && acts("/market", b"{}").is_ok());
        assert!(acts("/submit", br#"{"kind":"transfer_or_exit","lamports":1}"#).is_ok() && acts("/submit", br#"{"kind":"shield","notes":[]}"#).is_ok() && acts("/submit", br#"{"kind":"name","tx_hex":""}"#).is_ok() && acts("/submit", br#"{"kind":"piece","given_hex":""}"#).is_ok());
        for p in ["/credentials", "/credentials/tree", "/credentials/sets"] {
            assert!(looks(p) && acts(p, b"{}").is_err(), "{p}");
        }
        for p in ["/credentials/enroll", "/credentials/claim", "/credentials/vote"] {
            assert!(!looks(p) && acts(p, b"{}").is_ok(), "{p}");
        }
        // The faucet's own question, and what is not there.
        for p in ["/credentials/check", "/credentials/", "/credentials/tree/0", "/credentials/journal"] {
            assert!(!looks(p) && acts(p, b"{}").is_err(), "{p}");
        }
        // What the rules name has a way through, and what they do not has none.
        for p in ["/submit", "/swap", "/swap/keeper", "/flow-settle", "/renew", "/exit", "/faucet", "/improve", "/improve/check", "/quote", "/solana", "/names/key", "/names/ask"] {
            assert!(takes(p), "{p}");
        }
        for p in ["/rpc", "/peer", "/v1/prover/submit", "/improve/", "/watchtower/preconf", "/pool/buckets"] {
            assert!(!takes(p), "{p}");
        }
        assert!(["/layers/trips", "/layers/orders", "/layers/trips/0123456789abcdef/vanish", "/layers/orders/0123456789abcdef/fill"].iter().all(|p| acts(p, b"").is_ok()));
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
        for (p, b) in [("/submit", r#"{"kind":"treasury_create"}"#), ("/submit", r#"{"kind":"shielded_faucet"}"#), ("/submit", "[]"), ("/rpc", "{}"), ("/peer", "{}"), ("/v1/prover/submit", "{}"), ("/layers", ""), ("/layers/trips/0123456789abcdef", ""), ("/layers/trips/../down", ""), ("/layers/orders/0123456789abcdef/down", "")] {
            assert!(acts(p, b.as_bytes()).is_err(), "{p} {b}");
        }
    }

    #[tokio::test]
    async fn a_network_has_its_own_place() {
        assert_eq!((under("", "/node/state"), under("/programs", "/programs/node/state")), (Some("/state"), Some("/state")));
        for (at, p) in [("", "/programs/node/state"), ("", "/nodes"), ("", "/node.txt"), ("/programs", "/node/state"), ("/programs", "/programs"), ("/programs", "/programsnode/state")] {
            assert_eq!(under(at, p), None, "{at} {p}");
        }

        // Echo what the sequencer actually receives, including the exact query the prover signed.
        let upstream = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let to = format!("http://{}", upstream.local_addr().unwrap());
        tokio::spawn(listen(upstream, 8, |_, req| async move {
            let target = req.uri().path_and_query().unwrap();
            reply(StatusCode::OK, format!("{} {target}", req.method()).into_bytes(), false)
        }));
        let a = Also { at: String::new(), web_root: None, node: to.clone(), others: vec![], faucet: None, solana: None, explorer: None, sequencer: Some(to), limits: Limits::default() };
        let (_running, stop) = watch::channel(false);
        let http = reqwest::Client::builder().no_proxy().timeout(Duration::from_secs(5)).build().unwrap();
        let mounts = ["", "/play", "/nodewest", "/nodes"];
        let networks = mounts.map(|at| (at.to_owned(), Arc::new(Front::new(&a, &[], http.clone(), stop.clone())))).into();
        let site = Arc::new(Site { apps: vec![], networks, origin: None });
        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        tokio::spawn(listen(listener, 8, move |from, req| site.clone().serve(from, req)));
        for at in mounts {
            for (method, target) in [(Method::GET, "/v1/prover/lease?book=a%2Fb&wait_ms=1&book=x+y"), (Method::POST, "/v1/prover/submit")] {
                let req = http.request(method.clone(), format!("http://{addr}{at}/node{target}")).header(header::AUTHORIZATION, "test");
                let r = req.send().await.unwrap();
                assert_eq!(r.status(), StatusCode::OK, "{at} {target}");
                assert_eq!(r.bytes().await.unwrap().as_ref(), format!("{method} {target}").as_bytes(), "{at}");
            }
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

    /// Whoever sends slowly, or says that much will come, has its own share of the room and no more; and what it had is there again when it ends.
    #[tokio::test(flavor = "multi_thread")]
    async fn slow_senders_leave_room_for_the_others() {
        use tokio::io::{AsyncReadExt as _, AsyncWriteExt as _};
        let ours = IpAddr::from([127, 0, 0, 1]);
        // Nobody listens there: a request that is let through is answered with 502.
        let a = Also { at: String::new(), web_root: None, node: "http://127.0.0.1:9".into(), others: vec![], faucet: None, solana: None, explorer: None, sequencer: None, limits: Limits::default() };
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
        let a = Also { at: String::new(), web_root: None, node: format!("http://{at}"), others: vec![], faucet: None, solana: None, explorer: None, sequencer: None, limits: Limits::default() };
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

    #[test]
    fn who_asks_is_a_proxys_word_only_where_it_is_ours() {
        let (proxy, stranger) = (IpAddr::from([100, 64, 0, 3]), IpAddr::from([8, 8, 8, 8]));
        let mut h = HeaderMap::new();
        h.insert("x-forwarded-for", HeaderValue::from_static("1.1.1.1, 2.2.2.2"));
        assert_eq!(who(proxy, &h, &[proxy]), IpAddr::from([2, 2, 2, 2]), "what the proxy added, and not what it was told");
        assert_eq!(who(stranger, &h, &[proxy]), stranger);
        assert_eq!(who(proxy, &HeaderMap::new(), &[proxy]), proxy);
        let six = |s: &str| known_as(s.parse().unwrap());
        assert_eq!(six("2001:db8:1:2:3::4"), six("2001:db8:1:2::9"));
        assert_ne!(six("2001:db8:1:2::1"), six("2001:db8:1:3::1"));
        assert_eq!(six("::ffff:9.9.9.9"), IpAddr::from([9, 9, 9, 9]));
    }

    #[test]
    fn a_site_is_the_files_it_had_at_the_start() {
        let dir = tempfile::tempdir().unwrap();
        assert!(site(dir.path()).is_err());
        std::fs::write(dir.path().join("index.html"), "x").unwrap();
        std::fs::create_dir(dir.path().join("assets")).unwrap();
        std::fs::write(dir.path().join("assets/a.wasm"), "y").unwrap();
        #[cfg(unix)]
        std::os::unix::fs::symlink("/etc/hosts", dir.path().join("hosts")).unwrap();
        let s = site(dir.path()).unwrap();
        let mut names: Vec<_> = s.keys().map(String::as_str).collect();
        names.sort_unstable();
        assert_eq!(names, ["/assets/a.wasm", "/index.html"]);
        assert_eq!(s["/assets/a.wasm"].mime, "application/wasm");
        // Whoever asks for a part of the site by its path is sent to it in the app. A file that is not here is not. A path is written back only if it has nothing that means something in an address.
        let file = |body: &'static str| File { mime: "text/html; charset=utf-8", body: Bytes::from_static(body.as_bytes()), br: None };
        let play = HashMap::from([("/index.html".to_string(), file("of the playground")), ("/assets/b.js".to_string(), file("b"))]);
        let here = Site { apps: vec![(String::new(), Arc::new(s)), ("/play".into(), Arc::new(play))], networks: vec![], origin: None };
        let says = |path: &str| { let r = here.file(path, &HeaderMap::new()); (r.status().as_u16(), r.headers().get(header::LOCATION).map(|l| l.to_str().unwrap().to_string())) };
        for (path, to) in [("/explorer", "/#/explorer"), ("/ledger/12", "/#/ledger/12"), ("/play", "/play/"), ("/play/ledger/12", "/play/#/ledger/12"), ("/playing", "/#/playing"), ("//evil", "/#/evil")] {
            assert_eq!(says(path), (307, Some(to.to_string())), "{path}");
        }
        for path in ["/assets/b.wasm", "/robots.txt", "/play/assets/a.wasm", "/assets/b.js", "/a%0d%0ab", "/a?b"] {
            assert_eq!(says(path), (404, None), "{path}");
        }
        // Each place has the page of its own network, and what is under a digest there is kept as at the first.
        let (at, app, path) = here.app("/play/assets/b.js").unwrap();
        assert_eq!((at, app.len(), path), ("/play", 2, "/assets/b.js"));
        for path in ["/", "/assets/a.wasm", "/play/", "/play/assets/b.js"] {
            let r = here.file(path, &HeaderMap::new());
            assert_eq!((r.status(), r.headers()[header::CACHE_CONTROL].to_str().unwrap().contains("immutable")), (StatusCode::OK, path.contains("/assets/")), "{path}");
        }
    }

    #[tokio::test]
    async fn a_file_goes_out_under_brotli_to_whoever_takes_it() {
        let dir = tempfile::tempdir().unwrap();
        for (name, body) in [("index.html", "x"), ("a.wasm", "plain"), ("a.wasm.br", "packed"), ("alone.br", "z")] {
            std::fs::write(dir.path().join(name), body).unwrap();
        }
        let s = Site { apps: vec![(String::new(), Arc::new(site(dir.path()).unwrap()))], networks: vec![], origin: None };
        let get = async |path: &str, takes: &str| {
            let mut h = HeaderMap::new();
            h.insert(header::ACCEPT_ENCODING, HeaderValue::from_str(takes).unwrap());
            let r = s.file(path, &h);
            let says = |n: HeaderName| r.headers().get(n).map(|v| v.to_str().unwrap().to_string());
            let (encoding, vary, mime) = (says(header::CONTENT_ENCODING), says(header::VARY), says(header::CONTENT_TYPE));
            (r.status().as_u16(), encoding, vary, mime, r.into_body().collect().await.unwrap().to_bytes())
        };
        let (vary, wasm) = (Some("accept-encoding".to_string()), Some("application/wasm".to_string()));
        assert_eq!(get("/a.wasm", "gzip, deflate, br;q=0.9, zstd").await, (200, Some("br".into()), vary.clone(), wasm.clone(), "packed".into()));
        for takes in ["gzip", "br;q=0", ""] {
            assert_eq!(get("/a.wasm", takes).await, (200, None, vary.clone(), wasm.clone(), "plain".into()));
        }
        assert_eq!(get("/index.html", "br").await.1, None);
        assert_eq!(get("/a.wasm.br", "br").await.0, 404);
        assert_eq!(get("/alone.br", "br").await.0, 200);
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn studio_routes_show_a_shown_piece_and_nothing_of_a_private_one() {
        use panzk_zkvm::solana_squared::collection::{CANVAS_WORDS, Record};
        use crate::studio_desk::StoredPiece;

        let make_piece = |number: u64, kind: u8, shown: bool, tint: u64| {
            let mut canvas = Box::new([0u64; CANVAS_WORDS]);
            for word in canvas.iter_mut().take(16) {
                *word = 0xFF88_4422_FF22_66CC ^ tint;
            }
            let record = Record {
                kind,
                art: [0x41u8.wrapping_add(number as u8); 50],
                traits: [0x51; 50],
                cipher: [0x61u8.wrapping_add(number as u8); 50],
                content: [0x71; 50],
                shown,
                holder: [0x81; 50],
                moves: 0,
            };
            StoredPiece::new(number, [0x31u8.wrapping_add(number as u8); 50], record, canvas)
        };
        let shown = make_piece(0, 0, true, 0);
        // The same piece with another canvas: another name, and another picture.
        // All indices are zero. The low word is the colour actually used by those pixels.
        let repainted = make_piece(0, 0, true, 0xFF);
        let private = make_piece(1, 2, false, 0);
        let other = make_piece(3, 1, true, 0);
        assert_ne!(shown.content_id, repainted.content_id);

        let ours = IpAddr::from([127, 0, 0, 1]);
        let node_listener = TcpListener::bind((ours, 0)).await.unwrap();
        let node_addr = node_listener.local_addr().unwrap();
        // A node that answers as it should for the shown piece, and that for three ids answers what it must not: a private piece's bytes, a
        // piece that was not asked for, and bytes that are no piece.
        let answers: Arc<Vec<(String, Bytes)>> = Arc::new(vec![
            ("/studio/piece/0".into(), shown.to_bytes().into()),
            (format!("/studio/piece/{}", shown.content_id), shown.to_bytes().into()),
            (format!("/studio/piece/{}", &shown.content_id[..16]), shown.to_bytes().into()),
            (format!("/studio/piece/{}", repainted.content_id), repainted.to_bytes().into()),
            ("/studio/piece/1".into(), private.to_bytes().into()),
            (format!("/studio/piece/{}", private.content_id), private.to_bytes().into()),
            ("/studio/piece/2".into(), other.to_bytes().into()),
            ("/studio/piece/4".into(), Bytes::from_static(b"no piece")),
        ]);
        tokio::spawn(listen(node_listener, 16, move |_, req| {
            let (path, answers) = (req.uri().path().to_string(), answers.clone());
            async move {
                match answers.iter().find(|(at, _)| *at == path) {
                    Some((_, b)) => passed(StatusCode::OK, b.clone()),
                    None => refuse(StatusCode::NOT_FOUND, "not here"),
                }
            }
        }));

        let dir = tempfile::tempdir().unwrap();
        std::fs::write(
            dir.path().join("index.html"),
            "<!doctype html><html><head><meta property=\"og:title\" content=\"Old\"><title>Solana²</title><link rel=\"icon\" href=\"./solana2.svg\"><link rel=\"stylesheet\" href=\"./assets/main.css\"></head><body><div id=\"app\"></div><script type=\"module\" src=\"./assets/main.js\"></script></body></html>",
        )
        .unwrap();
        let a = Also { at: String::new(), web_root: None, node: format!("http://{node_addr}"), others: vec![], faucet: None, solana: None, explorer: None, sequencer: None, limits: Limits::default() };
        let (_running, stop) = watch::channel(false);
        let front = Arc::new(Front::new(&a, &[], reqwest::Client::builder().no_proxy().build().unwrap(), stop));
        let site = Arc::new(Site { apps: vec![(String::new(), Arc::new(site(dir.path()).unwrap()))], networks: vec![(String::new(), front.clone())], origin: None });
        let get = |site: Arc<Site>, path: String| async move {
            let r = site.studio_ssr(ours, &HeaderMap::new(), &path).await.unwrap();
            let (status, cache) = (r.status(), r.headers()[header::CACHE_CONTROL].to_str().unwrap().to_string());
            (status, cache, r.into_body().collect().await.unwrap().to_bytes())
        };
        let page = |b: Bytes| String::from_utf8(b.to_vec()).unwrap();

        // A shown piece: its page by its name, and its picture.
        let (status, cache, body) = get(site.clone(), format!("/studio/{}", shown.content_id)).await;
        let html = page(body);
        assert_eq!((status, cache.as_str()), (StatusCode::OK, "no-cache"));
        assert!(html.contains("property=\"og:title\" content=\"Agate #0 — Solana² ZK Studio\"") && !html.contains("Old"));
        assert!(html.contains(&format!("property=\"og:image\" content=\"/studio/{}.png\"", shown.content_id)));
        assert!(html.contains("name=\"solana2-route\" content=\"studio/0\"") && html.contains("href=\"/solana2.svg\"") && html.contains("src=\"/assets/main.js\""));

        // The picture under the piece's name may be kept for good. Under its number, or the beginning of its name, it may not.
        let (status, cache, by_name) = get(site.clone(), format!("/studio/{}.png", shown.content_id)).await;
        assert_eq!((status, cache.as_str()), (StatusCode::OK, "public, max-age=86400, immutable"));
        assert!(by_name.starts_with(b"\x89PNG\r\n\x1a\n"));
        for id in ["0".to_string(), shown.content_id[..16].to_string()] {
            let (status, cache, by_other) = get(site.clone(), format!("/studio/{id}.png")).await;
            assert_eq!((status, cache.as_str(), &by_other), (StatusCode::OK, "no-cache", &by_name), "{id}");
        }
        // Another canvas is another name and another picture: the one that was kept is not shown for it.
        let (status, cache, new_picture) = get(site.clone(), format!("/studio/{}.png", repainted.content_id)).await;
        assert_eq!((status, cache.as_str()), (StatusCode::OK, "public, max-age=86400, immutable"));
        assert!(new_picture != by_name, "the changed palette entry must change the rendered image");
        assert_eq!(front.studio_pngs.lock().unwrap().len(), 2);

        // A private piece, of which this node even answers the bytes: no picture, and a page that says nothing of it.
        for id in ["1".to_string(), private.content_id.clone()] {
            let (status, _, _) = get(site.clone(), format!("/studio/{id}.png")).await;
            assert_eq!(status, StatusCode::NOT_FOUND, "{id}");
            let (status, cache, body) = get(site.clone(), format!("/studio/{id}")).await;
            let html = page(body);
            assert_eq!((status, cache.as_str()), (StatusCode::OK, "no-cache"));
            assert!(!html.contains("og:image") && !html.contains("Weave") && !html.contains("#1") && html.contains(&format!("name=\"solana2-route\" content=\"studio/{id}\"")), "{id}");
            assert!(!html.contains(&hex::encode(private.record.art)) && !html.contains(&hex::encode(private.record.cipher)) && !html.contains(&hex::encode(private.process)));
        }
        // A piece that was not asked for, and bytes that are no piece, are not taken either.
        for id in ["2", "4"] {
            assert_eq!(get(site.clone(), format!("/studio/{id}.png")).await.0, StatusCode::NOT_FOUND, "{id}");
            assert!(page(get(site.clone(), format!("/studio/{id}")).await.2).contains("Solana² ZK Generative Studio"), "{id}");
        }
        assert_eq!(front.studio_pngs.lock().unwrap().len(), 2);

        // With an origin, the page's address and its picture's are whole.
        let placed = Arc::new(Site { apps: vec![(String::new(), Arc::new(super::site(dir.path()).unwrap()))], networks: vec![(String::new(), front)], origin: Some("https://solana2.example".into()) });
        let html = page(get(placed, "/studio/0".into()).await.2);
        assert!(html.contains(&format!("property=\"og:image\" content=\"https://solana2.example/studio/{}.png\"", shown.content_id)));
        assert!(html.contains(&format!("property=\"og:url\" content=\"https://solana2.example/studio/{}\"", shown.content_id)));
    }
}
