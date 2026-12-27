// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared layers`: a process beside a network on which a visitor tries what goes on between ledgers.
//!
//! * [`trips`]: an account of a Solana program that goes from Solana into the network, from there into a child of it ([`crate::child`]), and home, also when whoever collects the child's
//!   messages is gone;
//! * [`swaps`]: one step in two networks that know nothing of each other;
//! * [`orders`]: an order from an Ethereum chain, filled by a deposit in the vault or expired, and the calls that its escrow there takes.
//!
//! It holds one key of its own, which holds the travelling accounts and pays for everything, so nobody's wallet is asked for anything. Before each act it looks that this key has enough
//! ([`Desk::provided`]), and what a visitor's order deposits it takes back ([`orders`]). What it does with the network anybody could do: it sends messages to its gateway and transactions to
//! L1. The gateway passes `/layers` on to it when the manifest names it (`layers_url`).

mod orders;
mod swaps;
pub(crate) use swaps::proof_vaults;
mod trips;

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::{Arc, Mutex, MutexGuard};
use std::time::{Duration, Instant};

use ed25519_dalek::{Signer as _, SigningKey};
use http_body_util::{BodyExt as _, Limited};
use hyper::body::Incoming;
use hyper::{Method, Request, StatusCode};
use panzk_zkvm::solana_squared::evidence::{Chain, Instruction, message};
use panzk_zkvm::solana_squared::solana_key;
use serde_json::{Value, json};
use solana_instruction::Instruction as L1Instruction;
use solana_keypair::Keypair;

use crate::book::Env;
use crate::child::Child;
use crate::config::NetworkManifest;
use crate::l1::{L1Adapter as _, L1Rpc as _, SolanaRpcL1Client};
use crate::net::{Reply, refuse, reply};
use crate::wire::{MempoolAction, SignedMessage};

pub struct LayersOptions {
    pub network: PathBuf,
    pub key_file: PathBuf,
    pub bind_addr: String,
}

/// What the key has on L1 and in the network's ledger when it was last provided for. It is provided for again below half of either.
const ABOVE: u64 = 100_000_000_000;
const HERE: u64 = 10_000_000_000;
/// The least it acts with on L1 when L1 gives it no more: some of the largest acts, with their rent.
const ENOUGH: u64 = 1_000_000_000;
/// Visitors remembered at once.
const MOST: usize = 256;
/// How long a batch may take to have what was sent to it.
const PATIENCE: Duration = Duration::from_secs(120);

struct Desk {
    m: NetworkManifest,
    node: String,
    l1: SolanaRpcL1Client,
    key: SigningKey,
    me: [u8; 32],
    chain: Chain,
    child: Child,
    trips: Mutex<trips::Trips>,
    orders: Mutex<BTreeMap<String, orders::Kept>>,
    /// The orders that were filled and whose lamports are to come back.
    out: Mutex<Vec<orders::Out>>,
    swaps: Mutex<swaps::Swaps>,
    /// One batch of the child at a time, and one transaction on L1.
    settles: Mutex<()>,
    sends: Mutex<()>,
    /// One look at the key's own money at a time.
    provides: Mutex<()>,
}

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

fn hex32(b: [u8; 32]) -> String {
    hex::encode(b)
}

/// A number that is no other's, to tell messages apart.
fn fresh() -> Result<u64, String> {
    Ok(u64::from_le_bytes(crate::cli::fresh_secret()?[..8].try_into().expect("8 bytes")))
}

/// A visitor's name for what was made for them.
fn fresh_name() -> Result<String, String> {
    Ok(hex::encode(&crate::cli::fresh_secret()?[..8]))
}

fn text<'a>(v: &'a Value, of: &str) -> Result<&'a str, String> {
    v[of].as_str().ok_or_else(|| format!("no {of}"))
}

impl Desk {
    /// Ask the network's gateway.
    fn ask(&self, path: &str, body: Option<&Value>) -> Result<Value, String> {
        let url = format!("{}{path}", self.node);
        let r = ureq::request(if body.is_some() { "POST" } else { "GET" }, &url).timeout(Duration::from_secs(60));
        let sent = match body {
            Some(b) => r.set("Content-Type", "application/json").send_string(&b.to_string()),
            None => r.call(),
        };
        let mut v: Value = match sent {
            Ok(r) | Err(ureq::Error::Status(_, r)) => r.into_json().map_err(|e| format!("the network: {e}"))?,
            Err(e) => return Err(format!("the network: {e}")),
        };
        v.get_mut("ok").map(Value::take).ok_or_else(|| v["error"].as_str().unwrap_or("the network does not answer").to_owned())
    }

    fn submit(&self, a: &MempoolAction) -> Result<u64, String> {
        let body = serde_json::to_value(a).map_err(|e| e.to_string())?;
        let v = self.ask("/submit", Some(&body))?;
        v["seq"].as_u64().or_else(|| v["seq"].as_str()?.parse().ok()).ok_or("the network gave no receipt".into())
    }

    fn until<T>(&self, what: &str, mut f: impl FnMut() -> Result<Option<T>, String>) -> Result<T, String> {
        let begun = Instant::now();
        loop {
            // A node that is busy is asked again.
            let e = match f() {
                Ok(Some(x)) => return Ok(x),
                Ok(None) => String::new(),
                Err(e) => e,
            };
            if begun.elapsed() > PATIENCE {
                return Err(format!("{what}: not within {} seconds. {e}", PATIENCE.as_secs()));
            }
            std::thread::sleep(Duration::from_millis(150));
        }
    }

    /// A message for the ledger `of`, paid for and signed by the key here.
    fn signed(&self, of: &Chain, instructions: &[Instruction]) -> Result<SignedMessage, String> {
        let m = message(of, fresh()?, &self.me, instructions);
        Ok(SignedMessage { signatures_hex: vec![hex::encode(self.key.sign(&m).to_bytes())], message_hex: hex::encode(m) })
    }

    /// A transaction on L1, which the key here pays for.
    fn on_l1(&self, instructions: &[L1Instruction], also: &[&Keypair]) -> Result<u64, String> {
        let me = Keypair::new_from_array(self.key.to_bytes());
        let mut all = instructions.to_vec();
        all.push(solana_compute_budget_interface::ComputeBudgetInstruction::set_compute_unit_limit(400_000));
        let m = solana_message::Message::new_with_blockhash(&all, Some(&solana_signer::Signer::pubkey(&me)), &self.l1.rpc.latest_blockhash()?);
        let by: Vec<&Keypair> = std::iter::once(&me).chain(also.iter().copied()).collect();
        let tx = solana_transaction::versioned::VersionedTransaction::try_new(solana_message::VersionedMessage::Legacy(m), &by).map_err(|e| e.to_string())?;
        Ok(self.l1.rpc.submit(&tx)?)
    }

    /// Have the key here hold enough to pay with, on both sides. Asked before each act that spends, so that visitors cannot use it up for the next one.
    fn provided(&self) -> Result<(), String> {
        let _one = lock(&self.provides);
        let above = self.l1.balance(&self.me)?;
        if above < ABOVE / 2 {
            if let Err(e) = self.l1.airdrop_rpc(&self.me, ABOVE) {
                if above < ENOUGH {
                    return Err(format!("this process pays with test lamports, and L1 gives none: {e}"));
                }
            }
        }
        let here = || self.lamports(&self.me);
        if self.until("the network to answer", || here().map(Some))? < HERE / 2 {
            {
                let _one = lock(&self.sends);
                self.l1.deposit(HERE, &solana_key(&self.me), None)?;
            }
            self.until("the deposit", || Ok((here()? >= HERE / 2).then_some(())))?;
        }
        Ok(())
    }

    /// What an account of the network's ledger has.
    fn lamports(&self, of: &[u8; 32]) -> Result<u64, String> {
        let v = self.ask(&format!("/light/account/{}", hex32(*of)), None)?;
        if v.is_null() { Ok(0) } else { text(&v, "lamports")?.parse().map_err(|e| format!("lamports: {e}")) }
    }

    /// The same, and the child opened.
    fn ready(&self) -> Result<(), String> {
        self.provided()?;
        if self.ask("/child/0", None).is_err() {
            let none = crate::child::Kept::new().ledger.root();
            self.submit(&MempoolAction::CreateAccount { vk: self.child.vk, commitment: none, number: 0, signer_pubkey_hex: None })?;
            self.until("the child's account", || self.ask("/child/0", None).map(Some))?;
        }
        Ok(())
    }

    fn overview(&self) -> Result<Value, String> {
        let child = self.ask("/child/0", None)?;
        Ok(json!({
            "child": {
                "number": 0, "address": child["address"], "batches": child["batches"], "lamports": child["lamports"], "commitment": child["commitment"],
                "accounts": child["accounts"].as_array().map_or(0, Vec::len), "chain": hex::encode(self.child.of.digest()), "waiting": lock(&self.trips).waiting.len(),
            },
            "programs": self.m.programs.iter().map(|p| p.address_hex.clone()).collect::<Vec<_>>(),
            "holder": hex32(self.me),
            "vault": hex32(self.l1.vault_address),
        }))
    }

    fn answer(&self, method: &Method, path: &str, body: &[u8]) -> Result<Value, String> {
        let asked = || if body.is_empty() { Ok(Value::Null) } else { serde_json::from_slice::<Value>(body).map_err(|e| format!("the request: {e}")) };
        let parts: Vec<&str> = path.trim_matches('/').split('/').collect();
        match (method == Method::POST, &parts[..]) {
            (false, ["layers"]) => self.overview(),
            (true, ["layers", "trips"]) => self.begin(),
            (false, ["layers", "trips", id]) => self.trip(id),
            (true, ["layers", "trips", id, what]) => self.go(id, what, &asked()?),
            (true, ["layers", "swaps"]) => self.swap(&asked()?),
            (false, ["layers", "swaps", id]) => self.swap_seen(id),
            (true, ["layers", "swaps", id, "next"]) => self.swap_next(id),
            (true, ["layers", "orders"]) => self.order(&asked()?),
            (false, ["layers", "orders", id]) => self.seen(id),
            (true, ["layers", "orders", id, what]) => self.close(id, what),
            _ => Err("no such thing here".into()),
        }
    }

    async fn serve(self: Arc<Self>, req: Request<Incoming>) -> Reply {
        let (method, path) = (req.method().clone(), req.uri().path().to_owned());
        if method == Method::OPTIONS {
            return reply(StatusCode::NO_CONTENT, Vec::new(), true);
        }
        if path == "/health" {
            return reply(StatusCode::OK, b"{\"ok\":{\"status\":\"ready\"}}".to_vec(), true);
        }
        let Ok(Ok(body)) = tokio::time::timeout(Duration::from_secs(10), Limited::new(req.into_body(), 4096).collect()).await else {
            return refuse(StatusCode::BAD_REQUEST, "a body that is no request");
        };
        let body = body.to_bytes();
        match tokio::task::spawn_blocking(move || self.answer(&method, &path, &body)).await.unwrap_or_else(|e| Err(e.to_string())) {
            Ok(v) => reply(StatusCode::OK, json!({ "ok": v }).to_string().into_bytes(), true),
            Err(e) => refuse(StatusCode::BAD_REQUEST, &e),
        }
    }
}

/// Serve until the process ends.
pub async fn run(o: LayersOptions) -> Result<(), String> {
    let m = NetworkManifest::load(&o.network)?;
    let desk = tokio::task::spawn_blocking(move || {
        let key = crate::config::load_ed25519_signing_key(&o.key_file)?;
        let env = Env::new(&m, None, &std::env::temp_dir())?;
        let (chain, child) = (env.solana.clone().ok_or("this network runs no Solana programs, so no account of one travels")?, env.child(0)?);
        let l1 = SolanaRpcL1Client::from_manifest(&m, Some(&o.key_file), None)?;
        let node = m.light_client_url.trim_end_matches('/').to_string();
        let me = key.verifying_key().to_bytes();
        let d = Desk { m, node, l1, key, me, chain, child, trips: Mutex::default(), orders: Mutex::default(), out: Mutex::default(), swaps: Mutex::default(), settles: Mutex::new(()), sends: Mutex::new(()), provides: Mutex::new(()) };
        Ok::<_, String>((Arc::new(d), o.bind_addr))
    });
    let (desk, at) = desk.await.map_err(|e| e.to_string())??;
    let listener = tokio::net::TcpListener::bind(&at).await.map_err(|e| format!("{at}: {e}"))?;
    let d = desk.clone();
    tokio::task::spawn_blocking(move || d.ready()).await.map_err(|e| e.to_string())??;
    eprintln!("what goes on between layers is at http://{at}/layers");
    let d = desk.clone();
    std::thread::spawn(move || d.collect());
    let d = desk.clone();
    std::thread::spawn(move || d.take_back());
    crate::front::listen(listener, 64, move |_, req| desk.clone().serve(req)).await;
    Ok(())
}
