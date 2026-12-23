// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared faucet`: test lamports for whoever asks, on a network whose ledger begins with none.
//!
//! It is a process of its own with a key of its own, so what a stranger can take from the network by it is what that key has. It pays an account that is in
//! the ledger under a key, once, and only so much in a day: one transaction on L1 gives lamports to the address there, for fees, and deposits the rest for the
//! account here. A deposit to an address with no account would make one that nobody can spend from, where the ledger runs no programs.
//!
//! What it paid is in a file, a line each, that is read at the start: so a restart pays nobody twice.

use std::collections::{HashMap, VecDeque};
use std::fs::{File, OpenOptions};
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use http_body_util::{BodyExt as _, Limited};
use hyper::body::Incoming;
use hyper::{Method, Request, StatusCode};
use serde::Deserialize;
use serde_json::{Value, json};

use crate::config::{NetworkManifest, decode_hex_exact};
use crate::l1::{L1Adapter as _, SolanaRpcL1Client, Unlanded};
use crate::net::{Reply, refuse, reply};

/// Kept for the fees of the faucet itself.
const FLOOR: u64 = 10_000_000;
const DAY: u64 = 86_400;

pub struct FaucetOptions {
    pub network: PathBuf,
    pub key_file: PathBuf,
    /// What it paid.
    pub ledger: PathBuf,
    pub bind_addr: String,
    /// Lamports for the account here, and at its address on L1.
    pub here: u64,
    pub above: u64,
    /// Payments in a day.
    pub daily: usize,
}

struct Paid {
    file: File,
    to: HashMap<[u8; 32], u64>,
    lately: VecDeque<u64>,
}

impl Paid {
    fn open(path: &Path) -> Result<Self, String> {
        let text = match std::fs::read_to_string(path) {
            Ok(t) => t,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => String::new(),
            Err(e) => return Err(format!("{}: {e}", path.display())),
        };
        let mut to = HashMap::new();
        for l in text.lines() {
            let (at, who) = l.split_once(' ').ok_or_else(|| format!("{}: a line that is no payment", path.display()))?;
            let (at, who) = (at.parse::<u64>().map_err(|e| format!("a payment: {e}"))?, decode_hex_exact("a payment", who)?);
            if at == 0 { to.remove(&who) } else { to.insert(who, at) };
        }
        let mut lately: Vec<u64> = to.values().copied().collect();
        lately.sort_unstable();
        let file = OpenOptions::new().create(true).append(true).open(path).map_err(|e| format!("{}: {e}", path.display()))?;
        Ok(Paid { file, to, lately: lately.into() })
    }

    /// Payments that this day still has.
    fn left(&mut self, daily: usize, now: u64) -> usize {
        while self.lately.front().is_some_and(|t| t + DAY <= now) {
            self.lately.pop_front();
        }
        daily.saturating_sub(self.lately.len())
    }

    /// Write a payment down before it is made, so that none is made twice.
    fn begin(&mut self, who: [u8; 32], daily: usize, now: u64) -> Result<(), &'static str> {
        if self.to.contains_key(&who) {
            return Err("the faucet has paid this account");
        }
        if self.left(daily, now) == 0 {
            return Err("the faucet has paid all it may today: come back tomorrow");
        }
        writeln!(self.file, "{now} {}", hex::encode(who)).and_then(|()| self.file.sync_data()).map_err(|_| "the faucet cannot write")?;
        self.to.insert(who, now);
        self.lately.push_back(now);
        Ok(())
    }

    /// Strike out a payment that L1 will never have.
    fn undo(&mut self, who: [u8; 32]) {
        if writeln!(self.file, "0 {}", hex::encode(who)).and_then(|()| self.file.sync_data()).is_ok() {
            self.to.remove(&who);
            self.lately.pop_back();
        }
    }
}

struct Faucet {
    l1: SolanaRpcL1Client,
    node: String,
    me: [u8; 32],
    o: FaucetOptions,
    paid: Mutex<Paid>,
    /// One payment at a time.
    pays: Mutex<()>,
}

fn now() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs())
}

impl Faucet {
    fn paid(&self) -> std::sync::MutexGuard<'_, Paid> {
        self.paid.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn offers(&self) -> Value {
        json!({ "lamports": self.o.here.to_string(), "above": self.o.above.to_string(), "left_today": self.paid().left(self.o.daily, now()) })
    }

    /// Whether the ledger has an account under a key at `who`, by the node.
    fn has_account(&self, who: &[u8; 32]) -> Result<bool, String> {
        let r = ureq::get(&format!("{}/light/account/{}", self.node, hex::encode(who))).timeout(Duration::from_secs(20)).call();
        let v: Value = r.map_err(|e| format!("the node: {e}"))?.into_json().map_err(|e| format!("the node: {e}"))?;
        // Only an account of a key counts its updates.
        Ok(v["ok"]["nonce"].is_string())
    }

    /// Pay the account `who` of the ledger, and `to` on L1.
    fn pay(&self, who: [u8; 32], to: [u8; 32]) -> Result<Value, String> {
        let _one = self.pays.lock().unwrap_or_else(|e| e.into_inner());
        if self.paid().to.contains_key(&who) {
            return Err("the faucet has paid this account".into());
        }
        if !self.has_account(&who)? {
            return Err("open the account first: there is none at this address".into());
        }
        if self.l1.balance(&self.me)? < self.o.here + self.o.above + FLOOR {
            return Err("the faucet is empty".into());
        }
        self.paid().begin(who, self.o.daily, now())?;
        let signature = self.l1.give(&who, &to, self.o.here, self.o.above).map_err(|e| match e {
            Unlanded::Refused(e) => {
                self.paid().undo(who);
                format!("Solana did not take the payment: {e}")
            }
            Unlanded::Unanswered(e) => format!("Solana has not said that it took the payment, and it still may: {e}"),
        })?;
        Ok(json!({ "signature": signature, "lamports": self.o.here.to_string(), "above": self.o.above.to_string() }))
    }

    async fn serve(self: Arc<Self>, req: Request<Incoming>) -> Reply {
        #[derive(Deserialize)]
        struct Asked {
            /// The account of the ledger, and whose it is on L1.
            address: String,
            to: String,
        }
        let done = |r: Result<Value, String>| match r {
            Ok(v) => reply(StatusCode::OK, json!({ "ok": v }).to_string().into_bytes(), true),
            Err(e) => refuse(StatusCode::BAD_REQUEST, &e),
        };
        match (req.method().clone(), req.uri().path()) {
            (Method::GET, "/faucet") => done(Ok(self.offers())),
            (Method::POST, "/faucet") => {
                let Ok(Ok(body)) = tokio::time::timeout(Duration::from_secs(10), Limited::new(req.into_body(), 1024).collect()).await else {
                    return refuse(StatusCode::BAD_REQUEST, "a body that is no request");
                };
                let who = serde_json::from_slice::<Asked>(&body.to_bytes()).map_err(|e| e.to_string());
                let who = who.and_then(|a| Ok((decode_hex_exact::<32>("address", &a.address)?, decode_hex_exact::<32>("to", &a.to)?)));
                match who {
                    Ok((who, to)) => done(tokio::task::spawn_blocking(move || self.pay(who, to)).await.unwrap_or_else(|e| Err(e.to_string()))),
                    Err(e) => refuse(StatusCode::BAD_REQUEST, &e),
                }
            }
            _ => refuse(StatusCode::NOT_FOUND, "no such thing here"),
        }
    }
}

/// Serve until the process ends.
pub async fn run(o: FaucetOptions) -> Result<(), String> {
    let m = NetworkManifest::load(&o.network)?;
    let me = crate::config::load_ed25519_signing_key(&o.key_file)?.verifying_key().to_bytes();
    let paid = Paid::open(&o.ledger)?;
    let (node, network, key) = (m.light_client_url.trim_end_matches('/').to_string(), m, o.key_file.clone());
    let l1 = tokio::task::spawn_blocking(move || SolanaRpcL1Client::from_manifest(&network, Some(&key), None)).await.map_err(|e| e.to_string())??;
    let listener = tokio::net::TcpListener::bind(&o.bind_addr).await.map_err(|e| format!("{}: {e}", o.bind_addr))?;
    eprintln!("{} pays at http://{}/faucet", solana_address::Address::new_from_array(me), o.bind_addr);
    let f = Arc::new(Faucet { l1, node, me, o, paid: Mutex::new(paid), pays: Mutex::new(()) });
    crate::front::listen(listener, 64, move |_, req| f.clone().serve(req)).await;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nobody_is_paid_twice_and_a_day_has_its_end() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("paid");
        let mut p = Paid::open(&path).unwrap();
        p.begin([1; 32], 2, 1_000).unwrap();
        assert!(p.begin([1; 32], 2, 1_001).unwrap_err().contains("has paid this account"));
        p.begin([2; 32], 2, 1_002).unwrap();
        assert!(p.begin([3; 32], 2, 1_003).unwrap_err().contains("today"));
        // A restart remembers both, and the day goes on.
        let mut p = Paid::open(&path).unwrap();
        assert!(p.begin([2; 32], 9, 1_004).is_err());
        assert_eq!(p.left(2, 1_004), 0);
        p.undo([2; 32]);
        p.begin([2; 32], 2, 1_005).unwrap();
        p.undo([2; 32]);
        let mut p = Paid::open(&path).unwrap();
        assert_eq!(p.left(2, 1_006), 1);
        p.begin([2; 32], 2, 1_007).unwrap();
        p.begin([3; 32], 2, 1_000 + DAY).unwrap();
        std::fs::write(&path, "nonsense\n").unwrap();
        assert!(Paid::open(&path).is_err());
    }
}
