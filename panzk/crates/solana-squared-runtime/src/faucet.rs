// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared faucet`: test lamports for whoever asks, on a network whose ledger begins with none.
//!
//! It is a process of its own with a key of its own, so what a stranger can take from the network by it is what that key has. It pays an account that is in
//! the ledger under a key, once, and only so much in a day: one transaction on L1 gives lamports to the address there, for fees, and deposits the rest for the
//! account here. A deposit to an address with no account would make one that nobody can spend from, where the ledger runs no programs.
//!
//! **A bond for strangers.** `POST /faucet/stake` gives an address the vault's least bond of the network's test token, once, so that anybody can stake. The address has a token account already,
//! which its owner opened. Where stakes vote it gives none ([`NetworkManifest::holders`]). These payments have a file of their own beside the other, `<ledger>.stakes`, and their own number for each day.
//!
//! **Solana for wallets.** `POST /solana` makes one of the calls of Solana's RPC that a wallet needs ([`CALLS`]) with the provider's key, which stays here. Wallets
//! ask the public RPC first and come here when it has no room for them. It costs the provider's account, so a day has [`CALLS_A_DAY`] of them, beside what the front
//! lets one address have. A wallet that asks here has the operator's word for what Solana says; its transactions are signed, and nobody can change one.
//!
//! **A wallet on a phone pays.** `/pay/<account>/<lamports>` is a transaction request of Solana Pay: the wallet that read a code asks who wants to be paid (`GET`), names
//! its own address (`POST`), and has the deposit to sign. It holds no key of the payer's, and the wallet shows what it signs. Only an account that is there can be paid.
//!
//! **Withdrawals arrive.** L1 pays an exit when somebody asks it to, for the fee of a transaction. So that whoever withdraws may close the page, this process asks for
//! every lamport that a settled batch pays ([`Faucet::pays_out`]). It pays the fee, which is what the exit cost its owner in the ledger, and nothing else: an exit too small to open
//! its address stays in the vault until there is something at that address ([`crate::ops::pay_exits`]). If the process stops, anybody can still ask, the wallet among them.
//!
//! **Claims.** `POST /credentials/claim` pays what the ledger owes under the tag of a credential ([`crate::doors`]). The ledger takes a claim once a day from each credential and has
//! written down whom it names. This process asks its node for that, and pays each tag once.
//!
//! **What it gives goes through a treasury.** With `--purse-key`, the faucet has an account in the ledger, which owns treasuries ([`crate::treasury`]) and is the owner of the
//! bounty that every network begins with ([`crate::demo_seed`]). It pays a visitor at once out of its key on L1, as above, and then draws one payment of such a treasury into that
//! account, proved by the circuit in force, and takes it out to its own address on L1: so after the first, what visitors are given was paid by the treasury's circuit, and once a
//! finder made the circuit cheaper, by theirs. Where no treasury has a payment left, it pays out of its key alone.
//!
//! What it paid is in a file that is read at the start: so a restart pays nobody twice. A payment has a line before it is made, with its time and the account that is paid, or the
//! tag of the credential on that day. `sent` and `paid` lines say which transaction it is and that L1 has it, and a time of 0 strikes the payment out. Between `sent` and either of
//! those it is open: it uses its place in the day, and L1 is asked about it ([`Faucet::settle`]) until it has it or never can.

use std::collections::{HashMap, VecDeque};
use std::fs::{File, OpenOptions};
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use base64::Engine as _;
use base64::engine::general_purpose::STANDARD as BASE64;
use http_body_util::{BodyExt as _, Limited};
use hyper::body::Incoming;
use hyper::{Method, Request, StatusCode};
use panzk_zkvm::solana_squared::credentials::Refused;
use serde::Deserialize;
use serde_json::{Value, json};
use solana_hash::Hash;

use std::sync::atomic::{AtomicU64, Ordering};

use dsig_solana_wire::ledger_run::Crossing;
use panzk_zkvm::solana_squared::NATIVE;
use panzk_zkvm::solana_squared::step::claims::{Claim, key_of};
use panzk_zkvm::solana_squared::step::{Moves, Root, tx_of};

use crate::book::{PLAIN, address_of};
use crate::bounty::{Desk, num, text};
use crate::config::{NetworkManifest, decode_hex_exact};
use crate::credentials::Owed;
use crate::holder::Holder;
use crate::wire::MempoolAction;
use crate::l1::{Fate, L1Adapter as _, L1Rpc as _, SolanaRpcL1Client, Unlanded};
use crate::net::{Reply, refuse, reply};

pub(crate) const VOTES: &str = "this is a network of many producers, whose stakes vote, and it has no way yet to learn the key of a new one: a stake that never votes would hold it up";
/// Kept for the fees of the faucet itself.
const FLOOR: u64 = 10_000_000;
const DAY: u64 = 86_400;
/// Settled batches that it looks back at when it starts, and how often it asks for what a batch pays before it leaves it to others.
const LOOKS_BACK: u64 = 64;
const ASKS: u32 = 5;
/// What a wallet and the pages ask Solana, and nothing that lists or searches.
const CALLS: [&str; 12] = [
    "getAccountInfo", "getMultipleAccounts", "getBalance", "getGenesisHash", "getLatestBlockhash", "getMinimumBalanceForRentExemption", "getSignatureStatuses", "getSignaturesForAddress", "getTransaction",
    "isBlockhashValid", "sendTransaction", "simulateTransaction",
];
pub(crate) const CALLS_A_DAY: u32 = 100_000;
/// Accounts that one call names: the batches that one settlement can be of, whose record is with one of them. Each counts as a call.
const MOST_NAMED: usize = crate::l1::MOST_ACCOUNTS;
/// The most of an account's data that one call brings: more than any account that crosses to a vault has. Solana's have up to ten megabytes, and whoever asks names the account.
const MOST_DATA: u64 = 64 << 10;
/// The largest request: a transaction of 4,096 bytes in base 64, with its call.
pub(crate) const CALL_BYTES: usize = 8 << 10;

/// A call of Solana's RPC by a wallet: its method and its parameters, if it is one of [`CALLS`], and for how many it counts.
fn wallet_call(body: &[u8]) -> Result<(String, Value, u32), &'static str> {
    #[derive(Deserialize)]
    struct Call {
        method: String,
        #[serde(default)]
        params: Vec<Value>,
    }
    let mut c: Call = serde_json::from_slice(body).map_err(|_| "a body that is no call")?;
    let accounts = c.method == "simulateTransaction" && c.params.get(1).is_some_and(|o| !o["accounts"].is_null());
    if !CALLS.contains(&c.method.as_str()) || c.params.len() > 2 || accounts {
        return Err("not a call that this network makes for wallets");
    }
    let named = if c.method == "getMultipleAccounts" { c.params.first().and_then(Value::as_array).map_or(0, Vec::len) } else { 1 };
    if !(1..=MOST_NAMED).contains(&named) {
        return Err("no accounts, or more than one call names");
    }
    if matches!(c.method.as_str(), "getAccountInfo" | "getMultipleAccounts") && !c.params.is_empty() {
        c.params.resize(2, json!({}));
        let slice = c.params[1].as_object_mut().ok_or("a call whose settings are none")?.entry("dataSlice").or_insert_with(|| json!({ "offset": 0, "length": MOST_DATA }));
        if slice["length"].as_u64().is_none_or(|n| n > MOST_DATA) {
            return Err("more of an account than this network reads for wallets");
        }
    }
    Ok((c.method, c.params.into(), named as u32))
}

/// The day, and the calls made for wallets in it.
#[derive(Default)]
pub(crate) struct Calls(Mutex<(u64, u32)>);

impl Calls {
    /// Make the call that a wallet asks for, and answer as Solana does. An error: it is none of [`CALLS`]. Blocks.
    pub(crate) fn make(&self, rpc: &crate::l1::HttpRpc, body: &[u8]) -> Result<Value, &'static str> {
        let (method, params, counts) = wallet_call(body)?;
        {
            let mut c = self.0.lock().unwrap_or_else(|e| e.into_inner());
            let day = now() / DAY;
            if c.0 != day {
                *c = (day, 0);
            }
            if c.1 >= CALLS_A_DAY {
                return Ok(json!({ "error": { "code": 429, "message": "this network has asked Solana all it may today" } }));
            }
            let before = c.1;
            c.1 += counts;
            if before < CALLS_A_DAY / 2 && c.1 >= CALLS_A_DAY / 2 {
                eprintln!("wallets have asked for half of the {CALLS_A_DAY} calls of Solana that a day has");
            }
        }
        Ok(match rpc.call(&method, params) {
            Ok(v) => json!({ "jsonrpc": "2.0", "id": 1, "result": v }),
            Err(e) => json!({ "jsonrpc": "2.0", "id": 1, "error": { "code": -32000, "message": e } }),
        })
    }
}

/// The account and the lamports of `/pay/<account>/<lamports>`, the account as Solana writes an address.
pub(crate) fn asked_for(path: &str) -> Option<([u8; 32], u64)> {
    let (to, lamports) = path.strip_prefix("/pay/")?.split_once('/')?;
    if lamports.starts_with('0') || !lamports.bytes().all(|c| c.is_ascii_digit()) || to.len() > 44 {
        return None;
    }
    Some((to.parse::<solana_address::Address>().ok()?.to_bytes(), lamports.parse().ok()?))
}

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
    /// The secret of the faucet's account in the ledger, which owns treasuries: after each payment it draws one of a treasury's into it, and takes that out to its key on L1.
    pub purse: Option<PathBuf>,
}

/// The faucet's account in the ledger ([`FaucetOptions::purse`]), and the payments of treasuries that it still has to draw: one for each visitor that it paid.
struct Purse {
    network: PathBuf,
    key: PathBuf,
    /// The ledger's instance, of which the account's keys are.
    inst: Root,
    owed: AtomicU64,
}

struct Paid {
    file: File,
    to: HashMap<[u8; 32], u64>,
    lately: VecDeque<u64>,
    /// Payments that were sent, and L1 has not said what became of them: signature and blockhash.
    open: HashMap<[u8; 32], (String, Hash)>,
}

impl Paid {
    fn open(path: &Path) -> Result<Self, String> {
        let text = match std::fs::read_to_string(path) {
            Ok(t) => t,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => String::new(),
            Err(e) => return Err(format!("{}: {e}", path.display())),
        };
        // A line is whole and on the disk before its payment is made. One without its end was being written when the machine stopped, and nobody was paid for it.
        let whole = text.rfind('\n').map_or(0, |i| i + 1);
        if whole < text.len() {
            let cut = || OpenOptions::new().write(true).open(path).and_then(|f| f.set_len(whole as u64).and_then(|()| f.sync_all()));
            cut().map_err(|e| format!("{}: {e}", path.display()))?;
        }
        let text = &text[..whole];
        let (mut to, mut open) = (HashMap::new(), HashMap::new());
        for l in text.lines() {
            let no = || format!("{}: a line that is no payment", path.display());
            let mut words = l.split(' ');
            let (what, who) = (words.next().ok_or_else(no)?, decode_hex_exact::<32>("a payment", words.next().ok_or_else(no)?)?);
            match what {
                "sent" => {
                    let (signature, hash) = (words.next().ok_or_else(no)?, words.next().and_then(|h| h.parse::<Hash>().ok()).ok_or_else(no)?);
                    open.insert(who, (signature.to_string(), hash));
                }
                "paid" => drop(open.remove(&who)),
                at => {
                    let at = at.parse::<u64>().map_err(|e| format!("a payment: {e}"))?;
                    open.remove(&who);
                    if at == 0 { to.remove(&who) } else { to.insert(who, at) };
                }
            }
            if words.next().is_some() {
                return Err(no());
            }
        }
        let mut lately: Vec<u64> = to.values().copied().collect();
        lately.sort_unstable();
        let file = OpenOptions::new().create(true).append(true).open(path).map_err(|e| format!("{}: {e}", path.display()))?;
        Ok(Paid { file, to, lately: lately.into(), open })
    }

    fn write(&mut self, line: &str) -> Result<(), &'static str> {
        writeln!(self.file, "{line}").and_then(|()| self.file.sync_data()).map_err(|_| "the faucet cannot write")
    }

    /// Payments that this day still has.
    fn left(&mut self, daily: usize, now: u64) -> usize {
        while self.lately.front().is_some_and(|t| t + DAY <= now) {
            self.lately.pop_front();
        }
        daily.saturating_sub(self.lately.len())
    }

    /// Whether a payment can be made.
    fn may(&mut self, who: &[u8; 32], daily: usize, now: u64) -> Result<(), &'static str> {
        if self.to.contains_key(who) {
            return Err("the faucet has paid this account");
        }
        if self.left(daily, now) == 0 {
            return Err("the faucet has paid all it may today: come back tomorrow");
        }
        Ok(())
    }

    /// Write a payment down before it is made, so that none is made twice.
    fn begin(&mut self, who: [u8; 32], daily: usize, now: u64) -> Result<(), &'static str> {
        self.may(&who, daily, now)?;
        self.write(&format!("{now} {}", hex::encode(who)))?;
        self.to.insert(who, now);
        self.lately.push_back(now);
        Ok(())
    }

    /// The transaction that pays `who`, before it is sent.
    fn sends(&mut self, who: [u8; 32], signature: &str, hash: &Hash) -> Result<(), &'static str> {
        self.write(&format!("sent {} {signature} {hash}", hex::encode(who)))?;
        self.open.insert(who, (signature.into(), *hash));
        Ok(())
    }

    /// L1 has the payment.
    fn done(&mut self, who: [u8; 32]) {
        if self.write(&format!("paid {}", hex::encode(who))).is_ok() {
            self.open.remove(&who);
        }
    }

    /// Strike out a payment that L1 will never have.
    fn undo(&mut self, who: [u8; 32]) {
        if self.write(&format!("0 {}", hex::encode(who))).is_ok() {
            self.open.remove(&who);
            if let Some(i) = self.to.remove(&who).and_then(|at| self.lately.iter().position(|t| *t == at)) {
                self.lately.remove(i);
            }
        }
    }
}

struct Faucet {
    l1: SolanaRpcL1Client,
    node: String,
    me: [u8; 32],
    /// Whether a stake is a vote, on a network of many producers.
    votes: bool,
    /// The picture that a wallet shows beside a request to pay.
    icon: String,
    o: FaucetOptions,
    paid: Mutex<Paid>,
    /// Bonds of test tokens.
    stakes: Mutex<Paid>,
    /// One payment at a time.
    pays: Mutex<()>,
    calls: Calls,
    purse: Option<Purse>,
}

/// The lamports of an account of the ledger.
fn net_lamports(desk: &Desk, key: &Root) -> Result<u64, String> {
    let (v, _) = desk.account(key)?;
    Ok(u64::try_from(panzk_zkvm::solana_squared::net(&v.port, NATIVE).max(0)).unwrap_or(0))
}

fn now() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs())
}

fn held(paid: &Mutex<Paid>) -> std::sync::MutexGuard<'_, Paid> {
    paid.lock().unwrap_or_else(|e| e.into_inner())
}

impl Faucet {
    fn paid(&self) -> std::sync::MutexGuard<'_, Paid> {
        held(&self.paid)
    }

    /// What it gives, and that it answers requests to pay (`/pay`), so that a page need not try.
    fn offers(&self) -> Value {
        // The account in the ledger that its treasuries pay, where it has one: a page shows that what visitors are given goes through them.
        let purse = self.purse.as_ref().filter(|p| p.key.exists()).and_then(|p| Holder::load(&p.key, &p.inst).ok()).map(|h| hex::encode(address_of(&h.account)));
        json!({ "pay": true, "lamports": self.o.here.to_string(), "above": self.o.above.to_string(), "left_today": self.paid().left(self.o.daily, now()), "purse": purse })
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
        let paid = self.once(who, "the faucet has paid this account", who, to, self.o.above)?;
        if let Some(p) = &self.purse {
            p.owed.fetch_add(1, Ordering::SeqCst);
        }
        Ok(paid)
    }

    /// Draw what the treasuries owe for the visitors that it paid, one payment at a time ([`Self::draw`]).
    fn draws(&self) {
        let Some(p) = &self.purse else { return };
        loop {
            std::thread::sleep(Duration::from_secs(5));
            if p.owed.load(Ordering::SeqCst) == 0 {
                continue;
            }
            match self.draw(p) {
                Ok(true) => {
                    p.owed.fetch_sub(1, Ordering::SeqCst);
                }
                // No treasury of the purse has a payment left: what it gave stays the key's.
                Ok(false) => p.owed.store(0, Ordering::SeqCst),
                Err(e) => {
                    eprintln!("the purse did not draw a treasury's payment: {e}");
                    std::thread::sleep(Duration::from_secs(30));
                }
            }
        }
    }

    /// One payment of a treasury that the purse owns, into the purse, by the circuit in force; then out to this key on L1. Whether there was one to draw.
    fn draw(&self, p: &Purse) -> Result<bool, String> {
        if !p.key.exists() {
            return Ok(false);
        }
        let desk = Desk::new(&crate::bounty::At { network: p.network.clone(), node: Some(self.node.clone()) })?;
        let holder = Holder::load(&p.key, &p.inst)?;
        let mine = hex::encode(address_of(&holder.account));
        let state = desk.ask("/state", None)?;
        let row = state["provenContracts"].as_array().into_iter().flatten().find(|c| {
            c["owner"] == mine.as_str() && !c["treasury"].is_null() && num(&c["treasury"], "cap").is_ok_and(|cap| num(c, "principal").is_ok_and(|n| n >= cap))
        });
        let Some(row) = row else { return Ok(false) };
        let cap = num(&row["treasury"], "cap")?;
        let had = net_lamports(&desk, &holder.account)?;
        crate::treasury::pay_from(&p.network, &crate::book::statements_dir(), text(row, "address")?, &p.key, cap)?;
        let until = Instant::now() + Duration::from_secs(600);
        while net_lamports(&desk, &holder.account)? < had + cap {
            if Instant::now() > until {
                return Err("the treasury's payment did not come into the purse within ten minutes".into());
            }
            std::thread::sleep(Duration::from_secs(2));
        }
        self.take_out(&desk, &holder, cap)?;
        Ok(true)
    }

    /// Take `lamports` out of the purse to this key on L1: the vault pays it when its batch is settled ([`Self::pays_out`]).
    fn take_out(&self, desk: &Desk, holder: &Holder, lamports: u64) -> Result<Value, String> {
        let salt = crate::bounty::salt()?;
        let exits = vec![Crossing::value(key_of(&self.me), lamports)];
        let tx = tx_of(&salt, &exits, std::iter::once(holder.account));
        holder.send(|choice| {
            let (v, before) = desk.account(&holder.account)?;
            let turn = holder.turn(&v, choice)?;
            let last = num(&desk.ask("/next", None)?, "slot")? + 64;
            let leg = Claim::Leg { tx, key: holder.account, commitment: PLAIN, moves: Moves::lamports(-i64::try_from(lamports).map_err(|e| e.to_string())?), before, vk: turn.vk(), nonce: turn.nonce, slot: last };
            let auth = turn.sign_until(&leg.digest(&desk.inst).ok_or("the purse's leg")?, last)?;
            let out = MempoolAction::TransferOrExit {
                salt, from: holder.account, from_new_commitment: PLAIN, to: None, to_new_commitment: None, to_new_vk: None, exit_recipient_hex: Some(hex::encode(self.me)),
                lamports, asset: NATIVE, token_amount: 0, fee: 0, auth_hex: auth, signer_pubkey_hex: None,
            };
            desk.ask("/submit", Some(&serde_json::to_value(turn.then(out)).map_err(|e| e.to_string())?))
        })
    }

    /// Pay what the ledger owes under a credential's tag, once. The ledger took the claim, and says whom it names.
    fn claim(&self, body: &[u8]) -> Result<Value, String> {
        let Owed { tag } = serde_json::from_slice(body).map_err(|e| format!("the request: {e}"))?;
        let tag = decode_hex_exact::<32>("tag", &tag)?;
        let owed = || {
            let asked = ureq::get(&format!("{}/credentials/claim/{}", self.node, hex::encode(tag))).timeout(Duration::from_secs(20)).call();
            match asked {
                Ok(a) | Err(ureq::Error::Status(_, a)) => a.into_json::<Value>().map_err(|e| format!("the node: {e}")),
                Err(e) => Err(format!("the node: {e}")),
            }
        };
        // The node may be a batch behind the one that took the claim.
        let until = Instant::now() + Duration::from_secs(20);
        let said = loop {
            let said = owed()?;
            match said["error"].as_str() {
                None => break said,
                Some(e) if Instant::now() >= until => return Err(e.into()),
                Some(_) => std::thread::sleep(Duration::from_millis(500)),
            }
        };
        let to = decode_hex_exact::<32>("the node's answer", said["ok"]["to"].as_str().unwrap_or(""))?;
        // What L1 cannot bring into the ledger comes back here: nobody may have a key for that address there.
        let paid = self.once(tag, &Refused::AlreadyActed.to_string(), to, self.me, 0)?;
        Ok(json!({ "tag": hex::encode(tag), "paid": paid }))
    }

    /// Pay the account `who`, and `above` lamports to `to` on L1, unless something was paid under `mark` before: then the answer is `twice`.
    fn once(&self, mark: [u8; 32], twice: &str, who: [u8; 32], to: [u8; 32], above: u64) -> Result<Value, String> {
        let can = || {
            if !self.has_account(&who)? {
                return Err("open the account first: there is none at this address".into());
            }
            self.has_lamports(self.o.here + above)
        };
        let signature = self.makes(&self.paid, mark, twice, can, |sends| self.l1.give(&who, &to, self.o.here, above, sends))?;
        Ok(json!({ "signature": signature, "lamports": self.o.here.to_string(), "above": above.to_string() }))
    }

    fn has_lamports(&self, n: u64) -> Result<(), String> {
        if self.l1.balance(&self.me)? < n + FLOOR { Err("the faucet is empty".into()) } else { Ok(()) }
    }

    /// Give `to` the least bond of the network's token.
    fn stake(&self, to: [u8; 32]) -> Result<Value, String> {
        if self.votes {
            return Err(VOTES.into());
        }
        let bond = self.l1.observe_vault()?.min_bond;
        let can = || {
            if self.l1.dregg(&to)?.is_none() {
                return Err("open a token account for the network's token first: `solana-squared stake` does".into());
            }
            if self.l1.dregg(&self.me)?.is_none_or(|n| n < bond) {
                return Err("the faucet has no more of the network's token".into());
            }
            self.has_lamports(0)
        };
        let signature = self.makes(&self.stakes, to, "the faucet has given this address its bond", can, |sends| self.l1.give_dregg_to(&to, bond, sends))?;
        Ok(json!({ "signature": signature, "amount": bond.to_string() }))
    }

    /// Make the payment `pay`, which `can` be made, unless `paid` has one under `mark`: then the answer is `twice`. Its signature.
    fn makes<S>(&self, paid: &Mutex<Paid>, mark: [u8; 32], twice: &str, can: impl FnOnce() -> Result<(), String>, pay: S) -> Result<String, String>
    where
        S: FnOnce(&mut dyn FnMut(&str, &Hash) -> Result<(), &'static str>) -> Result<String, Unlanded>,
    {
        let _one = self.pays.lock().unwrap_or_else(|e| e.into_inner());
        if self.settle(paid, mark) == Fate::Open {
            return Err("this payment was sent, and Solana has not said yet whether it has it: ask again in a minute".into());
        }
        if held(paid).to.contains_key(&mark) {
            return Err(twice.into());
        }
        can()?;
        held(paid).may(&mark, self.o.daily, now())?;
        let mut sends = |signature: &str, hash: &Hash| {
            let mut paid = held(paid);
            if !paid.to.contains_key(&mark) {
                paid.begin(mark, self.o.daily, now())?;
            }
            paid.sends(mark, signature, hash)
        };
        let signature = pay(&mut sends).map_err(|e| match e {
            Unlanded::Refused(e) | Unlanded::Expired(e) => {
                held(paid).undo(mark);
                format!("Solana did not take the payment, and you may ask again: {e}")
            }
            Unlanded::Unanswered(e) => format!("Solana has not said that it took the payment, and it still may: {e}"),
        })?;
        held(paid).done(mark);
        Ok(signature)
    }

    /// Ask L1 what became of the payment under `mark`, where that is open, and write it down. A payment that is not open has landed, or was never made. One at a time with [`Self::makes`].
    fn settle(&self, paid: &Mutex<Paid>, mark: [u8; 32]) -> Fate {
        let Some((signature, hash)) = held(paid).open.get(&mark).cloned() else { return Fate::Landed };
        let fate = self.l1.rpc.fate(&signature, &hash).unwrap_or(Fate::Open);
        match fate {
            Fate::Landed => held(paid).done(mark),
            Fate::Never => held(paid).undo(mark),
            Fate::Open => {}
        }
        fate
    }

    /// Settle every open payment, once a minute, for as long as the process runs.
    fn settles(&self) {
        loop {
            for paid in [&self.paid, &self.stakes] {
                let open: Vec<_> = held(paid).open.keys().copied().collect();
                for mark in open {
                    let _one = self.pays.lock().unwrap_or_else(|e| e.into_inner());
                    self.settle(paid, mark);
                }
            }
            std::thread::sleep(Duration::from_secs(60));
        }
    }

    /// The deposit that `body` asks to sign: `lamports` into the account `to`.
    fn request(&self, to: [u8; 32], lamports: u64, body: &[u8]) -> Result<Value, String> {
        #[derive(Deserialize)]
        struct Payer {
            account: String,
        }
        let by: Payer = serde_json::from_slice(body).map_err(|_| "a request that names no account")?;
        let by = by.account.parse::<solana_address::Address>().map_err(|_| "an account that is no address")?.to_bytes();
        if !self.has_account(&to)? {
            return Err("nobody has this account: ask for a new code".into());
        }
        let transaction = self.l1.asks_for(&by, &to, lamports)?;
        let sol = format!("{}.{:09}", lamports / 1_000_000_000, lamports % 1_000_000_000);
        Ok(json!({ "transaction": BASE64.encode(transaction), "message": format!("{} SOL into a Solana² account, on Devnet", sol.trim_end_matches('0').trim_end_matches('.')) }))
    }

    /// Have L1 pay what each batch pays, as soon as that has settled, for as long as the process runs. What L1 does not pay is asked for again a few times after what has settled since, so
    /// an exit that nobody can be paid holds up no other batch.
    fn pays_out(&self) {
        let (mut next, mut late) = (None, VecDeque::<(u64, u32, Instant)>::new());
        loop {
            std::thread::sleep(Duration::from_secs(1));
            let status = ureq::get(&format!("{}/status", self.node)).timeout(Duration::from_secs(10)).call().ok().and_then(|r| r.into_json::<Value>().ok());
            let Some(settled) = status.and_then(|v| v["ok"]["vault"]["seq"].as_u64()) else { continue };
            let new = next.get_or_insert(settled.saturating_sub(LOOKS_BACK));
            let (at, tried) = if *new < settled {
                *new += 1;
                (*new - 1, 1)
            } else if let Some((at, tried, _)) = late.iter().position(|l| l.2 <= Instant::now()).and_then(|i| late.remove(i)) {
                (at, tried + 1)
            } else {
                continue;
            };
            match crate::ops::pay_out(&self.l1, &self.node, at, true) {
                Err(e) if tried < ASKS => {
                    if self.l1.is_direct_vault() {
                        eprintln!("batch {at} payout attempt failed: {e}");
                    } else {
                        eprintln!("batch {at} is not all paid out yet: {e}");
                    }
                    late.push_back((at, tried, Instant::now() + Duration::from_secs(u64::from(2 * tried))));
                }
                Err(e) if self.l1.is_direct_vault() => eprintln!("batch {at} payout attempt failed, no more attempts scheduled: {e}"),
                Err(e) => eprintln!("batch {at} is left to whoever it pays: {e}"),
                // What settled with it is paid with it.
                Ok(last) => next = next.max(last.map(|l| l + 1)),
            }
        }
    }

    async fn serve(self: Arc<Self>, req: Request<Incoming>) -> Reply {
        #[derive(Deserialize)]
        struct Asked {
            /// The account of the ledger, and whose it is on L1. Or who is to have private notes, and then there is no other.
            address: String,
            to: Option<String>,
        }
        let done = |r: Result<Value, String>| match r {
            Ok(v) => reply(StatusCode::OK, json!({ "ok": v }).to_string().into_bytes(), true),
            Err(e) => refuse(StatusCode::BAD_REQUEST, &e),
        };
        match (req.method().clone(), req.uri().path()) {
            (Method::GET, "/faucet") => done(Ok(self.offers())),
            (Method::GET, "/ready" | "/health") => done(Ok(Value::Null)),
            (Method::POST, "/faucet") => {
                let Ok(Ok(body)) = tokio::time::timeout(Duration::from_secs(10), Limited::new(req.into_body(), MOST_ASKED).collect()).await else {
                    return refuse(StatusCode::BAD_REQUEST, "a body that is no request");
                };
                let asked = serde_json::from_slice::<Asked>(&body.to_bytes()).map_err(|e| e.to_string());
                if let Ok(Asked { address, to: None }) = asked {
                    return done(tokio::task::spawn_blocking(move || notes(&self.node, &address)).await.unwrap_or_else(|e| Err(e.to_string())));
                }
                let who = asked.and_then(|a| Ok((decode_hex_exact::<32>("address", &a.address)?, decode_hex_exact::<32>("to", &a.to.unwrap_or_default())?)));
                match who {
                    Ok((who, to)) => done(tokio::task::spawn_blocking(move || self.pay(who, to)).await.unwrap_or_else(|e| Err(e.to_string()))),
                    Err(e) => refuse(StatusCode::BAD_REQUEST, &e),
                }
            }
            (Method::POST, "/faucet/stake") => {
                #[derive(Deserialize)]
                struct Staker {
                    to: String,
                }
                let Ok(Ok(body)) = tokio::time::timeout(Duration::from_secs(10), Limited::new(req.into_body(), 1024).collect()).await else {
                    return refuse(StatusCode::BAD_REQUEST, "a body that is no request");
                };
                match serde_json::from_slice::<Staker>(&body.to_bytes()).map_err(|e| e.to_string()).and_then(|a| decode_hex_exact::<32>("to", &a.to)) {
                    Ok(to) => done(tokio::task::spawn_blocking(move || self.stake(to)).await.unwrap_or_else(|e| Err(e.to_string()))),
                    Err(e) => refuse(StatusCode::BAD_REQUEST, &e),
                }
            }
            // Solana Pay has its fields at the top of the answer, and an error under `message`.
            (Method::GET, path) if asked_for(path).is_some() => reply(StatusCode::OK, json!({ "label": "Solana²", "icon": self.icon }).to_string().into_bytes(), true),
            (Method::POST, path) if let Some((to, lamports)) = asked_for(path) => {
                let Ok(Ok(body)) = tokio::time::timeout(Duration::from_secs(10), Limited::new(req.into_body(), 1024).collect()).await else {
                    return refuse(StatusCode::BAD_REQUEST, "a body that is no request");
                };
                match tokio::task::spawn_blocking(move || self.request(to, lamports, &body.to_bytes())).await.unwrap_or_else(|e| Err(e.to_string())) {
                    Ok(v) => reply(StatusCode::OK, v.to_string().into_bytes(), true),
                    Err(e) => reply(StatusCode::BAD_REQUEST, json!({ "message": e, "error": e }).to_string().into_bytes(), true),
                }
            }
            (Method::POST, "/solana") => {
                let Ok(Ok(body)) = tokio::time::timeout(Duration::from_secs(10), Limited::new(req.into_body(), CALL_BYTES).collect()).await else {
                    return refuse(StatusCode::BAD_REQUEST, "a body that is no request");
                };
                match tokio::task::spawn_blocking(move || self.calls.make(&self.l1.rpc, &body.to_bytes())).await {
                    Ok(Ok(v)) => reply(StatusCode::OK, v.to_string().into_bytes(), true),
                    Ok(Err(why)) => refuse(StatusCode::BAD_REQUEST, why),
                    Err(e) => refuse(StatusCode::INTERNAL_SERVER_ERROR, &e.to_string()),
                }
            }
            (Method::POST, "/credentials/claim") => {
                let Ok(Ok(body)) = tokio::time::timeout(Duration::from_secs(10), Limited::new(req.into_body(), 1024).collect()).await else {
                    return refuse(StatusCode::BAD_REQUEST, "a body that is no claim");
                };
                let body = body.to_bytes();
                done(tokio::task::spawn_blocking(move || self.claim(&body)).await.unwrap_or_else(|e| Err(e.to_string())))
            }
            _ => refuse(StatusCode::NOT_FOUND, "no such thing here"),
        }
    }
}

/// The largest request for a payment: the address of private notes is 1,200 bytes and more, in hex.
const MOST_ASKED: usize = 8 << 10;

/// Have the node at `node` give private notes to `address`: the ledger has an account for those, and this process has no key to it. Whoever asks a network for either asks at one path. Blocks.
fn notes(node: &str, address: &str) -> Result<Value, String> {
    // The node answers when it has the batch, which may wait for others.
    let r = ureq::post(&format!("{node}/faucet")).timeout(crate::net::ANSWER_TIMEOUT).send_json(json!({ "address": address }));
    let mut v = match r {
        Ok(a) | Err(ureq::Error::Status(_, a)) => a.into_json::<Value>().map_err(|e| format!("the node: {e}"))?,
        // Nobody heard it, so nothing was paid: the front counts it against nobody's day.
        Err(ureq::Error::Transport(t)) if matches!(t.kind(), ureq::ErrorKind::ConnectionFailed | ureq::ErrorKind::Dns) => return Err(format!("{}: {t}", crate::upstream::NOBODY)),
        Err(e) => return Err(format!("the node: {e}")),
    };
    v.get_mut("ok").map(Value::take).ok_or_else(|| v["error"].as_str().unwrap_or("the node gives no reason").into())
}

/// Serve until the process ends.
pub async fn run(o: FaucetOptions) -> Result<(), String> {
    let m = NetworkManifest::load(&o.network)?;
    let me = crate::config::load_ed25519_signing_key(&o.key_file)?.verifying_key().to_bytes();
    let paid = Paid::open(&o.ledger)?;
    let mut beside = o.ledger.clone().into_os_string();
    beside.push(".stakes");
    let stakes = Paid::open(Path::new(&beside))?;
    // The site is where the node is, without the node's path.
    let site = m.public_url.as_deref().map_or("", |u| u.trim_end_matches('/').trim_end_matches("/node"));
    let (icon, votes) = (format!("{site}/solana2.svg"), m.producers.is_some());
    let purse = o.purse.clone().map(|key| Ok::<_, String>(Purse { network: o.network.clone(), key, inst: m.step_chain()?.instance(), owed: AtomicU64::new(0) })).transpose()?;
    let (node, network, key) = (m.light_client_url.trim_end_matches('/').to_string(), m, o.key_file.clone());
    // It pays into a vault, so it is of the vault's network or it does not begin.
    let open = move || {
        let name = crate::l1::execution_name(&network)?;
        let l1 = SolanaRpcL1Client::from_manifest(&network, Some(&key), None)?;
        crate::l1::is_opened_for(&name, &l1.observe_vault()?)?;
        Ok::<_, String>(l1)
    };
    let l1 = tokio::task::spawn_blocking(open).await.map_err(|e| e.to_string())??;
    let listener = tokio::net::TcpListener::bind(&o.bind_addr).await.map_err(|e| format!("{}: {e}", o.bind_addr))?;
    eprintln!("{} pays at http://{}/faucet", solana_address::Address::new_from_array(me), o.bind_addr);
    let f = Arc::new(Faucet { l1, node, me, votes, icon, o, paid: Mutex::new(paid), stakes: Mutex::new(stakes), pays: Mutex::new(()), calls: Calls::default(), purse });
    let pays = f.clone();
    std::thread::Builder::new().name("pays-out".into()).spawn(move || pays.pays_out()).map_err(|e| e.to_string())?;
    let settles = f.clone();
    std::thread::Builder::new().name("settles".into()).spawn(move || settles.settles()).map_err(|e| e.to_string())?;
    let draws = f.clone();
    std::thread::Builder::new().name("draws".into()).spawn(move || draws.draws()).map_err(|e| e.to_string())?;
    crate::front::listen(listener, 64, move |_, req| f.clone().serve(req)).await;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_wallet_has_its_calls_and_no_others() {
        let (method, params, _) = wallet_call(br#"{"jsonrpc":"2.0","id":1,"method":"getBalance","params":["a",{"commitment":"confirmed"}]}"#).unwrap();
        assert_eq!((method.as_str(), params.as_array().unwrap().len()), ("getBalance", 2));
        // A wallet asks which cluster this is, and whether a transaction that a site hands it is for it, before it signs.
        for b in [r#"{"method":"getLatestBlockhash"}"#, r#"{"method":"getGenesisHash"}"#, r#"{"method":"isBlockhashValid","params":["a",{"commitment":"processed"}]}"#] {
            assert!(wallet_call(b.as_bytes()).is_ok(), "{b}");
        }
        // Of an account of any size it brings the beginning.
        for b in [r#"{"method":"getAccountInfo","params":["a"]}"#, r#"{"method":"getAccountInfo","params":["a",{"encoding":"base64"}]}"#] {
            assert_eq!(wallet_call(b.as_bytes()).unwrap().1[1]["dataSlice"], json!({ "offset": 0, "length": MOST_DATA }), "{b}");
        }
        assert_eq!(wallet_call(br#"{"method":"getAccountInfo","params":["a",{"dataSlice":{"offset":5,"length":8}}]}"#).unwrap().1[1]["dataSlice"]["length"], 8);
        // The records of a settlement of many batches, each counted.
        let many = |n: usize| wallet_call(json!({ "method": "getMultipleAccounts", "params": [vec!["a"; n], { "encoding": "base64" }] }).to_string().as_bytes());
        let (_, params, counts) = many(64).unwrap();
        assert_eq!((counts, &params[1]["dataSlice"]), (64, &json!({ "offset": 0, "length": MOST_DATA })));
        assert!(many(0).is_err() && many(MOST_NAMED + 1).is_err());
        for b in [r#"{"method":"getProgramAccounts","params":["a"]}"#, r#"{"method":"requestAirdrop","params":["a",1]}"#, r#"[{"method":"getBalance"}]"#, r#"{"method":"getBalance","params":[1,2,3]}"#, "x", r#"{"method":"getAccountInfo","params":["a",{"dataSlice":{"offset":0,"length":10000000}}]}"#,
            r#"{"method":"getAccountInfo","params":["a",null]}"#, r#"{"method":"simulateTransaction","params":["a",{"accounts":{"addresses":["a"]}}]}"#] {
            assert!(wallet_call(b.as_bytes()).is_err(), "{b}");
        }
    }

    /// Who asks for private notes has what the node says, whether it gives any or not.
    #[test]
    fn a_request_for_notes_is_the_node_s_to_answer() {
        use std::io::Read as _;
        let l = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let node = format!("http://{}", l.local_addr().unwrap());
        let asked = std::thread::spawn(move || {
            ["200 OK\r\n\r\n{\"ok\":{\"seq\":4}}", "400 Bad Request\r\n\r\n{\"error\":\"not an address\"}"].map(|answer| {
                let (mut s, _) = l.accept().unwrap();
                let (mut all, mut some) = (Vec::new(), [0; 4096]);
                while !all.ends_with(b"}") {
                    let n = s.read(&mut some).unwrap();
                    all.extend_from_slice(&some[..n]);
                }
                write!(s, "HTTP/1.1 {}", answer.replacen("\r\n\r\n", "\r\nConnection: close\r\n\r\n", 1)).unwrap();
                String::from_utf8(all).unwrap()
            })
        });
        let address = "ab".repeat(1_300);
        assert_eq!(notes(&node, &address).unwrap(), json!({ "seq": 4 }));
        assert_eq!(notes(&node, "x").unwrap_err(), "not an address");
        let [first, _] = asked.join().unwrap();
        assert!(first.starts_with("POST /faucet ") && first.contains(&address) && first.len() < MOST_ASKED);
    }

    #[test]
    fn a_request_to_pay_names_an_account_and_an_amount() {
        let at = solana_address::Address::new_from_array([7; 32]).to_string();
        assert_eq!(asked_for(&format!("/pay/{at}/2000000")), Some(([7; 32], 2_000_000)));
        for bad in [format!("/pay/{at}"), format!("/pay/{at}/0"), format!("/pay/{at}/01"), format!("/pay/{at}/-1"), format!("/pay/{at}/+1"), format!("/pay/{at}/1/2"), format!("/pay/{at}/99999999999999999999"), "/pay/x/1".into()] {
            assert_eq!(asked_for(&bad), None, "{bad}");
        }
    }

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
        // The machine stopped while a payment was written down.
        let kept = std::fs::read(&path).unwrap();
        for cut in [&b"17 0a0b"[..], &[0; 40]] {
            std::fs::write(&path, [&kept[..], cut].concat()).unwrap();
            let mut p = Paid::open(&path).unwrap();
            assert!(p.begin([1; 32], 9, 1_008 + DAY).is_err() && std::fs::read(&path).unwrap() == kept);
        }
        // One that was sent is open, over a restart, until L1 has it or never will.
        let hash = Hash::new_from_array([9; 32]);
        p.sends([2; 32], "5h6x", &hash).unwrap();
        p.sends([3; 32], "another", &hash).unwrap();
        p.done([3; 32]);
        let mut p = Paid::open(&path).unwrap();
        assert_eq!(p.open, HashMap::from([([2; 32], ("5h6x".into(), hash))]));
        // The day gets back the place of the payment that is struck out, and not the last one's.
        p.undo([2; 32]);
        assert_eq!((p.lately.clone().into_iter().collect::<Vec<_>>(), p.open.len()), (vec![1_000, 1_000 + DAY], 0));
        assert!(Paid::open(&path).unwrap().to.contains_key(&[3; 32]));
        std::fs::write(&path, "nonsense\n").unwrap();
        assert!(Paid::open(&path).is_err());
    }
}
