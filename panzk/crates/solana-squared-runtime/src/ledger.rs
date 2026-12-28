// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared ledger`: run a ledger inside a network, or inside another such ledger, and use one ([`crate::below`]).
//!
//! **Who runs one** ([`Operator`]) collects what the holders of its accounts sign, makes batches of it, proves them, and hands each to where the ledger settles: a node of the network, or whoever runs the
//! ledger above. It has no state of its own that is worth anything. The ledger's is the network's to give (`GET /ledger/…`), and what waits for a batch is kept in a file only so that nobody has to sign
//! again. Its key is of one account of the network, which pays the fees; it cannot move what is anybody's in the ledger. Whoever runs a ledger that has others inside takes their proofs into its own.
//!
//! **Who uses one** ([`User`]) signs here, with one-time keys of a secret that stays here ([`Holder`]). In each ledger they are others, and so is the account. What a batch needs of an account of the ledger above, a deposit or a payment that lands there, is of a transaction that has the whole
//! batch in its digest: so the operator makes and proves the batch first, tells what it is of, and the holder looks at that before they sign ([`User::approves`]).
//!
//! * `GET /` says which ledger it is and what waits;
//! * `POST /act` takes an [`Act`];
//! * `POST /join` takes a [`Join`], `GET /join/<id>` says how far it is and what there is to sign, and `POST /join/<id>` takes the signature.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard};
use std::time::{Duration, Instant};

use dsig_solana_wire::claim_run::child::lands;
use dsig_solana_wire::ledger_run::Crossing;
use http_body_util::{BodyExt as _, Limited};
use hyper::body::Incoming;
use hyper::{Method, Request, StatusCode};
use dsig_solana_wire::wind_out::MAX_WAY;
use panzk_zkvm::solana_squared::evidence::StepChain;
use panzk_zkvm::solana_squared::step::child::{self, Code, Settles};
use panzk_zkvm::solana_squared::step::claims::{Claim, key_of};
use panzk_zkvm::solana_squared::step::{Batch, Ledger, Moves, Root, home_of, narrow, tx_of, wide};
use panzk_zkvm::solana_squared::evidence::Proof;
use panzk_zkvm::solana_squared::{Account, NATIVE, VkAccount, net};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::below::{Act, Entry, Kept, Next, Out, PROOF_FEE, Settle, Word, of_told};
use crate::book::{Env, PLAIN, address_of, unhex};
use crate::bounty::{num, salt, text};
use crate::config::{NetworkManifest, decode_hex_exact};
use crate::holder::Holder;
use crate::net::{Reply, refuse, reply};
use crate::wire::MempoolAction;

#[path = "ledger_payment.rs"]
pub(crate) mod payment;

/// How long a holder has to sign what a batch needs of them, and a batch to be in the ledger above.
const TO_SIGN: Duration = Duration::from_secs(90);
const TO_SETTLE: Duration = Duration::from_secs(600);
/// Acts that wait, and holders at once.
const MOST_WAIT: usize = 4_096;
/// The largest request: an act with the proofs of the ledgers inside this one.
const MOST_BODY: usize = 8 << 20;

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

fn hex_of(k: &Root) -> String {
    hex::encode(address_of(k))
}

fn root_of(what: &str, s: &str) -> Result<Root, String> {
    // As `open` prints it, or as Solana's tools and the other commands do.
    let base58 = || s.parse::<solana_address::Address>().ok().map(|a| a.to_bytes());
    base58().map_or_else(|| decode_hex_exact::<32>(what, s), Ok).map(|k| key_of(&k))
}

/// The accounts that lead to a ledger, as `<account>/<account>`; nothing for the network itself.
pub fn path_of(s: &str) -> Result<Vec<Root>, String> {
    s.split('/').filter(|p| !p.is_empty()).map(|p| root_of("a ledger's account", p)).collect()
}

/// Whether an account of the ledger at `path` could leave a frozen vault, which goes down through so many ledgers and no more.
fn shallow(path: &[Root]) -> Result<(), String> {
    if path.len() > MAX_WAY { Err(format!("a ledger {} deep: nobody could take what is in it out of a frozen vault, which opens {MAX_WAY} at most", path.len())) } else { Ok(()) }
}

fn ask(url: &str, body: Option<&Value>) -> Result<Value, String> {
    let r = ureq::request(if body.is_some() { "POST" } else { "GET" }, url).timeout(Duration::from_secs(300));
    let sent = match body {
        Some(b) => r.set("Content-Type", "application/json").send_string(&b.to_string()),
        None => r.call(),
    };
    let mut v: Value = match sent {
        Ok(r) | Err(ureq::Error::Status(_, r)) => r.into_json().map_err(|e| format!("{url}: {e}"))?,
        Err(e) => return Err(e.to_string()),
    };
    v.get_mut("ok").map(Value::take).ok_or_else(|| v["error"].as_str().map_or_else(|| format!("{url}: no answer"), str::to_owned))
}

/// The account of a key, and its lamports.
fn seen(a: &Account) -> Result<(VkAccount, u64), String> {
    let k = a.as_vk().ok_or("an account that no key has opened")?;
    Ok((k.clone(), net(&a.holds(), NATIVE) as u64))
}

/// A network and a node of it, which has the state of every ledger in it.
#[derive(Clone)]
pub struct Network {
    pub node: String,
    of: StepChain,
    pub code: Code,
}

impl Network {
    pub fn new(m: &NetworkManifest, node: Option<&str>, env: &Env) -> Result<Self, String> {
        Ok(Network { node: node.unwrap_or(&m.light_client_url).trim_end_matches('/').into(), of: env.of, code: env.code_below()?.clone() })
    }

    /// Who the ledger at `path` is.
    pub fn chain(&self, path: &[Root]) -> StepChain {
        path.iter().fold(self.of, |of, k| child::below(&of, k))
    }

    /// The ledger at `path` after its last batch that the network has.
    fn kept(&self, path: &[Root]) -> Result<Kept, String> {
        of_told(&self.told(path)?)
    }

    pub fn told(&self, path: &[Root]) -> Result<Value, String> {
        ask(&format!("{}/ledger/{}", self.node, path.iter().map(hex_of).collect::<Vec<_>>().join("/")), None)
    }

    /// The account at `key` of the ledger at `path`, and that ledger's slot.
    fn account(&self, path: &[Root], key: &Root) -> Result<((VkAccount, u64), u64), String> {
        if path.is_empty() {
            let v = ask(&format!("{}/light/account/{}", self.node, hex_of(key)), None)?;
            let b = unhex("an account", text(&v, "account_hex")?)?;
            let slot = num(&ask(&format!("{}/next", self.node), None)?, "slot")?;
            return Ok((seen(&Account::read(&mut &b[..]).ok_or("not an account")?)?, slot));
        }
        let k = self.kept(path)?;
        Ok((seen(k.ledger.get(key).ok_or("no such account in that ledger")?)?, k.ledger.slot))
    }
}

/// The word of the holder `h` that their account, as `now` is, gains `lamports` in the transaction `tx` of the ledger called `inst`. Its key is not due to change ([`Signer::ready`]).
fn word(h: &Holder, inst: &Root, tx: Root, now: &VkAccount, slot: u64, lamports: i64) -> Result<Word, String> {
    let turn = h.turn(now, 0)?;
    if turn.change().is_some() {
        return Err("the account has to go over to its next key first".into());
    }
    let before = narrow(&now.commitment).ok_or("a commitment")?;
    let leg = Claim::Leg { tx, key: h.account, commitment: PLAIN, moves: Moves::lamports(lamports), before, vk: turn.vk(), nonce: turn.nonce, slot };
    Ok(Word { account: h.account, new_commitment: PLAIN, lamports, auth_hex: turn.sign(&leg.digest(inst).ok_or("a leg")?)?, signer_pubkey_hex: None })
}

/// Whoever signs for accounts, one in the network and one in each ledger, by one secret.
#[derive(Clone)]
struct Signer {
    net: Network,
    file: PathBuf,
}

impl Signer {
    /// Of the account in the ledger at `path`.
    fn at(&self, path: &[Root]) -> Result<Holder, String> {
        Holder::load(&self.file, &self.net.chain(path).instance())
    }

    /// The account in the ledger at `path` as it is now, with the slot there, when its key signs. When it is due the next one ([`Holder::due`]) it is sent the change first: to `to`, which takes it for the ledger.
    fn ready(&self, path: &[Root], to: &str) -> Result<(Holder, VkAccount, u64, u64), String> {
        let h = self.at(path)?;
        let ((now, lamports), slot) = self.net.account(path, &h.account)?;
        if !h.due(&now)? {
            return Ok((h, now, lamports, slot));
        }
        h.send(|choice| {
            let turn = h.turn(&now, choice)?;
            let Some((next, auth)) = turn.change() else { return Ok(Value::Null) };
            let (next, auth_hex) = (next, auth.to_owned());
            if path.is_empty() {
                let a = MempoolAction::ChangeKey { account: h.account, next, auth_hex, then: None };
                ask(&format!("{to}/submit"), Some(&serde_json::to_value(a).map_err(|e| e.to_string())?))
            } else {
                ask(&format!("{to}/act"), Some(&serde_json::to_value(Act::ChangeKey { account: h.account, next, auth_hex }).map_err(|e| e.to_string())?))
            }
        })?;
        let begun = Instant::now();
        while begun.elapsed() < TO_SETTLE {
            let ((a, lamports), slot) = self.net.account(path, &h.account)?;
            if a.vk != now.vk {
                return Ok((h, a, lamports, slot));
            }
            std::thread::sleep(Duration::from_millis(300));
        }
        Err(format!("the change of key was asked for, and no batch has it after {} s", TO_SETTLE.as_secs()))
    }
}

// --- What a holder asks of an operator ---

/// To be in a batch with an account of the ledger above: to put lamports in from it, or to have some land there.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Join {
    pub account: Root,
    /// The address in the ledger, and the lamports that go there.
    pub entry: Option<(Root, u64)>,
    pub acts: Vec<Act>,
}

/// What a batch needs a signature of: the transaction above, whole, and what the account gains there.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ToSign {
    pub number: u64,
    pub touched: Vec<Root>,
    pub deposits_hex: Vec<String>,
    pub exits_hex: Vec<String>,
    pub lamports: i64,
    pub slot: u64,
}

impl ToSign {
    fn of(s: &Settles, lamports: i64, slot: u64) -> Self {
        let hex = |l: &[Crossing]| l.iter().map(|x| hex::encode(x.to_bytes())).collect();
        ToSign { number: s.number, touched: s.touched.clone(), deposits_hex: hex(&s.deposits), exits_hex: hex(&s.exits), lamports, slot }
    }

    fn settles(&self, key: Root) -> Result<Settles, String> {
        let read = |l: &[String]| l.iter().map(|x| Ok(Crossing::from_bytes(&decode_hex_exact("what crosses", x)?))).collect::<Result<Vec<_>, String>>();
        Ok(Settles { key, number: self.number, touched: self.touched.clone(), deposits: read(&self.deposits_hex)?, exits: read(&self.exits_hex)? })
    }
}

#[derive(Clone, Debug)]
enum Joined {
    Waits,
    Proving,
    Sign(ToSign),
    Signed(String),
    Settled(u64),
    Failed(String),
}

impl Joined {
    fn json(&self) -> Value {
        match self {
            Joined::Waits => json!({ "state": "waits" }),
            Joined::Proving => json!({ "state": "proving" }),
            Joined::Sign(s) => json!({ "state": "sign", "sign": s }),
            Joined::Signed(_) => json!({ "state": "signed" }),
            Joined::Settled(n) => json!({ "state": "settled", "batch": n.to_string() }),
            Joined::Failed(e) => json!({ "state": "failed", "why": e }),
        }
    }
}

// --- Running one ---

/// Where the ledger's batches go.
#[derive(Clone)]
struct Above {
    /// The accounts that lead to the ledger above: none for the network.
    path: Vec<Root>,
    /// Who takes them: the network's node, or whoever runs that ledger.
    url: String,
}

#[derive(Default)]
struct Waits {
    acts: Vec<Act>,
    revision: u64,
    /// Every prefix was accepted against this state at this queue revision.
    checked: Option<(Kept, u64)>,
    dirty: bool,
    #[cfg(test)]
    reconstructions: usize,
    #[cfg(test)]
    replacements: usize,
    /// Since when.
    since: Option<Instant>,
    joins: BTreeMap<u64, (Join, Joined)>,
    next: u64,
    /// Why the last batch did not settle, until one does.
    trouble: Option<String>,
}

impl Waits {
    fn current(&self, kept: &Kept) -> bool {
        self.checked.as_ref().is_some_and(|(k, revision)| *revision == self.revision && k == kept)
    }

    fn changed(&mut self) {
        self.revision += 1;
        self.dirty = true;
        self.checked = None;
    }

    fn save(&mut self, file: &Path) {
        if !self.dirty {
            return;
        }
        let new = file.with_extension("new");
        let done = std::fs::write(&new, serde_json::to_vec(&self.acts).expect("acts are JSON")).and_then(|()| std::fs::rename(&new, file));
        match done {
            Ok(()) => {
                self.dirty = false;
                #[cfg(test)]
                { self.replacements += 1; }
            }
            Err(e) => eprintln!("{}: {e}: what waits would have to be signed again if this process ended", file.display()),
        }
    }

    /// Recheck each surviving prefix once when the parent or queue changed.
    /// A failed replacement still needs another attempt on an idle turn.
    fn refresh(&mut self, kept: &Kept, net: &Network, path: &[Root], file: &Path, mut room: impl FnMut(&mut Batch) -> Result<(), String>) -> Result<(), String> {
        if !self.current(kept) {
            if !self.acts.is_empty() {
                let of = net.chain(path);
                let mut next = Next::of(&of, &net.code, kept, &[], &[])?;
                #[cfg(test)]
                { self.reconstructions += 1; }
                let before = self.acts.len();
                self.acts.retain(|a| match next.try_act(&of, &net.code, a, &mut room) {
                    Ok(()) => true,
                    Err(e) => {
                        eprintln!("an act that waited is let go: {e}");
                        false
                    }
                });
                if self.acts.len() != before {
                    self.changed();
                }
            }
            if self.acts.is_empty() {
                self.since = None;
            }
            self.checked = Some((kept.clone(), self.revision));
        }
        self.save(file);
        Ok(())
    }

    fn append(&mut self, kept: &Kept, a: Act, check: impl FnOnce(&[Act]) -> Result<(), String>) -> Result<(), String> {
        let current = self.acts.is_empty() || self.current(kept);
        self.acts.push(a);
        if let Err(e) = check(&self.acts) {
            self.acts.pop();
            return Err(e);
        }
        self.changed();
        if current {
            self.checked = Some((kept.clone(), self.revision));
        }
        self.since.get_or_insert_with(Instant::now);
        Ok(())
    }
}

pub struct Operator {
    net: Network,
    /// To check what is handed in, as whoever gets the batch will.
    env: Mutex<Env>,
    path: Vec<Root>,
    above: Above,
    by: Signer,
    every: Duration,
    gpu: bool,
    file: PathBuf,
    waits: Mutex<Waits>,
    /// The ledger as the network last had it.
    kept: Mutex<Kept>,
}

/// How to run one.
#[derive(Debug, clap::Args)]
pub struct Serve {
    #[command(flatten)]
    at: At,
    /// Whoever runs the ledger above, where that is not the network itself.
    #[arg(long)]
    above: Option<String>,
    /// A file with a secret of 32 bytes, whose account in the network pays the fees.
    #[arg(long)]
    key: PathBuf,
    #[arg(long, default_value = "127.0.0.1:8890")]
    bind_addr: String,
    /// Where what waits for a batch is kept.
    #[arg(long)]
    dir: PathBuf,
    /// Seconds that an act waits for others, before a batch is made of it.
    #[arg(long, default_value_t = 10)]
    every: u64,
    /// Prove on the graphics card.
    #[arg(long)]
    gpu: bool,
}

impl Operator {
    pub fn new(o: &Serve) -> Result<Self, String> {
        let m = NetworkManifest::load(&o.at.network)?;
        let env = Env::new(&m, None, &o.dir)?;
        let (net, path) = (Network::new(&m, o.at.node.as_deref(), &env)?, path_of(&o.at.ledger)?);
        let (_, up) = path.split_last().ok_or("--in: which ledger to run, by the accounts that lead to it")?;
        shallow(&path)?;
        let url = match (&o.above, up.is_empty()) {
            (Some(u), false) => u.trim_end_matches('/').to_owned(),
            (None, true) => net.node.clone(),
            (Some(_), true) => return Err("--above is for a ledger inside another: this one settles in the network".into()),
            (None, false) => return Err("--above: where whoever runs the ledger above listens".into()),
        };
        std::fs::create_dir_all(&o.dir).map_err(|e| format!("{}: {e}", o.dir.display()))?;
        let file = o.dir.join("waits.json");
        let acts: Vec<Act> = match std::fs::read(&file) {
            Ok(b) => serde_json::from_slice(&b).map_err(|e| format!("{}: {e}", file.display()))?,
            Err(_) => vec![],
        };
        let kept = net.kept(&path)?;
        let waits = Waits { since: (!acts.is_empty()).then(Instant::now), acts, ..Waits::default() };
        Ok(Operator {
            above: Above { path: up.to_vec(), url },
            env: Mutex::new(env),
            path,
            by: Signer { net: net.clone(), file: o.key.clone() },
            every: Duration::from_secs(o.every),
            gpu: o.gpu,
            file,
            waits: Mutex::new(waits),
            kept: Mutex::new(kept),
            net,
        })
    }

    fn me(&self) -> Root {
        *self.path.last().expect("a ledger's own account")
    }

    /// The batch from `kept` that takes in `entries` and does `acts`, if whoever gets it will take it: the program runs, and a proof has room for it.
    fn batch(&self, kept: &Kept, entries: &[Entry], acts: &[Act]) -> Result<Next, String> {
        let mut next = Next::of(&self.net.chain(&self.path), &self.net.code, kept, entries, acts)?;
        lock(&self.env).has_room(&mut next.batch, 0)?;
        Ok(next)
    }

    /// Take an act for the next batch.
    fn take(&self, a: Act) -> Result<Value, String> {
        let kept = lock(&self.kept).clone();
        if let Act::Settle(s) = &a {
            self.inside(&kept, s)?;
        }
        let mut w = lock(&self.waits);
        if w.acts.contains(&a) {
            return Ok(json!({ "waiting": w.acts.len() }));
        }
        if w.acts.len() >= MOST_WAIT {
            return Err("too much waits already".into());
        }
        w.append(&kept, a, |all| {
            let next = self.batch(&kept, &[], all)?;
            if next.landed()?.is_some() {
                return Err("lamports that land in the ledger above need a word of the account there: ask by /join".into());
            }
            next.settles(self.me(), kept.batches, vec![self.me()]).sound()
        })?;
        w.save(&self.file);
        Ok(json!({ "waiting": w.acts.len() }))
    }

    /// Check the proof that a ledger inside this one brings, before it is in a batch with others.
    fn inside(&self, kept: &Kept, s: &Settle) -> Result<(), String> {
        let next = self.batch(kept, &[], std::slice::from_ref(&Act::Settle(Box::new(s.clone()))))?;
        let of = self.net.chain(&self.path);
        let keys = crate::core::tree_keys()?;
        for (c, p) in next.claims().iter().zip(&next.shown) {
            let Proof::Child(l) = p else { return Err("a claim that is no ledger's".into()) };
            l.below(&keys, &of.instance(), c)?.span.holds()?;
        }
        Ok(())
    }

    fn join(&self, j: Join) -> Result<Value, String> {
        let next = self.batch(&lock(&self.kept).clone(), &self.entries(&j), &j.acts)?;
        match (next.landed()?, &j.entry) {
            (Some((to, n)), None) if to == j.account && n > self.fee() => {}
            (None, Some(_)) => {}
            (Some(_), None) => return Err(format!("what lands is for the account that joins, and more than the fee of {} lamports", self.fee())),
            _ => return Err("either lamports that go in or lamports that land above".into()),
        }
        let mut w = lock(&self.waits);
        if w.joins.values().filter(|j| !matches!(j.1, Joined::Settled(_) | Joined::Failed(_))).count() >= 64 {
            return Err("too many wait already".into());
        }
        w.next += 1;
        let id = w.next;
        w.joins.insert(id, (j, Joined::Waits));
        while w.joins.len() > 1_024 {
            w.joins.pop_first();
        }
        Ok(json!({ "id": id.to_string() }))
    }

    fn entries(&self, j: &Join) -> Vec<Entry> {
        j.entry.iter().map(|(to, lamports)| Entry { to: *to, lamports: *lamports, back: j.account }).collect()
    }

    /// The fee of the batch above: only the network asks one.
    fn fee(&self) -> u64 {
        if self.above.path.is_empty() { PROOF_FEE } else { 0 }
    }

    /// Make and settle one batch, if there is something to make it of.
    fn turn(&self) -> Result<bool, String> {
        let kept = self.net.kept(&self.path)?;
        *lock(&self.kept) = kept.clone();
        let (acts, join) = {
            let mut w = lock(&self.waits);
            // What a batch of somebody else's did, or made impossible, waits no more.
            w.refresh(&kept, &self.net, &self.path, &self.file, |batch| lock(&self.env).has_room(batch, 0))?;
            let join = w.joins.iter().find(|(_, j)| matches!(j.1, Joined::Waits)).map(|(id, j)| (*id, j.0.clone()));
            let due = w.since.is_some_and(|s| s.elapsed() >= self.every);
            if join.is_none() && !due {
                return Ok(false);
            }
            (w.acts.clone(), join)
        };
        let count = acts.len();
        let r = self.settle(&kept, acts, join.as_ref());
        let mut w = lock(&self.waits);
        w.trouble = r.as_ref().err().cloned();
        match &r {
            Ok(n) => {
                if count != 0 {
                    w.acts.drain(..count);
                    w.changed();
                }
                w.since = (!w.acts.is_empty()).then(Instant::now);
                w.save(&self.file);
                if let Some(j) = join.and_then(|(id, _)| w.joins.get_mut(&id)) {
                    j.1 = Joined::Settled(*n);
                }
            }
            Err(e) => {
                if let Some(j) = join.and_then(|(id, _)| w.joins.get_mut(&id)) {
                    j.1 = Joined::Failed(e.clone());
                }
            }
        }
        r.map(|_| true)
    }

    fn says(&self, id: u64, j: Joined) {
        if let Some(x) = lock(&self.waits).joins.get_mut(&id) {
            x.1 = j;
        }
    }

    fn settle(&self, kept: &Kept, mut all: Vec<Act>, join: Option<&(u64, Join)>) -> Result<u64, String> {
        let begun = Instant::now();
        if let Some((_, j)) = join {
            all.extend_from_slice(&j.acts);
        }
        let entries = join.map_or(vec![], |j| self.entries(&j.1));
        let next = self.batch(kept, &entries, &all)?;
        if let Some((id, _)) = join {
            self.says(*id, Joined::Proving);
        }
        let inside: Vec<(usize, &Proof)> = crate::core::taken_in(&next.shown).collect();
        let span = crate::core::prove_span(&next.batch.proving_tape(), crate::core::SPAN_ROOM, &inside, self.gpu)?;
        // What this proof has taken in goes no further.
        let count = all.len();
        let handed: Vec<Act> = all.into_iter().map(Act::taken_in).collect();
        let proof_hex = crate::wire::HexBytes::from(span.to_bytes());
        let proved = begun.elapsed();

        // Who is in the transaction above: whoever joins first, then the ledger, then this key's account for the fee. What lands leaves room for nobody else.
        let (fee, landed, me) = (self.fee(), next.landed()?, self.by.at(&[])?.account);
        let (touched, at) = match (join, landed) {
            (Some((_, j)), Some(_)) => (vec![self.me(), j.account], 0),
            (Some((_, j)), None) if fee == 0 => (vec![j.account, self.me()], 1),
            (Some((_, j)), None) => (vec![j.account, self.me(), me], 1),
            (None, _) if fee == 0 => (vec![self.me()], 0),
            (None, _) => (vec![self.me(), me], 0),
        };
        let settles = next.settles(self.me(), kept.batches, touched);
        let (tx, inst) = (settles.tx(), self.net.chain(&self.above.path).instance());
        let mut tries = 0;
        loop {
            let slot_of = |k: &Root| self.net.account(&self.above.path, k);
            let mut with = Vec::new();
            if let Some((id, j)) = join {
                let (_, slot) = slot_of(&j.account)?;
                let gains = match landed {
                    Some((_, n)) => i64::try_from(n - fee).map_err(|_| "an amount")?,
                    None => -i64::try_from(entries.iter().map(|e| e.lamports).sum::<u64>()).map_err(|_| "an amount")?,
                };
                let auth_hex = self.signature(*id, ToSign::of(&settles, gains, slot))?;
                with.push(Word { account: j.account, new_commitment: PLAIN, lamports: gains, auth_hex, signer_pubkey_hex: None });
            }
            if settles.touched.contains(&me) && landed.is_none() {
                let (h, now, _, slot) = self.by.ready(&[], &self.net.node).map_err(|e| format!("the account {} that pays this ledger's fees: {e}", hex_of(&me)))?;
                with.push(word(&h, &inst, tx, &now, slot, -i64::try_from(fee).map_err(|_| "an amount")?)?);
            }
            let s = Settle {
                account: self.me(),
                number: kept.batches,
                entries: entries.clone(),
                acts: handed.clone(),
                with,
                at,
                fee,
                proof_hex: proof_hex.clone(),
            };
            match self.hand_in(s) {
                Ok(()) => break,
                // A signature is for one slot of the network.
                Err(e) if tries < 3 && self.above.path.is_empty() => {
                    tries += 1;
                    eprintln!("the network did not take batch {}, once more: {e}", kept.batches);
                }
                Err(e) => return Err(e),
            }
        }
        let sent = Instant::now();
        while sent.elapsed() < TO_SETTLE {
            let now = self.net.kept(&self.path);
            if let Ok(now) = now.as_ref().map(|k| (k.batches, k.ledger.root())) {
                if now == (kept.batches + 1, next.after.ledger.root()) {
                    *lock(&self.kept) = next.after;
                    println!("batch {}: {} acts, proved in {:.1} s, in the ledger above after {:.1} s", kept.batches, count, proved.as_secs_f64(), begun.elapsed().as_secs_f64());
                    return Ok(kept.batches);
                }
                if now.0 > kept.batches {
                    return Err("somebody else made this ledger's next batch".into());
                }
            }
            std::thread::sleep(Duration::from_millis(400));
        }
        Err(format!("the batch was handed in and is not in the ledger above after {} s", TO_SETTLE.as_secs()))
    }

    /// Ask for the signature of `s` by whoever joined as `id`, and wait for it.
    fn signature(&self, id: u64, s: ToSign) -> Result<String, String> {
        self.says(id, Joined::Sign(s));
        let begun = Instant::now();
        while begun.elapsed() < TO_SIGN {
            if let Some((_, Joined::Signed(h))) = lock(&self.waits).joins.get(&id) {
                return Ok(h.clone());
            }
            std::thread::sleep(Duration::from_millis(50));
        }
        Err(format!("the holder of the account above did not sign within {} s", TO_SIGN.as_secs()))
    }

    fn hand_in(&self, s: Settle) -> Result<(), String> {
        let json = |v: serde_json::Result<Value>| v.map_err(|e| e.to_string());
        if self.above.path.is_empty() {
            ask(&format!("{}/improve", self.above.url), Some(&json(serde_json::to_value(MempoolAction::SettleBelow(Box::new(s))))?)).map(drop)
        } else {
            ask(&format!("{}/act", self.above.url), Some(&json(serde_json::to_value(Act::Settle(Box::new(s))))?)).map(drop)
        }
    }

    fn overview(&self) -> Value {
        let (k, w) = (lock(&self.kept).clone(), lock(&self.waits));
        json!({
            "ledger": self.path.iter().map(hex_of).collect::<Vec<_>>().join("/"),
            "instance": hex_of(&self.net.chain(&self.path).instance()),
            "batches": k.batches.to_string(),
            "commitment": hex::encode(wide(&k.ledger.root())),
            "accounts": k.ledger.accounts().count(),
            "waiting": w.acts.len(),
            "joining": w.joins.values().filter(|j| !matches!(j.1, Joined::Settled(_) | Joined::Failed(_))).count(),
            "every_s": self.every.as_secs(),
            "fees_paid_by": self.by.at(&[]).map(|h| hex_of(&h.account)).unwrap_or_default(),
            "trouble": w.trouble,
        })
    }

    fn answer(&self, method: &Method, path: &str, body: &[u8]) -> Result<Value, String> {
        fn read<T: serde::de::DeserializeOwned>(b: &[u8]) -> Result<T, String> {
            serde_json::from_slice(b).map_err(|e| format!("the request: {e}"))
        }
        let parts: Vec<&str> = path.trim_matches('/').split('/').filter(|p| !p.is_empty()).collect();
        let id = |s: &str| s.parse::<u64>().map_err(|_| "a number".to_string());
        match (method == Method::POST, &parts[..]) {
            (false, []) => Ok(self.overview()),
            (true, ["act"]) => self.take(read(body)?),
            (true, ["join"]) => self.join(read(body)?),
            (false, ["join", n]) => lock(&self.waits).joins.get(&id(n)?).map(|j| j.1.json()).ok_or_else(|| "nobody joined as that".into()),
            (true, ["join", n]) => {
                #[derive(Deserialize)]
                struct By {
                    signature_hex: String,
                }
                let by: By = read(body)?;
                let mut w = lock(&self.waits);
                let j = w.joins.get_mut(&id(n)?).ok_or("nobody joined as that")?;
                if !matches!(j.1, Joined::Sign(_)) {
                    return Err("nothing is to be signed now".into());
                }
                j.1 = Joined::Signed(by.signature_hex);
                Ok(j.1.json())
            }
            _ => Err("no such thing here".into()),
        }
    }

    async fn serve(self: Arc<Self>, req: Request<Incoming>) -> Reply {
        let (method, path) = (req.method().clone(), req.uri().path().to_owned());
        if method == Method::OPTIONS {
            return reply(StatusCode::NO_CONTENT, Vec::new(), true);
        }
        let Ok(Ok(body)) = tokio::time::timeout(Duration::from_secs(60), Limited::new(req.into_body(), MOST_BODY).collect()).await else {
            return refuse(StatusCode::BAD_REQUEST, "a body that is no request");
        };
        let body = body.to_bytes();
        match tokio::task::spawn_blocking(move || self.answer(&method, &path, &body)).await.unwrap_or_else(|e| Err(e.to_string())) {
            Ok(v) => reply(StatusCode::OK, json!({ "ok": v }).to_string().into_bytes(), true),
            Err(e) => refuse(StatusCode::BAD_REQUEST, &e),
        }
    }
}

/// Run a ledger until the process ends.
pub async fn run(o: Serve) -> Result<(), String> {
    let at = o.bind_addr.clone();
    let of = tokio::task::spawn_blocking(move || Operator::new(&o)).await.map_err(|e| e.to_string())??;
    let of = Arc::new(of);
    let listener = tokio::net::TcpListener::bind(&at).await.map_err(|e| format!("{at}: {e}"))?;
    println!("the ledger {} is at http://{at}", of.overview()["ledger"].as_str().unwrap_or(""));
    let me = of.clone();
    std::thread::spawn(move || {
        loop {
            match me.turn() {
                Ok(true) => {}
                Ok(false) => std::thread::sleep(Duration::from_millis(300)),
                Err(e) => {
                    eprintln!("{e}");
                    std::thread::sleep(Duration::from_secs(2));
                }
            }
        }
    });
    crate::front::listen(listener, 64, move |_, req| of.clone().serve(req)).await;
    Ok(())
}

// --- Using one ---

/// Which ledger, and where to ask about it.
#[derive(Debug, clap::Args)]
pub struct At {
    /// The network's `network.toml`.
    #[arg(long)]
    network: PathBuf,
    /// A node of the network: the manifest's light client if none is named.
    #[arg(long)]
    node: Option<String>,
    /// The ledger, by the accounts that lead to it from the network, as `<account>/<account>`; the network itself without it.
    #[arg(long = "in", default_value = "")]
    ledger: String,
}

/// A holder of accounts, with their secret.
pub struct User {
    manifest: NetworkManifest,
    net: Network,
    path: Vec<Root>,
    /// Who runs the ledger: the node for the network's own.
    to: String,
    by: Signer,
}

impl User {
    pub fn new(at: &At, to: Option<&str>, key: &Path) -> Result<Self, String> {
        let m = NetworkManifest::load(&at.network)?;
        let env = Env::new(&m, None, &std::env::temp_dir())?;
        let (net, path) = (Network::new(&m, at.node.as_deref(), &env)?, path_of(&at.ledger)?);
        let to = match (to, path.is_empty()) {
            (Some(u), false) => u.trim_end_matches('/').to_owned(),
            (_, true) => net.node.clone(),
            (None, false) => return Err("--to: where whoever runs that ledger listens".into()),
        };
        Ok(User { manifest: m, by: Signer { net: net.clone(), file: key.to_path_buf() }, net, path, to })
    }

    /// The account in the ledger.
    pub fn home(&self) -> Result<Root, String> {
        self.by.at(&self.path).map(|h| h.account)
    }

    /// The account in the ledger above.
    fn home_above(&self) -> Result<Root, String> {
        self.by.at(self.above()?).map(|h| h.account)
    }

    fn act(&self, a: &Act) -> Result<Value, String> {
        ask(&format!("{}/act", self.to), Some(&serde_json::to_value(a).map_err(|e| e.to_string())?))
    }

    /// Make the account of the key `vk`, in the state `commitment`, and wait until the network has it: its address, and whether it was made now. One that is there already is as good.
    fn make(&self, vk: Root, commitment: Root, number: u64) -> Result<(Root, bool), String> {
        let at = home_of(&vk, None, &commitment, number);
        if self.net.account(&self.path, &at).is_ok() {
            return Ok((at, false));
        }
        if self.path.is_empty() {
            let a = MempoolAction::CreateAccount { vk, commitment, number, signer_pubkey_hex: None };
            ask(&format!("{}/submit", self.to), Some(&serde_json::to_value(&a).map_err(|e| e.to_string())?))?;
        } else {
            self.act(&Act::Open { vk, commitment, number })?;
        }
        let begun = Instant::now();
        while begun.elapsed() < TO_SETTLE {
            if self.net.account(&self.path, &at).is_ok() {
                return Ok((at, true));
            }
            std::thread::sleep(Duration::from_millis(300));
        }
        Err(format!("the account {} was asked for, and no batch has it after {} s", hex_of(&at), TO_SETTLE.as_secs()))
    }

    /// Open this secret's account in the ledger. One that is there goes over to its next key, if that is due.
    pub fn open(&self) -> Result<Root, String> {
        let h = self.by.at(&self.path)?;
        let (at, made) = self.make(h.first, PLAIN, 0)?;
        if made {
            h.opened()?;
        }
        self.by.ready(&self.path, &self.to)?;
        Ok(at)
    }

    /// Make a ledger inside this one: its account here. It has nothing, and anybody may run it.
    pub fn found(&self, number: u64) -> Result<Root, String> {
        shallow(&[&self.path[..], &[Root::default()]].concat())?;
        self.make(self.net.code.vk(), Ledger::default().root(), number).map(|m| m.0)
    }

    /// A transaction in the ledger by which `out` leaves it from this key's account.
    fn leaves(&self, out: Out, fee: u64) -> Result<Act, String> {
        let (h, now, lamports, slot) = self.by.ready(&self.path, &self.to)?;
        let gone = out.lamports.checked_add(fee).filter(|n| *n <= lamports).ok_or_else(|| format!("the account has {lamports} lamports there"))?;
        let (salt, exits) = (salt()?, vec![out]);
        let tx = tx_of(&salt, &exits.iter().map(Out::crossing).collect::<Vec<_>>(), [h.account].into_iter());
        let inst = self.net.chain(&self.path).instance();
        let w = word(&h, &inst, tx, &now, slot, -i64::try_from(gone).map_err(|_| "an amount")?)?;
        Ok(Act::Move { salt, legs: vec![w], exits, fee })
    }

    /// A payment of `lamports` to the account `to` of the ledger, signed by this key. Whoever has that account signs for what it gets ([`Self::accept`]), as every account of a key does here, and hands
    /// it in.
    pub fn pay(&self, to: Root, lamports: u64) -> Result<Act, String> {
        let view = payment::View::open(&self.manifest, &self.net.node, &self.path)?;
        view.offer(&self.by.at(&self.path)?, to, lamports)
    }

    /// Sign for what a payment gives this key's account, and hand it in.
    pub fn accept(&self, a: Act) -> Result<Value, String> {
        let view = payment::View::open(&self.manifest, &self.net.node, &self.path)?;
        self.act(&view.cosign(&self.by.at(&self.path)?, &a)?)
    }

    /// Send `lamports` out of the ledger to the Solana address `to`, through every ledger above it.
    pub fn leave(&self, to: &[u8; 32], lamports: u64) -> Result<Value, String> {
        self.act(&self.leaves(Out { to: key_of(to), lamports, lands: false }, 0)?)
    }

    fn above(&self) -> Result<&[Root], String> {
        self.path.split_last().map(|p| p.1).ok_or_else(|| "--in: which ledger".into())
    }

    /// Put `lamports` in from this key's account in the ledger above.
    pub fn deposit(&self, lamports: u64) -> Result<u64, String> {
        self.joined(Join { account: self.home_above()?, entry: Some((self.home()?, lamports)), acts: vec![] })
    }

    /// Have `lamports` of the account in the ledger land in this key's account in the one above, less the fee.
    pub fn land(&self, lamports: u64) -> Result<u64, String> {
        let up = self.home_above()?;
        let act = self.leaves(Out { to: up, lamports, lands: true }, 0)?;
        self.joined(Join { account: up, entry: None, acts: vec![act] })
    }

    /// Be in a batch, and sign what it needs: the batch's number.
    fn joined(&self, j: Join) -> Result<u64, String> {
        let id = text(&ask(&format!("{}/join", self.to), Some(&serde_json::to_value(&j).map_err(|e| e.to_string())?))?, "id")?.to_owned();
        let url = format!("{}/join/{id}", self.to);
        let begun = Instant::now();
        while begun.elapsed() < TO_SETTLE + TO_SIGN {
            let v = ask(&url, None)?;
            match text(&v, "state")? {
                "sign" => {
                    let s: ToSign = serde_json::from_value(v["sign"].clone()).map_err(|e| format!("what there is to sign: {e}"))?;
                    ask(&url, Some(&json!({ "signature_hex": self.approves(&j, &s)? })))?;
                }
                "settled" => return num(&v, "batch"),
                "failed" => return Err(text(&v, "why")?.to_owned()),
                _ => {}
            }
            std::thread::sleep(Duration::from_millis(100));
        }
        Err("the batch did not settle in time".into())
    }

    /// Look at what a batch needs signed for `j`, and sign it if it is that and no more.
    pub fn approves(&self, j: &Join, s: &ToSign) -> Result<String, String> {
        let me = self.home_above()?;
        let of = s.settles(*self.path.last().ok_or("--in: which ledger")?)?;
        of.sound()?;
        if of.touched.iter().filter(|k| **k == me).count() != 1 {
            return Err("a transaction without this key's account".into());
        }
        let all = i128::from(s.lamports);
        match j.entry {
            Some((to, n)) => {
                let mine = child::entry(to, n, &me);
                if of.deposits.iter().filter(|x| **x == mine).count() != 1 || all != -i128::from(n) {
                    return Err("the batch takes this key's lamports for something else, or more of them".into());
                }
            }
            None => {
                let mine: i128 = of.exits.iter().filter(|x| lands(x) && x.to == me).map(|x| i128::from(x.n)).sum();
                let asked: i128 = j.acts.iter().flat_map(|a| if let Act::Move { exits, .. } = a { &exits[..] } else { &[] }).filter(|x| x.lands).map(|x| i128::from(x.lamports)).sum();
                if mine != asked || all < mine - i128::from(PROOF_FEE) || all > mine {
                    return Err(format!("the batch gives this key's account {all} lamports of {asked}"));
                }
            }
        }
        let above = self.above()?;
        let (h, now) = if above.is_empty() {
            let (h, now, ..) = self.by.ready(above, &self.net.node)?;
            (h, now)
        } else {
            // A change of key there goes to whoever runs that ledger, whom this one does not know.
            let (((now, _), _), h) = (self.net.account(above, &me)?, self.by.at(above)?);
            if h.due(&now)? {
                return Err("the account in the ledger above is due its next key: `ledger open` there, and then this again".into());
            }
            (h, now)
        };
        Ok(word(&h, &self.net.chain(above).instance(), of.tx(), &now, s.slot, s.lamports)?.auth_hex)
    }
}

/// `solana-squared ledger`.
#[derive(Debug, clap::Subcommand)]
pub enum LedgerCmd {
    /// Make a ledger inside the network, or inside the ledger `--in`: prints the accounts that lead to it.
    New {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        to: Option<String>,
        #[arg(long)]
        key: PathBuf,
        /// Tells apart the ledgers inside one.
        #[arg(long, default_value_t = 0)]
        number: u64,
    },
    /// Run the ledger `--in`: collect what its holders sign, prove batches of it and settle them.
    Serve(Serve),
    /// Open the account of a key in the ledger: prints its address, which is another one in each ledger.
    Open {
        #[command(flatten)]
        at: At,
        /// Where whoever runs the ledger listens.
        #[arg(long)]
        to: Option<String>,
        #[arg(long)]
        key: PathBuf,
    },
    /// Put lamports into the ledger, from the key's account in the one above.
    Deposit {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        to: String,
        #[arg(long)]
        key: PathBuf,
        #[arg(long)]
        lamports: u64,
    },
    /// Sign the credit for an invoice and print a request to send to the payer.
    Request {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        key: PathBuf,
        /// The payer's account in this child ledger.
        #[arg(long)]
        payer: String,
        /// The exact credit. The payer also pays the fee.
        #[arg(long)]
        lamports: u64,
        #[arg(long, default_value_t = 0)]
        fee: u64,
        /// Invoice or order reference agreed with the payer.
        #[arg(long)]
        reference: String,
    },
    /// Save this child’s public proof settings for independent browser checks.
    Pin {
        #[command(flatten)]
        at: At,
    },
    /// Verify and pack a request and optional answer into one public payment file.
    Envelope {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        request: PathBuf,
        #[arg(long)]
        payment: Option<PathBuf>,
    },
    /// Check a request or payment envelope and show its current status without signing.
    Review {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        request: PathBuf,
    },
    /// Authorize the exact payment. Give the answer to whoever will submit it with accept.
    Pay {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        key: PathBuf,
        /// The expected child account, obtained independently of the request.
        #[arg(long)]
        payee: String,
        #[arg(long)]
        lamports: u64,
        /// A signed request prints a separate answer. An invoice envelope prints the complete signed payment.
        #[arg(long, requires = "reference")]
        request: Option<PathBuf>,
        #[arg(long, requires = "request")]
        reference: Option<String>,
        /// The most you will pay in fees on top of the requested amount.
        #[arg(long, requires = "request")]
        max_fee: Option<u64>,
    },
    /// Submit both signatures. For a direct payment without a request, sign the credit first.
    Accept {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        to: String,
        /// Only for a direct offer without an invoice.
        #[arg(long, conflicts_with = "request")]
        key: Option<PathBuf>,
        /// Match this original request. Required for a separate answer.
        #[arg(long)]
        request: Option<PathBuf>,
        /// Signed envelope, separate answer or direct offer.
        #[arg(long)]
        payment: PathBuf,
    },
    /// Check both signatures and the exact payment in the child under the finalized vault.
    Receipt {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        request: Option<PathBuf>,
        /// Signed envelope, or a separate answer with --request.
        #[arg(long)]
        payment: PathBuf,
    },
    /// Take lamports out: into the key's account in the ledger above, or to a Solana address through every ledger between.
    Withdraw {
        #[command(flatten)]
        at: At,
        #[arg(long)]
        to: String,
        #[arg(long)]
        key: PathBuf,
        #[arg(long)]
        lamports: u64,
        /// The Solana address. Without it, the ledger above.
        #[arg(long)]
        solana: Option<String>,
    },
    /// What a node of the network has of the ledger.
    Show {
        #[command(flatten)]
        at: At,
    },
}

/// A Solana address, in base58 or hex.
fn solana_address(s: &str) -> Result<[u8; 32], String> {
    let b58 = || bs58::decode(s).into_vec().ok().and_then(|v| v.try_into().ok());
    decode_hex_exact("an address", s).ok().or_else(b58).ok_or_else(|| format!("{s}: not a Solana address"))
}

pub fn ledger(c: LedgerCmd) -> Result<(), String> {
    match c {
        LedgerCmd::New { at, to, key, number } => {
            let u = User::new(&at, to.as_deref(), &key)?;
            let made = u.found(number)?;
            println!("{}", u.path.iter().chain([&made]).map(hex_of).collect::<Vec<_>>().join("/"));
        }
        LedgerCmd::Serve(o) => return crate::cli::runtime()?.block_on(run(o)),
        LedgerCmd::Open { at, to, key } => println!("{}", hex_of(&User::new(&at, to.as_deref(), &key)?.open()?)),
        LedgerCmd::Deposit { at, to, key, lamports } => println!("in batch {}", User::new(&at, Some(&to), &key)?.deposit(lamports)?),
        LedgerCmd::Request { at, key, payer, lamports, fee, reference } => {
            payment::View::load(&at)?.request(&key, root_of("--payer", &payer)?, lamports, fee, reference)?;
        }
        LedgerCmd::Pin { at } => payment::View::pin(&at)?,
        LedgerCmd::Envelope { at, request, payment } => payment::View::load(&at)?.envelope(&request, payment.as_deref())?,
        LedgerCmd::Review { at, request } => payment::View::load(&at)?.review(&request)?,
        LedgerCmd::Pay { at, key, payee, lamports, request, reference, max_fee } => {
            let payee = root_of("--payee", &payee)?;
            if let Some(file) = request {
                payment::View::load(&at)?.pay(&file, &key, payee, lamports, &reference.ok_or("--reference is required")?, max_fee.unwrap_or(0))?;
            } else {
                let act = User::new(&at, Some(""), &key)?.pay(payee, lamports)?;
                println!("{}", serde_json::to_string(&act).map_err(|e| e.to_string())?);
            }
        }
        LedgerCmd::Accept { at, to, key, request, payment } => {
            if let Some(key) = key {
                println!("{}", User::new(&at, Some(&to), &key)?.accept(payment::read(&payment)?)?);
            } else {
                payment::View::load(&at)?.finish(request.as_deref(), &payment, Some(&to))?;
            }
        }
        LedgerCmd::Receipt { at, request, payment } => payment::View::load(&at)?.finish(request.as_deref(), &payment, None)?,
        LedgerCmd::Withdraw { at, to, key, lamports, solana } => {
            let u = User::new(&at, Some(&to), &key)?;
            match solana {
                Some(a) => println!("{}", u.leave(&solana_address(&a)?, lamports)?),
                None => println!("in batch {}", u.land(lamports)?),
            }
        }
        LedgerCmd::Show { at } => {
            let m = NetworkManifest::load(&at.network)?;
            let env = Env::new(&m, None, &std::env::temp_dir())?;
            let mut v = Network::new(&m, at.node.as_deref(), &env)?.told(&path_of(&at.ledger)?)?;
            v.as_object_mut().map(|o| o.remove("state_hex"));
            println!("{}", serde_json::to_string_pretty(&v).map_err(|e| e.to_string())?);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn network() -> Network {
        let of = StepChain { id: [7; 50], profile: dsig_binfield::BinZkProfile::Everyday80, solana: None, floors: None };
        Network { of, code: Code { tree: [8; 4] }, node: String::new() }
    }

    fn opens() -> Vec<Act> {
        (1..=3).map(|n| Act::Open { vk: [n; 4], commitment: [9; 4], number: n }).collect()
    }

    #[test]
    fn idle_polls_do_no_work_and_a_changed_parent_only_drops_the_bad_middle() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("waits.json");
        let (net, kept) = (network(), Kept::default());
        let mut w = Waits { acts: opens(), dirty: true, ..Waits::default() };
        let mut checks = 0;
        w.refresh(&kept, &net, &[], &file, |_| { checks += 1; Ok(()) }).unwrap();
        assert_eq!((w.reconstructions, checks, w.replacements), (1, 3, 1));
        for _ in 0..10 {
            w.refresh(&kept, &net, &[], &file, |_| panic!("idle prefix")).unwrap();
        }
        assert_eq!((w.reconstructions, w.replacements), (1, 1));

        let changed = Next::of(&net.of, &net.code, &kept, &[], &w.acts[1..2]).unwrap().after;
        let mut good = vec![];
        for a in opens() {
            good.push(a);
            if Next::of(&net.of, &net.code, &changed, &[], &good).is_err() {
                good.pop();
            }
        }
        let mut last = None;
        w.refresh(&changed, &net, &[], &file, |b| {
            checks += 1;
            last = Some(b.proving_tape());
            Ok(())
        }).unwrap();
        assert_eq!(good, [opens()[0].clone(), opens()[2].clone()]);
        assert_eq!(w.acts, good);
        assert_eq!(last.unwrap(), Next::of(&net.of, &net.code, &changed, &[], &good).unwrap().batch.proving_tape());
        assert_eq!((w.reconstructions, checks, w.replacements), (2, 5, 2));
        assert_eq!(std::fs::read(&file).unwrap(), serde_json::to_vec(&good).unwrap());
    }

    #[test]
    fn room_refusal_rewinds_the_prefix_and_failed_rename_retries_without_replay() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("waits.json");
        std::fs::create_dir(&file).unwrap();
        let (net, mut kept) = (network(), Kept::default());
        let mut w = Waits { acts: opens(), ..Waits::default() };
        let mut checks = 0;
        let mut last = None;
        w.refresh(&kept, &net, &[], &file, |b| {
            checks += 1;
            if checks == 2 { return Err("no room".into()); }
            last = Some(b.proving_tape());
            Ok(())
        }).unwrap();
        assert!(w.dirty);
        assert_eq!((w.reconstructions, checks, w.replacements), (1, 3, 0));
        assert_eq!(w.acts, [opens()[0].clone(), opens()[2].clone()]);
        assert_eq!(last.unwrap(), Next::of(&net.of, &net.code, &kept, &[], &w.acts).unwrap().batch.proving_tape());
        std::fs::remove_dir(&file).unwrap();
        w.refresh(&kept, &net, &[], &file, |_| panic!("already checked")).unwrap();
        assert!(!w.dirty);
        assert_eq!((w.reconstructions, w.replacements), (1, 1));
        let before = w.acts.clone();
        assert!(w.append(&kept, opens().remove(1), |_| Err("refuse".into())).is_err());
        assert_eq!(w.acts, before);
        assert!(w.current(&kept) && !w.dirty);
        kept.below.insert([2; 4], Arc::new(Kept::default()));
        w.refresh(&kept, &net, &[], &file, |_| Ok(())).unwrap();
        assert_eq!((w.reconstructions, w.replacements), (2, 1));
    }
}
