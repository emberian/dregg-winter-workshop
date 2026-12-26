// SPDX-License-Identifier: AGPL-3.0-or-later
//! A network followed from outside: a light client that anybody runs, whose only sources are Solana and whoever serves the network's batches.
//!
//! It holds no key and no secret, and no node knows of it. From a server ([`Options::url`]: the network's front, or another follower) it takes the batches one after another
//! (`GET /light/batch/<n>`), and believes it in nothing:
//!
//! * a header is one that the committee's quorum signed, by the hand-overs from the manifest's entry;
//! * the data is what the header commits to, and has the deposits, the exits and the accounts that the header names;
//! * the ledger that the data makes of the last one ([`Ledger::replay`](panzk_zkvm::solana_squared::step::Ledger::replay)) has the root that the header has;
//! * and what Solana settled is Solana's to say: the ledger before the vault's next batch has the vault's state, and each of the last batches the digest that the vault keeps.
//!   Batches that lead elsewhere are thrown away, and the server that gave them is named.
//!
//! So it has the network's whole state from its beginning, keeps every batch, and answers as the network's own light client does ([`asked`]): a wallet, `solana-squared escape`
//! or another follower can ask it in the network's place, when the network is gone too. It goes by no step book: it follows a network whose ledger another version of this
//! program makes.
//!
//! What a server can still do is give nothing. Then `/ready` and the log say which batch Solana has settled that nobody here gives, and another `--url` helps.

use std::collections::BTreeMap;
use std::io::{BufReader, Read as _};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard};
use std::time::{Duration, Instant};

use dsig_solana_wire::bridge_vault::{Handoff, Header, cert_message};
use dsig_solana_wire::keccak::HostKeccak256;
use hyper::body::Incoming;
use hyper::{Method, Request, StatusCode};
use panzk_zkvm::solana_squared::batch::{Availability, Place};
use panzk_zkvm::solana_squared::operator::{Certificate, Step, certified, follow};
use panzk_zkvm::solana_squared::step::claims::key_of;
use panzk_zkvm::solana_squared::step::settle::header_of;
use panzk_zkvm::solana_squared::step::{Ledger, Root, narrow};
use serde_json::{Value, json};

use crate::book::{Held, PoolEnv, accounts_of, address_of, flows_of, unhex};
use crate::config::{NetworkManifest, decode_hex_exact};
use crate::core::{Headed, unpacked_walk, vault_json};
use crate::durable::Records;
use crate::l1::{L1Adapter as _, L1VaultSnapshot, SolanaRpcL1Client, is_local, rpc_url};
use crate::net::{Reply, query_num, refuse, reply};
use crate::note_history::{Kept, Told};
use crate::wire::{read_header, BinReader, BinWriter, decode_availability, encode_availability, read_op_cert, write_op_cert};

/// How often Solana is asked, a public RPC and one of this machine.
const LOOK: Duration = Duration::from_secs(15);
const LOOK_HERE: Duration = Duration::from_secs(1);
/// How long Solana may be silent before what is shown here may be old.
const SILENT: Duration = Duration::from_secs(180);
/// Batches that are asked for at once while there are many to catch up with. A front lets one address have twenty looks a second.
const AT_ONCE: u64 = 8;
/// The largest answer of a server.
const MOST: u64 = 256 << 20;
/// Batches after which the ledger is written down, so that a restart does not begin with the first.
const MARK: u64 = 64;

#[derive(Debug, clap::Args)]
pub struct Options {
    /// Where the network's batches are had: its front (`https://<host>/node`), or another follower. More than one: the next is asked where one gives nothing, or something wrong.
    #[arg(long, required = true)]
    pub url: Vec<String>,
    /// The network's manifest, from somebody you believe about which network it is. Without it the first server is asked for it, once, and the vault it names is printed: compare it.
    #[arg(long)]
    pub manifest: Option<PathBuf>,
    /// Where it keeps the batches, and goes on from after a restart.
    #[arg(long)]
    pub dir: PathBuf,
    #[arg(long, default_value = "127.0.0.1:18820")]
    pub bind_addr: String,
    /// Solana's RPC (default: the manifest's). What it says of the vault is believed.
    #[arg(long)]
    pub rpc_url: Option<String>,
}

/// A batch as it is kept.
#[derive(Clone)]
struct Batch {
    header: Header,
    cert: Certificate,
    data: Vec<u8>,
    availability: Availability,
}

impl Batch {
    fn to_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        w.fixed(&self.header.to_bytes());
        write_op_cert(&mut w, &self.cert);
        w.bytes(&self.data);
        w.bytes(&encode_availability(&self.availability));
        w.finish()
    }

    fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = BinReader::new(b);
        let most = MOST as usize;
        let s = Batch { header: Header::from_bytes(&r.fixed()?), cert: read_op_cert(&mut r)?, data: r.vec(most)?, availability: decode_availability(r.slice(most)?)? };
        r.is_empty().then_some(s)
    }

    /// What `GET /light/batch/<n>` answered, and the hand-overs with it. Nothing of it is checked but that it reads.
    fn of_json(v: &Value) -> Result<(Self, Vec<Step>), String> {
        let bytes = |name: &str| unhex(name, v[name].as_str().ok_or_else(|| format!("no {name}"))?);
        let header = read_header(&bytes("header_hex")?)?;
        let cert = bytes("cert_hex")?;
        let mut r = BinReader::new(&cert);
        let cert = read_op_cert(&mut r).filter(|_| r.is_empty()).ok_or("not a certificate")?;
        let availability = decode_availability(&bytes("availability_hex")?).ok_or("not an opening")?;
        let walk = unpacked_walk(&bytes("handoffs_hex")?).ok_or("not hand-overs")?;
        Ok((Batch { header, cert, data: bytes("data_hex")?, availability }, walk))
    }

    fn digest(&self) -> [u8; 32] {
        self.header.digest(&HostKeccak256)
    }
}

/// What a wallet checks a batch's header by, in the form of its light client: of what `GET /light/batch/<n>` answered.
pub(crate) fn package_of(v: &Value) -> Result<Vec<u8>, String> {
    let (b, walk) = Batch::of_json(v)?;
    Headed { walk: &walk, header: &b.header, cert: &b.cert, availability: &b.availability }.package()
}

/// The ledger before batch `next`.
#[derive(Clone)]
struct At {
    next: u64,
    inbox_chain: [u8; 32],
    /// The batches before it ([`Header::leaves`]).
    trail: [u8; 32],
    ledger: Ledger,
    /// The Solana accounts that came down, whose data the ledger has only the digests of.
    held: BTreeMap<[u8; 32], Held>,
}

impl At {
    fn to_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        w.u64(self.next);
        w.fixed(&self.inbox_chain);
        w.fixed(&self.trail);
        w.bytes(&self.ledger.to_snapshot_bytes());
        w.u32(self.held.len() as u32);
        for (k, h) in &self.held {
            w.fixed(k);
            h.write(&mut w);
        }
        w.finish()
    }

    fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = BinReader::new(b);
        let (next, inbox_chain, trail, ledger) = (r.u64()?, r.fixed()?, r.fixed()?, Ledger::from_snapshot_bytes(r.slice(MOST as usize)?)?);
        let held = (0..r.u32()?).map(|_| Some((r.fixed()?, Held::read(&mut r)?))).collect::<Option<_>>()?;
        r.is_empty().then_some(At { next, inbox_chain, trail, ledger, held })
    }

    /// Go on by `b`, which follows from here if its header is what its data makes of this ledger. After an error this is good for nothing.
    fn go_on(&mut self, b: &Batch) -> Result<(), String> {
        let h = &b.header;
        if h.seq != self.next || h.prev_state != self.ledger.commitment() {
            return Err("it does not go on from the batch before it".into());
        }
        let no = "published data that is no batch's";
        let (deposits, exits) = flows_of(&b.data).ok_or(no)?;
        let accounts = accounts_of(&b.data).ok_or(no)?;
        let at = Place { instance: h.instance, epoch: h.epoch, seq: h.seq, inbox_chain: self.inbox_chain, tip: h.tip, trail: self.trail };
        if header_of(&at, self.ledger.inbox, &h.prev_state, &h.post_state, &deposits, &exits, h.zoda).map_err(|e| format!("{e:?}"))? != *h {
            return Err("its header has other deposits or exits than its data, or names other batches before it".into());
        }
        self.ledger.replay(&b.data).map_err(|e| format!("its data makes no ledger: {e:?}"))?;
        if self.ledger.commitment() != h.post_state {
            return Err("its data makes another ledger than its header says".into());
        }
        self.held.extend(accounts);
        let ledger = &self.ledger;
        self.held.retain(|k, h| ledger.data_of(&key_of(k)) == Some(h.digest()));
        (self.next, self.inbox_chain, self.trail) = (h.seq + 1, h.inbox_chain, h.leaves(&HostKeccak256));
        Ok(())
    }
}

/// One that serves the network's batches, and what is wrong with it now.
struct Source {
    url: String,
    trouble: Option<String>,
    /// How often it gave something that is not the network's: the one that did so least is asked first.
    lied: u64,
}

/// What a follower has.
struct Follower {
    m: NetworkManifest,
    anchor: Handoff,
    /// The hand-overs since the manifest's entry.
    steps: Vec<Step>,
    batches: Records,
    marks: Records,
    at: At,
    /// The history of the account of private notes, where the network has one ([`crate::note_history`]).
    notes: Kept,
    pool: Option<(PoolEnv, Root)>,
    /// Solana's vault was last seen to have the state that the batches before this one make.
    agreed: u64,
    /// The number that the ledger on the disk is of.
    marked: u64,
    l1: Option<(L1VaultSnapshot, Instant)>,
    l1_trouble: Option<String>,
    sources: Vec<Source>,
    /// What cannot be put right by waiting.
    wrong: Option<String>,
}

const STEPS: &str = "steps";
const LEDGER: &str = "ledger";
const NOTES: &str = "notes";

fn disk(e: std::io::Error) -> String {
    format!("this follower's disk: {e}")
}

impl Follower {
    fn open(dir: &Path, m: NetworkManifest, urls: &[String]) -> Result<Self, String> {
        let anchor = m.handoff()?;
        if anchor.instance != m.vault_address()? {
            return Err("the manifest's committee is of another vault".into());
        }
        let (batches, marks) = (Records::open(&dir.join("batches")).map_err(disk)?, Records::open(&dir.join("state")).map_err(disk)?);
        let steps = marks.get(STEPS).ok().flatten().and_then(|b| crate::terms::read_steps(&b)).filter(|s| follow(&anchor, s).is_some()).unwrap_or_default();
        let at = At { next: 0, inbox_chain: [0; 32], trail: [0; 32], ledger: m.genesis_ledger()?, held: BTreeMap::new() };
        let sources = urls.iter().map(|u| Source { url: u.trim_end_matches('/').into(), trouble: None, lied: 0 }).collect();
        // It goes by no step book, so the name of the ledger is the manifest's.
        let named: [u8; 32] = decode_hex_exact("step_instance_hex", &m.step_instance_hex)?;
        let pool = PoolEnv::of(&m)?.map(|p| (p, dsig_solana_wire::claim_run::dg(&named)));
        let notes = marks.get(NOTES).ok().flatten().and_then(|b| Kept::from_bytes(&b)).unwrap_or_default();
        let mut f = Follower { m, anchor, steps, batches, marks, at, notes, pool, agreed: 0, marked: 0, l1: None, l1_trouble: None, sources, wrong: None };
        f.reload(u64::MAX)?;
        Ok(f)
    }

    /// The hand-overs to the entry of `epoch`.
    fn walk(&self, epoch: u64) -> &[Step] {
        let n = usize::try_from(epoch.saturating_sub(self.anchor.epoch)).unwrap_or(usize::MAX);
        &self.steps[..n.min(self.steps.len())]
    }

    fn kept(&self, seq: u64) -> Option<Batch> {
        self.batches.get(&seq.to_string()).ok().flatten().and_then(|b| Batch::from_bytes(&b)).filter(|b| b.header.seq == seq)
    }

    /// Have the ledger before batch `to`, or before the first that is not on the disk or is no good there, which is removed.
    fn reload(&mut self, to: u64) -> Result<(), String> {
        let marked = self.marks.get(LEDGER).ok().flatten().and_then(|b| At::from_bytes(&b)).filter(|a| a.next <= to);
        // The root in the file of the last batch before it: a ledger that is not of the batches here begins again.
        let marked = marked.filter(|a| a.next.checked_sub(1).and_then(|n| self.kept(n)).is_some_and(|b| b.header.post_state == a.ledger.commitment() && b.header.inbox_chain == a.inbox_chain && b.header.leaves(&HostKeccak256) == a.trail));
        let begin = |m: &NetworkManifest| Ok::<_, String>(At { next: 0, inbox_chain: [0; 32], trail: [0; 32], ledger: m.genesis_ledger()?, held: BTreeMap::new() });
        self.at = match marked {
            // Only a ledger that Solana's vault had is written there.
            Some(a) => {
                (self.marked, self.agreed) = (a.next, self.agreed.max(a.next));
                a
            }
            None => begin(&self.m)?,
        };
        while self.at.next < to {
            let Some(b) = self.kept(self.at.next) else { break };
            if let Err(e) = self.at.go_on(&b) {
                eprintln!("batch {} on this follower's disk is not good, and is asked for again: {e}", b.header.seq);
                self.batches.remove(&b.header.seq.to_string()).map_err(disk)?;
                return self.reload(b.header.seq);
            }
        }
        Ok(())
    }

    /// Whether the vault has other batches than the committee's word goes for: where many producers make them, the stake certifies them on Solana, and only what Solana settled is taken.
    fn by_committee(&self) -> bool {
        self.m.producers.is_none()
    }

    /// Whether `b`, which a server gave with the hand-overs `walk`, is the network's next batch.
    fn check(&self, b: &Batch, walk: &[Step]) -> Result<(), String> {
        let h = &b.header;
        if h.instance != self.anchor.instance || h.seq != self.at.next {
            return Err("a batch of another number, or of another vault".into());
        }
        if h.epoch != self.m.shares().epoch_of(h.seq) {
            return Err("a batch of another committee's numbers".into());
        }
        if self.by_committee() {
            // Those that are here, or more of them where it brings more.
            let walk = if walk.len() > self.steps.len() { walk } else { self.walk(h.epoch) };
            let entry = follow(&self.anchor, walk).ok_or("hand-overs that no quorum of the committee before signed")?;
            if entry.epoch != h.epoch {
                return Err("no hand-over to the committee of its number".into());
            }
            // Members who signed two hand-overs of one epoch are told apart by the one that the vault took.
            let there = self.l1.as_ref().and_then(|(l, _)| l.roster.to_handoff().ok()).filter(|t| t.epoch == entry.epoch);
            if there.is_some_and(|t| t != entry) {
                return Err("Solana has another committee for its number".into());
            }
            if !certified(&entry, &cert_message(&b.digest()), &b.cert) {
                return Err("no quorum of the committee signed it".into());
            }
        }
        if !b.availability.binds(h, &b.data) {
            return Err("other data than its header commits to".into());
        }
        if let Some((l1, _)) = self.l1.as_ref().filter(|(l, _)| l.kept().contains(&h.seq))
            && l1.settled[(h.seq - l1.kept().start) as usize] != b.digest()
        {
            return Err("Solana settled another batch of this number".into());
        }
        Ok(())
    }

    /// Take a batch that a server gave: what is wrong with it, if anything, and then everything is as it was. An error is this follower's own.
    fn take(&mut self, b: &Batch, walk: Vec<Step>) -> Result<Result<(), String>, String> {
        if let Err(e) = self.check(b, &walk) {
            return Ok(Err(e));
        }
        // They are good, or `check` had said so.
        if self.by_committee() && walk.len() > self.steps.len() {
            self.marks.put(STEPS, &crate::terms::write_steps(&walk)).map_err(disk)?;
            self.steps = walk;
        }
        let name = b.header.seq.to_string();
        // On the disk first: what is shown here is here after a restart.
        self.batches.put(&name, &b.to_bytes()).map_err(disk)?;
        if let Err(e) = self.at.go_on(b) {
            self.batches.remove(&name).map_err(disk)?;
            self.reload(b.header.seq)?;
            return Ok(Err(e));
        }
        Ok(Ok(()))
    }

    /// Compare with what Solana has: an error when the batches here lead elsewhere, and those since the two last agreed are gone then.
    fn agree(&mut self) -> Result<(), String> {
        let Some((l1, _)) = &self.l1 else { return Ok(()) };
        let (n, state, frozen) = (l1.seq, l1.state.clone(), l1.frozen);
        if n > self.at.next {
            return Ok(());
        }
        let here = if n == self.at.next { Some(self.at.ledger.commitment()) } else { self.kept(n).map(|b| b.header.prev_state) };
        if here.is_some_and(|h| h[..] == state[..]) {
            (self.agreed, self.wrong) = (n, None);
            // A vault that is frozen ends in that state, whatever was certified after it.
            if frozen && self.at.next > n {
                self.reload(n)?;
            }
            let due = self.marked + if frozen { 1 } else { MARK };
            if self.at.next == n && n >= due {
                self.marks.put(LEDGER, &self.at.to_bytes()).map_err(disk)?;
                self.marked = n;
            }
            return Ok(());
        }
        if n == 0 || self.agreed >= n {
            let e = format!("the vault's state before batch {n} on Solana is not the one that this network's batches make: the manifest is of another network, or the RPC at {} is of another chain", rpc_url(&self.m));
            self.wrong = Some(e.clone());
            return Err(e);
        }
        let from = self.agreed;
        for seq in from..self.at.next {
            self.batches.remove(&seq.to_string()).map_err(disk)?;
        }
        self.reload(from)?;
        Err(format!("the batches from {from} on that were given here do not lead to the state that Solana settled before batch {n}, though the committee signed them: they are thrown away"))
    }

    /// Why what is shown here may not be all there is.
    fn behind(&self) -> Option<String> {
        if let Some(w) = &self.wrong {
            return Some(w.clone());
        }
        let Some((l1, at)) = &self.l1 else { return Some(format!("Solana has not answered yet: {}", self.l1_trouble.as_deref().unwrap_or("wait"))) };
        if at.elapsed() > SILENT {
            return Some(format!("Solana has not answered for {} seconds: {}", at.elapsed().as_secs(), self.l1_trouble.as_deref().unwrap_or("")));
        }
        (l1.seq > self.at.next).then(|| {
            let lacks = format!("{} the batches from {} on, of which Solana has settled those before {}", crate::health::LACKS, self.at.next, l1.seq);
            let trouble = self.sources.iter().filter_map(|s| Some(format!("{}: {}", s.url, s.trouble.as_deref()?)));
            std::iter::once(lacks).chain(trouble).collect::<Vec<_>>().join("; ")
        })
    }

    fn account(&self, key: &Root) -> Result<Value, String> {
        let Some(seq) = self.at.next.checked_sub(1) else { return Ok(Value::Null) };
        let b = self.kept(seq).ok_or("the last batch is not on this follower's disk")?;
        let of = Headed { walk: self.walk(b.header.epoch), header: &b.header, cert: &b.cert, availability: &b.availability };
        of.account(&self.anchor, &self.at.ledger, self.at.held.get(&address_of(key)), key)
    }

    /// How much of the notes' history is here, if the ledger has gone on since: what a server is asked for.
    fn lacks_notes(&self) -> Option<[usize; 3]> {
        (self.pool.is_some() && self.notes.seq() != Some(self.at.next)).then(|| self.notes.had())
    }

    /// Take the notes' history that a server told, when it is of the ledger that is here. `false`: it is of an earlier or a later one, and another time will do.
    fn take_notes(&mut self, t: &Told) -> Result<bool, String> {
        let Some((pool, inst)) = self.pool.as_ref().filter(|_| t.seq == self.at.next) else { return Ok(false) };
        let a = self.at.ledger.get(&pool.notes).and_then(|a| a.as_vk()).and_then(|a| narrow(&a.commitment)).ok_or("the ledger has no account of private notes")?;
        self.notes.take(t, pool, *inst, &a)?;
        self.marks.put(NOTES, &self.notes.to_bytes()).map_err(disk)?;
        Ok(true)
    }

    fn note_history(&self, had: [usize; 3]) -> Result<Value, String> {
        let none = || match self.pool {
            Some(_) => format!("the history of the private notes after {} batches is not here", self.at.next),
            None => "this network has no private notes".into(),
        };
        self.notes.told(self.at.next, had).map(|t| t.json()).ok_or_else(none)
    }

    fn batch(&self, seq: u64) -> Result<Value, String> {
        let b = self.kept(seq).ok_or_else(|| format!("no batch {seq} here"))?;
        let settled = self.l1.as_ref().is_some_and(|(l, _)| l.seq > seq);
        Headed { walk: self.walk(b.header.epoch), header: &b.header, cert: &b.cert, availability: &b.availability }.batch(&b.data, settled)
    }

    fn status(&self) -> Value {
        let l1 = self.l1.as_ref().map(|(l, _)| l);
        let settled = Some(&self.at.ledger).filter(|_| l1.is_some_and(|l| l.seq == self.at.next));
        json!({
            "role": "follower", "certified_seq": self.at.next.checked_sub(1), "l1_seq": l1.map(|l| l.seq), "l1_slot": l1.map(|l| l.slot), "agreed_seq": self.agreed,
            "notes_seq": self.notes.seq(), "shows_settled": l1.is_some_and(|l| l.seq <= self.at.next), "behind": self.behind(),
            "vault": l1.map(|l| vault_json(l, l.slot, settled)),
            "l1": { "answered_ms_ago": self.l1.as_ref().map(|(_, t)| t.elapsed().as_millis() as u64), "patience_ms": SILENT.as_millis() as u64, "error": self.l1_trouble },
            "sources": self.sources.iter().map(|s| json!({ "url": s.url, "trouble": s.trouble, "gave_wrong": s.lied })).collect::<Vec<_>>(),
        })
    }
}

/// What a server said to a question.
enum Said {
    Got(Value),
    /// It answered, and has none.
    None(String),
}

fn get(agent: &ureq::Agent, url: &str) -> Result<Said, String> {
    let (status, r) = match agent.get(url).call() {
        Ok(r) => (200, r),
        // One that is asked too often says so with a status like this, and one with nothing to give with another.
        Err(ureq::Error::Status(s, _)) if s == 429 || s >= 500 => return Err(format!("HTTP {s}")),
        Err(ureq::Error::Status(s, r)) => (s, r),
        Err(e) => return Err(format!("no answer: {e}")),
    };
    let mut v: Value = serde_json::from_reader(BufReader::new(r.into_reader().take(MOST))).map_err(|e| format!("HTTP {status}, and not JSON: {e}"))?;
    Ok(match v["ok"].take() {
        Value::Null => Said::None(v["error"].as_str().unwrap_or("nothing").chars().take(200).collect()),
        ok => Said::Got(ok),
    })
}

struct Shared {
    f: Mutex<Follower>,
    agent: ureq::Agent,
}

impl Shared {
    fn lock(&self) -> MutexGuard<'_, Follower> {
        self.f.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Say what is new of a server once, and not every time it is asked.
    fn note(&self, i: usize, trouble: Option<String>) {
        let mut f = self.lock();
        let s = &mut f.sources[i];
        if s.trouble != trouble {
            match &trouble {
                Some(t) => eprintln!("{}: {t}", s.url),
                None => eprintln!("{}: answers again", s.url),
            }
            s.trouble = trouble;
        }
    }

    /// The servers, those first that gave nothing wrong.
    fn order(&self) -> Vec<(usize, String)> {
        let f = self.lock();
        let mut all: Vec<_> = f.sources.iter().enumerate().map(|(i, s)| (s.lied, i, s.url.clone())).collect();
        all.sort();
        all.into_iter().map(|(_, i, u)| (i, u)).collect()
    }

    /// Ask for batch `seq` and take it, or `had`, what the server of that place said already: whether it was had. `settled`: Solana has it, so a server that has none lacks something.
    fn one(&self, seq: u64, settled: bool, mut had: Option<(usize, Result<Said, String>)>) -> bool {
        for (i, url) in self.order() {
            let said = had.take_if(|h| h.0 == i).map_or_else(|| get(&self.agent, &format!("{url}/light/batch/{seq}")), |h| h.1);
            let trouble = match said {
                Ok(Said::Got(v)) => {
                    let taken = match Batch::of_json(&v) {
                        Ok((b, walk)) => self.lock().take(&b, walk),
                        Err(e) => Ok(Err(e)),
                    };
                    match taken {
                        Ok(Ok(())) => {
                            self.note(i, None);
                            return true;
                        }
                        Err(e) => {
                            eprintln!("{e}");
                            self.lock().wrong = Some(e);
                            return false;
                        }
                        Ok(Err(e)) => {
                            self.lock().sources[i].lied += 1;
                            Some(format!("what it gave for batch {seq} is not the network's: {e}"))
                        }
                    }
                }
                Ok(Said::None(why)) => settled.then(|| format!("it does not give batch {seq}, which Solana has settled: {why}")),
                Err(e) => Some(e),
            };
            self.note(i, trouble);
        }
        false
    }

    /// Go on for as long as there is something new.
    fn catch_up(&self) -> Result<(), String> {
        let mut told = Instant::now();
        loop {
            let (next, end, head) = {
                let f = self.lock();
                let Some((l1, _)) = &f.l1 else { return Ok(()) };
                (f.at.next, l1.seq, !l1.frozen && f.by_committee())
            };
            if next >= end {
                self.lock().agree()?;
                // What the committee has certified and Solana has not settled yet.
                if !head || !self.one(next, false, None) {
                    return Ok(());
                }
                continue;
            }
            let (i, first) = self.order().swap_remove(0);
            let (agent, first) = (&self.agent, &first);
            // The first server is asked for some at once, and the others for those that it does not give.
            let some: Vec<_> = std::thread::scope(|s| {
                let asked: Vec<_> = (next..end.min(next + AT_ONCE)).map(|n| (n, s.spawn(move || get(agent, &format!("{first}/light/batch/{n}"))))).collect();
                asked.into_iter().map(|(n, t)| (n, t.join().unwrap_or_else(|_| Err("the question broke off".into())))).collect()
            });
            for (n, said) in some {
                if !self.one(n, true, Some((i, said))) {
                    return Ok(());
                }
            }
            if told.elapsed() > Duration::from_secs(10) {
                told = Instant::now();
                eprintln!("{} of {end} batches are here and good", self.lock().at.next);
            }
        }
    }

    /// Have the notes' history after the last batch here, from the first server that has it. What one tells is judged by the ledger, and what is no good is asked for again from the beginning.
    fn notes(&self) {
        let Some(had) = self.lock().lacks_notes() else { return };
        for (_, url) in self.order() {
            for [l, s, r] in [had, [0; 3]] {
                let Ok(Said::Got(v)) = get(&self.agent, &format!("{url}/light/notes?leaves={l}&spent={s}&records={r}")) else { break };
                let Ok(told) = serde_json::from_value::<Told>(v) else { break };
                let mut f = self.lock();
                let kept = f.notes.clone();
                if [l, s, r] == [0; 3] {
                    f.notes = Kept::default();
                }
                match f.take_notes(&told) {
                    Ok(true) => return,
                    Ok(false) => {
                        f.notes = kept;
                        return;
                    }
                    Err(e) => {
                        f.notes = kept;
                        eprintln!("{url}: the notes' history that it gave is not this network's: {e}");
                    }
                }
            }
        }
    }

    /// Look at Solana, and then for what is new.
    fn look(&self, l1: &SolanaRpcL1Client) {
        match l1.observe_vault() {
            Ok(s) => {
                let mut f = self.lock();
                if f.l1_trouble.take().is_some() {
                    eprintln!("Solana answers again");
                }
                if s.frozen && !f.l1.as_ref().is_some_and(|(l, _)| l.frozen) {
                    eprintln!("the vault is frozen in its state before batch {}: what anybody has there leaves by `solana-squared escape`", s.seq);
                }
                // One that is behind the last answer says nothing new.
                if f.l1.as_ref().is_none_or(|(l, _)| (l.slot, l.seq) <= (s.slot, s.seq)) {
                    f.l1 = Some((s, Instant::now()));
                }
            }
            Err(e) => {
                let mut f = self.lock();
                if f.l1_trouble.as_ref() != Some(&e) {
                    eprintln!("Solana: {e}");
                }
                f.l1_trouble = Some(e);
                return;
            }
        }
        if let Err(e) = self.catch_up() {
            eprintln!("{e}");
            let mut f = self.lock();
            // Whoever is asked first gave them.
            if f.wrong.is_none()
                && let Some(s) = f.sources.iter_mut().min_by_key(|s| s.lied)
            {
                (s.lied, s.trouble) = (s.lied + 1, Some(e));
            }
        }
        self.notes();
    }

    fn answer(&self, path: &str, query: Option<&str>) -> Result<Value, (StatusCode, String)> {
        let no = |e| (StatusCode::BAD_REQUEST, e);
        let f = self.lock();
        match path {
            "/status" => Ok(f.status()),
            "/ready" => f.behind().map_or_else(|| Ok(json!("ready")), |e| Err((StatusCode::SERVICE_UNAVAILABLE, e))),
            "/manifest" => serde_json::to_value(f.m.for_strangers()).map_err(|e| no(e.to_string())),
            "/network" => f.m.as_named().map_err(no),
            "/light/notes" => f.note_history(["leaves", "spent", "records"].map(|n| query_num(query, n).unwrap_or(0))).map_err(no),
            _ => {
                if let Some(n) = path.strip_prefix("/light/batch/") {
                    return f.batch(n.parse().map_err(|_| no("a batch's number".into()))?).map_err(no);
                }
                let key = path.strip_prefix("/light/account/").ok_or((StatusCode::NOT_FOUND, "no such thing here".to_string()))?;
                let key: [u8; 32] = decode_hex_exact("an account", key).map_err(no)?;
                f.account(&key_of(&key)).map_err(no)
            }
        }
    }

    async fn serve(self: Arc<Self>, req: Request<Incoming>) -> Reply {
        let (path, query) = (req.uri().path().to_string(), req.uri().query().map(str::to_owned));
        if req.method() == Method::GET && path == "/health" {
            return reply(StatusCode::OK, json!({ "ok": { "status": "ready", "role": "follower" } }).to_string().into_bytes(), true);
        }
        if req.method() != Method::GET || !asked(&path) {
            return refuse(StatusCode::NOT_FOUND, "a follower answers what a light client is asked of batches and accounts, and nothing else");
        }
        match tokio::task::spawn_blocking(move || self.answer(&path, query.as_deref())).await {
            Ok(Ok(v)) => reply(StatusCode::OK, json!({ "ok": v }).to_string().into_bytes(), true),
            Ok(Err((s, why))) => refuse(s, &why),
            Err(_) => refuse(StatusCode::INTERNAL_SERVER_ERROR, "it broke off"),
        }
    }
}

/// Whether `GET <path>` is a question that a follower answers. Each is one of the network's own light client, with the same answer.
pub fn asked(path: &str) -> bool {
    matches!(path, "/status" | "/ready" | "/manifest" | "/network" | "/light/notes")
        || path.strip_prefix("/light/batch/").is_some_and(|n| matches!(n.len(), 1..=19) && n.bytes().all(|c| c.is_ascii_digit()))
        || path.strip_prefix("/light/account/").is_some_and(|k| k.len() == 64 && k.bytes().all(|c| c.is_ascii_hexdigit()))
}

/// The manifest that this follower goes by: the one in its directory, once it has one, whatever the servers say later.
fn manifest(o: &Options) -> Result<NetworkManifest, String> {
    let file = o.dir.join("network.toml");
    let given = o.manifest.as_ref().map(NetworkManifest::load).transpose()?;
    let m = if file.exists() {
        let kept = NetworkManifest::load(&file)?;
        if given.is_some_and(|g| g.vault_address_hex != kept.vault_address_hex || g.handoff_hex != kept.handoff_hex) {
            return Err(format!("{} follows another network than the manifest's: name another --dir", o.dir.display()));
        }
        kept
    } else {
        let m = match given {
            Some(m) => m,
            None => NetworkManifest::load(&o.url[0]).map_err(|e| format!("{e}. A server that does not show its network's manifest leaves you to get it elsewhere: --manifest <file>"))?,
        }
        .for_strangers();
        m.save(&file)?;
        m
    };
    Ok(match &o.rpc_url {
        Some(u) => NetworkManifest { l1_rpc_url: u.clone(), ..m },
        None => m,
    })
}

/// Follow until the process ends.
pub fn run(o: &Options) -> Result<(), String> {
    let m = manifest(o)?;
    let l1 = SolanaRpcL1Client::from_manifest(&m, None, None)?;
    let (name, vault, every) = (m.name.clone(), bs58::encode(m.vault_address()?).into_string(), if is_local(&rpc_url(&m)) { LOOK_HERE } else { LOOK });
    let f = Follower::open(&o.dir, m, &o.url)?;
    println!("following {name:?}, the vault {vault} on Solana; {} batches are here", f.at.next);
    let shared = Arc::new(Shared { f: Mutex::new(f), agent: ureq::AgentBuilder::new().timeout_connect(Duration::from_secs(10)).timeout(Duration::from_secs(60)).build() });
    let looks = shared.clone();
    std::thread::Builder::new()
        .name("follows".into())
        .spawn(move || {
            let mut was = None;
            loop {
                looks.look(&l1);
                let now = {
                    let f = looks.lock();
                    (f.at.next, f.l1.as_ref().map_or(0, |(l, _)| l.seq), f.behind().is_none())
                };
                if was != Some(now) && now.2 {
                    println!("{} batches are here and good, and Solana has settled {}", now.0, now.1);
                }
                was = Some(now);
                std::thread::sleep(every);
            }
        })
        .map_err(|e| e.to_string())?;
    tokio::runtime::Builder::new_multi_thread().enable_all().build().map_err(|e| format!("tokio: {e}"))?.block_on(async {
        let listener = tokio::net::TcpListener::bind(&o.bind_addr).await.map_err(|e| format!("{}: {e}", o.bind_addr))?;
        println!("it answers at http://{}", o.bind_addr);
        crate::front::listen(listener, 64, move |_, req| shared.clone().serve(req)).await;
        Ok(())
    })
}
