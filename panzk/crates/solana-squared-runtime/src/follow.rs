// SPDX-License-Identifier: AGPL-3.0-or-later
//! A network followed from outside: a light client that anybody runs, whose only sources are Solana and whoever serves the network's batches.
//!
//! It holds no key and no secret, and no node knows of it. From a server ([`Options::url`]: the network's front, or another follower) it takes the batches one after another
//! (`GET /light/batch/<n>`), and believes it in nothing:
//!
//! * a header is one that the committee's quorum signed, by the hand-overs from the manifest's entry. The hand-overs are believed when they lead to the entry that Solana has: those of the epochs before
//!   it are shown to do so before any batch is taken by them. Where many producers vote for stake it is more than two thirds of the stake that the manifest names, or Solana has settled that very header;
//! * the data is what the header commits to, and has the deposits, the exits and the accounts that the header names;
//! * the ledger that the data makes of the last one ([`Ledger::replay`](panzk_zkvm::solana_squared::step::Ledger::replay)) has the root that the header has;
//! * and what Solana settled is Solana's to say: the ledger before the vault's next batch has the vault's state, and each of the last batches the digest that the vault keeps.
//!   Batches that lead elsewhere are thrown away, and the server that gave them is named.
//!
//! So it has the network's whole state from its beginning, keeps every batch, and answers as the network's own light client does ([`asked`]): a wallet, `solana-squared escape`
//! or another follower can ask it in the network's place, when the network is gone too. It goes by no step book: it follows a network whose ledger another version of this
//! program makes.
//!
//! A wallet can keep the last settled ledger and its notes while the network runs (`GET /exit.ssq`). If nothing else settles, this is the same file the follower writes on freeze.
//!
//! What a server can still do is give nothing. Then `/ready` and the log say which batch Solana has settled that nobody here gives, and another `--url` helps.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::io::{BufReader, Read as _};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard};
use std::time::{Duration, Instant};

use dsig_solana_wire::bridge_vault::{Handoff, Header, cert_message};
use dsig_solana_wire::keccak::HostKeccak256;
use hyper::body::Incoming;
use hyper::header::{self, HeaderValue};
use hyper::{Method, Request, StatusCode};
use panzk_zkvm::solana_squared::batch::{Availability, Place};
use panzk_zkvm::solana_squared::evidence::StepChain;
use panzk_zkvm::solana_squared::operator::{Certificate, Step, certified, follow};
use panzk_zkvm::solana_squared::shielded_amm::Shielded;
use panzk_zkvm::solana_squared::step::child::Code;
use panzk_zkvm::solana_squared::step::claims::key_of;
use panzk_zkvm::solana_squared::step::settle::header_of;
use panzk_zkvm::solana_squared::step::{Ledger, Root, narrow};
use serde_json::{Value, json};

use crate::below::{self, Below};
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
/// How often the servers are asked for the next batch, whether Solana has settled it or not. When all of a network's machines are gone at once, its people leave the frozen vault by the state that Solana
/// settled last, and whoever was behind it then opens nothing with what is here.
const NEXT: Duration = Duration::from_secs(1);
/// A follower that is further behind Solana than so many batches has the notes' history of a server when it is level, and not of each batch.
const NOTED: u64 = 64;
/// How long Solana may be silent before what is shown here may be old.
const SILENT: Duration = Duration::from_secs(180);
/// Batches that are asked for at once while there are many to catch up with. A front lets one address have twenty looks a second.
const AT_ONCE: u64 = 8;
/// How long a server has for a batch that Solana has not settled. One that says nothing would hold up the others' for longer than the network takes to make several.
const SOON: Duration = Duration::from_secs(5);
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
    /// Expected SHA-256 digest (64 hex chars) of the local `--manifest` file. Refuses URLs, requires `--manifest`, and checks the digest on every start.
    #[arg(long)]
    pub manifest_sha256: Option<String>,
    /// Where it keeps the batches, and goes on from after a restart.
    #[arg(long)]
    pub dir: PathBuf,
    #[arg(long, default_value = "127.0.0.1:18820")]
    pub bind_addr: String,
    /// Solana's RPC (default: the manifest's). What it says of the vault is believed.
    #[arg(long)]
    pub rpc_url: Option<String>,
    /// Maximum bytes stored under `--dir` (e.g. `20G`, `512M`, `65536`). When reached, further writes stop, kept data remains readable, and `/ready` returns 503.
    #[arg(long, value_parser = parse_disk_limit)]
    pub max_disk: Option<u64>,
}

/// Parse a positive byte limit such as `20G`, `512M`, `64K`, or raw bytes.
pub(crate) fn parse_disk_limit(s: &str) -> Result<u64, String> {
    let raw = s.trim();
    if raw.is_empty() {
        return Err("disk limit must not be empty".into());
    }
    let split = raw.find(|c: char| !c.is_ascii_digit()).unwrap_or(raw.len());
    let (digits, unit) = raw.split_at(split);
    let n: u64 = digits.parse().map_err(|_| format!("invalid disk limit {s:?}: use e.g. 20G, 512M, 64K or bytes"))?;
    let mult: u64 = match unit.to_ascii_uppercase().as_str() {
        "" | "B" => 1,
        "K" | "KB" | "KIB" => 1 << 10,
        "M" | "MB" | "MIB" => 1 << 20,
        "G" | "GB" | "GIB" => 1 << 30,
        "T" | "TB" | "TIB" => 1 << 40,
        _ => return Err(format!("invalid disk limit unit in {s:?}: use B, K, M, G or T")),
    };
    let bytes = n.checked_mul(mult).ok_or_else(|| format!("disk limit {s:?} overflows u64"))?;
    if bytes == 0 {
        return Err("disk limit must be greater than zero".into());
    }
    Ok(bytes)
}

fn file_len(path: &Path) -> u64 {
    std::fs::metadata(path).map_or(0, |m| m.len())
}

fn dir_bytes(dir: &Path) -> u64 {
    let Ok(entries) = std::fs::read_dir(dir) else { return 0 };
    let mut total = 0u64;
    for entry in entries.flatten() {
        let path = entry.path();
        let Ok(meta) = std::fs::symlink_metadata(&path) else { continue };
        if meta.is_dir() {
            total = total.saturating_add(dir_bytes(&path));
        } else if meta.is_file() {
            total = total.saturating_add(meta.len());
        }
    }
    total
}

/// Exact byte length on disk of a [`Records`] file (`durable.rs::framed`).
fn record_frame_len(name: &str, value_len: usize) -> u64 {
    (8 + 4 + name.len() + 8 + value_len + 32) as u64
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

/// What a follower does with the data of batch `seq`, and with its own mark after that: whether it reads it again, with the root `post`.
#[cfg(all(test, feature = "litesvm-backend"))]
pub(crate) fn reads_back(seq: u64, at: &mut (Ledger, BTreeMap<[u8; 32], Held>), data: &[u8], post: &[u8; 50]) -> Result<(), String> {
    flows_of(data).ok_or("published data that is no batch's")?;
    let accounts = accounts_of(data).ok_or("published data that is no batch's")?;
    at.0.replay(data).map_err(|e| format!("its data makes no ledger: {e:?}"))?;
    at.1.extend(accounts);
    let ledger = &at.0;
    at.1.retain(|k, h| ledger.data_of(&key_of(k)) == Some(h.digest()));
    let whole = At { next: seq + 1, inbox_chain: [0; 32], trail: [0; 32], ledger: at.0.clone(), held: at.1.clone() };
    let read = At::from_bytes(&whole.to_bytes()).ok_or("its own mark does not read")?;
    if read.ledger.commitment() == *post && read.held == at.1 { Ok(()) } else { Err("it has another ledger".into()) }
}

/// One that serves the network's batches, and what is wrong with it now.
struct Source {
    url: String,
    trouble: Option<String>,
    /// It did not answer the last question for a batch.
    silent: bool,
    /// How often it gave something that is not the network's: the one that did so least is asked first.
    lied: u64,
    /// Whether it gave a batch since the ledger here was last seen to be Solana's.
    gave: bool,
}

/// After how many batches Solana's vault has its state, by the batches that a follower has ([`Follower::cut`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Cut {
    /// After so many, and after no other number that the vault's count allows.
    At(u64),
    /// Not among the batches here yet, or one of them is not on the disk.
    Later,
    /// After both, of a vault that counts proofs: the same state and inbox twice, and which of the two Solana settled nothing here tells.
    Twice(u64, u64),
    /// After none of the batches here up to so many, the most that the vault's count allows: they lead elsewhere.
    Elsewhere(u64),
}

/// How far [`Follower::cut`] has read the batches on the disk for one answer of a vault that counts proofs, so that each is read once while they come.
struct Scan {
    /// Solana's count, state and inbox, and the first number looked at.
    asked: (u64, Vec<u8>, u64, u64),
    /// The batches before this were read: what they consumed in all, and the first number among them after which they leave Solana's state and inbox.
    to: u64,
    inbox: Option<u64>,
    found: Option<u64>,
}

/// What a follower has.
struct Follower {
    m: NetworkManifest,
    anchor: Handoff,
    /// The hand-overs since the manifest's entry.
    steps: Vec<Step>,
    /// So many of them lead to an entry that Solana has had. One after those may be another than Solana will take, if members signed two.
    sure: usize,
    dir: PathBuf,
    batches: Records,
    marks: Records,
    /// Bytes currently kept under `dir`, tracked incrementally to enforce `max_disk_bytes` in O(1).
    used_bytes: u64,
    /// Hard cap on bytes under `dir`, when set (`--max-disk`).
    max_disk_bytes: Option<u64>,
    /// Set once a write would exceed `max_disk_bytes`; `/ready` returns 503 while existing data stays readable.
    disk_full: Option<String>,
    at: At,
    /// The history of the account of private notes, where the network has one ([`crate::note_history`]).
    notes: Kept,
    pool: Option<(PoolEnv, Root)>,
    /// The network's step chain and code for ledgers inside this one (`GET /ledger/<account>/…`).
    of: StepChain,
    below_code: Option<Code>,
    /// Verified child-ledger states keyed by `(outer_account, committed_root)`, kept across unsettled
    /// batches so a freeze rollback to an earlier L1-settled batch still serves the settled child state.
    below: BTreeMap<(Root, Root), Arc<below::Kept>>,
    /// Solana's vault was last seen to have the state that the batches before this one make.
    agreed: u64,
    /// The number that the ledger on the disk is of.
    marked: u64,
    /// The ledger before a batch that Solana has not come to. It goes to the disk when Solana has, for the one that is here then is a later one.
    due: Option<(u64, Vec<u8>)>,
    /// Whether the end of a frozen network is written down here ([`crate::exit_file`]).
    ended: bool,
    /// Whether it tried to make the notes' history of a frozen vault of the batches here ([`Self::notes_back`]): once is enough.
    back: bool,
    l1: Option<(L1VaultSnapshot, Instant)>,
    l1_trouble: Option<String>,
    sources: Vec<Source>,
    /// Who is asked first, whatever it gave wrong, since two servers gave batches of two signed histories ([`Self::take`]): each of them in turn, until the ledger here is Solana's.
    lead: Option<usize>,
    /// What cannot be put right by waiting.
    wrong: Option<String>,
    scan: RefCell<Option<Scan>>,
}

const EXIT: &str = "/exit.ssq";
const STEPS: &str = "steps";
const LEDGER: &str = "ledger";
const NOTES: &str = "notes";
const BELOW: &str = "below";
const BELOW_ROOTS_MAGIC: &[u8; 6] = b"BLWR01";

fn write_below_roots(w: &mut BinWriter, map: &BTreeMap<(Root, Root), Arc<below::Kept>>) {
    w.fixed(BELOW_ROOTS_MAGIC);
    w.u32(map.len() as u32);
    for ((k, root), kept) in map {
        w.root(k);
        w.root(root);
        kept.write(w);
    }
}

fn read_below_roots(r: &mut BinReader<'_>) -> Option<BTreeMap<(Root, Root), Arc<below::Kept>>> {
    if r.fixed::<6>()? != *BELOW_ROOTS_MAGIC {
        return None;
    }
    (0..r.u32()?)
        .map(|_| Some(((r.root()?, r.root()?), Arc::new(below::Kept::read(r)?))))
        .collect()
}

/// Verify that every child ledger in `below` (recursively) matches the account commitment in `parent`.
fn verify_below_tree(parent: &Ledger, below: &Below, code: &Code) -> Result<(), String> {
    let vk = code.digest();
    for (child_key, kept) in below {
        let a = parent
            .get(child_key)
            .and_then(|a| a.as_vk())
            .filter(|v| v.vk == vk)
            .ok_or_else(|| "a child ledger that the ledger above does not have".to_string())?;
        let want = narrow(&a.commitment).ok_or_else(|| "a child ledger with a wide commitment".to_string())?;
        if kept.ledger.root() != want {
            return Err("a child ledger whose root is not what the ledger above commits to".into());
        }
        verify_below_tree(&kept.ledger, &kept.below, code)?;
    }
    Ok(())
}

/// Whether every child ledger inside `ledger` that has settled is already cached with its committed root. Of an account that came under their key with another root, and never settled, there is no state to have.
fn below_complete(ledger: &Ledger, below: &Below, code: &Code) -> bool {
    let vk = code.digest();
    let empty = Ledger::default().root();
    ledger.accounts().all(|(k, a)| {
        let Some(v) = a.as_vk().filter(|v| v.vk == vk) else { return true };
        let Some(want) = narrow(&v.commitment) else { return true };
        if want == empty || below::as_it_came(ledger, k, v) {
            return true;
        }
        below.get(k).is_some_and(|sub| sub.ledger.root() == want && below_complete(&sub.ledger, &sub.below, code))
    })
}

fn disk(e: std::io::Error) -> String {
    format!("this follower's disk: {e}")
}

impl Follower {
    #[cfg(test)]
    fn open(dir: &Path, m: NetworkManifest, urls: &[String]) -> Result<Self, String> {
        Self::open_with_limit(dir, m, urls, None)
    }

    fn open_with_limit(dir: &Path, m: NetworkManifest, urls: &[String], max_disk_bytes: Option<u64>) -> Result<Self, String> {
        let anchor = m.handoff()?;
        if anchor.instance != m.vault_address()? {
            return Err("the manifest's committee is of another vault".into());
        }
        let (batches, marks) = (Records::open(&dir.join("batches")).map_err(disk)?, Records::open(&dir.join("state")).map_err(disk)?);
        let steps = marks.get(STEPS).ok().flatten().and_then(|b| crate::terms::read_steps(&b)).filter(|s| follow(&anchor, s).is_some()).unwrap_or_default();
        let at = At { next: 0, inbox_chain: [0; 32], trail: [0; 32], ledger: m.genesis_ledger()?, held: BTreeMap::new() };
        let sources = urls.iter().map(|u| Source { url: u.trim_end_matches('/').into(), trouble: None, silent: false, lied: 0, gave: false }).collect();
        // It goes by no step book, so the name of the ledger is the manifest's.
        let named: [u8; 32] = decode_hex_exact("step_instance_hex", &m.step_instance_hex)?;
        let pool = PoolEnv::of(&m)?.map(|p| (p, dsig_solana_wire::claim_run::dg(&named)));
        let of = m.step_chain()?;
        let below_code = m.execution.tree()?.map(|tree| Code { tree });
        let notes = marks.get(NOTES).ok().flatten().and_then(|b| Kept::from_bytes(&b)).unwrap_or_default();
        let mut below = marks
            .get(BELOW)
            .ok()
            .flatten()
            .and_then(|b| {
                let mut r = BinReader::new(&b);
                read_below_roots(&mut r).filter(|_| r.is_empty())
            })
            .unwrap_or_default();
        if let Some(code) = &below_code {
            below.retain(|(_, root), kept| {
                kept.ledger.root() == *root && verify_below_tree(&kept.ledger, &kept.below, code).is_ok()
            });
        }
        let used_bytes = dir_bytes(dir);
        let disk_full = max_disk_bytes
            .filter(|&limit| used_bytes > limit)
            .map(|limit| format!("disk limit reached: {used_bytes} bytes already used of {limit} allowed in {}", dir.display()));
        let mut f = Follower {
            m, anchor, steps, sure: 0, dir: dir.into(), ended: false, batches, marks, used_bytes, max_disk_bytes, disk_full, at, notes, pool, of, below_code, below, agreed: 0, marked: 0, due: None, back: false, l1: None, l1_trouble: None, sources, lead: None, wrong: None, scan: RefCell::new(None),
        };
        f.reload(u64::MAX)?;
        Ok(f)
    }

    fn check_disk_room(&mut self, path: &Path, new_len: u64) -> Result<(u64, u64), String> {
        let old_len = file_len(path);
        let next = self.used_bytes.saturating_sub(old_len).saturating_add(new_len);
        if let Some(limit) = self.max_disk_bytes
            && next > limit
        {
            let msg = format!("disk limit reached: writing {} would use {next} bytes of {limit} allowed in {}", path.display(), self.dir.display());
            self.disk_full = Some(msg.clone());
            return Err(msg);
        }
        Ok((old_len, next))
    }

    fn put_batch(&mut self, name: &str, bytes: &[u8]) -> Result<(), String> {
        let path = self.dir.join("batches").join(name);
        let (_, next) = self.check_disk_room(&path, record_frame_len(name, bytes.len()))?;
        self.batches.put(name, bytes).map_err(disk)?;
        self.used_bytes = next;
        self.disk_full = None;
        Ok(())
    }

    fn remove_batch(&mut self, name: &str) -> Result<(), String> {
        *self.scan.get_mut() = None;
        let old_len = file_len(&self.dir.join("batches").join(name));
        self.batches.remove(name).map_err(disk)?;
        self.used_bytes = self.used_bytes.saturating_sub(old_len);
        if self.max_disk_bytes.is_none_or(|limit| self.used_bytes <= limit) {
            self.disk_full = None;
        }
        Ok(())
    }

    fn put_mark(&mut self, name: &str, bytes: &[u8]) -> Result<(), String> {
        let path = self.dir.join("state").join(name);
        let (_, next) = self.check_disk_room(&path, record_frame_len(name, bytes.len()))?;
        self.marks.put(name, bytes).map_err(disk)?;
        self.used_bytes = next;
        self.disk_full = None;
        Ok(())
    }

    /// The hand-overs to the entry of `epoch`.
    fn walk(&self, epoch: u64) -> &[Step] {
        let n = usize::try_from(epoch.saturating_sub(self.anchor.epoch)).unwrap_or(usize::MAX);
        &self.steps[..n.min(self.steps.len())]
    }

    /// Solana's entry, where the vault has entries: one that settles by proofs may keep the name of a committee alone, and no entry before it.
    fn entry_there(&self) -> Option<Handoff> {
        let t = self.l1.as_ref()?.0.roster.to_handoff().ok()?;
        (self.by_committee() && t.instance == self.anchor.instance && (t == self.anchor || t.epoch > self.anchor.epoch && t.prev_entry != [0; 32])).then_some(t)
    }

    /// How many of `steps` lead to an entry that Solana has or that its entry names as the one before. An error when they lead elsewhere.
    fn led(&self, steps: &[Step]) -> Result<usize, String> {
        let Some(t) = self.entry_there() else { return Ok(0) };
        let entry = |n: usize| n.checked_sub(1).map_or(Some(&self.anchor), |i| steps.get(i).map(|s| &s.next));
        let n = usize::try_from(t.epoch - self.anchor.epoch).map_err(|_| "an epoch out of reach")?;
        let same = match (entry(n), n.checked_sub(1)) {
            (Some(e), _) => (*e == t).then_some(n),
            (None, Some(before)) if entry(before).is_some() => entry(before).filter(|e| e.digest(&HostKeccak256) == t.prev_entry).map(|_| before),
            _ => return Ok(0),
        };
        same.ok_or_else(|| format!("hand-overs to another committee than Solana's of epoch {}", t.epoch))
    }

    /// Hold the hand-overs here against Solana's entry. Those that lead elsewhere are thrown away with every batch that was taken by them: a quorum of the committee before signed two.
    fn settle_steps(&mut self) -> Result<(), String> {
        let e = match self.led(&self.steps) {
            Ok(n) => {
                self.sure = self.sure.max(n);
                return Ok(());
            }
            Err(e) => e,
        };
        let from = self.m.shares().start(self.anchor.epoch + self.sure as u64 + 1);
        self.steps.truncate(self.sure);
        let steps_bytes = crate::terms::write_steps(&self.steps);
        self.put_mark(STEPS, &steps_bytes)?;
        self.throw_away(from)?;
        Err(format!("{e}: they are thrown away, and the batches from {from} on that were given with them"))
    }

    /// Whether the hand-overs here reach the entry before Solana's, by which every batch of an epoch before is judged.
    fn lacks_steps(&self) -> bool {
        self.entry_there().is_some_and(|t| (self.anchor.epoch + self.sure as u64).saturating_add(1) < t.epoch)
    }

    /// Take the hand-overs `walk`, which a server gave with a late batch, if they lead to Solana's entry.
    fn learn(&mut self, walk: Vec<Step>) -> Result<Result<(), String>, String> {
        if follow(&self.anchor, &walk).is_none() {
            return Ok(Err("hand-overs that no quorum of the committee before signed".into()));
        }
        match self.led(&walk) {
            Ok(n) if n > self.sure => {
                // Batches that were taken by others of the same epochs go with those.
                let same = self.steps.iter().zip(&walk).take_while(|(a, b)| a.next == b.next).count();
                if same < self.steps.len() {
                    self.throw_away(self.m.shares().start(self.anchor.epoch + same as u64 + 1))?;
                }
                let walk_bytes = crate::terms::write_steps(&walk);
                self.put_mark(STEPS, &walk_bytes)?;
                (self.steps, self.sure) = (walk, n);
                Ok(Ok(()))
            }
            Ok(_) => Ok(Err("hand-overs that do not reach Solana's committee".into())),
            Err(e) => Ok(Err(e)),
        }
    }

    /// Let go of the batches from `from` on.
    fn throw_away(&mut self, from: u64) -> Result<(), String> {
        for seq in from..self.at.next {
            self.remove_batch(&seq.to_string())?;
        }
        (self.agreed, self.marked) = (self.agreed.min(from), self.marked.min(from));
        self.notes.forget_after(from);
        self.reload(from)
    }

    fn kept(&self, seq: u64) -> Option<Batch> {
        self.batches.get(&seq.to_string()).ok().flatten().and_then(|b| Batch::from_bytes(&b)).filter(|b| b.header.seq == seq)
    }

    /// A read-only starting point for replay, shared by a restart and a download behind the certified tip.
    fn checkpoint(&self, to: u64) -> Result<At, String> {
        let marked = self.marks.get(LEDGER).ok().flatten().and_then(|b| At::from_bytes(&b)).filter(|a| a.next <= to);
        // The root in the file of the last batch before it: a ledger that is not of the batches here begins again.
        let marked = marked.filter(|a| a.next.checked_sub(1).and_then(|n| self.kept(n)).is_some_and(|b| b.header.post_state == a.ledger.commitment() && b.header.inbox_chain == a.inbox_chain && b.header.leaves(&HostKeccak256) == a.trail));
        match marked {
            Some(a) => Ok(a),
            None => Ok(At { next: 0, inbox_chain: [0; 32], trail: [0; 32], ledger: self.m.genesis_ledger()?, held: BTreeMap::new() }),
        }
    }

    /// Have the ledger before batch `to`, or before the first that is not on the disk or is no good there, which is removed.
    fn reload(&mut self, to: u64) -> Result<(), String> {
        self.due = self.due.take().filter(|d| d.0 <= to);
        self.at = self.checkpoint(to)?;
        if self.at.next > 0 {
            // Only a ledger that Solana's vault had is written there.
            (self.marked, self.agreed) = (self.at.next, self.agreed.max(self.at.next));
        }
        while self.at.next < to {
            let Some(b) = self.kept(self.at.next) else { break };
            if let Err(e) = self.at.go_on(&b) {
                eprintln!("batch {} on this follower's disk is not good, and is asked for again: {e}", b.header.seq);
                self.remove_batch(&b.header.seq.to_string())?;
                return self.reload(b.header.seq);
            }
        }
        Ok(())
    }

    /// Whether a committee's quorum vouches for the batches, one committee after another. Where many producers make them the stake does, as the manifest names it.
    fn by_committee(&self) -> bool {
        self.m.producers.is_none()
    }

    /// Whether the vault counts the proofs that settled it and not its batches: a custody vault, where one proof may be of several batches of one epoch.
    fn counts_proofs(&self) -> bool {
        self.m.custody.is_some()
    }

    /// The most batches that the vault's `l1.seq` settlements cover, as whoever recovers from the seats' stripes counts them.
    fn most(&self, l1: &L1VaultSnapshot) -> u64 {
        *crate::da::recovery::covered(self.counts_proofs().then(|| self.m.vault_shares()), l1.seq).end()
    }

    /// After how many of the batches here Solana's vault has its state ([`Cut`]). Of a vault that counts batches that is its count; of one that counts proofs,
    /// the one number from `l1.seq` to [`Self::most`] after which the batches here leave both its state and its consumed inbox. That is a state and no
    /// history: other batches could have led to the same, and Solana keeps nothing of which ones did. The search goes on from the last number agreed, for
    /// Solana's state never goes back.
    fn cut(&self, l1: &L1VaultSnapshot) -> Cut {
        let (next, most) = (self.at.next, self.most(l1));
        if !self.counts_proofs() {
            let here = if l1.seq == next { Some(self.at.ledger.commitment()) } else { self.kept(l1.seq).map(|b| b.header.prev_state) };
            return match here {
                _ if l1.seq > next => Cut::Later,
                Some(h) if h[..] == l1.state[..] => Cut::At(l1.seq),
                _ => Cut::Elsewhere(l1.seq),
            };
        }
        let (from, top) = (l1.seq.max(self.agreed), most.min(next));
        let asked = (l1.seq, l1.state.clone(), l1.inbox, from);
        let mut scan = self.scan.borrow_mut();
        // What was read for the same question still holds while every batch read is here.
        let (mut p, mut inbox, mut found) = match scan.take().filter(|s| s.asked == asked && s.to <= next) {
            Some(s) => (s.to, s.inbox, s.found),
            None => {
                // The inbox that the batches before `from` consumed: the genesis ledger's, or what the header before says.
                let inbox = match from.checked_sub(1) {
                    None if next == 0 => Some(self.at.ledger.inbox),
                    None => self.m.genesis_ledger().ok().map(|l| l.inbox),
                    Some(p) => self.kept(p).map(|b| b.header.inbox),
                };
                (from, inbox, None)
            }
        };
        while p <= top {
            let before = inbox;
            let (state, consumed) = if p == next {
                (self.at.ledger.commitment(), Some(self.at.ledger.inbox))
            } else {
                let Some(b) = self.kept(p) else { return Cut::Later };
                (b.header.prev_state, inbox.replace(b.header.inbox))
            };
            let Some(consumed) = consumed else { return Cut::Later };
            if state[..] == l1.state[..] && consumed == l1.inbox {
                if let Some(a) = found {
                    // The next look at the same question comes back to this one alone.
                    *scan = Some(Scan { asked, to: p, inbox: before, found });
                    return Cut::Twice(a, p);
                }
                found = Some(p);
            }
            p += 1;
        }
        // The ledger here is no batch on the disk yet, and is looked at again the next time.
        if from <= top {
            let to = p.min(next);
            *scan = Some(Scan { asked, to, inbox, found: found.filter(|&f| f < to) });
        }
        match found {
            Some(n) => Cut::At(n),
            None if next >= most => Cut::Elsewhere(most),
            None => Cut::Later,
        }
    }

    /// What is past the batches that Solana has settled is still asked for: of a vault that goes on, what is certified; of a frozen vault that counts proofs, the batches
    /// until one leaves its state, and none past the most that its settlements cover.
    fn asks_on(&self) -> bool {
        let Some((l1, _)) = &self.l1 else { return false };
        !l1.frozen || self.counts_proofs() && self.at.next < self.most(l1) && matches!(self.cut(l1), Cut::Later)
    }

    /// Whether `b`, which a server gave with the hand-overs `walk`, is the network's next batch. The hand-overs by which it is: those here, or `walk` where that goes on from them.
    fn check<'a>(&'a self, b: &Batch, walk: &'a [Step]) -> Result<&'a [Step], String> {
        let h = &b.header;
        if h.instance != self.anchor.instance || h.seq != self.at.next {
            return Err("a batch of another number, or of another vault".into());
        }
        if h.epoch != self.m.shares().epoch_of(h.seq) {
            return Err("a batch of another committee's numbers".into());
        }
        let there = self.l1.as_ref().filter(|(l, _)| l.kept().contains(&h.seq)).map(|(l, _)| l.settled[(h.seq - l.kept().start) as usize]);
        let mut by = &self.steps[..];
        if self.by_committee() {
            let need = usize::try_from(h.epoch.saturating_sub(self.anchor.epoch)).map_err(|_| "an epoch out of reach")?;
            if need > self.steps.len() {
                // Of two that members signed for one epoch the one that is here stays, until Solana has taken one.
                if walk.len() < need || !self.steps.iter().zip(walk).all(|(a, b)| a.next == b.next) {
                    return Err("no hand-over to the committee of its number".into());
                }
                by = walk;
            }
            let entry = follow(&self.anchor, &by[..need]).filter(|e| e.epoch == h.epoch).ok_or("hand-overs that no quorum of the committee before signed")?;
            // Members who signed two hand-overs of one epoch are told apart by the one that the vault took. Of an epoch that is over there nobody goes by hand-overs that do not lead to it.
            if self.led(by)?.max(self.sure) < need && self.entry_there().is_some_and(|t| h.epoch <= t.epoch) {
                return Err("hand-overs that do not reach Solana's committee".into());
            }
            if !certified(&entry, &cert_message(&b.digest()), &b.cert) {
                return Err("no quorum of the committee signed it".into());
            }
        } else if there != Some(b.digest()) && !certified(&self.anchor, &cert_message(&b.digest()), &b.cert) {
            return Err("signers with more than two thirds of the stake that the manifest names did not sign it, and Solana does not show that it settled it".into());
        }
        if !b.availability.binds(h, &b.data) {
            return Err("other data than its header commits to".into());
        }
        if there.is_some_and(|d| d != b.digest()) {
            return Err("Solana settled another batch of this number".into());
        }
        Ok(by)
    }

    /// Take a batch that a server gave: what is wrong with it, if anything, and then everything is as it was. An error is this follower's own.
    /// `from`: which server it is.
    fn take(&mut self, from: usize, b: &Batch, walk: Vec<Step>) -> Result<Result<(), String>, String> {
        let new = match self.check(b, &walk) {
            Ok(by) => by.len() > self.steps.len(),
            Err(e) => return Ok(Err(e)),
        };
        let (name, was) = (b.header.seq.to_string(), (self.at.next, self.at.trail, self.at.ledger.commitment()));
        // What was read of another batch of this number is no more.
        if self.scan.get_mut().as_ref().is_some_and(|s| s.to > b.header.seq) {
            *self.scan.get_mut() = None;
        }
        // On the disk first: what is shown here is here after a restart.
        let batch_bytes = b.to_bytes();
        self.put_batch(&name, &batch_bytes)?;
        if let Err(e) = self.at.go_on(b) {
            self.remove_batch(&name)?;
            self.reload(b.header.seq)?;
            // Its signers are good, and it goes on from another batch than the last one here. One of the two histories is not Solana's, and whoever gave this one can give the other batches of its own.
            if (b.header.trail, b.header.prev_state) != (was.1, was.2) && self.agreed < was.0 {
                let since = self.agreed;
                self.throw_away(since)?;
                self.sources.iter_mut().enumerate().filter(|(i, s)| *i != from && s.gave).for_each(|(_, s)| s.lied += 1);
                self.sources.iter_mut().for_each(|s| s.gave = false);
                // Which of the two is Solana's nobody knows yet. One server after another is asked first for all of them, so whoever has the true ones gives them all when it is its turn.
                self.lead = Some(self.lead.map_or(from, |l| (l + 1) % self.sources.len()));
                return Ok(Err(format!("it goes on from another batch than the one before it here, and both are signed: those from {since} on are asked for again")));
            }
            return Ok(Err(e));
        }
        self.sources[from].gave = true;
        if self.due.is_none() && self.at.next >= self.marked + MARK {
            self.due = Some((self.at.next, self.at.to_bytes()));
        }
        if let Err(e) = self.notes_by(b) {
            eprintln!("the notes' history after batch {} is asked for: {e}", b.header.seq);
        }
        // Hand-overs are kept with the first batch that is good by them, and not before.
        if new {
            let walk_bytes = crate::terms::write_steps(&walk);
            self.put_mark(STEPS, &walk_bytes)?;
            self.steps = walk;
            self.sure = self.led(&self.steps)?.max(self.sure);
        }
        Ok(Ok(()))
    }

    /// Compare with what Solana has: an error when the batches here lead elsewhere, and those since the two last agreed are gone then.
    fn agree(&mut self) -> Result<(), String> {
        let Some((l1, _)) = &self.l1 else { return Ok(()) };
        let (settlements, frozen) = (l1.seq, l1.frozen);
        match self.cut(l1) {
            // Of two numbers after which the batches here leave a vault that counts proofs in its state, neither is agreed. `behind` says so.
            Cut::Later | Cut::Twice(..) => Ok(()),
            Cut::At(n) => self.agreed_at(n, frozen),
            Cut::Elsewhere(n) => {
                let (e, led) = if self.counts_proofs() {
                    let e = format!("the state and inbox of the vault on Solana after {settlements} settlements are not those that this network's batches leave after any number of them from {settlements} to {n}");
                    (e.clone(), e)
                } else {
                    (format!("the vault's state before batch {n} on Solana is not the one that this network's batches make"), format!("they do not lead to the state that Solana settled before batch {n}"))
                };
                if n == 0 || self.agreed >= n {
                    let e = format!("{e}: the manifest is of another network, or the RPC at {} is of another chain", rpc_url(&self.m));
                    self.wrong = Some(e.clone());
                    return Err(e);
                }
                let from = self.agreed;
                self.throw_away(from)?;
                Err(format!("the batches from {from} on that were given here, though the committee signed them, are thrown away: {led}"))
            }
        }
    }

    /// Solana's vault has the state that the first `n` batches here make.
    fn agreed_at(&mut self, n: u64, frozen: bool) -> Result<(), String> {
        (self.agreed, self.wrong, self.lead) = (n, None, None);
        self.sources.iter_mut().for_each(|s| s.gave = false);
        if let Some((at, ledger)) = self.due.take_if(|d| d.0 <= n).filter(|d| d.0 > self.marked) {
            self.put_mark(LEDGER, &ledger)?;
            self.marked = at;
        }
        // A vault that is frozen ends in that state, whatever was certified after it.
        if frozen && self.at.next > n {
            self.reload(n)?;
        }
        if self.at.next == n {
            self.prune_below_settled()?;
        }
        if frozen && self.at.next == n && self.pool.is_some() && self.notes.before(n) != Some(n) && !std::mem::replace(&mut self.back, true) {
            self.notes_back().unwrap_or_else(|e| eprintln!("the notes' history before batch {n} is not to be made of the batches here: {e}"));
        }
        if frozen && self.at.next == n && !self.ended {
            self.end()?;
        }
        let due = self.marked + if frozen { 1 } else { MARK };
        if self.at.next == n && n >= due {
            let bytes = self.at.to_bytes();
            self.put_mark(LEDGER, &bytes)?;
            self.marked = n;
        }
        Ok(())
    }

    /// A certified tail may have arrived before settlement. Replay to the agreed boundary
    /// without rewinding the serving ledger or publishing any later, unsettled state.
    /// The file names the batches replayed, as the notes' history in it does: of a vault that counts proofs that is not the vault's own count, and the
    /// file binds no history of them, only the state and inbox that Solana has.
    fn exit_bytes(&self) -> Option<Vec<u8>> {
        let (l1, _) = self.l1.as_ref()?;
        let Cut::At(n) = self.cut(l1) else { return None };
        if n > self.at.next || self.agreed != n {
            return None;
        }
        let mut past;
        let ledger = if n == self.at.next {
            &self.at.ledger
        } else {
            past = self.checkpoint(n).ok()?;
            while past.next < n {
                past.go_on(&self.kept(past.next)?).ok()?;
            }
            &past.ledger
        };
        if ledger.commitment()[..] != l1.state[..] {
            return None;
        }
        let notes = if let Some((pool, inst)) = &self.pool {
            let told = match self.notes.told(n, [0; 3]) {
                Some(t) => t,
                // The history keeps a bounded number of points. Older ones are still in the batches.
                None if n < self.at.next => self.notes_through(n, pool, *inst).ok()?,
                None => return None,
            };
            let commitment = narrow(&ledger.get(&pool.notes)?.as_vk()?.commitment)?;
            crate::note_history::History::of(&told).ok()?.account(pool, *inst, &commitment).ok()?;
            Some(told)
        } else {
            None
        };
        Some(crate::exit_file::bytes(n, ledger, notes.as_ref()))
    }

    /// Write down the end of the frozen network that this ledger is of, for those who leave when no follower answers either. Without the notes' history it waits: a server may still tell it.
    fn end(&mut self) -> Result<(), String> {
        let Some(data) = self.exit_bytes() else { return Ok(()) };
        let path = self.dir.join(crate::exit_file::NAME);
        let (_, next) = self.check_disk_room(&path, data.len() as u64)?;
        crate::exit_file::keep(&self.dir, &data).map_err(disk)?;
        self.used_bytes = next;
        self.ended = true;
        eprintln!("whoever has {} and Solana leaves with everything, without a node: hand it to anybody", path.display());
        Ok(())
    }

    /// Why what is shown here may not be all there is.
    fn behind(&self) -> Option<String> {
        if let Some(w) = &self.wrong {
            return Some(w.clone());
        }
        if let Some(d) = &self.disk_full {
            return Some(d.clone());
        }
        let Some((l1, at)) = &self.l1 else { return Some(format!("Solana has not answered yet: {}", self.l1_trouble.as_deref().unwrap_or("wait"))) };
        if at.elapsed() > SILENT {
            return Some(format!("Solana has not answered for {} seconds: {}", at.elapsed().as_secs(), self.l1_trouble.as_deref().unwrap_or("")));
        }
        let cut = self.cut(l1);
        if let Cut::Twice(a, b) = cut {
            let stands = if l1.frozen { "is frozen" } else { "stands" };
            return Some(format!("Solana's vault {stands} after {} settlements, and its state and inbox are ambiguous here: the batches here leave them after {a} and after {b} of them, and nothing tells which Solana settled", l1.seq));
        }
        if l1.frozen {
            let frozen = if self.counts_proofs() { format!("after {} settlements", l1.seq) } else { format!("before batch {}", l1.seq) };
            if cut != Cut::At(self.at.next) || self.at.ledger.commitment()[..] != l1.state[..] {
                return Some(format!("Solana's vault is frozen {frozen}, and this follower stands at batch {} with another state", self.at.next));
            }
            if self.pool.is_some() && self.notes.before(self.at.next) != Some(self.at.next) {
                return Some(format!("Solana's vault is frozen {frozen}, and this follower lacks the private notes' history for it"));
            }
            return None;
        }
        // Of a vault that counts proofs at least so many batches are settled as there are proofs.
        (cut == Cut::Later).then(|| {
            let lacks = format!("{} the batches from {} on, of which Solana has settled at least those before {}", crate::health::LACKS, self.at.next, l1.seq);
            let trouble = self.sources.iter().filter_map(|s| Some(format!("{}: {}", s.url, s.trouble.as_deref()?)));
            std::iter::once(lacks).chain(trouble).collect::<Vec<_>>().join("; ")
        })
    }

    fn account(&self, key: &Root) -> Result<Value, String> {
        let Some(seq) = self.at.next.checked_sub(1) else { return Ok(Value::Null) };
        let b = self.kept(seq).ok_or("the last batch is not on this follower's disk")?;
        let of = Headed { walk: self.walk(b.header.epoch), header: &b.header, cert: &b.cert, availability: &b.availability };
        of.account_with_mints(&self.anchor, &self.at.ledger, self.at.held.get(&address_of(key)), key, &self.m.bridged_mints)
    }

    /// How much of the notes' history is here, if the ledger has gone on since: what a server is asked for.
    fn lacks_notes(&self) -> Option<[usize; 3]> {
        (self.pool.is_some() && self.notes.seq() != Some(self.at.next)).then(|| self.notes.had())
    }

    /// Take the notes' history that a server told, when it is of the ledger that is here. `false`: it is of an earlier or a later one, and another time will do.
    fn take_notes(&mut self, t: Told, reset: bool, keep: bool) -> Result<bool, String> {
        let Some((pool, inst)) = self.pool.as_ref().filter(|_| t.seq == self.at.next) else { return Ok(false) };
        let a = self.at.ledger.get(&pool.notes).and_then(|a| a.as_vk()).and_then(|a| narrow(&a.commitment)).ok_or("the ledger has no account of private notes")?;
        let notes_path = self.dir.join("state").join(NOTES);
        let old_len = file_len(&notes_path);
        let limit = self.max_disk_bytes;
        let used = self.used_bytes;
        let dir_display = self.dir.display().to_string();
        let mut next_used = None;
        self.notes.take_and_save(t, pool, *inst, &a, reset, |notes| {
            if !keep {
                return Ok(());
            }
            if let Some(limit) = limit
                && used > limit
            {
                return Err(format!("disk limit reached: {used} bytes already used of {limit} allowed in {dir_display}"));
            }
            notes.save(&mut self.marks, NOTES).map_err(disk)?;
            let new_len = file_len(&notes_path);
            let total = used.saturating_sub(old_len).saturating_add(new_len);
            next_used = Some(total);
            Ok(())
        })?;
        if let Some(total) = next_used {
            self.used_bytes = total;
            if let Some(limit) = self.max_disk_bytes
                && total > limit
            {
                self.disk_full = Some(format!("disk limit reached: {total} bytes used of {limit} allowed in {}", self.dir.display()));
            }
        }
        Ok(true)
    }

    /// Go on with the notes' history by what `b`, the last batch here, published of it. A server tells the history after its own last batch alone, so one that is asked too late leaves none of the batch that a
    /// vault froze after, and nobody could take a private note out of it. The history before `b` has to be here, or nothing before it.
    fn notes_by(&mut self, b: &Batch) -> Result<(), String> {
        let Some((pool, inst)) = &self.pool else { return Ok(()) };
        let (seq, far) = (b.header.seq, self.l1.as_ref().is_some_and(|(l, _)| b.header.seq + NOTED < l.seq));
        let begins = seq == 0 && self.notes.seq().is_none();
        if far || !begins && self.notes.seq() != Some(seq) {
            return Ok(());
        }
        let prev = if begins {
            Told::first(0, &Shielded::new(pool.shielded, *inst, pool.notes, 0))
        } else {
            self.notes.told(seq, self.notes.had()).ok_or("the history before it is gone")?
        };
        let told = match crate::da::recovery::notes_in(seq, &b.data, &prev).ok_or("it published no account of its notes that reads")? {
            Some(t) => t,
            None => Told { seq: seq + 1, ..prev },
        };
        // What is not on the disk is made again of the batches there.
        self.take_notes(told, false, (seq + 1).is_multiple_of(16)).map(drop)
    }

    /// Fill in a missing point from what the batches published, starting at the closest earlier
    /// point. The caller checks the resulting history against the ledger at `to`.
    fn notes_through(&self, to: u64, pool: &PoolEnv, inst: Root) -> Result<Told, String> {
        let from = self.notes.before(to);
        let mut all = match from {
            Some(seq) => self.notes.told(seq, [0; 3]).ok_or("the history before it is gone")?,
            None => Told::first(0, &Shielded::new(pool.shielded, inst, pool.notes, 0)),
        };
        for seq in from.unwrap_or(0)..to {
            let b = self.kept(seq).ok_or_else(|| format!("batch {seq} is not on this follower's disk"))?;
            if let Some(next) = crate::da::recovery::notes_in(seq, &b.data, &all).ok_or_else(|| format!("batch {seq} published no account of its notes that reads"))? {
                all.then(next);
            }
        }
        all.seq = to;
        Ok(all)
    }

    fn notes_back(&mut self) -> Result<(), String> {
        let Some((pool, inst)) = &self.pool else { return Ok(()) };
        let all = self.notes_through(self.at.next, pool, *inst)?;
        self.take_notes(all, true, true).map(drop)
    }

    fn note_history(&self, had: [usize; 3]) -> Result<Value, String> {
        let none = || match self.pool {
            Some(_) => format!("the history of the private notes after {} batches is not here", self.at.next),
            None => "this network has no private notes".into(),
        };
        self.notes.told(self.at.next, had).map(|t| t.json()).ok_or_else(none)
    }

    fn save_below(&mut self) -> Result<(), String> {
        let mut w = BinWriter::new();
        write_below_roots(&mut w, &self.below);
        let bytes = w.finish();
        self.put_mark(BELOW, &bytes)
    }

    /// Drop child-ledger states whose `(account, committed_root)` is no longer committed once
    /// Solana has settled at `self.at.next` (never before, so a freeze rollback preserves them).
    fn prune_below_settled(&mut self) -> Result<(), String> {
        let Some(code) = &self.below_code else {
            return Ok(());
        };
        let before = self.below.len();
        let vk = code.digest();
        let ledger = &self.at.ledger;
        self.below.retain(|(k, root), kept| {
            ledger
                .get(k)
                .and_then(|a| a.as_vk())
                .filter(|v| v.vk == vk)
                .and_then(|v| narrow(&v.commitment))
                .is_some_and(|want| want == *root && kept.ledger.root() == want && verify_below_tree(&kept.ledger, &kept.below, code).is_ok())
        });
        if self.below.len() != before {
            self.save_below()?;
        }
        Ok(())
    }

    /// View of cached child ledgers matching the current `self.at.ledger` commitments.
    fn below_view(&self, code: &Code) -> Below {
        let vk = code.digest();
        self.at
            .ledger
            .accounts()
            .filter_map(|(k, a)| {
                let v = a.as_vk().filter(|v| v.vk == vk)?;
                let want = narrow(&v.commitment)?;
                self.below.get(&(*k, want)).map(|kept| (*k, Arc::clone(kept)))
            })
            .collect()
    }

    /// Child ledger accounts in `self.at.ledger` whose verified state (or a nested child's) is missing.
    fn lacks_below(&self) -> Vec<Root> {
        let Some(code) = &self.below_code else { return Vec::new() };
        let vk = code.digest();
        let empty = Ledger::default().root();
        self.at
            .ledger
            .accounts()
            .filter_map(|(k, a)| {
                let v = a.as_vk().filter(|v| v.vk == vk)?;
                let want = narrow(&v.commitment)?;
                if want == empty || below::as_it_came(&self.at.ledger, k, v) {
                    return None;
                }
                let ok = self.below.get(&(*k, want)).is_some_and(|kept| kept.ledger.root() == want && below_complete(&kept.ledger, &kept.below, code));
                (!ok).then_some(*k)
            })
            .collect()
    }

    /// Take the child ledger state `told` for account `k` if it cryptographically matches `self.at.ledger`'s commitment.
    /// Keeps earlier `(k, old_root)` states until Solana settles past them (`prune_below_settled`).
    fn take_below(&mut self, k: Root, told: Value) -> Result<bool, String> {
        let Some(code) = self.below_code else { return Ok(false) };
        let Some(a) = self.at.ledger.get(&k).and_then(|a| a.as_vk()).filter(|v| v.vk == code.digest()) else {
            return Ok(false);
        };
        let want = narrow(&a.commitment).ok_or("the ledger account has a wide commitment")?;
        let kept = below::of_told(&told)?;
        if kept.ledger.root() != want {
            return Err("is of another batch than this follower's".into());
        }
        verify_below_tree(&kept.ledger, &kept.below, &code)?;
        if !below_complete(&kept.ledger, &kept.below, &code) {
            return Err("it left out a nested child ledger".into());
        }
        self.below.insert((k, want), Arc::new(kept));
        self.save_below()?;
        Ok(true)
    }

    /// Serve `GET /ledger/<outer>[/<inner>…]` from verified child ledgers kept on disk for `self.at.ledger`.
    fn ledger_below(&self, path: &[Root]) -> Result<Value, String> {
        let code = self.below_code.as_ref().ok_or("this network has no ledgers inside it")?;
        let view = self.below_view(code);
        Ok(below::Kept::find(&self.at.ledger, &view, &self.of, code, path)?.json(code))
    }

    fn batch(&self, seq: u64) -> Result<Value, String> {
        let b = self.kept(seq).ok_or_else(|| format!("no batch {seq} here"))?;
        // A vault that counts proofs keeps no digest of the batches that it settled, and a state that it has does not say which batches led to it.
        let settled = !self.counts_proofs() && self.l1.as_ref().is_some_and(|(l, _)| l.seq > seq);
        Headed { walk: self.walk(b.header.epoch), header: &b.header, cert: &b.cert, availability: &b.availability }.batch(&b.data, settled)
    }

    fn status(&self) -> Value {
        let l1 = self.l1.as_ref().map(|(l, _)| l);
        let cut = l1.filter(|_| self.counts_proofs()).map(|l| self.cut(l));
        // Of a vault that counts proofs, `l1_seq` and the vault's `seq` are its count of them, and `agreed_seq` the number of batches here that leave its state.
        let settled = Some(&self.at.ledger).filter(|_| if self.counts_proofs() { cut == Some(Cut::At(self.at.next)) } else { l1.is_some_and(|l| l.seq == self.at.next) });
        let shows = if self.counts_proofs() { matches!(cut, Some(Cut::At(_))) } else { l1.is_some_and(|l| l.seq <= self.at.next) };
        json!({
            "role": "follower", "certified_seq": self.at.next.checked_sub(1), "l1_seq": l1.map(|l| l.seq), "l1_slot": l1.map(|l| l.slot), "agreed_seq": self.agreed,
            "state_hex": hex::encode(self.at.ledger.commitment()),
            "notes_seq": self.notes.seq(), "notes_needed": self.pool.is_some(), "notes_ready": self.pool.is_none() || self.notes.before(self.at.next) == Some(self.at.next),
            "below_count": self.below.len(), "shows_settled": shows, "behind": self.behind(),
            "disk": crate::health::disk(&self.dir), "disk_used_bytes": self.used_bytes, "disk_limit_bytes": self.max_disk_bytes,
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
    ask(agent.get(url))
}

fn ask(question: ureq::Request) -> Result<Said, String> {
    let (status, r) = match question.call() {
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

    /// The servers, those first that answer, and of these who gave the least that was wrong; before all the one whose turn it is ([`Follower::lead`]).
    fn order(&self) -> Vec<(usize, String)> {
        let f = self.lock();
        let mut all: Vec<_> = f.sources.iter().enumerate().map(|(i, s)| (f.lead != Some(i), s.silent, s.lied, i, s.url.clone())).collect();
        all.sort();
        all.into_iter().map(|(.., i, u)| (i, u)).collect()
    }

    /// Ask for batch `seq` and take it, or `had`, what the server of that place said already: whether it was had. `settled`: Solana has it, so a server that has none lacks something.
    fn one(&self, seq: u64, settled: bool, mut had: Option<(usize, Result<Said, String>)>) -> bool {
        for (i, url) in self.order() {
            let said = had.take_if(|h| h.0 == i).map_or_else(
                || {
                    let question = self.agent.get(&format!("{url}/light/batch/{seq}"));
                    ask(if settled { question } else { question.timeout(SOON) })
                },
                |h| h.1,
            );
            self.lock().sources[i].silent = said.is_err();
            let trouble = match said {
                Ok(Said::Got(v)) => {
                    let taken = match Batch::of_json(&v) {
                        Ok((b, walk)) => self.lock().take(i, &b, walk),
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
                            let mut f = self.lock();
                            // It begins again from an earlier one, and has not seen yet who gave what is wrong.
                            if f.at.next != seq {
                                eprintln!("{url}, batch {seq}: {e}");
                                return false;
                            }
                            f.sources[i].lied += 1;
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

    /// Have the hand-overs that lead to Solana's entry, from the first server that gives them with the last settled batch. `false`: nobody does, and until then no batch of an epoch that is over there is taken.
    fn steps(&self) -> Result<bool, String> {
        let last = {
            let mut f = self.lock();
            f.settle_steps()?;
            match f.l1.as_ref().and_then(|(l, _)| l.seq.checked_sub(1)).filter(|_| f.lacks_steps()) {
                Some(n) => n,
                None => return Ok(true),
            }
        };
        for (i, url) in self.order() {
            let trouble = match get(&self.agent, &format!("{url}/light/batch/{last}")) {
                Ok(Said::Got(v)) => match Batch::of_json(&v).map(|(_, walk)| walk) {
                    Ok(walk) => {
                        let mut f = self.lock();
                        match f.learn(walk)? {
                            Ok(()) => return Ok(true),
                            Err(e) => {
                                f.sources[i].lied += 1;
                                format!("what it gave for batch {last} is not the network's: {e}")
                            }
                        }
                    }
                    Err(e) => {
                        self.lock().sources[i].lied += 1;
                        format!("what it gave for batch {last} is not the network's: {e}")
                    }
                },
                Ok(Said::None(why)) => format!("it does not give batch {last}, which Solana has settled: {why}"),
                Err(e) => e,
            };
            self.note(i, Some(trouble));
        }
        Ok(false)
    }

    /// Go on for as long as there is something new.
    fn catch_up(&self) -> Result<(), String> {
        if !self.steps()? {
            return Ok(());
        }
        let mut told = Instant::now();
        loop {
            // Of a vault that counts proofs at least so many batches are settled as there are proofs.
            let (next, end) = {
                let f = self.lock();
                let Some((l1, _)) = &f.l1 else { return Ok(()) };
                (f.at.next, l1.seq)
            };
            if next >= end {
                self.lock().agree()?;
                // What the committee, or two thirds of the stake, has certified and Solana has not settled yet ([`Follower::asks_on`]).
                if !self.lock().asks_on() || !self.one(next, false, None) {
                    return Ok(());
                }
                // The history of the notes after this batch, before the server has gone on: it tells the last one alone, and the vault may freeze in any of them.
                self.notes();
                self.below();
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
                match f.take_notes(told, [l, s, r] == [0; 3], true) {
                    Ok(_) => return,
                    Err(e) => eprintln!("{url}: the notes' history that it gave is not this network's: {e}"),
                }
            }
        }
    }

    /// Whether no server gives anything any more, of a vault that goes on as far as is known here.
    fn alone(&self) -> bool {
        let f = self.lock();
        f.l1.as_ref().is_none_or(|(l, _)| !l.frozen) && f.sources.iter().all(|s| s.silent)
    }

    /// Ask a server for the verified states of any child ledgers (`GET /ledger/<outer>`) missing here.
    fn below(&self) {
        let missing = self.lock().lacks_below();
        for k in missing {
            let hex_k = hex::encode(address_of(&k));
            for (_, url) in self.order() {
                let Ok(Said::Got(v)) = get(&self.agent, &format!("{url}/ledger/{hex_k}")) else { continue };
                let mut f = self.lock();
                match f.take_below(k, v) {
                    Ok(_) => break,
                    Err(e) => eprintln!("{url}: child ledger {hex_k}: {e}"),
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
                    let after = if f.counts_proofs() { format!("after {} settlements", s.seq) } else { format!("before batch {}", s.seq) };
                    eprintln!("the vault is frozen in its state {after}: what anybody has there leaves by `solana-squared escape`");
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
        self.go_on();
    }

    /// What is new since Solana was asked last, of the servers alone.
    fn go_on(&self) {
        if self.lock().l1.is_none() {
            return;
        }
        if let Err(e) = self.catch_up() {
            eprintln!("{e}");
            let mut f = self.lock();
            // Whoever is asked first gave them.
            if f.wrong.is_none()
                && let Some(s) = f.sources.iter_mut().min_by_key(|s| (s.silent, s.lied))
            {
                (s.lied, s.trouble) = (s.lied + 1, Some(e));
            }
        }
        self.notes();
        self.below();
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
                if let Some(p) = path.strip_prefix("/ledger/") {
                    let segs: Vec<&str> = p.split('/').collect();
                    if segs.is_empty() || segs.len() > dsig_solana_wire::wind_out::MAX_WAY {
                        return Err((StatusCode::NOT_FOUND, "no such thing here".into()));
                    }
                    let way: Vec<Root> = segs
                        .into_iter()
                        .map(|seg| decode_hex_exact::<32>("a ledger", seg).map(|b| key_of(&b)))
                        .collect::<Result<_, _>>()
                        .map_err(no)?;
                    return f.ledger_below(&way).map_err(no);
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
        tokio::task::spawn_blocking(move || {
            if path == EXIT {
                let f = self.lock();
                if f.behind().is_none() && let Some(bytes) = f.exit_bytes() {
                    let mut r = reply(StatusCode::OK, bytes, true);
                    r.headers_mut().insert(header::CONTENT_TYPE, HeaderValue::from_static("application/octet-stream"));
                    return r;
                }
                return refuse(StatusCode::SERVICE_UNAVAILABLE, "waiting for the ledger and notes at Solana's last settlement");
            }
            match self.answer(&path, query.as_deref()) {
                Ok(v) => reply(StatusCode::OK, json!({ "ok": v }).to_string().into_bytes(), true),
                Err((s, why)) => refuse(s, &why),
            }
        }).await.unwrap_or_else(|_| refuse(StatusCode::INTERNAL_SERVER_ERROR, "it broke off"))
    }
}

/// Whether `GET <path>` is a question that a follower answers. In addition to its light-client answers, a follower serves the settled state as one file.
pub fn asked(path: &str) -> bool {
    matches!(path, EXIT | "/status" | "/ready" | "/manifest" | "/network" | "/light/notes")
        || path.strip_prefix("/light/batch/").is_some_and(|n| matches!(n.len(), 1..=19) && n.bytes().all(|c| c.is_ascii_digit()))
        || path.strip_prefix("/light/account/").is_some_and(|k| k.len() == 64 && k.bytes().all(|c| c.is_ascii_hexdigit()))
        || path.strip_prefix("/ledger/").is_some_and(|p| {
            let mut n = 0usize;
            p.split('/').all(|k| {
                n += 1;
                n <= dsig_solana_wire::wind_out::MAX_WAY && k.len() == 64 && k.bytes().all(|c| c.is_ascii_hexdigit())
            }) && n >= 1
        })
}

/// The manifest that this follower goes by: the one in its directory, once it has one, whatever the servers say later.
/// When `--manifest-sha256` is given, `--manifest` must be a local file whose SHA-256 equals that digest on every start; no server is ever asked for the manifest.
fn manifest(o: &Options) -> Result<NetworkManifest, String> {
    let file = o.dir.join("network.toml");
    let same_network = |a: &NetworkManifest, b: &NetworkManifest| {
        a.vault_address_hex == b.vault_address_hex
            && a.handoff_hex == b.handoff_hex
            && a.genesis_ledger_hex == b.genesis_ledger_hex
            && a.program_id_hex == b.program_id_hex
            && a.step_instance_hex == b.step_instance_hex
    };
    let m = if let Some(pin) = &o.manifest_sha256 {
        let path = o.manifest.as_ref().ok_or("--manifest-sha256 requires a local --manifest file")?;
        let pinned = NetworkManifest::load_pinned(path, pin)?.for_strangers();
        if file.exists() {
            let kept = NetworkManifest::load(&file)?;
            if !same_network(&pinned, &kept) {
                return Err(format!("{} follows another network than the pinned manifest: name another --dir", o.dir.display()));
            }
        } else {
            pinned.save(&file)?;
        }
        pinned
    } else {
        let given = o.manifest.as_ref().map(NetworkManifest::load).transpose()?;
        if file.exists() {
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
        }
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
    let f = Follower::open_with_limit(&o.dir, m, &o.url, o.max_disk)?;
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
                let asked = Instant::now();
                while let Some(left) = every.checked_sub(asked.elapsed()).filter(|l| !l.is_zero()) {
                    std::thread::sleep(left.min(NEXT));
                    if asked.elapsed() < every {
                        looks.go_on();
                    }
                    // The network may be gone, and its vault freeze in a batch before the last one here. Whoever leaves then is shown the ledger of that one as soon as this has seen it.
                    if asked.elapsed() >= 2 * NEXT && looks.alone() {
                        break;
                    }
                }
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

#[cfg(test)]
mod tests;
