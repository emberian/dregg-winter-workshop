// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared explorer`: what an explorer of a network asks and no node keeps. For each batch, what it did and how L1 checked it; for each account, the batches
//! it is in; for each entry of L1's queue and each exit, the transaction on L1 it came or went by.
//!
//! It is a process of its own with no key: it reads batches from the light client and everything else from L1 ([`solana`]), and the front passes `/explore` on to
//! it. **Nobody has to believe it.** What it says of L1 names the transaction that anybody can look up, and what it says of a batch the web app checks when somebody
//! opens the batch: this is the index of the book, and the book is `/light/batch/<seq>`.
//!
//! What it read it writes down, one line of JSON after another in a file named after the vault, so that it reads nothing from L1 twice. The file may be deleted.

pub(crate) mod items;
pub(crate) mod solana;

use std::collections::{BTreeMap, HashMap};
use std::fs::{File, OpenOptions};
use std::io::{BufRead as _, BufReader, Read as _, Seek as _, SeekFrom, Write as _};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard};
use std::time::{Duration, Instant};

use dsig_solana_wire::samasika::Staker;
use hyper::body::Incoming;
use hyper::{Method, Request, StatusCode};
use panzk_zkvm::solana_squared::step::l1::ROOMS;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::config::{L1ExecutionKind, NetworkManifest};
use crate::l1::{HttpRpc, L1Adapter as _, L1VaultSnapshot, SolanaRpcL1Client, room_name, rpc_url};
use crate::net::{Reply, refuse, reply};
use items::{Item, Step};
use solana::{Act, News, Reader, Row, Settlement, VaultTx};

/// Batches, and crossings, in one answer.
const PAGE: usize = 50;
/// Steps of an account in one answer, its newest.
const HISTORY: usize = 100;
/// Certified batches over which a member's signatures are counted.
const COUNTED: usize = 256;
/// How often the node is asked, and L1 for what no batch shows: a payout, a stake, a hand-over.
const LOOK: Duration = Duration::from_secs(1);
const LOOK_AT_L1: Duration = Duration::from_secs(10);
/// How old the vault's state may be when nothing moved, and the list of stakers.
const VAULT_FOR: Duration = Duration::from_secs(60);
const STAKERS_FOR: Duration = Duration::from_secs(600);
/// Slots of L1 between the two blocks by which the length of a slot is measured.
const MEASURED: u64 = 1_000;
/// The largest answer of the node.
const MOST: u64 = 64 << 20;

/// A batch as the node has it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct Batch {
    seq: u64,
    header_hex: String,
    /// The slot of L1 that its block was due in.
    made_slot: Option<u64>,
    /// Bytes of its published data.
    bytes: usize,
    members: Vec<String>,
    /// Which of them signed it.
    signers: Vec<u32>,
    steps: Vec<Step>,
}

/// An entry of L1's queue.
#[derive(Clone, Debug, Serialize)]
struct Entry {
    index: u64,
    what: String,
    from: String,
    to: Option<String>,
    lamports: Option<String>,
    back: Option<String>,
    signature: String,
    slot: u64,
    at: Option<i64>,
}

/// A line of the file.
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Line {
    Batch(Batch),
    Settled { settlement: Settlement, rows: Vec<Row> },
    Vault(VaultTx),
}

#[derive(Default)]
struct Index {
    batches: BTreeMap<u64, Batch>,
    /// With where in the file its transactions are.
    settled: BTreeMap<u64, (Settlement, u64)>,
    entries: Vec<Entry>,
    /// The transaction that paid an exit, by the first batch that was settled with its own and its number among what those pay.
    paid: HashMap<(u64, u32), usize>,
    vault: Vec<VaultTx>,
    /// Places in it: of a transaction by its signature, of what went in or out by the address on Solana, and of what is neither that nor a settlement.
    signatures: HashMap<String, usize>,
    crossed: HashMap<String, Vec<(usize, usize)>>,
    events: Vec<usize>,
    /// Transactions of L1, compute units and fees of all settlements.
    spent: [u64; 3],
    /// Steps of batches by the accounts and the transactions in them.
    accounts: HashMap<String, Vec<(u64, u32)>>,
    digests: HashMap<String, (u64, u32)>,
    snapshot: Option<L1VaultSnapshot>,
    stakers: Vec<Value>,
}

impl Index {
    fn put(&mut self, line: Line, at: u64) {
        match line {
            Line::Batch(b) => {
                self.forget(b.seq);
                for (n, s) in b.steps.iter().enumerate() {
                    let place = (b.seq, n as u32);
                    self.digests.extend(s.digest.iter().map(|d| (d.clone(), place)));
                    for a in s.items.iter().filter_map(Item::account) {
                        let of = self.accounts.entry(a.to_string()).or_default();
                        if of.last() != Some(&place) {
                            of.push(place);
                        }
                    }
                }
                self.batches.insert(b.seq, b);
            }
            Line::Settled { settlement, .. } => {
                let of = |s: &Settlement| [s.transactions, s.units, s.fees];
                let new = of(&settlement);
                let old = self.settled.insert(settlement.seq, (settlement, at)).map_or([0; 3], |o| of(&o.0));
                for (all, (new, old)) in self.spent.iter_mut().zip(new.into_iter().zip(old)) {
                    *all = *all - old + new;
                }
            }
            Line::Vault(t) => {
                let n = self.vault.len();
                self.signatures.insert(t.signature.clone(), n);
                if t.acts.iter().any(|a| !matches!(a, Act::Deposit { .. } | Act::Entry { .. } | Act::Settled { .. } | Act::Paid { .. } | Act::Other { .. })) {
                    self.events.push(n);
                }
                for (k, a) in t.acts.iter().enumerate() {
                    if let Some(by) = crosses(a, &t.payer) {
                        self.crossed.entry(by.to_string()).or_default().push((n, k));
                    }
                    let entry = |index: &u64, what: &str, to, lamports, back| Entry { index: *index, what: what.into(), from: t.payer.clone(), to, lamports, back, signature: t.signature.clone(), slot: t.slot, at: t.at };
                    match a {
                        Act::Deposit { index, to, lamports, back } => self.entries.push(entry(index, "lamports", Some(to.clone()), Some(lamports.clone()), Some(back.clone()))),
                        Act::Entry { index, what } => self.entries.push(entry(index, what, None, None, None)),
                        Act::Paid { seq, exit, .. } => {
                            self.paid.insert((*seq, *exit), self.vault.len());
                        }
                        _ => {}
                    }
                }
                self.vault.push(t);
            }
        }
    }

    /// Batch `seq` is another than it was, as where producers take a better chain.
    fn forget(&mut self, seq: u64) {
        let Some(b) = self.batches.remove(&seq) else { return };
        for s in b.steps {
            if let Some(d) = &s.digest {
                self.digests.remove(d);
            }
            for a in s.items.iter().filter_map(Item::account) {
                if let Some(of) = self.accounts.get_mut(a) {
                    of.retain(|p| p.0 != seq);
                }
            }
        }
    }

    /// Milliseconds of a slot of L1, by the times of two blocks that are far enough apart.
    fn slot_ms(&self) -> Option<f64> {
        let times = || self.vault.iter().rev().filter_map(|t| Some((t.slot, t.at?)));
        let (to, end) = times().next()?;
        let (from, begin) = times().find(|t| t.0 + MEASURED <= to)?;
        Some((end - begin) as f64 * 1000.0 / (to - from) as f64)
    }

    /// When slot `slot` of L1 was, or will be, in milliseconds since 1970: by the nearest block whose time is known.
    fn time_of(&self, slot: u64, near: Option<(u64, i64)>) -> Option<i64> {
        let (known, at) = near.or_else(|| self.vault.iter().rev().find_map(|t| Some((t.slot, t.at?))))?;
        Some(at * 1000 + ((slot as f64 - known as f64) * self.slot_ms()?) as i64)
    }

    /// How many entries of L1's queue the batches before `seq` took in.
    fn taken_before(&self, seq: u64) -> u64 {
        let inbox = |b: &Batch| solana::header_of(&b.header_hex).map(|h| h.inbox);
        seq.checked_sub(1).and_then(|s| self.batches.get(&s)).and_then(inbox).unwrap_or(0)
    }

    /// The settlement that batch `seq` is of.
    fn settlement_of(&self, seq: u64) -> Option<&(Settlement, u64)> {
        self.settled.range(seq..).next().map(|s| s.1).filter(|s| s.0.first <= seq)
    }

    /// The number of batch `seq`'s first exit among those that were settled with it.
    fn exits_before(&self, seq: u64) -> (u64, u32) {
        let first = self.settlement_of(seq).map_or(seq, |s| s.0.first);
        let paid = |b: &Batch| b.steps.iter().flat_map(|s| &s.items).filter(|i| i.pays().is_some()).count() as u32;
        (first, self.batches.range(first..seq).map(|b| paid(b.1)).sum())
    }

    /// The batch that pays exit `n` of those that were settled at once from batch `first` on.
    fn payer_of(&self, first: u64, n: u32) -> u64 {
        let last = self.settlement_of(first).map_or(first, |s| s.0.seq);
        (first..=last).rev().find(|seq| self.exits_before(*seq).1 <= n && self.batches.contains_key(seq)).unwrap_or(first)
    }

    /// A batch in a list.
    fn row(&self, b: &Batch) -> Value {
        let s = self.settlement_of(b.seq).map(|s| &s.0);
        let count = |f: &dyn Fn(&Item) -> bool| b.steps.iter().flat_map(|s| &s.items).filter(|i| f(i)).count();
        let sum = |f: &dyn Fn(&Item) -> Option<&str>| b.steps.iter().flat_map(|s| &s.items).filter_map(f).filter_map(|n| n.parse::<u128>().ok()).sum::<u128>().to_string();
        let other = |i: &Item| matches!(i, Item::Exit { .. } | Item::Upgrade { .. } | Item::Call { .. });
        let payments = b.steps.iter().filter(|s| s.digest.is_some() && !s.items.iter().any(other)).count();
        json!({
            "seq": b.seq, "bytes": b.bytes, "made_slot": b.made_slot, "made_at": b.made_slot.and_then(|m| self.time_of(m, s.and_then(|s| Some((s.slot, s.at?))))),
            "signers": b.signers.len(), "members": b.members.len(),
            "did": {
                "payments": payments,
                "deposits": count(&|i| matches!(i, Item::Deposit { .. } | Item::Arrival { .. } | Item::Call { .. })),
                "opened": count(&|i| matches!(i, Item::Created { .. })),
                "keys": count(&|i| matches!(i, Item::Upgrade { .. })),
                "exits": count(&|i| matches!(i, Item::Exit { .. })),
                "returned": count(&|i| matches!(i, Item::Returned { .. } | Item::Tokens { .. })),
                "lamports_in": sum(&|i| match i { Item::Deposit { lamports, .. } | Item::Arrival { lamports, .. } | Item::Call { lamports, .. } => Some(lamports), _ => None }),
                "lamports_out": sum(&|i| i.pays().map(|p| p.1)),
            },
            "settled": s.map(told),
        })
    }

    fn list(&self, before: u64) -> Vec<Value> {
        self.batches.range(..before).rev().take(PAGE).map(|(_, b)| self.row(b)).collect()
    }

    fn home(&self, m: &Named) -> Value {
        let settled = self.settled.last_key_value().map(|s| s.0 + 1).unwrap_or(0);
        let [transactions, units, fees] = self.spent;
        json!({
            "vault": m.vault, "program": m.program, "batches": self.batches.last_key_value().map(|b| b.0 + 1).unwrap_or(0), "settled": settled, "slot_ms": self.slot_ms(),
            "totals": { "accounts": self.accounts.len(), "transactions": self.digests.len(), "l1_transactions": transactions, "l1_units": units.to_string(), "l1_fees": fees.to_string() },
            "newest": self.list(u64::MAX),
        })
    }

    fn batch(&self, seq: u64, rows: Vec<Row>) -> Option<Value> {
        let b = self.batches.get(&seq)?;
        let mut v = self.row(b);
        v["slot_ms"] = json!(self.slot_ms());
        let (from, to) = (self.taken_before(seq), self.taken_before(seq + 1));
        v["entries"] = json!(self.entries.get(from as usize..to.min(self.entries.len() as u64) as usize).unwrap_or_default());
        let exits = b.steps.iter().flat_map(|s| &s.items).filter_map(Item::pays);
        let (first, before) = self.exits_before(seq);
        v["exits"] = exits.enumerate().map(|(n, (to, lamports))| {
            let paid = self.paid.get(&(first, before + n as u32)).map(|i| &self.vault[*i]);
            json!({ "to": to, "lamports": lamports, "paid": paid.map(|t| json!({ "signature": t.signature, "slot": t.slot, "at": t.at, "by": t.payer })) })
        }).collect();
        v["solana"] = json!(rows);
        Some(v)
    }

    fn account(&self, key: &str) -> Value {
        let of = self.accounts.get(key).map_or(&[][..], Vec::as_slice);
        let one = |(seq, n): &(u64, u32)| {
            let b = self.batches.get(seq)?;
            let s = self.settlement_of(*seq).map(|s| &s.0);
            Some(json!({ "seq": seq, "made_at": b.made_slot.and_then(|m| self.time_of(m, s.and_then(|s| Some((s.slot, s.at?))))), "settled": s.is_some(), "step": b.steps.get(*n as usize)? }))
        };
        // The same 32 bytes may be an address on Solana, which paid in or was paid.
        let address = hex::decode(key).map(|k| bs58::encode(k).into_string()).unwrap_or_default();
        let crossed: Vec<Value> = self.crossed.get(&address).into_iter().flatten().rev().filter_map(|&(n, k)| self.crossing(n, k)).take(PAGE).collect();
        json!({ "times": of.len(), "history": of.iter().rev().take(HISTORY).filter_map(one).collect::<Vec<_>>(), "crossed": crossed })
    }

    /// What went into the ledger from Solana and out of it, the newest first, in transactions on L1 before number `before`.
    fn moves(&self, before: Option<usize>) -> impl Iterator<Item = Value> {
        let end = before.unwrap_or(self.vault.len()).min(self.vault.len());
        (0..end).rev().flat_map(move |n| (0..self.vault[n].acts.len()).rev().filter_map(move |k| self.crossing(n, k)))
    }

    /// Act `k` of transaction `n` on L1, if something went in or out by it ([`crosses`]).
    fn crossing(&self, n: usize, k: usize) -> Option<Value> {
        let t = self.vault.get(n)?;
        let mut v = match t.acts.get(k)? {
            Act::Deposit { index, to, lamports, .. } => json!({ "is": "in", "index": index, "from": t.payer, "account": to, "lamports": lamports, "batch": self.taker(*index) }),
            Act::Entry { index, what } => json!({ "is": "in", "index": index, "what": what, "from": t.payer, "batch": self.taker(*index) }),
            Act::Paid { seq, exit, to, lamports } => json!({ "is": "out", "batch": self.payer_of(*seq, *exit), "to": to, "lamports": lamports }),
            Act::Reclaimed { to } => json!({ "is": "back", "to": to }),
            Act::Escaped { to } => json!({ "is": "escaped", "to": to }),
            _ => return None,
        };
        (v["n"], v["signature"], v["slot"], v["at"]) = (json!(n), json!(t.signature), json!(t.slot), json!(t.at));
        Some(v)
    }

    /// The batch that took in entry `index` of the queue.
    fn taker(&self, index: u64) -> Option<u64> {
        let (mut low, mut high) = (*self.batches.first_key_value()?.0, *self.batches.last_key_value()?.0 + 1);
        let end = high;
        while low < high {
            let mid = low + (high - low) / 2;
            if self.taken_before(mid + 1) > index { high = mid } else { low = mid + 1 }
        }
        (low < end).then_some(low)
    }

    /// The vault as L1 has it, who keeps it, and what happened to it beside settlements and payments.
    fn standing(&self, m: &Named) -> Value {
        let Some(s) = &self.snapshot else { return json!({ "vault": m.vault, "program": m.program, "read": false }) };
        let last: Vec<&Batch> = self.batches.values().rev().take(COUNTED).collect();
        let newest = last.first();
        // Members of another epoch had other keys.
        let same: Vec<&&Batch> = last.iter().filter(|b| newest.is_some_and(|n| n.members == b.members)).collect();
        let members: Vec<Value> = newest.map(|n| n.members.iter().enumerate().map(|(i, k)| json!({ "key": k, "signed": same.iter().filter(|b| b.signers.contains(&(i as u32))).count() })).collect()).unwrap_or_default();
        let roster = s.roster.to_handoff().ok();
        let said = self.events.iter().rev().map(|n| &self.vault[*n]);
        let waiting: Vec<Value> = s.pending_deposits.iter().map(|d| {
            let e = self.entries.get(d.index as usize);
            // The vault settles no batch after this that leaves the entry behind.
            let due = d.since + s.window;
            json!({ "index": d.index, "lamports": d.lamports().to_string(), "mint": d.is_token().then(|| bs58::encode(d.mint).into_string()), "tokens": d.is_token().then(|| d.amount.to_string()), "decimals": d.decimals, "to": d.to_hex.get(..64), "back": bs58::encode(d.back_pubkey).into_string(), "what": e.map(|e| &e.what), "signature": e.map(|e| &e.signature), "slot": e.map(|e| e.slot), "at": e.and_then(|e| e.at), "due_slot": due })
        }).collect();
        let freezes = (s.wind_slots != 0 && !s.frozen).then(|| s.last_settled_slot + s.lease_slots + s.wind_slots);
        json!({
            "read": true, "vault": m.vault, "program": m.program, "settles_by": m.by, "room": m.room,
            "slot": s.slot, "slot_ms": self.slot_ms(), "at": self.time_of(s.slot, None), "state": hex::encode(&s.state), "next_batch": s.seq, "last_batch": s.settled.last().map(hex::encode),
            "held_lamports": s.vault_lamports.saturating_sub(s.rent_exempt_minimum).to_string(),
            "deposits": s.deposits_total_count, "taken": s.inbox, "waiting": waiting,
            "last_settled_slot": s.last_settled_slot, "lease_slots": s.lease_slots, "wind_slots": s.wind_slots, "frozen": s.frozen, "freezes_slot": freezes, "freezes_at": freezes.and_then(|f| self.time_of(f, None)),
            "reclaimed": s.reclaimed.to_string(), "escaped": s.escaped.to_string(),
            "committee": roster.map(|r| json!({ "epoch": r.epoch, "size": r.committee_size, "quorum": r.quorum, "fault_bound": r.fault_bound, "members_root": hex::encode(r.members_root), "members": members, "counted": same.len() })),
            "staked": s.staked.to_string(), "min_bond": s.min_bond.to_string(), "stakers": self.stakers,
            "events": said.take(PAGE).collect::<Vec<_>>(),
        })
    }

    /// Where the page of `q` is: a batch by its number, a transaction of the ledger, an account of it, or a transaction on L1.
    fn find(&self, q: &str) -> Value {
        if let Ok(seq) = q.parse::<u64>() {
            return if self.batches.contains_key(&seq) { json!({ "is": "batch", "seq": seq }) } else { Value::Null };
        }
        let digest = q.to_ascii_lowercase();
        if let Some((d, (seq, _))) = self.digests.get_key_value(&digest) {
            return json!({ "is": "transaction", "seq": seq, "digest": d });
        }
        let key = if digest.len() == 64 && digest.bytes().all(|c| c.is_ascii_hexdigit()) { Some(digest) } else { bs58::decode(q).into_vec().ok().filter(|b| b.len() == 32).map(hex::encode) };
        if let Some(k) = key {
            return json!({ "is": "account", "address": bs58::encode(hex::decode(&k).unwrap_or_default()).into_string(), "known": self.accounts.contains_key(&k) });
        }
        if let Some(t) = self.signatures.get(q).map(|n| &self.vault[*n]) {
            let batch = t.acts.iter().find_map(|a| match a {
                Act::Settled { seq, .. } => Some(*seq),
                Act::Paid { seq, exit, .. } => Some(self.payer_of(*seq, *exit)),
                Act::Deposit { index, .. } | Act::Entry { index, .. } => self.taker(*index),
                _ => None,
            });
            return json!({ "is": "solana", "signature": q, "seq": batch, "acts": t.acts });
        }
        Value::Null
    }
}

/// The address on Solana that act `a` of a transaction paid for by `payer` took something from or paid.
fn crosses<'a>(a: &'a Act, payer: &'a str) -> Option<&'a str> {
    match a {
        Act::Deposit { .. } | Act::Entry { .. } => Some(payer),
        Act::Paid { to, .. } | Act::Reclaimed { to } | Act::Escaped { to } => Some(to),
        _ => None,
    }
}

/// A settlement without its header, which the batch has.
fn told(s: &Settlement) -> Value {
    let mut v = json!(s);
    v.as_object_mut().map(|o| o.remove("header_hex"));
    v
}

/// What does not change of a network.
struct Named {
    vault: String,
    program: String,
    /// How it settles, and for which room of batches its proofs' key is.
    by: &'static str,
    room: Value,
    slot_len: u64,
}

/// What the process has seen, and when it looked.
struct Watch {
    l1: SolanaRpcL1Client,
    reader: Reader,
    /// The vault's next batch, how many entries it took in, and how many wait.
    seen: Option<[u64; 3]>,
    looked: Option<Instant>,
    read: Option<Instant>,
    staked: Option<Instant>,
}

struct Explorer {
    index: Mutex<Index>,
    file: Mutex<File>,
    path: PathBuf,
    named: Named,
    node: String,
    /// Why it is behind, if it is.
    trouble: Mutex<Option<String>>,
}

fn read_line(path: &Path, at: u64) -> Result<Line, String> {
    let no = |e: std::io::Error| format!("{}: {e}", path.display());
    let mut f = File::open(path).map_err(no)?;
    f.seek(SeekFrom::Start(at)).map_err(no)?;
    let mut line = String::new();
    BufReader::new(f).read_line(&mut line).map_err(no)?;
    serde_json::from_str(&line).map_err(|e| format!("{}: {e}", path.display()))
}

impl Explorer {
    /// With what its file has. A last line that was cut off when the process stopped is written again.
    fn open(path: PathBuf, named: Named, node: String, reader: &mut Reader) -> Result<Self, String> {
        let no = |e: std::io::Error| format!("{}: {e}", path.display());
        let mut file = OpenOptions::new().create(true).read(true).append(true).open(&path).map_err(no)?;
        let (mut index, mut at) = (Index::default(), 0u64);
        {
            let mut r = BufReader::new(&mut file);
            let mut text = String::new();
            while r.read_line(&mut text).map_err(no)? > 0 && text.ends_with('\n') {
                let line: Line = serde_json::from_str(&text).map_err(|e| format!("{}, at byte {at}: {e}", path.display()))?;
                match &line {
                    Line::Settled { settlement, .. } => reader.knows(&News::Settlement(settlement.clone(), vec![])),
                    Line::Vault(t) => reader.knows(&News::Vault(t.clone())),
                    Line::Batch(_) => {}
                }
                index.put(line, at);
                at += text.len() as u64;
                text.clear();
            }
        }
        file.set_len(at).map_err(no)?;
        Ok(Explorer { index: Mutex::new(index), file: Mutex::new(file), path, named, node, trouble: Mutex::default() })
    }

    fn index(&self) -> MutexGuard<'_, Index> {
        self.index.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn keep(&self, line: Line) -> Result<(), String> {
        let text = serde_json::to_string(&line).map_err(|e| e.to_string())? + "\n";
        let mut f = self.file.lock().unwrap_or_else(|e| e.into_inner());
        let no = |e: std::io::Error| format!("{}: {e}", self.path.display());
        let at = f.seek(SeekFrom::End(0)).map_err(no)?;
        f.write_all(text.as_bytes()).map_err(no)?;
        self.index().put(line, at);
        Ok(())
    }

    fn ask(&self, path: &str) -> Result<Value, String> {
        let r = ureq::get(&format!("{}{path}", self.node)).timeout(Duration::from_secs(20)).call().map_err(|e| format!("the node, asked for {path}: {e}"))?;
        let mut v: Value = serde_json::from_reader(r.into_reader().take(MOST)).map_err(|e| format!("the node, asked for {path}: {e}"))?;
        match v["ok"].take() {
            Value::Null => Err(format!("the node, asked for {path}: {}", v["error"])),
            ok => Ok(ok),
        }
    }

    fn fetch(&self, seq: u64, genesis: Option<u64>) -> Result<Batch, String> {
        let v = self.ask(&format!("/light/batch/{seq}"))?;
        let bytes = |name: &str| hex::decode(v[name].as_str().unwrap_or("")).map_err(|e| format!("batch {seq}, {name}: {e}"));
        let (data, cert) = (bytes("data_hex")?, bytes("cert_hex")?);
        let header_hex = v["header_hex"].as_str().unwrap_or("").to_string();
        let header = solana::header_of(&header_hex).filter(|h| h.seq == seq).ok_or_else(|| format!("batch {seq}: not its header"))?;
        let (members, signers) = signed_by(&cert).ok_or_else(|| format!("batch {seq}: not a certificate"))?;
        Ok(Batch {
            seq,
            made_slot: genesis.and_then(|g| solana::made_in(&header, g, self.named.slot_len)),
            header_hex,
            bytes: data.len(),
            members,
            signers,
            steps: items::steps(&data).ok_or_else(|| format!("batch {seq}: an item of a kind that this process does not know"))?,
        })
    }

    /// Read the batches up to `end`, and again those that turned out to be others.
    fn batches(&self, end: u64, genesis: Option<u64>) -> Result<(), String> {
        let state = |b: &Batch| solana::header_of(&b.header_hex).map(|h| (h.prev_state, h.post_state));
        let tip = |b: &Batch| solana::header_of(&b.header_hex).map(|h| h.tip);
        let mut next = self.index().batches.last_key_value().map_or(0, |b| b.0 + 1);
        while next < end {
            let mut b = self.fetch(next, genesis)?;
            let last = next.checked_sub(1).and_then(|n| self.index().batches.get(&n).cloned());
            // One that does not follow from the last: that one was replaced.
            if last.as_ref().is_none_or(|a| state(a).map(|s| s.1) == state(&b).map(|s| s.0)) {
                // A batch of entries alone has no block, and its header the tip of the block before.
                if last.is_some_and(|a| tip(&a) == tip(&b)) {
                    b.made_slot = None;
                }
                self.keep(Line::Batch(b))?;
                next += 1;
            } else {
                self.index().forget(next - 1);
                next -= 1;
            }
        }
        Ok(())
    }

    /// Keep up with the node and L1 for as long as the process runs.
    fn follow(&self, mut w: Watch) {
        loop {
            let r = self.look(&mut w);
            let wait = if r.is_err() { 5 * LOOK } else { LOOK };
            {
                let mut t = self.trouble.lock().unwrap_or_else(|e| e.into_inner());
                if let Err(e) = &r
                    && t.as_ref() != Some(e)
                {
                    eprintln!("behind: {e}");
                }
                *t = r.err();
            }
            std::thread::sleep(wait);
        }
    }

    /// Read what is new.
    fn look(&self, w: &mut Watch) -> Result<(), String> {
        let status = self.ask("/status")?;
        let of = |k: &str| status["vault"][k].as_u64().unwrap_or(0);
        let now = [of("seq"), of("inbox"), of("deposits_waiting")];
        let (moved, old) = (w.seen != Some(now), |t: Option<Instant>, d: Duration| t.is_none_or(|t| t.elapsed() >= d));
        if moved || old(w.read, VAULT_FOR) {
            let s = w.l1.observe_vault()?;
            self.index().snapshot = Some(s);
            w.read = Some(Instant::now());
        }
        if old(w.staked, STAKERS_FOR) {
            let text = |a: [u8; 32]| bs58::encode(a).into_string();
            let one = |s: &Staker| json!({ "key": text(s.key), "bonded": s.bonded.to_string(), "unbonding": s.unbonding.to_string(), "release_slot": s.release, "convicted": s.convicted, "behind": text(s.to) });
            let all = w.l1.everybody()?.iter().map(one).collect();
            self.index().stakers = all;
            w.staked = Some(Instant::now());
        }
        let genesis = self.index().snapshot.as_ref().map(|s| s.genesis);
        self.batches(status["certified_seq"].as_u64().map_or(0, |s| s + 1), genesis)?;
        if moved || old(w.looked, LOOK_AT_L1) {
            let staked = &mut w.staked;
            w.reader.news(&mut |n| {
                self.keep(match n {
                    News::Settlement(settlement, rows) => Line::Settled { settlement, rows },
                    News::Vault(t) => {
                        if t.acts.iter().any(|a| matches!(a, Act::Staked { .. } | Act::Unstaked { .. } | Act::Released { .. } | Act::Slashed { .. })) {
                            *staked = None;
                        }
                        Line::Vault(t)
                    }
                })
            })?;
            w.looked = Some(Instant::now());
        }
        w.seen = Some(now);
        Ok(())
    }

    /// The answer to `GET <path>`, which [`asked`] takes.
    fn answer(&self, path: &str) -> Result<Value, (StatusCode, String)> {
        let none = |what: String| (StatusCode::NOT_FOUND, what);
        let mut parts = path.trim_start_matches('/').splitn(3, '/').skip(1);
        let (what, of) = (parts.next(), parts.next().unwrap_or(""));
        let number = || of.parse::<u64>().map_err(|_| none("no number".into()));
        let mut v = match what {
            None => self.index().home(&self.named),
            Some("vault") => self.index().standing(&self.named),
            Some("batches") => json!({ "batches": self.index().list(number()?) }),
            Some("batch") => {
                let seq = number()?;
                let at = self.index().settled.get(&seq).map(|s| s.1);
                let rows = match at.map(|at| read_line(&self.path, at)).transpose().map_err(|e| (StatusCode::INTERNAL_SERVER_ERROR, e))? {
                    Some(Line::Settled { rows, .. }) => rows,
                    _ => vec![],
                };
                self.index().batch(seq, rows).ok_or_else(|| none(format!("no batch {seq} here")))?
            }
            Some("account") => self.index().account(&of.to_ascii_lowercase()),
            Some("moves") => {
                let before = if of.is_empty() { None } else { Some(number()? as usize) };
                // Those of one transaction stay together.
                let (i, mut out) = (self.index(), Vec::new());
                for m in i.moves(before) {
                    if out.len() >= PAGE && out.last().is_some_and(|l: &Value| l["n"] != m["n"]) {
                        break;
                    }
                    out.push(m);
                }
                json!({ "moves": out })
            }
            Some("find") => json!({ "found": self.index().find(of) }),
            _ => return Err(none("no such thing here".into())),
        };
        v["behind"] = json!(self.trouble.lock().unwrap_or_else(|e| e.into_inner()).is_some());
        Ok(v)
    }

    async fn serve(self: Arc<Self>, req: Request<Incoming>) -> Reply {
        // `localnet` asks every process that it started, and stops a network of which one does not answer.
        if req.method() == Method::GET && req.uri().path() == "/health" {
            return reply(StatusCode::OK, json!({ "ok": true }).to_string().into_bytes(), true);
        }
        if req.method() != Method::GET || !asked(req.uri().path()) {
            return refuse(StatusCode::NOT_FOUND, "no such thing here");
        }
        let path = req.uri().path().to_string();
        match tokio::task::spawn_blocking(move || self.answer(&path)).await {
            Ok(Ok(v)) => reply(StatusCode::OK, json!({ "ok": v }).to_string().into_bytes(), true),
            Ok(Err((s, why))) => refuse(s, &why),
            Err(_) => refuse(StatusCode::INTERNAL_SERVER_ERROR, "it broke off"),
        }
    }
}

/// The members of a certificate and which of them signed (`cert_to_hex`).
fn signed_by(cert: &[u8]) -> Option<(Vec<String>, Vec<u32>)> {
    let (n, rest) = cert.split_first_chunk::<4>()?;
    let (keys, rest) = rest.split_at_checked(32usize.checked_mul(u32::from_le_bytes(*n) as usize)?)?;
    let (n, rest) = rest.split_first_chunk::<4>()?;
    let signers = rest.as_chunks::<68>().0.iter().map(|s| u32::from_le_bytes([s[0], s[1], s[2], s[3]])).collect::<Vec<_>>();
    (signers.len() == u32::from_le_bytes(*n) as usize).then(|| (keys.as_chunks::<32>().0.iter().map(hex::encode).collect(), signers))
}

/// Whether `GET <path>` is a question that this process answers.
pub fn asked(path: &str) -> bool {
    let number = |n: &str| matches!(n.len(), 1..=19) && n.bytes().all(|c| c.is_ascii_digit());
    let Some(rest) = path.strip_prefix("/explore") else { return false };
    let tail = |head: &str| rest.strip_prefix(head);
    matches!(rest, "" | "/vault" | "/moves")
        || tail("/batches/").or_else(|| tail("/batch/")).or_else(|| tail("/moves/")).is_some_and(number)
        || tail("/account/").is_some_and(|k| k.len() == 64 && k.bytes().all(|c| c.is_ascii_hexdigit()))
        || tail("/find/").is_some_and(|q| matches!(q.len(), 1..=100) && q.bytes().all(|c| c.is_ascii_alphanumeric()))
}

fn named(m: &NetworkManifest) -> Result<Named, String> {
    let (by, room) = match &m.execution {
        L1ExecutionKind::L1ZkProof { room, .. } => ("proof", room_name(room)),
        L1ExecutionKind::CommitteeFastPath => ("committee", ""),
        _ => ("run", ""),
    };
    // What a batch of the room has place for.
    let room = ROOMS.iter().find(|r| r.0 == room).map_or(Value::Null, |(name, r)| json!({ "name": name, "deposits": r.deposits + r.credits, "transactions": r.transactions, "exits": r.exits, "accounts": r.creates }));
    let text = |a: [u8; 32]| bs58::encode(a).into_string();
    Ok(Named { vault: text(m.vault_address()?), program: text(m.program_id()?), by, room, slot_len: m.slot_len })
}

pub struct ExplorerOptions {
    pub network: PathBuf,
    /// Where it writes what it read, in a file for each vault.
    pub data: PathBuf,
    pub bind_addr: String,
}

/// Serve until the process ends.
pub fn run(o: ExplorerOptions) -> Result<(), String> {
    let m = NetworkManifest::load(&o.network)?;
    let named = named(&m)?;
    std::fs::create_dir_all(&o.data).map_err(|e| format!("{}: {e}", o.data.display()))?;
    let mut reader = Reader::new(HttpRpc::new(rpc_url(&m)), m.program_id()?, m.vault_address()?);
    let path = o.data.join(format!("{}.jsonl", named.vault));
    let e = Arc::new(Explorer::open(path, named, m.light_client_url.trim_end_matches('/').to_string(), &mut reader)?);
    let watch = Watch { l1: SolanaRpcL1Client::from_manifest(&m, None, None)?, reader, seen: None, looked: None, read: None, staked: None };
    let reads = e.clone();
    std::thread::Builder::new().name("reads".into()).spawn(move || reads.follow(watch)).map_err(|e| e.to_string())?;
    tokio::runtime::Builder::new_multi_thread().enable_all().build().map_err(|e| format!("tokio: {e}"))?.block_on(async {
        let listener = tokio::net::TcpListener::bind(&o.bind_addr).await.map_err(|e| format!("{}: {e}", o.bind_addr))?;
        eprintln!("exploring {} at http://{}/explore", e.named.vault, o.bind_addr);
        crate::front::listen(listener, 64, move |_, req| e.clone().serve(req)).await;
        Ok(())
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn seen(n: usize, payer: &str, acts: Vec<Act>) -> Line {
        Line::Vault(VaultTx { signature: format!("s{n}"), slot: n as u64, at: None, payer: payer.into(), units: 1, fee: 1, acts })
    }

    /// What an address is told is what the list of everything has of it, in the same order, and a settlement that is read again counts once.
    #[test]
    fn an_address_has_its_own_crossings() {
        let (ann, ben) = ([1u8; 32], [2u8; 32]);
        let text = |k: [u8; 32]| bs58::encode(k).into_string();
        let mut i = Index::default();
        let to = |k| text(k);
        for n in 0..200 {
            let acts = match n % 5 {
                0 => vec![Act::Deposit { index: n as u64, to: "00".into(), lamports: "5".into(), back: to(ben) }, Act::Paid { seq: 0, exit: n, to: to(ben), lamports: "7".into() }],
                1 => vec![Act::Entry { index: n as u64, what: "message".into() }],
                2 => vec![Act::Paid { seq: 0, exit: n, to: to(ann), lamports: "7".into() }, Act::Paid { seq: 1, exit: n, to: to(ann), lamports: "8".into() }],
                3 => vec![Act::Frozen, Act::Escaped { to: to(ben) }],
                _ => vec![Act::Settled { first: 0, seq: 0 }],
            };
            i.put(seen(n as usize, &to(ann), acts), 0);
        }
        for k in [ann, ben, [3; 32]] {
            let all: Vec<Value> = i.moves(None).filter(|v| v["from"] == to(k).as_str() || v["to"] == to(k).as_str()).take(PAGE).collect();
            assert_eq!(all.len(), if k == [3; 32] { 0 } else { PAGE });
            assert_eq!(i.account(&hex::encode(k))["crossed"], json!(all));
        }
        assert_eq!((i.events.len(), i.find("s7")["signature"].as_str()), (40, Some("s7")));
        let settled = |seq, units| Line::Settled {
            settlement: serde_json::from_value(json!({
                "first": seq, "seq": seq, "signature": "", "slot": 0, "at": null, "settler": "", "by": "proof", "work": null, "key": null, "key_digest": null, "proof_bytes": 0, "first_slot": 0, "first_at": null,
                "transactions": 2, "units": units, "fees": 3, "header_hex": ""
            }))
            .unwrap(),
            rows: vec![],
        };
        [settled(0, 10), settled(1, 20), settled(1, 25)].into_iter().for_each(|l| i.put(l, 0));
        assert_eq!(i.spent, [4, 35, 6]);
    }
}
