// SPDX-License-Identifier: AGPL-3.0-or-later
//! The states that a node has on its disk, and one that it is taking in parts ([`crate::again`]).
//!
//! `<seq>.state` is the ledger's state before batch `seq`. One is written where what the members sign has its root, and a node that starts again goes on from there by the scripts of the batches since. When
//! L1 has settled a batch past two of them the older ones go: one is for this node, and one for whoever is still taking its parts.
//!
//! `taking/` has a state that this node is taking from the others: `batch`, the certified batch that it is the state after, and each part by its number with what shows it. A node that stops in the middle asks
//! for the parts that are missing and no others.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions};
use std::io::{Read as _, Seek as _, SeekFrom, Write as _};
use std::path::{Path, PathBuf};

use panzk_zkvm::solana_squared::Digest;
use panzk_zkvm::solana_squared::step::Root;

use super::{BroadcastTarget, Common, DeskState, Effects, PeerId, Strip, WireMsg, decode_hex_exact, send, to_all, unhex};
use crate::again::{PART, Parts, Whole};
use crate::durable::replace;
use crate::wire::{BatchNotes, ShieldedRecordWire};

/// Parts that are asked for and not here, at most.
const WINDOW: usize = 8;
/// Times that nothing of a state comes, after which another is asked for: nobody has it any more.
const PATIENCE: u32 = 24;

/// Write a file that is there whole or not at all.
pub(super) fn write(path: &Path, bytes: &[u8]) -> Result<(), String> {
    replace(path, &path.with_added_extension("new"), bytes).map_err(|e| format!("{}: {e}", path.display()))
}

/// The numbers of the files `<n>.<kind>` in a directory, in order.
pub(super) fn numbers(dir: &Path, kind: &str) -> Vec<u64> {
    let of = |f: fs::DirEntry| f.path().file_name()?.to_str()?.strip_suffix(kind)?.strip_suffix('.')?.parse().ok();
    let mut all: Vec<u64> = fs::read_dir(dir).into_iter().flatten().flatten().filter_map(of).collect();
    all.sort_unstable();
    all
}

pub(super) struct States {
    dir: PathBuf,
    /// The digests over the parts of those that somebody asked for.
    parts: BTreeMap<u64, Parts>,
    /// The one that a sequencer's log goes on from.
    pub(super) pinned: Option<u64>,
    taking: Option<Taking>,
    /// Why the last state is not on the disk.
    pub(super) trouble: Option<String>,
}

impl States {
    pub(super) fn open(dir: PathBuf) -> Result<Self, String> {
        fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let taking = Taking::open(dir.join("taking"));
        Ok(States { dir, parts: BTreeMap::new(), pinned: None, taking, trouble: None })
    }

    fn path(&self, seq: u64) -> PathBuf {
        self.dir.join(format!("{seq}.state"))
    }

    pub(super) fn has(&self, seq: u64) -> bool {
        self.path(seq).exists()
    }

    pub(super) fn put(&mut self, seq: u64, bytes: &[u8]) -> Result<(), String> {
        let r = if self.has(seq) { Ok(()) } else { write(&self.path(seq), bytes) };
        self.trouble = r.as_ref().err().cloned();
        r
    }

    /// The bytes of the state before batch `seq`, if they are those that `whole` is of.
    pub(super) fn get(&self, seq: u64, whole: &Whole) -> Option<Vec<u8>> {
        fs::read(self.path(seq)).ok().filter(|b| Parts::of(b).whole() == *whole)
    }

    pub(super) fn numbers(&self) -> Vec<u64> {
        numbers(&self.dir, "state")
    }

    pub(super) fn discard(&mut self, seq: u64) {
        self.parts.remove(&seq);
        let _ = fs::remove_file(self.path(seq));
    }

    /// The part of number `i` of the state before batch `seq`, with what shows it.
    fn part(&mut self, seq: u64, i: u64) -> Option<(Vec<u8>, Vec<Digest>)> {
        if !self.parts.contains_key(&seq) {
            let of = Parts::of(&fs::read(self.path(seq)).ok()?);
            self.parts.insert(seq, of);
        }
        let of = &self.parts[&seq];
        let left = of.whole().bytes.checked_sub(i.checked_mul(PART as u64)?).filter(|n| *n > 0)?;
        let mut f = File::open(self.path(seq)).ok()?;
        f.seek(SeekFrom::Start(i * PART as u64)).ok()?;
        let mut b = vec![0; left.min(PART as u64) as usize];
        f.read_exact(&mut b).ok()?;
        Some((b, of.path(i)))
    }

    /// Let go of all but two of the states that are settled, where `settled` is the number of the last batch that is. The number of the older one of the two: whoever begins there
    /// needs the scripts from that batch on.
    pub(super) fn let_go(&mut self, settled: u64) -> u64 {
        let mut old: Vec<u64> = self.numbers().into_iter().filter(|n| *n <= settled).collect();
        let kept = old.split_off(old.len().saturating_sub(2));
        let pinned = self.pinned;
        for n in old.into_iter().filter(|n| pinned != Some(*n)) {
            self.discard(n);
        }
        // The first batch of all is made from the genesis, which everybody has.
        if kept.len() < 2 { 0 } else { kept[0] }
    }
}

/// A state on its way here.
struct Taking {
    dir: PathBuf,
    strip: Strip,
    whole: Whole,
    /// The first part that nobody was asked for, and those that were and are not here, with when.
    next: u64,
    asked: BTreeMap<u64, u64>,
    turn: u64,
    /// How often a part was asked for again since the last one came.
    quiet: u32,
}

impl Taking {
    fn open(dir: PathBuf) -> Option<Self> {
        let strip = Strip::of_file(&fs::read(dir.join("batch")).ok()?)?;
        let whole = strip.after.whole?;
        Some(Taking { dir, strip, whole, next: 0, asked: BTreeMap::new(), turn: 0, quiet: 0 })
    }

    fn begin(dir: PathBuf, strip: Strip) -> Result<Self, String> {
        let whole = strip.after.whole.ok_or("a batch whose state nobody signed the root of")?;
        let bad = |e: std::io::Error| format!("{}: {e}", dir.display());
        if dir.exists() {
            fs::remove_dir_all(&dir).map_err(bad)?;
        }
        fs::create_dir_all(&dir).map_err(bad)?;
        write(&dir.join("batch"), &strip.to_file())?;
        Ok(Taking { dir, strip, whole, next: 0, asked: BTreeMap::new(), turn: 0, quiet: 0 })
    }

    /// The part of number `i`, if a good one is here.
    fn has(&self, i: u64) -> Option<Vec<u8>> {
        let b = fs::read(self.dir.join(i.to_string())).ok()?;
        let (n, rest) = b.split_first()?;
        let (path, part) = rest.split_at_checked(50 * usize::from(*n))?;
        self.whole.has(i, part, path.as_chunks().0).then(|| part.to_vec())
    }

    fn seq(&self) -> u64 {
        self.strip.header.seq + 1
    }

    /// Ask for parts, each time of another member.
    fn ask(&mut self, now: u64, retry: u64, members: u64, me: Option<u32>) -> Effects {
        let mut of = vec![];
        for (i, at) in self.asked.iter_mut().filter(|a| now >= *a.1 + 2 * retry) {
            *at = now;
            of.push(*i);
        }
        self.quiet += u32::from(!of.is_empty());
        while self.asked.len() < WINDOW && self.next < self.whole.parts() {
            let i = self.next;
            self.next += 1;
            if self.has(i).is_none() {
                self.asked.insert(i, now);
                of.push(i);
            }
        }
        let seq = self.seq();
        let mut to = || {
            self.turn += 1;
            let i = self.turn % members;
            PeerId::Committee(if me.map(u64::from) == Some(i) { (i + 1) % members } else { i } as u32)
        };
        of.into_iter().map(|part| send(to(), WireMsg::FetchStatePart { seq, part })).collect()
    }

    fn take(&mut self, i: u64, part: &[u8], path: &[Digest]) -> Result<(), String> {
        if !self.whole.has(i, part, path) {
            return Err(format!("part {i} is not of the state that the committee signed"));
        }
        write(&self.dir.join(i.to_string()), &[&[path.len() as u8][..], path.as_flattened(), part].concat())?;
        self.asked.remove(&i);
        self.quiet = 0;
        Ok(())
    }

    /// The state's bytes, when all is here. What went bad on the disk is asked for again.
    fn done(&mut self) -> Option<Vec<u8>> {
        if !self.asked.is_empty() || self.next < self.whole.parts() {
            return None;
        }
        let mut all = Vec::with_capacity(self.whole.bytes as usize);
        for i in 0..self.whole.parts() {
            let Some(p) = self.has(i) else {
                self.next = i;
                return None;
            };
            all.extend(p);
        }
        Some(all)
    }
}

/// Whether the state before batch `n` is one to take for whoever has that before `next`, when L1 has settled `settled` batches and one in `every` is to be had whole.
fn answers(n: u64, next: u64, settled: u64, every: u64) -> bool {
    n > next && n.saturating_add(every.saturating_mul(2)) > settled
}

impl Common {
    /// The members that this node asks for what it lacks.
    fn asks(&self, m: WireMsg) -> Effects {
        vec![to_all(BroadcastTarget::AllCommittee, m)]
    }

    /// See to it that this node gets the state before a batch past `next`, which it cannot make: nobody has the scripts from there on, or they are too many.
    pub(super) fn take_whole(&mut self, next: u64, me: Option<u32>) -> Effects {
        let (now, retry, n) = (self.now_ms, self.retry_ms(), self.roster.len() as u64);
        let Some(states) = &mut self.states else { return vec![] };
        // One that is no further than what this node has made by now is of no use.
        if states.taking.as_ref().is_some_and(|t| t.seq() <= next || t.quiet >= PATIENCE) {
            let t = states.taking.take().expect("one");
            let _ = fs::remove_dir_all(&t.dir);
        }
        match &mut states.taking {
            Some(t) => t.ask(now, retry, n, me),
            None => {
                self.wants_whole = Some(next);
                self.asks(WireMsg::FetchWhole { above: next })
            }
        }
    }

    pub(super) fn is_taking(&self) -> bool {
        self.states.as_ref().is_some_and(|s| s.taking.is_some())
    }

    /// Whether the checked batch `s` answers [`WireMsg::FetchWhole`]: the state after it has a root, is past the one that this node asked for, and is one that the others still have. They keep the last two that
    /// are settled ([`States::let_go`]). An older one is certified as well, and whoever sent it first each time would keep this node from every other.
    pub(super) fn asked_whole(&self, s: &Strip) -> bool {
        let settled = self.last_settled().map_or(0, |l| l + 1);
        s.after.whole.is_some() && self.wants_whole.is_some_and(|next| answers(s.header.seq.saturating_add(1), next, settled, self.manifest.whole_every.get()))
    }

    /// Begin to take the state after the checked batch `s`, if this node asked for one.
    pub(super) fn begin_taking(&mut self, s: &Strip, me: Option<u32>) -> Result<Effects, String> {
        let (now, retry, n) = (self.now_ms, self.retry_ms(), self.roster.len() as u64);
        if !self.asked_whole(s) {
            return Ok(vec![]);
        }
        let Some(states) = self.states.as_mut().filter(|s| s.taking.is_none()) else { return Ok(vec![]) };
        self.wants_whole = None;
        let t = states.taking.insert(Taking::begin(states.dir.join("taking"), s.clone())?);
        Ok(t.ask(now, retry, n, me))
    }

    /// Somebody asks for a state past `above`: the last batch here that has one, of those that are settled.
    pub(super) fn show_whole(&self, to: PeerId, above: u64) -> Effects {
        let settled = self.last_settled().map_or(0, |s| s + 1);
        let of = self.states.as_ref().and_then(|s| s.numbers().into_iter().rev().find(|n| *n > above && *n <= settled));
        let s = of.and_then(|n| self.shelf.as_ref()?.get(n - 1)).filter(|s| s.after.whole.is_some());
        s.map(|s| send(to, s.to_msg())).into_iter().collect()
    }

    pub(super) fn show_part(&mut self, to: PeerId, seq: u64, i: u64) -> Effects {
        let of = self.states.as_mut().and_then(|s| s.part(seq, i));
        let msg = |(b, path): (Vec<u8>, Vec<Digest>)| WireMsg::StatePart { seq, part: i, bytes_hex: hex::encode(b), path_hex: path.iter().map(hex::encode).collect() };
        of.map(|p| send(to, msg(p))).into_iter().collect()
    }

    /// Take a part. The batch and the state after it, when it was the last one.
    pub(super) fn on_part(&mut self, me: Option<u32>, seq: u64, i: u64, bytes: &str, path: &[String]) -> Result<(Option<(Strip, DeskState)>, Effects), String> {
        let (now, retry, n) = (self.now_ms, self.retry_ms(), self.roster.len() as u64);
        let Some(states) = &mut self.states else { return Ok((None, vec![])) };
        let Some(t) = states.taking.as_mut().filter(|t| t.seq() == seq && t.asked.contains_key(&i)) else { return Ok((None, vec![])) };
        let path = path.iter().map(|p| decode_hex_exact("a digest", p)).collect::<Result<Vec<Digest>, _>>()?;
        t.take(i, &unhex("a part of a state", bytes)?, &path)?;
        let out = t.ask(now, retry, n, me);
        let Some(all) = t.done() else { return Ok((None, out)) };
        let t = states.taking.take().expect("one");
        let state = self.state_of(&t.strip, &all);
        if let (Ok(_), Some(states)) = (&state, &mut self.states) {
            states.put(seq, &all)?;
        }
        let _ = fs::remove_dir_all(&t.dir);
        Ok((Some((t.strip, state?)), out))
    }
}

/// The records of the notes of each batch, for wallets. They were published with the batch and are in no state. The file has a batch after another, in the order in which they came here, each with its number,
/// also those that made no note: so this node knows whether it has them all.
pub(super) struct Notes {
    file: File,
    of: BTreeMap<u64, BatchNotes>,
    /// For each contiguous pool record, its batch, offset and digest through it.
    pool: Vec<(u64, usize, [u8; 32])>,
    /// The batches before this number are all here, and these after it.
    next: u64,
    ahead: BTreeSet<u64>,
}

impl Notes {
    pub(super) fn open(path: &Path) -> Result<Self, String> {
        let bad = |e: std::io::Error| format!("{}: {e}", path.display());
        let mut file = OpenOptions::new().create(true).truncate(false).read(true).write(true).open(path).map_err(bad)?;
        let mut b = Vec::new();
        file.read_to_end(&mut b).map_err(bad)?;
        let mut n = Notes { file, of: BTreeMap::new(), pool: Vec::new(), next: 0, ahead: BTreeSet::new() };
        let mut at = 0;
        // What follows the last whole one was being written when the machine stopped, and comes again with its batch.
        while let Some((seq, l, len)) = Self::one(&b[at..]) {
            n.know(seq, l);
            at += len;
        }
        n.file.set_len(at as u64).and_then(|()| n.file.seek(SeekFrom::End(0))).map_err(bad)?;
        Ok(n)
    }

    fn one(b: &[u8]) -> Option<(u64, BatchNotes, usize)> {
        let (seq, rest) = b.split_first_chunk::<8>()?;
        let (len, rest) = rest.split_first_chunk::<4>()?;
        let json = rest.get(..u32::from_le_bytes(*len) as usize)?;
        Some((u64::from_le_bytes(*seq), serde_json::from_slice(json).ok()?, 12 + json.len()))
    }

    fn know(&mut self, seq: u64, l: BatchNotes) {
        if l != BatchNotes::default() {
            self.of.insert(seq, l);
        }
        self.ahead.insert(seq);
        while self.ahead.remove(&self.next) {
            if let Some(batch) = self.of.get(&self.next) {
                for (i, record) in batch.pool.iter().enumerate() {
                    let mut h = blake3::Hasher::new();
                    h.update(&self.pool.last().map_or([0; 32], |e| e.2));
                    serde_json::to_writer(&mut h, record).expect("a public record");
                    self.pool.push((self.next, i, *h.finalize().as_bytes()));
                }
            }
            self.next += 1;
        }
    }

    pub(super) fn has(&self, seq: u64) -> bool {
        seq < self.next || self.ahead.contains(&seq)
    }

    /// Whether the notes of every batch before `seq` are here.
    pub(super) fn whole(&self, seq: u64) -> bool {
        self.next >= seq
    }

    pub(super) fn put(&mut self, seq: u64, l: &BatchNotes) -> Result<(), String> {
        if self.has(seq) {
            return Ok(());
        }
        let json = serde_json::to_vec(l).map_err(|e| e.to_string())?;
        let b = [&seq.to_le_bytes()[..], &(json.len() as u32).to_le_bytes(), &json].concat();
        let at = self.file.stream_position().map_err(|e| e.to_string())?;
        if let Err(e) = self.file.write_all(&b).and_then(|()| self.file.sync_data()) {
            // Half of one would hide what comes after it.
            let _ = self.file.set_len(at).and_then(|()| self.file.seek(SeekFrom::Start(at)));
            return Err(format!("the notes of batch {seq}: {e}"));
        }
        self.know(seq, l.clone());
        Ok(())
    }

    /// The shielded account's records of the batches before `seq`, in the order of its notes.
    pub(super) fn before(&self, seq: u64) -> impl Iterator<Item = &ShieldedRecordWire> {
        self.of.range(..seq).flat_map(|b| &b.1.pool)
    }

    /// Seek directly to a payment in the contiguous part of the archive.
    /// A partial archive may still receive an earlier batch, so it has no
    /// resumable prefix and uses the ordinary ordered iterator.
    pub(super) fn since(&self, seq: u64, skip: usize) -> impl Iterator<Item = &ShieldedRecordWire> {
        let (start, offset) = if self.whole(seq) {
            self.pool.get(skip).map_or((seq, 0), |&(batch, i, _)| (batch.min(seq), i))
        } else {
            (0, skip)
        };
        self.of.range(start..seq).flat_map(|b| &b.1.pool).skip(offset)
    }

    /// Independent of ledger commitments, this just detects a changed
    /// archive before the two records repeated by a resuming wallet.
    pub(super) fn record_prefix(&self, seq: u64, skip: usize) -> Option<serde_json::Value> {
        if !self.whole(seq) { return None }
        let count = self.pool.partition_point(|&(batch, _, _)| batch < seq);
        let digest = |n: usize| hex::encode(if n == 0 { [0; 32] } else { self.pool[n - 1].2 });
        Some(serde_json::json!({
            "count": count, "skipped": digest(skip.min(count)), "next": digest(count.saturating_sub(2)),
        }))
    }

    /// One pass over the archive for a public batch of markets, preserving
    /// publication order inside each market.
    pub(super) fn markets_before<'a>(&'a self, seq: u64, rows: &mut BTreeMap<Root, Vec<&'a ShieldedRecordWire>>) {
        for (at, record) in self.of.range(..seq).flat_map(|b| &b.1.markets) {
            if let Some(market) = rows.get_mut(at) { market.push(record); }
        }
    }

    /// The same of the market of claims at `at`.
    pub(super) fn of_market(&self, seq: u64, at: Root) -> impl Iterator<Item = &ShieldedRecordWire> {
        self.of.range(..seq).flat_map(|b| &b.1.markets).filter(move |r| r.0 == at).map(|r| &r.1)
    }
}

/// A market at most once, and at most the number that can be live.
pub(super) fn standing_keys(addresses: &[String]) -> Result<Vec<Root>, String> {
    if addresses.len() > 64 { return Err("too many markets".into()) }
    let mut seen = BTreeSet::new();
    addresses.iter().map(|address| {
        let key = panzk_zkvm::solana_squared::step::claims::key_of(&decode_hex_exact("a market", address)?);
        if !seen.insert(key) { return Err("repeated market".into()) }
        Ok(key)
    }).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn record_prefix_and_market_batch_follow_the_publication_order() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("notes");
        let mut n = Notes::open(&path).unwrap();
        let a = [1; 4];
        let b = [2; 4];
        let one = |i: u64| ShieldedRecordWire {
            commitment_hex: format!("{i:064x}"), leaf_index: i, ciphertext_hex: "aa".into(), body_hex: "bb".into(), sealed_hex: None,
        };
        for i in [1, 0, 2] {
            n.put(i, &BatchNotes { pool: vec![one(2*i), one(2*i+1)], markets: vec![(a, one(i)), (b, one(i+3))] }).unwrap();
            if i == 1 { assert!(n.record_prefix(2, 0).is_none()); }
        }
        let before = n.record_prefix(2, 0).unwrap();
        let now = n.record_prefix(3, 2).unwrap();
        assert_eq!(before["next"], now["skipped"]);
        assert_eq!(now["count"], 6);
        assert_ne!(now["next"], now["skipped"]);
        for end in 0..=3 {
            for skip in 0..=7 {
                assert!(n.since(end, skip).eq(n.before(end).skip(skip)));
            }
        }
        let mut rows = BTreeMap::from([(a, vec![]), (b, vec![])]);
        n.markets_before(2, &mut rows);
        for (at, group) in rows { assert!(group.into_iter().eq(n.of_market(2, at))); }
        assert_eq!(Notes::open(&path).unwrap().record_prefix(3, 2), Some(now));
        let address = "11".repeat(32);
        let request = serde_json::json!({"venue":"standings","addresses":[address, "22".repeat(32)]});
        let crate::markets::MarketQuote::Standings { addresses } = serde_json::from_value(request).unwrap() else { panic!() };
        assert_eq!(standing_keys(&addresses).unwrap().len(), 2);
        assert!(standing_keys(&[address.clone(), address.clone()]).is_err());
        assert!(standing_keys(&vec![address; 65]).is_err());
    }

    /// A node that asks for a whole state takes none that is no further than what it has, and none that the others let go of long ago: whoever sent one of those first each time would keep it from the good ones.
    #[test]
    fn an_old_state_is_no_answer() {
        use crate::again::After;
        use crate::cli::{KeygenOptions, generate_cluster_configs};
        use crate::config::RoleConfig;
        use dsig_solana_wire::bridge_vault::{HEADER_BYTES, Header};
        use panzk_zkvm::solana_squared::batch::{Availability, publish};
        use panzk_zkvm::solana_squared::operator::Certificate;
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 2, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let mut n = super::super::NodeCore::open(&RoleConfig::load(&made.light_client).unwrap(), &made.manifest).unwrap();
        let c = &mut n.common;
        let data = b"what a batch did".to_vec();
        let cert = Certificate { members: vec![[1; 32]], stakes: vec![], signatures: vec![(0, [3; 64])] };
        let strip = |seq: u64, whole: bool| Strip {
            header: Header { seq, ..Header::from_bytes(&[0; HEADER_BYTES]) }, cert: cert.clone(),
            availability: Availability::open_under(&[7; 50], &data, &publish(&data).unwrap().1).unwrap(), data: data.clone(), operator_sig: [4; 64],
            after: After { made: [8; 50], records: [9; 50], whole: whole.then_some(Whole { bytes: 3 * PART as u64, root: [6; 50] }) },
            after_cert: cert.clone(), records: BatchNotes::default(), script: None, shown: None,
        };
        c.begin_taking(&strip(191, true), None).unwrap();
        assert!(!c.is_taking(), "nobody asked");
        assert!(matches!(&c.take_whole(128, None)[..], [_]));
        for (seq, whole) in [(0, true), (63, true), (127, true), (191, false), (u64::MAX, false)] {
            assert!(c.begin_taking(&strip(seq, whole), None).unwrap().is_empty());
            assert!(!c.is_taking(), "the state after batch {seq}");
        }
        assert_eq!(c.begin_taking(&strip(191, true), None).unwrap().len(), 3, "each part is asked for");
        assert!(c.is_taking());

        // The others keep the last two of those that are settled.
        let good = |settled: u64| (0..=settled / 64).map(|i| 64 * i).filter(|n| answers(*n, 10, settled, 64)).collect::<Vec<_>>();
        assert_eq!([good(64), good(200), good(256), good(1_000)], [vec![64], vec![128, 192], vec![192, 256], vec![896, 960]]);
    }

    #[test]
    fn a_node_knows_which_notes_it_lacks() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("notes");
        let one = |n: u64| ShieldedRecordWire { commitment_hex: format!("{n:064x}"), leaf_index: n, ciphertext_hex: "11".into(), body_hex: "22".into(), sealed_hex: None };
        // A market's record is beside the account's and not among them.
        let of = |r: ShieldedRecordWire| BatchNotes { pool: vec![r.clone()], markets: vec![([r.leaf_index; 4], r)] };
        let mut n = Notes::open(&path).unwrap();
        for seq in [0, 3, 1, 3] {
            n.put(seq, &if seq == 1 { BatchNotes::default() } else { of(one(seq)) }).unwrap();
        }
        let has = |n: &Notes| (n.whole(2), n.whole(3), n.has(3), n.before(9).map(|r| r.leaf_index).collect::<Vec<_>>());
        assert_eq!(has(&n), (true, false, true, vec![0, 3]));
        drop(n);
        // The last one is cut short, and comes again.
        let b = fs::read(&path).unwrap();
        let len = Notes::one(&b).unwrap().2;
        fs::write(&path, [&b[..], &b[..len - 1]].concat()).unwrap();
        let mut n = Notes::open(&path).unwrap();
        assert_eq!((has(&n), fs::read(&path).unwrap() == b), ((true, false, true, vec![0, 3]), true));
        n.put(2, &of(one(2))).unwrap();
        assert_eq!((n.whole(4), Notes::open(&path).unwrap().whole(4)), (true, true));
        assert_eq!(n.before(3).map(|r| r.leaf_index).collect::<Vec<_>>(), [0, 2]);
        assert_eq!((n.of_market(4, [3; 4]).count(), n.of_market(3, [3; 4]).count()), (1, 0));
    }
}
