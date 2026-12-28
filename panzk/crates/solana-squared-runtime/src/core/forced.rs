// SPDX-License-Identifier: AGPL-3.0-or-later
//! The sealed entries of L1's queue, as every node that makes batches or votes on them sees to them ([`crate::forced_windows`]): the members' columns of the windows that come, their keys of those that
//! are over, and what those open.
//!
//! The ledger takes an entry in without looking at it, and a later batch opens it. Which batch that is, its maker chooses, and a maker that made others first could read an entry and get before it. So a member
//! votes for no batch that has anything of its maker's choice in it, and that it first saw after it gave its own key of a window, unless that opens what the member can open ([`Common::leaves_out`]). For
//! [`PAUSE_MS`] after its key it asks that of every entry of the window that may still be opened: by then the members have each other's keys. A maker by the rules has the keys as soon, and waits for them
//! ([`Common::waits_for_keys`]). A batch of L1's entries alone goes on, for [`PATIENT_MS`].
//!
//! No vote is stuck by it. A batch that opens what there is, is one that all of them take; the pause runs out by each member's own clock, however it saw the batch first; and a seat whose key did not come in one
//! pause is waited for in no other until it gives one ([`Opens::quiet`]). What does not fit one batch is left for the next, the newest first, and a member tries that itself.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use panzk_zkvm::solana_squared::slot_encrypt::Release;
use serde_json::{Value, json};

use super::{BroadcastTarget, Common, Effects, PeerId, WireMsg, send, to_all, unhex};
use crate::book::{DeskState, Draft, NO_ROOM, PublicPart};
use crate::forced_windows::{AHEAD, At, Pending, WindowOpening, over, preimage, window_at};
use crate::l1::L1DepositWire;
use crate::tickets::{Opening, decode_releases, encode_releases, read_column, write_column};
use crate::wire::{BinReader, BinWriter};

/// So many windows are asked for, or shown, in one message, and so many of a batch are opened by the next at the most.
const A_TIME: usize = 16;
/// The entries that one batch opens at the most.
const MOST_OPENED: usize = 64;
/// How long a member may have been able to open an entry before it insists that a batch opens it which has nothing else of its maker's choice. That is longer than the pause and the rounds before
/// [`BARE_FROM`] take.
const PATIENT_MS: u64 = 45_000;
/// From this round on a batch that got no votes is made again with L1's entries alone, while any wait to be opened, and owes no inclusion list.
pub(super) const BARE_FROM: u64 = 2;
/// How long after its key of a window a member votes for nothing that comes before that window's entries. An entry that nobody can open costs the ledger that long, once a window.
const PAUSE_MS: u64 = 5_000;

/// What opens the entries that the ledger keeps shut, as far as it is here.
pub(super) struct Opens {
    /// The members' keys by window, each checked against its member's column.
    keys: BTreeMap<At, BTreeMap<usize, Release>>,
    /// The bytes of the entries, from L1's queue or from another node. They are in files as well: the queue lets an entry go when the batch that took it in is settled.
    bytes: BTreeMap<u64, Vec<u8>>,
    dir: PathBuf,
    /// Since when this node could open an entry, and when it first saw a batch that it was asked to vote for.
    ready: BTreeMap<u64, u64>,
    seen: BTreeMap<[u8; 32], u64>,
    /// Since when a window's keys may be out: when this node gave its own, or could have.
    due: BTreeMap<At, u64>,
    /// The seats whose keys did not come in the last pause that waited for them.
    quiet: BTreeSet<usize>,
    /// Entries that a batch was refused for, which its maker may lack something of.
    owed: BTreeSet<u64>,
    /// A refusal can return bytes already here. A fetch reply has the same shape, so
    /// ignore entries we asked for. Even a recent duplicate is only a scheduling hint.
    fetched: BTreeSet<u64>,
    echoed: BTreeSet<u64>,
    /// Whether something came since it last looked for entries that it can open.
    fresh: bool,
    /// When it last sent its keys, and up to which window; and up to which it last asked for the columns of entries that wait.
    told_ms: u64,
    told: At,
    asked: At,
}

impl Opens {
    pub(super) fn open(dir: &Path) -> Result<Self, String> {
        let mut bytes = BTreeMap::new();
        if let Ok(files) = fs::read_dir(dir) {
            for f in files.flatten() {
                // Half a file is another entry's by the digest that the state has, and is asked for again.
                if let Some(n) = f.file_name().to_str().and_then(|n| n.parse().ok()) {
                    bytes.insert(n, fs::read(f.path()).map_err(|e| format!("{}: {e}", f.path().display()))?);
                }
            }
        }
        Ok(Opens { keys: BTreeMap::new(), bytes, dir: dir.to_path_buf(), ready: BTreeMap::new(), seen: BTreeMap::new(), due: BTreeMap::new(), quiet: BTreeSet::new(), owed: BTreeSet::new(), fetched: BTreeSet::new(), echoed: BTreeSet::new(), fresh: true, told_ms: 0, told: (0, 0), asked: (0, 0) })
    }

    fn keep(&mut self, n: u64, payload: &[u8]) -> Result<(), String> {
        if self.bytes.get(&n).is_none_or(|b| b != payload) {
            let write = || fs::create_dir_all(&self.dir).and_then(|()| fs::write(self.dir.join(n.to_string()), payload));
            write().map_err(|e| format!("{}: {e}", self.dir.display()))?;
            self.bytes.insert(n, payload.to_vec());
            self.fresh = true;
        }
        Ok(())
    }

    fn forget(&mut self, keep: impl Fn(&u64) -> bool) {
        for n in self.bytes.keys().filter(|n| !keep(n)).copied().collect::<Vec<_>>() {
            self.bytes.remove(&n);
            // A file that stays does no harm, and goes with the next look.
            let _ = fs::remove_file(self.dir.join(n.to_string()));
        }
        self.ready.retain(|n, _| keep(n));
        self.fetched.retain(|n| keep(n));
        self.echoed.retain(|n| keep(n));
    }
}

/// Of the windows `all`, those that come after `last`, and then again from the first on: as many as one message takes. `last` goes on to the end of them.
fn in_turn(all: impl Iterator<Item = At>, last: &mut At) -> Vec<At> {
    let all: Vec<At> = all.collect();
    let from = all.partition_point(|at| at <= last);
    let out: Vec<At> = all[from..].iter().chain(&all[..from]).take(A_TIME).copied().collect();
    *last = out.last().copied().unwrap_or(*last);
    out
}

impl Common {
    fn sealed_deposits(&self) -> impl Iterator<Item = (&L1DepositWire, Vec<u8>)> + '_ {
        self.l1.iter().flat_map(|l| &l.pending_deposits).filter_map(|d| d.to_entry().ok().filter(|e| e.is_sealed()).map(|e| (d, e.brings)))
    }

    /// Whether a member may give its key of the window `at` (Lean `ForcedWindowLife.can`, `log`): the window is over on L1's finalized clock, and the ledger that is certified has taken in every sealed entry of it.
    /// Then the place of each is fixed, on L1 and in the ledger, before anybody reads one.
    pub(super) fn is_due(&self, at: At) -> bool {
        let Some(l1) = self.l1.as_ref().filter(|l| over(at.1) <= l.final_slot && l.final_total <= l.deposits_total_count) else { return false };
        let inbox = self.newest().ledger.inbox;
        l1.inbox <= inbox && self.sealed_deposits().all(|(d, _)| d.index < inbox || window_at(d.since) != at.1)
    }

    /// Have this node's own key of the window `at`.
    pub(super) fn has_window_key(&mut self, at: At, own: Release) {
        self.opens.due.entry(at).or_insert(self.now_ms);
        if self.opens.keys.entry(at).or_default().insert(own.member, own).is_none() {
            self.opens.fresh = true;
        }
    }

    /// Find which entries that wait this node can open now, and keep since when. One that it cannot is looked at again when something new is here.
    fn read_sealed(&mut self) {
        if !std::mem::take(&mut self.opens.fresh) {
            return;
        }
        let mut found = vec![];
        for (n, p) in &self.newest().sealed {
            if p.piece.is_some() || self.opens.ready.contains_key(n) {
                continue;
            }
            let (Some(given), Some(payload), Some(Some(keys))) = (self.opens.keys.get(&p.at), self.opens.bytes.get(n), self.env.windows.get(&p.at.0)) else { continue };
            if p.has_enough(keys, payload, |i| given.contains_key(i)) && self.env.unseal(p, payload, &self.keys_of(p.at)).is_ok() {
                found.push(*n);
            }
        }
        for n in found {
            self.opens.ready.insert(n, self.now_ms);
        }
    }

    /// The members' columns and keys of the window `at`, as a batch brings them.
    fn keys_of(&self, at: At) -> Opening {
        Opening { columns: self.columns.get(at).cloned().collect(), releases: self.opens.keys.get(&at).into_iter().flat_map(|l| l.values().cloned()).collect() }
    }

    fn can_open<'a>(&'a self, pre: &'a DeskState) -> impl Iterator<Item = (u64, &'a Pending)> + 'a {
        pre.sealed.iter().filter(|(n, p)| p.piece.is_none() && self.opens.ready.contains_key(n) && self.opens.bytes.contains_key(n)).map(|(n, p)| (*n, p))
    }

    /// How many of the entries that `pre` keeps shut this node can open now, and how many of them one batch opens at the most.
    pub(super) fn opens_now(&mut self, pre: &DeskState) -> (usize, usize) {
        self.read_sealed();
        let mut windows = BTreeSet::new();
        let one = self.can_open(pre).take(MOST_OPENED).take_while(|e| {
            windows.insert(e.1.at);
            windows.len() <= A_TIME
        }).count();
        (self.can_open(pre).count(), one)
    }

    /// What this node can open now of the entries that `pre` keeps shut, for a batch: the first `most` of them, and no more than one batch takes.
    pub(super) fn openings(&self, pre: &DeskState, most: usize) -> Vec<WindowOpening> {
        let which: BTreeSet<u64> = self.can_open(pre).take(most.min(MOST_OPENED)).map(|e| e.0).collect();
        self.openings_of(pre, |n| which.contains(n))
    }

    fn openings_of(&self, pre: &DeskState, which: impl Fn(&u64) -> bool) -> Vec<WindowOpening> {
        let mut out: BTreeMap<At, Vec<(u64, crate::wire::HexBytes)>> = BTreeMap::new();
        for (n, p) in self.can_open(pre).filter(|e| which(&e.0)) {
            if out.len() == A_TIME && !out.contains_key(&p.at) {
                break;
            }
            out.entry(p.at).or_default().push((n, self.opens.bytes[&n].clone().into()));
        }
        out.into_iter().map(|((epoch, window), entries)| WindowOpening { epoch, window, by_hex: self.keys_of((epoch, window)).to_bytes().into(), entries }).collect()
    }

    /// The windows whose entries may be read any moment, by when this node saw them due: one of them is shut here, and with the seats that are not quiet it could be opened.
    fn awaited(&self, pre: &DeskState) -> BTreeMap<At, u64> {
        let one = |(n, p): (&u64, &Pending)| {
            let since = *self.opens.due.get(&p.at).filter(|_| p.piece.is_none() && !self.opens.ready.contains_key(n))?;
            let (keys, payload) = (self.env.windows.get(&p.at.0)?.as_ref()?, self.opens.bytes.get(n)?);
            p.has_enough(keys, payload, |i| !self.opens.quiet.contains(i)).then_some((p.at, since))
        };
        pre.sealed.iter().filter_map(one).collect()
    }

    /// When a pause is over, whoever's key did not come is not waited for in the next.
    fn sees_quiet(&mut self) {
        let over = self.opens.due.iter().filter(|(_, since)| (**since + PAUSE_MS..**since + 2 * PAUSE_MS).contains(&self.now_ms)).map(|(at, _)| *at);
        let mut quiet = vec![];
        for at in over {
            let Some(Some(keys)) = self.env.windows.get(&at.0) else { continue };
            let gave = self.opens.keys.get(&at);
            quiet.extend(keys.keys().seats().filter(|i| gave.is_none_or(|l| !l.contains_key(i))));
        }
        self.opens.quiet.extend(quiet);
    }

    /// Whether whoever makes the batch after `pre` waits for keys: a window's are coming, and with something else in it the batch would get no votes.
    pub(super) fn waits_for_keys(&mut self, pre: &DeskState) -> bool {
        let shut: BTreeSet<At> = pre.sealed.values().filter(|p| p.piece.is_none()).map(|p| p.at).collect();
        for at in shut.into_iter().filter(|at| !self.opens.due.contains_key(at)).collect::<Vec<_>>() {
            if self.is_due(at) {
                self.opens.due.insert(at, self.now_ms);
            }
        }
        self.read_sealed();
        self.sees_quiet();
        let now = self.now_ms;
        self.awaited(pre).values().any(|since| now < since + PAUSE_MS)
    }

    /// Refuse to vote for the batch `p` after `pre` if its maker may have read an entry of L1's queue that it leaves shut, or leaves one shut for too long.
    pub(super) fn leaves_none_out(&mut self, pre: &DeskState, p: &PublicPart) -> Result<(), String> {
        if pre.sealed.is_empty() {
            return Ok(());
        }
        let id = *blake3::hash(&p.to_bytes()).as_bytes();
        if self.opens.seen.len() > 1_024 {
            self.opens.seen.clear();
        }
        let first = *self.opens.seen.entry(id).or_insert(self.now_ms);
        let Some(n) = self.leaves_out(pre, p, first) else { return Ok(()) };
        // By the rules its maker lacks something that opens it. It has all that at once, and not when its turn comes ([`Self::tell_owed`]).
        let opened: BTreeSet<u64> = p.windows.iter().flat_map(|w| w.entries.iter().map(|e| e.0)).collect();
        let left: Vec<u64> = self.can_open(pre).map(|e| e.0).filter(|n| !opened.contains(n)).take(MOST_OPENED).collect();
        self.opens.owed.extend(left);
        Err(format!("the batch leaves entry {n} of L1's queue shut, whose keys are out"))
    }

    /// Send whoever makes batches what opens the entries that this member refused a batch for: their bytes, and the columns and keys of their windows.
    pub(super) fn tell_owed(&mut self) -> Effects {
        let state = self.newest_snapshot().clone();
        let owed: Vec<(u64, At)> = std::mem::take(&mut self.opens.owed).into_iter().filter_map(|n| Some((n, state.sealed.get(&n)?.at))).collect();
        let mut msgs = vec![];
        for at in owed.iter().map(|o| o.1).collect::<BTreeSet<_>>() {
            let columns = self.columns.get(at).map(|k| {
                let mut w = BinWriter::new();
                write_column(&mut w, k);
                (at.1, hex::encode(w.finish()))
            });
            msgs.push(WireMsg::WindowColumns { epoch: at.0, columns: columns.collect() });
            msgs.push(WireMsg::WindowKey { epoch: at.0, window: at.1, key_hex: hex::encode(encode_releases(&self.keys_of(at).releases)) });
        }
        msgs.extend(owed.iter().filter_map(|(n, _)| Some(WireMsg::SealedEntry { index: *n, payload_hex: hex::encode(self.opens.bytes.get(n)?) })));
        msgs.into_iter().map(|m| if self.chain.is_some() { to_all(BroadcastTarget::AllProducers, m) } else { send(PeerId::Sequencer, m) }).collect()
    }

    /// An entry of `pre` that the batch `p`, which this node first saw at `first`, had to open and does not.
    pub(super) fn leaves_out(&mut self, pre: &DeskState, p: &PublicPart, first: u64) -> Option<u64> {
        self.read_sealed();
        self.sees_quiet();
        let (now, chosen) = (self.now_ms, !p.items.is_empty() || p.sealed());
        if chosen {
            // Of a batch that was here before this member gave its key nobody can say that its maker had read anything. It has its votes soon, or its maker may have chosen it among several by now.
            let brings = |at: &At| p.windows.iter().any(|w| (w.epoch, w.window) == *at);
            let wait = |(at, since): &(At, u64)| *since <= first && now < since + PAUSE_MS && !brings(at);
            if let Some((at, _)) = self.awaited(pre).into_iter().find(wait) {
                return pre.sealed.iter().find(|(_, e)| e.at == at).map(|(n, _)| *n);
            }
        }
        self.missing_opening(pre, p, |o, n, e| {
            let ready = o.ready.get(n).copied();
            if chosen { ready.is_some() && o.due.get(&e.at).is_none_or(|since| *since <= first || now >= since + PAUSE_MS) } else { ready.is_some_and(|r| r + PATIENT_MS <= first) }
        })
    }

    /// Start a fresh collection on every send, including a retry. This distinguishes
    /// messages on either side of the send even within the same clock tick.
    pub(super) fn clear_sealed_replies(&mut self) {
        self.opens.echoed.clear();
    }

    /// A member that refused the proposal may have returned a different window's
    /// bytes too. Give its keys a chance to catch up, at most until the first real
    /// opening reaches the ordinary patience bound. No reply resets that clock.
    fn another_window_returning(&self, pre: &DeskState) -> bool {
        let mut windows = BTreeSet::new();
        let mut since = self.now_ms;
        for (k, (n, p)) in self.can_open(pre).enumerate() {
            windows.insert(p.at);
            if k + 1 >= MOST_OPENED || windows.len() >= A_TIME {
                return false;
            }
            since = since.min(self.opens.ready[&n]);
        }
        !windows.is_empty() && self.now_ms < since.saturating_add(PATIENT_MS)
            && self.opens.echoed.iter().any(|i| pre.sealed.get(i).is_some_and(|p| {
                // The due cache can be empty when the proposal came from the log.
                p.piece.is_none() && !windows.contains(&p.at) && (self.opens.due.contains_key(&p.at) || self.is_due(p.at))
            }))
    }

    /// Only a checked opening can justify spending the last fresh round. An echo
    /// can suggest retrying a plain proposal, never what to put into its replacement.
    pub(super) fn replace_for_openings(&mut self, pre: &DeskState, p: &PublicPart) -> bool {
        self.read_sealed();
        if p.windows.is_empty() && !self.opens.echoed.is_empty() && self.another_window_returning(pre) {
            return false;
        }
        self.missing_opening(pre, p, |_, _, _| true).is_some()
    }

    /// The oldest eligible omission, subject to the same order and room limits for maker and voter.
    fn missing_opening(&mut self, pre: &DeskState, p: &PublicPart, eligible: impl Fn(&Opens, &u64, &Pending) -> bool) -> Option<u64> {
        let opened: BTreeSet<u64> = p.windows.iter().flat_map(|w| w.entries.iter().map(|e| e.0)).collect();
        let (n, _) = self.can_open(pre).find(|(n, e)| !opened.contains(n) && eligible(&self.opens, n, e))?;
        if opened.last().is_some_and(|last| n < *last) {
            return Some(n);
        }
        // The oldest are open. It is no fault to leave the next one shut if there is no room for it beside those and L1's entries.
        let full = opened.len() >= MOST_OPENED || p.windows.len() >= A_TIME;
        (!full && self.fits(pre, p, &opened, n)).then_some(n)
    }

    /// Whether a batch after `pre` with L1's entries of `p` and nothing else in it has room to open the entries `opened` and `n`.
    fn fits(&mut self, pre: &DeskState, p: &PublicPart, opened: &BTreeSet<u64>, n: u64) -> bool {
        let entries = p.entries().unwrap_or_default();
        let windows = self.openings_of(pre, |i| *i == n || opened.contains(i));
        let r = self.env.opened_by(&pre.sealed, &windows).and_then(|o| Draft::begin(&mut self.env, pre, &entries, &o).map(drop));
        !r.is_err_and(|e| e.starts_with(NO_ROOM))
    }

    /// Somebody's keys of the window `at`. They count for a window with an entry that waits, and by their members' columns alone, so whoever has them hands them on.
    pub(super) fn hear_window_key(&mut self, from: PeerId, at: At, hex: &str) -> Result<(), String> {
        if !self.newest().sealed.values().any(|p| p.at == at) {
            return Ok(());
        }
        let keys = self.env.windows.get(&at.0).and_then(|k| k.clone()).ok_or("a key of a window of no epoch that this node knows")?;
        for k in decode_releases(&unhex("a window's key", hex)?).ok_or("not a window's key")?.into_iter().take(keys.keys().roots.len()) {
            if self.opens.keys.get(&at).is_some_and(|l| l.contains_key(&k.member)) {
                continue;
            }
            let column: Vec<_> = self.columns.get(at).filter(|c| c.member == k.member).cloned().collect();
            // Its column may still be on its way. The key is sent again.
            if column.is_empty() {
                continue;
            }
            if !keys.ticket(at.1, &column).is_ok_and(|mut t| t.admit_release(&k).is_ok()) {
                return Err(format!("{from:?} sent a key of window {} that is not member {}'s", at.1, k.member));
            }
            self.opens.quiet.remove(&k.member);
            self.opens.keys.entry(at).or_default().insert(k.member, k);
            self.opens.fresh = true;
        }
        self.read_sealed();
        Ok(())
    }

    pub(super) fn hear_sealed(&mut self, n: u64, hex: &str) -> Result<(), String> {
        let payload = unhex("a sealed entry", hex)?;
        match self.newest().sealed.get(&n) {
            Some(p) if p.payload == *blake3::hash(&payload).as_bytes() => {
                if self.opens.bytes.get(&n) == Some(&payload) && !self.opens.fetched.contains(&n) {
                    self.opens.echoed.insert(n);
                }
                self.opens.keep(n, &payload)
            }
            _ => Ok(()),
        }
    }

    pub(super) fn show_sealed(&self, to: PeerId, n: u64) -> Effects {
        self.opens.bytes.get(&n).map(|b| send(to, WireMsg::SealedEntry { index: n, payload_hex: hex::encode(b) })).into_iter().collect()
    }

    /// Whether a column of the window `at` is of use: the window comes, or an entry of it waits. Of no other does anybody have this node keep one.
    fn wants_column(&self, at: At) -> bool {
        let now = window_at(self.l1_slot);
        (now.saturating_sub(1)..=now + AHEAD).contains(&at.1) || self.newest().sealed.values().any(|p| p.at == at)
    }

    /// Somebody's columns of windows, checked against the members' roots.
    pub(super) fn hear_columns(&mut self, epoch: u64, columns: Vec<(u64, String)>) -> Result<(), String> {
        let keys = self.env.windows.get(&epoch).and_then(|k| k.clone()).ok_or("columns of windows of no epoch that this node knows")?;
        for (window, hex) in columns.iter().take(A_TIME * keys.keys().roots.len()) {
            let raw = unhex("a column of a window", hex)?;
            let mut r = BinReader::new(&raw);
            let k = read_column(&mut r).filter(|_| r.is_empty()).ok_or("not a column of a window")?;
            if self.wants_column((epoch, *window)) {
                self.opens.fresh |= self.columns.put(&keys, (epoch, *window), &k);
            }
        }
        Ok(())
    }

    /// The columns of those that somebody lacks which are here.
    pub(super) fn show_columns(&self, to: PeerId, epoch: u64, lacks: &[(u64, Vec<u32>)]) -> Effects {
        let mut columns = vec![];
        for (window, seats) in lacks.iter().take(A_TIME) {
            for k in self.columns.get((epoch, *window)).filter(|k| seats.contains(&(k.member as u32))) {
                let mut w = BinWriter::new();
                write_column(&mut w, k);
                columns.push((*window, hex::encode(w.finish())));
            }
        }
        if columns.is_empty() { vec![] } else { vec![send(to, WireMsg::WindowColumns { epoch, columns })] }
    }

    /// Now and then: have the bytes of the entries that wait in L1's queue, know since when this node could open which, and ask for what it lacks of that.
    pub(super) fn see_to_sealed(&mut self) -> Result<Effects, String> {
        if self.l1_slot == 0 || self.env.seated.is_none() || self.now_ms < self.columns_ms + 2 * self.retry_ms() {
            return Ok(vec![]);
        }
        self.columns_ms = self.now_ms;
        let state = self.newest_snapshot().clone();
        self.env.knows_windows(&state.seats, state.seq);
        let there: Vec<(u64, Vec<u8>)> = self.sealed_deposits().map(|(d, b)| (d.index, b)).collect();
        for (n, b) in &there {
            self.opens.keep(*n, b)?;
        }
        self.opens.forget(|n| *n >= state.ledger.inbox || state.sealed.contains_key(n));
        let shut: BTreeSet<At> = state.sealed.values().filter(|p| p.piece.is_none()).map(|p| p.at).collect();
        self.opens.keys.retain(|at, _| shut.contains(at));
        self.opens.due.retain(|at, _| shut.contains(at));
        let keep: Vec<At> = self.columns.windows().filter(|at| self.wants_column(*at)).collect();
        self.columns.retain(|at| keep.contains(at));
        // An entry may have come into the state after its bytes and its window's keys were here.
        self.opens.fresh = true;
        self.read_sealed();
        let mut out: Effects = state.sealed.iter().filter(|(n, p)| p.piece.is_none() && !self.opens.bytes.contains_key(n)).take(A_TIME)
            .map(|(n, _)| {
                self.opens.fetched.insert(*n);
                to_all(BroadcastTarget::AllCommittee, WireMsg::FetchSealedEntry { index: *n })
            }).collect();
        out.extend(self.ask_columns(&state));
        Ok(out)
    }

    /// Send the others the keys of windows that are here, for as long as an entry of those waits, in turn: a key that its member showed to one alone is with all by this. A window whose entries nobody can
    /// open holds up no other's.
    pub(super) fn tell_window_keys(&mut self) -> Effects {
        if self.opens.keys.is_empty() || self.now_ms < self.opens.told_ms + 4 * self.retry_ms() {
            return vec![];
        }
        self.opens.told_ms = self.now_ms;
        let turn = in_turn(self.opens.keys.keys().copied(), &mut self.opens.told);
        turn.into_iter().flat_map(|at| self.tell_keys_of(at)).collect()
    }

    /// Send the others what is here of the keys of the window `at`.
    pub(super) fn tell_keys_of(&self, at: At) -> Effects {
        let msg = WireMsg::WindowKey { epoch: at.0, window: at.1, key_hex: hex::encode(encode_releases(&self.keys_of(at).releases)) };
        let makers = if self.chain.is_some() { to_all(BroadcastTarget::AllProducers, msg.clone()) } else { send(PeerId::Sequencer, msg.clone()) };
        vec![to_all(BroadcastTarget::AllCommittee, msg), makers]
    }

    /// Ask for the columns that this node lacks: of the windows that come, some at a time, each time of another member as well; and of every member those of the entries that wait.
    fn ask_columns(&mut self, state: &DeskState) -> Effects {
        let mut waiting: BTreeMap<u64, Vec<(u64, Vec<u32>)>> = BTreeMap::new();
        let lack: Vec<(At, Vec<u32>)> = state.sealed.values().filter(|p| p.piece.is_none()).map(|p| p.at).collect::<BTreeSet<_>>().into_iter().filter_map(|at| Some((at, self.lacks_columns(at)?))).collect();
        for at in in_turn(lack.iter().map(|l| l.0), &mut self.opens.asked) {
            waiting.entry(at.0).or_default().extend(lack.iter().filter(|l| l.0 == at).map(|l| (at.1, l.1.clone())));
        }
        let mut out: Effects = waiting.into_iter().filter(|w| !w.1.is_empty())
            .map(|(epoch, lacks)| to_all(BroadcastTarget::AllCommittee, WireMsg::FetchWindowColumns { epoch, lacks })).collect();
        let (now, last) = (window_at(self.l1_slot), window_at(self.l1_slot) + AHEAD);
        let from = Some(self.columns_from).filter(|w| (now..=last).contains(w)).unwrap_or(now);
        self.asks = self.asks.wrapping_add(1);
        // Entries that are posted from now on are of the vault's epoch, or of the next one.
        let vault = self.l1.as_ref().map_or(0, |l| l.vault_epoch);
        let epochs: Vec<u64> = self.env.windows.iter().filter(|k| *k.0 >= vault && k.1.is_some()).map(|k| *k.0).collect();
        let mut next = now;
        for epoch in epochs {
            let lacks: Vec<(u64, Vec<u32>)> = (from..=last).chain(now..from).filter_map(|w| Some((w, self.lacks_columns((epoch, w))?))).take(A_TIME).collect();
            let Some(end) = lacks.last().map(|w| w.0) else { continue };
            next = next.max(end + 1);
            // The seats themselves, and one other: a member that is away has shown its columns to the others.
            let n = self.roster.len().max(1) as u32;
            let mut whom: BTreeSet<u32> = lacks.iter().flat_map(|w| w.1.iter().copied()).collect();
            whom.insert(self.asks % n);
            out.extend(whom.into_iter().map(|i| send(PeerId::Committee(i), WireMsg::FetchWindowColumns { epoch, lacks: lacks.clone() })));
        }
        self.columns_from = next;
        out
    }

    fn lacks_columns(&self, at: At) -> Option<Vec<u32>> {
        let keys = self.env.windows.get(&at.0)?.as_ref()?.keys();
        Some(self.columns.lacks(keys, at.1)).filter(|l| keys.covers(at.1) && !l.is_empty())
    }

    /// The keys that an entry which is posted now is sealed to, and the members' columns of `window` that are here, for a wallet. Which epoch that is, the vault says.
    pub(super) fn window_columns(&self, window: Option<u64>) -> Result<Value, String> {
        let epoch = self.l1.as_ref().ok_or("this node has not seen L1 yet")?.vault_epoch;
        let keys = self.env.windows.get(&epoch).and_then(|k| k.as_ref()).ok_or_else(|| format!("the vault has no keys for sealed entries in its epoch {epoch}, or this node does not know them yet"))?;
        let window = window.unwrap_or_else(|| window_at(self.l1_slot));
        if !keys.keys().covers(window) {
            return Err(format!("the keys for sealed entries of the vault's epoch {epoch} end with window {}: there are others when the epoch ends", keys.keys().windows().end - 1));
        }
        let columns: Vec<_> = self.columns.get((epoch, window)).map(|k| json!({ "member": k.member, "key": hex::encode(&k.u_bytes), "path": hex::encode(k.path.as_flattened()) })).collect();
        Ok(json!({ "epoch": epoch.to_string(), "slot": self.l1_slot.to_string(), "window": window.to_string(), "key": hex::encode(preimage(keys.keys())), "columns": columns }))
    }

    /// What is still shut, for whoever looks at a node.
    pub(super) fn sealed_status(&self) -> Value {
        let state = self.newest();
        let left = self.l1.as_ref().and_then(|l| self.env.windows.get(&l.vault_epoch)?.as_ref()).map(|k| k.keys().windows().end.saturating_sub(window_at(self.l1_slot)));
        json!({
            "shut": state.sealed.iter().take(A_TIME).map(|(n, p)| json!({ "entry": n, "epoch": p.at.0, "window": p.at.1, "until_slot": p.until(self.env.lease()), "keys": self.opens.keys.get(&p.at).map_or(0, |k| k.len()) })).collect::<Vec<_>>(),
            "how_many": state.sealed.len(),
            // Windows of 64 slots for which the vault's keys still are. Null: the vault names none.
            "windows_left": left,
        })
    }
}
