// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the operator owes provers, producers, committee members and void payers on Solana.
//! A batch's credits for the latter three are recorded by address. Like the
//! provers' pay, they accrue only when the settlement frontier passes it.
//!
//! A prover's key is an address on Solana, and that is where it is paid: no account of the ledger, and nobody to ask. Its pay is by the work of the proof ([`crate::prover_market::worth`]), at one price that the operator
//! sets ([`crate::config::RoleConfig::prover_lamports`]).
//!
//! **A proof earns when L1 has settled its batches by it**, and once: of two provers with one job the first to bring it. So what a settlement costs the operator is known from how many batches it has, before anybody
//! proves ([`crate::prover_market::pool`]), and is shared out to the last lamport among those who made its proofs, whoever they are and however many. Who made what is on the disk until then: neither a restart nor a settlement
//! that lands while this process is away loses it.
//!
//! Where [`crate::config::RoleConfig::provers_share_fees`] says so, the part of a batch's fees that is for its proving is shared among them too ([`Event::Collected`]), and is in the same log before anybody has a job of it.
//!
//! It is there as a log of what happened to the proofs, one frame for each thing ([`crate::durable::Log`]). A proof that is taken costs the disk its own frame of some
//! seventy bytes, however many proofs wait, and it is durable before its prover is answered. When more than half of the log, and [`SPARE`] frames besides, is about
//! proofs that are settled, the log is written anew with those that wait.
//!
//! What is owed is paid from [`LEAST`] on, which opens an address that has nothing yet. A payment is a transaction that is written down
//! before it is sent, and that same transaction is sent again until a block has it or none can: so whatever stops this process, nobody is paid twice, and nobody's pay is forgotten.
//! A payment that L1 does not take is made for half as many the next time, and one to a single prover is left for the others' first: so no prover's account keeps the rest from their pay.

use std::collections::BTreeMap;
use std::ops::Bound;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, SyncSender};
use std::time::{Duration, Instant};

use solana_transaction::versioned::VersionedTransaction;

use panzk_zkvm::solana_squared::evidence::Address;

use crate::durable::{Frames, Log, Records};
use crate::l1::{Fate, L1Rpc, Unlanded, VaultClient, decode_transaction, encode_transaction};
use crate::prove::Asker;
use crate::prover_market::{Attribution, Event};

/// Nobody is paid less at once. Solana opens an address with 890,880 lamports or more.
const LEAST: u64 = 1_000_000;
/// Provers paid by one transaction, at most.
const AT_ONCE: usize = 16;
/// How often it looks whether somebody is to be paid.
const EVERY: Duration = Duration::from_secs(30);
/// The record of a payment that is on its way.
const SENT: &str = "sent";
/// The log of who made the proofs of batches that are not settled, and of what each settlement made of the accounts. The record of this name says that there is such a
/// log ([`LOGGED`]), or, on a disk from before there was one, is all of that at once.
const MADE: &str = "made";
/// The record [`MADE`] of a node that keeps the log. A program from before reads it as no snapshot and does not start, where going on without the log would forget who
/// made the proofs that wait and which batches are settled.
const LOGGED: &[u8] = &[0, 0, 0, 0, 6];
const FRAMES: Frames = Frames { magic: *b"SSQM", domain: b"solana-squared.provers.made/v1" };
/// The frames that the log may have beyond twice the proofs that wait, before it is written anew.
const SPARE: u64 = 1024;

/// What a prover has earned since the beginning, and how much of that it was paid.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Account {
    earned: u64,
    paid: u64,
}

impl Account {
    fn owed(&self) -> u64 {
        self.earned.saturating_sub(self.paid)
    }
}

/// A payment that may have landed: to whom, and how much each has been paid by all payments when this one has.
struct Sent {
    of: Vec<(Address, u64)>,
    tx: VersionedTransaction,
}

impl Sent {
    fn to_bytes(&self) -> Result<Vec<u8>, String> {
        let mut b = Vec::with_capacity(4 + 40 * self.of.len());
        write_accounts(&mut b, &self.of);
        b.extend(encode_transaction(&self.tx)?);
        Ok(b)
    }

    fn from_bytes(b: &[u8]) -> Option<Self> {
        let (n, b) = b.split_first_chunk::<4>()?;
        let (of, tx) = b.split_at_checked(40 * u32::from_le_bytes(*n) as usize)?;
        Some(Sent { of: accounts(of), tx: decode_transaction(tx).ok()? })
    }
}

/// See the module's documentation.
pub struct Till {
    journal: Arc<Mutex<Journal>>,
    sent: Option<Sent>,
    looked: Option<Instant>,
    /// How many the next payment is for, at most.
    most: usize,
    /// Whom L1 did not take a payment to alone: the next is for those after it.
    after: Option<Address>,
}

/// How the till stands, for the node's status: it is read without waiting for a write to the disk.
#[derive(Default)]
pub struct Standing {
    waiting: AtomicU64,
    frames: AtomicU64,
    owed: AtomicU64,
}

impl Standing {
    pub fn to_json(&self) -> serde_json::Value {
        let n = |x: &AtomicU64| x.load(Ordering::Relaxed);
        serde_json::json!({ "unsettled_proofs": n(&self.waiting), "log_frames": n(&self.frames), "owed_lamports": n(&self.owed).to_string() })
    }
}

/// Shared only while reading or committing local state. Payment RPCs never
/// hold this lock, so a slow submission cannot delay the next proof.
struct Journal {
    records: Records,
    log: Log,
    of: BTreeMap<Address, Account>,
    made: Attribution,
    failed: bool,
    standing: Arc<Standing>,
}

/// The sequencer writes through this handle before replying to the prover.
pub(crate) struct Recorder {
    journal: Arc<Mutex<Journal>>,
    price: u64,
    wake: SyncSender<()>,
    pub(crate) roots: bool,
}

impl Recorder {
    pub(crate) fn record(&self, e: Event<u32>, prover: Option<Asker>) -> Result<(), String> {
        let e = e.map(|by| prover.filter(|p| p.id == by).map(|p| p.key));
        let mut journal = self.journal.lock().expect("prover journal");
        let change = match e {
            // This sequencer stopped trying. Another producer can still settle
            // the same span, so keep its first maker until the confirmed boundary.
            Event::GivenUp { first, last } if self.roots && first < last && !journal.failed => return Ok(()),
            Event::Settled { next } if self.roots && journal.made.needs_history(next) => Event::Observed { next, price: self.price },
            _ => e,
        };
        journal.hears(change, self.price)?;
        drop(journal);
        if matches!(e, Event::Settled { .. }) {
            // Only the prompt to look for payments can be coalesced.
            let _ = self.wake.try_send(());
        }
        Ok(())
    }
}

fn write_accounts(b: &mut Vec<u8>, accounts: &[(Address, u64)]) {
    b.extend((accounts.len() as u32).to_le_bytes());
    for (k, n) in accounts {
        b.extend_from_slice(k);
        b.extend(n.to_le_bytes());
    }
}

/// A frame of the log: an event, and after a settlement what each has earned since the beginning whom it paid.
fn frame(e: &Event<Option<Address>>, earned: &[(Address, u64)]) -> Vec<u8> {
    let mut b = Vec::with_capacity(48 + 40 * earned.len());
    e.write_bytes(&mut b);
    if matches!(e, Event::Settled { .. }) {
        write_accounts(&mut b, earned);
    }
    b
}

fn read_frame(mut b: &[u8]) -> Option<(Event<Option<Address>>, Vec<(Address, u64)>)> {
    let e = Event::take(&mut b)?;
    if !matches!(e, Event::Settled { .. }) {
        return b.is_empty().then_some((e, vec![]));
    }
    let (n, earned) = b.split_first_chunk::<4>()?;
    (earned.len() as u64 == 40 * u64::from(u32::from_le_bytes(*n))).then(|| (e, accounts(earned)))
}

/// The record [`MADE`] from before there was a log: what each has earned since the beginning whom the last settlement paid, and all the proofs that wait.
fn read_made(b: &[u8]) -> Option<(Attribution, Vec<(Address, u64)>)> {
    let (n, b) = b.split_first_chunk::<4>()?;
    let (earned, made) = b.split_at_checked(40 * u32::from_le_bytes(*n) as usize)?;
    Some((Attribution::from_bytes(made)?, accounts(earned)))
}

fn accounts(b: &[u8]) -> Vec<(Address, u64)> {
    b.as_chunks::<40>().0.iter().map(|x| (x[..32].try_into().expect("32 bytes"), u64::from_le_bytes(x[32..].try_into().expect("8 bytes")))).collect()
}

const UNREAD: &str = "what provers made, on this node's disk, does not read";

fn disk(e: std::io::Error) -> String {
    format!("what provers have earned: {e}")
}

impl Till {
    /// With what is on the disk in `dir`.
    pub fn open(dir: &Path) -> Result<Self, String> {
        let records = Records::open(dir).map_err(disk)?;
        let (mut of, mut sent, mut made) = (BTreeMap::new(), None, None::<Vec<u8>>);
        for name in records.names().map_err(disk)? {
            let b = records.get(&name).map_err(disk)?.ok_or("a record that is gone")?;
            if name == SENT {
                sent = Some(Sent::from_bytes(&b).ok_or("a payment on this node's disk that does not read")?);
                continue;
            }
            if name == MADE {
                made = Some(b);
                continue;
            }
            let read = || {
                let ([earned, paid], []) = b.as_chunks::<8>() else { return None };
                Some((<Address>::try_from(hex::decode(&name).ok()?).ok()?, Account { earned: u64::from_le_bytes(*earned), paid: u64::from_le_bytes(*paid) }))
            };
            let (who, a) = read().ok_or_else(|| format!("{name}: not what a prover has earned"))?;
            of.insert(who, a);
        }
        let (log, frames) = records.log(MADE, &FRAMES).map_err(disk)?;
        let mut journal = Journal { records, log, of, made: Attribution::default(), failed: false, standing: Arc::default() };
        match made.as_deref() {
            Some(before) if before != LOGGED => {
                // This disk is from before there was a log. A stop may have come between that record and the accounts; one in here leaves the record, and this is done again.
                let (made, earned) = read_made(before).ok_or(UNREAD)?;
                journal.credit(&earned)?;
                journal.made = made;
                journal.anew()?;
                journal.records.put(MADE, LOGGED).map_err(disk)?;
            }
            logged => {
                for f in &frames {
                    let (e, earned) = read_frame(f).ok_or(UNREAD)?;
                    // Whatever was written was news when it was.
                    journal.made.apply(e).ok_or(UNREAD)?;
                    // A stop may have come between that frame and the accounts.
                    journal.credit(&earned)?;
                }
                if logged.is_none() {
                    journal.records.put(MADE, LOGGED).map_err(disk)?;
                }
            }
        }
        journal.stands();
        Ok(Till { journal: Arc::new(Mutex::new(journal)), sent, looked: None, most: AT_ONCE, after: None })
    }

    pub fn standing(&self) -> Arc<Standing> {
        self.journal.lock().expect("prover journal").standing.clone()
    }

    pub(crate) fn recorder(&self, price: u64) -> (Recorder, Receiver<()>) {
        let (wake, events) = mpsc::sync_channel(1);
        (Recorder { journal: self.journal.clone(), price, wake, roots: false }, events)
    }
}

impl Journal {
    fn has(&mut self, who: Address, a: Account) -> Result<(), String> {
        self.records.put(&hex::encode(who), &[a.earned.to_le_bytes(), a.paid.to_le_bytes()].concat()).map_err(disk)?;
        self.of.insert(who, a);
        self.stands();
        Ok(())
    }

    fn stands(&self) {
        let owed = self.of.values().fold(0u64, |n, a| n.saturating_add(a.owed()));
        let says = [(&self.standing.waiting, self.made.len() as u64), (&self.standing.frames, self.log.frames()), (&self.standing.owed, owed)];
        says.into_iter().for_each(|(at, n)| at.store(n, Ordering::Relaxed));
    }

    fn account(&self, who: &Address) -> Account {
        self.of.get(who).copied().unwrap_or_default()
    }

    /// Each has earned so much since the beginning. Written twice it says the same.
    fn credit(&mut self, earned: &[(Address, u64)]) -> Result<(), String> {
        for (who, n) in earned {
            let a = self.account(who);
            if a.earned < *n {
                self.has(*who, Account { earned: *n, ..a })?;
            }
        }
        Ok(())
    }

    fn hears(&mut self, e: Event<Option<Address>>, price: u64) -> Result<(), String> {
        if self.failed {
            return Err("prover journal must be reopened after a failed write".into());
        }
        if let Event::Settled { next } = e {
            self.made.settlement_budget(next)?;
        }
        let Some(due) = self.made.apply(e) else { return Ok(()) };
        // A write that fails can leave its frame on the disk or not. Never
        // acknowledge a retry from memory until the log has been read again.
        self.failed = true;
        let mut earned = Vec::with_capacity(due.len());
        for (who, work) in due {
            let amount = work.at(price).and_then(|n| self.account(&who).earned.checked_add(n))
                .ok_or("prover earnings exceed the account limit")?;
            earned.push((who, amount));
        }
        // One frame at the end of the log, durable when this returns. That of a
        // settlement has the cumulative credits, for whoever reads it after a stop.
        self.log.append(&frame(&e, &earned)).map_err(disk)?;
        self.credit(&earned)?;
        if self.log.frames() > SPARE + 2 * self.made.len() as u64 {
            self.anew()?;
        }
        self.failed = false;
        self.stands();
        Ok(())
    }

    /// Write the log anew with the proofs that wait. The accounts have what the frames that go said was earned.
    fn anew(&mut self) -> Result<(), String> {
        self.log.rewrite(self.made.changes().map(|e| frame(&e, &[]))).map_err(disk)
    }
}

impl Till {
    /// Return only after the proof or settlement is durable.
    pub fn hears(&mut self, e: Event<Option<Address>>, price: u64) -> Result<(), String> {
        self.journal.lock().expect("prover journal").hears(e, price)
    }

    fn account(&self, who: &Address) -> Account {
        self.journal.lock().expect("prover journal").account(who)
    }

    /// What is owed to `who`, a payment on its way included.
    pub fn owes(&self, who: &Address) -> u64 {
        self.account(who).owed()
    }

    /// Write down what comes of `events`, and see to the payments, until nobody can earn any more or the disk does not take it. `pay` is [`Self::pay`] with a client of L1. It is asked after each event too: on
    /// a network where one follows another there is no quiet moment to wait for.
    pub fn run(self, events: &Receiver<Event<Option<Address>>>, price: u64, name: &str, pay: impl FnMut(&mut Self) -> Result<u64, String>) {
        self.listen(events, name, |t, e| t.hears(e, price), pay);
    }

    /// The sequencer has already committed the events. Only payments run here.
    pub(crate) fn payments(self, wake: &Receiver<()>, name: &str, pay: impl FnMut(&mut Self) -> Result<u64, String>) {
        self.listen(wake, name, |_, ()| Ok(()), pay);
    }

    fn listen<E>(mut self, events: &Receiver<E>, name: &str, hear: impl Fn(&mut Self, E) -> Result<(), String>, mut pay: impl FnMut(&mut Self) -> Result<u64, String>) {
        loop {
            match events.recv_timeout(Duration::from_secs(5)) {
                Ok(e) => {
                    // A disk that does not take what somebody has earned ends the node, as it does with the log.
                    if let Err(e) = hear(&mut self, e) {
                        eprintln!("[{name}] {e}");
                        return;
                    }
                }
                Err(RecvTimeoutError::Disconnected) => return,
                Err(RecvTimeoutError::Timeout) => {}
            }
            match pay(&mut self) {
                Ok(0) => {}
                Ok(n) => println!("provers are paid {n} lamports"),
                Err(e) => eprintln!("[{name}] {e}"),
            }
        }
    }

    /// Only this worker advances queued observations. Never hold the journal during RPC.
    /// Each resolved span and its credits reach disk together, so a retry resumes at
    /// the first unresolved batch, even after a restart or a log rewrite.
    pub(crate) fn resolve(&mut self, mut end: impl FnMut(u64) -> Result<u64, String>) -> Result<(), String> {
        loop {
            let pending = self.journal.lock().expect("prover journal").made.pending();
            let Some((first, until, price)) = pending else { return Ok(()) };
            let next = if until - first == 1 { until } else { end(first)? };
            if !(first < next && next <= until) {
                return Err(format!("settlement from {first} ends at {next} outside the observed frontier {until}"));
            }
            self.hears(Event::Settled { next }, price)?;
        }
    }

    /// Pay whoever is due, if it is time to look: the lamports that are paid now. An error leaves everything owed.
    pub fn pay<R: L1Rpc>(&mut self, l1: &VaultClient<R>) -> Result<u64, String> {
        if self.sent.is_none() {
            if self.looked.is_some_and(|t| t.elapsed() < EVERY) {
                return Ok(0);
            }
            let due: Vec<(Address, Account)> = {
                let journal = self.journal.lock().expect("prover journal");
                let later = journal.of.range((self.after.map_or(Bound::Unbounded, Bound::Excluded), Bound::Unbounded));
                let before = self.after.iter().flat_map(|a| journal.of.range(..=*a));
                later.chain(before).filter(|x| x.1.owed() >= LEAST).take(self.most).map(|(k, a)| (*k, *a)).collect()
            };
            if due.is_empty() {
                return Ok(0);
            }
            self.looked = Some(Instant::now());
            let tx = l1.payment(&due.iter().map(|(k, a)| (*k, a.owed())).collect::<Vec<_>>())?;
            let sent = Sent { tx, of: due.into_iter().map(|(k, a)| (k, a.earned)).collect() };
            self.journal.lock().expect("prover journal").records.put(SENT, &sent.to_bytes()?).map_err(disk)?;
            self.sent = Some(sent);
        }
        let Some(sent) = &self.sent else { return Ok(0) };
        let mut r = l1.rpc.submit(&sent.tx);
        if let Err(Unlanded::Unanswered(e) | Unlanded::Refused(e)) = &r {
            // It may be from before a restart, and too old to be sent. And a refusal is of the state that it was tried on: what was sent of it earlier may land yet.
            let name = sent.tx.signatures.first().ok_or("a payment nobody signed")?.to_string();
            r = match l1.rpc.fate(&name, sent.tx.message.recent_blockhash()) {
                Ok(Fate::Landed) => Ok(0),
                Ok(Fate::Never) => Err(Unlanded::Expired(e.clone())),
                _ => return Err(format!("whether provers were paid is not known yet: {e}")),
            };
        }
        let of = sent.of.clone();
        match r {
            Ok(_) => {
                let mut now = 0;
                // Written twice it says the same, so a stop in between does no harm.
                for (who, paid) in of {
                    let mut journal = self.journal.lock().expect("prover journal");
                    let a = journal.account(&who);
                    now += paid.saturating_sub(a.paid);
                    journal.has(who, Account { paid, ..a })?;
                }
                self.over()?;
                self.most = (2 * self.most).min(AT_ONCE);
                Ok(now)
            }
            Err(e) => {
                self.over()?;
                if let [(who, _)] = of[..] {
                    self.after = Some(who);
                }
                self.most = (of.len() / 2).max(1);
                Err(format!("provers are not paid yet: {e:?}"))
            }
        }
    }

    fn over(&mut self) -> Result<(), String> {
        self.journal.lock().expect("prover journal").records.remove(SENT).map_err(disk)?;
        self.sent = None;
        Ok(())
    }
}

#[cfg(all(test, feature = "litesvm-backend"))]
mod tests {
    use super::*;
    use crate::l1::L1Adapter as _;
    use crate::core::Task;
    use crate::durable::HEAD;
    use crate::l1::tests::{net, opened};
    use crate::prover_market;

    /// `who` settles the batch `n` alone, at `price`.
    fn earns(t: &mut Till, n: u64, who: Address, price: u64) {
        t.hears(Event::Proved { by: Some(who), task: Task::Alone(n) }, price).unwrap();
        t.hears(Event::Settled { next: n + 1 }, price).unwrap();
    }

    #[test]
    fn acceptance_is_readable_on_disk_before_any_payment_tick() {
        let dir = tempfile::tempdir().unwrap();
        let who = Asker { id: crate::prove::STRANGE, key: [7; 32], body: [0; 32] };
        let t = Till::open(dir.path()).unwrap();
        let (writer, _wake) = t.recorder(17);
        let task = Task::Alone(0);
        writer.record(Event::Proved { task, by: who.id }, Some(who)).unwrap();
        // No worker is running. Read the file through the framing check,
        // independently of the in-memory attribution.
        assert_eq!(on_disk(dir.path()), [(Event::Proved { task, by: Some(who.key) }, vec![])]);
        let standing = t.standing();
        let says = |waiting: u64, frames: u64, owed: &str| assert_eq!(standing.to_json(), serde_json::json!({ "unsettled_proofs": waiting, "log_frames": frames, "owed_lamports": owed }));
        says(1, 1, "0");
        writer.record(Event::Settled { next: 1 }, None).unwrap();
        says(0, 2, "17");
        assert_eq!(on_disk(dir.path())[1], (Event::Settled { next: 1 }, vec![(who.key, 17)]));
        drop((writer, t));
        assert_eq!(Till::open(dir.path()).unwrap().owes(&who.key), 17);
    }

    #[test]
    fn competing_settlements_follow_confirmed_boundaries() {
        for together in [false, true] {
            let dir = tempfile::tempdir().unwrap();
            let mut t = Till::open(dir.path()).unwrap();
            let root = Task::Root { first: 0, last: 1 };
            let tree = [Task::Child(0), Task::Child(1), Task::Fold { first: 0, mid: 1, last: 1 }, root];
            for task in tree {
                t.hears(Event::Proved { task, by: Some([1; 32]) }, 7).unwrap();
            }
            for task in [Task::Alone(0), Task::Alone(1)] {
                t.hears(Event::Proved { task, by: Some([2; 32]) }, 7).unwrap();
            }
            let (mut writer, _wake) = t.recorder(7);
            writer.roots = true;
            writer.record(Event::Selected { task: root }, None).unwrap();
            if together {
                writer.record(Event::GivenUp { first: 0, last: 1 }, None).unwrap();
                writer.record(Event::Selected { task: Task::Alone(0) }, None).unwrap();
            }
            writer.record(Event::Settled { next: 2 }, None).unwrap();
            assert!(t.resolve(|_| Err("history unavailable".into())).is_err());
            assert_eq!((t.owes(&[1; 32]), t.owes(&[2; 32])), (0, 0));
            t.journal.lock().unwrap().anew().unwrap();
            drop((writer, t));
            let mut t = Till::open(dir.path()).unwrap();
            t.resolve(|first| {
                assert_eq!(first, 0);
                Ok(if together { 2 } else { 1 })
            }).unwrap();
            drop(t);
            let mut t = Till::open(dir.path()).unwrap();
            t.resolve(|_| panic!("already credited")).unwrap();
            let amounts = if together { (7 * prover_market::pool(2), 0) } else { (0, 14) };
            assert_eq!((t.owes(&[1; 32]), t.owes(&[2; 32])), amounts);
        }
    }

    fn log_of(dir: &Path) -> std::path::PathBuf {
        dir.join("made.log")
    }

    /// What the log in `dir` says, by its bytes alone. All of them are frames.
    fn on_disk(dir: &Path) -> Vec<(Event<Option<Address>>, Vec<(Address, u64)>)> {
        let bytes = std::fs::read(log_of(dir)).unwrap();
        let (frames, end) = FRAMES.scan(&bytes, |_, p| Ok::<_, std::io::Error>(read_frame(p).unwrap())).unwrap();
        assert_eq!(end, bytes.len());
        frames
    }

    fn made(t: &Till) -> Attribution {
        t.journal.lock().unwrap().made.clone()
    }

    /// The record [`MADE`] that a node wrote which kept no log.
    fn snapshot(made: &Attribution, earned: &[(Address, u64)]) -> Vec<u8> {
        let mut b = vec![];
        write_accounts(&mut b, earned);
        b.extend(made.to_bytes());
        b
    }

    /// A thousand proofs that wait cost the disk a thousand frames, where a snapshot at each had cost it half a million entries. Whoever brings one of them again
    /// costs it nothing and gets nothing.
    #[test]
    fn a_proof_costs_the_disk_one_frame_however_many_wait() {
        const PROOFS: u64 = 1024;
        let dir = tempfile::tempdir().unwrap();
        let mut t = Till::open(dir.path()).unwrap();
        let (first, late) = ([0xA7; 32], [0xB7; 32]);
        for n in 0..PROOFS {
            t.hears(Event::Proved { by: Some(first), task: Task::Alone(n) }, 3).unwrap();
            assert_eq!(t.journal.lock().unwrap().log.written(), HEAD as u64 + 67 * (n + 1), "each is 67 bytes: a frame's 24, and 43 of the proof; and the file's key once");
        }
        for n in 0..PROOFS {
            t.hears(Event::Proved { by: Some(late), task: Task::Alone(n) }, 3).unwrap();
        }
        let written = t.journal.lock().unwrap().log.written();
        assert_eq!((written, std::fs::metadata(log_of(dir.path())).unwrap().len()), (HEAD as u64 + 67 * PROOFS, HEAD as u64 + 67 * PROOFS));
        // What the snapshots of that many insertions came to: 9 bytes and 59 for each proof that waits, at every one.
        let snapshots: u64 = (1..=PROOFS).map(|m| 9 + 59 * m).sum();
        assert!(written < 120_000 && snapshots > 30_000_000 && snapshots / written > 450, "{written} and not {snapshots}");
        let all = made(&t);
        drop(t);
        let mut t = Till::open(dir.path()).unwrap();
        assert_eq!((made(&t), all.len() as u64), (all, PROOFS));
        t.hears(Event::Settled { next: PROOFS }, 3).unwrap();
        assert_eq!((t.owes(&first), t.owes(&late)), (3 * PROOFS, 0));
        // They are settled, and the log says so in one frame.
        assert_eq!(on_disk(dir.path()), [(Event::Settled { next: PROOFS }, vec![])]);
        drop(t);
        assert_eq!(Till::open(dir.path()).unwrap().owes(&first), 3 * PROOFS);
    }

    /// Whatever a stop left of the last frame, with or without zeros where the rest was to be, the proofs before it are their first makers' and that one is whoever's brings
    /// it then. Damage before the end is not cut off.
    #[test]
    fn a_torn_frame_is_cut_off_and_the_proofs_before_it_keep_their_makers() {
        let dir = tempfile::tempdir().unwrap();
        let (ann, ben, cat) = ([0xA7; 32], [0xB7; 32], [0xC7; 32]);
        let proved = |by, n| Event::Proved { by: Some(by), task: Task::Alone(n) };
        let mut t = Till::open(dir.path()).unwrap();
        t.hears(proved(ann, 0), 1).unwrap();
        let before = made(&t);
        let whole = std::fs::metadata(log_of(dir.path())).unwrap().len() as usize;
        t.hears(proved(ben, 1), 1).unwrap();
        t.hears(proved(ben, 0), 1).unwrap();
        drop(t);
        let full = std::fs::read(log_of(dir.path())).unwrap();
        assert_eq!(full.len(), 2 * whole - HEAD, "the second proof of batch 0 is not written");
        for cut in whole..full.len() {
            for zeros in [false, true] {
                let mut left = full[..cut].to_vec();
                left.resize(if zeros { full.len() } else { cut }, 0);
                std::fs::write(log_of(dir.path()), &left).unwrap();
                let t = Till::open(dir.path()).unwrap();
                assert_eq!(made(&t), before, "cut at {cut}, zeros after it: {zeros}");
                assert_eq!(std::fs::read(log_of(dir.path())).unwrap(), full[..whole]);
            }
        }
        let mut t = Till::open(dir.path()).unwrap();
        t.hears(proved(cat, 1), 1).unwrap();
        t.hears(proved(ben, 0), 1).unwrap();
        t.hears(Event::Settled { next: 2 }, 5).unwrap();
        assert_eq!([ann, ben, cat].map(|k| t.owes(&k)), [5, 0, 5]);
        drop(t);
        // A frame that arrived whole and is not what was written, with others after it.
        let full = std::fs::read(log_of(dir.path())).unwrap();
        for at in [0, 5, 9, 17, 30, HEAD, HEAD + 5, HEAD + 9, HEAD + 17, HEAD + 30, whole - 1, whole + 3] {
            let mut damaged = full.clone();
            damaged[at] ^= 1;
            std::fs::write(log_of(dir.path()), &damaged).unwrap();
            assert!(Till::open(dir.path()).is_err(), "damage at {at}");
            assert_eq!(std::fs::read(log_of(dir.path())).unwrap(), damaged);
        }
        std::fs::write(log_of(dir.path()), &full).unwrap();
        assert_eq!([ann, ben, cat].map(|k| Till::open(dir.path()).unwrap().owes(&k)), [5, 0, 5]);
    }

    #[test]
    fn an_interrupted_write_never_acknowledges_a_retry_from_memory() {
        let who = Asker { id: crate::prove::OUTSIDE, key: [8; 32], body: [0; 32] };
        let event = |n| Event::Proved { task: Task::Alone(n), by: who.id };
        // The frame of a proof is in the file and the machine stops before it is durable: then it arrived, or a part of it, or nothing.
        for left in [67, 66, 24, 1, 0] {
            let dir = tempfile::tempdir().unwrap();
            let t = Till::open(dir.path()).unwrap();
            let (writer, _wake) = t.recorder(1);
            writer.record(event(0), Some(who)).unwrap();
            t.journal.lock().unwrap().log.stop_after(crate::durable::LogStep::Appended);
            assert!(writer.record(event(1), Some(who)).is_err());
            assert!(writer.record(event(1), Some(who)).is_err());
            assert!(writer.record(Event::Settled { next: 2 }, None).is_err());
            drop((writer, t));
            std::fs::OpenOptions::new().write(true).open(log_of(dir.path())).unwrap().set_len(HEAD as u64 + 67 + left).unwrap();
            let t = Till::open(dir.path()).unwrap();
            assert_eq!(made(&t).len(), 1 + usize::from(left == 67));
            let (writer, _wake) = t.recorder(1);
            writer.record(event(1), Some(who)).unwrap();
            writer.record(Event::Settled { next: 2 }, None).unwrap();
            assert_eq!(t.owes(&who.key), 2);
        }
        // The settlement is in the log, and the machine stops while it writes what one of its provers has earned.
        for step in crate::durable::Step::ALL {
            let dir = tempfile::tempdir().unwrap();
            let t = Till::open(dir.path()).unwrap();
            let (writer, _wake) = t.recorder(1);
            writer.record(event(0), Some(who)).unwrap();
            t.journal.lock().unwrap().records.stop_after(step);
            assert!(writer.record(Event::Settled { next: 1 }, None).is_err(), "{step:?}");
            assert!(writer.record(Event::Settled { next: 1 }, None).is_err(), "{step:?}");
            assert!(writer.record(event(1), Some(who)).is_err(), "{step:?}");
            drop((writer, t));
            let t = Till::open(dir.path()).unwrap();
            assert_eq!(t.owes(&who.key), 1, "{step:?}");
            let (writer, _wake) = t.recorder(1);
            writer.record(Event::Settled { next: 1 }, None).unwrap();
            writer.record(event(0), Some(who)).unwrap();
            writer.record(event(1), Some(who)).unwrap();
            writer.record(Event::Settled { next: 2 }, None).unwrap();
            assert_eq!(t.owes(&who.key), 2, "{step:?}");
        }
    }

    /// A log that is mostly about settled proofs is written anew with those that wait, and wherever that stops the node goes on from the old log or the new one.
    #[test]
    fn a_log_of_settled_proofs_is_written_anew_wherever_the_machine_stops() {
        use crate::durable::LogStep;
        let (who, far) = ([0xA7; 32], Task::Alone(1 << 40));
        for stop in [None, Some(LogStep::Beside), Some(LogStep::Renamed)] {
            let dir = tempfile::tempdir().unwrap();
            let mut t = Till::open(dir.path()).unwrap();
            let frames = |t: &Till| t.journal.lock().unwrap().log.frames();
            t.hears(Event::Proved { by: Some(who), task: far }, 7).unwrap();
            // The network's own provers settle one batch after another, and each proof that is settled is still in the log.
            let mut n = 0;
            loop {
                t.hears(Event::Proved { by: None, task: Task::Alone(n) }, 7).unwrap();
                if frames(&t) == SPARE + 2 {
                    break;
                }
                t.hears(Event::Settled { next: n + 1 }, 7).unwrap();
                n += 1;
            }
            assert_eq!(std::fs::metadata(log_of(dir.path())).unwrap().len(), t.journal.lock().unwrap().log.written());
            // With the next settlement the proofs that wait, one, are less than half of what is not [`SPARE`].
            let settled = Event::Settled { next: n + 1 };
            let kept = [(settled, vec![]), (Event::Proved { by: Some(who), task: far }, vec![])];
            match stop {
                None => {
                    t.hears(settled, 7).unwrap();
                    assert_eq!((frames(&t), on_disk(dir.path())), (2, kept.to_vec()));
                }
                Some(step) => {
                    t.journal.lock().unwrap().log.stop_after(step);
                    assert!(t.hears(settled, 7).is_err() && t.hears(settled, 7).is_err(), "{step:?}");
                    assert_eq!(on_disk(dir.path()).len() as u64, if step == LogStep::Beside { SPARE + 3 } else { 2 });
                }
            }
            let all = made(&t);
            drop(t);
            let mut t = Till::open(dir.path()).unwrap();
            assert_eq!(made(&t), all, "{stop:?}");
            assert!(!dir.path().join("made.log.new").exists(), "{stop:?}");
            t.hears(settled, 7).unwrap();
            t.hears(Event::Settled { next: (1 << 40) + 1 }, 7).unwrap();
            assert_eq!(t.owes(&who), 7, "{stop:?}");
            assert!(frames(&t) <= 3 && on_disk(dir.path()).last().map(|f| f.0) == Some(Event::Settled { next: (1 << 40) + 1 }), "{stop:?}");
            drop(t);
            assert_eq!(Till::open(dir.path()).unwrap().owes(&who), 7, "{stop:?}");
        }
    }

    /// A disk from before there was a log is read, in both forms that the record had, and from then on the log is what the node goes by. A program from before does
    /// not take the new record for one of its own.
    #[test]
    fn a_disk_from_before_the_log_is_read_once() {
        let (ann, ben) = ([0xA7; 32], [0xB7; 32]);
        let mut was = Attribution::default();
        was.proved(Task::Alone(4), Some(ann));
        assert_eq!(was.settled(4), []);
        (4..=7).map(Task::Child).chain(prover_market::folds(4, 7)).chain([Task::Root { first: 4, last: 7 }]).for_each(|t| was.proved(t, Some(ben)));
        was.proved(Task::Committee(9), None);
        was.selected(Task::Root { first: 4, last: 7 });
        let old = snapshot(&was, &[(ann, 50)]);
        // The older form: an entry of 66 bytes for each proof, with the number of its arrival, and no frontier.
        let mut oldest = vec![0; 4 + 66];
        oldest[4] = 1;
        oldest[4 + 25..4 + 33].copy_from_slice(&u64::MAX.to_le_bytes());
        oldest[4 + 33] = 1;
        oldest[4 + 34..].fill(0xA7);
        let mut first = Attribution::default();
        first.proved(Task::Alone(0), Some(ann));
        for (record, want, credit) in [(old, was, 50), (oldest, first, 0)] {
            let dir = tempfile::tempdir().unwrap();
            let put = |b: &[u8]| Records::open(dir.path()).unwrap().put(MADE, b).unwrap();
            put(&record);
            let t = Till::open(dir.path()).unwrap();
            assert_eq!((made(&t), t.owes(&ann)), (want.clone(), credit), "a stop came between the record and the account");
            assert_eq!(t.journal.lock().unwrap().records.get(MADE).unwrap().unwrap(), LOGGED);
            assert_eq!(on_disk(dir.path()).len(), want.changes().count());
            drop(t);
            // It stopped before the record said that there is a log.
            put(&record);
            let mut t = Till::open(dir.path()).unwrap();
            assert_eq!((made(&t), t.owes(&ann)), (want.clone(), credit));
            let next = want.changes().filter_map(|e| if let Event::Proved { task, .. } = e { Some(task.last() + 1) } else { None }).min().unwrap();
            t.hears(Event::Proved { by: Some(ben), task: Task::Alone(next - 1) }, 2).unwrap();
            t.hears(Event::Settled { next: 8 }, 2).unwrap();
            drop(t);
            let t = Till::open(dir.path()).unwrap();
            let pool = 2 * prover_market::pool(4);
            assert_eq!([ann, ben].map(|k| t.owes(&k)), if credit > 0 { [credit, pool] } else { [2, 0] });
        }
        assert!(read_made(LOGGED).is_none() && Attribution::from_bytes(&LOGGED[4..]).is_none());
    }

    #[test]
    fn overflow_leaves_the_proof_recoverable() {
        let dir = tempfile::tempdir().unwrap();
        let mut t = Till::open(dir.path()).unwrap();
        let who = [7; 32];
        t.hears(Event::Proved { task: Task::Committee(0), by: Some(who) }, u64::MAX).unwrap();
        assert!(t.hears(Event::Settled { next: 1 }, u64::MAX).is_err());
        drop(t);
        let mut t = Till::open(dir.path()).unwrap();
        t.hears(Event::Settled { next: 1 }, 5).unwrap();
        assert_eq!(t.owes(&who), 10);
    }

    /// Proofs come one after another without a pause, and whoever makes them is paid meanwhile.
    #[test]
    fn a_busy_network_pays_its_provers() {
        let n = net();
        let l = opened(&n);
        let dir = tempfile::tempdir().unwrap();
        let (tell, earned) = std::sync::mpsc::channel();
        let paid = std::sync::atomic::AtomicBool::new(false);
        let all = std::thread::scope(|s| {
            // Longer than any wait for a quiet moment.
            let proofs = s.spawn(|| {
                let tell = tell;
                (0..200).take_while(|n| {
                    tell.send(Event::Proved { by: Some([0xC7; 32]), task: Task::Alone(*n) }).unwrap();
                    tell.send(Event::Settled { next: n + 1 }).unwrap();
                    std::thread::sleep(Duration::from_millis(50));
                    !paid.load(std::sync::atomic::Ordering::Relaxed)
                }).count()
            });
            Till::open(dir.path()).unwrap().run(&earned, LEAST, "test", |t| t.pay(&l).inspect(|n| if *n > 0 { paid.store(true, std::sync::atomic::Ordering::Relaxed) }));
            proofs.join().unwrap()
        });
        assert!(all < 200, "paid when no more proofs came, and not before");
        assert!(l.balance(&[0xC7; 32]).unwrap() >= LEAST);
    }

    /// Each is paid once, when it has earned enough, whatever stops the process: with the payment written and not sent, or sent and not known to be.
    #[test]
    fn a_prover_is_paid_once() {
        let n = net();
        let l = opened(&n);
        let dir = tempfile::tempdir().unwrap();
        let (ann, ben) = ([0xA7; 32], [0xB7; 32]);
        let has = |k: &Address| l.balance(k).unwrap();
        let mut t = Till::open(dir.path()).unwrap();
        earns(&mut t, 0, ann, LEAST - 1);
        assert_eq!((t.pay(&l).unwrap(), has(&ann)), (0, 0), "it is less than anybody is paid at once");
        earns(&mut t, 1, ann, 1);
        earns(&mut t, 2, ben, 3 * LEAST);
        assert_eq!(t.pay(&l).unwrap(), 4 * LEAST);
        assert_eq!((has(&ann), has(&ben), t.owes(&ann), t.owes(&ben)), (LEAST, 3 * LEAST, 0, 0));

        // The payment is written down, and then the machine stops: before it is sent, and after.
        for sent in [false, true] {
            let before = has(&ann);
            earns(&mut t, 3 + u64::from(sent), ann, 2 * LEAST);
            let a = t.account(&ann);
            let p = Sent { tx: l.payment(&[(ann, a.owed())]).unwrap(), of: vec![(ann, a.earned)] };
            t.journal.lock().unwrap().records.put(SENT, &p.to_bytes().unwrap()).unwrap();
            if sent {
                l.rpc.submit(&p.tx).unwrap();
            }
            drop(t);
            t = Till::open(dir.path()).unwrap();
            assert_eq!((t.pay(&l).unwrap(), has(&ann) - before, t.owes(&ann)), (2 * LEAST, 2 * LEAST, 0), "sent before the stop: {sent}");
            // It looked just now, and nothing is due.
            assert_eq!(t.pay(&l).unwrap(), 0);
        }
        drop(t);
        assert_eq!(Till::open(dir.path()).unwrap().account(&ann), Account { earned: 5 * LEAST, paid: 5 * LEAST });
    }

    /// Seven provers have ten megabytes each at their addresses, more together than one transaction may load, so no payment to all of them lands. The others are paid, and so are they.
    #[test]
    fn no_account_of_a_prover_keeps_the_others_from_their_pay() {
        let n = net();
        let l = opened(&n);
        let dir = tempfile::tempdir().unwrap();
        let mut t = Till::open(dir.path()).unwrap();
        let (large, honest): (Vec<Address>, Address) = ((1..=7).map(|i| [i; 32]).collect(), [0xC7; 32]);
        for (i, k) in large.iter().enumerate() {
            l.rpc.put(k, &[9; 32], vec![0; 10 << 20]).unwrap();
            earns(&mut t, i as u64, *k, LEAST);
        }
        earns(&mut t, 7, honest, LEAST);
        let has: Vec<u64> = large.iter().map(|k| l.balance(k).unwrap()).collect();
        let mut looks = 0;
        while t.owes(&honest) > 0 || large.iter().any(|k| t.owes(k) > 0) {
            assert!(looks < 40, "after {looks} looks {} lamports are owed to the honest one", t.owes(&honest));
            // Half a minute passes. What was refused is too old to land.
            t.looked = None;
            let _ = t.pay(&l);
            (0..400).for_each(|_| drop(l.rpc.latest_blockhash().unwrap()));
            looks += 1;
        }
        assert_eq!(l.balance(&honest).unwrap(), LEAST);
        assert!(large.iter().zip(has).all(|(k, had)| l.balance(k).unwrap() == had + LEAST), "each is paid once");
    }

    #[test]
    fn a_settlement_cannot_silently_clip_credits() {
        let dir = tempfile::tempdir().unwrap();
        let mut till = Till::open(dir.path()).unwrap();
        let who = [19; 32];
        for (seq, lamports) in [(0, u64::MAX), (1, 1)] {
            till.hears(Event::Credit { seq, who, lamports }, 0).unwrap();
        }
        assert!(till.hears(Event::Settled { next: 2 }, 0).is_err());
        assert_eq!(till.owes(&who), 0);
        assert_eq!(on_disk(dir.path()).len(), 2);
        till.hears(Event::Settled { next: 1 }, 0).unwrap();
        assert_eq!(till.owes(&who), u64::MAX);
    }

    #[test]
    fn four_way_fees_and_void_refunds_mature_once_with_the_dyadic_tree() {
        let dir = tempfile::tempdir().unwrap();
        let [ann, ben, cat, check, producer, member, payer] = [1, 2, 3, 4, 5, 6, 7].map(|b| [b; 32]);
        let meter = crate::book::FeeMeter {
            data: 50, proving: 120, void_cost: 11, refunds: [(payer, 11)].into(), ..Default::default()
        };
        // With proof sharing off only the overpayment is due, still once.
        {
            let refunds = tempfile::tempdir().unwrap();
            let mut till = Till::open(refunds.path()).unwrap();
            for e in prover_market::credits(0, &meter.refunds) {
                till.hears(e, 0).unwrap();
                till.hears(e, 0).unwrap();
            }
            till.hears(Event::Settled { next: 1 }, 0).unwrap();
            assert_eq!((till.owes(&payer), till.owes(&producer)), (11, 0));
        }
        // 50 data + 120 proving + 41 margin/tip + two reserves of 11.
        // The producer also holds one of the four units of committee stake.
        let mut carrier = 0;
        let mut events = vec![];
        for seq in 0..4 {
            let (kept, due) = prover_market::allocate(seq, 233, &meter, 0, 5000,
                producer, &[producer, member], Some(&[1, 3])).unwrap();
            assert_eq!(kept, 61);
            carrier += kept;
            events.extend(due);
            events.push(Event::Proved { by: Some(check), task: Task::Committee(seq) });
        }
        for (first, who) in [(0, ann), (2, ben)] {
            for task in [Task::Child(first), Task::Child(first + 1), Task::Fold { first, mid: first + 1, last: first + 1 }] {
                events.push(Event::Proved { by: Some(who), task });
            }
        }
        for task in [Task::Fold { first: 0, mid: 2, last: 3 }, Task::Root { first: 0, last: 3 }] {
            events.push(Event::Proved { by: Some(cat), task });
        }
        for _ in 0..2 {
            let mut till = Till::open(dir.path()).unwrap();
            for &event in &events {
                till.hears(event, 0).unwrap();
            }
            assert_eq!(till.owes(&member), 0);
        }
        for _ in 0..2 {
            let mut till = Till::open(dir.path()).unwrap();
            till.hears(Event::Settled { next: 4 }, 0).unwrap();
            for &event in &events {
                till.hears(event, 0).unwrap();
            }
            let due = [ann, ben, cat, check, producer, member, payer].map(|k| till.owes(&k));
            assert_eq!(due, [120, 120, 160, 80, 100, 64, 44]);
            assert_eq!(carrier + due.iter().sum::<u64>(), 4 * 233);
        }
    }

    /// What the fees of a span have for its provers is in the log before its proofs are, and is paid beside the price, once, wherever the machine stops.
    #[test]
    fn the_fees_of_a_span_reach_its_provers_across_restarts() {
        let dir = tempfile::tempdir().unwrap();
        let (ann, ben, cat, price) = ([0xA7; 32], [0xB7; 32], [0xC7; 32], 10_000);
        let by = |first: u64, who| [Task::Child(first), Task::Child(first + 1), Task::Fold { first, mid: first + 1, last: first + 1 }].map(|task| Event::Proved { by: Some(who), task });
        let mut l: Vec<Event<Option<Address>>> = (0..4).map(|seq| Event::Collected { seq, lamports: 200_000 }).collect();
        l.extend(by(2, ben).into_iter().chain(by(0, ann)));
        l.extend([Task::Fold { first: 0, mid: 2, last: 3 }, Task::Root { first: 0, last: 3 }].map(|task| Event::Proved { by: Some(cat), task }));
        for e in l {
            for _ in 0..2 {
                let mut t = Till::open(dir.path()).unwrap();
                t.hears(e, price).unwrap();
            }
        }
        let mut t = Till::open(dir.path()).unwrap();
        t.hears(Event::Settled { next: 4 }, price).unwrap();
        // 40 units of proofs and 8 of what the committee checked, which was the network's own work.
        let unit = 800_000 / 48;
        let owed = [ann, ben, cat].map(|k| t.owes(&k));
        assert_eq!(owed, [12, 12, 16].map(|w| w * (price + unit)));
        assert!(owed.iter().sum::<u64>() - 40 * price <= 800_000);
        drop(t);
        assert_eq!([ann, ben, cat].map(|k| Till::open(dir.path()).unwrap().owes(&k)), owed);
    }

    /// Who made the proofs of a span is known after a restart, and they are paid for it once and in full, whenever the machine stops.
    #[test]
    fn a_span_is_paid_for_once_whenever_the_machine_stops() {
        let dir = tempfile::tempdir().unwrap();
        let (ann, ben, price) = ([0xA7; 32], [0xB7; 32], 7);
        let mut t = Till::open(dir.path()).unwrap();
        let all = (3..=9).map(Task::Child).chain(prover_market::folds(3, 9)).chain([Task::Root { first: 3, last: 9 }]);
        for (i, task) in all.enumerate() {
            t.hears(Event::Proved { by: Some(if i % 3 == 0 { ann } else { ben }), task }, price).unwrap();
            assert_eq!([ann, ben].map(|k| t.owes(&k)), [0, 0], "nothing is settled");
        }
        drop(t);
        let mut t = Till::open(dir.path()).unwrap();
        t.hears(Event::Settled { next: 10 }, price).unwrap();
        let owed = [ann, ben].map(|k| t.owes(&k));
        assert_eq!(owed.iter().sum::<u64>(), price * prover_market::pool(7));
        // The record is there and one of the accounts is not.
        t.journal.lock().unwrap().has(ben, Account::default()).unwrap();
        drop(t);
        let mut t = Till::open(dir.path()).unwrap();
        assert_eq!([ann, ben].map(|k| t.owes(&k)), owed);
        t.hears(Event::Settled { next: 10 }, price).unwrap();
        t.hears(Event::Settled { next: 11 }, price).unwrap();
        assert_eq!([ann, ben].map(|k| t.owes(&k)), owed);
    }
}
