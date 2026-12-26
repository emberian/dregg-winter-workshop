// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the operator owes provers outside the network, and pays them on Solana.
//!
//! A prover's key is an address on Solana, and that is where it is paid: no account of the ledger, and nobody to ask. Its pay is by the work of the proof ([`crate::prover_market::worth`]), at one price that the operator
//! sets ([`crate::config::RoleConfig::prover_lamports`]).
//!
//! **A proof earns when L1 has settled its batches by it**, and once: of two provers with one job the first to bring it. So what a settlement costs the operator is known from how many batches it has, before anybody
//! proves ([`crate::prover_market::pool`]), and is shared out to the last lamport among those who made its proofs, whoever they are and however many. Who made what is on the disk until then: neither a restart nor a settlement
//! that lands while this process is away loses it.
//!
//! What is owed is paid from [`LEAST`] on, which opens an address that has nothing yet. A payment is a transaction that is written down
//! before it is sent, and that same transaction is sent again until a block has it or none can: so whatever stops this process, nobody is paid twice, and nobody's pay is forgotten.

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::{Arc, Mutex};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, SyncSender};
use std::time::{Duration, Instant};

use solana_transaction::versioned::VersionedTransaction;

use panzk_zkvm::solana_squared::evidence::Address;

use crate::durable::Records;
use crate::l1::{Fate, L1Rpc, Unlanded, VaultClient, decode_transaction, encode_transaction, landed_before};
use crate::prove::Asker;
use crate::prover_market::{Attribution, Event};

/// Nobody is paid less at once. Solana opens an address with 890,880 lamports or more.
const LEAST: u64 = 1_000_000;
/// Provers paid by one transaction.
const AT_ONCE: usize = 16;
/// How often it looks whether somebody is to be paid.
const EVERY: Duration = Duration::from_secs(30);
/// The record of a payment that is on its way.
const SENT: &str = "sent";
/// The record of who made the proofs of batches that are not settled, and of what the last settlement made of the accounts.
const MADE: &str = "made";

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
}

/// Shared only while reading or committing local state. Payment RPCs never
/// hold this lock, so a slow submission cannot delay the next proof.
struct Journal {
    records: Records,
    of: BTreeMap<Address, Account>,
    made: Attribution,
    failed: bool,
}

/// The sequencer writes through this handle before replying to the prover.
pub(crate) struct Recorder {
    journal: Arc<Mutex<Journal>>,
    price: u64,
    wake: SyncSender<()>,
}

impl Recorder {
    pub(crate) fn record(&self, e: Event<u32>, prover: Option<Asker>) -> Result<(), String> {
        let e = e.map(|by| prover.filter(|p| p.id == by).map(|p| p.key));
        self.journal.lock().expect("prover journal").hears(e, self.price)?;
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

/// [`MADE`], with what each has earned since the beginning whom the last settlement paid.
fn made_bytes(made: &Attribution, earned: &[(Address, u64)]) -> Vec<u8> {
    let mut b = Vec::with_capacity(4 + 40 * earned.len() + made.encoded_len());
    write_accounts(&mut b, earned);
    made.write_bytes(&mut b);
    b
}

fn read_made(b: &[u8]) -> Option<(Attribution, Vec<(Address, u64)>)> {
    let (n, b) = b.split_first_chunk::<4>()?;
    let (earned, made) = b.split_at_checked(40 * u32::from_le_bytes(*n) as usize)?;
    Some((Attribution::from_bytes(made)?, accounts(earned)))
}

fn accounts(b: &[u8]) -> Vec<(Address, u64)> {
    b.as_chunks::<40>().0.iter().map(|x| (x[..32].try_into().expect("32 bytes"), u64::from_le_bytes(x[32..].try_into().expect("8 bytes")))).collect()
}

fn disk(e: std::io::Error) -> String {
    format!("what provers have earned: {e}")
}

impl Till {
    /// With what is on the disk in `dir`.
    pub fn open(dir: &Path) -> Result<Self, String> {
        let records = Records::open(dir).map_err(disk)?;
        let (mut of, mut sent, mut made) = (BTreeMap::new(), None, None);
        for name in records.names().map_err(disk)? {
            let b = records.get(&name).map_err(disk)?.ok_or("a record that is gone")?;
            if name == SENT {
                sent = Some(Sent::from_bytes(&b).ok_or("a payment on this node's disk that does not read")?);
                continue;
            }
            if name == MADE {
                made = Some(read_made(&b).ok_or("what provers made, on this node's disk, does not read")?);
                continue;
            }
            let read = || {
                let ([earned, paid], []) = b.as_chunks::<8>() else { return None };
                Some((<Address>::try_from(hex::decode(&name).ok()?).ok()?, Account { earned: u64::from_le_bytes(*earned), paid: u64::from_le_bytes(*paid) }))
            };
            let (who, a) = read().ok_or_else(|| format!("{name}: not what a prover has earned"))?;
            of.insert(who, a);
        }
        let (made, earned) = made.unwrap_or_default();
        let mut journal = Journal { records, of, made, failed: false };
        // A stop may have come between that record and the accounts.
        journal.credit(&earned)?;
        Ok(Till { journal: Arc::new(Mutex::new(journal)), sent, looked: None })
    }

    pub(crate) fn recorder(&self, price: u64) -> (Recorder, Receiver<()>) {
        let (wake, events) = mpsc::sync_channel(1);
        (Recorder { journal: self.journal.clone(), price, wake }, events)
    }
}

impl Journal {
    fn has(&mut self, who: Address, a: Account) -> Result<(), String> {
        self.records.put(&hex::encode(who), &[a.earned.to_le_bytes(), a.paid.to_le_bytes()].concat()).map_err(disk)?;
        self.of.insert(who, a);
        Ok(())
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
        let Some(due) = self.made.apply(e) else { return Ok(()) };
        // A failed publication can leave either snapshot on disk. Never
        // acknowledge a retry from memory until recovery has resolved it.
        self.failed = true;
        let mut earned = Vec::with_capacity(due.len());
        for (who, work) in due {
            let amount = work.checked_mul(price).and_then(|n| self.account(&who).earned.checked_add(n))
                .ok_or("prover earnings exceed the account limit")?;
            earned.push((who, amount));
        }
        // Records::put writes the entire file, syncs it, renames it and syncs
        // the directory. MADE includes the cumulative credits for recovery.
        self.records.put(MADE, &made_bytes(&self.made, &earned)).map_err(disk)?;
        self.credit(&earned)?;
        self.failed = false;
        Ok(())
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

    /// Pay whoever is due, if it is time to look: the lamports that are paid now. An error leaves everything owed.
    pub fn pay<R: L1Rpc>(&mut self, l1: &VaultClient<R>) -> Result<u64, String> {
        if self.sent.is_none() {
            if self.looked.is_some_and(|t| t.elapsed() < EVERY) {
                return Ok(0);
            }
            let due: Vec<(Address, Account)> = self.journal.lock().expect("prover journal").of.iter()
                .filter(|x| x.1.owed() >= LEAST).take(AT_ONCE).map(|(k, a)| (*k, *a)).collect();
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
        if matches!(&r, Err(Unlanded::Refused(e)) if landed_before(e)) {
            r = Ok(0);
        }
        if let Err(Unlanded::Unanswered(e)) = &r {
            // It may be from before a restart, and too old to be sent.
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
                Ok(now)
            }
            Err(e) => {
                self.over()?;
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
        // No worker is running. Read the published file through the framing
        // check, independently of the in-memory attribution.
        let bytes = t.journal.lock().unwrap().records.get(MADE).unwrap().unwrap();
        let (mut made, earned) = read_made(&bytes).unwrap();
        assert!(earned.is_empty());
        assert_eq!(made.settled(1), [(who.key, 1)]);
        writer.record(Event::Settled { next: 1 }, None).unwrap();
        drop((writer, t));
        assert_eq!(Till::open(dir.path()).unwrap().owes(&who.key), 17);
    }

    #[test]
    fn an_interrupted_write_never_acknowledges_a_retry_from_memory() {
        for step in crate::durable::Step::ALL {
            let dir = tempfile::tempdir().unwrap();
            let t = Till::open(dir.path()).unwrap();
            let (writer, _wake) = t.recorder(1);
            let who = Asker { id: crate::prove::OUTSIDE, key: [8; 32], body: [0; 32] };
            let event = |n| Event::Proved { task: Task::Alone(n), by: who.id };
            writer.record(event(0), Some(who)).unwrap();
            t.journal.lock().unwrap().records.stop_after(step);
            assert!(writer.record(event(1), Some(who)).is_err(), "{step:?}");
            assert!(writer.record(event(1), Some(who)).is_err(), "{step:?}");
            drop((writer, t));
            let t = Till::open(dir.path()).unwrap();
            let (writer, _wake) = t.recorder(1);
            writer.record(event(1), Some(who)).unwrap();
            writer.record(Event::Settled { next: 2 }, None).unwrap();
            assert_eq!(t.owes(&who.key), 2);
        }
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
