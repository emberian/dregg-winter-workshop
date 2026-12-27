// SPDX-License-Identifier: AGPL-3.0-or-later
use std::path::Path;

use std::sync::{Arc, Mutex};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, SyncSender};
use std::time::{Duration, Instant};

use panzk_zkvm::solana_squared::evidence::Address;

pub use crate::prover_journal::Standing;
use crate::prover_journal::{Account, Journal, Sent, SENT, AT_ONCE, disk};
use crate::l1::{Fate, L1Rpc, Unlanded, VaultClient};
use crate::prove::Asker;
use crate::prover_market::Event;

/// How often it looks whether somebody is to be paid.
const EVERY: Duration = Duration::from_secs(30);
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

impl Till {
    /// With what is on the disk in `dir`.
    pub fn open(dir: &Path) -> Result<Self, String> {
        let (journal, sent) = Journal::open(dir)?;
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
            let due = self.journal.lock().expect("prover journal").due(self.after, self.most);
            if due.is_empty() {
                return Ok(0);
            }
            self.looked = Some(Instant::now());
            let sent = due.sign(l1)?;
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
                    journal.mark_paid(who, paid)?;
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

pub(crate) fn open_payments(cfg: &crate::config::RoleConfig, manifest: &crate::config::NetworkManifest) -> Result<crate::net::Payments, String> {
    use crate::l1::SolanaRpcL1Client;
    let role = cfg.role;
    let till = crate::till::Till::open(&cfg.wal_dir.join("provers"))?;
    let (mut writer, wake) = till.recorder(cfg.prover_lamports);
    let standing = till.standing();
    writer.roots = manifest.custody.is_none() && manifest.execution.takes_roots();
    let (payer, m) = (cfg.payer_key_file.clone(), manifest.clone());
    let pay = Box::new(move || {
        let mut client: Option<SolanaRpcL1Client> = None;
        till.payments(&wake, role.as_str(), |till| match &client {
            Some(l1) => {
                if let Err(e) = till.resolve(|first| l1.settlement_end(first)) {
                    eprintln!("[{}] waiting for settlement history: {e}", role.as_str());
                }
                till.pay(l1)
            }
            None => SolanaRpcL1Client::from_manifest(&m, payer.as_deref(), None).map(|l1| {
                client = Some(l1);
                0
            }),
        });
    });
    Ok(crate::net::Payments {
        record: Box::new(move |event, prover| writer.record(event, prover)),
        report: Box::new(move || standing.to_json()),
        pay,
    })
}
