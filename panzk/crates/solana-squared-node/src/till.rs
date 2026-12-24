// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the operator owes provers outside the network, and pays them on Solana.
//!
//! A prover's key is an address on Solana, and that is where it is paid: no account of the ledger, and nobody to ask. Its pay is by the work of the proof ([`worth`]), at one price that the operator sets
//! ([`crate::config::RoleConfig::prover_lamports`]). A proof earns when it is accepted, whatever becomes of its batch, and once: of two provers with one job the first to bring it.
//!
//! What is owed is on the disk before the prover is answered for another job, and is paid from [`LEAST`] on, which opens an address that has nothing yet. A payment is a transaction that is written down
//! before it is sent, and that same transaction is sent again until a block has it or none can: so whatever stops this process, nobody is paid twice, and nobody's pay is forgotten.

use std::collections::BTreeMap;
use std::path::Path;
use std::sync::mpsc::{Receiver, RecvTimeoutError};
use std::time::{Duration, Instant};

use solana_transaction::versioned::VersionedTransaction;

use panzk_zkvm::solana_squared::evidence::Address;

use crate::core::Task;
use crate::durable::Records;
use crate::l1::{Fate, L1Rpc, Unlanded, VaultClient, decode_transaction, encode_transaction, landed_before};

/// Nobody is paid less at once. Solana opens an address with 890,880 lamports or more.
const LEAST: u64 = 1_000_000;
/// Provers paid by one transaction.
const AT_ONCE: usize = 16;
/// How often it looks whether somebody is to be paid.
const EVERY: Duration = Duration::from_secs(30);
/// The record of a payment that is on its way.
const SENT: &str = "sent";

/// The work of a proof, by that of the one by which a full batch settles alone: as long as each took on one machine.
pub fn worth(t: &Task) -> u64 {
    match t {
        Task::Alone(_) => 1,
        Task::Committee(_) | Task::Child(_) => 2,
        Task::Fold { .. } => 8,
        Task::Root { .. } => 16,
    }
}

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
        let mut b = (self.of.len() as u32).to_le_bytes().to_vec();
        self.of.iter().for_each(|(k, n)| b.extend([&k[..], &n.to_le_bytes()].concat()));
        b.extend(encode_transaction(&self.tx)?);
        Ok(b)
    }

    fn from_bytes(b: &[u8]) -> Option<Self> {
        let (n, b) = b.split_first_chunk::<4>()?;
        let (of, tx) = b.split_at_checked(40 * u32::from_le_bytes(*n) as usize)?;
        let of = of.as_chunks::<40>().0.iter().map(|x| (x[..32].try_into().expect("32 bytes"), u64::from_le_bytes(x[32..].try_into().expect("8 bytes")))).collect();
        Some(Sent { of, tx: decode_transaction(tx).ok()? })
    }
}

/// See the module's documentation.
pub struct Till {
    records: Records,
    of: BTreeMap<Address, Account>,
    sent: Option<Sent>,
    looked: Option<Instant>,
}

fn disk(e: std::io::Error) -> String {
    format!("what provers have earned: {e}")
}

impl Till {
    /// With what is on the disk in `dir`.
    pub fn open(dir: &Path) -> Result<Self, String> {
        let records = Records::open(dir).map_err(disk)?;
        let (mut of, mut sent) = (BTreeMap::new(), None);
        for name in records.names().map_err(disk)? {
            let b = records.get(&name).map_err(disk)?.ok_or("a record that is gone")?;
            if name == SENT {
                sent = Some(Sent::from_bytes(&b).ok_or("a payment on this node's disk that does not read")?);
                continue;
            }
            let read = || {
                let ([earned, paid], []) = b.as_chunks::<8>() else { return None };
                Some((<Address>::try_from(hex::decode(&name).ok()?).ok()?, Account { earned: u64::from_le_bytes(*earned), paid: u64::from_le_bytes(*paid) }))
            };
            let (who, a) = read().ok_or_else(|| format!("{name}: not what a prover has earned"))?;
            of.insert(who, a);
        }
        Ok(Till { records, of, sent, looked: None })
    }

    fn has(&mut self, who: Address, a: Account) -> Result<(), String> {
        self.records.put(&hex::encode(who), &[a.earned.to_le_bytes(), a.paid.to_le_bytes()].concat()).map_err(disk)?;
        self.of.insert(who, a);
        Ok(())
    }

    fn account(&self, who: &Address) -> Account {
        self.of.get(who).copied().unwrap_or_default()
    }

    /// `who` has earned `lamports` more.
    pub fn earns(&mut self, who: Address, lamports: u64) -> Result<(), String> {
        let a = self.account(&who);
        self.has(who, Account { earned: a.earned.saturating_add(lamports), ..a })
    }

    /// What is owed to `who`, a payment on its way included.
    pub fn owes(&self, who: &Address) -> u64 {
        self.account(who).owed()
    }

    /// Write down what comes of `earned`, and see to the payments, until nobody can earn any more or the disk does not take it. `pay` is [`Self::pay`] with a client of L1. It is asked after each proof too: on
    /// a network where one follows another there is no quiet moment to wait for.
    pub fn run(mut self, earned: &Receiver<(Address, u64)>, name: &str, mut pay: impl FnMut(&mut Self) -> Result<u64, String>) {
        loop {
            match earned.recv_timeout(Duration::from_secs(5)) {
                Ok((who, lamports)) => {
                    // A disk that does not take what somebody has earned ends the node, as it does with the log.
                    if let Err(e) = self.earns(who, lamports) {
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
        if self.sent.is_none() && (self.looked.is_some_and(|t| t.elapsed() < EVERY) || !self.of.values().any(|a| a.owed() >= LEAST)) {
            return Ok(0);
        }
        self.looked = Some(Instant::now());
        if self.sent.is_none() {
            let due: Vec<(Address, Account)> = self.of.iter().filter(|x| x.1.owed() >= LEAST).take(AT_ONCE).map(|(k, a)| (*k, *a)).collect();
            let tx = l1.payment(&due.iter().map(|(k, a)| (*k, a.owed())).collect::<Vec<_>>())?;
            let sent = Sent { tx, of: due.into_iter().map(|(k, a)| (k, a.earned)).collect() };
            self.records.put(SENT, &sent.to_bytes()?).map_err(disk)?;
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
                    let a = self.account(&who);
                    now += paid.saturating_sub(a.paid);
                    self.has(who, Account { paid, ..a })?;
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
        self.records.remove(SENT).map_err(disk)?;
        self.sent = None;
        Ok(())
    }
}

#[cfg(all(test, feature = "litesvm-backend"))]
mod tests {
    use super::*;
    use crate::l1::L1Adapter as _;
    use crate::l1::tests::{net, opened};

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
                (0..200).take_while(|_| {
                    tell.send(([0xC7; 32], LEAST)).unwrap();
                    std::thread::sleep(Duration::from_millis(50));
                    !paid.load(std::sync::atomic::Ordering::Relaxed)
                }).count()
            });
            Till::open(dir.path()).unwrap().run(&earned, "test", |t| t.pay(&l).inspect(|n| if *n > 0 { paid.store(true, std::sync::atomic::Ordering::Relaxed) }));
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
        t.earns(ann, LEAST - 1).unwrap();
        assert_eq!((t.pay(&l).unwrap(), has(&ann)), (0, 0), "it is less than anybody is paid at once");
        t.earns(ann, 1).unwrap();
        t.earns(ben, 3 * LEAST).unwrap();
        assert_eq!(t.pay(&l).unwrap(), 4 * LEAST);
        assert_eq!((has(&ann), has(&ben), t.owes(&ann), t.owes(&ben)), (LEAST, 3 * LEAST, 0, 0));

        // The payment is written down, and then the machine stops: before it is sent, and after.
        for sent in [false, true] {
            let before = has(&ann);
            t.earns(ann, 2 * LEAST).unwrap();
            let a = t.account(&ann);
            let p = Sent { tx: l.payment(&[(ann, a.owed())]).unwrap(), of: vec![(ann, a.earned)] };
            t.records.put(SENT, &p.to_bytes().unwrap()).unwrap();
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
}
