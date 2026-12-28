// SPDX-License-Identifier: AGPL-3.0-or-later
//! Durable prover attribution and pending transfers. A transfer is selected
//! under the journal lock, then signed and sent after the lock is dropped.
use std::collections::BTreeMap;
use std::ops::Bound;
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use solana_transaction::versioned::VersionedTransaction;
use panzk_zkvm::solana_squared::evidence::Address;
use crate::durable::{Frames, Log, Records};
use crate::l1::{L1Rpc, VaultClient, decode_transaction, encode_transaction};
use crate::prover_market::{Attribution, Event};

/// Nobody is paid less at once. Solana opens an address with 890,880 lamports or more.
pub const LEAST: u64 = 1_000_000;
/// Provers paid by one transaction, at most.
pub const AT_ONCE: usize = 16;
/// The record of a payment that is on its way.
pub const SENT: &str = "sent";
/// The log of who made the proofs of batches that are not settled, and of what each settlement made of the accounts. The record of this name says that there is such a
/// log ([`LOGGED`]).
pub const MADE: &str = "made";
/// The original journal and the first reader that can replay missing
/// scripts and concurrent choices. An older binary checks this marker
/// before opening the log. Keep the old marker until such a frame is due.
pub const LOGGED: &[u8] = &[0, 0, 0, 0, 6];
pub const WITH_RECOVERY: &[u8] = &[0, 0, 0, 0, 7];
pub const FRAMES: Frames = Frames { magic: *b"SSQM", domain: b"solana-squared.provers.made/v1" };
/// The frames that the log may have beyond twice the proofs that wait, before it is written anew.
pub const SPARE: u64 = 1024;

/// What a prover has earned since the beginning, and how much of that it was paid.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Account {
    pub earned: u64,
    pub paid: u64,
}

impl Account {
    pub fn owed(&self) -> u64 {
        self.earned.saturating_sub(self.paid)
    }
}

/// A payment that may have landed: to whom, and how much each has been paid by all payments when this one has.
pub struct Sent {
    pub of: Vec<(Address, u64)>,
    pub tx: VersionedTransaction,
}

impl Sent {
    pub fn to_bytes(&self) -> Result<Vec<u8>, String> {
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
pub struct Journal {
    pub records: Records,
    pub log: Log,
    of: BTreeMap<Address, Account>,
    pub made: Attribution,
    pub failed: bool,
    recovery_reader: bool,
    pub standing: Arc<Standing>,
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
    if matches!(e, Event::Settled { .. } | Event::Recovered { .. }) {
        write_accounts(&mut b, earned);
    }
    b
}

pub fn read_frame(mut b: &[u8]) -> Option<(Event<Option<Address>>, Vec<(Address, u64)>)> {
    let e = Event::take(&mut b)?;
    if !matches!(e, Event::Settled { .. } | Event::Recovered { .. }) {
        return b.is_empty().then_some((e, vec![]));
    }
    let (n, earned) = b.split_first_chunk::<4>()?;
    (earned.len() as u64 == 40 * u64::from(u32::from_le_bytes(*n))).then(|| (e, accounts(earned)))
}

fn accounts(b: &[u8]) -> Vec<(Address, u64)> {
    b.as_chunks::<40>().0.iter().map(|x| (x[..32].try_into().expect("32 bytes"), u64::from_le_bytes(x[32..].try_into().expect("8 bytes")))).collect()
}

pub const UNREAD: &str = "what provers made, on this node's disk, does not read";

pub fn disk(e: std::io::Error) -> String {
    format!("what provers have earned: {e}")
}

impl Journal {
    /// With what is on the disk in `dir`.
    pub fn open(dir: &Path) -> Result<(Self, Option<Sent>), String> {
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
        // Before the log is opened, which makes one or cuts off what a stop left of it.
        let recovery_reader = made.as_deref() == Some(WITH_RECOVERY);
        if !recovery_reader && made.as_deref().is_some_and(|b| b != LOGGED) {
            return Err(UNREAD.into());
        }
        let (log, frames) = records.log(MADE, &FRAMES).map_err(disk)?;
        let mut journal = Journal { records, log, of, made: Attribution::default(), failed: false, recovery_reader, standing: Arc::default() };
        for f in &frames {
            let (e, earned) = read_frame(f).ok_or(UNREAD)?;
            // Whatever was written was news when it was.
            if recovery_reader {
                journal.made.apply(e)
            } else {
                journal.made.replay_v6(e)
            }.ok_or(UNREAD)?;
            // A stop may have come between that frame and the accounts.
            journal.credit(&earned)?;
        }
        if made.is_none() {
            journal.records.put(MADE, LOGGED).map_err(disk)?;
        }
        journal.stands();
        Ok((journal, sent))
    }


    pub fn mark_paid(&mut self, who: Address, paid: u64) -> Result<(), String> {
        let a = self.account(&who);
        self.store(who, Account { paid, ..a })
    }

    #[cfg(feature = "node-tests")]
    pub fn has(&mut self, who: Address, a: Account) -> Result<(), String> {
        self.store(who, a)
    }

    fn store(&mut self, who: Address, a: Account) -> Result<(), String> {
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

    pub fn account(&self, who: &Address) -> Account {
        self.of.get(who).copied().unwrap_or_default()
    }

    /// Each has earned so much since the beginning. Written twice it says the same.
    fn credit(&mut self, earned: &[(Address, u64)]) -> Result<(), String> {
        for (who, n) in earned {
            let a = self.account(who);
            if a.earned < *n {
                self.store(*who, Account { earned: *n, ..a })?;
            }
        }
        Ok(())
    }

    pub fn hears(&mut self, e: Event<Option<Address>>, price: u64) -> Result<(), String> {
        if self.failed {
            return Err("prover journal must be reopened after a failed write".into());
        }
        if let Event::Settled { next } = e {
            self.made.settlement_budget(next)?;
        }
        if let Event::Recovered { seq } = e {
            self.made.recovery_budget(seq)?;
        }
        let upgrade = (!self.recovery_reader && self.made.needs_recovery_reader(e)).then(|| self.made.clone());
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
        if let Some(previous) = upgrade {
            // The old journal could replace a longer choice with a shorter
            // one. Rewriting its outstanding state under the old marker
            // gives both readers the same starting point after any stop.
            self.log.rewrite(previous.changes().map(|e| frame(&e, &[]))).map_err(disk)?;
            self.records.put(MADE, WITH_RECOVERY).map_err(disk)?;
            self.recovery_reader = true;
        }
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
    pub fn anew(&mut self) -> Result<(), String> {
        self.log.rewrite(self.made.changes().map(|e| frame(&e, &[]))).map_err(disk)
    }
}

/// A single pending payment selected by the journal, before any RPC.
pub struct Pending(Vec<(Address, Account)>);

impl Journal {
    pub fn due(&self, after: Option<Address>, most: usize) -> Pending {
        let later = self.of.range((after.map_or(Bound::Unbounded, Bound::Excluded), Bound::Unbounded));
        let before = after.iter().flat_map(|a| self.of.range(..=*a));
        Pending(later.chain(before).filter(|x| x.1.owed() >= LEAST).take(most).map(|(k, a)| (*k, *a)).collect())
    }
}

impl Pending {
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn sign<R: L1Rpc>(self, l1: &VaultClient<R>) -> Result<Sent, String> {
        let due = self.0;
        let tx = l1.payment(&due.iter().map(|(k, a)| (*k, a.owed())).collect::<Vec<_>>())?;
        let sent = Sent { tx, of: due.into_iter().map(|(k, a)| (k, a.earned)).collect() };
        Ok(sent)
    }
}
