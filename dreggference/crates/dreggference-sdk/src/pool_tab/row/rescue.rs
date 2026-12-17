//! One dedicated rescue purse above the payer's floor. The trusted controller
//! checks the live stage, payer and terminal evidence. Only a confirmed terminal
//! can release funds. An unknown funding outcome keeps both holds.
//!
//! Like the Lair obligation book, select each successor through the same
//! rollback-protected AnchorPortal directory. A pin is a lower bound on replay.
//! Copies cannot order competing users. No keys or funds are stored here.

use super::market::{Attempt, RiskAccount};
use dreggference_wire::receipt::sha256;
use panzk_zkvm::anchor_powercall::{AnchorPortalHost, Publication, PublicationError};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

type Id = [u8; 32];
type Result<T> = std::result::Result<T, String>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ticket {
    pub job: Id,
    pub commitment: Id,
    pub amount: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Turn {
    Reserve(Ticket),
    Pair(Ticket, Ticket, u64),
    Release(Ticket, Id, u64),
}

struct State {
    free: u64,
    live: BTreeMap<Id, Ticket>,
    paired: BTreeMap<Id, Turn>,
    closed: BTreeMap<Id, Turn>,
    receipts: BTreeSet<Id>,
}

impl State {
    fn charge(&mut self, amount: u64) -> Result<()> {
        let mut risk = RiskAccount::new(self.free);
        let terms = Attempt {
            fee: amount,
            on_success: 0,
            on_failure: 0,
            margin: 0,
        };
        if amount == 0 || !risk.issue(0, terms, 0) {
            return Err("insufficient capacity or empty reservation".into());
        }
        self.free -= amount;
        Ok(())
    }

    fn apply(&mut self, turn: Turn) -> Result<bool> {
        match turn {
            Turn::Reserve(a) => {
                if self.live.get(&a.job) == Some(&a) {
                    return Ok(false);
                }
                if self.live.contains_key(&a.job) || self.closed.contains_key(&a.job) {
                    return Err("conflicting or closed reservation".into());
                }
                self.charge(a.amount)?;
                self.live.insert(a.job, a);
            }
            Turn::Pair(a, b, prior) => {
                if self.paired.get(&a.job) == Some(&turn)
                    && self.live.get(&a.job) == Some(&a)
                    && self.live.get(&b.job) == Some(&b)
                {
                    return Ok(false);
                }
                if a.job == b.job
                    || a.amount == 0
                    || a.amount > prior
                    || self.paired.contains_key(&a.job)
                    || self.live.get(&a.job) != Some(&Ticket { amount: prior, ..a })
                    || self.live.contains_key(&b.job)
                    || self.closed.contains_key(&b.job)
                {
                    return Err("changed original hold or conflicting pair".into());
                }
                // No intermediate credit is published. The caller must have
                // verified the lower bound before authorizing either payment.
                self.free += prior - a.amount;
                self.charge(b.amount)?;
                self.live.insert(a.job, a);
                self.live.insert(b.job, b);
                self.paired.insert(a.job, turn);
                self.paired.insert(b.job, turn);
            }
            Turn::Release(a, receipt, retired) => {
                if self.closed.get(&a.job) == Some(&turn) {
                    return Ok(false);
                }
                if self.live.get(&a.job) != Some(&a)
                    || retired > a.amount
                    || !self.receipts.insert(receipt)
                {
                    return Err("invalid or conflicting release".into());
                }
                self.free += a.amount - retired;
                self.live.remove(&a.job);
                self.closed.insert(a.job, turn);
            }
        }
        Ok(true)
    }
}

// One immutable portal word per field, staged by content before the single
// predecessor decision. Partial staging has no effect on the live purse.
impl Turn {
    fn words(self) -> Vec<Id> {
        let mut header = [0; 32];
        let a = match self {
            Self::Reserve(a) => {
                header[0] = 1;
                a
            }
            Self::Pair(a, b, prior) => {
                header[0] = 2;
                header[9..17].copy_from_slice(&b.amount.to_le_bytes());
                header[17..25].copy_from_slice(&prior.to_le_bytes());
                a
            }
            Self::Release(a, _, retired) => {
                header[0] = 3;
                header[9..17].copy_from_slice(&retired.to_le_bytes());
                a
            }
        };
        header[1..9].copy_from_slice(&a.amount.to_le_bytes());
        let mut out = vec![header, a.job, a.commitment];
        match self {
            Self::Pair(_, b, _) => out.extend([b.job, b.commitment]),
            Self::Release(_, receipt, _) => out.push(receipt),
            Self::Reserve(_) => {}
        }
        out
    }

    fn read(word: impl Fn(u8) -> Result<Id>) -> Result<Self> {
        let h = word(0)?;
        let amount = |start| u64::from_le_bytes(h[start..start + 8].try_into().unwrap());
        let a = Ticket {
            job: word(1)?,
            commitment: word(2)?,
            amount: amount(1),
        };
        let turn = match h[0] {
            1 => Self::Reserve(a),
            2 => Self::Pair(
                a,
                Ticket {
                    job: word(3)?,
                    commitment: word(4)?,
                    amount: amount(9),
                },
                amount(17),
            ),
            3 => Self::Release(a, word(3)?, amount(9)),
            _ => return Err("unknown rescue turn".into()),
        };
        if turn.words()[0] != h {
            return Err("noncanonical rescue turn".into());
        }
        Ok(turn)
    }

    fn successor(self, head: Id) -> Id {
        sha256(&[b"row/rescue/turn/v1", &head, self.words().as_flattened()])
    }
}

fn part(event: Id, index: u8) -> Id {
    sha256(&[b"row/rescue/word/v1", &event, &[index]])
}

pub struct Book {
    dir: PathBuf,
    portal: AnchorPortalHost,
    genesis: Id,
    prior: Id,
    capacity: u64,
}

impl Book {
    fn new(dir: &Path, scope: Id, capacity: u64) -> Result<Self> {
        let portal = AnchorPortalHost::new(sha256(&[b"row/rescue/v1"]), 1, 6, false)
            .map_err(|e| format!("{e:?}"))?;
        let genesis = sha256(&[b"row/rescue/genesis/v1", &scope, &capacity.to_le_bytes()]);
        let dir = dir.canonicalize().map_err(|e| e.to_string())?;
        Ok(Self {
            dir,
            portal,
            genesis,
            prior: genesis,
            capacity,
        })
    }

    pub fn create(dir: &Path, scope: Id, capacity: u64) -> Result<Self> {
        std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
        let book = Self::new(dir, scope, capacity)?;
        if let Some(parent) = book.dir.parent() {
            std::fs::File::open(parent)
                .and_then(|d| d.sync_all())
                .map_err(|e| e.to_string())?;
        }
        if book
            .portal
            .publish_successor(dir, [0; 32], book.genesis)
            .map_err(|e| e.to_string())?
            != Publication::Published
        {
            return Err("rescue purse already enrolled".into());
        }
        Ok(book)
    }

    pub fn open(dir: &Path, scope: Id, capacity: u64) -> Result<Self> {
        let mut book = Self::new(dir, scope, capacity)?;
        book.prior = book.tip()?;
        Ok(book)
    }

    pub fn open_at(dir: &Path, scope: Id, capacity: u64, prior: Id) -> Result<Self> {
        let mut book = Self::new(dir, scope, capacity)?;
        book.prior = prior;
        book.prior = book.tip()?;
        Ok(book)
    }

    fn replay(&self) -> Result<(State, Id)> {
        let get = |key| {
            self.portal
                .published_successor(&self.dir, key)
                .map_err(|e| e.to_string())
        };
        if get([0; 32])? != Some(self.genesis) {
            return Err("missing or mismatched rescue enrollment".into());
        }
        let mut state = State {
            free: self.capacity,
            live: BTreeMap::new(),
            paired: BTreeMap::new(),
            closed: BTreeMap::new(),
            receipts: BTreeSet::new(),
        };
        let mut head = self.genesis;
        let mut seen = head == self.prior;
        while let Some(next) = get(head)? {
            let turn =
                Turn::read(|index| get(part(next, index))?.ok_or("missing rescue word".into()))?;
            if turn.successor(head) != next || !state.apply(turn)? {
                return Err("invalid rescue history".into());
            }
            head = next;
            seen |= head == self.prior;
        }
        if !seen {
            return Err("missing trusted rescue prefix".into());
        }
        Ok((state, head))
    }

    fn stage(&self, turn: Turn, head: Id) -> Result<Id> {
        let next = turn.successor(head);
        for (i, word) in turn.words().into_iter().enumerate() {
            self.portal
                .publish_successor(&self.dir, part(next, i as u8), word)
                .map_err(|e| e.to_string())?;
        }
        Ok(next)
    }

    fn commit(&self, turn: Turn) -> Result<bool> {
        loop {
            let (mut state, head) = self.replay()?;
            if !state.apply(turn)? {
                return Ok(false);
            }
            let next = self.stage(turn, head)?;
            match self.portal.publish_successor(&self.dir, head, next) {
                Ok(result) => return Ok(result == Publication::Published),
                Err(PublicationError::Conflict { .. }) => continue,
                Err(e) => return Err(e.to_string()),
            }
        }
    }

    pub fn reserve(&self, ticket: Ticket) -> Result<bool> {
        self.commit(Turn::Reserve(ticket))
    }

    pub fn bind_pair(&self, first: Ticket, second: Ticket, previous: u64) -> Result<bool> {
        self.commit(Turn::Pair(first, second, previous))
    }

    pub fn check_pair(&self, first: Ticket, second: Ticket, previous: u64) -> Result<()> {
        match self
            .replay()?
            .0
            .apply(Turn::Pair(first, second, previous))?
        {
            false => Ok(()),
            true => Err("pair not committed".into()),
        }
    }

    pub fn release(&self, ticket: Ticket, receipt: Id, retired: u64) -> Result<bool> {
        self.commit(Turn::Release(ticket, receipt, retired))
    }

    pub fn held(&self, job: Id) -> Result<Option<Ticket>> {
        Ok(self.replay()?.0.live.get(&job).copied())
    }

    pub fn available(&self) -> Result<u64> {
        Ok(self.replay()?.0.free)
    }

    pub fn tip(&self) -> Result<Id> {
        Ok(self.replay()?.1)
    }
}

#[cfg(test)]
mod tests;
