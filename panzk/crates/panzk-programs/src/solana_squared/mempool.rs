// SPDX-License-Identifier: AGPL-3.0-or-later
//! An instance as whoever reads Solana has it. Lean `SolanaSquaredBook/Mempool`: `Queue`, `take`, `settled_is_replay`.
//!
//! A vault that takes entries alone (`bridge_vault::V_ENTRIES`) is changed by what Solana holds and by nothing else. [`Queue`] reads the vault program's
//! instructions in Solana's order: what was posted, in the clear or sealed, and what the sealed ones became. [`Instance`] does with each resolved entry
//! the one thing there is to do. So two that read Solana have one ledger, whoever makes the batches and wherever they are cut, and either can prove the next one.
//!
//! What is read is Solana's history: a transaction's instructions with their accounts, those that a program invoked among them, of the transactions that succeeded.
//! The vault's account has the chain of the resolved entries, and [`Queue::chain`] is to be that.

use std::collections::BTreeMap;

use dsig_solana_wire::bridge_vault::{self as l1, deposit_link, message_salt, message_signers};
use dsig_solana_wire::keccak::HostKeccak256 as H;
use dsig_solana_wire::ledger_run::{CALL, Crossing, VALUE, ZERO, bytes, carried, wide as wide50};
use dsig_solana_wire::sealed::{self, Outcome};

use super::evidence::{Address, Marks, Proof, StepChain, World};
use super::sealed_queue::Shown;
use super::step::claims::{key_of, solana_transaction};
use super::step::{Batch, Ledger, StepError, l1_claims};
use crate::solana_slot::account_proof::AccountInfoSnapshot;

/// An instruction of the vault program that Solana ran.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ran {
    pub slot: u64,
    pub accounts: Vec<Address>,
    pub data: Vec<u8>,
}

/// An entry that is resolved.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub to: Address,
    pub lamports: u64,
    pub back: Address,
    /// `None`: lamports alone. A call without a message is one that never runs.
    pub call: Option<Option<Vec<u8>>>,
}

impl Entry {
    /// As the queue's chain and the batch's digests have it.
    pub fn crossing(&self) -> Crossing {
        let (kind, what) = match &self.call {
            None => (VALUE, ZERO),
            Some(m) => (CALL, m.as_ref().map_or(ZERO, |m| message_salt(m))),
        };
        Crossing { to: key_of(&self.to), n: self.lamports, kind, data: carried(&key_of(&self.back), &what) }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Waits {
    Clear(Entry),
    Sealed { entry: Entry, signers: Vec<Address>, shown: Shown },
}

/// A sealed entry that waits for its keys.
#[derive(Clone, Copy, Debug)]
pub struct Unopened<'a> {
    pub number: u64,
    /// The slot it was posted in.
    pub slot: u64,
    pub signers: &'a [Address],
    pub shown: &'a Shown,
}

/// The queue of a vault.
#[derive(Clone, Debug)]
pub struct Queue {
    vault: Address,
    /// Every entry's slot, and what is known of those not resolved.
    waits: Vec<(u64, Waits)>,
    pub resolved: Vec<Entry>,
    /// The digest of the resolved entries: the vault's `V_CHAIN`.
    pub chain: [u8; 32],
}

fn u64_at(b: &[u8], at: usize) -> Result<u64, String> {
    Ok(u64::from_le_bytes(b.get(at..at + 8).ok_or("an instruction cut short")?.try_into().expect("8 bytes")))
}

fn at32(b: &[u8], at: usize) -> Result<Address, String> {
    Ok(b.get(at..at + 32).ok_or("an instruction cut short")?.try_into().expect("32 bytes"))
}

impl Queue {
    pub fn new(vault: Address) -> Self {
        Queue { vault, waits: Vec::new(), resolved: Vec::new(), chain: [0; 32] }
    }

    fn link(&mut self, e: Entry) {
        let x = e.crossing();
        self.chain = deposit_link(&H, &self.chain, self.resolved.len() as u64, x.n, &wide50(&x.to), x.kind, &bytes(&x.data));
        self.resolved.push(e);
    }

    /// How many entries were posted.
    pub fn posted(&self) -> u64 {
        (self.resolved.len() + self.waits.len()) as u64
    }

    /// Take in the next instruction of Solana's history. One of another vault, or that posts and resolves nothing, changes nothing.
    pub fn read(&mut self, r: &Ran) -> Result<(), String> {
        let Some((&op, d)) = r.data.split_first() else { return Ok(()) };
        let vault = if op == sealed::RESOLVE { 0 } else { 1 };
        if r.accounts.get(vault) != Some(&self.vault) {
            return Ok(());
        }
        let post = match op {
            l1::DEPOSIT => {
                let to = at32(d, 8)?;
                Waits::Clear(Entry { to, lamports: u64_at(d, 0)?, back: at32(d, 58).unwrap_or(to), call: None })
            }
            l1::POST => {
                let m = d.get(40..).ok_or("an instruction cut short")?;
                let to = message_signers(m).ok_or("a message of no known form")?[0];
                Waits::Clear(Entry { to, lamports: u64_at(d, 0)?, back: at32(d, 8)?, call: Some(Some(m.to_vec())) })
            }
            sealed::SEAL => {
                let signers = r.accounts.get(4..).filter(|s| !s.is_empty()).ok_or("an entry nobody signs")?.to_vec();
                let shown = Shown {
                    vault: self.vault,
                    signers: sealed::signers_digest(&H, signers.as_flattened()),
                    commitment: at32(d, 40)?,
                    envelope: d[72..].to_vec(),
                };
                let entry = Entry { to: signers[0], lamports: u64_at(d, 0)?, back: at32(d, 8)?, call: Some(None) };
                Waits::Sealed { entry, signers, shown }
            }
            sealed::RESOLVE => return self.resolve(d),
            _ => return Ok(()),
        };
        match post {
            Waits::Clear(e) if self.waits.is_empty() => self.link(e),
            w => self.waits.push((r.slot, w)),
        }
        Ok(())
    }

    fn resolve(&mut self, d: &[u8]) -> Result<(), String> {
        let n = *d.get(1).ok_or("an instruction cut short")? as usize;
        let mut rest = d.get(2 + 32 * n..).ok_or("an instruction cut short")?;
        while !rest.is_empty() {
            let (o, more) = Outcome::read(rest).ok_or("an outcome of no known form")?;
            rest = more;
            if self.waits.is_empty() {
                return Err("an outcome of no entry".into());
            }
            let e = match self.waits.remove(0).1 {
                Waits::Clear(e) => e,
                Waits::Sealed { mut entry, shown, .. } => {
                    if let Outcome::Opened { message, .. } = o {
                        entry.call = Some((sealed::opened_salt(&H, &shown.signers, message) != ZERO).then(|| message.to_vec()));
                    }
                    entry
                }
            };
            self.link(e);
        }
        Ok(())
    }

    /// The first entries that wait, up to one that is sealed, and that one: what the key holders have to look at next, and how many clear ones are before it.
    pub fn next_sealed(&self) -> Option<(usize, Unopened<'_>)> {
        let at = self.waits.iter().position(|w| matches!(w.1, Waits::Sealed { .. }))?;
        let (slot, Waits::Sealed { signers, shown, .. }) = &self.waits[at] else { unreachable!("a sealed entry") };
        Some((at, Unopened { number: (self.resolved.len() + at) as u64, slot: *slot, signers, shown }))
    }

    /// All the sealed entries that wait, each as the holders see it.
    pub fn sealed(&self) -> impl Iterator<Item = Unopened<'_>> {
        self.waits.iter().enumerate().filter_map(|(i, (slot, w))| match w {
            Waits::Sealed { signers, shown, .. } => Some(Unopened { number: (self.resolved.len() + i) as u64, slot: *slot, signers, shown }),
            Waits::Clear(_) => None,
        })
    }

    /// The outcomes that resolve every entry that waits, with `of` saying what a sealed one became. It stops before the first that `of` does not know.
    pub fn outcomes<'a>(&'a self, mut of: impl FnMut(Unopened<'a>) -> Option<Vec<u8>>) -> (usize, Vec<u8>) {
        let (mut n, mut out) = (0, Vec::new());
        for (i, (slot, w)) in self.waits.iter().enumerate() {
            match w {
                Waits::Clear(_) => Outcome::Clear.write(&mut out),
                Waits::Sealed { signers, shown, .. } => {
                    match of(Unopened { number: (self.resolved.len() + i) as u64, slot: *slot, signers, shown }) {
                        Some(o) => out.extend(o),
                        None => break,
                    }
                }
            }
            n += 1;
        }
        (n, out)
    }
}

/// The ledger, its Solana accounts with their data, and how many entries it has taken.
#[derive(Clone)]
pub struct Instance {
    pub of: StepChain,
    pub ledger: Ledger,
    accounts: BTreeMap<Address, AccountInfoSnapshot>,
    marks: Marks,
}

/// A batch of an instance's next entries: what is proved, and what shows its claims.
pub struct Next {
    pub batch: Batch,
    pub proofs: Vec<Proof>,
    /// The entries it takes.
    pub entries: Vec<Entry>,
    pub after: Instance,
}

impl Instance {
    /// An instance at its first state, whose Solana accounts are `accounts`.
    pub fn new(of: StepChain, ledger: Ledger, accounts: Vec<AccountInfoSnapshot>) -> Self {
        Instance { of, ledger, accounts: accounts.into_iter().map(|a| (a.pubkey, a)).collect(), marks: Marks::default() }
    }

    pub fn account(&self, k: &Address) -> Option<&AccountInfoSnapshot> {
        self.accounts.get(k)
    }

    /// How many entries it has taken.
    pub fn taken(&self) -> usize {
        self.ledger.inbox as usize
    }

    /// The batch of the next `n` entries of the queue. There is one: `seed` changes the proofs of its claims alone.
    pub fn next(&self, world: &World, q: &Queue, n: usize, seed: [u8; 32]) -> Result<Next, String> {
        let entries = q.resolved.get(self.taken()..self.taken() + n).ok_or("fewer entries are resolved")?.to_vec();
        let mut next = Next { batch: Batch::new(self.of.instance(), &self.ledger), proofs: Vec::new(), entries, after: self.clone() };
        for i in 0..n {
            next.take(world, i, seed).map_err(|e| format!("entry {}: {e}", self.taken() + i))?;
        }
        next.after.ledger = next.batch.ledger().clone();
        Ok(next)
    }
}

impl Next {
    /// What the entry `i` does (Lean `Mempool.take`).
    fn take(&mut self, world: &World, i: usize, seed: [u8; 32]) -> Result<(), String> {
        let e = self.entries[i].clone();
        let (to, back) = (key_of(&e.to), key_of(&e.back));
        let no = |e: StepError| format!("{e:?}");
        let Some(message) = &e.call else {
            self.batch.deposit_back(to, e.lamports, back).map_err(no)?;
            // It went to a Solana account, a new one too, unless a key has the address or its place is taken.
            if self.batch.ledger().get(&to).is_some_and(|a| a.as_vk().is_none()) {
                credit(&mut self.after.accounts, &e.to, e.lamports);
            }
            return Ok(());
        };
        let ledger = self.batch.ledger().clone();
        let named = message.as_deref().map(named_by).unwrap_or_default();
        let before: Vec<_> = named.iter().filter_map(|k| self.after.accounts.get(k).cloned()).collect();
        let marks = self.after.marks.clone();
        let of = self.after.of.clone();
        if let Some(p) = l1_claims::stuck(world, &of, &ledger, &to, e.lamports, message.as_deref(), &before, &marks) {
            self.batch.bounce(to, e.lamports, back, message.as_ref().map_or(ZERO, |m| message_salt(m))).map_err(no)?;
            self.proofs.push(Proof::Stuck(Box::new(p)));
            return Ok(());
        }
        let message = message.clone().ok_or("a call without a message is shown not to run")?;
        let chain = of.solana.as_ref().and_then(|c| world.chains.get(c)).ok_or("a ledger that runs programs this reader does not know")?;
        let mut accounts = self.after.accounts.clone();
        credit(&mut accounts, &e.to, e.lamports);
        let before: Vec<_> = named.iter().filter_map(|k| accounts.get(k).cloned()).collect();
        let mut own = seed;
        own.iter_mut().zip((self.batch.ledger().inbox).to_le_bytes()).for_each(|(s, b)| *s ^= b);
        let (t, proof, after) = solana_transaction(chain, message, vec![], before, &marks.into(), vec![], own)?;
        self.batch.call(to, e.lamports, back, &t).map_err(no)?;
        self.proofs.push(proof);
        for a in after {
            accounts.insert(a.pubkey, a);
        }
        self.after.accounts = accounts;
        Ok(())
    }
}

fn credit(accounts: &mut BTreeMap<Address, AccountInfoSnapshot>, to: &Address, lamports: u64) {
    accounts
        .entry(*to)
        .or_insert(AccountInfoSnapshot { pubkey: *to, lamports: 0, owner: [0; 32], executable: false, data: Vec::new() })
        .lamports += lamports;
}

/// The keys of a legacy message, none for bytes that are not one.
fn named_by(m: &[u8]) -> Vec<Address> {
    let n = m.get(3).copied().unwrap_or(0) as usize;
    m.get(4..4 + 32 * n).filter(|_| n < 0x80).map_or(Vec::new(), |b| b.as_chunks::<32>().0.to_vec())
}

/// In what order L1 is told what a batch took in, the first of it entry number `first`, and paid (`bridge_vault::CHECK_FLOWS`): an exit that gives an entry
/// back right after that entry, so that L1 sees what kind it was.
pub fn telling(first: u64, took: &[Crossing], paid: &[Crossing]) -> Vec<(u8, Vec<Crossing>)> {
    use dsig_solana_wire::ledger_run::BACK;
    use dsig_solana_wire::semvm::settle::{DEPOSIT, EXIT};
    let (mut out, mut told): (Vec<(u8, Vec<Crossing>)>, usize) = (Vec::new(), 0);
    let mut say = |kind: u8, l: &[Crossing]| match out.last_mut() {
        _ if l.is_empty() => {}
        Some((k, all)) if *k == kind => all.extend_from_slice(l),
        _ => out.push((kind, l.to_vec())),
    };
    for x in paid {
        if x.kind == BACK {
            let to = ((x.data[0] + 1).saturating_sub(first) as usize).clamp(told, took.len());
            say(DEPOSIT, &took[told..to]);
            told = to;
        }
        say(EXIT, std::slice::from_ref(x));
    }
    say(DEPOSIT, &took[told..]);
    out
}
