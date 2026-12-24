// SPDX-License-Identifier: AGPL-3.0-or-later
//! A ledger inside a ledger, settled by its own proof, at any depth (Lean `SolanaSquaredBook/ChildSettles`).
//!
//! A child is an account of its parent. The account's key is of the child's [`Code`]: the step book, and the keys under which L1 checks proofs of its batches. Its commitment is the child's root, and its
//! lamports are what the parent holds for the child. A batch of the child is a leg of that account in one transaction of the parent ([`Settles`]), and what shows the leg is a [`ChildLeg`]: the proof of the
//! child's batch, made for L1, and what shows the claims that the batch leaves.
//!
//! Nobody's word is taken for one. The parent's batch leaves the leg as a claim. Whoever receives that batch checks the child's proof as L1 does, by L1's own code ([`L1Key::check`],
//! [`l1::states`](dsig_solana_wire::claim_run::child::states)), and L1 establishes the claim by a check that it made itself. A child's batch may leave legs of the child's own children: they are shown and
//! established in the same way for the child's name, so a ledger at any depth needs no program that its parent does not.
//!
//! **Who is paid.** What goes into a child is an entry with the address there and who has it back, as Solana's deposits have. What comes out is an exit. With the data [`LANDING`] it is for an account of
//! the parent, and the transaction has the child's account and that one alone, so what the child gives is what the account gets, less the fee. Any other goes on up: it is an exit of the parent's
//! transaction. The salt of the transaction is of all of them, so who signs a leg of it signs them.

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

use dsig_solana_wire::claim_run::child as l1;
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};
use dsig_solana_wire::ledger_run::{Crossing, VALUE, carried};
use dsig_solana_wire::semvm::machine::{self, CHECK_MAGIC, PROGRAM, c, k};

pub use l1::LANDING;

use super::claims::{Claim, ClaimBundle, discharge, leg_usage};
use super::{Auth, Moves, Root, StepLeg, Transaction, ZERO, chain, flows, short, step_book, tx_of, wide};
use crate::solana_squared::evidence::{Proof, StepChain, World};
use crate::solana_squared::{Digest, Key, LegStatement};

/// An L1 key: its words, and the rows of the circuits that it runs over, as they are sealed.
#[derive(Clone, Debug)]
pub struct L1Key {
    pub key: Vec<u64>,
    pub book: Vec<u64>,
}

/// The digest that L1 knows sealed words by.
pub fn sealed_digest(words: &[u64]) -> [u8; 32] {
    HostKeccak256.keccak256(&[&[0xFF; 4][..], machine::bytes(words)].concat())
}

impl L1Key {
    /// The words of a check of `proof` that is finished, as its account has them: what L1 does with the proof, done here. `Err`: L1 would refuse it.
    pub fn check(&self, proof: &[u64]) -> Result<Vec<u64>, String> {
        /// More than a check of any room takes, and a bound on how long one call goes on.
        const BUDGET: u64 = 1 << 32;
        const CALLS: usize = 1 << 10;
        let state = machine::state_words(&self.key).ok_or("not a key of proofs")?;
        if sealed_digest(&self.book)[..] != *machine::bytes(&self.key[k::BOOK..][..4]) {
            return Err("other circuits than the key's".into());
        }
        let mut check = vec![0u64; state + proof.len()];
        (check[c::PHASE], check[c::PROOF], check[c::ABSORBED], check[c::MAGIC]) = (PROGRAM, proof.len() as u64, self.key[k::ABSORBED], CHECK_MAGIC);
        check[state..].copy_from_slice(proof);
        for _ in 0..CALLS {
            if machine::crank(&HostKeccak256, &self.key, &self.book, &mut check, BUDGET, proof.len() as u64).map_err(|e| format!("L1 would refuse the proof: {e:?}"))? {
                return Ok(check);
            }
        }
        Err("a check that does not end".into())
    }
}

/// The L1 keys that a receiver has, by their digests, and the last proofs that it checked under them.
#[derive(Debug, Default)]
pub struct L1Keys {
    keys: Mutex<BTreeMap<[u8; 32], Arc<L1Key>>>,
    checked: Mutex<Vec<([u8; 32], Arc<Vec<u64>>)>>,
}

impl L1Keys {
    /// Checks kept: a node asks the same proof several times before a batch is made of it.
    const KEPT: usize = 64;

    /// Know `key`, and return the digest it goes by.
    pub fn add(&self, key: L1Key) -> [u8; 32] {
        let d = sealed_digest(&key.key);
        self.keys.lock().unwrap_or_else(|e| e.into_inner()).insert(d, key.into());
        d
    }

    fn get(&self, key: &[u8; 32]) -> Option<Arc<L1Key>> {
        self.keys.lock().unwrap_or_else(|e| e.into_inner()).get(key).cloned()
    }

    pub fn has(&self, key: &[u8; 32]) -> bool {
        self.get(key).is_some()
    }

    /// The first words of the finished check of `proof` under the key `under`: all that a claim reads of it.
    pub fn check(&self, under: &[u8; 32], proof: &[u64]) -> Result<Arc<Vec<u64>>, String> {
        let key = self.get(under).ok_or("a proof under a key that this receiver does not have")?;
        let name = HostKeccak256.keccak256_slices(&[under, machine::bytes(proof)]);
        let kept = || self.checked.lock().map_err(|_| "a thread stopped while it checked a proof");
        if let Some(w) = kept()?.iter().find(|x| x.0 == name) {
            return Ok(w.1.clone());
        }
        let mut w = key.check(proof)?;
        w.truncate(c::LEN + machine::STATEMENT_WORDS);
        w[c::KEY..c::PHASE].copy_from_slice(&short_of(under));
        let w = Arc::new(w);
        let mut all = kept()?;
        if all.len() == Self::KEPT {
            all.remove(0);
        }
        all.push((name, w.clone()));
        Ok(w)
    }
}

fn short_of(d: &[u8; 32]) -> Root {
    std::array::from_fn(|i| u64::from_le_bytes(d[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

/// What a child is, apart from which one: the L1 keys that proofs of its batches count under. It is of this program's step book, whose digest its key has too.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Code {
    pub keys: Vec<[u8; 32]>,
}

impl Code {
    /// The key of its account.
    pub fn vk(&self) -> Root {
        l1::vk(step_book().book_digest(), self.keys.as_flattened())
    }

    pub fn digest(&self) -> Digest {
        wide(&self.vk())
    }
}

/// The child whose account is at `key` of the ledger `parent`.
pub fn below(parent: &StepChain, key: &Root) -> StepChain {
    StepChain { id: wide(&l1::name(&parent.instance(), key)), profile: parent.profile, solana: None, floors: None }
}

/// The entry of `lamports` for `to` in a child, which `back` has back.
pub fn entry(to: Root, lamports: u64, back: &Root) -> Crossing {
    Crossing { to, n: lamports, kind: VALUE, data: carried(back, &ZERO) }
}

/// The exit of `lamports` for the account `to` of the ledger above.
pub fn landing(to: Root, lamports: u64) -> Crossing {
    Crossing { data: LANDING, ..Crossing::value(to, lamports) }
}

/// What the parent's transaction is made of: what a batch of the child took in and paid, a number of its maker's, and the accounts of the parent's that it touches, the child's among them, in order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Settles {
    pub key: Root,
    pub number: u64,
    pub touched: Vec<Root>,
    pub deposits: Vec<Crossing>,
    pub exits: Vec<Crossing>,
}

impl Settles {
    pub fn salt(&self) -> Root {
        l1::settle_salt(&flows(1, &self.deposits), &flows(2, &self.exits), self.number)
    }

    /// The transaction's exits: the child's that go on up.
    pub fn up(&self) -> Vec<Crossing> {
        self.exits.iter().filter(|x| !l1::lands(x)).copied().collect()
    }

    /// What its accounts' owners sign legs of.
    pub fn tx(&self) -> Root {
        tx_of(&self.salt(), &self.up(), self.touched.iter().copied())
    }

    /// What the child's account gains.
    pub fn gain(&self) -> Result<i64, String> {
        let sum = |l: &[Crossing]| l.iter().map(|x| i128::from(x.n)).sum::<i128>();
        i64::try_from(sum(&self.deposits) - sum(&self.exits)).ok().filter(|n| n.unsigned_abs() < super::LIMIT).ok_or_else(|| "an amount".into())
    }

    /// Whether L1 would take a leg of it, but for the proof. Said before one is made.
    pub fn sound(&self) -> Result<(), String> {
        if self.deposits.len() + self.exits.len() > l1::MOST || self.touched.len() > l1::MOST_TOUCHED {
            return Err(format!("a batch of a child takes in and pays {} at most, beside {} accounts", l1::MOST, l1::MOST_TOUCHED));
        }
        if self.deposits.iter().chain(&self.exits).any(|x| x.kind != VALUE) {
            return Err("lamports alone go into a child and come out of it: an entry whose place there is taken is not to be sent down".into());
        }
        if self.touched.iter().filter(|k| **k == self.key).count() != 1 {
            return Err("a transaction that does not touch the child's account once".into());
        }
        let home = |x: &Crossing| self.touched.len() == 2 && x.to != self.key && self.touched.contains(&x.to);
        if !self.exits.iter().filter(|x| l1::lands(x)).all(home) {
            return Err("what lands in the ledger above is for the one other account of the transaction".into());
        }
        self.gain().map(drop)
    }

    /// The transaction, where `post` is the child's root after and `with` has the legs of the other accounts, in their order.
    pub fn transaction(&self, post: Root, with: Vec<StepLeg>, fee: u64) -> Result<Transaction, String> {
        self.sound()?;
        let mut with = with.into_iter();
        let mut legs = Vec::new();
        for k in &self.touched {
            legs.push(if *k == self.key {
                StepLeg { key: *k, commitment: post, moves: Moves::lamports(self.gain()?), auth: Auth::Claimed }
            } else {
                with.next().filter(|g| g.key == *k).ok_or("the legs are not of the accounts that the transaction touches")?
            });
        }
        if with.next().is_some() {
            return Err("a leg of an account that the transaction does not touch".into());
        }
        Ok(Transaction { salt: self.salt(), legs, exits: self.up(), fee, writes: vec![] })
    }
}

/// What shows the leg of a child's account.
#[derive(Clone, Debug)]
pub struct ChildLeg {
    pub code: Code,
    pub settles: Settles,
    /// The L1 key of the batch's proof, one of the code's, and the proof's words.
    pub under: [u8; 32],
    pub proof: Vec<u64>,
    /// What the batch leaves to be claimed, and what shows that.
    pub claims: Vec<Claim>,
    pub shown: Vec<Proof>,
}

impl ChildLeg {
    /// The bytes that L1 is told of the leg, at the account's count `nonce` in the parent's slot `slot`.
    pub fn told(&self, nonce: u64, slot: u64) -> Vec<u8> {
        let s = &self.settles;
        l1::told(&s.key, [s.number, nonce, slot], step_book().book_digest(), &self.code.keys, &s.touched, &s.deposits, &s.exits)
    }

    /// Check the leg that `st` states of an account of the ledger `of`, under the key `vk`.
    pub fn verify(&self, world: &World, of: &StepChain, vk: &Digest, st: &LegStatement) -> Result<(), String> {
        self.settles.sound()?;
        let check = world.l1_keys.check(&self.under, &self.proof)?;
        let child = below(of, &self.settles.key);
        let mut why = None;
        let blocks = l1::states(&of.instance(), &self.told(st.nonce, st.slot), &check, |_, inst, claims| {
            let digests: Option<Vec<Root>> = self.claims.iter().map(|c| c.digest(inst)).collect();
            if digests.is_none_or(|d| chain(&d) != *claims) {
                return false;
            }
            let bundle = ClaimBundle { proofs: self.shown.clone(), pq: None };
            discharge(world, &child, &self.claims, &bundle).map_err(|e| why = Some(e)).is_ok()
        });
        let blocks = blocks.map_err(|e| why.map_or_else(|| format!("the child's batch: {e:?}"), |w| format!("a claim of the child's batch: {w}")))?;
        if wide(&chain(&blocks)) != leg_usage(&of.instance(), vk, st) {
            return Err("another leg than the child's batch is".into());
        }
        Ok(())
    }
}

/// The child's account at `key`, as the engine names it.
pub fn key_at(key: &Root) -> Key {
    wide(key)
}

/// The root that the batch in the finished check `check` leaves, and how many actions it has.
pub fn left_by(check: &[u64]) -> (Root, u64) {
    let st = &check[c::LEN..];
    (std::array::from_fn(|i| st[11 + i]), st[19])
}

/// The first 32 bytes of who a child is, which stands where a vault's address does in an account of claims for it.
pub fn stands_for(child: &StepChain) -> [u8; 32] {
    debug_assert_eq!(wide(&short(&child.id)), child.id);
    child.id[..32].try_into().expect("32 bytes")
}

#[cfg(test)]
#[path = "child_tests.rs"]
mod tests;
