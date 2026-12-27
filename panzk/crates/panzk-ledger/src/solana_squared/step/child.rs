// SPDX-License-Identifier: AGPL-3.0-or-later
//! A ledger inside a ledger, settled by its own proof, at any depth (Lean `SolanaSquaredBook/ChildSettles`, `SolanaSquaredClosingTree`).
//!
//! A child is an account of its parent. The account's key is of the child's [`Code`]: the step book, and the keys of the tree of proofs that shows its legs. Its commitment is the child's root, and its
//! lamports are what the parent holds for the child. A batch of the child is a leg of that account in one transaction of the parent ([`Settles`]), and what shows the leg is a [`ChildLeg`]: a proof of what the
//! child did, under those keys, that leaves nothing to be claimed.
//!
//! Nobody's word is taken for one. The parent's batch leaves the leg as a claim, and whoever receives the batch checks the child's proof. Before L1 is asked anything the claim is gone: a prover takes the child's proof in
//! beside the batch's ([`super::closing::Shown::Below`]), and what goes on is one proof of both. A child's own children went into its proof in the same way. So L1 checks one proof for a ledger and all that is inside it, and
//! pays nothing for how many those are.
//!
//! That a child's proof leaves nothing asks of its accounts that the step book reads what their holders sign: one-time keys ([`super::Keys`]), or programs whose proofs a closing takes in.
//!
//! **Who is paid.** What goes into a child is an entry with the address there and who has it back, as Solana's deposits have. What comes out is an exit. With the data [`LANDING`] it is for an account of
//! the parent, and the transaction has the child's account and that one alone, so what the child gives is what the account gets, less the fee. Any other goes on up: it is an exit of the parent's
//! transaction. The salt of the transaction is of all of them, so who signs a leg of it signs them.

use std::sync::Arc;

use dsig_solana_wire::claim_run::child as l1;
use dsig_solana_wire::ledger_run::{Crossing, VALUE, carried};

pub use l1::LANDING;

use super::claims::{Claim, leg_usage};
use super::closing::BelowLeg;
use super::fold::{Child, Keys, Told};
use super::{Auth, Moves, Root, StepLeg, Transaction, ZERO, flows, narrow, short, step_book, tx_of, wide};
use crate::solana_squared::evidence::{StepChain, World};
use crate::solana_squared::{Digest, Key, LegStatement};

/// What a child is, apart from which one: a ledger of this program's step book, whose legs are shown by proofs under these keys.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Code {
    /// The digest of the keys ([`Keys::digest`]).
    pub tree: Root,
}

impl Code {
    /// The key of its account.
    pub fn vk(&self) -> Root {
        l1::vk(&Self::program(), &self.tree)
    }

    /// What it runs.
    pub fn program() -> Root {
        l1::program(step_book().book_digest())
    }

    pub fn digest(&self) -> Digest {
        wide(&self.vk())
    }
}

/// The last bytes of the identity of a child: a vault's address has zeros there. What is before them is the instance itself ([`StepChain::instance`]).
const INSIDE: [u8; 18] = *b"solana2.inside/v1\0";

fn inside(name: &Root) -> Digest {
    let mut id = wide(name);
    id[32..].copy_from_slice(&INSIDE);
    id
}

/// The name of a child, by its identity; `None` where it is not one.
pub fn name_of(id: &Digest) -> Option<Root> {
    (id[32..] == INSIDE).then(|| short(id))
}

/// The child whose account is at `key` of the ledger `parent`.
pub fn below(parent: &StepChain, key: &Root) -> StepChain {
    StepChain { id: inside(&l1::name(&parent.instance(), key)), profile: parent.profile, solana: None, floors: None }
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

/// What shows the leg of a child's account: what the transaction is of, and the proof of what the child did.
#[derive(Clone, Debug)]
pub struct ChildLeg {
    pub code: Code,
    pub settles: Settles,
    /// How many actions the child did.
    pub acts: u64,
    /// The proof ([`Child::to_bytes`]), under the code's keys. It leaves nothing to be claimed.
    pub span: Arc<Vec<u8>>,
}

impl ChildLeg {
    /// What the proof has to say, of a child called `name` whose account goes from the root `pre` to `post`.
    fn told(&self, name: Root, pre: Root, post: Root) -> Told {
        Told { inst: name, pre, post, acts: self.acts, claims: vec![], deposits: self.settles.deposits.clone(), exits: self.settles.exits.clone() }
    }

    fn read(&self, keys: &Keys, told: &Told) -> Result<Child, String> {
        if keys.digest() != self.code.tree {
            return Err("a ledger whose proofs are under other keys than there are here".into());
        }
        Child::read(&self.span, keys, told).ok_or_else(|| "not a proof of what a ledger did".into())
    }

    /// Check the leg that `st` states of an account of the ledger `of`, under the key `vk`.
    pub fn verify(&self, world: &World, of: &StepChain, vk: &Digest, st: &LegStatement) -> Result<(), String> {
        self.settles.sound()?;
        let root = |d: &Digest| narrow(d).ok_or("a digest of more than 32 bytes");
        let (pre, post, s) = (root(&st.before)?, root(&st.after)?, &self.settles);
        let leg = Claim::Leg { tx: s.tx(), key: s.key, commitment: post, moves: Moves::lamports(s.gain()?), before: pre, vk: self.code.vk(), nonce: st.nonce, slot: st.slot };
        if leg.digest(&of.instance()).map(|d| wide(&d)) != Some(leg_usage(&of.instance(), vk, st)) {
            return Err("another leg than the ledger's batch is".into());
        }
        let keys = world.tree.as_ref().ok_or("no keys of the proofs of ledgers inside this one")?;
        self.read(keys, &self.told(l1::name(&of.instance(), &s.key), pre, post))?.holds()
    }

    /// The same for a proof that takes this one in, which shows the claim `claim` of a batch of the ledger called `of`.
    pub fn below(&self, keys: &Keys, of: &Root, claim: &Claim) -> Result<BelowLeg, String> {
        let Claim::Leg { key, commitment, before, .. } = claim else { return Err("a claim that is no ledger's".into()) };
        let span = self.read(keys, &self.told(l1::name(of, key), *before, *commitment))?;
        Ok(BelowLeg { settles: self.settles.clone(), program: Code::program(), span })
    }
}

/// The child's account at `key`, as the engine names it.
pub fn key_at(key: &Root) -> Key {
    wide(key)
}

#[cfg(test)]
#[path = "child_tests.rs"]
mod tests;
