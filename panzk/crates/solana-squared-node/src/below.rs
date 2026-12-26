// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ledgers inside this one, and inside those, each settled by its own proof ([`panzk_zkvm::solana_squared::step::child`], Lean `ChildSettles`).
//!
//! A ledger below is an account here under the key of its code ([`Env::code_below`]), whose commitment is its root. Whoever wants one makes the account ([`MempoolAction::CreateAccount`]) with the root of a
//! ledger of nothing. A batch of it is one act here ([`MempoolAction::SettleBelow`]), which has all that the batch did ([`Act`]), its proof, and the words of the accounts here that put lamports in,
//! get some, or pay the fee. One of the acts may be the same for a ledger inside that one. That is all there is to depth: the act, what a node keeps ([`Kept`]) and what L1 is shown all have themselves in
//! them.
//!
//! **Nobody has a ledger below in their hands.** Every node here does its acts itself and has its state, which it gives to whoever asks (`GET /ledger/<account>/<account>/…`). What an account below does, its
//! holder signs, and the proof of the batch says that they did. So whoever runs one can leave acts out and no more than that, and when they are gone anybody makes the next batch from the state that a node
//! has.
//!
//! **One proof.** What an act brings is a proof of what the ledger did, under the keys of the network's own folds, which has taken in the proofs of the ledgers inside that one. A prover takes it into the proof of the network's
//! batch ([`panzk_zkvm::solana_squared::step::closing`]), so L1 checks what it checks of any batch, and is paid nothing for how many ledgers are inside. Such a proof leaves nothing to be claimed: whoever holds an account in a
//! ledger inside signs with one-time keys, which the ledger's program reads itself.

use std::collections::BTreeMap;
use std::sync::Arc;

use dsig_solana_wire::claim_run::child::lands;
use dsig_solana_wire::ledger_run::Crossing;
use panzk_zkvm::solana_squared::evidence::{Proof, StepChain};
use panzk_zkvm::solana_squared::step::child::{self, ChildLeg, Code, Settles};
use panzk_zkvm::solana_squared::step::claims::Claim;
use panzk_zkvm::solana_squared::step::{Batch, Ledger, Moves, Root, Signature, StepLeg, Transaction, narrow, wide};
use panzk_zkvm::solana_squared::{Account, NATIVE, net};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::book::{address_of, authority, dec, unhex, why};
use crate::config::decode_hex_exact;
#[allow(unused_imports)]
use crate::wire::MempoolAction;
use crate::wire::{BinReader, BinWriter};

/// Lamports of the fee of an act that settles a ledger: a prover takes its proof into the batch's, which is as much work as folding two batches.
pub const PROOF_FEE: u64 = 200_000;
/// Ledgers that settle in one batch of a ledger. A prover takes in one after another.
pub const MOST_INSIDE: usize = 4;
/// Bytes of a state that a node reads.
const MOST: usize = 64 << 20;

/// Lamports that go down, to an address there. Whoever is named has them back where they cannot stay.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Entry {
    pub to: Root,
    pub lamports: u64,
    pub back: Root,
}

impl Entry {
    pub fn crossing(&self) -> Crossing {
        child::entry(self.to, self.lamports, &self.back)
    }
}

/// Lamports that come out of a ledger: for an account of the one above it, or on up to a Solana address.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Out {
    pub to: Root,
    pub lamports: u64,
    pub lands: bool,
}

impl Out {
    pub fn crossing(&self) -> Crossing {
        if self.lands { child::landing(self.to, self.lamports) } else { Crossing::value(self.to, self.lamports) }
    }
}

/// The word of an account's holder in a transaction: what its state becomes, and the lamports it gains. In a ledger inside another it is signed with a one-time key; an account of the network itself may have an
/// Ed25519 one, whose signature L1 reads.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Word {
    pub account: Root,
    pub new_commitment: Root,
    pub lamports: i64,
    /// A one-time signature, or an Ed25519 one with whose it is.
    pub auth_hex: String,
    pub signer_pubkey_hex: Option<String>,
}

impl Word {
    /// The leg, and what shows it where the ledger's program does not read the signature itself.
    fn leg(&self) -> Result<(StepLeg, Option<Proof>), String> {
        let (auth, shown) = authority(&self.auth_hex, self.signer_pubkey_hex.as_deref())?;
        Ok((StepLeg { key: self.account, commitment: self.new_commitment, moves: Moves::lamports(self.lamports), auth }, shown))
    }
}

/// What is done in a ledger below.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "act", rename_all = "snake_case")]
pub enum Act {
    /// Make an account of the key `vk`. What waits at its address is its.
    Open {
        vk: Root,
        commitment: Root,
        #[serde(default)]
        number: u64,
    },
    /// One transaction of accounts there, whose holders all signed it.
    Move {
        salt: Root,
        legs: Vec<Word>,
        exits: Vec<Out>,
        fee: u64,
    },
    /// The account goes over to its holder's next one-time key.
    ChangeKey { account: Root, next: Root, auth_hex: String },
    /// A batch of a ledger inside that one.
    Settle(Box<Settle>),
}

impl Act {
    /// The act without the proof that it brought, which the proof of the ledger's batch has taken in.
    pub fn taken_in(self) -> Self {
        match self {
            Act::Settle(s) => Act::Settle(Box::new(Settle { proof_hex: String::new(), ..*s })),
            a => a,
        }
    }
}

/// A batch of a ledger, settled in the one above it.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Settle {
    /// The ledger's account in the one above.
    pub account: Root,
    /// Which batch of it this is: no two are one transaction above.
    pub number: u64,
    /// What goes down, first of all.
    pub entries: Vec<Entry>,
    pub acts: Vec<Act>,
    /// The words of the other accounts above, in the transaction's order, and how many of them come before the ledger's own account.
    pub with: Vec<Word>,
    pub at: usize,
    pub fee: u64,
    /// The proof of what the ledger did ([`panzk_zkvm::solana_squared::step::fold::Child::to_bytes`]). Of a ledger inside another it is empty once the other's proof has taken it in.
    pub proof_hex: String,
}

/// All that a ledger below is after its last batch.
#[derive(Clone, Debug, Default)]
pub struct Kept {
    pub batches: u64,
    pub ledger: Ledger,
    /// The ledgers inside it that have settled, by their accounts there.
    pub below: Below,
}

impl PartialEq for Kept {
    fn eq(&self, o: &Self) -> bool {
        (self.batches, self.ledger.root()) == (o.batches, o.ledger.root()) && self.below == o.below
    }
}

/// Ledgers by their accounts in the one above.
pub type Below = BTreeMap<Root, Arc<Kept>>;

/// A batch of a ledger below before its proof.
#[derive(Clone)]
pub struct Next {
    pub batch: Batch,
    /// What shows the claims it leaves: each is the leg of a ledger inside it.
    pub shown: Vec<Proof>,
    pub after: Kept,
    pub entries: Vec<Crossing>,
}

impl Next {
    /// The batch of `of`, a ledger of the code `code` in the state `kept`, that takes in `entries` and does `acts`.
    pub fn of(of: &StepChain, code: &Code, kept: &Kept, entries: &[Entry], acts: &[Act]) -> Result<Self, String> {
        let mut n = Next { batch: Batch::new(of.instance(), &kept.ledger), shown: vec![], after: kept.clone(), entries: entries.iter().map(Entry::crossing).collect() };
        for e in entries {
            n.batch.deposit_back(e.to, e.lamports, e.back).map_err(why)?;
        }
        if !n.batch.exits().is_empty() {
            return Err("the place of an address that lamports go down to is taken by another account there".into());
        }
        for (i, a) in acts.iter().enumerate() {
            Self::act(&mut n.batch, &mut n.shown, &mut n.after.below, of, code, a).map_err(|e| format!("act {i} there: {e}"))?;
        }
        (n.after.ledger, n.after.batches) = (n.batch.ledger().clone(), kept.batches + 1);
        Ok(n)
    }

    /// Extend a previously accepted prefix. Only a settlement can replace a
    /// child, and it changes just the entry for its account.
    pub(crate) fn try_act(&mut self, of: &StepChain, code: &Code, a: &Act, room: impl FnOnce(&mut Batch) -> Result<(), String>) -> Result<(), String> {
        let shown = self.shown.len();
        let child = match a {
            Act::Settle(s) => Some((s.account, self.after.below.get(&s.account).cloned())),
            _ => None,
        };
        let result = self.batch.try_append(|batch| {
            Self::act(batch, &mut self.shown, &mut self.after.below, of, code, a)?;
            room(batch)
        });
        if let Err(e) = result {
            self.shown.truncate(shown);
            match child {
                Some((key, Some(old))) => { self.after.below.insert(key, old); }
                Some((key, None)) => { self.after.below.remove(&key); }
                None => {}
            }
            return Err(e);
        }
        self.after.ledger = self.batch.ledger().clone();
        Ok(())
    }

    fn act(batch: &mut Batch, shown: &mut Vec<Proof>, below: &mut Below, of: &StepChain, code: &Code, a: &Act) -> Result<(), String> {
        if matches!(a, Act::Settle(_)) && shown.len() >= MOST_INSIDE {
            return Err(format!("{MOST_INSIDE} ledgers settle in one batch of another at most"));
        }
        match a {
            Act::Open { vk, commitment, number } => {
                // A key that is there already is as good.
                let _ = batch.register(*vk);
                batch.create(*vk, None, *commitment, *number).map(drop).map_err(why)
            }
            Act::Move { salt, legs, exits, fee } => {
                let read = legs.iter().map(Word::leg).collect::<Result<Vec<_>, _>>()?;
                let (legs, shown): (Vec<_>, Vec<_>) = read.into_iter().unzip();
                if shown.iter().any(Option::is_some) {
                    return Err("whoever holds an account in a ledger inside another signs with a one-time key: the ledger's program reads no other".into());
                }
                batch.transaction(&Transaction { salt: *salt, legs, exits: exits.iter().map(Out::crossing).collect(), fee: *fee, writes: vec![] }).map_err(why)
            }
            Act::ChangeKey { account, next, auth_hex } => {
                let by = Signature::from_bytes(&unhex("a signature", auth_hex)?).ok_or("not a one-time signature")?;
                if !batch.may_change(account, next, by.nonce) {
                    return Err(crate::holder::TAKEN.into());
                }
                batch.change_key(*account, *next, by).map_err(why)
            }
            Act::Settle(s) => s.run(of, code, batch, shown, below),
        }
    }
}

impl Settle {
    /// How many ledgers deep it goes, its own counted.
    pub fn depth(&self) -> usize {
        1 + self.acts.iter().map(|a| if let Act::Settle(s) = a { s.depth() } else { 0 }).max().unwrap_or(0)
    }

    /// The accounts above that it moves.
    pub fn touches(&self) -> Vec<Root> {
        let mut l: Vec<Root> = self.with.iter().map(|w| w.account).collect();
        l.insert(self.at.min(l.len()), self.account);
        l
    }

    /// Do it in the batch `batch` of the ledger `of`, which has the ledgers `below`. Whether its proof is good is asked of what shows its leg, by whoever takes the batch.
    pub fn run(&self, of: &StepChain, code: &Code, batch: &mut Batch, shown: &mut Vec<Proof>, below: &mut Below) -> Result<(), String> {
        let at = batch.ledger().get(&self.account).and_then(Account::as_vk).filter(|v| v.vk == code.digest()).ok_or("no ledger is at that account")?;
        let kept = below.get(&self.account).cloned().unwrap_or_default();
        if at.commitment != wide(&kept.ledger.root()) {
            return Err("the ledger there is in another state than its account has".into());
        }
        if self.at > self.with.len() {
            return Err("a place beside the accounts that there are".into());
        }
        let next = Next::of(&child::below(of, &self.account), code, &kept, &self.entries, &self.acts)?;
        let settles = next.settles(self.account, self.number, self.touches());
        let (legs, words): (Vec<_>, Vec<_>) = self.with.iter().map(Word::leg).collect::<Result<Vec<_>, _>>()?.into_iter().unzip();
        let t = settles.transaction(next.after.ledger.root(), legs, self.fee)?;
        batch.transaction(&t).map_err(why)?;
        let acts = next.batch.proving_tape().told().map_err(why)?.acts;
        let leg = ChildLeg { code: *code, settles, acts, span: Arc::new(unhex("proof_hex", &self.proof_hex)?) };
        // As the transaction's claims are: a leg that the program does not read has one, in the legs' order.
        let mut words = words.into_iter();
        shown.extend(words.by_ref().take(self.at).flatten());
        shown.push(Proof::Child(Box::new(leg)));
        shown.extend(words.flatten());
        below.insert(self.account, Arc::new(next.after));
        Ok(())
    }
}

impl Next {
    /// What the transaction above is of.
    pub fn settles(&self, account: Root, number: u64, touched: Vec<Root>) -> Settles {
        Settles { key: account, number, touched, deposits: self.entries.clone(), exits: self.batch.exits().to_vec() }
    }

    /// The lamports that come out for an account above, and whose it is; `None` where nothing does. More than one such account takes more than one batch.
    pub fn landed(&self) -> Result<Option<(Root, u64)>, String> {
        let mut to: Option<(Root, u64)> = None;
        for x in self.batch.exits().iter().filter(|x| lands(x)) {
            match &mut to {
                None => to = Some((x.to, x.n)),
                Some((k, n)) if *k == x.to => *n = n.checked_add(x.n).ok_or("an amount")?,
                Some(_) => return Err("lamports for two accounts above: each takes a batch of its own".into()),
            }
        }
        Ok(to)
    }

    pub fn claims(&self) -> &[Claim] {
        self.batch.claims()
    }
}

impl Kept {
    /// Whether every ledger inside `ledger` is in the state that its account has, and each is known that has settled.
    pub fn hold(below: &Below, ledger: &Ledger, code: &Code) -> Result<(), String> {
        let (vk, nothing) = (code.digest(), wide(&Ledger::default().root()));
        for (k, kept) in below {
            let at = ledger.get(k).and_then(Account::as_vk).filter(|v| v.vk == vk).ok_or("a ledger below without its account")?;
            if at.commitment != wide(&kept.ledger.root()) {
                return Err("a ledger below in another state than its account has".into());
            }
            Self::hold(&kept.below, &kept.ledger, code)?;
        }
        if ledger.accounts().any(|(k, a)| a.as_vk().is_some_and(|v| v.vk == vk && v.commitment != nothing) && !below.contains_key(k)) {
            return Err("a ledger below that has settled, without its state".into());
        }
        Ok(())
    }

    pub fn write_all(w: &mut BinWriter, below: &Below) {
        w.u32(below.len() as u32);
        for (k, kept) in below {
            w.root(k);
            kept.write(w);
        }
    }

    pub fn read_all(r: &mut BinReader<'_>) -> Option<Below> {
        (0..r.u32()?).map(|_| Some((r.root()?, Arc::new(Self::read(r)?)))).collect()
    }

    pub fn write(&self, w: &mut BinWriter) {
        w.u64(self.batches);
        w.bytes(&self.ledger.to_snapshot_bytes());
        Self::write_all(w, &self.below);
    }

    pub fn read(r: &mut BinReader<'_>) -> Option<Self> {
        Some(Kept { batches: r.u64()?, ledger: Ledger::from_snapshot_bytes(r.slice(MOST)?)?, below: Self::read_all(r)? })
    }

    /// The ledger that `path` leads to from this one's, and the lamports that the one above it holds for it.
    pub fn find<'a>(ledger: &'a Ledger, below: &'a Below, of: &StepChain, code: &Code, path: &[Root]) -> Result<Told<'a>, String> {
        let (first, rest) = path.split_first().ok_or("the ledger of the network itself has other pages")?;
        let a = ledger.get(first).filter(|a| a.as_vk().is_some_and(|v| v.vk == code.digest())).ok_or("no ledger is at that account")?;
        let chain = child::below(of, first);
        match (below.get(first), rest.is_empty()) {
            (Some(k), false) => Self::find(&k.ledger, &k.below, &chain, code, rest),
            (None, false) => Err("no ledger is at that account".into()),
            (k, true) => Ok(Told { chain, account: *first, kept: k.map(Arc::as_ref), lamports: net(&a.holds(), NATIVE) as u64 }),
        }
    }
}

/// A ledger below, to tell of.
pub struct Told<'a> {
    pub chain: StepChain,
    pub account: Root,
    /// `None` before its first batch.
    pub kept: Option<&'a Kept>,
    pub lamports: u64,
}

impl Told<'_> {
    /// What `GET /ledger/<account>/…` answers: what somebody needs to go on with it, and its accounts to look at. `code` is what those inside it are of.
    pub fn json(&self, code: &Code) -> Value {
        let nothing = Kept::default();
        let kept = self.kept.unwrap_or(&nothing);
        let mut w = BinWriter::new();
        kept.write(&mut w);
        let vk = code.digest();
        let accounts = kept.ledger.accounts().map(|(k, a)| {
            let key = a.as_vk();
            json!({
                "address": hex::encode(address_of(k)),
                "lamports": dec(net(&a.holds(), NATIVE) as u64),
                "key": key.map(|v| hex::encode(&v.vk[..32])),
                "number": key.map(|v| dec(v.nonce)),
                "ledger": key.is_some_and(|v| v.vk == vk),
            })
        });
        json!({
            "address": hex::encode(address_of(&self.account)),
            "instance": hex::encode(address_of(&self.chain.instance())),
            "code": hex::encode(address_of(&code.tree)),
            "batches": dec(kept.batches),
            "commitment": hex::encode(wide(&kept.ledger.root())),
            "lamports": dec(self.lamports),
            "accounts": accounts.collect::<Vec<_>>(),
            "state_hex": hex::encode(w.finish()),
        })
    }
}

/// Read a state out of [`Told::json`], and check that it is the one the account above has as `commitment`.
pub fn of_told(v: &Value) -> Result<Kept, String> {
    let b = unhex("a ledger's state", v["state_hex"].as_str().ok_or("no such ledger")?)?;
    let mut r = BinReader::new(&b);
    let k = Kept::read(&mut r).filter(|_| r.is_empty()).ok_or("not a ledger's state")?;
    let com: [u8; 50] = decode_hex_exact("a commitment", v["commitment"].as_str().unwrap_or(""))?;
    if narrow(&com) == Some(k.ledger.root()) { Ok(k) } else { Err("another state than its account above has".into()) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn refused_registration_preserves_the_ledger_and_all_advice() {
        let mut b = Batch::new([7; 4], &Ledger::default());
        b.tick();
        b.deposit([9; 4], 12).unwrap();
        let first = [1; 4];
        let count = b.proving_tape().acts;
        b.register(first).unwrap();
        assert_eq!(b.proving_tape().acts, count + 1);
        for refused in [[NATIVE, 0, 0, 0], [NATIVE, 2, 3, 4], first] {
            let (root, tape) = (b.ledger().root(), b.proving_tape());
            assert!(b.register(refused).is_err());
            assert_eq!(b.ledger().root(), root);
            assert_eq!(b.proving_tape(), tape);
        }
        // A key is told from another by all of its words: one that begins as a registered key does has a place of its own.
        b.register([1, 2, 3, 4]).unwrap();
        b.create(first, None, [3; 4], 0).unwrap();
    }
}
