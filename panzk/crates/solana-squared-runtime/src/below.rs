// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ledgers inside this one, and inside those, each settled by its own proof ([`panzk_zkvm::solana_squared::step::child`], Lean `ChildSettles`).
//!
//! A ledger below is an account here under the key of its code ([`Env::code_below`]), whose commitment is its root. Whoever wants one makes the account ([`MempoolAction::CreateAccount`]) with the root of a
//! ledger of nothing. A batch of it is one act here ([`MempoolAction::SettleBelow`]), which has all that the batch did ([`Act`]), its proof, and the words of the accounts here that put lamports in,
//! get some, or pay the fee. One of the acts may be the same for a ledger inside that one. That is all there is to depth: the act, what a node keeps ([`Kept`]) and what L1 is shown all have themselves in
//! them.
//!
//! **Nobody has a ledger below in their hands.** Every node here does its acts itself and has its state, which it gives to whoever asks (`GET /ledger/<account>/<account>/…`). What an account below does, its
//! holder signs or its registered program proves, and the proof of the batch checks that authorization. So whoever runs one can leave acts out and no more than that, and when they are gone anybody makes the next batch from the state that a node
//! has.
//!
//! **One proof.** What an act brings is a proof of what the ledger did, under the keys of the network's own folds, which has taken in the proofs of the ledgers inside that one. A prover takes it into the proof of the network's
//! batch ([`panzk_zkvm::solana_squared::step::closing`]), so L1 checks what it checks of any batch, and is paid nothing for how many ledgers are inside. Such a proof leaves nothing to be claimed: the step book reads one-time signatures and the closing book takes in program proofs.

use std::collections::BTreeMap;
use std::sync::Arc;

use dsig_solana_wire::claim_run::child::lands;
use dsig_solana_wire::ledger_run::{Crossing, GENERATION};
use panzk_zkvm::solana_squared::evidence::{Proof, StepChain};
use panzk_zkvm::solana_squared::step::child::{self, ChildLeg, Code, Settles};
use panzk_zkvm::solana_squared::step::claims::Claim;
use panzk_zkvm::solana_squared::step::closing::{ProvenKey, ProvenLeg};
use panzk_zkvm::solana_squared::step::span::recursive::Discharge;
use panzk_zkvm::solana_squared::step::{Batch, Ledger, Moves, Root, Signature, StepLeg, Transaction, chain, narrow, wide};
use panzk_zkvm::solana_squared::{Account, NATIVE, VkAccount, net};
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
/// Bytes of a state that a node reads: any that came. A ledger grows with whatever is done in it and nobody makes it smaller, so with a limit here the network would come to a state that no node reads again,
/// and with one on what is done nobody would get out of a full ledger. Whoever takes the bytes from somebody bounds them there.
const MOST: usize = u32::MAX as usize;

/// What is asked of an account that comes under the key `vk` with the commitment `commitment`, by whatever act. The key of a ledger inside is public, and whoever makes an account says what is in it: under
/// that key it is a ledger of nothing, for the state of any other nobody has shown, and a node could not read its own state again with it ([`Kept::hold`]).
pub(crate) fn may_begin(code: &Code, vk: &Root, commitment: &Root) -> Result<(), String> {
    if *vk == code.vk() && *commitment != Ledger::default().root() {
        return Err("a ledger inside this one begins with nothing in it: its account has the root of the empty ledger".into());
    }
    Ok(())
}

/// The same of the account at `key`, whose holder gives it the key `next`.
pub(crate) fn may_become(code: &Code, ledger: &Ledger, key: &Root, next: &Root) -> Result<(), String> {
    let commitment = ledger.get(key).and_then(Account::as_vk).and_then(|v| narrow(&v.commitment)).ok_or("no account of a key")?;
    may_begin(code, next, &commitment)
}

/// Whether the account `v` at `key` came under its key, that of a ledger, with what it has now: no batch of a ledger there was ever settled. Its count is then where [`Batch::create`] or a change of key left
/// it, and the change is among what `ledger` has done.
pub(crate) fn as_it_came(ledger: &Ledger, key: &Root, v: &VkAccount) -> bool {
    let changed = |n| narrow(&v.vk).is_some_and(|vk| ledger.is_done(&chain(&[*key, vk, [3, n, 0, 0]])));
    v.nonce == 0 || v.nonce.is_multiple_of(GENERATION) && (v.nonce - GENERATION..v.nonce).any(changed)
}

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

pub use panzk_zkvm::solana_squared::step::span::recursive::mosaic::program_salt;

/// Gains of a registered program and the one-time account signing the
/// opposite leg. The signer commits to both accounts in this order.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProgramPorts {
    pub asset: u64,
    pub lamports: i64,
    pub amount: i64,
    pub payer: Root,
    pub commitment: Root,
    pub auth_hex: String,
}

impl ProgramPorts {
    fn legs(&self, program: Root) -> Result<(Moves, StepLeg), String> {
        use panzk_zkvm::solana_squared::step::LIMIT;
        if self.payer == program || (self.asset == NATIVE && self.amount != 0)
            || [self.lamports, self.amount].iter().any(|n| n.unsigned_abs() >= LIMIT)
        {
            return Err("invalid program custody ports".into());
        }
        let moves = Moves { lamports: self.lamports, asset: self.asset, amount: self.amount };
        let opposite = Moves { lamports: -self.lamports, asset: self.asset, amount: -self.amount };
        let auth = authority(&self.auth_hex, None)?.0;
        Ok((moves, StepLeg { key: self.payer, commitment: self.commitment, moves: opposite, auth }))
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
    /// A transition already proved in the enclosing settlement.
    /// For a Surface call the terms are all four words of the Mosaic key.
    /// The account pins both those words and the verifier descriptor.
    Program {
        account: Root,
        descriptor: Root,
        terms: Root,
        commitment: Root,
        salt: Root,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        ports: Option<ProgramPorts>,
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
            Act::Settle(s) => Act::Settle(Box::new(Settle { proof_hex: Default::default(), ..*s })),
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
    pub proof_hex: crate::wire::HexBytes,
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
        Self::build(of, code, kept, entries, acts, false)
    }

    // An open proposal needs evidence for each claim. During replay of a
    // settlement, the enclosing ChildLeg instead requires the proof of
    // exactly these roots, action count and flows with an empty claim chain.
    fn build(of: &StepChain, code: &Code, kept: &Kept, entries: &[Entry], acts: &[Act], replay: bool) -> Result<Self, String> {
        let mut n = Next { batch: Batch::new(of.instance(), &kept.ledger), shown: vec![], after: kept.clone(), entries: entries.iter().map(Entry::crossing).collect() };
        for e in entries {
            n.batch.deposit_back(e.to, e.lamports, e.back).map_err(why)?;
        }
        if !n.batch.exits().is_empty() {
            return Err("the place of an address that lamports go down to is taken by another account there".into());
        }
        for (i, a) in acts.iter().enumerate() {
            if replay && let Act::Program { account, descriptor, terms, commitment, salt, ports } = a {
                let pair = ports.as_ref().map(|p| p.legs(*account)).transpose()?;
                let moves = pair.as_ref().map_or(Moves::default(), |(m, _)| *m);
                let key = ProvenKey { shapes: vec![*descriptor], terms: *terms, asset: moves.asset };
                let v = n.batch.ledger().get(account).and_then(Account::as_vk).ok_or("no program account")?;
                let registered = if ports.is_some() { key.bound_vk() } else { key.vk() };
                if v.vk != wide(&registered) {
                    return Err("the account is under another program".into());
                }
                if ports.is_some() {
                    let before = narrow(&v.commitment).ok_or("invalid program commitment")?;
                    if *salt != program_salt(*account, registered, before, *commitment, v.nonce, moves) {
                        return Err("payment for another program transition".into());
                    }
                }
                let mut legs = vec![StepLeg { key: *account, commitment: *commitment, moves, auth: panzk_zkvm::solana_squared::step::Auth::Claimed }];
                legs.extend(pair.map(|(_, payer)| payer));
                n.batch.transaction(&Transaction { salt: *salt, legs, ..Transaction::default() }).map_err(why)?;
                continue;
            }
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
                may_begin(code, vk, commitment)?;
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
                may_become(code, batch.ledger(), account, next)?;
                batch.change_key(*account, *next, by).map_err(why)
            }
            Act::Program { .. } => Err("submit a program call in a proved settlement".into()),
            Act::Settle(s) => s.run(of, code, batch, shown, below),
        }
    }
}

impl Settle {
    /// Make a settlement containing program calls, optionally alongside
    /// account openings and signed transfers. The caller supplies one
    /// registered program proof per call in order. Only the closed child
    /// travels up, and the parent verifies it under its own tree.
    pub fn prove_programs(&mut self, parent: &StepChain, code: &Code, kept: &Kept, proofs: &[ProvenLeg], entropy: impl FnMut() -> [u8; 32]) -> Result<(), String> {
        let keys = crate::core::tree_keys()?;
        if keys.digest() != code.tree {
            return Err("another tree of child proofs".into());
        }
        let of = child::below(parent, &self.account);
        let next = Next::build(&of, code, kept, &self.entries, &self.acts, true)?;
        if !next.shown.is_empty() {
            return Err("a nested settlement needs its own ledger proof".into());
        }
        if proofs.len() != next.claims().len() {
            return Err("one proof per program call is required".into());
        }
        let evidence = proofs.iter().zip(next.claims()).map(|(leg, claim)| {
            if matches!(claim, Claim::Leg { vk, .. } if *vk == leg.key.bound_vk()) {
                Discharge::Bound(leg)
            } else {
                Discharge::Program(leg)
            }
        }).collect::<Vec<_>>();
        let span = next.batch.proving_tape().prove_closed_child(crate::core::SPAN_ROOM, &keys, &evidence, entropy).map_err(why)?;
        span.holds()?;
        self.proof_hex = span.to_bytes().into();
        Ok(())
    }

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
        let next = Next::build(&child::below(of, &self.account), code, &kept, &self.entries, &self.acts, true)?;
        let settles = next.settles(self.account, self.number, self.touches());
        let (legs, words): (Vec<_>, Vec<_>) = self.with.iter().map(Word::leg).collect::<Result<Vec<_>, _>>()?.into_iter().unzip();
        let t = settles.transaction(next.after.ledger.root(), legs, self.fee)?;
        batch.transaction(&t).map_err(why)?;
        let acts = next.batch.proving_tape().told().map_err(why)?.acts;
        let leg = ChildLeg { code: *code, settles, acts, span: Arc::new(self.proof_hex.to_vec()) };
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
    /// Whether every ledger inside `ledger` is in the state that its account has, and each is known that has settled. An account that was put under their key with the root of something else is no ledger, and
    /// never will be: [`Settle::run`] takes no batch of it. No act makes one any more ([`may_begin`]), and a state that has one from before reads.
    pub fn hold(below: &Below, ledger: &Ledger, code: &Code) -> Result<(), String> {
        let (vk, nothing) = (code.digest(), wide(&Ledger::default().root()));
        for (k, kept) in below {
            let at = ledger.get(k).and_then(Account::as_vk).filter(|v| v.vk == vk).ok_or("a ledger below without its account")?;
            if at.commitment != wide(&kept.ledger.root()) {
                return Err("a ledger below in another state than its account has".into());
            }
            Self::hold(&kept.below, &kept.ledger, code)?;
        }
        let settled = |k: &Root, v: &VkAccount| v.vk == vk && v.commitment != nothing && !below.contains_key(k) && !as_it_came(ledger, k, v);
        if ledger.accounts().any(|(k, a)| a.as_vk().is_some_and(|v| settled(k, v))) {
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

    /// What `below` has that `was`, the same ledgers before, had not: what a batch did to them, and as long as that.
    pub fn write_changes(w: &mut BinWriter, below: &Below, was: &Below) {
        let changed: Vec<_> = below.iter().filter(|(k, kept)| was.get(*k) != Some(*kept)).collect();
        w.u32(changed.len() as u32);
        for (k, kept) in changed {
            // One that had not settled before was a ledger of nothing.
            let had = was.get(k).cloned().unwrap_or_default();
            w.root(k);
            w.u64(kept.batches);
            w.bytes(&kept.ledger.changes_since(&had.ledger));
            Self::write_changes(w, &kept.below, &had.below);
        }
    }

    /// The ledgers after it, from those before.
    pub fn read_changes(r: &mut BinReader<'_>, was: &Below) -> Option<Below> {
        let mut below = was.clone();
        for _ in 0..r.u32()? {
            let k = r.root()?;
            let had = was.get(&k).cloned().unwrap_or_default();
            let kept = Kept { batches: r.u64()?, ledger: had.ledger.with_changes(r.slice(MOST)?)?, below: Self::read_changes(r, &had.below)? };
            below.insert(k, Arc::new(kept));
        }
        Some(below)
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
        if !below.contains_key(first) && a.as_vk().is_some_and(|v| v.commitment != wide(&Ledger::default().root())) {
            return Err("no ledger is at that account: it was made with the root of one that nobody has shown".into());
        }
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

    /// Whoever had the ledgers inside before a batch has them after it with what it published of them, at any depth. That is as long as what was done, and not as the ledgers are; and it is of the state
    /// before and of no other.
    #[test]
    fn what_a_batch_did_to_the_ledgers_inside_is_as_long_as_what_it_did() {
        use dsig_binfield::BinZkProfile;
        let of = StepChain { id: [1; 50], profile: BinZkProfile::Everyday80, solana: None, floors: None };
        let code = Code { tree: [2; 4] };
        let open = |n: u64| Act::Open { vk: [n + 1, 0, 0, 0], commitment: [1, 0, 0, 0], number: 0 };
        let does = |kept: &Kept, acts: std::ops::Range<u64>| Next::of(&of, &code, kept, &[], &acts.map(open).collect::<Vec<_>>()).unwrap().after;
        let told = |now: &Below, was: &Below| {
            let mut w = BinWriter::new();
            Kept::write_changes(&mut w, now, was);
            w.finish()
        };
        let read = |b: &[u8], was: &Below| {
            let mut r = BinReader::new(b);
            Kept::read_changes(&mut r, was).filter(|_| r.is_empty())
        };
        let with = |inner: &Kept, outer: &Kept| -> Below { [([5; 4], Arc::new(Kept { below: [([6; 4], Arc::new(inner.clone()))].into(), ..outer.clone() })), ([7; 4], Arc::new(outer.clone()))].into() };
        let (inner, outer) = (does(&Kept::default(), 0..300), does(&Kept::default(), 0..5));
        let was = with(&inner, &outer);
        let first = told(&was, &Below::new());
        assert_eq!(read(&first, &Below::new()).unwrap(), was);
        // One batch of the ledger that is inside the first one, and nothing else.
        let now = with(&does(&inner, 300..303), &outer);
        let then = told(&now, &was);
        assert!(then.len() < 2_000 && first.len() > 60_000, "{} bytes after {}", then.len(), first.len());
        let after = read(&then, &was).unwrap();
        assert_eq!(after, now);
        assert_eq!(after[&[5; 4]].below[&[6; 4]].ledger.to_snapshot_bytes(), now[&[5; 4]].below[&[6; 4]].ledger.to_snapshot_bytes());
        assert_eq!(told(&now, &now), 0u32.to_le_bytes());
        // On another state, once more on its own, cut short or with something after it, it is nothing.
        let other = with(&does(&inner, 303..304), &outer);
        assert!(read(&then, &other).is_none() && read(&then, &now).is_none() && read(&then, &Below::new()).is_none());
        assert!(read(&then[..then.len() - 1], &was).is_none() && read(&[&then[..], &[0]].concat(), &was).is_none());
    }

    #[test]
    fn a_program_only_replays_under_the_enclosing_child_proof() {
        use dsig_binfield::BinZkProfile;
        use panzk_zkvm::solana_squared::step::home_of;
        let of = StepChain { id: [1; 50], profile: BinZkProfile::Everyday80, solana: None, floors: None };
        let code = Code { tree: [2; 4] };
        let (descriptor, terms, before, commitment) = ([3; 4], [4; 4], [5; 4], [6; 4]);
        let vk = ProvenKey { shapes: vec![descriptor], terms, asset: NATIVE }.vk();
        let account = home_of(&vk, None, &before, 0);
        let open = Act::Open { vk, commitment: before, number: 0 };
        let call = |descriptor, terms| Act::Program { account, descriptor, terms, commitment, salt: [7; 4], ports: None };
        let kept = Kept::default();
        let replay = |a| Next::build(&of, &code, &kept, &[], &[open.clone(), a], true);
        assert!(Next::of(&of, &code, &kept, &[], &[open.clone(), call(descriptor, terms)]).is_err());
        assert!(replay(call([0; 4], terms)).is_err());
        assert!(replay(call(descriptor, [0; 4])).is_err());
        let n = replay(call(descriptor, terms)).unwrap();
        assert_eq!(n.batch.claims().len(), 1);
        assert!(matches!(&n.batch.claims()[0], Claim::Leg { vk: k, commitment: c, moves, .. }
            if *k == vk && *c == commitment && *moves == Moves::default()));
        assert_eq!(n.after.ledger.get(&account).unwrap().as_vk().unwrap().commitment, wide(&commitment));
    }

    #[test]
    fn program_gains_are_the_signed_accounts_debits() {
        use dsig_binfield::BinZkProfile;
        use panzk_zkvm::solana_squared::{VkAccount, step::{Keys, tx_of}};
        let of = StepChain { id: [1; 50], profile: BinZkProfile::Everyday80, solana: None, floors: None };
        let code = Code { tree: [2; 4] };
        let (descriptor, terms, asset) = ([3; 4], [4; 4], 17);
        let (account, payer, commitment) = ([5; 4], [6; 4], [8; 4]);
        let owner = Keys::new([31; 32]);
        let vk = ProvenKey { shapes: vec![descriptor], terms, asset }.bound_vk();
        let at = |vk, port| Account::Vk(VkAccount { vk: wide(&vk), floor: None, commitment: wide(&[9; 4]), nonce: 0, port });
        let ledger = Ledger::genesis(vec![(account, at(vk, vec![])), (payer, at(owner.vk(), vec![(NATIVE, 0), (asset, 11)]))], &[vk, owner.vk()]).unwrap();
        let kept = Kept { ledger, ..Kept::default() };
        let entries = [Entry { to: payer, lamports: 30, back: [10; 4] }];
        let n = Next::of(&of, &code, &kept, &entries, &[]).unwrap();
        let payment = |post, amount| program_salt(account, vk, [9; 4], post, 0, Moves { lamports: 12, asset, amount });
        let salt = payment(commitment, 8);
        let tx = tx_of(&salt, &[], [account, payer].into_iter());
        let m = n.batch.leg_digest(&tx, &payer, &commitment, &Moves { lamports: -12, asset, amount: -8 }).unwrap();
        let auth_hex = hex::encode(owner.sign(0, &m).unwrap().to_bytes());
        let call = |amount| Act::Program {
            account, descriptor, terms, commitment, salt: payment(commitment, amount),
            ports: Some(ProgramPorts { asset, lamports: 12, amount, payer, commitment, auth_hex: auth_hex.clone() }),
        };
        let replay = |amount| Next::build(&of, &code, &kept, &entries, &[call(amount)], true);
        let n = replay(8).unwrap();
        n.batch.run().unwrap();
        let holds = |a| n.after.ledger.get(&a).unwrap().holds();
        assert_eq!((net(&holds(account), NATIVE), net(&holds(account), asset)), (12, 8));
        assert_eq!((net(&holds(payer), NATIVE), net(&holds(payer), asset)), (18, 3));
        assert!(matches!(n.claims(), [Claim::Leg { moves, .. }] if *moves == Moves { lamports: 12, asset, amount: 8 }));
        let mut changed = call(8);
        let Act::Program { commitment: post, .. } = &mut changed else { unreachable!() };
        *post = [22; 4];
        let replay_changed = |act| Next::build(&of, &code, &kept, &entries, &[act], true);
        assert!(replay_changed(changed.clone()).is_err());
        let Act::Program { salt, .. } = &mut changed else { unreachable!() };
        *salt = payment([22; 4], 8);
        assert!(replay_changed(changed).unwrap().batch.run().is_err());
        assert!(replay(7).unwrap().batch.run().is_err());
        assert!(replay(12).is_err());
        assert!(replay(i64::MIN).is_err());

        let refund = Moves { lamports: -3, asset, amount: -5 };
        let post = [23; 4];
        let salt = program_salt(account, vk, commitment, post, 1, refund);
        let tx = tx_of(&salt, &[], [account, payer].into_iter());
        let m = n.batch.leg_digest(&tx, &payer, &commitment, &Moves { lamports: 3, asset, amount: 5 }).unwrap();
        let ports = ProgramPorts { payer, commitment, lamports: -3, asset, amount: -5, auth_hex: hex::encode(owner.sign(1, &m).unwrap().to_bytes()) };
        let out = Act::Program { account, descriptor, terms, commitment: post, salt, ports: Some(ports) };
        let back = Next::build(&of, &code, &n.after, &[], &[out], true).unwrap();
        back.batch.run().unwrap();
        let holds = |a| back.after.ledger.get(&a).unwrap().holds();
        assert_eq!((net(&holds(account), NATIVE), net(&holds(account), asset)), (9, 3));
        assert_eq!((net(&holds(payer), NATIVE), net(&holds(payer), asset)), (21, 8));
    }

    /// In a ledger inside, too, nobody comes under the key of one with the root of something else. A state that has such accounts from before reads; one that leaves out a ledger that settled does not,
    /// also where its count is that of a change of key.
    #[test]
    fn nobody_makes_a_ledger_inside_that_has_something_in_it() {
        use dsig_binfield::BinZkProfile;
        use panzk_zkvm::solana_squared::step::{Keys, home_of};
        let of = StepChain { id: [1; 50], profile: BinZkProfile::Everyday80, solana: None, floors: None };
        let code = Code { tree: [2; 4] };
        let (owner, junk) = (Keys::new([31; 32]), [7, 0, 0, 0]);
        let mine = home_of(&owner.vk(), None, &junk, 0);
        let open = |vk, commitment| Act::Open { vk, commitment, number: 0 };
        let kept = Next::of(&of, &code, &Kept::default(), &[], &[open(owner.vk(), junk), open(code.vk(), Ledger::default().root())]).unwrap().after;
        let by = owner.changes(&mine, &code.vk(), 0, &of.instance()).unwrap();
        let change = Act::ChangeKey { account: mine, next: code.vk(), auth_hex: hex::encode(by.to_bytes()) };
        for replay in [false, true] {
            for act in [open(code.vk(), junk), change.clone()] {
                let e = Next::build(&of, &code, &kept, &[], &[act], replay).err().unwrap();
                assert!(e.contains("begins with nothing in it"), "{e}");
            }
        }

        let mut b = Batch::new(of.instance(), &kept.ledger);
        let made = b.create(code.vk(), None, junk, 0).unwrap();
        b.change_key(mine, code.vk(), by).unwrap();
        Kept::hold(&Below::new(), b.ledger(), &code).unwrap();
        for at in [made, mine] {
            assert!(Kept::find(b.ledger(), &Below::new(), &of, &code, &[at]).is_err());
        }
        // Batches of one that came by a change of key: its count is the first of a generation again after so many, and no change is what brought it there.
        for n in 1..=GENERATION {
            let leg = StepLeg { key: mine, commitment: [8, n, 0, 0], moves: Moves::default(), auth: panzk_zkvm::solana_squared::step::Auth::Claimed };
            b.transaction(&Transaction { salt: [n, 0, 0, 0], legs: vec![leg], ..Transaction::default() }).unwrap();
            if [1, GENERATION - 1, GENERATION].contains(&n) {
                assert_eq!(b.ledger().get(&mine).unwrap().as_vk().unwrap().nonce, GENERATION + n);
                assert!(Kept::hold(&Below::new(), b.ledger(), &code).is_err(), "{n} batches after a change of key");
            }
        }
        for nonce in [1, 5, GENERATION - 1, GENERATION, GENERATION + 1, 2 * GENERATION] {
            let v = VkAccount { vk: code.digest(), floor: None, commitment: wide(&junk), port: vec![], nonce };
            let l = Ledger::genesis(vec![([5; 4], Account::Vk(v))], &[code.vk()]).unwrap();
            assert!(Kept::hold(&Below::new(), &l, &code).is_err(), "{nonce} batches of a ledger whose state is not there");
        }
    }

    /// Use the installed market descriptor as a state-only program: the
    /// requested price goes unfilled, so neither custody port may move.
    #[test]
    #[ignore = "proves child, parent closing span, and L1 root (~4 min); run via heavy gate"]
    fn a_program_proof_settles_in_the_parent() {
        use dsig_binfield::BinZkProfile;
        use panzk_zkvm::solana_squared::{fission::{Ask, Pool, PoolKey, Rate, Terms}, fission_child};
        use panzk_zkvm::solana_squared::step::{LIMIT, home_of, l1::Opening1};
        let of = StepChain { id: [1; 50], profile: BinZkProfile::Everyday80, solana: None, floors: None };
        let keys = crate::core::tree_keys().unwrap();
        let code = Code { tree: keys.digest() };
        let shape = crate::core::proved_pool_shape().unwrap();
        let rate = Rate { parts: 0, cap: LIMIT };
        let pool = Pool { lamports: 1_000_000, tokens: 1_000_000, fees: 0, withheld: 0 };
        let rule = PoolKey { terms: Terms { fee: rate, transfer: rate }, asset: NATIVE };
        let ask = Ask { sell: false, amount: 1_000, least: 100_000 };
        let (out, proof) = fission_child::prove(&rule, &pool, &[ask], [11; 32]).unwrap();
        assert_eq!(out.gained, [0, 0]);
        let descriptor = shape.digest();
        let key = fission_child::key_of(&rule, descriptor);
        let (terms, vk, commitment) = (key.terms, key.vk(), pool.commitment());
        let leg = ProvenLeg { key, shape: (*shape).clone(), proof };
        let kept = Kept::default();
        let mut parent = Batch::new(of.instance(), &Ledger::default());
        parent.register(code.vk()).unwrap();
        let account = parent.create(code.vk(), None, kept.ledger.root(), 0).unwrap();
        let acts = vec![
            Act::Open { vk, commitment, number: 0 },
            Act::Program { account: home_of(&vk, None, &commitment, 0), descriptor, terms, commitment, salt: [7; 4], ports: None },
        ];
        let mut s = Settle { account, number: 0, entries: vec![], acts, with: vec![], at: 0, fee: 0, proof_hex: Default::default() };
        assert!(s.prove_programs(&of, &code, &kept, &[], || panic!("missing evidence")).is_err());
        // The key, terms and proof are still correct. Only the post-state named
        // by the ledger changes, so the in-book comparison must reject it.
        let mut wrong_post = s.clone();
        let Act::Program { commitment: post_c, .. } = &mut wrong_post.acts[1] else { unreachable!() };
        post_c[0] ^= 1;
        let mut seed = 20;
        assert!(wrong_post.prove_programs(&of, &code, &kept, std::slice::from_ref(&leg), || { seed += 1; [seed; 32] }).is_err());
        assert!(wrong_post.proof_hex.is_empty());
        // Mirror image: mutate only the account's pre-state commitment while
        // keeping the valid proof and unchanged post-state.
        let mut bad_pre_com = commitment;
        bad_pre_com[0] ^= 1;
        let bad_pre_account = home_of(&vk, None, &bad_pre_com, 0);
        let mut wrong_pre = Settle {
            acts: vec![
                Act::Open { vk, commitment: bad_pre_com, number: 0 },
                Act::Program { account: bad_pre_account, descriptor, terms, commitment, salt: [7; 4], ports: None },
            ],
            ..s.clone()
        };
        assert!(wrong_pre.prove_programs(&of, &code, &kept, std::slice::from_ref(&leg), || { seed += 1; [seed; 32] }).is_err());
        assert!(wrong_pre.proof_hex.is_empty());

        let mut n = 12;
        s.prove_programs(&of, &code, &kept, &[leg], || { n += 1; [n; 32] }).unwrap();
        let mut proofs = vec![];
        let mut ledgers = Below::new();
        s.run(&of, &code, &mut parent, &mut proofs, &mut ledgers).unwrap();
        let [Proof::Child(child)] = proofs.as_slice() else { panic!("expected the enclosing proof alone") };
        let claim = parent.claims().last().unwrap();
        let by = child.below(&keys, &of.instance(), claim).unwrap();
        assert!(by.span.claims.is_empty());
        by.span.holds().unwrap();
        let mut other = claim.clone();
        let Claim::Leg { commitment, .. } = &mut other else { panic!("expected a leg") };
        commitment[0] ^= 1;
        assert!(child.below(&keys, &of.instance(), &other).and_then(|l| l.span.holds()).is_err());
        let inside = crate::core::taken_in(&proofs).collect::<Vec<_>>();
        let span = crate::core::prove_span(&parent.proving_tape(), crate::core::SPAN_ROOM, &inside, false).unwrap();
        assert!(span.claims.is_empty());
        span.holds().unwrap();
        // Close all the way to the L1 root proof over the parent span: zero claims remain.
        let sem_vm = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm/artifacts/sem_vm"));
        let root_book = panzk_zkvm::solana_squared::step::fold::FoldBook::read_root(sem_vm, &keys).unwrap();
        let root_proof = root_book.prove_l1(&of.instance(), &keys, &span, Opening1::EVERYDAY, [44; 32]).unwrap();
        assert_eq!(root_proof.statement.outs[1..5], [0; 4]);
        root_proof.verify().unwrap();
    }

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
