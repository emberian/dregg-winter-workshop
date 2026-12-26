// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a party gives in a step, in an account that the proof of a batch lets go (Lean `SolanaSquaredBook/CrossRootPanel`, `CrossRootPanelSound`).
//!
//! The legs of [`super::LaneLeg`] are claims, which stakers check before they sign: a vault that takes a proof alone does not settle them. An account of this kind has a key that is a program
//! ([`crate::solana_squared::step::closed::program`]), and the closed step book runs it on each of the account's legs. So the proof of the batch has read the arbiters' word, and leaves nobody a claim. Whoever makes that proof
//! has the account pay by a certificate of its own panel or not at all (Lean `panel_leg_of_closed_batch`, `rogue_prover_cannot_forge_atomic_commit_without_l_arbiters`).
//!
//! **An arbiter's word is a seal.** For each step an arbiter makes a tree of one-time keys, whose root is in the terms ([`super::Arbiter::seals`]). When its book has what it accepts in a view, and its stakers have certified a
//! state with that entry, whoever keeps the tree seals the entry with the one-time key whose number is the view ([`seal`]). A seal is of the step, the view, the outcome and the arbiter's place, so none counts at
//! two places. `l` seals of one outcome in one view are a [`Certificate`], and any two certificates of a panel for a step are of one outcome (Lean `inbook_panel_cert_implies_panel_agrees`).
//!
//! **What is trusted beyond the books**: who keeps the tree. One that seals what its book does not have is an arbiter off the rules, like one whose stakers are. Two seals of one view give the one-time key away
//! (Lean `one_seal_a_view`). A conviction stands for no seal here, so an arbiter that is convicted counts among the `m - l` that may be gone.

use super::book::{Book, Entry, Outcome, Place, Record, place_key};
use super::{Arbiter, Party, Terms};
use crate::solana_squared::step::closed::Shown;
use crate::solana_squared::step::closed::program::{Lane, PANEL, PANEL_SEATS, ProgramKey};
use crate::solana_squared::step::{Keys, Moves, Root, Signature, ZERO, h, narrow, sig_ok};
use crate::solana_squared::{LegStatement, NATIVE};

/// Places of a panel, at most.
pub const SEATS: usize = PANEL_SEATS;

/// The account's commitment until it has paid, and after.
pub const OPEN: Root = [1, 0, 0, 0];
pub const DONE: Root = [2, 0, 0, 0];

/// The last word of what is sealed before the place (Lean `tag`).
const TAG: Root = [21, 0, 0, 0];

fn word(x: u64) -> Root {
    [x, 0, 0, 0]
}

fn code(o: Outcome) -> u64 {
    match o {
        Outcome::Commit => 1,
        Outcome::Fail => 2,
    }
}

/// The panel as an account's key has it: the arbiters' trees for the step, in their order, and how many of them decide.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sealers {
    pub answers: u64,
    pub trees: Vec<Root>,
}

impl Sealers {
    /// Any two decisions share an arbiter, and no tree is at two places.
    pub fn sound(&self) -> bool {
        let (m, l) = (self.trees.len(), self.answers);
        (1..=SEATS).contains(&m) && l <= m as u64 && (m as u64) < 2 * l && (1..m).all(|i| !self.trees[..i].contains(&self.trees[i]))
    }

    fn seat(&self, i: usize) -> Root {
        self.trees.get(i).copied().unwrap_or(ZERO)
    }

    /// Lean `rootAt`.
    pub fn root(&self) -> Root {
        (0..SEATS).fold(h(word(self.trees.len() as u64), word(self.answers)), |r, i| h(r, self.seat(i)))
    }
}

/// What the arbiter at `seat` seals (Lean `sealD`).
pub fn sealed(step: &Root, view: u32, outcome: Outcome, seat: u32) -> Root {
    h(h(*step, h(word(view.into()), h(word(code(outcome)), TAG))), word(seat.into()))
}

/// The seal of the arbiter number `me`, whose tree for this step is `keys`, of what its `book` has that it accepts in `view`. A book that has nothing there is not sealed. The caller has seen a certified
/// statement of a state with that book.
pub fn seal(terms: &Terms, book: &Book, keys: &Keys, me: u32, view: u32) -> Result<Seal, String> {
    let a = terms.panel.arbiters.get(me as usize).ok_or("no such arbiter")?;
    if a.seals != keys.vk() {
        return Err("not the arbiter's tree for this step".into());
    }
    let id = terms.id();
    let Some(Record { entry: Entry::Vote(outcome), .. }) = book.get(&place_key(&id, Place::Accept(view))).and_then(Record::from_bytes) else {
        return Err("the arbiter's book has not accepted anything in that view".into());
    };
    let signature = keys.sign(view.into(), &sealed(&id, view, outcome, me)).ok_or("a view that the tree has no key for")?;
    Ok(Seal { seat: me, outcome, view, signature })
}

/// The word of one arbiter.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Seal {
    pub seat: u32,
    pub outcome: Outcome,
    pub view: u32,
    pub signature: Signature,
}

/// That enough arbiters accepted one outcome in one view (Lean `PanelCert`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Certificate {
    pub sealers: Sealers,
    pub view: u32,
    pub outcome: Outcome,
    /// By their places, each once.
    pub seals: Vec<(u32, Signature)>,
}

impl Certificate {
    /// Of those of `seals` that are of `outcome` in `view`.
    pub fn of(sealers: Sealers, view: u32, outcome: Outcome, seals: &[Seal]) -> Self {
        let mut of: Vec<_> = seals.iter().filter(|s| (s.view, s.outcome) == (view, outcome)).map(|s| (s.seat, s.signature.clone())).collect();
        of.sort_by_key(|s| s.0);
        of.dedup_by_key(|s| s.0);
        Certificate { sealers, view, outcome, seals: of }
    }

    /// That it is one, of the panel with this root and for this step.
    pub fn check(&self, root: &Root, step: &Root) -> Result<(), String> {
        let s = &self.sealers;
        if !s.sound() {
            return Err("a panel whose decisions need not agree".into());
        }
        if s.root() != *root {
            return Err("another panel's certificate".into());
        }
        if self.seals.windows(2).any(|w| w[0].0 >= w[1].0) {
            return Err("an arbiter twice, or out of its order".into());
        }
        for (seat, signature) in &self.seals {
            let tree = s.trees.get(*seat as usize).ok_or("no such arbiter")?;
            if !sig_ok(tree, self.view.into(), &sealed(step, self.view, self.outcome, *seat), signature) {
                return Err(format!("arbiter {seat}: not its seal of this outcome in this view"));
            }
        }
        if (self.seals.len() as u64) < s.answers {
            return Err(format!("{} arbiters of the {} that it takes", self.seals.len(), s.answers));
        }
        Ok(())
    }
}

/// What the key of such an account says (Lean `CrossRoot.Terms`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PanelTerms {
    /// The panel ([`Sealers::root`]).
    pub root: Root,
    /// The step's name.
    pub step: Root,
    /// The trees of one-time keys of who has it on a commit and who has it on a fail.
    pub payee: Root,
    pub payer: Root,
    /// What the payee has.
    pub lamports: u64,
    pub asset: u64,
    pub amount: u64,
}

impl PanelTerms {
    pub fn key(&self) -> ProgramKey {
        ProgramKey { program: PANEL, asset: self.asset, tape: vec![self.root, self.step, self.payee, self.payer, word(self.lamports), word(self.amount)] }
    }

    /// The account's key (Lean `panelKey`).
    pub fn vk(&self) -> Root {
        self.key().vk().expect("the tape has the program's words")
    }
}

impl Terms {
    /// The panel, as the keys of accounts have it: `None` for one with more arbiters than such a key has places, or with a tree at two of them.
    pub fn sealers(&self) -> Option<Sealers> {
        let s = Sealers { answers: self.panel.answers.into(), trees: self.panel.arbiters.iter().map(|a: &Arbiter| a.seals).collect() };
        s.sound().then_some(s)
    }

    /// The key of the account of party `i`, if the party is one whose account a proof lets go.
    pub fn proven(&self, i: usize) -> Option<PanelTerms> {
        let p: &Party = self.parties.get(i)?;
        let [payee, payer] = p.trees?;
        let (lamports, amount) = if p.asset == NATIVE { (p.amount, 0) } else { (0, p.amount) };
        Some(PanelTerms { root: self.sealers()?.root(), step: self.id(), payee, payer, lamports, asset: p.asset, amount })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PanelMove {
    /// Anybody adds to it.
    Fund,
    /// The payee takes it on a commit, or the payer on a fail: whose tree signs the leg's digest.
    Take { certificate: Certificate, signature: Signature },
    /// The payer takes what was there beyond that.
    Rest { signature: Signature },
}

/// A leg of such an account.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PanelLeg {
    pub terms: PanelTerms,
    pub action: PanelMove,
}

impl PanelLeg {
    /// The words that the program reads of it (Lean `CrossRoot.message`).
    pub fn message(&self) -> Vec<Root> {
        let mut m = vec![ZERO; 5 + 3 * SEATS];
        match &self.action {
            PanelMove::Fund => {}
            PanelMove::Rest { signature } => m[4] = word(signature.nonce),
            PanelMove::Take { certificate: c, signature } => {
                m[..5].copy_from_slice(&[word(c.sealers.trees.len() as u64), word(c.sealers.answers), word(c.view.into()), word(code(c.outcome)), word(signature.nonce)]);
                (0..SEATS).for_each(|i| m[5 + i] = c.sealers.seat(i));
                for (seat, _) in &c.seals {
                    let i = *seat as usize;
                    if i < SEATS {
                        m[5 + SEATS + i] = word(1);
                        m[5 + 2 * SEATS + i] = sealed(&self.terms.step, c.view, c.outcome, *seat);
                    }
                }
            }
        }
        m
    }

    /// The signatures that the program asks for.
    pub fn signatures(&self) -> Vec<Signature> {
        match &self.action {
            PanelMove::Fund => vec![],
            PanelMove::Rest { signature } => vec![signature.clone()],
            PanelMove::Take { certificate, signature } => certificate.seals.iter().map(|s| s.1.clone()).chain([signature.clone()]).collect(),
        }
    }

    /// Whether the account lets go the leg `st`, whose digest is `leg`. What the program takes is taken, and nothing else: the proof of the batch says the same of it.
    pub fn check(&self, st: &LegStatement, leg: &Root) -> Result<(), String> {
        if let PanelMove::Take { certificate, .. } = &self.action {
            certificate.check(&self.terms.root, &self.terms.step)?;
        }
        let (before, after) = narrow(&st.before).zip(narrow(&st.after)).ok_or("not the account's states")?;
        let at = |i: usize| st.deltas.get(i).map_or((NATIVE, 0), |d| (d.asset, d.delta));
        if st.deltas.len() > 2 || at(0).0 != NATIVE {
            return Err("more than lamports and one asset".into());
        }
        let moves = Moves { lamports: at(0).1, asset: at(1).0, amount: at(1).1 };
        let lane = Lane::of(&self.terms.key(), &before, &after, leg, &moves, &self.message(), &self.signatures());
        lane.map(drop).ok_or_else(|| "the account's program does not take the leg: its states, what it pays, or who signs".into())
    }
}

/// What shows such a leg to the closed step book.
impl From<&PanelLeg> for Shown {
    fn from(l: &PanelLeg) -> Self {
        Shown::Program { key: l.terms.key(), message: l.message(), signatures: l.signatures() }
    }
}
