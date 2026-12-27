// SPDX-License-Identifier: AGPL-3.0-or-later
//! Cells where providers meet a demand together and tell nobody their plants (Lean `PanZk.Zkvm.ShieldedDispatch`, `DispatchShares`, `DispatchCircuit`).
//!
//! Somebody asks for energy, or for hours of machines, on so many buses over so many periods, and pays in what it is worth at the highest price it
//! would take ([`CellKey`]). A leg of the cell's account is one [`Move`]:
//!
//! * [`Move::Enroll`]: a provider comes in with a sealed plant and a credential of the cell's issuer, once. Who it is stays its own;
//! * [`Move::Clear`]: prices; of each provider, a proof that its plan is one its plant can run, with a bound on what the plant could cost at the
//!   prices, and that a shielded note of its own is worth the plan at the prices; and of each piece of the plans, a proof by one custodian of its sum. The sums
//!   serve the demand, and the plans cost no more than `epsilon` over the bounds. The leg makes all the notes;
//! * [`Move::Exit`]: a note's lamports to an address above;
//! * [`Move::Refund`]: what the asker did not spend, or all of it when nobody cleared the cell before its deadline. Anybody makes this leg: it pays
//!   the asker.
//!
//! So the demand is served to the unit at less than `epsilon` over the least cost, nobody would rather have run otherwise at the prices, and the
//! notes add up to what the demand is worth (Lean `accepted_dispatch`, `Dispatched.conserves`).
//!
//! **Whom to trust for what**, and what is seen, is [`LEAKAGE`]. The receiver's checks need nobody. The cell's key says how many custodians there are and how many
//! of them are enough, any `threshold` of any `seats` ([`Committee`]). They are trusted for privacy: `threshold` of them together learn the plans, and fewer see the same
//! whatever the plans are (Lean `fewer_see_nothing`). They cannot stop a clearing for which `threshold` of them do their part, by silence or by wrong sums
//! (`any_t_custodians_clear`). A provider can: one that enrolled and then sends no certificate, or no pieces, leaves the cell without a clearing, and the ask goes back.
//!
//! What the issuer revoked since the word that an enrolment carries is not checked here: a cell is of one era of its issuer.

use std::fmt;
use std::sync::Arc;

use dreggference_wire::pool5::{POOL5_QUAD_DEPTH, SparsePool5Tree};
use dsig_binfield::BinZkProfile;
use dsig_dark_coord::dark_dispatch::{self, Balance, MAX_DEMAND, MAX_PRICE, PlanCertificate, circuits_digest, room};
pub use dsig_dark_coord::dark_dispatch::{Committee, Shape};
use dsig_solana_wire::ledger_run::Crossing;

use super::credentials::{Admission, ScopedActionBook, Standing, Venue, claim, scope_id};
use super::routed_nullifiers::{Block, RoutedArchive, closing, cover};
use super::shielded_amm::{LADDER, Opening, Routed, View};
use super::shielded_note::{Hash, Owned, Spending, exit_binding, exit_notes, note_asset, scope};
use super::shielded_spend::{Spend, spend_circuit};
use super::step::{Root, short, wide};
use super::{Delta, Digest, Key, LegStatement, NATIVE};
use crate::bushel_host::digest50;
use crate::uniform_blind_vc::IssuerEraHeartbeat;

/// What is seen of a cell, by the template of `degg-research/docs/PRIVACY_MODES.md` §5. Against as many of its custodians as clear it a cell is *shielded*, not dark.
pub const LEAKAGE: [(&str, &str); 17] = [
    ("Market identity", "public"),
    ("Batch cadence", "public"),
    ("Participant count", "exact"),
    ("Arrival timing", "exact, of an enrolment"),
    ("Order side", "public: everybody sells"),
    ("Limit", "hidden: the plant, its steps and its costs are sealed; as many custodians as clear the cell learn a plan, and how far it is from its bound"),
    ("Quantity", "hidden, but for what the demand says of them all; as many custodians as clear the cell learn it"),
    ("Cancellation", "none"),
    ("Clearing price", "public, of each period and bus"),
    ("Aggregate volume", "public, of each period and bus"),
    ("Aggregate gap", "public: how far all plans together are from their bounds, at most `epsilon`"),
    ("Individual fill", "recipient-only"),
    ("Account identity", "credentialed: one tag a credential a cell; the issuer can compute it"),
    ("Position", "recipient-only"),
    ("Settlement graph", "shielded: which note is of which provider is seen, and its amount is not; what a note is spent for above is seen, and which note is not"),
    ("Failure", "public type"),
    ("Regulatory access", "none"),
];

/// What a cell is under.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CellKey {
    pub shape: Shape,
    /// How many custodians there are, and how many of them are enough.
    pub committee: Committee,
    /// Of each bus in the first period, then of each in the next.
    pub demand: Vec<u16>,
    /// Lamports over the least cost that a clearing may be.
    pub epsilon: u32,
    /// The highest price a unit may have.
    pub cap: u16,
    pub policy: Venue,
    /// The issuer's era.
    pub era: u64,
    /// Where what is not spent goes.
    pub asker: Root,
    /// Providers come in before this slot.
    pub freezes: u64,
    /// The cell is cleared before this one or not at all.
    pub deadline: u64,
    /// Slots of a nullifier epoch.
    pub epoch_slots: u64,
}

/// The demand at `prices` (Lean `revenue`).
pub fn revenue(demand: &[u16], prices: &[u16]) -> i64 {
    demand.iter().zip(prices).map(|(d, p)| i64::from(*d) * i64::from(*p)).sum()
}

impl CellKey {
    pub fn digest(&self) -> Digest {
        let demand: Vec<u8> = self.demand.iter().flat_map(|d| d.to_le_bytes()).collect();
        let asker: Vec<u8> = self.asker.iter().flat_map(|w| w.to_le_bytes()).collect();
        let sizes = [self.shape.periods, self.shape.buses, self.committee.threshold.into(), self.committee.seats.into()].map(u64::from);
        let n = [self.epsilon.into(), self.cap.into(), self.era, self.freezes, self.deadline, self.epoch_slots];
        let n: Vec<u8> = sizes.into_iter().chain(n).flat_map(u64::to_le_bytes).collect();
        // A shape that has no circuits is not sound.
        let circuits = [&spend_circuit().digest50()[..], &circuits_digest(self.shape, self.committee).unwrap_or([0; 50])].concat();
        digest50(b"solana-squared.vk.dispatch/v2", &[&circuits, &demand, &n, &asker, &self.policy.digest()])
    }

    pub fn sound(&self) -> bool {
        self.committee.sound()
            && circuits_digest(self.shape, self.committee).is_some()
            && self.demand.len() == self.shape.cells()
            && self.demand.iter().all(|d| *d < MAX_DEMAND)
            && (1..=MAX_PRICE).contains(&self.cap)
            && self.budget() > 0
            && self.freezes < self.deadline
            && self.epoch_slots != 0
            && self.policy.policy.association.is_none()
    }

    /// What the asker pays in (Lean `Cell.budget`).
    pub fn budget(&self) -> i64 {
        revenue(&self.demand, &vec![self.cap; self.demand.len()])
    }

    fn epoch(&self, slot: u64) -> u64 {
        slot / self.epoch_slots.max(1)
    }

    /// The dispatch that `prices` clear, in the cell at `scope`.
    pub fn market(&self, scope: &Hash, prices: Vec<u16>) -> dark_dispatch::Market {
        dark_dispatch::Market { shape: self.shape, epoch: epoch_of(scope), prices, demand: self.demand.clone(), epsilon: self.epsilon, asset: note_asset(NATIVE) }
    }
}

/// The epoch that a cell's seals name: two words of its scope, so a seal is of one cell.
pub fn epoch_of(scope: &Hash) -> [u64; 2] {
    std::array::from_fn(|i| u64::from_le_bytes(scope[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

/// The scope in which a credential enrols once.
pub fn enrol_scope(key: &CellKey, scope: &Hash) -> Hash {
    scope_id(&key.policy.policy.venue, b"dispatch", epoch_of(scope)[0])
}

/// What an enrolment's presentation is for: this cell, this plant.
pub fn enrol_subject(scope: &Hash, plant: &Digest) -> Hash {
    digest50(b"solana-squared.dispatch-enrol/v1", &[scope, plant])[..32].try_into().expect("32 bytes")
}

/// Where a cell is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Phase {
    /// The ask is not paid in.
    Unpaid,
    Open,
    /// The providers have their notes, and this goes back to the asker.
    Cleared { back: i64 },
    /// It was not answered, and went back.
    Dead,
}

/// A cell's state as its receiver needs it.
#[derive(Clone, Debug)]
pub struct State {
    /// The notes of credits.
    pub view: View,
    /// Who has enrolled, by the tags of their credentials.
    pub book: ScopedActionBook,
    /// The sealed plants, in the order they came in.
    pub plants: Vec<Digest>,
    pub phase: Phase,
}

impl State {
    pub fn commitment(&self) -> Digest {
        let view: Vec<u8> = self.view.commitment().iter().flat_map(|w| w.to_le_bytes()).collect();
        let phase: Vec<u8> = match &self.phase {
            Phase::Unpaid => vec![0],
            Phase::Open => vec![1],
            Phase::Dead => vec![2],
            Phase::Cleared { back } => std::iter::once(3).chain(back.to_le_bytes()).collect(),
        };
        wide(&short(&digest50(b"solana-squared.dispatch/v2", &[&view, &self.book.digest(), self.plants.as_flattened(), &phase])))
    }
}

/// The proofs of a clearing: one of each provider, in the order of the plants, and one of each piece.
#[derive(Clone)]
pub struct Certificates(pub Arc<(Vec<PlanCertificate>, Balance)>);

impl fmt::Debug for Certificates {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Certificates({})", self.0.0.len())
    }
}

#[derive(Clone, Debug)]
pub enum Move {
    /// The ask is paid in by the transaction.
    Ask,
    Enroll { plant: Digest, admission: Box<Admission>, word: Box<IssuerEraHeartbeat> },
    /// It makes the note of each provider.
    Clear { prices: Vec<u16>, certificates: Certificates },
    Exit { spend: Box<Spend>, to: Root, lamports: u64, fee: u64, salt: Root },
    /// To the asker, in the transaction of this account alone with this salt.
    Refund { salt: Root },
}

/// A leg of such an account.
#[derive(Clone, Debug)]
pub struct CellLeg {
    pub key: CellKey,
    pub before: State,
    pub action: Move,
    pub routed: Vec<Routed>,
}

// --- The receiver ---

impl Move {
    fn nullifiers(&self) -> Vec<Hash> {
        if let Move::Exit { spend, .. } = self { spend.nullifiers.to_vec() } else { vec![] }
    }

    fn made(&self) -> Vec<Hash> {
        match self {
            Move::Clear { certificates, .. } => certificates.0.0.iter().map(|c| c.cm).collect(),
            Move::Exit { spend, .. } => spend.made.to_vec(),
            _ => vec![],
        }
    }

    /// What the move does to the cell but for its notes, and what the port moves (Lean `Step`): `proofs` checks what it shows.
    fn effect(&self, key: &CellKey, scope: &Hash, s: &mut State, slot: u64, proofs: Option<BinZkProfile>) -> Result<i64, String> {
        Ok(match self {
            Move::Ask => {
                if s.phase != Phase::Unpaid {
                    return Err("an ask that was paid in".into());
                }
                s.phase = Phase::Open;
                key.budget()
            }
            Move::Enroll { plant, admission, word } => {
                if s.phase != Phase::Open || slot >= key.freezes || s.plants.len() >= room(key.shape) {
                    return Err("the cell takes no more providers".into());
                }
                let window = epoch_of(scope)[0];
                if proofs.is_some() {
                    let standing = Standing { heartbeats: std::slice::from_ref(word), wheel: None, era: key.era, slot, sets: None };
                    claim(&key.policy, &standing, &mut s.book, b"dispatch", window, &enrol_subject(scope, plant), admission).map_err(|e| e.to_string())?;
                } else {
                    s.book.act(&enrol_scope(key, scope), &admission.presentation.outputs().0).map_err(|e| e.to_string())?;
                }
                s.plants.push(*plant);
                0
            }
            Move::Clear { prices, certificates } => {
                if s.phase != Phase::Open || slot < key.freezes || slot >= key.deadline {
                    return Err("not a slot in which the cell is cleared".into());
                }
                if prices.len() != key.demand.len() || prices.iter().any(|p| *p > key.cap) {
                    return Err("prices of another shape, or one over the cap".into());
                }
                let (plans, balance) = &*certificates.0;
                if let Some(profile) = proofs {
                    dark_dispatch::verify(&key.market(scope, prices.clone()), key.committee, &s.plants, plans, balance, profile).map_err(|e| format!("the dispatch: {e:?}"))?;
                }
                s.phase = Phase::Cleared { back: key.budget() - revenue(&key.demand, prices) };
                0
            }
            Move::Exit { spend, to, lamports, fee, .. } => {
                let out = lamports.checked_add(*fee).and_then(|n| i64::try_from(n).ok()).filter(|n| *n != 0).ok_or("an amount")?;
                if !s.view.anchors.contains(&spend.anchor) {
                    return Err("a spend under a root the account does not keep".into());
                }
                if let Some(profile) = proofs {
                    spend.check(scope, out as u64, &exit_binding(scope, to, *lamports, *fee), profile)?;
                }
                -out
            }
            Move::Refund { .. } => match &mut s.phase {
                Phase::Cleared { back } if *back != 0 => -std::mem::take(back),
                Phase::Open if slot >= key.deadline => {
                    s.phase = Phase::Dead;
                    -key.budget()
                }
                _ => return Err("nothing goes back".into()),
            },
        })
    }

    /// Whether the transaction pays whom the move pays, and nobody else.
    fn pays(&self, key: &CellKey, tx: &Digest, at: &Key, moved: i64) -> bool {
        let only = |to: Root, lamports: u64, salt: &Root| Opening { exits: vec![Crossing::value(to, lamports)], keys: vec![short(at)] }.opens(tx, salt);
        match self {
            Move::Exit { to, lamports, salt, .. } => *lamports != 0 && only(*to, *lamports, salt),
            Move::Refund { salt } => only(key.asker, moved.unsigned_abs(), salt),
            _ => true,
        }
    }
}

impl CellLeg {
    /// Check the leg that `st` states in the ledger `inst`. The account's key is compared by the caller.
    pub(super) fn verify(&self, inst: &Root, st: &LegStatement, profile: BinZkProfile) -> Result<(), String> {
        if !self.key.sound() {
            return Err("a cell's key".into());
        }
        if self.before.commitment() != st.before {
            return Err("not the cell's state".into());
        }
        let scope = scope(inst, &short(&st.key));
        let mut s = self.before.clone();
        s.view.advance(self.key.epoch(st.slot))?;
        let moved = self.action.effect(&self.key, &scope, &mut s, st.slot, Some(profile))?;
        if !self.action.pays(&self.key, &st.tx, &st.key, moved) {
            return Err("the transaction pays somebody else".into());
        }
        s.view.spend(&self.action.nullifiers(), &self.routed)?;
        s.view.add(self.action.made())?;
        s.view.close();
        if s.commitment() != st.after {
            return Err("the cell's state after".into());
        }
        let deltas: Vec<Delta> = (moved != 0).then_some(Delta { asset: NATIVE, delta: moved }).into_iter().collect();
        if st.deltas != deltas {
            return Err("the leg does not move what the cell does".into());
        }
        Ok(())
    }
}

// --- Whoever makes the legs ---

/// A cell as whoever makes its legs holds it. All of it is public.
#[derive(Clone, Debug)]
pub struct Cell {
    pub key: CellKey,
    pub state: State,
    scope: Hash,
    tree: SparsePool5Tree,
    leaves: Vec<Hash>,
    archive: RoutedArchive,
}

pub struct Made {
    pub leg: CellLeg,
    pub after: Cell,
    pub moved: i64,
}

impl Cell {
    /// The cell made at `slot`, at `address` of the ledger `inst`.
    pub fn new(key: CellKey, inst: &Root, address: &Root, slot: u64) -> Self {
        let born = key.epoch(slot);
        let mut view = View::new(born);
        view.close();
        let state = State { view, book: ScopedActionBook::default(), plants: Vec::new(), phase: Phase::Unpaid };
        let tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).expect("the pool's depth");
        Cell { scope: scope(inst, address), key, state, tree, leaves: Vec::new(), archive: RoutedArchive::starting(LADDER, born) }
    }

    pub fn scope(&self) -> Hash {
        self.scope
    }

    /// Spend `owned`, a credit's note, to the address `to`.
    #[allow(clippy::too_many_arguments)]
    pub fn exit(&self, owned: &Owned, to: Root, lamports: u64, fee: u64, salt: Root, change: [u8; 24], profile: BinZkProfile, seed: [u8; 32]) -> Result<Move, String> {
        let out = lamports.checked_add(fee).ok_or("an amount")?;
        let made = exit_notes(owned, out, (owned.note.owner_root, change)).ok_or("more than the note has")?;
        let cm = owned.note.commitment();
        let at = self.leaves.iter().position(|l| *l == cm).ok_or("no such note")? as u32;
        let s = Spending::new(self.scope, exit_binding(&self.scope, &to, lamports, fee), owned, at, &self.tree, made, out).ok_or("no such note")?;
        Ok(Move::Exit { spend: Box::new(s.prove(profile, seed)?), to, lamports, fee, salt })
    }

    /// The leg of `action` at `slot`, and the cell after it. What the move shows is not checked here.
    pub fn leg(&self, action: Move, slot: u64) -> Result<Made, String> {
        let mut after = self.clone();
        let epoch = self.key.epoch(slot);
        let mut blocks: Vec<Block> = closing(LADDER.levels, self.state.view.nullifiers.epoch(), epoch);
        after.state.view.advance(epoch)?;
        after.archive.advance_to(epoch);
        let moved = action.effect(&self.key, &self.scope, &mut after.state, slot, None)?;
        let (born, now) = (after.state.view.nullifiers.start(), after.state.view.nullifiers.epoch());
        let mut routed = Vec::new();
        for nf in action.nullifiers() {
            let tx = after.archive.spend(&nf, born, now).ok_or("a note spent before")?;
            blocks.extend(cover(LADDER.levels, tx.born, tx.horizon));
            let inserts = after.archive.insert(&tx).map_err(|e| format!("a nullifier's insertion: {e:?}"))?;
            let r = Routed { tx, inserts };
            after.state.view.spend(&[nf], std::slice::from_ref(&r))?;
            routed.push(r);
        }
        let made = action.made();
        after.state.view.add(made.iter().copied())?;
        made.iter().try_for_each(|c| after.tree.insert(*c).map(|_| ()).ok_or("a note the tree does not take"))?;
        after.leaves.extend(made);
        after.state.view.close();
        let view = View { nullifiers: self.state.view.nullifiers.prune(&blocks), ..self.state.view.clone() };
        let leg = CellLeg { key: self.key.clone(), before: State { view, ..self.state.clone() }, action, routed };
        Ok(Made { leg, after, moved })
    }
}

#[cfg(test)]
#[path = "shielded_dispatch_tests.rs"]
mod tests;
