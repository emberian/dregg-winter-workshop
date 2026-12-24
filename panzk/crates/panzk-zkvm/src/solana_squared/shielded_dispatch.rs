// SPDX-License-Identifier: AGPL-3.0-or-later
//! Cells where providers meet a demand together and tell nobody their plants (Lean `PanZk.Zkvm.ShieldedDispatch`, `DispatchCredit`).
//!
//! Somebody asks for energy, or for hours of machines, on two buses over three periods, and pays in what it is worth at the highest price it
//! would take ([`CellKey`]). A leg of the cell's account is one [`Move`]:
//!
//! * [`Move::Enroll`]: a provider comes in with a sealed plant and a credential of the cell's issuer, once. Who it is stays its own;
//! * [`Move::Clear`]: prices; of each provider, a proof that its plan is one its plant can run, with a bound on what the plant could cost at the
//!   prices; and one proof, made by three custodians on shares, that the plans serve the demand and cost no more than `epsilon` over the bounds;
//! * [`Move::Collect`]: a provider makes a shielded note of its credit. The proof says that the note is worth the provider's own plan at the
//!   prices, and neither the plan nor the amount;
//! * [`Move::Exit`]: a note's lamports to an address above;
//! * [`Move::Refund`]: what the asker did not spend, or all of it when nobody cleared the cell before its deadline. Anybody makes this leg: it pays
//!   the asker.
//!
//! So the demand is served to the unit at less than `epsilon` over the least cost, nobody would rather have run otherwise at the prices, and the
//! credits add up to what the demand is worth (Lean `accepted_dispatch`, `credit_is_the_plans`).
//!
//! **Whom to trust for what**, and what is seen, is [`LEAKAGE`]. The receiver's checks need nobody. The custodians are trusted for privacy: two of
//! them together learn the plans. One of them can stop a clearing, and then the ask goes back.
//!
//! What the issuer revoked since the word that an enrolment carries is not checked here: a cell is of one era of its issuer.

use std::fmt;
use std::sync::{Arc, OnceLock};

use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, SparsePool5Tree};
use dsig_binfield::{BinZkProfile, Destination};
use dsig_dark_coord::dark_dispatch::{self, AggregateProof, DispatchPacket, LocalCertificate};
use dsig_field::rng::XofRng;
use dsig_slab::blinded_port::{digest50_pub_words, turboshake12_commit_trace};
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};
use dsig_solana_wire::ledger_run::Crossing;

use super::credentials::{Admission, CredentialPolicy, ScopedActionBook, Standing, claim, scope_id};
use super::routed_nullifiers::{Block, RoutedArchive, closing, cover};
use super::shielded_amm::{LADDER, Opening, Routed, View};
use super::shielded_note::{Hash, Owned, Spending, exit_binding, exit_notes, note_asset, scope};
use super::shielded_spend::{Spend, spend_circuit};
use super::step::{Root, short, wide};
use super::{Delta, Digest, Key, LegStatement, NATIVE};
use crate::bushel_host::digest50;
use crate::uniform_blind_vc::IssuerEraHeartbeat;

/// What is seen of a cell, by the template of `degg-research/docs/PRIVACY_MODES.md` §5. Against two of its three custodians a cell is *shielded*, not
/// dark.
pub const LEAKAGE: [(&str, &str); 16] = [
    ("Market identity", "public"),
    ("Batch cadence", "public"),
    ("Participant count", "exact"),
    ("Arrival timing", "exact, of an enrolment and of a collection"),
    ("Order side", "public: everybody sells"),
    ("Limit", "hidden: the plant, its limits and its costs are sealed; two custodians together learn a plan, its cost and its bound"),
    ("Quantity", "hidden, but for what the demand says of them all; two custodians together learn it"),
    ("Cancellation", "none"),
    ("Clearing price", "public, of each period and bus"),
    ("Aggregate volume", "public, of each period and bus"),
    ("Individual fill", "recipient-only"),
    ("Account identity", "credentialed: one tag a credential a cell; the issuer can compute it"),
    ("Position", "recipient-only"),
    ("Settlement graph", "shielded: which place collected is seen, and how much is not; what a note is spent for above is seen, and which note is not"),
    ("Failure", "public type"),
    ("Regulatory access", "none"),
];

/// Providers a cell takes.
pub const MAX_PROVIDERS: usize = 256;

/// Periods, and buses in each.
pub type Demand = [[u32; 2]; 3];
pub type Prices = [[i16; 2]; 3];

/// What a cell is under.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CellKey {
    pub demand: Demand,
    /// Lamports over the least cost that a clearing may be.
    pub epsilon: u32,
    /// The highest price a unit may have.
    pub cap: i16,
    pub policy: CredentialPolicy,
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
pub fn revenue(demand: &Demand, prices: &Prices) -> i64 {
    demand.iter().flatten().zip(prices.iter().flatten()).map(|(d, p)| i64::from(*d) * i64::from(*p)).sum()
}

impl CellKey {
    pub fn digest(&self) -> Digest {
        let demand: Vec<u8> = self.demand.iter().flatten().flat_map(|d| d.to_le_bytes()).collect();
        let asker: Vec<u8> = self.asker.iter().flat_map(|w| w.to_le_bytes()).collect();
        let n = [self.epsilon.into(), self.cap as u64, self.era, self.freezes, self.deadline, self.epoch_slots].map(u64::to_le_bytes).concat();
        let circuits = [&spend_circuit().digest50()[..], credit_circuit().digest50()].concat();
        digest50(b"solana-squared.vk.dispatch/v1", &[&circuits, &demand, &n, &asker, &self.policy.digest()])
    }

    pub fn sound(&self) -> bool {
        self.cap > 0 && self.budget() > 0 && self.freezes < self.deadline && self.epoch_slots != 0 && self.policy.association.is_none()
    }

    /// What the asker pays in (Lean `Cell.budget`).
    pub fn budget(&self) -> i64 {
        revenue(&self.demand, &[[self.cap; 2]; 3])
    }

    fn epoch(&self, slot: u64) -> u64 {
        slot / self.epoch_slots.max(1)
    }

    /// The dispatch that `prices` clear, in the cell at `scope`.
    pub fn market(&self, scope: &Hash, prices: Prices) -> dark_dispatch::Market {
        dark_dispatch::Market { epoch: epoch_of(scope), prices, demand: self.demand, epsilon: self.epsilon }
    }
}

/// The epoch that a cell's seals name: two words of its scope, so a seal is of one cell.
pub fn epoch_of(scope: &Hash) -> [u64; 2] {
    std::array::from_fn(|i| u64::from_le_bytes(scope[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

/// The scope in which a credential enrols once.
pub fn enrol_scope(key: &CellKey, scope: &Hash) -> Hash {
    scope_id(&key.policy.venue, b"dispatch", epoch_of(scope)[0])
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
    /// The prices, each provider's port until it has collected, and what goes back to the asker.
    Cleared { prices: Prices, ports: Vec<Option<Digest>>, back: i64 },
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
            Phase::Cleared { prices, ports, back } => {
                let prices = prices.iter().flatten().flat_map(|p| p.to_le_bytes());
                let ports = ports.iter().flat_map(|p| std::iter::once(p.is_some() as u8).chain(p.unwrap_or([0; 50])));
                std::iter::once(3).chain(prices).chain(back.to_le_bytes()).chain(ports).collect()
            }
        };
        wide(&short(&digest50(b"solana-squared.dispatch/v1", &[&view, &self.book.digest(), self.plants.as_flattened(), &phase])))
    }
}

/// The proofs of a clearing: one of each provider, in the order of the plants, and the balance.
#[derive(Clone)]
pub struct Certificates(pub Arc<(Vec<LocalCertificate>, AggregateProof)>);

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
    Clear { prices: Prices, certificates: Certificates },
    /// Provider `at` makes the note `cm`.
    Collect { at: u32, cm: Hash, proof: Box<SlabCircuitProof> },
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

// --- The credit ---

/// Lean `DispatchCredit.creditCircuit`.
pub fn credit_circuit() -> &'static LoadedSlabCircuit {
    static C: OnceLock<LoadedSlabCircuit> = OnceLock::new();
    C.get_or_init(|| LoadedSlabCircuit::from_slbc_bytes(include_bytes!("../../artifacts/private_defi/dispatch_credit.slbc")).expect("the credit circuit loads"))
}

/// The first word of a port's seal (Lean `portTag`), and the domain of the seals.
const PORT_TAG: u64 = 0x554302;
const SEAL_DOMAIN: u8 = 0x1a;
const PUBLIC: usize = 24;

fn le(words: &[u64]) -> impl Iterator<Item = u8> + '_ {
    words.iter().flat_map(|w| w.to_le_bytes())
}

/// The public words of a credit: the epoch and the place, the prices, the port, the asset and the note.
fn credit_words(scope: &Hash, at: u32, prices: &Prices, port: &Digest, cm: &Hash) -> Option<[u64; PUBLIC]> {
    let [e0, e1] = epoch_of(scope);
    let prices = prices.iter().flatten().map(|p| u64::try_from(*p).ok()).collect::<Option<Vec<_>>>()?;
    let cm = cm.as_chunks::<8>().0.iter().map(|c| u64::from_le_bytes(*c));
    let asset = note_asset(NATIVE).as_chunks::<8>().0.iter().map(|c| u64::from_le_bytes(*c)).collect::<Vec<_>>();
    let all = [e0, e1, at.into()].into_iter().chain(prices).chain(digest50_pub_words(port)).chain(asset).chain(cm).collect::<Vec<_>>();
    all.try_into().ok()
}

fn credit_binding(scope: &Hash, at: u32) -> Hash {
    digest50(b"solana-squared.dispatch-credit/v1", &[scope, &at.to_le_bytes()])[..32].try_into().expect("32 bytes")
}

/// A provider's own port: what its three packets are shares of. It hands one to each custodian, and keeps this.
#[derive(Clone, Copy)]
pub struct Port([u64; 7]);

impl Port {
    pub fn of(packets: &[DispatchPacket; 3]) -> Self {
        let mut port = [0; 7];
        for p in packets {
            let mut b = Vec::new();
            p.write_to(&mut b).expect("a vector takes bytes");
            port.iter_mut().zip(b.as_chunks::<8>().0).for_each(|(w, c)| *w ^= u64::from_le_bytes(*c));
        }
        Port(port)
    }

    /// What the plan is worth (Lean `due`).
    pub fn credit(&self, prices: &Prices) -> Option<u64> {
        prices.iter().flatten().enumerate().try_fold(0, |s, (k, p)| Some(s + (self.0[0] >> (3 * k) & 7) * u64::try_from(*p).ok()?))
    }

    /// Prove that `note`, a standard note of lamports, is this port's credit: the port of provider `at` of the cell at `scope`.
    pub fn prove(&self, scope: &Hash, at: u32, prices: &Prices, port: &Digest, note: &DrgPool5Note, profile: BinZkProfile, seed: [u8; 32]) -> Result<SlabCircuitProof, String> {
        if self.credit(prices) != Some(note.amount) || !note.is_standard() || note.asset_id != note_asset(NATIVE) {
            return Err("not a note of the credit".into());
        }
        let cm = note.commitment();
        let public = credit_words(scope, at, prices, port, &cm).ok_or("a price below zero")?;
        // The words of the circuit, in the order Lean `creditBody` allocates them.
        let mut w = public.to_vec();
        w.extend(self.0);
        let sealed: Vec<u8> = le(&[PORT_TAG]).chain(le(&public[..3])).chain(le(&self.0)).collect();
        w.extend(turboshake12_commit_trace(&sealed, SEAL_DOMAIN).ok_or("one block")?);
        w.push(0);
        let mut sum = 0;
        for (k, p) in public[3..9].iter().enumerate() {
            let cell = self.0[0] >> (3 * k) & 7;
            sum += cell * p;
            w.extend([cell, cell * p, sum]);
        }
        let words = |b: &[u8]| b.as_chunks::<8>().0.iter().map(|c| u64::from_le_bytes(*c)).collect::<Vec<_>>();
        w.extend(words(&note.owner_root));
        w.extend([0; 4]);
        w.extend(words(&note.salt));
        let hashed = turboshake12_commit_trace(&note.preimage(), 0x1f).ok_or("one block")?;
        w.extend(&hashed[..325]);
        let binding = credit_binding(scope, at);
        let mut rng = XofRng::bound(seed, b"solana-squared/dispatch-credit/v1", &[&binding, &cm], &[&self.0]);
        prove_slab_circuit(credit_circuit(), &public, &w, &binding, profile, Destination::Offchain, &mut rng).map_err(|e| format!("a credit: {e:?}"))
    }
}

// --- The receiver ---

impl Move {
    fn nullifiers(&self) -> Vec<Hash> {
        if let Move::Exit { spend, .. } = self { spend.nullifiers.to_vec() } else { vec![] }
    }

    fn made(&self) -> Vec<Hash> {
        match self {
            Move::Collect { cm, .. } => vec![*cm],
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
                if s.phase != Phase::Open || slot >= key.freezes || s.plants.len() >= MAX_PROVIDERS {
                    return Err("the cell takes no more providers".into());
                }
                let window = epoch_of(scope)[0];
                if proofs.is_some() {
                    let standing = Standing { heartbeats: std::slice::from_ref(word), wheel: None, era: key.era, slot, sets: None };
                    claim(&key.policy, &standing, &mut s.book, b"dispatch", window, &enrol_subject(scope, plant), admission).map_err(|e| e.to_string())?;
                } else {
                    s.book.act(&enrol_scope(key, scope), &admission.presentation.statement.scope_tag).map_err(|e| e.to_string())?;
                }
                s.plants.push(*plant);
                0
            }
            Move::Clear { prices, certificates } => {
                if s.phase != Phase::Open || slot < key.freezes || slot >= key.deadline {
                    return Err("not a slot in which the cell is cleared".into());
                }
                if prices.iter().flatten().any(|p| *p < 0 || *p > key.cap) {
                    return Err("a price below zero or over the cap".into());
                }
                let (locals, balance) = &*certificates.0;
                if proofs.is_some() {
                    dark_dispatch::verify(&key.market(scope, *prices), &s.plants, locals, balance).map_err(|e| format!("the dispatch: {e:?}"))?;
                }
                let ports = locals.iter().map(|l| Some(l.port)).collect();
                s.phase = Phase::Cleared { prices: *prices, ports, back: key.budget() - revenue(&key.demand, prices) };
                0
            }
            Move::Collect { at, cm, proof } => {
                let Phase::Cleared { prices, ports, .. } = &mut s.phase else { return Err("the cell is not cleared".into()) };
                let port = ports.get_mut(*at as usize).and_then(Option::take).ok_or("no such provider, or it has collected")?;
                if let Some(profile) = proofs {
                    let public = credit_words(scope, *at, prices, &port, cm).ok_or("a price below zero")?;
                    verify_slab_circuit(credit_circuit(), &public, &credit_binding(scope, *at), profile, Destination::Offchain, proof)
                        .map_err(|e| format!("a credit: {e:?}"))?;
                }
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
                Phase::Cleared { back, .. } if *back != 0 => -std::mem::take(back),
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
