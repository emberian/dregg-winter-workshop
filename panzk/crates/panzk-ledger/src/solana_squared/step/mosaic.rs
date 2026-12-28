// SPDX-License-Identifier: AGPL-3.0-or-later
//! Venue accounts for the Mosaic closed step book.
//!
//! A registration names one exact Lean circuit. A prover supplies its SLRN inputs and a
//! proof bound to the instance and leg. The batch maker verifies the proof and places the
//! expanded witness on the private tape. The L1 book checks the circuit rows itself.
//! Directory edits leave a receipt digest for the receiver. No verifier
//! result on the private tape suffices to discharge these receipts.

use std::sync::OnceLock;

use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::rng::XofRng;
use dsig_slab::mosaic_vk::MosaicVkArtifact;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};

use super::{Claim, Digest, Moves, Root, SemVmProgram, Shown, StateAbi, ZERO, chain, h, wide};
use crate::solana_squared::bounty::{KernelLeg, Paid, pays_finder};
use crate::solana_squared::step::short;
use crate::solana_squared::LegStatement;
use crate::solana_squared::scoring_dealer::{DealerMove, ScoringDealerLeg, FEE_BPS_DENOM, dealer_leg_sub_asset};
use crate::solana_squared::dark_ladder::{DarkLadderClearPublicInputs, DarkLadderLeg, DarkLadderMove};

const PROFILE: BinZkProfile = BinZkProfile::Standard128;
const LIMIT: u64 = 1 << 62;

pub fn book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let bytes = include_bytes!("../../../../panzk-zkvm/artifacts/polytope_margin/mosaic.semstate");
        let program = SemVmProgram::from_lean_state_book_bytes(bytes).expect("Lean venue book");
        assert_eq!(program.state_abi(), Some(StateAbi { nargs: 4, nouts: 13 }));
        program
    })
}

/// The order of the appended regions in Lean `Book.Mosaic.circuits`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Venue {
    ScoringDealer,
    DarkLadder,
    PolytopeMargin,
    KernelBounty,
    DirectorySeal,
    DirectoryEdit,
}

pub struct Registration {
    venue: Venue,
    circuit: LoadedSlabCircuit,
    order: &'static [u8],
    artifact: MosaicVkArtifact,
}

impl Venue {
    pub fn registration(self) -> &'static Registration {
        static ENTRIES: [OnceLock<Registration>; 6] = [const { OnceLock::new() }; 6];
        ENTRIES[self as usize].get_or_init(|| {
            macro_rules! pair {
                ($name:literal) => {
                    (
                        include_bytes!(concat!("../../../../panzk-zkvm/artifacts/polytope_margin/", $name, ".slbc")).as_slice(),
                        include_bytes!(concat!("../../../../panzk-zkvm/artifacts/polytope_margin/", $name, ".slrn")).as_slice(),
                    )
                };
            }
            let (bytes, order) = match self {
                Self::ScoringDealer => pair!("dealer"),
                Self::DarkLadder => pair!("ladder"),
                Self::PolytopeMargin => pair!("bands4"),
                Self::KernelBounty => pair!("bounty"),
                Self::DirectorySeal => pair!("directory"),
                Self::DirectoryEdit => pair!("directory_edit"),
            };
            let circuit = LoadedSlabCircuit::from_slbc_bytes(bytes).expect("Lean SLBC");
            let artifact = MosaicVkArtifact::from_circuit(&circuit);
            Registration { venue: self, circuit, order, artifact }
        })
    }

    /// Accept only the canonical artifact for the requested relation, including its GBF root.
    pub fn register(self, bytes: &[u8]) -> Result<&'static Registration, String> {
        let entry = self.registration();
        if MosaicVkArtifact::from_mosvk_bytes(bytes).as_ref() != Some(&entry.artifact) || bytes != entry.mosvk() {
            return Err("unregistered SSQMOSVK1 program".into());
        }
        Ok(entry)
    }
}

impl Registration {
    pub fn mosvk(&self) -> Vec<u8> {
        self.artifact.to_mosvk_bytes()
    }

    /// Lean `MosaicVkRegistry.mosaicVkToDigest50`.
    pub fn digest(&self) -> Digest {
        let mut d = [0; 50];
        d[..9].copy_from_slice(b"SSQMOSVK1");
        d[16..48].copy_from_slice(&self.artifact.vk);
        d
    }

    /// The step ledger has four words. Keep all 32 bytes of the program key.
    pub fn step_key(&self) -> Root {
        std::array::from_fn(|i| u64::from_le_bytes(self.artifact.vk[8*i..8*i+8].try_into().unwrap()))
    }

    pub(super) fn run(&self, inputs: &[u64]) -> Result<Vec<u64>, String> {
        self.circuit.run(self.order, inputs).map_err(|e| format!("venue order: {e:?}"))
    }

    pub(super) fn check(&self, public: &[u64], w: &[u64]) -> Result<(), String> {
        self.circuit.check_witness(public, w).map_err(|e| format!("venue witness: {e:?}"))
    }

    pub(crate) fn checked_public(&self, w: &[u64]) -> Result<Vec<u64>, String> {
        if w.len() != self.circuit.num_words() {
            return Err("venue witness length".into());
        }
        let public: Vec<u64> = self.circuit.pub_io_words().iter().map(|&i| w[i]).collect();
        self.check(&public, w)?;
        Ok(public)
    }

    pub(crate) fn witness_words(&self) -> usize {
        self.circuit.num_words()
    }

    pub(super) fn prepare(&self, inputs: &[u64], asset: u64, aux: [Root; 3]) -> Result<Transition, String> {
        let w = self.run(inputs)?;
        let public: Vec<_> = self.circuit.pub_io_words().iter().map(|&i| w[i]).collect();
        self.check(&public, &w)?;
        let dg = |j| -> Root { w[j..j+4].try_into().unwrap() };
        let (before, after, moves) = match self.venue {
            Venue::DirectorySeal if asset == 0 => (dg(1006), dg(1331), Moves::default()),
            Venue::DirectoryEdit if asset == 0 && public.len() == 28 => (
                public[20..24].try_into().unwrap(), public[24..28].try_into().unwrap(), Moves::default(),
            ),
            Venue::ScoringDealer if asset != 0 && [15, 20, 17, 22].iter().all(|&j| w[j] < LIMIT) && w[18..20] == w[23..25] => {
                let terms = chain(&[dg(8), dg(31), dg(35), [w[39], asset, 0, 0]]);
                let moves = Moves { lamports: w[20] as i64 - w[15] as i64, asset, amount: w[22] as i64 - w[17] as i64 };
                (h(terms, dg(0)), h(terms, dg(4)), moves)
            }
            Venue::DarkLadder if asset != 0 && aux[0][0] <= 4 && aux[0][1] < LIMIT && w[6] < LIMIT => {
                let [cursor, quote, ..] = aux[0];
                let terms = h(dg(0), [asset, w[8], w[9], 0]);
                let moves = Moves { lamports: w[6] as i64 - quote as i64, asset, amount: cursor as i64 - w[4] as i64 };
                (h(terms, aux[0]), h(terms, [w[4], w[6], 0, 0]), moves)
            }
            Venue::PolytopeMargin if w[0] < LIMIT => {
                let prior = dg(307);
                (prior, h(prior, [w[0], 1, 0, 0]), Moves::lamports(w[0] as i64))
            }
            Venue::KernelBounty if w[4] < LIMIT => {
                let prior = chain(&[aux[0], aux[1], aux[2], [w[0], w[1], w[3], w[4]]]);
                (prior, h(aux[1], [w[1], w[5], 0, 0]), Moves::lamports(-(w[6] as i64)))
            }
            _ => return Err("unsupported venue balance or asset".into()),
        };
        Ok(Transition { venue: self.venue, before, after, moves, aux, inputs: inputs.to_vec(), public, witness: w })
    }
}

/// Private prover data. Only the commitments, key and movements are needed to construct the transaction.
#[derive(Clone)]
pub struct Transition {
    venue: Venue,
    before: Root,
    after: Root,
    moves: Moves,
    aux: [Root; 3],
    inputs: Vec<u64>,
    public: Vec<u64>,
    witness: Vec<u64>,
}

impl Transition {
    /// The three-outcome market relation. Column zero trades on this asset.
    pub fn dealer(asset: u64, inputs: &[u64; 85]) -> Result<Self, String> {
        Venue::ScoringDealer.registration().prepare(inputs, asset, [ZERO; 3])
    }

    /// Four unit lots. The prior balance is the prefix at the previous cursor.
    pub fn ladder(asset: u64, cursor: usize, inputs: &[u64; 14]) -> Result<Self, String> {
        let prices = inputs[10..].get(..cursor).ok_or("previous cursor")?;
        let quote = prices.iter().try_fold(0u64, |a, b| a.checked_add(*b)).ok_or("previous quote")?;
        Venue::DarkLadder.registration().prepare(inputs, asset, [[cursor as u64, quote, 0, 0], ZERO, ZERO])
    }

    /// Check that a native market trade and the market witness describe the same change.
    /// The resulting account is registered under the Mosaic key, with the circuit commitments.
    pub fn dealer_leg(home: &Digest, leg: &ScoringDealerLeg, inputs: &[u64; 85]) -> Result<Self, String> {
        let DealerMove::Trade { fill } = &leg.action else { return Err("expected a dealer fill".into()) };
        let (after, gain) = leg.step()?;
        let prior = &leg.before;
        let asset = dealer_leg_sub_asset(home, 0);
        let t = Self::dealer(asset, inputs)?;
        let physical = leg.claims_moved(home);
        let shift = i128::from(inputs[15]).checked_sub(prior.cash).ok_or("dealer offset")?;
        if prior.states.len() != 3 || prior.states.iter().any(|s| s.len() != 3)
            || !prior.states.iter().flatten().eq(&inputs[31..40])
            || inputs[8..12] != [prior.b, prior.kappa_bps, prior.kappa_prime_bps, FEE_BPS_DENOM]
            || inputs[14] != fill.fee || inputs[17..20] != prior.inventory || inputs[22..25] != after.inventory
            || after.cash.checked_add(shift) != Some(i128::from(inputs[20]))
            || i128::from(t.moves.lamports) != gain
            || (if t.moves.amount == 0 { !physical.is_empty() } else { physical != [(asset, i128::from(t.moves.amount))] })
        {
            return Err("dealer witness does not describe the fill".into());
        }
        Ok(t)
    }

    /// A sweep of a backed four-lot vault. Both balances come from the same fixed book.
    pub fn ladder_leg(leg: &DarkLadderLeg) -> Result<Self, String> {
        if leg.key.lot_size != 1 || leg.before.book.len() != 4 || !matches!(leg.action, DarkLadderMove::Sweep { .. }) {
            return Err("expected a sweep of four unit lots".into());
        }
        let (after, cash, tokens, result) = leg.step()?;
        let public = DarkLadderClearPublicInputs::from_clear_result(&after, &result.ok_or("no sweep")?, 0, 4);
        let mut inputs = [0; 14];
        inputs[..10].copy_from_slice(&public.to_words());
        for (price, lot) in inputs[10..].iter_mut().zip(&leg.before.book) { *price = lot.price; }
        let t = Self::ladder(leg.key.asset, leg.before.cursor, &inputs)?;
        if (cash, tokens) != (i128::from(t.moves.lamports), i128::from(t.moves.amount)) {
            return Err("sweep balances disagree".into());
        }
        Ok(t)
    }

    /// Post coverage of four committed bands.
    pub fn margin(sets: u64, sizes: [u64; 4], salt: [u64; 2]) -> Result<Self, String> {
        let [a, b, c, d] = sizes;
        Venue::PolytopeMargin.registration().prepare(&[sets, a, b, c, d, salt[0], salt[1]], 0, [ZERO; 3])
    }

    /// Provision a single approved improvement. Validate the certificate and payout before
    /// registration. The book enforces the committed pair, transaction and capped saving.
    pub fn bounty(leg: &KernelLeg, key: Root, tx: Root) -> Result<Self, String> {
        if !leg.terms.fits() {
            return Err("invalid kernel terms".into());
        }
        let (after, _, paid) = leg.before.after(&leg.terms, &leg.action)?;
        let Paid::Finder(finder, prize) = paid else { return Err("expected a kernel improvement".into()) };
        let old = u64::try_from(leg.before.weight(&leg.terms)?).map_err(|_| "old weight too large")?;
        let new = u64::try_from(after.weight(&leg.terms)?).map_err(|_| "new weight too large")?;
        let prior = leg.before.commitment(&leg.terms)?;
        let next = after.commitment(&leg.terms)?;
        let st = LegStatement { tx: wide(&tx), key: wide(&key), nonce: 0, slot: 0, before: prior, after: next, deltas: vec![] };
        pays_finder(&leg.salt, leg.payout, &st, &finder, prize)?;
        let inputs = [old, new, old.checked_sub(new).ok_or("no saving")?, leg.terms.reward, leg.before.bounty, after.bounty, prize];
        Venue::KernelBounty.registration().prepare(&inputs, 0, [short(&prior), short(&next), tx])
    }

    pub fn before(&self) -> Root {
        self.before
    }

    pub fn after(&self) -> Root {
        self.after
    }

    pub fn moves(&self) -> Moves {
        self.moves
    }

    pub fn vk(&self) -> Root {
        match self.venue {
            Venue::DirectorySeal | Venue::DirectoryEdit => super::directory::program_key(),
            _ => self.venue.registration().step_key(),
        }
    }

    fn matches_leg(&self, claim: &Claim, rotated: bool) -> Result<(), String> {
        let Claim::Leg { commitment, before, vk, moves, nonce, tx, slot, key } = claim else { return Err("expected a leg".into()) };
        if *commitment != self.after || *before != self.before || *vk != self.vk() || *moves != self.moves
            || (self.venue == Venue::PolytopeMargin && *nonce != 0)
            || (self.venue == Venue::KernelBounty && *nonce != 0 && !(rotated && *nonce % (1 << super::KEY_DEPTH) == 0))
            || (self.venue == Venue::KernelBounty && *tx != self.aux[2])
            || (self.venue == Venue::DirectorySeal && *slot != self.public[0])
            || (self.venue == Venue::DirectoryEdit && (*slot != self.public[2]
                || *tx != super::tx_of(&super::directory::salt(&self.public, *nonce), &[], std::iter::once(*key))))
        {
            return Err("wrong venue leg".into());
        }
        Ok(())
    }

    fn context(&self, inst: &Root, claim: &Claim) -> Result<Vec<u8>, String> {
        self.matches_leg(claim, false)?;
        let mut bytes = b"SSQ/MOSAIC/LEG/v1".to_vec();
        bytes.extend(self.venue.registration().digest());
        bytes.extend(wide(&claim.digest(inst).ok_or("leg digest")?));
        Ok(bytes)
    }

    pub fn prove(&self, inst: &Root, claim: &Claim, rng: &mut XofRng) -> Result<SlabCircuitProof, String> {
        let binding = self.context(inst, claim)?;
        prove_slab_circuit(&self.venue.registration().circuit, &self.public, &self.witness, &binding, PROFILE, Destination::Offchain, rng)
            .map_err(|e| format!("venue proof: {e:?}"))
    }

    pub fn verify(&self, inst: &Root, claim: &Claim, proof: &SlabCircuitProof) -> Result<(), String> {
        let binding = self.context(inst, claim)?;
        verify_slab_circuit(&self.venue.registration().circuit, &self.public, &binding, PROFILE, Destination::Offchain, proof)
            .map_err(|e| format!("venue verification: {e:?}"))
    }

    pub fn show(self, proof: SlabCircuitProof) -> Shown {
        Shown::Mosaic(Box::new(Presentation { transition: self, proof }))
    }
}

#[derive(Clone)]
pub struct Presentation {
    transition: Transition,
    proof: SlabCircuitProof,
}

impl std::fmt::Debug for Presentation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Presentation").field("venue", &self.transition.venue).finish_non_exhaustive()
    }
}

impl Presentation {
    pub(super) fn append(&self, inst: &Root, claim: &Claim, tape: &mut Vec<u64>) -> Result<(), String> {
        let t = &self.transition;
        t.verify(inst, claim, &self.proof)?;
        tape.extend([super::PROGRAM + super::program::programs().len() as u64 + t.venue as u64, 0, 0, 0]);
        t.append_words(claim, tape)
    }
}

/// The node proves public orders. The sequencer, members, provers and anyone with
/// the published tape can see these inputs. Never send private directory openings.
impl Transition {
    pub fn node_bytes(&self) -> Result<Vec<u8>, String> {
        let mut b = vec![self.venue as u8];
        match self.venue {
            Venue::ScoringDealer => b.extend(self.moves.asset.to_le_bytes()),
            Venue::DarkLadder => {
                b.extend(self.moves.asset.to_le_bytes());
                b.extend(self.aux[0][0].to_le_bytes());
            }
            Venue::PolytopeMargin => {}
            Venue::KernelBounty => b.extend(self.aux.as_flattened().iter().flat_map(|w| w.to_le_bytes())),
            _ => return Err("not a public venue order".into()),
        }
        b.extend(self.inputs.iter().flat_map(|w| w.to_le_bytes()));
        Ok(b)
    }

    /// Only a fixed SLRN input vector travels on the wire. Recompute the keys,
    /// commitments, movements and complete witness from the emitted registration.
    pub fn from_node_bytes(b: &[u8]) -> Result<Self, String> {
        let bad = "invalid public venue order";
        let (&tag, body) = b.split_first().ok_or(bad)?;
        let (words, tail) = body.as_chunks::<8>();
        if !tail.is_empty() || words.len() > 86 {
            return Err(bad.into());
        }
        let w = words.iter().map(|w| u64::from_le_bytes(*w)).collect::<Vec<_>>();
        match (tag, w.as_slice()) {
            (0, [asset, x @ ..]) => Self::dealer(*asset, x.try_into().map_err(|_| bad)?),
            (1, [asset, cursor, x @ ..]) => Self::ladder(*asset, usize::try_from(*cursor).map_err(|_| bad)?, x.try_into().map_err(|_| bad)?),
            (2, [sets, a, b, c, d, u, v]) => Self::margin(*sets, [*a, *b, *c, *d], [*u, *v]),
            (3, w) if w.len() == 19 => Venue::KernelBounty.registration().prepare(&w[12..], 0, std::array::from_fn(|i| w[i*4..i*4+4].try_into().unwrap())),
            _ => Err(bad.into()),
        }
    }

    pub fn check_node(&self, claim: &Claim) -> Result<(), String> {
        if self.venue as usize >= VENUES.len() {
            return Err("not a venue".into());
        }
        self.matches_leg(claim, true)
    }

    fn append_words(&self, claim: &Claim, tape: &mut Vec<u64>) -> Result<(), String> {
        let Claim::Leg { tx, key, commitment, moves, before, vk, nonce, slot } = claim else { return Err("expected a leg".into()) };
        tape.extend([*tx, *key, *commitment, moves.words(), *before, *vk, [*nonce, *slot, 0, 0]].as_flattened());
        tape.extend(self.aux.as_flattened());
        tape.extend_from_slice(&self.witness);
        tape.resize(tape.len().next_multiple_of(4), 0);
        Ok(())
    }
}

impl std::fmt::Debug for Transition {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Transition").field("venue", &self.venue).finish_non_exhaustive()
    }
}

pub const ROOM: &str = "venues";
pub const VENUES: [Venue; 4] = [Venue::ScoringDealer, Venue::DarkLadder, Venue::PolytopeMargin, Venue::KernelBounty];
const MAX_LEFT: usize = 64;
// Lean `Mosaic.nodeFinish`, `nodeKeep`, `nodeTake` and the first `venueSrc`: after the step's entry, as the closed book's own regions are.
const DONE: u64 = super::END;
const KEEP: u64 = DONE + 1;
const TAKE: u64 = DONE + 2;
const CHECK: u64 = DONE + 3;

use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts};
use crate::solana_squared::evidence::Proof;
use crate::solana_squared::step::{ProvingTape, StepError, FUEL, l1};

/// The room keeps the ordinary open step's limits. Reserve one activation per
/// fixed checker, plus the wrapper, relocated entry and two claim chains.
pub fn counts() -> Result<SemTileCounts, StepError> {
    let mut c = step_room()?;
    c.activations.extend([1, 1, MAX_LEFT, VENUES.len()]);
    c.activations.extend([1; VENUES.len()]);
    c.hash_ops += 2 * MAX_LEFT + 16 * VENUES.len();
    c.arena_words += 32 + 8 * MAX_LEFT;
    for v in VENUES {
        c.arena_words += 52 + v.registration().circuit.num_words().next_multiple_of(4);
    }
    Ok(c)
}

fn base_room() -> l1::Room {
    l1::ROOMS.iter().find(|r| r.0 == "open").expect("open step room").1
}

pub fn step_room() -> Result<SemTileCounts, StepError> {
    base_room().counts()
}

/// A full open step can include bounced entries. Preserve their claims for
/// the vault when measuring the fixed shape without any venue orders.
pub fn sizing_tape() -> Result<ProvingTape, String> {
    let mut t = base_room().full().map_err(|e| format!("{e:?}"))?.proving_tape();
    let shown = vec![None; t.claims.len()];
    attach(&mut t, &shown)?;
    Ok(t)
}

/// Recursive settlements have no direct claim walk. The observer must
/// leave them to a closing and a root, even when their step data is public.
pub fn has_walk(published: &[u8]) -> bool {
    let start = 8 * super::CLAIMS_AT;
    published.get(start..start + 8).is_some_and(|p| p != [0; 8])
}

/// The step and the venue book have different numbers of regions. Limit the
/// step prefix independently, then account for the appended walk.
pub fn fits(shown: &[Option<&Proof>]) -> bool {
    let mut used = [false; VENUES.len()];
    let mut left = 0;
    for p in shown {
        if let Some(Proof::Mosaic(t)) = p {
            let Some(slot) = used.get_mut(t.venue as usize) else { return false };
            if std::mem::replace(slot, true) { return false; }
        } else {
            left += 1;
        }
    }
    left <= MAX_LEFT
}

/// Advice follows the step's existing far blocks. No address in the published
/// step changes. Header cell 9 points to the same ordered walk on every peer.
///
/// `shown` has a place for every claim, in their order. A place is empty where
/// whoever makes the batch again has no proof: a pool's is its maker's alone.
/// The walk keeps such a claim for the vault, as it does one with its proof,
/// so the maker and the members publish the same words.
pub fn attach(t: &mut ProvingTape, shown: &[Option<&Proof>]) -> Result<(), String> {
    if shown.len() != t.claims.len() || !fits(shown) {
        return Err("venue witnesses do not fit the batch".into());
    }
    walk(t, shown)
}

fn walk(t: &mut ProvingTape, shown: &[Option<&Proof>]) -> Result<(), String> {
    if shown.len() != t.claims.len() {
        return Err("venue witnesses do not fit the batch".into());
    }
    let mut words = Vec::new();
    for (i, c) in t.claims.iter().enumerate() {
        let digest = c.digest(&t.inst).ok_or("claim without a digest")?;
        if let Some(Some(Proof::Mosaic(v))) = shown.get(i) {
            v.check_node(c)?;
            words.extend([TAKE, 0, 0, 0]);
            words.extend(digest);
            let at = words.len();
            words.extend([CHECK + v.venue as u64, 0, 0, 0]);
            v.append_words(c, &mut words)?;
            words[at + 1] = ((words.len() - at - 4) / 2) as u64;
        } else {
            words.extend([KEEP, 0, 0, 0]);
            words.extend(digest);
        }
    }
    words.extend([DONE, 0, 0, 0]);
    if t.tape.len() < 20 || t.tape[super::CLAIMS_AT] != 0 || t.tape.len() % 4 != 0 {
        return Err("invalid step header for venues".into());
    }
    t.tape[super::CLAIMS_AT] = ((t.tape.len() + 4) / 2 + t.far.len() * 2) as u64;
    t.far.extend_from_slice(words.as_chunks::<4>().0);
    Ok(())
}

/// Like a fold's root, the venue book travels with its verifier. Resolve it
/// from the same deployment directory as the recorded shape and verifier.
pub const BOOK_FILE: &str = "venues.semstate";

pub fn node_book(rooms: &std::path::Path) -> Result<&'static SemVmProgram, String> {
    let path = rooms.join(ROOM).join(BOOK_FILE);
    let bytes = std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let program = SemVmProgram::from_lean_state_book_bytes(&bytes).map_err(|e| format!("{}: {e:?}", path.display()))?;
    if program.name() != "solana_squared_venues"
        || program.state_abi() != Some(StateAbi { nargs: 4, nouts: 13 })
        || program.regions().len() != CHECK as usize + VENUES.len()
        || program.regions()[CHECK as usize..].iter().enumerate().any(|(i, r)| r.region_id != CHECK + i as u64 || r.name != format!("ssq_venue_{i}"))
    {
        return Err(format!("{}: wrong venue book", path.display()));
    }
    Ok(Box::leak(Box::new(program)))
}

fn execute(book: &'static SemVmProgram, inst: &Root, pre: Root, arena: Vec<u64>) -> Result<SemExecution, StepError> {
    let run = book.execute_with_args(0, 0, 0, inst, FUEL, pre, arena)?;
    if run.statement.outcome != SemOutcome::Ok {
        return Err(StepError::Refused);
    }
    Ok(run)
}

pub fn shape_files(book: &'static SemVmProgram) -> Result<Vec<(&'static str, String)>, StepError> {
    let mut tape = super::Batch::new([1; 4], &super::Ledger::default()).proving_tape();
    attach(&mut tape, &[]).map_err(|_| StepError::Shape("venue sizing tape"))?;
    l1::shape_files_of_run(book, execute(book, &tape.inst, tape.pre, tape.arena())?, &counts()?)
}

pub fn prove(book: &'static SemVmProgram, inst: &Root, pre: Root, arena: Vec<u64>, opening: l1::Opening1, entropy: [u8; 32]) -> Result<l1::L1Proof, StepError> {
    Ok(l1::L1Proof::of(book, execute(book, inst, pre, arena)?, opening, &counts()?, entropy)?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::{Auth, Batch, Closed, Keys, Ledger, Opening, StepLeg, Transaction, tx_of};
    use crate::solana_squared::{dark_ladder::dark_ladder_book_commit, scoring_dealer::scoring_dealer_state_commit, step::{account, l1_claims}};

    const NAMES: Opening = Opening { id: [0xA5; 50], chain: [41; 50] };
    const KEY: Root = [301, 2, 3, 4];
    const PAYER: Root = [302, 2, 3, 4];

    #[test]
    fn only_the_exact_registered_circuit_is_accepted() {
        for venue in [Venue::ScoringDealer, Venue::DarkLadder, Venue::PolytopeMargin, Venue::KernelBounty, Venue::DirectorySeal, Venue::DirectoryEdit] {
            let mut bytes = venue.registration().mosvk();
            let reg = venue.register(&bytes).unwrap();
            assert_eq!(&reg.digest()[..9], b"SSQMOSVK1");
            assert_eq!(&reg.digest()[16..48], &wide(&reg.step_key())[..32]);
            assert!(venue.register(&bytes[..bytes.len()-1]).is_err());
            *bytes.last_mut().unwrap() ^= 1;
            assert!(venue.register(&bytes).is_err());
        }
        assert!(Venue::ScoringDealer.register(&Venue::DarkLadder.registration().mosvk()).is_err());
    }

    fn dealer() -> Transition {
        let q = 1 << 62;
        let mut inputs = [0; 85];
        inputs[..4].copy_from_slice(&scoring_dealer_state_commit(10, 2, &[0; 3]));
        inputs[4..8].copy_from_slice(&scoring_dealer_state_commit(11, 2, &[0; 3]));
        inputs[8..15].copy_from_slice(&[1, 0, 0, 10_000, 0, 1, 0]);
        inputs[15..17].copy_from_slice(&[10, 2]);
        inputs[20..22].copy_from_slice(&[11, 2]);
        inputs[25..31].copy_from_slice(&[q, 0, 0, 1, 1, 1]);
        for j in [31, 34, 37] { inputs[j] = q; }
        inputs[40] = 9999;
        for j in [52, 63, 74] {
            inputs[j..j+11].copy_from_slice(&[0, 0, 0, q/4, 3, 0, u64::MAX, 0, 0, 0, 0]);
        }
        Transition::dealer(7, &inputs).unwrap()
    }

    fn ladder() -> Transition {
        let mut inputs = [0; 14];
        inputs[..4].copy_from_slice(&dark_ladder_book_commit(&[10, 20, 30, 40]));
        inputs[4..].copy_from_slice(&[2, 2, 30, 25, 0, 4, 10, 20, 30, 40]);
        Transition::ladder(7, 1, &inputs).unwrap()
    }

    fn check(t: Transition) {
        let inst = NAMES.instance();
        let mut claim = Claim::Leg { tx: [8; 4], key: KEY, commitment: t.after, moves: t.moves, before: t.before, vk: t.vk(), nonce: 0, slot: 7 };
        let proof = t.prove(&inst, &claim, &mut XofRng::from_seed([132; 32])).unwrap();
        t.verify(&inst, &claim, &proof).unwrap();
        assert!(t.verify(&ZERO, &claim, &proof).is_err());
        if let Claim::Leg { slot, .. } = &mut claim { *slot += 1; }
        assert!(t.verify(&inst, &claim, &proof).is_err());
        if let Claim::Leg { moves, .. } = &mut claim { moves.lamports += 1; }
        assert!(t.context(&inst, &claim).is_err());
    }

    #[test]
    fn dealer_leg_proof() { check(dealer()); }

    #[test]
    fn ladder_leg_proof() {
        use crate::solana_squared::dark_ladder::{DarkLadderKey, DarkLadderVault, LadderLot};
        let book = [10, 20, 30, 40].map(|price| LadderLot { owner: [2; 32], bin_id: price, price }).to_vec();
        let leg = DarkLadderLeg {
            key: DarkLadderKey { asset: 7, lot_size: 1, number: 0 },
            before: DarkLadderVault::new(book, 1).unwrap(),
            action: DarkLadderMove::Sweep { delta_lots: 1 },
            signature: None,
        };
        let t = Transition::ladder_leg(&leg).unwrap();
        assert_eq!(t.before(), ladder().before());
        assert_eq!(t.after(), ladder().after());
        check(t);
    }

    #[test]
    fn kernel_improvement_is_strict_and_reward_capped() {
        let reg = Venue::KernelBounty.registration();
        let aux = [[6; 4], [7; 4], [8; 4]];
        check(reg.prepare(&[5, 4, 1, 100, 80, 0, 80], 0, aux).unwrap());
        assert!(reg.prepare(&[5, 5, 0, 100, 80, 80, 0], 0, aux).is_err());
        assert!(reg.prepare(&[5, 4, 1, 100, 80, 1, 79], 0, aux).is_err());
        assert!(reg.prepare(&[5, 4, 1, 5, 80, 70, 10], 0, aux).is_err());
    }

    fn make_batch(t: Transition) -> (Batch, Shown) {
        let payer = Keys::new([31; 32]);
        let mut venue = account(&t.vk(), &t.before);
        if t.moves.amount < 0 {
            let crate::solana_squared::Account::Vk(a) = &mut venue else { unreachable!() };
            // A token balance is the second port, even at zero lamports.
            a.port = vec![(crate::solana_squared::NATIVE, 0), (t.moves.asset, -i128::from(t.moves.amount))];
        }
        let genesis = Ledger::genesis(vec![(KEY, venue), (PAYER, account(&payer.vk(), &ZERO))], &[]).unwrap();
        let mut batch = Batch::new(NAMES.instance(), &genesis);
        batch.deposit(PAYER, 1000).unwrap();
        if t.moves.lamports < 0 {
            batch.deposit(KEY, t.moves.lamports.unsigned_abs()).unwrap();
        }
        let salt = [7; 4];
        let tx = tx_of(&salt, &[], [KEY, PAYER].into_iter());
        let payment = Moves { lamports: -t.moves.lamports - 5, asset: t.moves.asset, amount: -t.moves.amount };
        let sign = payer.sign(0, &batch.leg_digest(&tx, &PAYER, &ZERO, &payment).unwrap()).unwrap();
        let legs = vec![
            StepLeg { key: KEY, commitment: t.after, moves: t.moves, auth: Auth::Claimed },
            StepLeg { key: PAYER, commitment: ZERO, moves: payment, auth: Auth::Signed(sign) },
        ];
        batch.transaction(&Transaction { salt, legs, fee: 5, ..Transaction::default() }).unwrap();
        let proof = t.prove(batch.instance(), &batch.claims()[0], &mut XofRng::from_seed([4; 32])).unwrap();
        (batch, t.show(proof))
    }

    fn posting() -> (Batch, Shown) {
        make_batch(Transition::margin(20, [12, 13, 20, 9], [8, 9]).unwrap())
    }

    fn bounty() -> Transition {
        let tx = tx_of(&[7; 4], &[], [KEY, PAYER].into_iter());
        Venue::KernelBounty.registration().prepare(&[5, 4, 1, 100, 80, 0, 80], 0, [[6; 4], [7; 4], tx]).unwrap()
    }

    #[test]
    fn venue_book_checks_the_other_three_lanes() {
        for t in [bounty(), ladder(), dealer()] {
            let venue = t.venue;
            let (batch, shown) = make_batch(t);
            let mut closed = Closed::of(batch, NAMES, &[shown]).unwrap();
            let run = closed.run().unwrap_or_else(|e| panic!("{venue:?}: {e:?}"));
            assert_eq!(run.statement.outs[1..5], ZERO);
            closed.tape[44] ^= 1;
            assert!(closed.run().is_err(), "{venue:?}");
        }
    }

    #[test]
    fn closed_book_checks_rows_even_after_host_verification() {
        let (batch, shown) = posting();
        assert!(Closed::of(batch.clone(), NAMES, &[]).is_err());
        let closed = Closed::of(batch, NAMES, &[shown]).unwrap();
        assert_eq!(closed.run().unwrap().statement.outs[1..5], ZERO);
        for i in [4 + 20, 4 + 24, 44 + 1, 44 + 307] {
            let mut bad = closed.clone();
            bad.tape[i] ^= 1;
            assert!(bad.run().is_err(), "accepted changed tape word {i}");
        }
    }

    fn discharge((batch, shown): (Batch, Shown)) {
        let expected = batch.ledger().root();
        let (proof, ledger) = l1_claims::prove_mosaic(batch, NAMES, &[shown], l1::Opening1::EVERYDAY, [9; 32]).unwrap();
        assert_eq!(ledger.root(), expected);
        assert_eq!(proof.statement.settled_root, expected);
        assert_eq!(proof.statement.outs[1..5], ZERO);
        assert_eq!(proof.program.book_digest(), book().book_digest());
        proof.verify().unwrap();
    }

    #[test]
    fn l1_discharges_a_margin_posting() { discharge(posting()); }

    #[test]
    fn l1_discharges_a_dealer_fill() { discharge(make_batch(dealer())); }

    #[test]
    fn l1_discharges_a_ladder_sweep() { discharge(make_batch(ladder())); }

    #[test]
    fn l1_discharges_a_kernel_improvement() { discharge(make_batch(bounty())); }

    #[test]
    fn node_orders_bind_the_exact_checker_claim_and_witness() {
        let rooms = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm")).join("artifacts/sem_vm/solana_squared_l1");
        let program = node_book(&rooms).unwrap();
        let margin = Transition::margin(20, [12, 13, 20, 9], [8, 9]).unwrap();
        for t in [dealer(), ladder(), margin, bounty()] {
            let bytes = t.node_bytes().unwrap();
            assert!(Transition::from_node_bytes(&bytes[1..]).is_err());
            let v = Transition::from_node_bytes(&bytes).unwrap();
            assert_eq!(v.node_bytes().unwrap(), bytes);
            let (batch, _) = make_batch(t);
            let mut tape = batch.proving_tape();
            let proof = Proof::Mosaic(Box::new(v));
            assert!(!fits(&[Some(&proof), Some(&proof)]));
            attach(&mut tape, &[Some(&proof)]).unwrap();
            assert_eq!(tape.run().unwrap().statement.settled_root, tape.post);
            let run = |words| execute(program, &tape.inst, tape.pre, words);
            let arena = tape.arena();
            let exec = run(arena.clone()).unwrap();
            assert_eq!(exec.statement.settled_root, tape.post);
            assert_eq!(exec.statement.outs[1..5], ZERO);
            assert!(SemTileCounts::of(&exec).fits(&counts().unwrap()));
            let at = 2 * arena[super::super::CLAIMS_AT] as usize;
            for offset in [4, 8, 12 + 20, 12 + 40] {
                let mut bad = arena.clone();
                bad[at + offset] ^= 1;
                assert!(run(bad).is_err(), "accepted changed word {offset}");
            }
            let mut bad = arena;
            bad[at + 8] = CHECK + VENUES.len() as u64;
            assert!(run(bad).is_err());
        }
    }

    #[test]
    fn attach_rejects_short_or_long_slot_lists_and_matches_none_placeholders() {
        let t = dealer();
        let (batch, _) = make_batch(t.clone());
        let proof = Proof::Mosaic(Box::new(t));
        let mut short = batch.proving_tape();
        assert!(attach(&mut short, &[]).is_err());
        let mut long = batch.proving_tape();
        assert!(attach(&mut long, &[Some(&proof), None]).is_err());

        let mut keep_held = batch.proving_tape();
        let mut keep_none = batch.proving_tape();
        let other = Proof::Signed { desc: crate::solana_squared::evidence::VkDesc::Signer([9; 32]), signature: [0; 64] };
        attach(&mut keep_held, &[Some(&other)]).unwrap();
        attach(&mut keep_none, &[None]).unwrap();
        assert_eq!(keep_held.arena(), keep_none.arena());

        let max: Vec<Option<&Proof>> = vec![None; MAX_LEFT];
        assert!(fits(&max));
        let over: Vec<Option<&Proof>> = vec![None; MAX_LEFT + 1];
        assert!(!fits(&over));
    }
}
