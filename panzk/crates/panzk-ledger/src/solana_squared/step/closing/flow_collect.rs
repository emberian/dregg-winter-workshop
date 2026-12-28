// SPDX-License-Identifier: AGPL-3.0-or-later
//! An owner takes its cleared order out of the account of notes, as a bound program of ClosingBook (Lean `Pool5FlowCollect`).
//! The account's terms are those of its spends ([`OrderKey`]), so one account key takes both programs. The leg removes one entry
//! of `View::pending`, adds the two notes that the owner's proof names, and moves nothing in the open.

use std::sync::OnceLock;

use dsig_field::keccak::{digest50_to_words, hash_node};

use crate::solana_squared::shielded_amm::flow_clear::{OrderKey, Witness, frontier as put_frontier};
use super::{Claim, Place};
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
#[cfg(test)]
use crate::solana_squared::flow_curve::{FlowOrderSpec, FlowSide};
#[cfg(test)]
use crate::solana_squared::flow_keeper::{FlowClear, FlowLadder, FlowPayee, GRAINS, KeeperFillCap};
use crate::solana_squared::flow_settle::{SelfTerms, self_circuit};
use crate::solana_squared::global_nullifiers::{MAX_DEPTH, START_DEPTH};
use crate::solana_squared::shielded_amm::{ANCHORS, FlowSelfSettle, Shielded, ShieldedKey, View, flow_venue};
use crate::solana_squared::shielded_note::{PENDING_DEPTH, flow_self_settle_binding, note_asset, scope, words};
use crate::solana_squared::shielded_spend::Proven;
use crate::solana_squared::step::{
    FUEL, Ledger, Moves, Root, StepError,
    last_wire::{LastOpening, LastWireProof, hiding},
    tx_of,
};
use crate::solana_squared::{Digest, NATIVE};
use crate::verifier_machine::Descriptor;
use dreggference_wire::pool5::POOL5_QUAD_DEPTH;

// Lean Pool5Leg reserves 21 rows even on the D12 path. Both note
// frontiers use the same packed representation as the order book.
const FRONTIER_ROWS: usize = 21;
const CAP: u64 = 1 << (2 * POOL5_QUAD_DEPTH);

// A post-count of exactly 4^12 needs the next height and its wider count.
fn room_for_pair(next: u64) -> bool { next <= CAP - 3 }

fn put_dw(arena: &mut [u64], cell: usize, d: Root) {
    arena[2 * cell..2 * cell + 4].copy_from_slice(&d);
}

fn put_digest(arena: &mut [u64], cell: usize, d: &Digest) {
    arena[2 * cell..2 * cell + 7].copy_from_slice(&digest50_to_words(d));
}

/// The first output. The spends have 0, 1 and 2.
pub const OP_FLOW_SELF_SETTLE: u64 = 3;
// Offsets in cells of two words, as in Lean `Pool5FlowCollect.transitionM`.
const FRONT: usize = 36;
const POST: usize = FRONT + 6 * FRONTIER_ROWS;
const ANCHOR: usize = POST + 6 * FRONTIER_ROWS;
const END: usize = ANCHOR + 2 * (ANCHORS + 1);
/// The cells of a later entry's record: its leaf, and where the two frontiers after it are.
const RECORD: usize = 6;

/// The table of waiting orders as it grows: at each level a node that waits for its right sibling (Lean `PackedTable.push`).
#[derive(Clone)]
struct Frontier {
    count: usize,
    slots: [Digest; PENDING_DEPTH],
}

impl Frontier {
    fn new() -> Self {
        Self { count: 0, slots: [[0; 50]; PENDING_DEPTH] }
    }

    fn push(&mut self, leaf: &Digest) {
        let mut carry = *leaf;
        for (l, slot) in self.slots.iter_mut().enumerate() {
            if self.count >> l & 1 == 0 {
                *slot = carry;
                break;
            }
            carry = hash_node(&std::mem::replace(slot, [0; 50]), &carry);
        }
        self.count += 1;
    }

    /// The root over the entries, each slot after them being empty (Lean `PackedTable.finish`).
    fn root(&self) -> Digest {
        let (mut right, mut empty) = ([0; 50], [0; 50]);
        for (l, slot) in self.slots.iter().enumerate() {
            right = if self.count >> l & 1 == 1 { hash_node(slot, &right) } else { hash_node(&right, &empty) };
            empty = hash_node(&empty, &empty);
        }
        right
    }

    /// Write the slots at the arena's end and return their cell.
    fn write(&self, arena: &mut Vec<u64>) -> u64 {
        let at = arena.len() / 2;
        arena.resize(arena.len() + 8 * PENDING_DEPTH, 0);
        for (l, slot) in self.slots.iter().enumerate() {
            put_digest(arena, at + 4 * l, slot);
        }
        at as u64
    }
}

/// Only the emitted state book can construct this handle. Loading at run
/// time avoids making all ledger-dependent emitters wait on this book.
#[derive(Clone, Copy)]
pub struct CollectBook(&'static SemVmProgram);

impl CollectBook {
    /// Statement identity of the emitted `pool5_flow_collect_leg.semstate` (SVS1).
    pub const DIGEST: [u8; 48] = [
        0xe2, 0x9e, 0x9c, 0x59, 0x76, 0xc0, 0x61, 0x3f, 0xbc, 0xbd, 0x9f, 0x38,
        0x6c, 0x4b, 0x61, 0x69, 0x37, 0x67, 0x09, 0xd1, 0xfd, 0x5f, 0x22, 0xa5,
        0x5c, 0xf8, 0x3a, 0xca, 0xda, 0x42, 0xe9, 0x85, 0x03, 0x25, 0xf7, 0x44,
        0xdd, 0x79, 0x7a, 0xb7, 0xd1, 0x21, 0x2c, 0x60, 0x02, 0x7e, 0x4e, 0x6d,
    ];

    pub fn load(bytes: &[u8]) -> Result<Self, String> {
        use dsig_field::keccak::{DOMAIN_SEM_BOOK, turboshake256};
        if bytes.len() != 1_203_981 {
            return Err("wrong Flow collection book size".into());
        }
        let mut digest = [0; 48];
        turboshake256(bytes, DOMAIN_SEM_BOOK, &mut digest);
        if digest != Self::DIGEST {
            return Err("different Flow collection book".into());
        }
        static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
        if let Some(book) = BOOK.get() { return Ok(Self(book)); }
        let book = SemVmProgram::from_lean_state_book_bytes(bytes).map_err(|e| format!("Flow collection book: {e:?}"))?;
        if book.book_digest() != &Self::DIGEST || book.state_abi() != Some(StateAbi { nargs: 4, nouts: 17 }) {
            return Err("wrong Flow collection book ABI".into());
        }
        Ok(Self(BOOK.get_or_init(|| book)))
    }
}

/// This checks a D12 account transition. It does not install a bound key or
/// discharge an outstanding custody claim. The account key and room must
/// come from the receiver, independently of the proof.
impl CollectBook {
    pub fn verify_transition(
        self, terms: &OrderKey, inst: Root, claim: &Claim, room: &SemTileCounts, proof: &LastWireProof,
    ) -> Result<(), StepError> {
        let Claim::Leg { before, commitment, moves, vk, .. } = claim else { return Err(StepError::Refused) };
        let place = Place::of(&inst, claim).ok_or(StepError::Refused)?;
        let salt = collection_salt(place.nonce);
        let s = &proof.statement;
        if *vk != terms.fields()[0] || *moves != Moves::lamports(0)
            || tx_of(&salt, &[], std::iter::once(place.key)) != place.tx
            || !std::ptr::eq(proof.program, self.0) || proof.opening != LastOpening::ROOM
            || s.entry_region != 9 || s.arg0 != 0 || s.arg1 != 0 || s.fuel_limit != FUEL
            || s.args != terms.terms() || s.pre_root != *before || s.settled_root != *commitment
            || s.outcome != SemOutcome::Ok || s.outs != outputs(place)
            || proof.proof.trace_shape.tiles.as_ref() != Some(room)
            || proof.proof.trace_shape != self.0.shape_in_room(room)
        {
            return Err(StepError::Refused);
        }
        Ok(proof.verify()?)
    }
}

fn collection_salt(nonce: u64) -> Root {
    [nonce, u64::from_le_bytes(*b"ssq-self"), 0, 0]
}

fn outputs(place: Place) -> [u64; 17] {
    let mut out = [0; 17];
    out[0] = OP_FLOW_SELF_SETTLE;
    out[3..].copy_from_slice(&place.outs());
    out
}

pub struct FlowCollectCandidate {
    terms: Root,
    before: Root,
    pub after: View,
    pub place: Place,
    pub moves: Moves,
    arena: Vec<u64>,
}

impl FlowCollectCandidate {
    /// Stage the first collection after these orders from the same account
    /// and ledger checks as the ordinary receiver. Machine proofs never go
    /// through ordinary admission. This only constructs the VM input.
    pub fn immediate(
        orders: &Witness, notes: &Shielded, ledger: &Ledger, settle: &FlowSelfSettle,
        small: &Descriptor, settlement: &Descriptor, max_later: usize,
    ) -> Result<Self, StepError> {
        let terms = OrderKey::new(&notes.key, small, settlement).map_err(|_| StepError::Refused)?;
        let place = orders.collection_place(&terms, notes, ledger, settle.salt).map_err(|_| StepError::Refused)?;
        Self::prepare(notes.view(), &notes.key, place, settle, small, settlement, max_later)
    }

    /// Stage an owner collection. The caller budgets the number of later
    /// entries independently of the account. Each takes two 24-slot
    /// frontiers and six cells before execution, plus two recursive walks.
    pub fn prepare(
        before: &View, key: &ShieldedKey, place: Place, settle: &FlowSelfSettle,
        small: &Descriptor, settlement: &Descriptor, max_later: usize,
    ) -> Result<Self, StepError> {
        let later = before.pending.keys().rev().position(|cm| cm == &settle.escrow_cm).ok_or(StepError::Refused)?;
        if later > max_later {
            return Err(StepError::Shape("collection suffix exceeds the caller's budget"));
        }
        Self::taking(before, key, place, settle, small, settlement, before.pending.len() - 1 - later)
    }

    /// The same with the entry number `at` taken out, which is that of `settle` in every collection that the program accepts.
    fn taking(
        before: &View, key: &ShieldedKey, place: Place, settle: &FlowSelfSettle, small: &Descriptor, settlement: &Descriptor, at: usize,
    ) -> Result<Self, StepError> {
        let v = &before.nullifiers;
        let terms = OrderKey::new(key, small, settlement).map_err(|_| StepError::Refused)?;
        if settle.salt != collection_salt(place.nonce)
            || tx_of(&settle.salt, &[], std::iter::once(place.key)) != place.tx
            || before.anchors.len() > ANCHORS
            || !room_for_pair(before.notes.note_count())
            || before.pending.len() >= 1 << PENDING_DEPTH
            || at >= before.pending.len()
            || v.start_depth() != START_DEPTH
            || v.max_depth() != MAX_DEPTH
        {
            return Err(StepError::Refused);
        }
        let clear = *before.pending.get(&settle.escrow_cm).ok_or(StepError::Refused)?;
        let binding = flow_self_settle_binding(&scope(&place.inst, &place.key));
        let public = SelfTerms { venue: flow_venue(key), money: note_asset(NATIVE), goods: note_asset(key.asset), clear }
            .public_words(&[settle.escrow_cm, settle.notes[0], settle.notes[1]])
            .ok_or(StepError::Refused)?;
        let Proven::Machine(proof) = &settle.proof else { return Err(StepError::Refused) };
        let streams = hiding::streams(self_circuit(), &public, &binding, proof)?;

        let leaves = before.pending_leaves();
        let taken = *before.pending.keys().nth(at).ok_or(StepError::Refused)?;
        let mut after = before.clone();
        after.take_pending(&taken).map_err(|_| StepError::Refused)?;
        after.add(settle.notes).map_err(|_| StepError::Refused)?;
        after.close();

        let mut arena = vec![0u64; 2 * END];
        put_dw(&mut arena, 0, place.tx);
        put_dw(&mut arena, 2, place.key);
        put_dw(&mut arena, 4, place.inst);
        put_dw(&mut arena, 8, settle.salt);
        let [vk, spend, wide, venue, collect] = terms.fields();
        arena[15] = key.asset;
        for (cell, d) in [(10, vk), (12, venue), (14, collect), (32, spend), (34, wide)] {
            put_dw(&mut arena, cell, d);
        }
        put_dw(&mut arena, 28, after.commitment());
        let next = put_frontier(&mut arena, FRONT, before);
        put_frontier(&mut arena, POST, &after);
        arena[12..14].copy_from_slice(&[place.nonce, place.slot]);
        arena[32..40].copy_from_slice(&[
            next, before.anchors.len() as u64, v.depth() as u64, v.next(),
            at as u64, (leaves.len() - at - 1) as u64, before.reserve[0], before.reserve[1],
        ]);
        put_digest(&mut arena, 20, v.root());
        for (i, a) in before.anchors.iter().chain(after.anchors.last()).enumerate() {
            put_dw(&mut arena, ANCHOR + 2 * i, words(a));
        }

        // The entries before the taken one are on both frontiers, the taken one on the first alone, the later ones on both.
        let mut without = Frontier::new();
        leaves[..at].iter().for_each(|l| without.push(l));
        let mut with = without.clone();
        with.push(&leaves[at]);
        arena[60] = without.write(&mut arena);
        arena[61] = with.write(&mut arena);
        let later = &leaves[at + 1..];
        let walk = arena.len() / 2;
        arena[62] = walk as u64;
        arena.resize(arena.len() + 2 * RECORD * later.len(), 0);
        for (j, leaf) in later.iter().enumerate() {
            with.push(leaf);
            without.push(leaf);
            let cell = walk + j * RECORD;
            put_digest(&mut arena, cell, leaf);
            let offsets = [with.write(&mut arena), without.write(&mut arena)];
            arena[2 * (cell + 4)..2 * (cell + 5)].copy_from_slice(&offsets);
        }
        put_digest(&mut arena, 24, &with.root());
        arena[14] = settlement.append_main_block(&mut arena, &streams)?;
        let moves = Moves::lamports(0);
        Ok(Self { terms: terms.terms(), before: before.commitment(), after, place, moves, arena })
    }

    pub fn expected_outs(&self) -> [u64; 17] {
        outputs(self.place)
    }

    pub fn execute(&self, book: CollectBook) -> Result<SemExecution, StepError> {
        Self::run(book, self.terms, self.before, self.after.commitment(), self.place, self.arena.clone())
    }

    fn run(
        book: CollectBook, terms: Root, before: Root, after: Root, place: Place, arena: Vec<u64>,
    ) -> Result<SemExecution, StepError> {
        let exec = book.0.execute_with_args(9, 0, 0, &terms, FUEL, before, arena)?;
        let s = &exec.statement;
        if s.outcome != SemOutcome::Ok || s.settled_root != after || s.outs != outputs(place) {
            return Err(StepError::Refused);
        }
        Ok(exec)
    }

    /// The closing key selects the room independently of this candidate.
    pub fn prove(self, book: CollectBook, room: &SemTileCounts, seed: [u8; 32]) -> Result<LastWireProof, StepError> {
        if self.arena.len() > room.arena_words {
            return Err(StepError::Shape("collection input exceeds its room"));
        }
        let exec = Self::run(book, self.terms, self.before, self.after.commitment(), self.place, self.arena)?;
        if !SemTileCounts::of(&exec).fits(room) {
            return Err(StepError::Shape("pool5_flow_collect_leg exceeds its room"));
        }
        Ok(LastWireProof::of(book.0, exec, LastOpening::ROOM, room, seed)?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solana_squared::shielded_note::pending_growing;

    /// An account in which an order for two lots waits between two others, and its owner's settlement.
    struct Sample {
        key: ShieldedKey,
        terms: Root,
        place: Place,
        settle: FlowSelfSettle,
        view: View,
    }

    fn sample(spend: &Descriptor, settlement: &Descriptor) -> Result<Sample, StepError> {
        let refused = |_: String| StepError::Refused;
        let key = ShieldedKey { asset: 7, pool: [0x21; 50], slack: [0; 2], floor: 1, epoch_slots: 16, out: None };
        let terms = OrderKey::new(&key, spend, settlement).map_err(refused)?.terms();
        let (inst, account) = ([1, 2, 3, 4], [5, 6, 7, 8]);
        let ladder = FlowLadder { base: 10, step: 1, size: 7 };
        let clear = FlowClear::new(&ladder, 60, 128, GRAINS).ok_or(StepError::Refused)?;
        let collateral_per_lot = ladder.collateral(FlowSide::Buy, 70).ok_or(StepError::Refused)?;
        let cap = KeeperFillCap {
            venue_id: flow_venue(&key),
            spec: FlowOrderSpec { side: FlowSide::Buy, lot_qty: 2, limit_tick: 70 },
            collateral_per_lot,
            amount: 2 * collateral_per_lot + 5,
            owner: [0x11; 32],
            salt: [0x22; 24],
            to: FlowPayee { money_owner: [0x41; 32], goods_owner: [0x42; 32], salt: [0x43; 24] },
        };
        let binding = flow_self_settle_binding(&scope(&inst, &account));
        let of = SelfTerms { venue: flow_venue(&key), money: note_asset(NATIVE), goods: note_asset(key.asset), clear };
        let (settled, amounts, proof) = of.prove_machine(&cap, &binding, [0x81; 32]).map_err(refused)?;
        let salt = collection_salt(0);
        let settle = FlowSelfSettle { escrow_cm: settled[0], notes: [settled[1], settled[2]], amounts, proof, salt };
        let place = Place { tx: tx_of(&salt, &[], std::iter::once(account)), nonce: 0, slot: 101, key: account, inst };
        let mut view = View::new();
        view.notes.push(&[0x31; 32]).ok_or(StepError::Refused)?;
        view.reserve = [3, 7];
        view.close();
        for cm in [[1; 32], settle.escrow_cm, [0xff; 32]] {
            view.add_pending(cm, clear).map_err(refused)?;
        }
        Ok(Sample { key, terms, place, settle, view })
    }

    fn descriptor(name: &str) -> Descriptor {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm/verifier");
        super::super::descriptor(&dir, name).unwrap()
    }

    #[test]
    fn a_growing_table_of_waiting_orders_has_the_root_of_the_state() {
        let clear = FlowClear { tick: 3, price: 1_000_000, size: 1_000, k_buy: 256, k_sell: 128 };
        let (base, mut view, mut f) = ([0x42; 50], View::new(), Frontier::new());
        for i in 1u8..=17 {
            view.add_pending([i; 32], clear).unwrap();
            f.push(view.pending_leaves().last().unwrap());
            let root = dsig_field::keccak::digest50_framed(b"solana-squared.flow-pending/v2", &[&base, &f.root()]);
            assert_eq!(root, pending_growing(&base, &view.pending_leaves()), "{i}");
        }
    }

    #[test]
    fn suffix_budget_and_anchor_rollover_match_the_account() {
        assert!(room_for_pair(CAP - 3));
        assert!(!room_for_pair(CAP - 2));
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm");
        let book = CollectBook::load(&std::fs::read(dir.join("pool5_flow_collect_leg.semstate")).unwrap()).unwrap();
        let small = descriptor("pool5");
        let settlement = descriptor("flow_self_settle");
        let Sample { key, place, settle, mut view, .. } = sample(&small, &settlement).unwrap();
        let mine = settle.escrow_cm;
        view.pending.retain(|cm, _| *cm == mine);
        let x = u64::from_be_bytes(mine[..8].try_into().unwrap());
        let mut earlier = Vec::new();
        for j in 1..=8 {
            let mut cm = mine;
            cm[..8].copy_from_slice(&x.checked_add(j).unwrap().to_be_bytes());
            let clear = FlowClear { price: 100 + j, ..view.pending[&mine] };
            view.add_pending(cm, clear).unwrap();
            earlier.push((cm, clear));
        }
        let prepare = |v: &View, budget| FlowCollectCandidate::prepare(v, &key, place, &settle, &small, &settlement, budget);
        assert!(matches!(prepare(&view, 7), Err(StepError::Shape(_))));
        for (n, later) in [(ANCHORS - 1, 8), (ANCHORS, 4), (ANCHORS, 0)] {
            view.anchors = (0..n).map(|i| [i as u8; 32]).collect();
            let c = prepare(&view, later).unwrap();
            let counts = SemTileCounts::of(&c.execute(book).unwrap());
            assert_eq!(counts.activations[10..], [later + 1, (2 * later + 1) * (PENDING_DEPTH + 1), 2 * (PENDING_DEPTH + 1)]);
            let keep = &view.anchors[n.saturating_sub(ANCHORS - 1)..];
            assert_eq!(&c.after.anchors[..ANCHORS - 1], keep);
            assert_eq!(c.after.anchors.last(), Some(&c.after.notes.root()));
            let mut expected = view.pending.clone();
            expected.remove(&mine);
            assert_eq!(c.after.pending, expected);
            for _ in 0..4.min(later) {
                let (old, clear) = earlier.pop().unwrap();
                view.take_pending(&old).unwrap();
                let mut cm = mine;
                cm[..8].copy_from_slice(&x.checked_sub(earlier.len() as u64 + 1).unwrap().to_be_bytes());
                view.add_pending(cm, clear).unwrap();
            }
        }
    }

    #[test]
    fn the_collection_proof_matches_the_actual_batch_claim() {
        use crate::solana_squared::step::{Auth, Batch, StepLeg, Transaction, account, short};
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm");
        let book = CollectBook::load(&std::fs::read(dir.join("pool5_flow_collect_leg.semstate")).unwrap()).unwrap();
        let small = descriptor("pool5");
        let settlement = descriptor("flow_self_settle");
        let Sample { key, place, settle, view, .. } = sample(&small, &settlement).unwrap();
        let terms = OrderKey::new(&key, &small, &settlement).unwrap();
        let c = FlowCollectCandidate::prepare(&view, &key, place, &settle, &small, &settlement, 2).unwrap();
        let record = account(&short(&key.digest()), &view.commitment());
        let mut ledger = Ledger::genesis(vec![(place.key, record)], &[]).unwrap();
        ledger.slot = place.slot;
        let mut batch = Batch::new(place.inst, &ledger);
        let tx = Transaction {
            salt: settle.salt,
            legs: vec![StepLeg { key: place.key, commitment: c.after.commitment(), moves: Moves::lamports(0), auth: Auth::Claimed }],
            ..Transaction::default()
        };
        batch.transaction(&tx).unwrap();
        let [claim] = batch.claims() else { panic!("expected just the collection claim") };
        assert_eq!(Place::of(&place.inst, claim), Some(place));

        // Size the fixture before proving. No room is read from the proof.
        let room = SemTileCounts::of(&c.execute(book).unwrap());
        eprintln!("collection fixture {room:?}");
        let start = std::time::Instant::now();
        let mut proof = c.prove(book, &room, [92; 32]).unwrap();
        eprintln!("collection proof in {:?}, {} bytes", start.elapsed(), proof.proof.to_bytes().len());
        let verify = |claim: &Claim, room: &SemTileCounts, proof: &LastWireProof| book.verify_transition(&terms, place.inst, claim, room, proof);
        verify(claim, &room, &proof).unwrap();
        let mut wrong = room.clone();
        wrong.activations[9] += 1;
        assert!(verify(claim, &wrong, &proof).is_err());
        assert!(book.verify_transition(&terms, [0; 4], claim, &room, &proof).is_err());
        for i in 0..8 {
            let mut other = claim.clone();
            let Claim::Leg { tx, key, commitment, moves, before, vk, nonce, slot } = &mut other else { unreachable!() };
            let field = [&mut tx[0], &mut key[0], &mut commitment[0], &mut moves.asset,
                         &mut before[0], &mut vk[0], nonce, slot].into_iter().nth(i).unwrap();
            *field ^= 1;
            assert!(verify(&other, &room, &proof).is_err(), "claim field {i}");
        }
        proof.proof.opening.commitment.root[0] ^= 1;
        assert!(verify(claim, &room, &proof).is_err());
    }

    /// A real settlement by the emitted book, from three waiting orders and from one. The entry that leaves is the settled one: with the same proof, a run that takes
    /// a neighbour out instead, whole and consistent in every other part, is refused.
    #[test]
    fn an_owner_collects_its_order_and_no_other_leaves() {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm");
        let mut bytes = std::fs::read(dir.join("pool5_flow_collect_leg.semstate")).unwrap();
        let program = CollectBook::load(&bytes).unwrap();
        bytes[0] ^= 1;
        assert!(CollectBook::load(&bytes).is_err());
        let small = descriptor("pool5");
        let settlement = descriptor("flow_self_settle");
        let Sample { key, terms, place, settle, view: three } = sample(&small, &settlement).unwrap();

        let mut one = three.clone();
        one.pending.retain(|cm, _| *cm == settle.escrow_cm);
        for (view, left) in [(&one, 0), (&three, 2)] {
            let c = FlowCollectCandidate::prepare(view, &key, place, &settle, &small, &settlement, 2).unwrap();
            assert_eq!((c.after.pending.len(), c.after.notes.shape().0, c.after.reserve), (left, 3, view.reserve));
            let e = c.execute(program).unwrap();
            let counts = SemTileCounts::of(&e);
            eprintln!("collect with {left} left: {counts:?}");
            assert_eq!(c.terms, terms);
            assert!(FlowCollectCandidate::prepare(&c.after, &key, place, &settle, &small, &settlement, 2).is_err());
            // The terms, the place, the salt, the state, the counts and the entry's place are each held.
            for i in [0, 4, 8, 12, 15, 16, 20, 24, 28, 32, 33, 34, 35, 36, 37, 38, 39, 40, 48, 56, 64, 68, 2 * FRONT, 2 * POST, 2 * ANCHOR] {
                let mut bad = c.arena.clone();
                bad[i] ^= 1;
                if let Ok(x) = program.0.execute_with_args(9, 0, 0, &terms, FUEL, c.before, bad) {
                    let s = &x.statement;
                    assert!(s.outcome != SemOutcome::Ok || s.settled_root != c.after.commitment() || s.outs != c.expected_outs(), "word {i}");
                }
            }
        }
        let mine = three.pending.keys().position(|cm| *cm == settle.escrow_cm).unwrap();
        for at in 0..3 {
            let c = FlowCollectCandidate::taking(&three, &key, place, &settle, &small, &settlement, at).unwrap();
            assert_eq!(c.execute(program).is_ok(), at == mine, "entry {at}");
        }
    }
}
