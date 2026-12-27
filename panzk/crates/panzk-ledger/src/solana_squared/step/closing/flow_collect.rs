// SPDX-License-Identifier: AGPL-3.0-or-later
//! Owner-only deferred flow settlement (`PanZk.Pool.FlowSelfSettle`) as a `ClosingBook`
//! lane-18 (`boundKey` head `23`) program (`SolanaSquaredPool5FlowCollect.lean`).
//!
//! Advances the exact live `shielded_amm::View` commitment (`solana-squared.shielded/v3` +
//! `flow-pending/v2` + `flow-reserve/v1` + `shielded-notes/v1` + `global-nullifiers/v1`):
//! removes the collected `(escrow_cm, clear)` from `View::pending` via packed binary
//! Merkle-frontier shift (`Pending.take`), appends the two payout commitments `[money_cm, goods_cm]`
//! to the note frontier and rolling anchor window, preserves `global_nullifiers` and `reserve`,
//! and verifies the hiding-slab `FlowSelfSettle.selfKey` proof through `TransparentMachine`.

use dsig_field::keccak::{digest50_to_words, hash_node};
use dreggference_wire::pool5::POOL5_QUAD_DEPTH;

use super::{Place, ProvenKey, ProvenLeg};
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::solana_squared::flow_settle::{SelfTerms, self_circuit};
use crate::solana_squared::global_nullifiers::{MAX_DEPTH, START_DEPTH};
use crate::solana_squared::shielded_amm::{ANCHORS, FlowSelfSettle, ShieldedKey, View, flow_venue};
use crate::solana_squared::shielded_note::{
    PENDING_DEPTH, flow_self_settle_binding, note_asset, pending_leaf, scope, words,
};
use crate::solana_squared::shielded_spend::Proven;
use crate::solana_squared::step::{
    FUEL, LIMIT, Moves, Root, StepError, chain, short,
    last_wire::{LastOpening, LastWireProof, hiding},
    tx_of,
};
use crate::solana_squared::{Asset, Digest, NATIVE};
use crate::verifier_machine::Descriptor;

/// `"SSQP5FC1"` domain tag matching `SolanaSquaredPool5FlowCollect.tagPool5FlowCollect`.
pub const TAG_POOL5_FLOW_COLLECT: u64 = 0x5353515035464331;
/// Published op kind in output slot 0 (distinct from `Pool5Spend` ops `0, 1, 2`).
pub const OP_KIND_FLOW_SELF_SETTLE: u64 = 3;
const ABI: StateAbi = StateAbi { nargs: 4, nouts: 17 };

const POOL5_DEPTH_MAX: usize = 20;
const FRONTIER_ROWS: usize = POOL5_DEPTH_MAX + 1;
const FRONT_AT: usize = 32;
const POST_AT: usize = FRONT_AT + 6 * FRONTIER_ROWS;
const ANCHORS_AT: usize = POST_AT + 6 * FRONTIER_ROWS;
const AFTER_ANCHORS: usize = ANCHORS_AT + 2 * (ANCHORS + 1);
const FRONTIER_CELLS: usize = PENDING_DEPTH * 4;
const SUFFIX_REC_CELLS: usize = 6;

fn put_dw(arena: &mut [u64], cell: usize, d: Root) {
    assert_eq!(cell % 2, 0, "readD cell must be even");
    arena[2 * cell..2 * cell + 4].copy_from_slice(&d);
}

fn put_digest(arena: &mut [u64], cell: usize, d: &Digest) {
    assert_eq!(cell % 2, 0, "readNode cell must be even");
    arena[2 * cell..2 * cell + 7].copy_from_slice(&digest50_to_words(d));
    arena[2 * cell + 7] = 0;
}

/// Parse `(next, packed_left_commitments)` from `View::to_bytes()` without exposing private internals.
fn put_note_frontier(arena: &mut [u64], cell: usize, view: &View) -> u64 {
    let raw = view.to_bytes();
    let next = u32::from_le_bytes(raw[..4].try_into().expect("next u32"));
    let count: usize = (0..POOL5_QUAD_DEPTH).map(|l| ((next >> (2 * l)) & 3) as usize).sum();
    let packed = &raw[4..4 + 32 * count];
    for (j, cm) in packed.chunks_exact(32).enumerate() {
        put_dw(arena, cell + 2 * j, words(cm.try_into().expect("32-byte commitment")));
    }
    u64::from(next)
}

/// Canonical depth-24 binary Merkle frontier matching `SolanaSquaredPool5FlowCollect`
/// Regions 11 (`pendingPushProg`) and 12 (`pendingFinalizeProg`) bit-for-bit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PendingFrontier {
    pub count: usize,
    pub slots: [Digest; PENDING_DEPTH],
}

impl Default for PendingFrontier {
    fn default() -> Self {
        Self { count: 0, slots: [[0; 50]; PENDING_DEPTH] }
    }
}

impl PendingFrontier {
    /// Append one 50-byte pending leaf (`hash_node` = `pair 27`).
    pub fn push(&mut self, leaf: Digest) -> Result<(), StepError> {
        if self.count >= (1usize << PENDING_DEPTH) {
            return Err(StepError::Refused);
        }
        let mut carry = leaf;
        let mut idx = self.count;
        for slot in &mut self.slots {
            if idx & 1 == 1 {
                carry = hash_node(slot, &carry);
                *slot = [0; 50];
                idx >>= 1;
            } else {
                *slot = carry;
                self.count += 1;
                return Ok(());
            }
        }
        Err(StepError::Refused)
    }

    /// Finalize into the exact depth-24 root (`shielded_note::pending_climb(leaves, 0).0`).
    pub fn root(&self) -> Digest {
        let mut acc = [0u8; 50];
        let mut emp = [0u8; 50];
        let mut idx = self.count;
        for slot in &self.slots {
            if idx & 1 == 1 {
                acc = hash_node(slot, &acc);
            } else {
                acc = hash_node(&acc, &emp);
            }
            emp = hash_node(&emp, &emp);
            idx >>= 1;
        }
        acc
    }

    fn write_to_arena(&self, arena: &mut Vec<u64>) -> usize {
        let start_cell = arena.len() / 2;
        assert_eq!(start_cell % 2, 0);
        arena.resize(arena.len() + 2 * FRONTIER_CELLS, 0);
        for (l, slot) in self.slots.iter().enumerate() {
            put_digest(arena, start_cell + 4 * l, slot);
        }
        start_cell
    }
}

/// Account terms pinned under `ClosingBook` lane 18 (`boundKey` head `23`) for `Pool5FlowCollect`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FlowCollectTerms {
    pub asset: Asset,
    pub key: Root,
    pub venue: Root,
    pub self_settle_desc: Root,
}

impl FlowCollectTerms {
    pub fn new(key: &ShieldedKey, self_settle_desc: &Descriptor) -> Result<Self, StepError> {
        if key.asset == NATIVE || key.on_l1() || key.floor == 0 || key.floor >= LIMIT {
            return Err(StepError::Refused);
        }
        let venue = words(&flow_venue(key));
        let desc = self_settle_desc.digest();
        if venue == [0; 4] || desc == [0; 4] {
            return Err(StepError::Refused);
        }
        Ok(Self {
            asset: key.asset,
            key: short(&key.digest()),
            venue,
            self_settle_desc: desc,
        })
    }

    pub fn commitment(&self) -> Root {
        chain(&[
            [TAG_POOL5_FLOW_COLLECT, self.asset, START_DEPTH as u64, MAX_DEPTH as u64],
            self.key,
            self.venue,
            self.self_settle_desc,
        ])
    }

    pub fn proven_key(&self, shapes: Vec<Root>) -> ProvenKey {
        ProvenKey { terms: self.commitment(), shapes, asset: self.asset }
    }
}

pub fn flow_collect_program_from_bytes(bytes: &[u8]) -> Result<SemVmProgram, StepError> {
    let p = SemVmProgram::from_lean_state_book_bytes(bytes)
        .map_err(|_| StepError::Shape("pool5_flow_collect_leg book"))?;
    if p.state_abi() != Some(ABI) {
        return Err(StepError::Shape("pool5_flow_collect_leg ABI"));
    }
    Ok(p)
}

/// Prepared `Pool5FlowCollect` lane-18 execution witness over a live `shielded_amm::View`.
pub struct FlowCollectCandidate {
    pub terms: FlowCollectTerms,
    pub before: Root,
    pub after: View,
    pub place: Place,
    pub moves: Moves,
    pub arena: Vec<u64>,
}

impl FlowCollectCandidate {
    /// Prepare a `Pool5FlowCollect` execution witness for `settle`, checking `FlowClear`,
    /// `tx` opening, `Proven::Machine` child proof, and packed `Pending.take` frontiers.
    pub fn prepare(
        before: &View,
        key: &ShieldedKey,
        place: Place,
        settle: &FlowSelfSettle,
        self_settle_desc: &Descriptor,
    ) -> Result<Self, StepError> {
        let terms = FlowCollectTerms::new(key, self_settle_desc)?;
        if tx_of(&settle.salt, &[], std::iter::once(place.key)) != place.tx
            || before.anchors.len() > ANCHORS
            || before.nullifiers.start_depth() != START_DEPTH
            || before.nullifiers.max_depth() != MAX_DEPTH
            || settle.escrow_cm == [0; 32]
            || settle.notes.contains(&[0; 32])
        {
            return Err(StepError::Refused);
        }
        let clear = *before.pending.get(&settle.escrow_cm).ok_or(StepError::Refused)?;
        if !clear.well_formed() {
            return Err(StepError::Refused);
        }
        let idx = before
            .pending
            .keys()
            .position(|cm| cm == &settle.escrow_cm)
            .ok_or(StepError::Refused)?;
        let leaves: Vec<Digest> = before
            .pending
            .iter()
            .map(|(cm, c)| pending_leaf(cm, &c.to_bytes()))
            .collect();
        let suffix_leaves = &leaves[idx + 1..];
        if leaves.len() >= (1usize << PENDING_DEPTH) {
            return Err(StepError::Refused);
        }

        let pool_scope = scope(&place.inst, &place.key);
        let binding = flow_self_settle_binding(&pool_scope);
        let self_terms = SelfTerms {
            venue: flow_venue(key),
            money: note_asset(NATIVE),
            goods: note_asset(key.asset),
            clear,
        };
        let pub_words = self_terms
            .public_words(&[settle.escrow_cm, settle.notes[0], settle.notes[1]])
            .ok_or(StepError::Refused)?;
        let Proven::Machine(proof) = &settle.proof else {
            return Err(StepError::Refused);
        };
        let streams = hiding::streams(self_circuit(), &pub_words, &binding, proof)?;

        // Advance the live View identically to `Op::FlowSelfSettle`.
        let mut after = before.clone();
        after.pending.remove(&settle.escrow_cm).ok_or(StepError::Refused)?;
        for cm in settle.notes {
            after.notes.push(&cm).ok_or(StepError::Refused)?;
        }
        after.anchors.push(after.notes.root());
        let trim = after.anchors.len().saturating_sub(ANCHORS);
        after.anchors.drain(..trim);

        // Build canonical prefix frontier at `idx`, pre-frontier at `idx + 1`, and suffix steps.
        let mut pre_f0 = PendingFrontier::default();
        for &l in &leaves[..idx] {
            pre_f0.push(l)?;
        }
        let mut pre_f = pre_f0.clone();
        pre_f.push(leaves[idx])?;
        let mut post_f = pre_f0.clone();

        let mut arena = vec![0u64; 2 * AFTER_ANCHORS];
        put_dw(&mut arena, 0, place.tx);
        put_dw(&mut arena, 2, place.key);
        put_dw(&mut arena, 4, place.inst);
        arena[2 * 6] = place.nonce;
        arena[2 * 6 + 1] = place.slot;
        arena[2 * 7 + 1] = terms.asset;
        put_dw(&mut arena, 8, settle.salt);
        put_dw(&mut arena, 10, terms.key);
        put_dw(&mut arena, 12, terms.venue);
        put_dw(&mut arena, 14, terms.self_settle_desc);
        put_dw(&mut arena, 28, after.commitment());

        let next = put_note_frontier(&mut arena, FRONT_AT, before);
        put_note_frontier(&mut arena, POST_AT, &after);
        arena[2 * 16] = next;
        arena[2 * 16 + 1] = before.anchors.len() as u64;
        arena[2 * 17] = before.nullifiers.depth() as u64;
        arena[2 * 17 + 1] = before.nullifiers.next();
        arena[2 * 18] = idx as u64;
        arena[2 * 18 + 1] = suffix_leaves.len() as u64;
        arena[2 * 19] = before.reserve[0];
        arena[2 * 19 + 1] = before.reserve[1];
        put_digest(&mut arena, 20, before.nullifiers.root());

        // Pre-collection root over all `leaves` (authenticated against `pre_f` finalized).
        let mut full_pre = pre_f.clone();
        for &l in suffix_leaves {
            full_pre.push(l)?;
        }
        put_digest(&mut arena, 24, &full_pre.root());

        for (i, a) in before.anchors.iter().chain(after.anchors.last()).enumerate() {
            put_dw(&mut arena, ANCHORS_AT + 2 * i, words(a));
        }

        let pre_fp0 = pre_f0.write_to_arena(&mut arena);
        let pre_fp1 = pre_f.write_to_arena(&mut arena);
        arena[2 * 30] = pre_fp0 as u64;
        arena[2 * 30 + 1] = pre_fp1 as u64;

        let mut step_ptrs = Vec::with_capacity(suffix_leaves.len());
        for &leaf in suffix_leaves {
            pre_f.push(leaf)?;
            post_f.push(leaf)?;
            let next_pre = pre_f.write_to_arena(&mut arena);
            let next_post = post_f.write_to_arena(&mut arena);
            step_ptrs.push((leaf, next_pre, next_post));
        }
        let suffix_ptr = arena.len() / 2;
        assert_eq!(suffix_ptr % 2, 0);
        arena[2 * 31] = suffix_ptr as u64;
        arena.resize(arena.len() + 2 * SUFFIX_REC_CELLS * step_ptrs.len(), 0);
        for (j, (leaf, next_pre, next_post)) in step_ptrs.into_iter().enumerate() {
            let rec = suffix_ptr + j * SUFFIX_REC_CELLS;
            put_digest(&mut arena, rec, &leaf);
            arena[2 * (rec + 4)] = next_pre as u64;
            arena[2 * (rec + 4) + 1] = next_post as u64;
        }

        let child_base = self_settle_desc.append_main_block(&mut arena, &streams)?;
        arena[2 * 7] = child_base;

        Ok(Self {
            terms,
            before: before.commitment(),
            after,
            place,
            moves: Moves { lamports: 0, asset: key.asset, amount: 0 },
            arena,
        })
    }

    pub fn expected_outs(&self) -> [u64; 17] {
        let mut out = [0u64; 17];
        out[0] = OP_KIND_FLOW_SELF_SETTLE;
        out[1] = 0;
        out[2] = 0;
        out[3..].copy_from_slice(&self.place.outs());
        out
    }

    pub fn execute(&self, program: &SemVmProgram) -> Result<SemExecution, StepError> {
        let exec = program.execute_with_args(
            9,
            0,
            0,
            &self.terms.commitment(),
            FUEL,
            self.before,
            self.arena.clone(),
        )?;
        let s = &exec.statement;
        if s.outcome != SemOutcome::Ok
            || s.settled_root != self.after.commitment()
            || s.outs != self.expected_outs()
        {
            return Err(StepError::Refused);
        }
        Ok(exec)
    }

    pub fn prove(
        &self,
        program: &'static SemVmProgram,
        room: &SemTileCounts,
        seed: [u8; 32],
    ) -> Result<LastWireProof, StepError> {
        let exec = self.execute(program)?;
        if !SemTileCounts::of(&exec).fits(room) {
            return Err(StepError::Shape("pool5_flow_collect_leg exceeds its room"));
        }
        Ok(LastWireProof::of(program, exec, LastOpening::ROOM, room, seed)?)
    }

    pub fn bound(
        &self,
        program: &'static SemVmProgram,
        room: &SemTileCounts,
        shape: &Descriptor,
        shapes: Vec<Root>,
        seed: [u8; 32],
    ) -> Result<ProvenLeg, StepError> {
        Ok(ProvenLeg {
            key: self.terms.proven_key(shapes),
            shape: shape.clone(),
            proof: self.prove(program, room, seed)?,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bushel_host::digest50;
    use crate::solana_squared::flow_keeper::FlowClear;
    use crate::solana_squared::shielded_note::pending_growing;

    fn sample_clear(tick: u8) -> FlowClear {
        FlowClear { tick, price: 1_000_000, size: 1_000, k_buy: 256, k_sell: 128 }
    }

    #[test]
    fn pending_frontier_matches_shielded_note_pending_growing() {
        let base: Digest = [0x42; 50];
        let mut leaves = Vec::new();
        let mut f = PendingFrontier::default();
        for i in 0u8..17 {
            let mut cm = [0u8; 32];
            cm[0] = i + 1;
            let leaf = pending_leaf(&cm, &sample_clear(i).to_bytes());
            leaves.push(leaf);
            f.push(leaf).unwrap();
            let got = digest50(b"solana-squared.flow-pending/v2", &[&base, &f.root()]);
            let want = pending_growing(&base, &leaves);
            assert_eq!(got, want, "mismatch at {} leaves", leaves.len());
        }
    }

    #[test]
    fn pending_frontier_middle_and_sole_removal_exact() {
        let base: Digest = [0x99; 50];
        let leaves: Vec<Digest> = (1u8..=5)
            .map(|i| pending_leaf(&[i; 32], &sample_clear(i).to_bytes()))
            .collect();
        // Remove middle element idx = 2 from 5 leaves.
        let idx = 2usize;
        let mut pre_f0 = PendingFrontier::default();
        for &l in &leaves[..idx] {
            pre_f0.push(l).unwrap();
        }
        let mut pre_f = pre_f0.clone();
        pre_f.push(leaves[idx]).unwrap();
        let mut post_f = pre_f0;
        for &l in &leaves[idx + 1..] {
            pre_f.push(l).unwrap();
            post_f.push(l).unwrap();
        }
        assert_eq!(
            digest50(b"solana-squared.flow-pending/v2", &[&base, &pre_f.root()]),
            pending_growing(&base, &leaves)
        );
        let mut remaining = leaves.clone();
        remaining.remove(idx);
        assert_eq!(
            digest50(b"solana-squared.flow-pending/v2", &[&base, &post_f.root()]),
            pending_growing(&base, &remaining)
        );
        // Removing sole element leaves empty pending table -> pending_growing returns bare base.
        assert_eq!(pending_growing(&base, &[]), base);
    }

    #[test]
    fn flow_collect_terms_commitment_and_bound_vk_distinct() {
        let a = FlowCollectTerms { asset: 7, key: [1; 4], venue: [2; 4], self_settle_desc: [3; 4] };
        let b = FlowCollectTerms { asset: 8, ..a };
        let c = FlowCollectTerms { venue: [9; 4], ..a };
        let d = FlowCollectTerms { self_settle_desc: [10; 4], ..a };
        assert_ne!(a.commitment(), b.commitment());
        assert_ne!(a.commitment(), c.commitment());
        assert_ne!(a.commitment(), d.commitment());
        let pk = a.proven_key(vec![[11; 4]]);
        assert_ne!(pk.bound_vk(), pk.vk());
    }

    /// End-to-end live execution test through the Lean-emitted `pool5_flow_insert_leg.semstate`
    /// (and optionally `pool5_flow_collect_leg.semstate` when `POOL5_FLOW_COLLECT_SEMSTATE` +
    /// `FLOW_SELF_SETTLE_DESC` are also set) with real `Proven::Machine` proofs and negative
    /// tamper controls.
    #[test]
    fn live_flow_insert_then_flow_collect_through_emitted_books() {
        let Ok(insert_path) = std::env::var("POOL5_FLOW_INSERT_SEMSTATE") else { return };
        let Ok(pool5_desc_path) = std::env::var("POOL5_DESC") else { return };

        use super::super::flow_insert::{FlowInsertCandidate, flow_insert_program_from_bytes};
        use crate::solana_squared::flow_curve::{FlowOrderSpec, FlowSide};
        use crate::solana_squared::flow_keeper::{FlowLadder, FlowPayee, GRAINS, KeeperFillCap};
        use crate::solana_squared::global_nullifiers::GlobalArchive;
        use crate::solana_squared::shielded_note::{
            Owned, Spending, WayOut, flow_order_binding_of, owner_of,
        };
        use dreggference_wire::pool5::{DrgPool5Note, SparsePool5Tree};

        let insert_prog = flow_insert_program_from_bytes(&std::fs::read(&insert_path).unwrap()).unwrap();
        let pool5_desc = Descriptor::from_bytes(&std::fs::read(&pool5_desc_path).unwrap()).unwrap();

        let pool_addr: [u8; 50] = [0x21; 50];
        let key = ShieldedKey {
            asset: 7,
            pool: pool_addr,
            slack: [0; 2],
            floor: 1,
            epoch_slots: 16,
            out: Some(WayOut { verifier: [0xC1; 32], key: [0xC2; 32], tier: 1, legs: false }),
        };
        assert!(!key.on_l1());
        let inst: Root = [1, 2, 3, 4];
        let acct: Root = [5, 6, 7, 8];
        let pool_scope = scope(&inst, &acct);
        let venue = flow_venue(&key);
        let money = note_asset(NATIVE);
        let goods = note_asset(key.asset);

        // Build real buy order cap + clearing terms.
        let ladder = FlowLadder { base: 10, step: 1, size: 7 };
        let clear = FlowClear::new(&ladder, 60, 128, GRAINS).unwrap();
        let coll = ladder.collateral(FlowSide::Buy, 70).unwrap();
        let cap = KeeperFillCap {
            venue_id: venue,
            spec: FlowOrderSpec { side: FlowSide::Buy, lot_qty: 2, limit_tick: 70 },
            collateral_per_lot: coll,
            amount: 2 * coll + 5,
            owner: [0x11; 32],
            salt: [0x22; 24],
            to: FlowPayee { money_owner: [0x41; 32], goods_owner: [0x42; 32], salt: [0x43; 24] },
        };
        let escrow_note = cap.escrow(&money, &goods);
        let escrow_cm = escrow_note.commitment();

        // Seed View + SparsePool5Tree with one native note funding the escrow + two change notes.
        let spend_key = [0x51; 32];
        let guard = [0x52; 32];
        let owner = owner_of(&spend_key, &guard);
        let input_note = DrgPool5Note::standard(money, escrow_note.amount + 100, owner, [0x53; 24]);
        let change0 = DrgPool5Note::standard(money, 60, owner, [0x54; 24]);
        let change1 = DrgPool5Note::standard(money, 40, owner, [0x55; 24]);

        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        tree.insert(input_note.commitment()).unwrap();
        let mut view = View::new();
        view.notes.push(&input_note.commitment()).unwrap();
        view.anchors.push(view.notes.root());
        assert_eq!(view.notes.root(), tree.root());

        // Pre-seed two surrounding pending escrows (one < escrow_cm, one > escrow_cm) so insert + collect
        // test middle-slot sortedness, prefix/suffix frontier shifts, AND sole-escrow 1->0 below.
        let mut lo_cm = [0x00; 32];
        lo_cm[31] = 1;
        let hi_cm = [0xff; 32];
        assert!(lo_cm < escrow_cm && escrow_cm < hi_cm);
        view.pending.insert(lo_cm, clear);
        view.pending.insert(hi_cm, clear);

        // 1. Live `Pool5FlowInsert`: prove real `Pool5Spend` (`flow-order/v2`) and execute emitted `insert_prog`.
        let until = 500u64;
        let ct_digest = [0x77; 32];
        let order_binding = flow_order_binding_of(&pool_scope, &venue, until, &ct_digest);
        let owned = Owned { key: spend_key, guard, note: input_note };
        let spend = Spending::new(
            pool_scope,
            order_binding,
            &owned,
            0,
            &tree,
            [escrow_note, change0, change1],
            0,
        )
        .unwrap()
        .prove_machine([0x61; 32])
        .unwrap();
        assert_eq!(spend.made[0], escrow_cm);

        let mut archive = GlobalArchive::new();
        let r0 = archive.insert(&spend.nullifiers[0]).unwrap();
        let r1 = archive.insert(&spend.nullifiers[1]).unwrap();
        let insert_place = Place { tx: [9, 8, 7, 6], nonce: 1, slot: 100, key: acct, inst };
        let insert_cand = FlowInsertCandidate::prepare(
            &view,
            &key,
            insert_place,
            &spend,
            &[r0, r1],
            until,
            &ct_digest,
            clear,
            &pool5_desc,
            &pool5_desc,
        )
        .unwrap();
        let insert_exec = insert_cand.execute(&insert_prog).unwrap();
        assert_eq!(insert_exec.statement.settled_root, insert_cand.after.commitment());
        assert_eq!(insert_cand.after.pending.len(), 3);
        eprintln!("live Pool5FlowInsert OK: counts={:?}", SemTileCounts::of(&insert_exec));

        // Negative control on insert_prog: tampered post-root in arena refused.
        let mut bad_insert = FlowInsertCandidate {
            terms: insert_cand.terms,
            before: insert_cand.before,
            after: insert_cand.after.clone(),
            place: insert_cand.place,
            moves: insert_cand.moves,
            arena: insert_cand.arena.clone(),
        };
        bad_insert.arena[2 * 28] ^= 1;
        assert!(bad_insert.execute(&insert_prog).is_err(), "tampered post-root must be refused");

        // Negative control on insert_prog: tampered clear tick refused.
        let mut bad_tick = FlowInsertCandidate {
            terms: insert_cand.terms,
            before: insert_cand.before,
            after: insert_cand.after.clone(),
            place: insert_cand.place,
            moves: insert_cand.moves,
            arena: insert_cand.arena.clone(),
        };
        bad_tick.arena[2 * 9] ^= 1;
        assert!(bad_tick.execute(&insert_prog).is_err(), "tampered clear tick must be refused");

        // 2. Live `Pool5FlowCollect` (middle 3->2 and sole 1->0) when word-only FlowSelfSettle desc is present:
        let Ok(collect_path) = std::env::var("POOL5_FLOW_COLLECT_SEMSTATE") else { return };
        let Ok(self_desc_path) = std::env::var("FLOW_SELF_SETTLE_DESC") else { return };
        let collect_prog = flow_collect_program_from_bytes(&std::fs::read(&collect_path).unwrap()).unwrap();
        let self_desc = Descriptor::from_bytes(&std::fs::read(&self_desc_path).unwrap()).unwrap();
        let view_after_insert = insert_cand.after;
        let self_terms = SelfTerms { venue, money, goods, clear };
        let collect_binding = flow_self_settle_binding(&pool_scope);
        let (settled, amounts, proof) = self_terms.prove_machine(&cap, &collect_binding, [0x81; 32]).unwrap();
        assert_eq!(settled[0], escrow_cm);
        self_terms.check_machine(&settled, &collect_binding, &proof).unwrap();

        let salt: Root = [0xaa, 0xbb, 0xcc, 0xdd];
        let collect_tx = tx_of(&salt, &[], std::iter::once(acct));
        let collect_place = Place { tx: collect_tx, nonce: 2, slot: 101, key: acct, inst };
        let settle = FlowSelfSettle {
            escrow_cm,
            notes: [settled[1], settled[2]],
            amounts,
            proof,
            salt,
        };
        let collect_cand = FlowCollectCandidate::prepare(
            &view_after_insert,
            &key,
            collect_place,
            &settle,
            &self_desc,
        )
        .unwrap();
        let collect_exec = collect_cand.execute(&collect_prog).unwrap();
        assert_eq!(collect_exec.statement.settled_root, collect_cand.after.commitment());
        assert_eq!(collect_cand.after.pending.len(), 2);
        assert!(!collect_cand.after.pending.contains_key(&escrow_cm));
        eprintln!("live Pool5FlowCollect (3->2 middle) OK: counts={:?}", SemTileCounts::of(&collect_exec));

        // Negative controls on collect_prog:
        // (a) Double-collect on post-state is rejected by prepare.
        assert!(FlowCollectCandidate::prepare(&collect_cand.after, &key, collect_place, &settle, &self_desc).is_err());
        // (b) Tampered salt (wrong tx opening) is rejected by emitted SemVmProgram.
        let mut bad_salt = FlowCollectCandidate {
            terms: collect_cand.terms,
            before: collect_cand.before,
            after: collect_cand.after.clone(),
            place: collect_cand.place,
            moves: collect_cand.moves,
            arena: collect_cand.arena.clone(),
        };
        bad_salt.arena[2 * 8] ^= 1;
        assert!(bad_salt.execute(&collect_prog).is_err(), "tampered salt must be refused");
        // (c) Tampered pre_pending root in arena is rejected by emitted SemVmProgram.
        let mut bad_pend = FlowCollectCandidate {
            terms: collect_cand.terms,
            before: collect_cand.before,
            after: collect_cand.after.clone(),
            place: collect_cand.place,
            moves: collect_cand.moves,
            arena: collect_cand.arena.clone(),
        };
        bad_pend.arena[2 * 24] ^= 1;
        assert!(bad_pend.execute(&collect_prog).is_err(), "tampered pre_pending must be refused");

        // 3. Live `Pool5FlowCollect` (sole escrow 1 -> 0, toggling presentPost = 0):
        let mut sole_view = view_after_insert.clone();
        sole_view.pending.remove(&lo_cm);
        sole_view.pending.remove(&hi_cm);
        assert_eq!(sole_view.pending.len(), 1);
        let sole_cand = FlowCollectCandidate::prepare(
            &sole_view,
            &key,
            collect_place,
            &settle,
            &self_desc,
        )
        .unwrap();
        let sole_exec = sole_cand.execute(&collect_prog).unwrap();
        assert_eq!(sole_exec.statement.settled_root, sole_cand.after.commitment());
        assert!(sole_cand.after.pending.is_empty());
        eprintln!("live Pool5FlowCollect (1->0 sole) OK: counts={:?}", SemTileCounts::of(&sole_exec));
    }
}
