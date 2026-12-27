// SPDX-License-Identifier: AGPL-3.0-or-later
//! Keeperless `FlowCurveOrder` escrow insertion (`SolanaSquaredPool5FlowInsert.lean`) as a
//! `ClosingBook` lane-18 (`boundKey` head `23`) program — exact dual of [`super::flow_collect`].
//!
//! Advances the live `shielded_amm::View` commitment: verifies one hiding-slab `Pool5Spend` proof
//! bound to `flow_order_binding_of(scope, venue, until, ct_digest)`, spends `(nf0, nf1)` in
//! `GlobalNullifiers`, appends only `[change0, change1]` (`made[1..3]`) to the note frontier and
//! rolling anchor window, and inserts `(escrow_cm = made[0], clear)` into `View::pending` at its
//! exact `[u8; 32]` lexicographic sorted position (`Nodup` guaranteed by strict neighbor checks).

use dsig_field::keccak::digest50_to_words;
use dreggference_wire::pool5::POOL5_QUAD_DEPTH;

use super::flow_collect::PendingFrontier;
use super::{Place, ProvenKey, ProvenLeg};
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::solana_squared::flow_keeper::FlowClear;
use crate::solana_squared::global_nullifiers::{GlobalSpend, MAX_DEPTH, START_DEPTH};
use crate::solana_squared::shielded_amm::{ANCHORS, ShieldedKey, View, flow_venue};
use crate::solana_squared::shielded_note::{
    Hash, PENDING_DEPTH, flow_order_binding_of, pending_leaf, scope, words,
};
use crate::solana_squared::shielded_spend::{Proven, Spend, spend_circuit};
use crate::solana_squared::step::{
    FUEL, LIMIT, Moves, Root, StepError, chain, short,
    last_wire::{LastOpening, LastWireProof, hiding},
};
use crate::solana_squared::{Asset, Digest, NATIVE};
use crate::verifier_machine::Descriptor;

/// `"SSQP5FI1"` domain tag matching `SolanaSquaredPool5FlowInsert.tagPool5FlowInsert`.
pub const TAG_POOL5_FLOW_INSERT: u64 = 0x5353515035464931;
/// Published op kind in output slot 0 (distinct from `Pool5Spend` 0..2 and `FlowCollect` 3).
pub const OP_KIND_FLOW_INSERT: u64 = 4;
const ABI: StateAbi = StateAbi { nargs: 4, nouts: 17 };

const POOL5_DEPTH_MAX: usize = 20;
const FRONTIER_ROWS: usize = POOL5_DEPTH_MAX + 1;
const FRONT_AT: usize = 58;
const POST_AT: usize = FRONT_AT + 6 * FRONTIER_ROWS;
const ANCHORS_AT: usize = POST_AT + 6 * FRONTIER_ROWS;
const PROOF_AT: usize = ANCHORS_AT + 2 * (ANCHORS + 1);
const RUN_CELLS: usize = 10 + 8 * MAX_DEPTH;
const AFTER_RUNS: usize = PROOF_AT + 2 * RUN_CELLS;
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

fn put_nf_run(arena: &mut [u64], base: usize, spend: &GlobalSpend) {
    let run = &spend.insert.runs[0];
    arena[2 * base] = run.slot;
    put_digest(arena, base + 2, &run.pre_leaf.lo);
    put_digest(arena, base + 6, &run.pre_leaf.hi);
    for (i, update) in spend.insert.updates.iter().enumerate() {
        for (j, d) in update.siblings.iter().enumerate() {
            put_digest(arena, base + 10 + 4 * (i * MAX_DEPTH + j), d);
        }
    }
}

fn write_frontier(arena: &mut Vec<u64>, f: &PendingFrontier) -> usize {
    let start_cell = arena.len() / 2;
    assert_eq!(start_cell % 2, 0);
    arena.resize(arena.len() + 2 * FRONTIER_CELLS, 0);
    for (l, slot) in f.slots.iter().enumerate() {
        put_digest(arena, start_cell + 4 * l, slot);
    }
    start_cell
}

/// Exact `[u8; 32]` lexicographic `<` matching Lean `SolanaSquaredPool5FlowInsert.ltBytes32`
/// and Rust's `BTreeMap<[u8; 32], FlowClear>` ordering.
pub fn lt_bytes32(a: &Root, b: &Root) -> bool {
    let ka = a.map(u64::swap_bytes);
    let kb = b.map(u64::swap_bytes);
    ka < kb
}

/// Account terms pinned under `ClosingBook` lane 18 (`boundKey` head `23`) for `Pool5FlowInsert`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FlowInsertTerms {
    pub asset: Asset,
    pub key: Root,
    pub venue: Root,
    pub pool5_desc: Root,
    pub wide_desc: Root,
}

impl FlowInsertTerms {
    pub fn new(key: &ShieldedKey, pool5_desc: &Descriptor, wide_desc: &Descriptor) -> Result<Self, StepError> {
        if key.asset == NATIVE || key.on_l1() || key.floor == 0 || key.floor >= LIMIT {
            return Err(StepError::Refused);
        }
        let venue = words(&flow_venue(key));
        let small = pool5_desc.digest();
        let wide = wide_desc.digest();
        if venue == [0; 4] || small == [0; 4] || wide == [0; 4] {
            return Err(StepError::Refused);
        }
        Ok(Self {
            asset: key.asset,
            key: short(&key.digest()),
            venue,
            pool5_desc: small,
            wide_desc: wide,
        })
    }

    pub fn commitment(&self) -> Root {
        chain(&[
            [TAG_POOL5_FLOW_INSERT, self.asset, START_DEPTH as u64, MAX_DEPTH as u64],
            self.key,
            self.venue,
            self.pool5_desc,
            self.wide_desc,
        ])
    }

    pub fn proven_key(&self, shapes: Vec<Root>) -> ProvenKey {
        ProvenKey { terms: self.commitment(), shapes, asset: self.asset }
    }
}

pub fn flow_insert_program_from_bytes(bytes: &[u8]) -> Result<SemVmProgram, StepError> {
    let p = SemVmProgram::from_lean_state_book_bytes(bytes)
        .map_err(|_| StepError::Shape("pool5_flow_insert_leg book"))?;
    if p.state_abi() != Some(ABI) {
        return Err(StepError::Shape("pool5_flow_insert_leg ABI"));
    }
    Ok(p)
}

/// Prepared `Pool5FlowInsert` lane-18 execution witness over a live `shielded_amm::View`.
pub struct FlowInsertCandidate {
    pub terms: FlowInsertTerms,
    pub before: Root,
    pub after: View,
    pub place: Place,
    pub moves: Moves,
    pub arena: Vec<u64>,
}

impl FlowInsertCandidate {
    /// Prepare a `Pool5FlowInsert` witness for a waiting keeperless `FlowCurveOrder` spend,
    /// enforcing strict `[u8; 32]` sortedness (`Nodup`), `slot <= until`, `FlowClear::well_formed`,
    /// `GlobalNullifiers` spend of `(nf0, nf1)`, and change-only note insertion `[made[1], made[2]]`.
    #[allow(clippy::too_many_arguments)]
    pub fn prepare(
        before: &View,
        key: &ShieldedKey,
        place: Place,
        spend: &Spend,
        runs: &[GlobalSpend; 2],
        until: u64,
        ct_digest: &Hash,
        clear: FlowClear,
        small_desc: &Descriptor,
        wide_desc: &Descriptor,
    ) -> Result<Self, StepError> {
        let terms = FlowInsertTerms::new(key, small_desc, wide_desc)?;
        let escrow_cm = spend.made[0];
        let change0 = spend.made[1];
        let change1 = spend.made[2];
        if place.slot > until
            || !clear.well_formed()
            || before.anchors.len() > ANCHORS
            || before.nullifiers.start_depth() != START_DEPTH
            || before.nullifiers.max_depth() != MAX_DEPTH
            || spend.nullifiers.contains(&[0; 32])
            || spend.nullifiers[0] == spend.nullifiers[1]
            || escrow_cm == [0; 32]
            || change0 == [0; 32]
            || change1 == [0; 32]
            || before.pending.contains_key(&escrow_cm)
            || before.pending.len() + 1 >= (1usize << PENDING_DEPTH)
        {
            return Err(StepError::Refused);
        }
        let anchor_idx = before
            .anchors
            .iter()
            .position(|a| a == &spend.anchor)
            .ok_or(StepError::Refused)?;

        let pool_scope = scope(&place.inst, &place.key);
        let binding = flow_order_binding_of(&pool_scope, &flow_venue(key), until, ct_digest);
        let pub_words = spend.words_of(&pool_scope, (&[0; 32], 0), &binding);
        let Proven::Machine(proof) = &spend.proof else {
            return Err(StepError::Refused);
        };
        let streams = hiding::streams(spend_circuit(), &pub_words, &binding, proof)?;

        // Advance the live View identically to a waiting keeperless FlowCurveOrder.
        let mut after = before.clone();
        for (nf, r) in spend.nullifiers.iter().zip(runs.iter()) {
            if r.nk != *nf {
                return Err(StepError::Refused);
            }
            after.nullifiers.spend(r).map_err(|_| StepError::Refused)?;
        }
        after.notes.push(&change0).ok_or(StepError::Refused)?;
        after.notes.push(&change1).ok_or(StepError::Refused)?;
        after.anchors.push(after.notes.root());
        let trim = after.anchors.len().saturating_sub(ANCHORS);
        after.anchors.drain(..trim);
        after.pending.insert(escrow_cm, clear);

        // Locate sorted insertion index and neighbor entries in `before.pending`.
        let pre_entries: Vec<(Hash, FlowClear)> = before.pending.iter().map(|(&k, &v)| (k, v)).collect();
        let pre_leaves: Vec<Digest> = pre_entries
            .iter()
            .map(|(cm, c)| pending_leaf(cm, &c.to_bytes()))
            .collect();
        let idx = pre_entries.partition_point(|(cm, _)| cm < &escrow_cm);
        let suffix_leaves = &pre_leaves[idx..];
        let leaf_new = pending_leaf(&escrow_cm, &clear.to_bytes());

        let mut pre_f_prev = PendingFrontier::default();
        if idx > 0 {
            for &l in &pre_leaves[..idx - 1] {
                pre_f_prev.push(l)?;
            }
        }
        let mut pre_f0 = pre_f_prev.clone();
        if idx > 0 {
            pre_f0.push(pre_leaves[idx - 1])?;
        }
        let mut post_f = pre_f0.clone();
        post_f.push(leaf_new)?;
        let mut pre_f = pre_f0.clone();

        let mut arena = vec![0u64; 2 * AFTER_RUNS];
        put_dw(&mut arena, 0, place.tx);
        put_dw(&mut arena, 2, place.key);
        put_dw(&mut arena, 4, place.inst);
        arena[2 * 6] = place.nonce;
        arena[2 * 6 + 1] = place.slot;
        arena[2 * 7 + 1] = terms.asset;
        arena[2 * 8] = until;
        arena[2 * 8 + 1] = anchor_idx as u64;
        arena[2 * 9] = u64::from(clear.tick);
        arena[2 * 9 + 1] = clear.price;
        put_dw(&mut arena, 10, terms.key);
        put_dw(&mut arena, 12, terms.venue);
        put_dw(&mut arena, 14, terms.pool5_desc);
        put_dw(&mut arena, 28, after.commitment());
        put_dw(&mut arena, 32, terms.wide_desc);
        put_dw(&mut arena, 34, words(ct_digest));
        arena[2 * 36] = clear.size;
        arena[2 * 36 + 1] = clear.k_buy;
        arena[2 * 37] = clear.k_sell;

        if idx > 0 {
            let (pcm, pc) = pre_entries[idx - 1];
            put_dw(&mut arena, 38, words(&pcm));
            arena[2 * 40] = u64::from(pc.tick);
            arena[2 * 40 + 1] = pc.price;
            arena[2 * 41] = pc.size;
            arena[2 * 41 + 1] = pc.k_buy;
            arena[2 * 42] = pc.k_sell;
        }
        if idx < pre_entries.len() {
            let (ncm, nc) = pre_entries[idx];
            put_dw(&mut arena, 44, words(&ncm));
            arena[2 * 46] = u64::from(nc.tick);
            arena[2 * 46 + 1] = nc.price;
            arena[2 * 47] = nc.size;
            arena[2 * 47 + 1] = nc.k_buy;
            arena[2 * 48] = nc.k_sell;
        }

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

        if !pre_leaves.is_empty() {
            let mut full_pre = pre_f.clone();
            for &l in suffix_leaves {
                full_pre.push(l)?;
            }
            put_digest(&mut arena, 24, &full_pre.root());
        }

        for (i, a) in before.anchors.iter().chain(after.anchors.last()).enumerate() {
            put_dw(&mut arena, ANCHORS_AT + 2 * i, words(a));
        }
        for (i, r) in runs.iter().enumerate() {
            put_nf_run(&mut arena, PROOF_AT + i * RUN_CELLS, r);
        }

        let pre_fp_prev = write_frontier(&mut arena, &pre_f_prev);
        let pre_fp0 = write_frontier(&mut arena, &pre_f0);
        let post_fp1 = write_frontier(&mut arena, &post_f);
        arena[2 * 30] = pre_fp0 as u64;
        arena[2 * 30 + 1] = post_fp1 as u64;
        arena[2 * 31 + 1] = pre_fp_prev as u64;

        let mut step_ptrs = Vec::with_capacity(suffix_leaves.len());
        for &leaf in suffix_leaves {
            post_f.push(leaf)?;
            pre_f.push(leaf)?;
            let next_post = write_frontier(&mut arena, &post_f);
            let next_pre = write_frontier(&mut arena, &pre_f);
            step_ptrs.push((leaf, next_post, next_pre));
        }
        let suffix_ptr = arena.len() / 2;
        assert_eq!(suffix_ptr % 2, 0);
        arena[2 * 31] = suffix_ptr as u64;
        arena.resize(arena.len() + 2 * SUFFIX_REC_CELLS * step_ptrs.len(), 0);
        for (j, (leaf, next_post, next_pre)) in step_ptrs.into_iter().enumerate() {
            let rec = suffix_ptr + j * SUFFIX_REC_CELLS;
            put_digest(&mut arena, rec, &leaf);
            arena[2 * (rec + 4)] = next_post as u64;
            arena[2 * (rec + 4) + 1] = next_pre as u64;
        }

        let child_base = small_desc.append_main_block(&mut arena, &streams)?;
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
        out[0] = OP_KIND_FLOW_INSERT;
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
            return Err(StepError::Shape("pool5_flow_insert_leg exceeds its room"));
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
    use crate::solana_squared::shielded_note::pending_growing;
    use std::collections::BTreeMap;

    fn sample_clear(tick: u8) -> FlowClear {
        FlowClear { tick, price: 2_000_000, size: 500, k_buy: 128, k_sell: 256 }
    }

    #[test]
    fn lt_bytes32_matches_btreemap_byte_lex_order() {
        let cases: &[[u8; 32]] = &[
            [0x00; 32],
            { let mut b = [0; 32]; b[31] = 1; b },
            { let mut b = [0; 32]; b[8] = 1; b },
            { let mut b = [0; 32]; b[7] = 1; b },
            { let mut b = [0; 32]; b[0] = 1; b },
            { let mut b = [0; 32]; b[0] = 1; b[1] = 2; b },
            { let mut b = [0; 32]; b[0] = 2; b[1] = 1; b },
            [0xff; 32],
        ];
        for i in 0..cases.len() {
            for j in 0..cases.len() {
                let wa = words(&cases[i]);
                let wb = words(&cases[j]);
                assert_eq!(lt_bytes32(&wa, &wb), cases[i] < cases[j], "mismatch at ({i}, {j})");
            }
        }
    }

    #[test]
    fn sorted_pending_insert_matches_btreemap_pending_growing_at_empty_head_middle_tail() {
        let base: Digest = [0x33; 50];
        let mut map: BTreeMap<Hash, FlowClear> = BTreeMap::new();
        // Insert in scrambled order: hits empty, head, middle, and tail positions.
        let order: [(u8, u8); 6] = [(50, 1), (10, 2), (30, 3), (80, 4), (20, 5), (70, 6)];
        for (kbyte, tick) in order {
            let mut cm = [0u8; 32];
            cm[0] = kbyte;
            let clear = sample_clear(tick);
            let entries: Vec<(Hash, FlowClear)> = map.iter().map(|(&k, &v)| (k, v)).collect();
            let pre_leaves: Vec<Digest> = entries.iter().map(|(k, c)| pending_leaf(k, &c.to_bytes())).collect();
            let idx = entries.partition_point(|(k, _)| k < &cm);
            if idx > 0 {
                assert!(lt_bytes32(&words(&entries[idx - 1].0), &words(&cm)));
            }
            if idx < entries.len() {
                assert!(lt_bytes32(&words(&cm), &words(&entries[idx].0)));
            }
            let mut pre_f0 = PendingFrontier::default();
            for &l in &pre_leaves[..idx] {
                pre_f0.push(l).unwrap();
            }
            let mut post_f = pre_f0.clone();
            post_f.push(pending_leaf(&cm, &clear.to_bytes())).unwrap();
            let mut pre_f = pre_f0;
            for &l in &pre_leaves[idx..] {
                post_f.push(l).unwrap();
                pre_f.push(l).unwrap();
            }
            if !pre_leaves.is_empty() {
                assert_eq!(
                    digest50(b"solana-squared.flow-pending/v2", &[&base, &pre_f.root()]),
                    pending_growing(&base, &pre_leaves)
                );
            }
            map.insert(cm, clear);
            let post_leaves: Vec<Digest> = map.iter().map(|(k, c)| pending_leaf(k, &c.to_bytes())).collect();
            assert_eq!(
                digest50(b"solana-squared.flow-pending/v2", &[&base, &post_f.root()]),
                pending_growing(&base, &post_leaves)
            );
        }
    }
}
