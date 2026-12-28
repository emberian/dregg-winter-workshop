// SPDX-License-Identifier: AGPL-3.0-or-later
//! Unified `DRGPOOL5` + `DRGPAYW/v1` PayWord Lane-18 (`StateAbi { nargs: 4, nouts: 17 }`,
//! `ProvenKey::bound_vk()` head 23) bindings for `PanZk.Zkvm.SolanaSquared.PayWordLeg`
//! (`pool5_payword_leg.semstate`).
//!
//! Operates **exclusively** on the live `shielded_amm::View` (`solana-squared.shielded/v3`) and
//! live 400-bit `GlobalNullifiers` (`DRG-GNF/v1` / `solana-squared.global-nullifiers/v1`, dynamic
//! depth `16..=40`) — zero parallel state or nullifier machine!
//!
//! Both [`PayWordLegOp::OpenTab`] (`opKind = 0`, `pool5/verifier.desc`) and
//! [`PayWordLegOp::SettleTab`] (`opKind = 3`, `payword/verifier.desc`, `settle_mode ∈ {0, 1}`,
//! `expiry_slot <= Place.slot` on refund) mutate the **exact same `View` and `GlobalNullifiers`
//! tree** under ONE account (`ProvenKey::bound_vk()`) and discharge through `ClosingBook` lane 18
//! (`Shown::Bound`) -> `FoldBook::read_root` -> LiteSVM `L1ZkProof` with zero open L1 claims.

use std::path::Path;

use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, SparsePool5Tree};
use dreggference_wire::pool5_payword::{PAYWORD_SETTLE_MODE_REFUND, PAYWORD_SETTLE_MODE_TICKS};
use dsig_field::keccak::digest50_to_words;

use super::{Place, ProvenKey, ProvenLeg};
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::solana_squared::global_nullifiers::{GlobalArchive, GlobalSpend, MAX_DEPTH, START_DEPTH};
use crate::solana_squared::shielded_amm::{ANCHORS, ShieldedKey, View};
use crate::solana_squared::shielded_note::{
    Owned, Spending, note_asset, owner_of, renew_binding, scope, words,
};
use crate::solana_squared::shielded_payword::{
    PayWordSettlement, payword_binding, payword_circuit,
};
use crate::solana_squared::shielded_spend::{Proven, Spend, spend_circuit};
use crate::solana_squared::step::span::recursive::mosaic::portfolio_kv::RvCfgWrapper;
use crate::solana_squared::step::{
    FUEL, LIMIT, Moves, Root, StepError, chain, short,
    last_wire::{LastOpening, LastWireProof, hiding},
    tx_of,
};
use crate::solana_squared::{Asset, Digest, NATIVE};
use crate::verifier_machine::Descriptor;

const TAG_POOL5_LEG: u64 = 0x53535150354c4547;
const ABI: StateAbi = StateAbi { nargs: 4, nouts: 17 };
const ENTRY_ID: u64 = 9;
const OP_OPEN_TAB: u64 = 0;
const OP_PAYWORD_SETTLE: u64 = 3;

// Arena offsets in 2-word cells (matching `SolanaSquaredPayWordLeg.lean` exactly).
const FRONT: usize = 32;
const POST: usize = FRONT + 6 * POOL5_QUAD_DEPTH;
const ANCHOR: usize = POST + 6 * POOL5_QUAD_DEPTH;
const GAP: usize = ANCHOR + 2 * (ANCHORS + 1);
const RUN: usize = 10 + 8 * MAX_DEPTH;

fn put_dw(arena: &mut [u64], cell: usize, d: Root) {
    assert_eq!(cell % 2, 0, "readD cell must be even");
    arena[2 * cell..2 * cell + 4].copy_from_slice(&d);
}

fn put_digest(arena: &mut [u64], cell: usize, d: &Digest) {
    arena[2 * cell..2 * cell + 7].copy_from_slice(&digest50_to_words(d));
}

fn put_frontier(arena: &mut [u64], cell: usize, view: &View) -> u64 {
    let (next, packed) = view.notes.shape();
    for (j, cm) in packed.chunks_exact(32).enumerate() {
        put_dw(arena, cell + 2 * j, words(cm.try_into().expect("one commitment")));
    }
    next.into()
}

fn put_run(arena: &mut [u64], base: usize, spend: &GlobalSpend) {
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

/// Unified lane-18 terms pinning the v5 `ShieldedKey` short digest plus both `pool5/verifier.desc`
/// and `payword/verifier.desc` on one `ProvenKey::bound_vk()` shielded pool account.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PoolPayWordTerms {
    pub asset: Asset,
    pub key: Root,
    pub pool5_desc: Root,
    pub payword_desc: Root,
}

impl PoolPayWordTerms {
    pub fn new(
        key: &ShieldedKey,
        pool5_desc: &Descriptor,
        payword_desc: &Descriptor,
    ) -> Result<Self, StepError> {
        if key.on_l1() || key.floor == 0 || key.floor >= LIMIT {
            return Err(StepError::Refused);
        }
        Ok(Self {
            asset: key.asset,
            key: short(&key.digest()),
            pool5_desc: pool5_desc.digest(),
            payword_desc: payword_desc.digest(),
        })
    }

    pub fn commitment(&self) -> Root {
        chain(&[
            [TAG_POOL5_LEG, self.asset, START_DEPTH as u64, MAX_DEPTH as u64],
            self.key,
            self.pool5_desc,
            self.payword_desc,
        ])
    }
}

/// Unified shielded transition over the live `View` and 400-bit `GlobalNullifiers` tree.
#[derive(Clone, Debug)]
pub enum PayWordLegOp {
    /// `opKind = 0`: `Pool5Spend` (`Proven::Machine`, `renew_binding(scope)`) opening a `DRGPAYW/v1`
    /// channel note + shielded change (or spending ordinary `DRGPOOL5` notes such as settled
    /// PayWord proceeds/refunds).
    OpenTab {
        spend: Box<Spend>,
        salt: Root,
    },
    /// `opKind = 3`: `Pool5PayWord` (`Proven::Machine`, `payword_binding(scope)`) settling ticks
    /// (`settle_mode = 0`, payee) or unilaterally refunding after expiry (`settle_mode = 1`,
    /// `expiry_slot <= Place.slot`, payer).
    SettleTab {
        settlement: Box<PayWordSettlement>,
        salt: Root,
    },
}

impl PayWordLegOp {
    pub fn kind(&self) -> u64 {
        match self {
            Self::OpenTab { .. } => OP_OPEN_TAB,
            Self::SettleTab { .. } => OP_PAYWORD_SETTLE,
        }
    }

    pub fn salt(&self) -> Root {
        match *self {
            Self::OpenTab { salt, .. } | Self::SettleTab { salt, .. } => salt,
        }
    }

    pub fn tx(&self, account: Root) -> Root {
        tx_of(&self.salt(), &[], std::iter::once(account))
    }
}

/// Stage the two `GlobalNullifiers` insertion paths for an `OpenTab` / `Renew` spend.
pub fn stage_open(
    archive: &GlobalArchive,
    spend: &Spend,
) -> Result<(GlobalArchive, [GlobalSpend; 2]), StepError> {
    let mut next = archive.clone();
    let a = next.insert(&spend.nullifiers[0]).map_err(|_| StepError::Refused)?;
    let b = next.insert(&spend.nullifiers[1]).map_err(|_| StepError::Refused)?;
    Ok((next, [a, b]))
}

/// Stage the single `GlobalNullifiers` insertion path for a `PayWordSettle` / `PayWordRefund`.
pub fn stage_settle(
    archive: &GlobalArchive,
    settlement: &PayWordSettlement,
) -> Result<(GlobalArchive, GlobalSpend), StepError> {
    let mut next = archive.clone();
    let run = next.insert(&settlement.nullifier).map_err(|_| StepError::Refused)?;
    Ok((next, run))
}

pub fn payword_leg_program_from_bytes(bytes: &[u8]) -> Result<SemVmProgram, StepError> {
    let p = SemVmProgram::from_lean_state_book_bytes(bytes)
        .map_err(|_| StepError::Shape("pool5_payword_leg book"))?;
    if p.state_abi() != Some(ABI) {
        return Err(StepError::Shape("pool5_payword_leg ABI"));
    }
    Ok(p)
}

/// Prepared lane-18 transition over the live `shielded_amm::View` + 400-bit `GlobalNullifiers`.
pub struct PayWordLegCandidate {
    pub terms: PoolPayWordTerms,
    pub before: Root,
    pub after: View,
    pub place: Place,
    pub op_kind: u64,
    pub moves: Moves,
    pub arena: Vec<u64>,
}

impl PayWordLegCandidate {
    pub fn prepare(
        before: &View,
        key: &ShieldedKey,
        place: Place,
        op: &PayWordLegOp,
        runs: &[GlobalSpend],
        pool5_desc: &Descriptor,
        payword_desc: &Descriptor,
    ) -> Result<Self, StepError> {
        let terms = PoolPayWordTerms::new(key, pool5_desc, payword_desc)?;
        let v = &before.nullifiers;
        if op.tx(place.key) != place.tx
            || before.anchors.len() > ANCHORS
            || v.start_depth() != START_DEPTH
            || v.max_depth() != MAX_DEPTH
        {
            return Err(StepError::Refused);
        }
        let moves = Moves { lamports: 0, asset: key.asset, amount: 0 };
        let pool_scope = scope(&place.inst, &place.key);

        let mut after = before.clone();
        let (anchor_idx, streams, child_desc): (usize, [Vec<u64>; 4], &Descriptor) = match op {
            PayWordLegOp::OpenTab { spend, .. } => {
                if runs.len() != 2
                    || spend.nullifiers.contains(&[0; 32])
                    || spend.nullifiers[0] == spend.nullifiers[1]
                {
                    return Err(StepError::Refused);
                }
                let idx = before
                    .anchors
                    .iter()
                    .position(|a| a == &spend.anchor)
                    .ok_or(StepError::Refused)?;
                let binding = renew_binding(&pool_scope);
                let Proven::Machine(proof) = &spend.proof else {
                    return Err(StepError::Refused);
                };
                let pub_words = spend.words(&pool_scope, 0, &binding);
                after.spend(&spend.nullifiers, runs).map_err(|_| StepError::Refused)?;
                after.add(spend.made).map_err(|_| StepError::Refused)?;
                after.close();
                let ss = hiding::streams(spend_circuit(), &pub_words, &binding, proof)?;
                (idx, ss, pool5_desc)
            }
            PayWordLegOp::SettleTab { settlement, .. } => {
                if runs.len() != 1 || settlement.nullifier == [0; 32] {
                    return Err(StepError::Refused);
                }
                let binding = payword_binding(&pool_scope);
                settlement
                    .statement(&pool_scope, &binding)
                    .check_onchain_invariants(place.slot)
                    .map_err(|_| StepError::Refused)?;
                if settlement.settle_mode == PAYWORD_SETTLE_MODE_REFUND
                    && place.slot < settlement.expiry_slot
                {
                    return Err(StepError::Refused);
                }
                if settlement.settle_mode != PAYWORD_SETTLE_MODE_TICKS
                    && settlement.settle_mode != PAYWORD_SETTLE_MODE_REFUND
                {
                    return Err(StepError::Refused);
                }
                let idx = before
                    .anchors
                    .iter()
                    .position(|a| a == &settlement.anchor)
                    .ok_or(StepError::Refused)?;
                let Proven::Machine(proof) = &settlement.proof else {
                    return Err(StepError::Refused);
                };
                let pub_words = settlement.words(&pool_scope, &binding);
                after.spend(&[settlement.nullifier], runs).map_err(|_| StepError::Refused)?;
                after.add(settlement.output_commitments()).map_err(|_| StepError::Refused)?;
                after.close();
                let ss = hiding::streams(payword_circuit(), &pub_words, &binding, proof)?;
                (idx, ss, payword_desc)
            }
        };

        let mut arena = vec![0u64; 2 * (GAP + 2 * RUN)];
        put_dw(&mut arena, 0, place.tx);
        put_dw(&mut arena, 2, place.key);
        put_dw(&mut arena, 4, place.inst);
        arena[2 * 6] = place.nonce;
        arena[2 * 6 + 1] = place.slot;
        arena[2 * 7] = op.kind();
        arena[2 * 8 + 1] = terms.asset;
        put_dw(&mut arena, 12, op.salt());
        put_dw(&mut arena, 14, terms.pool5_desc);
        let next = put_frontier(&mut arena, FRONT, before);
        put_frontier(&mut arena, POST, &after);
        arena[32..40].copy_from_slice(&[
            next,
            before.anchors.len() as u64,
            v.depth() as u64,
            v.next(),
            anchor_idx as u64,
            u64::from(!before.pending.is_empty()),
            before.reserve[0],
            before.reserve[1],
        ]);
        put_digest(&mut arena, 20, v.root());
        if let Some(root) = panzk_notes::solana_squared::shielded_note::pending_root(&before.pending_leaves()) {
            put_digest(&mut arena, 24, &root);
        }
        put_dw(&mut arena, 28, terms.key);
        put_dw(&mut arena, 30, terms.payword_desc);
        for (i, a) in before.anchors.iter().chain(after.anchors.last()).enumerate() {
            put_dw(&mut arena, ANCHOR + 2 * i, words(a));
        }
        for (i, r) in runs.iter().enumerate() {
            put_run(&mut arena, GAP + i * RUN, r);
        }
        let child_base = child_desc.append_main_block(&mut arena, &streams)?;
        // Pad trailing zeros so `wordM` reads up to word 41 remain in bounds for the shorter 30-word PayWord output.
        arena.resize(arena.len() + 64, 0);
        arena[2 * 8] = child_base;

        Ok(Self {
            terms,
            before: before.commitment(),
            after,
            place,
            op_kind: op.kind(),
            moves,
            arena,
        })
    }

    pub fn expected_outs(&self) -> [u64; 17] {
        let mut outs = [0u64; 17];
        outs[0] = self.op_kind;
        outs[1] = self.moves.lamports as u64;
        outs[2] = self.moves.amount as u64;
        outs[3..].copy_from_slice(&self.place.outs());
        outs
    }

    pub fn execute(&self, prog: &SemVmProgram) -> Result<SemExecution, StepError> {
        let exec = prog.execute_with_args(
            ENTRY_ID,
            0,
            0,
            &self.terms.commitment(),
            FUEL,
            self.before,
            self.arena.clone(),
        )?;
        if exec.statement.outcome != SemOutcome::Ok
            || exec.statement.settled_root != self.after.commitment()
            || exec.statement.outs != self.expected_outs()
        {
            return Err(StepError::Refused);
        }
        Ok(exec)
    }

    /// Fixed tile room for `pool5_payword_leg.semstate` matching both `OpenTab` (`pool5` hiding
    /// child + 2 GNF inserts) and `SettleTab` (`payword` hiding child + 1 GNF insert) up to
    /// dynamic GNF depth 40 + doubling.
    pub fn room() -> SemTileCounts {
        SemTileCounts {
            activations: vec![
                1,
                24_576,
                256,
                1_024,
                4,
                8_192,
                163_840,
                512,
                4,
                1,
                4 * (MAX_DEPTH + 1),
            ],
            arena_words: 3 << 19,
            hash_ops: 4_096,
        }
    }

    pub fn prove(&self, prog: &'static SemVmProgram, entropy: [u8; 32]) -> Result<LastWireProof, StepError> {
        let exec = self.execute(prog)?;
        let room = Self::room();
        if !SemTileCounts::of(&exec).fits(&room) {
            return Err(StepError::Shape("pool5_payword_leg exceeds its room"));
        }
        Ok(LastWireProof::of(prog, exec, LastOpening::ROOM, &room, entropy)?)
    }
}

/// What an account that keeps channels is registered with. The leg's own proof is longer than a node takes and than a closing has room for,
/// so an account names the program that checks one such proof (`PanZk.Zkvm.RvCfgWrap`), and its terms name the leg's verifier and terms.
/// The key has no `rights_proof::MARK`: a settlement's operation has the number of a payment of rights in the shielded account of many assets.
pub struct PayWordAccount {
    wrapper: RvCfgWrapper,
    room: SemTileCounts,
    shape: Descriptor,
    key: ProvenKey,
}

impl PayWordAccount {
    /// `leg` and `wrap` are the installed verifiers `payword_leg` and `payword_wrap`, `book` the program `masp_wrap.semstate`.
    pub fn new(terms: &PoolPayWordTerms, book: &'static SemVmProgram, leg: &Descriptor, wrap: Descriptor) -> Result<Self, StepError> {
        let (wrapper, room) = Self::wrapper(terms, book, leg)?;
        let key = ProvenKey { shapes: vec![wrap.digest()], terms: wrapper.terms(), asset: terms.asset };
        Ok(Self { wrapper, room, shape: wrap, key })
    }

    fn wrapper(terms: &PoolPayWordTerms, book: &'static SemVmProgram, leg: &Descriptor) -> Result<(RvCfgWrapper, SemTileCounts), StepError> {
        let room = Self::room(leg).ok_or(StepError::Shape("payword_leg descriptor"))?;
        Ok((RvCfgWrapper::bound(book, leg.clone(), terms.commitment(), terms.asset)?, room))
    }

    /// One verification by `leg` and the entry that publishes its roots and outputs. Four words are before the block, and 40 after it for the
    /// root, the outputs and the return.
    fn room(leg: &Descriptor) -> Option<SemTileCounts> {
        let mut activations = super::program_call::lanes(leg)?.to_vec();
        activations.push(1);
        Some(SemTileCounts { activations, arena_words: 4 + leg.block_words() + 40, hash_ops: 2 })
    }

    pub fn vk(&self) -> Root {
        self.key.bound_vk()
    }

    /// Prove the transition, and then that proof.
    pub fn leg(&self, c: &PayWordLegCandidate, prog: &'static SemVmProgram, entropy: [u8; 32]) -> Result<ProvenLeg, StepError> {
        let inner = c.prove(prog, entropy)?;
        let seed = blake3::derive_key("solana-squared.payword-wrap/v1", &entropy);
        let proof = self.wrapper.prove(&inner, &self.room, LastOpening::ROOM, seed)?;
        Ok(ProvenLeg { key: self.key.clone(), shape: self.shape.clone(), proof })
    }
}

/// The proofs that the verifiers `payword_leg` and `payword_wrap` are recorded from. Between the two `emit` writes the first verifier.
pub fn record_payword_shapes(
    prog: &'static SemVmProgram, book: &'static SemVmProgram, verifier_dir: &Path, emit: impl FnOnce(&LastWireProof) -> Descriptor,
) -> Result<LastWireProof, StepError> {
    let cand = sample(verifier_dir)?;
    let inner = cand.prove(prog, [0x42; 32])?;
    let (wrapper, room) = PayWordAccount::wrapper(&cand.terms, book, &emit(&inner))?;
    let outer = wrapper.prove(&inner, &room, LastOpening::ROOM, [0x43; 32])?;
    if outer.statement.outs != cand.expected_outs() {
        return Err(StepError::Refused);
    }
    Ok(outer)
}

/// A note that is opened into another one of the same owner.
fn sample(verifier_dir: &Path) -> Result<PayWordLegCandidate, StepError> {
    let pool5_desc = super::descriptor(verifier_dir, "pool5")
        .map_err(|_| StepError::Shape("missing pool5 descriptor"))?;
    let payword_desc = super::descriptor(verifier_dir, "payword")
        .map_err(|_| StepError::Shape("missing payword descriptor"))?;
    let key = ShieldedKey {
        asset: NATIVE,
        pool: [0; 50],
        slack: [0, 0],
        floor: 1,
        epoch_slots: 1,
        out: None,
    };
    let (sk, guard) = ([1u8; 32], [2u8; 32]);
    let owner = owner_of(&sk, &guard);
    let note = |amount, salt| DrgPool5Note::standard(note_asset(NATIVE), amount, owner, [salt; 24]);
    let owned = Owned { key: sk, guard, note: note(1_000, 5) };
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).ok_or(StepError::Refused)?;
    let (pos, _) = tree.insert(owned.note.commitment()).ok_or(StepError::Refused)?;
    let mut view = View::new();
    view.notes.push(&owned.note.commitment()).ok_or(StepError::Refused)?;
    view.close();
    let archive = GlobalArchive::new();
    let inst = [11, 22, 33, 44];
    let acct = [55, 66, 77, 88];
    let pool_scope = scope(&inst, &acct);
    let salt = [77, 0, 0, 0];
    let made = [note(1_000, 6), note(0, 7), note(0, 8)];
    let spend = Spending::new(pool_scope, renew_binding(&pool_scope), &owned, pos, &tree, made, 0)
        .ok_or(StepError::Refused)?
        .prove_machine([31; 32])
        .map_err(|_| StepError::Refused)?;
    let (_, runs) = stage_open(&archive, &spend)?;
    let op = PayWordLegOp::OpenTab { spend: Box::new(spend), salt };
    let place = Place { tx: op.tx(acct), nonce: 0, slot: 1, key: acct, inst };
    PayWordLegCandidate::prepare(&view, &key, place, &op, &runs, &pool5_desc, &payword_desc)
}

/// Load an emitted `pool5_payword_leg.semstate` file at `path`.
pub fn load_payword_leg_from_path(path: &Path) -> Result<SemVmProgram, StepError> {
    let bytes = std::fs::read(path)
        .map_err(|_| StepError::Shape("missing pool5_payword_leg.semstate"))?;
    payword_leg_program_from_bytes(&bytes)
}
