// SPDX-License-Identifier: AGPL-3.0-or-later
//! Pool5 as a ClosingBook bound program. The account retains the live View
//! commitment and the v5 key digest. Registration under bound_vk pins the
//! program and its Common128 child. A direct L1 key cannot use this lane.
//! An account with a way out names no depth-20 circuit (a zero descriptor in
//! its terms), and the leg then keeps its note tree below 4^12.
//!
//! The closing program accepts these legs, and its proof does not have the room for one: their verifier is over three times the size of one that fits.
//! `masp_leg` and `payword_leg` go in through `PanZk.Zkvm.RvCfgWrap`, which names one inner program for an account. An account of notes has several
//! (the spend at two depths, the collection, the clearing), so its wrapper has to name a set of them. Until there is one, no closing proves with these legs.

use std::sync::OnceLock;
use dsig_field::keccak::digest50_to_words;
use dsig_solana_wire::ledger_run::Crossing;
use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, POOL5_QUAD_MAX_DEPTH, POOL5_QUAD_CAP, SparsePool5Tree};
use super::{Place, ProvenKey, ProvenLeg};
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::solana_squared::global_nullifiers::{GlobalArchive, GlobalSpend, MAX_DEPTH, START_DEPTH};
use crate::solana_squared::shielded_amm::{ANCHORS, ShieldedKey, View, flow_venue};
use crate::solana_squared::shielded_note::{
    Hash, Owned, Spending, exit_binding, note_asset, owner_of, pay_binding,
    pending_root, renew_binding, scope, words,
};
use crate::solana_squared::shielded_spend::{Proven, Spend, spend_circuit, wide_spend_circuit};
use crate::solana_squared::step::{
    FUEL, LIMIT, Moves, Root, StepError, ZERO, chain, short,
    last_wire::{LastOpening, LastWireProof, hiding}, tx_of,
};
use crate::solana_squared::{Asset, Digest, NATIVE};
use crate::verifier_machine::Descriptor;

const TAG_POOL5_LEG: u64 = 0x53535150354c4547;
const ABI: StateAbi = StateAbi { nargs: 4, nouts: 17 };
// All offsets are in two-word cells. Digest reads start on even cells.
const FRONT: usize = 38;
const POST: usize = FRONT + 6 * (POOL5_QUAD_MAX_DEPTH + 1);
const ANCHOR: usize = POST + 6 * (POOL5_QUAD_MAX_DEPTH + 1);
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
    next
}

// Called after GlobalVerifier::spend checked both paths against this state.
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pool5Terms {
    asset: Asset,
    key: Root,
    pool5_desc: Root,
    wide_desc: Root,
    /// What the orders of the account's flow curve are bound to, and the proof by which an owner settles one that waits
    /// (`shielded_amm::flow_clear::OrderKey` has the same terms for the programs of the curve).
    venue: Root,
    self_desc: Root,
}

impl Pool5Terms {
    pub fn new(key: &ShieldedKey, desc: &Descriptor, wide: &Descriptor, settlement: &Descriptor) -> Result<Self, StepError> {
        if key.asset == NATIVE || key.on_l1() || key.is_masp() || key.floor == 0 || key.floor >= LIMIT {
            return Err(StepError::Refused);
        }
        // What a way out names reads a tree of depth 12 (`shielded_amm::note_room`). Such an account names no depth-20 circuit,
        // and the leg, reading zero there, takes no depth-20 spend and stops the tree at 4^12 - 1 notes (Lean `EntryValid.narrowRoom`).
        let wide_desc = if key.out.is_some() { ZERO } else { wide.digest() };
        Ok(Self {
            asset: key.asset,
            key: short(&key.digest()),
            pool5_desc: desc.digest(),
            wide_desc,
            venue: words(&flow_venue(key)),
            self_desc: settlement.digest(),
        })
    }

    pub fn commitment(&self) -> Root {
        chain(&[[TAG_POOL5_LEG, self.asset, START_DEPTH as u64, MAX_DEPTH as u64], self.key, self.pool5_desc, self.wide_desc, self.venue, self.self_desc])
    }

    /// The account's key: `shapes` are those of its programs, the spend's first.
    pub fn proven_key(&self, shapes: Vec<Root>) -> ProvenKey {
        ProvenKey { terms: self.commitment(), shapes, asset: self.asset }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pool5SpendOp {
    Renew { salt: Root },
    Exit { recipient: Root, lamports: u64, fee: u64, salt: Root },
    Pay { tx: Root, out: u64, token: bool },
}

impl Pool5SpendOp {
    pub fn kind(&self) -> u64 {
        match self {
            Self::Renew { .. } => 0,
            Self::Exit { .. } => 1,
            Self::Pay { .. } => 2,
        }
    }

    pub fn tx(&self, account: Root) -> Root {
        match *self {
            Self::Renew { salt } => tx_of(&salt, &[], std::iter::once(account)),
            Self::Exit { recipient, lamports, salt, .. } => {
                tx_of(&salt, &[Crossing::value(recipient, lamports)], std::iter::once(account))
            }
            Self::Pay { tx, .. } => tx,
        }
    }

    pub fn binding(&self, pool_scope: &Hash) -> Hash {
        match *self {
            Self::Renew { .. } => renew_binding(pool_scope),
            Self::Exit { recipient, lamports, fee, .. } => exit_binding(pool_scope, &recipient, lamports, fee),
            Self::Pay { tx, out, .. } => pay_binding(pool_scope, &tx, out),
        }
    }

    pub fn moves(&self, asset: Asset) -> Result<Moves, StepError> {
        match *self {
            Self::Renew { .. } => Ok(Moves { lamports: 0, asset, amount: 0 }),
            Self::Exit { lamports, fee, .. } => {
                let out = lamports.checked_add(fee).filter(|&n| n > 0 && n < LIMIT).ok_or(StepError::Refused)?;
                Ok(Moves { lamports: -(out as i64), asset, amount: 0 })
            }
            Self::Pay { out, token, .. } => {
                if out == 0 || out >= LIMIT || (token && asset == 0) {
                    return Err(StepError::Refused);
                }
                if token {
                    Ok(Moves { lamports: 0, asset, amount: -(out as i64) })
                } else {
                    Ok(Moves { lamports: -(out as i64), asset, amount: 0 })
                }
            }
        }
    }

    pub fn pub_asset_and_out(&self, asset: Asset) -> Result<(Hash, u64), StepError> {
        match *self {
            Self::Renew { .. } => Ok(([0; 32], 0)),
            Self::Exit { lamports, fee, .. } => {
                let out = lamports.checked_add(fee).filter(|&n| n > 0 && n < LIMIT).ok_or(StepError::Refused)?;
                Ok(([0; 32], out))
            }
            Self::Pay { out, token, .. } => {
                if out == 0 || out >= LIMIT || (token && asset == 0) {
                    return Err(StepError::Refused);
                }
                Ok((note_asset(if token { asset } else { NATIVE }), out))
            }
        }
    }
}

pub fn pool5_leg_program_from_bytes(bytes: &[u8]) -> Result<SemVmProgram, StepError> {
    let p = SemVmProgram::from_lean_state_book_bytes(bytes).map_err(|_| StepError::Shape("pool5_spend_leg book"))?;
    if p.state_abi() != Some(ABI) {
        return Err(StepError::Shape("pool5_spend_leg ABI"));
    }
    Ok(p)
}

pub fn pool5_leg_program() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        pool5_leg_program_from_bytes(include_bytes!("../../../../../panzk-zkvm/artifacts/sem_vm/pool5_spend_leg.semstate"))
            .expect("pool5_spend_leg state book")
    })
}

pub struct Pool5LegCandidate {
    terms: Pool5Terms,
    before: Root,
    pub after: View,
    pub place: Place,
    op: Pool5SpendOp,
    pub moves: Moves,
    /// Whether the child is the depth-20 spend, whose verifier reads about half as much again.
    deep: bool,
    arena: Vec<u64>,
}

impl Pool5LegCandidate {
    /// A producer can use detached insertion witnesses. Both of them are
    /// checked in order, on a copy. Refusal leaves the caller's view intact.
    pub fn prepare(
        before: &View, key: &ShieldedKey, place: Place, op: Pool5SpendOp,
        spend: &Spend, runs: &[GlobalSpend], small: &Descriptor, wide: &Descriptor, settlement: &Descriptor, use_wide: bool,
    ) -> Result<Self, StepError> {
        let terms = Pool5Terms::new(key, small, wide, settlement)?;
        let (pool5_desc, circuit) = if use_wide { (wide, wide_spend_circuit()) } else { (small, spend_circuit()) };
        if before.notes.shape().0 > POOL5_QUAD_CAP - 3 || (use_wide && before.notes.depth() != POOL5_QUAD_MAX_DEPTH) {
            return Err(StepError::Refused);
        }
        if runs.len() != 2
            || runs.iter().any(|r| {
                r.insert.runs.len() != 1
                    || r.insert.updates.len() != 2
                    || r.insert.updates.iter().any(|u| u.siblings.len() > MAX_DEPTH)
            })
        {
            return Err(StepError::Refused);
        }
        let v = &before.nullifiers;
        if op.tx(place.key) != place.tx || before.anchors.len() > ANCHORS
            || v.start_depth() != START_DEPTH || v.max_depth() != MAX_DEPTH
            || spend.nullifiers.contains(&[0; 32]) || spend.nullifiers[0] == spend.nullifiers[1]
        {
            return Err(StepError::Refused);
        }
        let anchor_idx = before.anchors.iter().position(|a| a == &spend.anchor).ok_or(StepError::Refused)?;
        let moves = op.moves(key.asset)?;
        let (pub_asset, pub_out) = op.pub_asset_and_out(key.asset)?;
        let pool_scope = scope(&place.inst, &place.key);
        let binding = op.binding(&pool_scope);
        let Proven::Machine(proof) = &spend.proof else { return Err(StepError::Refused) };
        let pub_words = spend.words_of(&pool_scope, (&pub_asset, pub_out), &binding);
        let mut after = before.clone();
        after.spend(&spend.nullifiers, runs).map_err(|_| StepError::Refused)?;
        after.add(spend.made).map_err(|_| StepError::Refused)?;
        after.close();
        let streams = hiding::streams(circuit, &pub_words, &binding, proof)?;
        let mut arena = vec![0u64; 2 * (GAP + 2 * RUN)];
        put_dw(&mut arena, 0, place.tx);
        put_dw(&mut arena, 2, place.key);
        put_dw(&mut arena, 4, place.inst);
        arena[2 * 6] = place.nonce;
        arena[2 * 6 + 1] = place.slot;
        let (pay_token, amt0, fee, recipient, salt) = match op {
            Pool5SpendOp::Renew { salt } => (0, 0, 0, ZERO, salt),
            Pool5SpendOp::Exit { recipient, lamports, fee, salt } => (0, lamports, fee, recipient, salt),
            Pool5SpendOp::Pay { out, token, .. } => (u64::from(token), out, 0, ZERO, ZERO),
        };
        arena[2 * 7] = op.kind();
        arena[2 * 7 + 1] = pay_token;
        arena[2 * 8] = amt0;
        arena[2 * 8 + 1] = fee;
        arena[2 * 9 + 1] = terms.asset;
        put_dw(&mut arena, 10, recipient);
        put_dw(&mut arena, 12, salt);
        put_dw(&mut arena, 14, terms.pool5_desc);
        put_dw(&mut arena, 30, terms.wide_desc);
        put_dw(&mut arena, 34, terms.venue);
        put_dw(&mut arena, 36, terms.self_desc);
        put_dw(&mut arena, 32, after.commitment());
        let next = put_frontier(&mut arena, FRONT, before);
        put_frontier(&mut arena, POST, &after);
        arena[32..40].copy_from_slice(&[
            next, before.anchors.len() as u64, v.depth() as u64, v.next(),
            anchor_idx as u64, u64::from(!before.pending.is_empty()), before.reserve[0], before.reserve[1],
        ]);
        put_digest(&mut arena, 20, v.root());
        if let Some(root) = pending_root(&before.pending_leaves()) {
            put_digest(&mut arena, 24, &root);
        }
        put_dw(&mut arena, 28, terms.key);
        for (i, a) in before.anchors.iter().chain(after.anchors.last()).enumerate() {
            put_dw(&mut arena, ANCHOR + 2 * i, words(a));
        }
        for (i, r) in runs.iter().enumerate() {
            put_run(&mut arena, GAP + i * RUN, r);
        }
        let child_base = pool5_desc.append_main_block(&mut arena, &streams)?;
        arena[18] = child_base;
        Ok(Self { terms, before: before.commitment(), after, place, op, moves, deep: use_wide, arena })
    }

    pub fn expected_outs(&self) -> [u64; 17] {
        let mut out = [0u64; 17];
        out[0] = self.op.kind();
        out[1] = self.moves.lamports as u64;
        out[2] = self.moves.amount as u64;
        out[3..].copy_from_slice(&self.place.outs());
        out
    }

    pub fn execute(&self, program: &SemVmProgram) -> Result<SemExecution, StepError> {
        let exec = program.execute_with_args(
            9, 0, 0, &self.terms.commitment(), FUEL, self.before, self.arena.clone(),
        )?;
        let s = &exec.statement;
        if s.outcome != SemOutcome::Ok || s.settled_root != self.after.commitment() || s.outs != self.expected_outs() {
            return Err(StepError::Refused);
        }
        Ok(exec)
    }

    /// The room of a leg around the depth-12 spend, and around the depth-20 one. They are two shapes of one program, and an account that can
    /// outgrow depth 12 has both in its key, so a spend pays for the deeper one only when it is of it.
    pub fn room(deep: bool) -> SemTileCounts {
        let paths = 4 * (MAX_DEPTH + 1);
        let (activations, arena_words) = if deep {
            (vec![1, 26_624, 256, 1_024, 4, 10_240, 196_608, 512, 4, 1, paths], 9 << 18)
        } else {
            (vec![1, 18_432, 256, 1_024, 4, 7_168, 136_192, 512, 4, 1, paths], 3 << 19)
        };
        SemTileCounts { activations, arena_words, hash_ops: 3_072 }
    }

    pub fn prove(&self, program: &'static SemVmProgram, seed: [u8; 32]) -> Result<LastWireProof, StepError> {
        let exec = self.execute(program)?;
        let room = Self::room(self.deep);
        if !SemTileCounts::of(&exec).fits(&room) {
            return Err(StepError::Shape("pool5_spend_leg exceeds its room"));
        }
        Ok(LastWireProof::of(program, exec, LastOpening::ROOM, &room, seed)?)
    }
}


impl Pool5LegCandidate {
    pub fn bound(&self, shapes: Vec<Root>, shape: &Descriptor, seed: [u8; 32]) -> Result<ProvenLeg, StepError> {
        Ok(ProvenLeg {
            key: self.terms.proven_key(shapes),
            shape: shape.clone(),
            proof: self.prove(pool5_leg_program(), seed)?,
        })
    }
}

/// The prover can stage the archive while preparing a batch. The archive
/// is cheap to clone and never appears in the receiver's state.
pub fn stage(archive: &GlobalArchive, spend: &Spend) -> Result<(GlobalArchive, [GlobalSpend; 2]), StepError> {
    let mut next = archive.clone();
    let a = next.insert(&spend.nullifiers[0]).map_err(|_| StepError::Refused)?;
    let b = next.insert(&spend.nullifiers[1]).map_err(|_| StepError::Refused)?;
    Ok((next, [a,b]))
}

/// Prove independent wallet openings in bounded groups. Jobs may refer to
/// the same retained anchor. Stage nullifier paths afterwards in ledger
/// order, against the preceding candidate's post-state.
pub fn parallel_spends(jobs: &[(Spending, [u8; 32])], workers: usize) -> Result<Vec<Spend>, StepError> {
    if workers == 0 || jobs.is_empty() {
        return Err(StepError::Refused);
    }
    let mut spends = Vec::with_capacity(jobs.len());
    for group in jobs.chunks(workers) {
        std::thread::scope(|scope| -> Result<(), StepError> {
            let tasks: Vec<_> = group.iter().map(|(note, entropy)| {
                scope.spawn(move || note.prove_machine(*entropy))
            }).collect();
            for task in tasks {
                spends.push(task.join().map_err(|_| StepError::Shape("spend worker"))?
                    .map_err(|_| StepError::Refused)?);
            }
            Ok(())
        })?;
    }
    Ok(spends)
}

fn example_key() -> ShieldedKey {
    ShieldedKey { asset: 7, pool: [0; 50], slack: [0, 0], floor: 1, epoch_slots: 1, out: None }
}

fn sample(desc: &Descriptor, wide: &Descriptor, settlement: &Descriptor, view: &mut View, archive: &GlobalArchive) -> Result<Pool5LegCandidate, StepError> {
    let (sk, guard) = ([1u8; 32], [2u8; 32]);
    let owner = owner_of(&sk, &guard);
    let note = |amount, salt| DrgPool5Note::standard(note_asset(NATIVE), amount, owner, [salt; 24]);
    let owned = Owned { key: sk, guard, note: note(1000, 5) };
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).ok_or(StepError::Refused)?;
    let (pos, _) = tree.insert(owned.note.commitment()).ok_or(StepError::Refused)?;
    view.notes.push(&owned.note.commitment()).ok_or(StepError::Refused)?;
    view.close();
    let inst = [11,22,33,44];
    let account = [55,66,77,88];
    let pool_scope = scope(&inst, &account);
    let op = Pool5SpendOp::Renew { salt: [77,0,0,0] };
    let place = Place { tx: op.tx(account), nonce: 0, slot: 1 << 48, key: account, inst };
    let made = [note(1000,6), note(0,7), note(0,8)];
    let spending = Spending::new(pool_scope, op.binding(&pool_scope), &owned, pos, &tree, made, 0).ok_or(StepError::Refused)?;
    let started = std::time::Instant::now();
    let spend = spending.prove_machine([31;32]).map_err(|_| StepError::Refused)?;
    eprintln!("Common128 spend {} bytes in {:?}", spend.proof.to_bytes().len(), started.elapsed());
    let (_, runs) = stage(archive, &spend)?;
    Pool5LegCandidate::prepare(view, &example_key(), place, op, &spend, &runs, desc, wide, settlement, false)
}

pub fn pool5_leg_shape_files(dir: &std::path::Path) -> Result<Vec<(&'static str, String)>, StepError> {
    let desc = super::descriptor(dir, "pool5").map_err(|_| StepError::Shape("missing pool5 descriptor"))?;
    let wide = super::descriptor(dir, "pool5_wide").map_err(|_| StepError::Shape("missing wide pool5 descriptor"))?;
    let settlement = super::descriptor(dir, "flow_self_settle").map_err(|_| StepError::Shape("missing self-settlement descriptor"))?;
    let cand = sample(&desc, &wide, &settlement, &mut View::new(), &GlobalArchive::new())?;
    let proof = cand.prove(pool5_leg_program(), [32;32])?;
    Ok(proof.files()?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solana_squared::global_nullifiers::GlobalVerifier;

    fn descriptor(name: &str) -> Descriptor {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm/verifier");
        super::super::descriptor(&dir, name).unwrap()
    }

    /// A ledger in which one account has what a deposit of the batch before brought.
    fn funded(inst: Root, at: Root, account: crate::solana_squared::Account, lamports: u64) -> crate::solana_squared::step::Ledger {
        use crate::solana_squared::step::{Batch, Ledger};
        let mut b = Batch::new(inst, &Ledger::genesis(vec![(at, account)], &[]).unwrap());
        b.deposit(at, lamports).unwrap();
        b.ledger().clone()
    }

    #[test]
    fn global_spend_and_growth() {
        let program = pool5_leg_program();
        let desc = descriptor("pool5");
        let wide = descriptor("pool5_wide");
        for count in [1u64, 65535, 65536] {
            let archive = GlobalArchive::from_count_for_test(16, 40, count);
            let mut view = View::new();
            view.nullifiers = GlobalVerifier::from_bytes(&[&16u64.to_le_bytes()[..], &archive.root(), &count.to_le_bytes()].concat()).unwrap();
            if count != 1 {
                view.anchors = (0..ANCHORS).map(|i| {
                    let mut a = [8u8; 32];
                    a[0..2].copy_from_slice(&(i as u16).to_le_bytes());
                    a
                }).collect();
                view.reserve = [3, 7];
                view.add_pending([7;32],crate::solana_squared::flow_keeper::FlowClear {
                    tick:63,price:1000,size:4096,k_buy:256,k_sell:256,
                }).unwrap();
            }
            let cand = sample(&desc, &wide, &descriptor("flow_self_settle"), &mut view, &archive).unwrap();
            let before_anchors = view.anchors.clone();
            let e = cand.execute(program).unwrap();
            let counts = SemTileCounts::of(&e);
            eprintln!("Pool5 v5 starting at {count}, {counts:?}");
            assert!(counts.fits(&Pool5LegCandidate::room(false)));
            assert_eq!(cand.after.nullifiers.next(), count + 2);
            assert_eq!(cand.after.nullifiers.depth(), if count == 1 { 16 } else { 17 });
            assert_eq!(cand.after.nullifiers.to_bytes().len(), 66);
            assert_eq!(e.statement.settled_root, cand.after.commitment());
            assert_eq!(e.statement.outs, cand.expected_outs());
            if count != 1 {
                // Distinct anchors verify exact FIFO eviction: before[1..] ++ [new_root].
                assert_eq!(cand.after.anchors.len(), ANCHORS);
                assert_eq!(&cand.after.anchors[..ANCHORS - 1], &before_anchors[1..]);
                assert_eq!(cand.after.anchors[ANCHORS - 1], cand.after.notes.root());
            }
            // Keep the old account terms, pre-state, claimed post-state
            // and all 17 outputs fixed, even for fields merely returned.
            for i in [0,4,8,12,13,15,18,19,28,32,33,34,35,37,38,39,40,56,60,64,68,72,2*FRONT,2*ANCHOR] {
                let mut bad = cand.arena.clone();
                bad[i] ^= 1;
                if let Ok(x) = program.execute_with_args(9,0,0,&cand.terms.commitment(),FUEL,cand.before,bad) {
                    assert!(x.statement.outcome != SemOutcome::Ok || x.statement.settled_root != cand.after.commitment()
                        || x.statement.outs != cand.expected_outs(), "mutation at {i}");
                }
            }
            if count != 1 {
                for i in [48,52,2*(ANCHOR+2*(ANCHORS/2)),2*(ANCHOR+2*(ANCHORS-1))] {
                    let mut bad = cand.arena.clone();
                    bad[i] ^= 1;
                    assert!(program.execute_with_args(9,0,0,&cand.terms.commitment(),FUEL,cand.before,bad)
                        .map_or(true, |x| x.statement.outcome != SemOutcome::Ok), "ignored field {i}");
                }
            }
            for (i, value) in [
                (36, view.anchors.len() as u64), (GAP * 2, count),
                (GAP * 2 + 4 + 6, 65536), (GAP * 2 + 20, cand.arena[GAP*2+20] ^ 1),
                (2*(GAP+RUN+170), cand.arena[2*(GAP+RUN+170)] ^ 1),
                (2*POST, cand.arena[2*POST] ^ 1),
            ] {
                let mut bad = cand.arena.clone();
                bad[i] = value;
                assert!(program.execute_with_args(9,0,0,&cand.terms.commitment(),FUEL,cand.before,bad)
                    .map_or(true, |x| x.statement.outcome != SemOutcome::Ok), "accepted bad word {i}");
            }
        }
    }

    fn proc_mem_mib() -> (Option<f64>, Option<f64>) {
        let Ok(status) = std::fs::read_to_string("/proc/self/status") else {
            return (None, None);
        };
        let kib = |key: &str| {
            status
                .lines()
                .find_map(|line| line.strip_prefix(key))
                .and_then(|rest| rest.split_whitespace().next())
                .and_then(|num| num.parse::<f64>().ok())
                .map(|k| k / 1024.0)
        };
        (kib("VmRSS:"), kib("VmHWM:"))
    }

    fn log_stage(label: &str, dt: std::time::Duration, extra: &str) {
        let (rss, hwm) = proc_mem_mib();
        let fmt = |v: Option<f64>| v.map_or_else(|| "n/a".to_string(), |m| format!("{m:.1} MiB"));
        eprintln!(
            "POOL5_COST {label}: {:.3}s, rss={}, peak_hwm={}, {extra}",
            dt.as_secs_f64(),
            fmt(rss),
            fmt(hwm)
        );
    }

    /// Two-note merge (`Op::Renew` with two real inputs) settled through `Pool5Leg` inside a
    /// `ClosingBook` (lane 18) with exact balances, both real nullifiers inserted in the v5
    /// global sorted-gap tree, post-merge spendability of the 750,000 note, and isolated
    /// single-leg prover cost + peak RSS instrumentation.
    #[test]
    fn renew_merge_two_in_closing_lane18() {
        use dreggference_wire::pool5::DynamicPool5Tree;
        use crate::solana_squared::shielded_note::renew_notes_from_total;
        use crate::solana_squared::step::{
            Auth, Batch, StepLeg, Transaction, account,
            closing::{Shown, closing_book},
            fold::Keys, wide,
        };

        let total_start = std::time::Instant::now();
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../panzk-zkvm/artifacts/sem_vm/verifier");
        let keys = Keys::read(&dir).unwrap();
        let desc = descriptor("pool5");
        let wide_desc = descriptor("pool5_wide");
        let shape = descriptor("pool5_leg");
        let key = example_key();
        let terms = Pool5Terms::new(&key, &desc, &wide_desc, &descriptor("flow_self_settle")).unwrap();
        let vk = terms.proven_key(vec![shape.digest()]).bound_vk();
        let (inst, address) = ([11, 22, 33, 44], [55, 66, 77, 88]);
        let pool_scope = scope(&inst, &address);

        let sk = [0x44u8; 32];
        let mk = |amount: u64, g: u8, s: u8| {
            let guard = [g; 32];
            Owned {
                key: sk,
                guard,
                note: DrgPool5Note::standard(
                    note_asset(NATIVE),
                    amount,
                    owner_of(&sk, &guard),
                    [s; 24],
                ),
            }
        };
        let n0 = mk(300_000, 0x11, 1);
        let n1 = mk(450_000, 0x22, 2);
        let n2 = mk(250_000, 0x33, 3);
        let merged_guard = [0x99u8; 32];
        let merged_owner = owner_of(&sk, &merged_guard);

        let mut view = View::new();
        let archive = GlobalArchive::new();
        let mut tree = DynamicPool5Tree::default();
        for o in [&n0, &n1, &n2] {
            let cm = o.note.commitment();
            tree.insert(cm).unwrap();
            view.notes.push(&cm).unwrap();
        }
        view.close();
        assert_eq!(tree.root(), view.notes.root());

        let op = Pool5SpendOp::Renew { salt: [88, 0, 0, 0] };
        let binding = op.binding(&pool_scope);

        // Balance conservation guard: inflating the merged output by +1 must be rejected.
        assert!(
            renew_notes_from_total(
                note_asset(NATIVE),
                750_000,
                750_001,
                (merged_owner, [0xA1; 24]),
                (merged_owner, [0xA2; 24]),
            )
            .is_none()
        );
        let inflated = [
            DrgPool5Note::standard(note_asset(NATIVE), 750_001, merged_owner, [0xA1; 24]),
            DrgPool5Note::standard(note_asset(NATIVE), 0, merged_owner, [0xA2; 24]),
            DrgPool5Note::standard(note_asset(NATIVE), 0, merged_owner, [0xA3; 24]),
        ];
        let bad_spending = Spending::new(pool_scope, binding, &n0, 0, &tree, inflated, 0)
            .unwrap()
            .with_second(&n1, 1, &tree)
            .unwrap();
        assert!(bad_spending.prove_machine([60; 32]).is_err());

        // Honest 2-in Op::Renew merge: 300,000 + 450,000 -> 750,000 (+ two zero notes).
        let made = renew_notes_from_total(
            note_asset(NATIVE),
            750_000,
            750_000,
            (merged_owner, [0xA1; 24]),
            (merged_owner, [0xA2; 24]),
        )
        .unwrap();
        assert_eq!(made[0].amount, 750_000);
        assert_eq!(made[1].amount, 0);
        assert_eq!(made[2].amount, 0);

        let spending = Spending::new(pool_scope, binding, &n0, 0, &tree, made, 0)
            .unwrap()
            .with_second(&n1, 1, &tree)
            .unwrap();
        assert_eq!(spending.input_amount(), Some(750_000));
        let nf0 = spending.nullifier();
        let nf1 = spending.second_nullifier().unwrap();
        let nf2 = Spending::new(pool_scope, binding, &n2, 2, &tree, made, 0)
            .unwrap()
            .nullifier();
        assert_ne!(nf0, [0; 32]);
        assert_ne!(nf1, [0; 32]);
        assert_ne!(nf0, nf1);

        let t_spend = std::time::Instant::now();
        let spend = spending.prove_machine([61; 32]).unwrap();
        log_stage(
            "common128_2in_renew_spend",
            t_spend.elapsed(),
            &format!("proof_bytes={}", spend.proof.to_bytes().len()),
        );
        assert_eq!(spend.anchor, view.notes.root());
        assert_eq!(spend.nullifiers, [nf0, nf1]);
        assert_eq!(spend.made, made.map(|n| n.commitment()));

        // Both real nullifiers enter the global sorted-gap nullifier tree; unrelated n2 remains unspent.
        let (archive_after, runs) = stage(&archive, &spend).unwrap();
        assert_eq!(archive_after.next(), archive.next() + 2);
        assert!(!archive_after.is_unspent(&nf0));
        assert!(!archive_after.is_unspent(&nf1));
        assert!(archive_after.is_unspent(&nf2));
        assert!(archive_after.clone().insert(&nf0).is_err());
        assert!(archive_after.clone().insert(&nf1).is_err());

        let mut acct = account(&vk, &view.commitment());
        if let crate::solana_squared::Account::Vk(v) = &mut acct {
            v.port = vec![(NATIVE, 0), (key.asset, 1)];
        }
        let mut ledger = funded(inst, address, acct, 1_000_000);
        ledger.slot = 2;
        let place = Place { tx: op.tx(address), nonce: 0, slot: ledger.slot, key: address, inst };

        let cand = Pool5LegCandidate::prepare(
            &view, &key, place, op, &spend, &runs, &desc, &wide_desc, &descriptor("flow_self_settle"), false,
        )
        .unwrap();
        assert_eq!(cand.moves, Moves { lamports: 0, asset: key.asset, amount: 0 });
        assert_eq!(cand.after.nullifiers.next(), 3);
        assert_eq!(cand.after.nullifiers.root(), &archive_after.root());
        assert_eq!(cand.after.notes.shape().0, 6);

        let exec_leg = cand.execute(pool5_leg_program()).unwrap();
        let leg_counts = SemTileCounts::of(&exec_leg);
        assert!(leg_counts.fits(&Pool5LegCandidate::room(false)));

        let t_leg = std::time::Instant::now();
        let leg = cand.bound(vec![shape.digest()], &shape, [62; 32]).unwrap();
        let leg_stream_bytes: usize = leg.proof.streams().unwrap().iter().map(|s| s.len() * 8).sum();
        log_stage(
            "pool5_leg_bound_prove",
            t_leg.elapsed(),
            &format!("stream_bytes={leg_stream_bytes}, tiles={leg_counts:?}"),
        );

        let mut b = Batch::new(inst, &ledger);
        let step_leg = StepLeg {
            key: address,
            commitment: cand.after.commitment(),
            moves: cand.moves,
            auth: Auth::Claimed,
        };
        let Pool5SpendOp::Renew { salt } = op else { unreachable!() };
        b.transaction(&Transaction { salt, legs: vec![step_leg], ..Transaction::default() })
            .unwrap();
        assert_eq!(Place::of(&inst, &b.claims()[0]), Some(place));
        let claims = b.claims().to_vec();

        let t_batch = std::time::Instant::now();
        let (batch, after_ledger) = b.prove_child("small", [63; 32]).unwrap();
        log_stage("batch_child_prove", t_batch.elapsed(), "claims=1");

        // Exact ledger account balance & commitment after the 2-in Op::Renew merge.
        let (_, post_acct) = after_ledger
            .accounts()
            .find(|(k, _)| **k == address)
            .expect("shielded account present");
        let crate::solana_squared::Account::Vk(v) = post_acct else {
            panic!("expected VkAccount");
        };
        assert_eq!(v.port, vec![(NATIVE, 1_000_000), (key.asset, 1)]);
        assert_eq!(v.commitment, wide(&cand.after.commitment()));
        assert_eq!(v.nonce, 1);

        // Close the single 2-in Op::Renew spend leg on ClosingBook lane 18.
        let cb = closing_book();
        let cb_exec = cb
            .run(&inst, &keys, &batch, &[Shown::Bound(&claims[0], &leg)])
            .unwrap();
        let cb_counts = SemTileCounts::of(&cb_exec);
        eprintln!("POOL5_COST closing with one leg, run alone: {cb_counts:?}, of {:?}", super::super::room());
        assert_eq!(cb_exec.statement.outs[1..5], ZERO, "no claim is left");
        log_stage("total_renew_merge2_lane18", total_start.elapsed(), "legs=1");

        // Post-merge check: the merged 750,000 note at leaf index 3 is spendable under cand.after,
        // while replaying the merge spend against cand.after is refused.
        for cm in spend.made {
            tree.insert(cm).unwrap();
        }
        assert_eq!(tree.root(), cand.after.notes.root());
        assert!(stage(&archive_after, &spend).is_err());

        let merged_owned = Owned { key: sk, guard: merged_guard, note: made[0] };
        let exit_op = Pool5SpendOp::Exit {
            recipient: [9, 8, 7, 6],
            lamports: 700_000,
            fee: 50_000,
            salt: [89, 0, 0, 0],
        };
        let exit_made = [
            DrgPool5Note::standard(note_asset(NATIVE), 0, merged_owner, [0xB1; 24]),
            DrgPool5Note::standard(note_asset(NATIVE), 0, merged_owner, [0xB2; 24]),
            DrgPool5Note::standard(note_asset(NATIVE), 0, merged_owner, [0xB3; 24]),
        ];
        let spend_merged = Spending::new(
            pool_scope,
            exit_op.binding(&pool_scope),
            &merged_owned,
            3,
            &tree,
            exit_made,
            750_000,
        )
        .unwrap()
        .prove_machine([65; 32])
        .unwrap();
        let (_, runs_merged) = stage(&archive_after, &spend_merged).unwrap();
        let place_exit =
            Place { tx: exit_op.tx(address), nonce: 1, slot: ledger.slot + 1, key: address, inst };
        let c_exit = Pool5LegCandidate::prepare(
            &cand.after,
            &key,
            place_exit,
            exit_op,
            &spend_merged,
            &runs_merged,
            &desc,
            &wide_desc, &descriptor("flow_self_settle"),
            false,
        )
        .unwrap();
        assert_eq!(c_exit.moves, Moves { lamports: -750_000, asset: key.asset, amount: 0 });
        assert_eq!(c_exit.after.nullifiers.next(), 5);
        let e_exit = c_exit.execute(pool5_leg_program()).unwrap();
        assert_eq!(e_exit.statement.settled_root, c_exit.after.commitment());
    }

    #[test]
    fn parallel_closing_lane18() {
        use crate::solana_squared::step::{Auth, Batch, StepLeg, Transaction, account,
            closing::{Shown, closing_book}, fold::Keys};
        let start = std::time::Instant::now();
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm/verifier");
        let keys = Keys::read(&dir).unwrap();
        let desc = descriptor("pool5");
        let wide = descriptor("pool5_wide");
        let shape = descriptor("pool5_leg");
        let key = example_key();
        let terms = Pool5Terms::new(&key, &desc, &wide, &descriptor("flow_self_settle")).unwrap();
        let vk = terms.proven_key(vec![shape.digest()]).bound_vk();
        assert!(Pool5Terms::new(&ShieldedKey {asset:NATIVE, ..key},&desc,&wide, &descriptor("flow_self_settle")).is_err());
        let way = crate::solana_squared::shielded_note::WayOut::by([0x77; 32], 1);
        assert!(Pool5Terms::new(&ShieldedKey {out:Some(way.for_legs()), ..key},&desc,&wide, &descriptor("flow_self_settle")).is_err());
        assert_eq!(Pool5Terms::new(&ShieldedKey {out:Some(way), ..key},&desc,&wide, &descriptor("flow_self_settle")).unwrap().wide_desc, ZERO);
        assert_ne!(terms.wide_desc, ZERO);
        // The account of a node, which has a way out: the programs of its flow curve are under the same terms, so one key has them all.
        let kept = ShieldedKey {out:Some(way), ..key};
        let settlement = descriptor("flow_self_settle");
        assert_eq!(Pool5Terms::new(&kept,&desc,&wide,&settlement).unwrap().commitment(),
            crate::solana_squared::shielded_amm::flow_clear::OrderKey::new(&kept,&desc,&settlement).unwrap().terms());
        let other = Pool5Terms::new(&ShieldedKey {asset:8, ..key},&desc,&wide, &descriptor("flow_self_settle")).unwrap();
        assert_ne!(terms.commitment(), other.commitment());
        let (inst, address) = ([11,22,33,44], [55,66,77,88]);
        let scope = scope(&inst, &address);
        let (sk, guard) = ([1u8; 32], [2u8; 32]);
        let owner = owner_of(&sk, &guard);
        let note = |amount, salt| DrgPool5Note::standard(note_asset(NATIVE), amount, owner, [salt; 24]);
        let mut view = View::new();
        let mut archive = GlobalArchive::new();
        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        let owned = [0u8,1].map(|i| Owned { key: sk, guard, note: note(1000, i+5) });
        for o in &owned {
            let cm = o.note.commitment();
            tree.insert(cm).unwrap();
            view.notes.push(&cm).unwrap();
        }
        view.close();
        let mut acct = account(&vk, &view.commitment());
        if let crate::solana_squared::Account::Vk(v) = &mut acct {
            v.port = vec![(NATIVE, 0), (key.asset, 1)];
        }
        let mut ledger = funded(inst, address, acct, 2_000);
        ledger.slot = 2;
        let mut b = Batch::new(inst, &ledger);
        let ops = [Pool5SpendOp::Renew { salt: [77,0,0,0] },
            Pool5SpendOp::Exit { recipient: [3,4,5,6], lamports: 350, fee: 50, salt: [78,0,0,0] }];
        let jobs = [0u8,1].map(|i| {
            let op = ops[i as usize];
            let (_,out) = op.pub_asset_and_out(NATIVE).unwrap();
            let salt = 10 + 3*i;
            let made = [note(1000-out,salt),note(0,salt+1),note(0,salt+2)];
            (Spending::new(scope, op.binding(&scope), &owned[i as usize], i.into(), &tree, made, out).unwrap(),[31+i;32])
        });
        let t = std::time::Instant::now();
        let spends = parallel_spends(&jobs, 2).unwrap();
        eprintln!("2 Common128 {:?}, {} proof bytes", t.elapsed(), spends.iter().map(|s| s.proof.to_bytes().len()).sum::<usize>());
        // Negative control 1: full-window oldest-anchor eviction vs retained-anchor control.
        let distinct = |k: usize| {
            let mut h = [1u8; 32];
            h[0..2].copy_from_slice(&(k as u16).to_le_bytes());
            h
        };
        let first = Place { tx: ops[0].tx(address), nonce: 0, slot: ledger.slot, key: address, inst };
        let second = Place { tx: ops[1].tx(address), nonce: 1, slot: ledger.slot, key: address, inst };
        let (arch1, runs0) = stage(&archive, &spends[0]).unwrap();
        let (_, runs1) = stage(&arch1, &spends[1]).unwrap();
        assert!(Pool5LegCandidate::prepare(&view, &key, first, ops[0], &spends[0], &runs0[..1], &desc, &wide, &descriptor("flow_self_settle"), false).is_err());

        let mut evict_view = view.clone();
        evict_view.anchors = (0..ANCHORS).map(|i| if i == 0 { spends[0].anchor } else { distinct(i) }).collect();
        let c_evict = Pool5LegCandidate::prepare(&evict_view, &key, first, ops[0], &spends[0], &runs0, &desc, &wide, &descriptor("flow_self_settle"), false).unwrap();
        assert!(!c_evict.after.anchors.contains(&spends[1].anchor));
        assert!(Pool5LegCandidate::prepare(&c_evict.after, &key, second, ops[1], &spends[1], &runs1, &desc, &wide, &descriptor("flow_self_settle"), false).is_err());

        let mut retain_view = view.clone();
        retain_view.anchors = (0..ANCHORS).map(|i| if i == 1 { spends[0].anchor } else { distinct(i) }).collect();
        let c_retain = Pool5LegCandidate::prepare(&retain_view, &key, first, ops[0], &spends[0], &runs0, &desc, &wide, &descriptor("flow_self_settle"), false).unwrap();
        assert_eq!(c_retain.after.anchors[0], spends[1].anchor);
        assert!(Pool5LegCandidate::prepare(&c_retain.after, &key, second, ops[1], &spends[1], &runs1, &desc, &wide, &descriptor("flow_self_settle"), false).is_ok());

        // Negative control 2: preparing spend 1 against the stale original pre-state cannot close after spend 0.
        let (_, stale_runs1) = stage(&archive, &spends[1]).unwrap();
        let stale_c1 = Pool5LegCandidate::prepare(&view, &key, second, ops[1], &spends[1], &stale_runs1, &desc, &wide, &descriptor("flow_self_settle"), false).unwrap();
        let stale_leg1 = stale_c1.bound(vec![shape.digest()], &shape, [59; 32]).unwrap();

        let mut legs = Vec::new();
        for (i, (op, spend)) in ops.into_iter().zip(&spends).enumerate() {
            let (next,runs) = stage(&archive,spend).unwrap();
            let place = Place { tx: op.tx(address), nonce: i as u64, slot: ledger.slot, key: address, inst };
            let c = Pool5LegCandidate::prepare(&view,&key,place,op,spend,&runs,&desc,&wide, &descriptor("flow_self_settle"),false).unwrap();
            assert!(stage(&next,spend).is_err());
            let (salt,exits,fee) = match op {
                Pool5SpendOp::Renew { salt } => (salt,vec![],0),
                Pool5SpendOp::Exit { recipient,lamports,fee,salt } => (salt,vec![Crossing::value(recipient,lamports)],fee),
                Pool5SpendOp::Pay { .. } => unreachable!(),
            };
            let leg = StepLeg { key: address, commitment: c.after.commitment(), moves: c.moves, auth: Auth::Claimed };
            b.transaction(&Transaction { salt, exits, fee, legs: vec![leg], ..Transaction::default() }).unwrap();
            assert_eq!(Place::of(&inst,&b.claims()[i]), Some(place));
            let t = std::time::Instant::now();
            let by = c.bound(vec![shape.digest()], &shape,[45+i as u8;32]).unwrap();
            eprintln!("bound leg {i} {:?}, {} stream bytes",t.elapsed(),by.proof.streams().unwrap().iter().map(|s| s.len()*8).sum::<usize>());
            legs.push(by);
            view = c.after;
            archive = next;
        }
        let claims = b.claims().to_vec();
        let (batch,_) = b.prove_child("small",[71;32]).unwrap();
        let cb = closing_book();
        let bad = |leg| cb.run(&inst,&keys,&batch,&[leg,Shown::Left]).is_err();
        assert!(bad(Shown::Proven(&claims[0],&legs[0])));
        assert!(bad(Shown::Bound(&claims[0],&legs[1])));
        let mut tampered = claims[0].clone();
        if let super::super::Claim::Leg { moves, .. } = &mut tampered {
            moves.lamports += 1;
        }
        assert!(bad(Shown::Bound(&tampered,&legs[0])));
        assert!(cb.run(&inst, &keys, &batch, &[Shown::Bound(&claims[0], &legs[0]), Shown::Bound(&claims[1], &stale_leg1)]).is_err());
        let exec = cb.run(&inst, &keys, &batch, &[Shown::Bound(&claims[0], &legs[0]), Shown::Bound(&claims[1], &legs[1])]).unwrap();
        assert_eq!(exec.statement.outs[1..5], ZERO, "no claim is left");
        eprintln!("2 spends taken by the closing program in {:?}, {:?}", start.elapsed(), SemTileCounts::of(&exec));
    }
    /// An account with a way out names no depth-20 circuit, and the leg itself stops its tree one note before depth 12 is full:
    /// the spend that the program takes at 4^12 - 4 notes it refuses at 4^12 - 3, where an account without a way out grows.
    /// `prepare` asks nothing of this, so the refusal is the program's.
    #[test]
    fn a_way_out_keeps_the_leg_at_depth_12() {
        use dreggference_wire::pool5::POOL5_QUAD_START_CAP;
        use crate::solana_squared::shielded_amm::Shielded;
        use crate::solana_squared::shielded_note::WayOut;
        let program = pool5_leg_program();
        let (small, wide) = (descriptor("pool5"), descriptor("pool5_wide"));
        let (sk, guard) = ([1; 32], [2; 32]);
        let owner = owner_of(&sk, &guard);
        let note = |amount, salt| DrgPool5Note::standard(note_asset(NATIVE), amount, owner, [salt; 24]);
        let (inst, addr) = ([11, 22, 33, 44], [55, 66, 77, 88]);
        let pool_scope = scope(&inst, &addr);
        let bare = example_key();
        let kept = ShieldedKey { out: Some(WayOut::by([0x77; 32], 1)), ..bare };

        let filler = note(10, 1).commitment();
        let mine = Owned { key: sk, guard, note: note(1000, 2) };
        let mut live = Shielded::from_uniform_prefix_for_test(bare, inst, addr, 0, POOL5_QUAD_START_CAP - 5, filler);
        live.add_notes(&[mine.note.commitment()]).unwrap();
        let mut view = live.view().clone();
        view.close();
        assert_eq!(view.notes.shape().0, POOL5_QUAD_START_CAP - 4);
        let op = Pool5SpendOp::Renew { salt: [73, 0, 0, 0] };
        let place = Place { tx: op.tx(addr), nonce: 0, slot: 9, key: addr, inst };
        let made = [note(1000, 40), note(0, 41), note(0, 42)];
        let spend = live.spending(&mine, made, 0, op.binding(&pool_scope)).unwrap().prove_machine([84; 32]).unwrap();
        let (_, runs) = stage(&GlobalArchive::new(), &spend).unwrap();
        let leg = |view: &View, key: &ShieldedKey| {
            Pool5LegCandidate::prepare(view, key, place, op, &spend, &runs, &small, &wide, &descriptor("flow_self_settle"), false).unwrap()
        };

        // Room for the three notes of this spend, and for none after.
        let fits = leg(&view, &kept);
        fits.execute(program).unwrap();
        assert_eq!(fits.after.notes.shape().0, POOL5_QUAD_START_CAP - 1);
        assert_eq!(fits.after.notes.depth(), POOL5_QUAD_DEPTH);

        // One note more in the account, the same spend under its kept anchor.
        let mut fuller = view.clone();
        fuller.add([filler]).unwrap();
        fuller.close();
        assert!(fuller.anchors.contains(&spend.anchor));
        assert!(leg(&fuller, &kept).execute(program).is_err());
        // The control: without a way out the same leg is taken, and the tree grows.
        let grown = leg(&fuller, &bare);
        grown.execute(program).unwrap();
        assert_eq!(grown.after.notes.depth(), POOL5_QUAD_MAX_DEPTH);
    }

    #[test]
    fn wide_spend_boundary() {
        use dreggference_wire::pool_spend::{QuadStep, quad_node_hash, quad_path_root};
        use dreggference_wire::pool5::{
            POOL5_QUAD_START_CAP, POOL5_QUAD_ZERO_HASHES, Pool5InputWitness, Pool5SpendWitness,
        };
        use crate::solana_squared::shielded_amm::Shielded;
        use crate::solana_squared::shielded_spend::prove_wide_machine;
        let program = pool5_leg_program();
        let (small, wide) = (descriptor("pool5"), descriptor("pool5_wide"));
        let (sk, guard) = ([1; 32], [2; 32]);
        let owner = owner_of(&sk, &guard);
        let note = |amount, salt| DrgPool5Note::standard(note_asset(NATIVE), amount, owner, [salt; 24]);
        let (inst, addr) = ([11, 22, 33, 44], [55, 66, 77, 88]);
        let pool_scope = scope(&inst, &addr);

        // Part 1: Live Shielded archival crossing at 4^12 (depth 12 -> depth 20).
        let filler = note(10, 1).commitment();
        let n_a = Owned { key: sk, guard, note: note(1000, 2) };
        let n_b = Owned { key: sk, guard, note: note(1000, 3) };
        let mut live = Shielded::from_uniform_prefix_for_test(
            example_key(), inst, addr, 0, POOL5_QUAD_START_CAP - 3, filler,
        );
        live.add_notes(&[n_a.note.commitment(), n_b.note.commitment()]).unwrap();
        assert_eq!(live.note_depth(), POOL5_QUAD_DEPTH);
        assert_eq!(live.notes(), POOL5_QUAD_START_CAP - 1);
        let mut view_cross = live.view().clone();
        view_cross.close();
        let d12_anchor = view_cross.notes.root();
        let d12_prefix = live.notes();

        // Spend n_a at 4^12 - 1 (3 outputs advance next to 4^12 + 2, crossing 4^12).
        let op_cross = Pool5SpendOp::Renew { salt: [70, 0, 0, 0] };
        let place_cross = Place { tx: op_cross.tx(addr), nonce: 0, slot: 9, key: addr, inst };
        let n_post_c = Owned { key: sk, guard, note: note(1000, 20) };
        let made_cross = [n_post_c.note, note(0, 21), note(0, 22)];
        let sp_cross = live.spending(&n_a, made_cross, 0, op_cross.binding(&pool_scope)).unwrap();
        assert_eq!(sp_cross.path.len(), POOL5_QUAD_DEPTH);
        assert_eq!(sp_cross.root, d12_anchor);
        let spend_cross = sp_cross.prove_machine([81; 32]).unwrap();
        spend_cross.check_machine(&pool_scope, (&[0; 32], 0), &op_cross.binding(&pool_scope)).unwrap();
        let (arch_after_cross, runs_cross) = stage(&GlobalArchive::new(), &spend_cross).unwrap();
        // Before crossing 4^12, wide descriptor must be refused.
        assert!(Pool5LegCandidate::prepare(
            &view_cross, &example_key(), place_cross, op_cross, &spend_cross, &runs_cross, &small, &wide, &descriptor("flow_self_settle"), true
        ).is_err());
        let c_cross = Pool5LegCandidate::prepare(
            &view_cross, &example_key(), place_cross, op_cross, &spend_cross, &runs_cross, &small, &wide, &descriptor("flow_self_settle"), false,
        ).unwrap();
        let e_cross = c_cross.execute(program).unwrap();
        assert_eq!(e_cross.statement.settled_root, c_cross.after.commitment());
        assert_eq!(c_cross.after.notes.depth(), POOL5_QUAD_MAX_DEPTH);
        assert_eq!(c_cross.after.notes.shape().0, POOL5_QUAD_START_CAP + 2);
        assert!(c_cross.after.anchors.contains(&d12_anchor));

        // Advance the live Shielded archive with the 3 new notes; tree promotes in lockstep.
        live.add_notes(&spend_cross.made).unwrap();
        assert_eq!(live.note_depth(), POOL5_QUAD_MAX_DEPTH);
        assert_eq!(live.tree().unwrap().root(), c_cross.after.notes.root());
        assert_eq!(live.find_pos(&n_post_c.note.commitment()), Some(POOL5_QUAD_START_CAP - 1));
        assert_eq!(live.find_pos(&made_cross[1].commitment()), Some(POOL5_QUAD_START_CAP));

        // (a) Spend pre-growth n_b under retained depth-12 anchor while next >= 4^12.
        let op_ret = Pool5SpendOp::Renew { salt: [71, 0, 0, 0] };
        let place_ret = Place { tx: op_ret.tx(addr), nonce: 1, slot: 9, key: addr, inst };
        let sp_ret = live.spending_at_prefix(
            &n_b, d12_prefix, [note(1000, 30), note(0, 31), note(0, 32)], 0, op_ret.binding(&pool_scope),
        ).unwrap();
        assert_eq!(sp_ret.path.len(), POOL5_QUAD_DEPTH);
        assert_eq!(sp_ret.root, d12_anchor);
        let spend_ret = sp_ret.prove_machine([82; 32]).unwrap();
        let (_, runs_ret) = stage(&arch_after_cross, &spend_ret).unwrap();
        let c_ret = Pool5LegCandidate::prepare(
            &c_cross.after, &example_key(), place_ret, op_ret, &spend_ret, &runs_ret, &small, &wide, &descriptor("flow_self_settle"), false,
        ).unwrap();
        let e_ret = c_ret.execute(program).unwrap();
        assert_eq!(e_ret.statement.settled_root, c_ret.after.commitment());

        // (b) Spend pre-growth n_b under the NEW depth-20 anchor using live DynamicPool5Tree.
        let op_old_wide = Pool5SpendOp::Renew { salt: [72, 0, 0, 0] };
        let place_old_wide = Place { tx: op_old_wide.tx(addr), nonce: 1, slot: 9, key: addr, inst };
        let sp_old_wide = live.spending(
            &n_b, [note(1000, 33), note(0, 34), note(0, 35)], 0, op_old_wide.binding(&pool_scope),
        ).unwrap();
        assert_eq!(sp_old_wide.path.len(), POOL5_QUAD_MAX_DEPTH);
        assert_eq!(sp_old_wide.root, c_cross.after.notes.root());
        let spend_old_wide = sp_old_wide.prove_machine([83; 32]).unwrap();
        spend_old_wide.check_machine(&pool_scope, (&[0; 32], 0), &op_old_wide.binding(&pool_scope)).unwrap();
        spend_old_wide.check_machine_for_depth(&pool_scope, (&[0; 32], 0), &op_old_wide.binding(&pool_scope), true).unwrap();
        assert!(spend_old_wide.check_machine_for_depth(&pool_scope, (&[0; 32], 0), &op_old_wide.binding(&pool_scope), false).is_err());
        let (_, runs_old_wide) = stage(&arch_after_cross, &spend_old_wide).unwrap();
        let c_old_wide = Pool5LegCandidate::prepare(
            &c_cross.after, &example_key(), place_old_wide, op_old_wide, &spend_old_wide, &runs_old_wide, &small, &wide, &descriptor("flow_self_settle"), true,
        ).unwrap();
        let e_old_wide = c_old_wide.execute(program).unwrap();
        assert_eq!(e_old_wide.statement.settled_root, c_old_wide.after.commitment());
        eprintln!("e_old_wide: {:?}", SemTileCounts::of(&e_old_wide));
        assert!(SemTileCounts::of(&e_old_wide).fits(&Pool5LegCandidate::room(c_old_wide.deep)));

        // (c) Spend a post-growth note at index 4^12 from the live DynamicPool5Tree.
        let n_post_idx = Owned { key: sk, guard, note: note(500, 40) };
        let mut live2 = live.clone();
        live2.add_notes(&[n_post_idx.note.commitment()]).unwrap();
        assert_eq!(live2.find_pos(&n_post_idx.note.commitment()), Some(POOL5_QUAD_START_CAP + 2));
        let mut view_post = c_cross.after.clone();
        view_post.notes.push(&n_post_idx.note.commitment()).unwrap();
        view_post.close();
        assert_eq!(view_post.notes.root(), live2.tree().unwrap().root());
        let op_post = Pool5SpendOp::Renew { salt: [73, 0, 0, 0] };
        let place_post = Place { tx: op_post.tx(addr), nonce: 2, slot: 9, key: addr, inst };
        let sp_post = live2.spending(
            &n_post_idx, [note(500, 41), note(0, 42), note(0, 43)], 0, op_post.binding(&pool_scope),
        ).unwrap();
        assert_eq!(sp_post.path.len(), POOL5_QUAD_MAX_DEPTH);
        let spend_post = sp_post.prove_machine([84; 32]).unwrap();
        let (_, runs_post) = stage(&arch_after_cross, &spend_post).unwrap();
        let c_post = Pool5LegCandidate::prepare(
            &view_post, &example_key(), place_post, op_post, &spend_post, &runs_post, &small, &wide, &descriptor("flow_self_settle"), true,
        ).unwrap();
        let e_post = c_post.execute(program).unwrap();
        assert_eq!(e_post.statement.settled_root, c_post.after.commitment());

        // Part 2: Exact 4^20 full-tree carry boundary (free = 4, 3, 2).
        let input = note(1000, 5);
        let make = |next: u64| {
            let mut b = u32::MAX.to_le_bytes().to_vec();
            b.extend(next.to_le_bytes());
            let mut h = input.commitment();
            for l in 0..POOL5_QUAD_MAX_DEPTH {
                for _ in 0..(next >> (2 * l) & 3) { b.extend(h); }
                h = quad_node_hash(&[h; 4]);
            }
            b.extend(0u16.to_le_bytes());
            b.extend(GlobalVerifier::new().to_bytes());
            View::from_bytes(&b).unwrap()
        };
        let mut v = make(POOL5_QUAD_CAP - 4);
        v.close();
        let anchor = v.notes.root();
        let idx = POOL5_QUAD_CAP - 5;
        let mut h = input.commitment();
        let path = (0..POOL5_QUAD_MAX_DEPTH).map(|l| {
            let position = ((idx >> (2 * l)) & 3) as u8;
            let siblings = std::array::from_fn(|i| if i < position as usize { h } else { POOL5_QUAD_ZERO_HASHES[l] });
            h = quad_node_hash(&[h; 4]);
            QuadStep { position, siblings }
        }).collect::<Vec<_>>();
        assert_eq!(quad_path_root(&input.commitment(), &path), anchor);
        let op = Pool5SpendOp::Renew { salt: [77, 0, 0, 0] };
        let place = Place { tx: op.tx(addr), nonce: 0, slot: 9, key: addr, inst };
        let witness = Pool5SpendWitness {
            depth: POOL5_QUAD_MAX_DEPTH, pool_scope, pool_root: anchor, binding: op.binding(&pool_scope),
            tx_asset_id: note_asset(NATIVE), pub_out: 0, out_notes: [note(1000, 6), note(0, 7), note(0, 8)],
            in_notes: [
                Pool5InputWitness { note: input, is_dummy: false, leaf_idx: idx, sk_spend: sk, guardian_policy_root: guard, path },
                Pool5InputWitness { note: note(0, 9), is_dummy: true, leaf_idx: 0, sk_spend: sk, guardian_policy_root: guard,
                    path: vec![QuadStep { position: 0, siblings: [[0; 32]; 3] }; POOL5_QUAD_MAX_DEPTH] },
            ],
        };
        let t = std::time::Instant::now();
        let spend = prove_wide_machine(&witness, [91; 32]).unwrap();
        spend.check_machine(&pool_scope, (&[0; 32], 0), &op.binding(&pool_scope)).unwrap();
        eprintln!("Common128 depth 20 {} bytes in {:?}", spend.proof.to_bytes().len(), t.elapsed());
        let (_, runs) = stage(&GlobalArchive::new(), &spend).unwrap();
        for free in [4, 3, 2] {
            let mut view = make(POOL5_QUAD_CAP - free);
            view.anchors.push(anchor);
            view.close();
            let result = Pool5LegCandidate::prepare(&view, &example_key(), place, op, &spend, &runs, &small, &wide, &descriptor("flow_self_settle"), true);
            if free == 2 {
                assert!(result.is_err());
                continue;
            }
            let c = result.unwrap();
            let e = c.execute(program).unwrap();
            let counts = SemTileCounts::of(&e);
            eprintln!("Pool5 wide with {free} free, {counts:?}");
            assert_eq!(c.after.notes.shape().0, POOL5_QUAD_CAP - free + 3);
            assert!(counts.fits(&Pool5LegCandidate::room(c.deep)));
        }
    }
}
