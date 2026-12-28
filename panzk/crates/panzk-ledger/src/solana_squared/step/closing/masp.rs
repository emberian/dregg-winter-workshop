// SPDX-License-Identifier: AGPL-3.0-or-later
//! Unified Multi-Asset Shielded Pool (MASP) bound child of `ClosingBook`
//! (Lean `PanZk.Zkvm.SolanaSquared.MaspLeg`, `StateAbi { nargs: 4, nouts: 17 }`).
//!
//! The inner proof has the marked bound key below. For node submission the account
//! registers the smaller wrapper shape with the same marker and asset. Its terms
//! bind the original shape and terms. The wrapper proves the same transition.
//! - Uses `boundHead(NATIVE = 0)` and `TAG_MASP_LEG = "SSQMASP1"`, cryptographically disjoint from
//!   legacy single-token `Pool5Leg` (`asset != 0`).
//! - Appends `rights_proof::MARK` (`[27, 0, 0, 0]`) so ONE unified MASP account closes:
//!   - `Renew` (any asset inside MASP), `Exit` (SOL to L1), and `SolPay` (SOL on `Step`) on
//!     `ClosingBook` lane 18 (`boundProg`), AND
//!   - `RightPay` (arbitrary non-native `DRGRIGHT/v1` / multi-asset bearer right `(home, kind)`)
//!     with the bound claim on lane 18 and a separate signed rights book on lane 19.
//!     The MASP run alone does not settle the counterparties’ claims.

use dsig_field::keccak::digest50_to_words;
use dsig_solana_wire::ledger_run::Crossing;
use dreggference_wire::pool5::POOL5_QUAD_DEPTH;

use super::{Place, ProvenKey, ProvenLeg};
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::solana_squared::global_nullifiers::{GlobalArchive, GlobalSpend, MAX_DEPTH, START_DEPTH};
use crate::solana_squared::scoring_dealer::derive_drg_right_sub_asset;
use crate::solana_squared::shielded_amm::{ANCHORS, ShieldedKey, View};
use crate::solana_squared::shielded_note::{
    Hash, exit_binding, note_asset, pay_binding, pending_root, renew_binding, scope, words,
};
use crate::solana_squared::shielded_spend::{Proven, Spend, spend_circuit};
use crate::solana_squared::step::rights_proof::{self, OWNERS as MAX_RIGHTS_OWNERS, RightsTx};
use crate::solana_squared::step::{
    FUEL, LIMIT, Moves, Root, StepError, ZERO, chain, short,
    last_wire::{LastOpening, LastWireProof, hiding}, tx_of, wide,
};
use crate::solana_squared::{Asset, Digest, NATIVE};
use crate::verifier_machine::Descriptor;

/// Domain tag `"SSQMASP1"` matching `PanZk.Zkvm.SolanaSquared.MaspLeg.tagMaspLeg`.
pub const TAG_MASP_LEG: u64 = 0x5353514d41535031;
/// Legacy `Pool5Leg` domain tag (`"SSQP5LEG"`), verified disjoint.
pub const TAG_LEGACY_POOL5_LEG: u64 = 0x53535150354c4547;
pub const ABI: StateAbi = StateAbi { nargs: 4, nouts: 17 };

const POOL5_MAX_DEPTH: usize = 20;
const FRONTIER_ROWS: usize = POOL5_MAX_DEPTH + 1;
const FRONT: usize = 34;
const POST: usize = FRONT + 6 * FRONTIER_ROWS;
const ANCHOR: usize = POST + 6 * FRONTIER_ROWS;
const GAP: usize = ANCHOR + 2 * (ANCHORS + 1);
const RUN: usize = 10 + 8 * MAX_DEPTH;
const RIGHTS_AT: usize = GAP + 2 * RUN;
const RIGHTS_PAIRS_AT: usize = RIGHTS_AT + 6;
const RIGHTS_NAMES_AT: usize = RIGHTS_PAIRS_AT + 16;
const MAX_RIGHTS_NAMES: usize = 37;
const ARENA_CELLS: usize = RIGHTS_NAMES_AT + 2 * MAX_RIGHTS_NAMES;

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
    u64::from(next)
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

/// Account terms for a unified MASP (`asset == 0`, `solana-squared.vk.shielded-masp/v1`)
/// registered under `boundKey(shapes ++ [rights_proof::MARK], terms, 0)` on `ClosingBook`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MaspTerms {
    pub masp_key: Root,
    pub pool5_desc: Root,
    pub wide_desc: Root,
}

impl MaspTerms {
    pub fn from_digests(key: &ShieldedKey, pool5_desc: Root, wide_desc: Root) -> Result<Self, StepError> {
        if !key.is_masp() || key.on_l1() || key.floor == 0 || key.floor >= LIMIT {
            return Err(StepError::Refused);
        }
        Ok(Self {
            masp_key: short(&key.digest()),
            pool5_desc,
            wide_desc,
        })
    }

    pub fn new(key: &ShieldedKey, small: &Descriptor, wide: &Descriptor) -> Result<Self, StepError> {
        Self::from_digests(key, small.digest(), wide.digest())
    }

    /// A D12-only registration. A future wide pool has its own terms and key.
    pub fn small(key: &ShieldedKey, small: &Descriptor) -> Result<Self, StepError> {
        let disabled = [u64::from_le_bytes(*b"D12_ONLY"), 0, 0, 0];
        Self::from_digests(key, small.digest(), disabled)
    }

    pub fn commitment(&self) -> Root {
        chain(&[
            [TAG_MASP_LEG, NATIVE, START_DEPTH as u64, MAX_DEPTH as u64],
            self.masp_key,
            self.pool5_desc,
            self.wide_desc,
        ])
    }

    /// The direct key of the inner program. This proof exceeds the
    /// closing room. Node accounts use the marked wrapper key instead.
    pub fn proven_key(&self, leg_shape: Root) -> ProvenKey {
        ProvenKey {
            terms: self.commitment(),
            shapes: vec![leg_shape, rights_proof::MARK],
            asset: NATIVE,
        }
    }
}

/// Witness proving that a `RightPay` spend is atomically bound into a `RightsTx` ending with
/// `rights_proof::home()` and debiting the MASP account's `(home, kind)` cell by `-out`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RightsTxWitness {
    pub tx: Root,
    pub number: u64,
    /// `(owner_account, rights_digest)` pairs in exact `RightsTx` order (`1..=4`).
    pub owners: Vec<(Root, Root)>,
    /// Index of the MASP account in `owners`.
    pub masp_owner_idx: usize,
    /// Ordered account list of the `RightsTx`, ending in `rights_proof::home()`.
    pub names: Vec<Root>,
}

impl RightsTxWitness {
    /// Construct and validate a witness directly from a live [`RightsTx`].
    pub fn from_rights_tx(
        number: u64,
        owner_keys: &[Root],
        masp_account: Root,
        home: Root,
        kind: u64,
        out: u64,
        rtx: &RightsTx,
    ) -> Result<Self, StepError> {
        if out == 0 || out >= LIMIT || owner_keys.is_empty() || owner_keys.len() > MAX_RIGHTS_OWNERS {
            return Err(StepError::Refused);
        }
        let masp_owner_idx = owner_keys
            .iter()
            .position(|k| *k == masp_account)
            .ok_or(StepError::Refused)?;
        let owners: Vec<(Root, Root)> = owner_keys
            .iter()
            .map(|&k| (k, rights_proof::digest_of(rtx.rights(), &k)))
            .collect();
        let expected_masp_digest = chain(&[home, [kind, 0u64.wrapping_sub(out), 0, 0]]);
        if owners[masp_owner_idx].1 != expected_masp_digest {
            return Err(StepError::Refused);
        }
        let pairs: Vec<Root> = owners.iter().flat_map(|&(k, d)| [k, d]).collect();
        let recomputed_salt = chain(&[[26, number, 0, 0]].into_iter().chain(pairs).collect::<Vec<_>>());
        if recomputed_salt != rtx.salt() {
            return Err(StepError::Refused);
        }
        let names = rtx.names();
        if names.is_empty() || names.len() > MAX_RIGHTS_NAMES || names.last() != Some(&rights_proof::home()) {
            return Err(StepError::Refused);
        }
        let tx = rtx.digest();
        let recomputed_tx = tx_of(&recomputed_salt, &[], names.iter().copied());
        if recomputed_tx != tx {
            return Err(StepError::Refused);
        }
        Ok(Self { tx, number, owners, masp_owner_idx, names })
    }
}

/// The four MASP bound-leg operations supported by `PanZk.Zkvm.SolanaSquared.MaspLeg`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MaspSpendOp {
    /// Private transfer/merge of ANY asset in the unified MASP (`opKind = 0`).
    Renew { salt: Root },
    /// Native SOL exit to L1 (`opKind = 1`).
    Exit { recipient: Root, lamports: u64, fee: u64, salt: Root },
    /// Native SOL payment inside an arbitrary `Step` transaction (`opKind = 2`).
    SolPay { tx: Root, out: u64 },
    /// Arbitrary non-native `DRGRIGHT/v1` / multi-asset payment closed atomically via
    /// `ClosingBook` lane 18 (`boundProg`) + lane 19 (`rightsProg`) (`opKind = 3`).
    RightPay { home: Root, kind: u64, out: u64, rights: RightsTxWitness },
}

impl MaspSpendOp {
    pub fn kind(&self) -> u64 {
        match self {
            Self::Renew { .. } => 0,
            Self::Exit { .. } => 1,
            Self::SolPay { .. } => 2,
            Self::RightPay { .. } => 3,
        }
    }

    pub fn tx(&self, account: Root) -> Root {
        match self {
            Self::Renew { salt } => tx_of(salt, &[], std::iter::once(account)),
            Self::Exit { recipient, lamports, salt, .. } => {
                tx_of(salt, &[Crossing::value(*recipient, *lamports)], std::iter::once(account))
            }
            Self::SolPay { tx, .. } => *tx,
            Self::RightPay { rights, .. } => rights.tx,
        }
    }

    pub fn binding(&self, pool_scope: &Hash) -> Hash {
        match self {
            Self::Renew { .. } => renew_binding(pool_scope),
            Self::Exit { recipient, lamports, fee, .. } => exit_binding(pool_scope, recipient, *lamports, *fee),
            Self::SolPay { tx, out } => pay_binding(pool_scope, tx, *out),
            Self::RightPay { out, rights, .. } => pay_binding(pool_scope, &rights.tx, *out),
        }
    }

    /// `StepLeg` port moves (`Moves { lamports, asset: NATIVE, amount: 0 }`).
    /// For `RightPay`, value moves via the `RightsTx` cell `(home, kind, account)` checked on lane 19.
    pub fn moves(&self) -> Result<Moves, StepError> {
        match *self {
            Self::Renew { .. } => Ok(Moves { lamports: 0, asset: NATIVE, amount: 0 }),
            Self::Exit { lamports, fee, .. } => {
                let out = lamports.checked_add(fee).filter(|&n| n > 0 && n < LIMIT).ok_or(StepError::Refused)?;
                Ok(Moves { lamports: -(out as i64), asset: NATIVE, amount: 0 })
            }
            Self::SolPay { out, .. } => {
                if out == 0 || out >= LIMIT {
                    return Err(StepError::Refused);
                }
                Ok(Moves { lamports: -(out as i64), asset: NATIVE, amount: 0 })
            }
            Self::RightPay { out, .. } => {
                if out == 0 || out >= LIMIT {
                    return Err(StepError::Refused);
                }
                Ok(Moves { lamports: 0, asset: NATIVE, amount: 0 })
            }
        }
    }

    /// `(pub_asset, pub_out)` bound into the `Pool5Spend` hiding circuit.
    pub fn pub_asset_and_out(&self) -> Result<(Hash, u64), StepError> {
        match self {
            Self::Renew { .. } => Ok(([0; 32], 0)),
            Self::Exit { lamports, fee, .. } => {
                let out = lamports.checked_add(*fee).filter(|&n| n > 0 && n < LIMIT).ok_or(StepError::Refused)?;
                Ok(([0; 32], out))
            }
            Self::SolPay { out, .. } => {
                if *out == 0 || *out >= LIMIT {
                    return Err(StepError::Refused);
                }
                Ok((note_asset(NATIVE), *out))
            }
            Self::RightPay { home, kind, out, .. } => {
                if *out == 0 || *out >= LIMIT {
                    return Err(StepError::Refused);
                }
                let asset: Asset = derive_drg_right_sub_asset(&wide(home), *kind);
                Ok((note_asset(asset), *out))
            }
        }
    }
}

pub fn masp_leg_program_from_bytes(bytes: &[u8]) -> Result<SemVmProgram, StepError> {
    let p = SemVmProgram::from_lean_state_book_bytes(bytes).map_err(|_| StepError::Shape("masp_spend_leg book"))?;
    if p.state_abi() != Some(ABI) {
        return Err(StepError::Shape("masp_spend_leg ABI"));
    }
    Ok(p)
}

pub struct MaspLegCandidate {
    pub terms: MaspTerms,
    pub before: Root,
    pub after: View,
    pub place: Place,
    pub op: MaspSpendOp,
    pub moves: Moves,
    pub arena: Vec<u64>,
}

// The Rust View carries 12 rows and a u32 count, even with a separately
// named wide verifier. At equality the book needs row 12 and a u64 count.
fn room_for_three(next: u32) -> bool {
    next < (1u32 << (2 * POOL5_QUAD_DEPTH)) - 3
}

impl MaspLegCandidate {
    /// Prepare an execution arena for `PanZk.Zkvm.SolanaSquared.MaspLeg` using detached
    /// `GlobalSpend` witnesses (stateless validator compatible!).
    pub fn prepare(
        before: &View,
        key: &ShieldedKey,
        place: Place,
        op: MaspSpendOp,
        spend: &Spend,
        runs: &[GlobalSpend],
        small: &Descriptor,
        wide_desc: &Descriptor,
    ) -> Result<Self, StepError> {
        Self::with_terms(before, place, op, spend, runs, small, MaspTerms::new(key, small, wide_desc)?)
    }

    /// The installed pool5 shape covers D12. Keep the unavailable D20 name
    /// disjoint from it. The D12 capacity check is shared by both constructors.
    pub fn prepare_small(
        before: &View,
        key: &ShieldedKey,
        place: Place,
        op: MaspSpendOp,
        spend: &Spend,
        runs: &[GlobalSpend],
        small: &Descriptor,
    ) -> Result<Self, StepError> {
        let terms = MaspTerms::small(key, small)?;
        Self::with_terms(before, place, op, spend, runs, small, terms)
    }

    fn with_terms(
        before: &View, place: Place, op: MaspSpendOp, spend: &Spend, runs: &[GlobalSpend], small: &Descriptor, terms: MaspTerms,
    ) -> Result<Self, StepError> {
        if !room_for_three(before.notes.note_count()) {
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
        if op.tx(place.key) != place.tx
            || before.anchors.len() > ANCHORS
            || v.start_depth() != START_DEPTH
            || v.max_depth() != MAX_DEPTH
            || spend.nullifiers.contains(&[0; 32])
            || spend.nullifiers[0] == spend.nullifiers[1]
        {
            return Err(StepError::Refused);
        }
        let anchor_idx = before.anchors.iter().position(|a| a == &spend.anchor).ok_or(StepError::Refused)?;
        let moves = op.moves()?;
        let (pub_asset, pub_out) = op.pub_asset_and_out()?;
        let pool_scope = scope(&place.inst, &place.key);
        let binding = op.binding(&pool_scope);
        let Proven::Machine(proof) = &spend.proof else {
            return Err(StepError::Refused);
        };
        let pub_words = spend.words_of(&pool_scope, (&pub_asset, pub_out), &binding);
        let mut after = before.clone();
        after.spend(&spend.nullifiers, runs).map_err(|_| StepError::Refused)?;
        after.add(spend.made).map_err(|_| StepError::Refused)?;
        after.close();
        let streams = hiding::streams(spend_circuit(), &pub_words, &binding, proof)?;
        let mut arena = vec![0u64; 2 * ARENA_CELLS];
        put_dw(&mut arena, 0, place.tx);
        put_dw(&mut arena, 2, place.key);
        put_dw(&mut arena, 4, place.inst);
        arena[2 * 6] = place.nonce;
        arena[2 * 6 + 1] = place.slot;
        let (amt0, fee, recipient, salt) = match &op {
            MaspSpendOp::Renew { salt } => (0, 0, ZERO, *salt),
            MaspSpendOp::Exit { recipient, lamports, fee, salt } => (*lamports, *fee, *recipient, *salt),
            MaspSpendOp::SolPay { out, .. } => (*out, 0, ZERO, ZERO),
            MaspSpendOp::RightPay { out, .. } => (*out, 0, ZERO, ZERO),
        };
        arena[2 * 7] = op.kind();
        arena[2 * 7 + 1] = 0;
        arena[2 * 8] = amt0;
        arena[2 * 8 + 1] = fee;
        arena[2 * 9 + 1] = NATIVE; // sentinel = 0
        put_dw(&mut arena, 10, recipient);
        put_dw(&mut arena, 12, salt);
        put_dw(&mut arena, 14, terms.pool5_desc);
        put_dw(&mut arena, 30, terms.wide_desc);
        put_dw(&mut arena, 32, after.commitment());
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
        if let Some(root) = pending_root(&before.pending_leaves()) {
            put_digest(&mut arena, 24, &root);
        }
        put_dw(&mut arena, 28, terms.masp_key);
        for (i, a) in before.anchors.iter().chain(after.anchors.last()).enumerate() {
            put_dw(&mut arena, ANCHOR + 2 * i, words(a));
        }
        for (i, r) in runs.iter().enumerate() {
            put_run(&mut arena, GAP + i * RUN, r);
        }
        if let MaspSpendOp::RightPay { home, kind, rights, .. } = &op {
            if rights.owners.is_empty()
                || rights.owners.len() > MAX_RIGHTS_OWNERS
                || rights.masp_owner_idx >= rights.owners.len()
                || rights.names.is_empty()
                || rights.names.len() > MAX_RIGHTS_NAMES
            {
                return Err(StepError::Refused);
            }
            put_dw(&mut arena, RIGHTS_AT, *home);
            arena[2 * (RIGHTS_AT + 2)] = *kind;
            arena[2 * (RIGHTS_AT + 2) + 1] = rights.number;
            arena[2 * (RIGHTS_AT + 3)] = rights.owners.len() as u64;
            arena[2 * (RIGHTS_AT + 3) + 1] = rights.masp_owner_idx as u64;
            arena[2 * (RIGHTS_AT + 4)] = rights.names.len() as u64;
            for (j, &(owner_k, digest_k)) in rights.owners.iter().enumerate() {
                put_dw(&mut arena, RIGHTS_PAIRS_AT + 4 * j, owner_k);
                put_dw(&mut arena, RIGHTS_PAIRS_AT + 4 * j + 2, digest_k);
            }
            for (k, &name_k) in rights.names.iter().enumerate() {
                put_dw(&mut arena, RIGHTS_NAMES_AT + 2 * k, name_k);
            }
        }
        let child_base = small.append_main_block(&mut arena, &streams)?;
        arena[18] = child_base;
        Ok(Self { terms, before: before.commitment(), after, place, op, moves, arena })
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
            9,
            0,
            0,
            &self.terms.commitment(),
            FUEL,
            self.before,
            self.arena.clone(),
        )?;
        let s = &exec.statement;
        if s.outcome != SemOutcome::Ok || s.settled_root != self.after.commitment() || s.outs != self.expected_outs() {
            return Err(StepError::Refused);
        }
        Ok(exec)
    }

    pub fn room() -> SemTileCounts {
        SemTileCounts {
            activations: vec![
                1,
                18_432,
                256,
                1_024,
                4,
                7_168,
                136_192,
                512,
                4,
                1,
                4 * (MAX_DEPTH + 1),
                MAX_RIGHTS_NAMES,
            ],
            arena_words: 3 << 19,
            hash_ops: 3_584,
        }
    }

    /// One verification of the fixed D12 leg followed by the entry that publishes
    /// its state and 17 outputs. Four words precede the block. The post-root,
    /// output spine and return cell take another 40. No wire sizes this room.
    pub fn wrap_room() -> SemTileCounts {
        SemTileCounts {
            activations: vec![1, 37_406, 2_034, 2_357, 19, 18_068, 277_154, 837, 3, 1],
            arena_words: 4 + 3_036_980 + 40,
            hash_ops: 2,
        }
    }

    pub fn prove(&self, program: &'static SemVmProgram, seed: [u8; 32]) -> Result<LastWireProof, StepError> {
        let exec = self.execute(program)?;
        let room = Self::room();
        if !SemTileCounts::of(&exec).fits(&room) {
            return Err(StepError::Shape("masp_spend_leg exceeds its room"));
        }
        Ok(LastWireProof::of(program, exec, LastOpening::ROOM, &room, seed)?)
    }

    pub fn bound(
        &self,
        program: &'static SemVmProgram,
        shape: &Descriptor,
        seed: [u8; 32],
    ) -> Result<ProvenLeg, StepError> {
        Ok(ProvenLeg {
            key: self.terms.proven_key(shape.digest()),
            shape: shape.clone(),
            proof: self.prove(program, seed)?,
        })
    }
}

/// Stage two `GlobalSpend` insertion witnesses from a detached archive for a MASP spend.
pub fn stage_masp(archive: &GlobalArchive, spend: &Spend) -> Result<(GlobalArchive, [GlobalSpend; 2]), StepError> {
    let mut next = archive.clone();
    let a = next.insert(&spend.nullifiers[0]).map_err(|_| StepError::Refused)?;
    let b = next.insert(&spend.nullifiers[1]).map_err(|_| StepError::Refused)?;
    Ok((next, [a, b]))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solana_squared::step::{Auth, Batch, Keys, Ledger, OwingPort, StepLeg, StepRightsBook, account, short};

    #[test]
    fn masp_terms_and_marked_bound_key_disjoint_from_legacy_pool5() {
        let masp_key = ShieldedKey::masp([0; 50], [0, 0], 1, 16, None);
        let legacy_key = ShieldedKey { asset: 7, ..masp_key };
        let d_small: Root = [1, 1, 2, 3];
        let d_wide: Root = [2, 1, 2, 3];

        // Legacy non-MASP key MUST be refused by MaspTerms::from_digests!
        assert!(MaspTerms::from_digests(&legacy_key, d_small, d_wide).is_err());

        let terms = MaspTerms::from_digests(&masp_key, d_small, d_wide).unwrap();
        let shape = [0xAA, 0xBB, 0xCC, 0xDD];
        let pk = terms.proven_key(shape);
        assert_eq!(pk.asset, NATIVE);
        assert_eq!(pk.shapes, vec![shape, rights_proof::MARK]);

        // Cryptographically disjoint from legacy single-token ProvenKey (`asset = 7`)!
        let legacy_terms = chain(&[
            [TAG_LEGACY_POOL5_LEG, 7, START_DEPTH as u64, MAX_DEPTH as u64],
            short(&legacy_key.digest()),
            d_small,
            d_wide,
        ]);
        assert_ne!(terms.commitment(), legacy_terms);
        let legacy_pk = ProvenKey { terms: legacy_terms, shapes: vec![shape], asset: 7 };
        assert_ne!(pk.bound_vk(), legacy_pk.bound_vk());
    }

    #[test]
    fn masp_right_pay_matches_rights_tx_and_drgright_across_three_distinct_assets() {
        let masp_key = ShieldedKey::masp([0; 50], [0, 0], 1, 16, None);
        let terms = MaspTerms::from_digests(&masp_key, [1, 1, 2, 3], [2, 1, 2, 3]).unwrap();
        let masp_pk = terms.proven_key([0x55, 0x66, 0x77, 0x88]);
        let masp_vk = masp_pk.bound_vk();
        let masp_addr: Root = [1, 0x10, 0x20, 0x30];
        let bob_keys = Keys::sizing();
        let bob_addr: Root = [2, 0x40, 0x50, 0x60];

        // Three distinct multi-asset homes/kinds on ONE single MASP account!
        let assets = [
            ([0xA1, 0, 0, 1], 1u64, 500u64),
            ([0xB2, 0, 0, 2], 7u64, 1_250u64),
            ([0xC3, 0, 0, 3], 42u64, 9_999u64),
        ];

        for (i, &(home, kind, out)) in assets.iter().enumerate() {
            let rights = StepRightsBook::transfer(home, kind, masp_addr, bob_addr, out).unwrap();
            let masp_leg = StepLeg { key: masp_addr, commitment: ZERO, moves: Moves::default(), auth: Auth::Claimed };
            let bob_leg = StepLeg { key: bob_addr, commitment: ZERO, moves: Moves::default(), auth: Auth::Claimed };
            let rtx = RightsTx::new(i as u64 + 10, vec![masp_leg], vec![bob_leg], rights, 0).unwrap();

            let witness = RightsTxWitness::from_rights_tx(
                i as u64 + 10,
                &[masp_addr, bob_addr],
                masp_addr,
                home,
                kind,
                out,
                &rtx,
            )
            .unwrap();
            assert_eq!(witness.tx, rtx.digest());
            // The first block is folded into ZERO before the ordered accounts.
            let mut blocks = vec![crate::solana_squared::step::h(rtx.salt(), ZERO)];
            blocks.extend_from_slice(&witness.names);
            assert_eq!(witness.tx, chain(&blocks));
            let unwrapped = witness.names.iter().copied().fold(blocks[0], crate::solana_squared::step::h);
            assert_ne!(witness.tx, unwrapped);
            assert!(RightsTxWitness::from_rights_tx(
                rtx.number(), &[bob_addr, masp_addr], masp_addr, home, kind, out, &rtx
            ).is_err());
            assert_eq!(witness.masp_owner_idx, 0);
            assert_eq!(witness.names.last(), Some(&rights_proof::home()));

            // Negative controls: wrong debit amount, wrong kind, or wrong home MUST be refused!
            assert!(
                RightsTxWitness::from_rights_tx(i as u64 + 10, &[masp_addr, bob_addr], masp_addr, home, kind, out + 1, &rtx)
                    .is_err()
            );
            assert!(
                RightsTxWitness::from_rights_tx(i as u64 + 10, &[masp_addr, bob_addr], masp_addr, home, kind + 1, out, &rtx)
                    .is_err()
            );
            assert!(
                RightsTxWitness::from_rights_tx(i as u64 + 10, &[masp_addr, bob_addr], masp_addr, [0xFF; 4], kind, out, &rtx)
                    .is_err()
            );

            let op = MaspSpendOp::RightPay { home, kind, out, rights: witness };
            assert_eq!(op.kind(), 3);
            assert_eq!(op.moves().unwrap(), Moves { lamports: 0, asset: NATIVE, amount: 0 });
            let (pub_asset, pub_out) = op.pub_asset_and_out().unwrap();
            assert_eq!(pub_out, out);
            let expected_asset = derive_drg_right_sub_asset(&wide(&home), kind);
            assert_eq!(pub_asset, note_asset(expected_asset));
            assert_ne!(expected_asset >> 63, 0, "DRGRIGHT/v1 asset must set bit 63");

            // Confirm the real `RightsTx::append` executes on a `Step` batch with our `masp_vk`!
            let cell_masp = OwingPort { home, kind, owner: masp_addr };
            let cell_bob = OwingPort { home, kind, owner: bob_addr };
            let mut ledger = Ledger::genesis(
                vec![
                    (masp_addr, account(&masp_vk, &ZERO)),
                    (bob_addr, account(&bob_keys.vk(), &ZERO)),
                    (cell_masp.key(), account(&cell_masp.vk(), &[out * 2, masp_addr[1], masp_addr[2], masp_addr[3]])),
                    (cell_bob.key(), account(&cell_bob.vk(), &[0, bob_addr[1], bob_addr[2], bob_addr[3]])),
                ],
                &[],
            )
            .unwrap();
            let mut batch = Batch::new([9, 9, 9, 9], &ledger);
            rtx.append(&mut batch).expect("RightsTx appends cleanly with MASP marked bound_vk");
            assert_eq!(batch.claims.len(), rtx.names().len());
            ledger = batch.ledger;
            assert_eq!(short(&ledger.get(&cell_masp.key()).unwrap().as_vk().unwrap().commitment)[0], out);
            assert_eq!(short(&ledger.get(&cell_bob.key()).unwrap().as_vk().unwrap().commitment)[0], out);
        }
    }

    #[test]
    fn d12_three_outputs_stay_below_the_wide_frontier() {
        assert!(room_for_three((1 << 24) - 4));
        assert!(!room_for_three((1 << 24) - 3));
        assert!(!room_for_three(u32::MAX));
    }

    // Keep the note proof, the ledger claim and both emitted programs on one transaction.
    // This exercises the inner books. Submission and wrapping are separate checks.
    #[test]
    fn masp_right_pay_runs_both_books_and_binds_the_spend() {
        use dreggference_wire::pool5::{DrgPool5Note, Pool5InputWitness, Pool5SpendWitness, SparsePool5Tree};
        use dreggference_wire::pool5_banked::{BankedCircuit, bank_map};
        use crate::solana_squared::{
            shielded_amm::{Opening, Shielded},
            shielded_note::{Owned, Spending, owner_of},
            step::{closing::descriptor, rights_proof::{Signed, said}},
        };
        let dir = std::env::var_os("SSQ_VERIFIER_DIR").map(std::path::PathBuf::from).unwrap_or_else(||
            concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm/artifacts/sem_vm/verifier").into());
        let program = masp_leg_program_from_bytes(&std::fs::read(dir.parent().unwrap().join("masp_leg.semstate")).unwrap()).unwrap();
        let small = descriptor(&dir, "pool5").unwrap();
        let key = ShieldedKey::masp([0; 50], [0, 0], 1, 16, None);
        let pk = MaspTerms::small(&key, &small).unwrap().proven_key(descriptor(&dir, "masp_leg").unwrap().digest());
        let (inst, acct, bob, home) = ([9; 4], [1, 16, 32, 48], [2, 64, 80, 96], [161, 0, 0, 1]);
        let (kind, out) = (7, 650);
        let tx = |post| {
            let leg = |key, commitment| StepLeg { key, commitment, moves: Moves::default(), auth: Auth::Claimed };
            let rights = StepRightsBook::transfer(home, kind, acct, bob, out).unwrap();
            RightsTx::new(10, vec![leg(acct, post)], vec![leg(bob, ZERO)], rights, 0).unwrap()
        };
        let draft = tx(ZERO);
        let rights = RightsTxWitness::from_rights_tx(10, &[acct, bob], acct, home, kind, out, &draft).unwrap();
        let op = MaspSpendOp::RightPay { home, kind, out, rights };
        let asset = note_asset(derive_drg_right_sub_asset(&wide(&home), kind));
        let (sk, guard) = ([1; 32], [2; 32]);
        let note = |amount, salt| DrgPool5Note::standard(asset, amount, owner_of(&sk, &guard), [salt; 24]);
        let own = |note| Owned { key: sk, guard, note };
        let (a, b) = (own(note(600, 1)), own(note(400, 2)));
        let other = DrgPool5Note::standard(note_asset(8), 900, owner_of(&sk, &guard), [6; 24]);
        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        let (i, _) = tree.insert(a.note.commitment()).unwrap();
        tree.insert(other.commitment()).unwrap();
        let (j, _) = tree.insert(b.note.commitment()).unwrap();
        let pool = Shielded::new(key, inst, acct, 0).shield(vec![a.note, other, b.note], 0,
            Opening { exits: vec![], keys: vec![acct] }, 1).unwrap().after;
        let scope = pool.scope();
        let binding = op.binding(&scope);
        let made = [note(250, 3), note(80, 4), note(20, 5)];
        let total = |notes: &[DrgPool5Note], id| -> i64 {
            notes.iter().filter(|n| n.asset_id == id).map(|n| n.amount as i64).sum()
        };
        let delta = |id| total(&made, id) - total(&[a.note, b.note], id);
        assert_eq!(delta(asset), -650);
        assert_eq!(delta(note_asset(NATIVE)), 0);
        assert_eq!(delta(other.asset_id), 0);
        let spending = Spending::new(scope, binding, &a, i, &tree, made, out).unwrap().with_second(&b, j, &tree).unwrap();
        let spend = spending.prove_machine([31; 32]).unwrap();
        let (_, runs) = stage_masp(&GlobalArchive::new(), &spend).unwrap();
        let mut after = pool.view().clone();
        after.spend(&spend.nullifiers, &runs).unwrap();
        after.add(spend.made).unwrap();
        after.close();
        let t = tx(after.commitment());
        assert_eq!(draft.digest(), t.digest());
        let keys = Keys::new([3; 32]);
        let cell = |owner: Root, n| {
            let c = OwingPort { home, kind, owner };
            (c.key(), account(&c.vk(), &[n, owner[1], owner[2], owner[3]]))
        };
        let start = Ledger::genesis(vec![(acct, account(&pk.bound_vk(), &pool.commitment())),
            (bob, account(&keys.vk(), &ZERO)), cell(acct, 1000), cell(bob, 0)], &[]).unwrap();
        let mut batch = Batch::new(inst, &start);
        t.append(&mut batch).unwrap();
        for (owner, expected) in [(acct, 350), (bob, 650)] {
            let id = OwingPort { home, kind, owner }.key();
            assert_eq!(short(&batch.ledger.get(&id).unwrap().as_vk().unwrap().commitment)[0], expected);
        }
        let claims = batch.claims();
        let place = Place::of(&inst, &claims[0]).unwrap();
        let signed = Signed { by: keys.sign(0, &said(&inst, &claims[1], 99).unwrap()).unwrap(), until: 99 };
        let checked = rights_proof::run(&inst, &ZERO, &t, claims, &[&pk], &[signed]).unwrap();
        assert_eq!(checked.statement.outs, [&[0][..], &place.tx].concat());
        let c = MaspLegCandidate::prepare_small(pool.view(), &key, place, op, &spend, &runs, &small).unwrap();
        let exec = c.execute(&program).unwrap();
        assert_eq!(exec.statement.outs, [&[3, 0, 0][..], &place.outs()].concat());
        assert_eq!(exec.statement.settled_root, after.commitment());
        assert_eq!(exec.activation_counts[9], 1);
        assert!(exec.activation_counts[10] > 0);
        assert_eq!(exec.activation_counts[11], t.names().len());

        // A satisfying trace for precisely the child's public words, including both
        // real inputs. Check it against the emitted slab independently of the prover.
        let input = |o: Owned, at| Pool5InputWitness {
            note: o.note, is_dummy: false, leaf_idx: at as u64, sk_spend: o.key,
            guardian_policy_root: o.guard, path: tree.opening(at).unwrap().0,
        };
        let (public, flat) = Pool5SpendWitness {
            depth: POOL5_QUAD_DEPTH, pool_root: spending.root, pool_scope: scope,
            tx_asset_id: asset, in_notes: [input(a, i), input(b, j)], out_notes: made, pub_out: out, binding,
        }.build_statement_and_trace().unwrap();
        let mut trace = bank_map(BankedCircuit::Spend, POOL5_QUAD_DEPTH).unwrap().bank(&flat).unwrap();
        let base = 2 * c.arena[18] as usize;
        let start = base + 2 * c.arena[base + 9] as usize + 4;
        let public_words = &exec.arena_words[start..start + 37];
        assert_eq!(public_words, public.public_words());
        assert_eq!(&exec.arena_words[start + 37..start + 41], &words(&binding));
        spend_circuit().check_witness(public_words, &trace).unwrap();
        for i in [28, 32] {
            let mut wrong = public_words.to_vec();
            wrong[i] ^= 1;
            // Keep the witness framing consistent. The circuit itself must refuse.
            let at = spend_circuit().pub_io_words()[i];
            trace[at] = wrong[i];
            assert!(matches!(spend_circuit().check_witness(&wrong, &trace),
                Err(dsig_slab::slab_circuit::SlabCircuitError::Unsatisfied { .. })));
            trace[at] = public_words[i];
        }
        // Mutate the arena after preparation. Require an actual guest trap, so
        // a disagreement with the Rust expected outputs cannot pass the test.
        for i in [16, 19, 2 * (RIGHTS_AT + 2), 2 * RIGHTS_NAMES_AT, start + 28, start + 32] {
            let mut arena = c.arena.clone();
            arena[i] ^= 1;
            let bad = program.execute_with_args(9, 0, 0, &c.terms.commitment(), FUEL, c.before, arena).unwrap();
            assert_eq!(bad.statement.outcome, SemOutcome::Trap, "arena word {i}");
        }
    }
}
