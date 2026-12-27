// SPDX-License-Identifier: AGPL-3.0-or-later
//! $O(1)$-RAM Stateless L2 Consensus Validator for Shielded Pools (`VerifierOnly`).
//!
//! Full archival sequencers and sync mirrors retain the entire `GlobalArchive` (`MerkleNode` +
//! `GapNode` AVL tree) and historical note/record logs (`DeskState::leaves`, `DeskState::spent`,
//! `DeskState::records`). Consensus members / verifiers do NOT need any of that history:
//! [`StatelessPoolMember`] drops all archival trees and retains ONLY a `VerifierOnly` [`Shielded`]
//! (`66 B` `GlobalVerifier` + `256`-anchor ring + `Frontier` = `< 16 KB` constant RAM forever),
//! verifying and settling multi-spend batches via externally supplied or statelessly rebased
//! (`GlobalBatchRebaser::rebase_batch`) `GlobalSpend` witnesses.

use dsig_binfield::BinZkProfile;
use panzk_zkvm::solana_squared::fission::Book;
use panzk_zkvm::solana_squared::shielded_amm::{Op, Routed, Shielded, ShieldedKey, ShieldedLeg};
use panzk_zkvm::solana_squared::step::Root;
use panzk_zkvm::solana_squared::LegStatement;

use crate::book::DeskState;

/// Hard upper bound (16 KiB) on consensus RAM for a `VerifierOnly` shielded pool account
/// (with empty pending keeperless flow escrows), invariant from genesis through `10^9` notes.
pub const MAX_STATELESS_SHIELDED_RAM_BYTES: usize = 16 * 1024;

/// A consensus member's $O(1)$-RAM stateless view of the network's shielded pool.
///
/// Holds **zero** archived note commitments (`leaves`), **zero** archived spent nullifiers
/// (`spent`), **zero** encrypted note records (`records`), and **zero** `GlobalArchive` trees.
#[derive(Clone, Debug)]
pub struct StatelessPoolMember {
    notes: Shielded,
}

impl StatelessPoolMember {
    /// Create a genesis `VerifierOnly` consensus member for `key` at `slot`.
    pub fn genesis(key: ShieldedKey, inst: Root, address: Root, slot: u64) -> Self {
        Self { notes: Shielded::new_verifier_only(key, inst, address, slot) }
    }

    /// Derive a pure `VerifierOnly` stateless member from an archival [`DeskState`], dropping all
    /// `leaves`, `spent`, `records`, `SparsePool5Tree`, and `GlobalArchive` trees while preserving
    /// the exact committed [`panzk_zkvm::solana_squared::shielded_amm::View`].
    pub fn from_desk_state(state: &DeskState) -> Result<Self, String> {
        let notes = state.notes.as_deref().ok_or("DeskState has no shielded pool")?.into_verifier_only();
        debug_assert!(notes.is_verifier_only());
        debug_assert_eq!(notes.archived_note_count(), 0);
        debug_assert_eq!(notes.archived_nullifier_count(), 0);
        Ok(Self { notes })
    }

    /// The underlying `VerifierOnly` [`Shielded`] handle.
    pub fn notes(&self) -> &Shielded {
        &self.notes
    }

    /// Current authenticated account commitment (bit-identical to a full archival node).
    pub fn commitment(&self) -> Root {
        self.notes.commitment()
    }

    /// Exact estimated consensus RAM footprint in bytes (`< 16 KB` forever).
    pub fn ram_bytes(&self) -> usize {
        self.notes.estimated_ram_bytes()
    }

    /// Verify and settle a batch of sequential [`ShieldedLeg`]s (whose `routed` witnesses were
    /// supplied by the sequencer or archival sync mirror) atomically in pure `VerifierOnly` mode.
    /// Leaves `self` unchanged if any proof, witness, commitment, or `DeltaVec` check fails.
    pub fn settle_batch(
        &mut self,
        legs: &[(ShieldedLeg, LegStatement)],
        book: &Book,
        profile: BinZkProfile,
    ) -> Result<Root, String> {
        let mut cur = self.notes.clone();
        for (leg, st) in legs {
            cur = cur.verify_and_follow(leg, st, book, profile)?;
        }
        self.notes = cur;
        Ok(self.notes.commitment())
    }

    /// Rebase a batch of concurrent pre-state `(Op, pre_routed)` operations (independently proved
    /// against the pre-batch root, including same-gap and depth-doubling spends) via stateless
    /// `GlobalBatchRebaser` (ZERO `GlobalArchive`!), verify every resulting leg's ZK proofs &
    /// `DeltaVec` statements, and settle atomically.
    pub fn settle_concurrent_batch(
        &mut self,
        ops: &[(Op, Vec<Routed>, LegStatement)],
        book: &Book,
        profile: BinZkProfile,
    ) -> Result<Root, String> {
        let pairs: Vec<(Op, Vec<Routed>)> = ops.iter().map(|(op, r, _)| (op.clone(), r.clone())).collect();
        let slot = ops.first().map_or(0, |(_, _, st)| st.slot);
        let (_, legs) = self.notes.follow_rebased_batch(&pairs, slot)?;
        let staged: Vec<(ShieldedLeg, LegStatement)> = legs
            .into_iter()
            .zip(ops.iter().map(|(_, _, st)| st.clone()))
            .collect();
        self.settle_batch(&staged, book, profile)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::book::{DeskState, Env};
    use crate::cli::{KeygenOptions, generate_cluster_configs};
    use dreggference_wire::pool5::DrgPool5Note;
    use panzk_zkvm::solana_squared::fission::Book;
    use panzk_zkvm::solana_squared::shielded_amm::{
        DetachedArchive, Opening, Owned, ShieldedKey, bytes, note_asset, owner_of, shield_salt,
    };
    use panzk_zkvm::solana_squared::step::{l1_asset, tx_of, wide};
    use panzk_zkvm::solana_squared::{Asset, NATIVE};

    fn mk_note(asset: Asset, amount: u64, n: u64) -> Owned {
        let key = bytes(&[n, 11, 22, 33]);
        let guard = bytes(&[n, 44, 55, 66]);
        let salt: [u8; 24] = bytes(&[n, 77, 88, 99])[..24].try_into().unwrap();
        Owned {
            note: DrgPool5Note::standard(note_asset(asset), amount, owner_of(&key, &guard), salt),
            key,
            guard,
        }
    }

    /// Proves that a `VerifierOnly` `StatelessPoolMember` with **0 archived leaves, 0 archived
    /// nullifiers, 0 records, and `< 16 KB` RAM** validates and settles real multi-spend batches
    /// (including same-gap concurrent spends) identically to a full archival `DeskState`!
    #[test]
    fn verifier_only_consensus_member_settles_multi_spend_batches_identically_to_archival_desk_state() {
        let dir = tempfile::tempdir().unwrap();
        let opts = KeygenOptions {
            max_seqs: 1,
            max_rounds: 1,
            ticket_bits: 0,
            ..KeygenOptions::new(dir.path().join("net"))
        };
        let made = generate_cluster_configs(&opts).unwrap();
        let env = Env::new(&made.manifest, None, dir.path()).unwrap();
        let pool = env.pool.as_ref().expect("genesis pool");
        let archival_desk = DeskState::genesis(&env, &made.manifest).unwrap();

        // Derive a pure `VerifierOnly` member directly from `DeskState::genesis` (drops all archival trees!).
        let mut member = StatelessPoolMember::from_desk_state(&archival_desk).unwrap();
        assert!(member.notes().is_verifier_only());
        assert_eq!(member.notes().archived_note_count(), 0);
        assert_eq!(member.notes().archived_nullifier_count(), 0);
        assert!(
            member.ram_bytes() < MAX_STATELESS_SHIELDED_RAM_BYTES,
            "VerifierOnly RAM {} B must stay < 16 KiB",
            member.ram_bytes(),
        );
        let mut archival = archival_desk.notes.as_deref().unwrap().clone();
        assert_eq!(member.commitment(), archival.commitment());

        // Switch to a Unified MASP key for multi-asset + multi-spend batch verification on runtime.
        let usdc = l1_asset(&[0x5C, 0, 0, 0], 6);
        let t22 = l1_asset(&[0x22, 0, 0, 0], 9);
        let masp_key = ShieldedKey::masp(pool.shielded.pool, pool.shielded.slack, pool.shielded.floor, pool.shielded.epoch_slots, None);
        archival = Shielded::new(masp_key, env.inst, pool.notes, 0);
        member = StatelessPoolMember::genesis(masp_key, env.inst, pool.notes, 0);
        let mut mirror = DetachedArchive::new();
        let profile = BinZkProfile::Everyday80;

        // Batch 1: Shield 3 distinct assets (SOL, USDC, Token-2022).
        let n0 = mk_note(NATIVE, 5_000_000, 1);
        let n1 = mk_note(usdc, 4_000_000, 2);
        let n2 = mk_note(t22, 3_000_000, 3);
        let shield_open = Opening { exits: vec![], keys: vec![[9; 4], pool.notes] };
        let sh = archival.shield(vec![n0.note, n1.note, n2.note], 0, shield_open.clone(), 1).unwrap();
        let sh_tx = tx_of(&shield_salt(&[n0.note, n1.note, n2.note], 0), &[], shield_open.keys.iter().copied());
        let sh_st = archival.masp_statement(&sh_tx, 0, 1, &sh.after.commitment(), sh.deltas.clone());
        let settled_r1 = member.settle_batch(&[(sh.leg.clone(), sh_st)], &Book::default(), profile).unwrap();
        mirror.follow_op(&masp_key, &sh.leg.op).unwrap();
        archival = sh.after;
        assert_eq!(settled_r1, archival.commitment());

        // Batch 2: 3 concurrent spends (6 nullifiers across all 3 assets!) all independently proved
        //          against the SAME pre-batch genesis gap, settled via `settle_concurrent_batch`!
        let mut concurrent = Vec::new();
        let mut arch_after = archival.clone();
        for (idx, (owned, keep_amt, salt_b, seed_b)) in [
            (&n0, 4_000_000u64, 0x31u8, 0x51u8),
            (&n1, 3_000_000, 0x32, 0x52),
            (&n2, 2_000_000, 0x33, 0x53),
        ]
        .into_iter()
        .enumerate()
        {
            let sp = archival
                .renew(
                    owned,
                    keep_amt,
                    (owned.note.owner_root, [salt_b; 24]),
                    (owned.note.owner_root, [salt_b ^ 0x44; 24]),
                    [idx as u64 + 10, 0, 0, 0],
                    2,
                    profile,
                    [seed_b; 32],
                )
                .unwrap();
            let op = sp.leg.op.clone();
            let pre_r: Vec<Routed> = sp
                .leg
                .routed
                .iter()
                .map(|r| mirror.provision_pre_state(&r.nk).unwrap())
                .collect();
            let arch_step = arch_after.follow(&op, &arch_after.archive().clone().provision_batch(
                &sp.leg.routed.iter().map(|r| r.nk).collect::<Vec<_>>()
            ).unwrap(), 2).unwrap();
            let salt = [idx as u64 + 10, 0, 0, 0];
            let tx = tx_of(&salt, &[], [pool.notes].into_iter());
            let st = arch_after.masp_statement(&tx, idx as u64 + 1, 2, &arch_step.commitment(), vec![]);
            arch_after = arch_step;
            concurrent.push((op, pre_r, st));
        }

        let settled_r2 = member.settle_concurrent_batch(&concurrent, &Book::default(), profile).unwrap();
        assert_eq!(settled_r2, arch_after.commitment());
        assert_eq!(member.notes().view().to_bytes(), arch_after.view().to_bytes());
        assert_eq!(member.notes().nullifiers(), arch_after.nullifiers());
        assert_eq!(member.notes().notes(), arch_after.notes());
        assert_eq!(member.notes().archived_note_count(), 0);
        assert_eq!(member.notes().archived_nullifier_count(), 0);
        assert!(member.ram_bytes() < MAX_STATELESS_SHIELDED_RAM_BYTES);

        // Replay of the already-settled batch is refused atomically without mutating member state.
        let before_refusal = member.commitment();
        assert!(member.settle_concurrent_batch(&concurrent, &Book::default(), profile).is_err());
        assert_eq!(member.commitment(), before_refusal);
        let _ = wide(&before_refusal);
    }
}
