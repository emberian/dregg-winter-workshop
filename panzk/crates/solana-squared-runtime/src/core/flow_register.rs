// SPDX-License-Identifier: AGPL-3.0-or-later
//! An isolated projection from ordinary Step account openings. The last
//! old header is inside the candidate, so it cannot also write its hash.
//! Compare signed stages before that header, through the cut, and after
//! one further header reserved for anchoring. No new orders in that gap.
//!
//! The caller must already authenticate the owner-to-Step key map, the
//! exact policy, reshare and executed candidate, and the final header
//! sequence. These comparisons establish none of those facts. In
//! particular, no local receipt constructs Authorized or Finalized.

use std::collections::BTreeSet;

use dsig_solana_wire::{bridge_vault::Header, claim_run::dg, keccak::HostKeccak256};
use panzk_zkvm::solana_squared::{
    Account, NATIVE, blind_seq::Weights,
    step::{Root, account, chain, home_of, settle::Opening, wide},
};

type Hash = [u8; 32];

/// Independent one-time keys for one parent generation and instance.
/// The installation fixes this mapping before choosing any successor.
#[derive(Clone)]
pub(super) struct Installation {
    pub step: Root,
    pub vault: Hash,
    pub parent: Hash,
    pub generation: u64,
    pub owners: Vec<(Hash, Root)>,
    pub weights: Weights,
}

#[derive(Clone, Copy)]
pub(super) struct Proposal {
    /// Pre-cut policy, successor and checked ceremony commitment.
    pub staged: Hash,
    pub cut: u64,
    pub end: u64,
}

pub(super) struct Vote {
    pub index: u32,
    /// Ledger openings before the last old header, at its post-state,
    /// and at the post-state of the immediately following header.
    pub paths: [Vec<u8>; 3],
}

impl Installation {
    pub(super) fn scope(&self) -> Option<Root> {
        let n = self.owners.len();
        let w = &self.weights;
        if n == 0 || w.of.len() != n || w.of.contains(&0)
            || w.of.iter().try_fold(0u64, |a, b| a.checked_add(*b))? > w.total
            || self.owners.iter().map(|p| p.0).collect::<BTreeSet<_>>().len() != n
            || self.owners.iter().map(|p| p.1).collect::<BTreeSet<_>>().len() != n
        {
            return None;
        }
        let mut words = vec![
            [u64::from_le_bytes(*b"FLOWREG1"), self.generation, n as u64, w.total],
            self.step, dg(&self.vault), dg(&self.parent),
        ];
        for ((owner, vk), stake) in self.owners.iter().zip(&w.of) {
            words.extend([dg(owner), *vk, [*stake, 0, 0, 0]]);
        }
        Some(chain(&words))
    }

    /// Return only the earliest usable sequence. The caller still has to
    /// establish finality, an idle handover header and an unspent parent.
    pub(super) fn first_after(
        &self, proposal: Proposal, candidate: Hash, old: &Header, anchor: &Header, votes: &[Vote],
    ) -> Option<u64> {
        let first = proposal.cut.checked_add(1)?;
        if first >= proposal.end || old.seq.checked_add(1)? != proposal.cut || anchor.seq != proposal.cut
            || old.instance != self.vault || anchor.instance != self.vault || old.epoch != anchor.epoch
            || old.post_state != anchor.prev_state || old.leaves(&HostKeccak256) != anchor.trail
            || old.tip.block(anchor.tip.slot)? != anchor.tip
            || anchor.inbox != old.inbox || anchor.inbox_chain != old.inbox_chain
            || votes.len() > self.owners.len()
        {
            return None;
        }
        let scope = self.scope()?;
        let staged = proposal.stage(scope);
        let confirmed = chain(&[staged, dg(&candidate)]);
        let mut counted = BTreeSet::new();
        for v in votes {
            if !counted.insert(v.index) { return None; }
            let (_, vk) = self.owners.get(v.index as usize)?;
            let id = home_of(vk, None, &scope, u64::from(v.index));
            for (path, (root, nonce, value)) in v.paths.iter().zip([
                (old.prev_state, 1, staged), (anchor.prev_state, 1, staged), (anchor.post_state, 2, confirmed),
            ]) {
                let Account::Vk(mut row) = account(vk, &value) else { unreachable!() };
                row.nonce = nonce;
                row.port = vec![(NATIVE, 0)];
                let proof = Opening::from_bytes(path)?;
                if proof.to_bytes() != *path || wide(&proof.root(&id, &Account::Vk(row))?) != root {
                    return None;
                }
            }
        }
        self.weights.reached(&counted).then_some(first)
    }
}

impl Proposal {
    pub(super) fn stage(self, scope: Root) -> Root {
        chain(&[scope, [u64::from_le_bytes(*b"FLOWPRE1"), self.cut, self.end, 0], dg(&self.staged)])
    }
}

#[test]
fn stage_then_anchor_after_the_executed_cut() {
    use dsig_solana_wire::samasika::Tip;
    use panzk_zkvm::solana_squared::{
        batch::{Place, publish},
        step::{Auth, Batch, Keys, Ledger, Moves, StepLeg, Transaction, settle::header_of, tx_of},
    };
    let signers = [0x31, 0x32, 0x33, 0x34].map(|s| Keys::new([s; 32]));
    let installed = Installation {
        step: [17; 4], vault: [18; 32], parent: [19; 32], generation: 4,
        owners: signers.iter().enumerate().map(|(i, k)| ([20 + i as u8; 32], k.vk())).collect(),
        weights: Weights { total: 9, of: vec![4, 2, 2, 1], before: vec![] },
    };
    let scope = installed.scope().unwrap();
    let proposal = Proposal { staged: [0x77; 32], cut: 3, end: 6 };
    let staged = proposal.stage(scope);
    let mut at = Place {
        instance: installed.vault, seq: 0, epoch: 0, trail: [0; 32], inbox_chain: [0; 32], tip: Tip::GENESIS,
    };
    let mut apply = |before: &Ledger, b: &Batch| {
        assert!(b.claims().is_empty());
        let st = b.run().unwrap().statement;
        assert_eq!((st.pre_root, st.settled_root), (before.root(), b.ledger().root()));
        let data = b.published();
        let mut replay = before.clone();
        replay.replay(&data).unwrap();
        assert_eq!(replay.root(), st.settled_root);
        at.tip = at.tip.block(at.seq + 1).unwrap();
        let h = header_of(&at, 0, &before.commitment(), &replay.commitment(), &[], &[], publish(&data).unwrap().0).unwrap();
        at.seq += 1;
        at.trail = h.leaves(&HostKeccak256);
        (replay, h)
    };
    // No policy account in genesis. Create neutral addresses by Step,
    // with no successor choice in the addresses.
    let start = Ledger::genesis(vec![], &[]).unwrap();
    let mut create = Batch::new(installed.step, &start);
    create.tick();
    let mut ids = vec![];
    for (i, k) in signers.iter().enumerate() {
        create.register(k.vk()).unwrap();
        ids.push(create.create(k.vk(), None, scope, i as u64).unwrap());
    }
    let (neutral, _) = apply(&start, &create);
    let cast = |pre: &Ledger, nonce: u64, value: Root| {
        let mut b = Batch::new(installed.step, pre);
        b.tick();
        for i in [0, 1, 3] {
            let key = ids[i];
            let moves = Moves::lamports(0);
            let tx = tx_of(&value, &[], std::iter::once(key));
            let msg = b.leg_digest(&tx, &key, &value, &moves).unwrap();
            let auth = Auth::Signed(signers[i].sign(nonce, &msg).unwrap());
            b.transaction(&Transaction {
                salt: value, legs: vec![StepLeg { key, commitment: value, moves, auth }], ..Transaction::default()
            }).unwrap();
        }
        b
    };
    let (ready, _) = apply(&neutral, &cast(&neutral, 0, staged));
    let mut last = Batch::new(installed.step, &ready);
    last.tick();
    let (boundary, old) = apply(&ready, &last);

    // Stand-in for the externally checked 32 bytes. The fixture has no
    // ceremony. It deliberately computes this only after executing old.
    let candidate = old.leaves(&HostKeccak256);
    let confirmed = chain(&[staged, dg(&candidate)]);
    let b = cast(&boundary, 1, confirmed);
    let (next, anchor) = apply(&boundary, &b);
    let ballot = |index: u32| Vote {
        index,
        paths: [&ready, &boundary, &next].map(|l| l.open(&ids[index as usize]).to_bytes()),
    };
    let votes = [0, 1, 3].map(ballot);
    let check = |p, c, a: &Header, v: &[Vote]| installed.first_after(p, c, &old, a, v);
    assert_eq!(check(proposal, candidate, &anchor, &votes), Some(4));
    assert_eq!(check(proposal, candidate, &anchor, &votes[..2]), None); // exactly two thirds
    assert_eq!(check(proposal, candidate, &anchor, &[0, 1, 1].map(ballot)), None);
    assert_eq!(check(proposal, candidate, &anchor, &[0, 1, 2].map(ballot)), None);
    assert_eq!(check(proposal, [0; 32], &anchor, &votes), None);
    assert_eq!(check(Proposal { staged: [0; 32], ..proposal }, candidate, &anchor, &votes), None);
    assert_eq!(check(Proposal { end: 4, ..proposal }, candidate, &anchor, &votes), None);
    assert_eq!(check(proposal, candidate, &old, &votes), None);
    let mut stale = anchor;
    stale.trail[0] ^= 1;
    assert_eq!(check(proposal, candidate, &stale, &votes), None);
    let mut changed = installed.clone();
    changed.weights.of.swap(0, 1);
    assert_eq!(changed.first_after(proposal, candidate, &old, &anchor, &votes), None);
    let mut duplicate = installed.clone();
    duplicate.owners[1].1 = installed.owners[0].1;
    assert!(duplicate.scope().is_none());
}
