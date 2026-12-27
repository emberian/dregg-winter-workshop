//! Fork choice on the acceptance path of the layerless spine (`PanZk.Layerless.DpwtForkChoice`).
//!
//! A [`LayerlessSpineHost`] applies blocks in a line. [`ForkTracker`] keeps every chain that
//! extends a final point: each accepted block is applied to a copy of its parent's host, and
//! the tracker follows the tip that [`prefers_fork`] ranks first (higher ASERT `cum_work`, ties
//! by the smaller tip digest). That order is total, so the best tip depends only on the set of
//! blocks taken, not on the order they arrived in; a node that took the lighter branch first
//! moves to the heavier one when it arrives.
//!
//! The tracker holds the host after every block within `max_depth` of the best tip. A switch to
//! another branch is a switch to that branch's host: each was built by applying its own blocks
//! in order from the common ancestor's host, the same replay a node starting from that ancestor
//! would do. Blocks deeper than `max_depth` below the best tip are final: the best chain's host
//! at that depth becomes the new root and every branch not descending from it is dropped.
//!
//! The order is `PanZk.Layerless.ChainBlock.prefers`: `prefers_trans` and
//! `prefers_trichotomous` make it a strict total order on chains with distinct tips.
//!
//! [`ForkTracker::produce_at`] is the block producer: it asks the best tip's chain cell for the
//! template that binds a block body's content through the job's sigma
//! ([`LayerlessSpineHost::template_for`]), mines a useful ticket at it
//! ([`LpnProducer::mine_useful`]) and takes the block like any other, returning it with its
//! parent for the other nodes.

use std::collections::BTreeMap;
use std::time::{SystemTime, UNIX_EPOCH};

use dsig_slab::slab_circuit::SlabBatchProof;

use crate::bushel_host::{CallAuthenticator, FloorChecker};
use dark_pouw::chain::{LpnProducer, ProduceError};

use crate::layerless_spine::{
    AppliedCheckpoint, CheckpointBlock, EphemeralLink, LayerlessSpineHost, MortalBucketBatchProof, NftBatchProof,
    SpineError, TurnEnvelope, prefers_fork,
};
use crate::sorted_gap_nft::Digest50;

/// How an accepted block moved the best tip.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ForkOutcome {
    /// The block extends the best tip and is the new best tip.
    Extended,
    /// The block is on a branch that still ranks below the best tip.
    SideBranch,
    /// The block's branch now outranks the old best tip, which is not its ancestor.
    Reorg {
        old_tip: Digest50,
        /// The last block both branches share.
        common_ancestor: Digest50,
        /// Blocks of the old best chain above the common ancestor.
        depth: u64,
    },
}

#[derive(Debug)]
pub enum ForkError {
    /// The parent is neither the final root nor a tracked block.
    UnknownParent,
    /// The block was taken before.
    Duplicate,
    /// The parent's host refused the block.
    Rejected(SpineError),
}

/// Why [`ForkTracker::produce_at`] made no block.
#[derive(Debug)]
pub enum ProduceBlockError {
    /// The ticket's template could not be formed on the best tip.
    Content(SpineError),
    /// No ticket: the job's one pass found no winner, or signing failed.
    Mine(ProduceError),
    /// The tracker refused the block it produced.
    Fork(ForkError),
}

/// A block a node produced: its parent tip, the block for the other nodes, and how it moved the
/// producer's own best tip.
pub struct Produced<P> {
    pub parent: Digest50,
    pub block: CheckpointBlock<P>,
    pub applied: AppliedCheckpoint,
    pub outcome: ForkOutcome,
}

struct ForkNode<A: CallAuthenticator + Clone, F: FloorChecker + Clone> {
    parent: Digest50,
    host: LayerlessSpineHost<A, F>,
}

/// Every chain extending a final root, and the best of them.
pub struct ForkTracker<A: CallAuthenticator + Clone, F: FloorChecker + Clone> {
    root: LayerlessSpineHost<A, F>,
    nodes: BTreeMap<Digest50, ForkNode<A, F>>,
    best: Digest50,
    max_depth: u64,
}

impl<A: CallAuthenticator + Clone, F: FloorChecker + Clone> ForkTracker<A, F> {
    /// Track chains from `root`, keeping branches within `max_depth` (at least `1`) blocks of the
    /// best tip.
    pub fn new(root: LayerlessSpineHost<A, F>, max_depth: u64) -> Self {
        let best = root.tip_hash();
        Self { root, nodes: BTreeMap::new(), best, max_depth: max_depth.max(1) }
    }

    /// The host at the best tip.
    pub fn best(&self) -> &LayerlessSpineHost<A, F> {
        self.host(&self.best).expect("the best tip is tracked")
    }

    pub fn best_tip(&self) -> Digest50 {
        self.best
    }

    /// The final root every tracked chain extends.
    pub fn root(&self) -> &LayerlessSpineHost<A, F> {
        &self.root
    }

    /// The host after the tracked block `tip`, or the root's.
    pub fn host(&self, tip: &Digest50) -> Option<&LayerlessSpineHost<A, F>> {
        if *tip == self.root.tip_hash() {
            return Some(&self.root);
        }
        self.nodes.get(tip).map(|n| &n.host)
    }

    /// Number of tracked blocks above the root, on every branch.
    pub fn tracked(&self) -> usize {
        self.nodes.len()
    }

    /// Apply `block` (and its shared turn proof, if it batches turns) on top of `parent`, then
    /// move the best tip by [`prefers_fork`]. On error nothing changes.
    pub fn accept_block(
        &mut self,
        parent: &Digest50,
        block: &CheckpointBlock<A::Folded>,
        batch: Option<&SlabBatchProof>,
    ) -> Result<(AppliedCheckpoint, ForkOutcome), ForkError> {
        let validator_now_ms = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap_or_default()
            .as_millis()
            .min(u128::from(u64::MAX)) as u64;
        self.accept_block_at(parent, block, batch, validator_now_ms)
    }

    /// Explicit-validator-clock form of [`Self::accept_block`]. The producer-controlled
    /// `CheckpointBlock::now_ms` is never used for drift validation (`F11-POW-F3`).
    pub fn accept_block_at(
        &mut self,
        parent: &Digest50,
        block: &CheckpointBlock<A::Folded>,
        batch: Option<&SlabBatchProof>,
        validator_now_ms: u64,
    ) -> Result<(AppliedCheckpoint, ForkOutcome), ForkError> {
        let mut host = self.host(parent).ok_or(ForkError::UnknownParent)?.clone();
        let applied = match batch {
            Some(batch) => host.apply_checkpoint_block_batched_at(block, batch, validator_now_ms),
            None => host.apply_checkpoint_block_at(block, validator_now_ms),
        }
        .map_err(ForkError::Rejected)?;
        let tip = host.tip_hash();
        if self.nodes.contains_key(&tip) || tip == self.root.tip_hash() {
            return Err(ForkError::Duplicate);
        }
        let old_best = self.best;
        let wins = {
            let current = self.best();
            prefers_fork(host.state(), &tip, current.state(), &old_best)
        };
        self.nodes.insert(tip, ForkNode { parent: *parent, host });
        let outcome = if !wins {
            ForkOutcome::SideBranch
        } else if *parent == old_best {
            ForkOutcome::Extended
        } else {
            let common_ancestor = self.common_ancestor(&old_best, &tip);
            let depth = self.height(&old_best) - self.height(&common_ancestor);
            ForkOutcome::Reorg { old_tip: old_best, common_ancestor, depth }
        };
        if wins {
            self.best = tip;
            self.finalize();
        }
        Ok((applied, outcome))
    }

    /// Produce the next block on the best tip: the body (`turns`, its nullifier and mortal batch
    /// proofs, its ephemeral links, and the shared turn proof if it batches turns) with a useful
    /// ticket of `producer` for job `job_id` at `timestamp_ms` whose template binds the body's
    /// content commitment, then take it at `validator_now_ms`.
    #[allow(clippy::too_many_arguments)]
    pub fn produce_at(
        &mut self,
        producer: &LpnProducer<'_>,
        job_id: u64,
        timestamp_ms: u64,
        validator_now_ms: u64,
        turns: Vec<TurnEnvelope<A::Folded>>,
        nft_proof: NftBatchProof,
        mortal_proofs: Vec<MortalBucketBatchProof>,
        ephemeral_links: Vec<EphemeralLink>,
        batch: Option<&SlabBatchProof>,
    ) -> Result<Produced<A::Folded>, ProduceBlockError> {
        let parent = self.best;
        let host = self.best();
        let template = host
            .template_for(&producer.miner_id(), Some((job_id, producer.job.a_root())), &turns, &ephemeral_links)
            .map_err(ProduceBlockError::Content)?;
        let dpwt = producer.mine_useful(&template, job_id, timestamp_ms).map_err(ProduceBlockError::Mine)?;
        let block = CheckpointBlock { turns, nft_proof, mortal_proofs, ephemeral_links, dpwt, now_ms: validator_now_ms };
        let (applied, outcome) =
            self.accept_block_at(&parent, &block, batch, validator_now_ms).map_err(ProduceBlockError::Fork)?;
        Ok(Produced { parent, block, applied, outcome })
    }

    fn height(&self, tip: &Digest50) -> u64 {
        self.host(tip).map_or(0, |h| h.state().height)
    }

    /// `tip` and its tracked ancestors, newest first, ending with the root's tip.
    fn lineage(&self, tip: &Digest50) -> Vec<Digest50> {
        let mut out = vec![*tip];
        let mut at = *tip;
        while let Some(node) = self.nodes.get(&at) {
            at = node.parent;
            out.push(at);
        }
        out
    }

    fn common_ancestor(&self, a: &Digest50, b: &Digest50) -> Digest50 {
        let of_a = self.lineage(a);
        let of_b = self.lineage(b);
        *of_a.iter().find(|t| of_b.contains(t)).expect("both lineages end at the root")
    }

    /// Make the best chain's block `max_depth` below the best tip the root, dropping every branch
    /// that does not descend from it.
    fn finalize(&mut self) {
        let lineage = self.lineage(&self.best);
        let Some(new_root) = lineage.get(self.max_depth as usize).copied() else {
            return;
        };
        if new_root == self.root.tip_hash() {
            return;
        }
        let keep: Vec<Digest50> = self
            .nodes
            .keys()
            .copied()
            .filter(|tip| self.lineage(tip).contains(&new_root) && *tip != new_root)
            .collect();
        let mut nodes = std::mem::take(&mut self.nodes);
        self.root = nodes.remove(&new_root).expect("the new root is tracked").host;
        self.nodes = keep.into_iter().filter_map(|tip| nodes.remove(&tip).map(|n| (tip, n))).collect();
    }
}
