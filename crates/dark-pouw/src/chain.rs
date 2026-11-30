// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Block templates: `sigma` derived from the previous block, the height and a target fixed before mining.
//!
//! A [`Header`]'s `sigma` is the one input of the noise and ticket transcripts a miner cannot choose. Here it is
//! [`BlockTemplate::sigma`] = `TurboSHAKE256(prev_hash || height || target || coinbase || tx_root)`: no ticket search can
//! start before the previous block exists (a job can be committed earlier, but its noise and tickets depend on `sigma`),
//! the difficulty is committed before the first nonce, and a proof mined for one parent is worthless on another.
//! [`verify_block`] recomputes `sigma` from the template, checks the parent link and the height, requires the chain's
//! target, and verifies the winning tile at it against the registered weight.

use crate::field::Prime;
use crate::pouw::{DigestMode, Dims, Header};
use crate::proof_freivalds::WinningTileProof;
use crate::weight_binding::{verify_winning_tile_registered, RegisteredWeight, WeightOpening};
use crate::xof::{ds, Digest, Ts};

/// Everything a block commits to before mining starts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BlockTemplate {
    pub prev_hash: Digest,
    pub height: u64,
    /// Ticket target: a sub-tile wins iff its ticket value is below this.
    pub target: u64,
    pub coinbase: Digest,
    pub tx_root: Digest,
}

/// A mined block: its template, the winning nonce and job root, and the proof of its winning tile.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub template: BlockTemplate,
    pub eta: u64,
    pub root: Digest,
    pub proof: WinningTileProof,
    pub opening: WeightOpening,
}

/// Hash of the genesis block's (absent) parent.
pub const GENESIS_PARENT: Digest = [0u8; 32];

impl BlockTemplate {
    pub fn sigma(&self) -> Digest {
        let mut h = Ts::new(ds::LEAF);
        h.absorb(b"dark-pouw/block-template/v1").absorb(&self.prev_hash).absorb_u64(self.height).absorb_u64(self.target);
        h.absorb(&self.coinbase).absorb(&self.tx_root);
        h.digest()
    }

    pub fn header(&self, eta: u64, root: Digest) -> Header {
        Header { sigma: self.sigma(), eta, root }
    }

    /// The template of the block after `parent`, at the same target, coinbase and transaction root.
    pub fn child_of(parent: &Block, coinbase: Digest, tx_root: Digest, target: u64) -> Self {
        Self { prev_hash: block_hash(parent), height: parent.template.height + 1, target, coinbase, tx_root }
    }
}

/// Hash of a block: its template's `sigma`, nonce, job root and winning tile coordinates and sub-tile.
pub fn block_hash(b: &Block) -> Digest {
    let p = &b.proof;
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"dark-pouw/block/v1").absorb(&b.template.sigma()).absorb_u64(b.eta).absorb(&b.root);
    h.absorb(&[p.t as u8, p.su, p.sv]).absorb_u32(p.i as u32).absorb_u32(p.l as u32).absorb_u32(p.j as u32).absorb(&p.m_sub);
    h.digest()
}

/// `block` extends the block with hash `parent_hash` at height `parent_height`, carries the chain's `required_target`
/// for that height (the difficulty rule is the caller's: the template only commits to it, it does not set it), its
/// `sigma` is the template's, and its winning tile verifies at that target against the registered weight.
#[allow(clippy::too_many_arguments)]
pub fn verify_block(
    parent_hash: &Digest, parent_height: Option<u64>, required_target: u64, block: &Block, d: &Dims, primes: &[Prime],
    dm: DigestMode, weight: &RegisteredWeight,
) -> bool {
    let t = &block.template;
    if t.target != required_target {
        return false;
    }
    let height_ok = match parent_height {
        Some(hp) => hp.checked_add(1) == Some(t.height),
        None => t.height == 0 && *parent_hash == GENESIS_PARENT,
    };
    if !height_ok || t.prev_hash != *parent_hash {
        return false;
    }
    let h = t.header(block.eta, block.root);
    verify_winning_tile_registered(&h, d, primes, &block.proof, dm, t.target, weight, &block.opening)
}

/// Mines `template` on `job` (every plane, `ProductTile`): nonces `eta = 1, 2, ...` until a sub-tile ticket is below
/// the template's target, then proves the best one and opens its `B` strip in `weight`. Returns the block and the
/// number of nonces tried.
pub fn mine_block(
    template: &BlockTemplate, job: &crate::pouw::Job, weight: &crate::weight_binding::WeightTree, dm: DigestMode,
) -> (Block, u64) {
    use crate::cheater::mine_plane_honest;
    use crate::pouw::TranscriptMode;
    let root = job.root();
    for eta in 1u64.. {
        let h = template.header(eta, root);
        let res = crate::par::par_map(job.primes.len(), |t| mine_plane_honest(job, &h, t, TranscriptMode::ProductTile, dm, template.target, true).1);
        let Some((t, st)) = res.iter().enumerate().filter(|(_, s)| s.winners > 0).min_by_key(|(_, s)| s.best) else { continue };
        let (i, l, j, su, sv) = st.best_at;
        let proof = crate::proof_freivalds::prove_winning_tile(job, &h, t, i as usize, l as usize, j as usize, su as usize, sv as usize);
        let opening = weight.open(&proof);
        return (Block { template: *template, eta, root, proof, opening }, eta);
    }
    unreachable!()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pouw::Job;
    use crate::proof_freivalds::verify_winning_tile;
    use crate::weight_binding::WeightTree;

    fn setup() -> (Dims, Vec<Prime>, Job, WeightTree) {
        let d = Dims { m: 32, k: 64, n: 64, r: 32 };
        let primes = crate::primes18()[..2].to_vec();
        let mut s = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = |p: u32| {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((s >> 33) % p as u64) as u8
        };
        let a: Vec<Vec<u8>> = primes.iter().map(|f| (0..d.m * d.k).map(|_| next(f.p)).collect()).collect();
        let w: Vec<Vec<u8>> = primes.iter().map(|f| (0..d.k * d.n).map(|_| next(f.p)).collect()).collect();
        let wtree = WeightTree::commit(d.k, d.n, d.r, &primes, &w);
        let job = Job::commit(d, primes.clone(), a, wtree.randomized_planes(&primes));
        (d, primes, job, wtree)
    }

    fn target(d: &Dims, planes: usize) -> u64 {
        u64::MAX / ((planes * d.transcript_subtiles()) as u64 / 2).max(1)
    }

    /// A two-block chain verifies link by link; the same proofs fail on any other parent or height.
    #[test]
    fn blocks_chain_and_refuse_another_parent() {
        let (d, primes, job, wt) = setup();
        let dm = DigestMode::TurboShake256;
        let tg = target(&d, primes.len());
        let g_t = BlockTemplate { prev_hash: GENESIS_PARENT, height: 0, target: tg, coinbase: [1; 32], tx_root: [2; 32] };
        let (g, _) = mine_block(&g_t, &job, &wt, dm);
        assert!(verify_block(&GENESIS_PARENT, None, tg, &g, &d, &primes, dm, &wt.record));
        let c_t = BlockTemplate::child_of(&g, [1; 32], [3; 32], tg);
        let (c, _) = mine_block(&c_t, &job, &wt, dm);
        assert!(verify_block(&block_hash(&g), Some(0), tg, &c, &d, &primes, dm, &wt.record));
        // Wrong parent hash, wrong height, genesis rules for a non-genesis block.
        assert!(!verify_block(&[7; 32], Some(0), tg, &c, &d, &primes, dm, &wt.record));
        assert!(!verify_block(&block_hash(&g), Some(1), tg, &c, &d, &primes, dm, &wt.record));
        assert!(!verify_block(&block_hash(&g), None, tg, &c, &d, &primes, dm, &wt.record));
        // Re-parenting the child's proof onto another block: sigma changes, the noised sub-tile no longer matches.
        let other_parent = Block { eta: g.eta + 1, ..g.clone() };
        let moved = Block { template: BlockTemplate { prev_hash: block_hash(&other_parent), ..c.template }, ..c.clone() };
        assert!(!verify_block(&block_hash(&other_parent), Some(0), tg, &moved, &d, &primes, dm, &wt.record));
    }

    /// Pre-mining: work done before the parent exists, on a guessed parent hash, does not verify against the real one.
    #[test]
    fn premined_block_on_a_guessed_parent_is_rejected() {
        let (d, primes, job, wt) = setup();
        let dm = DigestMode::TurboShake256;
        let tg = target(&d, primes.len());
        let g_t = BlockTemplate { prev_hash: GENESIS_PARENT, height: 0, target: tg, coinbase: [1; 32], tx_root: [2; 32] };
        let (g, _) = mine_block(&g_t, &job, &wt, dm);
        let guess = BlockTemplate { prev_hash: [0xee; 32], height: 1, target: tg, coinbase: [1; 32], tx_root: [3; 32] };
        let (pre, _) = mine_block(&guess, &job, &wt, dm);
        let relabelled = Block { template: BlockTemplate { prev_hash: block_hash(&g), ..pre.template }, ..pre };
        assert!(!verify_block(&block_hash(&g), Some(0), tg, &relabelled, &d, &primes, dm, &wt.record));
    }

    /// The target is part of `sigma`, and `verify_block` takes the required target from the chain's rule, not from the
    /// block. A proof re-claimed under a tighter template fails (sigma changes); a block mined at a self-chosen loose
    /// target fails against the chain's target. A verifier that takes the target from the miner (the old bench set
    /// `target = best + 1`) accepts it.
    #[test]
    fn target_is_committed_before_mining() {
        let (d, primes, job, wt) = setup();
        let dm = DigestMode::TurboShake256;
        let tight = target(&d, primes.len()) / 64;
        let g_t = BlockTemplate { prev_hash: GENESIS_PARENT, height: 0, target: tight, coinbase: [1; 32], tx_root: [2; 32] };
        // One nonce under a loose target: its best ticket is usually above the tight one.
        let loose = BlockTemplate { target: u64::MAX, ..g_t };
        let (b, eta) = mine_block(&loose, &job, &wt, dm);
        assert_eq!(eta, 1);
        let h = loose.header(b.eta, b.root);
        let best = crate::pouw::single_ticket(&h, b.proof.t as usize, b.proof.i as usize, b.proof.l as usize, b.proof.j as usize, b.proof.su as usize, b.proof.sv as usize, &b.proof.m_sub, dm);
        assert!(verify_winning_tile(&h, &d, &primes, &b.proof, dm, best + 1), "an after-the-fact target accepts");
        let claimed = Block { template: g_t, ..b.clone() };
        assert!(!verify_block(&GENESIS_PARENT, None, tight, &claimed, &d, &primes, dm, &wt.record));
        // A miner may not choose its own difficulty: the loose block is rejected under the chain's tight target.
        assert!(!verify_block(&GENESIS_PARENT, None, tight, &b, &d, &primes, dm, &wt.record), "a self-chosen target is rejected");
        assert!(verify_block(&GENESIS_PARENT, None, u64::MAX, &b, &d, &primes, dm, &wt.record), "valid only where the rule says u64::MAX");
    }
}
