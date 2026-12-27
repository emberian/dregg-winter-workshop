// SPDX-License-Identifier: AGPL-3.0-or-later
//! Scheduled proposals live beside the chain until a lock or final statement.
//! Their header is reproducible without a lottery proof. The committee still
//! checks the body, L1 inputs and the very same two phases of voting.

use super::*;


// The header carries the zero-based first view. The voting round is
// independently numbered from one, including when replaying a block.
pub(in crate::core) const MAX_VIEWS: u32 = u32::MAX;

/// Advance the same header clock and checkpoint records. The public marker
/// binds the view to the signed header. It supplies no lottery entropy.
pub(super) fn fast_summary(instance: &[u8; 32], parent: &Header, seq: u64, slot: u64, view: u32, stakes: Root) -> Option<Summary> {
    if slot <= parent.summary.global_slot {
        return None;
    }
    let marker = short(&digest50_framed(b"solana-squared.fast-slot/v1", &[instance, &seq.to_le_bytes(), &slot.to_le_bytes(), &view.to_le_bytes()]));
    let of = samasika::Block { slot, vrf_out: marker, parent_hash: parent.root(), parent_stakes: stakes };
    let mut next = parent.summary.step(&SSQ, &of)?;
    next.next_seed_eta = parent.summary.next_seed_eta;
    Some(next)
}

impl Chain {
    pub(super) fn leader(&self, w: &Weights, seq: u64, view: u32) -> Option<[u8; 32]> {
        if view >= MAX_VIEWS || !self.two_gear {
            return None;
        }
        // Distinct consecutive leaders, bounded work even for a large view.
        // The height rotates the first turn. Ties retain roster order.
        let mut active: Vec<_> = self.keys.iter().filter_map(|k| {
            let weight = *w.of.get(k)?;
            (weight != 0).then_some((std::cmp::Reverse(weight), *k))
        }).collect();
        active.sort_by_key(|e| e.0);
        let n = active.len() as u64;
        if n == 0 { return None; }
        Some(active[((seq % n + u64::from(view)) % n) as usize].1)
    }

    pub(in crate::core) fn scheduled(&self, seq: u64, view: u32) -> Option<[u8; 32]> {
        let epoch = drawn_with(epoch_of(self.header_before(seq).ok()?.summary.global_slot));
        self.leader(self.voters.get(&epoch)?, seq, view)
    }

    /// The proposer checks the same eligibility as its peers, and reserves
    /// its slot on disk before it signs, across both gears and restarts.
    pub(in crate::core) fn fast_block(&mut self, key: &SigningKey, slot: u64, view: u32, batch: &BlindBatch, public: Digest) -> Result<Block, String> {
        let producer = key.verifying_key().to_bytes();
        let seq = self.next_seq();
        if self.voting() != Some(seq) || self.floor() != seq || self.scheduled(seq, view) != Some(producer) {
            return Err("not scheduled for this height".into());
        }
        let parent = self.tip();
        let stakes = self.taken_in(&parent.summary, slot)?;
        let summary = fast_summary(&self.instance, parent, seq, slot, view, stakes).ok_or("not a new slot")?;
        let (parent, batch, pair) = (parent.root(), batch.root(), batch.next_pair());
        let header = Header { summary, ledger: body(&self.instance, seq, &batch, &producer, &parent, pair) };
        self.reserve_proposal(slot, Some((seq, view)))?;
        let signature = key.sign(&signed_block(&self.instance, &header).to_bytes()).to_bytes();
        Ok(Block { seq, batch, public, producer, parent, pair, header, proof: None, fast_view: Some(view), signature })
    }

    /// No fresh fast prevote can discard a lottery suffix. A quorum's
    /// existing prevotes still have to be honoured across a timeout.
    pub(in crate::core) fn fast_ready(&self, b: &Block) -> bool {
        let Some(view) = b.fast_view else { return false };
        let root = b.header.root();
        if self.voting() != Some(b.seq) || self.doubt.contains(&root) || self.unnamed.contains(&root) {
            return false;
        }
        if let Some((_, r)) = &self.polka {
            return *r == root;
        }
        self.next_seq() == b.seq && self.scheduled(b.seq, view) == Some(b.producer)
    }

    pub(in crate::core) fn pending_fast(&self) -> Option<&Block> {
        // A quorum can still lock its proposal after the lottery grew on
        // a sibling. Its maker must not recycle the orders in the meantime.
        if let Some((_, b)) = self.polka() {
            return b.fast_view.map(|_| b);
        }
        if !self.two_gear || self.voting() != Some(self.next_seq()) {
            return None;
        }
        self.side.values().filter(|b| self.fast_ready(b)).max_by_key(|b| b.slot())
    }
}
