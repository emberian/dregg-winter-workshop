// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Stream one Everyday80 slab proof into retired verifier scratch.
//! Layout selection is explicit. Use compact_tail_len with the pinned
//! frozen key. Banked circuits may use a smaller word workspace.
use super::*;
use dsig_solana_wire::{
    pcs::BaseFoldParams,
    slab::{STEP_INNER_TREES, STEP_TREE0_LEAVES, STEP_TREE0_MERKLE},
    wire::*,
};

/// Conservative end of the next tree read, computed from the immutable
/// proof header and 168-byte confirmed stage header. A binary multiproof
/// needs at most one sibling per occupied parent. The sorted frontier
/// never widens, and each inner fiber consumes at most three Ext3 words.
/// This bounds an entire tree even if SBF splits the work across cranks.
/// The final two trees require the full upload, preserving terminal fusion.
fn tree_read_end(h: &[u8], proof: &[u8]) -> Option<usize> {
    let step = h[STAGE_CRANK_STEP];
    if !matches!(
        step,
        STEP_TREE0_LEAVES | STEP_TREE0_MERKLE | STEP_INNER_TREES
    ) {
        return Some(0);
    }
    let p = BaseFoldParams::everyday80(usize::from(*proof.get(6)?) + usize::from(*proof.get(8)?))?;
    let tree = usize::from(h[STAGE_TREE_CURSOR]);
    if tree + 2 >= p.num_trees {
        return Some(proof.len());
    }
    let count = usize::from(u16::from_le_bytes(
        h[STAGE_ACTIVE_COUNT..][..2].try_into().ok()?,
    ));
    let cursor = u32::from_le_bytes(h[STAGE_PROOF_CURSOR..][..4].try_into().ok()?) as usize;
    let height = p.d0() - p.fold_schedule[..=tree].iter().sum::<usize>();
    let parents = (0..height).map(|i| count.min(1 << i)).sum::<usize>();
    let leaf_bytes = match step {
        STEP_TREE0_LEAVES => 16 + 2 * 24 + p.salt_bytes(),
        STEP_INNER_TREES => 3 * 24,
        _ => 0,
    };
    Some(
        cursor
            .checked_add(leaf_bytes * count + p.digest_bytes() * parents)?
            .min(proof.len()),
    )
}

/// Rebuild from the original proof and the same salt after a restart.
/// Keep the proof immutable through the entire upload. A header identifies
/// the statement, but does not identify a particular randomized proof.
pub struct CompactPlan<'a> {
    verifier: Address,
    writer: Address,
    vk: Address,
    stage: Address,
    salt: [u8; 32],
    root: [u8; 32],
    layout: u8,
    proof: &'a [u8],
    tail: usize,
    bytes: usize,
}

impl<'a> CompactPlan<'a> {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        verifier: Address,
        writer: Address,
        vk: Address,
        salt: [u8; 32],
        root: [u8; 32],
        proof: &'a [u8],
        tail: usize,
        layout: u8,
    ) -> Option<Self> {
        let bytes = compact_size(ZK_RECEIPT_TIER, layout, proof.len(), tail)?;
        Some(Self {
            verifier,
            writer,
            vk,
            stage: zk_stage_pda(&verifier, &writer, &salt),
            salt,
            root,
            proof,
            layout,
            tail,
            bytes,
        })
    }

    pub fn stage(&self) -> Address {
        self.stage
    }
    pub fn account_bytes(&self) -> usize {
        self.bytes
    }

    fn write(&self, offset: u32, data: &[u8]) -> Instruction {
        zk_write(
            &self.verifier,
            &self.writer,
            &self.stage,
            ZK_OP_WRITE_STAGE,
            offset,
            data,
        )
    }

    /// Grow, upload the frozen prefix and start verification. Each vector is
    /// one signed packet. On partial delivery use resume_prelude.
    pub fn prelude(&self) -> Option<Vec<Vec<Instruction>>> {
        slab_packets(
            &self.verifier,
            &self.writer,
            &self.vk,
            &self.salt,
            &self.root,
            ZK_RECEIPT_TIER,
            self.proof,
            self.tail,
            1,
            1,
            self.layout,
        )
    }

    pub fn cursor(&self, key: &Address, owner: &Address, h: &[u8]) -> Option<usize> {
        if h.len() < STAGE_STATE_OFF
            || key != &self.stage
            || owner != &self.verifier
            || &h[..8] != STAGE_MAGIC
            || h[STAGE_KIND] != STAGE_KIND_SLAB
            || &h[STAGE_WRITER..STAGE_VK_KEY] != self.writer.as_ref()
            || &h[STAGE_VK_KEY..STAGE_VK_DIGEST] != self.vk.as_ref()
            || h[STAGE_STATEMENTS_ROOT..STAGE_TIER] != self.root
            || h[STAGE_TIER] != ZK_RECEIPT_TIER
            || h[STAGE_LAYOUT] != self.layout
            || h[STAGE_BATCH_COUNT..STAGE_RESERVED] != 1u16.to_le_bytes()
            || h[STAGE_PROOF_LEN..STAGE_WRITTEN] != (self.proof.len() as u32).to_le_bytes()
            || stage_tail_len(h) != self.tail
        {
            return None;
        }
        let n = u32::from_le_bytes(h[STAGE_WRITTEN..STAGE_ROW_CURSOR].try_into().ok()?) as usize;
        (n <= self.proof.len()).then_some(n)
    }

    /// Check all already delivered bytes on restart (full account read).
    pub fn matches_upload(&self, key: &Address, owner: &Address, data: &[u8]) -> bool {
        self.cursor(key, owner, data).is_some_and(|n| {
            data.get(STAGE_PAYLOAD_OFF..STAGE_PAYLOAD_OFF + n) == Some(&self.proof[..n])
        })
    }

    pub fn resume_prelude(
        &self,
        key: &Address,
        owner: &Address,
        data: &[u8],
    ) -> Option<Vec<Vec<Instruction>>> {
        let n = self.cursor(key, owner, data)?;
        if data[STAGE_PHASE] != PHASE_WRITING || !self.matches_upload(key, owner, data) {
            return None;
        }
        let mut packets = self.prelude()?;
        let mut sent = 0;
        for (i, p) in packets.iter().enumerate() {
            sent += p
                .iter()
                .filter(|ix| ix.data[0] == ZK_OP_WRITE_STAGE)
                .map(|ix| ix.data.len() - 5)
                .sum::<usize>();
            if sent == n {
                return Some(packets.split_off(i + 1));
            }
        }
        None
    }

    /// Use the latest program-owned 168-byte header after each confirmed
    /// packet. Returns an empty packet when verified. None indicates an
    /// incompatible account or phase. Re-read after any ambiguous send.
    pub fn next(&self, key: &Address, owner: &Address, h: &[u8]) -> Option<Vec<Instruction>> {
        let n = self.cursor(key, owner, h)?;
        if h[STAGE_PHASE] == PHASE_VERIFIED {
            return (n == self.proof.len()).then(Vec::new);
        }
        if !matches!(h[STAGE_PHASE], PHASE_FROZEN | PHASE_VERIFYING) || n < STAGE_COMPACT_HEAD {
            return None;
        }
        let limit = compact_write_limit(h)?.min(self.proof.len());
        let room = limit.checked_sub(n)?;
        let crank = ix_zk_verify_crank_auto(&self.verifier, &self.vk, &self.stage, h);
        if room == 0 {
            return Some(vec![crank]);
        }
        let blank = self.write(n as u32, &[]);
        let cap = writer_packet_room(&self.writer, &[blank, crank.clone()])?.min(ZK_MAX_CHUNK_V1);
        let end = n + room.min(cap);
        let mut packet = vec![self.write(n as u32, &self.proof[n..end])];
        if end >= tree_read_end(h, self.proof)? {
            packet.push(crank);
        }
        Some(packet)
    }
}
