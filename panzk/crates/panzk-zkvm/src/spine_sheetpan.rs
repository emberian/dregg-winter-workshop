//! `dsig-sheetpan` block proofs of the layerless spine's eternal nullifier insertions: what a
//! light client checks instead of replaying a block's turns.
//!
//! Every accepted [`crate::layerless_spine::CheckpointBlock`] moves the host's
//! [`SheetpanCursor`] deterministically ([`SheetpanCursor::advance`]): the block's sorted eternal
//! nullifiers become receipts of [`dsig_sheetpan::SheetpanNftBlockProof`]s, `BATCH_LANES` per
//! sheetpan block, in the spine's native asset, and the fee the block burned is the balance its
//! first receipt takes in. A [`SpineSheetpanCheckpoint`] proves one spine block's step of the
//! cursor; [`verify_spine_sheetpan_checkpoint`] checks it from the cursor before the block and
//! returns the cursor after it, which a light client compares with the one the node exports.
//!
//! What the proofs establish: the eternal nullifier tree went from the pre-state digest to the
//! post-state digest by inserting exactly the proved nullifiers, each fresh (the tree refuses a
//! nullifier it holds, in any order), and the proved balance grew by exactly the fee the
//! checkpoint names. What they do not: which turns those nullifiers came from, that the turns'
//! conservation proofs verified, or that the named fee is the one the spine charged. Those stay
//! the full node's checks; the cursor a node exports is its claim of them.
//!
//! A block with no eternal nullifier has no sheetpan block: its fee is owed
//! ([`SheetpanCursor::pending_fee`]) and taken in by the next block that inserts one.

use dsig_binfield::BinTarget;
use dsig_field::keccak::{DIGEST_BYTES, digest50_framed};
use dsig_sheetpan::sorted_gap_nft::{Digest50, NftStateDigest, SortedGapTree, nft_state_digest};
use dsig_sheetpan::{
    BATCH_LANES, BushelReceipt, ReceiptChainParams, SheetpanNftBlockProof, apply_and_prove_sheetpan_nft_block,
    verify_sheetpan_nft_block,
};

/// The anchor era of the spine's receipt chain: the spine's genesis era. Every receipt's
/// deadline is the era of the block it was inserted in, never earlier.
pub const SHEETPAN_SPINE_ANCHOR_ERA: u64 = 1;

/// Byte length of [`SheetpanCursor::to_bytes`].
pub const SHEETPAN_CURSOR_BYTES: usize = 4 * 8 + DIGEST_BYTES;

/// Canonical 4-byte wire tag of [`SpineSheetpanCheckpoint::to_bytes`].
pub const SPINE_SHEETPAN_CHECKPOINT_MAGIC: [u8; 4] = *b"SSC1";

/// Most sheetpan blocks one spine checkpoint can carry on the wire.
pub const MAX_SHEETPAN_BLOCKS_PER_CHECKPOINT: usize = 1024;

/// Where the spine's sheetpan chain stands after a spine block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SheetpanCursor {
    /// The spine height this cursor is the state after.
    pub spine_height: u64,
    /// The height the next sheetpan block is proved at.
    pub next_block: u64,
    /// The receipt chain's balance: every fee taken in by a sheetpan block so far.
    pub net: u64,
    /// Fees burned by spine blocks since the last sheetpan block, not yet taken in.
    pub pending_fee: u64,
    /// [`nft_state_digest`] of the eternal nullifier tree.
    pub nft_state: NftStateDigest,
}

impl SheetpanCursor {
    /// The cursor of a spine whose eternal tree has root `nft_root` and next free slot
    /// `nft_next_free` at height `0`.
    pub fn genesis(nft_root: &Digest50, nft_next_free: u64) -> Self {
        Self { spine_height: 0, next_block: 0, net: 0, pending_fee: 0, nft_state: nft_state_digest(nft_root, nft_next_free) }
    }

    /// Number of sheetpan blocks that carry `nullifiers` eternal nullifiers.
    pub const fn blocks_for(nullifiers: usize) -> u64 {
        nullifiers.div_ceil(BATCH_LANES) as u64
    }

    /// The cursor after a spine block that burned `fee_burned`, inserted `eternal_nullifiers`
    /// and left the eternal tree at `post_nft_state`. `None` when a counter would overflow.
    pub fn advance(&self, fee_burned: u64, eternal_nullifiers: usize, post_nft_state: NftStateDigest) -> Option<Self> {
        let spine_height = self.spine_height.checked_add(1)?;
        let owed = self.pending_fee.checked_add(fee_burned)?;
        if eternal_nullifiers == 0 {
            return Some(Self { spine_height, pending_fee: owed, nft_state: post_nft_state, ..*self });
        }
        Some(Self {
            spine_height,
            next_block: self.next_block.checked_add(Self::blocks_for(eternal_nullifiers))?,
            net: self.net.checked_add(owed)?,
            pending_fee: 0,
            nft_state: post_nft_state,
        })
    }

    /// `spine_height, next_block, net, pending_fee (u64 LE) || nft_state`.
    pub fn to_bytes(&self) -> [u8; SHEETPAN_CURSOR_BYTES] {
        let mut out = [0u8; SHEETPAN_CURSOR_BYTES];
        for (i, w) in [self.spine_height, self.next_block, self.net, self.pending_fee].into_iter().enumerate() {
            out[8 * i..8 * i + 8].copy_from_slice(&w.to_le_bytes());
        }
        out[32..].copy_from_slice(&self.nft_state);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != SHEETPAN_CURSOR_BYTES {
            return None;
        }
        let w = |i: usize| u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().expect("8 bytes"));
        Some(Self {
            spine_height: w(0),
            next_block: w(1),
            net: w(2),
            pending_fee: w(3),
            nft_state: bytes[32..].try_into().ok()?,
        })
    }
}

/// The sheetpan proof of one spine block's step of the [`SheetpanCursor`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpineSheetpanCheckpoint {
    /// The spine height after the block.
    pub spine_height: u64,
    /// The fee the block burned.
    pub fee_burned: u64,
    /// The block's sorted eternal nullifiers, `BATCH_LANES` per block, every block but the last
    /// full. Empty when the block inserted none.
    pub blocks: Vec<SheetpanNftBlockProof>,
}

impl SpineSheetpanCheckpoint {
    /// `SSC1 || spine_height, fee_burned (u64 LE) || u32 count || count x (u32 LE length || SNB1)`.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&SPINE_SHEETPAN_CHECKPOINT_MAGIC);
        out.extend_from_slice(&self.spine_height.to_le_bytes());
        out.extend_from_slice(&self.fee_burned.to_le_bytes());
        out.extend_from_slice(&(self.blocks.len() as u32).to_le_bytes());
        for block in &self.blocks {
            let bytes = block.to_bytes();
            out.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
            out.extend_from_slice(&bytes);
        }
        out
    }

    /// Decode exactly one [`Self::to_bytes`] encoding.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let rest = bytes.strip_prefix(SPINE_SHEETPAN_CHECKPOINT_MAGIC.as_slice())?;
        let (head, mut rest) = rest.split_at_checked(20)?;
        let spine_height = u64::from_le_bytes(head[0..8].try_into().ok()?);
        let fee_burned = u64::from_le_bytes(head[8..16].try_into().ok()?);
        let count = u32::from_le_bytes(head[16..20].try_into().ok()?) as usize;
        if count > MAX_SHEETPAN_BLOCKS_PER_CHECKPOINT {
            return None;
        }
        let mut blocks = Vec::with_capacity(count);
        for _ in 0..count {
            let (len, tail) = rest.split_at_checked(4)?;
            let (block, tail) = tail.split_at_checked(u32::from_le_bytes(len.try_into().ok()?) as usize)?;
            blocks.push(SheetpanNftBlockProof::from_bytes(block)?);
            rest = tail;
        }
        rest.is_empty().then_some(Self { spine_height, fee_burned, blocks })
    }
}

/// Why a sheetpan checkpoint was not made or not accepted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpineSheetpanError {
    /// The tree handed to the prover is not the one the cursor names.
    TreeNotAtCursor,
    /// The checkpoint is not for the spine block after the cursor.
    WrongSpineHeight { expected: u64, got: u64 },
    /// A sheetpan block does not continue the chain: wrong height, asset, anchor era, balance
    /// or tree state, or a block before the last is not full.
    BrokenChain { block: usize, what: &'static str },
    /// The blocks' balance moved by another amount than the fees owed.
    FeeNotTakenIn { owed: u64, proved: u64 },
    /// A block proof did not verify, or a proof could not be made.
    Proof { block: usize, reason: String },
    Overflow,
}

fn spine_receipt_params(native_asset: u64) -> ReceiptChainParams {
    ReceiptChainParams { asset_id: native_asset, anchor_era: SHEETPAN_SPINE_ANCHOR_ERA, nullifier_floor: [0u8; DIGEST_BYTES] }
}

/// Prove the step of `pre` taken by a spine block at era `era` that burned `fee_burned` and
/// inserts `sorted_nullifiers` (ascending, distinct) into `tree`, the eternal tree before the
/// block. `tree` is left at the tree after the block.
#[allow(clippy::too_many_arguments)]
pub fn prove_spine_sheetpan_checkpoint(
    pre: &SheetpanCursor,
    tree: &mut SortedGapTree,
    sorted_nullifiers: &[Digest50],
    fee_burned: u64,
    native_asset: u64,
    era: u64,
    target: BinTarget,
    seed: [u8; 32],
) -> Result<SpineSheetpanCheckpoint, SpineSheetpanError> {
    if nft_state_digest(&tree.root(), tree.next_free_idx()) != pre.nft_state {
        return Err(SpineSheetpanError::TreeNotAtCursor);
    }
    let spine_height = pre.spine_height.checked_add(1).ok_or(SpineSheetpanError::Overflow)?;
    let owed = pre.pending_fee.checked_add(fee_burned).ok_or(SpineSheetpanError::Overflow)?;
    let params = spine_receipt_params(native_asset);
    let mut net = pre.net;
    let mut blocks = Vec::with_capacity(SheetpanCursor::blocks_for(sorted_nullifiers.len()) as usize);
    for (i, chunk) in sorted_nullifiers.chunks(BATCH_LANES).enumerate() {
        let receipts: Vec<BushelReceipt> = chunk
            .iter()
            .enumerate()
            .map(|(j, nf)| BushelReceipt {
                nullifier: *nf,
                asset_id: native_asset,
                era,
                amt_in: if i == 0 && j == 0 { owed } else { 0 },
                ..BushelReceipt::default()
            })
            .collect();
        let height = pre.next_block.checked_add(i as u64).ok_or(SpineSheetpanError::Overflow)?;
        let block_seed: [u8; 32] = digest50_framed(b"panzk-zkvm/spine-sheetpan/seed/v1", &[&seed, &(i as u64).to_le_bytes()])
            [..32]
            .try_into()
            .expect("32 of 50 bytes");
        let block = apply_and_prove_sheetpan_nft_block(height, &params, net, tree, &receipts, target, block_seed)
            .map_err(|e| SpineSheetpanError::Proof { block: i, reason: format!("{e:?}") })?;
        net = block.stmt.post_net;
        blocks.push(block);
    }
    Ok(SpineSheetpanCheckpoint { spine_height, fee_burned, blocks })
}

/// Verify `checkpoint` as the step of `pre` for a spine whose native asset is `native_asset`,
/// and return the cursor after it.
pub fn verify_spine_sheetpan_checkpoint(
    pre: &SheetpanCursor,
    native_asset: u64,
    checkpoint: &SpineSheetpanCheckpoint,
    target: BinTarget,
) -> Result<SheetpanCursor, SpineSheetpanError> {
    let expected = pre.spine_height.checked_add(1).ok_or(SpineSheetpanError::Overflow)?;
    if checkpoint.spine_height != expected {
        return Err(SpineSheetpanError::WrongSpineHeight { expected, got: checkpoint.spine_height });
    }
    let owed = pre.pending_fee.checked_add(checkpoint.fee_burned).ok_or(SpineSheetpanError::Overflow)?;
    let (mut net, mut nft_state, mut nullifiers) = (pre.net, pre.nft_state, 0usize);
    let last = checkpoint.blocks.len().saturating_sub(1);
    for (i, block) in checkpoint.blocks.iter().enumerate() {
        let st = &block.stmt;
        let broken = |what| Err(SpineSheetpanError::BrokenChain { block: i, what });
        if Some(st.height) != pre.next_block.checked_add(i as u64) {
            return broken("height");
        }
        if st.asset_id != native_asset || st.anchor_era != SHEETPAN_SPINE_ANCHOR_ERA {
            return broken("asset or anchor era");
        }
        if st.pre_net != net || st.pre_nft_state != nft_state {
            return broken("balance or tree state");
        }
        if i < last && st.nullifiers.len() != BATCH_LANES {
            return broken("a block before the last is not full");
        }
        verify_sheetpan_nft_block(block, target)
            .map_err(|e| SpineSheetpanError::Proof { block: i, reason: format!("{e:?}") })?;
        net = st.post_net;
        nft_state = st.post_nft_state;
        nullifiers += st.nullifiers.len();
    }
    let proved = net.checked_sub(pre.net).ok_or(SpineSheetpanError::Overflow)?;
    if !checkpoint.blocks.is_empty() && proved != owed {
        return Err(SpineSheetpanError::FeeNotTakenIn { owed, proved });
    }
    pre.advance(checkpoint.fee_burned, nullifiers, nft_state).ok_or(SpineSheetpanError::Overflow)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cursor_owes_fees_until_a_block_inserts_and_round_trips() {
        let tree = SortedGapTree::new(4).unwrap();
        let g = SheetpanCursor::genesis(&tree.root(), tree.next_free_idx());
        let quiet = g.advance(7, 0, g.nft_state).unwrap();
        assert_eq!((quiet.spine_height, quiet.next_block, quiet.net, quiet.pending_fee), (1, 0, 0, 7));
        let busy = quiet.advance(5, BATCH_LANES + 1, [3; 50]).unwrap();
        assert_eq!((busy.spine_height, busy.next_block, busy.net, busy.pending_fee), (2, 2, 12, 0));
        assert_eq!(SheetpanCursor::from_bytes(&busy.to_bytes()), Some(busy));
        assert_eq!(g.advance(u64::MAX, 1, g.nft_state).and_then(|c| c.advance(1, 0, g.nft_state)).map(|c| c.pending_fee), Some(1));
        assert!(SheetpanCursor { net: u64::MAX, ..g }.advance(1, 1, g.nft_state).is_none());
    }

    #[test]
    fn an_empty_checkpoint_only_moves_the_owed_fee() {
        let tree = SortedGapTree::new(4).unwrap();
        let g = SheetpanCursor::genesis(&tree.root(), tree.next_free_idx());
        let ck = SpineSheetpanCheckpoint { spine_height: 1, fee_burned: 9, blocks: Vec::new() };
        assert_eq!(SpineSheetpanCheckpoint::from_bytes(&ck.to_bytes()), Some(ck.clone()));
        let post = verify_spine_sheetpan_checkpoint(&g, 1, &ck, BinTarget::Classical128).unwrap();
        assert_eq!(post, g.advance(9, 0, g.nft_state).unwrap());
        let skipped = SpineSheetpanCheckpoint { spine_height: 2, ..ck };
        assert_eq!(
            verify_spine_sheetpan_checkpoint(&g, 1, &skipped, BinTarget::Classical128),
            Err(SpineSheetpanError::WrongSpineHeight { expected: 1, got: 2 })
        );
    }
}
