// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Chain publication of the discovery frames a `DRGPOOL5` `memo_hash` binds (opcodes `122`,
//! `123`), and the leaf event every `DRGPOOL5` append logs.
//!
//! A JoinSplit or spend proof binds `memo_hash = pool5_joinsplit_memo_hash(frames)`, but two
//! `2,136 B` frames do not fit beside the proof's instruction. A writer stages the hash preimage
//! `"DRGJS5/MEMO/v1" || count_le4 || (len_le4 || frame)*` in a buffer PDA
//! `[SEED_POOL5_MEMO, pool_id, writer, memo_hash]` with [`ix::WRITE_POOL5_MEMO`] chunks. Then
//! [`ix::PUBLISH_POOL5_MEMO`] hashes the staged preimage, requires `memo_hash`, logs
//! `[POOL5_MEMO_EVENT_TAG, memo_hash, content]` with `sol_log_data` and closes the buffer to the
//! writer. The frames then stay in that transaction's log messages, readable from any RPC with
//! transaction history, and the program has checked that they hash to `memo_hash`.
//!
//! The publish instruction lists the pool account read-only, so a publication appears in the
//! pool's own signature history beside the append it describes. Only the buffer's writer can
//! write it: the writer key is a seed, so nobody can occupy another writer's buffer.
//!
//! Every `DRGPOOL5` append logs `[POOL5_LEAF_EVENT_TAG, leaf_index_le4, commitment]` and every
//! spent nullifier marker `[POOL5_NULLIFIER_EVENT_TAG, nullifier]`, so a reader of the pool's
//! transactions recovers each leaf at its index and the spent set without decoding the
//! instruction that made them.

/// Opcodes.
pub mod ix {
    /// Create (at offset 0 of an empty buffer) and fill a memo buffer.
    pub const WRITE_POOL5_MEMO: u8 = 122;
    /// Check, log and close a full memo buffer.
    pub const PUBLISH_POOL5_MEMO: u8 = 123;
}

/// Account positions.
pub mod accounts {
    pub const WRITE_LEN: usize = 3;
    pub const WRITE_WRITER: usize = 0;
    pub const WRITE_BUFFER: usize = 1;
    pub const WRITE_SYSTEM: usize = 2;
    pub const PUBLISH_LEN: usize = 3;
    pub const PUBLISH_WRITER: usize = 0;
    pub const PUBLISH_BUFFER: usize = 1;
    pub const PUBLISH_POOL5: usize = 2;
}

pub const SEED_POOL5_MEMO: &[u8] = b"pool5_memo";
/// Discriminator of a staged memo buffer.
pub const POOL5_MEMO_BUFFER_DISC: [u8; 8] = *b"DRGMEMB1";
/// `sol_log_data` tag of a published memo: `[tag, memo_hash, content]`.
pub const POOL5_MEMO_EVENT_TAG: &[u8; 8] = b"DRGMEMO1";
/// `sol_log_data` tag of one `DRGPOOL5` append: `[tag, leaf_index_le4, commitment]`.
pub const POOL5_LEAF_EVENT_TAG: &[u8; 8] = b"DRGLEAF1";
/// `sol_log_data` tag of one spent `DRGPOOL5` nullifier marker: `[tag, nullifier]`.
pub const POOL5_NULLIFIER_EVENT_TAG: &[u8; 8] = b"DRGNULL1";

/// Buffer layout: `disc (8) || content_len_le4 (4) || "DRGJS5/MEMO/v1" (14) || content`.
pub const TAGGED_OFFSET: usize = 12;
pub const CONTENT_OFFSET: usize = TAGGED_OFFSET + crate::pool5_joinsplit::POOL5_JS_MEMO_TAG.len();
/// Largest content a buffer created by one `create_account` CPI can hold.
pub const MAX_CONTENT_LEN: usize = 10_240 - CONTENT_OFFSET;
/// `pool_id || memo_hash || content_len_le4 || offset_le4` before the chunk.
pub const WRITE_HEADER_LEN: usize = 32 + 32 + 4 + 4;
/// A chunk that keeps a write with a compute-budget instruction inside a `1,232 B` legacy
/// transaction.
pub const MAX_WRITE_CHUNK: usize = 850;
/// A chunk that keeps a write inside a `4,096 B` v1 transaction; two frames take two writes.
pub const V1_WRITE_CHUNK: usize = 3_600;

/// Total buffer size for `content_len` bytes of content.
pub const fn buffer_len(content_len: usize) -> usize {
    CONTENT_OFFSET + content_len
}

/// `WRITE_POOL5_MEMO` body after the opcode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WritePool5MemoArgs<'a> {
    pub pool_id: [u8; 32],
    pub memo_hash: [u8; 32],
    pub content_len: u32,
    pub offset: u32,
    pub chunk: &'a [u8],
}

impl<'a> WritePool5MemoArgs<'a> {
    /// Decode and check that the chunk lies inside a nonempty content of allowed size.
    pub fn decode(body: &'a [u8]) -> Option<Self> {
        if body.len() <= WRITE_HEADER_LEN {
            return None;
        }
        let a32 = |at: usize| -> [u8; 32] { body[at..at + 32].try_into().unwrap() };
        let u32_at = |at: usize| u32::from_le_bytes(body[at..at + 4].try_into().unwrap());
        let args = Self {
            pool_id: a32(0),
            memo_hash: a32(32),
            content_len: u32_at(64),
            offset: u32_at(68),
            chunk: &body[WRITE_HEADER_LEN..],
        };
        let end = (args.offset as usize).checked_add(args.chunk.len())?;
        if args.content_len == 0 || args.content_len as usize > MAX_CONTENT_LEN || end > args.content_len as usize {
            return None;
        }
        Some(args)
    }

    #[cfg(feature = "alloc")]
    pub fn encode(&self) -> alloc::vec::Vec<u8> {
        let mut out = alloc::vec::Vec::with_capacity(1 + WRITE_HEADER_LEN + self.chunk.len());
        out.push(ix::WRITE_POOL5_MEMO);
        out.extend_from_slice(&self.pool_id);
        out.extend_from_slice(&self.memo_hash);
        out.extend_from_slice(&self.content_len.to_le_bytes());
        out.extend_from_slice(&self.offset.to_le_bytes());
        out.extend_from_slice(self.chunk);
        out
    }
}

/// `PUBLISH_POOL5_MEMO` body after the opcode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PublishPool5MemoArgs {
    pub pool_id: [u8; 32],
    pub memo_hash: [u8; 32],
}

impl PublishPool5MemoArgs {
    pub const BODY_LEN: usize = 64;

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        Some(Self { pool_id: body[..32].try_into().ok()?, memo_hash: body[32..].try_into().ok()? })
    }

    pub fn encode_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut out = [0u8; 1 + Self::BODY_LEN];
        out[0] = ix::PUBLISH_POOL5_MEMO;
        out[1..33].copy_from_slice(&self.pool_id);
        out[33..].copy_from_slice(&self.memo_hash);
        out
    }
}

/// Hash of a staged buffer's tagged region (`"DRGJS5/MEMO/v1" || content`). Equal to
/// [`crate::pool5_joinsplit::pool5_joinsplit_memo_hash`] of the frames the content packs.
pub fn tagged_memo_hash(tagged: &[u8]) -> [u8; 32] {
    crate::anon_pool::keccak256_hash(tagged)
}

/// `count_le4 || (len_le4 || frame)*`: the content a buffer stages for `frames`.
#[cfg(feature = "alloc")]
pub fn memo_content(frames: &[&[u8]]) -> alloc::vec::Vec<u8> {
    let mut out = alloc::vec::Vec::with_capacity(4 + frames.iter().map(|f| 4 + f.len()).sum::<usize>());
    out.extend_from_slice(&(frames.len() as u32).to_le_bytes());
    for frame in frames {
        out.extend_from_slice(&(frame.len() as u32).to_le_bytes());
        out.extend_from_slice(frame);
    }
    out
}

/// Split published content back into its frames; `None` unless it parses exactly.
#[cfg(feature = "alloc")]
pub fn content_frames(content: &[u8]) -> Option<alloc::vec::Vec<&[u8]>> {
    let (count, mut rest) = content.split_first_chunk::<4>()?;
    let count = u32::from_le_bytes(*count) as usize;
    if count == 0 || count > rest.len() / 4 {
        return None;
    }
    let mut frames = alloc::vec::Vec::with_capacity(count);
    for _ in 0..count {
        let (len, tail) = rest.split_first_chunk::<4>()?;
        let len = u32::from_le_bytes(*len) as usize;
        if tail.len() < len {
            return None;
        }
        let (frame, tail) = tail.split_at(len);
        frames.push(frame);
        rest = tail;
    }
    rest.is_empty().then_some(frames)
}

/// The `(offset, chunk)` writes of at most `size` bytes that stage `content`, in order.
pub fn write_chunks(content: &[u8], size: usize) -> impl Iterator<Item = (u32, &[u8])> {
    content.chunks(size).enumerate().map(move |(i, c)| ((i * size) as u32, c))
}

#[cfg(all(test, feature = "alloc"))]
mod tests {
    use super::*;
    use crate::pool5_joinsplit::{pool5_joinsplit_memo_hash, POOL5_JS_MEMO_TAG};

    #[test]
    fn staged_content_hashes_to_the_joinsplit_memo_hash() {
        let frames: [&[u8]; 2] = [&[7u8; 2136], &[9u8; 2136]];
        let content = memo_content(&frames);
        let mut tagged = POOL5_JS_MEMO_TAG.to_vec();
        tagged.extend_from_slice(&content);
        assert_eq!(tagged_memo_hash(&tagged), pool5_joinsplit_memo_hash(&frames));
        assert_eq!(content_frames(&content).unwrap(), frames);
        assert!(content_frames(&content[..content.len() - 1]).is_none());
        let mut staged = alloc::vec![0u8; content.len()];
        for (offset, chunk) in write_chunks(&content, MAX_WRITE_CHUNK) {
            assert!(chunk.len() <= MAX_WRITE_CHUNK);
            staged[offset as usize..offset as usize + chunk.len()].copy_from_slice(chunk);
        }
        assert_eq!(staged, content);
    }

    #[test]
    fn write_bodies_round_trip_and_stay_inside_the_content() {
        let chunk = [5u8; 10];
        let args = WritePool5MemoArgs { pool_id: [1; 32], memo_hash: [2; 32], content_len: 20, offset: 10, chunk: &chunk };
        let raw = args.encode();
        assert_eq!(raw[0], ix::WRITE_POOL5_MEMO);
        assert_eq!(WritePool5MemoArgs::decode(&raw[1..]), Some(args));
        let past = WritePool5MemoArgs { offset: 11, ..args }.encode();
        assert_eq!(WritePool5MemoArgs::decode(&past[1..]), None);
        let empty = WritePool5MemoArgs { content_len: 0, offset: 0, ..args }.encode();
        assert_eq!(WritePool5MemoArgs::decode(&empty[1..]), None);
        let publish = PublishPool5MemoArgs { pool_id: [1; 32], memo_hash: [2; 32] };
        assert_eq!(PublishPool5MemoArgs::decode(&publish.encode_bytes()[1..]), Some(publish));
    }
}
