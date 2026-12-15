//! Placement-independent discovery for two standard JoinSplit outputs.
//!
//! Seal the ordered output commitments, destination tree, slot and scope.
//! The existing JoinSplit memo hash covers both complete framed ciphertexts.
//! Their leaf indices only become known at append. Check both paths against
//! the recipient's trusted snapshot before deriving either nullifier.
//! Other discovery formats (deposits, typed orders, EVM) remain separate.

use crate::{
    pool5::{DrgPool5Note, POOL5_NOTE_PREIMAGE_LEN},
    pool5_joinsplit::pool5_joinsplit_memo_hash,
    pool_spend::{quad_path_root, QuadStep},
};
use alloc::vec::Vec;
use zeroize::Zeroizing;

pub const V3_MAGIC: &[u8; 8] = b"DRGJSM03";
pub const V3_FRAME_LEN: usize = 10 + 2126;
pub const TREE_POOL5_L1: u8 = 0;
pub const TREE_LAYERLESS_SPINE: u8 = 1;
const PAYLOAD_MAGIC: &[u8; 8] = b"DRGPM5\x03\0";
const PAYLOAD_LEN: usize = 8 + 32 + 2 + 64 + POOL5_NOTE_PREIMAGE_LEN;

/// Check public routing and one canonical 512-byte DRGDISC2 bucket.
/// The relay checks framing only. The recipient authenticates the plaintext.
pub fn v3_envelope(raw: &[u8], tree: u8, slot: u8) -> Option<&[u8]> {
    if tree > TREE_LAYERLESS_SPINE
        || slot > 1
        || raw.len() != V3_FRAME_LEN
        || &raw[..8] != V3_MAGIC
        || raw[8..10] != [tree, slot]
        || &raw[10..18] != b"DRGDISC2"
        || raw[V3_FRAME_LEN - 516..V3_FRAME_LEN - 512] != 512u32.to_le_bytes()
    {
        return None;
    }
    Some(&raw[10..])
}

pub fn frame_v3(envelope: &[u8], tree: u8, slot: u8) -> Option<Vec<u8>> {
    let mut raw = Vec::with_capacity(V3_FRAME_LEN);
    raw.extend_from_slice(V3_MAGIC);
    raw.extend_from_slice(&[tree, slot]);
    raw.extend_from_slice(envelope);
    v3_envelope(&raw, tree, slot)?;
    Some(raw)
}

/// Only the chosen note's preimage goes to its recipient.
pub fn v3_plaintext(
    scope: &[u8; 32],
    notes: &[DrgPool5Note; 2],
    tree: u8,
    slot: u8,
) -> Option<Zeroizing<Vec<u8>>> {
    if tree > TREE_LAYERLESS_SPINE || slot > 1 || !notes.iter().all(DrgPool5Note::is_standard) {
        return None;
    }
    let mut pt = Zeroizing::new(Vec::with_capacity(PAYLOAD_LEN));
    pt.extend_from_slice(PAYLOAD_MAGIC);
    pt.extend_from_slice(scope);
    pt.extend_from_slice(&[tree, slot]);
    for note in notes {
        pt.extend_from_slice(&note.commitment());
    }
    pt.extend_from_slice(&notes[slot as usize].preimage());
    Some(pt)
}

/// Check a decrypted preimage against an ordered proposal before consenting.
/// This does not establish inclusion or authorize wallet credit. After append
/// use [`open_v3_pair`] against an authenticated root.
pub fn decode_v3_note(
    scope: &[u8; 32],
    tree: u8,
    slot: u8,
    commitments: &[[u8; 32]; 2],
    pt: &[u8],
) -> Option<DrgPool5Note> {
    if tree > TREE_LAYERLESS_SPINE
        || slot > 1
        || pt.len() != PAYLOAD_LEN
        || &pt[..8] != PAYLOAD_MAGIC
        || &pt[8..40] != scope
        || pt[40..42] != [tree, slot]
        || pt[42..74] != commitments[0]
        || pt[74..106] != commitments[1]
    {
        return None;
    }
    let note = DrgPool5Note::from_preimage(pt[106..].try_into().ok()?)?;
    (note.is_standard() && note.commitment() == commitments[slot as usize]).then_some(note)
}

/// Owner-specific KEM and hint filtering remain inside the caller's custody
/// boundary. Each returned tuple is (output slot, absolute position, note).
/// Foreign or undecryptable outputs yield no credit and do not suppress a
/// valid output to a different recipient.
///
/// The caller must authenticate the append record and root for this tree.
/// A Merkle path proves membership relative to that root, not its finality.
/// In particular, a daemon mirror is not proof of settlement on L1.
#[allow(clippy::too_many_arguments)]
pub fn open_v3_pair(
    scope: &[u8; 32],
    tree: u8,
    root: &[u8; 32],
    first_index: u64,
    commitments: &[[u8; 32]; 2],
    paths: [&[QuadStep]; 2],
    memo_hash: &[u8; 32],
    envelopes: [&[u8]; 2],
    mut decrypt: impl FnMut(&[u8]) -> Option<Zeroizing<Vec<u8>>>,
) -> Result<Vec<(usize, u64, DrgPool5Note)>, &'static str> {
    let raw = [
        v3_envelope(envelopes[0], tree, 0).ok_or("invalid output 0 discovery frame")?,
        v3_envelope(envelopes[1], tree, 1).ok_or("invalid output 1 discovery frame")?,
    ];
    if pool5_joinsplit_memo_hash(&envelopes) != *memo_hash {
        return Err("JoinSplit discovery memo hash mismatch");
    }
    let depth = paths[0].len();
    if !(1..=32).contains(&depth) || paths[1].len() != depth {
        return Err("invalid JoinSplit discovery path depth");
    }
    let indices = [
        first_index,
        first_index
            .checked_add(1)
            .ok_or("JoinSplit output index overflow")?,
    ];
    for slot in 0..2 {
        let mut index = indices[slot];
        for step in paths[slot] {
            if step.position != (index & 3) as u8 {
                return Err("JoinSplit path position mismatch");
            }
            index >>= 2;
        }
        if index != 0 || quad_path_root(&commitments[slot], paths[slot]) != *root {
            return Err("JoinSplit discovery inclusion mismatch");
        }
    }
    let mut opened = Vec::new();
    for slot in 0..2 {
        let Some(pt) = decrypt(raw[slot]) else {
            continue;
        };
        if let Some(note) = decode_v3_note(scope, tree, slot as u8, commitments, &pt) {
            opened.push((slot, indices[slot], note));
        }
    }
    Ok(opened)
}
