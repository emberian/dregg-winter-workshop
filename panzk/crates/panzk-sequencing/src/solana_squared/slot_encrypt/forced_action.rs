// SPDX-License-Identifier: AGPL-3.0-or-later
//! An untimed epoch entry with a detached body. Post two opaque kind-3
//! records, then the normal epoch envelope. Its 97-byte plaintext binds the
//! two hashes in ciphertext order. Records may arrive in either order. Only that last record needs a quorum, and
//! neither the order nor any chain value is public before it opens.
//!
//! A one-time signature alone takes 4440 bytes. Both actions have the same
//! padded ciphertext length, including when the exit names a last slot.

use super::*;

const PART: &[u8; 8] = b"SSQACTP1";
const BODY: usize = 4624;
pub const PART_BYTES: usize = PART.len() + (BODY + 16) / 2;
pub const CAPSULE_BYTES: usize = 1 + 32 + 2 * 32;
const _: () = assert!(PART_BYTES <= MAX_PAYLOAD && CAPSULE_BYTES <= L1EpochEnvelope::MAX_PLAINTEXT);

pub fn is_part(b: &[u8]) -> bool {
    b.len() == PART_BYTES && b.starts_with(PART)
}

pub fn is_capsule(b: &[u8]) -> bool {
    b.len() == CAPSULE_BYTES && b[0] == 1
}

/// Framing only. Signature checks belong to the ledger.
pub fn is_action(b: &[u8]) -> bool {
    matches!((b.get(..2), b.len()), (Some([1, 1]), 4507) | (Some([1, 2]), 4602) | (Some([1, 3]), 4610))
}

pub fn part_hash(b: &[u8]) -> Hash {
    Keccak256::digest(b).into()
}

/// Use a fresh random seed as for a single epoch envelope. The two parts
/// precede the sealed key in L1 order, even across batch boundaries.
pub fn seal(
    pk: &L1EpochPublicKey, vault: &Hash, action: &[u8], seed: &Hash,
) -> Result<[Vec<u8>; 3], L1EnvelopeError> {
    if !is_action(action) {
        return Err(Void);
    }
    let mut capsule = Zeroizing::new([0u8; CAPSULE_BYTES]);
    capsule[0] = 1;
    xof(&[b"SSQACTK1", seed, vault, &pk.key_hash(), action]).read(&mut capsule[1..33]);
    let mut body = Zeroizing::new(vec![0; BODY]);
    body[..2].copy_from_slice(&(action.len() as u16).to_le_bytes());
    body[2..2 + action.len()].copy_from_slice(action);
    // One derived key per body, with the vault as associated data.
    let cipher = ChaCha20Poly1305::new_from_slice(&capsule[1..33]).map_err(|_| Void)?;
    let tag = cipher.encrypt_in_place_detached(&Nonce::default(), vault, &mut body).map_err(|_| Void)?;
    body.extend_from_slice(&tag);
    let (a, b) = body.split_at(PART_BYTES - PART.len());
    let a = [PART.as_slice(), a].concat();
    let b = [PART.as_slice(), b].concat();
    capsule[33..65].copy_from_slice(&part_hash(&a));
    capsule[65..].copy_from_slice(&part_hash(&b));
    let envelope = seal_l1_epoch_envelope(pk, vault, &capsule[..], seed)?;
    Ok([a, b, envelope.to_bytes()])
}

/// Retrieve only from the consumed prefix of this vault. The caller still
/// checks the full action signature against the current ledger.
pub fn open<'a>(vault: &Hash, capsule: &[u8], get: impl Fn(&Hash) -> Option<&'a [u8]>) -> Option<Vec<u8>> {
    if !is_capsule(capsule) || capsule[33..65] == capsule[65..] {
        return None;
    }
    let mut body = Vec::with_capacity(BODY + 16);
    for h in capsule[33..].as_chunks::<32>().0 {
        let part = get(h)?;
        if !is_part(part) || part_hash(part) != *h {
            return None;
        }
        body.extend_from_slice(&part[PART.len()..]);
    }
    let (clear, tag) = body.split_at_mut(BODY);
    ChaCha20Poly1305::new_from_slice(&capsule[1..33]).ok()?
        .decrypt_in_place_detached(&Nonce::default(), vault, clear, (&*tag).into()).ok()?;
    let n = u16::from_le_bytes(*clear.first_chunk()?) as usize;
    let (action, pad) = clear[2..].split_at_checked(n)?;
    (is_action(action) && pad.iter().all(|&b| b == 0)).then(|| action.to_vec())
}
