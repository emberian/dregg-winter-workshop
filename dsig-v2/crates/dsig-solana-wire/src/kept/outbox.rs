// SPDX-License-Identifier: AGPL-3.0-or-later
//! Claim data from a V3 outbox extended with the ordered exit bodies.
//! The existing header-only vault does not emit this extension. The caller
//! authenticates the outbox address and owner for the vault and batch.
//! The Merkle tree itself includes the vault and index but no batch number.

use alloc::vec::Vec;
use crate::bridge_vault::{
    BatchOutboxV3, CLAIM_EXIT_V3_IX_LEN, ExitV3, OUTBOX_V3_LEN, encode_claim_exit_v3, exit_v3_proof,
};
use crate::keccak::{Digest, Keccak256Oracle};

pub const EXIT_BODY: usize = 112;
/// A single creation instruction can allocate 10,240 bytes, including the header.
pub const MAX_BODIES: usize = (10_240 - OUTBOX_V3_LEN) / EXIT_BODY;

/// The bytes of an exit after its index in its leaf, as `OP_CLAIM_EXIT`'s data has them from byte 17.
pub fn exit_body(x: &ExitV3) -> [u8; EXIT_BODY] {
    let mut b = [0; EXIT_BODY];
    b[..32].copy_from_slice(&x.mint);
    b[32..40].copy_from_slice(&x.amount.to_le_bytes());
    b[40..48].copy_from_slice(&x.decimals.to_le_bytes());
    b[48..80].copy_from_slice(&x.recipient);
    b[80..].copy_from_slice(&x.call_hash);
    b
}

pub fn exit_of_body(b: &[u8; EXIT_BODY]) -> ExitV3 {
    let w = |i: usize| u64::from_le_bytes(b[i..i + 8].try_into().expect("8 bytes"));
    ExitV3 {
        mint: b[..32].try_into().expect("32"),
        amount: w(32),
        decimals: w(40),
        recipient: b[48..80].try_into().expect("32"),
        call_hash: b[80..].try_into().expect("32"),
    }
}

/// Rebuild a single unclaimed exit and its eleven siblings. Only the
/// exact body count and a proof matching the authenticated header pass.
pub fn claim_from_outbox(
    h: &impl Keccak256Oracle,
    vault: &Digest,
    batch_seq: u64,
    outbox: &[u8],
    index: usize,
) -> Option<[u8; CLAIM_EXIT_V3_IX_LEN]> {
    let (header, bodies) = outbox.split_first_chunk::<OUTBOX_V3_LEN>()?;
    let header = BatchOutboxV3::from_bytes(header)?;
    let count = usize::try_from(header.exits_count).ok()?;
    if count > MAX_BODIES || index >= count || bodies.len() != count * EXIT_BODY || header.is_claimed(index) {
        return None;
    }
    let claimed = (0..count).filter(|&i| header.is_claimed(i)).count() as u64;
    let bits: u64 = header.claimed_bitmap.iter().map(|x| u64::from(x.count_ones())).sum();
    if claimed != header.claimed_count || bits != claimed {
        return None;
    }
    let exits: Vec<_> = bodies.chunks_exact(EXIT_BODY).map(|b| exit_of_body(b.try_into().expect("one exit"))).collect();
    let (root, path) = exit_v3_proof(h, vault, &exits, index);
    (root == header.exits_merkle_root).then(|| encode_claim_exit_v3(batch_seq, index as u64, &exits[index], &path))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bridge_vault::{EXIT_V3_DEPTH, exit_v3_leaf, exit_v3_root, exit_v3_root_of_path};
    use crate::keccak::HostKeccak256 as H;
    const VAULT: Digest = [8; 32];

    fn fixture(n: usize) -> (Vec<ExitV3>, Vec<u8>) {
        let exits: Vec<_> = (0..n).map(|i| ExitV3 {
            mint: [i as u8; 32], amount: i as u64 + 7, decimals: (i % 9) as u64,
            recipient: [i as u8 + 1; 32], call_hash: [i as u8 + 2; 32],
        }).collect();
        let header = BatchOutboxV3 {
            exits_merkle_root: exit_v3_root(&H, &VAULT, &exits), opener: [2; 32],
            exits_count: n as u64, claimed_count: 0, claimed_bitmap: [0; 256],
        };
        let mut data = header.to_bytes().to_vec();
        data.extend(exits.iter().flat_map(exit_body));
        (exits, data)
    }

    #[test]
    fn the_retained_bodies_supply_the_claim_and_path() {
        assert_eq!(MAX_BODIES, 88);
        for n in [1, 3, MAX_BODIES] {
            let (xs, data) = fixture(n);
            for i in [0, n / 2, n - 1] {
                let claim = claim_from_outbox(&H, &VAULT, 42, &data, i).unwrap();
                assert_eq!(&claim[1..9], &42u64.to_le_bytes());
                assert_eq!(&claim[9..17], &(i as u64).to_le_bytes());
                assert_eq!(&claim[17..129], &exit_body(&xs[i]));
                let path: [Digest; EXIT_V3_DEPTH] = core::array::from_fn(|j| claim[129 + 32*j..][..32].try_into().unwrap());
                let leaf = exit_v3_leaf(&H, &VAULT, i as u64, &xs[i]);
                assert_eq!(&exit_v3_root_of_path(&H, leaf, i as u64, &path), &data[8..40]);
            }
        }
    }

    #[test]
    fn the_claim_requires_the_whole_outbox_and_a_live_index() {
        let (_, mut data) = fixture(3);
        let claim = |b: &[u8], i| claim_from_outbox(&H, &VAULT, 42, b, i);
        assert!(claim(&data, 3).is_none());
        assert!(claim(&data, usize::MAX).is_none());
        assert!(claim(&fixture(0).1, 0).is_none());
        assert!(claim(&fixture(MAX_BODIES + 1).1, 0).is_none());
        assert!(claim(&data[..OUTBOX_V3_LEN], 0).is_none());
        assert!(claim(&data[..data.len()-1], 0).is_none());
        assert!(claim_from_outbox(&H, &[9; 32], 42, &data, 0).is_none());
        for pos in [0, 8, 72, 80, 88, OUTBOX_V3_LEN, data.len()-1] {
            data[pos] ^= 1;
            assert!(claim(&data, 1).is_none());
            data[pos] ^= 1;
        }
        data[80] = 1;
        data[88] = 2;
        assert!(claim(&data, 1).is_none());
        assert!(claim(&data, 2).is_some());
        data[88] = 8;
        assert!(claim(&data, 2).is_none());
        data[72..80].fill(255);
        assert!(claim(&data, 0).is_none());
        data[72..80].copy_from_slice(&3u64.to_le_bytes());
        data[88] = 2;
        data.push(0);
        assert!(claim(&data, 2).is_none());
    }
}
