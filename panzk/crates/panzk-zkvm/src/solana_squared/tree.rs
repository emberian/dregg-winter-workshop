// SPDX-License-Identifier: AGPL-3.0-or-later
//! The map from accounts to values under one BLAKE3 root ([`panzk_unimodular_clearing::trie`]), and its hash as a vault on Solana has it.

pub use panzk_unimodular_clearing::trie::{Hash, Trie, value_hash};

/// BLAKE3 as a vault on Solana has it, for whoever reads this map as the vault does (`dsig_solana_wire::note_out`).
#[derive(Clone, Copy, Debug, Default)]
pub struct HostBlake3;

impl dsig_solana_wire::note_out::Blake3 for HostBlake3 {
    fn blake3(&self, parts: &[&[u8]]) -> Hash {
        let mut h = blake3::Hasher::new();
        parts.iter().for_each(|p| {
            h.update(p);
        });
        *h.finalize().as_bytes()
    }
}

#[cfg(test)]
mod tests {
    /// The vault has no syscall for this hash and computes it.
    #[test]
    fn the_vaults_blake3_is_blake3() {
        let b: Vec<u8> = (0..1025u32).map(|i| (i % 251) as u8).collect();
        for len in 0..=1024 {
            for cut in [0, 8, 40, 64, 65, len / 2, len].map(|c| c.min(len)) {
                assert_eq!(dsig_solana_wire::blake3::hash(&[&b[..cut], &b[cut..len]]), Some(*blake3::hash(&b[..len]).as_bytes()), "{len} bytes, cut at {cut}");
            }
        }
        assert_eq!(dsig_solana_wire::blake3::hash(&[&b]), None);
    }
}
