//! Word-based proof ports from `PanZk.ZkLean.SemVmBook.drglinkBusCommit48`.
//! The three one-block hashes below are also evaluated in the RV64 and
//! `.zolean` circuits. Byte-stream delivery envelopes use a separate encoding.

use crate::keccak::{Digest48, keccak_p12};

pub const DOM_DRGLINK_A: u64 = u64::from_le_bytes(*b"DRGLINK/");
pub const DOM_DRGLINK_B: u64 = u64::from_le_bytes(*b"BUS/v1\0\0");

/// Single-block TurboSHAKE256 with domain 0x1f and 64 input bytes.
#[inline]
pub fn ts12_words(inputs: [u64; 8]) -> [u64; 4] {
    let mut st = [0u64; 25];
    st[..8].copy_from_slice(&inputs);
    st[8] = 0x1f;
    st[16] = 1u64 << 63;
    keccak_p12(&mut st);
    [st[0], st[1], st[2], st[3]]
}

#[inline]
pub fn words_to_digest48(words: [u64; 6]) -> Digest48 {
    let mut out = [0; 48];
    for (dst, word) in out.chunks_exact_mut(8).zip(words) {
        dst.copy_from_slice(&word.to_le_bytes());
    }
    out
}

#[inline]
pub fn digest48_to_words(digest: &Digest48) -> [u64; 6] {
    core::array::from_fn(|i| u64::from_le_bytes(digest[8 * i..8 * (i + 1)].try_into().unwrap()))
}

/// Salted `DRGLINK/BUS/v1` commitment for a four-word payload and six-word output.
/// The output width is part of the first block, so a 256-bit port is a distinct hash.
pub fn drglink_bus_commit48(
    schema: u64,
    [a, b, c, d]: [u64; 4],
    [s, t, u, v]: [u64; 4],
) -> Digest48 {
    let [h0, h1, h2, h3] = ts12_words([DOM_DRGLINK_A, DOM_DRGLINK_B, schema, s, t, u, v, 6]);
    let [l0, l1, l2, l3] = ts12_words([h0, h1, h2, h3, a, b, c, d]);
    let [h4, h5, ..] = ts12_words([
        DOM_DRGLINK_A ^ 1,
        schema,
        a ^ s,
        b ^ t,
        c ^ u,
        d ^ v,
        l0,
        l1,
    ]);
    words_to_digest48([l0, l1, l2, l3, h4, h5])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn proof_port_matches_legacy_zolean_rv64_and_interchain() {
        // Frozen before deduplication across all three public entry points.
        let digest = drglink_bus_commit48(
            0x5035_4345_4c4c_0001,
            [0x1234_5678_9abc_def0, u64::MAX, 0, 42],
            [10, 20, 30, 40],
        );
        assert_eq!(
            digest,
            [
                0xc5, 0x5d, 0x2f, 0x51, 0xe4, 0x2b, 0x37, 0x8a, 0xa1, 0x07, 0xaa, 0xd6, 0x98, 0xf6,
                0x7c, 0x03, 0x08, 0xe2, 0x86, 0xdb, 0xd2, 0x3f, 0x76, 0xa2, 0x30, 0x86, 0x22, 0x55,
                0x78, 0xc9, 0xa7, 0xec, 0xdd, 0xe9, 0x5c, 0xbd, 0x88, 0xac, 0x3a, 0xb6, 0xbc, 0x07,
                0xa4, 0x13, 0x18, 0x9d, 0xdc, 0xc5,
            ]
        );
        assert_eq!(words_to_digest48(digest48_to_words(&digest)), digest);
    }
}
