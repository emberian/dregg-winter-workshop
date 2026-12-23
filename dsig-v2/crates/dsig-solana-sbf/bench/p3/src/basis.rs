// SPDX-License-Identifier: AGPL-3.0-or-later
//! From the polynomial basis of GF(2^64), in which the wire's words are, to the tower that the arithmetic is in.

// gf64_to_wiedemann64(GF2_64(1 << i)) from dsig-binfield/src/tower.rs.
#[rustfmt::skip]
const X_POWERS: [u64; 64] = [
    0x0000000000000001, 0x5b65d4f60d630d1a, 0x65a2ed2e35de6562, 0x25d0b75dcd420392,
    0x565f56367a7eab3a, 0x08412cc7a8e2edc4, 0x2185c8cc09639e01, 0xaa33f1afcf630668,
    0x53b7dbdea5accb72, 0x1b3e39e97a563c52, 0x936ff8706ce9a6ff, 0x1b03a13f762c8012,
    0x471c885cf03ce2e0, 0xbf92bca5f8a2c951, 0xd91feaa929361108, 0xec9b364c79637c00,
    0x9b3d015e8137b3e9, 0x62ad7ffcf6883f67, 0xe3c2b6d40ca626de, 0xe74451f31e385871,
    0xd14062018857f993, 0xcf71a6ceeb9025a7, 0x8a663bd45e461aa4, 0x6e78c5f82a377127,
    0x7882d94af0dd2ba8, 0x6c05244fafb5b46b, 0xbafd76ad144af876, 0x51ab84bd9a92478b,
    0xb5306fbb60975055, 0x634a242741f130e8, 0xf2a0aff31fa11b6f, 0xa6efc052f350a25a,
    0xbda3d9717dc49949, 0x375574138fca4bee, 0x05dd7a86efb14b6e, 0x401d28e18cd69670,
    0x1e9a31335fd3f240, 0xeba85943733c9455, 0xd2cdcca390f7970d, 0xb66f809960a64b91,
    0x0ba4dbcb051e6fa2, 0xbbd960508e33cc68, 0xb134819f0bdc59cf, 0x57b93bc20ace91e4,
    0xe19f9de5514b179c, 0x1a00be8d20e29587, 0xccfb3d66b36a976a, 0x174109125f21ea0f,
    0x07a0cc42d9d572f5, 0xf17408e8dd2972fb, 0x71dad9568e7f5ef5, 0x8b991b5fd417e29e,
    0x2de8f02d14394ca7, 0x609ce8082978e385, 0x3d728e6e8f0f700b, 0x42a88bacfa6bab96,
    0x319871ed4d5b5396, 0xc2d0bcaa0805bee9, 0x1ccb0c96877c68aa, 0x550643e5eddf4232,
    0x86fcf1a7fde31ef7, 0x3435b0622369d0d8, 0x8511ab4966fe7857, 0x8fcfb97d99e6a363,
];

const TABLE_BYTES: usize = 8 * 256 * 8;

const fn byte_table(basis: [u64; 64]) -> [u8; TABLE_BYTES] {
    let mut table = [0; TABLE_BYTES];
    let mut j = 0;
    while j < 8 {
        let mut row = [0u64; 256];
        let mut v = 1usize;
        while v < 256 {
            row[v] = row[v & (v - 1)] ^ basis[8 * j + v.trailing_zeros() as usize];
            let bytes = row[v].to_le_bytes();
            let mut i = 0;
            while i < 8 {
                table[(256 * j + v) * 8 + i] = bytes[i];
                i += 1;
            }
            v += 1;
        }
        j += 1;
    }
    table
}

static TO_TOWER: [u8; TABLE_BYTES] = byte_table(X_POWERS);

/// Map one polynomial-basis word into the tower.
pub fn tower_word(word: u64) -> u64 {
    mult8(word, &TO_TOWER)
}

#[inline(never)]
fn mult8(w: u64, t: &[u8; TABLE_BYTES]) -> u64 {
    let mut sum = 0;
    for (r, byte) in t.as_chunks::<2048>().0.iter().zip(w.to_le_bytes()) {
        sum ^= u64::from_le_bytes(r.as_chunks::<8>().0[byte as usize]);
    }
    sum
}
