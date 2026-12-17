//! Ethereum sync-committee BLS verification (min-pk, proof-of-possession suite) for
//! Solana programs, on the SIMD-0388 BLS12-381 syscalls.
//!
//! A sync-committee signature is checked as `e(aggregate, H(m)) = e(g1, signature)`
//! with `H` the RFC 9380 hash to G2 under [`DST`]. Group operations, decompression and
//! the pairing are syscalls (module `ops`); on a native target the same calls go to
//! `solana-bls12-381-syscall`, the implementation behind those syscalls. Hashing to
//! G2 needs square roots and inversions that are too costly on SBF, so the caller
//! supplies a hint string from [`hints`] and [`hash_to_g2`] checks it; each message has
//! exactly one accepted hint string, and the result is RFC 9380's `hash_to_curve`.
//!
//! What a receiver of [`verify`] relies on: every public key was decompressed with
//! [`decompress_g1`] (which checks the subgroup and refuses the identity), and the
//! aggregate is their sum from [`aggregate`]. The signature is decompressed and
//! checked for the subgroup inside [`verify`]; the pairing syscall checks the
//! subgroup of all four of its inputs again.

#![no_std]

#[cfg(test)]
extern crate std;

mod fp;
mod h2c;
mod ops;
#[cfg(test)]
mod tests;

#[cfg(not(target_os = "solana"))]
pub use h2c::hints;
pub use h2c::{hash_to_g2, DST, HINT_BYTES};

/// A G1 point, affine and uncompressed: `x || y`, each 48 bytes big-endian (the
/// SIMD-0388 `PodG1Point` big-endian layout; the identity is `0x40` then zeros).
pub type G1 = [u8; 96];
/// A G2 point, affine and uncompressed: `x || y`, each an `Fp2` as `c1 || c0`.
pub type G2 = [u8; 192];

/// The negation of the G1 generator.
const NEG_G1_GENERATOR: G1 = [
    0x17, 0xf1, 0xd3, 0xa7, 0x31, 0x97, 0xd7, 0x94, 0x26, 0x95, 0x63, 0x8c, 0x4f, 0xa9, 0xac, 0x0f,
    0xc3, 0x68, 0x8c, 0x4f, 0x97, 0x74, 0xb9, 0x05, 0xa1, 0x4e, 0x3a, 0x3f, 0x17, 0x1b, 0xac, 0x58,
    0x6c, 0x55, 0xe8, 0x3f, 0xf9, 0x7a, 0x1a, 0xef, 0xfb, 0x3a, 0xf0, 0x0a, 0xdb, 0x22, 0xc6, 0xbb,
    0x11, 0x4d, 0x1d, 0x68, 0x55, 0xd5, 0x45, 0xa8, 0xaa, 0x7d, 0x76, 0xc8, 0xcf, 0x2e, 0x21, 0xf2,
    0x67, 0x81, 0x6a, 0xef, 0x1d, 0xb5, 0x07, 0xc9, 0x66, 0x55, 0xb9, 0xd5, 0xca, 0xac, 0x42, 0x36,
    0x4e, 0x6f, 0x38, 0xba, 0x0e, 0xcb, 0x75, 0x1b, 0xad, 0x54, 0xdc, 0xd6, 0xb9, 0x39, 0xc2, 0xca,
];

fn is_identity(p: &[u8]) -> bool {
    p[0] & 0x40 != 0
}

/// A 48-byte compressed public key as an affine G1 point: one decompression syscall,
/// which checks the field, the curve and the subgroup. The identity is refused, as
/// in the IETF BLS `KeyValidate`.
pub fn decompress_g1(compressed: &[u8; 48]) -> Option<G1> {
    let p = ops::g1_decompress(compressed)?;
    (!is_identity(&p)).then_some(p)
}

/// Sum of the given affine points (None on any invalid point or an empty input).
/// Each addition checks the field and the curve, not the subgroup: the points are
/// expected to come from [`decompress_g1`].
pub fn aggregate<'a>(points: impl IntoIterator<Item = &'a G1>) -> Option<G1> {
    let mut it = points.into_iter();
    let first = it.next()?;
    // Adding the identity checks the first point's encoding and curve equation too.
    let mut identity = [0u8; 96];
    identity[0] = 0x40;
    let mut acc = ops::g1_add(first, &identity)?;
    for p in it {
        acc = ops::g1_add(&acc, p)?;
    }
    Some(acc)
}

/// e(aggregate, H(message)) == e(G1 generator, signature), signature 96-byte compressed G2,
/// decompressed and subgroup-checked by syscall. False on any failure, including an
/// identity aggregate (IETF BLS `KeyValidate`).
pub fn verify(
    aggregate: &G1,
    message: &[u8; 32],
    hints: &[u8; HINT_BYTES],
    signature: &[u8; 96],
) -> bool {
    if is_identity(aggregate) {
        return false;
    }
    let Some(sig) = ops::g2_decompress(signature) else {
        return false;
    };
    let Some(h) = hash_to_g2(message, hints) else {
        return false;
    };
    let mut gt = [0u8; 576];
    ops::pairing(&[*aggregate, NEG_G1_GENERATOR], &[h, sig], &mut gt) && ops::gt_is_one(&gt)
}
