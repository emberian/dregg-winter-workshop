//! The reverse multiplication-friendly embedding the layers pack sixteen instances with.
//!
//! `embed` sends sixteen bits to a binary polynomial of degree at most 23 and is `F_2`-linear;
//! `project` sends a binary polynomial of degree at most 46 to sixteen bits and is `F_2`-linear;
//! and a product of two embeddings projects to the bitwise AND of what they embed:
//!
//! ```text
//!     project(embed(a) * embed(b)) = a & b
//! ```
//!
//! The constants are those of leanVM's Keccak GKR (`crates/verifier/src/keccak.rs`,
//! `RMFE_EMBED` / `RMFE_PROJECT`, after Hashcaster 2's RMFE-in-polynomials packing). Because
//! both maps are linear and the product is bilinear, the identity on the `16 x 16` pairs of unit
//! vectors is the identity everywhere: `Dsig.Piop.KeccakRmfe.project_clmul_embed` proves it for
//! all sixteen-bit `a`, `b` on these constants, and `chi_pack` the per-pack polynomial the layers
//! use; [`tests`] checks the units and random pairs against this file's tables.

/// Instances per pack.
pub const PACK: usize = 16;
/// Bits of an embedding (degree at most 23).
pub const EMBED_BITS: usize = 24;
/// Coefficients of a product of two embeddings (degree at most 46).
pub const PRODUCT_BITS: usize = 2 * EMBED_BITS - 1;

/// `embed` of each unit vector.
pub const EMBED: [u32; PACK] = [
    0x40c50b, 0x7f79f2, 0x4b4e0a, 0x72740c, 0x5357da, 0x1d1c9e, 0x04be6e, 0x785246, 0x097cdc, 0x109e7e, 0x1f1454,
    0x213cfc, 0x4cfcc8, 0x775770, 0x187386, 0x818a16,
];

/// Bit `i` of `project(p)` is the parity of `p & PROJECT[i]`.
pub const PROJECT: [u64; PACK] = [
    0x1,
    0x7fffffffffff,
    0x274e9d3a74e9,
    0x1d3a74e9d3a7,
    0x65cb972e5cb9,
    0x5cb972e5cb97,
    0x6690aec7cd21,
    0x5d8f9a42bb1f,
    0x73485763e690,
    0x3750967c6ea1,
    0x12cf8dd4259f,
    0x1ba84b3e3750,
    0x0ad0c9f715a1,
    0x064fb8ad0c9f,
    0x456864fb8ad0,
    0x400000000000,
];

const fn byte_table(shift: usize) -> [u32; 256] {
    let mut table = [0u32; 256];
    let mut byte = 0;
    while byte < 256 {
        let mut t = 0;
        while t < 8 {
            if (byte >> t) & 1 == 1 {
                table[byte] ^= EMBED[shift + t];
            }
            t += 1;
        }
        byte += 1;
    }
    table
}

/// `embed` of the low byte and of the high byte of a pack.
const EMBED_LO: [u32; 256] = byte_table(0);
const EMBED_HI: [u32; 256] = byte_table(8);

/// `embed(a)`: the binary polynomial (bit `b` the coefficient of `X^b`) of sixteen bits.
#[inline(always)]
pub fn embed(a: u16) -> u32 {
    EMBED_LO[(a & 0xff) as usize] ^ EMBED_HI[(a >> 8) as usize]
}

/// `project(p)` of a binary polynomial of degree at most 46.
pub fn project(p: u64) -> u16 {
    (0..PACK).fold(0, |acc, i| acc | ((((p & PROJECT[i]).count_ones() & 1) as u16) << i))
}

/// Carry-less product of two polynomials of degree below 32.
#[inline(always)]
pub fn clmul32(a: u32, b: u32) -> u64 {
    dsig_binfield::clmul::clmul_u64(a as u64, b as u64) as u64
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    /// Bilinear, so the unit vectors decide it; random pairs as a control of `embed`'s tables.
    #[test]
    fn product_of_embeddings_projects_to_and() {
        for i in 0..PACK {
            for j in 0..PACK {
                let p = clmul32(EMBED[i], EMBED[j]);
                assert_eq!(project(p), if i == j { 1 << i } else { 0 }, "units {i} {j}");
            }
        }
        let mut rng = SplitMix64::new(7);
        for _ in 0..10_000 {
            let (a, b) = (rng.next_u64() as u16, rng.next_u64() as u16);
            let (ea, eb) = (embed(a), embed(b));
            assert!(ea < 1 << EMBED_BITS && eb < 1 << EMBED_BITS);
            let p = clmul32(ea, eb);
            assert!(p < 1 << PRODUCT_BITS);
            assert_eq!(project(p), a & b, "{a:#x} {b:#x}");
        }
    }

    /// A refusal control: a wrong constant breaks the identity.
    #[test]
    fn a_perturbed_embedding_does_not_project_to_and() {
        let bad = EMBED[3] ^ 1;
        let p = clmul32(bad, EMBED[3]);
        assert_ne!(project(p), 1 << 3);
    }
}
