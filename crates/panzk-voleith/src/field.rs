//! The MAC field: `E = GF(2^64)[Y] / (Y^5 + Y^2 + 1)` of `dsig-binfield`, `|E| = 2^320`, the
//! challenge field of the spine and of WHIR.
//!
//! The VOLE stacks `n_Delta <= 320` columns, column `c` the coefficient of the `F_2`-basis
//! element `basis(c) = X^(c mod 64) Y^(c / 64)`, which is bit `c` of the element's five 64-bit
//! limbs. Every map the protocol needs from bits to `E` is that one, so a vector of 320 bits and
//! an element of `E` are the same five words.

pub use dsig_binfield::{BIN_EXT_BYTES, BinExt as Gf, GF2_64};

/// `log2 |E|`.
pub const FIELD_BITS: usize = 320;
/// [`FIELD_BITS`] in 64-bit words.
pub const FIELD_WORDS: usize = 5;

/// `x b` for a bit `b`, without a branch on `b`.
#[inline(always)]
pub fn and_bit(x: Gf, b: bool) -> Gf {
    let m = 0u64.wrapping_sub(b as u64);
    Gf(x.0.map(|c| GF2_64(c.0 & m)))
}

/// The element whose basis coordinates are the 320 bits of `w` (five words, low bit first).
#[inline(always)]
pub fn from_words(w: &[u64]) -> Gf {
    Gf([GF2_64(w[0]), GF2_64(w[1]), GF2_64(w[2]), GF2_64(w[3]), GF2_64(w[4])])
}

/// The element of the 320 bits of `x` starting at bit `bit`, a multiple of 64.
#[inline(always)]
pub fn at_bit(x: &[u64], bit: usize) -> Gf {
    debug_assert!(bit.is_multiple_of(64));
    from_words(&x[bit / 64..bit / 64 + FIELD_WORDS])
}

/// `sum_j g_j basis(j)` for `j < g.len() <= 320`: the field element whose VOLE is the VOLEs
/// `g_j` of its basis coordinates.
pub fn pack(g: &[Gf]) -> Gf {
    debug_assert!(g.len() <= FIELD_BITS);
    g.iter().enumerate().fold(Gf::ZERO, |acc, (j, &x)| acc + x * Gf::basis(j))
}

/// Field elements from a byte string, [`BIN_EXT_BYTES`] each.
pub fn from_bytes_many(buf: &[u8]) -> Vec<Gf> {
    buf.chunks_exact(BIN_EXT_BYTES).map(|c| Gf::from_bytes(c.try_into().unwrap())).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `pack` of the bit VOLEs `(u_j, v_j)` with `q_j = v_j + u_j Delta` is a VOLE of the element
    /// with bits `u_j`: `pack(q) = pack(v) + from_bits(u) Delta`.
    #[test]
    fn pack_turns_bit_voles_into_a_field_vole() {
        let delta = from_words(&[0x1234_5678_9abc_def1, 7, 0, 1 << 40, 3]);
        let mut u = [0u64; FIELD_WORDS];
        let (mut v, mut q) = (Vec::new(), Vec::new());
        for j in 0..FIELD_BITS {
            let bit = (j * 7 + 3) % 5 < 2;
            if bit {
                u[j / 64] |= 1 << (j % 64);
            }
            let vj = from_words(&[j as u64 * 0x9e37_79b9, !(j as u64), 5, j as u64, 1]);
            v.push(vj);
            q.push(vj + and_bit(delta, bit));
        }
        assert_eq!(pack(&q), pack(&v) + from_words(&u) * delta);
        assert_eq!(pack(&[Gf::ONE; 1]), Gf::ONE);
    }

    #[test]
    fn and_bit_scales() {
        let x = from_words(&[1, 2, 3, 4, 5]);
        assert_eq!(and_bit(x, true), x);
        assert_eq!(and_bit(x, false), Gf::ZERO);
    }
}
