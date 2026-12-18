//! GF(2^8), the field of GF2P8MULB, at compile time: the byte product, the points the GFNI kernels
//! ([`crate::skip_gfni`], [`crate::products_gfni`]) hold binary polynomials at, and affine byte
//! maps. After leanVM's `gf2p8` (github.com/leanEthereum/leanVM, `crates/prover/keccak_gkr`,
//! MIT/Apache-2.0).

/// The byte product: binary polynomials modulo `x^8 + x^4 + x^3 + x + 1`.
pub(crate) const fn gf_mul(a: u8, b: u8) -> u8 {
    let (mut a, mut product) = (a, 0);
    let mut i = 0;
    while i < 8 {
        if b >> i & 1 == 1 {
            product ^= a;
        }
        a = a << 1 ^ if a >> 7 == 1 { 0x1b } else { 0 };
        i += 1;
    }
    product
}

/// `powers()[i][n]`: point `i` to the power `n`. A point is the least of its eight conjugates (the
/// roots of its irreducible), so no two points share an irreducible of degree 8, and an element of
/// a proper subfield, which has fewer conjugates, is never one. A binary polynomial of fewer than
/// `8 P` coefficients is fixed by its values at `P` points (`P <= 30`).
pub(crate) const fn powers<const P: usize, const N: usize>() -> [[u8; N]; P] {
    let mut powers = [[1u8; N]; P];
    let (mut i, mut t) = (0, 0u8);
    while i < P {
        t += 1;
        let (mut conjugate, mut least) = (t, true);
        let mut k = 1;
        while k < 8 {
            conjugate = gf_mul(conjugate, conjugate);
            least &= conjugate > t;
            k += 1;
        }
        if least {
            let mut n = 1;
            while n < N {
                powers[i][n] = gf_mul(powers[i][n - 1], t);
                n += 1;
            }
            i += 1;
        }
    }
    powers
}

/// The matrix of the affine byte map sending bit `i` of a byte to `images[i]`: GF2P8AFFINEQB reads
/// output bit `t` off matrix byte `7 - t`.
pub(crate) const fn byte_map(images: [u8; 8]) -> u64 {
    let mut matrix = 0u64;
    let mut t = 0;
    while t < 8 {
        let mut i = 0;
        while i < 8 {
            matrix |= ((images[i] >> t & 1) as u64) << (8 * (7 - t) + i);
            i += 1;
        }
        t += 1;
    }
    matrix
}

/// The value at a point (row `powers` of [`powers`]) of the binary polynomial with coefficient bits `p`.
pub(crate) const fn value_at(p: u32, powers: &[u8]) -> u8 {
    let (mut v, mut n) = (0, 0);
    while n < 32 {
        if p >> n & 1 == 1 {
            v ^= powers[n];
        }
        n += 1;
    }
    v
}
