//! Native Binary Reverse Multiplication-Friendly Embeddings (`RMFE`) directly inside
//! [`BinExt`] (`GF(2^320)`) and [`GF2_64`] (`GF(2^64)`).
//!
//! A `(k, m)_2`-RMFE is a pair of `F_2`-linear maps `phi : F_2^k -> GF(2^m)` and
//! `psi : GF(2^m) -> F_2^k` satisfying
//!
//! ```text
//! psi(phi(x) * phi(y)) = x & y    for all x, y in F_2^k,
//! ```
//!
//! packing `k` parallel boolean `AND` lanes into a single finite-field multiplication over
//! `GF(2^m)` (`PCLMULQDQ` / `PMULL` carryless arithmetic), while enabling single-element
//! information-theoretic MAC authentication (`2^-320` in `BinExt`) and subspace well-formedness
//! checks (`x in Im(phi)`) for dishonest-majority multiparty computation.
//!
//! # Constructions
//!
//! 1. **[`Rmfe96_320`] inside unmodified [`BinExt`] (`3.333` bits/AND, `96` parallel ANDs):**
//!    `BinExt = GF2_64[Y] / (Y^5 + Y^2 + 1)` uses the irreducible quintic modulus `0x25`
//!    (`Y^5 + Y^2 + 1`), which matches the minimal `(3, 5)_2`-RMFE over `GF(2^5)` with basis
//!    `u = [1, Y, Y^4 + Y^3 + Y^2 + 1]` (`rank(W) = 2, rank(U^2) = 5`). Because `gcd(5, 64) = 1`,
//!    `BinExt` is canonically isomorphic to `GF(2^5)[X] / (X^64 + X^4 + X^3 + X + 1)` with zero
//!    basis change: bit `d` (`0..5`) of coefficient `X^b` (`0..64`) is bit `b` of limb `d`.
//!    Concatenating `(3, 5)_2` with degree-31 Lagrange interpolation over all `32` elements of
//!    `GF(2^5)` yields a `(96, 320)_2`-RMFE (`rank(W) = 219`, `rank(U^2) = 315 = 219 + 96`)
//!    with zero wrap-around modulo `X^64 + X^4 + X^3 + X + 1` (`deg(P * Q) <= 62 < 64`).
//!    Subspace membership `x in Im(phi)` has exact codimension `320 - 96 = 224` (`160` upper
//!    degree bits `X^32..X^63` plus `64` inner `(3, 5)_2` parity checks across all `32` nodes).
//!
//! 2. **[`Rmfe16_64`] inside unmodified [`GF2_64`] (`4.000` bits/AND, `16` parallel ANDs):**
//!    The element `z8 = 0xb5edb70665632cca` in `GF2_64` satisfies `z8^8 + z8^4 + z8^3 + z8 + 1 = 0`,
//!    embedding `GF(2^8)[0x11b]` directly inside `GF2_64`. Concatenating the optimal `(4, 8)_2`-RMFE
//!    (`u = [1, 2, 19, 228]`) with degree-3 Lagrange interpolation over `{0, 1, z8, z8^2}` in the
//!    `GF(2^8)`-basis `{1, X, ..., X^7}` of `GF2_64` yields a `(16, 64)_2`-RMFE
//!    (`rank(W) = 40`, `rank(U^2) = 56 = 40 + 16`) with L1-resident `4 KiB` encode and decode
//!    byte lookup tables and exact `48`-bit dual subspace parity checks.

use std::sync::OnceLock;

use crate::ext::BinExt;
use crate::gf64::GF2_64;

// ================================================================================================
// Inner Base RMFEs: (3, 5)_2 over GF(2)[Y] / (Y^5 + Y^2 + 1) and (4, 8)_2 over GF(2^8)[0x11b]
// ================================================================================================

/// Minimal `(3, 5)_2`-RMFE over `GF(2^5) = GF(2)[Y] / (Y^5 + Y^2 + 1)` (modulus `0x25`).
///
/// Mirrors `Dsig.Crypto.RmfeBinExt320` in Lean bit-for-bit:
/// * `u = [1, Y, Y^4 + Y^3 + Y^2 + 1]` (`[0x01, 0x02, 0x1d]`)
/// * `psi` masks `[0x09, 0x14, 0x18]` (`z0 ^ z3`, `z2 ^ z4`, `z3 ^ z4`)
/// * `Im(phi)` subspace check: `z2 == z3` and `z3 == z4` (codimension `2`).
pub struct Rmfe3_5;

impl Rmfe3_5 {
    /// Irreducible modulus `Y^5 + Y^2 + 1` (`0x25`).
    pub const MOD_POLY: u8 = 0x25;
    /// Basis vectors `u = [1, Y, Y^4 + Y^3 + Y^2 + 1]`.
    pub const BASIS: [u8; 3] = [0x01, 0x02, 0x1d];
    /// Linear functional masks for `psi_0, psi_1, psi_2` (`popcount(z & m) & 1`).
    pub const PSI_MASKS: [u8; 3] = [0x09, 0x14, 0x18];

    /// Multiply two 5-bit elements in `GF(2)[Y] / (Y^5 + Y^2 + 1)`.
    #[inline]
    pub const fn mul_f2_5(a: u8, b: u8) -> u8 {
        let mut prod: u16 = 0;
        let a16 = (a & 0x1f) as u16;
        let mut i = 0u32;
        while i < 5 {
            if ((b >> i) & 1) != 0 {
                prod ^= a16 << i;
            }
            i += 1;
        }
        let mut bit = 8u32;
        while bit >= 5 {
            if ((prod >> bit) & 1) != 0 {
                prod ^= (Self::MOD_POLY as u16) << (bit - 5);
            }
            bit -= 1;
        }
        (prod & 0x1f) as u8
    }

    /// Multiplicative inverse in `GF(2^5)` (`0 -> 0`).
    #[inline]
    pub const fn inv_f2_5(a: u8) -> u8 {
        let a = a & 0x1f;
        if a == 0 {
            return 0;
        }
        // a^30 = a^(2 + 4 + 8 + 16)
        let a2 = Self::mul_f2_5(a, a);
        let a4 = Self::mul_f2_5(a2, a2);
        let a8 = Self::mul_f2_5(a4, a4);
        let a16 = Self::mul_f2_5(a8, a8);
        Self::mul_f2_5(Self::mul_f2_5(a2, a4), Self::mul_f2_5(a8, a16))
    }

    /// `phi_{3,5} : F_2^3 -> GF(2^5)` (reads bits `0..3` of `bits3`).
    #[inline(always)]
    pub const fn encode3(bits3: u8) -> u8 {
        let a0 = bits3 & 1;
        let a1 = (bits3 >> 1) & 1;
        let a2 = (bits3 >> 2) & 1;
        (a0 ^ a2) | (a1 << 1) | (a2 << 2) | (a2 << 3) | (a2 << 4)
    }

    /// `psi_{3,5} : GF(2^5) -> F_2^3` (returns 3 bits in `0..3`).
    #[inline(always)]
    pub const fn decode3_product(z: u8) -> u8 {
        let z0 = z & 1;
        let z2 = (z >> 2) & 1;
        let z3 = (z >> 3) & 1;
        let z4 = (z >> 4) & 1;
        (z0 ^ z3) | ((z2 ^ z4) << 1) | ((z3 ^ z4) << 2)
    }

    /// 2-bit dual syndrome `(z2 ^ z3) | ((z3 ^ z4) << 1)`: zero iff `x in Im(phi_{3,5})`.
    #[inline(always)]
    pub const fn dual_syndrome(x: u8) -> u8 {
        let z2 = (x >> 2) & 1;
        let z3 = (x >> 3) & 1;
        let z4 = (x >> 4) & 1;
        (z2 ^ z3) | ((z3 ^ z4) << 1)
    }

    /// True iff `x < 32` lies in the 3-dimensional `F_2`-subspace `Im(phi_{3,5})`.
    #[inline(always)]
    pub const fn is_valid_encoding(x: u8) -> bool {
        (x < 32) && Self::dual_syndrome(x) == 0
    }

    /// Linear left inverse of `phi_{3,5}` on `Im(phi_{3,5})`.
    #[inline(always)]
    pub const fn decode3_linear(x: u8) -> Option<u8> {
        if !Self::is_valid_encoding(x) {
            return None;
        }
        let z0 = x & 1;
        let z1 = (x >> 1) & 1;
        let z2 = (x >> 2) & 1;
        Some((z0 ^ z2) | (z1 << 1) | (z2 << 2))
    }
}

/// Optimal `(4, 8)_2`-RMFE over `GF(2^8) = GF(2)[t] / (t^8 + t^4 + t^3 + t + 1)` (modulus `0x11b`).
pub struct Rmfe4_8;

impl Rmfe4_8 {
    /// AES irreducible modulus `t^8 + t^4 + t^3 + t + 1` (`0x11b`).
    pub const MOD_POLY: u16 = 0x11b;
    /// Basis vectors `u = [1, 2, 19, 228]`.
    pub const BASIS: [u8; 4] = [1, 2, 19, 228];
    /// Linear functional masks for `psi_0..psi_3` (`popcount(z & m) & 1`).
    pub const PSI_MASKS: [u8; 4] = [0x19, 0x2c, 0xc8, 0xc0];

    /// Multiply two elements in `GF(2^8)[0x11b]`.
    #[inline]
    pub const fn mul_f2_8(a: u8, b: u8) -> u8 {
        let mut prod: u16 = 0;
        let a16 = a as u16;
        let mut i = 0u32;
        while i < 8 {
            if ((b >> i) & 1) != 0 {
                prod ^= a16 << i;
            }
            i += 1;
        }
        let mut bit = 14u32;
        while bit >= 8 {
            if ((prod >> bit) & 1) != 0 {
                prod ^= Self::MOD_POLY << (bit - 8);
            }
            bit -= 1;
        }
        (prod & 0xff) as u8
    }

    /// Multiplicative inverse in `GF(2^8)[0x11b]` (`0 -> 0`).
    #[inline]
    pub const fn inv_f2_8(a: u8) -> u8 {
        if a == 0 {
            return 0;
        }
        // a^254 = a^(2 + 4 + 8 + 16 + 32 + 64 + 128)
        let mut acc = 1u8;
        let mut cur = Self::mul_f2_8(a, a);
        let mut i = 0u32;
        while i < 7 {
            acc = Self::mul_f2_8(acc, cur);
            cur = Self::mul_f2_8(cur, cur);
            i += 1;
        }
        acc
    }

    /// `phi_{4,8} : F_2^4 -> GF(2^8)` (reads low 4 bits of `bits4`).
    #[inline(always)]
    pub const fn encode4(bits4: u8) -> u8 {
        let mut acc = 0u8;
        if (bits4 & 1) != 0 {
            acc ^= Self::BASIS[0];
        }
        if ((bits4 >> 1) & 1) != 0 {
            acc ^= Self::BASIS[1];
        }
        if ((bits4 >> 2) & 1) != 0 {
            acc ^= Self::BASIS[2];
        }
        if ((bits4 >> 3) & 1) != 0 {
            acc ^= Self::BASIS[3];
        }
        acc
    }

    /// `psi_{4,8} : GF(2^8) -> F_2^4` (returns low 4 bits).
    #[inline(always)]
    pub const fn decode4_product(z: u8) -> u8 {
        let b0 = ((z & Self::PSI_MASKS[0]).count_ones() as u8) & 1;
        let b1 = ((z & Self::PSI_MASKS[1]).count_ones() as u8) & 1;
        let b2 = ((z & Self::PSI_MASKS[2]).count_ones() as u8) & 1;
        let b3 = ((z & Self::PSI_MASKS[3]).count_ones() as u8) & 1;
        b0 | (b1 << 1) | (b2 << 2) | (b3 << 3)
    }

    /// Linear left inverse on `Im(phi_{4,8})`, returning `None` if `x` lies outside `Im(phi_{4,8})`.
    #[inline]
    pub const fn decode4_linear(x: u8) -> Option<u8> {
        // Basis columns:
        // u[0] = 0x01 = 0000_0001 (bit 0)
        // u[1] = 0x02 = 0000_0010 (bit 1)
        // u[2] = 0x13 = 0001_0011 (bit 4 unique to u[2])
        // u[3] = 0xe4 = 1110_0100 (bit 2 unique to u[3])
        let c3 = (x >> 2) & 1;
        let c2 = (x >> 4) & 1;
        let rem = x ^ (if c2 != 0 { Self::BASIS[2] } else { 0 }) ^ (if c3 != 0 { Self::BASIS[3] } else { 0 });
        if (rem & !0x03) != 0 {
            return None;
        }
        let c0 = rem & 1;
        let c1 = (rem >> 1) & 1;
        Some(c0 | (c1 << 1) | (c2 << 2) | (c3 << 3))
    }

    /// True iff `x` lies in the 4-dimensional `F_2`-subspace `Im(phi_{4,8})`.
    #[inline]
    pub const fn is_valid_encoding(x: u8) -> bool {
        Self::decode4_linear(x).is_some()
    }
}

// ================================================================================================
// Rmfe96_320: Native (96, 320)_2-RMFE Directly Inside BinExt = GF(2^64)[Y] / (Y^5 + Y^2 + 1)
// ================================================================================================

struct Rmfe96Tables {
    /// Canonical `phi(e_i)` basis vectors (`i in 0..96`); upper 32 bits of every limb are `0`.
    basis: [BinExt; 96],
    /// Byte-sliced encoding tables: `encode_lut[byte_idx][byte_val]` holds `[u32; 5]` (low 32 bits
    /// of each `GF2_64` limb; upper 32 bits are identically zero for all `x in Im(phi)`).
    encode_lut: Box<[[[u32; 5]; 256]; 12]>,
    /// Byte-sliced product-decoding tables: `decode_prod_lut[limb * 8 + byte_in_limb][byte_val]`
    /// holds the 96-bit `psi(basis_byte)` output packed in the low 96 bits of a `u128`.
    decode_prod_lut: Box<[[u128; 256]; 40]>,
    /// Byte-sliced 64-bit inner dual-syndrome tables over the low 32 bits of each limb
    /// (`5 * 4 = 20` bytes): XOR of the 20 entries is `0` iff all 32 evaluations `x(alpha_j)`
    /// satisfy both `(3, 5)_2` parity checks (`z2 == z3` and `z3 == z4`).
    inner_syndrome_lut: Box<[[u64; 256]; 20]>,
    /// Byte-sliced linear-inverse tables over the low 32 bits of each limb (`20` bytes):
    /// recovers `(lo64, hi32)` (packed in low 96 bits of `u128`) whenever `is_valid_encoding(x)`.
    decode_lin_lut: Box<[[u128; 256]; 20]>,
}

fn poly_mul_f2_5(p: &[u8], q: &[u8]) -> Vec<u8> {
    let mut out = vec![0u8; p.len() + q.len() - 1];
    for (i, &a) in p.iter().enumerate() {
        if a == 0 {
            continue;
        }
        for (j, &b) in q.iter().enumerate() {
            out[i + j] ^= Rmfe3_5::mul_f2_5(a, b);
        }
    }
    out
}

fn eval_binext_basis_at_f2_5(limb: usize, deg: usize, alpha: u8) -> u8 {
    // Evaluate `Y^limb * X^deg` at `X = alpha in GF(2^5)`.
    let mut pow = 1u8;
    let mut base = alpha;
    let mut e = deg;
    while e > 0 {
        if (e & 1) == 1 {
            pow = Rmfe3_5::mul_f2_5(pow, base);
        }
        base = Rmfe3_5::mul_f2_5(base, base);
        e >>= 1;
    }
    Rmfe3_5::mul_f2_5(1u8 << limb, pow)
}

fn rmfe96_tables() -> &'static Rmfe96Tables {
    static TABLES: OnceLock<Rmfe96Tables> = OnceLock::new();
    TABLES.get_or_init(|| {
        // 1. Construct the 32 Lagrange basis polynomials L_j(X) over all 32 points alpha_j = j of GF(2^5).
        let mut lagrange = [[0u8; 32]; 32];
        for j in 0u8..32 {
            let mut poly = vec![1u8];
            let mut denom = 1u8;
            for k in 0u8..32 {
                if k == j {
                    continue;
                }
                poly = poly_mul_f2_5(&poly, &[k, 1]);
                denom = Rmfe3_5::mul_f2_5(denom, j ^ k);
            }
            let inv_d = Rmfe3_5::inv_f2_5(denom);
            debug_assert_eq!(poly.len(), 32);
            for (deg, &c) in poly.iter().enumerate() {
                lagrange[j as usize][deg] = Rmfe3_5::mul_f2_5(c, inv_d);
            }
        }

        // 2. Build the 96 canonical basis elements `phi(e_{3*j + l}) = L_j(X) * u_l` in `BinExt`.
        let mut basis = [BinExt::ZERO; 96];
        let mut basis_u32 = [[0u32; 5]; 96];
        for j in 0..32usize {
            for l in 0..3usize {
                let idx = 3 * j + l;
                let ul = Rmfe3_5::BASIS[l];
                let mut limbs = [0u32; 5];
                for deg in 0..32usize {
                    let coeff = Rmfe3_5::mul_f2_5(lagrange[j][deg], ul);
                    for (d, limb) in limbs.iter_mut().enumerate() {
                        if ((coeff >> d) & 1) != 0 {
                            *limb |= 1u32 << deg;
                        }
                    }
                }
                basis_u32[idx] = limbs;
                basis[idx] = BinExt(limbs.map(|w| GF2_64(w as u64)));
            }
        }

        // 3. Build 12 byte lookup tables for `encode96` (`12 * 256 * 20 B = 60 KiB`).
        let mut encode_lut: Box<[[[u32; 5]; 256]; 12]> =
            vec![[[0u32; 5]; 256]; 12].into_boxed_slice().try_into().expect("12 byte tables");
        for byte_idx in 0..12usize {
            let tab = &mut encode_lut[byte_idx];
            for v in 1usize..256 {
                let bit = v.trailing_zeros() as usize;
                let prev = tab[v & (v - 1)];
                let add = basis_u32[8 * byte_idx + bit];
                tab[v] = core::array::from_fn(|d| prev[d] ^ add[d]);
            }
        }

        // 4. Build 40 byte lookup tables for `decode96_product` (`40 * 256 * 16 B = 160 KiB`).
        let mut psi_basis = [0u128; 320];
        for limb in 0..5usize {
            for deg in 0..64usize {
                let mut out = 0u128;
                for j in 0u8..32 {
                    let eval = eval_binext_basis_at_f2_5(limb, deg, j);
                    let bits3 = Rmfe3_5::decode3_product(eval) as u128;
                    out |= bits3 << (3 * j as usize);
                }
                psi_basis[limb * 64 + deg] = out;
            }
        }
        let mut decode_prod_lut: Box<[[u128; 256]; 40]> =
            vec![[0u128; 256]; 40].into_boxed_slice().try_into().expect("40 byte tables");
        for byte_slot in 0..40usize {
            let tab = &mut decode_prod_lut[byte_slot];
            for v in 1usize..256 {
                let bit = v.trailing_zeros() as usize;
                tab[v] = tab[v & (v - 1)] ^ psi_basis[8 * byte_slot + bit];
            }
        }

        // 5. Build 20 byte lookup tables for the 64-bit inner dual syndrome and 96-bit linear
        //    decoder over the 160-bit subspace `{deg(x) <= 31}` (`5` limbs * `4` low bytes).
        let mut syn_basis = [0u64; 160];
        let mut lin_basis = [0u128; 160];
        for limb in 0..5usize {
            for deg in 0..32usize {
                let mut syn = 0u64;
                let mut lin = 0u128;
                for j in 0u8..32 {
                    let eval = eval_binext_basis_at_f2_5(limb, deg, j);
                    let s2 = Rmfe3_5::dual_syndrome(eval) as u64;
                    syn |= s2 << (2 * j as usize);
                    // On `Im(phi_{3,5})`, `decode3_linear(z)` = `(z0 ^ z2, z1, z2)`.
                    let z0 = (eval & 1) as u128;
                    let z1 = ((eval >> 1) & 1) as u128;
                    let z2 = ((eval >> 2) & 1) as u128;
                    let bits3 = (z0 ^ z2) | (z1 << 1) | (z2 << 2);
                    lin |= bits3 << (3 * j as usize);
                }
                syn_basis[limb * 32 + deg] = syn;
                lin_basis[limb * 32 + deg] = lin;
            }
        }
        let mut inner_syndrome_lut: Box<[[u64; 256]; 20]> =
            vec![[0u64; 256]; 20].into_boxed_slice().try_into().expect("20 syndrome tables");
        let mut decode_lin_lut: Box<[[u128; 256]; 20]> =
            vec![[0u128; 256]; 20].into_boxed_slice().try_into().expect("20 linear tables");
        for byte_slot in 0..20usize {
            let stab = &mut inner_syndrome_lut[byte_slot];
            let ltab = &mut decode_lin_lut[byte_slot];
            for v in 1usize..256 {
                let bit = v.trailing_zeros() as usize;
                stab[v] = stab[v & (v - 1)] ^ syn_basis[8 * byte_slot + bit];
                ltab[v] = ltab[v & (v - 1)] ^ lin_basis[8 * byte_slot + bit];
            }
        }

        Rmfe96Tables {
            basis,
            encode_lut,
            decode_prod_lut,
            inner_syndrome_lut,
            decode_lin_lut,
        }
    })
}

/// Native `(96, 320)_2`-RMFE directly inside [`BinExt`] (`GF(2^64)[Y] / (Y^5 + Y^2 + 1)`).
///
/// Packs `96` parallel boolean `AND` lanes `(lo64: u64, hi32: u32)` into a single `BinExt`
/// multiplication:
///
/// ```text
/// Rmfe96_320::decode96_product(
///     Rmfe96_320::encode96(a_lo, a_hi) * Rmfe96_320::encode96(b_lo, b_hi)
/// ) == (a_lo & b_lo, a_hi & b_hi)
/// ```
pub struct Rmfe96_320;

impl Rmfe96_320 {
    /// Parallel boolean `AND` lane count (`3 * 32 = 96`).
    pub const LANES: usize = 96;
    /// Ambient binary extension field degree (`5 * 64 = 320`).
    pub const FIELD_BITS: usize = 320;
    /// Codimension of `Im(phi)` inside `GF(2)^320` (`320 - 96 = 224` dual parity checks).
    pub const CODIMENSION: usize = 224;

    /// Canonical `phi(e_i)` basis elements (`i in 0..96`) inside `BinExt`.
    #[inline]
    pub fn basis() -> &'static [BinExt; 96] {
        &rmfe96_tables().basis
    }

    /// `F_2`-linear encoding `phi : F_2^96 -> BinExt`, packing `(lo64, hi32)` (bit `k in 0..64`
    /// from `lo64`, bit `64 + k` for `k in 0..32` from `hi32`).
    #[inline]
    pub fn encode96(lo64: u64, hi32: u32) -> BinExt {
        let lut = &rmfe96_tables().encode_lut;
        let lo_b = lo64.to_le_bytes();
        let hi_b = hi32.to_le_bytes();
        let mut acc = [0u32; 5];
        for (p, &b) in lo_b.iter().enumerate() {
            let e = lut[p][b as usize];
            acc[0] ^= e[0];
            acc[1] ^= e[1];
            acc[2] ^= e[2];
            acc[3] ^= e[3];
            acc[4] ^= e[4];
        }
        for (p, &b) in hi_b.iter().enumerate() {
            let e = lut[8 + p][b as usize];
            acc[0] ^= e[0];
            acc[1] ^= e[1];
            acc[2] ^= e[2];
            acc[3] ^= e[3];
            acc[4] ^= e[4];
        }
        BinExt([
            GF2_64(acc[0] as u64),
            GF2_64(acc[1] as u64),
            GF2_64(acc[2] as u64),
            GF2_64(acc[3] as u64),
            GF2_64(acc[4] as u64),
        ])
    }

    /// `F_2`-linear product decoding `psi : BinExt -> F_2^96` recovering `(a_lo & b_lo, a_hi & b_hi)`
    /// from `encode96(a_lo, a_hi) * encode96(b_lo, b_hi)`.
    #[inline]
    pub fn decode96_product(z: BinExt) -> (u64, u32) {
        let lut = &rmfe96_tables().decode_prod_lut;
        let mut acc = 0u128;
        for limb in 0..5usize {
            let bytes = z.0[limb].0.to_le_bytes();
            let base = limb * 8;
            acc ^= lut[base][bytes[0] as usize]
                ^ lut[base + 1][bytes[1] as usize]
                ^ lut[base + 2][bytes[2] as usize]
                ^ lut[base + 3][bytes[3] as usize]
                ^ lut[base + 4][bytes[4] as usize]
                ^ lut[base + 5][bytes[5] as usize]
                ^ lut[base + 6][bytes[6] as usize]
                ^ lut[base + 7][bytes[7] as usize];
        }
        (acc as u64, (acc >> 64) as u32)
    }

    /// Exact `224`-bit `F_2`-linear dual syndrome `(hi_deg_words, inner_parity)` for `x in BinExt`.
    ///
    /// * `hi_deg_words: [u32; 5]` (`160` bits) = coefficients of `X^32..X^63` across all `5` limbs
    ///   (zero iff `deg_X(x) <= 31`, i.e., `x in Im(Phi_outer)`).
    /// * `inner_parity: u64` (`64` bits) = the `2` `(3, 5)_2` parity checks (`z2 ^ z3`, `z3 ^ z4`)
    ///   evaluated on the low-degree projection at all `32` points of `GF(2^5)`.
    ///
    /// The map `x -> dual_syndrome(x)` is `F_2`-linear of rank `224`, and vanishes identically
    /// iff `x in Im(phi_{96,320})`.
    #[inline]
    pub fn dual_syndrome(x: BinExt) -> ([u32; 5], u64) {
        let hi: [u32; 5] = core::array::from_fn(|l| (x.0[l].0 >> 32) as u32);
        let stab = &rmfe96_tables().inner_syndrome_lut;
        let mut inner = 0u64;
        for limb in 0..5usize {
            let bytes = (x.0[limb].0 as u32).to_le_bytes();
            let base = limb * 4;
            inner ^= stab[base][bytes[0] as usize]
                ^ stab[base + 1][bytes[1] as usize]
                ^ stab[base + 2][bytes[2] as usize]
                ^ stab[base + 3][bytes[3] as usize];
        }
        (hi, inner)
    }

    /// Check exact membership of `x` in the `96`-dimensional `F_2`-subspace `Im(phi_{96,320})`.
    ///
    /// Enforces all `320 - 96 = 224` independent `F_2`-linear parity equations so dishonest-majority
    /// MPC inputs outside `Im(phi)` are rejected immediately before multiplication.
    #[inline]
    pub fn is_valid_encoding(x: BinExt) -> bool {
        let hi_or = (x.0[0].0 | x.0[1].0 | x.0[2].0 | x.0[3].0 | x.0[4].0) >> 32;
        if hi_or != 0 {
            return false;
        }
        let stab = &rmfe96_tables().inner_syndrome_lut;
        let mut inner = 0u64;
        for limb in 0..5usize {
            let bytes = (x.0[limb].0 as u32).to_le_bytes();
            let base = limb * 4;
            inner ^= stab[base][bytes[0] as usize]
                ^ stab[base + 1][bytes[1] as usize]
                ^ stab[base + 2][bytes[2] as usize]
                ^ stab[base + 3][bytes[3] as usize];
        }
        inner == 0
    }

    /// Linear left inverse of [`Self::encode96`]: returns `Some((lo64, hi32))` iff
    /// [`Self::is_valid_encoding`] holds, or `None` if `x` lies outside `Im(phi)`.
    #[inline]
    pub fn decode96_linear(x: BinExt) -> Option<(u64, u32)> {
        if !Self::is_valid_encoding(x) {
            return None;
        }
        let ltab = &rmfe96_tables().decode_lin_lut;
        let mut acc = 0u128;
        for limb in 0..5usize {
            let bytes = (x.0[limb].0 as u32).to_le_bytes();
            let base = limb * 4;
            acc ^= ltab[base][bytes[0] as usize]
                ^ ltab[base + 1][bytes[1] as usize]
                ^ ltab[base + 2][bytes[2] as usize]
                ^ ltab[base + 3][bytes[3] as usize];
        }
        Some((acc as u64, (acc >> 64) as u32))
    }

    /// Linear recode operator `tau = phi o psi : BinExt -> Im(phi)` for chaining boolean `AND`
    /// circuit layers in dishonest-majority MPC.
    #[inline]
    pub fn recode(z: BinExt) -> BinExt {
        let (lo, hi) = Self::decode96_product(z);
        Self::encode96(lo, hi)
    }

    /// Encode a 96-bit boolean array into `BinExt`.
    pub fn encode96_bits(bits: &[bool; 96]) -> BinExt {
        let mut lo = 0u64;
        let mut hi = 0u32;
        for (i, &b) in bits[..64].iter().enumerate() {
            if b {
                lo |= 1u64 << i;
            }
        }
        for (i, &b) in bits[64..].iter().enumerate() {
            if b {
                hi |= 1u32 << i;
            }
        }
        Self::encode96(lo, hi)
    }

    /// Decode a product `BinExt` into a 96-bit boolean array.
    pub fn decode96_product_bits(z: BinExt) -> [bool; 96] {
        let (lo, hi) = Self::decode96_product(z);
        core::array::from_fn(|i| {
            if i < 64 {
                ((lo >> i) & 1) != 0
            } else {
                ((hi >> (i - 64)) & 1) != 0
            }
        })
    }
}

// ================================================================================================
// Rmfe16_64: Native (16, 64)_2-RMFE Directly Inside GF2_64 Over Subfield GF(2^8)[0x11b]
// ================================================================================================

struct Rmfe16Tables {
    /// Canonical `phi(e_i)` basis vectors (`i in 0..16`) inside `GF2_64`.
    basis: [GF2_64; 16],
    /// L1-resident `4 KiB` encode lookup table (`2 * 256 * 8 B`).
    encode_lut: [[GF2_64; 256]; 2],
    /// L1-resident `4 KiB` product-decode lookup table (`8 * 256 * 2 B`).
    decode_prod_lut: [[u16; 256]; 8],
    /// 48-bit dual parity-check matrix rows (`48` `u64` masks, `popcount(x & h[r]) & 1`) and
    /// byte-sliced `48`-bit syndrome lookup table (`8 * 256 * 8 B = 16 KiB`).
    syndrome_lut: Box<[[u64; 256]; 8]>,
    /// L1-resident `4 KiB` linear-inverse lookup table (`8 * 256 * 2 B`) valid on `Im(phi)`.
    decode_lin_lut: [[u16; 256]; 8],
}

fn poly_mul_f2_8(p: &[u8], q: &[u8]) -> Vec<u8> {
    let mut out = vec![0u8; p.len() + q.len() - 1];
    for (i, &a) in p.iter().enumerate() {
        if a == 0 {
            continue;
        }
        for (j, &b) in q.iter().enumerate() {
            out[i + j] ^= Rmfe4_8::mul_f2_8(a, b);
        }
    }
    out
}

/// Invert a `64 x 64` binary matrix over `GF(2)` (rows are `u64` bitmasks).
fn invert_gf2_64x64(mut mat: [u64; 64]) -> [u64; 64] {
    let mut inv: [u64; 64] = core::array::from_fn(|i| 1u64 << i);
    for col in 0..64usize {
        let pivot = (col..64)
            .find(|&r| ((mat[r] >> col) & 1) == 1)
            .expect("GF(2^8)-basis change-of-basis matrix in GF2_64 is invertible");
        mat.swap(col, pivot);
        inv.swap(col, pivot);
        let prow = mat[col];
        let pinv = inv[col];
        for r in 0..64 {
            if r != col && ((mat[r] >> col) & 1) == 1 {
                mat[r] ^= prow;
                inv[r] ^= pinv;
            }
        }
    }
    inv
}

fn rmfe16_tables() -> &'static Rmfe16Tables {
    static TABLES: OnceLock<Rmfe16Tables> = OnceLock::new();
    TABLES.get_or_init(|| {
        // 1. Powers of `z8` (`0..8`) generating the `GF(2^8)[0x11b]` subfield inside `GF2_64`.
        let mut z8_pows = [GF2_64::ONE; 8];
        for k in 1..8 {
            z8_pows[k] = z8_pows[k - 1] * Rmfe16_64::GF256_ROOT;
        }
        let embed_f2_8 = |a: u8| -> GF2_64 {
            let mut acc = GF2_64::ZERO;
            for k in 0..8 {
                if ((a >> k) & 1) != 0 {
                    acc ^= z8_pows[k];
                }
            }
            acc
        };

        // 2. Lagrange interpolation over the 4 distinct GF(2^8) points `{0, 1, z8, z8^2}`
        //    represented in GF(2^8)[0x11b] as `[0, 1, 2, 4]`.
        const PTS: [u8; 4] = [0, 1, 2, 4];
        let mut lag = [[0u8; 4]; 4];
        for j in 0..4usize {
            let mut poly = vec![1u8];
            let mut denom = 1u8;
            for k in 0..4usize {
                if k == j {
                    continue;
                }
                poly = poly_mul_f2_8(&poly, &[PTS[k], 1]);
                denom = Rmfe4_8::mul_f2_8(denom, PTS[j] ^ PTS[k]);
            }
            let inv_d = Rmfe4_8::inv_f2_8(denom);
            for (deg, &c) in poly.iter().enumerate() {
                lag[j][deg] = Rmfe4_8::mul_f2_8(c, inv_d);
            }
        }

        // 3. Build the 16 canonical basis elements in `GF2_64`:
        //    `basis[4 * j + l] = sum_{d=0..4} embed_f2_8(lag[j][d] * u8[l]) * X^d`.
        let mut x_pows = [GF2_64::ONE; 8];
        for d in 1..8 {
            x_pows[d] = x_pows[d - 1] * GF2_64::X;
        }
        let mut basis = [GF2_64::ZERO; 16];
        for j in 0..4usize {
            for l in 0..4usize {
                let ul = Rmfe4_8::BASIS[l];
                let mut acc = GF2_64::ZERO;
                for d in 0..4usize {
                    let c = Rmfe4_8::mul_f2_8(lag[j][d], ul);
                    acc ^= embed_f2_8(c) * x_pows[d];
                }
                basis[4 * j + l] = acc;
            }
        }

        // 4. L1-resident `4 KiB` encode LUT (`2` bytes * `256` entries).
        let mut encode_lut = [[GF2_64::ZERO; 256]; 2];
        for byte_idx in 0..2usize {
            for v in 1usize..256 {
                let bit = v.trailing_zeros() as usize;
                encode_lut[byte_idx][v] =
                    encode_lut[byte_idx][v & (v - 1)] ^ basis[8 * byte_idx + bit];
            }
        }

        // 5. Invert the `64 x 64` `F_2` change-of-basis matrix mapping `(d, k) -> z8^k * X^d`
        //    (`d in 0..8, k in 0..8`, index `8*d + k`) into standard `{1, X, ..., X^63}` bits.
        //    Row `r = 8*d + k` of `cob` is `(z8^k * X^d).0`.
        //    For any `z in GF2_64` viewed as a row vector, `z = coords * cob`, so `coords = z * cob^{-1}`:
        //    specifically, for standard basis vector `e_b = X^b`, its `(d, k)` coordinate vector is
        //    row `b` of `cob_inv`!
        let mut cob = [0u64; 64];
        for d in 0..8usize {
            for k in 0..8usize {
                cob[8 * d + k] = (z8_pows[k] * x_pows[d]).0;
            }
        }
        let cob_inv = invert_gf2_64x64(cob);

        // 6. Compute `psi(X^b)` for each `b in 0..64`, then fill the `8 x 256` (`4 KiB`) decode LUT.
        let mut pts_pow = [[1u8; 8]; 4];
        for j in 0..4usize {
            for d in 1..8usize {
                pts_pow[j][d] = Rmfe4_8::mul_f2_8(pts_pow[j][d - 1], PTS[j]);
            }
        }
        let mut psi_basis = [0u16; 64];
        for b in 0..64usize {
            let coords = cob_inv[b];
            let mut out = 0u16;
            for j in 0..4usize {
                let mut eval = 0u8;
                for d in 0..8usize {
                    let cd = ((coords >> (8 * d)) & 0xff) as u8;
                    if cd != 0 {
                        eval ^= Rmfe4_8::mul_f2_8(cd, pts_pow[j][d]);
                    }
                }
                let bits4 = Rmfe4_8::decode4_product(eval) as u16;
                out |= bits4 << (4 * j);
            }
            psi_basis[b] = out;
        }
        let mut decode_prod_lut = [[0u16; 256]; 8];
        for byte_idx in 0..8usize {
            for v in 1usize..256 {
                let bit = v.trailing_zeros() as usize;
                decode_prod_lut[byte_idx][v] =
                    decode_prod_lut[byte_idx][v & (v - 1)] ^ psi_basis[8 * byte_idx + bit];
            }
        }

        // 7. Compute exact RREF of the `16 x 64` generator matrix `basis` to obtain:
        //    - the `48` independent parity-check equations `H` (`syndrome_lut`), and
        //    - the linear left-inverse map `decode_lin_lut` (`decode_lin(encode16(x)) == x`).
        let mut g_rref = [0u64; 16];
        let mut g_inv_ops: [u16; 16] = core::array::from_fn(|i| 1u16 << i);
        for i in 0..16 {
            g_rref[i] = basis[i].0;
        }
        let mut pivots = [0usize; 16];
        let mut is_pivot = [false; 64];
        let mut row_cursor = 0usize;
        for col in 0..64usize {
            if row_cursor == 16 {
                break;
            }
            if let Some(p) = (row_cursor..16).find(|&r| ((g_rref[r] >> col) & 1) == 1) {
                g_rref.swap(row_cursor, p);
                g_inv_ops.swap(row_cursor, p);
                let prow = g_rref[row_cursor];
                let pop = g_inv_ops[row_cursor];
                for r in 0..16 {
                    if r != row_cursor && ((g_rref[r] >> col) & 1) == 1 {
                        g_rref[r] ^= prow;
                        g_inv_ops[r] ^= pop;
                    }
                }
                pivots[row_cursor] = col;
                is_pivot[col] = true;
                row_cursor += 1;
            }
        }
        assert_eq!(row_cursor, 16, "Rmfe16_64 generator matrix must have full rank 16");

        // Parity-check matrix `H` has one row per non-pivot column `f`:
        // bit `f` is `1`, and for each pivot row `r`, bit `pivots[r]` is `(g_rref[r] >> f) & 1`.
        let mut h_rows = [0u64; 48];
        let mut f_idx = 0usize;
        for col in 0..64usize {
            if !is_pivot[col] {
                let mut h = 1u64 << col;
                for r in 0..16usize {
                    if ((g_rref[r] >> col) & 1) == 1 {
                        h |= 1u64 << pivots[r];
                    }
                }
                h_rows[f_idx] = h;
                f_idx += 1;
            }
        }
        assert_eq!(f_idx, 48);

        // Column `b` of `H` gives the 48-bit syndrome contribution of bit `b`.
        let mut syn_col = [0u64; 64];
        for b in 0..64usize {
            let mut s = 0u64;
            for (r, &hr) in h_rows.iter().enumerate() {
                if ((hr >> b) & 1) == 1 {
                    s |= 1u64 << r;
                }
            }
            syn_col[b] = s;
        }
        let mut syndrome_lut: Box<[[u64; 256]; 8]> =
            vec![[0u64; 256]; 8].into_boxed_slice().try_into().expect("8 syndrome tables");
        for byte_idx in 0..8usize {
            let tab = &mut syndrome_lut[byte_idx];
            for v in 1usize..256 {
                let bit = v.trailing_zeros() as usize;
                tab[v] = tab[v & (v - 1)] ^ syn_col[8 * byte_idx + bit];
            }
        }

        // Linear left inverse: for `x = sum_i a_i * basis[i]`, row `r` of RREF has pivot bit
        // `x[pivots[r]] = sum_i a_i * bit_i(g_inv_ops[r])`? Let's verify:
        // Since `g_rref[r] = sum_i bit_i(g_inv_ops[r]) * basis[i]`, wait:
        // `G_rref = T * G` where row `r` of `T` is `g_inv_ops[r]`.
        // For `x = a * G`, `x` on pivot columns `p` equals `a * G[:, P] = a * T^{-1}`!
        // Because `T * G[:, P] = I_16`, we have `a = x[:, P] * T`!
        // So `a = XOR_{r=0..16} (bit_{pivots[r]}(x) ? g_inv_ops[r] : 0)`!
        let mut lin_col = [0u16; 64];
        for r in 0..16usize {
            lin_col[pivots[r]] = g_inv_ops[r];
        }
        let mut decode_lin_lut = [[0u16; 256]; 8];
        for byte_idx in 0..8usize {
            for v in 1usize..256 {
                let bit = v.trailing_zeros() as usize;
                decode_lin_lut[byte_idx][v] =
                    decode_lin_lut[byte_idx][v & (v - 1)] ^ lin_col[8 * byte_idx + bit];
            }
        }

        Rmfe16Tables {
            basis,
            encode_lut,
            decode_prod_lut,
            syndrome_lut,
            decode_lin_lut,
        }
    })
}

/// Native `(16, 64)_2`-RMFE directly inside [`GF2_64`] (`GF(2)[X] / (X^64 + X^4 + X^3 + X + 1)`),
/// packing `16` parallel boolean `AND`s into a single `GF2_64` carryless multiplication with
/// L1-resident `4 KiB` byte lookup tables.
pub struct Rmfe16_64;

impl Rmfe16_64 {
    /// Parallel boolean `AND` lane count (`4 * 4 = 16`).
    pub const LANES: usize = 16;
    /// Ambient binary field degree (`64`).
    pub const FIELD_BITS: usize = 64;
    /// Codimension of `Im(phi)` inside `GF(2)^64` (`64 - 16 = 48` dual parity checks).
    pub const CODIMENSION: usize = 48;
    /// Root of `t^8 + t^4 + t^3 + t + 1` (`0x11b`) inside `GF2_64`, generating the `GF(2^8)` subfield.
    pub const GF256_ROOT: GF2_64 = GF2_64(0xb5edb70665632cca);

    /// Canonical `phi(e_i)` basis elements (`i in 0..16`) inside `GF2_64`.
    #[inline]
    pub fn basis() -> &'static [GF2_64; 16] {
        &rmfe16_tables().basis
    }

    /// `F_2`-linear encoding `phi : F_2^16 -> GF2_64` (2 L1 byte-LUT lookups + 1 XOR).
    #[inline]
    pub fn encode16(bits: u16) -> GF2_64 {
        let lut = &rmfe16_tables().encode_lut;
        let b = bits.to_le_bytes();
        lut[0][b[0] as usize] ^ lut[1][b[1] as usize]
    }

    /// `F_2`-linear product decoding `psi : GF2_64 -> F_2^16` (8 L1 byte-LUT lookups + 7 XORs),
    /// recovering `a & b` from `encode16(a) * encode16(b)`.
    #[inline]
    pub fn decode16_product(z: GF2_64) -> u16 {
        let lut = &rmfe16_tables().decode_prod_lut;
        let b = z.0.to_le_bytes();
        lut[0][b[0] as usize]
            ^ lut[1][b[1] as usize]
            ^ lut[2][b[2] as usize]
            ^ lut[3][b[3] as usize]
            ^ lut[4][b[4] as usize]
            ^ lut[5][b[5] as usize]
            ^ lut[6][b[6] as usize]
            ^ lut[7][b[7] as usize]
    }

    /// Exact `48`-bit `F_2`-linear dual syndrome (in bits `0..48`, upper 16 bits zero):
    /// vanishes identically iff `x in Im(phi_{16,64})`.
    #[inline]
    pub fn dual_syndrome(x: GF2_64) -> u64 {
        let lut = &rmfe16_tables().syndrome_lut;
        let b = x.0.to_le_bytes();
        lut[0][b[0] as usize]
            ^ lut[1][b[1] as usize]
            ^ lut[2][b[2] as usize]
            ^ lut[3][b[3] as usize]
            ^ lut[4][b[4] as usize]
            ^ lut[5][b[5] as usize]
            ^ lut[6][b[6] as usize]
            ^ lut[7][b[7] as usize]
    }

    /// True iff `x` lies in the `16`-dimensional `F_2`-subspace `Im(phi_{16,64})`.
    #[inline]
    pub fn is_valid_encoding(x: GF2_64) -> bool {
        Self::dual_syndrome(x) == 0
    }

    /// Linear left inverse of [`Self::encode16`]: returns `Some(bits)` iff
    /// [`Self::is_valid_encoding`] holds, or `None` if `x` lies outside `Im(phi)`.
    #[inline]
    pub fn decode16_linear(x: GF2_64) -> Option<u16> {
        if !Self::is_valid_encoding(x) {
            return None;
        }
        let lut = &rmfe16_tables().decode_lin_lut;
        let b = x.0.to_le_bytes();
        Some(
            lut[0][b[0] as usize]
                ^ lut[1][b[1] as usize]
                ^ lut[2][b[2] as usize]
                ^ lut[3][b[3] as usize]
                ^ lut[4][b[4] as usize]
                ^ lut[5][b[5] as usize]
                ^ lut[6][b[6] as usize]
                ^ lut[7][b[7] as usize],
        )
    }

    /// Linear recode operator `tau = phi o psi : GF2_64 -> Im(phi)` for chaining boolean `AND`
    /// circuit layers.
    #[inline]
    pub fn recode(z: GF2_64) -> GF2_64 {
        Self::encode16(Self::decode16_product(z))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::zk_bitpcs::gf2_rank;
    use dsig_field::rng::SplitMix64;

    fn rand_ext(rng: &mut SplitMix64) -> BinExt {
        BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))
    }

    fn gf2_rank_u64(vecs: &[GF2_64]) -> usize {
        let mut pivots = [0u64; 64];
        let mut rank = 0usize;
        for &v in vecs {
            let mut x = v.0;
            while x != 0 {
                let b = 63 - x.leading_zeros() as usize;
                if pivots[b] != 0 {
                    x ^= pivots[b];
                } else {
                    pivots[b] = x;
                    rank += 1;
                    break;
                }
            }
        }
        rank
    }

    #[test]
    fn rmfe_3_5_exhaustive_linearity_homomorphism_and_subspace() {
        for a in 0u8..8 {
            let ea = Rmfe3_5::encode3(a);
            assert!(Rmfe3_5::is_valid_encoding(ea));
            assert_eq!(Rmfe3_5::decode3_linear(ea), Some(a));
            for b in 0u8..8 {
                let eb = Rmfe3_5::encode3(b);
                assert_eq!(Rmfe3_5::encode3(a ^ b), ea ^ eb);
                let prod = Rmfe3_5::mul_f2_5(ea, eb);
                assert_eq!(Rmfe3_5::decode3_product(prod), a & b, "failed at ({a}, {b})");
            }
        }
        // Exhaustive psi linearity and subspace membership count (exact 2^3 = 8 valid elements).
        let mut valid_count = 0usize;
        for x in 0u8..32 {
            if Rmfe3_5::is_valid_encoding(x) {
                valid_count += 1;
                let bits = Rmfe3_5::decode3_linear(x).unwrap();
                assert_eq!(Rmfe3_5::encode3(bits), x);
            } else {
                assert_eq!(Rmfe3_5::decode3_linear(x), None);
                assert_ne!(Rmfe3_5::dual_syndrome(x), 0);
            }
            for y in 0u8..32 {
                assert_eq!(
                    Rmfe3_5::decode3_product(x ^ y),
                    Rmfe3_5::decode3_product(x) ^ Rmfe3_5::decode3_product(y)
                );
            }
        }
        assert_eq!(valid_count, 8);
        assert!(!Rmfe3_5::is_valid_encoding(32));
    }

    #[test]
    fn rmfe_4_8_exhaustive_linearity_homomorphism_and_subspace() {
        for a in 0u8..16 {
            let ea = Rmfe4_8::encode4(a);
            assert!(Rmfe4_8::is_valid_encoding(ea));
            assert_eq!(Rmfe4_8::decode4_linear(ea), Some(a));
            for b in 0u8..16 {
                let eb = Rmfe4_8::encode4(b);
                assert_eq!(Rmfe4_8::encode4(a ^ b), ea ^ eb);
                let prod = Rmfe4_8::mul_f2_8(ea, eb);
                assert_eq!(Rmfe4_8::decode4_product(prod), a & b, "failed at ({a}, {b})");
            }
        }
        let mut valid_count = 0usize;
        for x in 0u8..=255 {
            if Rmfe4_8::is_valid_encoding(x) {
                valid_count += 1;
                assert_eq!(Rmfe4_8::encode4(Rmfe4_8::decode4_linear(x).unwrap()), x);
            } else {
                assert_eq!(Rmfe4_8::decode4_linear(x), None);
            }
        }
        assert_eq!(valid_count, 16);
    }

    #[test]
    fn rmfe_96_320_basis_ranks_linearity_and_differential_and_gates() {
        let basis = Rmfe96_320::basis();

        // 1. Exact GF(2)-ranks: rank(Im(phi)) = 96, rank(W) = 219, rank(U^2) = 315 = 219 + 96.
        assert_eq!(gf2_rank(basis), 96);
        let mut cross = Vec::with_capacity(96 * 95 / 2);
        let mut squares = Vec::with_capacity(96);
        for i in 0..96usize {
            let (lo_i, hi_i) = if i < 64 { (1u64 << i, 0u32) } else { (0u64, 1u32 << (i - 64)) };
            assert_eq!(Rmfe96_320::encode96(lo_i, hi_i), basis[i]);
            assert!(Rmfe96_320::is_valid_encoding(basis[i]));
            assert_eq!(Rmfe96_320::dual_syndrome(basis[i]), ([0u32; 5], 0u64));
            assert_eq!(Rmfe96_320::decode96_linear(basis[i]), Some((lo_i, hi_i)));

            let sq = basis[i] * basis[i];
            assert_eq!(Rmfe96_320::decode96_product(sq), (lo_i, hi_i));
            squares.push(sq);

            for j in (i + 1)..96 {
                let prod = basis[i] * basis[j];
                assert_eq!(
                    Rmfe96_320::decode96_product(prod),
                    (0, 0),
                    "cross term ({i}, {j}) must vanish under psi"
                );
                cross.push(prod);
            }
        }
        assert_eq!(gf2_rank(&cross), 219, "rank(W) must be 219");
        let mut all_prod = cross;
        all_prod.extend_from_slice(&squares);
        assert_eq!(gf2_rank(&all_prod), 315, "rank(U^2) must be 315 = 219 + 96");

        // 2. Randomized differential tests: linearity, 96-wide AND homomorphism, and multi-layer recode.
        let mut rng = SplitMix64::new(0x96320_0001);
        for _ in 0..5_000 {
            let a_lo = rng.next_u64();
            let a_hi = rng.next_u64() as u32;
            let b_lo = rng.next_u64();
            let b_hi = rng.next_u64() as u32;
            let c_lo = rng.next_u64();
            let c_hi = rng.next_u64() as u32;

            let ea = Rmfe96_320::encode96(a_lo, a_hi);
            let eb = Rmfe96_320::encode96(b_lo, b_hi);
            let ec = Rmfe96_320::encode96(c_lo, c_hi);

            assert!(Rmfe96_320::is_valid_encoding(ea));
            assert_eq!(Rmfe96_320::decode96_linear(ea), Some((a_lo, a_hi)));
            assert_eq!(Rmfe96_320::encode96(a_lo ^ b_lo, a_hi ^ b_hi), ea ^ eb);

            let ab = ea * eb;
            assert_eq!(Rmfe96_320::decode96_product(ab), (a_lo & b_lo, a_hi & b_hi));

            // Multi-layer chained boolean AND via `recode`: `(a & b) & c`.
            let recoded_ab = Rmfe96_320::recode(ab);
            assert!(Rmfe96_320::is_valid_encoding(recoded_ab));
            assert_eq!(
                Rmfe96_320::decode96_product(recoded_ab * ec),
                (a_lo & b_lo & c_lo, a_hi & b_hi & c_hi)
            );

            // `decode96_product` F_2-linearity on arbitrary ambient BinExt elements.
            let r1 = rand_ext(&mut rng);
            let r2 = rand_ext(&mut rng);
            let (p1_lo, p1_hi) = Rmfe96_320::decode96_product(r1);
            let (p2_lo, p2_hi) = Rmfe96_320::decode96_product(r2);
            assert_eq!(Rmfe96_320::decode96_product(r1 ^ r2), (p1_lo ^ p2_lo, p1_hi ^ p2_hi));

            // `dual_syndrome` F_2-linearity on arbitrary ambient BinExt elements.
            let (h1, s1) = Rmfe96_320::dual_syndrome(r1);
            let (h2, s2) = Rmfe96_320::dual_syndrome(r2);
            let (hx, sx) = Rmfe96_320::dual_syndrome(r1 ^ r2);
            assert_eq!(hx, core::array::from_fn(|l| h1[l] ^ h2[l]));
            assert_eq!(sx, s1 ^ s2);
        }

        // 3. Bit-array convenience round-trip.
        let bits_a: [bool; 96] = core::array::from_fn(|i| (i * 7 + 3) % 5 < 2);
        let bits_b: [bool; 96] = core::array::from_fn(|i| (i * 11 + 1) % 3 == 0);
        let expected: [bool; 96] = core::array::from_fn(|i| bits_a[i] && bits_b[i]);
        let prod = Rmfe96_320::encode96_bits(&bits_a) * Rmfe96_320::encode96_bits(&bits_b);
        assert_eq!(Rmfe96_320::decode96_product_bits(prod), expected);
    }

    #[test]
    fn rmfe_96_320_subspace_membership_rejects_all_malformed_inputs() {
        let mut rng = SplitMix64::new(0x96320_BAD1);
        let valid = Rmfe96_320::encode96(rng.next_u64(), rng.next_u64() as u32);
        assert!(Rmfe96_320::is_valid_encoding(valid));

        // Among all 320 canonical basis vectors `X^b * Y^d`, ONLY FOUR lie in `Im(phi)`:
        // * `1` (`bit 0`) and `Y` (`bit 64`) via partition of unity `sum_j L_j(X) = 1`, and
        // * `X^31` (`bit 31`) and `X^31 * Y` (`bit 95`) via Fermat's Little Theorem in `GF(2^5)`
        //   (`alpha^31 = 0` for `alpha = 0` and `alpha^31 = 1` for all 31 nonzero `alpha`)!
        // All other 316 single-bit perturbations MUST be rejected by the 224-bit dual syndrome!
        let mut rejected_single_bits = 0usize;
        let mut accepted_single_bits = Vec::new();
        for bit in 0..320usize {
            let perturbed = valid ^ BinExt::basis(bit);
            if matches!(bit, 0 | 31 | 64 | 95) {
                assert!(
                    Rmfe96_320::is_valid_encoding(perturbed),
                    "Fermat/constant basis bit {bit} must lie in Im(phi)"
                );
                let (lo, hi) = Rmfe96_320::decode96_linear(perturbed).unwrap();
                assert_eq!(Rmfe96_320::encode96(lo, hi), perturbed);
                accepted_single_bits.push(bit);
            } else {
                assert!(!Rmfe96_320::is_valid_encoding(perturbed), "bit {bit} flip escaped subspace check");
                assert_eq!(Rmfe96_320::decode96_linear(perturbed), None);
                let (hi, inner) = Rmfe96_320::dual_syndrome(perturbed);
                assert!(hi != [0; 5] || inner != 0);
                rejected_single_bits += 1;
            }
        }
        assert_eq!(accepted_single_bits, vec![0, 31, 64, 95]);
        assert_eq!(rejected_single_bits, 316);

        // Random elements strictly inside `{deg_X <= 31}` (all 160 high bits zero!) must still be
        // caught by the 64-bit inner `(3, 5)_2` dual checks (probability of accidental hit = 2^-64).
        for _ in 0..2_000 {
            let low_deg_random = BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64() as u32 as u64)));
            assert!(!Rmfe96_320::is_valid_encoding(low_deg_random));
            assert_eq!(Rmfe96_320::decode96_linear(low_deg_random), None);
            let (hi, inner) = Rmfe96_320::dual_syndrome(low_deg_random);
            assert_eq!(hi, [0; 5]);
            assert_ne!(inner, 0);
        }

        // Random ambient `BinExt` elements rejected.
        for _ in 0..2_000 {
            let r = rand_ext(&mut rng);
            assert!(!Rmfe96_320::is_valid_encoding(r));
            assert_eq!(Rmfe96_320::decode96_linear(r), None);
        }

        // Verify the 224-bit syndrome map has full rank 224 on the 320 canonical basis vectors.
        // We check its image on `{X^0..X^31 * Y^0..Y^4}` spans all 64 inner-syndrome bits.
        let mut inner_syns = Vec::with_capacity(160);
        for limb in 0..5usize {
            for deg in 0..32usize {
                let (hi, inner) = Rmfe96_320::dual_syndrome(BinExt::basis(limb * 64 + deg));
                assert_eq!(hi, [0; 5]);
                inner_syns.push(GF2_64(inner));
            }
        }
        assert_eq!(gf2_rank_u64(&inner_syns), 64, "inner syndrome must have full rank 64");
    }

    #[test]
    fn rmfe_16_64_subfield_basis_ranks_and_subspace_rejection() {
        // 1. Verify `z8 = 0xb5edb70665632cca` satisfies `z8^8 + z8^4 + z8^3 + z8 + 1 = 0` in `GF2_64`.
        let z = Rmfe16_64::GF256_ROOT;
        let z2 = z * z;
        let z3 = z2 * z;
        let z4 = z2 * z2;
        let z8 = z4 * z4;
        assert_eq!(z8 ^ z4 ^ z3 ^ z ^ GF2_64::ONE, GF2_64::ZERO);

        // 2. Exhaustive basis-pair checks + exact GF(2)-ranks: `rank(Im) = 16, rank(W) = 40, rank(U^2) = 56`.
        let basis = Rmfe16_64::basis();
        assert_eq!(gf2_rank_u64(basis), 16);
        let mut cross = Vec::with_capacity(16 * 15 / 2);
        let mut squares = Vec::with_capacity(16);
        for i in 0..16usize {
            let bit = 1u16 << i;
            assert_eq!(Rmfe16_64::encode16(bit), basis[i]);
            assert!(Rmfe16_64::is_valid_encoding(basis[i]));
            assert_eq!(Rmfe16_64::dual_syndrome(basis[i]), 0);
            assert_eq!(Rmfe16_64::decode16_linear(basis[i]), Some(bit));

            let sq = basis[i] * basis[i];
            assert_eq!(Rmfe16_64::decode16_product(sq), bit);
            squares.push(sq);

            for j in (i + 1)..16 {
                let prod = basis[i] * basis[j];
                assert_eq!(
                    Rmfe16_64::decode16_product(prod),
                    0,
                    "Rmfe16_64 cross term ({i}, {j}) must vanish under psi"
                );
                cross.push(prod);
            }
        }
        assert_eq!(gf2_rank_u64(&cross), 40, "Rmfe16_64 rank(W) must be 40");
        let mut all_prod = cross;
        all_prod.extend_from_slice(&squares);
        assert_eq!(gf2_rank_u64(&all_prod), 56, "Rmfe16_64 rank(U^2) must be 56 = 40 + 16");

        // 3. Randomized differential tests (linearity, homomorphism, recode, syndrome linearity).
        let mut rng = SplitMix64::new(0x1664_0001);
        for _ in 0..20_000 {
            let a = rng.next_u64() as u16;
            let b = rng.next_u64() as u16;
            let c = rng.next_u64() as u16;
            let ea = Rmfe16_64::encode16(a);
            let eb = Rmfe16_64::encode16(b);
            let ec = Rmfe16_64::encode16(c);
            assert!(Rmfe16_64::is_valid_encoding(ea));
            assert_eq!(Rmfe16_64::decode16_linear(ea), Some(a));
            assert_eq!(Rmfe16_64::encode16(a ^ b), ea ^ eb);
            let ab = ea * eb;
            assert_eq!(Rmfe16_64::decode16_product(ab), a & b);
            assert_eq!(Rmfe16_64::decode16_product(Rmfe16_64::recode(ab) * ec), a & b & c);

            let r1 = GF2_64(rng.next_u64());
            let r2 = GF2_64(rng.next_u64());
            assert_eq!(
                Rmfe16_64::decode16_product(r1 ^ r2),
                Rmfe16_64::decode16_product(r1) ^ Rmfe16_64::decode16_product(r2)
            );
            assert_eq!(
                Rmfe16_64::dual_syndrome(r1 ^ r2),
                Rmfe16_64::dual_syndrome(r1) ^ Rmfe16_64::dual_syndrome(r2)
            );
        }

        // 4. Subspace rejection: among all 64 canonical `X^b` bits, ONLY `1` (`bit 0` = `phi(0x1111)`)
        //    lies in `Im(phi_{16,64})`; all other 63 single-bit flips MUST be rejected!
        let valid = Rmfe16_64::encode16(0xa55a);
        assert_eq!(Rmfe16_64::encode16(0x1111), GF2_64::ONE);
        for bit in 1..64usize {
            let bad = valid ^ GF2_64(1u64 << bit);
            assert!(!Rmfe16_64::is_valid_encoding(bad), "bit {bit} flip escaped Rmfe16_64 subspace check");
            assert_eq!(Rmfe16_64::decode16_linear(bad), None);
            assert_ne!(Rmfe16_64::dual_syndrome(bad), 0);
        }
        let syn_cols: Vec<GF2_64> = (0..64).map(|b| GF2_64(Rmfe16_64::dual_syndrome(GF2_64(1u64 << b)))).collect();
        assert_eq!(gf2_rank_u64(&syn_cols), 48, "Rmfe16_64 dual syndrome must have full rank 48");
        for _ in 0..5_000 {
            let r = GF2_64(rng.next_u64());
            if Rmfe16_64::is_valid_encoding(r) {
                let bits = Rmfe16_64::decode16_linear(r).unwrap();
                assert_eq!(Rmfe16_64::encode16(bits), r);
            } else {
                assert_eq!(Rmfe16_64::decode16_linear(r), None);
            }
        }
    }

    #[test]
    fn rmfe_96_320_cross_language_lean_node_order_and_packed_kat() {
        // Exact bit-for-bit parity against `Dsig.Crypto.RmfeBinExt320.rmfe_96_320_rust_lean_kat`
        // (`pts32 j = little-endian 5-bit F2_5 element j`, so `j = 1 -> 0x01`, lane `3*j + l`).
        let basis = Rmfe96_320::basis();
        for i in 0..96usize {
            let (lo, hi) = if i < 64 { (1u64 << i, 0u32) } else { (0u64, 1u32 << (i - 64)) };
            assert_eq!(Rmfe96_320::encode96(lo, hi), basis[i], "packed lane {i} != basis[{i}]");
        }
        let words = |c0: u64, c1: u64, c2: u64, c3: u64, c4: u64| -> BinExt {
            BinExt([GF2_64(c0), GF2_64(c1), GF2_64(c2), GF2_64(c3), GF2_64(c4)])
        };
        assert_eq!(basis[0], words(0x8000_0001, 0, 0, 0, 0));
        assert_eq!(basis[1], words(0, 0x8000_0001, 0, 0, 0));
        assert_eq!(basis[2], words(0x8000_0001, 0, 0x8000_0001, 0x8000_0001, 0x8000_0001));
        assert_eq!(basis[3], words(0xffff_fffe, 0, 0, 0, 0));
        assert_eq!(basis[4], words(0, 0xffff_fffe, 0, 0, 0));
        assert_eq!(basis[5], words(0xffff_fffe, 0, 0xffff_fffe, 0xffff_fffe, 0xffff_fffe));
        assert_eq!(basis[63], words(0xce1a_917c, 0x0d48_bece, 0x6a45_f670, 0x22fb_386a, 0x7d9c_3522));
        assert_eq!(basis[64], words(0x7d9c_3522, 0xce1a_917c, 0x70d4_8bec, 0x6a45_f670, 0x22fb_386a));
        assert_eq!(basis[95], words(0xc7cd_215c, 0x1f34_8576, 0xbb1f_3484, 0xec7c_d214, 0xb1f3_4856));
        assert_eq!(
            Rmfe96_320::encode96(0xdead_beef_cafe_babe, 0x1234_5678),
            words(0x240a_1fcd, 0xd603_e247, 0x18b6_8031, 0x46d4_b733, 0x4d98_69cf)
        );
    }
}
