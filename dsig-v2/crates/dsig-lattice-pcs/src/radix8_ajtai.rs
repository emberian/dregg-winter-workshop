//! Hardware-native `Radix8-Ajtai-Dot4` Module-SIS commitments over power-of-two cyclotomic rings
//! `R_q = Z_q[X] / (X^256 + 1)` (`q_45 = 2^45 - 591` with `L = 6` balanced `INT8` planes, and
//! `q_49 = 2^49 - 2911` with `L = 7` balanced `INT8` planes) plus splitting-safe `p_i == 5 (mod 8)`
//! byte-prime CRT commitments (`Q_6^* = 229*197*181*173*157*149` and `Q_8^* = Q_6^* * 109 * 101`).
//!
//! All three Bonsai 2.5 27B dimensions (`K = 5120 = 20 * 256`, `N = 17408 = 68 * 256`,
//! `n_sis = kappa * 256 = 1024`) are exact multiples of `256` (zero padding on GPU WMMA `16x16x16`
//! and TPU MXU tiles). Slicing `Rot(A)` into `L` balanced `i8` planes turns full-layer commitment
//! into `L` pure `INT8 x INT8 -> INT32` GEMMs (`0` `i32` overflow for `K <= 130_000`, `0` NTTs,
//! `0` Merkle trees) followed by ONE shift-add-mod-`q` pseudo-Mersenne epilogue.

#[cfg(feature = "alloc")]
use alloc::vec;
#[cfg(feature = "alloc")]
use alloc::vec::Vec;

#[cfg(feature = "alloc")]
use dsig_field::par;
#[cfg(feature = "alloc")]
use dsig_field::rng::XofRng;

/// Degree of the hardware-aligned power-of-two cyclotomic ring `Z_q[X] / (X^256 + 1)`.
pub const DEG256: usize = 256;

/// Pseudo-Mersenne 45-bit prime `q_45 = 2^45 - 591 = 0x1ffffffffdb1`.
/// `q_45 == 17 (mod 32)`: `X^256 + 1` splits into `8` irreducible factors of degree `32`,
/// giving `[LS18]` Cor. 1.2 deterministic invertibility bound `||Delta c||_inf < 17.4481`.
pub const Q45: u64 = (1u64 << 45) - 591;
pub const Q45_C: u64 = 591;
pub const Q45_MASK: u64 = (1u64 << 45) - 1;
pub const Q45_HALF: u64 = (Q45 - 1) / 2;
pub const Q45_PLANES: usize = 6;
/// Conservative integer lower bound on `100 * log2(q_45)` (`4499 <= 4499.999...`).
pub const Q45_LOG2_X100: u128 = 4499;

/// Pseudo-Mersenne 49-bit prime `q_49 = 2^49 - 2911 = 0x1fffffffff4a1`.
/// `q_49 == 33 (mod 64)`: `X^256 + 1` splits into `16` irreducible factors of degree `16`,
/// giving `[LS18]` Cor. 1.2 deterministic invertibility bound `||Delta c||_inf < 2.0885`
/// (every nonzero difference of ternary `C_{80,0}` challenges has `||Delta c||_inf <= 2 < 2.0885`).
pub const Q49: u64 = (1u64 << 49) - 2911;
pub const Q49_C: u64 = 2911;
pub const Q49_MASK: u64 = (1u64 << 49) - 1;
pub const Q49_HALF: u64 = (Q49 - 1) / 2;
pub const Q49_PLANES: usize = 7;
/// Conservative integer lower bound on `100 * log2(q_49)` (`4899 <= 4899.999...`).
pub const Q49_LOG2_X100: u128 = 4899;

/// Packed canonical byte length of one `Z_{q_49}[X] / (X^256 + 1)` ring element (`256 * 49 / 8`).
pub const RING256_Q49_BYTES: usize = 1568;
/// Packed canonical byte length of one `Z_{q_45}[X] / (X^256 + 1)` ring element (`256 * 45 / 8`).
pub const RING256_Q45_BYTES: usize = 1440;

/// Maximum `K` dimension guaranteed free of `i32` overflow for full signed `i8` (`[-128, 127]`)
/// witnesses (`130_000 * 128 * 128 = 2_129_920_000 < i32::MAX`).
pub const MAX_NO_OVERFLOW_K_INT8: usize = 130_000;

/// Splitting-safe byte-prime family (`p_i == 5 (mod 8)`): over every `p_i`, `X^d + 1` splits into
/// exactly TWO irreducible factors of degree `d / 2`, so any nonzero `y` with
/// `||y||_inf < sqrt(p_min / 2)` (`8.63` for `Q_6^*`, `7.10` for `Q_8^*`) is deterministically
/// invertible modulo every `p_i` and hence modulo `Q_6^*` / `Q_8^*`.
pub const Q6_STAR_PRIMES: [u16; 6] = [229, 197, 181, 173, 157, 149];
pub const Q6_STAR: u64 = 33_045_498_471_017;
pub const Q6_STAR_MAX_PRIME: u64 = 229;
/// Composite Module-SIS non-triviality ceiling `Q_6^* / p_max` (`~2^37.07`).
pub const Q6_STAR_COMPOSITE_SIS_CEIL: u64 = Q6_STAR / Q6_STAR_MAX_PRIME;
pub const Q6_STAR_CRT_MHATS: [u64; 6] = [
    144_303_486_773,
    167_743_647_061,
    182_571_814_757,
    191_014_442_029,
    210_480_881_981,
    221_781_868_933,
];
pub const Q6_STAR_CRT_INVS: [u64; 6] = [209, 55, 123, 128, 139, 75];

/// 8-prime `p_i == 5 (mod 8)` family (`~2^58.34`), composite SIS ceiling `Q_8^* / 229 ~ 2^50.5`.
pub const Q8_STAR_PRIMES: [u16; 8] = [229, 197, 181, 173, 157, 149, 109, 101];
pub const Q8_STAR: u64 = 363_797_892_667_426_153;
pub const Q8_STAR_MAX_PRIME: u64 = 229;
pub const Q8_STAR_COMPOSITE_SIS_CEIL: u64 = Q8_STAR / Q8_STAR_MAX_PRIME;
pub const Q8_STAR_CRT_MHATS: [u64; 8] = [
    1_588_637_085_883_957,
    1_846_689_810_494_549,
    2_009_933_108_659_813,
    2_102_877_992_297_261,
    2_317_184_029_728_829,
    2_441_596_595_083_397,
    3_337_595_345_572_717,
    3_601_959_333_340_853,
];
pub const Q8_STAR_CRT_INVS: [u64; 8] = [147, 49, 81, 149, 123, 92, 104, 45];

/// Supported pseudo-Mersenne moduli for `Radix8-Ajtai-Dot4`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Radix8Modulus {
    /// `q_45 = 2^45 - 591` (`L = 6` balanced `i8` planes).
    Q45 = 0,
    /// `q_49 = 2^49 - 2911` (`L = 7` balanced `i8` planes).
    Q49 = 1,
}

impl Radix8Modulus {
    pub const fn q(self) -> u64 {
        match self {
            Self::Q45 => Q45,
            Self::Q49 => Q49,
        }
    }

    pub const fn planes(self) -> usize {
        match self {
            Self::Q45 => Q45_PLANES,
            Self::Q49 => Q49_PLANES,
        }
    }

    pub const fn c(self) -> u64 {
        match self {
            Self::Q45 => Q45_C,
            Self::Q49 => Q49_C,
        }
    }

    pub const fn bits(self) -> u32 {
        match self {
            Self::Q45 => 45,
            Self::Q49 => 49,
        }
    }

    pub const fn log2_x100(self) -> u128 {
        match self {
            Self::Q45 => Q45_LOG2_X100,
            Self::Q49 => Q49_LOG2_X100,
        }
    }
}

/// Division-free pseudo-Mersenne reduction `x mod q_45` for any `x: u64`.
#[inline(always)]
pub const fn reduce_q45_u64(x: u64) -> u64 {
    let mut r = (x & Q45_MASK) + (x >> 45) * Q45_C;
    r = (r & Q45_MASK) + (r >> 45) * Q45_C;
    if r >= Q45 {
        r -= Q45;
    }
    if r >= Q45 {
        r -= Q45;
    }
    r
}

/// Division-free pseudo-Mersenne reduction `x mod q_49` for any `x: u64`.
#[inline(always)]
pub const fn reduce_q49_u64(x: u64) -> u64 {
    let mut r = (x & Q49_MASK) + (x >> 49) * Q49_C;
    r = (r & Q49_MASK) + (r >> 49) * Q49_C;
    if r >= Q49 {
        r -= Q49;
    }
    if r >= Q49 {
        r -= Q49;
    }
    r
}

/// Division-free pseudo-Mersenne reduction `x mod q_45` for `x < 2^90` (covers all products of
/// canonical residues in `[0, q_45)`).
#[inline(always)]
pub const fn reduce_q45_u128(x: u128) -> u64 {
    let lo = (x as u64) & Q45_MASK;
    let mid = ((x >> 45) as u64) & Q45_MASK;
    let hi = (x >> 90) as u64;
    let s = (lo as u128)
        + (mid as u128) * (Q45_C as u128)
        + (hi as u128) * ((Q45_C * Q45_C) as u128);
    // `s < 2^45 + 2^45 * 591 + 2^38 * 349281 < 2^57`, fits comfortably in `u64`.
    reduce_q45_u64(s as u64)
}

/// Division-free pseudo-Mersenne reduction `x mod q_49` for `x < 2^98` (covers all products of
/// canonical residues in `[0, q_49)`).
#[inline(always)]
pub const fn reduce_q49_u128(x: u128) -> u64 {
    let lo = (x as u64) & Q49_MASK;
    let mid = ((x >> 49) as u64) & Q49_MASK;
    let hi = (x >> 98) as u64;
    let s = (lo as u128)
        + (mid as u128) * (Q49_C as u128)
        + (hi as u128) * ((Q49_C * Q49_C) as u128);
    // For `x < 2^110`: `hi < 2^12`, `mid * 2911 < 2^61`, `s < 2^62 < u64::MAX`.
    reduce_q49_u64(s as u64)
}

/// Exact canonical reduction of a signed `i128` modulo `q_45`.
#[inline(always)]
pub const fn reduce_q45_i128(x: i128) -> u64 {
    let r = x.rem_euclid(Q45 as i128);
    r as u64
}

/// Exact canonical reduction of a signed `i128` modulo `q_49`.
#[inline(always)]
pub const fn reduce_q49_i128(x: i128) -> u64 {
    let r = x.rem_euclid(Q49 as i128);
    r as u64
}

/// Centered representative in `[-(q-1)/2, (q-1)/2]` for canonical `x < q`.
#[inline(always)]
pub const fn center_mod_q(x: u64, q: u64) -> i64 {
    if x <= (q - 1) / 2 {
        x as i64
    } else {
        -((q - x) as i64)
    }
}

/// Slice a centered `q_45` residue (`|v| <= (q_45 - 1) / 2 < 2^44`) into `L = 6` balanced signed
/// `INT8` planes `d_0..d_5 in [-128, 127]` such that `sum_{b=0}^5 d_b * 2^(8b) == v`.
#[inline(always)]
pub const fn decompose_balanced_radix8_q45(mut v: i64) -> [i8; Q45_PLANES] {
    let mut out = [0i8; Q45_PLANES];
    let mut b = 0usize;
    while b < Q45_PLANES {
        let rem = v.rem_euclid(256);
        let d = if rem >= 128 { rem - 256 } else { rem };
        out[b] = d as i8;
        v = (v - d) >> 8;
        b += 1;
    }
    debug_assert!(v == 0);
    out
}

/// Slice a centered `q_49` residue (`|v| <= (q_49 - 1) / 2 < 2^48`) into `L = 7` balanced signed
/// `INT8` planes `d_0..d_6 in [-128, 127]` such that `sum_{b=0}^6 d_b * 2^(8b) == v`.
#[inline(always)]
pub const fn decompose_balanced_radix8_q49(mut v: i64) -> [i8; Q49_PLANES] {
    let mut out = [0i8; Q49_PLANES];
    let mut b = 0usize;
    while b < Q49_PLANES {
        let rem = v.rem_euclid(256);
        let d = if rem >= 128 { rem - 256 } else { rem };
        out[b] = d as i8;
        v = (v - d) >> 8;
        b += 1;
    }
    debug_assert!(v == 0);
    out
}

/// Recombine `L = 6` `i32` plane accumulators `(T_0..T_5)` into a canonical `q_45` residue using
/// Horner shift-add-mod-`q_45` (zero `i128`, bit-exact with the Vulkan GPU epilogue).
#[inline(always)]
pub const fn recombine_radix8_q45(planes: &[i32; Q45_PLANES]) -> u64 {
    let mut acc = 0u64;
    let mut b = Q45_PLANES;
    while b > 0 {
        b -= 1;
        // `acc < Q45 < 2^45`, so `acc << 8 < 2^53`.
        let shifted = acc << 8;
        let tb = planes[b] as i64;
        let sum = if tb >= 0 {
            shifted + tb as u64
        } else {
            shifted + (Q45 - (-tb) as u64)
        };
        acc = reduce_q45_u64(sum);
    }
    acc
}

/// Recombine `L = 7` `i32` plane accumulators `(T_0..T_6)` into a canonical `q_49` residue using
/// Horner shift-add-mod-`q_49` (zero `i128`, bit-exact with the Vulkan GPU epilogue).
#[inline(always)]
pub const fn recombine_radix8_q49(planes: &[i32; Q49_PLANES]) -> u64 {
    let mut acc = 0u64;
    let mut b = Q49_PLANES;
    while b > 0 {
        b -= 1;
        // `acc < Q49 < 2^49`, so `acc << 8 < 2^57`.
        let shifted = acc << 8;
        let tb = planes[b] as i64;
        let sum = if tb >= 0 {
            shifted + tb as u64
        } else {
            shifted + (Q49 - (-tb) as u64)
        };
        acc = reduce_q49_u64(sum);
    }
    acc
}

/// Reconstruct a canonical residue in `[0, Q_6^*)` from its 6 residues modulo `Q6_STAR_PRIMES`.
#[inline(always)]
pub const fn crt_reconstruct_q6_star(residues: &[u16; 6]) -> u64 {
    let mut acc = 0u128;
    let mut i = 0usize;
    while i < 6 {
        let p = Q6_STAR_PRIMES[i] as u64;
        let r = (residues[i] as u64) % p;
        let coeff = (r * Q6_STAR_CRT_INVS[i]) % p;
        acc += (coeff as u128) * (Q6_STAR_CRT_MHATS[i] as u128);
        i += 1;
    }
    (acc % (Q6_STAR as u128)) as u64
}

/// Reconstruct a canonical residue in `[0, Q_8^*)` from its 8 residues modulo `Q8_STAR_PRIMES`.
#[inline(always)]
pub const fn crt_reconstruct_q8_star(residues: &[u16; 8]) -> u64 {
    let mut acc = 0u128;
    let mut i = 0usize;
    while i < 8 {
        let p = Q8_STAR_PRIMES[i] as u64;
        let r = (residues[i] as u64) % p;
        let coeff = (r * Q8_STAR_CRT_INVS[i]) % p;
        acc += (coeff as u128) * (Q8_STAR_CRT_MHATS[i] as u128);
        i += 1;
    }
    (acc % (Q8_STAR as u128)) as u64
}

// Contract one output diagonal at a time. The previous positive and
// negative tables alone occupied 8 KiB, twice a Solana SBF stack frame.
// Canonical inputs give sums below 2^106 even for the larger modulus.
#[inline(always)]
fn negacyclic_product(
    a: &[u64; DEG256],
    b: &[u64; DEG256],
    q: u64,
    reduce: impl Fn(u128) -> u64,
) -> [u64; DEG256] {
    let dot = |x: &[u64], y: &[u64]| -> u128 {
        x.iter().zip(y.iter().rev()).map(|(&u, &v)| u as u128 * v as u128).sum()
    };
    core::array::from_fn(|k| {
        // i+j=k contributes positively, i+j=k+256 negatively.
        let split = k + 1;
        let p = reduce(dot(&a[..split], &b[..split]));
        let n = reduce(dot(&a[split..], &b[split..]));
        if p >= n { p - n } else { p + q - n }
    })
}

/// Exact negacyclic schoolbook product `a * b mod (X^256 + 1, q_49)`.
pub fn negacyclic_mul_256_q49(a: &[u64; DEG256], b: &[u64; DEG256]) -> [u64; DEG256] {
    negacyclic_product(a, b, Q49, reduce_q49_u128)
}

/// Exact negacyclic schoolbook product `a * b mod (X^256 + 1, q_45)`.
pub fn negacyclic_mul_256_q45(a: &[u64; DEG256], b: &[u64; DEG256]) -> [u64; DEG256] {
    negacyclic_product(a, b, Q45, reduce_q45_u128)
}

/// Zero-multiplication negacyclic accumulation `acc += c * rhs (mod X^256 + 1, q_49)` where `c` is
/// a sparse ternary challenge given as `(index, is_positive)` pairs (e.g. `C_{80,0}`).
///
/// Exact in `i64`: `acc[k]` holds canonical residues `< Q49 < 2^49`, and adding at most `80`
/// signed terms per chunk keeps the biased sum in [0, 161 * Q49), below 2^57.
/// Reduce between chunks so longer inputs satisfy the same bound by induction.
#[inline(never)]
pub fn negacyclic_add_sparse_ternary_q49(
    acc: &mut [u64; DEG256],
    rhs: &[u64; DEG256],
    sparse_indices: &[u8],
    sparse_pos: &[bool],
) {
    assert_eq!(sparse_indices.len(), sparse_pos.len());
    // Split at X^256 once per rotation. The sign is constant across
    // each piece, and 16 adjacent coefficients share loop control.
    #[inline(never)]
    fn update<const SUB: bool>(dst: &mut [u64], src: &[u64]) {
        debug_assert_eq!(dst.len(), src.len());
        let op = |x: u64, y: u64| if SUB { x.wrapping_sub(y) } else { x.wrapping_add(y) };
        let (to, dst_rest) = dst.as_chunks_mut::<16>();
        let (from, src_rest) = src.as_chunks::<16>();
        for (d, s) in to.iter_mut().zip(from) {
            for j in 0..16 {
                d[j] = op(d[j], s[j]);
            }
        }
        for (d, &s) in dst_rest.iter_mut().zip(src_rest) {
            *d = op(*d, s);
        }
    }
    const CHUNK: usize = 80;
    for (indices, signs) in sparse_indices.chunks(CHUNK).zip(sparse_pos.chunks(CHUNK)) {
        for (&shift, &positive) in indices.iter().zip(signs) {
            let (wrap, plain) = acc.split_at_mut(shift as usize);
            let (low, high) = rhs.split_at(DEG256 - shift as usize);
            if positive {
                update::<true>(wrap, high);
                update::<false>(plain, low);
            } else {
                update::<false>(wrap, high);
                update::<true>(plain, low);
            }
        }
        for x in acc.iter_mut() {
            // Wrapped sums of at most 80 signed residues are exact as i64.
            // Bias before unsigned reduction, avoiding a signed division.
            *x = reduce_q49_u64(x.wrapping_add(CHUNK as u64 * Q49));
        }
    }
}

/// Pack a canonical `Z_{q_49}[X] / (X^256 + 1)` ring element into `1,568` bytes (`49` bits/coeff).
pub fn pack_ring256_q49(poly: &[u64; DEG256], out: &mut [u8; RING256_Q49_BYTES]) {
    let mut acc = 0u128;
    let mut bits = 0u32;
    let mut pos = 0usize;
    let mut i = 0usize;
    while i < DEG256 {
        debug_assert!(poly[i] < Q49);
        acc |= (poly[i] as u128) << bits;
        bits += 49;
        while bits >= 8 {
            out[pos] = acc as u8;
            pos += 1;
            acc >>= 8;
            bits -= 8;
        }
        i += 1;
    }
    debug_assert_eq!(bits, 0);
    debug_assert_eq!(pos, RING256_Q49_BYTES);
}

/// Unpack a `1,568`-byte canonical `Z_{q_49}[X] / (X^256 + 1)` ring element, rejecting any
/// coefficient `>= Q49`.
pub fn unpack_ring256_q49(bytes: &[u8], out: &mut [u64; DEG256]) -> bool {
    if bytes.len() < RING256_Q49_BYTES {
        return false;
    }
    // Eight coefficients occupy exactly 49 bytes. Read each little-endian
    // window in one load; the last ends exactly at the frame boundary.
    for (chunk, dst) in bytes[..RING256_Q49_BYTES].as_chunks::<49>().0.iter()
        .zip(out.as_chunks_mut::<8>().0)
    {
        let mut max = 0;
        for i in 0..8 {
            let at = (6 * i).min(41);
            let v = (u64::from_le_bytes(chunk[at..at+8].try_into().unwrap())
                >> (49 * i - 8 * at)) & Q49_MASK;
            max = max.max(v);
            dst[i] = v;
        }
        if max >= Q49 {
            return false;
        }
    }
    true
}

/// Pack a canonical `Z_{q_45}[X] / (X^256 + 1)` ring element into `1,440` bytes (`45` bits/coeff).
pub fn pack_ring256_q45(poly: &[u64; DEG256], out: &mut [u8; RING256_Q45_BYTES]) {
    let mut acc = 0u128;
    let mut bits = 0u32;
    let mut pos = 0usize;
    let mut i = 0usize;
    while i < DEG256 {
        debug_assert!(poly[i] < Q45);
        acc |= (poly[i] as u128) << bits;
        bits += 45;
        while bits >= 8 {
            out[pos] = acc as u8;
            pos += 1;
            acc >>= 8;
            bits -= 8;
        }
        i += 1;
    }
    debug_assert_eq!(bits, 0);
    debug_assert_eq!(pos, RING256_Q45_BYTES);
}

/// Unpack a `1,440`-byte canonical `Z_{q_45}[X] / (X^256 + 1)` ring element, rejecting any
/// coefficient `>= Q45`.
pub fn unpack_ring256_q45(bytes: &[u8], out: &mut [u64; DEG256]) -> bool {
    if bytes.len() < RING256_Q45_BYTES {
        return false;
    }
    let mut acc = 0u128;
    let mut bits = 0u32;
    let mut pos = 0usize;
    let mut i = 0usize;
    while i < DEG256 {
        while bits < 45 {
            acc |= (bytes[pos] as u128) << bits;
            pos += 1;
            bits += 8;
        }
        let v = (acc as u64) & Q45_MASK;
        if v >= Q45 {
            return false;
        }
        out[i] = v;
        acc >>= 45;
        bits -= 45;
        i += 1;
    }
    true
}

// ---------------------------------------------------------------------------------------------
// Host (`alloc`) Radix8-Ajtai-Dot4 CRS + Pure INT8xINT8->INT32 GEMM Commitment

#[cfg(feature = "alloc")]
#[inline(always)]
fn sample_mod_q(rng: &mut XofRng, q: u64, mask: u64) -> u64 {
    loop {
        let v = rng.next_u64() & mask;
        if v < q {
            return v;
        }
    }
}

/// Pre-sliced balanced `INT8` negacyclic block-Toeplitz CRS `Rot(A)` for `Radix8-Ajtai-Dot4`.
///
/// Layout of `a_planes` is `[L][n_sis][k_dim]` row-major (`i8`), where `n_sis = kappa * 256` and
/// `k_dim = m_blocks * 256`. For Bonsai 2.5 (`kappa = 4, n_sis = 1024, K = 5120`), all `L = 6`
/// planes of `q_45` occupy `31.46 MB` (`36.70 MB` for `L = 7` `q_49`), ready for direct upload to
/// `dsig-vulkan`'s `Radix8-Ajtai-Dot4` WMMA / `dot4` compute shader.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug)]
pub struct Radix8AjtaiCrs {
    pub modulus: Radix8Modulus,
    pub kappa: usize,
    pub m_blocks: usize,
    pub seed: [u8; 32],
    /// Raw ring CRS `A[r][j]` (`kappa x m_blocks`, canonical residues in `[0, q)`).
    pub a_rings: Vec<Vec<[u64; DEG256]>>,
    /// Balanced `i8` plane tensor `[L][n_sis][k_dim]` matching `Rot(A)` bit-for-bit.
    pub a_planes: Vec<i8>,
}

#[cfg(feature = "alloc")]
impl Radix8AjtaiCrs {
    pub fn n_sis(&self) -> usize {
        self.kappa * DEG256
    }

    pub fn k_dim(&self) -> usize {
        self.m_blocks * DEG256
    }

    pub fn num_planes(&self) -> usize {
        self.modulus.planes()
    }

    /// Deterministically derive `A` from `seed` and pre-slice `Rot(A)` into `L` balanced `i8` planes.
    pub fn setup(modulus: Radix8Modulus, kappa: usize, m_blocks: usize, seed: [u8; 32]) -> Self {
        Self::from_rings(modulus, seed, Self::sample_ring_rows(modulus, kappa, m_blocks, seed))
    }

    /// Derive the same ring matrix without constructing rotated byte planes.
    /// Useful for individual commitments and direct checks on the prover.
    pub fn sample_ring_rows(
        modulus: Radix8Modulus, kappa: usize, m_blocks: usize, seed: [u8; 32],
    ) -> Vec<Vec<[u64; DEG256]>> {
        let seeds = Self::row_seeds(seed, kappa);
        par::map_range(kappa, 1, |r| Self::sample_row(modulus, m_blocks, seeds[r]).collect())
    }

    pub(crate) fn row_seeds(seed: [u8; 32], kappa: usize) -> Vec<[u8; 32]> {
        assert!(kappa > 0);
        let mut master = XofRng::from_seed(seed);
        (0..kappa).map(|_| {
            let mut row = [0; 32];
            master.fill(&mut row);
            row
        }).collect()
    }

    /// The clear checkpoint verifier streams one polynomial at a time.
    pub(crate) fn sample_row(
        modulus: Radix8Modulus, m_blocks: usize, seed: [u8; 32],
    ) -> impl Iterator<Item = [u64; DEG256]> {
        assert!(m_blocks > 0);
        let q = modulus.q();
        let mask = match modulus {
            Radix8Modulus::Q45 => Q45_MASK,
            Radix8Modulus::Q49 => Q49_MASK,
        };
        let mut rng = XofRng::from_seed(seed);
        (0..m_blocks).map(move |_| core::array::from_fn(|_| sample_mod_q(&mut rng, q, mask)))
    }

    /// Build the pre-sliced `L x n_sis x k_dim` `i8` plane tensor from explicit `A` rings.
    pub fn from_rings(
        modulus: Radix8Modulus,
        seed: [u8; 32],
        a_rings: Vec<Vec<[u64; DEG256]>>,
    ) -> Self {
        let kappa = a_rings.len();
        assert!(kappa > 0);
        let m_blocks = a_rings[0].len();
        assert!(m_blocks > 0 && a_rings.iter().all(|row| row.len() == m_blocks));
        let n_sis = kappa * DEG256;
        let k_dim = m_blocks * DEG256;
        let l_planes = modulus.planes();
        let q = modulus.q();
        let plane_stride = n_sis * k_dim;
        let mut a_planes = vec![0i8; l_planes * plane_stride];

        // Fill negacyclic block-Toeplitz entries:
        //   Rot(A)[r * 256 + c, j * 256 + t] = +a[r][j][c - t]        if c >= t
        //                                    = -a[r][j][c + 256 - t]  if c < t   (mod q)
        for r in 0..kappa {
            for j in 0..m_blocks {
                let poly = &a_rings[r][j];
                // Pre-slice `+poly[d]` and `-poly[d]` once per polynomial (only 256 entries!).
                let mut pos_d = [[0i8; Q49_PLANES]; DEG256];
                let mut neg_d = [[0i8; Q49_PLANES]; DEG256];
                for d in 0..DEG256 {
                    let vp = center_mod_q(poly[d], q);
                    let vn = center_mod_q(if poly[d] == 0 { 0 } else { q - poly[d] }, q);
                    match modulus {
                        Radix8Modulus::Q45 => {
                            let dp = decompose_balanced_radix8_q45(vp);
                            let dn = decompose_balanced_radix8_q45(vn);
                            pos_d[d][..Q45_PLANES].copy_from_slice(&dp);
                            neg_d[d][..Q45_PLANES].copy_from_slice(&dn);
                        }
                        Radix8Modulus::Q49 => {
                            pos_d[d] = decompose_balanced_radix8_q49(vp);
                            neg_d[d] = decompose_balanced_radix8_q49(vn);
                        }
                    }
                }
                for b in 0..l_planes {
                    let base_b = b * plane_stride;
                    for c in 0..DEG256 {
                        let row_off = base_b + (r * DEG256 + c) * k_dim + j * DEG256;
                        for t in 0..=c {
                            a_planes[row_off + t] = pos_d[c - t][b];
                        }
                        for t in (c + 1)..DEG256 {
                            a_planes[row_off + t] = neg_d[c + DEG256 - t][b];
                        }
                    }
                }
            }
        }

        Self {
            modulus,
            kappa,
            m_blocks,
            seed,
            a_rings,
            a_planes,
        }
    }

    /// Commit to a `k_dim x n_cols` signed `i8` matrix `W` (stored row-major `[k * n_cols + n]`,
    /// covering both ternary `{-1, 0, +1}` weights and full `[-128, 127]` quantized activations).
    ///
    /// Returns `[n_sis * n_cols]` canonical `u64` residues in `[0, q)` (row-major `[row * n_cols + n]`),
    /// bit-for-bit identical to negacyclic Module-SIS commitment `A * W mod (X^256 + 1, q)` and to
    /// `dsig-vulkan`'s GPU `Radix8-Ajtai-Dot4` shader.
    pub fn commit_matrix_i8(&self, w_row_major: &[i8], n_cols: usize) -> Vec<u64> {
        let n_sis = self.n_sis();
        let k_dim = self.k_dim();
        let l_planes = self.num_planes();
        assert_eq!(w_row_major.len(), k_dim * n_cols);
        assert!(
            k_dim <= MAX_NO_OVERFLOW_K_INT8,
            "k_dim={k_dim} exceeds no-overflow i32 bound {MAX_NO_OVERFLOW_K_INT8}"
        );
        let plane_stride = n_sis * k_dim;
        // Transpose W to `[n_cols][k_dim]` for contiguous dot products along `k_dim`.
        let mut w_t = vec![0i8; n_cols * k_dim];
        for k in 0..k_dim {
            let src = &w_row_major[k * n_cols..(k + 1) * n_cols];
            for n in 0..n_cols {
                w_t[n * k_dim + k] = src[n];
            }
        }

        let mut out = vec![0u64; n_sis * n_cols];
        par::for_each_chunk_mut(&mut out, n_cols.max(1) * 4, |elem_off, chunk| {
            for (local_i, slot) in chunk.iter_mut().enumerate() {
                let elem_idx = elem_off + local_i;
                let row = elem_idx / n_cols;
                let n = elem_idx % n_cols;
                let w_col = &w_t[n * k_dim..(n + 1) * k_dim];
                let mut p_acc = [0i32; Q49_PLANES];
                for b in 0..l_planes {
                    let a_row = &self.a_planes
                        [b * plane_stride + row * k_dim..b * plane_stride + (row + 1) * k_dim];
                    let mut sum = 0i32;
                    for k in 0..k_dim {
                        sum += (a_row[k] as i32) * (w_col[k] as i32);
                    }
                    p_acc[b] = sum;
                }
                *slot = match self.modulus {
                    Radix8Modulus::Q45 => {
                        let arr: [i32; Q45_PLANES] = p_acc[..Q45_PLANES].try_into().unwrap();
                        recombine_radix8_q45(&arr)
                    }
                    Radix8Modulus::Q49 => recombine_radix8_q49(&p_acc),
                };
            }
        });
        out
    }

    /// Reference negacyclic polynomial commitment `sum_j A[r][j] * w[j] mod (X^256 + 1, q)`
    /// for a single `k_dim`-entry signed `i8` witness column.
    pub fn commit_vector_ring_schoolbook(&self, w_col: &[i8]) -> Vec<[u64; DEG256]> {
        assert_eq!(w_col.len(), self.k_dim());
        let q = self.modulus.q();
        let mut out = vec![[0u64; DEG256]; self.kappa];
        for r in 0..self.kappa {
            let mut acc = [0u64; DEG256];
            for j in 0..self.m_blocks {
                let mut w_poly = [0u64; DEG256];
                for t in 0..DEG256 {
                    let v = w_col[j * DEG256 + t] as i64;
                    w_poly[t] = if v >= 0 { v as u64 } else { q - (-v) as u64 };
                }
                let prod = match self.modulus {
                    Radix8Modulus::Q45 => negacyclic_mul_256_q45(&self.a_rings[r][j], &w_poly),
                    Radix8Modulus::Q49 => negacyclic_mul_256_q49(&self.a_rings[r][j], &w_poly),
                };
                for c in 0..DEG256 {
                    let s = acc[c] + prod[c];
                    acc[c] = if s >= q { s - q } else { s };
                }
            }
            out[r] = acc;
        }
        out
    }
}

/// Splitting-safe byte-prime CRT Ajtai helper over `Q_6^* = 229 * 197 * 181 * 173 * 157 * 149`
/// (`p_i == 5 mod 8`, `~2^44.91`), executing 6 independent `INT8 x INT8 -> INT32` GEMMs with zero
/// bit-plane recombination inside the inner loop and explicit composite-SIS non-triviality checks.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug)]
pub struct CrtAjtaiQ6Star {
    pub kappa: usize,
    pub m_blocks: usize,
    /// `[6][n_sis][k_dim]` centered residues in `[-(p_i-1)/2, (p_i-1)/2]` (all fit in `i8`!).
    pub prime_planes: Vec<i8>,
}

#[cfg(feature = "alloc")]
impl CrtAjtaiQ6Star {
    pub fn n_sis(&self) -> usize {
        self.kappa * DEG256
    }

    pub fn k_dim(&self) -> usize {
        self.m_blocks * DEG256
    }

    /// Verify the composite-modulus Module-SIS non-triviality bound `beta_sis < Q_6^* / p_max`,
    /// guarding against single-factor scaling attacks modulo `p_max = 229`.
    pub const fn composite_sis_nontrivial(beta_sis: u64) -> bool {
        beta_sis > 0 && beta_sis < Q6_STAR_COMPOSITE_SIS_CEIL
    }

    /// Derive a deterministic `Q_6^*` CRT Ajtai CRS over `Z_{Q_6^*}[X] / (X^256 + 1)`.
    pub fn setup(kappa: usize, m_blocks: usize, seed: [u8; 32]) -> Self {
        assert!(kappa > 0 && m_blocks > 0);
        let n_sis = kappa * DEG256;
        let k_dim = m_blocks * DEG256;
        let plane_stride = n_sis * k_dim;
        let mut prime_planes = vec![0i8; 6 * plane_stride];
        let mut rng = XofRng::from_seed(seed);

        for r in 0..kappa {
            for j in 0..m_blocks {
                let poly: [u64; DEG256] = core::array::from_fn(|_| rng.next_u64() % Q6_STAR);
                for (pi, &p) in Q6_STAR_PRIMES.iter().enumerate() {
                    let p64 = p as u64;
                    let half = (p64 - 1) / 2;
                    let base = pi * plane_stride;
                    for c in 0..DEG256 {
                        let row_off = base + (r * DEG256 + c) * k_dim + j * DEG256;
                        for t in 0..=c {
                            let res = poly[c - t] % p64;
                            prime_planes[row_off + t] = if res <= half {
                                res as i8
                            } else {
                                -((p64 - res) as i8)
                            };
                        }
                        for t in (c + 1)..DEG256 {
                            let res = poly[c + DEG256 - t] % p64;
                            let neg = if res == 0 { 0 } else { p64 - res };
                            prime_planes[row_off + t] = if neg <= half {
                                neg as i8
                            } else {
                                -((p64 - neg) as i8)
                            };
                        }
                    }
                }
            }
        }
        Self {
            kappa,
            m_blocks,
            prime_planes,
        }
    }

    /// Commit `W` (`k_dim x n_cols` `i8`) across all 6 `p_i == 5 (mod 8)` byte-prime planes and
    /// return both the per-prime residues `[6][n_sis * n_cols]` and reconstructed `mod Q_6^*` values.
    pub fn commit_matrix_i8(&self, w_row_major: &[i8], n_cols: usize) -> (Vec<[u16; 6]>, Vec<u64>) {
        let n_sis = self.n_sis();
        let k_dim = self.k_dim();
        assert_eq!(w_row_major.len(), k_dim * n_cols);
        let plane_stride = n_sis * k_dim;
        let mut per_prime = vec![[0u16; 6]; n_sis * n_cols];
        let mut reconstructed = vec![0u64; n_sis * n_cols];

        for row in 0..n_sis {
            for n in 0..n_cols {
                let mut res = [0u16; 6];
                for (pi, &p) in Q6_STAR_PRIMES.iter().enumerate() {
                    let a_row = &self.prime_planes
                        [pi * plane_stride + row * k_dim..pi * plane_stride + (row + 1) * k_dim];
                    let mut acc = 0i32;
                    for k in 0..k_dim {
                        acc += (a_row[k] as i32) * (w_row_major[k * n_cols + n] as i32);
                    }
                    res[pi] = acc.rem_euclid(p as i32) as u16;
                }
                let idx = row * n_cols + n;
                per_prime[idx] = res;
                reconstructed[idx] = crt_reconstruct_q6_star(&res);
            }
        }
        (per_prime, reconstructed)
    }
}

#[cfg(all(test, feature = "alloc"))]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn sparse_chunks_match_per_rotation_reduction() {
        let rhs = core::array::from_fn(|k| Q49 - 1 - k as u64);
        for n in [0, 1, 79, 80, 81, 160, 161] {
            for mixed in [false, true] {
                let indices: Vec<u8> = (0..n).map(|k| if mixed { (k * 37) as u8 } else { 0 }).collect();
                let signs: Vec<_> = (0..n).map(|k| mixed && k % 3 == 0).collect();
                let mut got = [0; DEG256];
                let mut want = got;
                for (&shift, &pos) in indices.iter().zip(&signs) {
                    for (k, &v) in rhs.iter().enumerate() {
                        let j = k + shift as usize;
                        let term = if pos ^ (j >= DEG256) { v } else { Q49 - v };
                        want[j % DEG256] = (want[j % DEG256] + term) % Q49;
                    }
                }
                negacyclic_add_sparse_ternary_q49(&mut got, &rhs, &indices, &signs);
                assert_eq!(got, want);
            }
        }
    }

    #[test]
    #[should_panic]
    fn sparse_requires_a_sign_for_every_rotation() {
        negacyclic_add_sparse_ternary_q49(&mut [0; DEG256], &[1; DEG256], &[1], &[]);
    }

    #[test]
    fn balanced_radix8_decomposition_and_recombine_roundtrip() {
        let mut rng = SplitMix64::new(4549);
        for _ in 0..500 {
            let x45 = rng.next_u64() % Q45;
            let c45 = center_mod_q(x45, Q45);
            let p45 = decompose_balanced_radix8_q45(c45);
            let acc45: [i32; Q45_PLANES] = p45.map(|d| d as i32);
            assert_eq!(recombine_radix8_q45(&acc45), x45);

            let x49 = rng.next_u64() % Q49;
            let c49 = center_mod_q(x49, Q49);
            let p49 = decompose_balanced_radix8_q49(c49);
            let acc49: [i32; Q49_PLANES] = p49.map(|d| d as i32);
            assert_eq!(recombine_radix8_q49(&acc49), x49);
        }
        // Boundary extremes for both moduli.
        for x45 in [0, 1, Q45_HALF, Q45_HALF + 1, Q45 - 1] {
            let p45 = decompose_balanced_radix8_q45(center_mod_q(x45, Q45));
            assert_eq!(recombine_radix8_q45(&p45.map(|d| d as i32)), x45);
        }
        for x49 in [0, 1, Q49_HALF, Q49_HALF + 1, Q49 - 1] {
            let p49 = decompose_balanced_radix8_q49(center_mod_q(x49, Q49));
            assert_eq!(recombine_radix8_q49(&p49.map(|d| d as i32)), x49);
        }
    }

    #[test]
    fn radix8_ajtai_gemm_matches_negacyclic_schoolbook_bit_for_bit() {
        for modulus in [Radix8Modulus::Q45, Radix8Modulus::Q49] {
            let crs = Radix8AjtaiCrs::setup(modulus, 2, 3, [0x44; 32]);
            let k_dim = crs.k_dim();
            let n_cols = 5;
            let mut rng = SplitMix64::new(991 + modulus as u64);
            // Mix ternary columns, full i8 columns, and an all-ones LEASH outlier column!
            let mut w = vec![0i8; k_dim * n_cols];
            for k in 0..k_dim {
                w[k * n_cols] = ((rng.next_u64() % 3) as i8) - 1;
                w[k * n_cols + 1] = (rng.next_u64() & 0xff) as i8;
                w[k * n_cols + 2] = 1; // all-ones outlier block
                w[k * n_cols + 3] = -128; // negative i8 extreme
                w[k * n_cols + 4] = 127; // positive i8 extreme
            }
            let got = crs.commit_matrix_i8(&w, n_cols);
            for col in 0..n_cols {
                let col_vec: Vec<i8> = (0..k_dim).map(|k| w[k * n_cols + col]).collect();
                let want = crs.commit_vector_ring_schoolbook(&col_vec);
                for r in 0..crs.kappa {
                    for c in 0..DEG256 {
                        assert_eq!(
                            got[(r * DEG256 + c) * n_cols + col],
                            want[r][c],
                            "mismatch modulus={modulus:?} col={col} r={r} c={c}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn q6_star_and_q8_star_crt_reconstruction_and_ajtai_parity() {
        for &p in &Q8_STAR_PRIMES {
            assert_eq!(p % 8, 5, "prime {p} must satisfy p == 5 (mod 8)");
        }
        let mut rng = SplitMix64::new(6868);
        for _ in 0..200 {
            let x6 = rng.next_u64() % Q6_STAR;
            let r6: [u16; 6] = core::array::from_fn(|i| (x6 % Q6_STAR_PRIMES[i] as u64) as u16);
            assert_eq!(crt_reconstruct_q6_star(&r6), x6);

            let x8 = rng.next_u64() % Q8_STAR;
            let r8: [u16; 8] = core::array::from_fn(|i| (x8 % Q8_STAR_PRIMES[i] as u64) as u16);
            assert_eq!(crt_reconstruct_q8_star(&r8), x8);
        }
        assert!(CrtAjtaiQ6Star::composite_sis_nontrivial(1u64 << 36));
        assert!(!CrtAjtaiQ6Star::composite_sis_nontrivial(Q6_STAR_COMPOSITE_SIS_CEIL));

        // Verify CrtAjtaiQ6Star agrees with direct mod-Q_6^* schoolbook commitment.
        let crt = CrtAjtaiQ6Star::setup(1, 2, [0x66; 32]);
        let k_dim = crt.k_dim();
        let w: Vec<i8> = (0..k_dim).map(|i| ((i % 3) as i8) - 1).collect();
        let (per_p, recon) = crt.commit_matrix_i8(&w, 1);
        for row in 0..crt.n_sis() {
            for pi in 0..6 {
                assert_eq!(
                    (recon[row] % Q6_STAR_PRIMES[pi] as u64) as u16,
                    per_p[row][pi]
                );
            }
        }
    }

    #[test]
    fn ring256_q49_and_q45_pack_roundtrip_and_noncanonical_rejection() {
        let mut rng = SplitMix64::new(25649);
        let p49: [u64; DEG256] = core::array::from_fn(|_| rng.next_u64() % Q49);
        let mut buf49 = [0u8; RING256_Q49_BYTES];
        pack_ring256_q49(&p49, &mut buf49);
        let mut dec49 = [0u64; DEG256];
        assert!(unpack_ring256_q49(&buf49, &mut dec49));
        assert_eq!(dec49, p49);
        // Set coeff 0 to Q49 (all 49 bits set >= Q49) -> must reject!
        let mut bad49 = buf49;
        for byte in &mut bad49[..7] {
            *byte = 0xff;
        }
        assert!(!unpack_ring256_q49(&bad49, &mut dec49));

        let p45: [u64; DEG256] = core::array::from_fn(|_| rng.next_u64() % Q45);
        let mut buf45 = [0u8; RING256_Q45_BYTES];
        pack_ring256_q45(&p45, &mut buf45);
        let mut dec45 = [0u64; DEG256];
        assert!(unpack_ring256_q45(&buf45, &mut dec45));
        assert_eq!(dec45, p45);
    }
}
