// SPDX-License-Identifier: AGPL-3.0-or-later
//! Zero-alloc FIPS 204 `ML-DSA-44` verification (`#![no_std]`, no heap, at most ~2.3 KiB of stack per
//! frame) for the SBF program and for host code.
//!
//! Uses 64-bit register-native `[i64; 256]` polynomials with Shoup/Barrett NTT twiddles (zero
//! divisions, zero 32-to-64 sign-extensions, and `imm32`-representable twiddle constants), lazy
//! `i64` multiply-accumulate across all `L = 4` matrix columns and `-c^ * t1^ * 2^d` (reducing once
//! per coefficient via signed 32-bit Montgomery reduction, with the `R` cancellation fused into
//! `NTT^-1`), division-free `u64` `Decompose`, direct 64-bit word `RejNTTPoly` extraction, and a
//! 6-word-complemented, two-call-per-round `Keccak-f[1600]` (`keccak_theta` + `keccak_all_rows`
//! over inline `[u64; 30]` state) so all four rows verify in a single `STEP(rows = 4)` transaction
//! below `1.25M CU` while supporting `1..=4` row chunking:
//!
//! 1. [`Mldsa44Cursor::begin`] checks lengths, decodes the signature strictly (hint encoding and the
//!    `||z||_inf < gamma1 - beta` bound), computes `mu = H(H(pk) || 0 || |ctx| || ctx || msg)` and starts
//!    the `c~' = H(mu || w1Encode(w1'))` sponge.
//! 2. [`Mldsa44Cursor::step_rows`] computes `w1'_i = UseHint(h_i, NTT^-1(sum_j A_ij z^_j - c^ t1^_i 2^d))`
//!    for up to `max_rows` rows, hoisting `NTT(z_0..3)` and `NTT(c)` once per batch across split
//!    stack frames, and absorbs their encoding. `A_ij` is sampled straight into the accumulator, so
//!    the ordinary verifier never stores the matrix.
//! 3. The optional [`prepare_key_half`] path stores only public-key-dependent work
//!    for reuse by [`Mldsa44Cursor::verify_prepared`].
//! 4. [`Mldsa44Cursor::finish`] squeezes `c~'` and compares it with the signature's `c~`.
//!
//! [`mldsa44_verify`] runs begin, the row steps and finish. The cursor serializes to [`MLDSA44_CURSOR_LEN`] bytes.

#![no_std]

use dsig_field::keccak::RC;

pub const MLDSA44_PK_LEN: usize = 1312;
pub const MLDSA44_SIG_LEN: usize = 2420;
/// Serialized [`Mldsa44Cursor`]: sponge words (`200 B`) || sponge position || next row.
pub const MLDSA44_CURSOR_LEN: usize = 25 * 8 + 1 + 1;
/// Rows of `A` (and polynomials of `w1'`).
pub const MLDSA44_ROWS: usize = K;

const Q_U32: u32 = 8_380_417;
const Q: i64 = 8_380_417;
/// `q^{-1} mod 2^32 = 58_728_449` (`(Q as i32) * QINV == 1 mod 2^32`).
const QINV: i32 = 58_728_449;
const N: usize = 256;
const K: usize = 4;
const L: usize = 4;
/// Two public rows of four matrix polynomials and a transformed key,
/// all canonical 23-bit residues. Four padding bytes permit masked
/// 32-bit loads at the end of each row.
const PREPARED_ROW: usize = 3 * (L + 1) * N + 4;
pub const PREPARED_BYTES: usize = 64 + 2 * PREPARED_ROW;
const D: u32 = 13;
const TAU: usize = 39;
const BETA: u32 = 78;
const GAMMA1: i64 = 1 << 17;
const GAMMA2: i64 = (Q - 1) / 88;
const OMEGA: usize = 80;
const C_TILDE_LEN: usize = 32;
const Z_POLY_BYTES: usize = 576;
const T1_POLY_BYTES: usize = 320;
const W1_POLY_BYTES: usize = 192;
const HINT_OFF: usize = C_TILDE_LEN + L * Z_POLY_BYTES;
const SHAKE128_WORDS: usize = 168 / 8;
const SHAKE256_RATE: usize = 136;
const SHAKE256_WORDS: usize = SHAKE256_RATE / 8;

/// Valid packed 18-bit `z` values satisfy `BETA < u < 2 * GAMMA1 - BETA`.
const Z_MIN_ENC: u32 = BETA + 1;
const Z_SPAN_ENC: u32 = (2 * GAMMA1 as u32) - 2 * BETA - 1;

const INV_256: u32 = 8_347_681;

const fn mulq_const(a: u32, b: u32) -> u32 {
    ((a as u64 * b as u64) % Q_U32 as u64) as u32
}

const fn powq_const(mut base: u32, mut exp: u32) -> u32 {
    let mut acc = 1u32;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = mulq_const(acc, base);
        }
        base = mulq_const(base, base);
        exp >>= 1;
    }
    acc
}

const fn center_mod_q(x: u32) -> i64 {
    if x > Q_U32 / 2 {
        (x as i64) - Q
    } else {
        x as i64
    }
}

/// Nearest integer to `z * 2^32 / Q` for centered `|z| <= (Q - 1) / 2`.
/// Always fits in `i32` (`|z_bar| <= 2_147_483_392 <= i32::MAX`).
const fn to_shoup_barrett(z: i64) -> i64 {
    let num = z << 32;
    if num >= 0 {
        (num + (Q >> 1)) / Q
    } else {
        (num - (Q >> 1)) / Q
    }
}

const R_MOD_Q: u32 = ((1u64 << 32) % (Q_U32 as u64)) as u32;
const R2_MOD_Q: u32 = mulq_const(R_MOD_Q, R_MOD_Q);

/// `(z, round(z * 2^32 / q))` for `z = 1753^{BitRev_8(i)} mod^+- q` (FIPS 204 Appendix B).
const ZETAS_SHOUP: [(i64, i64); N] = {
    let mut z = [(0i64, 0i64); N];
    let mut i = 0;
    while i < N {
        let val = center_mod_q(powq_const(1753, (i as u8).reverse_bits() as u32));
        z[i] = (val, to_shoup_barrett(val));
        i += 1;
    }
    z
};

/// Negated inverse-NTT Shoup/Barrett twiddles in consumption order (`m = 255` down to `2`).
const INV_ZETAS_SHOUP: [(i64, i64); N - 2] = {
    let mut inv = [(0i64, 0i64); N - 2];
    let mut k = 0;
    while k < N - 2 {
        let (val, bar) = ZETAS_SHOUP[N - 1 - k];
        inv[k] = (-val, -bar);
        k += 1;
    }
    inv
};

const ZETA_1: u32 = powq_const(1753, 1u8.reverse_bits() as u32);
/// `(256^{-1} * 2^64) mod^+- q = 41_978`: fused `InvNTT` final scale that also cancels the `R^{-1}`
/// factor left by reducing the lazy `i64` pointwise MAC once via [`montgomery_reduce`].
const F_MONT: i64 = center_mod_q(mulq_const(INV_256, R2_MOD_Q));
/// `(-ZETAS[1] * 256^{-1} * 2^64) mod^+- q = 3_975_713`: fused `InvNTT` final upper-half scale.
const G_MONT: i64 = center_mod_q(mulq_const(mulq_const(Q_U32 - ZETA_1, INV_256), R2_MOD_Q));

/// Exact 64-bit Shoup/Barrett modular multiply: for `|x| < 2^31`, computes `r == x * z (mod q)`
/// with `r in (-0.25*q, 1.25*q)` in 6 SBF instructions (`0` divisions, `0` final shift).
#[inline(always)]
const fn shoup_mul(x: i64, z: i64, z_bar: i64) -> i64 {
    let k = x.wrapping_mul(z_bar) >> 32;
    x.wrapping_mul(z).wrapping_sub(k.wrapping_mul(Q))
}

/// Exact 32-bit signed Montgomery reduction: for `|a| < 2^31 * q`, returns `r in (-q, q)` with
/// `r == a * 2^{-32} (mod q)` and zero divisions.
#[inline(always)]
const fn montgomery_reduce(a: i64) -> i64 {
    let t = (a as i32).wrapping_mul(QINV) as i64;
    a.wrapping_sub(t.wrapping_mul(Q)) >> 32
}

/// High bits `r1` of FIPS 204 `Decompose(a)` for `ML-DSA-44` (`gamma2 = (q - 1) / 88 = 95_232`).
/// Input `a` must lie in `[0, q)`. All constants fit in 32-bit signed immediates (`0` `lddw`).
#[inline(always)]
const fn decompose_r1(a: u64) -> u64 {
    let a1 = a.wrapping_add(127) >> 7;
    let a1 = a1.wrapping_mul(11_275).wrapping_add(1 << 23) >> 24;
    if a1 > 43 { 0 } else { a1 }
}

/// FIPS 204 `UseHint(1, a)` given `r1 = decompose_r1(a)` for `a in [0, q)`.
#[inline(always)]
const fn use_hint_true(a: u64, r1: u64) -> u64 {
    let mut a0 = (a as i64).wrapping_sub((r1 as i64).wrapping_mul(2 * GAMMA2));
    if a0 > (Q - 1) / 2 {
        a0 = a0.wrapping_sub(Q);
    }
    if a0 > 0 {
        if r1 == 43 { 0 } else { r1.wrapping_add(1) }
    } else if r1 == 0 {
        43
    } else {
        r1.wrapping_sub(1)
    }
}

/// Compile-time verification of Shoup/Barrett twiddles, Montgomery constants, and `Decompose` bounds.
const _: () = {
    assert!((Q as i32).wrapping_mul(QINV) == 1);
    assert!(F_MONT == 41_978);
    assert!(G_MONT == 3_975_713);

    let mut idx = 0;
    while idx < N {
        let (z, z_bar) = ZETAS_SHOUP[idx];
        assert!(z >= -(Q / 2) && z <= Q / 2);
        assert!(z_bar >= i32::MIN as i64 && z_bar <= i32::MAX as i64);
        idx += 1;
    }

    let (z1, zb1) = ZETAS_SHOUP[1];
    let s = shoup_mul(Q - 1, z1, zb1);
    let s_canon = s.rem_euclid(Q) as u32;
    assert!(s_canon == mulq_const(Q_U32 - 1, ZETA_1));

    // Extreme InvNTT input magnitude `|x| = 256 * Q` stays tightly bounded without overflow.
    let s_hi = shoup_mul(256 * Q, z1, zb1);
    assert!(s_hi > -Q && s_hi < 2 * Q);
    let s_lo = shoup_mul(-256 * Q, z1, zb1);
    assert!(s_lo > -Q && s_lo < 2 * Q);

    let mac = montgomery_reduce((Q - 1) * (Q - 1));
    let scaled = montgomery_reduce(mac * F_MONT);
    let scaled_canon = scaled.wrapping_add((scaled >> 63) & Q) as u32;
    assert!(scaled_canon == mulq_const(mulq_const(Q_U32 - 1, Q_U32 - 1), INV_256));

    assert!(decompose_r1(0) == 0);
    assert!(decompose_r1(Q as u64 - 1) == 0);
    assert!(decompose_r1(GAMMA2 as u64) == 0);
    assert!(decompose_r1(GAMMA2 as u64 + 1) == 1);
    assert!(use_hint_true(GAMMA2 as u64, 0) == 1);
    assert!(use_hint_true(GAMMA2 as u64 + 1, 1) == 0);
    assert!(use_hint_true(0, 0) == 43);
    assert!(use_hint_true(Q as u64 - 1, 0) == 43);
};

/// In-place FIPS 204 Algorithm 41 forward `NTT` over `i64` coefficients.
/// Preserves exact residues mod `q` (`R^0`); for inputs with `|a_k| < q`, outputs stay within
/// `|a_k| < 10 * q` with zero `i64` overflow, zero sign-extensions, and zero divisions.
#[inline(never)]
fn ntt(a: &mut [i64; N]) {
    macro_rules! ct_bfly {
        ($lo_s:expr, $hi_s:expr, $z:expr, $zb:expr) => {{
            let lo = $lo_s;
            let t = shoup_mul($hi_s, $z, $zb);
            $hi_s = lo.wrapping_sub(t);
            $lo_s = lo.wrapping_add(t);
        }};
    }

    macro_rules! ct_stage_wide {
        ($len:literal, $m_start:literal, $m_end:literal) => {{
            for (chunk, &(z, z_bar)) in a.chunks_exact_mut(2 * $len).zip(&ZETAS_SHOUP[$m_start..$m_end]) {
                let (lo_slice, hi_slice) = chunk.split_at_mut($len);
                for (lo4, hi4) in lo_slice.chunks_exact_mut(4).zip(hi_slice.chunks_exact_mut(4)) {
                    ct_bfly!(lo4[0], hi4[0], z, z_bar);
                    ct_bfly!(lo4[1], hi4[1], z, z_bar);
                    ct_bfly!(lo4[2], hi4[2], z, z_bar);
                    ct_bfly!(lo4[3], hi4[3], z, z_bar);
                }
            }
        }};
    }

    macro_rules! ct_stage {
        ($len:literal, $m_start:literal, $m_end:literal) => {{
            for (chunk, &(z, z_bar)) in a.chunks_exact_mut(2 * $len).zip(&ZETAS_SHOUP[$m_start..$m_end]) {
                let (lo_slice, hi_slice) = chunk.split_at_mut($len);
                for (lo_slot, hi_slot) in lo_slice.iter_mut().zip(hi_slice.iter_mut()) {
                    ct_bfly!(*lo_slot, *hi_slot, z, z_bar);
                }
            }
        }};
    }

    ct_stage_wide!(128, 1, 2);
    ct_stage_wide!(64, 2, 4);
    ct_stage_wide!(32, 4, 8);
    ct_stage!(16, 8, 16);
    ct_stage!(8, 16, 32);
    ct_stage!(4, 32, 64);
    ct_stage!(2, 64, 128);

    // Stage len = 1 (128 pairs processed 2 at a time, m = 128..256).
    for (quad, z2) in a.chunks_exact_mut(4).zip(ZETAS_SHOUP[128..256].chunks_exact(2)) {
        let (z0, zb0) = z2[0];
        ct_bfly!(quad[0], quad[1], z0, zb0);
        let (z1, zb1) = z2[1];
        ct_bfly!(quad[2], quad[3], z1, zb1);
    }
}

/// In-place FIPS 204 Algorithm 42 inverse `NTT^-1` consuming values carrying a `2^{-32}` Montgomery
/// factor (`|a_k| < q`), canceling `2^{-32}` and scaling by `256^{-1} mod q` inside the fused
/// `len = 128` final stage, and canonicalizing every output coefficient into `[0, q)`.
#[inline(never)]
fn inv_ntt_from_mont(a: &mut [i64; N]) {
    macro_rules! gs_bfly {
        ($lo_s:expr, $hi_s:expr, $z:expr, $zb:expr) => {{
            let lo = $lo_s;
            let hi = $hi_s;
            $lo_s = lo.wrapping_add(hi);
            $hi_s = shoup_mul(lo.wrapping_sub(hi), $z, $zb);
        }};
    }

    // Stage len = 1 (128 pairs processed 2 at a time, m = 255 down to 128).
    for (quad, z2) in a.chunks_exact_mut(4).zip(INV_ZETAS_SHOUP[0..128].chunks_exact(2)) {
        let (z0, zb0) = z2[0];
        gs_bfly!(quad[0], quad[1], z0, zb0);
        let (z1, zb1) = z2[1];
        gs_bfly!(quad[2], quad[3], z1, zb1);
    }

    // Stage len = 2 (64 quads, sequential pairs to avoid register spills).
    for (chunk, &(z, z_bar)) in a.chunks_exact_mut(4).zip(&INV_ZETAS_SHOUP[128..192]) {
        gs_bfly!(chunk[0], chunk[2], z, z_bar);
        gs_bfly!(chunk[1], chunk[3], z, z_bar);
    }

    // Stage len = 4 (32 octets, sequential pairs to avoid register spills).
    for (chunk, &(z, z_bar)) in a.chunks_exact_mut(8).zip(&INV_ZETAS_SHOUP[192..224]) {
        gs_bfly!(chunk[0], chunk[4], z, z_bar);
        gs_bfly!(chunk[1], chunk[5], z, z_bar);
        gs_bfly!(chunk[2], chunk[6], z, z_bar);
        gs_bfly!(chunk[3], chunk[7], z, z_bar);
    }

    macro_rules! gs_stage {
        ($len:literal, $z_start:literal, $z_end:literal) => {{
            for (chunk, &(z, z_bar)) in a.chunks_exact_mut(2 * $len).zip(&INV_ZETAS_SHOUP[$z_start..$z_end]) {
                let (lo_slice, hi_slice) = chunk.split_at_mut($len);
                for (lo_slot, hi_slot) in lo_slice.iter_mut().zip(hi_slice.iter_mut()) {
                    gs_bfly!(*lo_slot, *hi_slot, z, z_bar);
                }
            }
        }};
    }

    macro_rules! gs_stage_wide {
        ($len:literal, $z_start:literal, $z_end:literal) => {{
            for (chunk, &(z, z_bar)) in a.chunks_exact_mut(2 * $len).zip(&INV_ZETAS_SHOUP[$z_start..$z_end]) {
                let (lo_slice, hi_slice) = chunk.split_at_mut($len);
                for (lo4, hi4) in lo_slice.chunks_exact_mut(4).zip(hi_slice.chunks_exact_mut(4)) {
                    gs_bfly!(lo4[0], hi4[0], z, z_bar);
                    gs_bfly!(lo4[1], hi4[1], z, z_bar);
                    gs_bfly!(lo4[2], hi4[2], z, z_bar);
                    gs_bfly!(lo4[3], hi4[3], z, z_bar);
                }
            }
        }};
    }

    gs_stage!(8, 224, 240);
    gs_stage!(16, 240, 248);
    gs_stage_wide!(32, 248, 252);
    gs_stage_wide!(64, 252, 254);

    // Fused final stage len = 128 (m = 1): multiplies lo + hi by F_MONT and lo - hi by G_MONT,
    // canceling R^{-1}, dividing by 256 mod q, and canonicalizing into [0, Q).
    // Before this stage |a_k| < 128 * q, so |lo +- hi| < 256 * q < 2^31 and |(lo +- hi) * C| < 2^31 * q,
    // guaranteeing r0, r1 in (-Q, Q).
    let (lo_half, hi_half) = a.split_at_mut(128);
    for (lo2, hi2) in lo_half.chunks_exact_mut(2).zip(hi_half.chunks_exact_mut(2)) {
        macro_rules! fin {
            ($i:literal) => {{
                let lo = lo2[$i];
                let hi = hi2[$i];
                let r0 = montgomery_reduce(lo.wrapping_add(hi).wrapping_mul(F_MONT));
                let r1 = montgomery_reduce(lo.wrapping_sub(hi).wrapping_mul(G_MONT));
                lo2[$i] = r0.wrapping_add((r0 >> 63) & Q);
                hi2[$i] = r1.wrapping_add((r1 >> 63) & Q);
            }};
        }
        fin!(0);
        fin!(1);
    }
}

const RC_PAIRS: [[u64; 2]; 12] = [
    [RC[0], RC[1]],
    [RC[2], RC[3]],
    [RC[4], RC[5]],
    [RC[6], RC[7]],
    [RC[8], RC[9]],
    [RC[10], RC[11]],
    [RC[12], RC[13]],
    [RC[14], RC[15]],
    [RC[16], RC[17]],
    [RC[18], RC[19]],
    [RC[20], RC[21]],
    [RC[22], RC[23]],
];

/// Compute Keccak `theta` column parities into `a[25..30]` from `a[0..25]` in cyclic clobber order.
/// Taking a single `&mut [u64; 30]` frees `r2` inside `keccak_theta` (eliminating the `r2` spill)
/// and inside [`keccak_all_rows`] (eliminating the separate `&d` pointer argument).
#[inline(never)]
fn keccak_theta(a: &mut [u64; 30]) {
    let c0 = a[0] ^ a[5] ^ a[10] ^ a[15] ^ a[20];
    let c1 = a[1] ^ a[6] ^ a[11] ^ a[16] ^ a[21];
    let c2 = a[2] ^ a[7] ^ a[12] ^ a[17] ^ a[22];
    let c3 = a[3] ^ a[8] ^ a[13] ^ a[18] ^ a[23];
    let c4 = a[4] ^ a[9] ^ a[14] ^ a[19] ^ a[24];

    // Cyclic clobber order (`d0, d3, d1, d4, d2`) so 4 of 5 rotations overwrite dead `c` lanes.
    a[25] = c4 ^ c1.rotate_left(1);
    a[28] = c2 ^ c4.rotate_left(1);
    a[26] = c0 ^ c2.rotate_left(1);
    a[29] = c3 ^ c0.rotate_left(1);
    a[27] = c1 ^ c3.rotate_left(1);
}

/// All 5 rows of 6-word-complemented (`{1, 7, 8, 14, 17, 22}`) `Keccak-f[1600]` (`rho+pi+chi+iota`),
/// reading state `a[0..25]` and `theta` parities `a[25..30]` from one base pointer (`3` args total).
#[inline(never)]
fn keccak_all_rows(a: &[u64; 30], out: &mut [u64; 30], rc: u64) {
    // Row 0 (`rc` dies here, freeing a register for rows 1..4).
    {
        let t0 = a[0] ^ a[25];
        let t1 = (a[6] ^ a[26]).rotate_left(44);
        let t2 = (a[12] ^ a[27]).rotate_left(43);
        let t3 = (a[18] ^ a[28]).rotate_left(21);
        let t4 = (a[24] ^ a[29]).rotate_left(14);
        out[0] = t0 ^ (t1 & t2) ^ rc;
        let nt2 = !t2;
        out[1] = t1 ^ (nt2 & t3);
        out[2] = nt2 ^ (t3 | t4);
        out[3] = t3 ^ (t4 & t0);
        out[4] = t4 ^ (t0 | t1);
    }

    // Row 1.
    {
        let t0 = (a[3] ^ a[28]).rotate_left(28);
        let t1 = (a[9] ^ a[29]).rotate_left(20);
        let t2 = (a[10] ^ a[25]).rotate_left(3);
        let t3 = (a[16] ^ a[26]).rotate_left(45);
        let t4 = (a[22] ^ a[27]).rotate_left(61);
        out[5] = t0 ^ (t1 & t2);
        out[6] = t1 ^ (t2 | t3);
        out[8] = t3 ^ (t4 & t0);
        out[9] = t4 ^ (t0 | t1);
        out[7] = t2 ^ ((!t3) | t4);
    }

    // Row 2.
    {
        let t0 = (a[1] ^ a[26]).rotate_left(1);
        let t1 = (a[7] ^ a[27]).rotate_left(6);
        let t2 = (a[13] ^ a[28]).rotate_left(25);
        let t3 = (a[19] ^ a[29]).rotate_left(8);
        let t4 = (a[20] ^ a[25]).rotate_left(18);
        out[10] = t0 ^ (t1 & t2);
        out[11] = t1 ^ (t2 | t3);
        out[12] = t2 ^ (t3 & t4);
        out[14] = t4 ^ (t0 | t1);
        out[13] = t3 ^ (t4 | (!t0));
    }

    // Row 3.
    {
        let t0 = (a[4] ^ a[29]).rotate_left(27);
        let t1 = (a[5] ^ a[25]).rotate_left(36);
        let t2 = (a[11] ^ a[26]).rotate_left(10);
        let t3 = (a[17] ^ a[27]).rotate_left(15);
        let t4 = (a[23] ^ a[28]).rotate_left(56);
        out[15] = t0 ^ (t1 | t2);
        out[17] = t2 ^ (t3 & t4);
        out[18] = t3 ^ (t4 | t0);
        out[19] = t4 ^ (t0 & t1);
        out[16] = t1 ^ (t2 & (!t3));
    }

    // Row 4.
    {
        let t0 = (a[2] ^ a[27]).rotate_left(62);
        let t1 = (a[8] ^ a[28]).rotate_left(55);
        let t2 = (a[14] ^ a[29]).rotate_left(39);
        let t3 = (a[15] ^ a[25]).rotate_left(41);
        let t4 = (a[21] ^ a[26]).rotate_left(2);
        out[20] = t0 ^ (t1 & t2);
        out[22] = t2 ^ (t3 | t4);
        out[23] = t3 ^ (t4 & t0);
        out[24] = t4 ^ (t0 | t1);
        out[21] = t1 ^ (t2 | (!t3));
    }
}

/// 24-round `Keccak-f[1600]` with 6-word complementing, 2-round ping-pong, and inline `theta`
/// scratch `[25..30]` (`240 B` stack buffer, `48` compact unrolled calls/perm).
#[inline(never)]
fn keccak_f1600(a: &mut [u64; 30]) {
    a[1] = !a[1];
    a[7] = !a[7];
    a[8] = !a[8];
    a[14] = !a[14];
    a[17] = !a[17];
    a[22] = !a[22];

    let mut b = [0u64; 30];
    for &[rc0, rc1] in &RC_PAIRS {
        keccak_theta(a);
        keccak_all_rows(a, &mut b, rc0);
        keccak_theta(&mut b);
        keccak_all_rows(&b, a, rc1);
    }

    a[1] = !a[1];
    a[7] = !a[7];
    a[8] = !a[8];
    a[14] = !a[14];
    a[17] = !a[17];
    a[22] = !a[22];
}

/// Fixed-rate FIPS 202 `SHAKE256` sponge (`rate = 136 B`) over `Keccak-f[1600]`.
/// `st[0..25]` is the sponge state; `st[25..30]` is scratch space for [`keccak_theta`].
#[derive(Clone)]
struct Shake {
    st: [u64; 30],
    pos: usize,
}

impl Shake {
    const fn new() -> Self {
        Self { st: [0; 30], pos: 0 }
    }

    #[inline(never)]
    fn absorb(&mut self, mut data: &[u8]) {
        if self.pos == 0 {
            while data.len() >= SHAKE256_RATE {
                let (blk, rest) = data.split_at(SHAKE256_RATE);
                for (w, chunk) in self.st[..SHAKE256_WORDS].iter_mut().zip(blk.chunks_exact(8)) {
                    *w ^= u64::from_le_bytes(chunk.try_into().unwrap());
                }
                keccak_f1600(&mut self.st);
                data = rest;
            }
        }
        while !data.is_empty() {
            let space = SHAKE256_RATE.wrapping_sub(self.pos);
            let take = if data.len() < space { data.len() } else { space };
            let (part, rest) = data.split_at(take);
            let mut pos = self.pos;
            if (pos & 7) == 0 {
                let w_start = pos >> 3;
                let n_words = take >> 3;
                if w_start.wrapping_add(n_words) <= SHAKE256_WORDS {
                    for (dst, src) in self.st[w_start..w_start.wrapping_add(n_words)]
                        .iter_mut()
                        .zip(part.chunks_exact(8))
                    {
                        *dst ^= u64::from_le_bytes(src.try_into().unwrap());
                    }
                    let adv = n_words << 3;
                    pos = pos.wrapping_add(adv);
                    for &b in &part[adv..] {
                        self.st[pos >> 3] ^= (b as u64) << ((pos & 7) << 3);
                        pos = pos.wrapping_add(1);
                    }
                }
            } else {
                for &b in part {
                    self.st[pos >> 3] ^= (b as u64) << ((pos & 7) << 3);
                    pos = pos.wrapping_add(1);
                }
            }
            self.pos = pos;
            data = rest;
            if self.pos == SHAKE256_RATE {
                keccak_f1600(&mut self.st);
                self.pos = 0;
            }
        }
    }

    /// Pad with the SHAKE domain `0x1F` and switch to squeezing.
    fn finalize(&mut self) {
        self.st[self.pos >> 3] ^= 0x1Fu64 << ((self.pos & 7) << 3);
        self.st[SHAKE256_WORDS - 1] ^= 0x8000_0000_0000_0000;
        keccak_f1600(&mut self.st);
        self.pos = 0;
    }

    fn squeeze(&mut self, mut out: &mut [u8]) {
        while !out.is_empty() {
            if self.pos == SHAKE256_RATE {
                keccak_f1600(&mut self.st);
                self.pos = 0;
            }
            let space = SHAKE256_RATE.wrapping_sub(self.pos);
            let take = if out.len() < space { out.len() } else { space };
            let (part, rest) = out.split_at_mut(take);
            let mut pos = self.pos;
            if (pos & 7) == 0 {
                let w_start = pos >> 3;
                let n_words = take >> 3;
                if w_start.wrapping_add(n_words) <= SHAKE256_WORDS {
                    for (&word, dst) in self.st[w_start..w_start.wrapping_add(n_words)]
                        .iter()
                        .zip(part.chunks_exact_mut(8))
                    {
                        dst.copy_from_slice(&word.to_le_bytes());
                    }
                    let adv = n_words << 3;
                    pos = pos.wrapping_add(adv);
                    for dst in &mut part[adv..] {
                        *dst = (self.st[pos >> 3] >> ((pos & 7) << 3)) as u8;
                        pos = pos.wrapping_add(1);
                    }
                }
            } else {
                for dst in part {
                    *dst = (self.st[pos >> 3] >> ((pos & 7) << 3)) as u8;
                    pos = pos.wrapping_add(1);
                }
            }
            self.pos = pos;
            out = rest;
        }
    }
}

/// Unpack `z_j` as centered signed `i64` coefficients `gamma1 - u` (no range check;
/// [`Mldsa44Cursor::begin`] enforced `||z||_inf < gamma1 - beta`).
fn z_coeffs(sig: &[u8], j: usize, out: &mut [i64; N]) {
    let base = C_TILDE_LEN + j * Z_POLY_BYTES;
    let src = &sig[base..base + Z_POLY_BYTES];
    for (chunk, dst) in src.chunks_exact(9).zip(out.chunks_exact_mut(4)) {
        let lo = u64::from_le_bytes(chunk[..8].try_into().unwrap());
        let hi = chunk[8] as u64;
        dst[0] = GAMMA1.wrapping_sub((lo & 0x3_FFFF) as i64);
        dst[1] = GAMMA1.wrapping_sub(((lo >> 18) & 0x3_FFFF) as i64);
        dst[2] = GAMMA1.wrapping_sub(((lo >> 36) & 0x3_FFFF) as i64);
        dst[3] = GAMMA1.wrapping_sub((((lo >> 54) | (hi << 10)) & 0x3_FFFF) as i64);
    }
}

/// `||z||_inf < gamma1 - beta` over all `L` polynomials.
#[inline(never)]
fn z_in_range(sig: &[u8]) -> bool {
    for chunk in sig[C_TILDE_LEN..HINT_OFF].chunks_exact(9) {
        let lo = u64::from_le_bytes(chunk[..8].try_into().unwrap());
        let hi = chunk[8] as u64;
        let u0 = (lo & 0x3_FFFF) as u32;
        let u1 = ((lo >> 18) & 0x3_FFFF) as u32;
        let u2 = ((lo >> 36) & 0x3_FFFF) as u32;
        let u3 = (((lo >> 54) | (hi << 10)) & 0x3_FFFF) as u32;
        if u0.wrapping_sub(Z_MIN_ENC) >= Z_SPAN_ENC
            || u1.wrapping_sub(Z_MIN_ENC) >= Z_SPAN_ENC
            || u2.wrapping_sub(Z_MIN_ENC) >= Z_SPAN_ENC
            || u3.wrapping_sub(Z_MIN_ENC) >= Z_SPAN_ENC
        {
            return false;
        }
    }
    true
}

/// Strict `HintBitUnpack` (FIPS 204 Algorithm 21): per-row counts non-decreasing and at most `omega`,
/// indices strictly increasing within a row, unused index bytes zero.
#[inline(never)]
fn hints_well_formed(sig: &[u8]) -> bool {
    let y = &sig[HINT_OFF..];
    let mut index = 0usize;
    for i in 0..K {
        let end = y[OMEGA + i] as usize;
        if end < index || end > OMEGA {
            return false;
        }
        let mut first = index;
        while first < end {
            if first > index && y[first] <= y[first.wrapping_sub(1)] {
                return false;
            }
            first = first.wrapping_add(1);
        }
        index = end;
    }
    y[index..OMEGA].iter().all(|&b| b == 0)
}

/// Unpack `t1_i * 2^d` into `i64`. Every 10-bit coefficient `c <= 1023` satisfies `c << 13 <= Q - 1 < Q`.
fn t1_coeffs_shifted(pk: &[u8], i: usize, out: &mut [i64; N]) {
    let src = &pk[32 + i * T1_POLY_BYTES..32 + (i + 1) * T1_POLY_BYTES];
    for (chunk, dst) in src.chunks_exact(5).zip(out.chunks_exact_mut(4)) {
        let w = u32::from_le_bytes(chunk[..4].try_into().unwrap()) as u64;
        let b4 = chunk[4] as u64;
        dst[0] = ((w & 0x3FF) << D) as i64;
        dst[1] = (((w >> 10) & 0x3FF) << D) as i64;
        dst[2] = (((w >> 20) & 0x3FF) << D) as i64;
        dst[3] = ((((w >> 30) | (b4 << 2)) & 0x3FF) << D) as i64;
    }
}

/// `SampleInBall(c~)` (FIPS 204 Algorithm 29) with `tau = 39`, writing signed `{-1, 0, +1}`.
#[inline(never)]
fn sample_in_ball(c_tilde: &[u8], out: &mut [i64; N]) {
    let mut st = [0u64; 30];
    st[0] = u64::from_le_bytes(c_tilde[0..8].try_into().unwrap());
    st[1] = u64::from_le_bytes(c_tilde[8..16].try_into().unwrap());
    st[2] = u64::from_le_bytes(c_tilde[16..24].try_into().unwrap());
    st[3] = u64::from_le_bytes(c_tilde[24..32].try_into().unwrap());
    st[4] = 0x1F;
    st[16] = 0x8000_0000_0000_0000;
    keccak_f1600(&mut st);

    let mut signs = st[0];
    let mut pos = 8usize;
    *out = [0i64; N];
    let mut i = N - TAU;
    while i < N {
        let j = loop {
            if pos == SHAKE256_RATE {
                keccak_f1600(&mut st);
                pos = 0;
            }
            let b = (st[pos >> 3] >> ((pos & 7) << 3)) as u8 as usize;
            pos = pos.wrapping_add(1);
            if b <= i {
                break b;
            }
        };
        out[i] = out[j];
        out[j] = 1i64.wrapping_sub(((signs & 1) as i64) << 1);
        signs >>= 1;
        i = i.wrapping_add(1);
    }
}

/// `acc += A_ij o z_hat_j` in `i64` (lazy accumulation, zero per-term modular reduction),
/// extracting 8 three-byte `RejNTTPoly` candidates per 3 `u64` sponge words directly from the
/// `SHAKE128` state with sequential shifts (zero 64-bit `lddw` masks, shared `i64` index stride).
#[inline(never)]
fn accumulate_az<const FIRST: bool>(
    acc: &mut [i64; N],
    rho: &[u8; 32],
    i: usize,
    j: usize,
    z_hat: &[i64; N],
) {
    let mut st = [0u64; 30];
    st[0] = u64::from_le_bytes(rho[0..8].try_into().unwrap());
    st[1] = u64::from_le_bytes(rho[8..16].try_into().unwrap());
    st[2] = u64::from_le_bytes(rho[16..24].try_into().unwrap());
    st[3] = u64::from_le_bytes(rho[24..32].try_into().unwrap());
    st[4] = (j as u64) | ((i as u64) << 8) | (0x1Fu64 << 16);
    st[20] = 0x8000_0000_0000_0000;

    let mut idx = 0usize;
    macro_rules! push_fast {
        ($cand:expr) => {{
            let c: u64 = $cand;
            if c < Q_U32 as u64 {
                let k = idx & 0xFF;
                let prod = (c as i64).wrapping_mul(z_hat[k]);
                if FIRST {
                    acc[k] = prod;
                } else {
                    acc[k] = acc[k].wrapping_add(prod);
                }
                idx = idx.wrapping_add(1);
            }
        }};
    }
    macro_rules! push_tail {
        ($cand:expr) => {{
            let c: u64 = $cand;
            if c < Q_U32 as u64 {
                let k = idx & 0xFF;
                let prod = (c as i64).wrapping_mul(z_hat[k]);
                if FIRST {
                    acc[k] = prod;
                } else {
                    acc[k] = acc[k].wrapping_add(prod);
                }
                idx = idx.wrapping_add(1);
                if idx == N {
                    return;
                }
            }
        }};
    }

    loop {
        keccak_f1600(&mut st);
        // 168 B = 21 u64 words = 7 groups of 3 words (24 B = 8 x 3-byte candidates).
        for trio in st[..SHAKE128_WORDS].chunks_exact(3) {
            if idx < N - 8 {
                let mut w0 = trio[0];
                push_fast!(w0 & 0x7F_FFFF);
                w0 >>= 24;
                push_fast!(w0 & 0x7F_FFFF);
                w0 >>= 24;
                let mut w1 = trio[1];
                push_fast!((w0 | (w1 << 16)) & 0x7F_FFFF);
                w1 >>= 8;
                push_fast!(w1 & 0x7F_FFFF);
                w1 >>= 24;
                push_fast!(w1 & 0x7F_FFFF);
                w1 >>= 24;
                let mut w2 = trio[2];
                push_fast!((w1 | (w2 << 8)) & 0x7F_FFFF);
                w2 >>= 16;
                push_fast!(w2 & 0x7F_FFFF);
                w2 >>= 24;
                push_fast!(w2 & 0x7F_FFFF);
            } else {
                let mut w0 = trio[0];
                push_tail!(w0 & 0x7F_FFFF);
                w0 >>= 24;
                push_tail!(w0 & 0x7F_FFFF);
                w0 >>= 24;
                let mut w1 = trio[1];
                push_tail!((w0 | (w1 << 16)) & 0x7F_FFFF);
                w1 >>= 8;
                push_tail!(w1 & 0x7F_FFFF);
                w1 >>= 24;
                push_tail!(w1 & 0x7F_FFFF);
                w1 >>= 24;
                let mut w2 = trio[2];
                push_tail!((w1 | (w2 << 8)) & 0x7F_FFFF);
                w2 >>= 16;
                push_tail!(w2 & 0x7F_FFFF);
                w2 >>= 24;
                push_tail!(w2 & 0x7F_FFFF);
            }
        }
    }
}

/// In-place `w_poly[k] = montgomery_reduce(w_poly[k] - c_hat[k] * NTT(t1_i * 2^d)[k])`.
/// Reduces the 5-term `i64` dot product once per coefficient (`|v| < 106 * q^2 < 2^31 * q`),
/// yielding values in `(-q, q)` carrying a `2^{-32}` factor canceled by [`inv_ntt_from_mont`].
#[inline(never)]
fn subtract_ct1_and_reduce(w_poly: &mut [i64; N], pk: &[u8], i: usize, c_hat: &[i64; N]) {
    let mut t_hat = [0i64; N];
    t1_coeffs_shifted(pk, i, &mut t_hat);
    ntt(&mut t_hat);
    for ((acc4, c4), t4) in w_poly
        .chunks_exact_mut(4)
        .zip(c_hat.chunks_exact(4))
        .zip(t_hat.chunks_exact(4))
    {
        acc4[0] = montgomery_reduce(acc4[0].wrapping_sub(c4[0].wrapping_mul(t4[0])));
        acc4[1] = montgomery_reduce(acc4[1].wrapping_sub(c4[1].wrapping_mul(t4[1])));
        acc4[2] = montgomery_reduce(acc4[2].wrapping_sub(c4[2].wrapping_mul(t4[2])));
        acc4[3] = montgomery_reduce(acc4[3].wrapping_sub(c4[3].wrapping_mul(t4[3])));
    }
}

/// Apply `UseHint` and pack `w1Encode(w1'_i)` (6 bits per coefficient) directly into `out`.
/// Uses `u64` `decompose_r1` on the 96% no-hint fast path and only computes `r0` on hint indices.
#[inline(never)]
fn encode_w1_row(w: &[i64; N], sig: &[u8], i: usize, out: &mut [u8; W1_POLY_BYTES]) {
    let y = &sig[HINT_OFF..HINT_OFF + OMEGA + K];
    let end = (y[OMEGA + i] as usize).min(OMEGA);
    let start = if i == 0 { 0 } else { (y[OMEGA + i - 1] as usize).min(end) };
    let mut hi = start;
    let mut next_hint = if hi < end { y[hi] as usize } else { usize::MAX };

    for (g, (src, dst)) in w.chunks_exact(4).zip(out.chunks_exact_mut(3)).enumerate() {
        let base = g << 2;
        macro_rules! coeff {
            ($off:literal) => {{
                let k = base | $off;
                let a = src[$off] as u64;
                let mut r1 = decompose_r1(a);
                if k == next_hint {
                    r1 = use_hint_true(a, r1);
                    hi = hi.wrapping_add(1);
                    next_hint = if hi < end { y[hi] as usize } else { usize::MAX };
                }
                r1 as u8
            }};
        }
        let c0 = coeff!(0);
        let c1 = coeff!(1);
        let c2 = coeff!(2);
        let c3 = coeff!(3);
        dst[0] = c0 | (c1 << 6);
        dst[1] = (c1 >> 2) | (c2 << 4);
        dst[2] = (c2 >> 4) | (c3 << 2);
    }
}

/// Expand two rows deterministically on the verifier. No private
/// material, signature or caller-supplied witness enters the cache.
#[inline(never)]
pub fn prepare_key_half(pk: &[u8], half: u8, out: &mut [u8]) -> Option<()> {
    if pk.len() != MLDSA44_PK_LEN || half > 1 || out.len() != PREPARED_BYTES {
        return None;
    }
    let rho = pk[..32].try_into().ok()?;
    out[..64].fill(0);
    // Only the first half is consulted for tr.
    if half == 0 {
        let h = Mldsa44Cursor::hash_pk(pk);
        for (word, bytes) in h.st[..8].iter().zip(out[..64].chunks_exact_mut(8)) {
            bytes.copy_from_slice(&word.to_le_bytes());
        }
    }
    for (r, row) in out[64..].chunks_exact_mut(PREPARED_ROW).enumerate() {
        let i = half as usize * 2 + r;
        let (key, matrix) = row.split_at_mut(N * 3);
        prepare_row(pk, rho, i, matrix, key);
    }
    Some(())
}

#[inline(never)]
fn prepare_row(pk: &[u8], rho: &[u8; 32], i: usize, matrix: &mut [u8], key: &mut [u8]) {
    let mut tmp = [0i64; N];
    // Sample exactly the ordinary verifier's A_ij by using a unit factor.
    for (j, column) in matrix.chunks_exact_mut(3 * N).enumerate() {
        accumulate_az::<true>(&mut tmp, rho, i, j, &[1; N]);
        for (&x, bytes) in tmp.iter().zip(column.chunks_exact_mut(3)) {
            bytes.copy_from_slice(&(x as u32).to_le_bytes()[..3]);
        }
    }
    t1_coeffs_shifted(pk, i, &mut tmp);
    ntt(&mut tmp);
    matrix[3 * N * L..].fill(0);
    // The centered NTT has |x| < 10q. Canonical residues fit 23 bits.
    for (&x, bytes) in tmp.iter().zip(key.chunks_exact_mut(3)) {
        let v = (x.wrapping_add(10 * Q) as u64 % Q as u64) as u32;
        bytes.copy_from_slice(&v.to_le_bytes()[..3]);
    }
}

#[derive(Clone, Copy)]
enum Matrix<'a> {
    Fresh(&'a [u8]),
    Prepared([&'a [u8]; 2]),
}

/// Dot the four columns and the transformed key in one pass. The only
/// modular reduction is at the end, as in the streaming verifier.
#[inline(never)]
fn prepared_dot(w: &mut [i64; N], row: &[u8; PREPARED_ROW], z: [&[i64; N]; L], c: &[i64; N]) {
    // Force specialization of the four offsets. Without this, LLVM
    // may emit an out-of-line closure call per coefficient and column.
    #[inline(always)]
    fn product<const J: usize>(row: &[u8; PREPARED_ROW], z: &[i64; N], k: usize) -> i64 {
        let a = 3 * ((J + 1) * N + k);
        let x = (u32::from_le_bytes(row[a..a + 4].try_into().unwrap()) & 0xff_ffff) as i64;
        x.wrapping_mul(z[k])
    }
    // Every unaligned four-byte read has a byte to spare, including
    // the final coefficient. Mask the extra byte in each load.
    for k in 0..N {
        let at = k * 3;
        let t1 = (u32::from_le_bytes(row[at..at + 4].try_into().unwrap()) & 0xff_ffff) as i64;
        let sum = product::<0>(row, z[0], k)
            .wrapping_add(product::<1>(row, z[1], k))
            .wrapping_add(product::<2>(row, z[2], k))
            .wrapping_add(product::<3>(row, z[3], k));
        w[k] = montgomery_reduce(sum.wrapping_sub(t1.wrapping_mul(c[k])));
    }
}

/// `w1Encode(w1'_i)` using precomputed `z_hat[0..4]` and `c_hat` (`~2.1 KiB` frame).
#[inline(never)]
fn w1_row_cached(
    pk: Matrix<'_>,
    sig: &[u8],
    i: usize,
    z_hats: [&[i64; N]; L],
    c_hat: &[i64; N],
    out: &mut [u8; W1_POLY_BYTES],
) {
    let mut w_poly = [0i64; N];
    match pk {
        Matrix::Fresh(pk) => {
            let rho: &[u8; 32] = pk[..32].try_into().unwrap();
            accumulate_az::<true>(&mut w_poly, rho, i, 0, z_hats[0]);
            accumulate_az::<false>(&mut w_poly, rho, i, 1, z_hats[1]);
            accumulate_az::<false>(&mut w_poly, rho, i, 2, z_hats[2]);
            accumulate_az::<false>(&mut w_poly, rho, i, 3, z_hats[3]);
            subtract_ct1_and_reduce(&mut w_poly, pk, i, c_hat);
        }
        Matrix::Prepared(halves) => {
            let off = 64 + (i % 2) * PREPARED_ROW;
            let row = halves[i / 2][off..off + PREPARED_ROW].try_into().unwrap();
            prepared_dot(&mut w_poly, row, z_hats, c_hat);
        }
    }
    inv_ntt_from_mont(&mut w_poly);
    encode_w1_row(&w_poly, sig, i, out);
}

/// Resumable `ML-DSA-44` verification state.
#[derive(Clone)]
pub struct Mldsa44Cursor {
    sponge: Shake,
    next_row: u8,
}

impl Mldsa44Cursor {
    /// Length and encoding checks, `mu`, and the start of the challenge sponge. `None` rejects.
    #[inline(never)]
    pub fn begin(pk: &[u8], msg: &[u8], ctx: &[u8], sig: &[u8]) -> Option<Self> {
        if pk.len() != MLDSA44_PK_LEN
            || sig.len() != MLDSA44_SIG_LEN
            || ctx.len() > 255
            || !hints_well_formed(sig)
            || !z_in_range(sig)
        {
            return None;
        }
        Some(Self::begin_hashed(Self::hash_pk(pk), msg, ctx))
    }

    fn hash_pk(pk: &[u8]) -> Shake {
        // `tr = SHAKE256(pk, 64)`: `MLDSA44_PK_LEN = 1312 = 9 * 136 + 88` (`11` full `u64` words).
        let mut h = Shake::new();
        for blk in pk[..9 * SHAKE256_RATE].chunks_exact(SHAKE256_RATE) {
            for (w, chunk) in h.st[..SHAKE256_WORDS].iter_mut().zip(blk.chunks_exact(8)) {
                *w ^= u64::from_le_bytes(chunk.try_into().unwrap());
            }
            keccak_f1600(&mut h.st);
        }
        for (w, chunk) in h.st[..11].iter_mut().zip(pk[9 * SHAKE256_RATE..].chunks_exact(8)) {
            *w ^= u64::from_le_bytes(chunk.try_into().unwrap());
        }
        h.st[11] ^= 0x1F;
        h.st[SHAKE256_WORDS - 1] ^= 0x8000_0000_0000_0000;
        keccak_f1600(&mut h.st);

        h
    }

    fn begin_hashed(mut h: Shake, msg: &[u8], ctx: &[u8]) -> Self {
        // `h.st[0..8]` holds `tr` (64 B): keep it in place and absorb `0 || |ctx| || ctx || msg`.
        for w in &mut h.st[8..25] {
            *w = 0;
        }
        h.st[8] = (ctx.len() as u64) << 8;
        h.pos = 66;
        h.absorb(ctx);
        h.absorb(msg);
        h.finalize();

        // `h.st[0..8]` holds `mu` (64 B): keep it in place as the start of `c~' = H(mu || w1')`.
        for w in &mut h.st[8..25] {
            *w = 0;
        }
        h.pos = 64;
        Self { sponge: h, next_row: 0 }
    }

    /// Rows of `w1'` already absorbed (`0..=4`).
    pub fn rows_done(&self) -> usize {
        self.next_row as usize
    }

    /// Process up to `max_rows` further rows. `pk` and `sig` must be the bytes given to [`Self::begin`].
    ///
    /// Computes `NTT(z_0..3)` and `NTT(c)` once for the entire `1..=4` row batch while splitting
    /// `[i64; 256]` stack allocations across `#[inline(never)]` frames so every SBF stack frame
    /// stays below `2.3 KiB`.
    #[inline(never)]
    pub fn step_rows(&mut self, pk: &[u8], sig: &[u8], max_rows: usize) {
        if pk.len() != MLDSA44_PK_LEN || sig.len() != MLDSA44_SIG_LEN {
            return;
        }
        self.step_matrix(Matrix::Fresh(pk), sig, max_rows);
    }

    /// The caller must authenticate both halves as outputs of
    /// prepare_key_half for the same pinned public key, in order.
    #[inline(never)]
    pub fn verify_prepared(halves: [&[u8]; 2], msg: &[u8], ctx: &[u8], sig: &[u8]) -> bool {
        if halves.iter().any(|h| h.len() != PREPARED_BYTES)
            || sig.len() != MLDSA44_SIG_LEN || ctx.len() > 255
            || !hints_well_formed(sig) || !z_in_range(sig)
        {
            return false;
        }
        let mut h = Shake::new();
        for (word, bytes) in h.st[..8].iter_mut().zip(halves[0][..64].chunks_exact(8)) {
            *word = u64::from_le_bytes(bytes.try_into().unwrap());
        }
        let mut cursor = Self::begin_hashed(h, msg, ctx);
        cursor.step_matrix(Matrix::Prepared(halves), sig, K);
        cursor.finish_in_place(sig)
    }

    #[inline(never)]
    fn step_matrix(&mut self, pk: Matrix<'_>, sig: &[u8], max_rows: usize) {
        let remaining = K.saturating_sub(self.next_row as usize);
        let count = remaining.min(max_rows);
        if count == 0 {
            return;
        }
        let mut z0 = [0i64; N];
        z_coeffs(sig, 0, &mut z0);
        ntt(&mut z0);
        self.step_rows_z1(pk, sig, count, &z0);
    }

    #[inline(never)]
    fn step_rows_z1(&mut self, pk: Matrix<'_>, sig: &[u8], count: usize, z0: &[i64; N]) {
        let mut z1 = [0i64; N];
        z_coeffs(sig, 1, &mut z1);
        ntt(&mut z1);
        self.step_rows_z2(pk, sig, count, z0, &z1);
    }

    #[inline(never)]
    fn step_rows_z2(
        &mut self,
        pk: Matrix<'_>,
        sig: &[u8],
        count: usize,
        z0: &[i64; N],
        z1: &[i64; N],
    ) {
        let mut z2 = [0i64; N];
        z_coeffs(sig, 2, &mut z2);
        ntt(&mut z2);
        self.step_rows_z3(pk, sig, count, z0, z1, &z2);
    }

    #[inline(never)]
    fn step_rows_z3(
        &mut self,
        pk: Matrix<'_>,
        sig: &[u8],
        count: usize,
        z0: &[i64; N],
        z1: &[i64; N],
        z2: &[i64; N],
    ) {
        let mut z3 = [0i64; N];
        z_coeffs(sig, 3, &mut z3);
        ntt(&mut z3);
        self.step_rows_with_all_z(pk, sig, count, [z0, z1, z2, &z3]);
    }

    #[inline(never)]
    fn step_rows_with_all_z(
        &mut self,
        pk: Matrix<'_>,
        sig: &[u8],
        count: usize,
        z_hats: [&[i64; N]; L],
    ) {
        let mut c_hat = [0i64; N];
        sample_in_ball(&sig[..C_TILDE_LEN], &mut c_hat);
        ntt(&mut c_hat);
        let mut enc = [0u8; W1_POLY_BYTES];
        let mut step = 0usize;
        while step < count {
            w1_row_cached(pk, sig, self.next_row as usize, z_hats, &c_hat, &mut enc);
            self.sponge.absorb(&enc);
            self.next_row = self.next_row.wrapping_add(1);
            step = step.wrapping_add(1);
        }
    }

    /// `true` iff every row is done and `c~' == c~` (finalizes this cursor in place without cloning).
    pub fn finish_in_place(&mut self, sig: &[u8]) -> bool {
        if self.next_row as usize != K || sig.len() != MLDSA44_SIG_LEN {
            return false;
        }
        self.sponge.finalize();
        self.sponge.st[0] == u64::from_le_bytes(sig[0..8].try_into().unwrap())
            && self.sponge.st[1] == u64::from_le_bytes(sig[8..16].try_into().unwrap())
            && self.sponge.st[2] == u64::from_le_bytes(sig[16..24].try_into().unwrap())
            && self.sponge.st[3] == u64::from_le_bytes(sig[24..32].try_into().unwrap())
    }

    /// `true` iff every row is done and `c~' == c~`.
    pub fn finish(&self, sig: &[u8]) -> bool {
        if self.next_row as usize != K || sig.len() != MLDSA44_SIG_LEN {
            return false;
        }
        let mut cloned = self.clone();
        cloned.finish_in_place(sig)
    }

    pub fn to_bytes(&self) -> [u8; MLDSA44_CURSOR_LEN] {
        let mut out = [0u8; MLDSA44_CURSOR_LEN];
        for (dst, word) in out[..200].chunks_exact_mut(8).zip(self.sponge.st[..25].iter()) {
            dst.copy_from_slice(&word.to_le_bytes());
        }
        out[200] = self.sponge.pos as u8;
        out[201] = self.next_row;
        out
    }

    pub fn from_bytes(src: &[u8]) -> Option<Self> {
        if src.len() != MLDSA44_CURSOR_LEN || src[200] as usize >= SHAKE256_RATE || src[201] as usize > K {
            return None;
        }
        let mut sponge = Shake::new();
        for (word, chunk) in sponge.st[..25].iter_mut().zip(src[..200].chunks_exact(8)) {
            *word = u64::from_le_bytes(chunk.try_into().unwrap());
        }
        sponge.pos = src[200] as usize;
        Some(Self { sponge, next_row: src[201] })
    }
}

/// FIPS 204 `ML-DSA.Verify(pk, M, sig, ctx)` for `ML-DSA-44` (pure, no pre-hash).
pub fn mldsa44_verify(pk: &[u8], msg: &[u8], ctx: &[u8], sig: &[u8]) -> bool {
    let Some(mut cursor) = Mldsa44Cursor::begin(pk, msg, ctx, sig) else {
        return false;
    };
    cursor.step_rows(pk, sig, K);
    cursor.finish_in_place(sig)
}

/// [`derive_mldsa44_seed`] domain turning a worker's `Ed448` seed into its `ML-DSA-44` seed
/// (`WORKER_MLDSA44_SEED_DOMAIN` in `dark-pouw/dpw-receipt.h`).
pub const WORKER_MLDSA44_SEED_DOMAIN: &[u8] = b"dreggference/mldsa44-seed/v1";

/// `SHAKE256(domain || seed, 32)`: the `ML-DSA-44` key-generation seed `xi` derived from another
/// secret seed, so one secret file holds both a classical identity and its post-quantum key.
pub fn derive_mldsa44_seed(domain: &[u8], seed: &[u8]) -> [u8; 32] {
    let mut h = Shake::new();
    h.absorb(domain);
    h.absorb(seed);
    h.finalize();
    let mut xi = [0u8; 32];
    h.squeeze(&mut xi);
    xi
}
