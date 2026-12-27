// SPDX-License-Identifier: AGPL-3.0-or-later
//! Hint-MLWE Homomorphic Flow Curves over `R_q = Z_q[X]/(X^256 + 1)` using the 122-bit 2-prime
//! NTT CRT (`Q0 = 2^61 - 2^54 + 1`, `Q1 = 2^61 - 139263`), matching Lean `PanZk.Pool.FlowCurve`.
//!
//! ### Overview
//! - **Exact Ring & 122-Bit 2-Prime NTT CRT**:
//!   - `D = 256` (`0..127` buy step-deltas, `128..255` sell step-deltas).
//!   - `Q0 = 0x1fc0_0000_0000_0001` (`Hfhss.Riesel61.p61`, `≡ 1 (mod 512)`).
//!   - `Q1 = 0x1fff_ffff_fffd_e001` (`2^61 - 139263`, `≡ 1 (mod 8192)`).
//!   - `Q = Q0 * Q1` (`~2^121.99`): `38`-bit aggregate volume headroom (`1,024 * 2^28` lots) plus
//!     `64`-bit Hint-MLWE Gaussian flood (`2^30` batches) at rank `k = 25` (`N_lat = 6,400`,
//!     `>= 134.2b` Chailloux-Loyer PQ / `138.3b` `0.265β` PQ / `152.4b` classical Core-SVP MLWE).
//! - **26-NTT `Pool5Spend` Binding Hook** ([`verify_flow_order_ntt_relation`]):
//!   Evaluates `25` matrix-row NTT products (`A_hat * r_hat`) and `1` inner-product NTT
//!   (`<b_agg_hat, r_hat>`) tying `(side, lot_qty, limit_tick)` (or multi-tick step schedule) in
//!   `escrow_note_cm` (`DRGPOOL5` 135-byte note commitment) to `(u_o, w_o)` with short
//!   `(r_o, e_1, e_2)` — preventing malformed-vector batch poisoning in `O(1)` constraints
//!   independent of validator count `N`.
//! - **Homomorphic Batch Aggregation & `4,096 B` Partial Decryption**:
//!   [`sum_flow_batch`] sums `1,000+` compressed orders in `u128` without individual decryption;
//!   each validator emits one `4,096 B` [`FlowBatchShare`] (`d_i = s_i^T U + e_{hint, i}`) for
//!   the entire batch, and [`reconstruct_excess_demand`] recovers the exact prefix-summed
//!   [`AggregateExcessDemand`] (`buy_demand_by_tick`, `sell_supply_by_tick`) for `DarkLadder` and
//!   `ScoringDealer`.
//!
//! Designed with zero filesystem/OS dependencies so `prover-wasm` / `wallet-wasm`
//! (`cipherclerk.worker.ts`) can mount this file directly on `wasm32-unknown-unknown`.

#![forbid(unsafe_code)]

use super::flow_keeper::{FlowPayee, flow_terms};
use dreggference_wire::pool5::DrgPool5Note;
use dsig_field::keccak::{Sponge, TurboShake256, keccak256};
use zeroize::Zeroize;

/// First 61-bit CRT prime: Riesel-61 `p61 = 2^61 - 2^54 + 1` (`Hfhss.Riesel61.p61`, `≡ 1 mod 512`).
pub const Q0: u64 = 0x1fc0_0000_0000_0001;
/// Second 61-bit CRT prime: `2^61 - 139263` (`≡ 1 mod 8192`).
pub const Q1: u64 = 0x1fff_ffff_fffd_e001;

/// Primitive 512th root of unity modulo [`Q0`]: `3^((Q0 - 1) / 512) mod Q0` (`PSI0^256 ≡ -1 mod Q0`).
pub const PSI0: u64 = 0x1a2a_004f_1a88_74f6;
/// Primitive 512th root of unity modulo [`Q1`]: `3^((Q1 - 1) / 512) mod Q1` (`PSI1^256 ≡ -1 mod Q1`).
pub const PSI1: u64 = 0x1aa8_c38b_4bd5_0051;

/// `256^{-1} mod Q0`.
pub const INV256_Q0: u64 = 0x1fa0_4000_0000_0001;
/// `256^{-1} mod Q1`.
pub const INV256_Q1: u64 = 0x1fdf_ffff_fffd_e221;
/// `Q0^{-1} mod Q1` for Garner CRT reconstruction into `[0, Q0 * Q1)`.
pub const Q0_INV_MOD_Q1: u64 = 0x109a_74f8_6e8c_0721;

/// Composite 122-bit modulus `Q = Q0 * Q1` (`5,275,373,608,271,066,263,017,014,779,029,872,641`).
pub const FLOW_MODULUS_Q: u128 = (Q0 as u128) * (Q1 as u128);

/// Cyclotomic ring degree `d = 256` (`R_q = Z_q[X]/(X^256 + 1)`).
pub const FLOW_DEGREE: usize = 256;
/// Number of price ticks per side (`0..127` buy step-deltas, `128..255` sell step-deltas).
pub const FLOW_TICKS: usize = 128;
/// Module-LWE rank `k = 25` (`N_lat = 25 * 256 = 6,400`, `>= 134.2b` Chailloux-Loyer PQ /
/// `138.3b` `0.265β` PQ / `152.4b` classical Core-SVP MLWE security at `log2(Q) = 121.99`).
pub const FLOW_RANK: usize = 25;

/// Low bits dropped when compressing `u_o` in `Z_Q` (`122 - 16 = 106` bits retained per coeff).
pub const FLOW_NU_U: u32 = 16;
/// Bits retained per coefficient of compressed `u_o` (`106` bits; `4 * 106 = 424` bits = `53 B`).
pub const FLOW_U_COMP_BITS: u32 = 122 - FLOW_NU_U;
/// Exact byte length of compressed `u_o` (`25 * 256 * 106 / 8 = 84,800 B`).
pub const FLOW_U_COMPRESSED_BYTES: usize = (FLOW_RANK * FLOW_DEGREE * FLOW_U_COMP_BITS as usize) / 8;

/// Low bits dropped when compressing `w_o` in `Z_Q` (`122 - 18 = 104` bits = `13 B` per coeff).
pub const FLOW_NU_W: u32 = 18;
/// Bits retained per coefficient of compressed `w_o` (`104` bits = `13 B`).
pub const FLOW_W_COMP_BITS: u32 = 122 - FLOW_NU_W;
/// Exact byte length of compressed `w_o` (`256 * 13 = 3,328 B`).
pub const FLOW_W_COMPRESSED_BYTES: usize = FLOW_DEGREE * (FLOW_W_COMP_BITS as usize / 8);

/// Scaling shift `log2(Delta) = 82` (`Delta = 2^82`), leaving `> 38` bits of unsigned aggregate
/// volume headroom per tick (`< Q / 2`) and `81` bits of rounding / Hint-MLWE flood margin.
pub const FLOW_DELTA_SHIFT: u32 = 82;
/// Message scaling factor `Delta = 2^82` in `Z_Q`.
pub const FLOW_DELTA: u128 = 1u128 << FLOW_DELTA_SHIFT;
/// `Delta mod Q0`.
pub const FLOW_DELTA_MOD_Q0: u64 = (FLOW_DELTA % (Q0 as u128)) as u64;
/// `Delta mod Q1`.
pub const FLOW_DELTA_MOD_Q1: u64 = (FLOW_DELTA % (Q1 as u128)) as u64;

/// Maximum aggregate lot volume per tick (`2^38 = 274,877,906,944` lots).
pub const FLOW_MAX_AGGREGATE_LOTS: u64 = 1u64 << 38;
/// Infinity-norm bound on freshly sampled encryption randomness/error `(r_o, e_1, e_2)`.
pub const FLOW_SHORT_BOUND: i64 = 4;
/// Effective infinity-norm bound on `u_o^{decomp} - A r_o` (`|e_1| + 2^{nu_u - 1}`).
pub const FLOW_EFF_U_ERR_BOUND: i128 = (FLOW_SHORT_BOUND as i128) + (1i128 << (FLOW_NU_U - 1));
/// Effective infinity-norm bound on `w_o^{decomp} - <b, r_o> - Delta * delta_o` (`|e_2| + 2^{nu_w - 1}`).
pub const FLOW_EFF_W_ERR_BOUND: i128 = (FLOW_SHORT_BOUND as i128) + (1i128 << (FLOW_NU_W - 1));
/// Maximum admissible centered residual `|rem| < 2^80` (`< Delta / 2 = 2^81`) during batch decode.
pub const FLOW_MAX_DECRYPT_NOISE: i128 = 1i128 << 80;
/// Exact byte size of `FlowBatchShare::d_share` (`256 * 2 * 8 = 4,096 B`).
pub const FLOW_BATCH_SHARE_PAYLOAD_BYTES: usize = FLOW_DEGREE * 2 * 8;

/// Domain tag for `DRGPOOL5` flow-curve escrow note `app_tag` (`11 B`, single-block `TurboSHAKE256`).
pub const FLOW_ESCROW_APP_TAG_DOMAIN: &[u8; 11] = b"DRGFLOW5/v1";

/// Polynomial over `R_q` in CRT representation (`[r_q0, r_q1]` per coefficient/slot).
pub type CrtPoly = [[u64; 2]; FLOW_DEGREE];

/// Heap-allocated rank-`FLOW_RANK` vector of CRT polynomials (`100 KiB` at `FLOW_RANK = 25`),
/// constructed via `Vec` to avoid placing `[CrtPoly; FLOW_RANK]` on the `wasm32` `1 MiB` stack.
#[inline]
pub(super) fn zero_crt_vec() -> Box<[CrtPoly; FLOW_RANK]> {
    let v = vec![[[0u64; 2]; FLOW_DEGREE]; FLOW_RANK];
    v.into_boxed_slice()
        .try_into()
        .ok()
        .expect("FLOW_RANK length")
}

#[inline]
pub(super) fn zero_i64_vec() -> Box<[[i64; FLOW_DEGREE]; FLOW_RANK]> {
    let v = vec![[0i64; FLOW_DEGREE]; FLOW_RANK];
    v.into_boxed_slice()
        .try_into()
        .ok()
        .expect("FLOW_RANK length")
}

#[inline]
pub(super) fn zero_u128_vec() -> Box<[[u128; FLOW_DEGREE]; FLOW_RANK]> {
    let v = vec![[0u128; FLOW_DEGREE]; FLOW_RANK];
    v.into_boxed_slice()
        .try_into()
        .ok()
        .expect("FLOW_RANK length")
}

const _: () = {
    assert!(FLOW_RANK == 25);
    assert!(FLOW_U_COMPRESSED_BYTES == 84_800);
    assert!(FLOW_W_COMPRESSED_BYTES == 3_328);
    assert!(FlowOrderCiphertext::WIRE_BYTES == 88_200);
    assert!(FLOW_BATCH_SHARE_PAYLOAD_BYTES == 4_096);
    assert!(FLOW_MAX_DECRYPT_NOISE < (FLOW_DELTA as i128) / 2);
};

// ============================================================================
// 1. Constant-Time 61-Bit Modular Arithmetic & Precomputed Shoup NTT Tables
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct ShoupFactor {
    w: u64,
    shoup: u64,
}

#[inline(always)]
pub(super) const fn csub64(x: u64, m: u64) -> u64 {
    let (diff, borrow) = x.overflowing_sub(m);
    let keep = (borrow as u64).wrapping_neg();
    (x & keep) | (diff & !keep)
}

#[inline(always)]
pub const fn add_mod(a: u64, b: u64, q: u64) -> u64 {
    csub64(a + b, q)
}

#[inline(always)]
pub const fn sub_mod(a: u64, b: u64, q: u64) -> u64 {
    let (diff, borrow) = a.overflowing_sub(b);
    diff.wrapping_add(q & (borrow as u64).wrapping_neg())
}

#[inline(always)]
pub const fn neg_mod(a: u64, q: u64) -> u64 {
    if a == 0 { 0 } else { q - a }
}

#[inline(always)]
pub const fn mul_mod(a: u64, b: u64, q: u64) -> u64 {
    ((a as u128 * b as u128) % (q as u128)) as u64
}

#[inline(always)]
pub(super) const fn make_factor(w: u64, q: u64) -> ShoupFactor {
    ShoupFactor {
        w,
        shoup: (((w as u128) << 64) / (q as u128)) as u64,
    }
}

#[inline(always)]
pub(super) const fn mul_shoup_lazy(f: ShoupFactor, y: u64, q: u64) -> u64 {
    let hi = ((f.shoup as u128 * y as u128) >> 64) as u64;
    f.w.wrapping_mul(y).wrapping_sub(hi.wrapping_mul(q))
}

#[inline(always)]
pub(super) const fn mul_shoup(f: ShoupFactor, y: u64, q: u64) -> u64 {
    csub64(mul_shoup_lazy(f, y, q), q)
}

pub const fn pow_mod(mut base: u64, mut exp: u64, q: u64) -> u64 {
    let mut acc = 1u64;
    base %= q;
    while exp != 0 {
        if (exp & 1) == 1 {
            acc = mul_mod(acc, base, q);
        }
        base = mul_mod(base, base, q);
        exp >>= 1;
    }
    acc
}

pub const fn inv_mod_prime(a: u64, q: u64) -> u64 {
    assert!(a != 0 && a < q);
    pow_mod(a, q - 2, q)
}

#[inline(always)]
pub const fn bitrev8(x: u8) -> u8 {
    x.reverse_bits()
}

const fn build_zeta_tables(q: u64, psi: u64) -> ([ShoupFactor; FLOW_DEGREE], [ShoupFactor; FLOW_DEGREE]) {
    let mut zetas = [ShoupFactor { w: 0, shoup: 0 }; FLOW_DEGREE];
    let mut zetas_inv = [ShoupFactor { w: 0, shoup: 0 }; FLOW_DEGREE];
    let mut k = 0usize;
    while k < FLOW_DEGREE {
        let e = bitrev8(k as u8) as u64;
        let z = pow_mod(psi, e, q);
        let zi = inv_mod_prime(z, q);
        zetas[k] = make_factor(z, q);
        zetas_inv[k] = make_factor(zi, q);
        k += 1;
    }
    (zetas, zetas_inv)
}

fn tables_q0() -> &'static ([ShoupFactor; FLOW_DEGREE], [ShoupFactor; FLOW_DEGREE]) {
    static TABLES: std::sync::OnceLock<([ShoupFactor; FLOW_DEGREE], [ShoupFactor; FLOW_DEGREE])> =
        std::sync::OnceLock::new();
    TABLES.get_or_init(|| build_zeta_tables(Q0, PSI0))
}

fn tables_q1() -> &'static ([ShoupFactor; FLOW_DEGREE], [ShoupFactor; FLOW_DEGREE]) {
    static TABLES: std::sync::OnceLock<([ShoupFactor; FLOW_DEGREE], [ShoupFactor; FLOW_DEGREE])> =
        std::sync::OnceLock::new();
    TABLES.get_or_init(|| build_zeta_tables(Q1, PSI1))
}

const FACTOR_INV256_Q0: ShoupFactor = make_factor(INV256_Q0, Q0);
const FACTOR_INV256_Q1: ShoupFactor = make_factor(INV256_Q1, Q1);
const FACTOR_Q0_INV_Q1: ShoupFactor = make_factor(Q0_INV_MOD_Q1, Q1);

const _: () = {
    assert!(pow_mod(PSI0, 256, Q0) == Q0 - 1);
    assert!(pow_mod(PSI1, 256, Q1) == Q1 - 1);
    assert!(mul_mod(256, INV256_Q0, Q0) == 1);
    assert!(mul_mod(256, INV256_Q1, Q1) == 1);
    assert!(mul_mod(Q0 % Q1, Q0_INV_MOD_Q1, Q1) == 1);
};

#[inline(never)]
fn ntt256_in_place(a: &mut [u64; FLOW_DEGREE], zetas: &[ShoupFactor; FLOW_DEGREE], q: u64) {
    let two_q = 2 * q;
    let mut k = 1usize;
    let mut len = 128usize;
    while len >= 1 {
        let mut start = 0usize;
        while start < FLOW_DEGREE {
            let z = zetas[k];
            k += 1;
            let mut j = start;
            while j < start + len {
                let u = csub64(a[j], two_q);
                let t = mul_shoup_lazy(z, a[j + len], q);
                a[j] = u + t;
                a[j + len] = u + two_q - t;
                j += 1;
            }
            start += 2 * len;
        }
        len >>= 1;
    }
    for x in a.iter_mut() {
        *x = csub64(csub64(*x, two_q), q);
    }
}

#[inline(never)]
fn intt256_in_place(
    a: &mut [u64; FLOW_DEGREE],
    zetas_inv: &[ShoupFactor; FLOW_DEGREE],
    inv256: ShoupFactor,
    q: u64,
) {
    let two_q = 2 * q;
    let mut len = 1usize;
    while len <= 128 {
        let mut k = 128 / len;
        let mut start = 0usize;
        while start < FLOW_DEGREE {
            let zi = zetas_inv[k];
            k += 1;
            let mut j = start;
            while j < start + len {
                let u = a[j];
                let v = a[j + len];
                a[j] = csub64(u + v, two_q);
                a[j + len] = mul_shoup_lazy(zi, u + two_q - v, q);
                j += 1;
            }
            start += 2 * len;
        }
        len <<= 1;
    }
    for x in a.iter_mut() {
        *x = mul_shoup(inv256, *x, q);
    }
}

/// Forward 256-point radix-2 negacyclic NTT over [`Q0`].
pub fn ntt256_q0(mut a: [u64; FLOW_DEGREE]) -> [u64; FLOW_DEGREE] {
    ntt256_in_place(&mut a, &tables_q0().0, Q0);
    a
}

/// Inverse 256-point radix-2 negacyclic NTT over [`Q0`].
pub fn intt256_q0(mut a: [u64; FLOW_DEGREE]) -> [u64; FLOW_DEGREE] {
    intt256_in_place(&mut a, &tables_q0().1, FACTOR_INV256_Q0, Q0);
    a
}

/// Forward 256-point radix-2 negacyclic NTT over [`Q1`].
pub fn ntt256_q1(mut a: [u64; FLOW_DEGREE]) -> [u64; FLOW_DEGREE] {
    ntt256_in_place(&mut a, &tables_q1().0, Q1);
    a
}

/// Inverse 256-point radix-2 negacyclic NTT over [`Q1`].
pub fn intt256_q1(mut a: [u64; FLOW_DEGREE]) -> [u64; FLOW_DEGREE] {
    intt256_in_place(&mut a, &tables_q1().1, FACTOR_INV256_Q1, Q1);
    a
}

/// Forward 256-point negacyclic NTT across both CRT primes `([Q0, Q1])`.
pub fn crt_ntt256(p: &CrtPoly) -> CrtPoly {
    let mut limb0 = [0u64; FLOW_DEGREE];
    let mut limb1 = [0u64; FLOW_DEGREE];
    for i in 0..FLOW_DEGREE {
        limb0[i] = p[i][0];
        limb1[i] = p[i][1];
    }
    ntt256_in_place(&mut limb0, &tables_q0().0, Q0);
    ntt256_in_place(&mut limb1, &tables_q1().0, Q1);
    let mut out = [[0u64; 2]; FLOW_DEGREE];
    for i in 0..FLOW_DEGREE {
        out[i] = [limb0[i], limb1[i]];
    }
    out
}

/// Inverse 256-point negacyclic NTT across both CRT primes `([Q0, Q1])`.
pub fn crt_intt256(p: &CrtPoly) -> CrtPoly {
    let mut limb0 = [0u64; FLOW_DEGREE];
    let mut limb1 = [0u64; FLOW_DEGREE];
    for i in 0..FLOW_DEGREE {
        limb0[i] = p[i][0];
        limb1[i] = p[i][1];
    }
    intt256_in_place(&mut limb0, &tables_q0().1, FACTOR_INV256_Q0, Q0);
    intt256_in_place(&mut limb1, &tables_q1().1, FACTOR_INV256_Q1, Q1);
    let mut out = [[0u64; 2]; FLOW_DEGREE];
    for i in 0..FLOW_DEGREE {
        out[i] = [limb0[i], limb1[i]];
    }
    out
}

/// Reconstruct `[r0 mod Q0, r1 mod Q1]` into `[0, Q0 * Q1)` via Garner's formula.
#[inline]
pub fn crt_reconstruct_u128(r: [u64; 2]) -> u128 {
    debug_assert!(r[0] < Q0 && r[1] < Q1);
    // Q0 < Q1, so r[0] < Q0 < Q1 needs no mod Q1 reduction.
    let diff = sub_mod(r[1], r[0], Q1);
    let t = mul_shoup(FACTOR_Q0_INV_Q1, diff, Q1);
    (r[0] as u128) + (Q0 as u128) * (t as u128)
}

/// Centered lift of `[r0 mod Q0, r1 mod Q1]` into `(-Q/2, Q/2]`.
#[inline]
pub fn crt_reconstruct_centered(r: [u64; 2]) -> i128 {
    let x = crt_reconstruct_u128(r);
    let half_q = FLOW_MODULUS_Q / 2;
    if x > half_q {
        (x as i128) - (FLOW_MODULUS_Q as i128)
    } else {
        x as i128
    }
}

/// Reduce an unsigned integer `x` into canonical CRT residues `[x mod Q0, x mod Q1]`.
#[inline]
pub const fn u128_to_crt(x: u128) -> [u64; 2] {
    [(x % (Q0 as u128)) as u64, (x % (Q1 as u128)) as u64]
}

/// Map a signed integer `x` (`|x| < Q0`) into canonical CRT residues `[x mod Q0, x mod Q1]`.
#[inline]
pub const fn i128_to_crt(x: i128) -> [u64; 2] {
    let r0 = x.rem_euclid(Q0 as i128) as u64;
    let r1 = x.rem_euclid(Q1 as i128) as u64;
    [r0, r1]
}

#[inline]
pub fn crt_poly_add(a: &CrtPoly, b: &CrtPoly) -> CrtPoly {
    let mut out = [[0u64; 2]; FLOW_DEGREE];
    for i in 0..FLOW_DEGREE {
        out[i][0] = add_mod(a[i][0], b[i][0], Q0);
        out[i][1] = add_mod(a[i][1], b[i][1], Q1);
    }
    out
}

#[inline]
pub fn crt_poly_sub(a: &CrtPoly, b: &CrtPoly) -> CrtPoly {
    let mut out = [[0u64; 2]; FLOW_DEGREE];
    for i in 0..FLOW_DEGREE {
        out[i][0] = sub_mod(a[i][0], b[i][0], Q0);
        out[i][1] = sub_mod(a[i][1], b[i][1], Q1);
    }
    out
}

#[inline]
pub fn crt_ntt_pointwise_mul_acc(acc: &mut CrtPoly, a_hat: &CrtPoly, b_hat: &CrtPoly) {
    for i in 0..FLOW_DEGREE {
        let p0 = mul_mod(a_hat[i][0], b_hat[i][0], Q0);
        let p1 = mul_mod(a_hat[i][1], b_hat[i][1], Q1);
        acc[i][0] = add_mod(acc[i][0], p0, Q0);
        acc[i][1] = add_mod(acc[i][1], p1, Q1);
    }
}

/// A full inner product in the NTT domain. The matrix, transformed shares and
/// forward transforms have canonical limbs. Even the largest sum is below
/// 25 * 2^122 < 2^127, so reduce once per output limb. A row can be read
/// transposed, or transformed on demand, without allocating a temporary vector.
pub(super) fn crt_ntt_dot<P: core::borrow::Borrow<CrtPoly>>(
    left: impl Fn(usize) -> P,
    right: &[CrtPoly; FLOW_RANK],
) -> CrtPoly {
    const _: () = assert!(FLOW_RANK <= 32 && Q0 < 1 << 61 && Q1 < 1 << 61);
    let mut sums = [[0u128; 2]; FLOW_DEGREE];
    for (j, r) in right.iter().enumerate() {
        let l = left(j);
        for ((acc, x), y) in sums.iter_mut().zip(l.borrow()).zip(r) {
            acc[0] += x[0] as u128 * y[0] as u128;
            acc[1] += x[1] as u128 * y[1] as u128;
        }
    }
    sums.map(|[x, y]| [(x % Q0 as u128) as u64, (y % Q1 as u128) as u64])
}

// ============================================================================
// 2. CRT Compression (`nu_u = 16`, `nu_w = 18`) & Fast Vectorized Unpacking
// ============================================================================

/// Compress a CRT coefficient by dropping `nu` low bits of its `[0, Q)` integer lift.
#[inline]
pub fn compress_crt_coeff(r: [u64; 2], nu: u32) -> u128 {
    let x = crt_reconstruct_u128(r);
    let half = 1u128 << (nu - 1);
    let mask = (1u128 << (122 - nu)) - 1;
    let rounded = x + half;
    if rounded >= FLOW_MODULUS_Q {
        0
    } else {
        (rounded >> nu) & mask
    }
}

/// Decompress a `122 - nu`-bit quantized integer back into `[0, Q)` (`<= Q - 2^nu`).
#[inline]
pub const fn decompress_crt_u128(comp: u128, nu: u32) -> u128 {
    (comp << nu) % FLOW_MODULUS_Q
}

/// Pack `FLOW_RANK * 256 = 6,400` `106`-bit integers (`nu_u = 16`) into `84,800 B` (`53 B` per 4 coeffs).
pub fn pack_u_compressed(u_comp: &[[u128; FLOW_DEGREE]; FLOW_RANK]) -> Vec<u8> {
    let mut out = vec![0u8; FLOW_U_COMPRESSED_BYTES];
    let mask106 = (1u128 << 106) - 1;
    let mut chunk_idx = 0usize;
    for row in u_comp {
        for quad in row.chunks_exact(4) {
            let c0 = quad[0] & mask106;
            let c1 = quad[1] & mask106;
            let c2 = quad[2] & mask106;
            let c3 = quad[3] & mask106;

            // 424 bits = 53 bytes: pack into three u128 limbs + 5 bytes.
            let w0: u128 = c0 | (c1 << 106); // bits 0..128 (c0[0..106], c1[0..22])
            let w1: u128 = (c1 >> 22) | (c2 << 84); // bits 128..256 (c1[22..106], c2[0..44])
            let w2: u128 = (c2 >> 44) | (c3 << 62); // bits 256..384 (c2[44..106], c3[0..66])
            let w3: u64 = (c3 >> 66) as u64; // bits 384..424 (c3[66..106] = 40 bits = 5 bytes)

            let base = chunk_idx * 53;
            out[base..base + 16].copy_from_slice(&w0.to_le_bytes());
            out[base + 16..base + 32].copy_from_slice(&w1.to_le_bytes());
            out[base + 32..base + 48].copy_from_slice(&w2.to_le_bytes());
            out[base + 48..base + 53].copy_from_slice(&w3.to_le_bytes()[..5]);
            chunk_idx += 1;
        }
    }
    out
}

/// Unpack `84,800 B` into heap-allocated `Box<[[u128; 256]; 25]>` (`106`-bit integers).
pub fn unpack_u_compressed(
    bytes: &[u8],
) -> Result<Box<[[u128; FLOW_DEGREE]; FLOW_RANK]>, FlowError> {
    if bytes.len() != FLOW_U_COMPRESSED_BYTES {
        return Err(FlowError::MalformedCiphertext);
    }
    let mask106 = (1u128 << 106) - 1;
    let mut out = zero_u128_vec();
    let mut chunk_idx = 0usize;
    for row in out.iter_mut() {
        for quad in row.chunks_exact_mut(4) {
            let base = chunk_idx * 53;
            let w0 = u128::from_le_bytes(bytes[base..base + 16].try_into().unwrap());
            let w1 = u128::from_le_bytes(bytes[base + 16..base + 32].try_into().unwrap());
            let w2 = u128::from_le_bytes(bytes[base + 32..base + 48].try_into().unwrap());
            let mut tail = [0u8; 8];
            tail[..5].copy_from_slice(&bytes[base + 48..base + 53]);
            let w3 = u64::from_le_bytes(tail) as u128;

            quad[0] = w0 & mask106;
            quad[1] = ((w0 >> 106) | (w1 << 22)) & mask106;
            quad[2] = ((w1 >> 84) | (w2 << 44)) & mask106;
            quad[3] = ((w2 >> 62) | (w3 << 66)) & mask106;
            chunk_idx += 1;
        }
    }
    Ok(out)
}

/// Accumulate `84,800 B` of packed `u_o` directly into `[[u128; 256]; 25]` without intermediate copies.
#[inline]
fn accumulate_u_compressed(acc: &mut [[u128; FLOW_DEGREE]; FLOW_RANK], bytes: &[u8]) {
    let mask106 = (1u128 << 106) - 1;
    // push checked the length. One 53-byte block holds four 106-bit
    // coefficients. The last 64-bit load overlaps w2 by three bytes.
    for (quad, block) in acc.as_flattened_mut().chunks_exact_mut(4).zip(bytes.as_chunks::<53>().0) {
        let w0 = u128::from_le_bytes(block[0..16].try_into().unwrap());
        let w1 = u128::from_le_bytes(block[16..32].try_into().unwrap());
        let w2 = u128::from_le_bytes(block[32..48].try_into().unwrap());
        let w3 = (u64::from_le_bytes(block[45..53].try_into().unwrap()) >> 24) as u128;

        quad[0] += w0 & mask106;
        quad[1] += ((w0 >> 106) | (w1 << 22)) & mask106;
        quad[2] += ((w1 >> 84) | (w2 << 44)) & mask106;
        quad[3] += (w2 >> 62) | (w3 << 66);
    }
}

/// Pack `256` `104`-bit integers (`nu_w = 18`) into `3,328 B` (`13 B` per coefficient).
pub fn pack_w_compressed(w_comp: &[u128; FLOW_DEGREE]) -> Vec<u8> {
    let mut out = vec![0u8; FLOW_W_COMPRESSED_BYTES];
    for (i, &c) in w_comp.iter().enumerate() {
        let le = c.to_le_bytes();
        out[i * 13..i * 13 + 13].copy_from_slice(&le[..13]);
    }
    out
}

/// Unpack `3,328 B` into `[u128; 256]` (`104`-bit integers).
pub fn unpack_w_compressed(bytes: &[u8]) -> Result<[u128; FLOW_DEGREE], FlowError> {
    if bytes.len() != FLOW_W_COMPRESSED_BYTES {
        return Err(FlowError::MalformedCiphertext);
    }
    let mut out = [0u128; FLOW_DEGREE];
    for (i, slot) in out.iter_mut().enumerate() {
        let base = i * 13;
        let lo = u64::from_le_bytes(bytes[base..base + 8].try_into().unwrap()) as u128;
        let mid = u32::from_le_bytes(bytes[base + 8..base + 12].try_into().unwrap()) as u128;
        let hi = bytes[base + 12] as u128;
        *slot = lo | (mid << 64) | (hi << 96);
    }
    Ok(out)
}

#[inline]
fn accumulate_w_compressed(acc: &mut [u128; FLOW_DEGREE], bytes: &[u8]) {
    for (i, slot) in acc.iter_mut().enumerate() {
        let base = i * 13;
        let lo = u64::from_le_bytes(bytes[base..base + 8].try_into().unwrap()) as u128;
        let mid = u32::from_le_bytes(bytes[base + 8..base + 12].try_into().unwrap()) as u128;
        let hi = bytes[base + 12] as u128;
        *slot += lo | (mid << 64) | (hi << 96);
    }
}

// ============================================================================
// 3. Domain-Separated XOF Matrix & Noise Samplers (`no_std` / WASM Pure)
// ============================================================================

pub(super) fn shake256_xof(parts: &[&[u8]], out: &mut [u8]) {
    let mut s = Sponge::new(24);
    for p in parts {
        s.absorb(p);
    }
    s.finalize_into(0x1F, out);
}

type CachedMatrix = ([u8; 32], std::sync::Arc<Vec<Box<[CrtPoly; FLOW_RANK]>>>);

/// Expand the rank-25 public matrix `\hat{A} \in (\hat{R}_q)^{25 x 25}` directly in NTT form from `matrix_seed`.
///
/// Heap-allocated (`2.5 MiB` at `FLOW_RANK = 25`) and cached behind an `Arc` so callers on
/// `wasm32-unknown-unknown` (`1 MiB` stack limit) never place the matrix on the stack.
pub fn expand_flow_matrix_ntt(
    matrix_seed: &[u8; 32],
) -> std::sync::Arc<Vec<Box<[CrtPoly; FLOW_RANK]>>> {
    static CACHE: std::sync::Mutex<Option<CachedMatrix>> = std::sync::Mutex::new(None);
    cached_flow_matrix_ntt(&CACHE, matrix_seed)
}

fn cached_flow_matrix_ntt(
    cache: &std::sync::Mutex<Option<CachedMatrix>>,
    matrix_seed: &[u8; 32],
) -> std::sync::Arc<Vec<Box<[CrtPoly; FLOW_RANK]>>> {
    if let Ok(guard) = cache.lock()
        && let Some((cached_seed, mat)) = guard.as_ref()
        && cached_seed == matrix_seed
    {
        return std::sync::Arc::clone(mat);
    }
    let mut mat: Vec<Box<[CrtPoly; FLOW_RANK]>> = (0..FLOW_RANK).map(|_| zero_crt_vec()).collect();
    let mask61 = (1u64 << 61) - 1;
    for (r, row) in mat.iter_mut().enumerate() {
        for (c, poly) in row.iter_mut().enumerate() {
            let mut ts = TurboShake256::new(0x1F);
            ts.absorb(b"ssq/flow-curve/A-ntt/v1");
            ts.absorb(matrix_seed);
            ts.absorb(&[r as u8, c as u8]);
            let mut buf = [0u8; 136];
            let mut idx0 = 0usize;
            let mut idx1 = 0usize;
            while idx0 < FLOW_DEGREE || idx1 < FLOW_DEGREE {
                ts.squeeze(&mut buf);
                for chunk in buf.chunks_exact(8) {
                    let v = u64::from_le_bytes(chunk.try_into().unwrap()) & mask61;
                    if idx0 < FLOW_DEGREE {
                        if v < Q0 {
                            poly[idx0][0] = v;
                            idx0 += 1;
                        }
                    } else if idx1 < FLOW_DEGREE && v < Q1 {
                        poly[idx1][1] = v;
                        idx1 += 1;
                    }
                }
            }
        }
    }
    let mat = std::sync::Arc::new(mat);
    if let Ok(mut guard) = cache.lock() {
        *guard = Some((*matrix_seed, std::sync::Arc::clone(&mat)));
    }
    mat
}

#[test]
fn flow_matrix_reuses_the_resident_seed() {
    // Parallel callers may evict the process-wide entry between any two lookups.
    let cache = std::sync::Mutex::new(None);
    let first = cached_flow_matrix_ntt(&cache, &[0x42; 32]);
    let hit = cached_flow_matrix_ntt(&cache, &[0x42; 32]);
    assert!(std::sync::Arc::ptr_eq(&first, &hit));
    let other = cached_flow_matrix_ntt(&cache, &[0x43; 32]);
    assert_ne!(first[0][0], other[0][0]);
    let reloaded = cached_flow_matrix_ntt(&cache, &[0x42; 32]);
    assert!(first == reloaded);
}

/// Sample a short centered-binomial polynomial in `[-4, 4]^{256}` from `(domain, seed, idx)`.
pub fn sample_short_poly(domain: &[u8], seed: &[u8; 32], idx: u16) -> [i64; FLOW_DEGREE] {
    let mut raw = [0u8; FLOW_DEGREE];
    shake256_xof(&[domain, seed, &idx.to_le_bytes()], &mut raw);
    let mut out = [0i64; FLOW_DEGREE];
    for i in 0..FLOW_DEGREE {
        let b = raw[i];
        let pos = (b & 0x0F).count_ones() as i64;
        let neg = (b >> 4).count_ones() as i64;
        out[i] = pos - neg; // centered binomial CBD_4 in [-4, 4]
    }
    out
}

/// Sample a 64-bit Hint-MLWE flood polynomial `e_hint` (`|e_hint[j]| < 2^65`) from `(seed, venue, log_seq, tag)`.
pub(super) fn sample_hint_flood_poly(
    seed: &[u8; 32],
    venue_id: &[u8; 32],
    log_seq: u64,
    batch_u_digest: &[u8; 32],
    tag: u32,
) -> [i128; FLOW_DEGREE] {
    let mut raw = [0u8; FLOW_DEGREE * 16];
    shake256_xof(
        &[
            b"ssq/flow-curve/hint-flood/v2",
            seed,
            venue_id,
            &log_seq.to_le_bytes(),
            batch_u_digest,
            &tag.to_le_bytes(),
        ],
        &mut raw,
    );
    let mut out = [0i128; FLOW_DEGREE];
    for i in 0..FLOW_DEGREE {
        // Centered difference of two independent 64-bit uniforms -> triangular distribution of std ~2^63.4
        // strictly bounded in (-2^64, 2^64).
        let base = i * 16;
        let u = u64::from_le_bytes(raw[base..base + 8].try_into().unwrap());
        let v = u64::from_le_bytes(raw[base + 8..base + 16].try_into().unwrap());
        out[i] = i128::from(u) - i128::from(v);
    }
    out
}

#[inline]
pub(super) fn signed_poly_to_crt(p: &[i64; FLOW_DEGREE]) -> CrtPoly {
    let mut out = [[0u64; 2]; FLOW_DEGREE];
    for i in 0..FLOW_DEGREE {
        out[i] = i128_to_crt(p[i] as i128);
    }
    out
}

// ============================================================================
// 4. Types: Orders, Epoch Key, Ciphertext, 26-NTT Witness, Share & Demand Curve
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FlowError {
    InvalidParameters,
    InvalidTick(u8),
    ZeroQuantity,
    AggregateVolumeOverflow,
    MalformedCiphertext,
    MalformedWireBytes,
    VenueMismatch,
    LogSeqMismatch,
    ConflictingRelease,
    HintUnavailable,
    EscrowCommitmentMismatch,
    InsufficientEscrowCollateral { have: u64, need: u64 },
    NttRelationFailed,
    WitnessNormExceeded,
    DuplicateSeat(u16),
    SeatOutOfRange(u16),
    NonCanonicalResidue,
    InvalidShareSignature(u16),
    InsufficientQuorumWeight { got: u64, need: u64 },
    InconsistentShareCodeword,
    DecryptionNoiseOutOfBounds,
    NegativeReconstructedStep,
}

/// Side of a single-limit flow order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum FlowSide {
    /// Buyer willing to buy at any clearing tick `<= limit_tick` (encoded at slot `limit_tick` in `0..127`).
    Buy = 0,
    /// Seller willing to sell at any clearing tick `>= limit_tick` (encoded at slot `128 + limit_tick` in `128..255`).
    Sell = 1,
}

impl FlowSide {
    pub const fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Buy),
            1 => Some(Self::Sell),
            _ => None,
        }
    }
}

/// Single-tick limit order specification (`±q * X^{tick}` step-delta).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FlowOrderSpec {
    pub side: FlowSide,
    pub lot_qty: u64,
    /// Price tick in `0..128`.
    pub limit_tick: u8,
}

/// Multi-tick non-negative step-delta schedule supporting arbitrary monotone piecewise demand
/// and supply curves in a single encrypted polynomial (`0..127` buy drop-off steps,
/// `128..255` sell step-in increments).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlowStepSchedule {
    pub buy_steps: [u64; FLOW_TICKS],
    pub sell_steps: [u64; FLOW_TICKS],
}

impl FlowStepSchedule {
    /// Encode a single-limit [`FlowOrderSpec`] into its 256-slot step-delta schedule.
    pub fn from_limit_order(spec: FlowOrderSpec) -> Result<Self, FlowError> {
        if spec.limit_tick as usize >= FLOW_TICKS {
            return Err(FlowError::InvalidTick(spec.limit_tick));
        }
        if spec.lot_qty == 0 || spec.lot_qty > FLOW_MAX_AGGREGATE_LOTS {
            return Err(FlowError::ZeroQuantity);
        }
        let mut buy_steps = [0u64; FLOW_TICKS];
        let mut sell_steps = [0u64; FLOW_TICKS];
        match spec.side {
            FlowSide::Buy => buy_steps[spec.limit_tick as usize] = spec.lot_qty,
            FlowSide::Sell => sell_steps[spec.limit_tick as usize] = spec.lot_qty,
        }
        Ok(Self {
            buy_steps,
            sell_steps,
        })
    }

    /// The limit order that this is the schedule of, when it has one step.
    pub fn as_limit_order(&self) -> Option<FlowOrderSpec> {
        let of = |side, steps: &[u64; FLOW_TICKS]| {
            let mut at = (0u8..).zip(*steps).filter(|(_, n)| *n != 0);
            let (limit_tick, lot_qty) = at.next()?;
            at.next().is_none().then_some(FlowOrderSpec { side, lot_qty, limit_tick })
        };
        let none = |steps: &[u64; FLOW_TICKS]| steps.iter().all(|n| *n == 0);
        if none(&self.sell_steps) { of(FlowSide::Buy, &self.buy_steps) } else { of(FlowSide::Sell, &self.sell_steps).filter(|_| none(&self.buy_steps)) }
    }

    /// Total maximum buy lots demanded at tick `0` (`sum_{j=0..128} buy_steps[j]`).
    pub fn max_buy_lots(&self) -> Option<u64> {
        let mut acc = 0u64;
        for &x in &self.buy_steps {
            acc = acc.checked_add(x)?;
        }
        (acc <= FLOW_MAX_AGGREGATE_LOTS).then_some(acc)
    }

    /// Total maximum sell lots supplied at tick `127` (`sum_{j=0..128} sell_steps[j]`).
    pub fn max_sell_lots(&self) -> Option<u64> {
        let mut acc = 0u64;
        for &x in &self.sell_steps {
            acc = acc.checked_add(x)?;
        }
        (acc <= FLOW_MAX_AGGREGATE_LOTS).then_some(acc)
    }

    /// Domain-separated `32 B` commitment to the step-delta curve for [`flow_escrow_app_tag`].
    pub fn digest(&self) -> [u8; 32] {
        let mut ts = TurboShake256::new(0x1F);
        ts.absorb(b"ssq/flow-curve/schedule/v1");
        for &b in &self.buy_steps {
            ts.absorb(&b.to_le_bytes());
        }
        for &s in &self.sell_steps {
            ts.absorb(&s.to_le_bytes());
        }
        let mut out = [0u8; 32];
        ts.squeeze(&mut out);
        out
    }

    /// Scaled CRT plaintext polynomial `\Delta * \delta_o \in R_{Q0} \times R_{Q1}`.
    pub fn scaled_crt_poly(&self) -> CrtPoly {
        let mut out = [[0u64; 2]; FLOW_DEGREE];
        for t in 0..FLOW_TICKS {
            let b = self.buy_steps[t];
            if b != 0 {
                out[t][0] = mul_mod(b % Q0, FLOW_DELTA_MOD_Q0, Q0);
                out[t][1] = mul_mod(b % Q1, FLOW_DELTA_MOD_Q1, Q1);
            }
            let s = self.sell_steps[t];
            if s != 0 {
                out[FLOW_TICKS + t][0] = mul_mod(s % Q0, FLOW_DELTA_MOD_Q0, Q0);
                out[FLOW_TICKS + t][1] = mul_mod(s % Q1, FLOW_DELTA_MOD_Q1, Q1);
            }
        }
        out
    }
}

/// Compute the 1-block `DRGPOOL5` `app_tag` (`85 B <= 135 B`) binding a shielded escrow note to a
/// venue and flow-curve schedule.
pub fn flow_escrow_app_tag(
    venue_id: &[u8; 32],
    schedule_digest: &[u8; 32],
    collateral_per_lot: u64,
) -> [u8; 32] {
    let mut ts = TurboShake256::new(0x1F);
    ts.absorb(FLOW_ESCROW_APP_TAG_DOMAIN);
    ts.absorb(venue_id);
    ts.absorb(schedule_digest);
    ts.absorb(&collateral_per_lot.to_le_bytes());
    let mut out = [0u8; 32];
    ts.squeeze(&mut out);
    out
}

/// Public epoch key for Hint-MLWE flow-curve encryption (`> 2/3` threshold collusion resistance).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlowEpochKey {
    /// Seed expanding `\hat{A} \in (\hat{R}_q)^{25 x 25}` in NTT form.
    pub matrix_seed: [u8; 32],
    /// Aggregated public key `\hat{b}_{agg} = \hat{A}^T \hat{s} + \hat{e}_{pk}` in NTT form (`100 KiB`, boxed for `wasm32` stack safety).
    pub b_agg: Box<[CrtPoly; FLOW_RANK]>,
    /// Minimum quorum stake/seat weight (`> 2/3`, i.e., `2f + 1` of `3f + 1`) required to reconstruct.
    pub threshold_weight: u64,
    /// Per-seat weights (`len == num_seats`).
    pub seat_weights: Vec<u64>,
    /// Per-seat Ed25519 (or deterministic tag) verifying keys (`len == num_seats`).
    pub seat_pubkeys: Vec<[u8; 32]>,
}

impl FlowEpochKey {
    pub fn num_seats(&self) -> usize {
        self.seat_weights.len()
    }

    pub fn check_shape(&self) -> Result<(), FlowError> {
        let n = self.num_seats();
        if n == 0 || n > 2048 || self.threshold_weight == 0 || self.threshold_weight > n as u64
            || self.seat_weights.contains(&0) || self.seat_pubkeys.len() != n
            || self.seat_pubkeys.contains(&[0u8; 32])
            || self.seat_pubkeys.iter().collect::<std::collections::BTreeSet<_>>().len() != n {
            return Err(FlowError::InvalidParameters);
        }
        if self.b_agg.iter().flatten().any(|r| r[0] >= Q0 || r[1] >= Q1) {
            return Err(FlowError::NonCanonicalResidue);
        }
        Ok(())
    }

    /// Sharing degree `d = t - 1` (`2f` when `threshold = 2f + 1` over equal unit-weight seats).
    pub fn sharing_degree(&self) -> usize {
        (self.threshold_weight as usize).saturating_sub(1)
    }

    /// Whether the seats have a share for a batch of any number. With so many of them that their pads were dealt one a batch
    /// they have none past the last pad ([`FlowSeatSecret::partial_decrypt`] says `HintUnavailable`).
    pub fn opens_any_batch(&self) -> bool {
        binom_bounded(self.num_seats(), self.sharing_degree(), 252).is_some()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let n = self.seat_weights.len();
        let mut out = Vec::with_capacity(8 + 32 + FLOW_RANK * FLOW_DEGREE * 16 + 8 + 4 + n * 40);
        out.extend_from_slice(b"FLOWKEY1");
        out.extend_from_slice(&self.matrix_seed);
        for poly in self.b_agg.iter() {
            for coeff in poly {
                out.extend_from_slice(&coeff[0].to_le_bytes());
                out.extend_from_slice(&coeff[1].to_le_bytes());
            }
        }
        out.extend_from_slice(&self.threshold_weight.to_le_bytes());
        out.extend_from_slice(&(n as u32).to_le_bytes());
        for (&w, pk) in self.seat_weights.iter().zip(&self.seat_pubkeys) {
            out.extend_from_slice(&w.to_le_bytes());
            out.extend_from_slice(pk);
        }
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, FlowError> {
        const FIXED: usize = 8 + 32 + FLOW_RANK * FLOW_DEGREE * 16 + 8 + 4;
        if bytes.len() < FIXED || &bytes[..8] != b"FLOWKEY1" {
            return Err(FlowError::MalformedWireBytes);
        }
        let matrix_seed: [u8; 32] = bytes[8..40].try_into().unwrap();
        let mut at = 40usize;
        let mut b_agg = zero_crt_vec();
        for poly in b_agg.iter_mut() {
            for coeff in poly.iter_mut() {
                let c0 = u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
                let c1 = u64::from_le_bytes(bytes[at + 8..at + 16].try_into().unwrap());
                if c0 >= Q0 || c1 >= Q1 {
                    return Err(FlowError::NonCanonicalResidue);
                }
                *coeff = [c0, c1];
                at += 16;
            }
        }
        let threshold_weight = u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
        at += 8;
        let n = u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize;
        at += 4;
        if n > 2048 || bytes.len() != at + n * 40 {
            return Err(FlowError::MalformedWireBytes);
        }
        let mut seat_weights = Vec::with_capacity(n);
        let mut seat_pubkeys = Vec::with_capacity(n);
        for _ in 0..n {
            let w = u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
            let pk: [u8; 32] = bytes[at + 8..at + 40].try_into().unwrap();
            seat_weights.push(w);
            seat_pubkeys.push(pk);
            at += 40;
        }
        let key = Self {
            matrix_seed,
            b_agg,
            threshold_weight,
            seat_weights,
            seat_pubkeys,
        };
        key.check_shape()?;
        Ok(key)
    }
}

/// Compressed Hint-MLWE flow-curve ciphertext bound to a funded `DRGPOOL5` escrow note commitment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlowOrderCiphertext {
    pub escrow_note_cm: [u8; 32],
    pub venue_id: [u8; 32],
    /// Rank-25 compressed `u_o` (`nu_u = 16` dropped low bits -> `84,800 B`).
    pub u_compressed: Vec<u8>,
    /// Compressed `w_o` (`nu_w = 18` dropped low bits -> `3,328 B`).
    pub w_compressed: Vec<u8>,
}

impl FlowOrderCiphertext {
    pub const WIRE_BYTES: usize = 8 + 32 + 32 + FLOW_U_COMPRESSED_BYTES + FLOW_W_COMPRESSED_BYTES;

    pub fn decompress_u(&self) -> Result<Box<[CrtPoly; FLOW_RANK]>, FlowError> {
        let comp = unpack_u_compressed(&self.u_compressed)?;
        let mut out = zero_crt_vec();
        for r in 0..FLOW_RANK {
            for i in 0..FLOW_DEGREE {
                out[r][i] = u128_to_crt(decompress_crt_u128(comp[r][i], FLOW_NU_U));
            }
        }
        Ok(out)
    }

    pub fn decompress_w(&self) -> Result<CrtPoly, FlowError> {
        let comp = unpack_w_compressed(&self.w_compressed)?;
        let mut out = [[0u64; 2]; FLOW_DEGREE];
        for i in 0..FLOW_DEGREE {
            out[i] = u128_to_crt(decompress_crt_u128(comp[i], FLOW_NU_W));
        }
        Ok(out)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(Self::WIRE_BYTES);
        out.extend_from_slice(b"FLOWORD1");
        out.extend_from_slice(&self.escrow_note_cm);
        out.extend_from_slice(&self.venue_id);
        out.extend_from_slice(&self.u_compressed);
        out.extend_from_slice(&self.w_compressed);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, FlowError> {
        if bytes.len() != Self::WIRE_BYTES || &bytes[..8] != b"FLOWORD1" {
            return Err(FlowError::MalformedWireBytes);
        }
        let escrow_note_cm: [u8; 32] = bytes[8..40].try_into().unwrap();
        let venue_id: [u8; 32] = bytes[40..72].try_into().unwrap();
        let u_end = 72 + FLOW_U_COMPRESSED_BYTES;
        let u_compressed = bytes[72..u_end].to_vec();
        let w_compressed = bytes[u_end..].to_vec();
        Ok(Self {
            escrow_note_cm,
            venue_id,
            u_compressed,
            w_compressed,
        })
    }
}

/// Witness for the 26-NTT `Pool5Spend` flow-order relation ([`verify_flow_order_ntt_relation`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlowOrderWitness {
    /// Short Module-LWE encryption randomness `r_o` (`||r_o||_inf <= 4`, boxed for `wasm32` stack safety).
    pub r_o: Box<[[i64; FLOW_DEGREE]; FLOW_RANK]>,
    /// Sampled pre-compression noise `e_1` (`||e_1||_inf <= 4`, boxed for `wasm32` stack safety).
    pub e_1: Box<[[i64; FLOW_DEGREE]; FLOW_RANK]>,
    /// Sampled pre-compression noise `e_2` (`||e_2||_inf <= 4`).
    pub e_2: [i64; FLOW_DEGREE],
    /// Step-delta schedule encoded in `w_o`.
    pub schedule: FlowStepSchedule,
    /// Collateral units required per lot (`>= 1`).
    pub collateral_per_lot: u64,
    /// Opening of the funded `DRGPOOL5` escrow note (`escrow_note.commitment() == escrow_note_cm`).
    pub escrow_note: DrgPool5Note,
    /// Who is paid when the order is settled in the block that clears it. `None` for a schedule of many ticks, whose escrow no
    /// [`super::flow_keeper::KeeperFillCap`] opens.
    pub payee: Option<FlowPayee>,
}

/// What the escrow's tag is of beside the venue and the collateral: a limit order and who is paid, or a schedule.
pub(super) fn escrow_terms(schedule: &FlowStepSchedule, payee: Option<&FlowPayee>) -> Result<[u8; 32], FlowError> {
    let Some(to) = payee else { return Ok(schedule.digest()) };
    Ok(flow_terms(&schedule.as_limit_order().ok_or(FlowError::EscrowCommitmentMismatch)?, to))
}

impl Drop for FlowOrderWitness {
    fn drop(&mut self) {
        for row in self.r_o.iter_mut() {
            row.zeroize();
        }
        for row in self.e_1.iter_mut() {
            row.zeroize();
        }
        self.e_2.zeroize();
    }
}

/// Encrypt a single-limit [`FlowOrderSpec`] and build its 26-NTT `Pool5Spend` witness.
pub fn encrypt_flow_limit_order(
    epoch_key: &FlowEpochKey,
    venue_id: [u8; 32],
    spec: FlowOrderSpec,
    collateral_per_lot: u64,
    escrow_note: DrgPool5Note,
    payee: FlowPayee,
    enc_seed: &[u8; 32],
) -> Result<(FlowOrderCiphertext, FlowOrderWitness), FlowError> {
    let schedule = FlowStepSchedule::from_limit_order(spec)?;
    encrypt_flow_order(
        epoch_key,
        venue_id,
        schedule,
        collateral_per_lot,
        escrow_note,
        Some(payee),
        enc_seed,
    )
}

/// Encrypt a general multi-tick [`FlowStepSchedule`] under `epoch_key`, tying it to `escrow_note`.
pub fn encrypt_flow_order(
    epoch_key: &FlowEpochKey,
    venue_id: [u8; 32],
    schedule: FlowStepSchedule,
    collateral_per_lot: u64,
    escrow_note: DrgPool5Note,
    payee: Option<FlowPayee>,
    enc_seed: &[u8; 32],
) -> Result<(FlowOrderCiphertext, FlowOrderWitness), FlowError> {
    let buy_max = schedule
        .max_buy_lots()
        .ok_or(FlowError::AggregateVolumeOverflow)?;
    let sell_max = schedule
        .max_sell_lots()
        .ok_or(FlowError::AggregateVolumeOverflow)?;
    if buy_max == 0 && sell_max == 0 {
        return Err(FlowError::ZeroQuantity);
    }
    let max_lots = buy_max.max(sell_max);
    let required_collateral = max_lots
        .checked_mul(collateral_per_lot)
        .ok_or(FlowError::AggregateVolumeOverflow)?;
    if escrow_note.amount < required_collateral {
        return Err(FlowError::InsufficientEscrowCollateral {
            have: escrow_note.amount,
            need: required_collateral,
        });
    }
    let expected_tag = flow_escrow_app_tag(&venue_id, &escrow_terms(&schedule, payee.as_ref())?, collateral_per_lot);
    if escrow_note.app_tag != expected_tag {
        return Err(FlowError::EscrowCommitmentMismatch);
    }
    let escrow_note_cm = escrow_note.commitment();

    let (ct, r_o, e_1, e_2) = seal_flow_schedule(epoch_key, venue_id, escrow_note_cm, &schedule, enc_seed);
    let witness = FlowOrderWitness {
        r_o,
        e_1,
        e_2,
        schedule,
        collateral_per_lot,
        escrow_note,
        payee,
    };
    Ok((ct, witness))
}

/// The ciphertext of a schedule under `epoch_key`, and the short `(r_o, e_1, e_2)` that made it: `u_o = A r_o + e_1` and
/// `w_o = <b_agg, r_o> + e_2 + Delta * delta_o`, both compressed. What the escrow has to be is the caller's to check.
pub(super) fn seal_flow_schedule(
    epoch_key: &FlowEpochKey,
    venue_id: [u8; 32],
    escrow_note_cm: [u8; 32],
    schedule: &FlowStepSchedule,
    enc_seed: &[u8; 32],
) -> (
    FlowOrderCiphertext,
    Box<[[i64; FLOW_DEGREE]; FLOW_RANK]>,
    Box<[[i64; FLOW_DEGREE]; FLOW_RANK]>,
    [i64; FLOW_DEGREE],
) {
    let a_hat = expand_flow_matrix_ntt(&epoch_key.matrix_seed);
    let mut r_o = zero_i64_vec();
    let mut e_1 = zero_i64_vec();
    let mut r_hat = zero_crt_vec();
    for i in 0..FLOW_RANK {
        r_o[i] = sample_short_poly(b"ssq/flow-curve/r_o/v1", enc_seed, i as u16);
        e_1[i] = sample_short_poly(b"ssq/flow-curve/e_1/v1", enc_seed, (FLOW_RANK + i) as u16);
        r_hat[i] = crt_ntt256(&signed_poly_to_crt(&r_o[i]));
    }
    let e_2 = sample_short_poly(b"ssq/flow-curve/e_2/v1", enc_seed, (2 * FLOW_RANK) as u16);

    // 25 matrix-vector NTT products: u_o = INTT(A_hat * r_hat) + e_1
    let mut u_comp = zero_u128_vec();
    for i in 0..FLOW_RANK {
        let row_hat = crt_ntt_dot(|j| &a_hat[i][j], &r_hat);
        let u_full = crt_poly_add(&crt_intt256(&row_hat), &signed_poly_to_crt(&e_1[i]));
        for c in 0..FLOW_DEGREE {
            u_comp[i][c] = compress_crt_coeff(u_full[c], FLOW_NU_U);
        }
    }

    // 26th NTT product: w_o = INTT(<b_agg_hat, r_hat>) + e_2 + Delta * delta_o
    let mut b_dot_r_hat = [[0u64; 2]; FLOW_DEGREE];
    for j in 0..FLOW_RANK {
        crt_ntt_pointwise_mul_acc(&mut b_dot_r_hat, &epoch_key.b_agg[j], &r_hat[j]);
    }
    let w_base = crt_poly_add(&crt_intt256(&b_dot_r_hat), &signed_poly_to_crt(&e_2));
    let w_full = crt_poly_add(&w_base, &schedule.scaled_crt_poly());
    let mut w_comp = [0u128; FLOW_DEGREE];
    for c in 0..FLOW_DEGREE {
        w_comp[c] = compress_crt_coeff(w_full[c], FLOW_NU_W);
    }

    let ct = FlowOrderCiphertext {
        escrow_note_cm,
        venue_id,
        u_compressed: pack_u_compressed(&u_comp),
        w_compressed: pack_w_compressed(&w_comp),
    };
    (ct, r_o, e_1, e_2)
}

/// **26-NTT `Pool5Spend` Witness/Check Helper** (`PanZk.Pool.FlowCurve.FlowOrderNttSat`).
///
/// Evaluates in NTT domain the **26 NTT products** (`25` matrix-row NTT products `\hat{A}_i \cdot \hat{r}_o`
/// + `1` inner-product NTT `\langle \hat{b}_{agg}, \hat{r}_o \rangle`) tying the funded `DRGPOOL5`
/// escrow note `ct.escrow_note_cm` to `(u_o, w_o)` with short `(r_o, \tilde{e}_1, \tilde{e}_2)`.
pub fn verify_flow_order_ntt_relation(
    epoch_key: &FlowEpochKey,
    ct: &FlowOrderCiphertext,
    witness: &FlowOrderWitness,
) -> Result<(), FlowError> {
    // 1. Check DRGPOOL5 note commitment, app_tag binding, and funded collateral cover.
    if witness.escrow_note.commitment() != ct.escrow_note_cm {
        return Err(FlowError::EscrowCommitmentMismatch);
    }
    let buy_max = witness
        .schedule
        .max_buy_lots()
        .ok_or(FlowError::AggregateVolumeOverflow)?;
    let sell_max = witness
        .schedule
        .max_sell_lots()
        .ok_or(FlowError::AggregateVolumeOverflow)?;
    if buy_max == 0 && sell_max == 0 {
        return Err(FlowError::ZeroQuantity);
    }
    let expected_tag = flow_escrow_app_tag(
        &ct.venue_id,
        &escrow_terms(&witness.schedule, witness.payee.as_ref())?,
        witness.collateral_per_lot,
    );
    if witness.escrow_note.app_tag != expected_tag {
        return Err(FlowError::EscrowCommitmentMismatch);
    }
    let need = buy_max
        .max(sell_max)
        .checked_mul(witness.collateral_per_lot)
        .ok_or(FlowError::AggregateVolumeOverflow)?;
    if witness.escrow_note.amount < need {
        return Err(FlowError::InsufficientEscrowCollateral {
            have: witness.escrow_note.amount,
            need,
        });
    }

    check_flow_ntt_products(epoch_key, ct, &witness.r_o, &witness.schedule)
}

/// The `FLOW_RANK + 1` (`26`) products alone: that `(u_o, w_o)` is the ciphertext of `schedule` under `epoch_key` with the short `r_o`, within
/// the bounds that compression leaves. What the escrow has to be is the caller's to check.
pub(super) fn check_flow_ntt_products(
    epoch_key: &FlowEpochKey,
    ct: &FlowOrderCiphertext,
    r_o: &[[i64; FLOW_DEGREE]; FLOW_RANK],
    schedule: &FlowStepSchedule,
) -> Result<(), FlowError> {
    // The infinity norm ||r_o||_inf <= 4.
    for row in r_o {
        if row.iter().any(|&v| v.unsigned_abs() > FLOW_SHORT_BOUND as u64) {
            return Err(FlowError::WitnessNormExceeded);
        }
    }

    // r_o in the NTT domain, and the 26 NTT products:
    //    - Products 0..25: y_hat[i] = sum_j A_hat[i][j] * r_hat[j]
    //    - Product 25:     z_hat    = sum_j b_agg[j] * r_hat[j]
    let a_hat = expand_flow_matrix_ntt(&epoch_key.matrix_seed);
    let mut r_hat = zero_crt_vec();
    for j in 0..FLOW_RANK {
        r_hat[j] = crt_ntt256(&signed_poly_to_crt(&r_o[j]));
    }

    let u_decomp = ct.decompress_u()?;
    let w_decomp = ct.decompress_w()?;

    for i in 0..FLOW_RANK {
        let prod_u_hat = crt_ntt_dot(|j| &a_hat[i][j], &r_hat);
        let a_mul_r = crt_intt256(&prod_u_hat);
        let tilde_e1 = crt_poly_sub(&u_decomp[i], &a_mul_r);
        for c in 0..FLOW_DEGREE {
            if crt_reconstruct_centered(tilde_e1[c]).abs() > FLOW_EFF_U_ERR_BOUND {
                return Err(FlowError::NttRelationFailed);
            }
        }
    }

    let mut prod_w_hat = [[0u64; 2]; FLOW_DEGREE];
    for j in 0..FLOW_RANK {
        crt_ntt_pointwise_mul_acc(&mut prod_w_hat, &epoch_key.b_agg[j], &r_hat[j]);
    }
    let b_dot_r = crt_intt256(&prod_w_hat);
    let w_minus_br = crt_poly_sub(&w_decomp, &b_dot_r);
    let tilde_e2 = crt_poly_sub(&w_minus_br, &schedule.scaled_crt_poly());
    for c in 0..FLOW_DEGREE {
        if crt_reconstruct_centered(tilde_e2[c]).abs() > FLOW_EFF_W_ERR_BOUND {
            return Err(FlowError::NttRelationFailed);
        }
    }
    Ok(())
}

// ============================================================================
// 5. Homomorphic Batch Aggregation (`1,000+` Orders in `< 0.2 ms`)
// ============================================================================

/// Homomorphically summed batch ciphertext `(U, W) = (\sum_o u_o, \sum_o w_o)` in `R_{Q0} x R_{Q1}`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlowBatchAggregate {
    pub venue_id: [u8; 32],
    pub order_count: u32,
    pub u_sum: [CrtPoly; FLOW_RANK],
    pub w_sum: CrtPoly,
}

impl FlowBatchAggregate {
    pub fn batch_u_digest(&self) -> [u8; 32] {
        let mut hash = TurboShake256::new(0x1f);
        hash.absorb(b"ssq/flow-curve/batch-u/v1");
        hash.absorb(&self.venue_id);
        let mut bytes = [0; FLOW_DEGREE * 16];
        for poly in &self.u_sum {
            for (out, x) in bytes.chunks_exact_mut(8).zip(poly.as_flattened()) {
                out.copy_from_slice(&x.to_le_bytes());
            }
            hash.absorb(&bytes);
        }
        let mut digest = [0; 32];
        hash.squeeze(&mut digest);
        digest
    }

    pub const WIRE_BYTES: usize = 8 + 32 + 4 + (FLOW_RANK + 1) * FLOW_DEGREE * 16;

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(Self::WIRE_BYTES);
        out.extend_from_slice(b"FLOWAGG1");
        out.extend_from_slice(&self.venue_id);
        out.extend_from_slice(&self.order_count.to_le_bytes());
        for poly in &self.u_sum {
            for coeff in poly {
                out.extend_from_slice(&coeff[0].to_le_bytes());
                out.extend_from_slice(&coeff[1].to_le_bytes());
            }
        }
        for coeff in &self.w_sum {
            out.extend_from_slice(&coeff[0].to_le_bytes());
            out.extend_from_slice(&coeff[1].to_le_bytes());
        }
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, FlowError> {
        if bytes.len() != Self::WIRE_BYTES || &bytes[..8] != b"FLOWAGG1" {
            return Err(FlowError::MalformedWireBytes);
        }
        let venue_id: [u8; 32] = bytes[8..40].try_into().unwrap();
        let order_count = u32::from_le_bytes(bytes[40..44].try_into().unwrap());
        let mut at = 44usize;
        let mut u_sum = [[[[0u64; 2]; FLOW_DEGREE]; FLOW_RANK]; 1][0];
        for poly in &mut u_sum {
            for coeff in poly.iter_mut() {
                let c0 = u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
                let c1 = u64::from_le_bytes(bytes[at + 8..at + 16].try_into().unwrap());
                if c0 >= Q0 || c1 >= Q1 {
                    return Err(FlowError::NonCanonicalResidue);
                }
                *coeff = [c0, c1];
                at += 16;
            }
        }
        let mut w_sum = [[0u64; 2]; FLOW_DEGREE];
        for coeff in &mut w_sum {
            let c0 = u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
            let c1 = u64::from_le_bytes(bytes[at + 8..at + 16].try_into().unwrap());
            if c0 >= Q0 || c1 >= Q1 {
                return Err(FlowError::NonCanonicalResidue);
            }
            *coeff = [c0, c1];
            at += 16;
        }
        Ok(Self {
            venue_id,
            order_count,
            u_sum,
            w_sum,
        })
    }
}

/// Streaming sum of compressed orders. Only the coefficient sums survive a push.
pub struct FlowBatchAccumulator {
    venue: Option<[u8; 32]>,
    count: u32,
    u: Box<[[u128; FLOW_DEGREE]; FLOW_RANK]>,
    w: [u128; FLOW_DEGREE],
}

impl Default for FlowBatchAccumulator {
    fn default() -> Self {
        Self::new()
    }
}

impl FlowBatchAccumulator {
    /// The first accepted order fixes the venue. An empty stream has the zero venue.
    pub fn new() -> Self {
        Self { venue: None, count: 0, u: zero_u128_vec(), w: [0; FLOW_DEGREE] }
    }

    /// Reject a different venue or malformed buffer before changing either sum.
    pub fn push(&mut self, ct: &FlowOrderCiphertext) -> Result<(), FlowError> {
        if self.venue.is_some_and(|venue| venue != ct.venue_id) {
            return Err(FlowError::VenueMismatch);
        }
        if ct.u_compressed.len() != FLOW_U_COMPRESSED_BYTES
            || ct.w_compressed.len() != FLOW_W_COMPRESSED_BYTES
        {
            return Err(FlowError::MalformedCiphertext);
        }
        let count = self.count.checked_add(1).ok_or(FlowError::InvalidParameters)?;
        // A reduced sum is < Q < 2^122. Another 65,536 terms add < 2^122.
        // Reduction by Q preserves both residues, even before restoring the dropped bits.
        if self.count != 0 && self.count % 65_536 == 0 {
            for x in self.u.iter_mut().flatten().chain(&mut self.w) {
                *x %= FLOW_MODULUS_Q;
            }
        }
        accumulate_u_compressed(&mut self.u, &ct.u_compressed);
        accumulate_w_compressed(&mut self.w, &ct.w_compressed);
        self.venue = Some(ct.venue_id);
        self.count = count;
        Ok(())
    }

    /// Confirm the caller's order count and restore the scale in each CRT component.
    pub fn finish(self, count: u32) -> Result<FlowBatchAggregate, FlowError> {
        if count != self.count {
            return Err(FlowError::InvalidParameters);
        }
        // Apply the scale to both halves separately. A Shoup multiplier
        // accepts any one-word input: rounding its factor down changes the
        // quotient by less than one, and the lazy result is below 2q.
        fn scaled<const SHIFT: u32>(x: u128) -> [u64; 2] {
            fn limb<const Q: u64, const SHIFT: u32>(x: u128) -> u64 {
                let lo = const { make_factor(1 << SHIFT, Q) };
                let hi = const { make_factor(((1u128 << (64 + SHIFT)) % Q as u128) as u64, Q) };
                add_mod(mul_shoup(lo, x as u64, Q), mul_shoup(hi, (x >> 64) as u64, Q), Q)
            }
            [limb::<Q0, SHIFT>(x), limb::<Q1, SHIFT>(x)]
        }
        let mut u_sum = zero_crt_vec();
        for (out, &x) in u_sum.iter_mut().flatten().zip(self.u.iter().flatten()) {
            *out = scaled::<FLOW_NU_U>(x);
        }
        Ok(FlowBatchAggregate {
            venue_id: self.venue.unwrap_or_default(),
            order_count: count,
            u_sum: *u_sum,
            w_sum: self.w.map(scaled::<FLOW_NU_W>),
        })
    }
}

/// Checked summation, including the specified venue for an empty batch.
pub fn try_sum_flow_batch(
    venue_id: [u8; 32],
    orders: &[FlowOrderCiphertext],
) -> Result<FlowBatchAggregate, FlowError> {
    let mut sum = FlowBatchAccumulator::new();
    sum.venue = Some(venue_id);
    for order in orders {
        sum.push(order)?;
    }
    sum.finish(u32::try_from(orders.len()).map_err(|_| FlowError::InvalidParameters)?)
}

/// Homomorphically sum a slice of [`FlowOrderCiphertext`]s into one [`FlowBatchAggregate`].
pub fn sum_flow_batch(orders: &[FlowOrderCiphertext]) -> FlowBatchAggregate {
    let venue_id = orders.first().map_or([0u8; 32], |o| o.venue_id);
    try_sum_flow_batch(venue_id, orders).expect("well-formed flow batch ciphertexts")
}

// ============================================================================
// 6. 1-Round Linear V3S Dealing, `> 2/3` Backup Shares & `4 kB` Partial Decrypt
// ============================================================================

/// Validator's `4,096 B` partial decryption share `d_i = s_i^T U + e_{hint, i}` for an entire batch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlowBatchShare {
    pub seat: u16,
    pub log_seq: u64,
    pub venue_id: [u8; 32],
    /// `256 * 2 * 8 = 4,096 B` exact CRT polynomial `d_i \in R_{Q0} \times R_{Q1}`.
    pub d_share: CrtPoly,
    /// `64 B` validator authentication signature over `(venue_id, log_seq, seat, d_share)`.
    pub signature: [u8; 64],
}

impl FlowBatchShare {
    pub const WIRE_BYTES: usize = 8 + 2 + 8 + 32 + FLOW_BATCH_SHARE_PAYLOAD_BYTES + 64;

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(Self::WIRE_BYTES);
        out.extend_from_slice(b"FLOWSHR1");
        out.extend_from_slice(&self.seat.to_le_bytes());
        out.extend_from_slice(&self.log_seq.to_le_bytes());
        out.extend_from_slice(&self.venue_id);
        for coeff in &self.d_share {
            out.extend_from_slice(&coeff[0].to_le_bytes());
            out.extend_from_slice(&coeff[1].to_le_bytes());
        }
        out.extend_from_slice(&self.signature);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, FlowError> {
        if bytes.len() != Self::WIRE_BYTES || &bytes[..8] != b"FLOWSHR1" {
            return Err(FlowError::MalformedWireBytes);
        }
        let seat = u16::from_le_bytes(bytes[8..10].try_into().unwrap());
        let log_seq = u64::from_le_bytes(bytes[10..18].try_into().unwrap());
        let venue_id: [u8; 32] = bytes[18..50].try_into().unwrap();
        let mut at = 50usize;
        let mut d_share = [[0u64; 2]; FLOW_DEGREE];
        for coeff in &mut d_share {
            let c0 = u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
            let c1 = u64::from_le_bytes(bytes[at + 8..at + 16].try_into().unwrap());
            if c0 >= Q0 || c1 >= Q1 {
                return Err(FlowError::NonCanonicalResidue);
            }
            *coeff = [c0, c1];
            at += 16;
        }
        let signature: [u8; 64] = bytes[at..at + 64].try_into().unwrap();
        Ok(Self {
            seat,
            log_seq,
            venue_id,
            d_share,
            signature,
        })
    }
}

/// Reconstructed prefix-summed cumulative buy demand & sell supply curve by price tick (`0..128`),
/// ready for `DarkLadder` and `ScoringDealer` (`0` individual orders ever decrypted).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AggregateExcessDemand {
    pub venue_id: [u8; 32],
    pub log_seq: u64,
    /// Monotonically non-increasing cumulative buy demand `D(t) = \sum_{j = t..128} buy_step[j]`.
    pub buy_demand_by_tick: [u64; FLOW_TICKS],
    /// Monotonically non-decreasing cumulative sell supply `S(t) = \sum_{j = 0..=t} sell_step[j]`.
    pub sell_supply_by_tick: [u64; FLOW_TICKS],
}

impl AggregateExcessDemand {
    pub const WIRE_BYTES: usize = 8 + 32 + 8 + FLOW_TICKS * 8 * 2;

    /// Net excess demand `D(tick) - S(tick)` (monotonically non-increasing across `0..128`).
    #[inline]
    pub fn excess_demand_at(&self, tick: usize) -> i128 {
        (self.buy_demand_by_tick[tick] as i128) - (self.sell_supply_by_tick[tick] as i128)
    }

    /// Matched volume `min(D(tick), S(tick))` clearable at uniform price `tick`.
    #[inline]
    pub fn clearable_volume_at(&self, tick: usize) -> u64 {
        self.buy_demand_by_tick[tick].min(self.sell_supply_by_tick[tick])
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(Self::WIRE_BYTES);
        out.extend_from_slice(b"FLOWDEM1");
        out.extend_from_slice(&self.venue_id);
        out.extend_from_slice(&self.log_seq.to_le_bytes());
        for &b in &self.buy_demand_by_tick {
            out.extend_from_slice(&b.to_le_bytes());
        }
        for &s in &self.sell_supply_by_tick {
            out.extend_from_slice(&s.to_le_bytes());
        }
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, FlowError> {
        if bytes.len() != Self::WIRE_BYTES || &bytes[..8] != b"FLOWDEM1" {
            return Err(FlowError::MalformedWireBytes);
        }
        let venue_id: [u8; 32] = bytes[8..40].try_into().unwrap();
        let log_seq = u64::from_le_bytes(bytes[40..48].try_into().unwrap());
        let mut at = 48usize;
        let mut buy_demand_by_tick = [0u64; FLOW_TICKS];
        for b in &mut buy_demand_by_tick {
            *b = u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
            at += 8;
        }
        let mut sell_supply_by_tick = [0u64; FLOW_TICKS];
        for s in &mut sell_supply_by_tick {
            *s = u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
            at += 8;
        }
        Ok(Self {
            venue_id,
            log_seq,
            buy_demand_by_tick,
            sell_supply_by_tick,
        })
    }
}

/// Public V3S linear-projection shortness certificate (`v_0 = R z + y`, `||v_0||_2^2 <= B_v3s^2`)
/// verifying a dealer's Module-LWE secret `(s^{(m)}, e_{pk}^{(m)})` is short.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlowV3sShortnessCert {
    pub dealer_seat: u16,
    pub b_dealer_ntt: [CrtPoly; FLOW_RANK],
    pub projection_v0: [i64; 64],
}

/// Heap-allocated zeroizing wrapper for a dealer's short secret opening `(s^{(m)} || e^{(m)})`.
pub(super) struct DealerOpening(Box<[[i64; FLOW_DEGREE]; 2 * FLOW_RANK]>);

impl core::ops::Deref for DealerOpening {
    type Target = [[i64; FLOW_DEGREE]; 2 * FLOW_RANK];
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl Drop for DealerOpening {
    fn drop(&mut self) {
        for row in self.0.iter_mut() {
            row.zeroize();
        }
    }
}

impl FlowV3sShortnessCert {
    /// Max Euclidean norm squared for `64` ternary projections of `2 * FLOW_RANK * 256` CBD_4
    /// coords blinded by `y` (`||y||_inf <= 256`).
    pub const MAX_PROJ_NORM_SQ: u128 = {
        let max_row =
            2 * (FLOW_RANK as u128) * (FLOW_DEGREE as u128) * (FLOW_SHORT_BOUND as u128) + 256;
        64 * max_row * max_row
    };

    pub(super) fn projection_matrix(&self, seed: &[u8; 32]) -> Vec<u8> {
        let mut r = vec![0; 64 * FLOW_RANK * 2 * FLOW_DEGREE / 4];
        shake256_xof(&[b"ssq/flow-curve/v3s-R/v1", seed, &self.dealer_seat.to_le_bytes()], &mut r);
        r
    }

    pub(super) fn valid_public(&self, expected_b: &[CrtPoly; FLOW_RANK]) -> bool {
        let norm = self.projection_v0.iter().try_fold(0u128, |acc, v| {
            acc.checked_add(u128::from(v.unsigned_abs()).pow(2))
        });
        &self.b_dealer_ntt == expected_b && norm.is_some_and(|n| n > 0 && n <= Self::MAX_PROJ_NORM_SQ)
            && expected_b.iter().flatten().all(|v| v[0] < Q0 && v[1] < Q1)
    }

    /// Check and retain the small opening only on the prover.
    pub(super) fn opening(&self, matrix_seed: &[u8; 32], expected_b: &[CrtPoly; FLOW_RANK], dealer: &FlowSeatSecret)
        -> Option<DealerOpening> {
        if self.dealer_seat != dealer.seat || !self.valid_public(expected_b) { return None; }
        let a = expand_flow_matrix_ntt(matrix_seed);
        let boxed: Box<[[i64; FLOW_DEGREE]; 2 * FLOW_RANK]> = vec![[0i64; FLOW_DEGREE]; 2 * FLOW_RANK]
            .into_boxed_slice()
            .try_into()
            .ok()
            .expect("2 * FLOW_RANK length");
        let mut coordinates = DealerOpening(boxed);
        for i in 0..FLOW_RANK {
            let az = crt_ntt_dot(|j| &a[j][i], &dealer.s_additive_ntt);
            let error = crt_poly_sub(&expected_b[i], &az);
            for (idx, poly) in [(i, &dealer.s_additive_ntt[i]), (FLOW_RANK + i, &error)] {
                for (dst, x) in coordinates.0[idx].iter_mut().zip(crt_intt256(poly)) {
                    let n = crt_reconstruct_centered(x);
                    if n.unsigned_abs() > FLOW_SHORT_BOUND as u128 { return None; }
                    *dst = n as i64;
                }
            }
        }
        let r = self.projection_matrix(matrix_seed);
        self.projection_v0.iter().zip(r.chunks_exact(FLOW_RANK * 2 * FLOW_DEGREE / 4)).all(|(&v, row)| {
            let projected = coordinates.0.iter().flatten().enumerate().map(|(i, &z)| {
                match row[i / 4] >> (2 * (i % 4)) & 3 { 1 => z, 2 => -z, _ => 0 }
            }).sum::<i64>();
            i8::try_from(v - projected).is_ok()
        }).then_some(coordinates)
    }

    pub fn verify_opening(&self, seed: &[u8; 32], expected_b: &[CrtPoly; FLOW_RANK], dealer: &FlowSeatSecret) -> bool {
        self.opening(seed, expected_b, dealer).is_some()
    }
}

/// Replicated PRSS term `(seed_A, z_A(alpha_seat))` for non-interactive degree-`2f` Hint-MLWE
/// flood generation (`Z_A(0) = 1`, `Z_A(alpha_a) = 0` for all `a \in A`).
#[derive(Clone)]
pub(super) struct PrssTerm {
    pub(super) seed: [u8; 32],
    pub(super) z_at_seat: [u64; 2],
}

impl Drop for PrssTerm {
    fn drop(&mut self) {
        self.seed.zeroize();
        self.z_at_seat.zeroize();
    }
}

/// Maximum number of per-epoch Shamir slot-pad entries stored in a `FlowHintSlabShare`.
pub const FLOW_MAX_HINT_SLOTS: u32 = 1 << 20;

/// Pre-dealt rolling slab of degree-`2f` Hint-MLWE flood shares for large committees (`N > 10`).
#[derive(Clone)]
pub struct FlowHintSlabShare {
    pub first_log_seq: u64,
    pub hint_evals: Vec<CrtPoly>,
}

impl Drop for FlowHintSlabShare {
    fn drop(&mut self) {
        for poly in &mut self.hint_evals {
            for c in poly {
                c.zeroize();
            }
        }
    }
}

/// Non-interactive `(f + 1)`-threshold CDI05 outer context lock share for Two-Tier
/// `Commit-with-Vote` share escrow (Boneh–Bünz–Nayak–Rotem–Shoup `2025/279`, Section 6.1).
#[derive(Clone)]
pub(super) struct FlowEscrowShare {
    pub(super) outer_threshold: u16,
    pub(super) own_dealer_seed: [u8; 32],
    pub(super) subset_z_at_seat: Vec<[u64; 2]>,
    pub(super) voter_subset_seeds: Vec<Vec<[u8; 32]>>,
}

impl Drop for FlowEscrowShare {
    fn drop(&mut self) {
        self.own_dealer_seed.zeroize();
        for z in &mut self.subset_z_at_seat {
            z.zeroize();
        }
        for row in &mut self.voter_subset_seeds {
            for seed in row {
                seed.zeroize();
            }
        }
    }
}

/// Per-validator secret key share from 1-round linear V3S dealing + degree-`2f` backup shares.
#[derive(Clone)]
pub struct FlowSeatSecret {
    pub(super) releases: std::sync::Arc<std::sync::Mutex<std::collections::BTreeMap<([u8; 32], u64), [u8; 32]>>>,
    pub seat: u16,
    pub num_seats: u16,
    pub threshold: u16,
    /// Degree-`2f` Shamir evaluation `\hat{S}(\alpha_{seat})` in NTT form (`S(0) = s`). It has 100 kB, and so has the next: a secret is moved on the stacks of threads.
    pub(super) s_shamir_ntt: Box<[CrtPoly; FLOW_RANK]>,
    /// Seat's own additive short secret `\hat{s}_{seat}^{add}` in NTT form (`\sum_i s_i^{add} = s`).
    pub(super) s_additive_ntt: Box<[CrtPoly; FLOW_RANK]>,
    /// Degree-`2f` backup shares `\hat{P}_k(\alpha_{seat})` received from every dealer `k < N`
    /// (`P_k(0) = s_k^{add}`), enabling `> 2/3` quorum dropout recovery with integer weight `1`.
    pub(super) backup_from_dealer_ntt: Vec<[CrtPoly; FLOW_RANK]>,
    /// Local flood seed for quorum-folded additive partial decryption (`N` up to `2,048+`).
    pub(super) local_flood_seed: [u8; 32],
    /// Non-interactive CDI05 PRSS terms when `\binom{N}{t-1} <= 252` (`N <= 10`, unlimited `log_seq`).
    pub(super) prss_terms: Vec<PrssTerm>,
    /// Rolling pre-dealt degree-`2f` hint slab shares for non-interactive `partial_decrypt` at large `N`.
    pub(super) hint_slab: Option<FlowHintSlabShare>,
    /// Validator signing secret (`Ed25519` seed under `feature = "full"`, domain MAC key otherwise).
    pub(super) signing_secret: [u8; 32],
    /// Optional `(f + 1)`-threshold CDI05 outer context escrow share (`N <= 12`).
    pub(super) escrow: Option<FlowEscrowShare>,
}

impl Drop for FlowSeatSecret {
    fn drop(&mut self) {
        for poly in self.s_shamir_ntt.iter_mut() {
            for c in poly {
                c.zeroize();
            }
        }
        for poly in self.s_additive_ntt.iter_mut() {
            for c in poly {
                c.zeroize();
            }
        }
        for dealer in &mut self.backup_from_dealer_ntt {
            for poly in dealer {
                for c in poly {
                    c.zeroize();
                }
            }
        }
        self.local_flood_seed.zeroize();
        self.signing_secret.zeroize();
    }
}

/// Complete output of a 1-round linear V3S epoch key dealing across `n` validator seats.
pub struct FlowKeyDeal {
    pub epoch_key: FlowEpochKey,
    pub seat_secrets: Vec<FlowSeatSecret>,
    pub v3s_certs: Vec<FlowV3sShortnessCert>,
}

/// Domain-separated signing message for [`FlowBatchShare`].
pub fn flow_share_signing_message(
    venue_id: &[u8; 32],
    log_seq: u64,
    seat: u16,
    d_share: &CrtPoly,
) -> [u8; 32] {
    let mut ts = TurboShake256::new(0x1F);
    ts.absorb(b"ssq/flow-curve/batch-share-sig/v1");
    ts.absorb(venue_id);
    ts.absorb(&log_seq.to_le_bytes());
    ts.absorb(&seat.to_le_bytes());
    for coeff in d_share {
        ts.absorb(&coeff[0].to_le_bytes());
        ts.absorb(&coeff[1].to_le_bytes());
    }
    let mut out = [0u8; 32];
    ts.squeeze(&mut out);
    out
}

pub(super) fn derive_seat_pubkey_and_sign(signing_secret: &[u8; 32], msg: Option<&[u8; 32]>) -> ([u8; 32], [u8; 64]) {
    #[cfg(feature = "full")]
    {
        use ed25519_dalek::{Signer as _, SigningKey};
        let sk = SigningKey::from_bytes(signing_secret);
        let pk = sk.verifying_key().to_bytes();
        let sig = match msg {
            Some(m) => sk.sign(m).to_bytes(),
            None => [0u8; 64],
        };
        (pk, sig)
    }
    #[cfg(not(feature = "full"))]
    {
        // Freestanding WASM deterministic authenticator fallback when ed25519-dalek is disabled.
        let mut pk = [0u8; 32];
        shake256_xof(&[b"ssq/flow-curve/wasm-pk/v1", signing_secret], &mut pk);
        let mut sig = [0u8; 64];
        if let Some(m) = msg {
            shake256_xof(&[b"ssq/flow-curve/wasm-sig/v1", &pk, m], &mut sig);
        }
        (pk, sig)
    }
}

pub(super) fn verify_seat_signature(pubkey: &[u8; 32], msg: &[u8; 32], signature: &[u8; 64]) -> bool {
    if *pubkey == [0u8; 32] {
        return false;
    }
    #[cfg(feature = "full")]
    {
        use ed25519_dalek::{Signature, VerifyingKey};
        let Ok(vk) = VerifyingKey::from_bytes(pubkey) else {
            return false;
        };
        let sig = Signature::from_bytes(signature);
        vk.verify_strict(msg, &sig).is_ok()
    }
    #[cfg(not(feature = "full"))]
    {
        let mut expected = [0u8; 64];
        shake256_xof(&[b"ssq/flow-curve/wasm-sig/v1", pubkey, msg], &mut expected);
        &expected == signature
    }
}

/// Evaluate a degree-`<= deg` CRT polynomial `coeffs[0..=deg]` at `x = alpha` (`alpha >= 1`).
#[inline]
pub(super) fn eval_shamir_crt(coeffs: &[[u64; 2]], alpha: u64) -> [u64; 2] {
    let mut acc0 = 0u64;
    let mut acc1 = 0u64;
    for c in coeffs.iter().rev() {
        acc0 = add_mod(mul_mod(acc0, alpha, Q0), c[0], Q0);
        acc1 = add_mod(mul_mod(acc1, alpha, Q1), c[1], Q1);
    }
    [acc0, acc1]
}

/// Lagrange basis coefficients `\lambda_{T, i}` at `X = 0` over `F_{Q0}` and `F_{Q1}` for seat
/// abscissas `\alpha_s = s + 1`.
pub fn lagrange_at_zero_crt(seats: &[u16]) -> Vec<[u64; 2]> {
    seats
        .iter()
        .enumerate()
        .map(|(idx, &si)| {
            let xi0 = (si as u64) + 1;
            let xi1 = (si as u64) + 1;
            let (mut num0, mut den0) = (1u64, 1u64);
            let (mut num1, mut den1) = (1u64, 1u64);
            for (jdx, &sj) in seats.iter().enumerate() {
                if idx == jdx {
                    continue;
                }
                let xj = (sj as u64) + 1;
                num0 = mul_mod(num0, neg_mod(xj, Q0), Q0);
                den0 = mul_mod(den0, sub_mod(xi0, xj, Q0), Q0);
                num1 = mul_mod(num1, neg_mod(xj, Q1), Q1);
                den1 = mul_mod(den1, sub_mod(xi1, xj, Q1), Q1);
            }
            [
                mul_mod(num0, inv_mod_prime(den0, Q0), Q0),
                mul_mod(num1, inv_mod_prime(den1, Q1), Q1),
            ]
        })
        .collect()
}

/// Lagrange basis coefficients `\lambda_{T, i}(target_alpha)` over `F_{Q0} x F_{Q1}`.
pub(super) fn lagrange_at_point_crt(seats: &[u16], target_seat: u16) -> Vec<[u64; 2]> {
    let at = (target_seat as u64) + 1;
    seats
        .iter()
        .enumerate()
        .map(|(idx, &si)| {
            let xi = (si as u64) + 1;
            let (mut num0, mut den0) = (1u64, 1u64);
            let (mut num1, mut den1) = (1u64, 1u64);
            for (jdx, &sj) in seats.iter().enumerate() {
                if idx == jdx {
                    continue;
                }
                let xj = (sj as u64) + 1;
                num0 = mul_mod(num0, sub_mod(at, xj, Q0), Q0);
                den0 = mul_mod(den0, sub_mod(xi, xj, Q0), Q0);
                num1 = mul_mod(num1, sub_mod(at, xj, Q1), Q1);
                den1 = mul_mod(den1, sub_mod(xi, xj, Q1), Q1);
            }
            [
                mul_mod(num0, inv_mod_prime(den0, Q0), Q0),
                mul_mod(num1, inv_mod_prime(den1, Q1), Q1),
            ]
        })
        .collect()
}

pub(super) fn enumerate_combinations(n: usize, k: usize) -> Vec<Vec<usize>> {
    let mut result = Vec::new();
    if k > n {
        return result;
    }
    if k == 0 {
        result.push(Vec::new());
        return result;
    }
    let mut comb: Vec<usize> = (0..k).collect();
    loop {
        result.push(comb.clone());
        let mut i = k;
        while i > 0 && comb[i - 1] == n - k + (i - 1) {
            i -= 1;
        }
        if i == 0 {
            break;
        }
        comb[i - 1] += 1;
        for j in i..k {
            comb[j] = comb[j - 1] + 1;
        }
    }
    result
}

pub(super) fn binom_bounded(n: usize, k: usize, cap: usize) -> Option<usize> {
    if k > n {
        return Some(0);
    }
    let k = k.min(n - k);
    let mut res = 1usize;
    for i in 0..k {
        res = res.checked_mul(n - i)? / (i + 1);
        if res > cap {
            return None;
        }
    }
    Some(res)
}

impl FlowKeyDeal {
    /// Default `> 2/3` threshold `t = (2 * n) / 3 + 1` (`t = 2f + 1` at `n = 3f + 1`, resisting
    /// `2f = t - 1` colluding validators while remaining live with `f` offline validators).
    pub const fn default_supermajority_threshold(num_seats: usize) -> usize {
        (2 * num_seats) / 3 + 1
    }

    /// Default `(f + 1)` outer context escrow threshold paired with an inner `> 2/3` (`2f + 1`)
    /// `FlowEpochKey`, so `< f + 1` active corruptions learn `0` bits before a quorum seal forms
    /// while the `>= f + 1` online honest seats inside every `> 2/3` seal always suffice to open.
    pub const fn default_outer_escrow_threshold(num_seats: usize, inner_threshold: usize) -> usize {
        if num_seats <= 1 || inner_threshold <= 1 {
            return 1;
        }
        let f = num_seats.saturating_sub(inner_threshold);
        let cand = f + 1;
        let at_least_two = if cand < 2 { 2 } else { cand };
        if at_least_two < inner_threshold {
            at_least_two
        } else {
            inner_threshold
        }
    }

    /// Execute 1-round linear V3S key dealing + degree-`2f` backup sharing across `num_seats`
    /// validators (`threshold` seats required to decrypt, `1 <= threshold <= num_seats`).
    ///
    /// For `N <= 10` (`\binom{N}{t-1} <= 252`), embeds CDI05 PRSS seeds so non-interactive
    /// [`FlowSeatSecret::partial_decrypt`] works for ALL `2^64` `log_seq` values and ANY
    /// `threshold`-subset of seats; for `N > 10`, pre-deals a rolling hint slab of
    /// `hint_slab_len` slots (`first_log_seq .. first_log_seq + hint_slab_len`) AND supports
    /// unlimited `log_seq` values via [`FlowSeatSecret::partial_decrypt_for_quorum`].
    pub fn deal_seeded(
        master_seed: [u8; 32],
        num_seats: usize,
        threshold: usize,
        first_log_seq: u64,
        hint_slab_len: usize,
    ) -> Result<Self, FlowError> {
        if num_seats == 0 || num_seats > 2048 || threshold == 0 || threshold > num_seats {
            return Err(FlowError::InvalidParameters);
        }
        let deg = threshold - 1;
        let mut matrix_seed = [0u8; 32];
        shake256_xof(&[b"ssq/flow-curve/matrix-seed/v1", &master_seed], &mut matrix_seed);
        let a_hat = expand_flow_matrix_ntt(&matrix_seed);

        let mut b_agg = zero_crt_vec();
        let mut s_shamir_per_seat =
            vec![[[[[0u64; 2]; FLOW_DEGREE]; FLOW_RANK]; 1][0]; num_seats];
        let mut s_additive_per_seat =
            vec![[[[[0u64; 2]; FLOW_DEGREE]; FLOW_RANK]; 1][0]; num_seats];
        let mut backup_grid =
            vec![vec![[[[[0u64; 2]; FLOW_DEGREE]; FLOW_RANK]; 1][0]; num_seats]; num_seats];
        let mut v3s_certs = Vec::with_capacity(num_seats);

        let mask61 = (1u64 << 61) - 1;
        for m in 0..num_seats {
            let mut dealer_seed = [0u8; 32];
            shake256_xof(
                &[
                    b"ssq/flow-curve/dealer/v1",
                    &master_seed,
                    &(m as u16).to_le_bytes(),
                ],
                &mut dealer_seed,
            );

            let mut s_m_raw = zero_i64_vec();
            let mut s_m_ntt = zero_crt_vec();
            let mut e_m_raw = zero_i64_vec();
            let mut e_m_ntt = zero_crt_vec();
            for r in 0..FLOW_RANK {
                s_m_raw[r] = sample_short_poly(b"ssq/flow-curve/deal-s/v1", &dealer_seed, r as u16);
                e_m_raw[r] =
                    sample_short_poly(b"ssq/flow-curve/deal-e/v1", &dealer_seed, (FLOW_RANK + r) as u16);
                s_m_ntt[r] = crt_ntt256(&signed_poly_to_crt(&s_m_raw[r]));
                e_m_ntt[r] = crt_ntt256(&signed_poly_to_crt(&e_m_raw[r]));
            }
            s_additive_per_seat[m] = *s_m_ntt;

            // Public contribution \hat{b}^{(m)} = \hat{A}^T \hat{s}^{(m)} + \hat{e}_{pk}^{(m)}
            let mut b_m_ntt = zero_crt_vec();
            for i in 0..FLOW_RANK {
                let acc = crt_ntt_dot(|j| &a_hat[j][i], &s_m_ntt);
                b_m_ntt[i] = crt_poly_add(&acc, &e_m_ntt[i]);
                b_agg[i] = crt_poly_add(&b_agg[i], &b_m_ntt[i]);
            }

            // V3S random ternary projection v_0 = R (s^{(m)} || e^{(m)}) + y
            let mut proj_buf = vec![0u8; 64 * FLOW_RANK * 2 * FLOW_DEGREE / 4];
            shake256_xof(
                &[
                    b"ssq/flow-curve/v3s-R/v1",
                    &matrix_seed,
                    &(m as u16).to_le_bytes(),
                ],
                &mut proj_buf,
            );
            let mut blind_buf = [0u8; 64];
            shake256_xof(&[b"ssq/flow-curve/v3s-y/v1", &dealer_seed], &mut blind_buf);
            let mut projection_v0 = [0i64; 64];
            let mut bit_cursor = 0usize;
            for (row_idx, out_v) in projection_v0.iter_mut().enumerate() {
                let mut sum = (blind_buf[row_idx] as i8) as i64;
                for src in [&*s_m_raw, &*e_m_raw] {
                    for poly in src {
                        for &val in poly {
                            let byte = proj_buf[bit_cursor / 4];
                            let crumb = (byte >> (2 * (bit_cursor % 4))) & 3;
                            bit_cursor += 1;
                            if crumb == 1 {
                                sum += val;
                            } else if crumb == 2 {
                                sum -= val;
                            }
                        }
                    }
                }
                *out_v = sum;
            }
            v3s_certs.push(FlowV3sShortnessCert {
                dealer_seat: m as u16,
                b_dealer_ntt: *b_m_ntt,
                projection_v0,
            });

            // Deal degree-`deg` (`2f`) Shamir backup shares P_m(X) in NTT form with P_m(0) = \hat{s}^{(m)}
            let mut ts = TurboShake256::new(0x1F);
            ts.absorb(b"ssq/flow-curve/backup-poly/v1");
            ts.absorb(&dealer_seed);
            let mut rand_buf = [0u8; 136];
            let mut buf_pos = rand_buf.len();
            let mut next_mod = |q: u64| -> u64 {
                loop {
                    if buf_pos + 8 > rand_buf.len() {
                        ts.squeeze(&mut rand_buf);
                        buf_pos = 0;
                    }
                    let v = u64::from_le_bytes(rand_buf[buf_pos..buf_pos + 8].try_into().unwrap()) & mask61;
                    buf_pos += 8;
                    if v < q {
                        return v;
                    }
                }
            };

            let mut poly_coeffs = vec![[0u64; 2]; deg + 1];
            for r in 0..FLOW_RANK {
                for c in 0..FLOW_DEGREE {
                    poly_coeffs[0] = s_m_ntt[r][c];
                    for d_idx in 1..=deg {
                        poly_coeffs[d_idx] = [next_mod(Q0), next_mod(Q1)];
                    }
                    for target in 0..num_seats {
                        let eval = eval_shamir_crt(&poly_coeffs, (target as u64) + 1);
                        backup_grid[target][m][r][c] = eval;
                        s_shamir_per_seat[target][r][c][0] =
                            add_mod(s_shamir_per_seat[target][r][c][0], eval[0], Q0);
                        s_shamir_per_seat[target][r][c][1] =
                            add_mod(s_shamir_per_seat[target][r][c][1], eval[1], Q1);
                    }
                }
            }
        }

        // Non-interactive Hint-MLWE flood setup:
        // - If C(n, deg) <= 252 (e.g. all n <= 10), construct exact CDI05 PRSS terms (works for any 2^64 log_seq!).
        // - Otherwise, pre-deal a rolling hint slab of degree-`deg` polynomials for `first_log_seq..+hint_slab_len`.
        let use_prss = binom_bounded(num_seats, deg, 252).is_some();
        let mut prss_per_seat: Vec<Vec<PrssTerm>> = (0..num_seats).map(|_| Vec::new()).collect();
        let mut slab_per_seat: Vec<Option<FlowHintSlabShare>> = vec![None; num_seats];

        if use_prss {
            let zero_sets = enumerate_combinations(num_seats, deg);
            for (comb_idx, a_set) in zero_sets.iter().enumerate() {
                let mut subset_seed = [0u8; 32];
                shake256_xof(
                    &[
                        b"ssq/flow-curve/prss-seed/v1",
                        &master_seed,
                        &(comb_idx as u32).to_le_bytes(),
                    ],
                    &mut subset_seed,
                );
                // Z_A(X) = \prod_{a \in A} (X - \alpha_a) / (0 - \alpha_a), so Z_A(0) = 1 and Z_A(\alpha_a) = 0 for a \in A.
                let (mut den0, mut den1) = (1u64, 1u64);
                for &a in a_set {
                    let alpha_a = (a as u64) + 1;
                    den0 = mul_mod(den0, neg_mod(alpha_a, Q0), Q0);
                    den1 = mul_mod(den1, neg_mod(alpha_a, Q1), Q1);
                }
                let inv_den0 = inv_mod_prime(den0, Q0);
                let inv_den1 = inv_mod_prime(den1, Q1);

                for i in 0..num_seats {
                    if a_set.contains(&i) {
                        continue; // Z_A(\alpha_i) == 0: seat i in A must NOT hold subset_seed!
                    }
                    let alpha_i = (i as u64) + 1;
                    let (mut num0, mut num1) = (1u64, 1u64);
                    for &a in a_set {
                        let alpha_a = (a as u64) + 1;
                        num0 = mul_mod(num0, sub_mod(alpha_i, alpha_a, Q0), Q0);
                        num1 = mul_mod(num1, sub_mod(alpha_i, alpha_a, Q1), Q1);
                    }
                    prss_per_seat[i].push(PrssTerm {
                        seed: subset_seed,
                        z_at_seat: [mul_mod(num0, inv_den0, Q0), mul_mod(num1, inv_den1, Q1)],
                    });
                }
            }
        } else if hint_slab_len > 0 {
            let mut per_seat_evals = vec![vec![[[0u64; 2]; FLOW_DEGREE]; hint_slab_len]; num_seats];
            let mut ts = TurboShake256::new(0x1F);
            ts.absorb(b"ssq/flow-curve/hint-slab/v1");
            ts.absorb(&master_seed);
            ts.absorb(&first_log_seq.to_le_bytes());
            let mut rand_buf = [0u8; 136];
            let mut buf_pos = rand_buf.len();
            let mut next_mod = |q: u64| -> u64 {
                loop {
                    if buf_pos + 8 > rand_buf.len() {
                        ts.squeeze(&mut rand_buf);
                        buf_pos = 0;
                    }
                    let v = u64::from_le_bytes(rand_buf[buf_pos..buf_pos + 8].try_into().unwrap()) & mask61;
                    buf_pos += 8;
                    if v < q {
                        return v;
                    }
                }
            };
            let mut poly_coeffs = vec![[0u64; 2]; deg + 1];
            let zero_venue = [0u8; 32];
            for slot in 0..hint_slab_len {
                let flood = sample_hint_flood_poly(
                    &master_seed,
                    &zero_venue,
                    first_log_seq + slot as u64,
                    &[0; 32],
                    0x534C_4142,
                );
                for c in 0..FLOW_DEGREE {
                    poly_coeffs[0] = i128_to_crt(flood[c]);
                    for d_idx in 1..=deg {
                        poly_coeffs[d_idx] = [next_mod(Q0), next_mod(Q1)];
                    }
                    for i in 0..num_seats {
                        per_seat_evals[i][slot][c] = eval_shamir_crt(&poly_coeffs, (i as u64) + 1);
                    }
                }
            }
            for (i, evals) in per_seat_evals.into_iter().enumerate() {
                slab_per_seat[i] = Some(FlowHintSlabShare {
                    first_log_seq,
                    hint_evals: evals,
                });
            }
        }

        let outer_t = Self::default_outer_escrow_threshold(num_seats, threshold);
        let outer_deg = outer_t.saturating_sub(1);
        let mut escrow_per_seat: Vec<Option<FlowEscrowShare>> = vec![None; num_seats];
        if binom_bounded(num_seats, outer_deg, 252).is_some() {
            let mut dealer_seeds = vec![[0u8; 32]; num_seats];
            for (k, ds) in dealer_seeds.iter_mut().enumerate() {
                shake256_xof(
                    &[
                        b"ssq/flow-escrow/dealer-seed/v1",
                        &master_seed,
                        &(k as u16).to_le_bytes(),
                    ],
                    ds,
                );
            }
            let outer_sets = enumerate_combinations(num_seats, outer_deg);
            let mut subset_z = vec![[0u64; 2]; outer_sets.len()];
            let mut per_seat_z: Vec<Vec<[u64; 2]>> = (0..num_seats).map(|_| Vec::new()).collect();
            let mut per_seat_indices: Vec<Vec<usize>> = (0..num_seats).map(|_| Vec::new()).collect();
            for (comb_idx, b_set) in outer_sets.iter().enumerate() {
                let (mut den0, mut den1) = (1u64, 1u64);
                for &b in b_set {
                    let alpha_b = (b as u64) + 1;
                    den0 = mul_mod(den0, neg_mod(alpha_b, Q0), Q0);
                    den1 = mul_mod(den1, neg_mod(alpha_b, Q1), Q1);
                }
                subset_z[comb_idx] = [inv_mod_prime(den0, Q0), inv_mod_prime(den1, Q1)];
                for i in 0..num_seats {
                    if b_set.contains(&i) {
                        continue;
                    }
                    let alpha_i = (i as u64) + 1;
                    let (mut num0, mut num1) = (1u64, 1u64);
                    for &b in b_set {
                        let alpha_b = (b as u64) + 1;
                        num0 = mul_mod(num0, sub_mod(alpha_i, alpha_b, Q0), Q0);
                        num1 = mul_mod(num1, sub_mod(alpha_i, alpha_b, Q1), Q1);
                    }
                    per_seat_z[i].push([
                        mul_mod(num0, subset_z[comb_idx][0], Q0),
                        mul_mod(num1, subset_z[comb_idx][1], Q1),
                    ]);
                    per_seat_indices[i].push(comb_idx);
                }
            }
            for i in 0..num_seats {
                let mut voter_subset_seeds = Vec::with_capacity(num_seats);
                for ds in &dealer_seeds {
                    let mut seeds_for_voter = Vec::with_capacity(per_seat_indices[i].len());
                    for &comb_idx in &per_seat_indices[i] {
                        let mut sub_seed = [0u8; 32];
                        shake256_xof(
                            &[
                                b"ssq/flow-escrow/cdi-sub/v1",
                                ds,
                                &(comb_idx as u32).to_le_bytes(),
                            ],
                            &mut sub_seed,
                        );
                        seeds_for_voter.push(sub_seed);
                    }
                    voter_subset_seeds.push(seeds_for_voter);
                }
                escrow_per_seat[i] = Some(FlowEscrowShare {
                    outer_threshold: outer_t as u16,
                    own_dealer_seed: dealer_seeds[i],
                    subset_z_at_seat: core::mem::take(&mut per_seat_z[i]),
                    voter_subset_seeds,
                });
            }
            for ds in &mut dealer_seeds {
                ds.zeroize();
            }
        }

        let mut seat_pubkeys = Vec::with_capacity(num_seats);
        let mut seat_secrets = Vec::with_capacity(num_seats);
        for i in 0..num_seats {
            let mut signing_secret = [0u8; 32];
            shake256_xof(
                &[
                    b"ssq/flow-curve/seat-sig-key/v1",
                    &master_seed,
                    &(i as u16).to_le_bytes(),
                ],
                &mut signing_secret,
            );
            let mut local_flood_seed = [0u8; 32];
            shake256_xof(
                &[
                    b"ssq/flow-curve/local-flood/v1",
                    &master_seed,
                    &(i as u16).to_le_bytes(),
                ],
                &mut local_flood_seed,
            );
            let (pk, _) = derive_seat_pubkey_and_sign(&signing_secret, None);
            seat_pubkeys.push(pk);
            seat_secrets.push(FlowSeatSecret {
                releases: Default::default(),
                seat: i as u16,
                num_seats: num_seats as u16,
                threshold: threshold as u16,
                s_shamir_ntt: Box::new(s_shamir_per_seat[i]),
                s_additive_ntt: Box::new(s_additive_per_seat[i]),
                backup_from_dealer_ntt: core::mem::take(&mut backup_grid[i]),
                local_flood_seed,
                prss_terms: core::mem::take(&mut prss_per_seat[i]),
                hint_slab: slab_per_seat[i].take(),
                signing_secret,
                escrow: escrow_per_seat[i].take(),
            });
        }

        let epoch_key = FlowEpochKey {
            matrix_seed,
            b_agg,
            threshold_weight: threshold as u64,
            seat_weights: vec![1u64; num_seats],
            seat_pubkeys,
        };
        Ok(Self {
            epoch_key,
            seat_secrets,
            v3s_certs,
        })
    }
}

impl FlowSeatSecret {
    /// The secret as its holder keeps it on disk. Legacy `FLOWSEC1` deals with pre-dealt pads return `None`.
    /// `FLOWSEC3` wire-ceremony shares serialize either PRSS terms (`N <= 10`) or Shamir slot-pad slabs (`11 <= N <= 128`).
    pub fn to_bytes(&self) -> Option<zeroize::Zeroizing<Vec<u8>>> {
        // FLOWSEC3 has only the aggregate Shamir evaluation. It can move to an unrelated roster.
        let shamir_only = self.backup_from_dealer_ntt.is_empty();
        if !shamir_only && self.hint_slab.is_some() {
            return None;
        }
        if shamir_only && self.hint_slab.is_some() && !self.prss_terms.is_empty() {
            return None;
        }
        let additive = if shamir_only { &[][..] } else { &self.s_additive_ntt[..] };
        let polys = FLOW_RANK + additive.len() + self.backup_from_dealer_ntt.len() * FLOW_RANK;
        let slab_extra = if shamir_only {
            self.hint_slab.as_ref().map_or(0, |s| 12 + s.hint_evals.len() * FLOW_DEGREE * 16)
        } else {
            0
        };
        let escrow_extra = self.escrow.as_ref().map_or(0, |e| {
            4 + 32 + e.subset_z_at_seat.len() * 16 + usize::from(self.num_seats) * e.subset_z_at_seat.len() * 32
        });
        let mut out = zeroize::Zeroizing::new(Vec::with_capacity(
            18 + polys * FLOW_DEGREE * 16 + 64 + self.prss_terms.len() * 48 + slab_extra + escrow_extra,
        ));
        out.extend_from_slice(if shamir_only { b"FLOWSEC3" } else if self.escrow.is_some() { b"FLOWSEC2" } else { b"FLOWSEC1" });
        for n in [self.seat, self.num_seats, self.threshold, self.backup_from_dealer_ntt.len() as u16, self.prss_terms.len() as u16] {
            out.extend_from_slice(&n.to_le_bytes());
        }
        for c in self.s_shamir_ntt.iter().chain(additive.iter()).chain(self.backup_from_dealer_ntt.iter().flatten()).flatten().flatten() {
            out.extend_from_slice(&c.to_le_bytes());
        }
        out.extend_from_slice(&self.local_flood_seed);
        out.extend_from_slice(&self.signing_secret);
        for t in &self.prss_terms {
            out.extend_from_slice(&t.seed);
            t.z_at_seat.iter().for_each(|z| out.extend_from_slice(&z.to_le_bytes()));
        }
        if shamir_only
            && let Some(slab) = &self.hint_slab
        {
            out.extend_from_slice(&slab.first_log_seq.to_le_bytes());
            out.extend_from_slice(&(slab.hint_evals.len() as u32).to_le_bytes());
            for c in slab.hint_evals.iter().flatten().flatten() {
                out.extend_from_slice(&c.to_le_bytes());
            }
        }
        if let Some(esc) = &self.escrow {
            out.extend_from_slice(&esc.outer_threshold.to_le_bytes());
            out.extend_from_slice(&(esc.subset_z_at_seat.len() as u16).to_le_bytes());
            out.extend_from_slice(&esc.own_dealer_seed);
            for z in &esc.subset_z_at_seat {
                out.extend_from_slice(&z[0].to_le_bytes());
                out.extend_from_slice(&z[1].to_le_bytes());
            }
            for row in &esc.voter_subset_seeds {
                for seed in row {
                    out.extend_from_slice(seed);
                }
            }
        }
        Some(out)
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, FlowError> {
        fn take<const N: usize>(b: &mut &[u8]) -> Result<[u8; N], FlowError> {
            let (x, rest) = b.split_first_chunk::<N>().ok_or(FlowError::MalformedWireBytes)?;
            *b = rest;
            Ok(*x)
        }
        fn residues(b: &mut &[u8]) -> Result<[u64; 2], FlowError> {
            let c = [u64::from_le_bytes(take(b)?), u64::from_le_bytes(take(b)?)];
            if c[0] < Q0 && c[1] < Q1 { Ok(c) } else { Err(FlowError::NonCanonicalResidue) }
        }
        // Where they stay: a few of them by value are more than a thread's stack has.
        fn one(b: &mut &[u8]) -> Result<Box<[CrtPoly; FLOW_RANK]>, FlowError> {
            let mut out = vec![[[0u64; 2]; FLOW_DEGREE]; FLOW_RANK].into_boxed_slice();
            for c in out.iter_mut().flatten() {
                *c = residues(b)?;
            }
            out.try_into().map_err(|_| FlowError::MalformedWireBytes)
        }
        fn all(b: &mut &[u8], n: usize) -> Result<Vec<[CrtPoly; FLOW_RANK]>, FlowError> {
            // Of a length that somebody wrote: no more is asked for than there are bytes.
            if b.len() < n * FLOW_RANK * FLOW_DEGREE * 16 {
                return Err(FlowError::MalformedWireBytes);
            }
            let mut out = vec![[[[0u64; 2]; FLOW_DEGREE]; FLOW_RANK]; n];
            for c in out.iter_mut().flatten().flatten() {
                *c = residues(b)?;
            }
            Ok(out)
        }
        let shamir_only = bytes.starts_with(b"FLOWSEC3");
        let (has_escrow, mut b) = if shamir_only {
            (false, &bytes[8..])
        } else if let Some(rest) = bytes.strip_prefix(b"FLOWSEC2") {
            (true, rest)
        } else if let Some(rest) = bytes.strip_prefix(b"FLOWSEC1") {
            (false, rest)
        } else {
            return Err(FlowError::MalformedWireBytes);
        };
        let mut n = [0u16; 5];
        for x in &mut n {
            *x = u16::from_le_bytes(take(&mut b)?);
        }
        let [seat, num_seats, threshold, dealers, terms] = n;
        if num_seats == 0 || num_seats > 2048 || seat >= num_seats || !(1..=num_seats).contains(&threshold) || dealers != (if shamir_only { 0 } else { num_seats }) {
            return Err(FlowError::InvalidParameters);
        }
        // In a wire ceremony:
        // - With PRSS (`terms > 0`), an operator has a seed for every (t-1)-set excluding itself (binomial <= 252).
        // - With Shamir slot-pad slabs (`terms == 0`, used for N > 10 up to 128), `hint_slab` follows `signing_secret`.
        if shamir_only
            && terms > 0
            && binom_bounded(usize::from(num_seats - 1), usize::from(threshold - 1), 252) != Some(usize::from(terms))
        {
            return Err(FlowError::InvalidParameters);
        }
        let s_shamir_ntt = one(&mut b)?;
        let s_additive_ntt = if shamir_only { zero_crt_vec() } else { one(&mut b)? };
        let backup_from_dealer_ntt = all(&mut b, usize::from(dealers))?;
        let local_flood_seed = take(&mut b)?;
        let signing_secret = take(&mut b)?;
        let prss_terms = (0..terms).map(|_| Ok(PrssTerm { seed: take(&mut b)?, z_at_seat: residues(&mut b)? })).collect::<Result<_, FlowError>>()?;
        let hint_slab = if shamir_only && terms == 0 {
            if b.len() < 12 {
                return Err(FlowError::InvalidParameters);
            }
            let first_log_seq = u64::from_le_bytes(take(&mut b)?);
            let slots = u32::from_le_bytes(take(&mut b)?);
            if !(1..=FLOW_MAX_HINT_SLOTS).contains(&slots)
                || first_log_seq.checked_add(u64::from(slots)).is_none()
            {
                return Err(FlowError::InvalidParameters);
            }
            let expected_bytes = (slots as usize)
                .checked_mul(FLOW_DEGREE * 16)
                .ok_or(FlowError::MalformedWireBytes)?;
            if b.len() != expected_bytes {
                return Err(FlowError::MalformedWireBytes);
            }
            let mut hint_evals = vec![[[0u64; 2]; FLOW_DEGREE]; slots as usize];
            for poly in &mut hint_evals {
                for c in poly.iter_mut() {
                    *c = residues(&mut b)?;
                }
            }
            Some(FlowHintSlabShare { first_log_seq, hint_evals })
        } else {
            None
        };
        let escrow = if has_escrow {
            let outer_threshold = u16::from_le_bytes(take(&mut b)?);
            let sub_count = usize::from(u16::from_le_bytes(take(&mut b)?));
            if !(1..=threshold).contains(&outer_threshold) || sub_count == 0 || sub_count > 252 {
                return Err(FlowError::InvalidParameters);
            }
            let own_dealer_seed = take(&mut b)?;
            if b.len() < sub_count * 16 + usize::from(num_seats) * sub_count * 32 {
                return Err(FlowError::MalformedWireBytes);
            }
            let subset_z_at_seat = (0..sub_count).map(|_| residues(&mut b)).collect::<Result<Vec<_>, _>>()?;
            let mut voter_subset_seeds = Vec::with_capacity(usize::from(num_seats));
            for _ in 0..num_seats {
                let row = (0..sub_count).map(|_| take(&mut b)).collect::<Result<Vec<_>, _>>()?;
                voter_subset_seeds.push(row);
            }
            Some(FlowEscrowShare {
                outer_threshold,
                own_dealer_seed,
                subset_z_at_seat,
                voter_subset_seeds,
            })
        } else {
            None
        };
        let of = Self {
            releases: Default::default(),
            seat,
            num_seats,
            threshold,
            s_shamir_ntt,
            s_additive_ntt,
            backup_from_dealer_ntt,
            local_flood_seed,
            prss_terms,
            hint_slab,
            signing_secret,
            escrow,
        };
        if b.is_empty() { Ok(of) } else { Err(FlowError::MalformedWireBytes) }
    }

    /// Whether `key` names this seat, by the key that its shares are signed with.
    pub fn is_of(&self, key: &FlowEpochKey) -> bool {
        key.num_seats() == usize::from(self.num_seats)
            && key.threshold_weight == u64::from(self.threshold)
            && key.seat_pubkeys.get(usize::from(self.seat)) == Some(&derive_seat_pubkey_and_sign(&self.signing_secret, None).0)
    }

    pub fn uses_predealt_hints(&self) -> bool {
        self.prss_terms.is_empty() && self.hint_slab.is_some()
    }

    // Clones share the reservation. A retry deterministically reproduces the same signed share.
    pub(super) fn reserve(&self, agg: &FlowBatchAggregate, seq: u64, quorum: &[u16], slab: bool) -> Result<[u8; 32], FlowError> {
        self.reserve_mode(agg, seq, quorum, slab, None)
    }

    fn reserve_mode(
        &self, agg: &FlowBatchAggregate, seq: u64, quorum: &[u16], slab: bool, search: Option<&[u8; 32]>,
    ) -> Result<[u8; 32], FlowError> {
        if agg.order_count == 0 || agg.u_sum.iter().flatten().chain(&agg.w_sum).any(|c| c[0] >= Q0 || c[1] >= Q1) {
            return Err(FlowError::MalformedCiphertext);
        }
        let u = agg.batch_u_digest();
        let mut hash = TurboShake256::new(0x1f);
        if let Some(context) = search {
            hash.absorb(b"ssq/flow-curve/search-release/v1").absorb(context);
        } else {
            hash.absorb(b"ssq/flow-curve/release/v1");
        }
        hash.absorb(&agg.to_bytes());
        for s in quorum { hash.absorb(&s.to_le_bytes()); }
        let mut digest = [0; 32];
        hash.squeeze(&mut digest);
        let mut book = self.releases.lock().map_err(|_| FlowError::ConflictingRelease)?;
        let key = (agg.venue_id, seq);
        // A pre-dealt pad is consumed across all venues at its sequence.
        if slab && book.iter().any(|((_, n), prev)| *n == seq && prev != &digest) {
            return Err(FlowError::ConflictingRelease);
        }
        if book.entry(key).or_insert(digest) != &digest { return Err(FlowError::ConflictingRelease); }
        Ok(u)
    }

    /// Compute this validator's non-interactive `4,096 B` [`FlowBatchShare`] `d_i = S(\alpha_i)^T U + E_{batch}(\alpha_i)`
    /// without needing to know in advance which `t` validators will respond.
    pub fn partial_decrypt(&self, agg: &FlowBatchAggregate, log_seq: u64) -> Result<FlowBatchShare, FlowError> {
        let d_share = self.masked_decryption(agg, log_seq, None)?;
        let msg = flow_share_signing_message(&agg.venue_id, log_seq, self.seat, &d_share);
        let (_, signature) = derive_seat_pubkey_and_sign(&self.signing_secret, Some(&msg));
        Ok(FlowBatchShare {
            seat: self.seat,
            log_seq,
            venue_id: agg.venue_id,
            d_share,
            signature,
        })
    }

    pub(super) fn masked_decryption(
        &self, agg: &FlowBatchAggregate, log_seq: u64, search: Option<&[u8; 32]>,
    ) -> Result<CrtPoly, FlowError> {
        let slab = if self.prss_terms.is_empty() {
            let slab = self.hint_slab.as_ref().ok_or(FlowError::HintUnavailable)?;
            let idx = log_seq.checked_sub(slab.first_log_seq).and_then(|n| usize::try_from(n).ok())
                .ok_or(FlowError::HintUnavailable)?;
            Some(slab.hint_evals.get(idx).ok_or(FlowError::HintUnavailable)?)
        } else { None };
        let u = self.reserve_mode(agg, log_seq, &[], slab.is_some(), search)?;
        let dot_hat = crt_ntt_dot(|r| crt_ntt256(&agg.u_sum[r]), &self.s_shamir_ntt);
        let mut d_share = crt_intt256(&dot_hat);

        if !self.prss_terms.is_empty() {
            for term in &self.prss_terms {
                let flood = sample_hint_flood_poly(&term.seed, &agg.venue_id, log_seq, &u, 0);
                for c in 0..FLOW_DEGREE {
                    let fc = i128_to_crt(flood[c]);
                    d_share[c][0] = add_mod(d_share[c][0], mul_mod(fc[0], term.z_at_seat[0], Q0), Q0);
                    d_share[c][1] = add_mod(d_share[c][1], mul_mod(fc[1], term.z_at_seat[1], Q1), Q1);
                }
            }
        } else if let Some(pad) = slab {
            // A common, digest-selected permutation preserves the sharing polynomial and noise bound.
            for (i, x) in d_share.iter_mut().enumerate() {
                let [a, b] = pad[(i + usize::from(u[0])) % FLOW_DEGREE];
                let y = if (u[i / 8] >> (i % 8)) & 1 == 0 { [a, b] } else { [neg_mod(a, Q0), neg_mod(b, Q1)] };
                *x = [add_mod(x[0], y[0], Q0), add_mod(x[1], y[1], Q1)];
            }
        }
        Ok(d_share)
    }

    /// Quorum-folded `4,096 B` partial decryption for a known `> 2/3` `ANCHOR` signer quorum
    /// `quorum_seats` (`len >= threshold`), folding missing seats' degree-`2f` backup shares
    /// before adding this validator's `64`-bit Hint-MLWE flood (`O(1)` storage at `N = 2,048+`).
    pub fn partial_decrypt_for_quorum(
        &self,
        agg: &FlowBatchAggregate,
        log_seq: u64,
        quorum_seats: &[u16],
    ) -> Result<FlowBatchShare, FlowError> {
        if quorum_seats.len() < self.threshold as usize || !quorum_seats.contains(&self.seat) {
            return Err(FlowError::InvalidParameters);
        }
        let mut unique = std::collections::BTreeSet::new();
        if quorum_seats.iter().any(|&s| s >= self.num_seats || !unique.insert(s)) {
            return Err(FlowError::InvalidParameters);
        }
        let u = self.reserve(agg, log_seq, quorum_seats, false)?;
        let active = &quorum_seats[..self.threshold as usize];
        let Some(my_pos) = active.iter().position(|&s| s == self.seat) else {
            // Seat outside the canonical `threshold` prefix contributes 0 + flood.
            let flood = sample_hint_flood_poly(
                &self.local_flood_seed,
                &agg.venue_id,
                log_seq,
                &u,
                self.seat as u32,
            );
            let mut d_share = [[0u64; 2]; FLOW_DEGREE];
            for c in 0..FLOW_DEGREE {
                d_share[c] = i128_to_crt(flood[c]);
            }
            let msg = flow_share_signing_message(&agg.venue_id, log_seq, self.seat, &d_share);
            let (_, signature) = derive_seat_pubkey_and_sign(&self.signing_secret, Some(&msg));
            return Ok(FlowBatchShare {
                seat: self.seat,
                log_seq,
                venue_id: agg.venue_id,
                d_share,
                signature,
            });
        };

        let lambdas = lagrange_at_zero_crt(active);
        let my_lambda = lambdas[my_pos];
        let mut s_eff_ntt = self.s_additive_ntt.clone();
        if self.backup_from_dealer_ntt.is_empty() {
            // No additive dealers survive a wire reshare. Fold the whole evaluation at this seat.
            for (out, x) in s_eff_ntt.iter_mut().flatten().zip(self.s_shamir_ntt.iter().flatten()) {
                *out = [mul_mod(my_lambda[0], x[0], Q0), mul_mod(my_lambda[1], x[1], Q1)];
            }
        } else {
            for missing in 0..self.num_seats {
                if active.contains(&missing) {
                    continue;
                }
                let backup = &self.backup_from_dealer_ntt[missing as usize];
                for r in 0..FLOW_RANK {
                    for c in 0..FLOW_DEGREE {
                        let term0 = mul_mod(my_lambda[0], backup[r][c][0], Q0);
                        let term1 = mul_mod(my_lambda[1], backup[r][c][1], Q1);
                        s_eff_ntt[r][c][0] = add_mod(s_eff_ntt[r][c][0], term0, Q0);
                        s_eff_ntt[r][c][1] = add_mod(s_eff_ntt[r][c][1], term1, Q1);
                    }
                }
            }
        }

        let dot_hat = crt_ntt_dot(|r| crt_ntt256(&agg.u_sum[r]), &s_eff_ntt);
        let mut d_share = crt_intt256(&dot_hat);
        let flood = sample_hint_flood_poly(
            &self.local_flood_seed,
            &agg.venue_id,
            log_seq,
            &u,
            self.seat as u32,
        );
        for c in 0..FLOW_DEGREE {
            let fc = i128_to_crt(flood[c]);
            d_share[c][0] = add_mod(d_share[c][0], fc[0], Q0);
            d_share[c][1] = add_mod(d_share[c][1], fc[1], Q1);
        }

        let msg = flow_share_signing_message(&agg.venue_id, log_seq, self.seat, &d_share);
        let (_, signature) = derive_seat_pubkey_and_sign(&self.signing_secret, Some(&msg));
        Ok(FlowBatchShare {
            seat: self.seat,
            log_seq,
            venue_id: agg.venue_id,
            d_share,
            signature,
        })
    }
}

fn decode_steps_to_excess_demand(
    venue_id: [u8; 32],
    log_seq: u64,
    w_minus_su: &CrtPoly,
) -> Result<AggregateExcessDemand, FlowError> {
    let mut buy_steps = [0u64; FLOW_TICKS];
    let mut sell_steps = [0u64; FLOW_TICKS];
    let half_delta = 1i128 << (FLOW_DELTA_SHIFT - 1);

    for i in 0..FLOW_DEGREE {
        let centered = crt_reconstruct_centered(w_minus_su[i]);
        let rounded = (centered + half_delta) >> FLOW_DELTA_SHIFT;
        let rem = centered - (rounded << FLOW_DELTA_SHIFT);
        if rem.abs() > FLOW_MAX_DECRYPT_NOISE {
            return Err(FlowError::DecryptionNoiseOutOfBounds);
        }
        if rounded < 0 {
            return Err(FlowError::NegativeReconstructedStep);
        }
        if rounded > FLOW_MAX_AGGREGATE_LOTS as i128 {
            return Err(FlowError::AggregateVolumeOverflow);
        }
        let step_u64 = rounded as u64;
        if i < FLOW_TICKS {
            buy_steps[i] = step_u64;
        } else {
            sell_steps[i - FLOW_TICKS] = step_u64;
        }
    }

    excess_demand_of_steps(venue_id, log_seq, &FlowStepSchedule { buy_steps, sell_steps })
}

/// The demand and the supply at each tick that a schedule of steps comes to.
pub(super) fn excess_demand_of_steps(
    venue_id: [u8; 32],
    log_seq: u64,
    steps: &FlowStepSchedule,
) -> Result<AggregateExcessDemand, FlowError> {
    let (buy_steps, sell_steps) = (&steps.buy_steps, &steps.sell_steps);
    // Buy demand at tick `t` = suffix sum `sum_{j = t..128} buy_steps[j]` (monotonically non-increasing).
    let mut buy_demand_by_tick = [0u64; FLOW_TICKS];
    let mut running_buy = 0u64;
    for t in (0..FLOW_TICKS).rev() {
        running_buy = running_buy
            .checked_add(buy_steps[t])
            .ok_or(FlowError::AggregateVolumeOverflow)?;
        buy_demand_by_tick[t] = running_buy;
    }

    // Sell supply at tick `t` = prefix sum `sum_{j = 0..=t} sell_steps[j]` (monotonically non-decreasing).
    let mut sell_supply_by_tick = [0u64; FLOW_TICKS];
    let mut running_sell = 0u64;
    for t in 0..FLOW_TICKS {
        running_sell = running_sell
            .checked_add(sell_steps[t])
            .ok_or(FlowError::AggregateVolumeOverflow)?;
        sell_supply_by_tick[t] = running_sell;
    }

    Ok(AggregateExcessDemand {
        venue_id,
        log_seq,
        buy_demand_by_tick,
        sell_supply_by_tick,
    })
}

fn validate_shares<'a>(
    epoch_key: &FlowEpochKey,
    agg: &FlowBatchAggregate,
    log_seq: u64,
    shares: &'a [FlowBatchShare],
) -> Result<(usize, Vec<&'a FlowBatchShare>), FlowError> {
    epoch_key.check_shape()?;
    let n = epoch_key.num_seats();
    let mut seen = vec![false; n];
    let mut weight = 0u64;
    let mut valid = Vec::with_capacity(shares.len());

    for sh in shares {
        if sh.venue_id != agg.venue_id {
            return Err(FlowError::VenueMismatch);
        }
        if sh.log_seq != log_seq {
            return Err(FlowError::LogSeqMismatch);
        }
        let idx = sh.seat as usize;
        if idx >= n {
            return Err(FlowError::SeatOutOfRange(sh.seat));
        }
        if seen[idx] {
            return Err(FlowError::DuplicateSeat(sh.seat));
        }
        if sh.d_share.iter().any(|c| c[0] >= Q0 || c[1] >= Q1) {
            return Err(FlowError::NonCanonicalResidue);
        }
        let msg = flow_share_signing_message(&sh.venue_id, sh.log_seq, sh.seat, &sh.d_share);
        if !verify_seat_signature(&epoch_key.seat_pubkeys[idx], &msg, &sh.signature) {
            return Err(FlowError::InvalidShareSignature(sh.seat));
        }
        seen[idx] = true;
        weight = weight.saturating_add(epoch_key.seat_weights[idx]);
        valid.push(sh);
    }

    if weight < epoch_key.threshold_weight {
        return Err(FlowError::InsufficientQuorumWeight {
            got: weight,
            need: epoch_key.threshold_weight,
        });
    }
    let t_count = epoch_key.sharing_degree() + 1;
    if valid.len() < t_count { return Err(FlowError::InvalidParameters); }
    Ok((t_count, valid))
}

/// Reconstruct [`AggregateExcessDemand`] from a [`FlowBatchAggregate`] and `>= threshold`
/// non-interactive [`FlowBatchShare`]s (Shamir Lagrange reconstruction + Reed-Solomon codeword
/// consistency screen across all extra shares).
pub fn reconstruct_excess_demand(
    epoch_key: &FlowEpochKey,
    agg: &FlowBatchAggregate,
    log_seq: u64,
    shares: &[FlowBatchShare],
) -> Result<AggregateExcessDemand, FlowError> {
    if agg.order_count == 0 {
        let (_, _) = validate_shares(epoch_key, agg, log_seq, shares)?;
        return Ok(AggregateExcessDemand {
            venue_id: agg.venue_id,
            log_seq,
            buy_demand_by_tick: [0u64; FLOW_TICKS],
            sell_supply_by_tick: [0u64; FLOW_TICKS],
        });
    }

    let (t_count, valid) = validate_shares(epoch_key, agg, log_seq, shares)?;
    let base_seats: Vec<u16> = valid[..t_count].iter().map(|s| s.seat).collect();

    // Verify all extra shares `t_count..` lie on the exact same degree-`<= t - 1` polynomial!
    for extra in &valid[t_count..] {
        let w_at = lagrange_at_point_crt(&base_seats, extra.seat);
        for c in 0..FLOW_DEGREE {
            let mut exp0 = 0u64;
            let mut exp1 = 0u64;
            for (sh, lw) in valid[..t_count].iter().zip(&w_at) {
                exp0 = add_mod(exp0, mul_mod(lw[0], sh.d_share[c][0], Q0), Q0);
                exp1 = add_mod(exp1, mul_mod(lw[1], sh.d_share[c][1], Q1), Q1);
            }
            if [exp0, exp1] != extra.d_share[c] {
                return Err(FlowError::InconsistentShareCodeword);
            }
        }
    }

    let lambdas = lagrange_at_zero_crt(&base_seats);
    let mut su_plus_hint = [[0u64; 2]; FLOW_DEGREE];
    for (sh, lw) in valid[..t_count].iter().zip(&lambdas) {
        for c in 0..FLOW_DEGREE {
            su_plus_hint[c][0] =
                add_mod(su_plus_hint[c][0], mul_mod(lw[0], sh.d_share[c][0], Q0), Q0);
            su_plus_hint[c][1] =
                add_mod(su_plus_hint[c][1], mul_mod(lw[1], sh.d_share[c][1], Q1), Q1);
        }
    }

    let w_minus_su = crt_poly_sub(&agg.w_sum, &su_plus_hint);
    decode_steps_to_excess_demand(agg.venue_id, log_seq, &w_minus_su)
}

/// Reconstruct [`AggregateExcessDemand`] from quorum-folded [`FlowBatchShare`]s emitted via
/// [`FlowSeatSecret::partial_decrypt_for_quorum`] (pure integer-weight sum, works at `N = 2,048+`).
pub fn reconstruct_excess_demand_quorum_folded(
    epoch_key: &FlowEpochKey,
    agg: &FlowBatchAggregate,
    log_seq: u64,
    shares: &[FlowBatchShare],
) -> Result<AggregateExcessDemand, FlowError> {
    let (_, valid) = validate_shares(epoch_key, agg, log_seq, shares)?;
    if agg.order_count == 0 {
        return Ok(AggregateExcessDemand {
            venue_id: agg.venue_id,
            log_seq,
            buy_demand_by_tick: [0u64; FLOW_TICKS],
            sell_supply_by_tick: [0u64; FLOW_TICKS],
        });
    }
    let mut su_plus_hint = [[0u64; 2]; FLOW_DEGREE];
    for sh in valid {
        su_plus_hint = crt_poly_add(&su_plus_hint, &sh.d_share);
    }
    let w_minus_su = crt_poly_sub(&agg.w_sum, &su_plus_hint);
    decode_steps_to_excess_demand(agg.venue_id, log_seq, &w_minus_su)
}

// ============================================================================
// 7. Cover For A Quiet Batch (Lean `PanZk.Pool.AmbientFlowPrivacy`)
// ============================================================================

/// The curve that a liquidity provider adds to one batch so that its sum does not show a lone trader's order: at each of the 256 steps a number of lots
/// in `0..=bound`, every one as likely and each drawn apart (Lean `cover`, for which `advantage` says what the sum still tells).
///
/// These are orders like any other, funded and filled at the batch's price. The two sides are drawn apart on purpose: a cover that sells what it buys, at
/// each price or in all, is taken off by subtracting the sides (Lean `mirrored_reveals`, `balanced_reveals`). So the provider's position moves at
/// random, with no drift. The provider itself can read what it covers when nobody else covers too (`coverer_learns`).
///
/// The curve is of `secret`, the venue and the batch alone. Whoever sends it again sends the same one: two different covers of one batch, or one cover in two
/// batches, would let their difference be read. It has to be sent in every batch, or that it was sent says that somebody traded.
pub fn ambient_cover(secret: &[u8; 32], venue_id: &[u8; 32], log_seq: u64, bound: u64) -> Result<FlowStepSchedule, FlowError> {
    if bound == 0 || bound > FLOW_MAX_AGGREGATE_LOTS / FLOW_TICKS as u64 {
        return Err(FlowError::InvalidParameters);
    }
    let mut ts = TurboShake256::new(0x1F);
    ts.absorb(b"ssq/flow-curve/ambient/v1");
    ts.absorb(secret);
    ts.absorb(venue_id);
    ts.absorb(&log_seq.to_le_bytes());
    ts.absorb(&bound.to_le_bytes());
    // What is over the last whole multiple of the range is drawn again, so that no number is likelier than another.
    let range = bound + 1;
    let whole = u64::MAX - u64::MAX % range;
    let mut draw = || loop {
        let mut b = [0u8; 8];
        ts.squeeze(&mut b);
        let x = u64::from_le_bytes(b);
        if x < whole {
            break x % range;
        }
    };
    Ok(FlowStepSchedule { buy_steps: core::array::from_fn(|_| draw()), sell_steps: core::array::from_fn(|_| draw()) })
}

/// The lots that the escrow of a cover has to be good for. It is of the bound and not of the curve, so the amount of the note says nothing of what was drawn.
pub const fn ambient_escrow_lots(bound: u64) -> u64 {
    bound * FLOW_TICKS as u64
}

/// How many trades somebody who sees the sum of a batch cannot exclude, as a power of two, when one cover of `bound` is all that is in it beside the trader
/// (Lean `length_candidates`). It counts them. How likely each is depends on what else is known of the trader.
pub fn ambient_candidates_log2(seen: &FlowStepSchedule, bound: u64) -> f64 {
    seen.buy_steps.iter().chain(&seen.sell_steps).map(|&x| (x.min(bound) as f64 + 1.0).log2()).sum()
}

/// The part of all covers in which nothing tells the trade `a` from the trade `b` (Lean `length_shared` over `length_cover`): one for the same trade, and none
/// where they differ by more than `bound` at a step.
pub fn ambient_overlap(a: &FlowStepSchedule, b: &FlowStepSchedule, bound: u64) -> f64 {
    let steps = |s: &FlowStepSchedule| s.buy_steps.iter().chain(&s.sell_steps).copied().collect::<Vec<_>>();
    let range = bound as f64 + 1.0;
    steps(a).into_iter().zip(steps(b)).map(|(x, y)| (range - x.abs_diff(y) as f64).max(0.0) / range).product()
}

// ============================================================================
// 8. Two-Tier `Commit-with-Vote` Context-Dependent Share Escrow (`2025/279`)
// ============================================================================

const ESCROW_MAX_CIPHERTEXT_BYTES: usize = 256 * 1024;
const ESCROW_MASK_LIMBS: usize = 3;

/// The context that the shares of batch `seq` are escrowed to: `Keccak256("SSQCTX01" || vault || seq || batch_root)`, of the root of the batch (`BlindBatch::root`) that the members vote on.
///
/// It is not of the inputs that a quorum sealed. A seal can be hidden from most of the members: whoever has one shows it to a single honest member and has `f + 1` context shares. If they opened anything, the
/// orders would be read, and the members that heard of nothing would seal them once more, beside another trade or in a sum that has one order less. After a seal alone a share is given in the clear, by
/// `threshold` members that each log it first, so that no quorum is without one who knows. A lock cannot be hidden so: no other batch has its number, and who signs the next one has seen it.
pub fn flow_decryption_context(vault: &[u8; 32], seq: u64, batch_root: &[u8; 50]) -> [u8; 32] {
    let mut preimage = [0u8; 8 + 32 + 8 + 50];
    preimage[..8].copy_from_slice(b"SSQCTX01");
    preimage[8..40].copy_from_slice(vault);
    preimage[40..48].copy_from_slice(&seq.to_le_bytes());
    preimage[48..].copy_from_slice(batch_root);
    keccak256(&preimage)
}

/// The context of a batch that is locked. `Committee::locked_context` alone makes one, of the lock's certificate, and nothing else has a member release its share of a context.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LockedContext([u8; 32]);

impl LockedContext {
    /// Whoever calls this has checked the lock.
    pub(super) fn of_locked(vault: &[u8; 32], seq: u64, batch_root: &[u8; 50]) -> Self {
        LockedContext(flow_decryption_context(vault, seq, batch_root))
    }

    pub fn dc(&self) -> &[u8; 32] {
        &self.0
    }
}

/// What a voter commits to: `Keccak256("SSQFSHR1" || dc || parts)`, each part after its length.
pub fn flow_share_commitment(dc: &[u8; 32], flow_bytes: &[u8], flow_proof_bytes: &[u8], tickets_bytes: &[u8]) -> [u8; 32] {
    let parts = [flow_bytes, flow_proof_bytes, tickets_bytes];
    let mut preimage = Vec::with_capacity(8 + 32 + parts.iter().map(|p| 4 + p.len()).sum::<usize>());
    preimage.extend_from_slice(b"SSQFSHR1");
    preimage.extend_from_slice(dc);
    for p in parts {
        preimage.extend_from_slice(&(p.len() as u32).to_le_bytes());
        preimage.extend_from_slice(p);
    }
    keccak256(&preimage)
}

/// Reason a voter's escrowed inner share failed verification once `>= f + 1` outer context shares
/// unlocked `dc` (accurate blaming per Attack Game 4 of `2025/279`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FlowEscrowBlameReason {
    /// More than `f` responders signed evaluations that the voter's `eval_tags` do not have. One of
    /// them is honest, so the tags are wrong.
    InconsistentEvalTags,
    /// Authenticated encryption MAC or framing check failed under the reconstructed outer context key.
    InvalidEscrowCiphertext,
    /// Decrypted `(flow_bytes, flow_proof_bytes, tickets_bytes)` did not hash to the voter's `share_commit`.
    ShareCommitMismatch,
}

/// Self-incriminating blame record against a voter seat whose committed share escrow failed
/// verification under `>= f + 1` valid responder outer context shares.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FlowEscrowBlame {
    pub accused_voter_seat: u16,
    pub dc: [u8; 32],
    pub share_commit: [u8; 32],
    pub reason: FlowEscrowBlameReason,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FlowEscrowOpenError {
    InvalidParameters,
    ContextMismatch,
    CommitMismatch,
    InvalidVoterSignature(u16),
    InsufficientContextShares { got: usize, need: usize },
    BlameVoter(FlowEscrowBlame),
}

/// Decrypted inner share payload recovered from a [`FlowShareEscrowCiphertext`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlowOpenedEscrowPayload {
    pub flow_bytes: Vec<u8>,
    pub flow_proof_bytes: Vec<u8>,
    pub tickets_bytes: Vec<u8>,
}

/// Outer `(f + 1)`-threshold context-locked share ciphertext that a voter sends with its vote for the batch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlowShareEscrowCiphertext {
    pub voter_seat: u16,
    pub dc: [u8; 32],
    pub share_commit: [u8; 32],
    pub eval_tags: Vec<[u8; 32]>,
    pub ciphertext: Vec<u8>,
    pub mac_tag: [u8; 32],
    pub signature: [u8; 64],
}

/// Responder's outer `(f + 1)` context key share for decryption context `dc`, released in
/// answer to a batch's lock and to nothing before it ([`LockedContext`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlowContextKeyShare {
    pub responder_seat: u16,
    pub dc: [u8; 32],
    pub voter_evals: Vec<[[u64; 2]; ESCROW_MASK_LIMBS]>,
    pub signature: [u8; 64],
}

fn escrow_prf_eval(sub_seed: &[u8; 32], dc: &[u8; 32]) -> [[u64; 2]; ESCROW_MASK_LIMBS] {
    let mask61 = (1u64 << 61) - 1;
    let mut ts = TurboShake256::new(0x1F);
    ts.absorb(b"ssq/flow-escrow/cdi-prf/v1");
    ts.absorb(sub_seed);
    ts.absorb(dc);
    let mut buf = [0u8; 136];
    let mut pos = buf.len();
    let mut draw = |q: u64| -> u64 {
        loop {
            if pos + 8 > buf.len() {
                ts.squeeze(&mut buf);
                pos = 0;
            }
            let v = u64::from_le_bytes(buf[pos..pos + 8].try_into().unwrap()) & mask61;
            pos += 8;
            if v < q {
                return v;
            }
        }
    };
    core::array::from_fn(|_| [draw(Q0), draw(Q1)])
}

fn escrow_eval_tag(
    dc: &[u8; 32],
    voter_seat: u16,
    responder_seat: u16,
    eval: &[[u64; 2]; ESCROW_MASK_LIMBS],
) -> [u8; 32] {
    let mut preimage = [0u8; 8 + 32 + 2 + 2 + ESCROW_MASK_LIMBS * 16];
    preimage[..8].copy_from_slice(b"SSQFTAG1");
    preimage[8..40].copy_from_slice(dc);
    preimage[40..42].copy_from_slice(&voter_seat.to_le_bytes());
    preimage[42..44].copy_from_slice(&responder_seat.to_le_bytes());
    let mut at = 44usize;
    for pair in eval {
        preimage[at..at + 8].copy_from_slice(&pair[0].to_le_bytes());
        preimage[at + 8..at + 16].copy_from_slice(&pair[1].to_le_bytes());
        at += 16;
    }
    keccak256(&preimage)
}

fn escrow_stream_xor_and_mac(
    dc: &[u8; 32],
    voter_seat: u16,
    share_commit: &[u8; 32],
    mask_at_zero: &[[u64; 2]; ESCROW_MASK_LIMBS],
    input: &[u8],
    encrypting: bool,
) -> (Vec<u8>, [u8; 32]) {
    let mut key_bytes = [0u8; ESCROW_MASK_LIMBS * 16];
    for (idx, pair) in mask_at_zero.iter().enumerate() {
        key_bytes[idx * 16..idx * 16 + 8].copy_from_slice(&pair[0].to_le_bytes());
        key_bytes[idx * 16 + 8..idx * 16 + 16].copy_from_slice(&pair[1].to_le_bytes());
    }
    let mut stream = TurboShake256::new(0x1F);
    stream.absorb(b"ssq/flow-escrow/stream/v1");
    stream.absorb(dc);
    stream.absorb(&voter_seat.to_le_bytes());
    stream.absorb(share_commit);
    stream.absorb(&key_bytes);
    let mut out = vec![0u8; input.len()];
    stream.squeeze(&mut out);
    for (o, &b) in out.iter_mut().zip(input) {
        *o ^= b;
    }
    let ct_ref = if encrypting { &out[..] } else { input };
    let mut mac_sponge = TurboShake256::new(0x1F);
    mac_sponge.absorb(b"ssq/flow-escrow/mac/v1");
    mac_sponge.absorb(dc);
    mac_sponge.absorb(&voter_seat.to_le_bytes());
    mac_sponge.absorb(share_commit);
    mac_sponge.absorb(&key_bytes);
    mac_sponge.absorb(&(ct_ref.len() as u32).to_le_bytes());
    mac_sponge.absorb(ct_ref);
    let mut mac = [0u8; 32];
    mac_sponge.squeeze(&mut mac);
    key_bytes.zeroize();
    (out, mac)
}

fn escrow_signing_digest(
    voter_seat: u16,
    dc: &[u8; 32],
    share_commit: &[u8; 32],
    eval_tags: &[[u8; 32]],
    ciphertext: &[u8],
    mac_tag: &[u8; 32],
) -> [u8; 32] {
    let mut ts = TurboShake256::new(0x1F);
    ts.absorb(b"ssq/flow-escrow/voter-sig/v1");
    ts.absorb(&voter_seat.to_le_bytes());
    ts.absorb(dc);
    ts.absorb(share_commit);
    ts.absorb(&(eval_tags.len() as u32).to_le_bytes());
    for tag in eval_tags {
        ts.absorb(tag);
    }
    ts.absorb(&(ciphertext.len() as u32).to_le_bytes());
    ts.absorb(ciphertext);
    ts.absorb(mac_tag);
    let mut out = [0u8; 32];
    ts.squeeze(&mut out);
    out
}

fn context_share_signing_digest(
    responder_seat: u16,
    dc: &[u8; 32],
    voter_evals: &[[[u64; 2]; ESCROW_MASK_LIMBS]],
) -> [u8; 32] {
    let mut ts = TurboShake256::new(0x1F);
    ts.absorb(b"ssq/flow-escrow/ctx-sig/v1");
    ts.absorb(&responder_seat.to_le_bytes());
    ts.absorb(dc);
    ts.absorb(&(voter_evals.len() as u32).to_le_bytes());
    for eval in voter_evals {
        for pair in eval {
            ts.absorb(&pair[0].to_le_bytes());
            ts.absorb(&pair[1].to_le_bytes());
        }
    }
    let mut out = [0u8; 32];
    ts.squeeze(&mut out);
    out
}

impl FlowShareEscrowCiphertext {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(
            8 + 2 + 32 + 32 + 2 + self.eval_tags.len() * 32 + 4 + self.ciphertext.len() + 32 + 64,
        );
        out.extend_from_slice(b"FLOWESC1");
        out.extend_from_slice(&self.voter_seat.to_le_bytes());
        out.extend_from_slice(&self.dc);
        out.extend_from_slice(&self.share_commit);
        out.extend_from_slice(&(self.eval_tags.len() as u16).to_le_bytes());
        for tag in &self.eval_tags {
            out.extend_from_slice(tag);
        }
        out.extend_from_slice(&(self.ciphertext.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.ciphertext);
        out.extend_from_slice(&self.mac_tag);
        out.extend_from_slice(&self.signature);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, FlowError> {
        if bytes.len() < 8 + 2 + 32 + 32 + 2 + 4 + 32 + 64 || &bytes[..8] != b"FLOWESC1" {
            return Err(FlowError::MalformedWireBytes);
        }
        let voter_seat = u16::from_le_bytes(bytes[8..10].try_into().unwrap());
        let dc: [u8; 32] = bytes[10..42].try_into().unwrap();
        let share_commit: [u8; 32] = bytes[42..74].try_into().unwrap();
        let tag_count = usize::from(u16::from_le_bytes(bytes[74..76].try_into().unwrap()));
        if tag_count == 0 || tag_count > 2048 {
            return Err(FlowError::MalformedWireBytes);
        }
        let tags_end = 76 + tag_count * 32;
        if bytes.len() < tags_end + 4 + 32 + 64 {
            return Err(FlowError::MalformedWireBytes);
        }
        let mut eval_tags = Vec::with_capacity(tag_count);
        for i in 0..tag_count {
            eval_tags.push(bytes[76 + i * 32..76 + (i + 1) * 32].try_into().unwrap());
        }
        let ct_len = u32::from_le_bytes(bytes[tags_end..tags_end + 4].try_into().unwrap()) as usize;
        if ct_len > ESCROW_MAX_CIPHERTEXT_BYTES {
            return Err(FlowError::MalformedWireBytes);
        }
        let ct_end = tags_end + 4 + ct_len;
        if bytes.len() != ct_end + 32 + 64 {
            return Err(FlowError::MalformedWireBytes);
        }
        let ciphertext = bytes[tags_end + 4..ct_end].to_vec();
        let mac_tag: [u8; 32] = bytes[ct_end..ct_end + 32].try_into().unwrap();
        let signature: [u8; 64] = bytes[ct_end + 32..ct_end + 96].try_into().unwrap();
        Ok(Self {
            voter_seat,
            dc,
            share_commit,
            eval_tags,
            ciphertext,
            mac_tag,
            signature,
        })
    }
}

impl FlowContextKeyShare {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(
            8 + 2 + 32 + 2 + self.voter_evals.len() * ESCROW_MASK_LIMBS * 16 + 64,
        );
        out.extend_from_slice(b"FLOWCTX1");
        out.extend_from_slice(&self.responder_seat.to_le_bytes());
        out.extend_from_slice(&self.dc);
        out.extend_from_slice(&(self.voter_evals.len() as u16).to_le_bytes());
        for eval in &self.voter_evals {
            for pair in eval {
                out.extend_from_slice(&pair[0].to_le_bytes());
                out.extend_from_slice(&pair[1].to_le_bytes());
            }
        }
        out.extend_from_slice(&self.signature);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, FlowError> {
        if bytes.len() < 8 + 2 + 32 + 2 + 64 || &bytes[..8] != b"FLOWCTX1" {
            return Err(FlowError::MalformedWireBytes);
        }
        let responder_seat = u16::from_le_bytes(bytes[8..10].try_into().unwrap());
        let dc: [u8; 32] = bytes[10..42].try_into().unwrap();
        let count = usize::from(u16::from_le_bytes(bytes[42..44].try_into().unwrap()));
        if count == 0 || count > 2048 {
            return Err(FlowError::MalformedWireBytes);
        }
        let evals_bytes = count * ESCROW_MASK_LIMBS * 16;
        if bytes.len() != 44 + evals_bytes + 64 {
            return Err(FlowError::MalformedWireBytes);
        }
        let mut at = 44usize;
        let mut voter_evals = Vec::with_capacity(count);
        for _ in 0..count {
            let mut limbs = [[0u64; 2]; ESCROW_MASK_LIMBS];
            for pair in &mut limbs {
                let c0 = u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
                let c1 = u64::from_le_bytes(bytes[at + 8..at + 16].try_into().unwrap());
                if c0 >= Q0 || c1 >= Q1 {
                    return Err(FlowError::NonCanonicalResidue);
                }
                *pair = [c0, c1];
                at += 16;
            }
            voter_evals.push(limbs);
        }
        let signature: [u8; 64] = bytes[at..at + 64].try_into().unwrap();
        Ok(Self {
            responder_seat,
            dc,
            voter_evals,
            signature,
        })
    }
}

impl FlowSeatSecret {
    /// Whether this seat carries `(f + 1)` outer context escrow material.
    pub fn has_context_escrow(&self) -> bool {
        self.escrow.is_some()
    }

    /// Outer `(f + 1)` reconstruction threshold for context-dependent share escrow.
    pub fn outer_escrow_threshold(&self) -> Option<usize> {
        self.escrow.as_ref().map(|e| usize::from(e.outer_threshold))
    }

    /// Commit and encrypt this voter's inner `(flow_bytes, flow_proof_bytes, tickets_bytes)`
    /// under the `(f + 1)`-threshold outer context lock for `dc`, when it votes for the batch.
    pub fn seal_escrowed_share(
        &self,
        dc: &[u8; 32],
        flow_bytes: &[u8],
        flow_proof_bytes: &[u8],
        tickets_bytes: &[u8],
    ) -> Result<([u8; 32], FlowShareEscrowCiphertext), FlowError> {
        let esc = self.escrow.as_ref().ok_or(FlowError::HintUnavailable)?;
        let n = usize::from(self.num_seats);
        let outer_deg = usize::from(esc.outer_threshold).saturating_sub(1);
        let outer_sets = enumerate_combinations(n, outer_deg);

        let mut mask_at_zero = [[0u64; 2]; ESCROW_MASK_LIMBS];
        let mut mask_at_seats = vec![[[0u64; 2]; ESCROW_MASK_LIMBS]; n];
        for (comb_idx, b_set) in outer_sets.iter().enumerate() {
            let mut sub_seed = [0u8; 32];
            shake256_xof(
                &[
                    b"ssq/flow-escrow/cdi-sub/v1",
                    &esc.own_dealer_seed,
                    &(comb_idx as u32).to_le_bytes(),
                ],
                &mut sub_seed,
            );
            let prf = escrow_prf_eval(&sub_seed, dc);
            sub_seed.zeroize();
            for limb in 0..ESCROW_MASK_LIMBS {
                mask_at_zero[limb][0] = add_mod(mask_at_zero[limb][0], prf[limb][0], Q0);
                mask_at_zero[limb][1] = add_mod(mask_at_zero[limb][1], prf[limb][1], Q1);
            }
            let (mut den0, mut den1) = (1u64, 1u64);
            for &b in b_set {
                let alpha_b = (b as u64) + 1;
                den0 = mul_mod(den0, neg_mod(alpha_b, Q0), Q0);
                den1 = mul_mod(den1, neg_mod(alpha_b, Q1), Q1);
            }
            let inv_den0 = inv_mod_prime(den0, Q0);
            let inv_den1 = inv_mod_prime(den1, Q1);
            for (target, dst) in mask_at_seats.iter_mut().enumerate() {
                if b_set.contains(&target) {
                    continue;
                }
                let alpha_t = (target as u64) + 1;
                let (mut num0, mut num1) = (1u64, 1u64);
                for &b in b_set {
                    let alpha_b = (b as u64) + 1;
                    num0 = mul_mod(num0, sub_mod(alpha_t, alpha_b, Q0), Q0);
                    num1 = mul_mod(num1, sub_mod(alpha_t, alpha_b, Q1), Q1);
                }
                let z0 = mul_mod(num0, inv_den0, Q0);
                let z1 = mul_mod(num1, inv_den1, Q1);
                for limb in 0..ESCROW_MASK_LIMBS {
                    dst[limb][0] = add_mod(dst[limb][0], mul_mod(prf[limb][0], z0, Q0), Q0);
                    dst[limb][1] = add_mod(dst[limb][1], mul_mod(prf[limb][1], z1, Q1), Q1);
                }
            }
        }

        let share_commit = flow_share_commitment(dc, flow_bytes, flow_proof_bytes, tickets_bytes);
        let total_plain = 12 + flow_bytes.len() + flow_proof_bytes.len() + tickets_bytes.len();
        if total_plain > ESCROW_MAX_CIPHERTEXT_BYTES {
            return Err(FlowError::InvalidParameters);
        }
        let mut plain = Vec::with_capacity(total_plain);
        for slice in [flow_bytes, flow_proof_bytes, tickets_bytes] {
            plain.extend_from_slice(&(slice.len() as u32).to_le_bytes());
            plain.extend_from_slice(slice);
        }
        let (ciphertext, mac_tag) = escrow_stream_xor_and_mac(
            dc,
            self.seat,
            &share_commit,
            &mask_at_zero,
            &plain,
            true,
        );
        plain.zeroize();
        for pair in &mut mask_at_zero {
            pair.zeroize();
        }
        let eval_tags: Vec<[u8; 32]> = mask_at_seats
            .iter()
            .enumerate()
            .map(|(i, eval)| escrow_eval_tag(dc, self.seat, i as u16, eval))
            .collect();
        for seat_mask in &mut mask_at_seats {
            for pair in seat_mask {
                pair.zeroize();
            }
        }
        let sig_msg = escrow_signing_digest(
            self.seat,
            dc,
            &share_commit,
            &eval_tags,
            &ciphertext,
            &mac_tag,
        );
        let (_, signature) = derive_seat_pubkey_and_sign(&self.signing_secret, Some(&sig_msg));
        Ok((
            share_commit,
            FlowShareEscrowCiphertext {
                voter_seat: self.seat,
                dc: *dc,
                share_commit,
                eval_tags,
                ciphertext,
                mac_tag,
                signature,
            },
        ))
    }

    /// Release this responder seat's outer `(f + 1)` context key share for the batch that is locked.
    pub fn release_context_key_share(&self, at: &LockedContext) -> Result<FlowContextKeyShare, FlowError> {
        let dc = at.dc();
        let esc = self.escrow.as_ref().ok_or(FlowError::HintUnavailable)?;
        let n = usize::from(self.num_seats);
        if esc.voter_subset_seeds.len() != n {
            return Err(FlowError::InvalidParameters);
        }
        let mut voter_evals = Vec::with_capacity(n);
        for seeds_for_voter in &esc.voter_subset_seeds {
            if seeds_for_voter.len() != esc.subset_z_at_seat.len() {
                return Err(FlowError::InvalidParameters);
            }
            let mut acc = [[0u64; 2]; ESCROW_MASK_LIMBS];
            for (sub_seed, z) in seeds_for_voter.iter().zip(&esc.subset_z_at_seat) {
                let prf = escrow_prf_eval(sub_seed, dc);
                for limb in 0..ESCROW_MASK_LIMBS {
                    acc[limb][0] = add_mod(acc[limb][0], mul_mod(prf[limb][0], z[0], Q0), Q0);
                    acc[limb][1] = add_mod(acc[limb][1], mul_mod(prf[limb][1], z[1], Q1), Q1);
                }
            }
            voter_evals.push(acc);
        }
        let sig_msg = context_share_signing_digest(self.seat, dc, &voter_evals);
        let (_, signature) = derive_seat_pubkey_and_sign(&self.signing_secret, Some(&sig_msg));
        Ok(FlowContextKeyShare {
            responder_seat: self.seat,
            dc: *dc,
            voter_evals,
            signature,
        })
    }
}

/// Verify a responder's [`FlowContextKeyShare`] against `epoch_key` and `dc`.
pub fn verify_context_key_share(
    epoch_key: &FlowEpochKey,
    dc: &[u8; 32],
    share: &FlowContextKeyShare,
) -> bool {
    let n = epoch_key.num_seats();
    let idx = usize::from(share.responder_seat);
    if share.dc != *dc
        || idx >= n
        || share.voter_evals.len() != n
        || share
            .voter_evals
            .iter()
            .flatten()
            .any(|p| p[0] >= Q0 || p[1] >= Q1)
    {
        return false;
    }
    let sig_msg = context_share_signing_digest(share.responder_seat, dc, &share.voter_evals);
    verify_seat_signature(&epoch_key.seat_pubkeys[idx], &sig_msg, &share.signature)
}

/// Unlock and verify a voter's [`FlowShareEscrowCiphertext`] using `>= f + 1` valid
/// [`FlowContextKeyShare`]s for `dc`, checking `expected_commit` and producing accurate
/// self-incriminating [`FlowEscrowBlame`] on any voter commitment/ciphertext mismatch.
pub fn open_escrowed_share(
    epoch_key: &FlowEpochKey,
    dc: &[u8; 32],
    expected_commit: &[u8; 32],
    escrow: &FlowShareEscrowCiphertext,
    context_shares: &[FlowContextKeyShare],
) -> Result<FlowOpenedEscrowPayload, FlowEscrowOpenError> {
    if epoch_key.check_shape().is_err() {
        return Err(FlowEscrowOpenError::InvalidParameters);
    }
    let n = epoch_key.num_seats();
    let inner_t = epoch_key.threshold_weight as usize;
    let outer_t = FlowKeyDeal::default_outer_escrow_threshold(n, inner_t);
    let voter_idx = usize::from(escrow.voter_seat);
    if voter_idx >= n || escrow.eval_tags.len() != n {
        return Err(FlowEscrowOpenError::InvalidParameters);
    }
    if escrow.dc != *dc {
        return Err(FlowEscrowOpenError::ContextMismatch);
    }
    if escrow.share_commit != *expected_commit {
        return Err(FlowEscrowOpenError::CommitMismatch);
    }
    let voter_sig_msg = escrow_signing_digest(
        escrow.voter_seat,
        dc,
        &escrow.share_commit,
        &escrow.eval_tags,
        &escrow.ciphertext,
        &escrow.mac_tag,
    );
    if !verify_seat_signature(
        &epoch_key.seat_pubkeys[voter_idx],
        &voter_sig_msg,
        &escrow.signature,
    ) {
        return Err(FlowEscrowOpenError::InvalidVoterSignature(escrow.voter_seat));
    }

    // Deduplicate valid signed context shares for `dc`.
    let mut valid_ctx: Vec<&FlowContextKeyShare> = Vec::with_capacity(n);
    let mut seen = std::collections::BTreeSet::new();
    for cs in context_shares {
        if seen.contains(&cs.responder_seat) {
            continue;
        }
        if verify_context_key_share(epoch_key, dc, cs) {
            seen.insert(cs.responder_seat);
            valid_ctx.push(cs);
        }
    }
    if valid_ctx.len() < outer_t {
        return Err(FlowEscrowOpenError::InsufficientContextShares {
            got: valid_ctx.len(),
            need: outer_t,
        });
    }

    // Select context shares matching `escrow.eval_tags[responder_seat]`.
    let matching: Vec<&FlowContextKeyShare> = valid_ctx
        .iter()
        .copied()
        .filter(|cs| {
            let r_idx = usize::from(cs.responder_seat);
            escrow_eval_tag(dc, escrow.voter_seat, cs.responder_seat, &cs.voter_evals[voter_idx])
                == escrow.eval_tags[r_idx]
        })
        .collect();
    if matching.len() < outer_t && valid_ctx.len() - matching.len() <= n - inner_t {
        // Those that do not match may all be liars, who sign whatever they like.
        return Err(FlowEscrowOpenError::InsufficientContextShares {
            got: matching.len(),
            need: outer_t,
        });
    }
    if matching.len() < outer_t {
        return Err(FlowEscrowOpenError::BlameVoter(FlowEscrowBlame {
            accused_voter_seat: escrow.voter_seat,
            dc: *dc,
            share_commit: escrow.share_commit,
            reason: FlowEscrowBlameReason::InconsistentEvalTags,
        }));
    }

    let chosen = &matching[..outer_t];
    let responder_seats: Vec<u16> = chosen.iter().map(|cs| cs.responder_seat).collect();
    let lambdas = lagrange_at_zero_crt(&responder_seats);
    let mut mask_at_zero = [[0u64; 2]; ESCROW_MASK_LIMBS];
    for (cs, lw) in chosen.iter().zip(&lambdas) {
        let eval = &cs.voter_evals[voter_idx];
        for limb in 0..ESCROW_MASK_LIMBS {
            mask_at_zero[limb][0] = add_mod(
                mask_at_zero[limb][0],
                mul_mod(lw[0], eval[limb][0], Q0),
                Q0,
            );
            mask_at_zero[limb][1] = add_mod(
                mask_at_zero[limb][1],
                mul_mod(lw[1], eval[limb][1], Q1),
                Q1,
            );
        }
    }

    let (plain, expected_mac) = escrow_stream_xor_and_mac(
        dc,
        escrow.voter_seat,
        &escrow.share_commit,
        &mask_at_zero,
        &escrow.ciphertext,
        false,
    );
    if expected_mac != escrow.mac_tag || plain.len() < 12 {
        return Err(FlowEscrowOpenError::BlameVoter(FlowEscrowBlame {
            accused_voter_seat: escrow.voter_seat,
            dc: *dc,
            share_commit: escrow.share_commit,
            reason: FlowEscrowBlameReason::InvalidEscrowCiphertext,
        }));
    }

    let read_slice = |buf: &[u8], at: &mut usize| -> Option<Vec<u8>> {
        let end_len = at.checked_add(4)?;
        if end_len > buf.len() {
            return None;
        }
        let len = u32::from_le_bytes(buf[*at..end_len].try_into().unwrap()) as usize;
        let end = end_len.checked_add(len)?;
        if end > buf.len() {
            return None;
        }
        *at = end;
        Some(buf[end_len..end].to_vec())
    };
    let mut cursor = 0usize;
    let parsed = (|| {
        let f = read_slice(&plain, &mut cursor)?;
        let p = read_slice(&plain, &mut cursor)?;
        let t = read_slice(&plain, &mut cursor)?;
        (cursor == plain.len()).then_some((f, p, t))
    })();
    let Some((flow_bytes, flow_proof_bytes, tickets_bytes)) = parsed else {
        return Err(FlowEscrowOpenError::BlameVoter(FlowEscrowBlame {
            accused_voter_seat: escrow.voter_seat,
            dc: *dc,
            share_commit: escrow.share_commit,
            reason: FlowEscrowBlameReason::InvalidEscrowCiphertext,
        }));
    };
    if flow_share_commitment(dc, &flow_bytes, &flow_proof_bytes, &tickets_bytes) != escrow.share_commit {
        return Err(FlowEscrowOpenError::BlameVoter(FlowEscrowBlame {
            accused_voter_seat: escrow.voter_seat,
            dc: *dc,
            share_commit: escrow.share_commit,
            reason: FlowEscrowBlameReason::ShareCommitMismatch,
        }));
    }
    Ok(FlowOpenedEscrowPayload {
        flow_bytes,
        flow_proof_bytes,
        tickets_bytes,
    })
}

// ============================================================================
// 9. Unit Tests
// ============================================================================

/// In-process experiment only. One fresh seeded deal, one admitted sum, exactly
/// a threshold of honest seats. No node, serialization or remote query API.
/// See docs/notes/flow-clearing-fewer-openings.md for the missing proof and
/// durable release protocol. A rounded transcript is not a share privacy claim.
#[cfg(feature = "full")]
#[cfg(any(test, feature = "flow-clearing-search"))]
pub mod clearing_search {
    use super::*;
    use super::super::flow_keeper::{FlowClear, FlowLadder, GRAINS};
    use zeroize::Zeroizing;

    type Pair = [u64; 2];
    const LIMIT: i128 = 48 << 30;
    const _: () = assert!(FLOW_TICKS == 128 && FLOW_DEGREE == 2 * FLOW_TICKS);

    #[derive(Debug, PartialEq, Eq)]
    pub struct Opening {
        pub probes: [(u8, i64); 7],
        pub tick: u8,
        pub demand: u64,
        pub supply: u64,
        pub past_demand: u64,
        pub past_supply: u64,
        /// Submitted buy lots for reserve fees. Reuse demand when the tick is zero.
        pub fee_lots: Option<u64>,
        /// In venue trial order, with bought and sold grains.
        pub candidates: Vec<(FlowClear, u128, u128)>,
    }

    #[derive(Clone, Copy)]
    enum Query {
        Gap(u8),
        Buy(u8),
        Sell(u8),
    }

    impl Query {
        fn tag(self) -> [u8; 2] {
            match self {
                Self::Gap(t) => [0, t],
                Self::Buy(t) => [1, t],
                Self::Sell(t) => [2, t],
            }
        }

        fn project(self, poly: &CrtPoly) -> Pair {
            let t = usize::from(self.tag()[1]);
            let buys = |from: usize| poly[from..FLOW_TICKS].iter().fold([0, 0], |[a, b], &[x, y]| {
                [add_mod(a, x, Q0), add_mod(b, y, Q1)]
            });
            let sells = || poly[FLOW_TICKS..=FLOW_TICKS + t].iter().fold([0, 0], |[a, b], &[x, y]| {
                [add_mod(a, x, Q0), add_mod(b, y, Q1)]
            });
            match self {
                Self::Buy(_) => buys(t),
                Self::Sell(_) => sells(),
                Self::Gap(_) => {
                    let [a, b] = buys(t + 1);
                    let [x, y] = sells();
                    [sub_mod(a, x, Q0), sub_mod(b, y, Q1)]
                }
            }
        }
    }

    // A seat never signs or hands the receiver its full masked polynomial.
    struct Seat<'a> {
        secret: &'a FlowSeatSecret,
        local: Zeroizing<CrtPoly>,
    }

    fn message<const N: usize>(request: &[u8; 32], seat: u16, values: &[Pair; N]) -> [u8; 32] {
        let mut h = TurboShake256::new(0x1f);
        h.absorb(b"ssq/flow-curve/search-reply/v1").absorb(request).absorb(&seat.to_le_bytes());
        for r in values.as_flattened() {
            h.absorb_u64(*r);
        }
        let mut out = [0; 32];
        h.squeeze(&mut out);
        out
    }

    impl Seat<'_> {
        fn answer<const N: usize>(&self, request: &[u8; 32], queries: [Query; N]) -> ([Pair; N], [u8; 64]) {
            let values = queries.map(|q| q.project(&self.local));
            let msg = message(request, self.secret.seat, &values);
            (values, derive_seat_pubkey_and_sign(&self.secret.signing_secret, Some(&msg)).1)
        }
    }

    struct Search<'a> {
        key: &'a FlowEpochKey,
        seats: Vec<Seat<'a>>,
        weights: Vec<Pair>,
        history: [u8; 32],
        w: &'a CrtPoly,
    }

    impl Search<'_> {
        fn open<const N: usize>(&mut self, queries: [Query; N]) -> Result<[i64; N], FlowError> {
            let mut request = [0; 32];
            shake256_xof(&[b"ssq/flow-curve/search-round/v1", &self.history, queries.map(Query::tag).as_flattened()], &mut request);
            let mut residual = queries.map(|q| q.project(self.w));
            for (seat, &[a, b]) in self.seats.iter().zip(&self.weights) {
                let id = seat.secret.seat;
                let (values, sig) = seat.answer(&request, queries);
                let msg = message(&request, id, &values);
                if !verify_seat_signature(&self.key.seat_pubkeys[usize::from(id)], &msg, &sig) {
                    return Err(FlowError::InvalidShareSignature(id));
                }
                for (r, [x, y]) in residual.iter_mut().zip(values) {
                    r[0] = sub_mod(r[0], mul_mod(x, a, Q0), Q0);
                    r[1] = sub_mod(r[1], mul_mod(y, b, Q1), Q1);
                }
            }
            let mut transcript = TurboShake256::new(0x1f);
            transcript.absorb(b"ssq/flow-curve/search-answer/v1").absorb(&request);
            let mut out = [0; N];
            for (answer, pair) in out.iter_mut().zip(residual) {
                let z = crt_reconstruct_centered(pair);
                let m = (z + (FLOW_DELTA as i128 / 2)) >> FLOW_DELTA_SHIFT;
                if (z - m * FLOW_DELTA as i128).abs() > FLOW_MAX_DECRYPT_NOISE {
                    return Err(FlowError::DecryptionNoiseOutOfBounds);
                }
                if m.abs() > LIMIT {
                    return Err(FlowError::AggregateVolumeOverflow);
                }
                *answer = m as i64;
                transcript.absorb_u64(pair[0]).absorb_u64(pair[1]);
            }
            transcript.squeeze(&mut self.history);
            Ok(out)
        }
    }

    /// Set reserve for the fee-bearing, owner-settled path including refunds.
    /// Compare with full opening on separate test deals. Batch membership,
    /// single-limit admission, quantity bounds and fresh key provenance are
    /// preconditions. An aggregate alone cannot certify any of them.
    pub fn clear(
        deal: &FlowKeyDeal, ids: &[u16], agg: &FlowBatchAggregate, seq: u64, ladder: &FlowLadder, reserve: bool,
    ) -> Result<Opening, FlowError> {
        let key = &deal.epoch_key;
        key.check_shape()?;
        // Fixed threshold subset, so there are no extra codeword positions.
        if !(2..=48).contains(&agg.order_count) || ids.len() != key.sharing_degree() + 1
            || key.num_seats() != deal.seat_secrets.len() || !ids.windows(2).all(|w| w[0] < w[1])
            || ids.iter().any(|&i| usize::from(i) >= key.num_seats() || deal.seat_secrets[usize::from(i)].seat != i)
        {
            return Err(FlowError::InvalidParameters);
        }
        let mut context = [0; 32];
        let roster: Vec<_> = ids.iter().flat_map(|i| i.to_le_bytes()).collect();
        shake256_xof(&[b"ssq/flow-curve/search/v1", &key.to_bytes(), &seq.to_le_bytes(), &agg.to_bytes(),
            &[u8::from(reserve)], &roster], &mut context);
        let seats = ids.iter().map(|&id| {
            let secret = &deal.seat_secrets[usize::from(id)];
            let local = Zeroizing::new(secret.masked_decryption(agg, seq, Some(&context))?);
            Ok(Seat { secret, local })
        }).collect::<Result<Vec<_>, FlowError>>()?;
        let mut search = Search { key, seats, weights: lagrange_at_zero_crt(ids), history: context, w: &agg.w_sum };
        let (mut lo, mut hi) = (0u8, (FLOW_TICKS - 1) as u8);
        let (mut lower, mut upper) = (0, 0);
        let mut probes = [(0, 0); 7];
        for probe in &mut probes {
            let m = lo + (hi - lo) / 2;
            let [g] = search.open([Query::Gap(m)])?;
            *probe = (m, g);
            if g > 0 {
                lo = m + 1;
                lower = g;
            } else {
                hi = m;
                upper = g;
            }
        }
        let tick = lo;
        let (d, s, fee) = if reserve && tick != 0 {
            let [d, s, total] = search.open([Query::Buy(tick), Query::Sell(tick), Query::Buy(0)])?;
            (d, s, Some(total))
        } else {
            let [d, s] = search.open([Query::Buy(tick), Query::Sell(tick)])?;
            (d, s, reserve.then_some(d))
        };
        let pd = if tick == 127 { 0 } else { s + upper };
        let ps = if tick == 0 { 0 } else { d - lower };
        if !(0..=d.min(s)).contains(&pd) || !(0..=d.min(s)).contains(&ps) || fee.is_some_and(|n| n < d) {
            return Err(FlowError::InvalidParameters);
        }
        let (demand, supply, past_demand, past_supply) = (d as u64, s as u64, pd as u64, ps as u64);
        let mut candidates = Vec::new();
        let (long, past, short) = if d >= s { (demand, past_demand, supply) } else { (supply, past_supply, demand) };
        if short > 0 {
            // At most 48 * 2^30 lots. Both the numerator and each grain total fit u64.
            let num = GRAINS * (short - past);
            let den = long - past;
            let low = num.checked_div(den).unwrap_or(GRAINS);
            let high = if den == 0 { GRAINS } else { num.div_ceil(den) };
            for k in low..=high {
                let (kb, ks) = if d >= s { (k, GRAINS) } else { (GRAINS, k) };
                if let Some(c) = FlowClear::new(ladder, tick, kb, ks) {
                    let bought = GRAINS * past_demand + kb * (demand - past_demand);
                    let sold = GRAINS * past_supply + ks * (supply - past_supply);
                    candidates.push((c, u128::from(bought), u128::from(sold)));
                }
            }
        }
        // FlowClear::clearings lets owners collect an unmatched escrow.
        // Strictly better orders would still fill at zero marginal rations.
        if reserve && candidates.is_empty() && past_demand == 0 && past_supply == 0 {
            if let Some(c) = FlowClear::new(ladder, tick, 0, 0) {
                candidates.push((c, 0, 0));
            }
        }
        Ok(Opening { probes, tick, demand, supply, past_demand, past_supply, fee_lots: fee.map(|n| n as u64), candidates })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rank_dot_matches_reducing_each_product() {
        let mut a = zero_crt_vec();
        let mut b = zero_crt_vec();
        for j in 0..FLOW_RANK {
            for i in 0..FLOW_DEGREE {
                let n = (i * j) as u64;
                a[j][i] = [Q0 - 1 - n, Q1 - 1 - 2 * n];
                b[j][i] = [Q0 - 1 - n * n, Q1 - 1 - 3 * n];
            }
        }
        let mut expected = [[0; 2]; FLOW_DEGREE];
        for j in 0..FLOW_RANK {
            crt_ntt_pointwise_mul_acc(&mut expected, &a[j], &b[j]);
        }
        assert_eq!(crt_ntt_dot(|j| &a[j], &b), expected);
        assert_eq!(expected[0], [FLOW_RANK as u64; 2]);
    }

    #[test]
    fn streamed_flow_matches_decompressed_orders_across_a_chunk() {
        let mut ct = FlowOrderCiphertext {
            venue_id: [9; 32], escrow_note_cm: [1; 32],
            u_compressed: vec![0xff; FLOW_U_COMPRESSED_BYTES],
            w_compressed: vec![0xff; FLOW_W_COMPRESSED_BYTES],
        };
        let mut sum = FlowBatchAccumulator::new();
        sum.push(&ct).unwrap();
        ct.venue_id[0] ^= 1;
        assert_eq!(sum.push(&ct), Err(FlowError::VenueMismatch));
        ct.venue_id[0] ^= 1;
        ct.w_compressed.pop();
        assert_eq!(sum.push(&ct), Err(FlowError::MalformedCiphertext));
        ct.w_compressed.push(0xff);
        // Fast-forward 256 full 65,536-order chunks (16,777,216 pushes) while calling `push`
        // at every chunk boundary so the `% FLOW_MODULUS_Q` reduction in `push` is exercised
        // past the `u128` overflow thresholds of both `u` (4,194,304) and `w` (16,777,216).
        // Deleting the reduction overflows `u128` inside `push` (panics in debug; wraps mod
        // `2^128` in release and mismatches `Q0`/`Q1` CRT residues).
        assert_eq!(sum.count, 1);
        let one_u = sum.u.clone();
        let one_w = sum.w;
        for chunk in 0..256u32 {
            if chunk > 0 {
                sum.push(&ct).unwrap();
            }
            for (x, &one) in sum.u.iter_mut().flatten().zip(one_u.iter().flatten()) {
                *x = x.wrapping_add(one * 65_535);
            }
            for (x, &one) in sum.w.iter_mut().zip(&one_w) {
                *x = x.wrapping_add(one * 65_535);
            }
            sum.count += 65_535;
        }
        assert_eq!(sum.count, 256 * 65_536);
        sum.push(&ct).unwrap();
        let ct2 = FlowOrderCiphertext {
            venue_id: ct.venue_id,
            escrow_note_cm: [2; 32],
            u_compressed: (0..FLOW_U_COMPRESSED_BYTES).map(|i| ((i * 37 + 13) & 0xff) as u8).collect(),
            w_compressed: (0..FLOW_W_COMPRESSED_BYTES).map(|i| ((i * 53 + 7) & 0xff) as u8).collect(),
        };
        sum.push(&ct2).unwrap();
        let reps = 256u64 * 65_536 + 1;
        let total = (reps + 1) as u32;
        let got = sum.finish(total).unwrap();
        let combine = |[a, b]: [u64; 2], [c, d]: [u64; 2]| [
            add_mod(mul_mod(a, reps, Q0), c, Q0),
            add_mod(mul_mod(b, reps, Q1), d, Q1),
        ];
        let u = ct.decompress_u().unwrap();
        let u2 = ct2.decompress_u().unwrap();
        assert!(got
            .u_sum
            .iter()
            .flatten()
            .zip(u.iter().flatten().zip(u2.iter().flatten()))
            .all(|(&x, (&y, &y2))| x == combine(y, y2)));
        let w = ct.decompress_w().unwrap();
        let w2 = ct2.decompress_w().unwrap();
        let expected_w: CrtPoly = std::array::from_fn(|i| combine(w[i], w2[i]));
        assert_eq!(got.w_sum, expected_w);
        assert_eq!(got.venue_id, ct.venue_id);
        assert_eq!(got.order_count, total);
        assert!(matches!(FlowBatchAccumulator::new().finish(1), Err(FlowError::InvalidParameters)));
        assert_eq!(try_sum_flow_batch(ct.venue_id, &[]).unwrap().venue_id, ct.venue_id);
    }

    const PAYEE: FlowPayee = FlowPayee { money_owner: [0x71; 32], goods_owner: [0x72; 32], salt: [0x73; 24] };

    fn make_escrow_note(
        venue_id: [u8; 32],
        schedule: &FlowStepSchedule,
        collateral_per_lot: u64,
        amount: u64,
        seed: u8,
    ) -> DrgPool5Note {
        DrgPool5Note {
            asset_id: [0x11; 32],
            amount,
            owner_root: [seed; 32],
            app_tag: flow_escrow_app_tag(&venue_id, &escrow_terms(schedule, Some(&PAYEE)).unwrap(), collateral_per_lot),
            salt: [seed ^ 0x5a; 24],
        }
    }

    #[cfg(feature = "full")]
    #[test]
    fn projected_openings_match_full_clearing() {
        use super::super::flow_keeper::{FlowClear, FlowLadder, clearing_fee, clearing_tick};
        use std::time::Instant;
        use FlowSide::{Buy, Sell};

        // Identical test keys with independent reservation books. A real seat
        // must refuse the second mode, even on the very same aggregate.
        let fresh = || FlowKeyDeal::deal_seeded([98; 32], 4, 3, 0, 0).unwrap();
        let prss = (fresh(), fresh());
        let predealt = || FlowKeyDeal::deal_seeded([99; 32], 12, 9, 200, 2).unwrap();
        let slab = (predealt(), predealt());
        assert!(slab.1.seat_secrets[0].uses_predealt_hints());
        let venue = [81; 32];
        let ladder = FlowLadder { base: 2, step: 1, size: 4 };
        let order = |side, limit_tick, lot_qty| FlowOrderSpec { side, limit_tick, lot_qty };
        let mut random = 0x56a0_2573_90cb_d634u64;
        let mut draw = || {
            random ^= random << 13;
            random ^= random >> 7;
            random ^= random << 17;
            random
        };
        let mut timings = [Vec::new(), Vec::new()];
        let mut counts = [0usize; 3];
        let mut seen = [false; FLOW_TICKS];
        for seq in 0..202u64 {
            let (baseline, trial) = if seq < 200 { &prss } else { &slab };
            let ids: Vec<u16> = match seq {
                200 => (0..9).collect(),
                201 => (3..12).collect(),
                _ => (0u16..4).filter(|&i| u64::from(i) != seq % 4).collect(),
            };
            let specs = match seq {
                // Every leaf, including both endpoints. Nonintegral seller ration.
                0..=127 => vec![order(Buy, 127, 2), order(Sell, seq as u8, 3)],
                128 => vec![order(Buy, 20, 3), order(Sell, 10, 2)],
                129 => vec![order(Sell, 1, 1), order(Sell, 1, 1)],
                130 => vec![order(Buy, 1, 2), order(Sell, 0, 2)],
                131 => (0..48).map(|j| order(if j == 0 { Sell } else { Buy }, 63, 1 << 30)).collect(),
                132 => vec![order(Buy, 127, 1 << 30); 48],
                133 => vec![order(Buy, 127, 2), order(Buy, 64, 5), order(Sell, 64, 2)],
                134 => vec![order(Buy, 63, 3), order(Sell, 63, 6)],
                135 => vec![order(Sell, 0, 1 << 30); 48],
                200 | 201 => vec![order(Buy, 91, 7), order(Sell, 13, 4)],
                _ => (0..2 + draw() % 47).map(|_| {
                    order(if draw() & 1 == 0 { Buy } else { Sell }, (draw() % 128) as u8, 1 + draw() % 100_000)
                }).collect(),
            };
            let mut sum = FlowBatchAccumulator::new();
            for (i, &spec) in specs.iter().enumerate() {
                let collateral = ladder.collateral(spec.side, spec.limit_tick).unwrap();
                let sched = FlowStepSchedule::from_limit_order(spec).unwrap();
                let note = make_escrow_note(venue, &sched, collateral, spec.lot_qty * collateral, i as u8);
                let mut seed = [0; 32];
                seed[..8].copy_from_slice(&seq.to_le_bytes());
                seed[8] = i as u8;
                let (ct, _) = encrypt_flow_limit_order(&baseline.epoch_key, venue, spec, collateral, note, PAYEE, &seed).unwrap();
                sum.push(&ct).unwrap();
            }
            let agg = sum.finish(specs.len() as u32).unwrap();
            let reserve = seq % 2 == 0;
            let full = || {
                let start = Instant::now();
                let shares: Vec<_> = ids.iter().map(|&i| baseline.seat_secrets[i as usize].partial_decrypt(&agg, seq).unwrap()).collect();
                let curve = reconstruct_excess_demand(&baseline.epoch_key, &agg, seq, &shares).unwrap();
                let clears = if reserve { FlowClear::clearings(&ladder, &curve) } else { FlowClear::candidates(&ladder, &curve) };
                let candidates = clears.into_iter().map(|c| {
                    (c, c.bought(&curve), c.sold(&curve))
                }).collect::<Vec<_>>();
                (curve, candidates, start.elapsed().as_nanos())
            };
            let projected = || {
                let start = Instant::now();
                let got = clearing_search::clear(trial, &ids, &agg, seq, &ladder, reserve).unwrap();
                (got, start.elapsed().as_nanos())
            };
            let ((curve, candidates, ns), (got, ns2)) = if seq % 4 < 2 {
                (full(), projected())
            } else {
                let result = projected();
                (full(), result)
            };
            if (136..200).contains(&seq) {
                timings[usize::from(reserve)].push((ns as i128, ns2 as i128));
            }
            let t = usize::from(clearing_tick(&curve));
            let d = curve.buy_demand_by_tick;
            let s = curve.sell_supply_by_tick;
            seen[t] = true;
            counts[candidates.len()] += 1;
            assert_eq!(usize::from(got.tick), t);
            assert_eq!((got.demand, got.supply), (d[t], s[t]));
            assert_eq!(got.past_demand, d.get(t + 1).copied().unwrap_or(0));
            assert_eq!(got.past_supply, t.checked_sub(1).map_or(0, |i| s[i]));
            assert_eq!(got.fee_lots, reserve.then_some(d[0]));
            if let Some(lots) = got.fee_lots {
                assert_eq!(clearing_fee(lots, false), clearing_fee(d[0], true));
            }
            for (m, g) in got.probes {
                let i = usize::from(m);
                assert_eq!(g, d[i + 1] as i64 - s[i] as i64);
            }
            assert_eq!(got.candidates, candidates, "batch {seq}");
            for (c, bought, sold) in &got.candidates {
                let fill = |side| specs.iter().filter(|o| o.side == side)
                    .map(|o| u128::from(o.lot_qty * c.share(side, o.limit_tick))).sum::<u128>();
                assert_eq!((fill(Buy), fill(Sell)), (*bought, *sold));
            }
            if seq == 1 {
                assert_eq!(got.candidates.iter().map(|(c, b, s)| (c.k_sell, *b, *s)).collect::<Vec<_>>(),
                    [(170, 512, 510), (171, 512, 513)]);
            }
            if seq == 129 {
                assert!(got.candidates.is_empty());
            }
            if seq == 132 {
                let refund = FlowClear::new(&ladder, 127, 0, 0).unwrap();
                assert_eq!(got.candidates, [(refund, 0, 0)]);
            }
            if seq == 133 {
                assert_eq!(got.candidates[0].0.k_buy, 0);
            }
            if matches!(seq, 1 | 2 | 200 | 201) {
                assert_eq!(projected().0, got);
                assert_eq!(trial.seat_secrets[usize::from(ids[0])].partial_decrypt(&agg, seq), Err(FlowError::ConflictingRelease));
                assert_eq!(clearing_search::clear(trial, &ids, &agg, seq, &ladder, !reserve), Err(FlowError::ConflictingRelease));
                assert_eq!(clearing_search::clear(baseline, &ids, &agg, seq, &ladder, reserve), Err(FlowError::ConflictingRelease));
            }
            if seq == 1 {
                for bad in [&ids[..2], &[0, 0, 3], &[0, 2, 4]] {
                    assert_eq!(clearing_search::clear(trial, bad, &agg, seq, &ladder, reserve), Err(FlowError::InvalidParameters));
                }
            }
        }
        assert!(seen.into_iter().all(|v| v) && counts.into_iter().all(|n| n > 0));
        eprintln!("202 batches, 128 ticks, candidate counts (0,1,2) {counts:?}");
        for (reserve, samples) in timings.iter().enumerate() {
            assert_eq!(samples.len(), 32);
            let stats = |f: fn(&(i128, i128)) -> i128| {
                let mut times: Vec<_> = samples.iter().map(f).collect();
                times.sort_unstable();
                let n = times.len();
                ((times[(n - 1) / 2] + times[n / 2]) / 2, times[(95 * n).div_ceil(100) - 1])
            };
            eprintln!("reserve={reserve}, 32 random batches, serial 3/4 seats, (median,p95) ns: full {:?}, projected {:?}, paired delta {:?}",
                stats(|p| p.0), stats(|p| p.1), stats(|p| p.1 - p.0));
        }
    }

    /// A seat that starts again from its file gives the share that it gave before, and its file is no other seat's and no other deal's.
    #[test]
    fn a_seats_secret_reads_back_from_its_file() {
        let of = |seed: u8| FlowKeyDeal::deal_seeded([seed; 32], 4, 3, 0, 0).unwrap();
        let (deal, other) = (of(1), of(2));
        let agg = FlowBatchAggregate { venue_id: [3; 32], order_count: 2, u_sum: [[[5, 6]; FLOW_DEGREE]; FLOW_RANK], w_sum: [[7, 8]; FLOW_DEGREE] };
        for s in &deal.seat_secrets {
            let b = s.to_bytes().unwrap();
            let again = FlowSeatSecret::from_bytes(&b).unwrap();
            assert!(again.is_of(&deal.epoch_key) && !again.is_of(&other.epoch_key));
            assert_eq!(again.partial_decrypt(&agg, 9).unwrap(), s.partial_decrypt(&agg, 9).unwrap());
            assert!(FlowSeatSecret::from_bytes(&b[..b.len() - 1]).is_err() && FlowSeatSecret::from_bytes(&[&b[..], &[0]].concat()).is_err());
        }
        // Pads that are good for one batch are in no file.
        assert!(FlowKeyDeal::deal_seeded([1; 32], 12, 9, 0, 1).unwrap().seat_secrets[0].to_bytes().is_none());
    }

    #[test]
    fn crt_ntt_roundtrip_negacyclic_convolution_and_lean_kat() {
        let mut a0 = [0u64; FLOW_DEGREE];
        let mut b0 = [0u64; FLOW_DEGREE];
        let mut a1 = [0u64; FLOW_DEGREE];
        let mut b1 = [0u64; FLOW_DEGREE];
        for i in 0..FLOW_DEGREE {
            let iu = i as u128;
            a0[i] = ((17 * iu * iu + 5 * iu + 3) % (Q0 as u128)) as u64;
            b0[i] = ((29 * iu * iu * iu + 11 * iu + 7) % (Q0 as u128)) as u64;
            a1[i] = ((17 * iu * iu + 5 * iu + 3) % (Q1 as u128)) as u64;
            b1[i] = ((29 * iu * iu * iu + 11 * iu + 7) % (Q1 as u128)) as u64;
        }
        let na0 = ntt256_q0(a0);
        let na1 = ntt256_q1(a1);
        // Exact KAT values pinned in Lean `PanZk.Pool.FlowCurve`:
        assert_eq!(na0[0], 933_438_932_959_405_866);
        assert_eq!(na0[1], 1_483_459_353_827_318_404);
        assert_eq!(na1[0], 266_190_237_862_487_250);
        assert_eq!(na1[1], 2_245_139_251_867_000_032);
        assert_eq!(intt256_q0(na0), a0);
        assert_eq!(intt256_q1(na1), a1);

        let nb0 = ntt256_q0(b0);
        let mut prod0 = [0u64; FLOW_DEGREE];
        for i in 0..FLOW_DEGREE {
            prod0[i] = mul_mod(na0[i], nb0[i], Q0);
        }
        let got0 = intt256_q0(prod0);
        let mut want0 = [0u64; FLOW_DEGREE];
        for i in 0..FLOW_DEGREE {
            for j in 0..FLOW_DEGREE {
                let p = mul_mod(a0[i], b0[j], Q0);
                if i + j < FLOW_DEGREE {
                    want0[i + j] = add_mod(want0[i + j], p, Q0);
                } else {
                    want0[i + j - FLOW_DEGREE] = sub_mod(want0[i + j - FLOW_DEGREE], p, Q0);
                }
            }
        }
        assert_eq!(got0, want0);
    }

    #[test]
    fn five_ntt_proof_hook_rejects_malformed_and_underfunded_orders() {
        let deal = FlowKeyDeal::deal_seeded([0x42; 32], 4, 3, 0, 0).unwrap();
        for cert in &deal.v3s_certs {
            let dealer = &deal.seat_secrets[usize::from(cert.dealer_seat)];
            assert!(cert.verify_opening(&deal.epoch_key.matrix_seed, &cert.b_dealer_ntt, dealer));
            assert!(!cert.verify_opening(&[0; 32], &cert.b_dealer_ntt, dealer));
        }

        let venue = [0xAA; 32];
        let spec = FlowOrderSpec {
            side: FlowSide::Buy,
            lot_qty: 250,
            limit_tick: 64,
        };
        let sched = FlowStepSchedule::from_limit_order(spec).unwrap();
        let good_note = make_escrow_note(venue, &sched, 1_000, 250_000, 7);
        let (ct, wit) = encrypt_flow_limit_order(
            &deal.epoch_key,
            venue,
            spec,
            1_000,
            good_note,
            PAYEE,
            &[0x99; 32],
        )
        .unwrap();
        verify_flow_order_ntt_relation(&deal.epoch_key, &ct, &wit).unwrap();

        // Wire round-trip of ciphertext & epoch key
        assert_eq!(
            FlowOrderCiphertext::from_bytes(&ct.to_bytes()).unwrap(),
            ct
        );
        assert_eq!(
            FlowEpochKey::from_bytes(&deal.epoch_key.to_bytes()).unwrap(),
            deal.epoch_key
        );

        // Underfunded escrow note rejected
        let poor_note = make_escrow_note(venue, &sched, 1_000, 249_999, 8);
        assert!(matches!(
            encrypt_flow_limit_order(&deal.epoch_key, venue, spec, 1_000, poor_note, PAYEE, &[0x99; 32]),
            Err(FlowError::InsufficientEscrowCollateral { .. })
        ));

        // Poisoning `w_compressed` to inject $0.0001 malformed volume is caught by 26-NTT relation!
        let mut poisoned = ct.clone();
        poisoned.w_compressed[64 * 13 + 12] ^= 0x40;
        assert_eq!(
            verify_flow_order_ntt_relation(&deal.epoch_key, &poisoned, &wit),
            Err(FlowError::NttRelationFailed)
        );
    }

    #[test]
    fn thousand_order_homomorphic_batch_and_threshold_4kb_partial_decrypt() {
        // Test 1: N = 7, f = 2, threshold = 2f + 1 = 5 (> 2/3 collusion resistance, non-interactive PRSS)
        let deal = FlowKeyDeal::deal_seeded([0x77; 32], 7, 5, 0, 0).unwrap();
        let venue = [0x33; 32];
        let mut orders = Vec::with_capacity(1_024);
        let mut expected_buy_steps = [0u64; FLOW_TICKS];
        let mut expected_sell_steps = [0u64; FLOW_TICKS];

        // Generate 64 distinct base ciphertexts and replicate/mix to 1,024 orders for fast test coverage
        let mut templates = Vec::with_capacity(64);
        for k in 0..64u64 {
            let side = if k % 2 == 0 { FlowSide::Buy } else { FlowSide::Sell };
            let tick = ((k * 19 + 7) % 128) as u8;
            let qty = 100 + 17 * k;
            let spec = FlowOrderSpec {
                side,
                lot_qty: qty,
                limit_tick: tick,
            };
            let sched = FlowStepSchedule::from_limit_order(spec).unwrap();
            let note = make_escrow_note(venue, &sched, 10, qty * 10, k as u8);
            let mut seed = [0u8; 32];
            seed[..8].copy_from_slice(&k.to_le_bytes());
            let (ct, wit) =
                encrypt_flow_limit_order(&deal.epoch_key, venue, spec, 10, note, PAYEE, &seed).unwrap();
            if k < 4 {
                verify_flow_order_ntt_relation(&deal.epoch_key, &ct, &wit).unwrap();
            }
            templates.push((spec, ct));
        }

        for idx in 0..1_024usize {
            let (spec, ref ct) = templates[idx % 64];
            match spec.side {
                FlowSide::Buy => expected_buy_steps[spec.limit_tick as usize] += spec.lot_qty,
                FlowSide::Sell => expected_sell_steps[spec.limit_tick as usize] += spec.lot_qty,
            }
            orders.push(ct.clone());
        }

        let agg = sum_flow_batch(&orders);
        assert_eq!(agg.order_count, 1_024);

        let log_seq = 9_876_543u64;
        let all_shares: Vec<FlowBatchShare> = deal
            .seat_secrets
            .iter()
            .map(|sk| sk.partial_decrypt(&agg, log_seq).unwrap())
            .collect();
        assert_eq!(all_shares[0].d_share.len() * 16, 4_096);
        assert_eq!(
            FlowBatchShare::from_bytes(&all_shares[0].to_bytes()).unwrap(),
            all_shares[0]
        );

        // Fewer than t = 5 shares (2f = 4 colluding validators) is rejected!
        assert!(matches!(
            reconstruct_excess_demand(&deal.epoch_key, &agg, log_seq, &all_shares[..4]),
            Err(FlowError::InsufficientQuorumWeight { got: 4, need: 5 })
        ));

        // Arbitrary 5-of-7 subset `[0, 2, 3, 5, 6]` reconstructs the exact 1,024-order curve!
        let subset = vec![
            all_shares[0].clone(),
            all_shares[2].clone(),
            all_shares[3].clone(),
            all_shares[5].clone(),
            all_shares[6].clone(),
        ];
        let curve = reconstruct_excess_demand(&deal.epoch_key, &agg, log_seq, &subset).unwrap();
        assert_eq!(
            AggregateExcessDemand::from_bytes(&curve.to_bytes()).unwrap(),
            curve
        );

        // Verify prefix/suffix sums and monotonicity
        let mut want_buy = [0u64; FLOW_TICKS];
        let mut rb = 0u64;
        for t in (0..FLOW_TICKS).rev() {
            rb += expected_buy_steps[t];
            want_buy[t] = rb;
        }
        let mut want_sell = [0u64; FLOW_TICKS];
        let mut rs = 0u64;
        for t in 0..FLOW_TICKS {
            rs += expected_sell_steps[t];
            want_sell[t] = rs;
        }
        assert_eq!(curve.buy_demand_by_tick, want_buy);
        assert_eq!(curve.sell_supply_by_tick, want_sell);
        for t in 0..(FLOW_TICKS - 1) {
            assert!(curve.buy_demand_by_tick[t] >= curve.buy_demand_by_tick[t + 1]);
            assert!(curve.sell_supply_by_tick[t] <= curve.sell_supply_by_tick[t + 1]);
            assert!(curve.excess_demand_at(t) >= curve.excess_demand_at(t + 1));
        }

        // All 7 shares also verify and reconstruct identically; corrupting share 6's payload
        // (even if re-signed by a Byzantine validator) is caught by the RS codeword screen!
        let full_curve =
            reconstruct_excess_demand(&deal.epoch_key, &agg, log_seq, &all_shares).unwrap();
        assert_eq!(full_curve, curve);

        let mut byzantine = all_shares.clone();
        byzantine[6].d_share[0][0] = add_mod(byzantine[6].d_share[0][0], 1, Q0);
        let msg6 = flow_share_signing_message(
            &byzantine[6].venue_id,
            byzantine[6].log_seq,
            byzantine[6].seat,
            &byzantine[6].d_share,
        );
        byzantine[6].signature =
            derive_seat_pubkey_and_sign(&deal.seat_secrets[6].signing_secret, Some(&msg6)).1;
        assert_eq!(
            reconstruct_excess_demand(&deal.epoch_key, &agg, log_seq, &byzantine),
            Err(FlowError::InconsistentShareCodeword)
        );

        // Test 2: Large committee N = 27, t = 19 (> 2/3) quorum-folded backup recovery with 8 dropouts!
        let deal27 = FlowKeyDeal::deal_seeded([0x27; 32], 27, 19, 100, 4).unwrap();
        let spec27 = FlowOrderSpec {
            side: FlowSide::Sell,
            lot_qty: 777,
            limit_tick: 40,
        };
        let sched27 = FlowStepSchedule::from_limit_order(spec27).unwrap();
        let note27 = make_escrow_note(venue, &sched27, 1, 777, 27);
        let (ct27, _) =
            encrypt_flow_limit_order(&deal27.epoch_key, venue, spec27, 1, note27, PAYEE, &[0x28; 32])
                .unwrap();
        let agg27 = sum_flow_batch(&[ct27]);

        // Both non-interactive hint-slab partial_decrypt AND ANCHOR quorum-folded partial_decrypt work!
        let slab_shares: Vec<_> = deal27.seat_secrets[8..27]
            .iter()
            .map(|sk| sk.partial_decrypt(&agg27, 102).unwrap())
            .collect();
        let c_slab =
            reconstruct_excess_demand(&deal27.epoch_key, &agg27, 102, &slab_shares).unwrap();
        assert_eq!(c_slab.sell_supply_by_tick[39], 0);
        assert_eq!(c_slab.sell_supply_by_tick[40], 777);
        assert_eq!(c_slab.sell_supply_by_tick[127], 777);

        let quorum27: Vec<u16> = (4u16..23u16).collect(); // 19 surviving seats, 8 offline
        let q_shares: Vec<_> = quorum27
            .iter()
            .map(|&s| {
                deal27.seat_secrets[s as usize]
                    .partial_decrypt_for_quorum(&agg27, 999_999, &quorum27)
                    .unwrap()
            })
            .collect();
        let c_quorum = reconstruct_excess_demand_quorum_folded(
            &deal27.epoch_key,
            &agg27,
            999_999,
            &q_shares,
        )
        .unwrap();
        assert_eq!(c_quorum.sell_supply_by_tick, c_slab.sell_supply_by_tick);
    }

    /// A batch of one trader and one cover, opened as every batch is.
    #[test]
    fn a_lone_trader_is_one_of_many_under_a_cover() {
        let (venue, bound, seq) = ([0x51; 32], 1_000u64, 9u64);
        let deal = FlowKeyDeal::deal_seeded([0x15; 32], 4, 3, 0, 0).unwrap();
        let trade = FlowStepSchedule::from_limit_order(FlowOrderSpec { side: FlowSide::Buy, lot_qty: 300, limit_tick: 70 }).unwrap();
        let cover = ambient_cover(&[7; 32], &venue, seq, bound).unwrap();
        let sent = |s: &FlowStepSchedule, lots: u64, seed: u8| {
            // A cover has many ticks, and so nobody that it names to be paid.
            let payee = s.as_limit_order().map(|_| PAYEE);
            let app_tag = flow_escrow_app_tag(&venue, &escrow_terms(s, payee.as_ref()).unwrap(), 2);
            let note = DrgPool5Note { asset_id: [0x11; 32], amount: 2 * lots, owner_root: [seed; 32], app_tag, salt: [seed; 24] };
            let (ct, wit) = encrypt_flow_order(&deal.epoch_key, venue, s.clone(), 2, note, payee, &[seed; 32]).unwrap();
            verify_flow_order_ntt_relation(&deal.epoch_key, &ct, &wit).unwrap();
            ct
        };
        let agg = sum_flow_batch(&[sent(&trade, 300, 1), sent(&cover, ambient_escrow_lots(bound), 2)]);
        let shares: Vec<_> = deal.seat_secrets.iter().map(|s| s.partial_decrypt(&agg, seq).unwrap()).collect();
        let shown = reconstruct_excess_demand(&deal.epoch_key, &agg, seq, &shares).unwrap();
        // The steps that the published demand and supply say (Lean `steps_of_published`).
        let (d, s) = (shown.buy_demand_by_tick, shown.sell_supply_by_tick);
        let seen = FlowStepSchedule {
            buy_steps: core::array::from_fn(|t| d[t] - d.get(t + 1).unwrap_or(&0)),
            sell_steps: core::array::from_fn(|t| s[t] - if t == 0 { 0 } else { s[t - 1] }),
        };
        // The one who made the cover reads the trade, and nobody can say that it was not another.
        let left: [u64; FLOW_TICKS] = core::array::from_fn(|t| seen.buy_steps[t] - cover.buy_steps[t]);
        assert_eq!((left, seen.sell_steps), (trade.buy_steps, cover.sell_steps));
        assert!(ambient_candidates_log2(&seen, bound) > 1_500.0);
        // Without a cover the sum has the trade in it and nothing else.
        assert_eq!(ambient_overlap(&trade, &trade, bound), 1.0);
        let other = FlowStepSchedule::from_limit_order(FlowOrderSpec { side: FlowSide::Sell, lot_qty: 300, limit_tick: 70 }).unwrap();
        let both = (701.0f64 / 1001.0).powi(2);
        assert!((ambient_overlap(&trade, &other, bound) - both).abs() < 1e-12);
        assert_eq!(ambient_overlap(&trade, &other, 299), 0.0, "a trade larger than the cover's bound is seen");
    }

    #[test]
    fn a_cover_is_of_its_batch_and_its_sides_are_apart() {
        let of = |seq, bound| ambient_cover(&[7; 32], &[1; 32], seq, bound).unwrap();
        assert_eq!(of(3, 5), of(3, 5));
        assert_ne!(of(3, 5), of(4, 5));
        let c = of(3, 5);
        assert!(c.buy_steps.iter().chain(&c.sell_steps).all(|x| *x <= 5));
        assert_ne!(c.buy_steps, c.sell_steps);
        assert_ne!(c.max_buy_lots(), c.max_sell_lots());
        // Every number comes about as often as another: 256 draws of each of 400 batches over 6 numbers.
        let mut n = [0u32; 6];
        for seq in 0..400 {
            let c = of(seq, 5);
            c.buy_steps.iter().chain(&c.sell_steps).for_each(|x| n[*x as usize] += 1);
        }
        assert!(n.iter().all(|k| k.abs_diff(102_400 / 6) < 700), "{n:?}");
        for bad in [0, FLOW_MAX_AGGREGATE_LOTS / FLOW_TICKS as u64 + 1] {
            assert_eq!(ambient_cover(&[7; 32], &[1; 32], 0, bad), Err(FlowError::InvalidParameters));
        }
    }

    #[test]
    fn zero_pubkey_seat_and_share_are_rejected() {
        let deal = FlowKeyDeal::deal_seeded([0x55; 32], 4, 3, 0, 0).unwrap();
        let venue = [0x22; 32];
        let spec = FlowOrderSpec { side: FlowSide::Buy, lot_qty: 50, limit_tick: 32 };
        let sched = FlowStepSchedule::from_limit_order(spec).unwrap();
        let note = make_escrow_note(venue, &sched, 10, 500, 1);
        let (ct, _) = encrypt_flow_limit_order(&deal.epoch_key, venue, spec, 10, note, PAYEE, &[0x44; 32]).unwrap();
        let agg = sum_flow_batch(&[ct]);
        let mut shares: Vec<FlowBatchShare> = deal.seat_secrets.iter().take(3).map(|s| s.partial_decrypt(&agg, 7).unwrap()).collect();

        // Direct signature check must reject an all-zero pubkey regardless of signature bytes.
        let msg = flow_share_signing_message(&shares[0].venue_id, shares[0].log_seq, shares[0].seat, &shares[0].d_share);
        assert!(!verify_seat_signature(&[0u8; 32], &msg, &[0u8; 64]));
        assert!(!verify_seat_signature(&[0u8; 32], &msg, &shares[0].signature));

        // An epoch key with a zero seat pubkey must fail shape check, deserialization, and reconstruction.
        let mut zero_key = deal.epoch_key.clone();
        zero_key.seat_pubkeys[0] = [0u8; 32];
        assert_eq!(zero_key.check_shape(), Err(FlowError::InvalidParameters));
        assert_eq!(FlowEpochKey::from_bytes(&zero_key.to_bytes()), Err(FlowError::InvalidParameters));
        shares[0].signature = [0u8; 64];
        assert_eq!(reconstruct_excess_demand(&zero_key, &agg, 7, &shares), Err(FlowError::InvalidParameters));
        assert_eq!(reconstruct_excess_demand_quorum_folded(&zero_key, &agg, 7, &shares), Err(FlowError::InvalidParameters));

        // Even under a valid real Ed25519 epoch key, a zeroed/forged share signature is rejected.
        assert_eq!(reconstruct_excess_demand(&deal.epoch_key, &agg, 7, &shares), Err(FlowError::InvalidShareSignature(0)));
    }

    #[test]
    fn two_tier_context_escrow_opens_2f_plus_1_shares_from_f_plus_1_honest_responders_and_blames_tampering() {
        // N = 4, f = 1: inner FlowEpochKey threshold = 3 (2f + 1), outer context threshold = 2 (f + 1).
        let deal = FlowKeyDeal::deal_seeded([0x7A; 32], 4, 3, 0, 0).unwrap();
        assert_eq!(deal.seat_secrets[0].outer_escrow_threshold(), Some(2));
        for sk in &deal.seat_secrets {
            let wire = sk.to_bytes().unwrap();
            let round = FlowSeatSecret::from_bytes(&wire).unwrap();
            assert_eq!(round.outer_escrow_threshold(), Some(2));
        }

        let venue = [0x31; 32];
        let buy = FlowOrderSpec { side: FlowSide::Buy, lot_qty: 90, limit_tick: 64 };
        let sell = FlowOrderSpec { side: FlowSide::Sell, lot_qty: 40, limit_tick: 48 };
        let b_sched = FlowStepSchedule::from_limit_order(buy).unwrap();
        let s_sched = FlowStepSchedule::from_limit_order(sell).unwrap();
        let (ct_b, _) = encrypt_flow_limit_order(&deal.epoch_key, venue, buy, 5, make_escrow_note(venue, &b_sched, 5, 500, 1), PAYEE, &[0x11; 32]).unwrap();
        let (ct_s, _) = encrypt_flow_limit_order(&deal.epoch_key, venue, sell, 5, make_escrow_note(venue, &s_sched, 5, 500, 2), PAYEE, &[0x22; 32]).unwrap();
        let agg = sum_flow_batch(&[ct_b, ct_s]);

        let (locked, other) = (LockedContext::of_locked(&[0xAA; 32], 12, &[0xBB; 50]), LockedContext::of_locked(&[0xAA; 32], 12, &[0xBD; 50]));
        let dc = *locked.dc();

        // Seats 0, 1 (honest) and 2 (Byzantine withholding) vote and attach escrowed inner shares; seat 3 is offline.
        let mut escrows = Vec::new();
        for seat in 0..3usize {
            let inner = deal.seat_secrets[seat].partial_decrypt(&agg, 12).unwrap();
            let (commit, esc) = deal.seat_secrets[seat]
                .seal_escrowed_share(&dc, &inner.to_bytes(), &[0xEE; 16], &[seat as u8; 8])
                .unwrap();
            let decoded = FlowShareEscrowCiphertext::from_bytes(&esc.to_bytes()).unwrap();
            assert_eq!(decoded, esc);
            escrows.push((commit, decoded));
        }

        // Sub-threshold (< f + 1 = 1 share) or wrong-context shares cannot open any escrowed share.
        let ctx0 = FlowContextKeyShare::from_bytes(
            &deal.seat_secrets[0].release_context_key_share(&locked).unwrap().to_bytes(),
        )
        .unwrap();
        let ctx1_wrong_dc = deal.seat_secrets[1].release_context_key_share(&other).unwrap();
        assert_eq!(
            open_escrowed_share(&deal.epoch_key, &dc, &escrows[2].0, &escrows[2].1, &[ctx0.clone(), ctx1_wrong_dc]),
            Err(FlowEscrowOpenError::InsufficientContextShares { got: 1, need: 2 })
        );

        // Seat 2 withholds its context share, and seat 3 is offline: ONLY seats 0 and 1 (f + 1 = 2)
        // release their outer context shares -> all 3 inner FlowBatchShares open in 1 round!
        let ctx1 = deal.seat_secrets[1].release_context_key_share(&locked).unwrap();
        let mut opened_shares = Vec::with_capacity(3);
        for (seat, (commit, esc)) in escrows.iter().enumerate() {
            let payload = open_escrowed_share(
                &deal.epoch_key,
                &dc,
                commit,
                esc,
                &[ctx0.clone(), ctx1.clone()],
            )
            .unwrap();
            assert_eq!(payload.flow_proof_bytes, vec![0xEE; 16]);
            assert_eq!(payload.tickets_bytes, vec![seat as u8; 8]);
            opened_shares.push(FlowBatchShare::from_bytes(&payload.flow_bytes).unwrap());
        }
        let demand = reconstruct_excess_demand(&deal.epoch_key, &agg, 12, &opened_shares).unwrap();
        assert_eq!(demand.buy_demand_by_tick[64], 90);
        assert_eq!(demand.sell_supply_by_tick[48], 40);

        // A responder that lies signs evaluations that are none, and the voter is not to blame for them.
        let signed = |mut x: FlowContextKeyShare, seat: usize| {
            x.voter_evals.iter_mut().for_each(|e| e[0][0] = (e[0][0] + 1) % Q0);
            let msg = context_share_signing_digest(x.responder_seat, &x.dc, &x.voter_evals);
            x.signature = derive_seat_pubkey_and_sign(&deal.seat_secrets[seat].signing_secret, Some(&msg)).1;
            x
        };
        let liar = signed(deal.seat_secrets[3].release_context_key_share(&locked).unwrap(), 3);
        assert!(verify_context_key_share(&deal.epoch_key, &dc, &liar));
        assert_eq!(
            open_escrowed_share(&deal.epoch_key, &dc, &escrows[2].0, &escrows[2].1, &[ctx0.clone(), liar.clone()]),
            Err(FlowEscrowOpenError::InsufficientContextShares { got: 1, need: 2 })
        );
        assert!(open_escrowed_share(&deal.epoch_key, &dc, &escrows[2].0, &escrows[2].1, &[ctx0.clone(), liar, ctx1.clone()]).is_ok());

        // A voter whose tags more responders contradict than can lie is.
        let mut bad_tags = escrows[2].1.clone();
        bad_tags.eval_tags.iter_mut().for_each(|t| t[0] ^= 1);
        let msg = escrow_signing_digest(2, &dc, &bad_tags.share_commit, &bad_tags.eval_tags, &bad_tags.ciphertext, &bad_tags.mac_tag);
        bad_tags.signature = derive_seat_pubkey_and_sign(&deal.seat_secrets[2].signing_secret, Some(&msg)).1;
        assert!(matches!(
            open_escrowed_share(&deal.epoch_key, &dc, &bad_tags.share_commit, &bad_tags, &[ctx0.clone(), ctx1.clone()]),
            Err(FlowEscrowOpenError::BlameVoter(FlowEscrowBlame { accused_voter_seat: 2, reason: FlowEscrowBlameReason::InconsistentEvalTags, .. }))
        ));

        // Accurate blaming: if voter 2 signs a corrupted ciphertext or mismatched eval_tags, voter 2 is blamed!
        let mut bad_ct = escrows[2].1.clone();
        bad_ct.ciphertext[0] ^= 0x55;
        let msg = escrow_signing_digest(
            bad_ct.voter_seat,
            &bad_ct.dc,
            &bad_ct.share_commit,
            &bad_ct.eval_tags,
            &bad_ct.ciphertext,
            &bad_ct.mac_tag,
        );
        bad_ct.signature = derive_seat_pubkey_and_sign(&deal.seat_secrets[2].signing_secret, Some(&msg)).1;
        assert_eq!(
            open_escrowed_share(&deal.epoch_key, &dc, &bad_ct.share_commit, &bad_ct, &[ctx0, ctx1]),
            Err(FlowEscrowOpenError::BlameVoter(FlowEscrowBlame {
                accused_voter_seat: 2,
                dc,
                share_commit: bad_ct.share_commit,
                reason: FlowEscrowBlameReason::InvalidEscrowCiphertext,
            }))
        );
    }
}
