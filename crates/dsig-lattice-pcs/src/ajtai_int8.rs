//! `Ring71` Ajtai matrix-vector products `A s` as small-integer GEMMs (`ajtai_int8.rs`).
//!
//! For a rank-`rank` matrix `A` of `cols` ring columns over `Z_{p61}[X] / Phi_71(X)` (`DEG71 = 70`)
//! and a short witness `s`, coefficient `c` of row `r` of `A s` is
//! `sum_{j, t} (a_{r, j, (c - t) mod 71} - a_{r, j, (70 - t) mod 71}) s_{j, t} (mod p61)`
//! (with `a_{r, j, 70} = 0`). Thus `A s = A_T s (mod p61)` for the `(rank * 70) x (70 * cols)`
//! integer matrix `A_T` with entries in `[0, p61)`.
//!
//! Two packed GEMM layouts are provided:
//! * [`Int8Ajtai71`] (`u8 x s8 -> i32`, `vpdpbusd` on x86_64 / `vdotq_s32` with bias shift on
//!   aarch64): `A_T` in 8 unsigned byte planes, witness `[-2^14, 2^14)` in 2 balanced signed byte
//!   planes.
//! * [`Int16Ajtai71`] (`s16 x s16 -> i32`, `vpdpwssd` on x86_64 / `vmlal_s16` on aarch64): `A_T`
//!   in 4 balanced 16-bit digits, witness `[-2^10, 2^10]` (the exact `commit_fp` limb range) in 1
//!   signed 16-bit plane.
//!
//! Kernels: AVX-512 VNNI, AVX-VNNI, aarch64 NEON (`vmlal_s16` + `dotprod` `vdotq_s32`), and
//! portable scalar fallback, selected at runtime via [`Kernel::best`]. Tiled streaming helpers
//! ([`commit_slices_tiled_int16`], [`commit_slices_tiled_int8`]) bound peak RAM to `< 20 MiB`
//! regardless of `cols`. Their outputs agree bit for bit with the NTT used by `commit_fp`.

use alloc::vec;
use alloc::vec::Vec;

use dsig_field::fp::{Fp, P};
use dsig_field::par;

use crate::ring71::{DEG71, IDX71, Ring71Coeff, Ring71Ntt, centered_fp};

/// Unsigned byte planes of a 61-bit residue.
pub const A_PLANES: usize = 8;
/// Balanced signed byte planes of a witness coefficient in `[-2^14, 2^14)`.
pub const S_PLANES: usize = 2;
/// `k`-quads accumulated in `i32` before flushing to `i64`: each quad adds at most
/// `4 * 255 * 128 < 2^17`, so `2^13` quads stay below `2^30`.
const QUAD_FLUSH: usize = 1 << 13;

/// Balanced signed 16-bit digits of a 61-bit residue.
pub const A16_PLANES: usize = 4;
/// Largest witness magnitude of [`Int16Ajtai71`]: the `commit_fp` balanced base-`2^11` limbs (`[-1023, 1024]`).
pub const S16_MAX_ABS: i64 = 1 << 10;
/// `k`-pairs accumulated in `i32` before flushing to `i64`: each pair adds at most
/// `2 * 2^15 * 2^10 = 2^26`, so `24` pairs stay below `2^30.6 < 2^31`.
/// Used only by the `x86_64`/`aarch64` kernels.
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
const PAIR_FLUSH: usize = 24;

/// Default column tile width (in `Ring71` elements) for streaming [`commit_slices_tiled_int16`].
const TILE_COLS_16: usize = 32;
/// Default column tile width (in `Ring71` elements) for streaming [`commit_slices_tiled_int8`].
const TILE_COLS_8: usize = 16;

/// AVX-512 VNNI availability: runtime probe under `std`, compile-time `target_feature`s without.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn has_avx512vnni() -> bool {
    #[cfg(feature = "std")]
    {
        std::arch::is_x86_feature_detected!("avx512vnni") && std::arch::is_x86_feature_detected!("avx512f")
    }
    #[cfg(not(feature = "std"))]
    {
        cfg!(all(target_feature = "avx512vnni", target_feature = "avx512f"))
    }
}

/// AVX-VNNI availability: runtime probe under `std`, compile-time `target_feature`s without.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn has_avxvnni() -> bool {
    #[cfg(feature = "std")]
    {
        std::arch::is_x86_feature_detected!("avxvnni") && std::arch::is_x86_feature_detected!("avx2")
    }
    #[cfg(not(feature = "std"))]
    {
        cfg!(all(target_feature = "avxvnni", target_feature = "avx2"))
    }
}

/// SIMD kernels, in the order [`Kernel::best`] prefers them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kernel {
    Avx512Vnni,
    AvxVnni,
    Neon,
    Scalar,
}

impl Kernel {
    pub fn available(self) -> bool {
        match self {
            Kernel::Scalar => true,
            #[cfg(target_arch = "x86_64")]
            Kernel::Avx512Vnni => has_avx512vnni(),
            #[cfg(target_arch = "x86_64")]
            Kernel::AvxVnni => has_avxvnni(),
            #[cfg(target_arch = "aarch64")]
            Kernel::Neon => true,
            #[cfg(not(target_arch = "x86_64"))]
            Kernel::Avx512Vnni | Kernel::AvxVnni => false,
            #[cfg(not(target_arch = "aarch64"))]
            Kernel::Neon => false,
        }
    }

    pub fn best() -> Self {
        [Kernel::Avx512Vnni, Kernel::AvxVnni, Kernel::Neon, Kernel::Scalar]
            .into_iter()
            .find(|k| k.available())
            .expect("scalar is always available")
    }
}

/// Coefficient `c` of `a * X^t mod Phi_71(X)`, as a canonical residue in `[0, p61)`.
#[inline(always)]
fn phi71_entry(a: &[Fp; DEG71], c: usize, t: usize) -> u64 {
    let idx_pos = (c + IDX71 - t) % IDX71;
    let idx_neg = (DEG71 + IDX71 - t) % IDX71;
    let pos = if idx_pos < DEG71 { a[idx_pos] } else { Fp::ZERO };
    let neg = if idx_neg < DEG71 { a[idx_neg] } else { Fp::ZERO };
    (pos - neg).value()
}

/// Balanced signed 16-bit digits `d_0 .. d_3` in `[-2^15, 2^15)` with `sum d_i 2^(16 i) = v`.
#[inline(always)]
fn digits16(mut v: i64) -> [i16; A16_PLANES] {
    core::array::from_fn(|_| {
        let d = (v + (1 << 15)).rem_euclid(1 << 16) - (1 << 15);
        v = (v - d) >> 16;
        d as i16
    })
}

// ---------------------------------------------------------------------------------------------
// Int8Ajtai71 (`u8 x s8 -> i32`)

/// `A_T` over `Ring71` in VNNI/NEON `int8` layout:
/// byte `((kq * m_rows) + m) * 4 + (k % 4)` is `A_T[m][4 kq + k % 4]`,
/// with row `m = (r * 70 + c) * A_PLANES + pa`, padded up to a multiple of `64` rows.
pub struct Int8Ajtai71 {
    rank: usize,
    cols: usize,
    m_rows: usize,
    kq: usize,
    packed: Vec<u8>,
}

impl Int8Ajtai71 {
    /// Precompute from a `rank x cols` coefficient-form matrix `mat[r][j]`.
    pub fn from_coeffs(mat: &[Vec<Ring71Coeff>]) -> Self {
        let rank = mat.len();
        assert!(rank > 0);
        let cols = mat[0].len();
        let m_rows = (rank * DEG71 * A_PLANES).next_multiple_of(64);
        let k = cols * DEG71;
        let kq = k.div_ceil(4);
        let stride = m_rows * 4;
        let workers = par::threads().min(kq.div_ceil(4)).max(1);
        let q_per = kq.div_ceil(workers);
        let parts: Vec<Vec<u8>> = par::map_range(workers, 1, |w| {
            let q0 = w * q_per;
            if q0 >= kq {
                return Vec::new();
            }
            let q1 = (q0 + q_per).min(kq);
            let mut buf = vec![0u8; (q1 - q0) * stride];
            for q in q0..q1 {
                let quad = &mut buf[(q - q0) * stride..(q - q0 + 1) * stride];
                for kk in 0..4 {
                    let kidx = 4 * q + kk;
                    if kidx >= k {
                        continue;
                    }
                    let (j, t) = (kidx / DEG71, kidx % DEG71);
                    for r in 0..rank {
                        let a = &mat[r][j].0;
                        for c in 0..DEG71 {
                            let v = phi71_entry(a, c, t);
                            let m_base = (r * DEG71 + c) * A_PLANES;
                            for pa in 0..A_PLANES {
                                quad[(m_base + pa) * 4 + kk] = (v >> (8 * pa)) as u8;
                            }
                        }
                    }
                }
            }
            buf
        });
        Self { rank, cols, m_rows, kq, packed: parts.concat() }
    }

    /// Precompute from an NTT-form matrix `mat[r][j]`.
    pub fn new(mat: &[Vec<Ring71Ntt>]) -> Self {
        let coeffs: Vec<Vec<Ring71Coeff>> =
            mat.iter().map(|row| par::map_range(row.len(), 32, |j| row[j].to_coeff())).collect();
        Self::from_coeffs(&coeffs)
    }

    pub fn rank(&self) -> usize {
        self.rank
    }

    pub fn cols(&self) -> usize {
        self.cols
    }

    pub fn matrix_bytes(&self) -> usize {
        self.packed.len()
    }

    fn witness_columns(&self, slices: &[&[Ring71Coeff]]) -> Vec<i8> {
        let stride = self.kq * 4;
        let mut out = vec![0i8; slices.len() * S_PLANES * stride];
        for (si, s) in slices.iter().enumerate() {
            assert!(s.len() <= self.cols, "slice wider than the matrix");
            for (j, e) in s.iter().enumerate() {
                for (t, &v) in e.0.iter().enumerate() {
                    let x = centered_fp(v);
                    assert!(
                        (-(1 << 14)..(1 << 14)).contains(&x),
                        "witness coefficient outside [-2^14, 2^14)"
                    );
                    let lo = ((x + 128).rem_euclid(256) - 128) as i8;
                    let hi = ((x - lo as i64) >> 8) as i8;
                    let k = j * DEG71 + t;
                    out[(si * S_PLANES) * stride + k] = lo;
                    out[(si * S_PLANES + 1) * stride + k] = hi;
                }
            }
        }
        out
    }

    /// `C[m][n] = sum_k A_T[m][k] B[n][k]` as `i64`, row-major `C[m * n_cols + n]`.
    pub fn gemm(&self, b: &[i8], n_cols: usize, kernel: Kernel) -> Vec<i64> {
        assert!(kernel.available(), "kernel {kernel:?} is not available on this CPU");
        assert_eq!(b.len(), n_cols * self.kq * 4);
        let blocks: Vec<Vec<i64>> = par::map_range(self.m_rows / 64, 1, |blk| {
            let mut rows = vec![0i64; 64 * n_cols];
            let m0 = 64 * blk;
            match kernel {
                Kernel::Scalar => gemm8_scalar(&self.packed, self.m_rows, self.kq, b, n_cols, m0, &mut rows),
                #[cfg(target_arch = "x86_64")]
                Kernel::Avx512Vnni => unsafe {
                    x86::gemm8_avx512(&self.packed, self.m_rows, self.kq, b, n_cols, m0, &mut rows)
                },
                #[cfg(target_arch = "x86_64")]
                Kernel::AvxVnni => unsafe {
                    x86::gemm8_avxvnni(&self.packed, self.m_rows, self.kq, b, n_cols, m0, &mut rows)
                },
                #[cfg(target_arch = "aarch64")]
                Kernel::Neon => unsafe {
                    aarch64::gemm8_neon(&self.packed, self.m_rows, self.kq, b, n_cols, m0, &mut rows)
                },
                #[allow(unreachable_patterns)]
                _ => unreachable!("checked available above"),
            }
            rows
        });
        blocks.concat()
    }

    /// `A s` for every slice in coefficient form.
    pub fn commit_slices_coeff(&self, slices: &[&[Ring71Coeff]], kernel: Kernel) -> Vec<Vec<Ring71Coeff>> {
        let n_cols = slices.len() * S_PLANES;
        let b = self.witness_columns(slices);
        let c = self.gemm(&b, n_cols, kernel);
        recombine_int8(&c, slices.len(), self.rank)
    }

    /// `A s` for every slice in NTT form.
    pub fn commit_slices(&self, slices: &[&[Ring71Coeff]], kernel: Kernel) -> Vec<Vec<Ring71Ntt>> {
        self.commit_slices_coeff(slices, kernel)
            .into_iter()
            .map(|rows| rows.into_iter().map(|r| r.to_ntt()).collect())
            .collect()
    }
}

fn recombine_int8(c: &[i64], n_slices: usize, rank: usize) -> Vec<Vec<Ring71Coeff>> {
    let n_cols = n_slices * S_PLANES;
    let p = P as i128;
    par::map_range(n_slices, 1, |si| {
        (0..rank)
            .map(|r| {
                let coeffs: [Fp; DEG71] = core::array::from_fn(|cc| {
                    let mut acc = 0i128;
                    for pa in 0..A_PLANES {
                        let m = (r * DEG71 + cc) * A_PLANES + pa;
                        let lo = c[m * n_cols + si * S_PLANES] as i128;
                        let hi = c[m * n_cols + si * S_PLANES + 1] as i128;
                        acc += (lo + (hi << 8)) << (8 * pa);
                    }
                    Fp::new(acc.rem_euclid(p) as u64)
                });
                Ring71Coeff(coeffs)
            })
            .collect()
    })
}

// ---------------------------------------------------------------------------------------------
// Int16Ajtai71 (`s16 x s16 -> i32`)

/// `A_T` over `Ring71` as balanced signed 16-bit digits in `vpdpwssd` / `vmlal_s16` layout:
/// element `((kp * m_rows) + m) * 2 + (k % 2)` is `A_T[m][2 kp + k % 2]`,
/// with row `m = (r * 70 + c) * A16_PLANES + pa`, padded up to a multiple of `64` rows.
pub struct Int16Ajtai71 {
    rank: usize,
    cols: usize,
    m_rows: usize,
    kp: usize,
    packed: Vec<i16>,
}

impl Int16Ajtai71 {
    pub fn from_coeffs(mat: &[Vec<Ring71Coeff>]) -> Self {
        let rank = mat.len();
        assert!(rank > 0);
        let cols = mat[0].len();
        let m_rows = (rank * DEG71 * A16_PLANES).next_multiple_of(64);
        let k = cols * DEG71;
        let kp = k.div_ceil(2);
        let stride = m_rows * 2;
        let workers = par::threads().min(kp.div_ceil(8)).max(1);
        let p_per = kp.div_ceil(workers);
        let parts: Vec<Vec<i16>> = par::map_range(workers, 1, |w| {
            let p0 = w * p_per;
            if p0 >= kp {
                return Vec::new();
            }
            let p1 = (p0 + p_per).min(kp);
            let mut buf = vec![0i16; (p1 - p0) * stride];
            for q in p0..p1 {
                let pair = &mut buf[(q - p0) * stride..(q - p0 + 1) * stride];
                for kk in 0..2 {
                    let kidx = 2 * q + kk;
                    if kidx >= k {
                        continue;
                    }
                    let (j, t) = (kidx / DEG71, kidx % DEG71);
                    for r in 0..rank {
                        let a = &mat[r][j].0;
                        for c in 0..DEG71 {
                            let d = digits16(phi71_entry(a, c, t) as i64);
                            let m_base = (r * DEG71 + c) * A16_PLANES;
                            for (pa, &dv) in d.iter().enumerate() {
                                pair[(m_base + pa) * 2 + kk] = dv;
                            }
                        }
                    }
                }
            }
            buf
        });
        Self { rank, cols, m_rows, kp, packed: parts.concat() }
    }

    pub fn new(mat: &[Vec<Ring71Ntt>]) -> Self {
        let coeffs: Vec<Vec<Ring71Coeff>> =
            mat.iter().map(|row| par::map_range(row.len(), 32, |j| row[j].to_coeff())).collect();
        Self::from_coeffs(&coeffs)
    }

    pub fn rank(&self) -> usize {
        self.rank
    }

    pub fn cols(&self) -> usize {
        self.cols
    }

    pub fn matrix_bytes(&self) -> usize {
        2 * self.packed.len()
    }

    fn witness_columns(&self, slices: &[&[Ring71Coeff]]) -> Vec<i16> {
        let stride = self.kp * 2;
        let mut out = vec![0i16; slices.len() * stride];
        for (si, s) in slices.iter().enumerate() {
            assert!(s.len() <= self.cols, "slice wider than the matrix");
            for (j, e) in s.iter().enumerate() {
                for (t, &v) in e.0.iter().enumerate() {
                    let x = centered_fp(v);
                    assert!(
                        (-S16_MAX_ABS..=S16_MAX_ABS).contains(&x),
                        "witness coefficient outside [-2^10, 2^10]"
                    );
                    out[si * stride + j * DEG71 + t] = x as i16;
                }
            }
        }
        out
    }

    /// `C[m][n] = sum_k A_T[m][k] B[n][k]` as `i64`, row-major.
    pub fn gemm(&self, b: &[i16], n_cols: usize, kernel: Kernel) -> Vec<i64> {
        assert!(kernel.available(), "kernel {kernel:?} is not available on this CPU");
        assert_eq!(b.len(), n_cols * self.kp * 2);
        let blocks: Vec<Vec<i64>> = par::map_range(self.m_rows / 64, 1, |blk| {
            let mut rows = vec![0i64; 64 * n_cols];
            let m0 = 64 * blk;
            match kernel {
                Kernel::Scalar => gemm16_scalar(&self.packed, self.m_rows, self.kp, b, n_cols, m0, &mut rows),
                #[cfg(target_arch = "x86_64")]
                Kernel::Avx512Vnni => unsafe {
                    x86::gemm16_avx512(&self.packed, self.m_rows, self.kp, b, n_cols, m0, &mut rows)
                },
                #[cfg(target_arch = "x86_64")]
                Kernel::AvxVnni => unsafe {
                    x86::gemm16_avxvnni(&self.packed, self.m_rows, self.kp, b, n_cols, m0, &mut rows)
                },
                #[cfg(target_arch = "aarch64")]
                Kernel::Neon => unsafe {
                    aarch64::gemm16_neon(&self.packed, self.m_rows, self.kp, b, n_cols, m0, &mut rows)
                },
                #[allow(unreachable_patterns)]
                _ => unreachable!("checked available above"),
            }
            rows
        });
        blocks.concat()
    }

    pub fn commit_slices_coeff(&self, slices: &[&[Ring71Coeff]], kernel: Kernel) -> Vec<Vec<Ring71Coeff>> {
        let n_cols = slices.len();
        let b = self.witness_columns(slices);
        let c = self.gemm(&b, n_cols, kernel);
        recombine_int16(&c, n_cols, self.rank)
    }

    pub fn commit_slices(&self, slices: &[&[Ring71Coeff]], kernel: Kernel) -> Vec<Vec<Ring71Ntt>> {
        self.commit_slices_coeff(slices, kernel)
            .into_iter()
            .map(|rows| rows.into_iter().map(|r| r.to_ntt()).collect())
            .collect()
    }
}

fn recombine_int16(c: &[i64], n_cols: usize, rank: usize) -> Vec<Vec<Ring71Coeff>> {
    let p = P as i128;
    par::map_range(n_cols, 1, |si| {
        (0..rank)
            .map(|r| {
                Ring71Coeff(core::array::from_fn(|cc| {
                    let mut acc = 0i128;
                    for pa in 0..A16_PLANES {
                        acc += (c[((r * DEG71 + cc) * A16_PLANES + pa) * n_cols + si] as i128) << (16 * pa);
                    }
                    Fp::new(acc.rem_euclid(p) as u64)
                }))
            })
            .collect()
    })
}

/// Streaming tiled `int16` Ajtai commitment over `Ring71`: processes `TILE_COLS_16` ring columns at
/// a time so peak packed matrix RAM stays below `~16 MiB` even for wide matrices (`cols >= 1024`).
/// Used as the default fast path of [`crate::commit::commit_fp`].
pub fn commit_slices_tiled_int16(
    mat_coeff: &[Vec<Ring71Coeff>],
    slices: &[Vec<Ring71Coeff>],
    kernel: Kernel,
) -> Vec<Vec<Ring71Coeff>> {
    let rank = mat_coeff.len();
    assert!(rank > 0 && !slices.is_empty());
    let total_cols = mat_coeff[0].len();
    let m_rows = (rank * DEG71 * A16_PLANES).next_multiple_of(64);
    let n_slices = slices.len();
    let mut accum = vec![0i64; m_rows * n_slices];

    for col0 in (0..total_cols).step_by(TILE_COLS_16) {
        let col1 = (col0 + TILE_COLS_16).min(total_cols);
        let tile_mat: Vec<Vec<Ring71Coeff>> = mat_coeff.iter().map(|row| row[col0..col1].to_vec()).collect();
        let tile = Int16Ajtai71::from_coeffs(&tile_mat);
        let refs: Vec<&[Ring71Coeff]> = slices.iter().map(|s| &s[col0..col1.min(s.len())]).collect();
        let b = tile.witness_columns(&refs);
        let part = tile.gemm(&b, n_slices, kernel);
        for (dst, &src) in accum.iter_mut().zip(&part) {
            *dst += src;
        }
    }
    recombine_int16(&accum, n_slices, rank)
}

/// Streaming tiled `int8` Ajtai commitment over `Ring71` (handles witness magnitudes up to `2^14 - 1`).
pub fn commit_slices_tiled_int8(
    mat_coeff: &[Vec<Ring71Coeff>],
    slices: &[Vec<Ring71Coeff>],
    kernel: Kernel,
) -> Vec<Vec<Ring71Coeff>> {
    let rank = mat_coeff.len();
    assert!(rank > 0 && !slices.is_empty());
    let total_cols = mat_coeff[0].len();
    let m_rows = (rank * DEG71 * A_PLANES).next_multiple_of(64);
    let n_slices = slices.len();
    let n_cols = n_slices * S_PLANES;
    let mut accum = vec![0i64; m_rows * n_cols];

    for col0 in (0..total_cols).step_by(TILE_COLS_8) {
        let col1 = (col0 + TILE_COLS_8).min(total_cols);
        let tile_mat: Vec<Vec<Ring71Coeff>> = mat_coeff.iter().map(|row| row[col0..col1].to_vec()).collect();
        let tile = Int8Ajtai71::from_coeffs(&tile_mat);
        let refs: Vec<&[Ring71Coeff]> = slices.iter().map(|s| &s[col0..col1.min(s.len())]).collect();
        let b = tile.witness_columns(&refs);
        let part = tile.gemm(&b, n_cols, kernel);
        for (dst, &src) in accum.iter_mut().zip(&part) {
            *dst += src;
        }
    }
    recombine_int8(&accum, n_slices, rank)
}

// ---------------------------------------------------------------------------------------------
// Portable scalar kernels.

fn gemm8_scalar(a: &[u8], m_rows: usize, kq: usize, b: &[i8], n_cols: usize, m0: usize, out: &mut [i64]) {
    let rows = out.len() / n_cols;
    let stride = kq * 4;
    for mi in 0..rows {
        let m = m0 + mi;
        for n in 0..n_cols {
            let col = &b[n * stride..(n + 1) * stride];
            let mut total = 0i64;
            for q0 in (0..kq).step_by(QUAD_FLUSH) {
                let mut acc = 0i32;
                for q in q0..(q0 + QUAD_FLUSH).min(kq) {
                    let base = (q * m_rows + m) * 4;
                    for kk in 0..4 {
                        acc += a[base + kk] as i32 * col[4 * q + kk] as i32;
                    }
                }
                total += acc as i64;
            }
            out[mi * n_cols + n] = total;
        }
    }
}

fn gemm16_scalar(a: &[i16], m_rows: usize, kp: usize, b: &[i16], n_cols: usize, m0: usize, out: &mut [i64]) {
    let rows = out.len() / n_cols;
    let stride = kp * 2;
    for mi in 0..rows {
        let m = m0 + mi;
        for n in 0..n_cols {
            let col = &b[n * stride..(n + 1) * stride];
            let mut total = 0i64;
            for q in 0..kp {
                let base = (q * m_rows + m) * 2;
                total += a[base] as i64 * col[2 * q] as i64 + a[base + 1] as i64 * col[2 * q + 1] as i64;
            }
            out[mi * n_cols + n] = total;
        }
    }
}

// ---------------------------------------------------------------------------------------------
// x86_64 AVX-512 VNNI & AVX-VNNI kernels.

#[cfg(target_arch = "x86_64")]
mod x86 {
    use alloc::vec::Vec;
    use core::arch::x86_64::*;

    use super::{PAIR_FLUSH, QUAD_FLUSH};

    #[inline(always)]
    unsafe fn quad(b: &[i8], stride: usize, n: usize, q: usize) -> i32 {
        unsafe { core::ptr::read_unaligned(b.as_ptr().add(n * stride + 4 * q) as *const i32) }
    }

    #[target_feature(enable = "avx512f,avx512vnni")]
    pub unsafe fn gemm8_avx512(
        a: &[u8],
        m_rows: usize,
        kq: usize,
        b: &[i8],
        n_cols: usize,
        m0: usize,
        out: &mut [i64],
    ) {
        const NB: usize = 6;
        let stride = kq * 4;
        let mut n0 = 0;
        while n0 < n_cols {
            let nb = NB.min(n_cols - n0);
            let mut total = [[0i64; 64]; NB];
            for q0 in (0..kq).step_by(QUAD_FLUSH) {
                let mut acc = [[_mm512_setzero_si512(); 4]; NB];
                for q in q0..(q0 + QUAD_FLUSH).min(kq) {
                    let ap = unsafe { a.as_ptr().add((q * m_rows + m0) * 4) };
                    let av: [__m512i; 4] =
                        core::array::from_fn(|i| unsafe { _mm512_loadu_si512(ap.add(64 * i) as *const _) });
                    for (j, accj) in acc.iter_mut().enumerate().take(nb) {
                        let bv = _mm512_set1_epi32(unsafe { quad(b, stride, n0 + j, q) });
                        for i in 0..4 {
                            accj[i] = _mm512_dpbusd_epi32(accj[i], av[i], bv);
                        }
                    }
                }
                for j in 0..nb {
                    for i in 0..4 {
                        let mut lanes = [0i32; 16];
                        unsafe { _mm512_storeu_si512(lanes.as_mut_ptr() as *mut _, acc[j][i]) };
                        for (l, v) in lanes.iter().enumerate() {
                            total[j][16 * i + l] += *v as i64;
                        }
                    }
                }
            }
            for j in 0..nb {
                for mi in 0..64 {
                    out[mi * n_cols + n0 + j] = total[j][mi];
                }
            }
            n0 += nb;
        }
    }

    #[target_feature(enable = "avx2,avxvnni")]
    pub unsafe fn gemm8_avxvnni(
        a: &[u8],
        m_rows: usize,
        kq: usize,
        b: &[i8],
        n_cols: usize,
        m0: usize,
        out: &mut [i64],
    ) {
        const NB: usize = 4;
        let stride = kq * 4;
        for mb in (0..64).step_by(16) {
            let mut n0 = 0;
            while n0 < n_cols {
                let nb = NB.min(n_cols - n0);
                let mut total = [[0i64; 16]; NB];
                for q0 in (0..kq).step_by(QUAD_FLUSH) {
                    let mut acc = [[_mm256_setzero_si256(); 2]; NB];
                    for q in q0..(q0 + QUAD_FLUSH).min(kq) {
                        let ap = unsafe { a.as_ptr().add((q * m_rows + m0 + mb) * 4) };
                        let av: [__m256i; 2] =
                            core::array::from_fn(|i| unsafe { _mm256_loadu_si256(ap.add(32 * i) as *const _) });
                        for (j, accj) in acc.iter_mut().enumerate().take(nb) {
                            let bv = _mm256_set1_epi32(unsafe { quad(b, stride, n0 + j, q) });
                            for i in 0..2 {
                                accj[i] = _mm256_dpbusd_avx_epi32(accj[i], av[i], bv);
                            }
                        }
                    }
                    for j in 0..nb {
                        for i in 0..2 {
                            let mut lanes = [0i32; 8];
                            unsafe { _mm256_storeu_si256(lanes.as_mut_ptr() as *mut _, acc[j][i]) };
                            for (l, v) in lanes.iter().enumerate() {
                                total[j][8 * i + l] += *v as i64;
                            }
                        }
                    }
                }
                for j in 0..nb {
                    for mi in 0..16 {
                        out[(mb + mi) * n_cols + n0 + j] = total[j][mi];
                    }
                }
                n0 += nb;
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512vnni")]
    pub unsafe fn gemm16_avx512(
        a: &[i16],
        m_rows: usize,
        kp: usize,
        b: &[i16],
        n_cols: usize,
        m0: usize,
        out: &mut [i64],
    ) {
        const NB: usize = 4;
        let stride = kp * 2;
        let mut n0 = 0;
        while n0 < n_cols {
            let nb = NB.min(n_cols - n0);
            let mut totals = [[[_mm512_setzero_si512(); 2]; 4]; NB];
            for q0 in (0..kp).step_by(PAIR_FLUSH) {
                let mut acc = [[_mm512_setzero_si512(); 4]; NB];
                for q in q0..(q0 + PAIR_FLUSH).min(kp) {
                    let ap = unsafe { a.as_ptr().add((q * m_rows + m0) * 2) };
                    let av: [__m512i; 4] =
                        core::array::from_fn(|i| unsafe { _mm512_loadu_si512(ap.add(32 * i) as *const _) });
                    for (j, accj) in acc.iter_mut().enumerate().take(nb) {
                        let pair =
                            unsafe { core::ptr::read_unaligned(b.as_ptr().add((n0 + j) * stride + 2 * q) as *const i32) };
                        let bv = _mm512_set1_epi32(pair);
                        for i in 0..4 {
                            accj[i] = _mm512_dpwssd_epi32(accj[i], av[i], bv);
                        }
                    }
                }
                for j in 0..nb {
                    for i in 0..4 {
                        let lo = _mm512_cvtepi32_epi64(_mm512_castsi512_si256(acc[j][i]));
                        let hi = _mm512_cvtepi32_epi64(_mm512_extracti64x4_epi64::<1>(acc[j][i]));
                        totals[j][i][0] = _mm512_add_epi64(totals[j][i][0], lo);
                        totals[j][i][1] = _mm512_add_epi64(totals[j][i][1], hi);
                    }
                }
            }
            for j in 0..nb {
                for i in 0..4 {
                    for h in 0..2 {
                        let mut lanes = [0i64; 8];
                        unsafe { _mm512_storeu_si512(lanes.as_mut_ptr() as *mut _, totals[j][i][h]) };
                        for (l, v) in lanes.iter().enumerate() {
                            out[(16 * i + 8 * h + l) * n_cols + n0 + j] = *v;
                        }
                    }
                }
            }
            n0 += nb;
        }
    }

    #[target_feature(enable = "avx2,avxvnni")]
    pub unsafe fn gemm16_avxvnni(
        a: &[i16],
        m_rows: usize,
        kp: usize,
        b: &[i16],
        n_cols: usize,
        m0: usize,
        out: &mut [i64],
    ) {
        const NB: usize = 4;
        let stride = kp * 2;
        for mb in (0..64).step_by(16) {
            let mut n0 = 0;
            while n0 < n_cols {
                let nb = NB.min(n_cols - n0);
                let mut totals = [[[_mm256_setzero_si256(); 2]; 2]; NB];
                for q0 in (0..kp).step_by(PAIR_FLUSH) {
                    let mut acc = [[_mm256_setzero_si256(); 2]; NB];
                    for q in q0..(q0 + PAIR_FLUSH).min(kp) {
                        let ap = unsafe { a.as_ptr().add((q * m_rows + m0 + mb) * 2) };
                        let av: [__m256i; 2] =
                            core::array::from_fn(|i| unsafe { _mm256_loadu_si256(ap.add(16 * i) as *const _) });
                        for (j, accj) in acc.iter_mut().enumerate().take(nb) {
                            let pair = unsafe {
                                core::ptr::read_unaligned(b.as_ptr().add((n0 + j) * stride + 2 * q) as *const i32)
                            };
                            let bv = _mm256_set1_epi32(pair);
                            for i in 0..2 {
                                accj[i] = _mm256_dpwssd_avx_epi32(accj[i], av[i], bv);
                            }
                        }
                    }
                    for j in 0..nb {
                        for i in 0..2 {
                            let lo = _mm256_cvtepi32_epi64(_mm256_castsi256_si128(acc[j][i]));
                            let hi = _mm256_cvtepi32_epi64(_mm256_extracti128_si256::<1>(acc[j][i]));
                            totals[j][i][0] = _mm256_add_epi64(totals[j][i][0], lo);
                            totals[j][i][1] = _mm256_add_epi64(totals[j][i][1], hi);
                        }
                    }
                }
                for j in 0..nb {
                    for i in 0..2 {
                        for h in 0..2 {
                            let mut lanes = [0i64; 4];
                            unsafe { _mm256_storeu_si256(lanes.as_mut_ptr() as *mut _, totals[j][i][h]) };
                            for (l, v) in lanes.iter().enumerate() {
                                out[(mb + 8 * i + 4 * h + l) * n_cols + n0 + j] = *v;
                            }
                        }
                    }
                }
                n0 += nb;
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// aarch64 NEON kernels (`vdotq_s32` dotprod + `vmlal_s16` baseline NEON).

#[cfg(target_arch = "aarch64")]
mod aarch64 {
    use alloc::vec::Vec;
    use core::arch::aarch64::*;

    use super::{PAIR_FLUSH, QUAD_FLUSH};

    /// `int8` GEMM on aarch64: uses `vdotq_s32` (`s8 x s8 -> i32`) when `dotprod` is present,
    /// shifting `u8` entries by `-128` (`^ 0x80`) and adding back `128 * sum_k B[n][k]` exactly.
    pub unsafe fn gemm8_neon(
        a: &[u8],
        m_rows: usize,
        kq: usize,
        b: &[i8],
        n_cols: usize,
        m0: usize,
        out: &mut [i64],
    ) {
        #[cfg(feature = "std")]
        let dotprod = std::arch::is_aarch64_feature_detected!("dotprod");
        #[cfg(not(feature = "std"))]
        let dotprod = cfg!(target_feature = "dotprod");
        if dotprod {
            unsafe { gemm8_dotprod(a, m_rows, kq, b, n_cols, m0, out) }
        } else {
            super::gemm8_scalar(a, m_rows, kq, b, n_cols, m0, out)
        }
    }

    #[target_feature(enable = "dotprod")]
    unsafe fn gemm8_dotprod(
        a: &[u8],
        m_rows: usize,
        kq: usize,
        b: &[i8],
        n_cols: usize,
        m0: usize,
        out: &mut [i64],
    ) {
        const NB: usize = 4;
        let stride = kq * 4;
        let bias = vdupq_n_u8(0x80);
        // Precompute `128 * sum_k B[n][k]` for each witness column `n`.
        let col_bias: Vec<i64> = (0..n_cols)
            .map(|n| {
                let s: i64 = b[n * stride..(n + 1) * stride].iter().map(|&x| x as i64).sum();
                s << 7
            })
            .collect();

        for mb in (0..64).step_by(16) {
            let mut n0 = 0;
            while n0 < n_cols {
                let nb = NB.min(n_cols - n0);
                let mut total = [[0i64; 16]; NB];
                for q0 in (0..kq).step_by(QUAD_FLUSH) {
                    let mut acc = [[vdupq_n_s32(0); 4]; NB];
                    for q in q0..(q0 + QUAD_FLUSH).min(kq) {
                        let ap = unsafe { a.as_ptr().add((q * m_rows + m0 + mb) * 4) };
                        let av: [int8x16_t; 4] = core::array::from_fn(|i| unsafe {
                            vreinterpretq_s8_u8(veorq_u8(vld1q_u8(ap.add(16 * i)), bias))
                        });
                        for (j, accj) in acc.iter_mut().enumerate().take(nb) {
                            let quad = unsafe {
                                core::ptr::read_unaligned(b.as_ptr().add((n0 + j) * stride + 4 * q) as *const i32)
                            };
                            let bv = vreinterpretq_s8_s32(vdupq_n_s32(quad));
                            for i in 0..4 {
                                accj[i] = vdotq_s32(accj[i], av[i], bv);
                            }
                        }
                    }
                    for j in 0..nb {
                        for i in 0..4 {
                            let mut lanes = [0i32; 4];
                            unsafe { vst1q_s32(lanes.as_mut_ptr(), acc[j][i]) };
                            for (l, &v) in lanes.iter().enumerate() {
                                total[j][4 * i + l] += v as i64;
                            }
                        }
                    }
                }
                for j in 0..nb {
                    let cb = col_bias[n0 + j];
                    for mi in 0..16 {
                        out[(mb + mi) * n_cols + n0 + j] = total[j][mi] + cb;
                    }
                }
                n0 += nb;
            }
        }
    }

    /// `int16` GEMM on aarch64 baseline NEON (`vmlal_s16` + `vmlal_high_s16` + pairwise `vpaddq_s32`):
    /// processes 16 output rows (4 registers of 4 `i32` accumulators) by up to 4 columns per pass.
    #[target_feature(enable = "neon")]
    pub unsafe fn gemm16_neon(
        a: &[i16],
        m_rows: usize,
        kp: usize,
        b: &[i16],
        n_cols: usize,
        m0: usize,
        out: &mut [i64],
    ) {
        const NB: usize = 4;
        let stride = kp * 2;
        for mb in (0..64).step_by(16) {
            let mut n0 = 0;
            while n0 < n_cols {
                let nb = NB.min(n_cols - n0);
                let mut totals = [[[vdupq_n_s64(0); 2]; 4]; NB];
                for q0 in (0..kp).step_by(PAIR_FLUSH) {
                    // For each register i in 0..4, hold 4 pairs (even/odd `k`) in two `int32x4_t`
                    // accumulators (`lo` = rows 0,1 pair; `hi` = rows 2,3 pair) and add pairwise at flush.
                    let mut acc_lo = [[vdupq_n_s32(0); 4]; NB];
                    let mut acc_hi = [[vdupq_n_s32(0); 4]; NB];
                    for q in q0..(q0 + PAIR_FLUSH).min(kp) {
                        let ap = unsafe { a.as_ptr().add((q * m_rows + m0 + mb) * 2) };
                        let av: [int16x8_t; 4] =
                            core::array::from_fn(|i| unsafe { vld1q_s16(ap.add(8 * i)) });
                        for j in 0..nb {
                            let bp = unsafe { b.as_ptr().add((n0 + j) * stride + 2 * q) };
                            let b0 = unsafe { *bp };
                            let b1 = unsafe { *bp.add(1) };
                            let bv_lo = unsafe { vld1_s16([b0, b1, b0, b1].as_ptr()) };
                            let bv_full = vcombine_s16(bv_lo, bv_lo);
                            for i in 0..4 {
                                acc_lo[j][i] = vmlal_s16(acc_lo[j][i], vget_low_s16(av[i]), bv_lo);
                                acc_hi[j][i] = vmlal_high_s16(acc_hi[j][i], av[i], bv_full);
                            }
                        }
                    }
                    for j in 0..nb {
                        for i in 0..4 {
                            // Pairwise sum adjacent `(even_k, odd_k)` products -> 4 output rows in one `int32x4_t`!
                            let summed = vpaddq_s32(acc_lo[j][i], acc_hi[j][i]);
                            totals[j][i][0] = vaddw_s32(totals[j][i][0], vget_low_s32(summed));
                            totals[j][i][1] = vaddw_high_s32(totals[j][i][1], summed);
                        }
                    }
                }
                for j in 0..nb {
                    for i in 0..4 {
                        let mut l0 = [0i64; 2];
                        let mut l1 = [0i64; 2];
                        unsafe {
                            vst1q_s64(l0.as_mut_ptr(), totals[j][i][0]);
                            vst1q_s64(l1.as_mut_ptr(), totals[j][i][1]);
                        }
                        out[(mb + 4 * i) * n_cols + n0 + j] = l0[0];
                        out[(mb + 4 * i + 1) * n_cols + n0 + j] = l0[1];
                        out[(mb + 4 * i + 2) * n_cols + n0 + j] = l1[0];
                        out[(mb + 4 * i + 3) * n_cols + n0 + j] = l1[1];
                    }
                }
                n0 += nb;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use dsig_field::rng::{SplitMix64, XofRng};

    use super::*;
    use crate::ring71::dot71;

    fn random_matrix(rank: usize, cols: usize, seed: u8) -> (Vec<Vec<Ring71Coeff>>, Vec<Vec<Ring71Ntt>>) {
        let mut rng = XofRng::from_seed([seed; 32]);
        let coeffs: Vec<Vec<Ring71Coeff>> = (0..rank)
            .map(|_| (0..cols).map(|_| Ring71Coeff(core::array::from_fn(|_| rng.fp()))).collect())
            .collect();
        let ntts: Vec<Vec<Ring71Ntt>> = coeffs
            .iter()
            .map(|row| row.iter().map(Ring71Coeff::to_ntt).collect())
            .collect();
        (coeffs, ntts)
    }

    fn short_slice(rng: &mut SplitMix64, cols: usize, bound: i64) -> Vec<Ring71Coeff> {
        (0..cols)
            .map(|_| {
                Ring71Coeff::from_signed(&core::array::from_fn(|_| {
                    (rng.next_u64() % (2 * bound as u64)) as i64 - bound
                }))
            })
            .collect()
    }

    fn reference_ajtai(mat: &[Vec<Ring71Ntt>], slice: &[Ring71Coeff]) -> Vec<Ring71Coeff> {
        let v: Vec<Ring71Ntt> = slice.iter().map(Ring71Coeff::to_ntt).collect();
        mat.iter().map(|row| dot71(&row[..v.len()], &v)).collect()
    }

    #[test]
    fn int8_ring71_matches_ntt_across_all_available_kernels() {
        let rank = 6;
        let cols = 29;
        let (mat_c, mat_n) = random_matrix(rank, cols, 3);
        let int8 = Int8Ajtai71::from_coeffs(&mat_c);
        let mut rng = SplitMix64::new(3);
        let mut slices: Vec<Vec<Ring71Coeff>> = (0..5).map(|_| short_slice(&mut rng, cols, 1 << 10)).collect();
        slices.push(short_slice(&mut rng, cols, 1 << 14));
        slices.push(vec![Ring71Coeff::from_signed(&[-(1 << 14); DEG71]); cols]);
        slices.push(vec![Ring71Coeff::from_signed(&[(1 << 14) - 1; DEG71]); cols]);
        slices.push(short_slice(&mut rng, cols - 4, 1 << 10));
        let refs: Vec<&[Ring71Coeff]> = slices.iter().map(Vec::as_slice).collect();
        let want: Vec<Vec<Ring71Coeff>> = slices.iter().map(|s| reference_ajtai(&mat_n, s)).collect();
        let mut ran = 0;
        for kernel in [Kernel::Scalar, Kernel::Neon, Kernel::Avx512Vnni, Kernel::AvxVnni] {
            if !kernel.available() {
                continue;
            }
            assert_eq!(int8.commit_slices_coeff(&refs, kernel), want, "int8 kernel {kernel:?}");
            ran += 1;
        }
        assert!(ran >= 1);
        // Streaming tiled int8 matches bit for bit too.
        let full_slices: Vec<Vec<Ring71Coeff>> = slices[..8].to_vec();
        assert_eq!(commit_slices_tiled_int8(&mat_c, &full_slices, Kernel::best()), want[..8]);
    }

    #[test]
    fn int16_ring71_matches_ntt_across_all_available_kernels() {
        let rank = 12;
        let cols = 45;
        let (mat_c, mat_n) = random_matrix(rank, cols, 5);
        let int16 = Int16Ajtai71::from_coeffs(&mat_c);
        let mut rng = SplitMix64::new(5);
        let mut slices: Vec<Vec<Ring71Coeff>> = (0..5).map(|_| short_slice(&mut rng, cols, 1 << 10)).collect();
        slices.push(vec![Ring71Coeff::from_signed(&[-(1 << 10); DEG71]); cols]);
        slices.push(vec![Ring71Coeff::from_signed(&[1 << 10; DEG71]); cols]);
        slices.push(short_slice(&mut rng, cols - 4, 1 << 10));
        let refs: Vec<&[Ring71Coeff]> = slices.iter().map(Vec::as_slice).collect();
        let want: Vec<Vec<Ring71Coeff>> = slices.iter().map(|s| reference_ajtai(&mat_n, s)).collect();
        for kernel in [Kernel::Scalar, Kernel::Neon, Kernel::Avx512Vnni, Kernel::AvxVnni] {
            if kernel.available() {
                assert_eq!(int16.commit_slices_coeff(&refs, kernel), want, "int16 kernel {kernel:?}");
            }
        }
        // Streaming tiled int16 matches bit for bit too.
        let full_slices: Vec<Vec<Ring71Coeff>> = slices[..7].to_vec();
        assert_eq!(commit_slices_tiled_int16(&mat_c, &full_slices, Kernel::best()), want[..7]);
    }

    #[test]
    #[should_panic(expected = "outside [-2^10, 2^10]")]
    fn int16_refuses_witness_past_limb_range() {
        let (mat_c, _) = random_matrix(4, 2, 6);
        let int16 = Int16Ajtai71::from_coeffs(&mat_c);
        let s = vec![Ring71Coeff::from_signed(&[(1 << 10) + 1; DEG71]); 2];
        int16.commit_slices_coeff(&[&s], Kernel::Scalar);
    }

    #[test]
    #[should_panic(expected = "outside [-2^14, 2^14)")]
    fn int8_refuses_witness_past_two_byte_planes() {
        let (mat_c, _) = random_matrix(4, 2, 4);
        let int8 = Int8Ajtai71::from_coeffs(&mat_c);
        let s = vec![Ring71Coeff::from_signed(&[1 << 14; DEG71]); 2];
        int8.commit_slices_coeff(&[&s], Kernel::Scalar);
    }

    #[test]
    fn digits16_reconstruct_every_residue_width() {
        for v in [0i64, 1, -1, (1 << 15) - 1, 1 << 15, (P - 1) as i64, (1 << 60) + 12345] {
            let d = digits16(v);
            let back: i128 = d.iter().enumerate().map(|(i, &x)| (x as i128) << (16 * i)).sum();
            assert_eq!(back, v as i128, "{v}");
        }
    }
}
