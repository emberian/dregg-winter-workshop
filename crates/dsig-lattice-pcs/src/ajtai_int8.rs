//! The leaf-tier Ajtai product `A_2 s` of [`crate::commit::commit_fp`] as one int8 matrix product.
//!
//! For a rank-`SIS_RANK` matrix `A` of `cols` ring columns over `Z_p61[X] / (X^64 + 1)` and a short
//! witness `s` (coefficients in `[-2^14, 2^14)`), coefficient `c` of row `r` of `A s` is
//! `sum_(j, t) a_(r, j, c - t) s_(j, t)` with the negacyclic sign folded into `A`: an entry
//! `-a` is stored as `p - a`. So `A s = A_T s` for the public `(SIS_RANK * 64) x (64 cols)` matrix
//! `A_T` with entries in `[0, p)`. Every entry is split into eight unsigned bytes and every witness
//! coefficient into two balanced signed bytes, and
//!
//! `A s = sum_(pa < 8, ps < 2) 2^(8 pa + 8 ps) (A_T^(pa) s^(ps))  (mod p)`,
//!
//! one `u8 x s8 -> i32` GEMM with `M = SIS_RANK * 64 * 8 = 6144` rows, `K = 64 cols`, and `N = 2`
//! columns per committed slice: `12,288` int8 multiply-adds per witness coefficient, against the
//! NTT path's 64-point transform and `SIS_RANK` pointwise products of 61-bit residues.
//!
//! Kernels: a portable `i32` reference, AVX-512 VNNI (`vpdpbusd` on 512-bit registers) and AVX-VNNI
//! (`vpdpbusd` on 256-bit registers), selected at run time. All three produce the same `i64`
//! partial sums; [`Int8Ajtai::commit_slices`] reduces them mod `p` and returns the NTT
//! representation, which `tests` check equals [`crate::commit::ajtai_mul`] bit for bit.

use dsig_field::fp::{Fp, P};
use dsig_field::par;

use crate::params::SIS_RANK;
use crate::ring64::{RING_DIM, Ring64Coeff, Ring64Ntt, centered_fp};

/// Unsigned byte planes of a 61-bit residue.
pub const A_PLANES: usize = 8;
/// Balanced signed byte planes of a witness coefficient in `[-2^14, 2^14)` (`lo + 256 hi` with
/// `lo` in `[-128, 128)` reaches `hi` in `[-64, 64)`, inside an `i8`).
pub const S_PLANES: usize = 2;
/// Output rows of the GEMM: `(r, c, pa)`.
pub const M_ROWS: usize = SIS_RANK * RING_DIM * A_PLANES;
/// `k`-quads accumulated in `i32` before a flush to `i64`: each quad adds at most
/// `4 * 255 * 128 < 2^17` in magnitude, so `2^13` quads stay below `2^30`.
const QUAD_FLUSH: usize = 1 << 13;

/// The kernels, in the order [`Kernel::best`] prefers them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kernel {
    Avx512Vnni,
    AvxVnni,
    Scalar,
}

impl Kernel {
    pub fn available(self) -> bool {
        match self {
            Kernel::Scalar => true,
            #[cfg(target_arch = "x86_64")]
            Kernel::Avx512Vnni => std::arch::is_x86_feature_detected!("avx512vnni") && std::arch::is_x86_feature_detected!("avx512f"),
            #[cfg(target_arch = "x86_64")]
            Kernel::AvxVnni => std::arch::is_x86_feature_detected!("avxvnni") && std::arch::is_x86_feature_detected!("avx2"),
            #[cfg(not(target_arch = "x86_64"))]
            _ => false,
        }
    }

    pub fn best() -> Self {
        [Kernel::Avx512Vnni, Kernel::AvxVnni, Kernel::Scalar].into_iter().find(|k| k.available()).expect("scalar is always available")
    }
}

/// `A_T` in VNNI layout: byte `((kq * M_ROWS) + m) * 4 + (k % 4)` is `A_T[m][4 kq + k % 4]`, with row
/// `m = (r * 64 + c) * A_PLANES + pa`.
pub struct Int8Ajtai {
    cols: usize,
    kq: usize,
    packed: Vec<u8>,
}

/// Coefficient `c` of `a X^t` in `X^64 + 1`, as a residue in `[0, p)`.
fn negacyclic_entry(a: &[Fp; RING_DIM], c: usize, t: usize) -> u64 {
    if t <= c {
        a[c - t].value()
    } else {
        (-a[c + RING_DIM - t]).value()
    }
}

impl Int8Ajtai {
    /// Precompute from a matrix in NTT form (`mat[r][j]`, as `AkitaParams::a2_ntt`).
    pub fn new(mat: &[Vec<Ring64Ntt>; SIS_RANK]) -> Self {
        let cols = mat[0].len();
        let k = cols * RING_DIM;
        let kq = k.div_ceil(4);
        let coeffs: Vec<Vec<[Fp; RING_DIM]>> = mat.iter().map(|row| row.iter().map(|a| a.to_coeff().0).collect()).collect();
        let mut packed = vec![0u8; kq * M_ROWS * 4];
        par::for_each_chunk_mut(&mut packed, M_ROWS * 4, |off, chunk| {
            // One chunk per k-quad (the chunk size is a multiple of a quad's bytes).
            debug_assert_eq!(off % (M_ROWS * 4), 0);
            for (qi, quad) in chunk.chunks_mut(M_ROWS * 4).enumerate() {
                let q = off / (M_ROWS * 4) + qi;
                for kk in 0..4 {
                    let kidx = 4 * q + kk;
                    if kidx >= k {
                        continue;
                    }
                    let (j, t) = (kidx / RING_DIM, kidx % RING_DIM);
                    for r in 0..SIS_RANK {
                        for c in 0..RING_DIM {
                            let v = negacyclic_entry(&coeffs[r][j], c, t);
                            for pa in 0..A_PLANES {
                                let m = (r * RING_DIM + c) * A_PLANES + pa;
                                quad[m * 4 + kk] = (v >> (8 * pa)) as u8;
                            }
                        }
                    }
                }
            }
        });
        Self { cols, kq, packed }
    }

    pub fn cols(&self) -> usize {
        self.cols
    }

    /// Bytes of `A_T`.
    pub fn matrix_bytes(&self) -> usize {
        self.packed.len()
    }

    /// The witness columns of `slices` (each `cols` short elements in coefficient form) as balanced
    /// signed bytes: column `n = slice * S_PLANES + ps`, `kq * 4` bytes each.
    fn witness_columns(&self, slices: &[&[Ring64Coeff]]) -> Vec<i8> {
        let stride = self.kq * 4;
        let mut out = vec![0i8; slices.len() * S_PLANES * stride];
        for (si, s) in slices.iter().enumerate() {
            assert!(s.len() <= self.cols, "slice wider than the matrix");
            for (j, e) in s.iter().enumerate() {
                for (t, &v) in e.0.iter().enumerate() {
                    let x = centered_fp(v);
                    assert!((-(1 << 14)..(1 << 14)).contains(&x), "witness coefficient outside [-2^14, 2^14)");
                    let lo = ((x + 128).rem_euclid(256) - 128) as i8;
                    let hi = ((x - lo as i64) >> 8) as i8;
                    let k = j * RING_DIM + t;
                    out[(si * S_PLANES) * stride + k] = lo;
                    out[(si * S_PLANES + 1) * stride + k] = hi;
                }
            }
        }
        out
    }

    /// `C[m][n] = sum_k A_T[m][k] B[n][k]` for the witness columns `b` (`n_cols` columns), as `i64`,
    /// row-major `C[m * n_cols + n]`.
    pub fn gemm(&self, b: &[i8], n_cols: usize, kernel: Kernel) -> Vec<i64> {
        assert!(kernel.available(), "kernel {kernel:?} is not available on this CPU");
        assert_eq!(b.len(), n_cols * self.kq * 4);
        let mut c = vec![0i64; M_ROWS * n_cols];
        // Parallel over blocks of 64 rows; each block owns its rows of C.
        par::for_each_chunk_mut(&mut c, 64 * n_cols, |off, rows| {
            let m0 = off / n_cols;
            match kernel {
                Kernel::Scalar => gemm_scalar(&self.packed, self.kq, b, n_cols, m0, rows),
                #[cfg(target_arch = "x86_64")]
                Kernel::Avx512Vnni => unsafe { x86::gemm_avx512(&self.packed, self.kq, b, n_cols, m0, rows) },
                #[cfg(target_arch = "x86_64")]
                Kernel::AvxVnni => unsafe { x86::gemm_avxvnni(&self.packed, self.kq, b, n_cols, m0, rows) },
                #[cfg(not(target_arch = "x86_64"))]
                _ => unreachable!("checked available above"),
            }
        });
        c
    }

    /// `A s` for every slice, in NTT form: the leaf commitments of [`crate::commit::commit_fp`].
    pub fn commit_slices(&self, slices: &[&[Ring64Coeff]], kernel: Kernel) -> Vec<[Ring64Ntt; SIS_RANK]> {
        let n_cols = slices.len() * S_PLANES;
        let b = self.witness_columns(slices);
        let c = self.gemm(&b, n_cols, kernel);
        let p = P as i128;
        par::map_range(slices.len(), 1, |si| {
            core::array::from_fn(|r| {
                let coeffs: [Fp; RING_DIM] = core::array::from_fn(|cc| {
                    let mut acc = 0i128;
                    for pa in 0..A_PLANES {
                        let m = (r * RING_DIM + cc) * A_PLANES + pa;
                        let lo = c[m * n_cols + si * S_PLANES] as i128;
                        let hi = c[m * n_cols + si * S_PLANES + 1] as i128;
                        acc += (lo + (hi << 8)) << (8 * pa);
                    }
                    Fp::new(acc.rem_euclid(p) as u64)
                });
                Ring64Coeff(coeffs).to_ntt()
            })
        })
    }
}

fn gemm_scalar(a: &[u8], kq: usize, b: &[i8], n_cols: usize, m0: usize, out: &mut [i64]) {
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
                    let base = (q * M_ROWS + m) * 4;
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

#[cfg(target_arch = "x86_64")]
mod x86 {
    use core::arch::x86_64::*;

    use super::{M_ROWS, QUAD_FLUSH};

    /// The quad `4 q .. 4 q + 4` of witness column `n`, as one `i32`.
    #[inline(always)]
    unsafe fn quad(b: &[i8], stride: usize, n: usize, q: usize) -> i32 {
        unsafe { core::ptr::read_unaligned(b.as_ptr().add(n * stride + 4 * q) as *const i32) }
    }

    /// 64 rows (4 registers of 16 `i32`) by up to 6 columns per pass.
    #[target_feature(enable = "avx512f,avx512vnni")]
    pub unsafe fn gemm_avx512(a: &[u8], kq: usize, b: &[i8], n_cols: usize, m0: usize, out: &mut [i64]) {
        const NB: usize = 6;
        let rows = out.len() / n_cols;
        debug_assert_eq!(rows, 64);
        let stride = kq * 4;
        let mut n0 = 0;
        while n0 < n_cols {
            let nb = NB.min(n_cols - n0);
            let mut total = [[0i64; 64]; NB];
            for q0 in (0..kq).step_by(QUAD_FLUSH) {
                let mut acc = [[_mm512_setzero_si512(); 4]; NB];
                for q in q0..(q0 + QUAD_FLUSH).min(kq) {
                    let ap = unsafe { a.as_ptr().add((q * M_ROWS + m0) * 4) };
                    let av: [__m512i; 4] = core::array::from_fn(|i| unsafe { _mm512_loadu_si512(ap.add(64 * i) as *const _) });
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

    /// 64 rows in 16-row passes (2 registers of 8 `i32`) by up to 4 columns.
    #[target_feature(enable = "avx2,avxvnni")]
    pub unsafe fn gemm_avxvnni(a: &[u8], kq: usize, b: &[i8], n_cols: usize, m0: usize, out: &mut [i64]) {
        const NB: usize = 4;
        let rows = out.len() / n_cols;
        debug_assert_eq!(rows, 64);
        let stride = kq * 4;
        for mb in (0..64).step_by(16) {
            let mut n0 = 0;
            while n0 < n_cols {
                let nb = NB.min(n_cols - n0);
                let mut total = [[0i64; 16]; NB];
                for q0 in (0..kq).step_by(QUAD_FLUSH) {
                    let mut acc = [[_mm256_setzero_si256(); 2]; NB];
                    for q in q0..(q0 + QUAD_FLUSH).min(kq) {
                        let ap = unsafe { a.as_ptr().add((q * M_ROWS + m0 + mb) * 4) };
                        let av: [__m256i; 2] = core::array::from_fn(|i| unsafe { _mm256_loadu_si256(ap.add(32 * i) as *const _) });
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
}

/// Counters for the deleted-path check: how many witness NTTs and NTT-domain Ajtai products the
/// int8 commit performs (both zero; the NTT path performs one per limb and one per slice).
pub fn commit_fp_int8(
    params: &crate::params::AkitaParams,
    int8: &Int8Ajtai,
    evals: &[Fp],
    blinder_seed: [u8; 32],
    kernel: Kernel,
) -> crate::commit::AkitaProverState {
    use crate::params::{ColumnKind, GENERAL_LIMBS, LIMB_BITS};
    use crate::ring64::decompose_balanced_into;
    let shape = params.shape;
    assert_eq!(evals.len(), shape.num_scalars());
    assert_eq!(shape.leaf_limbs, GENERAL_LIMBS, "GeneralFp needs AkitaParams::setup (not setup_norm1)");
    assert_eq!(int8.cols(), params.a2_ntt[0].len(), "int8 matrix built from another A_2");
    let num_slices = shape.d0 * shape.d1;
    let d2 = shape.d2;
    let leaf_limbs: Vec<Vec<Ring64Coeff>> = par::map_range(num_slices, 2, |s| {
        let mut limbs = vec![Ring64Coeff::ZERO; GENERAL_LIMBS * d2];
        let mut split = [Ring64Coeff::ZERO; GENERAL_LIMBS];
        for i2 in 0..d2 {
            let base = (s * d2 + i2) * RING_DIM;
            let raw: [Fp; RING_DIM] = evals[base..base + RING_DIM].try_into().expect("ring-sized chunk");
            decompose_balanced_into(&Ring64Coeff(raw), LIMB_BITS, &mut split);
            for (l, limb) in split.iter().enumerate() {
                limbs[l * d2 + i2] = *limb;
            }
        }
        limbs
    });
    // Slices in batches, so the witness columns of a batch stay in cache across the row blocks.
    const BATCH: usize = 16;
    let mut tier1 = Vec::with_capacity(num_slices);
    for chunk in leaf_limbs.chunks(BATCH) {
        let refs: Vec<&[Ring64Coeff]> = chunk.iter().map(Vec::as_slice).collect();
        tier1.extend(int8.commit_slices(&refs, kernel));
    }
    crate::commit::finish_upper_tiers(params, ColumnKind::GeneralFp, evals.to_vec(), leaf_limbs, tier1, blinder_seed, 0, 0)
}

#[cfg(test)]
mod tests {
    use dsig_field::rng::{SplitMix64, XofRng};

    use super::*;
    use crate::commit::{ajtai_mul, commit_fp};
    use crate::params::AkitaParams;

    fn random_matrix(cols: usize, seed: u8) -> [Vec<Ring64Ntt>; SIS_RANK] {
        let mut rng = XofRng::from_seed([seed; 32]);
        core::array::from_fn(|_| (0..cols).map(|_| Ring64Ntt(core::array::from_fn(|_| rng.fp()))).collect())
    }

    fn short_slice(rng: &mut SplitMix64, cols: usize, bound: i64) -> Vec<Ring64Coeff> {
        (0..cols)
            .map(|_| Ring64Coeff::from_signed(core::array::from_fn(|_| (rng.next_u64() % (2 * bound as u64)) as i64 - bound)))
            .collect()
    }

    /// Every available kernel agrees with the NTT-domain product bit for bit, at the witness
    /// extremes `-2^14` and `2^14 - 1` as well as on random short slices, including a slice
    /// narrower than the matrix.
    #[test]
    fn int8_products_equal_the_ntt_ajtai_product() {
        let cols = 37;
        let mat = random_matrix(cols, 3);
        let int8 = Int8Ajtai::new(&mat);
        let mut rng = SplitMix64::new(3);
        let mut slices: Vec<Vec<Ring64Coeff>> = (0..5).map(|_| short_slice(&mut rng, cols, 1 << 10)).collect();
        slices.push(short_slice(&mut rng, cols, 1 << 14));
        slices.push(vec![Ring64Coeff::from_signed([-(1 << 14); RING_DIM]); cols]);
        slices.push(vec![Ring64Coeff::from_signed([(1 << 14) - 1; RING_DIM]); cols]);
        slices.push(short_slice(&mut rng, cols - 4, 1 << 10));
        let refs: Vec<&[Ring64Coeff]> = slices.iter().map(Vec::as_slice).collect();
        let want: Vec<[Ring64Ntt; SIS_RANK]> =
            slices.iter().map(|s| ajtai_mul(&mat, &s.iter().map(Ring64Coeff::to_ntt).collect::<Vec<_>>())).collect();
        let mut ran = 0;
        for kernel in [Kernel::Scalar, Kernel::Avx512Vnni, Kernel::AvxVnni] {
            if !kernel.available() {
                eprintln!("kernel {kernel:?} not available here");
                continue;
            }
            assert_eq!(int8.commit_slices(&refs, kernel), want, "kernel {kernel:?}");
            ran += 1;
        }
        assert!(ran >= 1);
    }

    /// A witness coefficient outside the two signed byte planes is refused, not wrapped: at `2^14`
    /// the high plane would still fit, so the guard is the range check, not the `i8` cast.
    #[test]
    #[should_panic(expected = "outside [-2^14, 2^14)")]
    fn refuses_a_witness_coefficient_past_two_byte_planes() {
        let mat = random_matrix(2, 4);
        let int8 = Int8Ajtai::new(&mat);
        let s = vec![Ring64Coeff::from_signed([1 << 14; RING_DIM]); 2];
        int8.commit_slices(&[&s], Kernel::Scalar);
    }

    /// `commit_fp_int8` builds the same prover state as `commit_fp`: leaf limbs, every tier and the
    /// root.
    #[test]
    fn int8_commit_fp_matches_commit_fp() {
        let params = AkitaParams::setup(14, [9; 32]).unwrap();
        let int8 = Int8Ajtai::new(&params.a2_ntt);
        let mut rng = XofRng::from_seed([10; 32]);
        let evals: Vec<Fp> = (0..params.shape.num_scalars()).map(|_| rng.fp()).collect();
        let want = commit_fp(&params, &evals, [11; 32]);
        let got = commit_fp_int8(&params, &int8, &evals, [11; 32], Kernel::best());
        assert_eq!(got.leaf_limbs, want.leaf_limbs);
        assert_eq!(got.tier1, want.tier1);
        assert_eq!(got.tier2, want.tier2);
        assert_eq!(got.root, want.root);
    }
}
