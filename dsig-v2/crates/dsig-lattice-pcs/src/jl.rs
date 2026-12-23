//! Johnson–Lindenstrauss exact-`l_2` projection (`JlMatrix`), integer norm bounds, error types,
//! and canonical wide signed bit-packing shared by [`crate::outer_lab`], [`crate::prover`], and
//! [`crate::verifier`].

use alloc::vec;
use alloc::vec::Vec;

use dsig_field::fp::Fp;
use dsig_field::keccak::{DOMAIN_RNG, State, keccak_p12_batch};
use dsig_field::par;
use dsig_field::transcript::WordChannel;

/// Rows of every JL projection.
pub const JL_ROWS: usize = 256;
/// Independent batches binding a projection to its witness. Each batch is one `F_p` equation
/// `<beta_t, Pi u - p> = 0` with `beta_t` drawn after `p`; a projection that is not `Pi u (mod p)`
/// passes all of them with probability `p^-JL_COPIES < 2^-182`.
pub const JL_COPIES: usize = 3;
/// Widest signed field of a projection or an `l_2`-checked final coefficient on the wire.
/// The canonical wide signed bit-packing itself lives in [`crate::golomb_rice`]; re-exported
/// here so existing `crate::jl` paths keep working.
pub use crate::golomb_rice::{WIDE_MAX_BITS, final_width};
pub(crate) use crate::golomb_rice::{pack_wide, unpack_wide};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TailError {
    Shape,
    LinearLane,
    AjtaiCommitment,
    /// A final coefficient outside its range.
    NormBound,
    /// `||z_final||_2^2` above the plan's bound.
    FinalL2Bound,
    /// `||p||_2^2 > 256 B^2` for a JL projection.
    JlProjectionBound,
    /// `Tr(v) != sum_j beta_j p_j`: the sent trace element does not match the projection.
    JlTraceMismatch,
}

/// A proving input is incompatible with the plan or exceeds its bounds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProveError {
    /// Unsupported plan, input dimensions or quadratic layout.
    Shape,
    JlProjection { round: usize },
    FinalL2 { norm_sq: u128, bound_sq: u128 },
    FinalWidth,
}

/// `ceil(sqrt(x))`.
pub fn ceil_sqrt(x: u128) -> u128 {
    let r = x.isqrt();
    if r * r == x { r } else { r + 1 }
}

/// `ceil(256 b_sq / 30)`: the squared norm the modular JL lemma concludes for a witness whose
/// projection passed `||p||^2 <= 256 b_sq`.
pub fn jl_proven_sq(b_sq: u128) -> Option<u128> {
    Some(b_sq.checked_mul(256)?.div_ceil(30))
}

pub(crate) fn norm_sq_i128(p: &[i128]) -> u128 {
    p.iter()
        .fold(0u128, |acc, v| acc.saturating_add(v.unsigned_abs().saturating_mul(v.unsigned_abs())))
}

fn round_label(rnd: usize, lane: usize) -> [u8; 8] {
    let mut out = [0u8; 8];
    out[..4].copy_from_slice(&(rnd as u32).to_le_bytes());
    out[4..].copy_from_slice(&(lane as u32).to_le_bytes());
    out
}

// ---------------------------------------------------------------------------------------------
// The JL projection.

const JL_BLOCK_WORDS: usize = 17;
const JL_BLOCK_COEFFS: usize = JL_BLOCK_WORDS * 8; // 136 bytes = 136 coefficients per 4-row quad
const JL_QUADS: usize = JL_ROWS / 4; // 64 quads covering all 256 rows

#[inline]
fn jl_quad_state(seed: &[u64; 4], blk: usize, quad: usize) -> State {
    let mut st = [0u64; 25];
    st[0] = seed[0];
    st[1] = seed[1];
    st[2] = seed[2];
    st[3] = seed[3];
    st[4] = (blk as u64) | ((quad as u64) << 32);
    st[5] = DOMAIN_RNG as u64;
    st[16] = 1u64 << 63;
    st
}

#[inline(always)]
fn state_rate_bytes(st: &State) -> [u8; JL_BLOCK_COEFFS] {
    let mut out = [0u8; JL_BLOCK_COEFFS];
    for w in 0..JL_BLOCK_WORDS {
        out[8 * w..8 * w + 8].copy_from_slice(&st[w].to_le_bytes());
    }
    out
}

#[repr(align(32))]
#[derive(Clone, Copy)]
struct JlLane4([u64; 4]);

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn jl_accum_block_avx2(sub: &mut [JlLane4; JL_BLOCK_COEFFS], st: &State, table: &[JlLane4; 256]) {
    use core::arch::x86_64::*;
    let tbl_ptr = table.as_ptr() as *const __m256i;
    let sub_ptr = sub.as_mut_ptr() as *mut __m256i;
    for wi in 0..JL_BLOCK_WORDS {
        let mut word = st[wi];
        let base = wi * 8;
        for bi in 0..8 {
            let idx = (word & 0xff) as usize;
            word >>= 8;
            unsafe {
                let dst = sub_ptr.add(base + bi);
                let cur = _mm256_load_si256(dst);
                let add = _mm256_load_si256(tbl_ptr.add(idx));
                _mm256_store_si256(dst, _mm256_add_epi64(cur, add));
            }
        }
    }
}

#[inline]
fn jl_accum_block_scalar(sub: &mut [JlLane4; JL_BLOCK_COEFFS], st: &State, table: &[JlLane4; 256], n_coeffs: usize) {
    let bytes = state_rate_bytes(st);
    for k in 0..n_coeffs {
        let e = &table[bytes[k] as usize].0;
        let d = &mut sub[k].0;
        d[0] += e[0];
        d[1] += e[1];
        d[2] += e[2];
    }
}

/// `Pi` in `{-1, 0, 1}^((reps * JL_ROWS) x coeffs)`, entries `+1` and `-1` with probability `1/4`
/// each, streamed on the fly in `136`-coefficient x `4`-row TurboSHAKE256 tiles using multi-way
/// SIMD [`keccak_p12_batch`]. Each of the `reps` blocks of `JL_ROWS` rows has its own seed, so the
/// blocks are independent `JL_ROWS`-row projections; [`jl_blocks_within`] checks each block against
/// the single-projection bound.
pub struct JlMatrix {
    coeffs: usize,
    seeds: Vec<[u64; 4]>,
}

/// Largest squared `l_2` norm over the `JL_ROWS`-row blocks of a stacked projection `p`.
pub fn jl_max_block_sq(p: &[i128]) -> u128 {
    p.chunks(JL_ROWS).map(norm_sq_i128).max().unwrap_or(0)
}

/// `||p_k||_2^2 <= 256 b_sq` for every `JL_ROWS`-row block `p_k` of a stacked projection `p`
/// (`p.len()` a positive multiple of `JL_ROWS`).
pub fn jl_blocks_within(p: &[i128], b_sq: u128) -> bool {
    !p.is_empty() && p.len() % JL_ROWS == 0 && p.chunks(JL_ROWS).all(|blk| jl_block_within(blk, b_sq))
}

/// `||p||_2^2 <= 256 b_sq`. A bound past `u128` admits nothing: [`norm_sq_i128`] saturates there.
pub(crate) fn jl_block_within(p: &[i128], b_sq: u128) -> bool {
    b_sq.checked_mul(256).is_some_and(|bound| norm_sq_i128(p) <= bound)
}

impl JlMatrix {
    /// One `JL_ROWS`-row projection.
    pub fn sample<T: WordChannel>(tr: &mut T, rnd: usize, coeffs: usize) -> Self {
        Self::sample_reps(tr, rnd, coeffs, 1)
    }

    /// `reps >= 1` independent `JL_ROWS`-row projections (`reps = 1` draws exactly what
    /// [`JlMatrix::sample`] draws).
    pub fn sample_reps<T: WordChannel>(tr: &mut T, rnd: usize, coeffs: usize, reps: usize) -> Self {
        assert!(reps >= 1);
        let seeds = (0..reps)
            .map(|rep| {
                tr.absorb_words(b"lab/jl", &[u64::from_le_bytes(round_label(rnd, rep))]);
                [tr.draw_word(), tr.draw_word(), tr.draw_word(), tr.draw_word()]
            })
            .collect();
        Self { coeffs, seeds }
    }

    /// Total rows `reps * JL_ROWS`.
    pub fn rows(&self) -> usize {
        self.seeds.len() * JL_ROWS
    }

    /// `Pi[row][t]`.
    pub fn entry(&self, row: usize, t: usize) -> i64 {
        let seed = &self.seeds[row / JL_ROWS];
        let row = row % JL_ROWS;
        let blk = t / JL_BLOCK_COEFFS;
        let k = t % JL_BLOCK_COEFFS;
        let quad = row / 4;
        let sub = row % 4;
        let mut st = [jl_quad_state(seed, blk, quad)];
        keccak_p12_batch(&mut st);
        let byte = (st[0][k / 8] >> (8 * (k % 8))) as u8;
        match (byte >> (2 * sub)) & 3 {
            0 => 1,
            1 => -1,
            _ => 0,
        }
    }

    /// `Pi s` over the integers, streaming `136`-coefficient tiles in parallel with 8-way SIMD Keccak.
    pub fn project(&self, s: &[i64]) -> Vec<i128> {
        assert_eq!(s.len(), self.coeffs);
        self.seeds.iter().flat_map(|seed| self.project_block(seed, s)).collect()
    }

    fn project_block(&self, seed: &[u64; 4], s: &[i64]) -> Vec<i128> {
        let n_blocks = self.coeffs.div_ceil(JL_BLOCK_COEFFS);
        if n_blocks == 0 {
            return vec![0; JL_ROWS];
        }
        let grain = (n_blocks / (par::threads() * 8)).max(1);
        let totals = par::fold_range(
            n_blocks,
            grain,
            || [0i128; JL_ROWS],
            |mut acc, blk| {
                let c_start = blk * JL_BLOCK_COEFFS;
                let n_coeffs = JL_BLOCK_COEFFS.min(self.coeffs - c_start);
                let s_blk = &s[c_start..c_start + n_coeffs];
                for g in 0..(JL_QUADS / 8) {
                    let q0 = 8 * g;
                    let mut states: [State; 8] =
                        core::array::from_fn(|r| jl_quad_state(seed, blk, q0 + r));
                    keccak_p12_batch(&mut states);
                    for r in 0..8 {
                        let bytes = state_rate_bytes(&states[r]);
                        let row0 = 4 * (q0 + r);
                        let mut p = [0i128; 4];
                        let mut m = [0i128; 4];
                        for k in 0..n_coeffs {
                            let v = s_blk[k] as i128;
                            let b = bytes[k];
                            match b & 3 {
                                0 => p[0] += v,
                                1 => m[0] += v,
                                _ => {}
                            }
                            match (b >> 2) & 3 {
                                0 => p[1] += v,
                                1 => m[1] += v,
                                _ => {}
                            }
                            match (b >> 4) & 3 {
                                0 => p[2] += v,
                                1 => m[2] += v,
                                _ => {}
                            }
                            match (b >> 6) & 3 {
                                0 => p[3] += v,
                                1 => m[3] += v,
                                _ => {}
                            }
                        }
                        for j in 0..4 {
                            acc[row0 + j] += p[j] - m[j];
                        }
                    }
                }
                acc
            },
            |mut a, b| {
                for j in 0..JL_ROWS {
                    a[j] += b[j];
                }
                a
            },
        );
        totals.to_vec()
    }

    /// `w_(c, t) = sum_j beta_(c, j) Pi[j][t]` in `F_p` for every batching vector `c`, streaming
    /// `136`-coefficient tiles in parallel with 8-way SIMD Keccak, 4-row 256-entry byte-indexed
    /// LUTs (`6 KiB`/quad in L1D), and overflow-free `u64` inner accumulators.
    pub fn combine_all(&self, betas: &[Vec<Fp>]) -> Vec<Vec<Fp>> {
        assert!(betas.iter().all(|b| b.len() == self.rows()));
        let mut out: Option<Vec<Vec<Fp>>> = None;
        for (rep, seed) in self.seeds.iter().enumerate() {
            let blk_betas: Vec<&[Fp]> = betas.iter().map(|b| &b[rep * JL_ROWS..(rep + 1) * JL_ROWS]).collect();
            let part = self.combine_block(seed, &blk_betas);
            out = Some(match out {
                None => part,
                Some(mut acc) => {
                    for (a, p) in acc.iter_mut().zip(&part) {
                        for (x, &y) in a.iter_mut().zip(p) {
                            *x += y;
                        }
                    }
                    acc
                }
            });
        }
        out.expect("reps >= 1")
    }

    fn combine_block(&self, seed: &[u64; 4], betas: &[&[Fp]]) -> Vec<Vec<Fp>> {
        let nb = betas.len();
        let n_blocks = self.coeffs.div_ceil(JL_BLOCK_COEFFS);
        if n_blocks == 0 {
            return vec![Vec::new(); nb];
        }
        let grain = (n_blocks / (par::threads() * 8)).max(1);
        if nb == JL_COPIES {
            #[cfg(target_arch = "x86_64")]
            let use_avx2 = {
                #[cfg(feature = "std")]
                {
                    std::arch::is_x86_feature_detected!("avx2")
                }
                #[cfg(not(feature = "std"))]
                {
                    cfg!(target_feature = "avx2")
                }
            };

            let sgn = |code: usize, v: Fp| match code {
                0 => v,
                1 => -v,
                _ => Fp::ZERO,
            };
            let lut: Vec<[JlLane4; 256]> = (0..JL_QUADS)
                .map(|q| {
                    let mut tbl = [JlLane4([0u64; 4]); 256];
                    let mut lo = [[Fp::ZERO; JL_COPIES]; 16];
                    let mut hi = [[Fp::ZERO; JL_COPIES]; 16];
                    for b1 in 0..4 {
                        for b0 in 0..4 {
                            let idx = b0 | (b1 << 2);
                            for c in 0..JL_COPIES {
                                lo[idx][c] = sgn(b0, betas[c][4 * q]) + sgn(b1, betas[c][4 * q + 1]);
                                hi[idx][c] = sgn(b0, betas[c][4 * q + 2]) + sgn(b1, betas[c][4 * q + 3]);
                            }
                        }
                    }
                    for h in 0..16 {
                        for l in 0..16 {
                            let idx = l | (h << 4);
                            for c in 0..JL_COPIES {
                                tbl[idx].0[c] = (lo[l][c] + hi[h][c]).value();
                            }
                        }
                    }
                    tbl
                })
                .collect();

            let blocks: Vec<[[Fp; JL_BLOCK_COEFFS]; JL_COPIES]> = par::map_range(n_blocks, grain, |blk| {
                let c_start = blk * JL_BLOCK_COEFFS;
                let n_coeffs = JL_BLOCK_COEFFS.min(self.coeffs - c_start);
                let mut acc = [[0u128; JL_COPIES]; JL_BLOCK_COEFFS];
                for g in 0..(JL_QUADS / 8) {
                    let q0 = 8 * g;
                    let mut states: [State; 8] =
                        core::array::from_fn(|r| jl_quad_state(seed, blk, q0 + r));
                    keccak_p12_batch(&mut states);
                    let mut sub = [JlLane4([0u64; 4]); JL_BLOCK_COEFFS];
                    #[cfg(target_arch = "x86_64")]
                    if use_avx2 && n_coeffs == JL_BLOCK_COEFFS {
                        for r in 0..8 {
                            // SAFETY: AVX2 was detected above.
                            unsafe { jl_accum_block_avx2(&mut sub, &states[r], &lut[q0 + r]) };
                        }
                    } else {
                        for r in 0..8 {
                            jl_accum_block_scalar(&mut sub, &states[r], &lut[q0 + r], n_coeffs);
                        }
                    }
                    #[cfg(not(target_arch = "x86_64"))]
                    for r in 0..8 {
                        jl_accum_block_scalar(&mut sub, &states[r], &lut[q0 + r], n_coeffs);
                    }
                    for k in 0..n_coeffs {
                        let s = &sub[k].0;
                        acc[k][0] += s[0] as u128;
                        acc[k][1] += s[1] as u128;
                        acc[k][2] += s[2] as u128;
                    }
                }
                let mut out = [[Fp::ZERO; JL_BLOCK_COEFFS]; JL_COPIES];
                for k in 0..n_coeffs {
                    out[0][k] = Fp::from_u128(acc[k][0]);
                    out[1][k] = Fp::from_u128(acc[k][1]);
                    out[2][k] = Fp::from_u128(acc[k][2]);
                }
                out
            });
            return (0..JL_COPIES)
                .map(|c| {
                    let mut out = Vec::with_capacity(self.coeffs);
                    for (blk, chunk) in blocks.iter().enumerate() {
                        let n = JL_BLOCK_COEFFS.min(self.coeffs - blk * JL_BLOCK_COEFFS);
                        out.extend_from_slice(&chunk[c][..n]);
                    }
                    out
                })
                .collect();
        }
        let blocks: Vec<Vec<Fp>> = par::map_range(n_blocks, grain, |blk| {
            let c_start = blk * JL_BLOCK_COEFFS;
            let n_coeffs = JL_BLOCK_COEFFS.min(self.coeffs - c_start);
            let mut pos = vec![0u128; n_coeffs * nb];
            let mut neg = vec![0u128; n_coeffs * nb];
            for g in 0..(JL_QUADS / 8) {
                let q0 = 8 * g;
                let mut states: [State; 8] =
                    core::array::from_fn(|r| jl_quad_state(seed, blk, q0 + r));
                keccak_p12_batch(&mut states);
                for r in 0..8 {
                    let bytes = state_rate_bytes(&states[r]);
                    let row0 = 4 * (q0 + r);
                    for k in 0..n_coeffs {
                        let b = bytes[k];
                        for sub in 0..4 {
                            let acc = match (b >> (2 * sub)) & 3 {
                                0 => &mut pos,
                                1 => &mut neg,
                                _ => continue,
                            };
                            let j = row0 + sub;
                            for (c, beta) in betas.iter().enumerate() {
                                acc[c * n_coeffs + k] += beta[j].value() as u128;
                            }
                        }
                    }
                }
            }
            (0..n_coeffs * nb).map(|i| Fp::from_u128(pos[i]) - Fp::from_u128(neg[i])).collect()
        });
        (0..nb)
            .map(|c| {
                let mut out = Vec::with_capacity(self.coeffs);
                for (blk, chunk) in blocks.iter().enumerate() {
                    let n = JL_BLOCK_COEFFS.min(self.coeffs - blk * JL_BLOCK_COEFFS);
                    out.extend_from_slice(&chunk[c * n..(c + 1) * n]);
                }
                out
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;
    use dsig_field::transcript::Transcript;

    #[test]
    fn jl_matrix_project_and_combine_match_entry_definition() {
        for reps in [1usize, 2] {
            let mut tr = Transcript::new(b"jl-unit");
            let pi = JlMatrix::sample_reps(&mut tr, 2, 300, reps);
            assert_eq!(pi.rows(), reps * JL_ROWS);
            let mut rng = SplitMix64::new(42);
            let s: Vec<i64> = (0..300).map(|_| (rng.next_u64() % 201) as i64 - 100).collect();
            let proj = pi.project(&s);
            assert_eq!(proj.len(), pi.rows());
            for row in 0..pi.rows() {
                let direct: i128 = (0..300).map(|t| pi.entry(row, t) as i128 * s[t] as i128).sum();
                assert_eq!(proj[row], direct, "project row {row}");
            }
            let betas: Vec<Vec<Fp>> = (0..JL_COPIES).map(|_| (0..pi.rows()).map(|_| rng.fp()).collect()).collect();
            let combined = pi.combine_all(&betas);
            for c in 0..JL_COPIES {
                for t in [0usize, 13, 135, 136, 299] {
                    let direct = (0..pi.rows()).fold(Fp::ZERO, |acc, r| {
                        let e = pi.entry(r, t);
                        if e == 1 {
                            acc + betas[c][r]
                        } else if e == -1 {
                            acc - betas[c][r]
                        } else {
                            acc
                        }
                    });
                    assert_eq!(combined[c][t], direct, "combine copy {c} col {t}");
                }
            }
        }
        // `reps = 1` is transcript-identical to `sample`, and the second block is independent.
        let a = JlMatrix::sample(&mut Transcript::new(b"jl-unit"), 2, 300);
        let b = JlMatrix::sample_reps(&mut Transcript::new(b"jl-unit"), 2, 300, 2);
        assert_eq!(a.seeds[0], b.seeds[0]);
        assert_ne!(b.seeds[0], b.seeds[1]);
        // Each block is checked separately against `256 b_sq`.
        let mut p = vec![0i128; 2 * JL_ROWS];
        p[0] = 16;
        assert!(jl_blocks_within(&p, 1));
        p[JL_ROWS] = 17;
        assert!(!jl_blocks_within(&p, 1));
        assert!(!jl_blocks_within(&p[..JL_ROWS + 1], 1000));
    }

    #[test]
    fn wide_packing_roundtrip_and_canonical_rejection() {
        let vals = [-1_000_000i64, 0, 1, -1, 1_000_000, 12345];
        let enc = pack_wide(&vals).unwrap();
        assert_eq!(unpack_wide(&enc, vals.len()).as_deref(), Some(&vals[..]));
        // Non-minimal width rejected.
        let mut wider = enc.clone();
        wider[0] += 1;
        assert!(unpack_wide(&wider, vals.len()).is_none());
        // Truncated rejected.
        assert!(unpack_wide(&enc[..enc.len() - 1], vals.len()).is_none());
    }

    #[test]
    fn a_bound_past_u128_admits_no_projection() {
        let huge = vec![i128::MAX; JL_ROWS];
        assert!(!jl_blocks_within(&huge, u128::MAX / 256 + 1));
        assert!(!jl_blocks_within(&[1; JL_ROWS], u128::MAX));
        assert!(jl_blocks_within(&[1; JL_ROWS], 1));
        assert!(!jl_blocks_within(&[2; JL_ROWS], 1));
    }
}
