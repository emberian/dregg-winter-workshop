//! Johnson–Lindenstrauss exact-`l_2` projection (`JlMatrix`), integer norm bounds, error types,
//! and canonical wide signed bit-packing shared by [`crate::outer_lab`], [`crate::fold_ring71`],
//! [`crate::prover`], and [`crate::verifier`].

use dsig_field::fp::Fp;
use dsig_field::keccak::{DOMAIN_RNG, State, keccak_p12_batch};
use dsig_field::par;
use dsig_field::transcript::Transcript;

/// Rows of every JL projection.
pub const JL_ROWS: usize = 256;
/// Independent batches binding a projection to its witness. Each batch is one `F_p` equation
/// `<beta_t, Pi u - p> = 0` with `beta_t` drawn after `p`; a projection that is not `Pi u (mod p)`
/// passes all of them with probability `p^-JL_COPIES < 2^-182`.
pub const JL_COPIES: usize = 3;
/// Widest signed field of a projection or an `l_2`-checked final coefficient on the wire.
pub const WIDE_MAX_BITS: u32 = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TailError {
    Shape,
    LinearLane,
    AjtaiCommitment,
    /// The shipped final check: some `|z| > FINAL_MAX_ABS`.
    NormBound,
    /// `||z_final||_2^2` above the plan's bound.
    FinalL2Bound,
    /// `||p||_2^2 > 256 B^2` for a JL projection.
    JlProjectionBound,
    /// `Tr(v) != sum_j beta_j p_j`: the sent trace element does not match the projection.
    JlTraceMismatch,
}

/// The honest prover exceeded a bound of the plan: a completeness failure, reported rather than
/// sent as a proof that would be rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProveError {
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

/// Signed field width a witness is packed at: `bitlen(max |z|) + 1` (at least `2`).
pub const fn final_width(max_abs: u64) -> u32 {
    let len = 64 - max_abs.leading_zeros();
    (if len == 0 { 1 } else { len }) + 1
}

/// Wide signed packing (up to 64-bit two's complement fields), prefixed with its minimal bit width.
pub(crate) fn pack_wide(z: &[i64]) -> Option<Vec<u8>> {
    let max_abs = z.iter().map(|v| v.unsigned_abs()).max().unwrap_or(0);
    let width = final_width(max_abs);
    if width > WIDE_MAX_BITS {
        return None;
    }
    let mask = (1u128 << width) - 1;
    let mut out = vec![width as u8];
    let (mut acc, mut n) = (0u128, 0u32);
    for &v in z {
        acc |= ((v as i128 as u128) & mask) << n;
        n += width;
        while n >= 8 {
            out.push(acc as u8);
            acc >>= 8;
            n -= 8;
        }
    }
    if n > 0 {
        out.push(acc as u8);
    }
    Some(out)
}

/// Inverse of [`pack_wide`]: `None` on a wrong length, a nonzero pad bit, a width outside
/// `2..=WIDE_MAX_BITS`, or a width other than the minimal one for the decoded values.
pub(crate) fn unpack_wide(bytes: &[u8], count: usize) -> Option<Vec<i64>> {
    let (&width, body) = bytes.split_first()?;
    let width = width as u32;
    if !(2..=WIDE_MAX_BITS).contains(&width) || body.len() != count.checked_mul(width as usize)?.div_ceil(8) {
        return None;
    }
    let mask = (1u128 << width) - 1;
    let shift = 128 - width;
    let mut out = Vec::with_capacity(count);
    let mut src = body.iter();
    let (mut acc, mut n) = (0u128, 0u32);
    for _ in 0..count {
        while n < width {
            acc |= (*src.next()? as u128) << n;
            n += 8;
        }
        out.push((((acc & mask) << shift) as i128 >> shift) as i64);
        acc >>= width;
        n -= width;
    }
    if acc != 0 || src.next().is_some() {
        return None;
    }
    let max_abs = out.iter().map(|v| v.unsigned_abs()).max().unwrap_or(0);
    (final_width(max_abs) == width).then_some(out)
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

/// `Pi` in `{-1, 0, 1}^(JL_ROWS x coeffs)`, entries `+1` and `-1` with probability `1/4` each,
/// streamed on the fly in `136`-coefficient x `4`-row TurboSHAKE256 tiles using multi-way SIMD
/// [`keccak_p12_batch`].
pub struct JlMatrix {
    coeffs: usize,
    seed: [u64; 4],
}

impl JlMatrix {
    pub fn sample(tr: &mut Transcript, rnd: usize, coeffs: usize) -> Self {
        tr.absorb(b"lab/jl", &round_label(rnd, 0));
        let seed = [tr.next_u64(), tr.next_u64(), tr.next_u64(), tr.next_u64()];
        Self { coeffs, seed }
    }

    /// `Pi[row][t]`.
    pub fn entry(&self, row: usize, t: usize) -> i64 {
        let blk = t / JL_BLOCK_COEFFS;
        let k = t % JL_BLOCK_COEFFS;
        let quad = row / 4;
        let sub = row % 4;
        let mut st = [jl_quad_state(&self.seed, blk, quad)];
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
                        core::array::from_fn(|r| jl_quad_state(&self.seed, blk, q0 + r));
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
        assert!(betas.iter().all(|b| b.len() == JL_ROWS));
        let nb = betas.len();
        let n_blocks = self.coeffs.div_ceil(JL_BLOCK_COEFFS);
        if n_blocks == 0 {
            return vec![Vec::new(); nb];
        }
        let grain = (n_blocks / (par::threads() * 8)).max(1);
        if nb == JL_COPIES {
            #[cfg(target_arch = "x86_64")]
            let use_avx2 = std::arch::is_x86_feature_detected!("avx2");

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
                        core::array::from_fn(|r| jl_quad_state(&self.seed, blk, q0 + r));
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
                    core::array::from_fn(|r| jl_quad_state(&self.seed, blk, q0 + r));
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

    #[test]
    fn jl_matrix_project_and_combine_match_entry_definition() {
        let mut tr = Transcript::new(b"jl-unit");
        let pi = JlMatrix::sample(&mut tr, 2, 300);
        let mut rng = SplitMix64::new(42);
        let s: Vec<i64> = (0..300).map(|_| (rng.next_u64() % 201) as i64 - 100).collect();
        let proj = pi.project(&s);
        for row in 0..JL_ROWS {
            let direct: i128 = (0..300).map(|t| pi.entry(row, t) as i128 * s[t] as i128).sum();
            assert_eq!(proj[row], direct, "project row {row}");
        }
        let betas: Vec<Vec<Fp>> = (0..JL_COPIES).map(|_| (0..JL_ROWS).map(|_| rng.fp()).collect()).collect();
        let combined = pi.combine_all(&betas);
        for c in 0..JL_COPIES {
            for t in [0usize, 13, 135, 136, 299] {
                let direct = (0..JL_ROWS).fold(Fp::ZERO, |acc, r| {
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
}
