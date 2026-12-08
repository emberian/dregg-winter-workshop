//! `VK_KHR_cooperative_matrix` (`16x16x16` `INT8 -> INT32`) LSB-parity (`acc & 1`) binary matrix
//! multiplication over `GF(2)` and batched `ZK-Ligero(GF2^64)` encoding + Frigo–shelat trace
//! bit-packing contraction.
//!
//! Over `GF(2)`, matrix multiplication `C = A * B mod 2` for `{0, 1}` `int8_t` operands is exact
//! via `(coopMatMulAdd_int32(A_i8, B_i8)) & 1` without overflow for any inner dimension
//! `K < 2^31`. Both operands and outputs remain bit-packed in `uint32` VRAM (`8x` lower HBM
//! bandwidth) and unpack to `{0, 1}` `int8` inside LDS before `coopMatLoad`.
//!
//! Provides:
//! * [`Device::gf2_matmul_wmma`]: general bit-packed `C = A * B mod 2` on hardware WMMA;
//! * [`Device::frigo_shelat_bit_contraction_wmma`]: Frigo–shelat (`ePrint 2026/2770`)
//!   `64 x M` times `M x 320` `GF(2)` contraction, bit-identical to `dsig_binfield::zk_bitpcs::lanes`;
//! * [`Device::ligero_encode_rows_wmma`]: batched `ZK-Ligero(GF2^64)` Lin–Chung–Han Additive-NTT
//!   encoding across all rows simultaneously in one submission via `16x16x16` WMMA `M(tw)` steps,
//!   bit-identical to `dsig_binfield::zk_ligero::encode_ligero_rows_cpu`.
//!
//! Zero silent fallbacks: returns [`Error::Unsupported`] if `!self.info().has_coopmat_int8`.

use dsig_binfield::zk_ligero::lch_stage_twiddles;
use dsig_binfield::{BinExt, GF2_64};
use dsig_field::par;

use crate::{Device, Error, Kernel, Step, copy_bytes_to_u32s, copy_bytes_to_words, to_u32, u32s_as_bytes, words_as_bytes};

const MODE_GF2_GEMM: u32 = 0;
const MODE_LIGERO_LCH_STAGE: u32 = 1;

#[inline(always)]
fn check_coopmat(dev: &Device) -> Result<(), Error> {
    if !dev.info().has_coopmat_int8 {
        return Err(Error::Unsupported(
            "VK_KHR_cooperative_matrix 16x16x16 int8->int32 not supported on this GPU",
        ));
    }
    Ok(())
}

#[inline(always)]
fn bit_reverse(x: usize, bits: usize) -> usize {
    if bits == 0 {
        0
    } else {
        x.reverse_bits() >> (usize::BITS as usize - bits)
    }
}

/// Constant-time 64x64 bit-matrix transpose (Hacker's Delight SWAR).
#[inline]
fn transpose_64x64(mat: &mut [u64; 64]) {
    let mut j = 32usize;
    let mut m = 0x0000_0000_FFFF_FFFFu64;
    while j != 0 {
        let mut k = 0usize;
        while k < 64 {
            let t = ((mat[k] >> j) ^ mat[k + j]) & m;
            mat[k] ^= t << j;
            mat[k + j] ^= t;
            k = (k + j + 1) & !j;
        }
        j >>= 1;
        m ^= m << j;
    }
}

impl Device {
    /// Exact bit-packed `GF(2)` matrix multiplication `C = A * B mod 2` via `VK_KHR_cooperative_matrix`
    /// `16x16x16` `INT8 -> INT32` LSB-parity (`acc & 1`).
    ///
    /// * `a_packed`: row-major `[m_rows][k_bits / 32]` packed `u32` bits.
    /// * `b_packed`: row-major `[k_bits][n_bits / 32]` packed `u32` bits.
    /// * Returns row-major `[m_rows][n_bits / 32]` packed `u32` bits.
    /// * Requires `m_rows % 32 == 0`, `k_bits % 64 == 0`, `n_bits % 64 == 0`, and `0 < k_bits < 2^30`.
    pub fn gf2_matmul_wmma(
        &self,
        m_rows: usize,
        k_bits: usize,
        n_bits: usize,
        a_packed: &[u32],
        b_packed: &[u32],
    ) -> Result<Vec<u32>, Error> {
        check_coopmat(self)?;
        if m_rows == 0
            || !m_rows.is_multiple_of(32)
            || k_bits == 0
            || !k_bits.is_multiple_of(64)
            || k_bits >= (1usize << 30)
            || n_bits == 0
            || !n_bits.is_multiple_of(64)
        {
            return Err(Error::Shape(format!(
                "gf2_matmul_wmma requires M ({m_rows}) % 32 == 0, 0 < K ({k_bits}) < 2^30 & % 64 == 0, N ({n_bits}) % 64 == 0"
            )));
        }
        let k_words = k_bits / 32;
        let n_words = n_bits / 32;
        let a_expect = m_rows
            .checked_mul(k_words)
            .ok_or_else(|| Error::Shape("A matrix size overflow".into()))?;
        let b_expect = k_bits
            .checked_mul(n_words)
            .ok_or_else(|| Error::Shape("B matrix size overflow".into()))?;
        let c_words = m_rows
            .checked_mul(n_words)
            .ok_or_else(|| Error::Shape("C matrix size overflow".into()))?;
        if a_packed.len() != a_expect || b_packed.len() != b_expect {
            return Err(Error::Shape(format!(
                "packed sizes ({}, {}) != expected ({a_expect}, {b_expect})",
                a_packed.len(),
                b_packed.len()
            )));
        }
        let a_bytes = (a_expect as u64) * 4;
        let b_bytes = (b_expect as u64) * 4;
        let c_bytes = (c_words as u64) * 4;
        let buf_a = self.buffer(a_bytes)?;
        let buf_b = self.buffer(b_bytes)?;
        let buf_c = self.buffer(c_bytes)?;
        let groups = to_u32((m_rows / 32) * (n_bits / 64), "gf2_matmul workgroups")?;
        let push = [
            to_u32(m_rows, "M")?,
            to_u32(k_bits, "K")?,
            to_u32(n_bits, "N")?,
            MODE_GF2_GEMM,
        ];
        let steps = [
            Step::Upload(&buf_a, u32s_as_bytes(a_packed)),
            Step::Upload(&buf_b, u32s_as_bytes(b_packed)),
            Step::TimerStart,
            Step::Dispatch(Kernel::LigeroGf2Wmma, vec![&buf_a, &buf_b, &buf_c], push, groups),
            Step::TimerStop,
            Step::Download(&buf_c, 0, c_bytes),
        ];
        self.run_with(&steps, |slices| copy_bytes_to_u32s(slices[0]))
    }

    /// Frigo–shelat (`ePrint 2026/2770`) trace bit-packing contraction via `16x16x16` WMMA
    /// LSB-parity `GF(2)` GEMM (`64 x M_pad` times `M_pad x 320 mod 2`):
    /// computes `out[v] = XOR_{i < words.len()} bit_v(words[i]) * weights[i]` for `v in 0..64`,
    /// bit-identical to `dsig_binfield::zk_bitpcs::lanes` when `weights = eq_table(z_hi)`.
    pub fn frigo_shelat_bit_contraction_wmma(
        &self,
        words: &[u64],
        weights: &[BinExt],
    ) -> Result<[BinExt; 64], Error> {
        check_coopmat(self)?;
        if words.len() != weights.len() {
            return Err(Error::Shape(format!(
                "frigo_shelat_bit_contraction_wmma length mismatch: {} vs {}",
                words.len(),
                weights.len()
            )));
        }
        if words.is_empty() {
            return Ok([BinExt::ZERO; 64]);
        }
        let m_pad = words.len().next_multiple_of(64);
        let k_u64 = m_pad / 64;
        let k_u32 = m_pad / 32;
        // Pack A: 64 rows x m_pad bits, where row v holds bit v of each word `words[i]`.
        let mut a_packed = vec![0u32; 64 * k_u32];
        for blk in 0..k_u64 {
            let mut tile = [0u64; 64];
            let base = blk * 64;
            let take = 64.min(words.len() - base);
            tile[..take].copy_from_slice(&words[base..base + take]);
            transpose_64x64(&mut tile);
            for (v, &row_bits) in tile.iter().enumerate() {
                let dst = v * k_u32 + 2 * blk;
                a_packed[dst] = row_bits as u32;
                a_packed[dst + 1] = (row_bits >> 32) as u32;
            }
        }
        // Pack B: m_pad rows x 320 bits (10 u32s per row = direct little-endian limbs of BinExt).
        let mut b_packed = vec![0u32; m_pad * 10];
        for (i, w) in weights.iter().enumerate() {
            let base = 10 * i;
            for c in 0..5 {
                let v = w.0[c].0;
                b_packed[base + 2 * c] = v as u32;
                b_packed[base + 2 * c + 1] = (v >> 32) as u32;
            }
        }
        let c_packed = self.gf2_matmul_wmma(64, m_pad, 320, &a_packed, &b_packed)?;
        Ok(core::array::from_fn(|v| {
            let base = 10 * v;
            BinExt(core::array::from_fn(|c| {
                let lo = c_packed[base + 2 * c] as u64;
                let hi = c_packed[base + 2 * c + 1] as u64;
                GF2_64(lo | (hi << 32))
            }))
        }))
    }

    /// Encode a batch of `ZK-Ligero(GF2^64)` rows (`row_cols = 2^m` `GF2_64` coefficients each)
    /// onto `U^(0)` of size `2^d` in a single GPU submission using `VK_KHR_cooperative_matrix`
    /// `16x16x16` `INT8 -> INT32` LSB-parity (`acc & 1`) butterflies (`ligero_gf2_wmma.comp`, Mode 1).
    ///
    /// Bit-identical to `dsig_binfield::zk_ligero::encode_ligero_rows_cpu`.
    pub fn ligero_encode_rows_wmma(&self, rows: &[&[GF2_64]], d: usize) -> Result<Vec<Vec<GF2_64>>, Error> {
        check_coopmat(self)?;
        if rows.is_empty() {
            return Ok(Vec::new());
        }
        let total_rows = rows.len();
        let row_cols = rows[0].len();
        if row_cols == 0 || !row_cols.is_power_of_two() || rows.iter().any(|r| r.len() != row_cols) {
            return Err(Error::Shape(format!(
                "ligero_encode_rows_wmma requires equal power-of-two row lengths, got {row_cols}"
            )));
        }
        let m = row_cols.trailing_zeros() as usize;
        if d < m || d >= 24 {
            return Err(Error::Shape(format!("invalid LCH domain exponent d={d} for m={m}")));
        }
        let code_cols = 1usize << d;
        if m == 0 {
            return Ok(rows.iter().map(|r| vec![r[0]; code_cols]).collect());
        }
        let r_pad = total_rows.next_multiple_of(32);
        let repeat = 1usize << (d - m);

        // Initial column-major layout [code_cols][r_pad]: every `repeat` consecutive columns start
        // identical to `coeffs[bit_reverse(k >> (d - m), m)]`.
        let mut init_col_major = vec![0u64; code_cols * r_pad];
        let group_words = repeat * r_pad;
        par::for_each_aligned_chunk_mut(&mut init_col_major, group_words, 1, |off, chunk| {
            let first_group = off / group_words;
            for (g, group) in chunk.chunks_exact_mut(group_words).enumerate() {
                let src_col = bit_reverse(first_group + g, m);
                let (first, rest) = group.split_at_mut(r_pad);
                for (r, row) in rows.iter().enumerate() {
                    first[r] = row[src_col].0;
                }
                for rep in rest.chunks_exact_mut(r_pad) {
                    rep.copy_from_slice(first);
                }
            }
        });

        let stage_twiddles = lch_stage_twiddles(d, m);
        let tw_raw: Vec<Vec<u64>> = stage_twiddles
            .iter()
            .map(|stage| stage.iter().map(|t| t.0).collect())
            .collect();
        let mut tw_bufs = Vec::with_capacity(m);
        for raw in &tw_raw {
            tw_bufs.push(self.buffer((raw.len() as u64) * 8)?);
        }

        let mat_bytes = (code_cols as u64) * (r_pad as u64) * 8;
        let buf_a = self.buffer(mat_bytes)?;
        let buf_b = self.buffer(mat_bytes)?;

        let r_pad_u32 = to_u32(r_pad, "r_pad")?;
        let mut steps: Vec<Step<'_>> = Vec::with_capacity(m * 2 + 4);
        steps.push(Step::Upload(&buf_a, words_as_bytes(&init_col_major)));
        for s in 0..m {
            steps.push(Step::Upload(&tw_bufs[s], words_as_bytes(&tw_raw[s])));
        }
        steps.push(Step::TimerStart);
        let mut cur_is_a = true;
        for s in (0..m).rev() {
            let half_bits = d - s - 1;
            let half_len = 1usize << half_bits;
            let num_blocks = 1usize << s;
            // Amortize M(tw[j]) construction + B-tile WMMA pinning across multiple blocks while
            // keeping >= 512 workgroups active whenever enough pairs exist.
            let target_chunks = 512usize.div_ceil(half_len).max(1);
            let blocks_per_wg = num_blocks.div_ceil(target_chunks).clamp(1, 65535);
            let b_chunks = num_blocks.div_ceil(blocks_per_wg);
            let groups = to_u32(half_len * b_chunks, "ligero lch workgroups")?;
            let p1 = (half_bits as u32) | ((blocks_per_wg as u32) << 16);
            let push = [r_pad_u32, p1, to_u32(num_blocks, "num_blocks")?, MODE_LIGERO_LCH_STAGE];
            let (src, dst) = if cur_is_a { (&buf_a, &buf_b) } else { (&buf_b, &buf_a) };
            steps.push(Step::Dispatch(
                Kernel::LigeroGf2Wmma,
                vec![src, &tw_bufs[s], dst],
                push,
                groups,
            ));
            cur_is_a = !cur_is_a;
        }
        steps.push(Step::TimerStop);
        let final_buf = if cur_is_a { &buf_a } else { &buf_b };
        steps.push(Step::Download(final_buf, 0, mat_bytes));

        let col_major_out = self.run_with(&steps, |slices| copy_bytes_to_words(slices[0]))?;
        // Transpose column-major `[code_cols][r_pad]` back into `Vec<Vec<GF2_64>>` `[total_rows][code_cols]`.
        let out: Vec<Vec<GF2_64>> = par::map_range(total_rows, 1, |r| {
            let mut row = Vec::with_capacity(code_cols);
            for col in 0..code_cols {
                row.push(GF2_64(col_major_out[col * r_pad + r]));
            }
            row
        });
        Ok(out)
    }
}
