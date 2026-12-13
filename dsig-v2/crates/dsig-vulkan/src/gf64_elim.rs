//! Vulkan 1.2 SPIR-V right-looking blocked (`B = 32`) forward Gaussian elimination over `GF(2^64)`
//! (`gf64_panel_elim.comp`) using 32-invocation subgroup-bitsliced carryless row-XOR panel updates.
//!
//! Computes the exact rank of the first `n` columns of a flat row-major `rows x cols` matrix over
//! `GF(2^64)` in a single Vulkan command buffer submission (zero matrix readback; returns only the
//! 4-byte rank; host staging is zeroized automatically on completion).

use dsig_binfield::GF2_64;

use crate::{Device, Error, Kernel, Step, gf64s_as_bytes, to_u32};

const PANEL_BLOCK: usize = 8;
const MODE_PANEL_FACTOR: u32 = 0;
const MODE_TRAILING_UPDATE: u32 = 1;
const MAX_PANELS_PER_SUBMISSION: usize = 480;

impl Device {
    /// Compute the exact `GF(2^64)` rank of the first `n` columns of a flat row-major `rows x cols`
    /// matrix `data` (`data.len() == rows * cols`) on the GPU in one Vulkan submission.
    ///
    /// Returns `(rank, gpu_kernel_ms)`. Zero silent CPU fallback.
    pub fn gf64_forward_rank(
        &self,
        data: &[GF2_64],
        rows: usize,
        cols: usize,
        n: usize,
    ) -> Result<(usize, f64), Error> {
        if n > cols || data.len() != rows.saturating_mul(cols) {
            return Err(Error::Shape(format!(
                "invalid GF(2^64) matrix shape: len={} rows={rows} cols={cols} n={n}",
                data.len()
            )));
        }
        if rows == 0 || n == 0 {
            return Ok((0, 0.0));
        }

        let panels = n.div_ceil(PANEL_BLOCK);
        if panels > MAX_PANELS_PER_SUBMISSION {
            return Err(Error::Unsupported(
                "GF(2^64) matrix column count exceeds single-submission panel limit",
            ));
        }

        let rows32 = to_u32(rows, "rows")?;
        let cols32 = to_u32(cols, "cols")?;
        let max_wg = (self.info().max_work_group_count_x as usize).min(65535).max(1);

        let mat_bytes = (data.len() * 8) as u64;
        let mat_buf = self.buffer(mat_bytes)?;
        let state_buf = self.buffer(40 * 4)?;

        let mut steps = Vec::with_capacity(panels * 2 + 5);
        steps.push(Step::Upload(&mat_buf, gf64s_as_bytes(data)));
        steps.push(Step::Zero(&state_buf, 40 * 4));
        steps.push(Step::TimerStart);

        for p in 0..panels {
            let c0 = p * PANEL_BLOCK;
            let c_end = (c0 + PANEL_BLOCK).min(n);
            let c0_u32 = c0 as u32;
            let c_end_u32 = c_end as u32;

            steps.push(Step::Dispatch8(
                Kernel::Gf64PanelElim,
                vec![&mat_buf, &state_buf, &mat_buf],
                [MODE_PANEL_FACTOR, rows32, cols32, c0_u32, c_end_u32, 0, 0, 0],
                1,
            ));

            if c_end < cols {
                let row_tiles = rows.div_ceil(32);
                let col_blks = (cols - c_end).div_ceil(32);
                let groups = to_u32(row_tiles.saturating_mul(col_blks).clamp(1, max_wg), "panel groups")?;
                steps.push(Step::Dispatch8(
                    Kernel::Gf64PanelElim,
                    vec![&mat_buf, &state_buf, &mat_buf],
                    [MODE_TRAILING_UPDATE, rows32, cols32, c0_u32, c_end_u32, 0, 0, 0],
                    groups,
                ));
            }
        }

        steps.push(Step::TimerStop);
        steps.push(Step::Download(&state_buf, 0, 4));

        let rank = self.run_with(&steps, |slices| {
            u32::from_le_bytes(slices[0][0..4].try_into().unwrap()) as usize
        })?;
        let kernel_ms = self.last_kernel_ms().unwrap_or(0.0);
        Ok((rank, kernel_ms))
    }
}
