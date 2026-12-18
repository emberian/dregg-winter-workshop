//! The exact rank of a matrix over `GF(2^64)` on the GPU (`gf64_panel_elim.comp`): fraction-free
//! Gaussian elimination, one dispatch a pivot column. Each dispatch eliminates its column from
//! every row that is not yet a pivot row (`M[i] <- M[p][c] M[i] + M[i][c] M[p]`, an invertible row
//! operation, so no inverse is computed) and finds the next column's pivot row on the updated
//! values; the rank is the number of columns that found one. Only the pivot rows (`4 n` bytes) come
//! back.

use dsig_binfield::GF2_64;

use crate::{Device, Error, Kernel, Step, gf64s_as_bytes, to_u32, u32s_as_bytes};

const NONE: u32 = u32::MAX;
/// Dispatches a submission (the engine's descriptor pool holds 1,024 sets).
const DISPATCHES_PER_SUBMISSION: usize = 1000;
/// Tiles of a dispatch: 8 rows x 32 columns.
const TILE_ROWS: usize = 8;
const TILE_COLS: usize = 32;
const MAX_GROUPS: usize = 320;

impl Device {
    /// The exact `GF(2^64)` rank of the first `n` columns of a flat row-major `rows x cols` matrix
    /// `data` (`data.len() == rows * cols`), and the GPU kernel milliseconds.
    pub fn gf64_forward_rank(&self, data: &[GF2_64], rows: usize, cols: usize, n: usize) -> Result<(usize, f64), Error> {
        if n > cols || data.len() != rows.saturating_mul(cols) {
            return Err(Error::Shape(format!("invalid GF(2^64) matrix shape: len={} rows={rows} cols={cols} n={n}", data.len())));
        }
        if rows == 0 || n == 0 {
            return Ok((0, 0.0));
        }
        let (rows32, cols32, n32) = (to_u32(rows, "rows")?, to_u32(cols, "cols")?, to_u32(n, "columns")?);
        let mat = self.buffer((data.len() * 8) as u64)?;
        let piv = self.buffer((n * 4) as u64)?;
        let used = self.buffer((rows * 4) as u64)?;
        let none = vec![NONE; n];
        let groups = |next: usize| -> Result<u32, Error> {
            let tiles = rows.div_ceil(TILE_ROWS) * (n - next).div_ceil(TILE_COLS);
            to_u32(tiles.clamp(1, MAX_GROUPS), "rank groups")
        };
        // Dispatch `c` (`None` first: column 0's pivot only) leaves column `c + 1`'s pivot row.
        let columns: Vec<Option<usize>> = core::iter::once(None).chain((0..n - 1).map(Some)).collect();
        let mut kernel_ms = 0.0;
        let mut pivots = Vec::new();
        let last = columns.len().div_ceil(DISPATCHES_PER_SUBMISSION) - 1;
        for (k, part) in columns.chunks(DISPATCHES_PER_SUBMISSION).enumerate() {
            let mut steps = Vec::with_capacity(part.len() + 6);
            if k == 0 {
                steps.push(Step::Upload(&mat, gf64s_as_bytes(data)));
                steps.push(Step::Upload(&piv, u32s_as_bytes(&none)));
                steps.push(Step::Zero(&used, (rows * 4) as u64));
            }
            steps.push(Step::TimerStart);
            for &c in part {
                let (cw, next) = match c {
                    None => (NONE, 0),
                    Some(c) => (to_u32(c, "column")?, c + 1),
                };
                steps.push(Step::Dispatch8(Kernel::Gf64PanelElim, vec![&mat, &piv, &used], [cw, rows32, cols32, n32, 0, 0, 0, 0], groups(next)?));
            }
            steps.push(Step::TimerStop);
            if k == last {
                steps.push(Step::Download(&piv, 0, (n * 4) as u64));
            }
            pivots = self.run_with(&steps, |slices| slices.first().map(|b| b.to_vec()).unwrap_or_default())?;
            kernel_ms += self.last_kernel_ms().unwrap_or(0.0);
        }
        let rank = pivots.chunks_exact(4).filter(|w| u32::from_le_bytes((*w).try_into().expect("four bytes")) != NONE).count();
        Ok((rank, kernel_ms))
    }
}
