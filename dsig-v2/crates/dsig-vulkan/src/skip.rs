//! The skip zerocheck of `dsig_slab::skip` (ArxCo's `A & B = C` on rows of 128 bits) on the GPU,
//! from one upload of a region's packed rows.
//!
//! [`GpuSkip::products`] is `SkipDomain::products` without its constant factor: for the 128 points
//! `Lambda_i`, `sum_g eq_hi[g] M_g[i]` over the blocks of 256 rows, `M_g[i]` the block's
//! `sum_b theta^i X^j Y^k (A[b] B[b] + C[b])(Lambda_i)` (`b = i + 8 j + 64 k`), in
//! `skip_products.comp` by table lookups and XORs only. [`GpuSkip::into_zerocheck`] then expands the
//! same rows at the skip challenge's bit weights into a [`GpuZerocheck`] whose rounds are the row
//! rounds of the sum-check.
//!
//! The rows come from the host ([`GpuSkip::start`]) or, for an ARX program's operand rows
//! (`dsig_slab::arx`), from its sub-slot segments: [`GpuSkip::from_program`] uploads the segments
//! and evaluates the program on the device (`arx_operands.comp`), so the rows themselves never
//! cross the bus.

use core::ops::Deref;

use dsig_binfield::{BIN_EXT_BYTES, BinExt};

use crate::zerocheck::GpuZerocheck;
use crate::{Buffer, Device, Error, Kernel, Step, binexts_as_bytes, copy_bytes_to_binexts, to_u32, u32s_as_bytes, words_as_bytes};

/// Rows of a block of the products kernel: `2^8`, the pinned row coordinates.
pub const SKIP_BLOCK_ROWS: usize = 256;
/// Points of the coset `Lambda`.
pub const SKIP_POINTS: usize = 128;
const MAX_GROUPS: usize = 320;
/// Register slots `arx_operands.comp` holds in shared memory for each invocation.
pub const ARX_OPERAND_SLOTS: usize = 120;

/// The skip domain's tables, as `dsig_slab::skip::SkipDomain` builds them: `lde_lo[v]`, `lde_hi[v]`
/// the 128 values on `Lambda` of a row whose low byte is `v` and `v << 4` (the rest zero), and
/// `iota[v]` the byte `v` of the AES field in `GF(2^64)`.
pub struct SkipTables {
    pub lde_lo: [[u8; SKIP_POINTS]; 16],
    pub lde_hi: [[u8; SKIP_POINTS]; 16],
    pub iota: [u64; 256],
}

impl SkipTables {
    fn as_u32s(&self) -> Vec<u32> {
        let mut out = Vec::with_capacity(1024 + 512);
        for line in self.lde_lo.iter().chain(&self.lde_hi) {
            out.extend(line.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().expect("four bytes"))));
        }
        for &w in &self.iota {
            out.push(w as u32);
            out.push((w >> 32) as u32);
        }
        out
    }
}

/// One region's rows on the device.
pub struct GpuSkip<D: Deref<Target = Device>> {
    dev: D,
    /// The `A` rows then the `B` rows, two words a row.
    words: Buffer,
    tables: Buffer,
    rows: usize,
    kernel_ms: f64,
}

impl<D: Deref<Target = Device>> GpuSkip<D> {
    /// Upload `rows` rows `a`, `b` of two words each (`rows` a power of two, at least one block).
    pub fn start(dev: D, a: &[u64], b: &[u64], tables: &SkipTables) -> Result<Self, Error> {
        let rows = a.len() / 2;
        if a.len() != 2 * rows || b.len() != a.len() || !rows.is_power_of_two() || rows < SKIP_BLOCK_ROWS {
            return Err(Error::Shape(format!("GpuSkip takes 2^v >= 256 rows of two words, got {} and {} words", a.len(), b.len())));
        }
        let words = dev.buffer(2 * a.len() as u64 * 8)?;
        let table_words = tables.as_u32s();
        let tables = dev.buffer(4 * table_words.len() as u64)?;
        dev.run_with(
            &[
                Step::UploadAt(&words, 0, words_as_bytes(a)),
                Step::UploadAt(&words, a.len() as u64 * 8, words_as_bytes(b)),
                Step::Upload(&tables, u32s_as_bytes(&table_words)),
            ],
            |_| (),
        )?;
        Ok(Self { dev, words, tables, rows, kernel_ms: 0.0 })
    }

    /// The operand rows of an ARX program on the device: `program` (`dsig_slab::arx`'s
    /// `Rows::device_program`, for `kp` constraint words a group and at most [`ARX_OPERAND_SLOTS`]
    /// register slots) evaluated on the `groups` groups of the sub-slot segments `seg_a`, `seg_b`;
    /// `kp groups / 2` rows of two words (a power of two, at least one block).
    pub fn from_program(dev: D, program: &[u32], seg_a: &[u64], seg_b: &[u64], groups: usize, kp: usize, tables: &SkipTables) -> Result<Self, Error> {
        let words_a = kp * groups;
        let rows = words_a / 2;
        if words_a % 2 != 0 || !rows.is_power_of_two() || rows < SKIP_BLOCK_ROWS || program.len() < 16 || program[5] as usize != kp || program[4] as usize > ARX_OPERAND_SLOTS {
            return Err(Error::Shape(format!("an ARX operand table of {kp} words for {groups} groups is not 2^v >= 256 rows of two words, or its program has too many slots")));
        }
        let words = dev.buffer(2 * words_a as u64 * 8)?;
        let segs = dev.buffer(((seg_a.len() + seg_b.len()).max(1) * 8) as u64)?;
        let prog = dev.buffer(4 * program.len() as u64)?;
        let table_words = tables.as_u32s();
        let tables = dev.buffer(4 * table_words.len() as u64)?;
        let mut steps = vec![
            Step::Upload(&prog, u32s_as_bytes(program)),
            Step::UploadAt(&segs, 0, words_as_bytes(seg_a)),
            Step::Upload(&tables, u32s_as_bytes(&table_words)),
            Step::Zero(&words, 2 * words_a as u64 * 8),
            Step::TimerStart,
            Step::Dispatch(
                Kernel::ArxOperands,
                vec![&prog, &segs, &words],
                [to_u32(groups, "groups")?, to_u32(seg_a.len(), "sub-slot A words")?, to_u32(words_a, "operand words")?, 0],
                to_u32(groups.div_ceil(32), "groups")?,
            ),
            Step::TimerStop,
        ];
        if !seg_b.is_empty() {
            steps.insert(2, Step::UploadAt(&segs, seg_a.len() as u64 * 8, words_as_bytes(seg_b)));
        }
        dev.run_with(&steps, |_| ())?;
        drop(steps);
        let kernel_ms = dev.last_kernel_ms().unwrap_or(0.0);
        Ok(Self { dev, words, tables, rows, kernel_ms })
    }

    pub fn rows(&self) -> usize {
        self.rows
    }

    /// GPU kernel milliseconds so far.
    pub fn kernel_ms(&self) -> f64 {
        self.kernel_ms
    }

    /// `sum_g eq_hi[g] M_g[i]` for the 128 points (`eq_hi` one weight a block of 256 rows).
    pub fn products(&mut self, eq_hi: &[BinExt]) -> Result<[BinExt; SKIP_POINTS], Error> {
        let blocks = self.rows / SKIP_BLOCK_ROWS;
        if eq_hi.len() != blocks {
            return Err(Error::Shape(format!("{} block weights for {blocks} blocks", eq_hi.len())));
        }
        let eq = self.dev.buffer((blocks * BIN_EXT_BYTES) as u64)?;
        let out_bytes = (SKIP_POINTS * BIN_EXT_BYTES) as u64;
        let out = self.dev.buffer(out_bytes)?;
        let push = [to_u32(blocks, "blocks")?, to_u32(4 * self.rows, "b offset")?, 0, 0];
        let groups = blocks.min(MAX_GROUPS) as u32;
        let steps = [
            Step::Upload(&eq, binexts_as_bytes(eq_hi)),
            Step::Zero(&out, out_bytes),
            Step::TimerStart,
            Step::Dispatch(Kernel::SkipProducts, vec![&self.words, &self.tables, &eq, &out], push, groups),
            Step::TimerStop,
            Step::Download(&out, 0, out_bytes),
        ];
        let sums = self.dev.run_with(&steps, |slices| copy_bytes_to_binexts(slices[0]))?;
        self.kernel_ms += self.dev.last_kernel_ms().unwrap_or(0.0);
        Ok(sums.try_into().expect("128 sums"))
    }

    /// The row rounds' tables `A`, `B`, `C = A & B` at the bit weights `bitw`, on the device;
    /// the rows' upload is released.
    pub fn into_zerocheck(self, bitw: &[BinExt; 128]) -> Result<GpuZerocheck<D>, Error> {
        GpuZerocheck::start_rows(self.dev, &self.words, self.rows, bitw)
    }
}
