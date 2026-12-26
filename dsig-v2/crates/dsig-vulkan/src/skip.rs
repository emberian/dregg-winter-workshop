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
//! (`dsig_slab::arx`), from its sub-slot segments: [`GpuSkip::from_program`] takes the segments
//! (from the prover's resident table on the device, or uploaded) and evaluates the program on the
//! device (`arx_operands.comp`), so the rows themselves never cross the bus.

use core::ops::Deref;

use dsig_binfield::{BIN_EXT_BYTES, BinExt, ChallengeField};

use crate::wiring::BlockWords;
use crate::zerocheck::GpuZerocheck;
use crate::{Buffer, Device, Error, Kernel, Step, Wide, binexts_as_bytes, copy_bytes_to_binexts, copy_bytes_to_exts, exts_as_bytes, to_u32, u32s_as_bytes, words_as_bytes};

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
    /// `kp groups / 2` rows of two words (a power of two, at least one block). A program word of
    /// an op or term kind the kernel does not run is [`Error::Shape`].
    pub fn from_program(dev: D, program: &[u32], seg_a: BlockWords<'_>, seg_b: BlockWords<'_>, groups: usize, kp: usize, tables: &SkipTables) -> Result<Self, Error> {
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
        let unnamed = dev.buffer(4)?;
        let mut steps = vec![
            Step::Upload(&prog, u32s_as_bytes(program)),
            seg_a.write_to(&segs, 0),
            Step::Upload(&tables, u32s_as_bytes(&table_words)),
            Step::Zero(&words, 2 * words_a as u64 * 8),
            Step::Zero(&unnamed, 4),
            Step::TimerStart,
            Step::Dispatch(
                Kernel::ArxOperands,
                vec![&prog, &segs, &words, &unnamed],
                [to_u32(groups, "groups")?, to_u32(seg_a.len(), "sub-slot A words")?, to_u32(words_a, "operand words")?, 0],
                to_u32(groups.div_ceil(32), "groups")?,
            ),
            Step::TimerStop,
            Step::Download(&unnamed, 0, 4),
        ];
        if !seg_b.is_empty() {
            steps.insert(2, seg_b.write_to(&segs, seg_a.len() as u64 * 8));
        }
        let unnamed = dev.run_with(&steps, |slices| crate::copy_bytes_to_u32s(slices[0])[0])?;
        drop(steps);
        if unnamed != 0 {
            return Err(Error::Shape("an ARX operand program holds an op or term of a kind arx_operands.comp does not run".into()));
        }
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

/// ArxCo's sub-slots folded at the row point (`dsig_slab::arx::ArxCo::fold_instances`) on the
/// device, `slab_fold_slots.comp`: `out[p]` the sum of the weights `eq[i]` of the blocks `i <
/// eq.len()` whose bit `p` is set, block `i` the `64 slot_words` bits from word `i slot_words` of
/// `words`; with the job's device milliseconds. No product is formed: a weight times a bit is the
/// weight or nothing, summed by split tables in shared memory.
pub fn fold_slots<E: ChallengeField>(dev: &Device, words: BlockWords<'_>, slot_words: usize, eq: &[E]) -> Result<(Vec<E>, f64), Error> {
    let n = eq.len();
    if slot_words == 0 || n == 0 || words.len() < n * slot_words {
        return Err(Error::Shape(format!("{n} blocks of {slot_words} words folded from {} words", words.len())));
    }
    let positions = 64 * slot_words;
    let out_bytes = (positions * E::BYTES) as u64;
    let out = dev.buffer(out_bytes)?;
    let eq_buf = dev.buffer((n * E::BYTES) as u64)?;
    let own = match words {
        BlockWords::Host(w) => Some(dev.buffer((w.len() * 8) as u64)?),
        BlockWords::Device(..) => None,
    };
    let (src, at): (&Buffer, usize) = match (&own, words) {
        (Some(b), _) => (b, 0),
        (None, BlockWords::Device(b, at, _)) => (b, at),
        (None, BlockWords::Host(_)) => unreachable!("host words have their buffer"),
    };
    to_u32(at + n * slot_words, "segment end")?;
    // About 4,096 workgroups: four position words each, by ranges of whole 64-block chunks.
    let qs = slot_words.div_ceil(4);
    let chunks = n.div_ceil(64);
    let ranges = 4096usize.div_ceil(qs).clamp(1, chunks);
    let per = 64 * chunks.div_ceil(ranges);
    let groups = qs * n.div_ceil(per);
    let mut steps = vec![Step::Upload(&eq_buf, exts_as_bytes(eq)), Step::Zero(&out, out_bytes)];
    if let (Some(b), BlockWords::Host(w)) = (&own, words) {
        steps.push(Step::Upload(b, words_as_bytes(w)));
    }
    steps.extend([
        Step::TimerStart,
        Step::Dispatch(
            Wide::SlabFoldSlots.at::<E>(),
            vec![src, &eq_buf, &out],
            [to_u32(n, "blocks")?, to_u32(slot_words, "slot words")?, to_u32(at, "segment start")?, to_u32(per, "blocks a workgroup")?],
            to_u32(groups, "workgroups")?,
        ),
        Step::TimerStop,
        Step::Download(&out, 0, out_bytes),
    ]);
    let sums = dev.run_with(&steps, |slices| copy_bytes_to_exts(slices[0]))?;
    drop(steps);
    Ok((sums, dev.last_kernel_ms().unwrap_or(0.0)))
}

/// One part of an ARX program's instances for [`arx_run`]: its groups (instances a row word side
/// by side), the first words of its sub-slot segments in the table, and its first instance.
#[derive(Clone, Copy, Debug)]
pub struct ArxRunPart {
    pub groups: usize,
    pub seg_a_at: usize,
    pub seg_b_at: usize,
    pub first: usize,
}

/// An ARX program's honest slots written into the slab table `table` on the device
/// (`arx_run.comp`, `dsig_slab::arx::lanes::Rows::run` bit for bit): `program` the words of
/// `Rows::device_run_program`, each instance's input values `codes_in` (`inputs` a instance: `2 word
/// + half` of `witness`, `u32::MAX` for zero) and output port values `codes_out` (`outputs` a
/// instance), part by part. Returns a bit an instance, set where one of its first `live`
/// instances' outputs differ from its port values, or where an instance reaches an op or a term
/// of a kind the kernel does not run, and the device milliseconds.
#[allow(clippy::too_many_arguments)]
pub fn arx_run(
    dev: &Device,
    program: &[u32],
    witness: &Buffer,
    codes_in: &[u32],
    codes_out: &[u32],
    table: &Buffer,
    parts: &[ArxRunPart],
    instances: usize,
    live: usize,
) -> Result<(Vec<u32>, f64), Error> {
    let (inputs, outputs) = (*program.get(1).unwrap_or(&0) as usize, *program.get(5).unwrap_or(&0) as usize);
    if program.len() < 20 || program[4] as usize > ARX_OPERAND_SLOTS || !matches!(program[0], 32 | 64)
        || instances.checked_mul(inputs) != Some(codes_in.len()) || instances.checked_mul(outputs) != Some(codes_out.len()) || live > instances
    {
        return Err(Error::Shape(format!("an ARX run of {instances} instances: {} input and {} output codes", codes_in.len(), codes_out.len())));
    }
    let prog = dev.buffer((program.len() * 4) as u64)?;
    let cin = dev.buffer((codes_in.len().max(1) * 4) as u64)?;
    let cout = dev.buffer((codes_out.len().max(1) * 4) as u64)?;
    let fail_words = instances.div_ceil(32).max(1);
    let fail = dev.buffer((fail_words * 4) as u64)?;
    let mut steps = vec![
        Step::Upload(&prog, u32s_as_bytes(program)),
        Step::Upload(&cin, u32s_as_bytes(codes_in)),
        Step::Upload(&cout, u32s_as_bytes(codes_out)),
        Step::Zero(&fail, (fail_words * 4) as u64),
        Step::TimerStart,
    ];
    for p in parts {
        steps.push(Step::Dispatch8(
            Kernel::ArxRun,
            vec![&prog, witness, &cin, &cout, table, &fail],
            [
                to_u32(p.groups, "groups")?,
                to_u32(p.seg_a_at, "sub-slot A")?,
                to_u32(p.seg_b_at, "sub-slot B")?,
                to_u32(p.first, "first instance")?,
                to_u32(live, "live instances")?,
                0,
                0,
                0,
            ],
            to_u32(p.groups.div_ceil(32), "workgroups")?,
        ));
    }
    steps.push(Step::TimerStop);
    steps.push(Step::Download(&fail, 0, (fail_words * 4) as u64));
    let bits = dev.run_with(&steps, |slices| crate::copy_bytes_to_u32s(slices[0]))?;
    drop(steps);
    Ok((bits, dev.last_kernel_ms().unwrap_or(0.0)))
}

/// Device bytes of a skip region of `rows` rows on a device of `info`: held until its row rounds
/// start (its `A` and `B` rows and the lookup tables, [`GpuSkip`]), and beside them while it is made
/// from an ARX program of `program_words` words over sub-slot segments of `segment_words` words
/// ([`GpuSkip::from_program`]) or while its products run ([`GpuSkip::products`]).
pub fn region_bytes(info: &crate::DeviceInfo, rows: usize, program_words: usize, segment_words: usize) -> (u64, u64) {
    let b = |n: u64| crate::buffer_bytes(info, n);
    // [`SkipTables::as_u32s`]: the two LDE tables' bytes and the round constants' words.
    let tables = (2 * 16 * SKIP_POINTS + 256 * 8) as u64;
    let held = b(4 * rows as u64 * 8) + b(tables);
    let made = b(segment_words.max(1) as u64 * 8) + b(4 * program_words as u64);
    let products = b((rows / SKIP_BLOCK_ROWS) as u64 * BIN_EXT_BYTES as u64) + b(SKIP_POINTS as u64 * BIN_EXT_BYTES as u64);
    (held, made.max(products))
}
