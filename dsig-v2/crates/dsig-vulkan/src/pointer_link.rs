//! `PointerLinkCo` Gruen row-sumcheck & multi-table multilinear folder (`pointer_link_row.comp`)
//! over a challenge field `E` (`GF(2^320)` or `GF(2^192)`, one kernel module each), one pair an invocation: products of two table
//! values through per-invocation LDS window tables (`include/binext_tab.glsl`), folds by the
//! round's challenge through the workgroup's table of it (`include/binext_ctab.glsl`).
//!
//! Keeps all `T = (if en_all_one { 1 } else { 2 }) + 2*d` tables (`v_scaled`, `chunks[0..d]`,
//! `mirrors[0..d]`, optional `en`) resident in ping-pong VRAM buffers across GPU rounds, fusing
//! `FOLD_TABLES` + `EVAL_MIRROR(0..d)` + `EVAL_LOOKUP` into ONE Vulkan submission per round
//! (downloading only `<= 800 B` per round) until handing off the tiny `<= tail_threshold` tail to
//! CPU. Zero-copy uploads of the elements' limbs and automatic staging wipe.

use core::ops::Deref;

use core::marker::PhantomData;

use dsig_binfield::{BinExt, ChallengeField};
use dsig_field::poly::eq_table;

use crate::{Buffer, Device, Error, Step, Wide, copy_bytes_to_exts, exts_as_bytes, to_u32};

/// Default GPU-to-CPU handoff threshold (`512` rows = `256` pairs; minimum `64` so `lo_bits >= 5`).
pub const POINTER_LINK_ROW_CPU_TAIL: usize = 512;

/// Maximum pointer chunk count supported by `pointer_link_row.comp` (`d <= 6` covers `w <= 20`).
pub const MAX_POINTER_LINK_CHUNKS: usize = 6;

/// Exact device-buffer sizes `(t_cur_bytes, total_bucket_bytes)` that
/// [`GpuPointerLinkRowSumcheck::start_with_threshold`] allocates on `info` for `rows` rows, `d`
/// pointer chunks, and `en_all_one`. Returns `None` when the shape is outside kernel limits or
/// any single buffer exceeds `info.max_storage_buffer_range`.
pub fn row_session_bytes<E: ChallengeField>(
    info: &crate::DeviceInfo,
    rows: usize,
    d: usize,
    en_all_one: bool,
) -> Option<(u64, u64)> {
    if d == 0 || d > MAX_POINTER_LINK_CHUNKS || !rows.is_power_of_two() || rows < 64 || u32::try_from(rows).is_err() {
        return None;
    }
    let num_tables = (if en_all_one { 1usize } else { 2 }) + 2 * d;
    let table_bytes = (rows as u64).checked_mul(E::BYTES as u64)?;
    let cur_bytes = (num_tables as u64).checked_mul(table_bytes)?;
    let limit = info.max_storage_buffer_range as u64;
    if cur_bytes > limit {
        return None;
    }
    let next_bytes = cur_bytes / 2;
    let pairs = rows / 2;
    let rem = pairs.trailing_zeros() as usize;
    let lo_bits = (rem / 2).max(5).min(rem);
    let eq_elems = (1u64.checked_shl(lo_bits as u32)?).checked_add(1u64.checked_shl((rem - lo_bits) as u32)?)?;
    let eq_bytes = eq_elems.checked_mul(E::BYTES as u64)?;
    if eq_bytes > limit {
        return None;
    }
    let params_bytes = E::BYTES as u64;
    let acc_bytes = ((d + 2 + 3 * d) as u64).checked_mul(E::BYTES as u64)?;
    let b = |n: u64| crate::buffer_bytes(info, n);
    let total = b(cur_bytes)
        .checked_add(b(next_bytes))?
        .checked_add(b(eq_bytes))?
        .checked_add(b(params_bytes))?
        .checked_add(b(acc_bytes))?;
    Some((cur_bytes, total))
}

const MODE_EVAL_MIRROR: u32 = 0;
const MODE_EVAL_LOOKUP: u32 = 1;
const MODE_FOLD_TABLES: u32 = 2;

const MAX_ATOMIC_GROUPS: usize = 2048;

/// Cumulative telemetry recorded by a [`GpuPointerLinkRowSumcheck`] session.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct PointerLinkRowStats {
    pub gpu_rounds: usize,
    pub gpu_kernel_ms: f64,
}

/// Decoded round evaluation `(e_acc[0..=d+1], m_acc[0..d][0..3])` matching `PointerLinkCo`.
pub type RowRoundEval<E = BinExt> = (Vec<E>, Vec<[E; 3]>);

/// Downloaded CPU tail tables when transitioning off GPU.
pub struct RowTailTables<E = BinExt> {
    pub en: Option<Vec<E>>,
    pub v_scaled: Vec<E>,
    pub chunks: Vec<Vec<E>>,
    pub mirrors: Vec<Vec<E>>,
}

/// VRAM-resident `PointerLinkCo` Gruen row-sumcheck session.
pub struct GpuPointerLinkRowSumcheck<D: Deref<Target = Device>, E: ChallengeField = BinExt> {
    dev: D,
    d: usize,
    en_all_one: bool,
    num_tables: usize,
    cur_len: usize,
    tail_threshold: usize,
    t_cur: Buffer,
    t_next: Buffer,
    eq_buf: Buffer,
    params_buf: Buffer,
    out_acc: Buffer,
    pending_eval: Option<RowRoundEval<E>>,
    stats: PointerLinkRowStats,
    field: PhantomData<E>,
}

#[inline]
fn sg_groups(items: usize, cap: usize) -> Result<u32, Error> {
    let total_sg = items.div_ceil(32);
    let wg = total_sg.div_ceil(2).clamp(1, cap);
    to_u32(wg, "pointer_link workgroups")
}

#[inline]
fn factored_eq_tables<E: ChallengeField>(tau_rest: &[E]) -> (u32, Vec<E>, Vec<E>) {
    let rem = tau_rest.len();
    debug_assert!(rem >= 5, "GPU row round requires pairs >= 32 (rem >= 5)");
    let lo_bits = (rem / 2).max(5).min(rem);
    let eq_lo = eq_table(&tau_rest[..lo_bits]);
    let eq_hi = eq_table(&tau_rest[lo_bits..]);
    (lo_bits as u32, eq_lo, eq_hi)
}

#[inline]
fn decode_round_eval<E: ChallengeField>(bytes: &[u8], d: usize) -> RowRoundEval<E> {
    let elems = copy_bytes_to_exts(bytes);
    let q_slots = d + 2;
    debug_assert_eq!(elems.len(), q_slots + 3 * d);
    let e_acc = elems[..q_slots].to_vec();
    let mut m_acc = Vec::with_capacity(d);
    for i in 0..d {
        let base = q_slots + 3 * i;
        m_acc.push([elems[base], elems[base + 1], elems[base + 2]]);
    }
    (e_acc, m_acc)
}

impl<D: Deref<Target = Device>, E: ChallengeField> GpuPointerLinkRowSumcheck<D, E> {
    /// Upload `(v_scaled, chunks, mirrors, en)` zero-copy to VRAM AND compute round 0's
    /// `(e_acc, m_acc)` in ONE Vulkan submission.
    #[allow(clippy::too_many_arguments)]
    pub fn start_with_threshold(
        dev: D,
        v_scaled: &[E],
        chunks: &[Vec<E>],
        mirrors: &[Vec<E>],
        en: Option<&[E]>,
        tau_rest_round0: &[E],
        tail_threshold: usize,
    ) -> Result<Self, Error> {
        if !dev.info().has_subgroup_size_control_32 {
            return Err(Error::Unsupported(
                "VK_EXT_subgroup_size_control (compute subgroup size 32) not supported on this GPU",
            ));
        }
        let d = chunks.len();
        if d == 0 || d > MAX_POINTER_LINK_CHUNKS || mirrors.len() != d {
            return Err(Error::Unsupported("pointer_link_row supports chunk count d in 1..=6"));
        }
        let len = v_scaled.len();
        let threshold = tail_threshold.max(64);
        if !len.is_power_of_two() || len <= threshold {
            return Err(Error::Shape(format!(
                "pointer_link_row requires power-of-two len > {threshold}, got {len}"
            )));
        }
        if chunks.iter().any(|c| c.len() != len)
            || mirrors.iter().any(|m| m.len() != len)
            || en.is_some_and(|e| e.len() != len)
        {
            return Err(Error::Shape("pointer_link_row table length mismatch".into()));
        }
        let pairs = len / 2;
        if tau_rest_round0.len() != pairs.trailing_zeros() as usize {
            return Err(Error::Shape("tau_rest_round0 length mismatch".into()));
        }

        let en_all_one = en.is_none();
        let num_tables = (if en_all_one { 1 } else { 2 }) + 2 * d;
        let table_bytes = (len * E::BYTES) as u64;
        let cur_bytes = (num_tables as u64) * table_bytes;
        let next_bytes = cur_bytes / 2;
        let acc_slots = d + 2 + 3 * d;
        let acc_bytes = (acc_slots * E::BYTES) as u64;

        let (lo_bits, eq_lo, eq_hi) = factored_eq_tables(tau_rest_round0);
        let eq_lo_bytes = (eq_lo.len() * E::BYTES) as u64;
        let eq_hi_bytes = (eq_hi.len() * E::BYTES) as u64;

        let t_cur = dev.buffer(cur_bytes)?;
        let t_next = dev.buffer(next_bytes)?;
        let eq_buf = dev.buffer(eq_lo_bytes + eq_hi_bytes)?;
        let params_buf = dev.buffer(E::BYTES as u64)?;
        let out_acc = dev.buffer(acc_bytes)?;

        let groups = sg_groups(pairs, MAX_ATOMIC_GROUPS)?;
        let flags = u32::from(en_all_one) | 2u32; // round 0 always needs u1
        let d32 = d as u32;
        let pairs32 = to_u32(pairs, "pairs")?;
        let stride32 = to_u32(len, "in_stride")?;
        let nt32 = num_tables as u32;

        let mut steps = Vec::with_capacity(num_tables + d + 8);
        // Zero-copy direct upload of every table at its contiguous slice offset.
        steps.push(Step::UploadAt(&t_cur, 0, exts_as_bytes(v_scaled)));
        for (i, ch) in chunks.iter().enumerate() {
            steps.push(Step::UploadAt(&t_cur, ((1 + i) as u64) * table_bytes, exts_as_bytes(ch)));
        }
        for (i, mi) in mirrors.iter().enumerate() {
            steps.push(Step::UploadAt(
                &t_cur,
                ((1 + d + i) as u64) * table_bytes,
                exts_as_bytes(mi),
            ));
        }
        if let Some(en_slice) = en {
            steps.push(Step::UploadAt(
                &t_cur,
                ((1 + 2 * d) as u64) * table_bytes,
                exts_as_bytes(en_slice),
            ));
        }
        steps.push(Step::UploadAt(&eq_buf, 0, exts_as_bytes(&eq_lo)));
        steps.push(Step::UploadAt(&eq_buf, eq_lo_bytes, exts_as_bytes(&eq_hi)));
        steps.push(Step::Zero(&out_acc, acc_bytes));
        steps.push(Step::TimerStart);
        for i in 0..d {
            steps.push(Step::Dispatch8(
                Wide::PointerLinkRow.at::<E>(),
                vec![&t_cur, &t_next, &eq_buf, &params_buf, &out_acc],
                [MODE_EVAL_MIRROR, pairs32, d32, flags, lo_bits, stride32, i as u32, nt32],
                groups,
            ));
        }
        steps.push(Step::Dispatch8(
            Wide::PointerLinkRow.at::<E>(),
            vec![&t_cur, &t_next, &eq_buf, &params_buf, &out_acc],
            [MODE_EVAL_LOOKUP, pairs32, d32, flags, lo_bits, stride32, 0, nt32],
            groups,
        ));
        steps.push(Step::TimerStop);
        steps.push(Step::Download(&out_acc, 0, acc_bytes));

        let eval0 = dev.run_with(&steps, |slices| decode_round_eval(slices[0], d))?;
        let stats = PointerLinkRowStats {
            gpu_rounds: 1,
            gpu_kernel_ms: dev.last_kernel_ms().unwrap_or(0.0),
        };
        drop(steps);

        Ok(Self {
            dev,
            d,
            en_all_one,
            num_tables,
            cur_len: len,
            tail_threshold: threshold,
            t_cur,
            t_next,
            eq_buf,
            params_buf,
            out_acc,
            pending_eval: Some(eval0),
            stats,
            field: PhantomData,
        })
    }

    #[inline]
    pub fn cur_len(&self) -> usize {
        self.cur_len
    }

    #[inline]
    pub fn stats(&self) -> PointerLinkRowStats {
        self.stats
    }

    /// Take the precomputed `(e_acc, m_acc)` for the current GPU round.
    pub fn take_round_eval(&mut self) -> RowRoundEval<E> {
        self.pending_eval.take().expect("GPU round eval available")
    }

    /// Bind the current round variable to `r`:
    /// * If `cur_len / 2 > tail_threshold`, folds all tables in VRAM AND computes the next round's
    ///   `(e_acc, m_acc)` for `next_tau_rest` in ONE single Vulkan submission, returning `Ok(None)`.
    /// * If `cur_len / 2 <= tail_threshold`, folds all tables once on GPU and downloads the tiny
    ///   tail into [`RowTailTables`], returning `Ok(Some(tail))`.
    pub fn bind_and_advance(
        &mut self,
        r: E,
        next_tau_rest: &[E],
        next_need_u1: bool,
    ) -> Result<Option<RowTailTables<E>>, Error> {
        let next_len = self.cur_len / 2;
        let fold_pairs = next_len;
        let fold_groups = sg_groups(self.num_tables * fold_pairs, 65535)?;
        let r_arr = [r];
        let d32 = self.d as u32;
        let nt32 = self.num_tables as u32;

        if next_len > self.tail_threshold {
            let next_pairs = next_len / 2;
            let (lo_bits, eq_lo, eq_hi) = factored_eq_tables(next_tau_rest);
            let eq_lo_bytes = (eq_lo.len() * E::BYTES) as u64;
            let eval_groups = sg_groups(next_pairs, MAX_ATOMIC_GROUPS)?;
            let flags = u32::from(self.en_all_one) | (u32::from(next_need_u1) << 1);
            let acc_bytes = ((self.d + 2 + 3 * self.d) * E::BYTES) as u64;

            let mut steps = Vec::with_capacity(self.d + 9);
            steps.push(Step::Upload(&self.params_buf, exts_as_bytes(&r_arr)));
            steps.push(Step::UploadAt(&self.eq_buf, 0, exts_as_bytes(&eq_lo)));
            steps.push(Step::UploadAt(&self.eq_buf, eq_lo_bytes, exts_as_bytes(&eq_hi)));
            steps.push(Step::Zero(&self.out_acc, acc_bytes));
            steps.push(Step::TimerStart);
            // 1. Fold `t_cur` (len `cur_len`) -> `t_next` (len `next_len`).
            steps.push(Step::Dispatch8(
                Wide::PointerLinkRow.at::<E>(),
                vec![&self.t_cur, &self.t_next, &self.eq_buf, &self.params_buf, &self.out_acc],
                [
                    MODE_FOLD_TABLES,
                    to_u32(fold_pairs, "fold_pairs")?,
                    d32,
                    u32::from(self.en_all_one),
                    0,
                    to_u32(self.cur_len, "cur_len")?,
                    0,
                    nt32,
                ],
                fold_groups,
            ));
            // 2. Evaluate next round directly on `t_next` (as input binding 0)!
            let np32 = to_u32(next_pairs, "next_pairs")?;
            let nl32 = to_u32(next_len, "next_len")?;
            for i in 0..self.d {
                steps.push(Step::Dispatch8(
                    Wide::PointerLinkRow.at::<E>(),
                    vec![&self.t_next, &self.t_cur, &self.eq_buf, &self.params_buf, &self.out_acc],
                    [MODE_EVAL_MIRROR, np32, d32, flags, lo_bits, nl32, i as u32, nt32],
                    eval_groups,
                ));
            }
            steps.push(Step::Dispatch8(
                Wide::PointerLinkRow.at::<E>(),
                vec![&self.t_next, &self.t_cur, &self.eq_buf, &self.params_buf, &self.out_acc],
                [MODE_EVAL_LOOKUP, np32, d32, flags, lo_bits, nl32, 0, nt32],
                eval_groups,
            ));
            steps.push(Step::TimerStop);
            steps.push(Step::Download(&self.out_acc, 0, acc_bytes));

            let next_eval = self.dev.run_with(&steps, |slices| decode_round_eval(slices[0], self.d))?;
            self.stats.gpu_rounds += 1;
            self.stats.gpu_kernel_ms += self.dev.last_kernel_ms().unwrap_or(0.0);
            core::mem::swap(&mut self.t_cur, &mut self.t_next);
            self.cur_len = next_len;
            self.pending_eval = Some(next_eval);
            Ok(None)
        } else {
            let tail_bytes = (self.num_tables * next_len * E::BYTES) as u64;
            let steps = [
                Step::Upload(&self.params_buf, exts_as_bytes(&r_arr)),
                Step::TimerStart,
                Step::Dispatch8(
                    Wide::PointerLinkRow.at::<E>(),
                    vec![&self.t_cur, &self.t_next, &self.eq_buf, &self.params_buf, &self.out_acc],
                    [
                        MODE_FOLD_TABLES,
                        to_u32(fold_pairs, "fold_pairs")?,
                        d32,
                        u32::from(self.en_all_one),
                        0,
                        to_u32(self.cur_len, "cur_len")?,
                        0,
                        nt32,
                    ],
                    fold_groups,
                ),
                Step::TimerStop,
                Step::Download(&self.t_next, 0, tail_bytes),
            ];
            let all = self.dev.run_with(&steps, |slices| copy_bytes_to_exts(slices[0]))?;
            self.stats.gpu_kernel_ms += self.dev.last_kernel_ms().unwrap_or(0.0);
            self.cur_len = next_len;

            let v_scaled = all[0..next_len].to_vec();
            let mut chunks = Vec::with_capacity(self.d);
            for i in 0..self.d {
                let s = (1 + i) * next_len;
                chunks.push(all[s..s + next_len].to_vec());
            }
            let mut mirrors = Vec::with_capacity(self.d);
            for i in 0..self.d {
                let s = (1 + self.d + i) * next_len;
                mirrors.push(all[s..s + next_len].to_vec());
            }
            let en = if self.en_all_one {
                None
            } else {
                let s = (1 + 2 * self.d) * next_len;
                Some(all[s..s + next_len].to_vec())
            };
            Ok(Some(RowTailTables { en, v_scaled, chunks, mirrors }))
        }
    }
}
