//! Measure one speculative GDN batch, replaying actual public Bonsai inputs.
//! Uses the public decision API (see rollback.md). Excludes projections.
//! This benchmark uses exact, wrap-free ChunkBuf with decayed error feedback.
//! It handles at most one flush per batch, and only measures the *second* flush.
use bonsai_model::{
    ChunkBufClear as State, ChunkBufConfig, ChunkBufFlushBackup as Backup,
    ChunkBufSpecTrace as Trace,
};
use std::{
    fs,
    mem::{size_of, take},
    path::Path,
    time::Instant,
};
const HD: usize = 128;
const NK: usize = 16;
const NV: usize = 48;
const W: usize = 8;
const S: i128 = 1 << 20;
const ROW: usize = HD * (2 * NK + NV) + 2 * NV;

fn state() -> State {
    State::new(
        NK,
        NV,
        HD,
        ChunkBufConfig {
            chunk_size: W,
            decayed_ef: true,
        },
    )
}
fn load(dir: &Path) -> Vec<Vec<f32>> {
    (0..64)
        .filter(|i| i % 4 != 3)
        .map(|i| {
            let raw = fs::read(dir.join(format!("gdn-{i:02}.bin"))).unwrap();
            assert_eq!(raw.len(), 20 * ROW * 4);
            raw.chunks_exact(4)
                .map(|s| f32::from_le_bytes(s.try_into().unwrap()))
                .collect()
        })
        .collect()
}

fn step(cb: &mut State, trace: Option<(&mut Trace, bool)>, row: &[f32]) -> Vec<f32> {
    let (q, r) = row.split_at(NK * HD);
    let (k, r) = r.split_at(NK * HD);
    let (v, r) = r.split_at(NV * HD);
    let (alpha, beta) = r.split_at(NV);
    match trace {
        Some((t, defer)) => cb.step_speculative_for_decision(t, q, k, v, alpha, beta, defer),
        None => cb.step_layer_f32(q, k, v, alpha, beta),
    }
}

fn replay(cb: &mut State, x: &[f32], n: usize) {
    for row in x.chunks_exact(ROW).take(n) {
        step(cb, None, row);
    }
    assert_eq!(cb.tokens, n);
    assert_eq!(cb.wraps, 0);
}

// Count backing allocations for all vector capacities and outer metadata.
// Excludes allocator overhead. A separate process RSS high-water check includes it.
fn buf<T>(x: &Vec<T>) -> usize {
    x.capacity() * size_of::<T>()
}
fn mat<T>(x: &Vec<Vec<T>>) -> usize {
    buf(x) + x.iter().map(buf).sum::<usize>()
}
fn cube<T>(x: &Vec<Vec<Vec<T>>>) -> usize {
    buf(x) + x.iter().map(mat).sum::<usize>()
}
fn trace_mem(t: &Trace) -> usize {
    buf(&t.base_gamma_base)
        + mat(&t.base_gamma_buf)
        + mat(&t.step_alphas)
        + buf(&t.step_peak_bits)
        + buf(&t.step_wraps)
        + buf(&t.flush_backups)
        + t.flush_backups
            .iter()
            .map(|b| {
                mat(&b.m0)
                    + mat(&b.r_ef)
                    + cube(&b.k_buf)
                    + cube(&b.d_buf)
                    + buf(&b.anchor_gamma_base)
                    + mat(&b.anchor_gamma_buf)
            })
            .sum::<usize>()
}

// Exact floor division by a per-head constant. Drop the i128 division
// on every matrix element. The reciprocal introduces <1/2 additive error
// for |y|<2^63, and (S/2−1−tag*g)/(den*g) lies between −1 and 1/2.
// At most two downward or one upward corrections are needed.
#[inline]
fn restore(y: i128, tag: i128, g: i128, den: i128, d: i128, recip: i128) -> i128 {
    assert!(y.unsigned_abs() < 1 << 63);
    let q = (y * recip) >> 64;
    let rem = S * y + S / 2 - 1 - tag * g - q * d;
    let q = q + i128::from(rem >= d) - i128::from(rem < 0) - i128::from(rem < -d);
    let old = tag + den * q;
    debug_assert_eq!(old, tag + den * (S * y + S / 2 - 1 - tag * g).div_euclid(d));
    old
}
#[test]
fn quotient_control() {
    for g in [
        1i128, 2, 3, 127, 1023, 262143, 524287, 524288, 524289, 1048575, 1048576,
    ] {
        let den = 1i128 << (20 - g.ilog2());
        let d = den * g;
        for tag in [0, 1.min(den - 1), den / 2, den - 1] {
            for y in [
                -(1i128 << 63) + 1,
                -(1 << 47) - 7,
                -1,
                0,
                1,
                7,
                (1 << 47) + 7,
                (1 << 63) - 1,
            ] {
                assert_eq!(
                    restore(y, tag, g, den, d, (S << 64) / d),
                    tag + den * (S * y + S / 2 - 1 - tag * g).div_euclid(d)
                );
            }
        }
    }
}
struct Packed {
    g: Vec<i64>,
    gamma_buf: Vec<Vec<i64>>,
    bits: Vec<u8>,
    zeros: Vec<(Vec<i64>, Vec<i64>)>,
}
impl Packed {
    fn width(g: i64) -> u32 {
        assert!((1..=1 << 20).contains(&g));
        20 - g.ilog2()
    }
    fn capture(t: &State) -> Self {
        assert_eq!(t.k_buf[0].len(), W);
        assert!(t.flushes == 1 && t.wraps == 0 && t.cfg.decayed_ef);
        let total: usize = t
            .gamma_base
            .iter()
            .filter(|g| **g != 0)
            .map(|g| Self::width(*g) as usize * (HD * HD / 8))
            .sum();
        let mut bits = Vec::with_capacity(total);
        let mut zeros = Vec::new();
        for (h, &g) in t.gamma_base.iter().enumerate() {
            if g == 0 {
                zeros.push((t.m0[h].clone(), t.r_ef[h].clone()));
                continue;
            }
            let b = Self::width(g);
            if b == 0 {
                continue;
            }
            let mask = (1u64 << b) - 1;
            let (mut pending, mut left) = (0u64, 0u32);
            for &r in &t.r_ef[h] {
                pending |= (r as u64 & mask) << left;
                left += b;
                while left >= 8 {
                    bits.push(pending as u8);
                    pending >>= 8;
                    left -= 8;
                }
            }
            assert_eq!(left, 0);
        }
        assert_eq!(bits.len(), total);
        Self {
            g: t.gamma_base.clone(),
            gamma_buf: t.gamma_buf.clone(),
            bits,
            zeros,
        }
    }
    fn memory(&self) -> usize {
        buf(&self.g)
            + mat(&self.gamma_buf)
            + buf(&self.bits)
            + buf(&self.zeros)
            + self
                .zeros
                .iter()
                .map(|(m, r)| buf(m) + buf(r))
                .sum::<usize>()
    }
    fn undo(self, cb: &mut State, backup: &mut Backup) {
        assert!(cb.wraps == 0 && cb.flushes == 2 && backup.flushes == 1);
        let mut zeros = self.zeros.into_iter();
        let mut bytes = self.bits.into_iter();
        let mut dt = [0i64; W * HD];
        for (h, &g) in self.g.iter().enumerate() {
            if g == 0 {
                (cb.m0[h], cb.r_ef[h]) = zeros.next().unwrap();
                continue;
            }
            let b = Self::width(g);
            let den = 1i128 << b;
            let g = g as i128;
            let d = &backup.d_buf[h];
            for s in 0..W {
                for j in 0..HD {
                    let val = d[s][j] as i128;
                    let rounded = if s + 1 == W {
                        val
                    } else {
                        (val * self.gamma_buf[s][h] as i128 + S / 2) >> 20
                    };
                    assert!(rounded.unsigned_abs() < 1 << 40);
                    dt[HD * s + j] = rounded as i64;
                }
            }
            let keys = &backup.k_buf[h % NK];
            // Each of the eight products fits 57 bits. Shift in i128 only after summing.
            assert!(keys.iter().flatten().all(|x| x.unsigned_abs() < 1 << 17));
            let divisor = den * g;
            let reciprocal = (S << 64) / divisor;
            let (mut pending, mut left) = (0u64, 0u32);
            for i in 0..HD {
                let mut u = [0i64; HD];
                for s in 0..W {
                    let key = keys[s][i];
                    for j in 0..HD {
                        u[j] += key * dt[HD * s + j];
                    }
                }
                for (j, &v) in u.iter().enumerate() {
                    while left < b {
                        pending |= (bytes.next().unwrap() as u64) << left;
                        left += 8;
                    }
                    let tag = (pending as i128) & (den - 1);
                    pending >>= b;
                    left -= b;
                    let idx = i * HD + j;
                    let z = cb.m0[h][idx] as i128 * S + cb.r_ef[h][idx] as i128;
                    let y = z - ((v as i128) << 6);
                    let old = restore(y, tag, g, den, divisor, reciprocal);
                    let m = (old + S / 2) >> 20;
                    cb.m0[h][idx] = m.try_into().unwrap();
                    cb.r_ef[h][idx] = (old - m * S).try_into().unwrap();
                }
            }
            assert_eq!(left, 0);
        }
        assert!(bytes.next().is_none() && zeros.next().is_none());
        backup.m0 = take(&mut cb.m0);
        backup.r_ef = take(&mut cb.r_ef);
    }
}

#[derive(Copy, Clone, Debug, PartialEq)]
enum Mode {
    Clear,
    Snapshot,
    Inverse,
    Deferred,
}
struct Batch {
    trace: Trace,
    packed: Option<Packed>,
}
impl Batch {
    fn begin(cb: &mut State, x: &[f32], mode: Mode) -> Self {
        let mut trace = cb.begin_speculative();
        let mut packed = None;
        for (i, row) in x.chunks_exact(ROW).enumerate() {
            let boundary = cb.k_buf[0].len() + 1 == W;
            let end = (i + 1) * ROW == x.len();
            let capture = mode == Mode::Inverse && boundary;
            let defer = capture || (mode == Mode::Deferred && end);
            step(cb, Some((&mut trace, defer)), row);
            if !capture {
                continue;
            }
            assert!(cb.wraps == 0);
            // Commit through the public decision path. This trace clone
            // contains only scalar history, never the matrix or updates.
            assert!(trace.flush_backups.is_empty());
            let commit = trace.clone();
            packed = Some(Packed::capture(cb));
            trace.flush_backups.push(Backup {
                flush_step_idx: i,
                chunk_start_step: 0,
                chunk_base_tau: trace.base_tau,
                m0: vec![],
                r_ef: vec![],
                flushes: cb.flushes,
                k_buf: cb.k_buf.clone(),
                d_buf: cb.d_buf.clone(),
                anchor_gamma_base: trace.base_gamma_base.clone(),
                anchor_gamma_buf: trace.base_gamma_buf.clone(),
            });
            cb.try_rollback_speculative(commit, i + 1).unwrap();
            // A partial accept ending at this boundary must restore the
            // post-flush telemetry, not the values before the deferred flush.
            trace.step_peak_bits[i] = cb.peak_bits;
            trace.step_wraps[i] = cb.wraps;
        }
        Self { trace, packed }
    }
    fn finish(mut self, cb: &mut State, n: usize) {
        if let Some(p) = self.packed {
            let bk = &mut self.trace.flush_backups[0];
            if n <= bk.flush_step_idx {
                p.undo(cb, bk);
            }
        }
        cb.try_rollback_speculative(self.trace, n).unwrap();
    }
}

fn cpu_ms() -> f64 {
    fs::read_to_string("/proc/thread-self/schedstat")
        .unwrap()
        .split_whitespace()
        .next()
        .unwrap()
        .parse::<f64>()
        .unwrap()
        / 1e6
}

fn rss(field: &str) -> usize {
    let s = fs::read_to_string("/proc/self/status").unwrap();
    s.lines()
        .find(|line| line.starts_with(field))
        .unwrap()
        .split_whitespace()
        .nth(1)
        .unwrap()
        .parse()
        .unwrap()
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    let mode = match args[2].as_str() {
        "clear" => Mode::Clear,
        "snapshot" => Mode::Snapshot,
        "inverse" => Mode::Inverse,
        "defer" => Mode::Deferred,
        _ => panic!("usage: rollback DIR clear|snapshot|inverse|defer steps accepted"),
    };
    let n: usize = args[3].parse().unwrap();
    let accepted: usize = args[4].parse().unwrap();
    assert!((1..=8).contains(&n) && accepted <= n);
    if mode == Mode::Clear {
        assert_eq!(accepted, n);
    }
    let xs = load(Path::new(&args[1]));
    let mut states: Vec<_> = xs
        .iter()
        .map(|x| {
            let mut cb = state();
            replay(&mut cb, x, 12);
            cb
        })
        .collect();
    let before = rss("VmRSS:");
    let start_cpu = cpu_ms();
    let t = Instant::now();
    let mut batches = Vec::new();
    if mode != Mode::Clear {
        batches.reserve_exact(states.len());
    }
    for (cb, x) in states.iter_mut().zip(&xs) {
        let rows = &x[12 * ROW..(12 + n) * ROW];
        if mode == Mode::Clear {
            for row in rows.chunks_exact(ROW) {
                step(cb, None, row);
            }
        } else {
            batches.push(Batch::begin(cb, rows, mode));
        }
    }
    let step_ms = t.elapsed().as_secs_f64() * 1e3;
    let cpu_step = cpu_ms() - start_cpu;
    let retained = buf(&batches)
        + batches
            .iter()
            .map(|b| trace_mem(&b.trace) + b.packed.as_ref().map_or(0, Packed::memory))
            .sum::<usize>();
    let tags = batches
        .iter()
        .filter_map(|b| b.packed.as_ref())
        .map(|p| p.bits.len())
        .sum::<usize>();
    let fallbacks = batches
        .iter()
        .filter_map(|b| b.packed.as_ref())
        .map(|p| p.zeros.len())
        .sum::<usize>();
    let t = Instant::now();
    let resolve_cpu = cpu_ms();
    for (cb, b) in states.iter_mut().zip(batches) {
        b.finish(cb, accepted);
    }
    let resolve_ms = t.elapsed().as_secs_f64() * 1e3;
    let cpu_undo = cpu_ms() - resolve_cpu;
    let peak = rss("VmHWM:");
    for (cb, x) in states.iter().zip(&xs) {
        let mut reference = state();
        replay(&mut reference, x, 12 + accepted);
        assert!(cb.state_bit_eq(&reference));
    }
    println!("{mode:?} steps={n} accepted={accepted} ms={step_ms:.3} resolve_ms={resolve_ms:.3} total_ms={:.3} cpu_step={cpu_step:.3} cpu_resolve={cpu_undo:.3} retained_B={retained} tags_B={tags} fallback_heads={fallbacks} pre_KiB={before} peak_KiB={peak} matched={}",step_ms+resolve_ms,states.len());
}
