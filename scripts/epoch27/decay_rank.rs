//! Exact ChunkBuf collision and reverse replay of real public teacher fixtures.
//! Build and interpretation in docs/notes/decay-rank.md.
use bonsai_model::{ChunkBufClear as State, ChunkBufConfig};
use std::{fs, mem::size_of, path::Path, time::Instant};

const W: usize = 8;
const S: i128 = 1 << 20;
const N: usize = 128;
const NK: usize = 16;
const NV: usize = 48;
const ROW: usize = (2 * NK + NV) * N + 2 * NV;
fn cfg() -> ChunkBufConfig {
    ChunkBufConfig {
        chunk_size: W,
        decayed_ef: true,
    }
}

// Reachable states with different old rows orthogonal to every new key.
fn prefix(sign: f32) -> State {
    let mut s = State::new(1, 1, 2, cfg());
    let e2 = [0., 1.];
    for i in 0..W {
        let v = if i + 1 == W { sign } else { 0. };
        s.step_layer_f32(&e2, &e2, &[v, 0.], &[0.5], &[0.5]);
    }
    s
}
fn collision() {
    let e1 = [1., 0.];
    for a in [0.125, 0.] {
        let mut x = prefix(1.);
        let mut y = prefix(-1.);
        assert_eq!(&x.m0[0][..2], &y.m0[0][..2]); // all saved k^T M
        assert_eq!(x.m0[0][2], 1 << 23);
        assert_eq!(y.m0[0][2], -(1 << 23));
        let mut tx = x.begin_speculative();
        let mut ty = y.begin_speculative();
        let mut gates = Vec::new();
        for t in 0..W {
            let v = [0.25, (t as f32 + 1.) / 8.];
            let ox =
                x.step_speculative_for_decision(&mut tx, &e1, &e1, &v, &[a], &[0.5], t + 1 == W);
            let oy =
                y.step_speculative_for_decision(&mut ty, &e1, &e1, &v, &[a], &[0.5], t + 1 == W);
            assert_eq!(ox, oy);
            assert_eq!(x.d_buf, y.d_buf);
            assert_eq!(x.k_buf, y.k_buf);
            gates.push(x.gamma_base[0]);
        }
        assert_eq!(gates[W - 1], 0);
        assert_ne!(x.m0, y.m0);
        x.try_rollback_speculative(tx, W).unwrap();
        y.try_rollback_speculative(ty, W).unwrap();
        assert_eq!(x.wraps, 0);
        assert!(x.state_bit_eq(&y));
        println!("PASS alpha={a} gamma={gates:?} reachable distinct old states, same projections, writes, outputs and final state");
    }
    // With unit k=e2, the direction carrying old memory is only halved
    // by beta=1/2 on top of alpha=1/2. With beta=1 it is erased.
    for (beta, expected) in [(0.5, 0.125), (1., 0.)] {
        let mut x = prefix(1.);
        let o = x.step_layer_f32(&[0., 1.], &[0., 1.], &[0., 0.], &[0.5], &[beta]);
        assert_eq!(o[0], expected);
    }
    println!("PASS exact dyadic attenuation vs projection");
}

struct Frame {
    k: Vec<i32>, // [key head, token, row]
    d: Vec<i32>, // [value head, token, column], after suffix decay
    g: Vec<u32>,
    tags: Vec<u8>,
    // Offsets (in bytes) of each head's bitstream.
    offsets: Vec<usize>,
    prior_peak: u32,
}
fn round(x: i128) -> i128 {
    (x + S / 2) >> 20
}
fn bits(g: u32) -> u32 {
    20 - g.ilog2()
}

#[derive(Default)]
struct Stats {
    layers: usize,
    frames: usize,
    heads: usize,
    zeros: usize,
    raw_zeros: usize,
    alpha_zeros: usize,
    first_zeros: usize,
    first_alpha_zeros: usize,
    first_raw_zeros: usize,
    sparse_factors: usize,
    rank_m: usize,
    rank_z: usize,
    factors: usize,
    tags: usize,
    index: usize,
    checkpoints: usize,
    fallback_steps: usize,
    capture: f64,
    packing: f64,
    snapshot: f64,
    forward: f64,
    inverse: f64,
    replay: f64,
    periodic: f64,
    fallback_ms: f64,
    direct_ms: f64,
}
fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1000.
}

// Lower bound on rank over the rationals from a 16x16 minor mod p.
fn minor_rank(s: &State, h: usize, with_residual: bool) -> usize {
    const P: i64 = 1_000_000_007;
    let mut a = [[0i64; 16]; 16];
    for i in 0..16 {
        for j in 0..16 {
            let at = i * N + j;
            let m = s.m0[h][at] as i128;
            let z = if with_residual {
                m * S + s.r_ef[h][at] as i128
            } else {
                m
            };
            a[i][j] = z.rem_euclid(P as i128) as i64;
        }
    }
    let mut r = 0;
    for j in 0..16 {
        if let Some(p) = (r..16).find(|&i| a[i][j] != 0) {
            a.swap(p, r);
            for i in r + 1..16 {
                let f = a[i][j];
                for c in j..16 {
                    a[i][c] = (a[r][j] * a[i][c] - f * a[r][c]).rem_euclid(P);
                }
            }
            r += 1;
        }
    }
    r
}
impl Frame {
    fn capture(s: &State, prior_peak: u32, rows: &[f32], st: &mut Stats) -> Self {
        assert_eq!(s.k_buf[0].len(), W);
        assert_eq!(s.wraps, 0);
        let t = Instant::now();
        let k: Vec<i32> = s
            .k_buf
            .iter()
            .flatten()
            .flatten()
            .map(|&v| {
                assert!(v.unsigned_abs() <= 65536);
                v as i32
            })
            .collect();
        let mut d = Vec::with_capacity(NV * W * N);
        for h in 0..NV {
            for t in 0..W {
                for &v in &s.d_buf[h][t] {
                    let value = if t + 1 == W {
                        v as i128
                    } else {
                        round(v as i128 * s.gamma_buf[t][h] as i128)
                    };
                    d.push(i32::try_from(value).unwrap());
                }
            }
        }
        let g: Vec<_> = s
            .gamma_base
            .iter()
            .map(|&v| {
                assert!((0..=1 << 20).contains(&v));
                v as u32
            })
            .collect();
        st.capture += ms(t);
        st.factors += 4 * (k.capacity() + d.capacity() + g.capacity());
        st.frames += 1;
        let t = Instant::now();
        let mut offsets = Vec::new();
        let mut tags = Vec::new();
        if s.flushes != 0 {
            st.heads += NV;
            let len = g
                .iter()
                .filter(|&&v| v > 0)
                .map(|&v| bits(v) as usize * N * N / 8)
                .sum();
            tags.reserve_exact(len);
            offsets.reserve_exact(NV);
            for (h, &v) in g.iter().enumerate() {
                offsets.push(tags.len());
                if v == 0 {
                    continue;
                }
                let b = bits(v);
                if b == 0 {
                    continue;
                }
                let mask = (1u64 << b) - 1;
                let (mut acc, mut pending) = (0u64, 0u32);
                for &r in &s.r_ef[h] {
                    acc |= ((r as u64) & mask) << pending;
                    pending += b;
                    while pending >= 8 {
                        tags.push(acc as u8);
                        acc >>= 8;
                        pending -= 8;
                    }
                }
                assert_eq!(pending, 0);
            }
            assert_eq!(tags.len(), len);
        }
        st.packing += ms(t);
        st.tags += tags.capacity();
        st.index += offsets.capacity() * size_of::<usize>();
        if s.flushes > 0 {
            for (h, &v) in g.iter().enumerate() {
                if v != 0 {
                    continue;
                }
                st.zeros += 1;
                let a = rows.chunks_exact(ROW).map(|row| row[ROW - 2 * NV + h]);
                st.raw_zeros += usize::from(a.clone().any(|x| x == 0.));
                st.alpha_zeros +=
                    usize::from(a.clone().any(|x| (x as f64 * S as f64).round() == 0.));
                if s.flushes == 1 {
                    st.first_zeros += 1;
                    st.first_raw_zeros += usize::from(a.clone().any(|x| x == 0.));
                    st.first_alpha_zeros +=
                        usize::from(a.clone().any(|x| (x as f64 * S as f64).round() == 0.));
                    // A single prior flush from zero needs only its K and decayed D.
                    st.sparse_factors += W * N * 4;
                    if !(0..h).any(|j| j % NK == h % NK && g[j] == 0) {
                        st.sparse_factors += W * N * 4;
                    }
                    st.rank_m += usize::from(minor_rank(s, h, false) > 1);
                    st.rank_z += usize::from(minor_rank(s, h, true) > 1);
                }
            }
        }
        Self {
            k,
            d,
            g,
            tags,
            offsets,
            prior_peak,
        }
    }
    fn apply(&self, s: &mut State, h: usize, undo: bool) {
        let g = self.g[h] as i128;
        let b = if undo { bits(self.g[h]) } else { 0 };
        let den = 1i128 << b;
        let divisor = den * g;
        let recip = if undo { (S << 64) / divisor } else { 0 };
        let mut at = if undo { self.offsets[h] } else { 0 };
        let mut acc = 0u64;
        let mut pending = 0u32;
        let k = &self.k[(h % NK) * N * W..];
        let d = &self.d[h * N * W..];
        let m = &mut s.m0[h];
        let r = &mut s.r_ef[h];
        for i in 0..N {
            let mut update = [0i64; N];
            // Eight products of Q16 unit keys and checked i32 writes fit i64.
            for t in 0..W {
                let a = k[t * N + i] as i64;
                for j in 0..N {
                    update[j] += a * d[t * N + j] as i64;
                }
            }
            for (j, &u) in update.iter().enumerate() {
                let p = i * N + j;
                let z = m[p] as i128 * S + r[p] as i128;
                let delta = (u as i128) << 6;
                let next = if undo {
                    while pending < b {
                        acc |= (self.tags[at] as u64) << pending;
                        at += 1;
                        pending += 8;
                    }
                    let tag = (acc as i128) & (den - 1);
                    acc >>= b;
                    pending -= b;
                    let y = z - delta;
                    // Exact floor quotient with per-head reciprocal, as in rollback.rs.
                    assert!(y.unsigned_abs() < 1 << 63);
                    let q = (y * recip) >> 64;
                    let rem = S * y + S / 2 - 1 - tag * g - q * divisor;
                    let q = q + i128::from(rem >= divisor)
                        - i128::from(rem < 0)
                        - i128::from(rem < -divisor);
                    tag + den * q
                } else {
                    round(z * g) + delta
                };
                let mm = round(next);
                m[p] = mm.try_into().unwrap();
                r[p] = (next - mm * S) as i64;
            }
        }
        assert_eq!(pending, 0);
    }
}
fn replay_head(s: &mut State, h: usize, frames: &[Frame], checkpoint: Option<&State>) -> usize {
    let start = frames.iter().rposition(|f| f.g[h] == 0);
    if let (None, Some(cp)) = (start, checkpoint) {
        s.m0[h].copy_from_slice(&cp.m0[h]);
        s.r_ef[h].copy_from_slice(&cp.r_ef[h]);
    } else {
        s.m0[h].fill(0);
        s.r_ef[h].fill(0);
    }
    let factors = &frames[start.unwrap_or(0)..];
    for f in factors {
        f.apply(s, h, false);
    }
    factors.len()
}
fn measure(file: &Path, chunks: usize, st: &mut Stats) {
    let raw = fs::read(file).unwrap();
    assert!(raw.len() >= chunks * W * ROW * 4);
    let input: Vec<_> = raw
        .chunks_exact(4)
        .map(|v| f32::from_le_bytes(v.try_into().unwrap()))
        .collect();
    let mut s = State::new(NK, NV, N, cfg());
    let mut refs = vec![s.clone()];
    let mut frames = Vec::with_capacity(chunks);
    for rows in input.chunks_exact(W * ROW).take(chunks) {
        let t = Instant::now();
        let mut trace = s.begin_speculative();
        for (i, row) in rows.chunks_exact(ROW).enumerate() {
            let (q, x) = row.split_at(NK * N);
            let (k, x) = x.split_at(NK * N);
            let (v, x) = x.split_at(NV * N);
            let (a, b) = x.split_at(NV);
            s.step_speculative_for_decision(&mut trace, q, k, v, a, b, i + 1 == W);
        }
        st.forward += ms(t);
        frames.push(Frame::capture(&s, trace.base_peak_bits, rows, st));
        let t = Instant::now();
        s.try_rollback_speculative(trace, W).unwrap();
        st.forward += ms(t);
        assert_eq!(s.wraps, 0);
        let t = Instant::now();
        refs.push(s.clone());
        st.snapshot += ms(t);
    }
    assert_eq!(frames.len(), chunks);
    for mode in 0..4 {
        let mut x = s.clone();
        for j in (0..chunks).rev() {
            let t = Instant::now();
            for h in 0..NV {
                if (mode == 0 || mode == 3) && j > 0 && frames[j].g[h] != 0 {
                    frames[j].apply(&mut x, h, true);
                } else if mode == 3 && j > 0 {
                    x.m0[h].copy_from_slice(&refs[j].m0[h]);
                    x.r_ef[h].copy_from_slice(&refs[j].r_ef[h]);
                } else {
                    let (start, cp) = if mode == 2 && j >= 4 {
                        (4, Some(&refs[4]))
                    } else {
                        (0, None)
                    };
                    let fallback = (mode == 0 && j > 0).then(Instant::now);
                    let count = replay_head(&mut x, h, &frames[start..j], cp);
                    if let Some(t0) = fallback {
                        st.fallback_ms += ms(t0);
                        st.fallback_steps += count;
                    }
                }
            }
            x.peak_bits = frames[j].prior_peak;
            x.tokens = j * W;
            x.flushes = j;
            let elapsed = ms(t);
            match mode {
                0 => st.inverse += elapsed,
                1 => st.replay += elapsed,
                2 => st.periodic += elapsed,
                _ => st.direct_ms += elapsed,
            }
            // Modes 0 and 1 use refs only for equality. Mode 2 reads the
            // checkpoint at position 32 and mode 3 reads erased heads.
            assert!(x.state_bit_eq(&refs[j]), "mode={mode} chunk={j}");
        }
    }
    st.layers += 1;
    st.checkpoints += N * N * NV * 16;
}
fn main() {
    collision();
    let args: Vec<_> = std::env::args().collect();
    if args.len() == 1 {
        return;
    }
    let chunks = args[2].parse::<usize>().unwrap();
    assert!((2..=8).contains(&chunks));
    let mut st = Stats::default();
    for i in (0..64).filter(|v| v % 4 != 3) {
        measure(
            &Path::new(&args[1]).join(format!("gdn-{i:02}.bin")),
            chunks,
            &mut st,
        );
    }
    println!("PASS layers={} chunks={} old_heads={} zeros={} raw_alpha_zero={} quant_alpha_zero={} second_flush_zeros={} rank_m_gt1={} rank_z_gt1={} fallback_head_steps={}",st.layers,st.frames,st.heads,st.zeros,st.raw_zeros,st.alpha_zeros,st.first_zeros,st.rank_m,st.rank_z,st.fallback_steps);
    println!("second_raw_zero={} second_quant_zero={} second_sparse_prior_factors_B={} fallback_ms={:.2} inverse_direct_snapshots_ms={:.2}", st.first_raw_zeros,st.first_alpha_zeros,st.sparse_factors,st.fallback_ms,st.direct_ms);
    println!("factors_B={} tags_B={} offsets_B={} frame_headers_B={} one_checkpoint_B={} zero_snapshot_B={}",st.factors,st.tags,st.index,st.frames*size_of::<Frame>(),st.checkpoints,st.zeros*N*N*16);
    println!("forward_ms={:.2} capture_ms={:.2} pack_ms={:.2} oracle_clone_ms={:.2} inverse_ms={:.2} replay_ms={:.2} checkpoint_ms={:.2}",st.forward,st.capture,st.packing,st.snapshot,st.inverse,st.replay,st.periodic);
}
