//! Independent triangular ChunkBuf replay, real-WY differential and controls.
//! Run on the pinned teacher archive described in docs/notes/chunk-factors.md.
use bonsai_model::{ChunkBufClear as State, ChunkBufConfig};
use std::{fs, path::Path, time::Instant};
const W: usize = 8;
const H: usize = 48;
const K: usize = 16;
const N: usize = 128;
const ROW: usize = (2 * K + H) * N + 2 * H;
const S: i64 = 1 << 20;
const F: i64 = 1 << 22;
type Matrix = [[i64; N]; W];
type Small = [[i64; W]; W];

fn new() -> State {
    State::new(
        K,
        H,
        N,
        ChunkBufConfig {
            chunk_size: W,
            decayed_ef: true,
        },
    )
}
#[inline]
fn rnd(z: i64) -> i64 {
    (z + S / 2) >> 20
}
fn quant(z: f32, scale: i64) -> i64 {
    (z as f64 * scale as f64).round() as i64
}
// The oracle counts inputs to its truncation operations. Reconstruct the maximum
// independently, rejecting wraps instead of using a field reduction.
#[derive(Default)]
struct Peak(u64);
impl Peak {
    #[inline]
    fn cut(&mut self, z: i64, b: u32) -> i64 {
        self.0 = self.0.max(z.unsigned_abs());
        (z + (1 << (b - 1))) >> b
    }
}
#[derive(Clone)]
struct Certificate {
    // Writes are head-major, outputs are token-major as consumed by the model.
    writes: Vec<i32>,
    outputs: Vec<f32>,
}
#[derive(Default)]
struct Counts {
    chunks: usize,
    scalars: usize,
    real_d: usize,
    real_o: usize,
    exact_linear: usize,
    fused: usize,
    zeros: usize,
    dep_d: usize,
    dep_o: usize,
    dep_state: usize,
    dep_matrix: usize,
    erased: Option<(usize, usize, usize, usize, usize)>,
    oracle: f64,
    check: f64,
    flush: f64,
    solve: f64,
    eager: f64,
}
fn elapsed(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn ordinary(s: &mut State, rows: &[f32]) -> Vec<f32> {
    let mut out = Vec::with_capacity(W * H * N);
    for row in rows.chunks_exact(ROW) {
        let (q, row) = row.split_at(K * N);
        let (k, row) = row.split_at(K * N);
        let (v, row) = row.split_at(H * N);
        let (a, b) = row.split_at(H);
        out.extend(s.step_layer_f32(q, k, v, a, b));
    }
    out
}
fn produce(state: &mut State, rows: &[f32], change: Option<(usize, usize, usize)>) -> Certificate {
    let mut tr = state.begin_speculative();
    let mut outputs = Vec::with_capacity(W * H * N);
    for (t, row) in rows.chunks_exact(ROW).enumerate() {
        let (q, row) = row.split_at(K * N);
        let (k, row) = row.split_at(K * N);
        let (v, row) = row.split_at(H * N);
        let (a, b) = row.split_at(H);
        outputs.extend(state.step_speculative_for_decision(&mut tr, q, k, v, a, b, t + 1 == W));
        if let Some((h, p, j)) = change {
            if p == t {
                state.d_buf[h][p][j] += 1;
            }
        }
    }
    let writes = state
        .d_buf
        .iter()
        .flatten()
        .flatten()
        .map(|&d| i32::try_from(d).unwrap())
        .collect();
    state.try_rollback_speculative(tr, W).unwrap();
    assert_eq!(state.wraps, 0);
    Certificate { writes, outputs }
}
struct Head {
    q: Matrix,
    k: Matrix,
    v: Matrix,
    a: [i64; W],
    b: [i64; W],
    base: [i64; W],
    suffix: Small,
    ck: Small,
    cq: Small,
    mk: Matrix,
    mq: Matrix,
}
impl Head {
    fn prepare(s: &State, rows: &[f32], h: usize, peak: &mut Peak) -> Self {
        let mut a = [0; W];
        let mut b = a;
        let mut k = [[0; N]; W];
        let mut q = k;
        let mut v = k;
        for (t, row) in rows.chunks_exact(ROW).enumerate() {
            let key = (h % K) * N;
            for j in 0..N {
                q[t][j] = quant(row[key + j], 1 << 16);
                k[t][j] = quant(row[K * N + key + j], 1 << 16);
                v[t][j] = quant(row[2 * K * N + h * N + j], F);
                assert!(q[t][j].unsigned_abs() <= 65536 && k[t][j].unsigned_abs() <= 65536);
                assert!(i32::try_from(v[t][j]).is_ok());
            }
            a[t] = quant(row[ROW - 2 * H + h], S);
            b[t] = quant(row[ROW - H + h], S);
            assert!((0..=S).contains(&a[t]) && (0..=S).contains(&b[t]));
        }
        let mut base = [0; W];
        let mut suffix = [[0; W]; W];
        let mut ck = suffix;
        let mut cq = suffix;
        for t in 0..W {
            base[t] = if t == 0 {
                a[t]
            } else {
                peak.cut(base[t - 1] * a[t], 20)
            };
            for p in 0..=t {
                suffix[t][p] = if t == p {
                    S
                } else if t == p + 1 {
                    a[t]
                } else {
                    peak.cut(suffix[t - 1][p] * a[t], 20)
                };
                let mut kk = 0;
                let mut kq = 0;
                for i in 0..N {
                    kk += k[p][i] * k[t][i];
                    kq += k[p][i] * q[t][i];
                }
                let dot = peak.cut(kq, 12);
                if p == t {
                    cq[t][p] = dot;
                } else {
                    let dot_k = peak.cut(kk, 12);
                    ck[t][p] = peak.cut(dot_k * suffix[t][p], 20);
                    cq[t][p] = peak.cut(dot * suffix[t][p], 20);
                }
            }
        }
        // Consume each old row once for all 16 projections. Bounds above and
        // below make i64 accumulation exact (128 × 2^16 × 2^34 < 2^58).
        let mut mk = [[0; N]; W];
        let mut mq = mk;
        if s.flushes > 0 {
            for (i, row) in s.m0[h].chunks_exact(N).enumerate() {
                assert!(row.iter().all(|x| x.unsigned_abs() < 1 << 34));
                for t in 0..W {
                    for j in 0..N {
                        mk[t][j] += row[j] * k[t][i];
                        mq[t][j] += row[j] * q[t][i];
                    }
                }
            }
            for t in 0..W {
                for j in 0..N {
                    mk[t][j] = peak.cut(mk[t][j], 18);
                    mq[t][j] = peak.cut(mq[t][j], 18);
                }
            }
        }
        Self {
            q,
            k,
            v,
            a,
            b,
            base,
            suffix,
            ck,
            cq,
            mk,
            mq,
        }
    }
    fn dot(&self, t: usize, j: usize, d: &[i32], old: bool) -> (i64, i64) {
        let mut u = if old { self.base[t] * self.mk[t][j] } else { 0 };
        let mut o = if old { self.base[t] * self.mq[t][j] } else { 0 };
        for p in 0..=t {
            let write = d[p * N + j] as i64;
            u += self.ck[t][p] * write;
            o += self.cq[t][p] * write;
        }
        (u, o)
    }
    // Each row references the supplied D. No producer-generated retrieval,
    // decay scalar, base projection or readout is taken on faith.
    fn verify(
        &self,
        h: usize,
        d: &[i32],
        out: &[f32],
        peak: &mut Peak,
    ) -> Result<(), &'static str> {
        for t in 0..W {
            for j in 0..N {
                let (u, o) = self.dot(t, j, d, true);
                let retrieved = peak.cut(u, 20);
                let expected = peak.cut((self.v[t][j] - retrieved) * self.b[t], 20);
                if expected != d[t * N + j] as i64 {
                    return Err("write");
                }
                let y = peak.cut(o, 20) as f32 / F as f32;
                if y.to_bits() != out[(t * H + h) * N + j].to_bits() {
                    return Err("readout");
                }
            }
        }
        Ok(())
    }
    // Without a D witness the checker can synthesize the triangular rows
    // in order, using O(W*N) scratch per head and no external writes.
    fn solve(&self, h: usize, out: &mut [f32], peak: &mut Peak) -> [i32; W * N] {
        let mut d = [0; W * N];
        for t in 0..W {
            for j in 0..N {
                let (u, o) = self.dot(t, j, &d, true);
                let retrieved = peak.cut(u, 20);
                let val = peak.cut((self.v[t][j] - retrieved) * self.b[t], 20);
                d[t * N + j] = i32::try_from(val).unwrap();
                let y = peak.cut(o + self.cq[t][t] * val, 20);
                out[(t * H + h) * N + j] = y as f32 / F as f32;
            }
        }
        d
    }
    fn tilde(&self, d: &[i32], peak: &mut Peak) -> Matrix {
        let mut dt = [[0; N]; W];
        for p in 0..W {
            for j in 0..N {
                let val = d[p * N + j] as i64;
                dt[p][j] = if p + 1 == W {
                    val
                } else {
                    peak.cut(val * self.suffix[W - 1][p], 20)
                };
            }
        }
        dt
    }
    fn update(&self, dt: &Matrix, i: usize) -> [i64; N] {
        let mut u = [0; N];
        for p in 0..W {
            for j in 0..N {
                u[j] += self.k[p][i] * dt[p][j];
            }
        }
        u
    }
    fn advance(&self, h: usize, s: &mut State, d: &[i32], peak: &mut Peak) {
        let dt = self.tilde(d, peak);
        let g = self.base[W - 1];
        for i in 0..N {
            let u = self.update(&dt, i);
            for j in 0..N {
                let idx = i * N + j;
                let feedback = if s.flushes == 0 {
                    0
                } else {
                    peak.cut(g * s.r_ef[h][idx], 20)
                };
                let z = g * s.m0[h][idx] + feedback + 64 * u[j];
                let m = peak.cut(z, 20);
                s.m0[h][idx] = m;
                s.r_ef[h][idx] = z - m * S;
            }
        }
    }
    // Conventional real-valued triangular (WY-equivalent) solve with
    // quantized inputs, using f64 as a diagnostic. Round once at output.
    fn compare(&self, s: &State, h: usize, d: &[i32], counts: &mut Counts) {
        let sf = S as f64;
        let mut real = [[0.; N]; W];
        let mut base = 1.;
        let mut suffix = [1.; W];
        for t in 0..W {
            let a = self.a[t] as f64 / sf;
            base *= a;
            let mut ck = [0.; W];
            let mut cq = ck;
            for p in 0..=t {
                if p < t {
                    suffix[p] *= a;
                }
                let mut kk = 0;
                let mut kq = 0;
                for i in 0..N {
                    kk += self.k[p][i] * self.k[t][i];
                    kq += self.k[p][i] * self.q[t][i];
                }
                if p < t {
                    ck[p] = suffix[p] * kk as f64 / (1u64 << 32) as f64;
                }
                cq[p] = suffix[p] * kq as f64 / (1u64 << 32) as f64;
            }
            let mut mk = [0i64; N];
            let mut mq = mk;
            for (i, row) in s.m0[h].chunks_exact(N).enumerate() {
                for j in 0..N {
                    mk[j] += row[j] * self.k[t][i];
                    mq[j] += row[j] * self.q[t][i];
                }
            }
            for j in 0..N {
                let mut retrieval = base * mk[j] as f64 / 262144.;
                let mut output = base * mq[j] as f64 / 262144.;
                for p in 0..t {
                    retrieval += ck[p] * real[p][j];
                    output += cq[p] * real[p][j];
                }
                real[t][j] = (self.v[t][j] as f64 - retrieval) * self.b[t] as f64 / sf;
                output += cq[t] * real[t][j];
                let (u, o) = self.dot(t, j, d, true);
                let target = d[t * N + j] as i64;
                counts.scalars += 1;
                counts.real_d += usize::from((real[t][j] + 0.5).floor() as i64 != target);
                counts.real_o += usize::from((output + 0.5).floor() as i64 != rnd(o));
                // Integer controls isolate the two cuts even with the correct
                // rounded coefficients, old projections and previous writes.
                let numer = (self.v[t][j] as i128 * S as i128 - u as i128) * self.b[t] as i128;
                counts.exact_linear += usize::from(numer != (target as i128) << 40);
                counts.fused += usize::from((numer + (1 << 39)) >> 40 != target as i128);
            }
        }
    }
    fn erase_control(
        &self,
        layer: usize,
        chunk: usize,
        h: usize,
        d: &[i32],
        out: &[f32],
        counts: &mut Counts,
    ) {
        counts.zeros += 1;
        let mut other = vec![0; W * N];
        let mut read_diff = false;
        for t in 0..W {
            for j in 0..N {
                let (u, _) = self.dot(t, j, &other, false);
                other[t * N + j] = i32::try_from(rnd((self.v[t][j] - rnd(u)) * self.b[t])).unwrap();
                let (_, o) = self.dot(t, j, &other, false);
                read_diff |= rnd(o) != rnd(self.dot(t, j, d, true).1);
            }
        }
        counts.dep_d += usize::from(other != d);
        counts.dep_o += usize::from(read_diff);
        let dt = self.tilde(d, &mut Peak::default());
        let dt0 = self.tilde(&other, &mut Peak::default());
        let mut diff = false;
        let mut matrix = false;
        if dt != dt0 {
            for i in 0..N {
                let x = self.update(&dt, i);
                let y = self.update(&dt0, i);
                for j in 0..N {
                    diff |= x[j] != y[j];
                    matrix |= rnd(64 * x[j]) != rnd(64 * y[j]);
                }
            }
        }
        counts.dep_state += usize::from(diff);
        counts.dep_matrix += usize::from(matrix);
        if counts.erased.is_some() {
            return;
        }
        // Can a wrong write remain invisible at both readouts and flush?
        for p in 0..W - 1 {
            for j in 0..N {
                let mut edits = d.to_vec();
                edits[p * N + j] += 1;
                if self.tilde(&edits, &mut Peak::default()) != dt {
                    continue;
                }
                let hidden = (p..W).all(|t| {
                    let (u, o) = self.dot(t, j, &edits, true);
                    let later_ok =
                        t == p || rnd((self.v[t][j] - rnd(u)) * self.b[t]) == d[t * N + j] as i64;
                    later_ok && rnd(o) == rnd(self.dot(t, j, d, true).1)
                });
                if hidden {
                    assert_eq!(
                        self.verify(h, &edits, out, &mut Peak::default()),
                        Err("write")
                    );
                    counts.erased = Some((layer, chunk, h, p, j));
                    return;
                }
            }
        }
    }
}
fn check(
    mut s: State,
    rows: &[f32],
    c: &Certificate,
    layer: usize,
    counts: &mut Counts,
) -> Result<State, &'static str> {
    if rows.len() != W * ROW || c.writes.len() != H * W * N || c.outputs.len() != W * H * N {
        return Err("shape");
    }
    let mut peak = Peak::default();
    for h in 0..H {
        let now = Instant::now();
        let head = Head::prepare(&s, rows, h, &mut peak);
        let d = &c.writes[h * W * N..(h + 1) * W * N];
        head.verify(h, d, &c.outputs, &mut peak)?;
        counts.check += elapsed(now);
        head.compare(&s, h, d, counts);
        if s.flushes > 0 && head.base[W - 1] == 0 {
            head.erase_control(layer, s.flushes, h, d, &c.outputs, counts);
        }
        let now = Instant::now();
        head.advance(h, &mut s, d, &mut peak);
        counts.flush += elapsed(now);
    }
    if peak.0 >= 1 << 60 {
        return Err("wrap");
    }
    s.peak_bits = s.peak_bits.max(64 - peak.0.leading_zeros());
    s.tokens += W;
    s.flushes += 1;
    counts.chunks += 1;
    Ok(s)
}
fn solve(s: &mut State, rows: &[f32]) -> Vec<f32> {
    let mut peak = Peak::default();
    let mut outputs = vec![0.; W * N * H];
    for h in 0..H {
        let head = Head::prepare(s, rows, h, &mut peak);
        let d = head.solve(h, &mut outputs, &mut peak);
        head.advance(h, s, &d, &mut peak);
    }
    assert!(peak.0 < 1 << 60);
    s.peak_bits = s.peak_bits.max(64 - peak.0.leading_zeros());
    s.tokens += W;
    s.flushes += 1;
    outputs
}
fn controls(rows: &[f32], c: &Certificate) {
    let mut bad = c.clone();
    bad.writes[0] += 1;
    assert_eq!(
        check(new(), rows, &bad, 0, &mut Counts::default()).err(),
        Some("write")
    );
    bad = c.clone();
    bad.outputs[0] = f32::from_bits(bad.outputs[0].to_bits() ^ 1);
    assert_eq!(
        check(new(), rows, &bad, 0, &mut Counts::default()).err(),
        Some("readout")
    );
    bad.outputs.pop();
    assert_eq!(
        check(new(), rows, &bad, 0, &mut Counts::default()).err(),
        Some("shape")
    );
    bad = c.clone();
    bad.writes.pop();
    assert_eq!(
        check(new(), rows, &bad, 0, &mut Counts::default()).err(),
        Some("shape")
    );
}
fn main() {
    let dir = std::env::args().nth(1).expect("usage: chunk-factors RAW");
    let mut counts = Counts::default();
    for layer in (0..64).filter(|v| v % 4 != 3) {
        let raw = fs::read(Path::new(&dir).join(format!("gdn-{layer:02}.bin"))).unwrap();
        assert_eq!(raw.len(), 68 * ROW * 4);
        let input: Vec<_> = raw
            .chunks_exact(4)
            .map(|v| f32::from_le_bytes(v.try_into().unwrap()))
            .collect();
        assert!(input.iter().all(|v| v.is_finite()));
        let mut oracle = new();
        let mut checked = new();
        let mut solved = new();
        let mut eager = new();
        for rows in input.chunks_exact(W * ROW) {
            let t = Instant::now();
            let baseline = ordinary(&mut eager, rows);
            counts.eager += elapsed(t);
            let t = Instant::now();
            let c = produce(&mut oracle, rows, None);
            counts.oracle += elapsed(t);
            assert!(eager.state_bit_eq(&oracle));
            assert!(baseline
                .iter()
                .zip(&c.outputs)
                .all(|(x, y)| x.to_bits() == y.to_bits()));
            if counts.chunks == 0 {
                controls(rows, &c);
            }
            checked = check(checked, rows, &c, layer, &mut counts).unwrap();
            if let Some((l, chunk, h, p, j)) = counts.erased {
                if layer == l && solved.flushes == chunk {
                    let mut edited = solved.clone();
                    let bad = produce(&mut edited, rows, Some((h, p, j)));
                    assert!(bad
                        .outputs
                        .iter()
                        .zip(&c.outputs)
                        .all(|(x, y)| x.to_bits() == y.to_bits()));
                    assert_eq!(
                        bad.writes
                            .iter()
                            .zip(&c.writes)
                            .filter(|(x, y)| x != y)
                            .count(),
                        1
                    );
                    assert!(edited.state_bit_eq(&oracle));
                    assert_eq!(
                        check(solved.clone(), rows, &bad, layer, &mut Counts::default()).err(),
                        Some("write")
                    );
                    println!("PASS actual buffered +1 mutation leaves full state and every output bit intact");
                }
            }
            let t = Instant::now();
            let out = solve(&mut solved, rows);
            counts.solve += elapsed(t);
            assert!(out
                .iter()
                .zip(&c.outputs)
                .all(|(x, y)| x.to_bits() == y.to_bits()));
            assert!(solved.state_bit_eq(&oracle));
            assert!(
                oracle.state_bit_eq(&checked),
                "layer={layer} chunk={} peak={},{}",
                oracle.flushes,
                oracle.peak_bits,
                checked.peak_bits
            );
        }
    }
    assert_eq!(counts.chunks, 48 * 8);
    assert!(counts.erased.is_some() && counts.fused > 0);
    let c = counts;
    println!("plain_eager_ms={:.2}", c.eager);
    println!("PASS chunks={} scalars={} D_bytes={} outputs_bytes={} matrix_pair_bytes={} hidden_bad_write={:?}",c.chunks,c.scalars,c.scalars*4,c.scalars*4,H*N*N*16,c.erased);
    println!("real_wy_different_d={} real_wy_different_o={} exact_linear_failed={} fused_round_failed={}",c.real_d,c.real_o,c.exact_linear,c.fused);
    println!("zero_gamma={} changed_writes={} changed_reads={} changed_flushed_Z={} changed_flushed_M={}",c.zeros,c.dep_d,c.dep_o,c.dep_state,c.dep_matrix);
    println!(
        "oracle_ms={:.2} triangle_ms={:.2} flush_ms={:.2} solve_flush_ms={:.2} prepared_head_bytes={}",
        c.oracle, c.check, c.flush,c.solve,std::mem::size_of::<Head>()
    );
}
