//! Local cost and algebra control for repeated PTQ1-style inference projections.
//! Synthetic rows and weights. No wire, payment authority or production transcript.
//! rustc --edition 2021 -O -C codegen-units=1 dreggference/scripts/incremental_inference.rs -o /tmp/ii
#![allow(dead_code)]
#[path = "../../dsig-v2/crates/dsig-field/src/fp.rs"]
mod fp;
#[path = "../../dsig-v2/crates/dsig-solana-wire/src/keccak.rs"]
mod keccak;
use fp::{add_raw as add, mul_raw as mul, P};
use keccak::host_keccak256 as hash;
use std::{hint::black_box, time::Instant};
const D: usize = 3;
const G: usize = 128;
const INPUT_LIMIT: i64 = 127;
const _: () = assert!(G * INPUT_LIMIT as usize <= i16::MAX as usize);
type Block = [u64; D];
type Digest = [u8; 32];

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn activation(&mut self) -> i64 {
        (self.next() % 255) as i64 - 127
    }
}
fn trit(code: u8, i: usize) -> i64 {
    ((code / [1, 3, 9, 27][i]) % 3) as i64 - 1
}
fn residue(x: i128) -> u64 {
    x.rem_euclid(P as i128) as u64
}
fn mix<const L: usize>(dst: &mut [u64; L], value: i64, weight: [u64; L]) {
    for j in 0..L {
        dst[j] = add(dst[j], mul(residue(value as i128), weight[j]));
    }
}
fn scalar_digest(parts: &[&[u8]]) -> Digest {
    hash(&parts.concat())
}
fn challenges(domain: &[u8], state: &Digest, i: u64) -> Block {
    for attempt in 0u64.. {
        let h = scalar_digest(&[domain, state, &i.to_le_bytes(), &attempt.to_le_bytes()]);
        let r = std::array::from_fn(|j| {
            u64::from_le_bytes(h[8 * j..8 * j + 8].try_into().unwrap()) >> 3
        });
        if r.iter().all(|v| *v < P) {
            return r;
        }
    }
    unreachable!()
}

struct Model {
    k: usize,
    n: usize,
    codes: Vec<u8>,
    scales: Vec<i64>,
    root: Digest,
}
#[derive(Clone)]
struct Row {
    x: Vec<i64>,
    y: Vec<i64>,
}
impl Model {
    fn new(k: usize, n: usize) -> Self {
        assert!(k % G == 0 && n % 4 == 0);
        let mut rng = Rng(123);
        let codes = (0..k * n / 4)
            .map(|_| (rng.next() % 81) as u8)
            .collect::<Vec<_>>();
        // Positive finite f16 exponents 4..8 in exact units of 2^-24.
        let scales = (0..n * k / G)
            .map(|_| (1024 + (rng.next() % 1024) as i64) << (3 + rng.next() % 5))
            .collect::<Vec<_>>();
        let mut packed = b"ptq1-scaled/projection-control/v1".to_vec();
        packed.extend((k as u64).to_le_bytes());
        packed.extend((n as u64).to_le_bytes());
        packed.extend(&codes);
        for s in &scales {
            packed.extend(s.to_le_bytes());
        }
        let root = hash(&packed);
        let w = Self {
            k,
            n,
            codes,
            scales,
            root,
        };
        assert!(
            i128::from(INPUT_LIMIT) * k as i128 * (*w.scales.iter().max().unwrap() as i128)
                < (P / 2) as i128
        );
        w
    }
    fn valid(&self, row: &Row) -> bool {
        row.x.len() == self.k
            && row.y.len() == self.n
            && row
                .x
                .iter()
                .all(|&v| (-INPUT_LIMIT..=INPUT_LIMIT).contains(&v))
            && row.y.iter().all(|&v| v.unsigned_abs() <= P / 2)
    }
    fn w(&self, i: usize, j: usize) -> i64 {
        trit(self.codes[(i / 4) * self.k + j], i % 4) * self.scales[i * (self.k / G) + j / G]
    }
    // Same four-row packed-trit pattern as cleartext_gemv_i128. The
    // signed i64 accumulator is exact under the checked fixture bound.
    fn fresh(&self, x: &[i64]) -> Vec<i64> {
        let lut: [[i64; 4]; 81] =
            std::array::from_fn(|c| std::array::from_fn(|r| trit(c as u8, r)));
        let mut out = vec![0; self.n];
        for (s, strip) in self.codes.chunks_exact(self.k).enumerate() {
            for (g, group) in strip.chunks_exact(G).enumerate() {
                let mut sums = [0; 4];
                for (&code, &v) in group.iter().zip(&x[g * G..]) {
                    let d = lut[code as usize];
                    for h in 0..4 {
                        sums[h] += d[h] * v;
                    }
                }
                for h in 0..4 {
                    let i = 4 * s + h;
                    out[i] += sums[h] * self.scales[i * (self.k / G) + g];
                }
            }
        }
        out
    }
    // One exact deterministic traversal with token-major vectors
    // transposed in this timed path. abs(127*128) fits signed i16.
    fn full_block<const T: usize>(&self, rows: &[Row]) -> bool {
        assert_eq!(rows.len(), T);
        let mut x = vec![[0i16; T]; self.k];
        for (t, row) in rows.iter().enumerate() {
            if !self.valid(row) {
                return false;
            }
            for (j, v) in row.x.iter().enumerate() {
                x[j][t] = *v as i16;
            }
        }
        let lut: [[i16; 4]; 81] =
            std::array::from_fn(|c| std::array::from_fn(|r| trit(c as u8, r) as i16));
        for (s, strip) in self.codes.chunks_exact(self.k).enumerate() {
            let mut out = [[0i64; T]; 4];
            for (g, group) in strip.chunks_exact(G).enumerate() {
                let mut sums = [[0i16; T]; 4];
                for (&code, z) in group.iter().zip(&x[g * G..]) {
                    let d = lut[code as usize];
                    for h in 0..4 {
                        for t in 0..T {
                            sums[h][t] += d[h] * z[t];
                        }
                    }
                }
                for h in 0..4 {
                    let scale = self.scales[(4 * s + h) * (self.k / G) + g];
                    for t in 0..T {
                        out[h][t] += i64::from(sums[h][t]) * scale;
                    }
                }
            }
            for h in 0..4 {
                for t in 0..T {
                    if out[h][t] != rows[t].y[4 * s + h] {
                        return false;
                    }
                }
            }
        }
        true
    }

    // A verifier holding a trusted last row recomputes every changed
    // input column. Only implemented as a control for genuinely sparse deltas.
    fn delta(&self, last: &Row, next: &Row) -> bool {
        if !self.valid(next) {
            return false;
        }
        let mut y = last.y.clone();
        for (j, (&a, &b)) in last.x.iter().zip(&next.x).enumerate() {
            if a != b {
                for (i, out) in y.iter_mut().enumerate() {
                    *out += self.w(i, j) * (b - a);
                }
            }
        }
        y == next.y
    }
    fn row_digest(&self, prev: &Digest, i: u64, row: &Row) -> Digest {
        assert!(self.valid(row));
        let mut data = Vec::with_capacity(128 + self.k + self.n * 8);
        data.extend(b"ii-row/v1");
        data.extend(self.root);
        data.extend(prev);
        data.extend(i.to_le_bytes());
        for &v in &row.x {
            data.push(v as i8 as u8);
        }
        for v in &row.y {
            data.extend(v.to_le_bytes());
        }
        hash(&data)
    }
}

// One update per observed, ordered, canonical row. Closing a public
// aggregate requires a verifier with the authenticated weight table.
#[derive(PartialEq, Eq, Clone)]
struct Fold<const L: usize> {
    model: Digest,
    seq: u64,
    tip: Digest,
    x: Vec<[u64; L]>,
    y: Vec<[u64; L]>,
}
impl<const L: usize> Fold<L> {
    fn empty(m: &Model) -> Self {
        Self {
            model: m.root,
            seq: 0,
            tip: scalar_digest(&[b"ii-genesis/v1", &m.root]),
            x: vec![[0; L]; m.k],
            y: vec![[0; L]; m.n],
        }
    }
    fn absorb(&mut self, m: &Model, row: &Row) -> [u64; L] {
        assert_eq!(self.model, m.root);
        assert!((L == 3 || L == 4) && self.seq < P - 1);
        let tip = m.row_digest(&self.tip, self.seq, row);
        let random = challenges(b"ii-mix/v1", &tip, self.seq);
        let rho = std::array::from_fn(|j| {
            if j < D {
                random[j]
            } else {
                mul(random[0], self.seq + 1)
            }
        });
        for (dst, v) in self.x.iter_mut().zip(&row.x) {
            mix(dst, *v, rho)
        }
        for (dst, v) in self.y.iter_mut().zip(&row.y) {
            mix(dst, *v, rho)
        }
        self.tip = tip;
        self.seq += 1;
        rho
    }
    fn close(&self, m: &Model) -> bool {
        self.residual(m).iter().all(|v| *v == [0; L])
    }
    fn residual(&self, m: &Model) -> Vec<[u64; L]> {
        assert_eq!(self.model, m.root);
        let mut err = self.y.clone();
        let lut: [[i128; 4]; 81] =
            std::array::from_fn(|c| std::array::from_fn(|r| trit(c as u8, r) as i128));
        for (s, strip) in m.codes.chunks_exact(m.k).enumerate() {
            let mut out = [[0u64; L]; 4];
            for (g, group) in strip.chunks_exact(G).enumerate() {
                let mut sums = [[0i128; L]; 4];
                for (&code, z) in group.iter().zip(&self.x[g * G..]) {
                    let d = lut[code as usize];
                    for h in 0..4 {
                        for j in 0..L {
                            sums[h][j] += d[h] * z[j] as i128;
                        }
                    }
                }
                for h in 0..4 {
                    let scale = m.scales[(4 * s + h) * (m.k / G) + g] as u64;
                    for j in 0..L {
                        out[h][j] = add(out[h][j], mul(residue(sums[h][j]), scale));
                    }
                }
            }
            for h in 0..4 {
                for j in 0..L {
                    err[4 * s + h][j] = fp::sub_raw(err[4 * s + h][j], out[h][j]);
                }
            }
        }
        err
    }
}

// Private local checkpoint. An independent current digest authenticates
// this exact state. A digest supplied by the sender alone gives no freshness.
const MAGIC: &[u8; 8] = b"IIFOLD01";
const HEADER: usize = 8 + 3 * 8 + 32 + 8 + 32;
const SPLIT: usize = 17;

impl<const L: usize> Fold<L> {
    fn encode(&self) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(HEADER + 8 * L * (self.x.len() + self.y.len()));
        bytes.extend(MAGIC);
        for n in [L, self.x.len(), self.y.len()] {
            bytes.extend((n as u64).to_le_bytes());
        }
        bytes.extend(self.model);
        bytes.extend(self.seq.to_le_bytes());
        bytes.extend(self.tip);
        for v in self.x.iter().chain(&self.y).flatten() {
            bytes.extend(v.to_le_bytes());
        }
        bytes
    }

    fn decode(bytes: &[u8], model: &Model, seq: u64, pin: Digest) -> Option<Self> {
        // Sizes come from the local model. Never allocate from the packet.
        if bytes.len() != HEADER + 8 * L * (model.k + model.n)
            || !matches!(L, 3 | 4)
            || seq >= P
            || &bytes[..8] != MAGIC
            || hash(bytes) != pin
        {
            return None;
        }
        let word = |b: &[u8]| u64::from_le_bytes(b.try_into().unwrap());
        if word(&bytes[8..16]) != L as u64
            || word(&bytes[16..24]) != model.k as u64
            || word(&bytes[24..32]) != model.n as u64
            || bytes[32..64] != model.root
            || word(&bytes[64..72]) != seq
        {
            return None;
        }
        let mut state = Self::empty(model);
        state.seq = seq;
        state.tip.copy_from_slice(&bytes[72..HEADER]);
        let mut values = bytes[HEADER..].chunks_exact(8);
        for lane in state.x.iter_mut().chain(&mut state.y).flatten() {
            *lane = word(values.next()?);
            if *lane >= P {
                return None;
            }
        }
        Some(state)
    }
}

fn sample(m: &Model, rng: &mut Rng) -> Row {
    let x = (0..m.k).map(|_| rng.activation()).collect::<Vec<_>>();
    let y = m.fresh(&x);
    Row { x, y }
}

fn resume_reader(k: usize) -> Result<(), String> {
    use std::io::{Read, Write};
    if !matches!(k, 256 | 2048) {
        return Err("unknown local shape".into());
    }
    let m = Model::new(k, if k == 256 { 1024 } else { 6144 });
    let mut input = std::io::stdin().lock();
    let mut pin = [0; 32];
    input.read_exact(&mut pin).map_err(|e| e.to_string())?;
    let mut bytes = Vec::new();
    input
        .take((HEADER + 32 * (m.k + m.n) + 1) as u64)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    let mut state = Fold::<4>::decode(&bytes, &m, SPLIT as u64, pin).ok_or("checkpoint refused")?;
    // Seek to the deterministic suffix. Never recompute preceding projections.
    let mut rng = Rng(0x3030);
    for _ in 0..SPLIT * m.k {
        rng.next();
    }
    for _ in SPLIT..64 {
        state.absorb(&m, &sample(&m, &mut rng));
    }
    if !state.close(&m) {
        return Err("closure refused".into());
    }
    std::io::stdout()
        .lock()
        .write_all(&state.encode())
        .map_err(|e| e.to_string())
}

fn recovery(m: &Model, rows: &[Row]) {
    use std::{
        io::Write,
        process::{Command, Stdio},
    };
    assert_eq!(rows.len(), 64);
    let mut state = Fold::<4>::empty(m);
    for row in &rows[..SPLIT] {
        state.absorb(m, row);
    }
    let snapshot = state.encode();
    let pin = hash(&snapshot);
    let seq = SPLIT as u64;
    assert!(Fold::<4>::decode(&snapshot[..snapshot.len() - 1], m, seq, pin).is_none());
    assert!(Fold::<4>::decode(&snapshot, m, seq - 1, pin).is_none());
    for offset in [0, 8, 16, 24, 32, 64] {
        let mut wrong = snapshot.clone();
        wrong[offset] ^= 1;
        assert!(Fold::<4>::decode(&wrong, m, seq, hash(&wrong)).is_none());
    }
    let mut wrong = snapshot.clone();
    wrong[72] ^= 1;
    assert!(Fold::<4>::decode(&wrong, m, seq, pin).is_none());
    wrong[HEADER..HEADER + 8].copy_from_slice(&P.to_le_bytes());
    assert!(Fold::<4>::decode(&wrong, m, seq, hash(&wrong)).is_none());
    let mut child = Command::new(std::env::current_exe().unwrap())
        .arg("--resume")
        .arg(m.k.to_string())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    // This trusted harness transports its pin alongside the test snapshot.
    // A real receiver must obtain the head independently.
    let mut input = child.stdin.take().unwrap();
    input.write_all(&pin).unwrap();
    input.write_all(&snapshot).unwrap();
    drop(input);
    for row in &rows[SPLIT..] {
        state.absorb(m, row);
    }
    let result = child.wait_with_output().unwrap();
    assert!(result.status.success() && state.close(m));
    assert!(result.stdout == state.encode());
    println!("17+47 separate-process replay identical: checkpoint {} B, pin 32 B, diagnostic i64 rows {} B, coefficient log {} B",
             snapshot.len(), 8*(m.k+m.n)*rows.len(),32*rows.len());
}

// Keep the fourth lane solely for fault location. The first three lanes
// remain independently derived. This diagnoses one row in a local log,
// never an authorization to accept, skip, or pay for the other rows.
fn diagnose(m: &Model, rows: &[Row]) -> Option<usize> {
    let mut fold = Fold::<4>::empty(m);
    let coefficients = rows.iter().map(|r| fold.absorb(m, r)).collect::<Vec<_>>();
    let err = fold.residual(m);
    let anchor = err.iter().find(|v| v[0] != 0)?;
    let slot = (0..rows.len()).find(|&i| mul(anchor[0], 1 + i as u64) == anchor[3])?;
    let y = m.fresh(&rows[slot].x);
    let mut changed = false;
    for ((claimed, actual), e) in rows[slot].y.iter().zip(y).zip(err) {
        changed |= *claimed != actual;
        let mut projected = [0u64; 4];
        mix(&mut projected, claimed - actual, coefficients[slot]);
        if e != projected {
            return None;
        }
    }
    changed.then_some(slot)
}

// The test seed is reproducible, hence public. In the private local
// protocol it must be verifier-generated, kept secret and retired on failure.
struct Sketch {
    model: Digest,
    s: Vec<Block>,
    ws: Vec<Block>,
}
impl Sketch {
    fn new(m: &Model, test_seed: Digest) -> Self {
        let state = scalar_digest(&[b"ii-private/v1", &test_seed, &m.root]);
        let s = (0..m.n)
            .map(|i| challenges(b"ii-check/v1", &state, i as u64))
            .collect::<Vec<_>>();
        let mut sum = vec![[0i128; D]; m.k];
        for i in 0..m.n {
            for g in 0..m.k / G {
                let scale = m.scales[i * (m.k / G) + g] as u64;
                let r = s[i].map(|v| mul(v, scale) as i128);
                for (j, out) in sum[g * G..(g + 1) * G].iter_mut().enumerate() {
                    let t = trit(m.codes[i / 4 * m.k + g * G + j], i % 4) as i128;
                    for a in 0..D {
                        out[a] += r[a] * t;
                    }
                }
            }
        }
        let ws = sum.into_iter().map(|v| v.map(residue)).collect();
        Self {
            model: m.root,
            s,
            ws,
        }
    }
    fn check(&self, m: &Model, row: &Row) -> bool {
        if self.model != m.root || !m.valid(row) {
            return false;
        }
        let mut x = [0; D];
        let mut y = [0; D];
        for (z, &v) in self.ws.iter().zip(&row.x) {
            mix(&mut x, v, *z);
        }
        for (z, &v) in self.s.iter().zip(&row.y) {
            mix(&mut y, v, *z);
        }
        x == y
    }
}

fn median<F: FnMut()>(runs: usize, mut f: F) -> f64 {
    let mut times = Vec::new();
    for _ in 0..runs {
        let start = Instant::now();
        f();
        times.push(start.elapsed().as_secs_f64() * 1e3);
    }
    times.sort_by(f64::total_cmp);
    times[runs / 2]
}
fn batches<const T: usize>(m: &Model, rows: &[Row]) -> f64 {
    assert_eq!(rows.len() % T, 0);
    median(3, || {
        for chunk in rows.chunks(T) {
            assert!(black_box(m).full_block::<T>(black_box(chunk)));
        }
    })
}

fn bench(k: usize, n: usize, count: usize) {
    let m = Model::new(k, n);
    let mut rng = Rng(0x3030);
    let rows = (0..count).map(|_| sample(&m, &mut rng)).collect::<Vec<_>>();
    let first = &rows[0];
    for i in 0..n {
        assert_eq!(
            first.y[i],
            (0..k).map(|j| m.w(i, j) * first.x[j]).sum::<i64>()
        );
    }
    let mut bad = rows[1].clone();
    bad.y[n - 1] += 1;
    let mut other = rows[0].clone();
    other.y[n - 1] -= 1;
    let mut z = Fold::<3>::empty(&m);
    z.absorb(&m, &other);
    z.absorb(&m, &bad);
    assert!(!z.close(&m));
    let mut wrong = first.clone();
    wrong.x[0] = if wrong.x[0] == 0 { 1 } else { 0 };
    let mut e = Fold::<3>::empty(&m);
    e.absorb(&m, &wrong);
    assert!(!e.close(&m));
    let sketch = Sketch::new(&m, [42; 32]);
    assert!(!sketch.check(&m, &bad) && !sketch.check(&m, &wrong));
    assert!(!m.delta(first, &bad));
    let mut stale = Fold::<3>::empty(&m);
    stale.absorb(&m, first);
    let mut prefix = stale.clone();
    for row in &rows[1..] {
        prefix.absorb(&m, row);
    }
    assert!(prefix.close(&m));
    let mut reversed = Fold::<3>::empty(&m);
    for row in rows.iter().rev() {
        reversed.absorb(&m, row);
    }
    assert!(reversed.close(&m) && reversed.tip != prefix.tip);
    assert_ne!(prefix.tip, stale.tip);
    let mut damaged = prefix.clone();
    damaged.x[0][0] = add(damaged.x[0][0], 1);
    assert!(!damaged.close(&m));
    let mut edited = m.root;
    edited[31] ^= 1;
    let mut s2 = Sketch::new(&m, [42; 32]);
    s2.model = edited;
    assert!(!s2.check(&m, first));
    let fresh = median(5, || {
        for row in &rows {
            assert_eq!(black_box(&m).fresh(black_box(&row.x)), row.y);
        }
    });
    let full = median(5, || {
        assert!(black_box(&m).full_block::<64>(black_box(&rows)))
    });
    let mut fold = Fold::<3>::empty(&m);
    let update = median(5, || {
        fold = Fold::<3>::empty(&m);
        for row in &rows {
            fold.absorb(black_box(&m), black_box(row));
        }
        assert!(fold == prefix);
    });
    let close = median(5, || assert!(black_box(&fold).close(black_box(&m))));
    let prep = median(3, || {
        black_box(Sketch::new(black_box(&m), [42; 32]));
    });
    let checker = median(5, || {
        for row in &rows {
            assert!(black_box(&sketch).check(&m, black_box(row)));
        }
    });
    let mut delta = Vec::new();
    for width in [1, k / 64, k / 8, k] {
        let mut row = first.clone();
        for j in (0..k).step_by(k / width) {
            row.x[j] = if row.x[j] == 0 { 1 } else { 0 };
        }
        row.y = m.fresh(&row.x);
        let dt = median(5, || assert!(black_box(&m).delta(first, black_box(&row))));
        delta.push((width, dt));
    }
    recovery(&m, &rows);
    let tracked = median(5, || {
        let mut state = Fold::<4>::empty(&m);
        for row in &rows {
            state.absorb(&m, black_box(row));
        }
        assert!(state.close(&m));
    });
    let mut fault = rows.clone();
    let pos = 37;
    fault[pos].y[0] += 1;
    fault[pos].y[n - 1] -= 3;
    let locate = median(5, || assert_eq!(diagnose(&m, black_box(&fault)), Some(pos)));
    assert!(!m.full_block::<64>(&fault));
    fault[0].y[1] += 1;
    assert_eq!(diagnose(&m, &fault), None);
    println!(
        "Tracked 64-row fold {tracked:.4} ms, single-row diagnose {locate:.4} ms, state {} B",
        32 * (n + k) + 72
    );
    let schedule = [
        batches::<4>(&m, &rows),
        batches::<8>(&m, &rows),
        batches::<16>(&m, &rows),
        batches::<32>(&m, &rows),
        full,
    ];
    println!("64 exact rows by batch width [4,8,16,32,64] ms: {schedule:.4?}");
    let replay = median(5, || {
        let mut tmp = Fold::<3>::empty(&m);
        for row in &rows {
            tmp.absorb(&m, black_box(row));
        }
        assert!(tmp.close(&m));
    });
    println!(
        "N={n} K={k} T={count} model={} B state={} B row={} B",
        m.codes.len() + 8 * m.scales.len(),
        24 * (n + k) + 72,
        k + n * 8
    );
    println!("median ms: fresh {fresh:.4}, exact block {full:.4}, update {update:.4}, close {close:.4}, combined {replay:.4}, private setup {prep:.4}, private check {checker:.4}");
    println!("delta ms by changed columns {delta:.4?}; fresh/row {:.4}; secret/row {:.4}; update/row {:.4}",fresh/count as f64,checker/count as f64,update/count as f64);
    println!(
        "break-even rows: public {:.2} private {:.2}",
        close * count as f64 / (fresh - update),
        prep * count as f64 / (fresh - checker)
    );
}
fn main() {
    let mut args = std::env::args().skip(1);
    match args.next().as_deref() {
        Some("--resume") => {
            let k = args.next().and_then(|s| s.parse().ok()).unwrap_or(0);
            if let Err(reason) = resume_reader(k) {
                eprintln!("{reason}");
                std::process::exit(2);
            }
            return;
        }
        Some("--checkpoint-check") => {
            for (k, n) in [(256, 1024), (2048, 6144)] {
                let m = Model::new(k, n);
                let mut rng = Rng(0x3030);
                let rows = (0..64).map(|_| sample(&m, &mut rng)).collect::<Vec<_>>();
                recovery(&m, &rows);
            }
            let m = Model::new(256, 1024);
            for value in [-511, -128, -127, 127, 128, 511] {
                let x = vec![value; m.k];
                let y = m.fresh(&x);
                assert_eq!(
                    m.full_block::<1>(&[Row { x, y }]),
                    value.abs() <= INPUT_LIMIT
                );
            }
            return;
        }
        None => {}
        _ => {
            eprintln!("expected no arguments or --checkpoint-check");
            std::process::exit(2);
        }
    }
    bench(256, 1024, 64);
    bench(2048, 6144, 64);
}
