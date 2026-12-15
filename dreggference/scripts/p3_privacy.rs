//! Fixed-coin algebraic simulation and coupling checks. No Merkle digests,
//! challenger programming, serialized proof or blockchain acceptance.
use super::*;
use crate::{p3_native_gate as gate, p3_native_wire as wire};
use std::time::Instant;
const N: usize = 65536;
const L: usize = 256;
const EXTRA: usize = 144; // 9216 possible binary corrections

pub struct Tape {
    plan: Plan,
    public: Vec<u64>,
    r: Vec<F>,
    m: Vec<F>,
    draws: Vec<F>,
    indices: Vec<u32>,
    n0: usize,
    n1: usize,
}
pub struct View {
    gates: Vec<F>,
    wire: Vec<F>,
    table: Vec<u64>,
    value: F,
}
fn words(raw: &[u8]) -> Vec<u64> {
    raw.chunks_exact(8)
        .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
        .collect()
}
fn round(s: F, msg: &[F], t: F) -> F {
    let h = msg[1..].iter().rev().fold(Z, |x, &c| c + t * x);
    msg[0] + t * (msg[1..].iter().fold(s, |x, &c| x + c) + t * h)
}
fn read(table: &[u64], v: &[F]) -> F {
    let hi = eq(&v[6..]);
    let lo = eq(&v[..6]);
    assert_eq!(table.len(), hi.len());
    table.iter().zip(hi).fold(Z, |s, (&word, h)| {
        let mut x = word;
        let mut z = Z;
        while x != 0 {
            z += lo[x.trailing_zeros() as usize];
            x &= x - 1;
        }
        s + h * z
    })
}
impl Tape {
    pub fn read(
        plan: &[u8],
        vk: &[u8],
        stmt: &[u8],
        proof: &[u8],
        rate: usize,
        folded: bool,
    ) -> Self {
        let (m, draws, indices, n0, n1) = transcript(plan, vk, stmt, proof, rate, folded).unwrap();
        let mut h = hash(&[vk, stmt, &proof[..32]].concat());
        let r = (0..22)
            .map(|_| {
                h = hash(&h);
                field(&h)
            })
            .collect();
        let plan = Plan::parse(plan).unwrap();
        let report = rank(&plan, &m, &draws, &indices, n0, n1).unwrap();
        // Independently check that the last pair is determined on a real transcript.
        let tape = Self {
            plan,
            public: words(stmt),
            r,
            m,
            draws,
            indices,
            n0,
            n1,
        };
        let f: Vec<_> = proof[32..2840].chunks_exact(24).map(field).collect();
        assert_eq!(f.len(), 117);
        assert_eq!(tape.last(&f[..71], &f[71..114], f[116]), f[114..116]);
        println!(
            "rate={rate}, high={} binary={} observed terminal matched",
            report.high_rank, report.wire_rank
        );
        tape
    }
    // The two unknowns are the final two witness endpoints. The
    // preceding sum uses the delayed public-constant correction.
    fn last(&self, g: &[F], w: &[F], value: F) -> [F; 2] {
        let u = &self.m[..22];
        let gamma = self.m[22];
        let eta = self.m[23];
        let v = &self.m[24..];
        let mut s = Z;
        let mut at = 0;
        for (i, &x) in u.iter().enumerate() {
            let end = at + if i == 0 { 5 } else { 3 };
            s = round(s, &g[at..end], x);
            at = end;
        }
        let (a, b, c) = (g[68], g[69], g[70]);
        let eq = self.r.iter().zip(u).fold(I, |z, (&x, &y)| z * (I + x + y));
        let projected = a + gamma * (b + gamma * c) + eta * (s + eq * (a * b + c));
        let mut sum = w[0] + v[22] * projected;
        let mut scale = v[22];
        for (i, msg) in w[1..].chunks_exact(2).enumerate() {
            sum = round(sum, msg, v[i]);
            scale *= v[i];
        }
        let weight = |x| {
            let mut p = v.to_vec();
            p[21] = x;
            wire::evaluate(&self.plan, &self.public, u, gamma, eta, &p)
        };
        let (constant, w0) = weight(Z);
        let (_, w1) = weight(I);
        sum += scale * constant;
        let t = v[21];
        let det = t * w0 + (I + t) * w1;
        assert_ne!(det, Z);
        let inv = det.invert_or_zero();
        let y0 = (sum * t + w1 * value) * inv;
        let y1 = (sum * (I + t) + w0 * value) * inv;
        assert_eq!(sum, w0 * y0 + w1 * y1);
        assert_eq!(value, y0 + t * (y0 + y1));
        [w0 * y0, (w0 + w1) * (y0 + y1)]
    }
    pub fn sample(&self, seed: [u8; 32]) -> View {
        // Deterministic expansion is only for exercising the sampler.
        // The distribution lemma assumes independent uniform coordinates.
        let mut block = 0u64;
        let mut random = || {
            block += 1;
            hash(&[&seed[..], &block.to_le_bytes()].concat())
        };
        let gates = (0..71).map(|_| field(&random())).collect::<Vec<_>>();
        let mut wire = (0..43).map(|_| field(&random())).collect::<Vec<_>>();
        let table = (0..N / 2)
            .flat_map(|_| words(&random()))
            .collect::<Vec<_>>();
        let value = read(&table, &self.m[24..]);
        let tail = self.last(&gates, &wire, value);
        wire.extend(tail);
        View {
            gates,
            wire,
            table,
            value,
        }
    }
    fn real_wire(&self, table: &[u64]) -> (Vec<F>, F) {
        let mut msgs = vec![];
        let mut coins = std::iter::once(self.m[46]).chain(self.m[24..46].iter().copied());
        let val = wire::prove(
            &self.plan,
            table,
            &self.public,
            &self.m[..22],
            self.m[22],
            self.m[23],
            |msg| {
                msgs.extend_from_slice(msg);
                coins.next().unwrap()
            },
        )
        .unwrap();
        assert_eq!(coins.next(), None);
        (msgs, val)
    }
    fn match_gates(&self, table: &mut [u64], target: &[F]) {
        let gates = self.plan.gates(table, &self.public).unwrap();
        let run = |masks: &[F]| {
            let mut msgs = vec![];
            let mut coins = self.m.iter();
            let abc = gate::prove(&gates, &self.r, masks, |msg| {
                msgs.extend_from_slice(msg);
                *coins.next().unwrap()
            })
            .unwrap();
            msgs.extend(abc);
            msgs
        };
        let mut masks = [Z; 71];
        let init = run(&masks);
        let t = self.m[0];
        let inv = (t * (I + t)).invert_or_zero();
        for j in 0..3 {
            masks[j] = inv * (init[68 + j] + target[68 + j]);
        }
        let shifted = run(&masks);
        for j in 0..68 {
            masks[j + 3] = shifted[j] + target[j];
        }
        assert_eq!(run(&masks), target);
        for (i, x) in masks.into_iter().enumerate() {
            let slot = 65024 + 4 * i;
            table[slot..slot + 3].copy_from_slice(&to_bits(x));
        }
    }
    pub fn check(&self, view: View, witness: Option<&[u8]>) {
        let start = Instant::now();
        let v = &self.m[24..];
        let mut used = self.plan.used_words();
        for i in 0..71 {
            for j in 0..3 {
                used[65024 + 4 * i + j] = true;
            }
        }
        // On public-only samples test the linear map from a fixed all-zero
        // offset. The gate/terminal coupling additionally needs a valid trace.
        let mut trace = vec![0; 2 * N];
        if let Some(raw) = witness {
            trace = self.plan.build(&words(raw)).unwrap();
            self.match_gates(&mut trace, &view.gates);
        }
        let base = trace.clone();
        let h = high(v, &self.draws, &self.indices, self.n0, self.n1);
        let coins: Vec<_> = self.draws[11..15]
            .iter()
            .chain(&self.draws[17..21])
            .copied()
            .collect();
        let l = expand(&eq(&coins));
        let mut diff: Vec<_> = view
            .table
            .iter()
            .zip(&trace)
            .map(|(&x, &y)| K::new(x ^ y))
            .collect();
        // Set the second share to the simulator's and repair the low
        // projection independently on each block's spare X coordinates.
        for i in 0..N {
            diff[i] = diff[i] + diff[N + i];
            diff[N + i] = O;
        }
        for (block, flags) in diff[..N].chunks_exact_mut(L).zip(used.chunks_exact(L)) {
            let free: Vec<_> = (0..L).filter(|&j| !flags[j]).collect();
            let mut a = Vec::new();
            for row in &l {
                let mut line: Vec<_> = free.iter().map(|&i| row[i]).collect();
                line.push(dot(row, block));
                a.push(line);
            }
            let piv = reduce(&mut a);
            assert_eq!(piv.len(), 3);
            for (i, j) in piv.into_iter().enumerate() {
                block[free[j]] += a[i][free.len()];
            }
            assert!(l.iter().all(|r| dot(r, block) == O));
        }
        // Solve all 256 high RHS columns in one elimination. The same
        // right inverse on every column commutes with the low projection.
        let free: Vec<_> = used
            .chunks_exact(L)
            .enumerate()
            .filter_map(|(i, b)| (!b.contains(&true)).then_some(i))
            .collect();
        let width = L + free.len();
        let mut a = Vec::new();
        for row in &h {
            let mut line: Vec<_> = (0..L)
                .map(|j| row[j] + row[L + j])
                .chain(free.iter().map(|&i| row[i]))
                .collect();
            line.extend(measure(row, &diff));
            a.push(line);
        }
        let piv = reduce(&mut a);
        assert_eq!(piv.len(), h.len());
        assert!(piv.iter().all(|&j| j < width));
        for (&p, row) in piv.iter().zip(&a) {
            for (i, &x) in row[width..].iter().enumerate() {
                if p < L {
                    diff[p * L + i] += x;
                    diff[N + p * L + i] += x;
                } else {
                    diff[free[p - L] * L + i] += x;
                }
            }
        }
        // Add a correction from the joint kernel to set the free 43
        // messages. Reconstruct the exact raw trace from the difference.
        for ((x, &v), d) in trace.iter_mut().zip(&view.table).zip(&diff) {
            *x = v ^ d.to_bits();
        }
        let (current, reading) = self.real_wire(&trace);
        assert_eq!(reading, view.value);
        let mut target = [0u64; WIDTH];
        for j in 0..NF {
            target[3 * j..3 * j + 3].copy_from_slice(&to_bits(current[j] + view.wire[j]));
        }
        let f = (0..width).rev().find(|i| !piv.contains(i)).unwrap();
        let x = kernel_row(&a, &piv, f);
        let mut d = x[..L].to_vec();
        d.extend_from_slice(&x[..L]);
        for (&i, &val) in free.iter().zip(&x[L..width]) {
            d[i] += val;
        }
        let sparse = wire_coefficients(&self.plan, &self.m);
        let mut ws = vec![sparse.folded(v)];
        for i in 0..16 {
            ws.push(collapse(&ws[i], v[6 + i]));
        }
        let first = expand(&eq(&coins[..4]));
        let basis = filtered(&d, &ws, v, &first, &sparse).unwrap();
        let coeffs = solve(basis, target);
        let mut low: Vec<Vec<_>> = first.iter().map(|r| r[4..].to_vec()).collect();
        let lp = reduce(&mut low);
        let mut e = vec![O; L];
        let mut k = 0;
        for block in e.chunks_exact_mut(16) {
            for j in 0..12 {
                if lp.contains(&j) {
                    continue;
                }
                let w = K::new(coeffs[k]);
                k += 1;
                block[4 + j] = w;
                for (i, &pivot) in lp.iter().enumerate() {
                    block[4 + pivot] += low[i][j] * w;
                }
            }
            assert!(first.iter().all(|r| dot(r, block) == O));
        }
        assert_eq!(k, EXTRA);
        for (row, &weight) in diff.chunks_exact_mut(L).zip(&d) {
            for (x, &y) in row.iter_mut().zip(&e) {
                *x += weight * y;
            }
        }
        // Verify the dense images, not just the elimination's pivot count.
        assert!(h.iter().all(|r| measure(r, &diff).iter().all(|&x| x == O)));
        for block in diff.chunks_exact(L) {
            assert!(l.iter().all(|r| dot(r, block) == O));
        }
        for ((x, &v), d) in trace.iter_mut().zip(&view.table).zip(&diff) {
            *x = v ^ d.to_bits();
        }
        for i in 0..N {
            if used[i] {
                assert_eq!(trace[i] ^ trace[N + i], base[i] ^ base[N + i]);
            }
        }
        let (w, value) = self.real_wire(&trace);
        assert_eq!(&w[..NF], &view.wire[..NF]);
        assert_eq!(value, view.value);
        let mut altered = trace.clone();
        altered[0] ^= 1;
        assert_ne!(read(&altered, v), view.value);
        if witness.is_some() {
            assert_eq!(w, view.wire);
        }
        println!(
            "matched high={}x256 low=512x3 wires={} gate={} elapsed_ms={:.1}",
            h.len(),
            if witness.is_some() { 45 } else { 43 },
            if witness.is_some() { 71 } else { 0 },
            start.elapsed().as_secs_f64() * 1000.
        );
    }
}

fn dot(x: &[K], y: &[K]) -> K {
    assert_eq!(x.len(), y.len());
    x.iter().zip(y).fold(O, |s, (&a, &b)| s + a * b)
}
fn measure(row: &[K], z: &[K]) -> [K; L] {
    assert_eq!(z.len(), row.len() * L);
    let mut out = [O; L];
    for (&f, b) in row.iter().zip(z.chunks_exact(L)) {
        if f == O {
            continue;
        }
        for (x, &y) in out.iter_mut().zip(b) {
            *x += y * f;
        }
    }
    out
}

// Retain the generator coefficients through panel elimination. The last
// row is a target only. It may never be selected as a pivot.
fn solve(basis: Vec<Col>, target: Col) -> [u64; EXTRA] {
    const LEN: usize = WIDTH + EXTRA;
    assert_eq!(basis.len(), 64 * EXTRA);
    let n = basis.len();
    let mut a = vec![[0u64; LEN]; n + 1];
    for (j, x) in basis.into_iter().enumerate() {
        a[j][..WIDTH].copy_from_slice(&x);
        a[j][WIDTH + j / 64] = 1u64 << (j % 64);
    }
    a[n][..WIDTH].copy_from_slice(&target);
    let mut map = vec![[0u64; LEN]; 256];
    for panel in 0..8 * WIDTH {
        let col = panel / 8;
        let at = panel * 8;
        let code = |x: &[u64; LEN]| ((x[col] >> (panel % 8 * 8)) & 255) as usize;
        let mut valid = [false; 256];
        valid[0] = true;
        let mut keys = vec![0];
        for j in at..n {
            let key = code(&a[j]);
            if valid[key] {
                continue;
            }
            let pos = at + keys.len().ilog2() as usize;
            a.swap(pos, j);
            for q in 0..keys.len() {
                let old = keys[q];
                let new = old ^ key;
                for k in col..LEN {
                    map[new][k] = map[old][k] ^ a[pos][k];
                }
                valid[new] = true;
                keys.push(new);
            }
            if keys.len() == 256 {
                break;
            }
        }
        assert_eq!(keys.len(), 256);
        for row in &mut a[at + 8..] {
            let k = code(row);
            if k != 0 {
                for (x, &v) in row[col..].iter_mut().zip(&map[k][col..]) {
                    *x ^= v;
                }
            }
        }
    }
    assert_eq!(a[n][..WIDTH], [0; WIDTH]);
    a[n][WIDTH..].try_into().unwrap()
}
