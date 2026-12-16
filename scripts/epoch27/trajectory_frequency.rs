//! Evaluate the one-sided finite Z transform of true integer projection
//! errors at a point drawn after the full tables are fixed.
//! Usage: trajectory_frequency MODEL.gguf < public-answer.u32le
#[allow(dead_code)]
#[path = "trajectory_precision.rs"]
mod precision;

use dark_3pc_core::par::par_map;
use dreggference_node::bonsai_engine::BonsaiPtq1Weight;
use std::{
    fs::File,
    io::{Read, Write},
    time::Instant,
};

const T: usize = 64;
const P: u64 = (1 << 31) - 1;
const MODEL: &str = "e0fc5f3d47b9c926d52677d303b19df356a2376614b3e1cb9973865fc04ca431";

struct Table {
    k: usize,
    n: usize,
    a: Vec<i16>,
    error: Vec<i32>,
}

fn commitment(tables: &[Table], answer: &[u32]) -> blake3::Hash {
    let mut h =
        blake3::Hasher::new_derive_key("epoch27/trajectory-frequency/ColMaxNorm7/drop-low-bit/v1");
    h.update(MODEL.as_bytes());
    h.update(&(T as u32).to_le_bytes());
    h.update(&(tables.len() as u32).to_le_bytes());
    for id in answer {
        h.update(&id.to_le_bytes());
    }
    for (i, t) in tables.iter().enumerate() {
        for d in [i, t.k, t.n] {
            h.update(&(d as u32).to_le_bytes());
        }
        assert_eq!((t.a.len(), t.error.len()), (T * t.k, T * t.n));
        // Hash in blocks to avoid one hash call per integer.
        let mut buf = [0u8; 4096];
        for chunk in t.a.chunks(2048) {
            for (part, v) in buf.chunks_exact_mut(2).zip(chunk) {
                part.copy_from_slice(&v.to_le_bytes());
            }
            h.update(&buf[..chunk.len() * 2]);
        }
        for chunk in t.error.chunks(1024) {
            for (part, v) in buf.chunks_exact_mut(4).zip(chunk) {
                part.copy_from_slice(&v.to_le_bytes());
            }
            h.update(&buf[..chunk.len() * 4]);
        }
    }
    h.finalize()
}
fn draw(r: &mut blake3::OutputReader) -> u64 {
    loop {
        let mut b = [0; 4];
        r.fill(&mut b);
        let x = u32::from_le_bytes(b) as u64 & P;
        if x < P {
            return x;
        }
    }
}
fn inverse(z: u64) -> u64 {
    assert!((1..P).contains(&z));
    let mut x = z;
    let mut y = 1;
    let mut e = P - 2;
    while e != 0 {
        if e & 1 == 1 {
            y = y * x % P;
        }
        x = x * x % P;
        e >>= 1;
    }
    assert_eq!(z * y % P, 1);
    y
}

// Row-major Horner evaluation in q=1/z. Integer coefficients are signed.
fn fold<V: Copy + Into<i64>>(a: &[V], n: usize, q: u64) -> Vec<u64> {
    assert_eq!(a.len(), n * T);
    let mut out = vec![0u64; n];
    for row in a.chunks_exact(n).rev() {
        for (v, &a) in out.iter_mut().zip(row) {
            let x = a.into();
            debug_assert!(x.abs() < P as i64);
            *v = (*v * q + (P as i64 + x) as u64) % P;
        }
    }
    out
}

// Independent raw-GGUF route: compare the Z transform of every defect
// against (sum q^t A_t) (W-W'). No packed planes, no floating output.
fn from_weights(w: &BonsaiPtq1Weight, az: &[u64]) -> Vec<u64> {
    let stride = w.k / 128 * 28;
    assert_eq!(w.k, az.len());
    assert_eq!(w.n % 16, 0);
    par_map(w.n / 16, |tile| {
        let size = 16 * stride;
        let bytes = &w.raw_blocks[tile * size..(tile + 1) * size];
        let (tr, sc) = bonsai_model::algebraic::decode_ptq1_0_matrix(bytes, w.k, 16).unwrap();
        std::array::from_fn::<_, 16, _>(|j| {
            let col = &tr[j * w.k..(j + 1) * w.k];
            let scales = &sc[j * (w.k / 128)..(j + 1) * (w.k / 128)];
            let top = scales.iter().copied().fold(0f32, f32::max);
            if top == 0. {
                return 0;
            }
            let mut sum = 0i64;
            for ((a, b), &s) in az.chunks_exact(128).zip(col.chunks_exact(128)).zip(scales) {
                let group = (s as f64 * 127. / top as f64).round() as u32;
                if group & 1 != 0 {
                    // |sum| <= 17408*(P-1) < 2^46.
                    sum += a
                        .iter()
                        .zip(b)
                        .map(|(&x, &w)| x as i64 * w as i64)
                        .sum::<i64>();
                }
            }
            sum.rem_euclid(P as i64) as u64
        })
    })
    .concat()
}

// Return all 64 row checks for a common column challenge.
fn rows(e: &[i32], u: &[u64]) -> [u64; T] {
    std::array::from_fn(|r| {
        let mut sum = 0i128;
        for (&v, &x) in e[r * u.len()..(r + 1) * u.len()].iter().zip(u) {
            sum += v as i128 * x as i128;
        }
        sum.rem_euclid(P as i128) as u64
    })
}
// Small ascending-coefficient polynomials over M31. A fixed row of
// coefficients is evaluated at q=z^{-1}; excluding {0,1} is invariant
// under inversion. GCD with X^(p-1)-1 counts *distinct* nonzero roots.
type Poly = Vec<u64>;
fn trim(f: &mut Poly) {
    while f.last() == Some(&0) {
        f.pop();
    }
}
fn divmod(mut a: Poly, b: &[u64]) -> (Poly, Poly) {
    trim(&mut a);
    let r = inverse(*b.last().unwrap());
    let mut q = vec![0; (a.len() + 1).saturating_sub(b.len())];
    while a.len() >= b.len() {
        let pos = a.len() - b.len();
        let x = r * a.last().unwrap() % P;
        q[pos] = x;
        for (dst, v) in a[pos..].iter_mut().zip(b) {
            *dst = (*dst + (P - x) * v) % P;
        }
        trim(&mut a);
    }
    (q, a)
}
fn gcd(mut a: Poly, mut b: Poly) -> Poly {
    trim(&mut a);
    trim(&mut b);
    while !b.is_empty() {
        let r = divmod(a, &b).1;
        a = b;
        b = r;
    }
    a
}
fn mul(a: &[u64], b: &[u64]) -> Poly {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let mut c = vec![0; a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        for (d, &y) in c[i..].iter_mut().zip(b) {
            *d = (*d + x * y) % P;
        }
    }
    c
}
fn bad_points(mut a: Poly) -> Poly {
    trim(&mut a);
    assert!(!a.is_empty(), "first column must be nonzero");
    let mut x = vec![0, 1];
    let mut b = vec![1];
    let mut e = P - 1;
    while e != 0 {
        if e & 1 != 0 {
            b = divmod(mul(&x, &b), &a).1;
        }
        x = divmod(mul(&x, &x), &a).1;
        e >>= 1;
    }
    if b.is_empty() {
        b.push(0);
    }
    b[0] = (b[0] + P - 1) % P;
    let g = gcd(a, b);
    let (no_dc, rem) = divmod(g.clone(), &[P - 1, 1]);
    if rem.is_empty() {
        no_dc
    } else {
        g
    }
}
fn count_roots(tables: &[Table]) {
    let mut hist = [0usize; T];
    let mut union = vec![1];
    let mut four_bad = 0;
    for t in tables {
        let column = |j: usize| -> Poly {
            t.error
                .chunks_exact(t.n)
                .map(|row| (row[j] as i64).rem_euclid(P as i64) as u64)
                .collect()
        };
        let bad = bad_points(column(0));
        hist[bad.len() - 1] += 1;
        // LCM of square-free factors counts points which kill the first
        // column of at least one matrix, with one q shared by all.
        let common = gcd(union.clone(), bad.clone());
        let (new, rem) = divmod(bad.clone(), &common);
        assert!(rem.is_empty());
        union = mul(&union, &new);
        let joint = (1..4).fold(bad, |g, j| gcd(g, column(j)));
        four_bad += joint.len() - 1;
    }
    let counts: Vec<_> = hist
        .iter()
        .copied()
        .enumerate()
        .filter(|(_, n)| *n != 0)
        .collect();
    println!(
        "one_column_bad_points={counts:?} union={} four_column_bad_sum={four_bad}",
        union.len() - 1
    );
}
#[test]
fn excludes_zero_and_one_and_counts_distinct_roots() {
    let mut poly = vec![1];
    for root in [0, 1, 2, 2, 3, 4, 5, 5, 5, P - 1] {
        poly = mul(&poly, &[(P - root) % P, 1]);
    }
    let g = bad_points(poly);
    assert_eq!(g.len() - 1, 5);
    for x in [2, 3, 4, 5, P - 1] {
        assert!(divmod(g.clone(), &[P - x, 1]).1.is_empty());
    }
    assert_eq!(bad_points(vec![42]).len(), 1);
    let alt = (0..T).map(|i| if i % 2 == 0 { 1 } else { P - 1 }).collect();
    assert_eq!(bad_points(alt).len(), 1);
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut tables = Vec::new();
    let (m, answer) = precision::trace(&mut |i, w, a, e, _| {
        assert_eq!(i, tables.len());
        tables.push(Table {
            k: w.k,
            n: w.n,
            a: a.to_vec(),
            error: e.iter().map(|v| *v as i32).collect(),
        });
    })?;
    assert_eq!(tables.len(), 256);
    let tables = tables; // Freeze before challenge generation.
    let clock = Instant::now();
    let root = commitment(&tables, &answer);
    println!(
        "commit={} commit_s={:.6}",
        root.to_hex(),
        clock.elapsed().as_secs_f64()
    );
    std::io::stdout().flush()?;

    let mut salt = [0u8; 32];
    File::open("/dev/urandom")?.read_exact(&mut salt)?;
    let mut h = blake3::Hasher::new_derive_key("epoch27/trajectory-frequency/verifier/v1");
    h.update(root.as_bytes());
    h.update(&salt);
    let mut xof = h.finalize_xof();
    let z = loop {
        let x = draw(&mut xof);
        if x >= 2 {
            break x;
        }
    };
    let q = inverse(z);
    println!("salt={} z={z} q={q}", blake3::Hash::from(salt).to_hex());

    let mut nz = [0usize; 7];
    let mut timing = [0f64; 4];
    let mut coefficients = 0;
    let mut inputs = 0;
    let mut output = blake3::Hasher::new_derive_key("epoch27/trajectory-frequency/output/v1");
    let weights = m.worker_weights(false, false);
    assert_eq!(weights.len(), tables.len());
    for (t, w) in tables.iter().zip(weights) {
        let u: Vec<u64> = (0..t.n).map(|_| draw(&mut xof)).collect();
        let now = Instant::now();
        let y = fold(&t.error, t.n, q);
        timing[0] += now.elapsed().as_secs_f64();
        let now = Instant::now();
        let az = fold(&t.a, t.k, q);
        timing[1] += now.elapsed().as_secs_f64();
        let now = Instant::now();
        let expected = from_weights(w, &az);
        timing[2] += now.elapsed().as_secs_f64();
        assert_eq!(y, expected);
        for &a in &y {
            output.update(&(a as u32).to_le_bytes());
        }
        let now = Instant::now();
        let checks = rows(&t.error, &u);
        let sum = checks.iter().rev().fold(0u64, |v, &x| (q * v + x) % P);
        let folded = y.iter().zip(&u).fold(0u64, |v, (&a, &x)| (v + a * x) % P);
        assert_eq!(sum, folded);
        timing[3] += now.elapsed().as_secs_f64();
        let at_one = fold(&t.error, t.n, 1);
        nz[0] += t.error.iter().filter(|&&v| v != 0).count();
        nz[1] += y.iter().filter(|&&v| v != 0).count();
        nz[2] += at_one.iter().filter(|&&v| v != 0).count();
        nz[3] += checks.iter().filter(|&&v| v != 0).count();
        nz[4] += (sum != 0) as usize;
        nz[5] += (y[0] != 0) as usize;
        nz[6] += y.iter().any(|&v| v != 0) as usize;
        coefficients += t.n;
        inputs += t.k;
    }
    let alt: [i32; T] = std::array::from_fn(|i| if i % 2 == 0 { 1 } else { -1 });
    let dc = fold(&alt, 1, 1)[0];
    let high = fold(&alt, 1, P - 1)[0];
    let random = fold(&alt, 1, q)[0];
    assert_eq!((dc, high), (0, 64));
    // Adaptive counterexample: knowing the point in advance would let
    // an adversary choose 1-z*q=0 with a nonzero coefficient vector.
    let mut adaptive = [0i32; T];
    adaptive[0] = 1;
    adaptive[1] = -(z as i32);
    assert_eq!(fold(&adaptive, 1, q)[0], 0);
    println!("inputs={inputs} outputs={coefficients} nonzero={nz:?} timing={timing:?} folded_hash={} alternating={dc},{high},{random}",output.finalize().to_hex());
    count_roots(&tables);
    assert_eq!(commitment(&tables, &answer), root);
    println!("recommit=ok");
    Ok(())
}

#[test]
fn commitment_binds_order_and_entries() {
    let mut t: Vec<_> = (0..2)
        .map(|i| Table {
            k: 1,
            n: 1,
            a: vec![1; T],
            error: vec![i; T],
        })
        .collect();
    let ids = [0; T];
    let root = commitment(&t, &ids);
    t.swap(0, 1);
    assert_ne!(root, commitment(&t, &ids));
    t.swap(0, 1);
    t[0].error[T - 1] = 1;
    assert_ne!(root, commitment(&t, &ids));
    t[0].error[T - 1] = 0;
    t[1].a[0] = -1;
    assert_ne!(root, commitment(&t, &ids));
    t[1].a[0] = 1;
    assert_eq!(root, commitment(&t, &ids));
    assert_ne!(root, commitment(&t, &[1; T]));
}
