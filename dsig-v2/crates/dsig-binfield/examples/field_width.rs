//! Bench only: what the challenge field's width costs the prover's field kernels. Not a protocol.
//!
//! `E_N = GF(2^64)[Y] / (f_N)` for `N = 3, 4, 5` words (192, 256, 320 bits), all multiplied the way
//! [`dsig_binfield::BinExt`] is: the `N (N + 1) / 2` carryless products of one-level all-pairs
//! Karatsuba (`a_i b_i` and `(a_i + a_j)(b_i + b_j)`: 6, 10 and 15), the `Y^N` fold in `u128`, then
//! each coefficient modulo `X^64 + X^4 + X^3 + X + 1`; dot products reduce once at the end. Moduli:
//! `Y^3 + Y + 1` and `Y^5 + Y^2 + 1` (irreducible over `GF(2)`, degree prime to 64), and for
//! `N = 4`, where no quartic over `GF(2)` stays irreducible, the first `Y^4 + Y^3 + c` (`c` a small
//! polynomial in `X`) found irreducible at start (no root or quadratic factor: `gcd(Y^(q^2) - Y, f)
//! = 1`, `q = 2^64`); its fold costs a reduction and a product per high coefficient unless `c = X`.
//!
//! Kernels, one thread, at the sizes of a BLAKE3 `2^16` proof's tables (best of `REPS`), each with
//! nanoseconds and user instructions per element:
//! * `dot`: `sum a_i b_i` (the sum-check rounds' eq-weighed products);
//! * `fold`: `lo + r (lo + hi)` reduced per element (the table folds after each challenge);
//! * `dot64`: `sum a_i s_i`, `s_i` in `GF(2^64)` (the opening's products by committed words);
//! * `bytes`: per 64-bit word, the sum of eight byte-table entries (the zerocheck's word passes);
//! * `stream`: the sum of a table (bytes moved per element).
//!
//! The production `BinExt` kernels (`ext::dot`, `ext::fold_slice`, `ext::dot_gf64`, SIMD backends)
//! are timed beside `N = 5`, so the generic code's ratios can be read against what ships.
//!
//! `cargo run --release -p dsig-binfield --example field_width` (`FIELD_WIDTH_LOG=22` table size).

use std::time::Instant;

use dsig_binfield::clmul::clmul_u64;
use dsig_binfield::gf64::reduce128;
use dsig_binfield::{BinExt, GF2_64};
use dsig_field::traffic::instructions;

const REPS: usize = 3;

/// `Y^N = Y^t1 + c`, `c` in `GF(2^64)` a polynomial in `X` of small degree (bits of `c`).
#[derive(Clone, Copy)]
struct Modulus {
    t1: usize,
    c: u64,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct E<const N: usize>([u64; N]);

/// The cross terms of one-level all-pairs Karatsuba, written out per width so each is unrolled.
macro_rules! karatsuba {
    ($a:expr, $b:expr, $acc:expr, $n:literal, [$(($i:literal, $j:literal)),*]) => {{
        let (a, b): (&[u64], &[u64]) = ($a, $b);
        let d: [u128; $n] = core::array::from_fn(|i| clmul_u64(a[i], b[i]));
        for i in 0..$n {
            $acc[2 * i] ^= d[i];
        }
        $( $acc[$i + $j] ^= clmul_u64(a[$i] ^ a[$j], b[$i] ^ b[$j]) ^ d[$i] ^ d[$j]; )*
    }};
}

#[inline(always)]
fn acc_mul<const N: usize>(a: &E<N>, b: &E<N>, acc: &mut [u128; 9]) {
    match N {
        3 => karatsuba!(&a.0[..], &b.0[..], acc, 3, [(0, 1), (0, 2), (1, 2)]),
        4 => karatsuba!(&a.0[..], &b.0[..], acc, 4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]),
        5 => karatsuba!(&a.0[..], &b.0[..], acc, 5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]),
        _ => unreachable!("widths 3, 4, 5"),
    }
}

#[inline(always)]
fn acc_mul64<const N: usize>(a: &E<N>, s: u64, acc: &mut [u128; 9]) {
    for i in 0..N {
        acc[i] ^= clmul_u64(a.0[i], s);
    }
}

#[inline(always)]
fn reduce<const N: usize>(mut acc: [u128; 9], m: Modulus) -> E<N> {
    for k in (N..2 * N - 1).rev() {
        let h = acc[k];
        acc[k - N + m.t1] ^= h;
        acc[k - N] ^= match m.c {
            1 => h,
            // `X h`: `h` is at most 127 bits, so the shift stays inside the `u128`.
            2 => h << 1,
            c => clmul_u64(reduce128(h), c),
        };
    }
    E(core::array::from_fn(|i| reduce128(acc[i])))
}

#[inline(always)]
fn mul<const N: usize>(a: &E<N>, b: &E<N>, m: Modulus) -> E<N> {
    let mut acc = [0u128; 9];
    acc_mul(a, b, &mut acc);
    reduce(acc, m)
}

fn xor<const N: usize>(a: &E<N>, b: &E<N>) -> E<N> {
    E(core::array::from_fn(|i| a.0[i] ^ b.0[i]))
}

/// `f = Y^4 + Y^t1 + c` is irreducible over `GF(2^64)`: no factor of degree 1 or 2.
fn quartic_irreducible(m: Modulus) -> bool {
    // Y^(q^2) mod f by 128 squarings of Y.
    let mut y = E::<4>([0, 1, 0, 0]);
    for _ in 0..128 {
        y = mul(&y, &y, m);
    }
    let mut r: Vec<GF2_64> = y.0.iter().map(|&w| GF2_64(w)).collect();
    r[1] = GF2_64(r[1].0 ^ 1);
    let mut f = vec![GF2_64(m.c), GF2_64(0), GF2_64(0), GF2_64(0), GF2_64(1)];
    f[m.t1] = GF2_64(f[m.t1].0 ^ 1);
    let trim = |p: &mut Vec<GF2_64>| {
        while p.last().is_some_and(|x| x.0 == 0) {
            p.pop();
        }
    };
    trim(&mut r);
    // Euclid over GF(2^64)[Y]: the gcd has degree 0.
    while !r.is_empty() {
        while f.len() >= r.len() {
            let q = f[f.len() - 1] * r[r.len() - 1].inverse();
            let shift = f.len() - r.len();
            for (i, &x) in r.iter().enumerate() {
                f[shift + i] = GF2_64(f[shift + i].0 ^ (q * x).0);
            }
            trim(&mut f);
            if f.is_empty() {
                break;
            }
        }
        core::mem::swap(&mut f, &mut r);
    }
    f.len() == 1
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^ (z >> 31)
    }
}

/// Best of `REPS` runs of `f`: nanoseconds and user instructions per element.
fn time(elems: usize, mut f: impl FnMut() -> u64) -> (f64, f64) {
    let mut best = (f64::MAX, f64::MAX);
    let mut sink = 0u64;
    for _ in 0..REPS {
        let (t, i) = (Instant::now(), instructions());
        sink ^= f();
        let ns = t.elapsed().as_nanos() as f64 / elems as f64;
        let ins = (instructions() - i) as f64 / elems as f64;
        if ns < best.0 {
            best = (ns, ins);
        }
    }
    std::hint::black_box(sink);
    best
}

fn kernels<const N: usize>(m: Modulus, log: usize) -> Vec<(&'static str, (f64, f64))> {
    let n = 1usize << log;
    let mut rng = Rng(N as u64);
    let mut rand = || E::<N>(core::array::from_fn(|_| rng.next()));
    let a: Vec<E<N>> = (0..n).map(|_| rand()).collect();
    let b: Vec<E<N>> = (0..n).map(|_| rand()).collect();
    let s: Vec<u64> = (0..n).map(|i| (i as u64).wrapping_mul(0x9E3779B97F4A7C15)).collect();
    let r = rand();
    let tables: Vec<[E<N>; 256]> = (0..8).map(|_| core::array::from_fn(|_| rand())).collect();
    let mut dst = vec![E::<N>([0; N]); n / 2];
    let mut out = Vec::new();
    out.push(("dot", time(n, || {
        let mut acc = [0u128; 9];
        for (x, y) in a.iter().zip(&b) {
            acc_mul(x, y, &mut acc);
        }
        reduce::<N>(acc, m).0[0]
    })));
    out.push(("fold", time(n / 2, || {
        for (d, p) in dst.iter_mut().zip(a.chunks_exact(2)) {
            *d = xor(&p[0], &mul(&r, &xor(&p[0], &p[1]), m));
        }
        dst[0].0[0]
    })));
    out.push(("dot64", time(n, || {
        let mut acc = [0u128; 9];
        for (x, &y) in a.iter().zip(&s) {
            acc_mul64(x, y, &mut acc);
        }
        reduce::<N>(acc, m).0[0]
    })));
    out.push(("bytes", time(n, || {
        let mut acc = E::<N>([0; N]);
        for &w in &s {
            for (k, t) in tables.iter().enumerate() {
                acc = xor(&acc, &t[(w >> (8 * k)) as usize & 255]);
            }
        }
        acc.0[0]
    })));
    out.push(("stream", time(n, || a.iter().fold(E::<N>([0; N]), |x, y| xor(&x, y)).0[0])));
    out
}

fn production(log: usize) -> Vec<(&'static str, (f64, f64))> {
    let n = 1usize << log;
    let mut rng = Rng(77);
    let mut rand = || BinExt(core::array::from_fn(|_| GF2_64(rng.next())));
    let a: Vec<BinExt> = (0..n).map(|_| rand()).collect();
    let b: Vec<BinExt> = (0..n).map(|_| rand()).collect();
    let s: Vec<GF2_64> = (0..n).map(|i| GF2_64((i as u64).wrapping_mul(0x9E3779B97F4A7C15))).collect();
    let r = rand();
    let mut dst = vec![BinExt::ZERO; n / 2];
    vec![
        ("dot", time(n, || dsig_binfield::ext::dot(&a, &b).0[0].0)),
        ("fold", time(n / 2, || {
            dsig_binfield::ext::fold_slice(&a, r, &mut dst);
            dst[0].0[0].0
        })),
        ("dot64", time(n, || dsig_binfield::ext::dot_gf64(&a, &s).0[0].0)),
    ]
}

fn main() {
    let log: usize = std::env::var("FIELD_WIDTH_LOG").ok().and_then(|v| v.parse().ok()).unwrap_or(22);
    let m3 = Modulus { t1: 1, c: 1 };
    let m5 = Modulus { t1: 2, c: 1 };
    // `Y^4 + Y + c` is never irreducible (`Y^4 + Y` is additive with kernel `GF(4)`, so its roots
    // lie in `GF(q^2)`), nor is any quartic over `GF(2)` (`GF(16)` is inside `GF(2^64)`).
    let m4 = (2u64..1 << 12).map(|c| Modulus { t1: 3, c }).find(|&m| quartic_irreducible(m));
    let m4_name = match m4 {
        Some(m) => format!("Y^4 + Y^3 + c, c = {:#x} as a polynomial in X (irreducible)", m.c),
        None => "none found below c = 2^12: cost of Y^4 + Y^3 + X only, not a field".to_string(),
    };
    let m4 = m4.unwrap_or(Modulus { t1: 3, c: 2 });
    // The generic N = 5 is the shipped field: check it against BinExt's product.
    let mut rng = Rng(5);
    for _ in 0..64 {
        let x = BinExt(core::array::from_fn(|_| GF2_64(rng.next())));
        let y = BinExt(core::array::from_fn(|_| GF2_64(rng.next())));
        let g = mul(&E::<5>(x.0.map(|w| w.0)), &E::<5>(y.0.map(|w| w.0)), m5);
        assert_eq!(g.0, (x * y).0.map(|w| w.0), "the generic 320-bit product is BinExt's");
    }
    println!("# field_width: 2^{log} elements, one thread, best of {REPS}; ns/elem and user instr/elem");
    println!("# N=4 modulus: {m4_name}");
    let rows = [("192", kernels::<3>(m3, log)), ("256", kernels::<4>(m4, log)), ("320", kernels::<5>(m5, log)), ("320 BinExt", production(log))];
    for (name, ks) in &rows {
        let cells: Vec<String> = ks.iter().map(|(k, (ns, ins))| format!("{k} {ns:.2} ns {ins:.1} i")).collect();
        println!("{name:>10}: {}", cells.join(" | "));
    }
}
