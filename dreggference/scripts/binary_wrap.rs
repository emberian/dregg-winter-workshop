// Transparent synchronized reduction. Synthetic row data only.
// Compile against the warm dsig-binfield rlib with binary_wrap.py.
use dsig_binfield::{BinExt as E, GF2_64 as K};
use std::io::{self, Read};
use std::time::Instant;
const W: usize = 456;
const R: usize = 32;
const S: usize = 578;
const VARIABLE: [usize; 7] = [55, 194, 246, 298, 350, 402, 454];

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn e(&mut self) -> E {
        E(std::array::from_fn(|_| K(self.next())))
    }
}
fn eq(xs: &[E]) -> Vec<E> {
    let mut v = vec![E::ONE];
    for &x in xs {
        let n = v.len();
        for i in 0..n {
            let y = v[i] * x;
            v[i] ^= y;
            v.push(y);
        }
    }
    v
}
fn dot(x: &[E], y: &[E]) -> E {
    assert_eq!(x.len(), y.len());
    x.iter().zip(y).fold(E::ZERO, |s, (&a, &b)| s ^ a * b)
}
fn powers(x: E, n: usize) -> Vec<E> {
    let mut v = vec![E::ONE];
    for i in 1..n {
        v.push(v[i - 1] * x)
    }
    v
}
// Flip the low two physical row bits into the high two, as in row_lab.
fn index(i: usize, j: usize) -> usize {
    let pair = i ^ ((i & 3) << 3);
    let p = if j < 72 { j } else { j + 56 };
    pair * 512 + (p & 1) * 256 + p / 2
}
fn slot(j: usize) -> usize {
    let i = j / 384;
    (i ^ ((i & 3) << 3)) * W + 72 + 2 * (j % 192) + (j / 192) % 2
}
fn add_bank(dst: &mut [E], coeff: &[E], eta: E) {
    for (i, &v) in coeff.iter().enumerate() {
        let mut p = eta * v;
        for j in 0..5 {
            dst[slot(5 * i + j)] ^= p;
            p = p * E::Y;
        }
    }
}
fn bank_value(f: &[K], b: &[E]) -> E {
    b.iter().enumerate().fold(E::ZERO, |s, (i, &v)| {
        let term = E(std::array::from_fn(|k| f[slot(i * 5 + k)]));
        s ^ v * term
    })
}
fn bits(x: E) -> impl Iterator<Item = usize> {
    x.0.into_iter().enumerate().flat_map(|(i, w)| {
        let mut x = w.0;
        std::iter::from_fn(move || {
            if x == 0 {
                return None;
            }
            let j = x.trailing_zeros();
            x &= x - 1;
            Some(64 * i + j as usize)
        })
    })
}
fn packed(f: &[K], right: &[E], powers: &[E]) -> E {
    let mut lanes = [E::ZERO; 64];
    for (&w, &v) in f.iter().zip(right) {
        let mut a = w.0;
        while a != 0 {
            let i = a.trailing_zeros() as usize;
            a &= a - 1;
            lanes[i] ^= v;
        }
    }
    let mut t = [0u64; 320];
    for (i, &v) in lanes.iter().enumerate() {
        for k in bits(v) {
            t[k] |= 1 << i
        }
    }
    powers
        .iter()
        .zip(t)
        .fold(E::ZERO, |y, (&a, u)| y ^ a.mul_gf64(K(u)))
}
fn fold(v: &mut Vec<E>, x: E) {
    let n = v.len() / 2;
    for i in 0..n {
        v[i] = v[i] ^ (v[i] ^ v[n + i]) * x;
    }
    v.truncate(n);
}
fn main() -> io::Result<()> {
    let mut wire = Vec::new();
    io::stdin().read_to_end(&mut wire)?;
    let mut rd = wire.as_slice();
    let mut take = |n| {
        let (a, b) = rd.split_at(n);
        rd = b;
        a
    };
    let mut u = || u32::from_le_bytes(take(4).try_into().unwrap()) as usize;
    let (n, inputs, gates, queries) = (u(), u(), u(), u());
    assert!(n.is_power_of_two() && n >= 2);
    let ops: Vec<_> = (0..gates).map(|_| (u(), u(), u())).collect();
    let outs: Vec<_> = (0..=S).map(|_| u()).collect();
    let mut field = || E::from_bytes(take(40).try_into().unwrap());
    let tape: Vec<_> = (0..inputs).map(|_| field()).collect();
    let expect: Vec<_> = (0..S).map(|_| field()).collect();
    let mut rng = Rng(0x243f6a8885a308d3);
    let eval = |mut v: Vec<E>| {
        for &(k, a, b) in &ops {
            v.push(if k == 1 { v[a] * v[b] } else { v[a] ^ v[b] });
        }
        outs.iter().map(|&i| v[i]).collect::<Vec<_>>()
    };
    let mut banks = vec![];
    let start = Instant::now();
    for i in 0..n {
        let mut input = tape.clone();
        // Hold every challenge fixed. Replace public values, seven z and V.
        if i > 0 {
            for a in &mut input[319..] {
                *a = rng.e();
            }
        }
        let row = eval(input);
        if i == 0 {
            assert_eq!(&row[1..], expect.as_slice())
        } else {
            assert_eq!(
                (0..S)
                    .filter(|&k| row[1 + k] != expect[k])
                    .collect::<Vec<_>>(),
                VARIABLE
            );
        }
        banks.push(row[1..].to_vec());
    }
    let z = &tape[6 + 243 + 6..6 + 263];
    let right = eq(z);
    let right: Vec<E> = (0..R * W).map(|k| right[index(k / W, k % W)]).collect();
    let (eta, alpha) = (rng.e(), rng.e());
    let ap = powers(alpha, 320);
    let phi: Vec<_> = right
        .iter()
        .map(|&x| bits(x).fold(E::ZERO, |s, i| s ^ ap[i]))
        .collect();
    let weights = eq(&(0..n.ilog2()).map(|_| rng.e()).collect::<Vec<_>>());
    let mut mat = Vec::new();
    let mut f = Vec::new();
    let mut w = Vec::new();
    let mut sigma = E::ZERO;
    for (i, b) in banks.iter().enumerate() {
        let data: Vec<_> = (0..R * W).map(|_| K(rng.next())).collect();
        let mut func = phi.clone();
        add_bank(&mut func, b, eta);
        let claim = packed(&data, &right, &ap) ^ eta * bank_value(&data, b);
        f.extend(data.iter().map(|&x| E::from_gf64(x)));
        w.extend(func.iter().map(|&x| x * weights[i]));
        sigma ^= claim * weights[i];
        mat.push(data);
    }
    assert_eq!(dot(&f, &w), sigma);
    let mut coins = vec![];
    for _ in 0..(5 + n.ilog2()) {
        let size = f.len() / 2;
        let c0 = dot(&f[..size], &w[..size]);
        let c2 = (0..size).fold(E::ZERO, |s, k| {
            s ^ (f[k] ^ f[k + size]) * (w[k] ^ w[k + size])
        });
        let t = rng.e();
        sigma = c0 ^ t * (sigma ^ c2 ^ t * c2);
        coins.push(t);
        fold(&mut f, t);
        fold(&mut w, t);
        assert_eq!(dot(&f, &w), sigma);
    }
    // Top-bit-first folding maps to little-endian eq in reverse coin order.
    coins.reverse();
    let lambda = eq(&coins[..5]);
    let rho = eq(&coins[5..]);
    let p: Vec<_> = weights.iter().zip(&rho).map(|(&x, &y)| x * y).collect();
    let scale = p.iter().fold(E::ZERO, |a, &b| a ^ b);
    let one: Vec<_> = phi.iter().map(|&x| x * scale).collect();
    let mut base: Vec<_> = banks[0].iter().map(|&x| x * scale).collect();
    let finalize = |b: &[E]| {
        let mut x = one.clone();
        add_bank(&mut x, b, eta);
        let mut result = vec![E::ZERO; W];
        for i in 0..R {
            for j in 0..W {
                result[j] ^= lambda[i] * x[i * W + j];
            }
        }
        result
    };
    // A plain same-bank reduction is wrong even for two synchronized provers.
    assert_ne!(dot(&f, &finalize(&base)), sigma);
    for j in VARIABLE {
        base[j] = (0..n).fold(E::ZERO, |s, i| s ^ p[i] * banks[i][j]);
    }
    let folded = finalize(&base);
    assert_eq!(w, folded);
    assert_eq!(dot(&f, &folded), sigma);
    assert_ne!(dot(&f, &folded), sigma ^ E::ONE);
    // Arbitrary column maps over K cover the additive RS maps by linearity.
    for _ in 0..queries {
        let coeff: Vec<_> = (0..W).map(|_| K(rng.next())).collect();
        let y_eval = f
            .iter()
            .zip(&coeff)
            .fold(E::ZERO, |s, (&a, &b)| s ^ a.mul_gf64(b));
        let mut raw = E::ZERO;
        for i in 0..n {
            for k in 0..R {
                let cell = mat[i][k * W..(k + 1) * W]
                    .iter()
                    .zip(&coeff)
                    .fold(K::ZERO, |s, (&a, &b)| s ^ a * b);
                raw ^= (lambda[k] * rho[i]).mul_gf64(cell);
            }
        }
        assert_eq!(raw, y_eval);
    }
    println!(
        "n={n}, q={queries}, exact 578 bank parity, 7 sparse corrections, {} rounds, 1 projection, {} dense column evaluations, {:.3}s",
        coins.len(),
        queries,
        start.elapsed().as_secs_f64()
    );
    Ok(())
}
