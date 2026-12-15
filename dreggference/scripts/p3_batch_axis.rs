//! Prove a batch of supplied ordinary-map answers by sumchecking only
//! the child coordinates. All inputs are public. This does not check a PCS.
use p3_binary_field::{Poly64 as K, Poly192 as F};
use p3_keccak::Keccak256Hash;
use p3_symmetric::CryptographicHasher;
use std::{
    io::{Read, Write},
    time::Instant,
};

const Z: F = F::new([K::new(0); 3]);
const I: F = F::new([K::new(1), K::new(0), K::new(0)]);
const D: usize = 46;
fn at(i: usize) -> F {
    F::new([K::new(i as u64), K::new(0), K::new(0)])
}
fn field(b: &[u8]) -> F {
    F::new(std::array::from_fn(|i| {
        K::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap())
    }))
}
fn hash(b: &[u8]) -> [u8; 32] {
    Keccak256Hash.hash_slice(b)
}
fn pair(a: &[F], b: &[F], x: F) -> Vec<F> {
    a.iter().zip(b).map(|(&a, &b)| a + x * (a + b)).collect()
}
fn packed(x: F, basis: &[u8]) -> [u8; 32] {
    let mut out = [0; 32];
    for (i, w) in x.coefficients().iter().enumerate() {
        let mut bits = w.to_bits();
        while bits != 0 {
            let offset = (i * 64 + bits.trailing_zeros() as usize) * 32;
            for j in 0..32 {
                out[j] ^= basis[offset + j]
            }
            bits &= bits - 1;
        }
    }
    out
}
// Nodes are distinct polynomial-basis words. At distance k the
// denominator is the XOR of node indices, not the integer k.
fn interpolate(mut y: [F; D + 1]) -> [F; D + 1] {
    let inv: [F; 64] = std::array::from_fn(|i| at(i).invert_or_zero());
    for k in 1..=D {
        for j in (k..=D).rev() {
            y[j] = (y[j] + y[j - 1]) * inv[j ^ (j - k)];
        }
    }
    for k in (0..D).rev() {
        for j in k..D {
            y[j] += at(k) * y[j + 1]
        }
    }
    y
}
fn main() {
    // Internal test driver format. No caller-selected gates reach the EVM.
    let mut input = vec![];
    std::io::stdin().read_to_end(&mut input).unwrap();
    let mut data = input.as_slice();
    let mut take = |n| {
        let (part, rest) = data.split_at(n);
        data = rest;
        part
    };
    let mut num = || u32::from_be_bytes(take(4).try_into().unwrap()) as usize;
    let (n, c, m, count) = (num(), num(), num(), num());
    assert!([2, 4, 8, 16].contains(&n));
    let program: Vec<_> = take(count * 4)
        .chunks_exact(4)
        .map(|op| {
            let w = u32::from_be_bytes(op.try_into().unwrap()) as usize;
            (w >> 31, (w >> 16) & 32767, w & 32767)
        })
        .collect();
    let basis = take(192 * 32);
    let mut state: [u8; 32] = take(32).try_into().unwrap();
    let beta = field(&state);
    let start = Instant::now();
    let mut table: Vec<Vec<F>> = (0..n)
        .map(|_| {
            let mut row: Vec<F> = take(92 * 24).chunks_exact(24).map(field).collect();
            let matrix = row.pop().unwrap();
            row[90] = matrix + beta * row[90];
            row
        })
        .collect();
    assert!(data.is_empty());
    let eval = |x: &[F]| {
        let mut regs = Vec::with_capacity(92 + count);
        regs.extend([Z, I]);
        regs.extend_from_slice(&x[..90]);
        for &(product, a, b) in &program {
            regs.push(if product == 1 {
                regs[a] * regs[b]
            } else {
                regs[a] + regs[b]
            });
        }
        regs[m] + beta * regs[c] + x[90]
    };
    let mut rho = vec![];
    for _ in 0..n.ilog2() {
        state = hash(&state);
        rho.push(field(&state))
    }
    let mut outputs = Vec::new();
    let mut claim = Z;
    for i in 0..rho.len() {
        let pairs = table.chunks_exact(2);
        let mut y = [Z; D + 1];
        for (j, p) in pairs.enumerate() {
            let weight = rho[i + 1..]
                .iter()
                .enumerate()
                .fold(I, |w, (k, &t)| if (j >> k) & 1 == 1 { w * t } else { w });
            for (node, v) in y.iter_mut().enumerate() {
                *v += weight * eval(&pair(&p[0], &p[1], at(node)));
            }
        }
        assert_eq!(claim, y[0] + rho[i] * y[1]);
        let coeff = interpolate(y);
        let mut round = state.to_vec();
        for x in coeff {
            round.extend(packed(x, basis))
        }
        outputs.extend_from_slice(&round[32..]);
        state = hash(&round);
        let r = field(&state);
        claim = coeff.iter().rev().fold(Z, |v, &x| x + r * v);
        table = table
            .chunks_exact(2)
            .map(|p| pair(&p[0], &p[1], r))
            .collect();
    }
    assert_eq!(claim, eval(&table[0]));
    eprintln!(
        "axis n={n} prover {:.3} ms",
        start.elapsed().as_secs_f64() * 1e3
    );
    std::io::stdout().write_all(&outputs).unwrap();
}
