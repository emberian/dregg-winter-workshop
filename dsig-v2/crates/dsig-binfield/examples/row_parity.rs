//! Stream integer parity constraints for a synthetic 30 × 456 row projection.
//! Fixed test coins only. Carries stay private. No lattice proof is produced.
use dsig_binfield::{BinExt as E, GF2_64 as K};
use dsig_field::rng::SplitMix64;
use std::time::Instant;

const ROWS: usize = 30;
const COLS: usize = 456;

// [X^63](a*x mod X^64+X^4+X^3+X+1) is the parity of x & mask(a).
// Only unreduced degrees 63, 123, 124 and 126 contribute.
fn mask(a: K) -> u64 {
    let b = a.0.reverse_bits();
    b ^ (b << 60) ^ (b << 61) ^ (b << 63)
}

fn dot(a: E, b: E) -> K {
    let mut sum = K::ZERO;
    for i in 0..5 {
        sum += a.0[i] * b.0[i];
    }
    sum
}

fn random(rng: &mut SplitMix64) -> E {
    E(std::array::from_fn(|_| K(rng.next_u64())))
}

fn main() {
    for i in 0..64 {
        for j in 0..64 {
            let a = K(1 << i);
            let b = K(1 << j);
            assert_eq!((mask(a) >> j) & 1, (a * b).0 >> 63);
        }
    }
    let mut rng = SplitMix64::new(717);
    let data: Vec<_> = (0..COLS * ROWS).map(|_| rng.next_u64()).collect();
    let lambda: [E; ROWS] = std::array::from_fn(|_| random(&mut rng));
    let y: Vec<_> = data
        .chunks_exact(ROWS)
        .map(|column| {
            column
                .iter()
                .zip(&lambda)
                .fold(E::ZERO, |s, (&x, &w)| s + w.mul_gf64(K(x)))
        })
        .collect();

    exact(&data, &lambda, &y, &mut rng);
    for trials in [160, 256] {
        let start = Instant::now();
        let mut max_carry = 0;
        let mut changed = 0;
        for _ in 0..trials {
            let mut lhs = 0u32;
            let mut rhs = K::ZERO;
            for (i, (column, &claim)) in data.chunks_exact(ROWS).zip(&y).enumerate() {
                let r = random(&mut rng);
                rhs += dot(claim, r);
                if i == 0 {
                    changed += (dot(E::ONE, r).0 >> 63) as usize;
                }
                for (&x, &weight) in column.iter().zip(&lambda) {
                    lhs += (x & mask(dot(weight, r))).count_ones();
                }
            }
            let carry = lhs >> 1;
            assert_eq!(lhs, 2 * carry + (rhs.0 >> 63) as u32);
            max_carry = max_carry.max(carry);
        }
        assert!(max_carry < (1 << 19) && changed > 0);
        println!(
            "{trials} checks in {:?}, {} private carry bits, {changed} changed parities for one changed output bit",
            start.elapsed(),
            19 * trials
        );
    }
}

// The terminal scalar is sum_ij lambda_i * w_j * F_ij. For each limb
// check bit 63 after multiplying by X^k for k=0..63. These functionals
// are a basis: the map is triangular in descending coefficient order.
fn exact(data: &[u64], lambda: &[E; ROWS], y: &[E], rng: &mut SplitMix64) {
    let w: Vec<_> = (0..COLS).map(|_| random(rng)).collect();
    let sigma = y.iter().zip(&w).fold(E::ZERO, |s, (&a, &b)| s + a * b);
    let start = Instant::now();
    let mut counts = [[0u32; 64]; 5];
    for (column, &weight) in data.chunks_exact(ROWS).zip(&w) {
        for (&x, &a) in column.iter().zip(lambda) {
            for (row, mut limb) in counts.iter_mut().zip((a * weight).0) {
                for count in row {
                    *count += (x & mask(limb)).count_ones();
                    limb = K((limb.0 << 1) ^ (0x1b * (limb.0 >> 63)));
                }
            }
        }
    }
    let check = |s: E| {
        counts.iter().zip(s.0).all(|(row, mut limb)| {
            row.iter().all(|&n| {
                let bit = (limb.0 >> 63) as u32;
                limb = limb * K::X;
                n / 2 < 1 << 19 && n == 2 * (n / 2) + bit
            })
        })
    };
    assert!(check(sigma));
    println!(
        "320 exact scalar checks in {:?}, 6080 private carry bits",
        start.elapsed()
    );
    for i in 0..320 {
        assert!(!check(sigma + E::basis(i)));
    }
}
