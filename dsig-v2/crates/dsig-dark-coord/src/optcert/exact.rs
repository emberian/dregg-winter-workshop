//! Exact solution of square rational systems by p-adic lifting (Dixon).
//!
//! `A x = b` with `A` integer and `b` rational: one LU factorization of `A` modulo a 61-bit
//! prime, then lifting steps `xₖ = A⁻¹ rₖ mod p`, `rₖ₊₁ = (rₖ − A xₖ) / p` (exact over the
//! integers), so `Σ xₖ pᵏ ≡ A⁻¹ b (mod pᴷ)`. Each entry is recovered by rational
//! reconstruction once `pᴷ` exceeds twice the square of the Hadamard bound, and the result is
//! verified by exact substitution before it is returned. The answer is therefore never wrong;
//! a singular `A` (or one singular modulo every prime tried) gives `None`.
//!
//! This is what replaces Bareiss over the rationals for the backends' final exact step: one
//! `O(m³)` factorization in machine words and `O(m²)` word-sized work per 61 bits of output.

use super::lp::Q;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};

/// The dsig field prime `2^61 − 2^54 + 1`, then two more 61-bit primes for the rare matrix that
/// is singular modulo the first: `2^61 − 1` (Mersenne) and `2^61 − 31` (prime; the largest
/// prime below `2^61 − 1`, checked by `third_modulus_is_prime`).
const PRIMES: [u64; 3] = [dsig_field::fp::P, (1 << 61) - 1, 2305843009213693921];

fn mulmod(a: u64, b: u64, p: u64) -> u64 {
    ((a as u128 * b as u128) % p as u128) as u64
}

fn powmod(mut a: u64, mut e: u64, p: u64) -> u64 {
    let mut r = 1;
    while e > 0 {
        if e & 1 == 1 {
            r = mulmod(r, a, p);
        }
        a = mulmod(a, a, p);
        e >>= 1;
    }
    r
}

fn reduce(v: &BigInt, p: u64) -> u64 {
    v.mod_floor(&BigInt::from(p)).to_u64().expect("residue fits")
}

/// `PA = LU` modulo `p`, stored in place with the row permutation.
struct LuModP {
    p: u64,
    m: usize,
    lu: Vec<u64>,
    perm: Vec<usize>,
    diag_inv: Vec<u64>,
}

impl LuModP {
    fn new(a: &[Vec<BigInt>], p: u64) -> Option<Self> {
        let m = a.len();
        let mut lu: Vec<u64> = a.iter().flat_map(|r| r.iter().map(|v| reduce(v, p))).collect();
        let mut perm: Vec<usize> = (0..m).collect();
        for k in 0..m {
            let piv = (k..m).find(|&i| lu[i * m + k] != 0)?;
            if piv != k {
                for j in 0..m {
                    lu.swap(k * m + j, piv * m + j);
                }
                perm.swap(k, piv);
            }
            let inv = powmod(lu[k * m + k], p - 2, p);
            for i in k + 1..m {
                let f = mulmod(lu[i * m + k], inv, p);
                if f == 0 {
                    continue;
                }
                lu[i * m + k] = f;
                for j in k + 1..m {
                    let t = mulmod(f, lu[k * m + j], p);
                    lu[i * m + j] = (lu[i * m + j] + p - t) % p;
                }
            }
        }
        let diag_inv = (0..m).map(|i| powmod(lu[i * m + i], p - 2, p)).collect();
        Some(Self { p, m, lu, perm, diag_inv })
    }

    fn solve(&self, b: &[u64]) -> Vec<u64> {
        let (p, m) = (self.p, self.m);
        let mut y: Vec<u64> = self.perm.iter().map(|&i| b[i]).collect();
        for i in 0..m {
            for k in 0..i {
                let t = mulmod(self.lu[i * m + k], y[k], p);
                y[i] = (y[i] + p - t) % p;
            }
        }
        for i in (0..m).rev() {
            for k in i + 1..m {
                let t = mulmod(self.lu[i * m + k], y[k], p);
                y[i] = (y[i] + p - t) % p;
            }
            y[i] = mulmod(y[i], self.diag_inv[i], p);
        }
        y
    }
}

/// `n / d ≡ u (mod M)` with `|n|, d ≤ √(M/2)`, if one exists.
fn rational_reconstruct(u: &BigInt, modulus: &BigInt) -> Option<Q> {
    let bound = (modulus >> 1u32).sqrt();
    let (mut r0, mut r1) = (modulus.clone(), u.mod_floor(modulus));
    let (mut t0, mut t1) = (BigInt::zero(), BigInt::one());
    while r1 > bound {
        let qt = &r0 / &r1;
        (r0, r1) = (r1.clone(), &r0 - &qt * &r1);
        (t0, t1) = (t1.clone(), &t0 - &qt * &t1);
    }
    if t1.is_zero() || t1.abs() > bound {
        return None;
    }
    Some(Q::new(r1, t1))
}

/// Statistics of one exact solve.
#[derive(Clone, Debug, Default)]
pub struct SolveStats {
    pub lifting_steps: usize,
    pub max_bits: u64,
}

/// Solve `A x = b` exactly. `a` is `m × m` with integer entries.
pub fn solve(a: &[Vec<BigInt>], b: &[Q]) -> Option<(Vec<Q>, SolveStats)> {
    let m = a.len();
    if !a.iter().all(|r| r.len() == m) || b.len() != m {
        return None;
    }
    if m == 0 {
        return Some((Vec::new(), SolveStats::default()));
    }
    let den = b.iter().fold(BigInt::one(), |l, v| l.lcm(v.denom()));
    let bi: Vec<BigInt> = b.iter().map(|v| (v * Q::from_integer(den.clone())).to_integer()).collect();
    // Hadamard bound on every Cramer numerator and the determinant, in bits: a column of `m`
    // entries below `2^k` has norm below `2^k √m`. Computed from exact bit lengths, so no entry
    // size overflows it.
    let half_log_m = 0.5 * (m as f64).log2();
    let col_bits = |j: usize| -> f64 { a.iter().map(|r| r[j].bits()).max().unwrap_or(0) as f64 + half_log_m };
    let b_bits = bi.iter().map(|v| v.bits()).max().unwrap_or(0) as f64 + half_log_m;
    let hadamard: f64 = (0..m).map(col_bits).sum::<f64>() + b_bits + 1.0;
    let lu = PRIMES.iter().find_map(|&p| LuModP::new(a, p))?;
    // the residual update and the verification touch only the nonzeros
    let sparse: Vec<Vec<(usize, &BigInt)>> = a.iter().map(|r| r.iter().enumerate().filter(|(_, v)| !v.is_zero()).collect()).collect();
    let p = lu.p;
    let pb = BigInt::from(p);
    // pᴷ > 2 H² suffices for reconstruction
    let steps_needed = ((2.0 * hadamard + 2.0) / 60.0).ceil() as usize + 1;
    let mut r = bi.clone();
    let mut acc = vec![BigInt::zero(); m];
    let mut pk = BigInt::one();
    let mut steps = 0;
    let mut next_try = 4.min(steps_needed);
    loop {
        let rm: Vec<u64> = r.iter().map(|v| reduce(v, p)).collect();
        let xk = lu.solve(&rm);
        for i in 0..m {
            acc[i] += &pk * BigInt::from(xk[i]);
        }
        for (i, ri) in r.iter_mut().enumerate() {
            let ax = sparse[i].iter().fold(BigInt::zero(), |s, &(j, aij)| s + aij * BigInt::from(xk[j]));
            let (qt, rem) = (&*ri - ax).div_rem(&pb);
            debug_assert!(rem.is_zero(), "lifting residual divisible by p");
            *ri = qt;
        }
        pk *= &pb;
        steps += 1;
        if steps >= next_try {
            let x: Option<Vec<Q>> = acc.iter().map(|u| rational_reconstruct(u, &pk)).collect();
            if let Some(x) = x {
                let x: Vec<Q> = x.into_iter().map(|v| v / Q::from_integer(den.clone())).collect();
                if verify(&sparse, &x, b) {
                    let max_bits = x.iter().map(super::lp::bits).max().unwrap_or(0);
                    return Some((x, SolveStats { lifting_steps: steps, max_bits }));
                }
            }
            if steps >= steps_needed {
                return None;
            }
            next_try = (next_try * 2).min(steps_needed);
        }
    }
}

/// `A x = b` exactly: `x` over its common denominator `D`, then `Σ aᵢⱼ Nⱼ = bᵢ D` in integers.
fn verify(a: &[Vec<(usize, &BigInt)>], x: &[Q], b: &[Q]) -> bool {
    let d = x.iter().fold(BigInt::one(), |l, v| l.lcm(v.denom()));
    let num: Vec<BigInt> = x.iter().map(|v| v.numer() * (&d / v.denom())).collect();
    a.iter().zip(b).all(|(row, bi)| {
        let s = row.iter().fold(BigInt::zero(), |s, &(j, aij)| s + aij * &num[j]);
        Q::from_integer(s) == bi * Q::from_integer(d.clone())
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::optcert::lp::{q, q_frac};

    fn mat(rows: &[&[i64]]) -> Vec<Vec<BigInt>> {
        rows.iter().map(|r| r.iter().map(|&v| BigInt::from(v)).collect()).collect()
    }

    #[test]
    fn solves_a_small_system_with_fractions() {
        let a = mat(&[&[2, 1], &[1, 3]]);
        let (x, _) = solve(&a, &[q(1), q_frac(1, 2)]).unwrap();
        // 2x + y = 1, x + 3y = 1/2  ->  x = 1/2, y = 0
        assert_eq!(x, vec![q_frac(1, 2), q(0)]);
    }

    #[test]
    fn third_modulus_is_prime() {
        // deterministic Miller–Rabin for n < 3.3e24 with the first 12 prime bases
        let n = PRIMES[2];
        let (mut d, mut r) = (n - 1, 0);
        while d % 2 == 0 {
            d /= 2;
            r += 1;
        }
        for a in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
            let mut x = powmod(a, d, n);
            if x == 1 || x == n - 1 {
                continue;
            }
            let mut witness = true;
            for _ in 0..r - 1 {
                x = mulmod(x, x, n);
                if x == n - 1 {
                    witness = false;
                    break;
                }
            }
            assert!(!witness, "{a} witnesses that {n} is composite");
        }
    }

    #[test]
    fn entries_beyond_f64_range_still_solve() {
        // 2^512 squared overflows f64; the bound is computed from bit lengths
        let big = BigInt::from(1) << 600u32;
        let a = vec![vec![big.clone(), BigInt::from(0)], vec![BigInt::from(1), BigInt::from(1)]];
        let (x, _) = solve(&a, &[q(1), q(1)]).unwrap();
        assert_eq!(x[0], Q::new(BigInt::from(1), big.clone()));
        assert_eq!(x[1], q(1) - Q::new(BigInt::from(1), big));
    }

    #[test]
    fn singular_system_has_no_solution() {
        let a = mat(&[&[1, 2], &[2, 4]]);
        assert!(solve(&a, &[q(1), q(3)]).is_none());
    }

    #[test]
    fn hilbert_like_system_needs_many_lifting_steps() {
        // a 12 × 12 integer matrix with a large determinant: entries (i + 1)^j
        let m = 12;
        let a: Vec<Vec<BigInt>> = (0..m).map(|i| (0..m).map(|j| BigInt::from(i as i64 + 1).pow(j as u32)).collect()).collect();
        let b: Vec<Q> = (0..m).map(|i| q_frac(i as i64 * 7 - 3, 5)).collect();
        let (x, st) = solve(&a, &b).unwrap();
        let sp: Vec<Vec<(usize, &BigInt)>> = a.iter().map(|r| r.iter().enumerate().filter(|(_, v)| !v.is_zero()).collect()).collect();
        assert!(verify(&sp, &x, &b));
        assert!(st.lifting_steps >= 2, "{st:?}");
    }
}
