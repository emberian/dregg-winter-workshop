//! The public forms, the weights of a witness and its cancellation polynomials (Praxis,
//! Definition 5.1, Section 5.1 and Equation (6)).
//!
//! The forms come from a matrix `M` over `R_q = F_q[Y]/(Y^{d_R} + 1)` with rows `1..=k` and
//! columns `0..=l`, `l = ceil(N / d_R)`, expanded from a seed. Together they are one form
//! `z` with values in `F_{q^n} = F_q[T]/(T^n - c_0)`: coefficient `e = r d_R + s` (`r >= 1`) of
//! `z(w)` is coefficient `Y^s` of `M_{r,0} + sum_j M_{r,j} w_j(Y)`, where `w_j(Y)` packs
//! unknowns `(j-1) d_R + 1 ..= j d_R`; coefficient 0 is `w_0` and `1..d_R` are zero.

use crate::params::Params;
use crate::poly;
use anyhow::{ensure, Result};
use ark_bn254::Fr;
use ark_ff::{BigInt, Field, One, PrimeField, Zero};
use rayon::prelude::*;
use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::Shake256;

/// `H_seed(seed, row, col)`: one ring element, `d` coefficients uniform in `F_q` by rejection.
pub fn matrix_entry(seed: &[u8; 32], row: usize, col: usize, d: usize) -> Vec<Fr> {
    let mut h = Shake256::default();
    h.update(b"witness-enc/v1/H_seed\0");
    h.update(seed);
    h.update(&(row as u64).to_le_bytes());
    h.update(&(col as u64).to_le_bytes());
    let mut xof = h.finalize_xof();
    let mut out = Vec::with_capacity(d);
    let mut buf = [0u8; 32];
    while out.len() < d {
        XofReader::read(&mut xof, &mut buf);
        buf[31] &= 0x3f; // below 2^254
        let limbs: [u64; 4] = std::array::from_fn(|i| u64::from_le_bytes(buf[8 * i..8 * i + 8].try_into().unwrap()));
        if let Some(x) = Fr::from_bigint(BigInt(limbs)) {
            out.push(x);
        }
    }
    out
}

/// The column count `l = ceil(N / d_R)`.
pub fn columns(unknowns: usize, p: &Params) -> usize {
    unknowns.div_ceil(p.ring_degree)
}

/// `z_i[x]` for every wire `i` and each of three points `x`.
pub fn evaluations(seed: &[u8; 32], unknowns: usize, p: &Params, x: [Fr; 3]) -> Vec<[Fr; 3]> {
    let d = p.ring_degree;
    let ell = columns(unknowns, p);
    let row_pow: Vec<[Fr; 3]> = (1..=p.rows).map(|r| x.map(|x| x.pow([(r * d) as u64]))).collect();
    let wrap: [Fr; 3] = x.map(|x| x.pow([d as u64]) + Fr::one());
    let mut out = vec![[Fr::zero(); 3]; ell * d + 1];
    out[0] = [Fr::one(); 3];
    for (r, rp) in row_pow.iter().enumerate() {
        let m = matrix_entry(seed, r + 1, 0, d);
        for k in 0..3 {
            out[0][k] += poly::eval(&m, x[k]) * rp[k];
        }
    }
    out[1..].par_chunks_mut(d).enumerate().for_each(|(col, wires)| {
        for (r, rp) in row_pow.iter().enumerate() {
            let m = matrix_entry(seed, r + 1, col + 1, d);
            // e_t = (M Y^t mod Y^d + 1)(x); e_{t+1} = x e_t - M[d-1-t] (x^d + 1).
            let mut e: [Fr; 3] = x.map(|x| poly::eval(&m, x));
            for (t, wire) in wires.iter_mut().enumerate() {
                for k in 0..3 {
                    wire[k] += e[k] * rp[k];
                    e[k] = x[k] * e[k] - m[d - 1 - t] * wrap[k];
                }
            }
        }
    });
    out.truncate(unknowns + 1);
    out
}

/// The coefficients of `z(w)` in `F_{q^n}`.
pub fn witness_form(seed: &[u8; 32], w: &[u8], p: &Params) -> Vec<Fr> {
    let d = p.ring_degree;
    let unknowns = w.len() - 1;
    let ell = columns(unknowns, p);
    let mut z = vec![Fr::zero(); p.n()];
    z[0] = Fr::from(w[0] as u64);
    z[d..].par_chunks_mut(d).enumerate().for_each(|(r, acc)| {
        let m0 = matrix_entry(seed, r + 1, 0, d);
        for (a, m) in acc.iter_mut().zip(&m0) {
            *a = *m * Fr::from(w[0] as u64);
        }
        for j in 1..=ell {
            let bits: Vec<usize> = (0..d).filter(|t| w.get((j - 1) * d + t + 1) == Some(&1)).collect();
            if bits.is_empty() {
                continue;
            }
            let m = matrix_entry(seed, r + 1, j, d);
            for t in bits {
                // acc += M Y^t mod Y^d + 1.
                for (s, c) in m.iter().enumerate() {
                    if s + t < d {
                        acc[s + t] += c;
                    } else {
                        acc[s + t - d] -= c;
                    }
                }
            }
        }
    });
    z
}

/// The coefficients of `z(w)` for an assignment with arbitrary field values.
pub fn witness_form_field(seed: &[u8; 32], w: &[Fr], p: &Params) -> Vec<Fr> {
    let d = p.ring_degree;
    let ell = columns(w.len() - 1, p);
    let mut z = vec![Fr::zero(); p.n()];
    z[0] = w[0];
    z[d..].par_chunks_mut(d).enumerate().for_each(|(r, acc)| {
        let m0 = matrix_entry(seed, r + 1, 0, d);
        for (a, m) in acc.iter_mut().zip(&m0) {
            *a = *m * w[0];
        }
        for j in 1..=ell {
            let coeffs: Vec<(usize, Fr)> =
                (0..d).filter_map(|t| w.get((j - 1) * d + t + 1).filter(|x| !x.is_zero()).map(|x| (t, *x))).collect();
            if coeffs.is_empty() {
                continue;
            }
            let m = matrix_entry(seed, r + 1, j, d);
            for (t, x) in coeffs {
                for (s, c) in m.iter().enumerate() {
                    if s + t < d {
                        acc[s + t] += *c * x;
                    } else {
                        acc[s + t - d] -= *c * x;
                    }
                }
            }
        }
    });
    z
}

/// The weights of an assignment: `U = z sigma^{n/2-1}(z)`, `V = z sigma^{n/2}(z)` in `F_{q^n}`,
/// and the weight of every cell (index `k1 * legs + leg`).
pub struct Weights {
    pub u: Vec<Fr>,
    pub v: Vec<Fr>,
    pub cells: Vec<Fr>,
}

pub fn weights(z: &[Fr], p: &Params) -> Result<Weights> {
    let n = p.n();
    let omega = p.omega();
    let c0 = Fr::from(p.c0);
    let zm = poly::substitute(z, -omega.inverse().unwrap());
    let zc = poly::substitute(z, -Fr::one());
    let u = poly::reduce(&poly::mul(z, &zm)?, n, c0);
    let v = poly::reduce(&poly::mul(z, &zc)?, n, c0);
    ensure!(v.iter().skip(1).step_by(2).all(Zero::is_zero), "V has an odd coefficient");
    let mut cells = Vec::with_capacity(p.cells());
    for k1 in 0..p.left_legs {
        for leg in 0..p.legs() {
            let e = p.cell_exponent(k1, leg);
            cells.push(if p.kind(leg) == 2 { v[e] } else { u[e] });
        }
    }
    Ok(Weights { u, v, cells })
}

/// The cancellation families in ciphertext order: the three tie families `(a, 0)`, each with
/// `n - 1` bases, then the five cross families, each with `2n - 1`.
pub const TIE: [usize; 3] = [1, 2, 3];
pub const CROSS: [(usize, i8); 5] = [(1, 1), (2, 1), (3, 1), (2, -1), (3, -1)];

/// The eight cancellation polynomials of Equation (6), in the order of [`TIE`] then [`CROSS`].
pub fn cancellation(z: &[Fr], wt: &Weights, p: &Params) -> Result<Vec<Vec<Fr>>> {
    let n = p.n();
    let omega = p.omega();
    let c0 = Fr::from(p.c0);
    let zm = poly::substitute(z, -omega.inverse().unwrap());
    let zc = poly::substitute(z, -Fr::one());
    let zp = poly::substitute(z, -omega);
    // U' and V' weight the cell (k1, leg) by omega^{2 k1}; U'' by (-omega)^{k_leg}.
    let (mut u1, mut v1, mut u2) = (vec![Fr::zero(); n], vec![Fr::zero(); n], vec![Fr::zero(); n]);
    for k1 in 0..p.left_legs {
        let w1 = omega.pow([(2 * k1) as u64]);
        for leg in 0..p.legs() {
            let e = p.cell_exponent(k1, leg);
            let xi = wt.cells[k1 * p.legs() + leg];
            if p.kind(leg) == 2 {
                v1[e] = xi * w1;
            } else {
                u1[e] = xi * w1;
                u2[e] = xi * (-omega).pow([p.leg_exponent(leg) as u64]);
            }
        }
    }
    let (u, v) = (&wt.u, &wt.v);
    let u_neg = poly::substitute(u, -omega);
    let exact = |a: Vec<Fr>| poly::div_binomial_exact(&a, n, c0);
    let x01 = exact(poly::sub(&poly::mul(u, &zc)?, &poly::mul(v, &zm)?))?;
    let x02 = exact(poly::sub(&poly::mul(u, &zp)?, &poly::mul(&u_neg, &zm)?))?;
    let x03 = exact(poly::sub(&poly::mul(v, &zp)?, &poly::mul(&u_neg, &zc)?))?;
    let x1p = poly::sub(&poly::mul(&u1, &zc)?, &poly::mul(&v1, &zm)?);
    let x2p = poly::mul(&u1, &zp)?;
    let x3p = poly::mul(&v1, &zp)?;
    let x2m = poly::scale(&poly::mul(&u2, &zm)?, -Fr::one());
    let x3m = poly::scale(&poly::mul(&u2, &zc)?, -Fr::one());
    Ok(vec![x01, x02, x03, x1p, x2p, x3p, x2m, x3m])
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The recurrence in `evaluations` agrees with evaluating the forms directly.
    #[test]
    fn evaluations_agree_with_the_witness_form() {
        let p = Params { ring_degree: 4, rows: 2, left_legs: 3, right_legs: 2, ..Params::insecure_toy() };
        p.validate().unwrap();
        let seed = [7u8; 32];
        let n_unk = 10;
        let x = [Fr::from(3u64), Fr::from(11u64), -Fr::from(5u64)];
        let ev = evaluations(&seed, n_unk, &p, x);
        // z_i[x] is linear in w: compare with z(e_0 + e_i) - z(e_0) evaluated at x.
        let mut base = vec![0u8; n_unk + 1];
        base[0] = 1;
        let z0 = witness_form(&seed, &base, &p);
        for i in 0..=n_unk {
            let zi = if i == 0 {
                z0.clone()
            } else {
                let mut w = base.clone();
                w[i] = 1;
                poly::sub(&witness_form(&seed, &w, &p), &z0)
            };
            for k in 0..3 {
                assert_eq!(poly::eval(&zi, x[k]), ev[i][k], "wire {i} point {k}");
            }
        }
    }
}
