//! The paper's admissibility conditions (Section 5.4), computed exactly for one statement shape.
//!
//! * (P1) `D <= J Delta <= D + n` and `n <= D`.
//! * (P2) `3 (L + 3 * 2^{lambda+1} + 1) <= q`, with `L` the adversary's labels.
//! * (P5) `E(2) <= 2^-lambda` and `E(2^{lambda+1}) - E(2) <= 1 - 2^-lambda` for the bound `E` of
//!   Definition B.1, in exact rational arithmetic.
//!
//! (P3) and (P4) are the inverse theorem's conditions (Lemma B.7) and `24 beta^4 < q^3`. They
//! depend on the statement only through `N`. At Table 4 they hold, with the paper's pinned
//! certificate, up to `N = 391,693` ([`crate::params::TABLE4_CERTIFIED_UNKNOWNS`]). This crate
//! enforces that ceiling and does not recompute the certificate.
//!
//! Labels: `L_1` is the G1 elements of a ciphertext plus the generator, `L_2` the G2 elements
//! plus the generator, and `L_T = 2` (the paper's count: `[alpha kappa]_T` and the generator).

use crate::params::{Layout, Params};
use anyhow::{ensure, Result};
use ark_bn254::Fr;
use ark_ff::{BigInteger, PrimeField};
use num_bigint::BigInt;
use num_rational::BigRational;

pub const LAMBDA: u32 = 100;
pub const LABEL_BITS: u32 = 254;

fn big(x: u128) -> BigInt {
    BigInt::from(x)
}

fn q() -> BigInt {
    BigInt::from_bytes_le(num_bigint::Sign::Plus, &Fr::MODULUS.to_bytes_le())
}

fn pow2(e: u32) -> BigInt {
    BigInt::from(1u8) << e
}

fn choose2(x: &BigInt) -> BigInt {
    x * (x - 1u8) / 2u8
}

/// The group elements of a ciphertext for this layout: `(G1, G2)`.
pub fn element_counts(l: &Layout, p: &Params) -> (u128, u128) {
    let n1 = (2 * p.left_legs + 1) as u128 * (l.unknowns as u128 + 1) + l.delta as u128 + l.rem_powers() as u128;
    let right = p.legs() as u128 * (2 * (l.unknowns as u128 + 1) + 1)
        + p.cells() as u128 * (p.quo_chunks + p.rem_chunks) as u128
        + 3 * (p.n() as u128 - 1)
        + 5 * (2 * p.n() as u128 - 1);
    (n1, 2 * right)
}

/// The threshold `theta = (2^20 - 1) / 2^221` of Table 4.
pub fn theta() -> BigRational {
    BigRational::new(pow2(20) - 1u8, pow2(221))
}

/// `E(u)` of Definition B.1.
pub fn bound_e(u: &BigInt, l1: &BigInt, l2: &BigInt, d: usize, p: &Params, th: &BigRational) -> BigRational {
    let lt = big(2);
    let l = l1 + l2 + &lt;
    let qq = q();
    let eps = BigRational::new(big(3 * d as u128 + 2 * p.n() as u128 + 2 * p.left_legs as u128 + 67), &qq - big(d as u128));
    let n_cmp = u * &l + u * (u + 1u8) / 2u8;
    let n_free = pow2(LABEL_BITS) - &l - big(3) * pow2(LAMBDA + 1) - 1u8;
    let r = |x: BigInt| BigRational::from_integer(x);
    let l3u = &l + big(3) * u;
    r(choose2(l1) + choose2(l2) + choose2(&lt) + &l) * &eps
        + r(n_cmp) * (th + &eps)
        + r(choose2(&l3u) + &l3u) * &eps
        + r(big(8) * u + 8u8) * &eps
        + BigRational::new(big(2) * &l + big(4) * u + pow2(LAMBDA + 2), n_free)
        + BigRational::new(big(4) * u, pow2(126))
        + BigRational::new(big(1), pow2(128))
}

#[derive(Clone, Debug)]
pub struct Report {
    pub p1: bool,
    pub p2: bool,
    pub p5_first: bool,
    pub p5_second: bool,
}

impl Report {
    pub fn all(&self) -> bool {
        self.p1 && self.p2 && self.p5_first && self.p5_second
    }
}

/// Evaluate (P1), (P2) and (P5) for a layout.
pub fn report(l: &Layout, p: &Params) -> Report {
    let d = l.points;
    let jd = p.quo_chunks * l.delta;
    let p1 = d <= jd && jd <= d + p.n() && p.n() <= d;
    let (g1, g2) = element_counts(l, p);
    let (l1, l2) = (big(g1 + 1), big(g2 + 1));
    let labels = &l1 + &l2 + 2u8;
    let p2 = big(3) * (labels + big(3) * pow2(LAMBDA + 1) + 1u8) <= q();
    let th = theta();
    let e2 = bound_e(&big(2), &l1, &l2, d, p, &th);
    let eb = bound_e(&pow2(LAMBDA + 1), &l1, &l2, d, p, &th);
    let lam = BigRational::new(big(1), pow2(LAMBDA));
    let p5_first = e2 <= lam;
    let p5_second = eb - e2 <= BigRational::from_integer(big(1)) - lam;
    Report { p1, p2, p5_first, p5_second }
}

/// Refuse a layout that fails (P1), (P2) or (P5).
pub fn ensure_admissible(l: &Layout, p: &Params) -> Result<()> {
    let r = report(l, p);
    ensure!(r.all(), "parameters are not admissible for this statement: {r:?}");
    Ok(())
}
