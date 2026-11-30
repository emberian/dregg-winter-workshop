//! Parameters of the scheme (Praxis, Section 5.1 and Table 4) and the layout they give a
//! statement of a given shape.

use crate::bqs::Shape;
use anyhow::{ensure, Result};
use ark_bn254::Fr;
use ark_ff::{BigInteger, Field, One, PrimeField};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Params {
    /// `d_R`, the degree of `R_q = F_q[Y]/(Y^{d_R} + 1)`.
    pub ring_degree: usize,
    /// `k`, the rows of the MSIS matrix.
    pub rows: usize,
    /// `K_1`, the left legs.
    pub left_legs: usize,
    /// `K_2`, the right legs of each kind (E, O, V).
    pub right_legs: usize,
    /// `c_0`, with `T^n - c_0` irreducible over `F_q`.
    pub c0: u64,
    /// `g`, the range of each secret integer.
    pub g: u64,
    /// `J`, the chunks of the quotient powers.
    pub quo_chunks: usize,
    /// `J'`, the chunks of the remainder powers.
    pub rem_chunks: usize,
}

/// The largest number of unknowns the paper's pinned admissibility certificate covers at the
/// Table 4 parameters (the probe's search over `N` with that certificate's exact checker:
/// every clause holds up to 391,693 and one fails at 391,694). A larger statement needs a new
/// certificate; [`Params::table4`] refuses it.
pub const TABLE4_CERTIFIED_UNKNOWNS: usize = 391_693;

impl Params {
    /// Table 4 of the paper, `lambda = 100`.
    pub fn table4() -> Self {
        Params {
            ring_degree: 64,
            rows: 71,
            left_legs: 192,
            right_legs: 12,
            c0: 5,
            g: 1_736_375_024_658_487,
            quo_chunks: 11,
            rem_chunks: 11,
        }
    }

    /// Functional-test parameters. They give no security at all.
    pub fn insecure_toy() -> Self {
        Params { ring_degree: 2, rows: 1, left_legs: 2, right_legs: 1, c0: 5, g: 1000, quo_chunks: 2, rem_chunks: 1 }
    }

    /// `n = (k + 1) d_R`, the number of forms.
    pub fn n(&self) -> usize {
        (self.rows + 1) * self.ring_degree
    }
    pub fn legs(&self) -> usize {
        3 * self.right_legs
    }
    pub fn cells(&self) -> usize {
        self.left_legs * self.legs()
    }
    /// Kind of a right leg: 0 = E, 1 = O, 2 = V.
    pub fn kind(&self, leg: usize) -> usize {
        leg / self.right_legs
    }
    /// `k_leg = 2 K_1 k_2`, plus one for kind O.
    pub fn leg_exponent(&self, leg: usize) -> usize {
        2 * self.left_legs * (leg % self.right_legs) + (self.kind(leg) == 1) as usize
    }
    /// The copy exponent `k_c = 2 k_1 + k_leg` of cell `(k1, leg)`.
    pub fn cell_exponent(&self, k1: usize, leg: usize) -> usize {
        2 * k1 + self.leg_exponent(leg)
    }
    /// `omega = c_0^{(q-1)/n}`, of order `n`.
    pub fn omega(&self) -> Fr {
        Fr::from(self.c0).pow(qm1_div(self.n() as u64).0)
    }

    pub fn validate(&self) -> Result<()> {
        let d = self.ring_degree;
        ensure!(d.is_power_of_two() && d >= 2 && d <= 1 << 12, "ring degree must be a power of two in [2, 4096]");
        ensure!(self.rows >= 1 && self.rows <= 1 << 12, "rows");
        let n = self.n();
        ensure!(n % 2 == 0, "n must be even");
        ensure!(self.left_legs >= 1 && self.right_legs >= 1, "legs");
        ensure!(self.left_legs * self.right_legs == n / 2, "K1 K2 must equal n / 2");
        ensure!(qm1_div(2 * d as u64).1 && qm1_div(n as u64).1, "2 d_R and n must divide q - 1");
        ensure!(self.g >= 1 && self.g < 1 << 62, "range g");
        ensure!(self.quo_chunks >= 1 && self.rem_chunks >= 1 && self.quo_chunks <= n, "chunks");
        // T^n - c0 is irreducible iff c0 is not an r-th power for each prime r | n (and
        // q = 1 mod 4 when 4 | n, which holds for BN254).
        let c0 = Fr::from(self.c0);
        ensure!(c0 != Fr::from(0u64), "c0");
        let mut m = n;
        let mut r = 2;
        while m > 1 {
            if m % r == 0 {
                ensure!(c0.pow(qm1_div(r as u64).0) != Fr::one(), "T^n - c0 is reducible: c0 is a {r}-th power");
                while m % r == 0 {
                    m /= r;
                }
            }
            r += 1;
        }
        let omega = self.omega();
        ensure!(omega.pow([(n / 2) as u64]) == -Fr::one(), "omega^(n/2) must be -1");
        Ok(())
    }

    /// Refuse a statement the parameters do not cover. For Table 4 that is the certificate's
    /// reach; for any parameters, the search bound must satisfy `2 B + 1 < q`.
    pub fn admit(&self, shape: &Shape) -> Result<()> {
        self.validate()?;
        if *self == Params::table4() {
            ensure!(
                shape.unknowns <= TABLE4_CERTIFIED_UNKNOWNS,
                "N = {} exceeds the {} unknowns the Table 4 certificate covers",
                shape.unknowns,
                TABLE4_CERTIFIED_UNKNOWNS
            );
        }
        let b = (shape.unknowns as u128 + 1) * (self.g as u128 + 1);
        ensure!(b < 1u128 << 120, "search bound 2B + 1 must be far below q");
        Ok(())
    }
}

/// `((q - 1) / r, r | q - 1)` as limbs.
fn qm1_div(r: u64) -> ([u64; 4], bool) {
    let mut qm1 = Fr::MODULUS;
    qm1.sub_with_borrow(&ark_ff::BigInt::from(1u64));
    // Long division of the 4-limb q - 1 by a u64.
    let mut out = [0u64; 4];
    let mut rem: u128 = 0;
    for i in (0..4).rev() {
        let cur = (rem << 64) | qm1.0[i] as u128;
        out[i] = (cur / r as u128) as u64;
        rem = cur % r as u128;
    }
    (out, rem == 0)
}

/// The layout of a statement of shape `s` under parameters `p` (Sections 4.4 and 5.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    pub unknowns: usize,
    /// `n_c`, padded with `0 = 0` constraints to a multiple of `J'`.
    pub constraints: usize,
    pub nu: usize,
    /// `D = N + 2 + nu n_c`.
    pub points: usize,
    /// `|H|`, the power-of-two domain holding every evaluation point.
    pub domain: usize,
    /// `Delta`, with `D <= J Delta <= D + n`.
    pub delta: usize,
    /// `Delta' = nu n_c / J'`.
    pub delta_rem: usize,
}

impl Layout {
    pub fn new(s: &Shape, p: &Params) -> Result<Self> {
        p.admit(s)?;
        let nc = if s.constraints == 0 { 0 } else { s.constraints.div_ceil(p.rem_chunks) * p.rem_chunks };
        ensure!(nc > 0 || p.rem_chunks == 1, "J' must be 1 for a system without constraints");
        let nu = s.nu();
        let points = s.unknowns + 2 + nu * nc;
        let domain = points.next_power_of_two();
        ensure!(domain.trailing_zeros() <= 28, "evaluation domain exceeds the 2^28 subgroup of F_q^*");
        let delta = points.div_ceil(p.quo_chunks);
        ensure!(p.quo_chunks * delta <= points + p.n(), "J Delta exceeds D + n");
        Ok(Layout { unknowns: s.unknowns, constraints: nc, nu, points, domain, delta, delta_rem: nu * nc / p.rem_chunks })
    }
    /// Index of the first of `d_0, ..., d_N, rho` (the coset block comes first).
    pub fn base(&self) -> usize {
        self.nu * self.constraints
    }
    /// Remainder powers published: `k < Delta'` with `nu` not dividing `k`.
    pub fn rem_powers(&self) -> usize {
        self.delta_rem - self.delta_rem / self.nu
    }
}

/// Ciphertext size for a shape, counted from the layout: compressed G1 is 32 bytes, G2 64,
/// GT 384 (one element per copy, two copies of the right side).
pub fn ciphertext_bytes(s: &Shape, p: &Params, message_len: usize) -> Result<u128> {
    let l = Layout::new(s, p)?;
    let n1 = (2 * p.left_legs + 1) as u128 * (s.unknowns as u128 + 1)
        + l.delta as u128
        + l.rem_powers() as u128;
    let right = p.legs() as u128 * (2 * (s.unknowns as u128 + 1) + 1)
        + p.cells() as u128 * (p.quo_chunks + p.rem_chunks) as u128
        + 3 * (p.n() as u128 - 1)
        + 5 * (2 * p.n() as u128 - 1);
    Ok(n1 * 32 + 2 * right * 64 + crate::scheme::HEADER_BYTES as u128 + message_len as u128)
}
