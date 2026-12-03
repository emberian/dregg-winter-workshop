// SPDX-License-Identifier: Apache-2.0 OR MIT
//! All-prime 8-bit Ozaki-II moduli (`PRIMES18`, `PRIMES9_Q28`), Barrett reduction, and
//! `GL_r(F_p)` invertibility test re-exported from `hfhss-wire`.

pub use hfhss_wire::fp61::{
    is_prime_u32, Prime, NUM_PLANES, PRIMES18, PRIMES9_Q28, P_MIN,
};
pub use hfhss_wire::pouw::is_invertible;
