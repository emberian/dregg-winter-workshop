// SPDX-License-Identifier: AGPL-3.0-or-later
//! C1 v2 parameter profiles (`P_R4096_N4`, `P_R4096_N7`, `P_R4096`, `P_R4096_N2000`, and
//! `D256_DEV` mechanics-only test profile) and stake-weighted committee [`TibeSetup`].
//!
//! Ported self-contained from `pqtr-c1/src/params.rs` (`no_std`/`alloc`-only, `#![forbid(unsafe_code)]`).

use super::gauss::{ln_f64, powi_f64, sqrt_f64};
use super::ibe::KeyBounds;

/// Number of coefficients of `v` sent: one per bit of the 256-bit encapsulated KEM seed.
pub const KEM_MSG_BITS: usize = 256;

/// Canonical wire identifier for a [`C1Params`] profile.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum TibeProfile {
    /// `P-R4096-N4`: `d = 4096, q = 2^61 - 139263`, derived for 4-seat committees (`f = 1`, `Q = 2^36`).
    PR4096N4 = 1,
    /// `P-R4096-N7`: `d = 4096, q = 2^61 - 139263`, derived for 7-seat committees (`f = 2`, `Q = 2^36`).
    PR4096N7 = 2,
    /// `P-R4096`: `d = 4096, q = 2^61 - 139263`, derived for up to 100-seat committees (`f <= 33`, `Q = 2^36`).
    PR4096 = 3,
    /// `P-R4096-N2000`: `d = 4096, q = 2^62 - 65535`, derived for up to 2000-seat committees (`f <= 666`, `Q = 2^30`).
    PR4096N2000 = 4,
    /// Degree-256 test/mechanics profile (`TOY-D256` from `pqtr-c1`). Carries NO security claim;
    /// used strictly for high-batch-count protocol tests.
    D256Test = 0xfe,
}

impl TibeProfile {
    pub const fn params(self) -> C1Params {
        match self {
            Self::PR4096N4 => C1Params::P_R4096_N4,
            Self::PR4096N7 => C1Params::P_R4096_N7,
            Self::PR4096 => C1Params::P_R4096,
            Self::PR4096N2000 => C1Params::P_R4096_N2000,
            Self::D256Test => C1Params::TOY_D256,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::PR4096N4 => "p-r4096-n4",
            Self::PR4096N7 => "p-r4096-n7",
            Self::PR4096 => "p-r4096",
            Self::PR4096N2000 => "p-r4096-n2000",
            Self::D256Test => "d256-test",
        }
    }

    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "p-r4096-n4" | "P-R4096-N4" => Some(Self::PR4096N4),
            "p-r4096-n7" | "P-R4096-N7" => Some(Self::PR4096N7),
            "p-r4096" | "P-R4096" => Some(Self::PR4096),
            "p-r4096-n2000" | "P-R4096-N2000" => Some(Self::PR4096N2000),
            "d256-test" | "TOY-D256" => Some(Self::D256Test),
            _ => None,
        }
    }

    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::PR4096N4),
            2 => Some(Self::PR4096N7),
            3 => Some(Self::PR4096),
            4 => Some(Self::PR4096N2000),
            0xfe => Some(Self::D256Test),
            _ => None,
        }
    }

    /// Select the narrowest security profile covering `(n_seats, f_seats)`.
    pub const fn for_committee(n_seats: usize, f_seats: usize) -> Option<Self> {
        if n_seats == 0 || n_seats >= 2048 || f_seats >= n_seats {
            return None;
        }
        if f_seats <= 1 && n_seats <= 6 {
            Some(Self::PR4096N4)
        } else if f_seats <= 2 && n_seats <= 9 {
            Some(Self::PR4096N7)
        } else if f_seats <= 33 && n_seats <= 128 {
            Some(Self::PR4096)
        } else if f_seats <= 666 {
            Some(Self::PR4096N2000)
        } else {
            None
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct C1Params {
    pub name: &'static str,
    pub profile: TibeProfile,
    pub d: usize,
    pub q: u64,
    pub q_bits: u32,
    pub beta_bits: u32,
    pub sigma_s_deal: f64,
    pub sigma_p_deal: f64,
    pub sigma_p_prime_deal: f64,
    pub sigma_r: f64,
    pub nu_u1: u32,
    pub nu_u2: u32,
    pub nu_v: u32,
    pub log2_releases: u32,
    pub gamma_dec: f64,
    pub gamma_key: f64,
    pub max_f: usize,
    pub min_honest_dkg_dealers: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SetupError {
    Shape,
    TooManyFaults { f: usize, max_f: usize },
    TooFewHonestDealers { have: usize, need: usize },
}

impl C1Params {
    pub const P_R4096: Self = Self {
        name: "P-R4096",
        profile: TibeProfile::PR4096,
        d: 4096,
        q: 0x1fff_ffff_fffd_e001,
        q_bits: 61,
        beta_bits: 49,
        sigma_s_deal: 6.324_555_320_336_759,
        sigma_p_deal: 142_401_000_000.0,
        sigma_p_prime_deal: 6_790_939_566.0,
        sigma_r: 1.0,
        nu_u1: 33,
        nu_u2: 5,
        nu_v: 56,
        log2_releases: 36,
        gamma_dec: 12.6,
        gamma_key: 12.6,
        max_f: 33,
        min_honest_dkg_dealers: 34,
    };

    pub const P_R4096_N2000: Self = Self {
        name: "P-R4096-N2000",
        profile: TibeProfile::PR4096N2000,
        d: 4096,
        q: 0x3fff_ffff_ffff_0001,
        q_bits: 62,
        beta_bits: 50,
        sigma_s_deal: 6.324_555_320_336_759,
        sigma_p_deal: 19_938_100_000.0,
        sigma_p_prime_deal: 9_603_838_836.0,
        sigma_r: 1.0,
        nu_u1: 33,
        nu_u2: 2,
        nu_v: 57,
        log2_releases: 30,
        gamma_dec: 12.6,
        gamma_key: 12.6,
        max_f: 666,
        min_honest_dkg_dealers: 667,
    };

    pub const P_R4096_N4: Self = Self {
        name: "P-R4096-N4",
        profile: TibeProfile::PR4096N4,
        sigma_p_deal: 226_279_000_000.0,
        max_f: 1,
        min_honest_dkg_dealers: 2,
        ..Self::P_R4096
    };

    pub const P_R4096_N7: Self = Self {
        name: "P-R4096-N7",
        profile: TibeProfile::PR4096N7,
        sigma_p_deal: 182_306_000_000.0,
        max_f: 2,
        min_honest_dkg_dealers: 3,
        ..Self::P_R4096
    };

    /// Degree-256 copy of `P_R4096` for fast protocol-logic and high-batch-count tests.
    /// Carries NO security claim.
    pub const TOY_D256: Self = Self {
        name: "TOY-D256",
        profile: TibeProfile::D256Test,
        d: 256,
        max_f: usize::MAX,
        min_honest_dkg_dealers: 0,
        ..Self::P_R4096
    };

    #[inline]
    pub const fn beta(&self) -> u64 {
        1u64 << self.beta_bits
    }

    #[inline]
    pub const fn m_decomp(&self) -> u64 {
        (self.q - 1).div_ceil(2 * self.beta())
    }

    #[inline]
    pub const fn ring_elem_bytes(&self) -> usize {
        (self.d * self.q_bits as usize).div_ceil(8)
    }

    #[inline]
    pub const fn mpk_bytes(&self) -> usize {
        64 + self.ring_elem_bytes()
    }

    /// Packed `(u0, u1, u2, v)` KEM ciphertext bytes (`74,400 B` for `P_R4096*`, `4,800 B` for `TOY_D256`).
    #[inline]
    pub const fn ct_kem_bytes(&self) -> usize {
        let d = self.d;
        let qb = self.q_bits as usize;
        let bits = d * qb
            + d * (qb - self.nu_u1 as usize)
            + d * (qb - self.nu_u2 as usize)
            + KEM_MSG_BITS * (qb - self.nu_v as usize);
        bits.div_ceil(8)
    }

    /// Key-committing AEAD body overhead (`32 B` key commitment + `16 B` Poly1305 tag).
    pub const BODY_OVERHEAD: usize = 48;

    #[inline]
    pub const fn ciphertext_overhead(&self) -> usize {
        self.ct_kem_bytes() + Self::BODY_OVERHEAD
    }

    #[inline]
    pub const fn release_budget(&self) -> u64 {
        1u64 << self.log2_releases
    }

    pub fn post_proof_width(sigma_deal: f64) -> f64 {
        sigma_deal / sqrt_f64(2.5)
    }

    pub fn b_hint(&self) -> f64 {
        let q_rel = powi_f64(2.0, self.log2_releases as i32);
        let target = 128.0 * core::f64::consts::LN_2 + ln_f64(self.d as f64);
        let (mut lo, mut hi) = (0.0f64, 1.0f64);
        for _ in 0..200 {
            let mid = 0.5 * (lo + hi);
            if q_rel * (mid - ln_f64(1.0 + mid)) < target {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        let m = (2 * self.m_decomp() + 1) as f64;
        q_rel * self.d as f64 * m * m / 12.0 * (1.0 + hi)
    }

    pub fn hint_rlwe_sigma0(&self) -> f64 {
        let s = Self::post_proof_width(self.sigma_s_deal);
        let p = Self::post_proof_width(self.sigma_p_deal);
        let pp = Self::post_proof_width(self.sigma_p_prime_deal);
        let inv = 2.0
            * (1.0 / (self.min_honest_dkg_dealers as f64 * s * s)
                + self.b_hint() / (p * p - pp * pp));
        1.0 / sqrt_f64(inv)
    }
}

/// Committee shape and sharing parameters for Lattice TIBE over equal or stake-weighted seats.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct TibeSetup {
    pub params: C1Params,
    /// Total virtual seats `N = sum(seating.seats)` (`1 <= n < 2048`).
    pub n: usize,
    /// Fault/offline bound `f = n - threshold`.
    pub f: usize,
    /// Minimum seats required to certify a polynomial / open a batch (`threshold`).
    pub threshold: usize,
    /// Shamir sharing polynomial degree (`<= f` when `3*f < n`, or `threshold - 1` for coarse stake seatings).
    pub degree: usize,
}

impl TibeSetup {
    /// Standard BFT `(n, f)` setup with `n >= 3f + 1`, degree `f`, agreement threshold `n - f`.
    pub fn try_new(params: C1Params, n: usize, f: usize) -> Result<Self, SetupError> {
        if n <= 3 * f || n >= 2048 {
            return Err(SetupError::Shape);
        }
        if f > params.max_f {
            return Err(SetupError::TooManyFaults {
                f,
                max_f: params.max_f,
            });
        }
        if n - 2 * f < params.min_honest_dkg_dealers {
            return Err(SetupError::TooFewHonestDealers {
                have: n - 2 * f,
                need: params.min_honest_dkg_dealers,
            });
        }
        Ok(Self {
            params,
            n,
            f,
            threshold: n - f,
            degree: f,
        })
    }

    /// Stake-weighted seating setup matching `Seating::by_stake` (`14c40ca9b5`):
    /// `n_seats` total virtual seats and `threshold` seats that every `> 2/3`-stake quorum
    /// reaches and no `<= 1/3`-stake coalition reaches.
    pub fn from_seating(params: C1Params, n_seats: usize, threshold: usize) -> Result<Self, SetupError> {
        if n_seats == 0 || n_seats >= 2048 || threshold == 0 || threshold > n_seats {
            return Err(SetupError::Shape);
        }
        let f = n_seats - threshold;
        if params.profile != TibeProfile::D256Test && f > params.max_f {
            return Err(SetupError::TooManyFaults {
                f,
                max_f: params.max_f,
            });
        }
        // When `3 * f < n_seats` (every fine stake seating & equal BFT committee), `degree = f`
        // yields full `f`-error RS decoding radius with `agree_min = threshold >= 2f + 1`.
        // When coarse stake rounding gives `n_seats <= 3 * f` (e.g. 5 equal seats for [30,25,20,15,10]
        // with threshold 3, f = 2), `degree = threshold - 1` keeps full `<= 1/3`-stake secrecy and
        // `threshold`-seat liveness.
        let degree = if 3 * f < n_seats { f } else { threshold - 1 };
        Ok(Self {
            params,
            n: n_seats,
            f,
            threshold,
            degree,
        })
    }

    #[inline]
    pub const fn agree_min(&self) -> usize {
        self.threshold
    }

    #[inline]
    pub const fn echo_quorum(&self) -> usize {
        self.threshold
    }

    #[inline]
    pub const fn prep_min_qualified(&self) -> usize {
        self.degree + 1
    }

    /// Bound of `KeyValid` on `||z3||_2`.
    pub fn b_3(&self) -> f64 {
        let p = &self.params;
        let worst = (self.f as f64) * p.gamma_key + 1.5 * sqrt_f64((self.f + 1) as f64);
        worst * p.sigma_p_prime_deal * sqrt_f64(p.d as f64)
    }

    /// Euclidean bound of `KeyValid` on `||z||_2`.
    pub fn b_z(&self) -> f64 {
        let p = &self.params;
        let d = p.d as f64;
        let worst = (self.f as f64) * p.gamma_key + 1.5 * sqrt_f64((self.f + 1) as f64);
        let l_p = worst * p.sigma_p_deal * sqrt_f64(d);
        let l_p3 = self.b_3();
        let c1 = (p.beta() as f64) * 0.5 * sqrt_f64(d);
        let c0 = (p.m_decomp() as f64) * sqrt_f64(d);
        let masks = sqrt_f64(2.0) * l_p + c1;
        1.01 * sqrt_f64(masks * masks + c0 * c0 + l_p3 * l_p3)
    }

    pub fn key_bounds(&self) -> KeyBounds {
        KeyBounds {
            b_z: self.b_z(),
            c0_inf: self.params.m_decomp(),
            b_3: self.b_3(),
        }
    }

    /// Conservative upper bound on the byte length of one posted [`super::ibe::IdentityKey`],
    /// used to size the single-key-per-batch void reserve (`KeyPart` calldata bound).
    pub const fn posted_key_budget_bytes(&self) -> usize {
        // `(z1, c0, z3)` each width byte + packed coefficients:
        // z1 <= q_bits, c0 <= 13 bits, z3 <= 50 bits; cap cleanly at 2 * ring_elem + c0.
        3 + self.params.ring_elem_bytes() * 2 + (self.params.d * 14).div_ceil(8)
    }
}
