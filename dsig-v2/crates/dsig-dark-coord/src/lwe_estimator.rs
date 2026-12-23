//! ADPS16 / Chen–Nguyen Primal-uSVP BKZ Blocksize & Quantum Core-SVP Security Gate for LWE/MLWE.
//!
//! Calibrates the standard primal-embedding uSVP condition (`ADPS16` §6.2):
//! `sqrt(beta / d_opt) * tau <= delta_0(beta)^(2 * beta - d_opt - 1) * q^(m_samples / d_opt)`
//! where `tau = sqrt(d_opt) * sigma` is the expected Euclidean norm of the `d_opt`-dimensional
//! planted short vector `(s, e, 1)` (`d_opt = n_secret + m_samples + 1`, optimized over all
//! `1 <= m_samples <= m_avail`), and enforces `0.265 * beta >= 128.0` (`Standard128`, `beta >= 484`)
//! and `0.265 * beta >= 80.0` (`Everyday80`, `beta >= 302`).

use core::f64::consts::{E, PI};
use dsig_lattice_pcs::ring71::{Ring71Coeff, SecurityTier};

/// Quantum Core-SVP exponent `0.265` (Laarhoven '15 / ADPS16 §6.2 `2^{0.265 * beta}`).
pub const QUANTUM_CORE_SVP_SLOPE: f64 = 0.265;

/// Chen–Nguyen (2011) asymptotic BKZ root-Hermite factor `delta_0(beta)` for `beta >= 40`,
/// extended conservatively below `40` by monotone interpolation from LLL (`delta_0(2) = 1.0219`).
#[inline]
pub fn bkz_root_hermite_delta0(beta: usize) -> f64 {
    let d0_at = |b: f64| -> f64 {
        (((PI * b).powf(1.0 / b) * b) / (2.0 * PI * E)).powf(1.0 / (2.0 * (b - 1.0)))
    };
    if beta < 40 {
        if beta <= 2 {
            return 1.0219;
        }
        let d40 = d0_at(40.0);
        1.0219 - (1.0219 - d40) * ((beta - 2) as f64 / 38.0)
    } else {
        d0_at(beta as f64)
    }
}

/// Exact per-coordinate standard deviation `sqrt(eta * (eta + 1) / 3)` of `Uniform([-eta, eta])`.
#[inline]
pub fn uniform_lwe_sigma(eta: i64) -> f64 {
    if eta <= 0 {
        return 0.0;
    }
    let e = eta as f64;
    ((e * (e + 1.0)) / 3.0).sqrt()
}

/// Exact per-coordinate standard deviation `sqrt(eta / 2)` of centered binomial `CBD_eta`.
#[inline]
pub fn cbd_lwe_sigma(eta: usize) -> f64 {
    ((eta as f64) * 0.5).sqrt()
}

/// Quantum Core-SVP bit security `0.265 * beta` for BKZ blocksize `beta`.
#[inline]
pub fn core_svp_quantum_bits(beta: usize) -> f64 {
    QUANTUM_CORE_SVP_SLOPE * (beta as f64)
}

/// Estimate the minimal primal-embedding BKZ blocksize `beta` solving an LWE/MLWE instance with
/// `n_secret` integer secret coordinates, up to `m_avail` integer equations modulo `q`, and
/// balanced secret/error standard deviation `sigma`.
pub fn estimate_lwe_usvp_bkz_blocksize(
    n_secret: usize,
    m_avail: usize,
    q: u128,
    sigma: f64,
) -> usize {
    if n_secret == 0 || m_avail == 0 || q <= 2 || !sigma.is_finite() || sigma <= 0.0 {
        return 0;
    }
    let log_q = (q as f64).log2();
    let log_sig = sigma.log2();
    let d_max = n_secret.saturating_add(m_avail).saturating_add(1);
    let n_plus_1 = (n_secret + 1) as f64;

    for beta in 2..=d_max {
        let ld0 = bkz_root_hermite_delta0(beta).log2();
        let d_star = (n_plus_1 * log_q / ld0).sqrt();
        let m_star = (d_star - n_plus_1).max(1.0);
        let m_lo = (m_star.floor() as usize).saturating_sub(2).clamp(1, m_avail);
        let m_hi = (m_star.ceil() as usize).saturating_add(2).clamp(1, m_avail);
        let m_min_dim = beta.saturating_sub(n_secret + 1).clamp(1, m_avail);

        let check_m = |m_samples: usize| -> bool {
            let d_opt = n_secret + m_samples + 1;
            if d_opt < beta {
                return false;
            }
            let d_f = d_opt as f64;
            let tau = d_f.sqrt() * sigma;
            // `sqrt(beta / d_opt) * tau <= delta_0(beta)^(2 * beta - d_opt - 1) * q^(m_samples / d_opt)`
            let lhs_log2 = 0.5 * ((beta as f64) / d_f).log2() + tau.log2();
            let rhs_log2 = ((2.0 * (beta as f64)) - d_f - 1.0) * ld0 + ((m_samples as f64) / d_f) * log_q;
            lhs_log2 <= rhs_log2 && (0.5 * (beta as f64).log2() + log_sig) <= rhs_log2 + 1e-12
        };

        if check_m(1) || check_m(m_avail) || check_m(m_min_dim) || (m_lo..=m_hi).any(check_m) {
            return beta;
        }
    }
    d_max
}

/// Assert that an LWE/MLWE instance meets `tier`'s quantum Core-SVP floor (`>= 128.0` bits /
/// `beta >= 484` for `Standard128`; `>= 80.0` bits / `beta >= 302` for `Everyday80`), returning
/// `Ok(beta)` on success or `Err(beta)` if under-parameterized.
pub fn assert_lwe_security_tier(
    n_secret: usize,
    m_avail: usize,
    q: u128,
    sigma: f64,
    tier: SecurityTier,
) -> Result<usize, usize> {
    let beta = estimate_lwe_usvp_bkz_blocksize(n_secret, m_avail, q, sigma);
    let min_quantum_bits = match tier {
        SecurityTier::Standard128 => 128.0,
        SecurityTier::Everyday80 => 80.0,
    };
    if core_svp_quantum_bits(beta) >= min_quantum_bits {
        Ok(beta)
    } else {
        Err(beta)
    }
}

#[inline]
pub(crate) fn zeroize_bytes(buf: &mut [u8]) {
    buf.fill(0);
    core::hint::black_box(buf);
}

#[inline]
pub(crate) fn zeroize_rings(buf: &mut [Ring71Coeff]) {
    buf.fill(Ring71Coeff::ZERO);
    core::hint::black_box(buf);
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::fp::P;

    #[test]
    fn kyber512_kyber768_and_broken_p61_usvp_bkz_calibration() {
        let beta_k512 = estimate_lwe_usvp_bkz_blocksize(512, 512, 3329, cbd_lwe_sigma(3));
        assert!(
            (395..=415).contains(&beta_k512),
            "Kyber-512 expected beta ~ 400..406, got {beta_k512}"
        );
        assert!(assert_lwe_security_tier(512, 512, 3329, cbd_lwe_sigma(3), SecurityTier::Everyday80).is_ok());
        assert!(assert_lwe_security_tier(512, 512, 3329, cbd_lwe_sigma(3), SecurityTier::Standard128).is_err());

        let beta_k768 = estimate_lwe_usvp_bkz_blocksize(768, 768, 3329, cbd_lwe_sigma(2));
        assert!(
            (620..=680).contains(&beta_k768),
            "Kyber-768 expected beta in 620..=680, got {beta_k768}"
        );
        assert!(assert_lwe_security_tier(768, 768, 3329, cbd_lwe_sigma(2), SecurityTier::Standard128).is_ok());

        // Over-stretched `q = p61` with `n = 560, m = 560, eta = 2` MUST collapse below BKZ-30.
        let beta_broken = estimate_lwe_usvp_bkz_blocksize(560, 560, P as u128, uniform_lwe_sigma(2));
        assert!(
            beta_broken < 30,
            "Over-stretched p61 d=560 eta=2 must fail at beta < 30, got {beta_broken}"
        );
        assert!(
            assert_lwe_security_tier(560, 560, P as u128, uniform_lwe_sigma(2), SecurityTier::Everyday80)
                .is_err()
        );
        assert!(
            assert_lwe_security_tier(560, 560, P as u128, uniform_lwe_sigma(2), SecurityTier::Standard128)
                .is_err()
        );
    }
}
