// SPDX-License-Identifier: AGPL-3.0-or-later
//! Buyer-local phase storage for the bounded Everyday80 window.
//! This representation is never used in a ciphertext or in a probe equation.
//! The corresponding arithmetic is formalized in Hfhss.Phase32.
use super::*;

const C: u64 = Q_STREAM / 3;
const STEP: u64 = 3 << 23;
const SHIFT: u32 = 26;
const HALF: u64 = 1 << (SHIFT - 1);
const LIMIT: u64 = HALF - STEP / 2 - 4;
const MAX: u64 = 697_866_057;
const _: () = assert!(Q_STREAM == 3 * C + 2 && (C - 1 + STEP / 2) / STEP <= u32::MAX as u64);
const _: () = assert!((MAX << SHIFT) + HALF < C / 2 && LIMIT == 20_971_516);

/// This uses authenticated public column bounds, not an observed output.
/// For at most 2^30 cells and the existing coherent CBD tail model, require
/// 2^31 exp(-LIMIT^2/(eta L^2)) <= 2^-89. Use ln(2) < 694/1000.
pub(super) fn eligible(lp: &BsgsSubringLayerParams, input_abs_max: u16) -> bool {
    if lp.config != BsgsSubringConfig::everyday80()
        || lp.delta_bits != SHIFT
        || input_abs_max == 0
        || lp.col_l1_max as u128 * input_abs_max as u128 > MAX as u128
        || lp.noise_bound >= LIMIT
        || lp.t_slots() as u128 * lp.n_cols as u128 > BSGS_CERTIFIED_LIFETIME_CELLS as u128
    {
        return false;
    }
    let norm = lp.config.coherent_l2_sq_bound(lp.col_l2sq_max);
    1000 * (LIMIT as u128).pow(2) >= 120 * 694 * lp.config.cbd_eta() as u128 * norm
}

#[inline]
pub(super) fn pack(phase: u64) -> u32 {
    debug_assert!(phase < Q_STREAM);
    (((phase % C) + STEP / 2) / STEP) as u32
}

#[inline]
pub(super) fn recover(packed: u32, checked_reply: u64) -> i64 {
    debug_assert!(checked_reply < Q_STREAM);
    let u = (checked_reply + u64::from(packed) * STEP) % C;
    let centered = u as i64 - i64::from(u > C / 2) * C as i64;
    (centered + HALF as i64) >> SHIFT
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_wraps_and_strict_noise_boundary() {
        let mut seen = [false; 3];
        for a in [
            0,
            STEP / 2 - 1,
            STEP / 2,
            C - 1,
            C,
            C + 1,
            2 * C - 1,
            2 * C,
            Q_STREAM - 1,
        ] {
            for m in [-(MAX as i64), -1, 0, 1, MAX as i64] {
                for e in [1 - LIMIT as i64, -1, 0, 1, LIMIT as i64 - 1] {
                    let v = (m << SHIFT) + e;
                    let y = (v - a as i64).rem_euclid(Q_STREAM as i64) as u64;
                    seen[((a as i64 + y as i64 - v) / Q_STREAM as i64) as usize] = true;
                    assert_eq!(recover(pack(a), y), m);
                }
            }
        }
        assert!(seen.into_iter().all(|t| t));
        // A valid counterexample at the first excluded noise value.
        let (a, y) = (288_230_373_734_394_538, 288_230_373_691_053_396);
        assert_eq!(a + y, 2 * Q_STREAM - (1 << SHIFT) + LIMIT);
        assert_eq!(recover(pack(a), y), 0); // true m = -1
    }
}
