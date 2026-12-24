//! Regression gate between the hash-based signature constants and the Lean concrete-security
//! development.
//!
//! `lean/Dsig/ConcreteSecurity/HashSig.lean` pins one line per parameter set, printed by Lean
//! from the constants its theorems are about. The Lean side is the reference: this test rebuilds
//! each line from the Rust constants, with the number of accepted digests recounted here by an
//! independent dynamic program, and requires the same line.

use dsig_agg::{leanxmss, sphincs, xmss};

const LEAN: &str = include_str!("../../../lean/Dsig/ConcreteSecurity/HashSig.lean");

/// Words of `digits` letters below `base` with letter sum `target`.
fn target_sum_words(base: usize, digits: usize, target: usize) -> u128 {
    let mut row = vec![0u128; target + 1];
    row[0] = 1;
    for _ in 0..digits {
        let mut next = vec![0u128; target + 1];
        for (t, slot) in next.iter_mut().enumerate() {
            *slot = (0..base.min(t + 1)).map(|d| row[t - d]).sum();
        }
        row = next;
    }
    row[target]
}

fn pinned(prefix: &str) -> &'static str {
    // The first line of a `#guard_msgs` docstring carries its `info: ` tag.
    LEAN.lines()
        .map(|l| l.trim().trim_start_matches("info: "))
        .find(|l| l.starts_with(prefix))
        .unwrap_or_else(|| panic!("no pinned line {prefix}"))
}

#[test]
fn lean_leanxmss_line_matches_the_constants() {
    use leanxmss::*;
    let accepted = target_sum_words(CHAIN_LEN, V, TARGET_SUM);
    let line = format!(
        "hashsig leanxmss n={N} w={W} digits={DIGITS} zero={ZERO_DIGITS} v={V} target={TARGET_SUM} height={LAYER_HEIGHT} layers={LAYERS} accepted={accepted}"
    );
    assert_eq!(line, pinned("hashsig leanxmss "));
}

#[test]
fn lean_leansphincs_line_matches_the_constants() {
    use sphincs::*;
    let accepted = target_sum_words(CHAIN_LEN, V, TARGET_SUM);
    assert!(MAX_ENCODING_ATTEMPTS.is_power_of_two() && MAX_SIGNATURES_PER_KEY.is_power_of_two());
    let line = format!(
        "hashsig leansphincs n={N} w={W} v={V} target={TARGET_SUM} heights={:?} h={H} fors={FORS_TREES}x{FORS_HEIGHT} log_attempts={} log_signatures={} xmss_height={} accepted={accepted}",
        LAYER_HEIGHTS,
        MAX_ENCODING_ATTEMPTS.trailing_zeros(),
        MAX_SIGNATURES_PER_KEY.trailing_zeros(),
        xmss::XMSS_HEIGHT,
    );
    assert_eq!(line, pinned("hashsig leansphincs "));
}
