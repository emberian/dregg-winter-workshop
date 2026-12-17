//! Pin deployed Rust `CircleBaseFoldParams` verbatim against the `#guard_msgs` descriptor blocks
//! proved in `lean/Dsig/Crypto/CircleP256.lean` (the P-256 schedules) and
//! `lean/Dsig/Crypto/EcfftSchedules.lean` (the multi-round batch schedules), so the Rust parameters
//! are the inputs of the Lean `[BCIKS20]` / `[CDHZ25]` soundness theorems.

use dsig_sidecar::{CircleBaseFoldParams, CircleP256Profile, ecdsa::linked_log_deg};

const LEAN_SRC: &str = include_str!("../../../lean/Dsig/Crypto/CircleP256.lean");
const LEAN_ECFFT_SRC: &str = include_str!("../../../lean/Dsig/Crypto/EcfftSchedules.lean");

/// The `circle-p256 ` lines of the docblock above the file's `#guard_msgs in`.
fn guard_lines(src: &str) -> Vec<&str> {
    let guard_pos = src.find("#guard_msgs in").expect("the Lean file must have a #guard_msgs block");
    let before = &src[..guard_pos];
    let start = before.rfind("/--").expect("docblock before #guard_msgs");
    let end = before.rfind("-/").expect("end of docblock");
    before[start..end]
        .lines()
        .map(|l| l.trim().trim_start_matches("info:").trim())
        .filter(|l| l.starts_with("circle-p256 "))
        .collect()
}

fn expected_line(name: &str, p: CircleBaseFoldParams) -> String {
    let (ext_deg, qrom_log_t, target_bits) = match p.profile {
        CircleP256Profile::Everyday80 => (1, 40, 80),
        CircleP256Profile::Standard128 => (2, 64, 128),
    };
    let rounds = if p.multi_round() {
        format!(" fold_step={} final_log={} later_rounds={}", p.fold_step, p.final_log, p.round_steps().len())
    } else {
        String::new()
    };
    format!(
        "circle-p256 name={} profile={} log_deg={} log_inv_rate={} fold0={} queries={} grind={} digest_bytes={} salt_bytes={} ext_deg={} list_m={} qrom_log_t={} target_bits={}{}",
        name,
        p.profile.tag(),
        p.log_deg,
        p.log_inv_rate,
        p.fold0,
        p.queries,
        p.grind_bits,
        p.digest_bytes,
        p.salt_bytes,
        ext_deg,
        p.list_m,
        qrom_log_t,
        target_bits,
        rounds,
    )
}

#[test]
fn deployed_params_match_lean_guard_msgs_verbatim() {
    let lean_lines = guard_lines(LEAN_SRC);

    let expected = vec![
        expected_line(
            "everyday80-standalone",
            CircleBaseFoldParams::for_profile(CircleP256Profile::Everyday80, 12),
        ),
        expected_line(
            "everyday80-linked",
            CircleBaseFoldParams::for_profile(
                CircleP256Profile::Everyday80,
                linked_log_deg(CircleP256Profile::Everyday80),
            ),
        ),
        expected_line(
            "standard128-standalone",
            CircleBaseFoldParams::for_profile(CircleP256Profile::Standard128, 12),
        ),
        expected_line(
            "standard128-linked",
            CircleBaseFoldParams::for_profile(
                CircleP256Profile::Standard128,
                linked_log_deg(CircleP256Profile::Standard128),
            ),
        ),
    ];

    assert_eq!(lean_lines.len(), expected.len(), "descriptor line count mismatch");
    for (got, want) in lean_lines.iter().zip(expected.iter()) {
        assert_eq!(*got, want.as_str(), "deployed Rust params drifted from Lean theorem inputs!");
    }

    // Also verify the pinned generator `G96` hex constants match Lean verbatim!
    assert!(
        LEAN_SRC.contains("0x95a4c77a6cb231faff17ead5d7dbfa995d0d4f3d3d7fb3102c4e7d2b82147967")
            && LEAN_SRC.contains("0x75c399ab681727ca2af292a969309f17405257619768a252dcfbc518f81be13c"),
        "G96 generator mismatch between Rust and Lean"
    );
}

/// The batch constructor at the largest size against the Lean batch schedules: rate, fibers,
/// queries, list size, and the multi-round schedule with its count of later rounds.
#[test]
fn batch_deployed_params_match_lean_ecfft_schedules() {
    use CircleP256Profile::{Everyday80, Standard128};
    let lean_lines = guard_lines(LEAN_ECFFT_SRC);
    let expected = [
        expected_line("ecfft25519-batch-everyday80", CircleBaseFoldParams::batch(Everyday80, 22)),
        expected_line("ecfft25519-batch-standard128", CircleBaseFoldParams::batch(Standard128, 22)),
        expected_line("ecfft-bls381-batch-everyday80", CircleBaseFoldParams::batch(Everyday80, 22)),
        expected_line("ecfft-bls381-batch-standard128", CircleBaseFoldParams::batch(Standard128, 22)),
        expected_line("circle-p256-batch-everyday80", CircleBaseFoldParams::batch(Everyday80, 13)),
        expected_line("circle-p256-batch-standard128", CircleBaseFoldParams::batch(Standard128, 13)),
    ];
    assert_eq!(lean_lines.len(), expected.len(), "descriptor line count mismatch");
    for (got, want) in lean_lines.iter().zip(expected.iter()) {
        assert_eq!(*got, want.as_str(), "batch Rust params drifted from the Lean schedules");
    }
    // The sizes Lean checks (`batch_schedules_checked_every_size`) are the ones Rust admits.
    for log_deg in 11..=22 {
        assert!(CircleBaseFoldParams::batch(Everyday80, log_deg).validate().is_ok(), "{log_deg}");
        assert_eq!(CircleBaseFoldParams::batch(Standard128, log_deg).validate().is_ok(), log_deg >= 12, "{log_deg}");
    }
}
