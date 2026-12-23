//! Pin deployed Rust `CircleBaseFoldParams` verbatim against the `#guard_msgs` descriptor blocks
//! proved in `lean/Dsig/Crypto/CircleP256.lean` (the P-256 schedules) and
//! `lean/Dsig/Crypto/EcfftSchedules.lean` (the multi-round batch schedules), so the Rust parameters
//! are the inputs of the Lean `[BCIKS20]` / `[CDHZ25]` soundness theorems.

use dsig_sidecar::circle::CirclePoint;
use dsig_sidecar::{BatchRate, CircleBaseFoldParams, CircleP256Profile, Destination, Fp256};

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

/// The descriptor lines of every `#guard_msgs` block of `src`, in order.
fn all_guard_lines(src: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut from = 0;
    while let Some(off) = src[from..].find("#guard_msgs in") {
        let pos = from + off;
        out.extend(guard_lines(&src[from..pos + "#guard_msgs in".len()]));
        from = pos + "#guard_msgs in".len();
    }
    out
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
            CircleBaseFoldParams::for_profile(CircleP256Profile::Everyday80, 12),
        ),
        expected_line(
            "standard128-standalone",
            CircleBaseFoldParams::for_profile(CircleP256Profile::Standard128, 12),
        ),
        expected_line(
            "standard128-linked",
            CircleBaseFoldParams::for_profile(CircleP256Profile::Standard128, 13),
        ),
    ];

    assert_eq!(lean_lines.len(), expected.len(), "descriptor line count mismatch");
    for (got, want) in lean_lines.iter().zip(expected.iter()) {
        assert_eq!(*got, want.as_str(), "deployed Rust params drifted from Lean theorem inputs!");
    }

}

/// `CirclePoint::G96` is Lean's `g96`, whose order `CircleP256.lean` proves.
#[test]
fn g96_is_the_lean_generator() {
    let def = LEAN_SRC.split_once("def g96 : CirclePt :=").expect("Lean's `g96`").1;
    let coordinates = def.split_once('⟨').and_then(|(_, d)| d.split_once('⟩')).expect("an anonymous constructor").0;
    let lean: Vec<&str> = coordinates.split(',').map(str::trim).collect();
    let hex = |x: Fp256| x.to_be_bytes().iter().fold(String::from("0x"), |s, b| s + &format!("{b:02x}"));
    assert_eq!(lean, [hex(CirclePoint::G96.x), hex(CirclePoint::G96.y)]);
}

/// The batch constructor against the Lean batch schedules at both destinations: rate, fibers,
/// queries, list size, and the multi-round schedule with its count of later rounds; the sizes each
/// admits; and the size P-256's one-signature sidecar lays out at.
#[test]
fn batch_deployed_params_match_lean_ecfft_schedules() {
    use CircleP256Profile::{Everyday80, Standard128};
    use Destination::{Chain, Offchain};
    let lean_lines = all_guard_lines(LEAN_ECFFT_SRC);
    // `p256BatchLogDeg80`, `p256BatchLogDeg128`.
    let p256_log_deg = |profile, dest| match (profile, dest) {
        (Everyday80, Chain) => 12,
        (Everyday80, Offchain) => 13,
        (Standard128, Chain | Offchain) => 13,
    };
    let mut expected = Vec::new();
    // `batchSchedules`.
    for (dest, code) in [(Chain, "chain"), (Offchain, "offchain")] {
        for (family, log_deg) in [("ecfft25519", None), ("ecfft-bls381", None), ("circle-p256", Some(()))] {
            for (profile, tier) in [(Everyday80, "everyday80"), (Standard128, "standard128")] {
                let log_deg = if log_deg.is_some() { p256_log_deg(profile, dest) } else { 22 };
                expected.push(expected_line(&format!("{family}-batch-{tier}-{code}"), CircleBaseFoldParams::batch(profile, log_deg, dest)));
            }
        }
    }
    // `rateSchedules`: the BLS12-381 batch at `log_deg = 22` and each rate.
    for (rate, r) in [(BatchRate::Quarter, 2), (BatchRate::Eighth, 3), (BatchRate::Sixteenth, 4)] {
        expected.push(expected_line(&format!("ecfft-bls381-batch-everyday80-rate{r}"), CircleBaseFoldParams::batch_at(Everyday80, 22, rate)));
        expected.push(expected_line(&format!("ecfft-bls381-batch-standard128-rate{r}"), CircleBaseFoldParams::batch_at(Standard128, 22, rate)));
    }
    assert_eq!(lean_lines.len(), expected.len(), "descriptor line count mismatch");
    for (got, want) in lean_lines.iter().zip(expected.iter()) {
        assert_eq!(*got, want.as_str(), "batch Rust params drifted from the Lean schedules");
    }
    // The sizes Lean checks (`destination_batch_checked_every_size`, from `batchMinLogDeg80` /
    // `batchMinLogDeg128`; `destination_batch_smallest_size`) are the ones Rust admits.
    for log_deg in 10..=22 {
        for (dest, min80, min128) in [(Chain, 11, 12), (Offchain, 12, 13)] {
            assert_eq!(CircleBaseFoldParams::batch(Everyday80, log_deg, dest).validate().is_ok(), log_deg >= min80, "{log_deg}");
            assert_eq!(CircleBaseFoldParams::batch(Standard128, log_deg, dest).validate().is_ok(), log_deg >= min128, "{log_deg}");
        }
        // Rate `1/8` (`rate_schedules_checked_every_size`, `rate_schedules_smallest_size`): from 12.
        assert_eq!(CircleBaseFoldParams::batch_at(Everyday80, log_deg, BatchRate::Eighth).validate().is_ok(), log_deg >= 12, "{log_deg}");
        assert_eq!(CircleBaseFoldParams::batch_at(Standard128, log_deg, BatchRate::Eighth).validate().is_ok(), log_deg >= 12, "{log_deg}");
    }
    // P-256's one-signature sidecar lays out at the pinned size.
    for dest in [Chain, Offchain] {
        let e80 = dsig_sidecar::p256::batch::<dsig_sidecar::Fp256>(1, Everyday80, dest).unwrap();
        assert_eq!(e80.params, CircleBaseFoldParams::batch(Everyday80, p256_log_deg(Everyday80, dest), dest), "{dest:?}");
        let s128 = dsig_sidecar::p256::batch::<dsig_sidecar::Fp256Ext2>(1, Standard128, dest).unwrap();
        assert_eq!(s128.params, CircleBaseFoldParams::batch(Standard128, p256_log_deg(Standard128, dest), dest), "{dest:?}");
    }
}
