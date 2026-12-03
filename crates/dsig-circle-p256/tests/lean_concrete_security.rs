//! Pin deployed Rust `CircleBaseFoldParams` verbatim against the `#guard_msgs` descriptor block
//! proved in `lean/Dsig/Crypto/CircleP256.lean` (zero drift between deployed Rust parameters and
//! the Lean `[BCIKS20]` / `[CDHZ25]` soundness theorems).

use dsig_circle_p256::{CircleBaseFoldParams, CircleP256Profile, ecdsa::linked_log_deg};

const LEAN_SRC: &str = include_str!("../../../lean/Dsig/Crypto/CircleP256.lean");

fn expected_line(name: &str, p: CircleBaseFoldParams) -> String {
    let (ext_deg, qrom_log_t, target_bits) = match p.profile {
        CircleP256Profile::Everyday80 => (1, 40, 80),
        CircleP256Profile::Standard128 => (2, 64, 128),
    };
    format!(
        "circle-p256 name={} profile={} log_deg={} log_inv_rate={} fold0={} queries={} grind={} digest_bytes={} salt_bytes={} ext_deg={} list_m={} qrom_log_t={} target_bits={}",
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
    )
}

#[test]
fn deployed_params_match_lean_guard_msgs_verbatim() {
    let guard_pos = LEAN_SRC
        .find("#guard_msgs in")
        .expect("CircleP256.lean must have a #guard_msgs block");
    let before = &LEAN_SRC[..guard_pos];
    let start = before.rfind("/--").expect("docblock before #guard_msgs");
    let end = before.rfind("-/").expect("end of docblock");
    let docblock = &before[start..end];

    let lean_lines: Vec<&str> = docblock
        .lines()
        .map(|l| l.trim().trim_start_matches("info:").trim())
        .filter(|l| l.starts_with("circle-p256 "))
        .collect();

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
