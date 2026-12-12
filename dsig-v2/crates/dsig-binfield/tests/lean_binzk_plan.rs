//! Gate between the hiding openings' parameters and their Lean rows.
//!
//! `lean/Dsig/ConcreteSecurity/BinZkShipped.lean` proves, row by row, that ZK-Ligero's two profile
//! rows and every row of ZK-BaseFold's plan table meet their profile's target under the exact
//! accounting of `BinZkPlan` and miss it with one query fewer, and prints one line per row, pinned
//! by `#guard_msgs`. This test requires those lines to be exactly the Rust parameters', in order:
//! ZK-Ligero's query count (`BinZkProfile::queries`), proximity term and round bound, and every
//! table row's first fold, size, folds, final size, pads and query count, with the proximity term
//! and the round count (`challenge_rounds_of`) the Rust code charges.

use dsig_binfield::BinZkProfile;
use dsig_binfield::zk_basefold::{challenge_rounds_of, plan_rows::ZK_BASEFOLD_PLANS};
use dsig_binfield::zk_ligero::{LIGERO_LOG_INV_RATE, LIGERO_MCA_LOG, LIGERO_ROUNDS};

const LEAN: &str = include_str!("../../../lean/Dsig/ConcreteSecurity/BinZkShipped.lean");

/// The lines of the `/-- ... -/` docblock immediately followed by `#guard_msgs in`.
fn guard_msgs_lines(src: &str) -> Vec<&str> {
    let lines: Vec<&str> = src.lines().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < lines.len() {
        if lines[i].trim() == "/--" {
            let mut end = i + 1;
            while end < lines.len() && lines[end].trim() != "-/" {
                end += 1;
            }
            if end + 1 < lines.len() && lines[end + 1].trim() == "#guard_msgs in" {
                out.extend(lines[i + 1..end].iter().map(|l| l.trim().trim_start_matches("info: ")).filter(|l| l.starts_with("binzk ")));
            }
            i = end + 1;
        } else {
            i += 1;
        }
    }
    out
}

fn code(p: BinZkProfile) -> &'static str {
    match p {
        BinZkProfile::Everyday80 => "e80",
        BinZkProfile::Standard128 => "s128",
    }
}

#[test]
fn every_hiding_row_is_pinned_in_lean() {
    let mut rust: Vec<String> = [BinZkProfile::Everyday80, BinZkProfile::Standard128]
        .into_iter()
        .map(|p| format!("binzk ligero p={} q={} mca={LIGERO_MCA_LOG} k={LIGERO_ROUNDS}", code(p), p.queries()))
        .collect();
    for row in ZK_BASEFOLD_PLANS {
        let folds: Vec<String> = row.folds.iter().map(|k| k.to_string()).collect();
        rust.push(format!(
            "binzk basefold p={} f0={} m={} folds={} final={} pad={} q={} mca={} k={}",
            code(row.profile),
            row.fold0,
            row.code_word_vars,
            folds.join(","),
            row.final_vars,
            row.pad_vars,
            row.queries,
            row.code_word_vars + LIGERO_LOG_INV_RATE,
            challenge_rounds_of(row.code_word_vars, row.folds.len(), row.profile.grind_bits())
        ));
    }
    let lean = guard_msgs_lines(LEAN);
    assert!(rust.len() > 2);
    assert_eq!(lean.len(), rust.len(), "row count");
    for (l, r) in lean.iter().zip(&rust) {
        assert_eq!(*l, r);
    }
}
