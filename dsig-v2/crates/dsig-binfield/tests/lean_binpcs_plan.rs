//! Gate between the plan table and the Lean rows.
//!
//! `lean/Dsig/ConcreteSecurity/BinPcsShipped.lean` proves, row by row, that every shipped shape
//! meets its target under the exact accounting of `BinPcsPlan` and misses it with one query
//! fewer, and prints one line per row, pinned by `#guard_msgs`. This test requires those lines to
//! be exactly the table's, in order: the same sizes, targets, rates, folds, final sizes, grinding
//! bits, proximity witnesses (`theta`, `m`, `D`) and query counts, and the same challenge-round count `k` (Lean's `Row.challengeRounds`
//! against `BinPcsParams::challenge_rounds`).

use dsig_binfield::pcs::uniform::{MIN_UNIFORM_ROWS_128, UniformPlan};
use dsig_binfield::pcs_plan::common_rows::{COMMON_CHAIN_ROWS, COMMON_HIDING_CHAIN_ROWS, COMMON_HIDING_OFFCHAIN_ROWS, COMMON_OFFCHAIN_ROWS};
use dsig_binfield::pcs_plan::everyday_rows::{EVERYDAY_CHAIN_ROWS, EVERYDAY_HIDING_CHAIN_ROWS, EVERYDAY_HIDING_OFFCHAIN_ROWS, EVERYDAY_OFFCHAIN_ROWS};
use dsig_binfield::pcs_plan::hiding_rows::HIDING_ROWS;
use dsig_binfield::pcs_plan::SHAPED;
use dsig_binfield::pcs_plan::rows::BIN_PLANS;
use dsig_binfield::{BinPcsParams, BinTarget};

const LEAN: &str = include_str!("../../../lean/Dsig/ConcreteSecurity/BinPcsShipped.lean");
const LEAN_HIDING: &str = include_str!("../../../lean/Dsig/ConcreteSecurity/HidingRows.lean");
const LEAN_COMMON: &str = include_str!("../../../lean/Dsig/ConcreteSecurity/CommonRows.lean");
const LEAN_EVERYDAY: &str = include_str!("../../../lean/Dsig/ConcreteSecurity/EverydayRows.lean");
const LEAN_SHAPED: &str = include_str!("../../../lean/Dsig/ConcreteSecurity/ShapedRows.lean");

/// The lines of `/-- ... -/` docblocks immediately followed by `#guard_msgs in`.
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
                out.extend(lines[i + 1..end].iter().map(|l| l.trim().trim_start_matches("info: ")).filter(|l| l.starts_with("binpcs ")));
            }
            i = end + 1;
        } else {
            i += 1;
        }
    }
    out
}

fn line(p: &BinPcsParams) -> String {
    let folds: Vec<String> = p.fold_schedule.iter().map(|k| k.to_string()).collect();
    let t = match p.target {
        BinTarget::Classical128 => "c",
        BinTarget::Qrom128 => "q",
        BinTarget::Common128 => "common128",
        BinTarget::Everyday80 => "e80",
        BinTarget::Qrom148 => "q148",
        #[allow(unreachable_patterns)]
        _ => unreachable!("no row for the comparison target"),
    };
    format!(
        "binpcs n={} target={t} rate={} folds={} final={} pow={} theta={} m={} D={} q={} k={}",
        p.bit_vars,
        p.log_inv_rate,
        folds.join(","),
        p.final_vars,
        p.pow_bits,
        p.agreement,
        p.mca_m,
        p.mca_d,
        p.queries,
        p.challenge_rounds()
    )
}

#[test]
fn every_table_row_is_pinned_in_lean() {
    let lean = guard_msgs_lines(LEAN);
    let rust: Vec<String> = BIN_PLANS.iter().map(|row| line(&BinPcsParams::from_row(row).unwrap())).collect();
    assert!(!rust.is_empty());
    assert_eq!(lean.len(), rust.len(), "row count");
    for (l, r) in lean.iter().zip(&rust) {
        assert_eq!(*l, r);
    }
}

/// The hiding rows (`HIDING_ROWS`) are Lean's (`Dsig.ConcreteSecurity.HidingRows`), line for line,
/// and each is a plan `UniformPlan::from_params` accepts: canonical parameters (the accounting's
/// witness and least query count for the shape) and a layout `validate` admits.
#[test]
fn every_hiding_row_is_pinned_in_lean_and_is_a_valid_plan() {
    let lean = guard_msgs_lines(LEAN_HIDING);
    let params: Vec<BinPcsParams> = HIDING_ROWS.iter().map(|row| BinPcsParams::from_row(row).unwrap()).collect();
    assert!(!params.is_empty());
    assert_eq!(lean.len(), params.len(), "row count");
    for (l, p) in lean.iter().zip(&params) {
        assert_eq!(*l, line(p));
        UniformPlan::from_params(p.clone(), MIN_UNIFORM_ROWS_128).unwrap_or_else(|e| panic!("{l}: {e:?}"));
    }
}

/// The common and Everyday80 rows (`pcs_common_rows.rs`, `pcs_everyday_rows.rs`) are Lean's
/// (`Dsig.ConcreteSecurity.CommonRows`, `EverydayRows`), line for line in the order chain, off chain,
/// hiding chain, hiding off chain; each hiding row is a plan `UniformPlan::from_params` accepts.
#[test]
fn every_destination_row_is_pinned_in_lean() {
    let sets = [
        (LEAN_COMMON, [COMMON_CHAIN_ROWS, COMMON_OFFCHAIN_ROWS, COMMON_HIDING_CHAIN_ROWS, COMMON_HIDING_OFFCHAIN_ROWS]),
        (LEAN_EVERYDAY, [EVERYDAY_CHAIN_ROWS, EVERYDAY_OFFCHAIN_ROWS, EVERYDAY_HIDING_CHAIN_ROWS, EVERYDAY_HIDING_OFFCHAIN_ROWS]),
    ];
    for (lean_src, tables) in sets {
        let lean = guard_msgs_lines(lean_src);
        let rust: Vec<String> = tables.iter().flat_map(|t| t.iter()).map(|row| line(&BinPcsParams::from_row(row).unwrap())).collect();
        assert_eq!(lean.len(), rust.len(), "row count");
        for (l, r) in lean.iter().zip(&rust) {
            assert_eq!(*l, r);
        }
        for row in tables[2].iter().chain(tables[3]) {
            let p = BinPcsParams::from_row(row).unwrap();
            UniformPlan::from_params(p, MIN_UNIFORM_ROWS_128).unwrap_or_else(|e| panic!("{row:?}: {e:?}"));
        }
    }
}

/// The rows of the shapes that a protocol chose for itself (`pcs_shaped_rows.rs`) are Lean's
/// (`Dsig.ConcreteSecurity.ShapedRows`), line for line.
#[test]
fn every_shaped_row_is_pinned_in_lean() {
    let rust: Vec<String> = SHAPED.into_iter().flatten().map(|row| line(&BinPcsParams::from_row(row).unwrap())).collect();
    assert!(!rust.is_empty());
    assert_eq!(guard_msgs_lines(LEAN_SHAPED), rust);
}
