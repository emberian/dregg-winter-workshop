//! Gate between `BaseFoldParams::for_tier` and the Lean rows.
//!
//! `lean/Dsig/ConcreteSecurity/SolanaOpening.lean` proves (`rows_check`) that every row meets its
//! tier's target under the affine-combiner accounting over the tier's challenge field and misses it
//! with one query fewer, and prints one line per row under `#guard_msgs`, so the lines are Lean's
//! output. This test requires every shape the wire uses, at every tier, to be one of those rows
//! (target, size, rate, final size, grinding, queries) and every row to be a shape the wire uses.

use dsig_solana_wire::pcs::{BaseFoldParams, SolanaSecurityTier, TIER_SETTLE_EVERYDAY80};

const LEAN: &str = include_str!("../../../lean/Dsig/ConcreteSecurity/SolanaOpening.lean");

/// The `solopen` lines of the docblock immediately followed by `#guard_msgs in`.
fn guarded_lines(src: &str) -> Vec<&str> {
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
                out.extend(
                    lines[i + 1..end].iter().map(|l| l.trim().trim_start_matches("info: ")).filter(|l| l.starts_with("solopen ")),
                );
            }
            i = end + 1;
        } else {
            i += 1;
        }
    }
    out
}

/// `(target, m, rate, final, pow, queries)` of a Lean line.
fn fields(line: &str) -> (&str, usize, usize, usize, u32, usize) {
    let get = |key: &str| -> &str {
        line.split_whitespace()
            .find_map(|kv| kv.strip_prefix(key).and_then(|v| v.strip_prefix('=')))
            .unwrap_or_else(|| panic!("{key} missing in {line}"))
    };
    (
        get("target"),
        get("m").parse().unwrap(),
        get("rate").parse().unwrap(),
        get("final").parse().unwrap(),
        get("pow").parse().unwrap(),
        get("q").parse().unwrap(),
    )
}

/// The Lean target (`Target.tag`) a tier claims.
fn target(tier: SolanaSecurityTier) -> &'static str {
    match tier {
        SolanaSecurityTier::Everyday80 | SolanaSecurityTier::EvmUnique80 | SolanaSecurityTier::SettleEveryday80 => "e80",
        SolanaSecurityTier::Standard128 => "s128",
        SolanaSecurityTier::EvmJohnson128 | SolanaSecurityTier::SettleCommon128 => "c128",
        SolanaSecurityTier::EvmJohnson106 => "c106",
    }
}

#[test]
fn every_tiers_shapes_are_the_lean_rows() {
    let rows: Vec<_> = guarded_lines(LEAN).into_iter().map(fields).collect();
    let mut used = vec![false; rows.len()];
    for tag in 1..=TIER_SETTLE_EVERYDAY80 {
        let tier = SolanaSecurityTier::from_tag(tag).unwrap();
        let mut shapes = 0;
        for p in (0..=20).filter_map(|wv| BaseFoldParams::for_tier(tier, wv)) {
            let shape = (target(tier), p.code_word_vars, p.log_inv_rate, p.final_vars, p.pow_bits, p.queries);
            // One row may serve two tiers (`SettleEveryday80` at `m = 16` is `EvmUnique80`'s row there).
            assert!(rows.contains(&shape), "{tier:?}: {shape:?} is no Lean row");
            rows.iter().zip(used.iter_mut()).filter(|(r, _)| **r == shape).for_each(|(_, u)| *u = true);
            shapes += 1;
            assert!(p.queries <= tier.queries(), "{tier:?}");
            assert_eq!(p.fold_schedule[0], 1, "first tree folds once (the mask join is the other fold)");
            assert!(p.fold_schedule[1..p.num_trees].iter().all(|&k| k == 2));
            assert_eq!(p.fold_schedule[..p.num_trees].iter().sum::<usize>(), p.total_folds());
        }
        assert_eq!(shapes, match tier {
            SolanaSecurityTier::Everyday80 => 9,
            SolanaSecurityTier::Standard128 => 8,
            _ => 7,
        }, "{tier:?}");
    }
    assert!(used.iter().all(|&u| u), "every Lean row is a shape the wire uses");
}
