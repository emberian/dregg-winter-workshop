//! Search the SFR2 terminal PCS for a successor that expands each draw
//! into a directed path. Run with cargo run -p dsig-sheetpan --example folded_schedule.
//! Only the opening changes. Hold the field, target, work, final polynomial
//! and table width fixed. The two costs are expected merged PCS bytes and
//! exact authentication permutations *for this path strategy*. No assumption
//! that the receiver has full canopies or can authenticate an issuer's cache.
use dsig_binfield::{BinPcsParams, BinTarget, pcs_plan::MAX_FOLD};

fn leaf(i: usize, fold: usize) -> usize {
    // TurboSHAKE256 takes 17 words/block. Include the address word
    // and the mandatory final padded block, even at exact multiples.
    let words = (1usize << fold) * if i == 0 { 1 } else { 5 };
    (words + 1) / 17 + 1
}

fn rows(p: &BinPcsParams, canopy: usize) -> usize {
    p.stage_leaf_bits()
        .into_iter()
        .zip(&p.fold_schedule)
        .enumerate()
        .map(|(i, (h, &fold))| {
            let c = canopy.min(h);
            p.queries * (leaf(i, fold) + h - c) + (1usize << c) - 1
        })
        .sum()
}

// At depth j from the root at most min(q,2^j) internal nodes
// are occupied. This counts only hashing, excluding routing checks.
fn shared_bound(p: &BinPcsParams) -> usize {
    p.stage_leaf_bits()
        .into_iter()
        .zip(&p.fold_schedule)
        .enumerate()
        .map(|(i, (h, &fold))| {
            p.queries * leaf(i, fold) + (0..h).map(|j| p.queries.min(1usize << j)).sum::<usize>()
        })
        .sum()
}

// Audit counts on the three-node fixture after verification. This reader
// has no admission role. A binary tree with d distinct opened leaves and
// s supplied siblings has d+s-1 internal nodes to compute. Every distinct
// fiber contributes one omitted symbol to the following stage.
fn audit(raw: &[u8]) -> Option<usize> {
    let mut r = dsig_binfield::wire::Reader::new(raw);
    if r.part(8)? != b"SFR2\0\0\0\0" {
        return None;
    }
    r.part(64)?;
    if r.part(8)? != b"SDF2\0\0\0\0" {
        return None;
    }
    for _ in 0..3 {
        let n = r.count()?;
        r.part(n)?;
    }
    let n = r.count()?;
    let pcs = dsig_slab::SlabOpening::from_bytes(r.part(n)?)?.pcs;
    r.finish()?;
    if !pcs.canopies.is_empty() {
        return None;
    }
    let folds: &[usize] = match pcs.openings.len() {
        3 => &[6, 4, 4],
        4 => &[6, 3, 3, 2],
        _ => return None,
    };
    let (mut previous, mut cost) = (0, 0);
    for (i, (op, &f)) in pcs.openings.iter().zip(folds).enumerate() {
        let symbols = if i == 0 && op.ext_fibers.is_empty() {
            op.base_fibers.len()
        } else if i > 0 && op.base_fibers.is_empty() {
            op.ext_fibers.len() + previous
        } else {
            return None;
        };
        let distinct = symbols >> f;
        if distinct == 0 || distinct << f != symbols {
            return None;
        }
        cost += distinct * leaf(i, f) + distinct + op.siblings.len() - 1;
        previous = distinct;
    }
    Some(cost)
}

fn search(
    rate: usize,
    left: usize,
    stages: usize,
    folds: &mut Vec<usize>,
    out: &mut Vec<BinPcsParams>,
) {
    if stages == 0 {
        if left == 0 {
            out.push(
                BinPcsParams::new_with_schedule(
                    29,
                    rate,
                    folds.clone(),
                    9,
                    BinTarget::Classical128,
                    22,
                )
                .unwrap(),
            );
        }
        return;
    }
    let lo = left.saturating_sub(MAX_FOLD * (stages - 1)).max(1);
    for k in lo..=MAX_FOLD.min(left - (stages - 1)) {
        folds.push(k);
        search(rate, left - k, stages - 1, folds, out);
        folds.pop();
    }
}

fn main() {
    let bridge =
        BinPcsParams::new_with_schedule(29, 3, vec![7, 4], 12, BinTarget::Classical128, 20)
            .unwrap();
    assert_eq!(rows(&bridge, 8), 4106, "SDW1 circuit calibration");
    for rate in [3, 4] {
        let mut plans = Vec::new();
        for stages in 2..=4 {
            search(rate, 29 - 6 - 9, stages, &mut Vec::new(), &mut plans);
        }
        let mut costs: Vec<_> = plans
            .iter()
            .map(|p| (rows(p, 0), p.expected_proof_bytes(1).total(), p))
            .collect();
        costs.sort_by(|l, r| l.0.cmp(&r.0).then_with(|| l.1.total_cmp(&r.1)));
        println!(
            "1/{} over {} schedules: folds, queries, directed rows, shared bound, expected PCS bytes",
            1 << rate,
            costs.len()
        );
        let mut best = f64::INFINITY;
        for (auth, bytes, p) in costs {
            if bytes < best {
                println!(
                    "{:?} {} {} {} {:.0}",
                    p.fold_schedule,
                    p.queries,
                    auth,
                    shared_bound(p),
                    bytes
                );
                best = bytes;
            }
        }
    }
    for file in std::env::args().skip(1) {
        let raw = std::fs::read(&file).expect("read verified SFR2 receipt");
        println!(
            "{file} {} B, {} shared hash rows",
            raw.len(),
            audit(&raw).expect("SFR2 payment fixture")
        );
    }
}
