// Fixed-checkpoint lower bound for public, output-side linear probes.
// Run "zero_capacity PINNED_GGUF" in a directory with the trusted epoch27 index.
//
// For a fixed input row r, keep every scale and every nonzero trit fixed.
// At each eligible zero j one legal edit contributes ±scale_j times row
// j of the n×t probe matrix B. If 2^z > p^t, two of the 2^z subset sums
// coincide. Subtract the subsets to obtain a nonempty legal edit leaving
// W B unchanged for ALL inputs. This applies even to probes chosen to
// separate this very checkpoint. It does not find a collision efficiently,
// cover nonlinear commitments, or cover fresh probes after W' is fixed.
//
// Joint bound: let Z range over all binary subsets of zero trits that can
// be changed simultaneously within the integer-lift budget. Each selected
// trit contributes its unchanged group scale to the matrix Z. For fixed
// X (r rows) and B (two columns), the pair (XZ, ZB) has rn + 2k field
// elements. If 31(rn + 2k) < z, where z counts eligible trits, two such
// subsets give the same pair. Their difference D has XD = DB = 0 and
// W+D is legal. XW and X(W+D) lift identically when |X| <= 511. The
// alternate matrix may depend on X. This is not a pre-commitment attack.
#[allow(dead_code)]
mod capacity {
    include!("weights.rs");
    use bonsai_model::algebraic::{pack_ptq1_0_block, unpack_ptq1_0_block};
    use std::collections::BTreeMap;

    const P: u64 = (1 << 31) - 1;

    // Exact smallest t with p^t >= 2^z. For t <= z/31, p^t < 2^(31t)
    // (t=0 is immediate if z>0). For t=floor(z/31)+1, Bernoulli gives
    // p^t >= 2^(31t) * (1 - t/2^31) >= 2^(31t-1) >= 2^z here.
    fn needed(z: usize) -> usize {
        if z == 0 {
            return 0;
        }
        let t = z / 31 + 1;
        assert!(t <= 1 << 30);
        t
    }

    // Every 5-trit or 4-trit group touched by an edit admits every
    // possible assignment while preserving the block's scale.
    fn controls() {
        assert_eq!(
            [0, 1, 30, 31, 61, 62, 63].map(needed),
            [0, 1, 1, 2, 2, 3, 3]
        );
        let mut bins = [0; 128];
        bins[2] = 3;
        bins[3] = 2;
        assert_eq!(within_slack(&bins, 8), 3);
        assert_eq!(within_slack(&bins, 9), 4);
        assert_eq!(within_slack(&bins, 12), 5);
        for code in 0..243 {
            let mut block = [0; 128];
            for (start, stride, count) in [(0, 16, 5), (80, 8, 5), (120, 2, 4)] {
                for d in 0..count {
                    block[start + d * stride..start + (d + 1) * stride]
                        .fill(((code / 3usize.pow(d as u32)) % 3) as i8 - 1);
                }
            }
            let packed = pack_ptq1_0_block(&block, 0x3c00);
            assert_eq!(unpack_ptq1_0_block(&packed), (block, 1.0));
        }
    }

    // Each selected zero trit costs its group scale in column L1.
    // Cheapest first maximizes the number of independently editable trits.
    fn within_slack(bins: &[u64; 128], mut slack: u64) -> u64 {
        let mut selected = 0;
        for (s, &count) in bins.iter().enumerate().skip(1) {
            let take = count.min(slack / s as u64);
            selected += take;
            slack -= take * s as u64;
            if take < count {
                break;
            }
        }
        selected
    }

    fn eligible(c: &Columns) -> (Vec<u32>, u64, u64) {
        let mut counts = vec![0u32; c.k];
        let (mut joint, mut removed) = (0, 0);
        for (col, scales) in c.tr.chunks_exact(c.k).zip(c.groups.chunks_exact(c.k / 128)) {
            let mut bins = [0; 128];
            let mut l1 = 0u64;
            for (tr, &s) in col.chunks_exact(128).zip(scales) {
                assert!(s >= 0);
                let occupied = tr.iter().map(|v| v.unsigned_abs() as u64).sum::<u64>();
                l1 += occupied * s as u64;
                bins[s as usize] += 128 - occupied;
            }
            assert!(l1 * 511 <= P / 2);
            let selected = within_slack(&bins, (P / 2) / 511 - l1);
            joint += selected;
            removed += bins[1..].iter().sum::<u64>() - selected;
            // The separate single-input-row argument needs only one
            // additional trit per column, hence a cost of at most 127.
            if (l1 + 127) * 511 > P / 2 {
                continue;
            }
            for ((bins, tr), &s) in counts
                .chunks_exact_mut(128)
                .zip(col.chunks_exact(128))
                .zip(scales)
            {
                if s > 0 {
                    for (bin, &digit) in bins.iter_mut().zip(tr) {
                        *bin += u32::from(digit == 0);
                    }
                }
            }
        }
        (counts, joint, removed)
    }

    pub fn run() {
        controls();
        let mut file =
            File::open(std::env::args().nth(1).expect("zero_capacity PINNED_GGUF")).unwrap();
        let index = std::fs::read_to_string("index").unwrap();
        assert_eq!(index.lines().count(), 256);
        let mut histogram = BTreeMap::<(usize, usize), usize>::new();
        let mut by_rows = BTreeMap::new();
        let (mut all_z, mut all_removed, mut nine) = (0, 0, 0);
        let (mut min_r, mut max_r) = (u64::MAX, 0);
        let (mut min_probe, mut max_probe, mut row_total, mut cells, mut words) =
            (usize::MAX, 0, 0, 0, 0);
        for (i, line) in index.lines().enumerate() {
            let c = columns(&mut file, line);
            let (counts, joint, removed) = eligible(&c);
            let (k, n) = (c.k as u64, c.n as u64);
            let cost = |r: u64| 31 * (r * n + 2 * k);
            assert!(joint > cost(0));
            let r = (joint - 1 - cost(0)) / (31 * n);
            assert!(cost(r) < joint && cost(r + 1) >= joint);
            all_z += joint;
            all_removed += removed;
            nine += usize::from(joint > cost(9));
            min_r = min_r.min(r);
            max_r = max_r.max(r);
            *by_rows.entry((k, n, r)).or_insert(0usize) += 1;
            let z = *counts.iter().max().unwrap();
            let row = counts.iter().position(|&v| v == z).unwrap();
            let t = needed(z as usize);
            if i == 254 {
                assert_eq!(counts[12], 11581);
            }
            if i == 255 {
                assert_eq!(counts[12], 1649);
            }
            println!(
                "matrix={i} k={k} n={n} row12={} max_row={row} zeros={z} min_channels={t} joint_z={joint} slack_removed={removed} r_max={r} nine_bits={}",
                counts[12],cost(9)
            );
            *histogram.entry((c.n, t)).or_default() += 1;
            min_probe = min_probe.min(t);
            max_probe = max_probe.max(t);
            row_total += c.k;
            cells += c.k * c.n;
            words += c.k * t;
        }
        assert_eq!((row_total, cells), (2_162_688, 24_326_963_200));
        for ((n, t), count) in histogram {
            println!("hist n={n} min_channels={t} matrices={count}");
        }
        for ((k, n, r), count) in by_rows {
            println!("joint_hist k={k} n={n} r_max={r} matrices={count}");
        }
        println!("joint_z={all_z} slack_removed={all_removed} nine_guaranteed={nine} min_r={min_r} max_r={max_r}");
        println!("matrices=256 input_rows={row_total} min={min_probe} max={max_probe} per_matrix_u32_bytes={} uniform_u32_bytes={}",4*words,4*max_probe*row_total);
    }
}
fn main() {
    capacity::run();
}
