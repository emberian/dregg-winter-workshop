//! `opening_levers [n ...]`: what proof-of-work grinding, a Merkle cap and a 16-variable fold
//! would do to the shipped WHIR openings, from the exact calculator and an exact sibling count.
//!
//! 1. Grinding: every shipped plan of `n` (the single hiding schedule and, where it exists, the
//!    pair) rebuilt at the same initial domain and folds with `g` bits of proof of work on every
//!    query challenge ([`Schedule::from_plan_grinding`]); prints queries per round and the
//!    [`Schedule::proof_bytes_bound`] (which includes the nonces).
//! 2. Merkle cap at depth `c`: the verifier is sent the `2^c` nodes of depth `c` once, and every
//!    opening stops there. For each round's `(queries, tree height)` the siblings at depth `<= c`
//!    that `MerkleTree::open` sends (the same Steiner-deduplicated walk, counted without
//!    hashing) are the saving; `2^c` digests are the cost. Worst case (queries spread evenly)
//!    and the mean over random query sets drawn as `sample_queries` draws them.
//! 3. A 16-variable fold: the round-0 leaf bytes alone, `queries * 2^16 * 8`.
use dsig_whir::pair::PairParams;
use dsig_whir::plans::{pair_plan, plan};
use dsig_whir::schedule::{Config, DEFAULT_FOLD, DEFAULT_TARGET_BITS, DIGEST_BYTES, PairSchedule, RoundSpec, Schedule};

const GRINDS: [usize; 6] = [0, 8, 12, 16, 20, 24];

fn config(n: usize, regime: dsig_whir::schedule::Regime, zk: bool) -> Config {
    Config { num_vars: n, fold: DEFAULT_FOLD, regime, target_bits: DEFAULT_TARGET_BITS, zk }
}

/// Siblings `MerkleTree::open` sends for sorted distinct `leaves` of a `2^height` tree, by the
/// depth of the sibling (`depth[d]`, root at depth 0).
fn siblings_by_depth(leaves: &[usize], height: usize) -> Vec<usize> {
    let mut depth = vec![0usize; height + 1];
    let mut level: Vec<usize> = leaves.iter().map(|&i| (1usize << height) + i).collect();
    let mut d = height;
    while !level.is_empty() && level[0] > 1 {
        let mut next = Vec::with_capacity(level.len());
        let mut k = 0;
        while k < level.len() {
            let node = level[k];
            if k + 1 < level.len() && level[k + 1] == node ^ 1 {
                k += 2;
            } else {
                depth[d] += 1;
                k += 1;
            }
            if next.last() != Some(&(node / 2)) {
                next.push(node / 2);
            }
        }
        level = next;
        d -= 1;
    }
    depth
}

struct SplitMix(u64);
impl SplitMix {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

/// Worst-case leaves: `q` indices spread evenly (every node of depth `<= log2 q` on a path).
fn spread(q: usize, height: usize) -> Vec<usize> {
    let n = 1usize << height;
    let mut v: Vec<usize> = (0..q).map(|i| i * n / q).collect();
    v.dedup();
    v
}

fn cap_row(label: &str, r: &RoundSpec, rng: &mut SplitMix) {
    let height = r.log_domain - r.fold_vars;
    let q = r.queries.min(r.fibers());
    let worst = siblings_by_depth(&spread(q, height), height);
    let trials = 64;
    let mut mean = vec![0f64; height + 1];
    for _ in 0..trials {
        let mut leaves: Vec<usize> = (0..r.queries).map(|_| (rng.next() & ((1u64 << height) - 1)) as usize).collect();
        leaves.sort_unstable();
        leaves.dedup();
        for (d, c) in siblings_by_depth(&leaves, height).into_iter().enumerate() {
            mean[d] += c as f64 / trials as f64;
        }
    }
    let total_worst: usize = worst.iter().sum();
    let total_mean: f64 = mean.iter().sum();
    print!("  {label}: q {q}, height {height}, siblings worst {total_worst} mean {total_mean:.0}; net bytes saved by a cap at depth c (worst / mean):");
    for c in [1usize, 3, 5, 7, 9] {
        if c > height {
            break;
        }
        let saved_w: usize = worst[..=c].iter().sum();
        let saved_m: f64 = mean[..=c].iter().sum();
        let cost = (1usize << c) as f64;
        print!(" c={c}: {:+} / {:+.0}", (saved_w as f64 - cost) as i64 * DIGEST_BYTES as i64, (saved_m - cost) * DIGEST_BYTES as f64);
    }
    println!();
}

fn main() {
    let args: Vec<usize> = std::env::args().skip(1).map(|a| a.parse().expect("n")).collect();
    let sizes = if args.is_empty() { vec![14, 18, 20, 22, 24, 25] } else { args };
    let mut rng = SplitMix(7);
    for n in sizes {
        println!("== num_vars {n}, zero knowledge ==");
        let p = plan(n, true).expect("shipped plan");
        let mut base = None;
        for g in GRINDS {
            match Schedule::from_plan_grinding(config(n, p.regime, true), p.log_domain0, p.folds.to_vec(), g) {
                Ok(s) => {
                    let b = s.proof_bytes_max;
                    let b0 = *base.get_or_insert(b);
                    let q: Vec<usize> = s.rounds.iter().map(|r| r.queries).collect();
                    println!(
                        "single {:?} folds {:?} grind {g:2}: queries {q:?}, bound {b} bytes ({:.3} of no grinding), qrom {:.2}",
                        p.regime, p.folds, b as f64 / b0 as f64, s.qrom_bits
                    );
                }
                Err(e) => println!("single grind {g:2}: {e:?}"),
            }
        }
        if let Some(pp) = pair_plan(n) {
            let mut base = None;
            for g in GRINDS {
                match PairSchedule::with_grinding(config(n, pp.regime, true), pp.log_domain0, pp.k0, pp.g_folds.to_vec(), g) {
                    Ok(s) => {
                        let b = s.proof_bytes_max;
                        let b0 = *base.get_or_insert(b);
                        let mut q = vec![s.single.rounds[0].queries];
                        q.extend(s.g_rounds.iter().map(|r| r.queries));
                        println!("pair k0 {} g_folds {:?} grind {g:2}: queries {q:?}, bound {b} bytes ({:.3})", pp.k0, pp.g_folds, b as f64 / b0 as f64);
                    }
                    Err(e) => println!("pair grind {g:2}: {e:?}"),
                }
            }
            assert_eq!(PairParams::shipped(n).unwrap().schedule.proof_bytes_max, *base.as_ref().unwrap());
        }
        let s = Schedule::shipped(n, true).unwrap();
        println!("merkle cap (shipped single schedule):");
        for (i, r) in s.rounds.iter().enumerate() {
            cap_row(&format!("round {i}"), r, &mut rng);
        }
        let q0 = s.rounds[0].queries;
        println!(
            "fold 16 in round 0: leaf values alone {} bytes at the shipped {q0} queries, {} at 72; whole shipped bound {}",
            q0 * (1 << 16) * 8,
            72 * (1 << 16) * 8,
            s.proof_bytes_max
        );
    }
}
