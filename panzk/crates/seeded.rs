// SPDX-License-Identifier: AGPL-3.0-or-later
//! Small deterministic property runner shared by the node and the step book.
//! Re-run a single case by prefixing the filtered test command with SSQ_PROP_SEED=<decimal>.

use std::panic::{AssertUnwindSafe, catch_unwind};

/// SplitMix64. Each operation gets its own word so deleting an operation during
/// shrinking preserves all the subsequent random choices.
pub(crate) struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut x = self.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ (x >> 31)
    }

    pub fn below(&mut self, end: u64) -> u64 {
        self.next() % end
    }
}

/// Generate a nonempty sequence. On failure, delete progressively smaller
/// chunks, retaining only deletions which still fail, then report both inputs.
pub(crate) fn check(stream: u64, max: usize, property: impl Fn(&[u64])) {
    let replay = std::env::var("SSQ_PROP_SEED").ok().map(|s| s.parse::<u64>().expect("decimal SSQ_PROP_SEED"));
    let mut seeds = Rng(stream);
    for _ in 0..if replay.is_some() { 1 } else { 256 } {
        let seed = replay.unwrap_or_else(|| seeds.next());
        let mut rng = Rng(seed);
        let mut words: Vec<_> = (0..=rng.below(max as u64)).map(|_| rng.next()).collect();
        let fails = |xs: &[u64]| catch_unwind(AssertUnwindSafe(|| property(xs))).is_err();
        if fails(&words) {
            let original = words.len();
            let mut width = original.next_power_of_two() / 2;
            while width > 0 {
                let mut i = 0;
                while i + width <= words.len() && words.len() > width {
                    let mut trial = words.clone();
                    trial.drain(i..i + width);
                    if fails(&trial) {
                        words = trial;
                    } else {
                        i += 1;
                    }
                }
                width /= 2;
            }
            panic!("replay with SSQ_PROP_SEED={seed}, shrunk from {original} words to {words:?}");
        }
    }
}
