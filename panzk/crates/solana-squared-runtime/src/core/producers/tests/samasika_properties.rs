// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::seeded::{Rng, check};
use samasika::{Params, WINDOW, canonical_tip, select_chain};

const P: Params = Params {
    sub_window_slots: 4, slots_per_epoch: 48, seed_cutoff: 32,
    grace_sub_windows: 0, settle_sub_windows: 1, fork_sub_windows: 8,
};

fn rank(t: &Tip) -> (u64, Root, Root) {
    (t.summary.chain_length, t.summary.last_vrf_out, t.hash)
}

// ForkChoice.lean: the strict comparison is transitive within a checkpoint
// class and between its champions. Mixed triples need not be transitive.
fn order(now: u64, tips: &[Tip]) {
    let ge = |a, b| select_chain(&P, now, a, b) == *a;
    for a in tips {
        assert!(ge(a, a) && !better_chain(&P, now, a, a));
        for b in tips {
            assert!(ge(a, b) || ge(b, a));
            assert_eq!(ge(a, b) && ge(b, a), a == b);
            for c in tips {
                if ge(a, b) && ge(b, c) {
                    assert!(ge(a, c));
                }
            }
        }
    }
}

#[derive(Clone)]
struct Branch {
    tip: Tip,
    records: Vec<Record>,
    slots: Vec<u64>,
}

impl Branch {
    fn push(&mut self, slot: u64, tag: u64) {
        let parent = self.tip;
        if parent.summary.passes(&P, slot) {
            self.records.push(parent.mark());
        }
        let b = samasika::Block { slot, vrf_out: [tag, slot, 0, 0], parent_hash: parent.hash, parent_stakes: [0; 4] };
        let summary = parent.summary.step(&P, &b).unwrap();
        self.tip = Tip::from(&Header { summary, ledger: b.vrf_out });
        self.slots.push(slot);
    }

    fn count(&self, lo: u64, hi: u64) -> u64 {
        self.slots.iter().filter(|&&s| (lo..hi).contains(&s)).count() as u64
    }

    fn density(&self, now: u64) -> u64 {
        (WINDOW..=now / 4).map(|end| self.count((end - WINDOW) * 4, end * 4)).min().unwrap()
    }
}

#[test]
fn checkpoint_classes_champions_and_fork_windows() {
    check(0x464f_524b, 12, |words| {
        let mut rng = Rng(words[0]);
        let now = 60 + rng.below(33);
        let mut common = Branch {
            tip: Tip { summary: Summary::genesis(&P, [0; 4], [0; 4], [0; 4]), hash: [1; 4] },
            records: vec![], slots: vec![0],
        };
        common.push(4, 1);
        let mut seen = vec![];
        let mut winners = vec![];
        for group in 1..=3 {
            let mut stem = common.clone();
            stem.push(8, group);
            for slot in 9..31 {
                if rng.below(4) < group { stem.push(slot, group); }
            }
            stem.push(31, group);
            stem.push(32, group);
            let mut family: Vec<Branch> = vec![];
            for leaf in 1..=3 {
                let mut b = stem.clone();
                let tag = group * 10 + leaf;
                for slot in 33..now {
                    let word = words[slot as usize % words.len()];
                    if (word.rotate_left(tag as u32) ^ rng.next()) % 5 < leaf {
                        b.push(slot, tag);
                    }
                }
                b.push(now, tag);
                assert_eq!(b.tip.summary.density_at(&P, now), b.density(now));
                for sibling in &family {
                    assert!(short_range(&P, now, &b.tip, &sibling.tip));
                    assert_eq!(better_chain(&P, now, &b.tip, &sibling.tip), rank(&b.tip) > rank(&sibling.tip));
                }
                seen.push(b.tip);
                family.push(b);
            }
            order(now, &family.iter().map(|b| b.tip).collect::<Vec<_>>());
            winners.push(family.into_iter().max_by_key(|b| rank(&b.tip)).unwrap());
        }
        let champions: Vec<_> = winners.iter().map(|b| b.tip).collect();
        order(now, &champions);
        let score = |b: &Branch| (b.density(now), rank(&b.tip));
        for a in &winners {
            for b in &winners {
                if a.tip == b.tip { continue; }
                assert!(!short_range(&P, now, &a.tip, &b.tip));
                assert_eq!(better_chain(&P, now, &a.tip, &b.tip), score(a) > score(b));
                let cert = ForkCert::between(&a.records, &b.records).short();
                assert!(cert.check(&a.tip, &b.tip));
                // First different block in sub-window 2, skip sub-window 3.
                let counts = (a.count(16, 48), b.count(16, 48));
                assert_eq!(cert.window(&P, &a.tip, &b.tip), (16, 48));
                assert_eq!(cert.counts(&P, &a.tip, &b.tip), counts);
                let expected = (counts.0, rank(&a.tip)) > (counts.1, rank(&b.tip));
                assert_eq!(better_with(&P, now, &a.tip, &b.tip, &cert), expected);
            }
        }
        let best = winners.iter().max_by_key(|b| score(b)).unwrap();
        assert_eq!(canonical_tip(&P, now, &seen), Some(best.tip));
        let mut future = best.clone();
        future.push(now + 1, 99);
        seen.extend([future.tip, best.tip]);
        for i in 1..seen.len() {
            seen.swap(i, rng.below(i as u64 + 1) as usize);
        }
        assert_eq!(canonical_tip(&P, now, &seen), Some(best.tip));
    });
}

#[test]
fn certified_prefix_survives_reordering_and_competing_extensions() {
    check(0x464c_4f52, 7, |words| {
        let dir = tempfile::tempdir().unwrap();
        let open = |name| chain(&dir.path().join(name), &[(1, 1, 60), (2, 2, 40)]);
        let (mut a, mut b) = (open("a"), open("b"));
        let mut r = Rng(words[0]);
        let common = 1 + r.below(3);
        grow(&mut a, 1, (1..=common).map(|i| 100 * i));
        for block in a.blocks() {
            assert_eq!(b.told(block, 10_000), Ok(Verdict::Taken));
        }
        let mut slot = common * 100;
        grow(&mut a, 1, words.iter().map(|n| { slot += 1 + n % 100; slot }));
        grow(&mut b, 2, (1..=words.len() as u64 + 2).map(|i| common * 100 + 101 * i));
        let fork = &b.blocks()[common as usize..];
        let mut floor = 0;
        for seq in std::iter::once(common).chain(words.iter().map(|n| n % (common + words.len() as u64))).chain([0]) {
            let block = a.block(seq).unwrap();
            let digest = a.signed_digest(block);
            a.certify(seq, digest).unwrap();
            floor = floor.max(seq + 1);
            assert_eq!((a.floor(), a.done()), (floor, floor));
            assert!(a.is_certified(a.block(seq).unwrap()));
        }
        let fixed: Vec<_> = a.blocks().iter().take(floor as usize).map(|b| b.header.root()).collect();
        assert!(a.told(&fork[0], 10_000).is_err());
        for block in &fork[1..] {
            assert!(matches!(a.told(block, 10_000), Ok(Verdict::Apart) | Err(_)));
            a.choose(10_000).unwrap();
            assert_eq!(a.floor(), floor);
            assert!(a.blocks().iter().take(floor as usize).map(|b| b.header.root()).eq(fixed.iter().copied()));
        }
        a.lock_all();
        assert_eq!(a.floor(), common + words.len() as u64);
    });
}
