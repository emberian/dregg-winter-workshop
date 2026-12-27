// SPDX-License-Identifier: AGPL-3.0-or-later
//! The rules against Lean's own answers, and the book on blocks it must take and blocks it must not.
use super::*;
use std::time::Instant;

const SMALL: Params = Params { sub_window_slots: 4, slots_per_epoch: 48, seed_cutoff: 32, grace_sub_windows: 3, settle_sub_windows: 1, fork_sub_windows: 10 };
/// Lean `toyParams`.
const TOY: Params = Params { sub_window_slots: 2, slots_per_epoch: 60, seed_cutoff: 40, grace_sub_windows: 0, settle_sub_windows: 1, fork_sub_windows: 10 };

fn sk(i: u8) -> VrfSecretKey {
    VrfSecretKey::new([i + 1; 32])
}

/// Five producers of unequal stake, at places apart.
fn table() -> StakeTable {
    let mut t = StakeTable::default();
    for (i, stake) in [400, 250, 200, 100, 50].into_iter().enumerate() {
        t.set(PLACES[i], sk(i as u8).public(), stake * 1_000_000_007);
    }
    t
}
const PLACES: [u32; 5] = [0, 1, 77, 0x8_0000, 0xf_ffff];

fn genesis(t: &StakeTable) -> Header {
    Header { summary: Summary::genesis(&SSQ, [9, 8, 7, 6], t.commitment(), [1, 2, 3, 4]), ledger: [5; 4] }
}

/// The first win of any producer from slot `from` on.
fn next_win(t: &StakeTable, parent: &Header, from: u64) -> Win {
    (from..).find_map(|slot| (0..5).find_map(|i| draw(&SSQ, &sk(i), t, PLACES[i as usize], &parent.summary, slot))).unwrap()
}

#[test]
fn the_rules_answer_as_leans() {
    let mut chains = [("a", SMALL), ("b", SSQ)].map(|(tag, p)| (tag, p, Summary::genesis(&p, ZERO, ZERO, ZERO)));
    let mut seen = [0; 4];
    for line in include_str!("../../../panzk-zkvm/artifacts/sem_vm/samasika_vectors.txt").lines() {
        let mut words = line.split(' ');
        let tag = words.next().unwrap();
        let n: Vec<u64> = words.map(|w| w.parse().unwrap()).collect();
        match tag {
            "t" => assert_eq!(threshold_value(n[0], n[1]), n[2], "{line}"),
            "m" => assert_eq!(MISS[n[0] as usize][..], n[1..], "{line}"),
            _ => {
                let (_, p, s) = chains.iter_mut().find(|c| c.0 == tag).unwrap();
                *s = s.step_density(p, n[1]).unwrap();
                assert_eq!([s.chain_length, s.global_slot, s.epoch, s.slot_in_epoch, s.min_window_density], n[..5], "{line}");
                assert!(s.sub_windows.iter().map(|c| *c as u64).eq(n[5..].iter().copied()), "{line}");
            }
        }
        seen["tmab".find(tag).unwrap()] += 1;
    }
    assert_eq!(seen, [15, 8, 160, 160]);
    // The vectors reach what they are for: a density that fell, and more than one epoch.
    assert!(chains[0].2.min_window_density < 40 && chains[0].2.epoch > 3);
}

#[test]
fn the_program_is_leans() {
    let hex: String = book().book_digest().iter().map(|b| format!("{b:02x}")).collect();
    let lines = include_str!("../../../panzk-zkvm/artifacts/sem_vm/state_book_digests.txt");
    assert!(lines.lines().any(|l| l == format!("samasika_block.semstate {hex}")));
}

/// A chain over three epochs, with gaps: the program leaves the header this file computes, block by block.
#[test]
fn the_book_takes_a_chain_as_the_rules_do() {
    let mut stakes = table();
    let mut tables = [stakes.clone(), stakes.clone()];
    let mut at = genesis(&stakes);
    // A slot in forty has a winner, so each block is some way after the slot named here.
    let (w, cut, e) = (SSQ.sub_window_slots, SSQ.seed_cutoff, SSQ.slots_per_epoch);
    let from = [
        1, 2, w - 1, w, w + 1, 11 * w, 35 * w, 35 * w + 1, cut - 1, cut, cut + 99, e - 400, e, e + 1, e + 30 * w, 2 * e - 400, 2 * e, 2 * e + 1, 2 * e + 33 * w, 3 * e + 9 * w,
    ];
    let (mut crossed, mut frozen, mut fell) = (0, 0, 0);
    for (i, slot) in from.into_iter().enumerate() {
        // L1's table changes as the chain goes.
        stakes.set(1, sk(1).public(), 250_000_001 + i as u64);
        let slot = slot.max(at.summary.global_slot + 1);
        let win = (slot..)
            .find_map(|s| {
                let t = if SSQ.epoch_of(s) == at.summary.epoch { &tables[0] } else { &tables[1] };
                (0..5).find_map(|i| draw(&SSQ, &sk(i), t, PLACES[i as usize], &at.summary, s))
            })
            .unwrap();
        let ledger = [i as u64, 1, 2, 3];
        let (next, exec) = win.run(&at, ledger, stakes.commitment()).unwrap();
        assert_eq!(next.ledger, ledger);
        assert_eq!(Header::from_blocks(&next.blocks()), Some(next));
        assert_eq!(Header::from_bytes(&next.to_bytes()), Some(next));
        if next.summary.epoch != at.summary.epoch {
            crossed += 1;
            tables = [tables[1].clone(), stakes.clone()];
            assert_eq!((exec.statement.outs[0], &exec.statement.outs[1..5]), (next.summary.epoch, &stakes.commitment()[..]));
        } else {
            assert_eq!(exec.statement.outs[..5], [0; 5]);
        }
        assert_eq!(tables[0].commitment(), next.summary.staking_root);
        frozen += (next.summary.next_seed_eta == at.summary.next_seed_eta) as u32;
        fell += (next.summary.min_window_density < at.summary.min_window_density) as u32;
        at = next;
    }
    assert!(crossed == 3 && frozen >= 4 && fell >= 1, "{crossed} {frozen} {fell}");
}

/// Every word of the advice that the program checks, wrong.
#[test]
fn the_book_refuses_what_the_rules_do() {
    let t = table();
    let parent = next_win(&t, &genesis(&t), 1).header(&SSQ, &genesis(&t), [6; 4], ZERO).unwrap();
    let win = next_win(&t, &parent, parent.summary.global_slot + 1);
    let good = win.arena(&parent, [7; 4], ZERO).unwrap();
    let takes = |a: Vec<u64>| execute(&parent.root(), a).unwrap().statement.outcome == SemOutcome::Ok;
    assert!(takes(good.clone()));
    // The parent's header, the key, the stake, the total, the parts, the place, the table; the slot, its epoch and place; the siblings.
    let checked = (0..52).chain([64, 65, 66, 68, 104, 147]);
    for i in checked {
        for d in [1, u64::MAX, 1 << 40] {
            let mut a = good.clone();
            a[i] = a[i].wrapping_add(d);
            assert!(!takes(a), "word {i} by {d}");
        }
    }
    // A slot nobody at this place won, and one that is not later.
    let lost = |slot: u64| {
        let mut a = good.clone();
        a[64..67].copy_from_slice(&[slot, SSQ.epoch_of(slot), slot % SSQ.slots_per_epoch]);
        a
    };
    let again = (win.slot + 1..).find(|s| (0..5).any(|i| win.sk.0 == sk(i).0 && draw(&SSQ, &sk(i), &t, PLACES[i as usize], &parent.summary, *s).is_some())).unwrap();
    let mut wins = 0;
    for slot in (0..20).chain(again - 10..again + 10) {
        let won = (0..5).any(|i| win.sk.0 == sk(i).0 && draw(&SSQ, &sk(i), &t, PLACES[i as usize], &parent.summary, slot).is_some());
        assert_eq!(takes(lost(slot)), won, "slot {slot}");
        wins += won as u32;
    }
    assert!(wins > 0);
}

#[test]
fn a_table_is_the_tree_of_its_places() {
    let t = table();
    let (root, none) = (t.root(), StakeTable::default().root());
    assert_ne!(root, none);
    for (place, key, stake) in t.iter() {
        let up = t.siblings(place).iter().enumerate().fold(h(key.0, [stake, 0, 0, 0]), |v, (l, s)| if place >> l & 1 == 1 { h(*s, v) } else { h(v, *s) });
        assert_eq!(up, root);
    }
    let mut u = t.clone();
    u.set(77, sk(2).public(), 0);
    assert_ne!(u.root(), root);
    u.set(77, sk(2).public(), t.get(77).unwrap().1);
    assert_eq!(u, t);
}

/// Stakes win about as often as they should.
#[test]
fn stakes_win_their_share() {
    let t = table();
    let s = genesis(&t).summary;
    for (i, place) in PLACES.into_iter().enumerate() {
        let part = t.get(place).unwrap().1 as f64 / t.total() as f64;
        let wins = (1..=8_000).filter(|slot| draw_fast(&t, i as u8, place, &s, *slot)).count() as f64 / 8_000.0;
        assert!((wins - (1.0 - 0.975f64.powf(part))).abs() < 0.005, "{part} {wins}");
    }
}

fn draw_fast(t: &StakeTable, i: u8, place: u32, s: &Summary, slot: u64) -> bool {
    threshold_check(&evaluate_vrf(&sk(i), &s.seed_eta, slot), t.get(place).unwrap().1, t.total())
}

/// A chain with a block in each of `slots`.
fn chain_of(p: &Params, tag: u64, slots: impl Iterator<Item = u64>) -> Header {
    let mut at = Header { summary: Summary::genesis(p, ZERO, ZERO, ZERO), ledger: ZERO };
    for slot in slots {
        let b = Block { slot, vrf_out: h([tag, slot, 0, 0], ZERO), parent_hash: at.root(), parent_stakes: ZERO };
        at = Header { summary: at.summary.step(p, &b).unwrap(), ledger: [tag, slot, 0, 0] };
    }
    at
}

#[test]
fn forks_go_to_the_longer_late_and_the_denser_early() {
    let p = &SMALL;
    let tip = |h: &Header| Tip::from(h);
    // Two chains that part at slot 100, in the last third of an epoch: the longer.
    let long = tip(&chain_of(p, 1, 1..120));
    let short = tip(&{
        let mut at = chain_of(p, 1, 1..100);
        for slot in (100..120).step_by(2) {
            let b = Block { slot, vrf_out: h([2, slot, 0, 0], ZERO), parent_hash: at.root(), parent_stakes: ZERO };
            at = Header { summary: at.summary.step(p, &b).unwrap(), ledger: [2, slot, 0, 0] };
        }
        at
    });
    assert!(short_range(p, 130, &long, &short));
    assert_eq!(select_chain(p, 130, &short, &long), long);
    assert_eq!(select_chain(p, 130, &long, &short), long);
    // A private fork from slot 50 on: hardly a block for two windows, then one in every slot. It ends up longer and is not taken.
    let honest = tip(&chain_of(p, 1, (1..400).filter(|s| s % 3 != 0)));
    let private = tip(&chain_of(p, 3, (1..400).filter(|s| if *s < 50 { s % 3 != 0 } else { *s >= 150 || s % 9 == 0 })));
    assert!(private.summary.chain_length > honest.summary.chain_length, "{} {}", private.summary.chain_length, honest.summary.chain_length);
    assert!(!short_range(p, 400, &honest, &private));
    assert_eq!(select_chain(p, 400, &private, &honest), honest);
    assert_eq!(select_chain(p, 400, &honest, &private), honest);
    // A tip from the reader's future is no candidate, and the order in which tips come does not matter.
    assert_eq!(select_chain(p, 110, &short, &long), short);
    let mut seen = [long, short, honest, private];
    let one = canonical_tip(p, 400, &seen);
    seen.reverse();
    assert_eq!(canonical_tip(p, 400, &seen), one);
    assert_eq!(canonical_tip(p, 0, &seen), None);
}

/// The chain `at` with a block more in each of `slots`, and the records its blocks add to `records`.
fn grow(p: &Params, tag: u64, mut at: Header, records: &mut Vec<Record>, slots: impl Iterator<Item = u64>) -> Header {
    for slot in slots {
        if at.summary.passes(p, slot) {
            records.push(at.summary.record(at.root()));
        }
        let b = Block { slot, vrf_out: h([tag, slot, 0, 0], ZERO), parent_hash: at.root(), parent_stakes: ZERO };
        at = Header { summary: at.summary.step(p, &b).unwrap(), ledger: [tag, slot, 0, 0] };
    }
    assert_eq!(at.summary.boundaries, chain_records(ZERO, records));
    at
}

/// The chains of Lean's `tooth_a_weak_window_before_the_fork_is_passed`, and its numbers: a chain with an old outage beats a long fork made
/// later, which the summaries alone give to the fork. Then `tooth_an_outage_after_the_fork`: the case counting does not decide.
#[test]
fn an_old_outage_does_not_cost_the_chain_a_later_fork() {
    let p = &TOY;
    let genesis = Header { summary: Summary::genesis(p, ZERO, ZERO, ZERO), ledger: ZERO };
    // Nothing for twelve sub-windows, then a block at slot 25: both chains have it.
    let mut shared = vec![];
    let common = grow(p, 0, genesis, &mut shared, [25].into_iter());
    let (mut ours, mut theirs) = (shared.clone(), shared.clone());
    let honest = Tip::from(&grow(p, 1, common, &mut ours, (0..38).map(|i| 2 * i + 26)));
    let fork = Tip::from(&grow(p, 2, common, &mut theirs, [27, 31, 35].into_iter().chain(46..101)));
    assert_eq!((honest.summary.density_at(p, 100), fork.summary.density_at(p, 100)), (0, 0));
    assert!(!short_range(p, 100, &honest, &fork));
    assert!(better_chain(p, 100, &fork, &honest), "from the summaries alone the longer fork wins");
    for c in [ForkCert::between(&ours, &theirs), ForkCert::between(&ours, &theirs).short()] {
        assert!(c.check(&honest, &fork));
        assert_eq!((c.fork_at(p, &honest, &fork), c.window(p, &honest, &fork), c.counts(p, &honest, &fork)), (13, (30, 50), (10, 6)));
        assert!(better_with(p, 100, &honest, &fork, &c) && !better_with(p, 100, &fork, &honest, &c.swap()));
        assert_eq!(select_with(p, 100, &honest, &fork, &c), honest);
        assert_eq!(select_with(p, 100, &fork, &honest, &c.swap()), honest);
        // The same records under the tips the wrong way round, a record left out, a length raised: none checks, and none moves a reader.
        assert!(!c.check(&fork, &honest));
        let mut bad = vec![c.clone(), c.clone(), c.clone()];
        bad[0].shared.clear();
        bad[1].right[0].length += 1;
        bad[2].left.pop();
        for b in &bad {
            assert!(!b.check(&honest, &fork) || *b == c, "{b:?}");
            assert_eq!(select_with(p, 100, &fork, &honest, &b.swap()), if *b == c { honest } else { fork });
        }
    }
    let sent = ForkCert::between(&ours, &theirs).short();
    assert_eq!(sent.shared.len(), 1);
    assert_ne!(sent.before, ZERO);
    assert_eq!(Record::from_bytes(&sent.shared[0].to_bytes()), sent.shared[0]);
    // An outage after the fork: the honest chain has nothing from slot 27 to 59, and its own window is the weak one.
    let mut weak = shared.clone();
    let late = Tip::from(&grow(p, 1, common, &mut weak, [26].into_iter().chain((0..21).map(|i| 2 * i + 60))));
    let c = ForkCert::between(&weak, &theirs);
    assert!(c.check(&late, &fork));
    assert_eq!((c.fork_at(p, &late, &fork), c.counts(p, &late, &fork)), (13, (0, 6)));
    assert!(better_with(p, 100, &fork, &late, &c.swap()));
}

/// One proof: of its two headers and no others, and its size and times.
#[test]
fn a_proof_is_of_its_block() {
    let t = table();
    let parent = genesis(&t);
    let win = next_win(&t, &parent, 1);
    for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
        let s = Instant::now();
        let (next, proof) = win.prove(&parent, [7; 4], ZERO, profile, [3; 32]).unwrap();
        let proved = s.elapsed();
        let bytes = proof.to_bytes();
        let proof = SlotProof::from_bytes(&bytes).unwrap();
        let s = Instant::now();
        let left = proof.verify(&parent, &next, profile).unwrap();
        println!("{profile:?}: {} bytes, proved in {proved:?}, verified in {:?}", bytes.len(), s.elapsed());
        assert_eq!(left, Left { ledger: [[5; 4], [7; 4]], stakes: None });
        let wrong: [fn(&mut Header); 5] = [
            |h| h.ledger[0] ^= 1,
            |h| h.summary.min_window_density += 1,
            |h| h.summary.last_vrf_out[0] ^= 1,
            |h| h.summary.chain_length += 1,
            |h| h.summary.next_staking_root[0] ^= 1,
        ];
        for f in wrong {
            let mut other = next;
            f(&mut other);
            assert!(proof.verify(&parent, &other, profile).is_err());
            let mut other = parent;
            f(&mut other);
            assert!(proof.verify(&other, &next, profile).is_err());
        }
    }
}
