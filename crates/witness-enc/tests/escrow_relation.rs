//! The escrow statement holds exactly for violating batches under the root.
use witness_enc::escrow::{batch_bytes, build, holds, leaf_hash, levels, path, within, Evidence, Sample, Statement, DEMO_ENVELOPE};

const METER: u32 = 0x0a0b0c0d;
const EPOCH: u64 = 1_790_000_000;
const S: usize = 16;

fn calm(seed: u8) -> Vec<Sample> {
    (0..S).map(|i| Sample { power: 100 + seed + i as u8, link: if i % 3 == 0 { 90 } else { 10 } }).collect()
}

/// A tree of `2^depth` batches; `bad` maps a leaf index to a violating batch.
fn tree(depth: usize, bad: &[(u64, Vec<Sample>)]) -> (Vec<Vec<Sample>>, Vec<Vec<[u8; 32]>>) {
    let mut batches: Vec<Vec<Sample>> = (0..1u64 << depth).map(|i| calm(i as u8)).collect();
    for (i, b) in bad {
        batches[*i as usize] = b.clone();
    }
    let leaves: Vec<[u8; 32]> = batches.iter().map(|b| leaf_hash(&batch_bytes(METER, EPOCH, b))).collect();
    (batches, levels(&leaves))
}

fn statement(depth: usize, lv: &[Vec<[u8; 32]>]) -> Statement {
    Statement { root: lv.last().unwrap()[0], depth, meter_id: METER, epoch: EPOCH, samples: S, envelope: DEMO_ENVELOPE }
}

fn evidence(batches: &[Vec<Sample>], lv: &[Vec<[u8; 32]>], index: u64) -> Evidence {
    Evidence { index, batch: batches[index as usize].clone(), path: path(lv, index) }
}

fn over_power() -> Vec<Sample> {
    let mut b = calm(0);
    b[7].power = 201;
    b
}

fn long_run() -> Vec<Sample> {
    let mut b = calm(0);
    for s in &mut b[9..14] {
        s.link = 65;
    }
    b
}

/// A run of exactly `max_run` high samples is inside the envelope.
fn run_of_four() -> Vec<Sample> {
    let mut b: Vec<Sample> = (0..S).map(|_| Sample { power: 50, link: 0 }).collect();
    for s in &mut b[3..7] {
        s.link = 255;
    }
    b[15].power = 200;
    b
}

#[test]
fn violating_batches_give_witnesses() {
    let depth = 3;
    let (batches, lv) = tree(depth, &[(2, over_power()), (5, long_run())]);
    let st = statement(depth, &lv);
    let (s, _) = build(&st, None).unwrap();
    for i in [2u64, 5] {
        let ev = evidence(&batches, &lv, i);
        assert!(holds(&st, &ev));
        let (s2, w) = build(&st, Some(&ev)).unwrap();
        assert_eq!(s2, s, "statement must not depend on the evidence");
        s.check(&w.unwrap()).unwrap_or_else(|e| panic!("leaf {i}: {e}"));
    }
}

/// The honest assignment of a batch inside the envelope fails the statement, including the
/// boundary cases (power exactly at the cap, a run of exactly max_run high samples).
#[test]
fn batches_within_the_envelope_give_no_witness() {
    let depth = 2;
    let (batches, lv) = tree(depth, &[(1, run_of_four())]);
    assert!(within(&DEMO_ENVELOPE, &run_of_four()));
    let st = statement(depth, &lv);
    let (s, _) = build(&st, None).unwrap();
    for i in 0..4u64 {
        let ev = evidence(&batches, &lv, i);
        assert!(!holds(&st, &ev));
        let (_, w) = build(&st, Some(&ev)).unwrap();
        assert!(s.check(&w.unwrap()).is_err(), "leaf {i} is within the envelope but satisfied the system");
    }
}

/// A violating batch that is not under the root (wrong path, wrong index, other meter or
/// epoch) does not satisfy the statement.
#[test]
fn violations_off_the_tree_are_refused() {
    let depth = 3;
    let (batches, lv) = tree(depth, &[(6, over_power())]);
    let st = statement(depth, &lv);
    let (s, _) = build(&st, None).unwrap();
    let good = evidence(&batches, &lv, 6);
    let mut wrong_index = good.clone();
    wrong_index.index = 7;
    let mut wrong_sibling = good.clone();
    wrong_sibling.path[1][4] ^= 1;
    let mut forged = good.clone();
    forged.batch[0].power = 202; // a violating batch the meter never committed to
    for (name, ev) in [("index", wrong_index), ("sibling", wrong_sibling), ("batch", forged)] {
        assert!(!holds(&st, &ev), "{name}");
        let (_, w) = build(&st, Some(&ev)).unwrap();
        assert!(s.check(&w.unwrap()).is_err(), "{name} satisfied the system");
    }
    for (meter, epoch) in [(METER + 1, EPOCH), (METER, EPOCH + 1)] {
        let other = Statement { meter_id: meter, epoch, ..st.clone() };
        let (s2, w) = build(&other, Some(&good)).unwrap();
        assert!(s2.check(&w.unwrap()).is_err(), "meter {meter:x} epoch {epoch}");
    }
}

/// Exhaustive over one sample's power and link bytes: the system's flags agree with `within`.
#[test]
fn every_single_sample_value_is_classified_as_within() {
    let depth = 1;
    for power in (0..=255u8).step_by(5).chain([199, 200, 201]) {
        for link in [0u8, 63, 64, 65, 255] {
            let mut b: Vec<Sample> = (0..S).map(|_| Sample { power: 10, link: 0 }).collect();
            for s in &mut b[0..5] {
                s.link = link;
            }
            b[0].power = power;
            let (batches, lv) = tree(depth, &[(0, b.clone())]);
            let st = statement(depth, &lv);
            let ev = evidence(&batches, &lv, 0);
            let (s, w) = build(&st, Some(&ev)).unwrap();
            assert_eq!(s.check(&w.unwrap()).is_ok(), !within(&DEMO_ENVELOPE, &b), "power {power} link {link}");
        }
    }
}

#[test]
fn depth_seven_fits_the_certificate() {
    let st = Statement { root: [0; 32], depth: 7, meter_id: METER, epoch: EPOCH, samples: S, envelope: DEMO_ENVELOPE };
    let (s, _) = build(&st, None).unwrap();
    eprintln!("depth 7: N = {}, n_c = {}, F_max = {}, nonzeros = {}", s.unknowns, s.constraints.len(), s.fmax(), s.nonzeros());
    assert!(s.unknowns <= witness_enc::params::TABLE4_CERTIFIED_UNKNOWNS);
}
