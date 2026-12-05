//! The escrow statement holds exactly for violating batches under the root.
use witness_enc::escrow::{batch_bytes, build, holds, leaf_hash, levels, path, split, within, Evidence, NodeHash, Sample, Statement, DEMO_ENVELOPE};

const KINDS: [NodeHash; 2] = [NodeHash::Rfc6962, NodeHash::Compress];

const METER: u32 = 0x0a0b0c0d;
const EPOCH: u64 = 1_790_000_000;
const S: usize = 16;

fn calm(seed: u8) -> Vec<Sample> {
    (0..S).map(|i| Sample { power: 100 + seed + i as u8, link: if i % 3 == 0 { 90 } else { 10 } }).collect()
}

/// A tree of `2^depth` batches; `bad` maps a leaf index to a violating batch.
fn tree(kind: NodeHash, depth: usize, bad: &[(u64, Vec<Sample>)]) -> (Vec<Vec<Sample>>, Vec<Vec<[u8; 32]>>) {
    let mut batches: Vec<Vec<Sample>> = (0..1u64 << depth).map(|i| calm(i as u8)).collect();
    for (i, b) in bad {
        batches[*i as usize] = b.clone();
    }
    let leaves: Vec<[u8; 32]> = batches.iter().map(|b| leaf_hash(&batch_bytes(METER, EPOCH, b))).collect();
    (batches, levels(kind, &leaves))
}

fn statement(kind: NodeHash, depth: usize, lv: &[Vec<[u8; 32]>]) -> Statement {
    Statement { root: lv.last().unwrap()[0], depth, node: kind, meter_id: METER, epoch: EPOCH, samples: S, envelope: DEMO_ENVELOPE }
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
    for kind in KINDS {
        let depth = 3;
        let (batches, lv) = tree(kind, depth, &[(2, over_power()), (5, long_run())]);
        let st = statement(kind, depth, &lv);
        let (s, _) = build(&st, None).unwrap();
        for i in [2u64, 5] {
            let ev = evidence(&batches, &lv, i);
            assert!(holds(&st, &ev));
            let (s2, w) = build(&st, Some(&ev)).unwrap();
            assert_eq!(s2, s, "statement must not depend on the evidence");
            s.check(&w.unwrap()).unwrap_or_else(|e| panic!("leaf {i}: {e}"));
        }
    }
}

/// The honest assignment of a batch inside the envelope fails the statement, including the
/// boundary cases (power exactly at the cap, a run of exactly max_run high samples).
#[test]
fn batches_within_the_envelope_give_no_witness() {
    for kind in KINDS {
        let depth = 2;
        let (batches, lv) = tree(kind, depth, &[(1, run_of_four())]);
        assert!(within(&DEMO_ENVELOPE, &run_of_four()));
        let st = statement(kind, depth, &lv);
        let (s, _) = build(&st, None).unwrap();
        for i in 0..4u64 {
            let ev = evidence(&batches, &lv, i);
            assert!(!holds(&st, &ev));
            let (_, w) = build(&st, Some(&ev)).unwrap();
            assert!(s.check(&w.unwrap()).is_err(), "leaf {i} is within the envelope but satisfied the system");
        }
    }
}

/// A violating batch that is not under the root (wrong path, wrong index, other meter or
/// epoch) does not satisfy the statement.
#[test]
fn violations_off_the_tree_are_refused() {
    for kind in KINDS {
        let depth = 3;
        let (batches, lv) = tree(kind, depth, &[(6, over_power())]);
        let st = statement(kind, depth, &lv);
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
}

/// Power values across the range and at the cap, link values at and around the threshold, in
/// a run of five: the system agrees with `within`. (The comparator alone is checked
/// exhaustively in the crate's unit tests.)
#[test]
fn sample_values_at_and_around_the_thresholds_agree_with_within() {
    let depth = 1;
    for power in (0..=255u8).step_by(5).chain([199, 200, 201]) {
        for link in [0u8, 63, 64, 65, 255] {
            let mut b: Vec<Sample> = (0..S).map(|_| Sample { power: 10, link: 0 }).collect();
            for s in &mut b[0..5] {
                s.link = link;
            }
            b[0].power = power;
            let (batches, lv) = tree(NodeHash::Compress, depth, &[(0, b.clone())]);
            let st = statement(NodeHash::Compress, depth, &lv);
            let ev = evidence(&batches, &lv, 0);
            let (s, w) = build(&st, Some(&ev)).unwrap();
            assert_eq!(s.check(&w.unwrap()).is_ok(), !within(&DEMO_ENVELOPE, &b), "power {power} link {link}");
        }
    }
}

/// The deepest tree each node hash fits under the certificate with 16 samples per batch, and
/// the next depth does not. Measured: RFC 6962 at depth 7 is N = 391,892, 199 over 391,693.
#[test]
fn deepest_rfc6962_tree_under_the_certificate_is_six() {
    deepest(NodeHash::Rfc6962, 6);
}

#[test]
fn deepest_one_compression_tree_under_the_certificate_is_thirteen() {
    deepest(NodeHash::Compress, 13);
}

fn deepest(kind: NodeHash, fits: usize) {
    for (depth, ok) in [(fits, true), (fits + 1, false)] {
        let st = Statement { root: [0; 32], depth, node: kind, meter_id: METER, epoch: EPOCH, samples: S, envelope: DEMO_ENVELOPE };
        let (s, _) = build(&st, None).unwrap();
        eprintln!("{kind:?} depth {depth}: N = {}, n_c = {}, F_max = {}, nonzeros = {}", s.unknowns, s.constraints.len(), s.fmax(), s.nonzeros());
        assert_eq!(s.unknowns <= witness_enc::params::TABLE4_CERTIFIED_UNKNOWNS, ok, "{kind:?} depth {depth}");
    }
}

/// A depth-5 tree cut at 2 levels: the violating leaf is a witness of exactly its own subtree
/// statement, and cut nodes that do not hash to the root are refused.
#[test]
fn a_split_tree_puts_the_violation_in_exactly_one_subtree() {
    for kind in KINDS {
        let (depth, cut, bad) = (5, 2, 22u64);
        let (batches, lv) = tree(kind, depth, &[(bad, over_power())]);
        let st = statement(kind, depth, &lv);
        let subs = split(&st, cut, &lv[cut]).unwrap();
        assert_eq!(subs.len(), 8);
        let (which, sub_ev) = evidence(&batches, &lv, bad).below(cut);
        for (j, sub) in subs.iter().enumerate() {
            let (s, w) = build(sub, Some(&sub_ev)).unwrap();
            assert_eq!(s.check(&w.unwrap()).is_ok(), j == which, "{kind:?} subtree {j}");
        }
        let mut forged = lv[cut].clone();
        forged[3][0] ^= 1;
        assert!(split(&st, cut, &forged).is_err());
    }
}

/// No unknown of the escrow statement is free to change alone, for either node hash.
#[test]
fn every_single_unknown_flip_breaks_a_constraint() {
    for kind in KINDS {
        let (batches, lv) = tree(kind, 2, &[(1, long_run())]);
        let st = statement(kind, 2, &lv);
        let (s, w) = build(&st, Some(&evidence(&batches, &lv, 1))).unwrap();
        assert_eq!(s.free_single_flips(&w.unwrap()).unwrap(), Vec::<usize>::new(), "{kind:?}");
    }
}

/// An envelope no batch can violate gives a false statement, not a panic.
#[test]
fn an_unviolable_envelope_gives_a_false_statement() {
    let env = witness_enc::escrow::Envelope { power_cap: 255, link_high: 255, max_run: 4 };
    let (batches, lv) = tree(NodeHash::Compress, 1, &[]);
    let st = Statement { envelope: env, ..statement(NodeHash::Compress, 1, &lv) };
    let (s, w) = build(&st, Some(&evidence(&batches, &lv, 0))).unwrap();
    assert!(s.check(&w.unwrap()).is_err());
}
