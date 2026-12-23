// SPDX-License-Identifier: AGPL-3.0-or-later
//! Spans the program must take, and blocks it must not.
use super::*;
use std::time::Instant;

const PLACES: [u32; 5] = [0, 1, 77, 0x8_0000, 0xf_ffff];
const STAKES: [u64; 5] = [400_000_002_800, 250_000_001_750, 200_000_001_400, 100_000_000_700, 50_000_000_350];
const SEED: Root = [9, 8, 7, 6];

fn secret(i: usize) -> Secret {
    Secret::new([i as u8 + 1; 32])
}

/// Who leads the first slot somebody wins at or after each of `from`: found from the secrets alone, as a producer looks ahead in
/// their own slots before the keys' trees exist.
fn schedule(from: &[u64]) -> Vec<(usize, u64)> {
    let total = STAKES.iter().sum();
    let mut s = Summary::genesis(&SSQ, SEED, ZERO, ZERO);
    from.iter()
        .map(|&f| {
            let (i, slot, vrf_out) = (f.max(s.global_slot + 1)..)
                .find_map(|slot| {
                    let seed = s.drawn_with(&SSQ, slot).0;
                    (0..5).find_map(|i| Some((i, slot, secret(i).output(&seed, slot))).filter(|w| threshold_check(&w.2, STAKES[i], total)))
                })
                .expect("somebody wins");
            s = s.step(&SSQ, &Block { slot, vrf_out, parent_hash: ZERO, parent_stakes: ZERO }).expect("a later slot");
            (i, slot)
        })
        .collect()
}

struct World {
    keys: Vec<SlotKeys>,
    table: StakeTable,
    genesis: Header,
}

/// Five producers of unequal stake whose keys have leaves for the slots of `sched` they lead, and for one slot nobody leads.
fn world(sched: &[(usize, u64)]) -> World {
    let keys: Vec<SlotKeys> = (0..5)
        .map(|i| SlotKeys::over(&SSQ, &secret(i), sched.iter().filter(|s| s.0 == i).map(|s| s.1).chain([0])).expect("slots of one span of epochs"))
        .collect();
    let mut table = StakeTable::default();
    (0..5).for_each(|i| table.set(PLACES[i], keys[i].public(), STAKES[i]));
    let genesis = Header { summary: Summary::genesis(&SSQ, SEED, table.commitment(), [1, 2, 3, 4]), ledger: [5; 4] };
    World { keys, table, genesis }
}

/// The blocks of `sched` after the world's genesis, each sealed by its leader.
fn chain(w: &World, sched: &[(usize, u64)]) -> Vec<(Header, Seal)> {
    let mut at = w.genesis;
    sched
        .iter()
        .enumerate()
        .map(|(k, &(i, slot))| {
            let l = lead(&SSQ, &w.keys[i], &w.table, PLACES[i], &at.summary, slot).expect("the leader of the schedule leads");
            let (next, seal) = l.seal(&SSQ, &at, [k as u64 + 6; 4], w.table.commitment()).expect("a block after its parent");
            at = next;
            (next, seal)
        })
        .collect()
}

/// Slots on both sides of a sub-window's end, of the seed's cutoff and of three epochs' ends.
const FROM: [u64; 14] = [1, 2, 16_300, 16_384, 16_400, 688_000, 688_128, 1_032_100, 1_032_192, 1_032_300, 1_800_000, 2_064_384, 2_064_500, 3_100_000];

#[test]
fn the_program_is_leans() {
    let hex: String = book().book_digest().iter().map(|b| format!("{b:02x}")).collect();
    let lines = include_str!("../../artifacts/sem_vm/state_book_digests.txt");
    assert!(lines.lines().any(|l| l == format!("samasika_span.semstate {hex}")));
}

/// A chain over four epochs is one run of the program, and so is every part of it; a seal alone is checked by the same program.
#[test]
fn a_chain_is_one_run() {
    let sched = schedule(&FROM);
    let w = world(&sched);
    let steps = chain(&w, &sched);
    let last = steps.last().unwrap().0;
    assert_eq!(last.summary.chain_length, 1 + FROM.len() as u64);
    assert!(last.summary.epoch >= 3 && last.summary.seed_eta != SEED && last.summary.next_lock != [1, 2, 3, 4]);
    let whole = run(&w.genesis, &steps).unwrap();
    println!("{} blocks: {} lanes of a block, {} of a path, {} of a chain, {} hashes", steps.len(), whole.activation_counts[3], whole.activation_counts[1], whole.activation_counts[2], whole.hash_ops.len());
    for k in 1..steps.len() {
        run(&w.genesis, &steps[..k]).unwrap();
        run(&steps[k - 1].0, &steps[k..]).unwrap();
    }
    let mut parent = w.genesis;
    let t = Instant::now();
    for (next, seal) in &steps {
        let bytes = seal.to_bytes();
        assert_eq!(bytes.len(), 5_784);
        assert_eq!(Seal::from_bytes(&bytes).as_ref(), Some(seal));
        assert_eq!(seal.verify(&parent, next).unwrap().tape, tape(&parent, &[(*next, seal.clone())]));
        parent = *next;
    }
    println!("a seal of 5,784 bytes checked in {:?}", t.elapsed() / steps.len() as u32);
    // Blocks out of order, a block twice, a block on another parent, a span that skips one.
    let refused = |first: &Header, s: &[(Header, Seal)]| run(first, s).is_err();
    assert!(refused(&w.genesis, &steps[1..]));
    assert!(refused(&w.genesis, &[steps[0].clone(), steps[0].clone()]));
    assert!(refused(&w.genesis, &[steps[1].clone(), steps[0].clone()]));
    assert!(refused(&w.genesis, &[&steps[..3], &steps[4..]].concat()));
    assert!(refused(&w.genesis, &[]));
}

/// What the program refuses when a producer's seal is wrong in any word, and what it does not read.
#[test]
fn a_changed_block_is_refused() {
    let sched = schedule(&[5, 1_032_192]);
    let w = world(&sched);
    let steps = chain(&w, &sched);
    let good = [w.genesis, steps[0].0];
    for (k, parent) in good.iter().enumerate() {
        let (next, seal) = &steps[k];
        let record = seal.record(parent, next).unwrap();
        let outcome = |record: &[u64]| {
            let arena = [&[1, 2, 0, 0][..], record].concat();
            book().execute_with_args(0, 0, 0, &[], FUEL, parent.root(), arena).ok().map(|e| e.statement)
        };
        let honest = outcome(&record).unwrap();
        assert_eq!((honest.outcome, honest.settled_root), (SemOutcome::Ok, next.root()));
        // The fourth word of the slot's cell is not read, nor are the stakes taken by a block that is not its epoch's first.
        let unread = |i: usize| i == 2 * 24 + 3 || (k == 0 && (2 * 22..2 * 24).contains(&i));
        for i in 0..record.len() {
            for bit in [0, 17, 63] {
                let mut r = record.clone();
                r[i] ^= 1 << bit;
                let s = outcome(&r);
                if unread(i) {
                    assert_eq!(s.as_ref(), Some(&honest), "word {i}");
                } else {
                    assert!(s.is_none_or(|s| s.outcome != SemOutcome::Ok), "word {i} bit {bit} of block {k}");
                }
            }
        }
    }
    // A producer whose stake is not the table's, a key of another span of epochs, a signature of another block.
    let (next, seal) = &steps[0];
    let with = |f: &dyn Fn(&mut Seal)| {
        let mut s = seal.clone();
        f(&mut s);
        s.verify(&w.genesis, next).is_err()
    };
    assert!(!with(&|_| ()));
    assert!(with(&|s| s.stake += 1));
    assert!(with(&|s| s.total -= 1));
    assert!(with(&|s| s.place ^= 1));
    assert!(with(&|s| s.signature = steps[1].1.signature.clone()));
    assert!(with(&|s| s.nonce[0] += 1));
    // Another ledger under the same seal: the signature is of the roots.
    assert!(seal.verify(&w.genesis, &Header { ledger: [77; 4], ..*next }).is_err());
    // A slot the producer has no leaf for is not led, whatever its output.
    let decoy = schedule(&[40]);
    assert!(lead(&SSQ, &w.keys[decoy[0].0], &w.table, PLACES[decoy[0].0], &w.genesis.summary, decoy[0].1).is_none());
}

/// A span is one proof, whatever its length: its reader holds the two headers and the tape. `SSQ_SPAN_BLOCKS` lists the lengths.
#[test]
fn a_span_is_one_proof() {
    let lengths = std::env::var("SSQ_SPAN_BLOCKS").unwrap_or("4".into());
    for n in lengths.split(',').map(|s| s.parse::<usize>().expect("a number of blocks")) {
        let from: Vec<u64> = (0..n as u64).map(|k| 1 + 40 * k).collect();
        let sched = schedule(&from);
        let w = world(&sched);
        let t = Instant::now();
        let steps = chain(&w, &sched);
        println!("{n} blocks sealed in {:?}", t.elapsed());
        let (last, tape) = (steps.last().unwrap().0, tape(&w.genesis, &steps));
        for (target, dest) in [(BinTarget::Everyday80, Destination::Offchain), (BinTarget::Common128, Destination::Offchain), (BinTarget::Common128, Destination::Chain)] {
            let policy = policy(target, dest);
            let t = Instant::now();
            let proof = prove(&w.genesis, &steps, &policy, [7; 32]).unwrap();
            let proved = t.elapsed();
            let (bytes, opening) = (proof.to_bytes(), proof.proof.opening.to_bytes().len());
            let proof = SpanProof::from_bytes(&bytes).unwrap();
            let t = Instant::now();
            assert_eq!(proof.verify(&w.genesis, &last, &tape, &policy).unwrap().tape, tape);
            println!("{target:?} {dest:?}: a span of {n} blocks proved in {proved:?}, {} bytes ({opening} of them the opening), checked in {:?}", bytes.len(), t.elapsed());
            assert!(proof.verify(&steps[0].0, &last, &tape, &policy).is_err());
            assert!(proof.verify(&w.genesis, &w.genesis, &tape, &policy).is_err());
            assert!(proof.verify(&w.genesis, &last, &[1, 2, 3, 4], &policy).is_err());
        }
    }
}
