//! Held payment nodes joined under one opening.
//!
//! The payment tree of `cycle_merge.rs` (the Lean-emitted
//! `PanZk.Zkvm.CyclePayment.paymentStep` as the Step, `CycleMerge.mergeJoin`
//! as the Join, one registered first book). Two nodes the prover still holds
//! (`Cycle::leaf_held`, `Cycle::advance_held`, `Cycle::join_shared_held`), of
//! any kinds, are joined by the fourth key of the tree registration
//! (`Cycle::join_shared`, kind 3): the new node verifies both children's
//! proofs and one `pcs::forest` opening of both their tables. Its receipt is
//! an ordinary receipt of size `left + right + 1` that states what the
//! verifier Join (`Cycle::join`) of the same two children states. A receiver
//! that holds the two descriptors and the first book decides it with
//! `Cycle::verify`, and it is a child of a later Step, Join or shared Join.
//!
//! ```sh
//! DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p panzk-zkvm --test cycle_shared -- --nocapture
//! ```
//!
//! Registration time, the Join and shared keys' Keccak rows, free table bits,
//! and prove times, receipt bytes and verify times of the shared Join beside
//! the verifier Join of the same two children are printed by the test.
use dsig_sheetpan::transition::prefix::{Count, Cycle, Program, Start};
use panzk_zkvm::word_ivc::cycle::{PAYMENT_WPRG, StepProgram};
use std::time::Instant;

const MERGE_WPRG: &[u8] =
    include_bytes!("../../../../dsig-v2/crates/dsig-sheetpan/descriptors/cycle_merge.wprg");
type Book = [u64; 3];
type Ops = [u64; 8];
const FIRST: Book = [1_000_000, 0, 0];

fn count(n: u64) -> Count {
    [n, 0, 0, 0, 0]
}

// Four calls of one shard's request stream.
fn ops(shard: u64, block: u64) -> Ops {
    core::array::from_fn(|j| {
        let i = 12 * shard + 4 * block + (j / 2) as u64;
        [17 + (i * 3) % 11, if i % 3 == 1 { 23 } else { 0 }][j % 2]
    })
}

// Independent checked arithmetic for the expected books.
fn pay(mut book: Book, ops: Ops) -> Book {
    for pair in ops.chunks_exact(2) {
        let fee = 1 + u64::from(pair[1] != 0);
        let amount = pair[0].checked_add(pair[1]).unwrap();
        book = [
            book[0].checked_sub(amount).and_then(|v| v.checked_sub(fee)).unwrap(),
            book[1].checked_add(amount).unwrap(),
            book[2].checked_add(fee).unwrap(),
        ];
    }
    book
}

fn merge(l: Book, r: Book) -> Book {
    core::array::from_fn(|i| l[i].checked_add(r[i]).unwrap())
}

// Every word of `mergeJoin`: the two books, then their sum.
fn merge_trace(l: Book, r: Book) -> Vec<u64> {
    l.into_iter().chain(r).chain(merge(l, r)).collect()
}

fn register(first: Book) -> Cycle {
    let step = StepProgram::from_lean_wprg(PAYMENT_WPRG).unwrap();
    let join = Program::join_from_lean_wprg(MERGE_WPRG).unwrap();
    Cycle::register_tree(step.program().clone(), join, Start::Constant(first.to_vec())).unwrap()
}

#[test]
fn held_payment_nodes_join_under_one_opening() {
    let started = Instant::now();
    let step = StepProgram::from_lean_wprg(PAYMENT_WPRG).unwrap();
    let t = Instant::now();
    let tree = register(FIRST);
    let registered = t.elapsed();
    let join_program = tree.join_program().unwrap();
    let witness = |book: Book, ops: Ops| {
        let given: Vec<u64> = book.into_iter().chain(ops).collect();
        step.witness(&given).unwrap()
    };
    let (zero, one) = (count(0), count(1));
    let leaf = tree.leaf([1; 32]).unwrap();
    let (ops_a, ops_b, ops_c) = (ops(0, 0), ops(1, 0), ops(2, 0));
    let (book_a, book_b) = (pay(FIRST, ops_a), pay(FIRST, ops_b));
    let book_ab = merge(book_a, book_b);
    let book_abc = pay(book_ab, ops_c);
    let book_ab_first = merge(book_ab, FIRST);
    let first = tree.program().leaf_digest(&FIRST).unwrap();
    let (digest_a, digest_b) = (
        tree.program().digest(first, &ops_a, &book_a).unwrap(),
        tree.program().digest(first, &ops_b, &book_b).unwrap(),
    );
    let digest_ab = join_program.join_digest(digest_a, digest_b, &[], &book_ab).unwrap();
    let digest_abc = tree.program().digest(digest_ab, &ops_c, &book_abc).unwrap();
    let digest_ab_first = join_program
        .join_digest(digest_ab, first, &[], &book_ab_first)
        .unwrap();

    // (a) Two held Steps from the leaf, joined under one opening.
    let t = Instant::now();
    let held_a = tree.advance_held(zero, &leaf, &witness(FIRST, ops_a), [2; 32]).unwrap();
    let hold_a = t.elapsed();
    let t = Instant::now();
    let held_b = tree.advance_held(zero, &leaf, &witness(FIRST, ops_b), [4; 32]).unwrap();
    let hold_b = t.elapsed();
    assert_eq!((held_a.count(), held_a.kind()), (one, 1));
    assert_eq!((held_b.count(), held_b.kind()), (one, 1));
    let t = Instant::now();
    let shared = tree
        .join_shared(vec![held_a, held_b], &merge_trace(book_a, book_b), [5; 32])
        .unwrap();
    let shared_join = t.elapsed();

    // (b) The same two Steps closed, joined by the verifier Join.
    let t = Instant::now();
    let closed_a = tree.advance(zero, &leaf, &witness(FIRST, ops_a), [2; 32]).unwrap();
    let close_a = t.elapsed();
    let t = Instant::now();
    let closed_b = tree.advance(zero, &leaf, &witness(FIRST, ops_b), [4; 32]).unwrap();
    let close_b = t.elapsed();
    let t = Instant::now();
    let joined = tree
        .join((one, &closed_a), (one, &closed_b), &merge_trace(book_a, book_b), [5; 32])
        .unwrap();
    let verifier_join = t.elapsed();

    // (c) A Step over the shared receipt.
    let stepped = tree
        .advance(count(3), &shared, &witness(book_ab, ops_c), [6; 32])
        .unwrap();

    // (d) Mixed kinds under the shared key: a held shared Join with a held
    // leaf.
    let held_a = tree.advance_held(zero, &leaf, &witness(FIRST, ops_a), [7; 32]).unwrap();
    let held_b = tree.advance_held(zero, &leaf, &witness(FIRST, ops_b), [8; 32]).unwrap();
    let h = tree
        .join_shared_held(vec![held_a, held_b], &merge_trace(book_a, book_b), [9; 32])
        .unwrap();
    assert_eq!((h.count(), h.kind()), (count(3), 3));
    let leaf_h = tree.leaf_held([10; 32]).unwrap();
    assert_eq!((leaf_h.count(), leaf_h.kind()), (zero, 0));
    let mixed = tree
        .join_shared(vec![h, leaf_h], &merge_trace(book_ab, FIRST), [11; 32])
        .unwrap();

    // (e) A verifier Join over the shared receipt and the closed leaf.
    let over_shared = tree
        .join((count(3), &shared), (zero, &leaf), &merge_trace(book_ab, FIRST), [12; 32])
        .unwrap();

    // (f) What an issuer relies on, one assertion each.
    // One node, and three nodes.
    let one_node = vec![tree.leaf_held([13; 32]).unwrap()];
    assert!(tree.join_shared(one_node, &merge_trace(FIRST, FIRST), [14; 32]).is_err());
    let three_nodes = vec![
        tree.leaf_held([15; 32]).unwrap(),
        tree.leaf_held([16; 32]).unwrap(),
        tree.leaf_held([17; 32]).unwrap(),
    ];
    assert!(tree.join_shared(three_nodes, &merge_trace(FIRST, FIRST), [18; 32]).is_err());
    // A held node of another registration.
    let other_first: Book = [999_999, 1, 0];
    let other = register(other_first);
    let foreign = vec![tree.leaf_held([19; 32]).unwrap(), other.leaf_held([20; 32]).unwrap()];
    assert!(
        tree.join_shared(foreign, &merge_trace(FIRST, other_first), [21; 32])
            .is_err()
    );
    drop(other);
    // A witness outside the merge relation.
    let nodes = vec![tree.leaf_held([22; 32]).unwrap(), tree.leaf_held([23; 32]).unwrap()];
    assert!(tree.join_shared(nodes, &merge_trace(book_a, book_b), [24; 32]).is_err());

    let digests = (
        tree.key_digests(),
        tree.join_key_digest().unwrap(),
        tree.shared_key_digest().unwrap(),
    );
    let (rows_join, rows_shared) = (tree.hash_rows(2).unwrap(), tree.hash_rows(3).unwrap());
    let free_bits = tree.free_table_bits();
    drop(tree);

    // A receiver that holds the two descriptors and the first book.
    let receiver = register(FIRST);
    assert_eq!(
        (
            receiver.key_digests(),
            receiver.join_key_digest().unwrap(),
            receiver.shared_key_digest().unwrap()
        ),
        digests
    );
    let t = Instant::now();
    let accepted = receiver.verify(count(3), &shared).unwrap();
    let verify_shared = t.elapsed();
    assert_eq!((accepted.state, accepted.digest), (book_ab.to_vec(), digest_ab));
    assert!(accepted.public.is_empty());
    let t = Instant::now();
    let accepted = receiver.verify(count(3), &joined).unwrap();
    let verify_joined = t.elapsed();
    assert_eq!((accepted.state, accepted.digest), (book_ab.to_vec(), digest_ab));

    let accepted = receiver.verify(count(4), &stepped).unwrap();
    assert_eq!((accepted.state, accepted.digest), (book_abc.to_vec(), digest_abc));
    assert_eq!(accepted.public, ops_c);

    for receipt in [&mixed, &over_shared] {
        let accepted = receiver.verify(count(4), receipt).unwrap();
        assert_eq!(
            (accepted.state, accepted.digest),
            (book_ab_first.to_vec(), digest_ab_first)
        );
    }

    // (f) What a receiver relies on, one assertion each.
    // Another size.
    assert!(receiver.verify(count(2), &shared).is_err());
    // The first state word: tag, five size words and the kind, then the
    // book.
    let mut changed = shared.clone();
    changed[8 * 7] ^= 1;
    assert!(receiver.verify(count(3), &changed).is_err());

    // (g) Measurements.
    eprintln!(
        "registered in {registered:?}; free table bits {free_bits}; Keccak rows [all, paths, transcript, program]: \
         join key {rows_join:?}, shared key {rows_shared:?}"
    );
    eprintln!(
        "shared Join: children held in {hold_a:?} + {hold_b:?}, joined in {shared_join:?}; \
         {} B; verified in {verify_shared:?}",
        shared.len()
    );
    eprintln!(
        "verifier Join: children closed in {close_a:?} + {close_b:?}, joined in {verifier_join:?}; \
         {} B; verified in {verify_joined:?}",
        joined.len()
    );
    eprintln!(
        "step over the shared receipt {} B; mixed shared Join {} B; verifier Join over it {} B; total {:?}",
        stepped.len(),
        mixed.len(),
        over_shared.len(),
        started.elapsed()
    );
}
