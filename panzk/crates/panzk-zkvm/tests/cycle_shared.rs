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
//!
//! A registration whose fourth key takes four held nodes
//! (`Cycle::register_tree_with`) joins four in one node, by three
//! applications of the join program: the second test compares its receipt
//! with the receipt of three verifier Joins of the same four children.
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

// The payment tree whose fourth key takes four held nodes.
fn register_four(first: Book) -> Cycle {
    let step = StepProgram::from_lean_wprg(PAYMENT_WPRG).unwrap();
    let join = Program::join_from_lean_wprg(MERGE_WPRG).unwrap();
    let start = Start::Constant(first.to_vec());
    Cycle::register_tree_with(step.program().clone(), join, start, 4).unwrap()
}

/// Four held Steps joined in one node under one opening state what three
/// verifier Joins of the same four Steps, as a left comb, state: the same
/// book, the same digest and the same size. A receiver that holds the two
/// descriptors and the first book accepts both, and a Step takes the
/// four-child receipt as its child. The fourth key also joins four held
/// nodes of the four kinds (a node of four, a leaf, a Step and a verifier
/// Join) into one receipt of the sizes' sum plus three.
///
/// The fourth key's tape is past the 4,096 permutation calls that sixteen
/// binary powers of the transcript coordinate index, so the fresh claims
/// of this registration carry seventeen (`Cycle::transcript_powers`).
#[test]
fn four_held_payment_nodes_join_under_one_opening() {
    let started = Instant::now();
    let step = StepProgram::from_lean_wprg(PAYMENT_WPRG).unwrap();
    let t = Instant::now();
    let tree = register_four(FIRST);
    let registered = t.elapsed();
    assert_eq!(tree.shared_arity(), Some(4));
    assert_eq!(tree.transcript_powers(), 17);
    eprintln!(
        "four children: registered in {registered:?}: step key dimensions {:?}, links {:?}, free hash rows {}, free table bits {}",
        tree.dimensions(),
        tree.link_dimensions(),
        tree.free_hash_instances(),
        tree.free_table_bits()
    );
    eprintln!("four children: table segments {:?}", tree.segments());
    for (name, kind) in [("leaf", 0), ("step", 1), ("join", 2), ("fourth", 3)] {
        eprintln!(
            "four children: {name} key Keccak rows [all, paths, transcript, program] {:?}",
            tree.hash_rows(kind).unwrap()
        );
    }
    let join_program = tree.join_program().unwrap();
    let witness = |book: Book, ops: Ops| {
        let given: Vec<u64> = book.into_iter().chain(ops).collect();
        step.witness(&given).unwrap()
    };
    let (zero, one) = (count(0), count(1));
    let leaf = tree.leaf([1; 32]).unwrap();
    let shard: [Ops; 4] = core::array::from_fn(|i| ops(i as u64, 0));
    let books: [Book; 4] = core::array::from_fn(|i| pay(FIRST, shard[i]));
    let first = tree.program().leaf_digest(&FIRST).unwrap();
    let digests: [_; 4] =
        core::array::from_fn(|i| tree.program().digest(first, &shard[i], &books[i]).unwrap());
    // The left comb: the first with the second, the result with each next.
    let mut comb_trace = vec![];
    let (mut book, mut digest) = (books[0], digests[0]);
    let mut partial = vec![];
    for i in 1..4 {
        comb_trace.extend(merge_trace(book, books[i]));
        book = merge(book, books[i]);
        digest = join_program.join_digest(digest, digests[i], &[], &book).unwrap();
        partial.push(book);
    }

    // (a) Four held Steps from the leaf, joined in one node.
    let mut held = vec![];
    let mut hold = vec![];
    for i in 0..4 {
        let t = Instant::now();
        let seed = [30 + i as u8; 32];
        held.push(tree.advance_held(zero, &leaf, &witness(FIRST, shard[i]), seed).unwrap());
        hold.push(t.elapsed());
    }
    // Two nodes are not this key's children.
    let two = vec![tree.leaf_held([40; 32]).unwrap(), tree.leaf_held([41; 32]).unwrap()];
    assert!(tree.join_shared(two, &merge_trace(FIRST, FIRST), [42; 32]).is_err());
    let t = Instant::now();
    let shared = tree.join_shared(held, &comb_trace, [43; 32]).unwrap();
    let shared_join = t.elapsed();

    // (b) The same four Steps closed, joined by three verifier Joins.
    let mut closed = vec![];
    let mut close = vec![];
    for i in 0..4 {
        let t = Instant::now();
        let seed = [30 + i as u8; 32];
        closed.push(tree.advance(zero, &leaf, &witness(FIRST, shard[i]), seed).unwrap());
        close.push(t.elapsed());
    }
    let mut joins = vec![];
    let (mut size, mut joined, mut left) = (1, closed[0].clone(), books[0]);
    for i in 1..4 {
        let t = Instant::now();
        let seed = [50 + i as u8; 32];
        joined = tree
            .join((count(size), &joined), (one, &closed[i]), &merge_trace(left, books[i]), seed)
            .unwrap();
        joins.push(t.elapsed());
        (size, left) = (size + 2, partial[i - 1]);
    }
    assert_eq!(size, 7);

    // (c) A Step over the four-child receipt.
    let ops_e = ops(4, 0);
    let book_e = pay(book, ops_e);
    let digest_e = tree.program().digest(digest, &ops_e, &book_e).unwrap();
    let stepped = tree.advance(count(7), &shared, &witness(book, ops_e), [60; 32]).unwrap();

    // (d) Four held nodes of the four kinds under the fourth key: a node of
    // four Steps (kind 3), a leaf (kind 0), a Step (kind 1) and a verifier
    // Join of two closed Steps (kind 2).
    let mut steps = vec![];
    for i in 0..4 {
        let seed = [70 + i as u8; 32];
        steps.push(tree.advance_held(zero, &leaf, &witness(FIRST, shard[i]), seed).unwrap());
    }
    let node = tree.join_shared_held(steps, &comb_trace, [74; 32]).unwrap();
    assert_eq!((node.count(), node.kind()), (count(7), 3));
    let leaf_node = tree.leaf_held([75; 32]).unwrap();
    let step_node = tree.advance_held(zero, &leaf, &witness(FIRST, shard[2]), [76; 32]).unwrap();
    let pair = merge(books[0], books[1]);
    let join_node = tree
        .join_held((one, &closed[0]), (one, &closed[1]), &merge_trace(books[0], books[1]), [77; 32])
        .unwrap();
    assert_eq!((join_node.count(), join_node.kind()), (count(3), 2));
    let pair_digest = join_program.join_digest(digests[0], digests[1], &[], &pair).unwrap();
    let mut mixed_trace = vec![];
    let (mut mixed_book, mut mixed_digest) = (book, digest);
    for (next, next_digest) in [(FIRST, first), (books[2], digests[2]), (pair, pair_digest)] {
        mixed_trace.extend(merge_trace(mixed_book, next));
        mixed_book = merge(mixed_book, next);
        mixed_digest = join_program.join_digest(mixed_digest, next_digest, &[], &mixed_book).unwrap();
    }
    let mixed = tree
        .join_shared(vec![node, leaf_node, step_node, join_node], &mixed_trace, [78; 32])
        .unwrap();

    let keys = (
        tree.key_digests(),
        tree.join_key_digest().unwrap(),
        tree.shared_key_digest().unwrap(),
    );
    drop(tree);

    // A receiver that holds the two descriptors and the first book.
    let receiver = register_four(FIRST);
    assert_eq!(
        (
            receiver.key_digests(),
            receiver.join_key_digest().unwrap(),
            receiver.shared_key_digest().unwrap()
        ),
        keys
    );
    // A tree of two children per node is another registration.
    assert_ne!(register(FIRST).shared_key_digest().unwrap(), keys.2);
    let t = Instant::now();
    let accepted = receiver.verify(count(7), &shared).unwrap();
    let verify_shared = t.elapsed();
    assert_eq!((accepted.state, accepted.digest), (book.to_vec(), digest));
    assert!(accepted.public.is_empty());
    let t = Instant::now();
    let accepted = receiver.verify(count(7), &joined).unwrap();
    let verify_joined = t.elapsed();
    assert_eq!((accepted.state, accepted.digest), (book.to_vec(), digest));
    let accepted = receiver.verify(count(8), &stepped).unwrap();
    assert_eq!((accepted.state, accepted.digest), (book_e.to_vec(), digest_e));
    assert_eq!(accepted.public, ops_e);
    // The node of four kinds: sizes 7, 0, 1 and 3, and three applications.
    let accepted = receiver.verify(count(14), &mixed).unwrap();
    assert_eq!((accepted.state, accepted.digest), (mixed_book.to_vec(), mixed_digest));
    assert!(receiver.verify(count(13), &mixed).is_err());
    // Another size, and another first state word.
    assert!(receiver.verify(count(6), &shared).is_err());
    let mut changed = shared.clone();
    changed[8 * 7] ^= 1;
    assert!(receiver.verify(count(7), &changed).is_err());

    eprintln!(
        "four children, shared Join: children held in {hold:?}, joined in {shared_join:?}; {} B; verified in {verify_shared:?}",
        shared.len()
    );
    eprintln!(
        "four children, three verifier Joins: children closed in {close:?}, joined in {joins:?}; {} B; verified in {verify_joined:?}",
        joined.len()
    );
    eprintln!(
        "four children: step over the shared receipt {} B; node of four kinds {} B; total {:?}",
        stepped.len(),
        mixed.len(),
        started.elapsed()
    );
}

#[test]
fn held_payment_nodes_join_under_one_opening() {
    let started = Instant::now();
    let step = StepProgram::from_lean_wprg(PAYMENT_WPRG).unwrap();
    let t = Instant::now();
    let tree = register(FIRST);
    let registered = t.elapsed();
    assert_eq!((tree.shared_arity(), tree.transcript_powers()), (Some(2), 16));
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

/// Two held payment Steps and their shared Join proved on the CPU and then inside one Vulkan scope
/// ([`dsig_slab::gpu`]): the Steps' tables are committed on the GPU and stay there, and the shared
/// Join opens both through one `pcs::forest` opening on those GPU-held tables. Every byte of the
/// GPU receipt is the CPU receipt's. Prints both times and what ran on the device
/// (`JOIN_GPU_REPS` GPU runs, default 2; the first includes pipeline creation).
#[cfg(feature = "vulkan")]
#[test]
#[ignore = "needs a Vulkan GPU"]
fn shared_join_on_vulkan_has_the_cpu_receipt_bytes() {
    use dsig_slab::gpu::{GpuPolicy, GpuService, set_gpu_policy, try_with_gpu};
    set_gpu_policy(GpuPolicy::Off);
    let step = StepProgram::from_lean_wprg(PAYMENT_WPRG).unwrap();
    let tree = register(FIRST);
    let witness = |book: Book, ops: Ops| {
        let given: Vec<u64> = book.into_iter().chain(ops).collect();
        step.witness(&given).unwrap()
    };
    let zero = count(0);
    let leaf = tree.leaf([1; 32]).unwrap();
    let (ops_a, ops_b) = (ops(0, 0), ops(1, 0));
    let (book_a, book_b) = (pay(FIRST, ops_a), pay(FIRST, ops_b));
    let prove = || {
        let t = Instant::now();
        let held_a = tree.advance_held(zero, &leaf, &witness(FIRST, ops_a), [2; 32]).unwrap();
        let held_b = tree.advance_held(zero, &leaf, &witness(FIRST, ops_b), [4; 32]).unwrap();
        let held = t.elapsed().as_secs_f64() * 1e3;
        let t = Instant::now();
        let shared = tree.join_shared(vec![held_a, held_b], &merge_trace(book_a, book_b), [5; 32]).unwrap();
        (shared, held, t.elapsed().as_secs_f64() * 1e3)
    };
    let (cpu, cpu_held, cpu_join) = prove();
    tree.verify(count(3), &cpu).unwrap();
    let service = GpuService::start().expect("a Vulkan device with subgroup-32 compute");
    let gpu = service.client();
    println!(
        "shared join on {} ({}): CPU two held Steps {cpu_held:.1} ms, shared Join {cpu_join:.1} ms, receipt {} B",
        gpu.info().name,
        gpu.info().device_type,
        cpu.len()
    );
    let reps: usize = std::env::var("JOIN_GPU_REPS").ok().and_then(|s| s.parse().ok()).unwrap_or(2);
    for rep in 0..reps {
        let transfers = gpu.transfer_stats();
        let ((shared, held, join), stats) = try_with_gpu(&gpu, prove).expect("a GPU scope");
        let moved = gpu.transfer_stats().since(&transfers);
        assert!(shared == cpu, "GPU shared Join receipt bytes differ from the CPU receipt's");
        println!(
            "  GPU run {rep}: two held Steps {held:.1} ms, shared Join {join:.1} ms, bytes identical; device: {} commits, \
             {} opens, pcs kernels {:.1} ms, {} dense sessions ({:.1} ms), {} CPU fallbacks; {} jobs, {} uploads {} B, \
             {} downloads {} B",
            stats.binpcs_commits,
            stats.binpcs_opens,
            stats.binpcs_gpu_kernel_ms,
            stats.dense_sessions_started,
            stats.dense_gpu_kernel_ms,
            stats.cpu_fallbacks,
            moved.jobs,
            moved.uploads,
            moved.upload_bytes,
            moved.downloads,
            moved.download_bytes,
        );
    }
}
