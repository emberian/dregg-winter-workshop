//! Payment shards joined under a tree registration.
//!
//! Three payment books start from one registered book. Each is advanced on
//! its own by the Lean-emitted payment program
//! `PanZk.Zkvm.CyclePayment.paymentStep`, four calls to a Step. They are then
//! joined pairwise by `PanZk.Zkvm.CycleMerge.mergeJoin`, which adds two books
//! word by word without wrap, payments continue on a joined book, and the
//! result is joined again. One receipt of the same length as any other
//! states the whole tree. A receiver registers from the two descriptors and
//! the first book alone, decides that receipt, and compares the state and
//! the tree digest with its own request tree.
//! `PanZk.Zkvm.CycleMerge.merged_payments` is the statement a receiver holds
//! outside the failure event, conditional on `CycleSound.Residual`.
//!
//! ```sh
//! DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p panzk-zkvm --test cycle_merge -- --nocapture
//! ```
//!
//! Wall time, receipt bytes, the table's segments and each key's Keccak
//! rows are printed by the test and recorded in docs/notes/cycle-budget.md.
use dsig_sheetpan::StepError;
use dsig_sheetpan::transition::prefix::{Count, Cycle, Digest, Program, Start};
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

struct Node {
    count: Count,
    receipt: Vec<u8>,
    book: Book,
    digest: Digest,
}

fn register(first: Book) -> Cycle {
    let step = StepProgram::from_lean_wprg(PAYMENT_WPRG).unwrap();
    let join = Program::join_from_lean_wprg(MERGE_WPRG).unwrap();
    Cycle::register_tree(step.program().clone(), join, Start::Constant(first.to_vec())).unwrap()
}

/// The compiled Lean key weight (`Dsig.Sheetpan.KeyWeightC`) gives the four keys of a tree
/// registration (leaf, Step, Join and the fourth) the correction and weight
/// `Query::evaluate_at` gives.
#[test]
fn tree_compiled_key_weight() {
    register(FIRST).compiled_key_weight_agrees(0x6b77_0002, 4).unwrap();
}

#[test]
fn payment_shards_join_into_one_receipt() {
    let started = Instant::now();
    let step = StepProgram::from_lean_wprg(PAYMENT_WPRG).unwrap();
    let tree = register(FIRST);
    eprintln!(
        "registered in {:?}: step key dimensions {:?}, links {:?}, free hash rows {}, free table bits {}",
        started.elapsed(),
        tree.dimensions(),
        tree.link_dimensions(),
        tree.free_hash_instances(),
        tree.free_table_bits()
    );
    // The table every key is proved over and each key's Keccak rows.
    eprintln!("table segments {:?}", tree.segments());
    for (name, kind) in [("leaf", 0), ("step", 1), ("join", 2), ("fourth", 3)] {
        eprintln!(
            "{name} key Keccak rows [all, paths, transcript, program] {:?}",
            tree.hash_rows(kind).unwrap()
        );
    }
    let join_program = tree.join_program().unwrap();
    let t = Instant::now();
    let leaf = Node {
        count: count(0),
        receipt: tree.leaf([1; 32]).unwrap(),
        book: FIRST,
        digest: tree.program().leaf_digest(&FIRST).unwrap(),
    };
    eprintln!("leaf in {:?}: {} bytes", t.elapsed(), leaf.receipt.len());
    let advance = |node: &Node, ops: Ops, seed: u8| {
        let given: Vec<u64> = node.book.into_iter().chain(ops).collect();
        let t = Instant::now();
        let receipt = tree
            .advance(node.count, &node.receipt, &step.witness(&given).unwrap(), [seed; 32])
            .unwrap();
        eprintln!("step in {:?}: {} bytes", t.elapsed(), receipt.len());
        let book = pay(node.book, ops);
        Node {
            count: count(node.count[0] + 1),
            receipt,
            book,
            digest: tree.program().digest(node.digest, &ops, &book).unwrap(),
        }
    };
    let join = |l: &Node, r: &Node, seed: u8| {
        let t = Instant::now();
        let receipt = tree
            .join(
                (l.count, &l.receipt),
                (r.count, &r.receipt),
                &merge_trace(l.book, r.book),
                [seed; 32],
            )
            .unwrap();
        eprintln!("join in {:?}: {} bytes", t.elapsed(), receipt.len());
        let book = merge(l.book, r.book);
        Node {
            count: count(l.count[0] + r.count[0] + 1),
            receipt,
            book,
            digest: join_program
                .join_digest(l.digest, r.digest, &[], &book)
                .unwrap(),
        }
    };

    // Three shards from the one leaf receipt: two Steps, one Step, none.
    let a = advance(&advance(&leaf, ops(0, 0), 2), ops(0, 1), 3);
    let b = advance(&leaf, ops(1, 0), 4);
    // A Join of two Steps, a Step after a Join, a Join of that with a leaf.
    let ab = join(&a, &b, 5);
    let paid = advance(&ab, ops(2, 0), 6);
    let root = join(&paid, &leaf, 7);
    assert_eq!(root.count, count(6));
    // Three leaves: the three balances total three registered books.
    assert_eq!(root.book.iter().sum::<u64>(), 3 * FIRST.iter().sum::<u64>());
    // The four keys of the registration: leaf, Step, Join and the fourth
    // key, under which no receipt is issued.
    let digests = (
        tree.key_digests(),
        tree.join_key_digest().unwrap(),
        tree.shared_key_digest().unwrap(),
    );
    let short = |id: &[u8; 50]| id[..8].iter().map(|b| format!("{b:02x}")).collect::<String>();
    eprintln!(
        "key digests: leaf {} step {} join {} fourth {}",
        short(&digests.0[0]),
        short(&digests.0[1]),
        short(&digests.1),
        short(&digests.2)
    );
    assert_ne!(digests.1, digests.2);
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
    let named = [
        ("leaf", &leaf),
        ("step", &a),
        ("step", &b),
        ("join", &ab),
        ("step", &paid),
        ("join", &root),
    ];
    for (name, node) in named {
        let t = Instant::now();
        let accepted = receiver.verify(node.count, &node.receipt).unwrap();
        eprintln!("{name} verified in {:?}", t.elapsed());
        assert_eq!(accepted.state, node.book);
        assert_eq!(accepted.digest, node.digest);
    }
    // The words the latest node publishes: a Step's four calls, nothing
    // for a Join or a leaf beyond the zeros of a leaf's statement.
    assert_eq!(receiver.verify(paid.count, &paid.receipt).unwrap().public, ops(2, 0));
    assert!(receiver.verify(root.count, &root.receipt).unwrap().public.is_empty());
    let sizes: Vec<_> = [&leaf, &a, &b, &ab, &paid, &root]
        .map(|n| n.receipt.len())
        .to_vec();
    assert!(sizes.iter().all(|n| (300_000..600_000).contains(n)), "{sizes:?}");

    // The statement checks a receiver relies on. Word offsets of a tree
    // receipt: tag, five size words, the kind, then the book, the public
    // words and the digest.
    for wrong in [count(5), count(7), count(0)] {
        assert!(matches!(
            receiver.verify(wrong, &root.receipt),
            Err(StepError::BadStatement("wrong cycle count"))
        ));
    }
    let changed = |word: usize, bit: u8| {
        let mut bytes = root.receipt.clone();
        bytes[8 * word] ^= bit;
        bytes
    };
    // The kind: a Join receipt is not a Step receipt (kind 1) and not a
    // receipt of the fourth key (kind 3), which decides it under its own
    // digest. No key has kind 4.
    assert!(receiver.verify(root.count, &changed(6, 3)).is_err());
    assert!(receiver.verify(root.count, &changed(6, 1)).is_err());
    assert!(matches!(
        receiver.verify(root.count, &changed(6, 6)),
        Err(StepError::BadStatement("wrong cycle kind"))
    ));
    // Each book word, a padded public word and a digest word.
    for word in [7, 8, 9, 10, 17, 18, 21] {
        assert!(receiver.verify(root.count, &changed(word, 1)).is_err(), "word {word}");
    }
    let mut bytes = root.receipt.clone();
    *bytes.last_mut().unwrap() ^= 1;
    assert!(receiver.verify(root.count, &bytes).is_err());
    // The children in the other order are another tree: same book,
    // another digest.
    let swapped = receiver
        .join_program()
        .unwrap()
        .join_digest(leaf.digest, paid.digest, &[], &root.book)
        .unwrap();
    assert_ne!(swapped, root.digest);
    // Another first book is another registration: its keys accept none of
    // these receipts, and its own Join does not take them as children.
    let other = register([999_999, 1, 0]);
    assert_ne!(other.key_digests(), digests.0);
    assert_ne!(other.join_key_digest().unwrap(), digests.1);
    assert_ne!(other.shared_key_digest().unwrap(), digests.2);
    for node in [&leaf, &ab, &root] {
        assert!(other.verify(node.count, &node.receipt).is_err());
    }
    // Proved anyway over those children, the result is for a receiver
    // to decide.
    if let Ok(foreign) = other.join(
        (paid.count, &paid.receipt),
        (leaf.count, &leaf.receipt),
        &merge_trace(paid.book, leaf.book),
        [8; 32],
    ) {
        assert!(other.verify(root.count, &foreign).is_err());
        assert!(receiver.verify(root.count, &foreign).is_err());
    }
    // A trace outside the merge relation is refused before proving.
    let mut outside = merge_trace(paid.book, leaf.book);
    outside[6] += 1;
    assert!(
        receiver
            .join((paid.count, &paid.receipt), (leaf.count, &leaf.receipt), &outside, [9; 32])
            .is_err()
    );
    eprintln!("receipts {sizes:?}, total {:?}", started.elapsed());
}
