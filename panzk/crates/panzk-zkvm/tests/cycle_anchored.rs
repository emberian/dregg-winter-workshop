//! Payment shards joined under a tree registration over an anchor.
//!
//! The anchor is the projected join (SDW1, SDF2, SFQ1) of two SSP1
//! receipts of the mixer relation, proved over the 28-variable table of a
//! tree's keys. A leaf continues it: it verifies the SFQ1 proof and starts
//! the registered payment book. Two books are advanced apart from that
//! leaf by `PanZk.Zkvm.CyclePayment.paymentStep`, joined by
//! `PanZk.Zkvm.CycleMerge.mergeJoin`, and a payment follows on the joined
//! book. Every receipt states the anchor graph's outputs, and a receiver
//! that registers from the graph, the two descriptors and the first book
//! reads them from each node.
//!
//! The two children of a Join have one anchor, the anchor `a` of
//! `PanZk.Zkvm.CycleSound.Residual.join`. A second anchor of the same
//! graph, with other outputs, starts another tree: the issuer refuses to
//! join across the two, and a candidate Join proved anyway is not accepted
//! under either anchor.
//!
//! ```sh
//! DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p panzk-zkvm --test cycle_anchored -- --nocapture
//! ```
use dsig_sheetpan::StepError;
use dsig_sheetpan::transition::join::prefix::{Count, Cycle, Digest, Program, Size, Start};
use dsig_sheetpan::transition::join::{Graph, Node, Source};
use dsig_sheetpan::transition::{Lane, State, Transition};
use panzk_zkvm::word_ivc::cycle::{PAYMENT_WPRG, StepProgram};
use std::time::Instant;

const MIX: &[u8] =
    include_bytes!("../../../../dsig-v2/crates/dsig-sheetpan/descriptors/transition_mixer.wprg");
const MERGE_WPRG: &[u8] =
    include_bytes!("../../../../dsig-v2/crates/dsig-sheetpan/descriptors/cycle_merge.wprg");
const INITIAL: State = [1, 17, 23, 41];
const LANES: usize = 3;
type Book = [u64; 3];
type Ops = [u64; 8];
const FIRST: Book = [1_000_000, 0, 0];

fn count(n: u64) -> Count {
    [n, 0, 0, 0, 0]
}

fn mix([a, b, c, d]: State, message: u64) -> State {
    [b, c, d, a ^ message ^ (b & c)]
}

// One SSP1 receipt of three mixer updates from `from`.
fn seal(relation: &Transition, from: State, messages: [u64; LANES], seed: u8) -> (State, Vec<u8>) {
    let mut state = from;
    let lanes: Vec<Lane> = messages
        .iter()
        .map(|&m| {
            let next = mix(state, m);
            let mut lane = [0; 64];
            lane[..4].copy_from_slice(&state);
            lane[4..8].copy_from_slice(&next);
            lane[8] = m;
            state = next;
            lane
        })
        .collect();
    (state, relation.append(from, None, &lanes, [seed; 32]).unwrap())
}

fn graph(relation: &Transition) -> Graph<'_> {
    let nodes = [
        Node::Seal {
            from: Source::Literal(INITIAL),
            steps: LANES as u64,
        },
        Node::Seal {
            from: Source::Node(0),
            steps: LANES as u64,
        },
    ];
    Graph::new(relation, &nodes).unwrap().bridge().unwrap()
}

// The outputs of one anchor of the graph and its SFQ1 proof over the
// 28-variable table.
fn anchor(relation: &Transition, messages: [[u64; LANES]; 2], seed: u8) -> ([State; 2], Vec<u8>) {
    let (mid, first) = seal(relation, INITIAL, messages[0], seed);
    let (tip, second) = seal(relation, mid, messages[1], seed + 1);
    let graph = graph(relation);
    let (joined, bridge) = graph.prove(&[&first, &second], [seed + 2; 32]).unwrap();
    assert_eq!(joined, tip);
    let folded = graph.fold_join(tip, &bridge, [seed + 3; 32]).unwrap();
    let sfq = graph.register_projected_sized(Size::Wide).unwrap();
    let projected = sfq.prove(tip, &folded, [seed + 4; 32]).unwrap();
    sfq.verify_outputs(&[mid, tip], &projected).unwrap();
    ([mid, tip], projected)
}

// Four calls of one shard's request stream.
fn ops(shard: u64) -> Ops {
    core::array::from_fn(|j| {
        let i = 12 * shard + (j / 2) as u64;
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

fn merge_trace(l: Book, r: Book) -> Vec<u64> {
    l.into_iter().chain(r).chain(merge(l, r)).collect()
}

struct Shard {
    count: Count,
    receipt: Vec<u8>,
    book: Book,
    digest: Digest,
}

fn register<'g, 'a>(graph: &'g Graph<'a>) -> Cycle<'g, 'a> {
    let step = StepProgram::from_lean_wprg(PAYMENT_WPRG).unwrap();
    let join = Program::join_from_lean_wprg(MERGE_WPRG).unwrap();
    graph
        .register_cycle_tree(step.program().clone(), join, Start::Constant(FIRST.to_vec()))
        .unwrap()
}

#[test]
fn payment_shards_join_over_one_anchor() {
    let started = Instant::now();
    let relation = Transition::from_lean_wprg(MIX, LANES).unwrap();
    let (outputs, projected) = anchor(&relation, [[1, 2, 3], [4, 5, 6]], 1);
    eprintln!("anchor in {:?}: {} bytes", started.elapsed(), projected.len());
    let step = StepProgram::from_lean_wprg(PAYMENT_WPRG).unwrap();
    let issuer_graph = graph(&relation);
    let t = Instant::now();
    let tree = register(&issuer_graph);
    eprintln!(
        "registered in {:?}: step key dimensions {:?}, links {:?}, free hash rows {}, free table bits {}",
        t.elapsed(),
        tree.dimensions(),
        tree.link_dimensions(),
        tree.free_hash_instances(),
        tree.free_table_bits()
    );
    for (name, kind) in [("leaf", 0), ("step", 1), ("join", 2)] {
        eprintln!(
            "{name} key Keccak rows [all, paths, transcript, program] {:?}",
            tree.hash_rows(kind).unwrap()
        );
    }
    let join_program = tree.join_program().unwrap();
    let begin = |outputs: [State; 2], projected: &[u8], seed: u8| {
        let t = Instant::now();
        let receipt = tree.begin(outputs[1], projected, [seed; 32]).unwrap();
        eprintln!("leaf in {:?}: {} bytes", t.elapsed(), receipt.len());
        Shard {
            count: count(0),
            receipt,
            book: FIRST,
            digest: [0; 4],
        }
    };
    let advance = |node: &Shard, ops: Ops, seed: u8| {
        let given: Vec<u64> = node.book.into_iter().chain(ops).collect();
        let t = Instant::now();
        let receipt = tree
            .advance(node.count, &node.receipt, &step.witness(&given).unwrap(), [seed; 32])
            .unwrap();
        eprintln!("step in {:?}: {} bytes", t.elapsed(), receipt.len());
        let book = pay(node.book, ops);
        Shard {
            count: count(node.count[0] + 1),
            receipt,
            book,
            digest: tree.program().digest(node.digest, &ops, &book).unwrap(),
        }
    };

    // Two books advanced apart from the one leaf, joined, and paid from.
    let leaf = begin(outputs, &projected, 20);
    let a = advance(&leaf, ops(0), 21);
    let b = advance(&leaf, ops(1), 22);
    let t = Instant::now();
    let receipt = tree
        .join(
            (a.count, &a.receipt),
            (b.count, &b.receipt),
            &merge_trace(a.book, b.book),
            [23; 32],
        )
        .unwrap();
    eprintln!("join in {:?}: {} bytes", t.elapsed(), receipt.len());
    let book = merge(a.book, b.book);
    let ab = Shard {
        count: count(3),
        receipt,
        book,
        digest: join_program.join_digest(a.digest, b.digest, &[], &book).unwrap(),
    };
    let paid = advance(&ab, ops(2), 24);
    assert_eq!(paid.count, count(4));

    // A receiver that holds the graph, the two descriptors and the first
    // book reads the anchor's outputs from every node.
    let receiver_graph = graph(&relation);
    let receiver = register(&receiver_graph);
    assert_eq!(receiver.key_digests(), tree.key_digests());
    assert_eq!(receiver.join_key_digest(), tree.join_key_digest());
    for (name, node) in [("leaf", &leaf), ("step", &a), ("step", &b), ("join", &ab), ("step", &paid)] {
        let t = Instant::now();
        let accepted = receiver.verify(node.count, &node.receipt).unwrap();
        eprintln!("{name} verified in {:?}", t.elapsed());
        assert_eq!(accepted.outputs, outputs);
        assert_eq!(accepted.state, node.book);
        assert_eq!(accepted.digest, node.digest);
    }
    // An output word of the anchor is part of the statement: word seven
    // of a tree receipt is the first word of the first output.
    let mut other = paid.receipt.clone();
    other[8 * 7] ^= 1;
    assert!(receiver.verify(paid.count, &other).is_err());
    // A tree without an anchor is another registration.
    let bare = Cycle::register_tree(
        step.program().clone(),
        Program::join_from_lean_wprg(MERGE_WPRG).unwrap(),
        FIRST.to_vec(),
    )
    .unwrap();
    assert_ne!(bare.key_digests(), receiver.key_digests());
    assert!(bare.verify(leaf.count, &leaf.receipt).is_err());

    // Another anchor of the same graph: other messages, other outputs.
    let (elsewhere, projected) = anchor(&relation, [[7, 8, 9], [10, 11, 12]], 40);
    assert_ne!(elsewhere, outputs);
    let foreign = advance(&begin(elsewhere, &projected, 50), ops(1), 51);
    assert_eq!(
        receiver.verify(foreign.count, &foreign.receipt).unwrap().outputs,
        elsewhere
    );
    // The issuer does not join across two anchors.
    let across = merge_trace(a.book, foreign.book);
    assert!(matches!(
        tree.join(
            (a.count, &a.receipt),
            (foreign.count, &foreign.receipt),
            &across,
            [52; 32]
        ),
        Err(StepError::BadStatement("the children of a join have one anchor"))
    ));
    // Proved anyway, the candidate states the left child's anchor, and the
    // receiver accepts it under neither anchor.
    let candidate = tree
        .join_candidate(
            (a.count, &a.receipt),
            (foreign.count, &foreign.receipt),
            &across,
            [53; 32],
        )
        .unwrap();
    assert!(receiver.verify(count(3), &candidate).is_err());
    // The same candidate over two children of one anchor is accepted, so
    // what the receiver decided against above is the second anchor.
    let same = tree
        .join_candidate(
            (a.count, &a.receipt),
            (b.count, &b.receipt),
            &merge_trace(a.book, b.book),
            [23; 32],
        )
        .unwrap();
    assert_eq!(same, ab.receipt);
    eprintln!(
        "receipts {:?}, total {:?}",
        [&leaf, &a, &b, &ab, &paid].map(|n| n.receipt.len()),
        started.elapsed()
    );
}
