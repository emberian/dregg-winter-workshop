//! Held payment nodes opened together.
//!
//! The payment tree of `cycle_merge.rs` (the Lean-emitted
//! `PanZk.Zkvm.CyclePayment.paymentStep` as the Step, `CycleMerge.mergeJoin`
//! as the Join, one registered first book). Nodes are proved without their
//! opening (`Cycle::advance_held`, `Cycle::join_held`): closing one alone
//! (`Cycle::close`) is the receipt `Cycle::advance` makes, and two held nodes
//! of the registration, of any kinds and sizes, are opened together with one
//! `pcs::forest` opening (`Cycle::bundle`). A receiver that holds the two
//! descriptors and the first book decides every node of a bundle
//! (`Cycle::verify_bundle`) and compares each state and digest with its own
//! request tree.
//!
//! ```sh
//! DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p panzk-zkvm --test cycle_bundle -- --nocapture
//! ```
//!
//! Bundle bytes against the two closed receipts, and prove and verify
//! times, are printed by the test.
use dsig_sheetpan::transition::join::prefix::{Count, Cycle, Program, Start};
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

fn register(first: Book) -> Cycle<'static, 'static> {
    let step = StepProgram::from_lean_wprg(PAYMENT_WPRG).unwrap();
    let join = Program::join_from_lean_wprg(MERGE_WPRG).unwrap();
    Cycle::register_tree(step.program().clone(), join, Start::Constant(first.to_vec())).unwrap()
}

fn word(bytes: &[u8], at: usize) -> usize {
    u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap()) as usize
}

// A bundle's node frames and its opening: tag, node count, each frame
// after its byte length, then the opening.
fn split(bundle: &[u8]) -> (Vec<Vec<u8>>, Vec<u8>) {
    let n = word(bundle, 8);
    let mut at = 16;
    let frames = (0..n)
        .map(|_| {
            let len = word(bundle, at);
            at += 8 + len;
            bundle[at - len..at].to_vec()
        })
        .collect();
    (frames, bundle[at..].to_vec())
}

fn assemble(tag: &[u8], frames: &[&Vec<u8>], opening: &[u8]) -> Vec<u8> {
    let mut out = tag[..8].to_vec();
    out.extend((frames.len() as u64).to_le_bytes());
    for frame in frames {
        out.extend((frame.len() as u64).to_le_bytes());
        out.extend(frame.iter());
    }
    out.extend(opening);
    out
}

#[test]
fn held_payment_nodes_share_one_opening() {
    let started = Instant::now();
    let step = StepProgram::from_lean_wprg(PAYMENT_WPRG).unwrap();
    let tree = register(FIRST);
    let join_program = tree.join_program().unwrap();
    let witness = |book: Book, ops: Ops| {
        let given: Vec<u64> = book.into_iter().chain(ops).collect();
        step.witness(&given).unwrap()
    };
    let (zero, one) = (count(0), count(1));
    let leaf = tree.leaf([1; 32]).unwrap();
    let (ops_a, ops_b, ops_c) = (ops(0, 0), ops(1, 0), ops(2, 0));
    let (book_a, book_b, book_c) = (pay(FIRST, ops_a), pay(FIRST, ops_b), pay(FIRST, ops_c));
    let first = tree.program().leaf_digest(&FIRST).unwrap();
    let digest = |ops: &Ops, book: &Book| tree.program().digest(first, ops, book).unwrap();
    let (digest_a, digest_b, digest_c) =
        (digest(&ops_a, &book_a), digest(&ops_b, &book_b), digest(&ops_c, &book_c));

    // (a) A held Step closed alone is the receipt `advance` makes from the
    // same predecessor, witness and seed.
    let t = Instant::now();
    let closed_a = tree.advance(zero, &leaf, &witness(FIRST, ops_a), [2; 32]).unwrap();
    let advance_a = t.elapsed();
    let held = tree.advance_held(zero, &leaf, &witness(FIRST, ops_a), [2; 32]).unwrap();
    assert_eq!((held.count(), held.kind()), (one, 1));
    assert_eq!(tree.close(held).unwrap(), closed_a);
    let t = Instant::now();
    let closed_b = tree.advance(zero, &leaf, &witness(FIRST, ops_b), [4; 32]).unwrap();
    let advance_b = t.elapsed();

    // (b) The same two Steps held, then opened together.
    let t = Instant::now();
    let held_a = tree.advance_held(zero, &leaf, &witness(FIRST, ops_a), [2; 32]).unwrap();
    let held_b = tree.advance_held(zero, &leaf, &witness(FIRST, ops_b), [4; 32]).unwrap();
    let held_time = t.elapsed();
    let t = Instant::now();
    let pair = tree.bundle(vec![held_a, held_b]).unwrap();
    let bundle_time = t.elapsed();

    // (c) A held Join of size two (the closed Step with the leaf) and a held
    // Step of size one, opened together.
    let held_join = tree
        .join_held((one, &closed_a), (zero, &leaf), &merge_trace(book_a, FIRST), [5; 32])
        .unwrap();
    assert_eq!((held_join.count(), held_join.kind()), (count(2), 2));
    let held_c = tree.advance_held(zero, &leaf, &witness(FIRST, ops_c), [6; 32]).unwrap();
    let mixed = tree.bundle(vec![held_join, held_c]).unwrap();
    let book_ab = merge(book_a, FIRST);
    let digest_ab = join_program.join_digest(digest_a, first, &[], &book_ab).unwrap();
    let digests = (tree.key_digests(), tree.join_key_digest());
    drop(tree);

    // A receiver that holds the two descriptors and the first book.
    let receiver = register(FIRST);
    assert_eq!((receiver.key_digests(), receiver.join_key_digest()), digests);
    let t = Instant::now();
    let accepted = receiver.verify(one, &closed_a).unwrap();
    let verify_a = t.elapsed();
    assert_eq!((accepted.state, accepted.digest), (book_a.to_vec(), digest_a));
    let t = Instant::now();
    let accepted = receiver.verify(one, &closed_b).unwrap();
    let verify_b = t.elapsed();
    assert_eq!((accepted.state, accepted.digest), (book_b.to_vec(), digest_b));

    let t = Instant::now();
    let both = receiver.verify_bundle(&[one, one], &pair).unwrap();
    let verify_pair = t.elapsed();
    let statements: Vec<_> = both.iter().map(|a| (a.state.clone(), a.digest)).collect();
    assert_eq!(statements, [(book_a.to_vec(), digest_a), (book_b.to_vec(), digest_b)]);
    assert_eq!(both[0].public, ops_a);
    assert_eq!(both[1].public, ops_b);

    let got = receiver.verify_bundle(&[count(2), one], &mixed).unwrap();
    let statements: Vec<_> = got.iter().map(|a| (a.state.clone(), a.digest)).collect();
    assert_eq!(statements, [(book_ab.to_vec(), digest_ab), (book_c.to_vec(), digest_c)]);

    // (d) What the receiver relies on, one assertion each.
    // The sizes exchanged.
    assert!(receiver.verify_bundle(&[one, count(2)], &mixed).is_err());
    // Too few or too many sizes.
    assert!(receiver.verify_bundle(&[one], &pair).is_err());
    assert!(receiver.verify_bundle(&[one, one, one, one], &pair).is_err());
    // One node's first state word: the bundle's tag, count and first frame
    // length are three words, then the frame's tag, five size words and the
    // kind; the book follows.
    let mut changed = pair.clone();
    changed[8 * (3 + 7)] ^= 1;
    assert!(receiver.verify_bundle(&[one, one], &changed).is_err());
    // The nodes in the other order, with their sizes: the opening's
    // transcript starts from another state.
    let (frames, opening) = split(&mixed);
    assert_eq!(assemble(&mixed, &[&frames[0], &frames[1]], &opening), mixed);
    let reordered = assemble(&mixed, &[&frames[1], &frames[0]], &opening);
    assert!(receiver.verify_bundle(&[one, count(2)], &reordered).is_err());
    // The opening of another bundle.
    let (pair_frames, pair_opening) = split(&pair);
    let crossed = assemble(&pair, &[&pair_frames[0], &pair_frames[1]], &opening);
    assert!(receiver.verify_bundle(&[one, one], &crossed).is_err());
    // A node from another bundle beside one of this bundle's.
    let mingled = assemble(&mixed, &[&frames[0], &pair_frames[1]], &opening);
    assert!(receiver.verify_bundle(&[count(2), one], &mingled).is_err());
    // A bundled node is not a receipt: its frame has no opening.
    assert!(receiver.verify(one, &pair_frames[0]).is_err());
    // The last byte of the opening.
    let mut bytes = pair.clone();
    *bytes.last_mut().unwrap() ^= 1;
    assert!(receiver.verify_bundle(&[one, one], &bytes).is_err());

    // (e) Bytes and times.
    let separate = closed_a.len() + closed_b.len();
    let frame_bytes: usize = pair_frames.iter().map(Vec::len).sum();
    eprintln!(
        "two closed receipts: {} + {} = {separate} B, proved in {:?} + {:?}, verified in {:?} + {:?}",
        closed_a.len(),
        closed_b.len(),
        advance_a,
        advance_b,
        verify_a,
        verify_b
    );
    eprintln!(
        "bundle of the two: {} B ({frame_bytes} B of frames, {} B of the one opening), {:.3} of the two receipts; \
         held in {held_time:?}, opened together in {bundle_time:?}, verified in {verify_pair:?}",
        pair.len(),
        pair_opening.len(),
        pair.len() as f64 / separate as f64
    );
    eprintln!("bundle of a Join and a Step: {} B; total {:?}", mixed.len(), started.elapsed());
    assert!(pair.len() < separate);
}
