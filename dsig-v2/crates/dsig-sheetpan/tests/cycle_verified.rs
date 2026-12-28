//! A verified leaf of the cycle, end to end (prototype, unproved as a whole: see below).
//!
//! A small word-only slab circuit (the blinded-port buyer leg on `buyer_leg_fixture`, one touched
//! wiring block over a 2^15-bit table) is proved transparently twice. Each proof's compiled wiring receiver run (`transparent_receiver_runs`)
//! is laid into the `leafrows` slots of a verified leaf, whose recorded rows are the wiring
//! receiver's with block 0's weight read from a slot (`leaf-rows wiring`,
//! `Dsig.Verifier.WiringCDeferRows.wiringD_leaf`), and whose carry claims that slot's value as the
//! wiring weight `W~` at block 0's point `r ‖ ρ_0 ‖ bits(sel_0)` (`Dsig.Sheetpan.Carry.template`,
//! `CycleVerified.carry_claim`). The tree registration (`Cycle::register_tree_deferred`, the payment
//! and merge programs) holds that weight as a deferred map, evaluated by the flat receiver's own
//! compiled kernel (`dsig_slab::WiringWeight`, `WiringC.evalAt false`); with it,
//! `WiringCDefer.receiveD_sound` gives every block's check of the compiled receiver. Two leaves are
//! proved, joined and verified; then four changes that each must be refused: the carried value
//! with one bit changed, one recorded received value changed, block 0's value message changed with
//! the carried value made to fit the rows (only the final receiver's evaluation can refuse it), and
//! the final receiver's deferred evaluator another key's.
//!
//! The first leaf also feeds a single payment Step. Compare the terminal decision with the
//! full Cycle verifier, including a Step over the coupled false leaf and an authentic Join of
//! size one. For per-phase operation counts run the command below with DSIG_SLAB_TRACE=1
//! and `--features dsig-slab/opcount` before `--`, in this test alone (process-wide counters).
//!
//! Prototype: nothing in the leaf yet checks the transcript's Keccak chain (`TranscriptHolds`), the
//! binding of the flat statement to the leaf's stated state, the other blocks' weights (computed in
//! the rows), or the word rows, claim batch and opening receivers.
//!
//! The rows (`tests/descriptors/leaf_buyer_leg.wiring.spg`) and the receiver statement they are
//! emitted from (`.run`) are `scripts/emit-all` job `dsig/leaf-buyer-leg`.
//!
//! ```sh
//! DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p dsig-sheetpan --test cycle_verified -- --ignored --nocapture
//! ```
use dsig_binfield::{BinExt as E, BinTarget, Destination, GF2_64};
use dsig_field::rng::XofRng;
use dsig_sheetpan::StepError;
use dsig_sheetpan::transition::prefix::{Accepted, Coord, Count, Cycle, Deferred, Program, Recorded, Start};
use dsig_slab::WiringWeight;
use dsig_slab::blinded_port::{BUYER_LEG_SLBC, buyer_leg_fixture};
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, ReceiverRun, prove_slab_circuit_transparent, transparent_receiver_runs,
    verify_slab_circuit_transparent,
};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

const PAYMENT: &[u8] = include_bytes!("../descriptors/cycle_payment.wprg");
const MERGE: &[u8] = include_bytes!("../descriptors/cycle_merge.wprg");
const ROWS: &[u8] = include_bytes!("descriptors/leaf_buyer_leg.wiring.spg");
const STATEMENT: &[u8] = include_bytes!("descriptors/leaf_buyer_leg.wiring.run");
const CONTEXT: &[u8] = b"dsig-sheetpan/tests/cycle_verified";
const TARGET: BinTarget = BinTarget::Everyday80;
const DEST: Destination = Destination::Offchain;
/// `Dsig.Verifier.FlatC`'s kind of the wiring's run.
const WIRING: u64 = 3;

type Book = [u64; 3];

fn count(n: u64) -> Count {
    [n, 0, 0, 0, 0]
}

fn le_words(bytes: &[u8]) -> Vec<u64> {
    bytes.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect()
}

fn merge_trace(l: Book, r: Book) -> Vec<u64> {
    l.into_iter().chain(r).chain(core::array::from_fn::<u64, 3, _>(|i| l[i] + r[i])).collect()
}

fn flip(x: E) -> E {
    let mut y = x;
    y.0[0] = GF2_64(y.0[0].0 ^ 1);
    y
}

/// One transparent proof of the buyer leg and its wiring receiver's run.
fn wiring_run(circuit: &LoadedSlabCircuit, seed: u8) -> ReceiverRun {
    let (public, witness) = buyer_leg_fixture();
    let t = Instant::now();
    let mut rng = XofRng::from_seed([seed; 32]);
    let proof = prove_slab_circuit_transparent(circuit, &public, &witness, CONTEXT, TARGET, DEST, &mut rng).unwrap();
    let proved = t.elapsed();
    verify_slab_circuit_transparent(circuit, &public, CONTEXT, TARGET, DEST, &proof).unwrap();
    let runs = transparent_receiver_runs(circuit, &public, CONTEXT, TARGET, DEST, &proof).unwrap();
    eprintln!(
        "flat proof {seed}: {} B, proved in {proved:?}; receiver runs (kind, received, drawn) {:?}",
        proof.byte_len(),
        runs.iter().map(|r| (r.kind, r.received.len(), r.drawn.len())).collect::<Vec<_>>()
    );
    runs.into_iter().find(|r| r.kind == WIRING).expect("a wiring run")
}

/// Where the recorded rows read the run (`LeafRows.lean`): the zero slot, the received values
/// from slot 1, the challenges after them, then the carried value.
struct Lay {
    received: usize,
    drawn: usize,
}

impl Lay {
    fn of(run: &ReceiverRun) -> Self {
        Self { received: run.received.len(), drawn: run.drawn.len() }
    }
    fn draw(&self, d: usize) -> usize {
        1 + self.received + d
    }
    fn value(&self) -> usize {
        1 + self.received + self.drawn
    }
}

/// The first touched block's point, `r` (the first `mu` challenges), the block's `v` round
/// challenges (the next `v`), then the bits of `off >> v` up to the table's variables
/// (`WiringC.Focus`, `focusCoord`).
fn block_point(run: &ReceiverRun, weight: &WiringWeight) -> Vec<Coord> {
    let (mu, n) = (weight.mu(), weight.table_vars());
    let a = run.a as usize;
    let (off, v) = (run.words[a] as usize, run.words[a + 1] as usize);
    let lay = Lay::of(run);
    (0..mu + v)
        .map(|d| Coord::Slot(lay.draw(d)))
        .chain((0..n - v).map(|j| Coord::Bit((off >> v) >> j & 1 == 1)))
        .collect()
}

fn point_values(point: &[Coord], values: &[(usize, E)]) -> Vec<E> {
    point
        .iter()
        .map(|c| match *c {
            Coord::Slot(s) => values.iter().find(|(t, _)| *t == s).unwrap().1,
            Coord::Bit(b) => if b { E::ONE } else { E::ZERO },
        })
        .collect()
}

/// The run's values at their slots, and the carried value `W~(point)`.
fn slot_values(run: &ReceiverRun, point: &[Coord], weight: &WiringWeight) -> Vec<(usize, E)> {
    let lay = Lay::of(run);
    let mut values: Vec<(usize, E)> = run.received.iter().enumerate().map(|(n, &x)| (1 + n, x)).collect();
    values.extend(run.drawn.iter().enumerate().map(|(d, &x)| (lay.draw(d), x)));
    let w = measured("initial flat weight", || weight.at(&point_values(point, &values))).expect("the weight evaluates");
    values.push((lay.value(), w));
    values
}

fn deferred(weight: Arc<WiringWeight>, calls: Arc<AtomicUsize>) -> Vec<Deferred> {
    let k = weight.mu() + weight.table_vars();
    vec![Deferred {
        index: 0,
        eval: Box::new(move |x: &[E]| {
            calls.fetch_add(1, Ordering::Relaxed);
            weight.at(&x[..k]).ok_or_else(|| "wiring weight".to_string())
        }),
    }]
}

// CyclePayment.callRows, with both single and double transfers. The second amount
// is zero or one, so the prefix scan is zero or all ones.
fn payment(tree: &Cycle, start: Book) -> (Vec<u64>, Accepted) {
    let [mut payer, mut recipient, mut fees] = start;
    let public = vec![17, 0, 19, 1, 23, 0, 29, 1];
    let mut trace = start.to_vec();
    trace.extend_from_slice(&public);
    trace.push(1);
    for pair in public.chunks_exact(2) {
        let (x, y) = (pair[0], pair[1]);
        payer -= x + 1;
        recipient += x;
        fees += 1;
        trace.extend([x - 1, x + 1, payer, recipient, fees, y.wrapping_neg(), y, y + y]);
        payer -= y + y;
        recipient += y;
        fees += y;
        trace.extend([payer, recipient, fees]);
    }
    let state = vec![start[0] - 96, start[1] + 90, start[2] + 6];
    let p = tree.program();
    let digest = p.digest(p.leaf_digest(&start).unwrap(), &public, &state).unwrap();
    (trace, Accepted { state, public, digest })
}

fn measured<T>(name: &str, f: impl FnOnce() -> T) -> T {
    let before = dsig_field::traffic::snapshot();
    let (result, tap) = dsig_field::duplex::with_duplex_tap(f);
    let work = dsig_field::traffic::snapshot().since(before);
    eprintln!("{name}: {} duplex calls, {} flushed words, {work}", tap.calls.len(), tap.absorbed.len());
    result
}

fn map_calls(tree: &Cycle, flat: &AtomicUsize) -> [usize; 5] {
    let mut calls = [0; 5];
    for (kind, n) in calls[..4].iter_mut().enumerate() {
        *n = tree.key_weight_work(kind).unwrap()[3];
    }
    calls[4] = flat.load(Ordering::Relaxed);
    calls
}

fn terminal_step(
    tree: &Cycle, base: &[u8], start: Book, flat: &AtomicUsize, weight: &WiringWeight,
) -> (Vec<u8>, Accepted) {
    let (trace, expected) = payment(tree, start);
    let before = map_calls(tree, flat);
    let step = tree.advance(count(0), base, &trace, [21; 32]).unwrap();
    let after = map_calls(tree, flat);
    // One fresh Base, then the degree-82 restriction: one endpoint apiece,
    // both maps on each of the 81 interior points. No Step or Join tape.
    assert_eq!(std::array::from_fn(|i| after[i] - before[i]), [83, 0, 0, 0, 82]);
    eprintln!("Step {} bytes, issuance map calls {before:?} -> {after:?}", step.len());
    assert_eq!(tree.verify(count(1), &step).unwrap(), expected);
    let before = map_calls(tree, flat);
    let got = measured("one-Step decision", || tree.verify_one_step(&step, &expected)).unwrap();
    assert_eq!(got, expected);
    let after = map_calls(tree, flat);
    assert_eq!(std::array::from_fn(|i| after[i] - before[i]), [1, 0, 0, 0, 1]);

    // Isolate this map at the actual accepted point. Count this replay separately:
    // the carried equation above already paid for it, the Base tape and the blend.
    let carry = tree.carry_words(count(1), &step).unwrap();
    let point: Vec<_> = carry.chunks_exact(5).take(weight.mu() + weight.table_vars())
        .map(|c| E(core::array::from_fn(|j| GF2_64(c[j])))).collect();
    measured("terminal flat weight replay", || weight.at(&point)).unwrap();

    for field in 0..3 {
        let mut wrong = expected.clone();
        match field {
            0 => wrong.state[0] ^= 1,
            1 => wrong.public[0] ^= 1,
            _ => wrong.digest[0] ^= 1,
        }
        assert!(matches!(tree.verify_one_step(&step, &wrong), Err(StepError::BadStatement(_))));
    }
    // SCYC tag, five count words, kind, work, then 224 five-word carry slots.
    let carry = (7 + tree.program().statement_words()) * 8;
    // The last sibling ends before the nonce and empty canopy count.
    for byte in [8, 48, carry + 220 * 40, carry + 221 * 40, carry + 223 * 40, step.len() - 17] {
        let mut changed = step.clone();
        changed[byte] ^= 1;
        assert!(tree.verify_one_step(&changed, &expected).is_err(), "byte {byte}");
        assert!(tree.verify(count(1), &changed).is_err(), "full verifier, byte {byte}");
    }
    assert!(tree.verify_one_step(base, &expected).is_err());
    (step, expected)
}

fn refused_by_scalar(tree: &Cycle, bytes: &[u8], expected: &Accepted) {
    for result in [tree.verify(count(1), bytes), tree.verify_one_step(bytes, expected)] {
        assert!(matches!(result, Err(StepError::Verifier(ref why)) if why == "cycle terminal scalar"), "{result:?}");
    }
}

#[test]
#[ignore = "heavy: two tree registrations and eight cycle nodes over 2^28-bit tables"]
fn verified_leaves_join_and_the_receiver_decides_their_carries() {
    let circuit = LoadedSlabCircuit::from_slbc_bytes(BUYER_LEG_SLBC).unwrap();
    let plan = circuit.build_plan(&buyer_leg_fixture().0).unwrap();
    let (a, b, words) = plan.wiring.receiver_statement(&plan.layout);
    let file = le_words(STATEMENT);
    assert_eq!((file[0], file[1], &file[2..]), (a, b, &words[..]), "the emitted statement is this circuit's");
    let weight = Arc::new(WiringWeight::new(words.clone()).expect("the wiring's weight"));
    eprintln!(
        "buyer leg: table 2^{}, wiring {} words, {b} touched blocks, mu {}",
        plan.layout.bit_vars(),
        words.len(),
        weight.mu()
    );

    let runs = [wiring_run(&circuit, 1), wiring_run(&circuit, 2)];
    for run in &runs {
        assert_eq!((run.a, run.b, &run.words), (a, b, &words), "a proof's run has the circuit's statement");
    }
    let lay = Lay::of(&runs[0]);
    let point = block_point(&runs[0], &weight);
    let rec = Recorded::new(ROWS.to_vec(), vec![], point.clone(), lay.value(), 0).unwrap();
    eprintln!(
        "recorded wiring rows: leafrows 2^{} bits, {} received values, {} challenges, point of {} coordinates",
        rec.vars(),
        lay.received,
        lay.drawn,
        point.len()
    );

    let t = Instant::now();
    let step = Program::from_lean_wprg(PAYMENT).unwrap();
    let join = Program::join_from_lean_wprg(MERGE).unwrap();
    let calls = Arc::new(AtomicUsize::new(0));
    let tree =
        Cycle::register_tree_deferred(step.clone(), join.clone(), Start::Verified(rec.clone()), 2, deferred(weight.clone(), calls.clone()))
            .unwrap();
    eprintln!("registered in {:?}; table segments {:?}", t.elapsed(), tree.segments());
    for (name, kind) in [("leaf", 0), ("step", 1), ("join", 2), ("fourth", 3)] {
        eprintln!("{name} tape [steps, products, registers, calls] {:?}", tree.key_weight_work(kind as usize).unwrap());
        eprintln!("{name} key Keccak rows [all, paths, transcript, program] {:?}", tree.hash_rows(kind).unwrap());
    }

    let books: [Book; 2] = [[1_000_000, 0, 0], [250_000, 7, 3]];
    let values: Vec<Vec<(usize, E)>> = runs.iter().map(|r| slot_values(r, &point, &weight)).collect();
    let leaf = |book: &Book, values: &[(usize, E)], seed: u8| {
        let t = Instant::now();
        let r = tree.leaf_verified_held(book, values, [seed; 32]).and_then(|h| tree.close(h));
        (r, t.elapsed())
    };
    let mut leaves = vec![];
    for (i, (book, v)) in books.iter().zip(&values).enumerate() {
        let (r, took) = leaf(book, v, 10 + i as u8);
        let r = r.unwrap();
        eprintln!("verified leaf {i}: {} B, proved in {took:?}", r.len());
        let t = Instant::now();
        let got = measured("Base decision", || tree.verify(count(0), &r)).unwrap();
        eprintln!("verified leaf {i} received in {:?}", t.elapsed());
        assert_eq!(got.state, book.to_vec());
        leaves.push(r);
    }
    let (receipt, expected) = terminal_step(&tree, &leaves[0], books[0], &calls, &weight);
    let t = Instant::now();
    let joined = tree
        .join((count(0), &leaves[0]), (count(0), &leaves[1]), &merge_trace(books[0], books[1]), [20; 32])
        .unwrap();
    eprintln!("join: {} B, proved in {:?}", joined.len(), t.elapsed());
    let t = Instant::now();
    let got = tree.verify(count(1), &joined).unwrap();
    let received = t.elapsed();
    let x: Vec<E> = (0..weight.mu() + weight.table_vars()).map(|i| E([GF2_64(i as u64 + 3), GF2_64(5), GF2_64(0), GF2_64(7), GF2_64(1)])).collect();
    let t = Instant::now();
    weight.at(&x).unwrap();
    eprintln!("join received in {received:?}, of which one deferred evaluation {:?}", t.elapsed());
    assert_eq!(got.state, merge_trace(books[0], books[1])[6..].to_vec());

    // Supply the Join's *own* accepted statement so the wrong-kind check is decisive.
    assert!(matches!(tree.verify_one_step(&joined, &got), Err(StepError::BadStatement("expected a cycle Step"))));

    // A receipt a change must not get past: refused by the prover (the rows do not hold) or by
    // the receiver.
    let refused = |r: Result<Vec<u8>, dsig_sheetpan::StepError>, n: u64| match r {
        Err(e) => format!("by the prover: {e:?}"),
        Ok(receipt) => match tree.verify(count(n), &receipt) {
            Err(e) => format!("by the receiver: {e:?}"),
            Ok(_) => panic!("a changed leaf was accepted"),
        },
    };
    let lay1 = Lay::of(&runs[1]);

    // The carried value with one bit changed: block 0's check row reads it.
    let mut changed = values[1].clone();
    let at = changed.iter().position(|(s, _)| *s == lay1.value()).unwrap();
    changed[at].1 = flip(changed[at].1);
    eprintln!("carried value changed: refused {}", refused(leaf(&books[1], &changed, 30).0, 0));

    // One recorded received value changed (block 0's first round message).
    let mut changed = values[1].clone();
    let first_round = 1 + runs[1].b as usize;
    let at = changed.iter().position(|(s, _)| *s == first_round).unwrap();
    changed[at].1 = flip(changed[at].1);
    eprintln!("received value changed: refused {}", refused(leaf(&books[1], &changed, 32).0, 0));

    // Block 0's value message changed, and the carried value made to fit the rows (claim = value ·
    // weight): the leaf is proved, and only the final receiver's evaluation of the deferred map can
    // refuse it, alone and joined.
    let v0 = runs[1].words[runs[1].a as usize + 1] as usize;
    let value_slot = 1 + runs[1].b as usize + 2 * v0;
    let mut changed = values[1].clone();
    let vi = changed.iter().position(|(s, _)| *s == value_slot).unwrap();
    let wi = changed.iter().position(|(s, _)| *s == lay1.value()).unwrap();
    let (value, w) = (changed[vi].1, changed[wi].1);
    let moved = flip(value);
    changed[vi].1 = moved;
    changed[wi].1 = value * w * moved.inverse();
    let (bad, _) = leaf(&books[1], &changed, 34);
    let bad = bad.expect("the rows hold for a value and weight that fit each other");
    let alone = tree.verify(count(0), &bad);
    let (trace, bad_expected) = payment(&tree, books[1]);
    let bad_step = tree.advance(count(0), &bad, &trace, [36; 32]).unwrap();
    refused_by_scalar(&tree, &bad_step, &bad_expected);
    let bad_join =
        tree.join((count(0), &leaves[0]), (count(0), &bad), &merge_trace(books[0], books[1]), [35; 32]).unwrap();
    let joined_bad = tree.verify(count(1), &bad_join);
    eprintln!("block value and carried weight changed together: leaf {:?}, joined {:?}", alone.as_ref().err(), joined_bad.as_ref().err());
    assert!(alone.is_err() && joined_bad.is_err(), "a carried weight that is not the weight at the point is refused");

    // The final receiver's deferred map another key's: the weight of another circuit's wiring.
    let other_circuit = LoadedSlabCircuit::from_slbc_bytes(dsig_sheetpan::RECEIPT_STEP_SLBC).unwrap();
    let other_plan = other_circuit.build_plan(&vec![0; other_circuit.pub_io_len()]).unwrap();
    let (_, _, other_words) = other_plan.wiring.receiver_statement(&other_plan.layout);
    let other = Arc::new(WiringWeight::new(other_words).expect("the other wiring's weight"));
    let other_tree =
        Cycle::register_tree_deferred(step, join, Start::Verified(rec), 2, deferred(other, Arc::default())).unwrap();
    assert_eq!(other_tree.key_digests(), tree.key_digests(), "the keys do not hold the deferred map");
    assert_eq!(other_tree.join_key_digest(), tree.join_key_digest());
    assert_eq!(other_tree.shared_key_digest(), tree.shared_key_digest());
    refused_by_scalar(&other_tree, &receipt, &expected);
    let leaf_other = other_tree.verify(count(0), &leaves[0]);
    let joined_other = other_tree.verify(count(1), &joined);
    eprintln!("another key's evaluator: leaf {:?}, joined {:?}", leaf_other.as_ref().err(), joined_other.as_ref().err());
    assert!(leaf_other.is_err() && joined_other.is_err(), "another key's deferred map refuses the receipts");
}
