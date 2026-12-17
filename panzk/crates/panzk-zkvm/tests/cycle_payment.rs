//! Payments under the general recursive cycle, admitted to a Lair journal.
//!
//! Twelve SemVM payment calls (`payment.sembook`, three independently issued
//! SSP1 blocks) form the history. The first block is checkpointed in the
//! journal. The other two enter through a projected join. The cycle then
//! runs the Lean-emitted payment program `PanZk.Zkvm.CyclePayment.paymentStep`
//! four calls at a time, from the balances the anchored tip commits to. A
//! receiver holding only the journal checkpoint and its own request decides
//! the latest receipt. `paymentStep_sound` relates the registered rows to
//! legal payments. The witness of each step is solved from those rows.
//!
//! ```sh
//! DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p panzk-zkvm --test cycle_payment -- --nocapture
//! ```
use dsig_sheetpan::StepError;
use dsig_sheetpan::transition::join::prefix::{FoldProfile, Start};
use panzk_zkvm::{
    fixed_point_recursion::checkpoint::{
        Balances, EndpointJournal, Ops, PAYMENT_FRAME_BYTES, PaymentRequest, payment_program,
    },
    sem_vm::{HashSpongeKind, SemVmProgram},
    word_ivc::cycle::{PAYMENT_WPRG, StepProgram},
    word_ivc::sem::{EndpointIvc, Frontier, Invocation},
};
use std::time::Instant;

const LANES: usize = 4;
const HASH: HashSpongeKind = HashSpongeKind::TurboShake12;
type Root = [u64; 4];

fn root([payer, recipient, fees]: Balances) -> Root {
    HASH.hash64([0x4452475041590001, payer, recipient, fees, 17, 19, 23, 29])
}

// The receiver's own request stream, shared by the SemVM history and the
// continuation.
fn request(i: u64) -> [u64; 2] {
    [17 + (i * 3) % 11, if i % 3 == 1 { 23 } else { 0 }]
}

// Independent checked arithmetic for expected balances.
fn update([a, b, c]: Balances, [x, y]: [u64; 2]) -> Balances {
    let fee = 1 + u64::from(y != 0);
    let amount = x.checked_add(y).unwrap();
    [
        a.checked_sub(amount).and_then(|v| v.checked_sub(fee)).unwrap(),
        b.checked_add(amount).unwrap(),
        c.checked_add(fee).unwrap(),
    ]
}

fn ops(block: u64) -> Ops {
    core::array::from_fn(|j| request(12 + 4 * block + (j / 2) as u64)[j % 2])
}

fn apply(mut balances: Balances, ops: Ops) -> Balances {
    for pair in ops.chunks_exact(2) {
        balances = update(balances, [pair[0], pair[1]]);
    }
    balances
}

fn count(n: u64) -> [u64; 5] {
    [n, 0, 0, 0, 0]
}

/// A base and four payment blocks, decided by a journal that resumes from
/// its checkpoint image.
///
/// Wall time 48 s with `DSIG_THREADS=4`, of which 28 s is the SemVM history
/// and its projection and about 3.4 s is each payment block. Peak RSS
/// 6.1 GiB. Receipts are 325 to 327 KB and fit the fixed 334,664-byte
/// frame. The journal decides one in 0.24 s including registration.
#[test]
fn payment_cycle_admitted_to_journal() {
    let started = Instant::now();
    let book =
        SemVmProgram::from_lean_book_bytes(include_bytes!("sem_payment/payment.sembook"))
            .unwrap()
            .with_hash_kind(HASH);
    let key = EndpointIvc::register(&book, &[0, 1], LANES).unwrap();
    let genesis_balances: Balances = [1_000_000, 0, 0];
    let mut journal = EndpointJournal::projected(&key, [7; 32], root(genesis_balances)).unwrap();
    let (genesis, _) = journal.frontiers().unwrap();

    // Three SemVM blocks, each issued from its own starting frontier.
    let mut balances = genesis_balances;
    let mut requests = vec![];
    let mut frames = vec![];
    let mut cursors = vec![genesis];
    for block in 0..3u64 {
        let mut arenas = vec![];
        for i in 4 * block..4 * block + 4 {
            let args = request(i);
            let op = Invocation {
                entry: usize::from(args[1] != 0),
                args,
            };
            let [a, b, c] = balances;
            arenas.push((op, vec![a, b, c, 0, 17, 19, 23, 29]));
            balances = update(balances, args);
            requests.push((op, root(balances)));
        }
        let from = *cursors.last().unwrap();
        let (end, frame) = key.append(from, None, &arenas, [block as u8 + 1; 32]).unwrap();
        assert_eq!(end, key.extend(from, &requests[4 * block as usize..]).unwrap());
        cursors.push(end);
        frames.push(frame);
    }
    assert_eq!(balances, [999_633, 351, 16]);
    let (anchor, middle, end) = (cursors[1], cursors[2], cursors[3]);
    assert_eq!(
        end,
        Frontier {
            root: root(balances),
            history: end.history
        }
    );

    // The journal admits the first block and keeps a checkpoint.
    let first = journal
        .verify_extension(&requests[..LANES], &frames[0])
        .unwrap();
    journal.advance(&first).unwrap();
    let (image, pin) = (journal.checkpoint(), journal.pin());

    // An issuer joins the other two and projects them.
    let graph = key
        .segment_join(anchor, [LANES as u64; 2], FoldProfile::ThreeStage)
        .unwrap();
    let (tip, bridge) = graph
        .prove(
            &[
                key.unframe(&frames[1]).unwrap(),
                key.unframe(&frames[2]).unwrap(),
            ],
            [31; 32],
        )
        .unwrap();
    assert_eq!(tip, end.commitment());
    let folded = graph.fold_join(tip, &bridge, [43; 32]).unwrap();
    let projected = graph
        .register_projected()
        .unwrap()
        .prove(tip, &folded, [79; 32])
        .unwrap();
    let anchored = started.elapsed();

    // The journal can admit the projected pair directly, without a cycle.
    let suffix = journal
        .verify_folded_extension(&requests[LANES..], LANES, &projected)
        .unwrap();
    assert_eq!(suffix.head().count(), 12);
    assert_eq!((suffix.state(), suffix.head().digest()), (end.root, end.history));
    assert!(
        journal
            .verify_folded_extension(&requests[LANES..], LANES, &folded)
            .is_err()
    );
    let mut other_requests = requests[LANES..].to_vec();
    other_requests[5].1[0] ^= 1;
    assert!(
        journal
            .verify_folded_extension(&other_requests, LANES, &projected)
            .is_err()
    );

    // The cycle: payment program, first state fixed to the tip's balances.
    let step = StepProgram::from_lean_wprg(PAYMENT_WPRG).unwrap();
    let cycle = graph
        .register_cycle(step.program().clone(), Start::Constant(balances.to_vec()))
        .unwrap();
    eprintln!(
        "payment program {:?}; step key dimensions={:?} links={:?}",
        cycle.program().capacity(),
        cycle.dimensions(),
        cycle.link_dimensions()
    );
    let witness = |state: Balances, ops: Ops| {
        let given: Vec<u64> = state.into_iter().chain(ops).collect();
        step.witness(&given).unwrap()
    };
    let mut receipts = vec![cycle.begin(tip, &projected, [57; 32]).unwrap()];
    let base = cycle.verify(tip, count(0), &receipts[0]).unwrap();
    assert_eq!(base.outputs, [middle.commitment(), tip]);
    assert_eq!((base.state.as_slice(), base.digest), (&balances[..], [0; 4]));
    let mut states = vec![balances];
    for n in 0..4u64 {
        let state = *states.last().unwrap();
        let t = Instant::now();
        let receipt = cycle
            .advance(
                tip,
                count(n),
                receipts.last().unwrap(),
                &witness(state, ops(n)),
                [58 + n as u8; 32],
            )
            .unwrap();
        eprintln!("payment block {} in {:?}: {} bytes", n + 1, t.elapsed(), receipt.len());
        states.push(apply(state, ops(n)));
        receipts.push(receipt);
    }
    assert_eq!(states[1], [999_518, 461, 21]);
    assert_eq!(states[2], [999_375, 598, 27]);
    for s in &states {
        assert_eq!(s.iter().sum::<u64>(), 1_000_000, "payer + recipient + fees");
    }

    // A block whose first mandatory amount is zero is outside the relation.
    // The issuer refuses it. Proved anyway, it is for the receiver to decide.
    let mut zero = ops(4);
    zero[0] = 0;
    let outside = witness(states[4], zero);
    assert!(matches!(
        cycle.advance(tip, count(4), &receipts[4], &outside, [0; 32]),
        Err(StepError::BadStatement("unsatisfied step program"))
    ));
    let candidate = cycle
        .advance_with_quotient(tip, count(4), &receipts[4], &outside, [70; 32], |o, f, q| {
            cycle.quotient(o, f, q)
        })
        .unwrap();
    assert!(matches!(
        cycle.verify(tip, count(5), &candidate),
        Err(StepError::Verifier(_))
    ));
    drop(cycle);

    // The receiver: a journal resumed from its image, enrolled for payments.
    let fresh = EndpointJournal::projected(&key, [7; 32], root(genesis_balances)).unwrap();
    let checkpoint = fresh.resume(&image, pin).unwrap();
    let tail: &[(Invocation, Root); 8] = requests[LANES..].try_into().unwrap();
    let mut wrong_origin = balances;
    wrong_origin[0] ^= 1;
    assert!(checkpoint.payment_cycle(tail, wrong_origin).is_err());
    let mut payments = checkpoint.payment_cycle(tail, balances).unwrap();

    let order = |journal: &EndpointJournal<'_>, from: usize, to: usize| -> PaymentRequest {
        let mut order = journal.payment_request(states[from]).unwrap();
        for n in from..to {
            order.append(ops(n as u64), states[n + 1]).unwrap();
        }
        order
    };
    let frame = |raw: &[u8]| EndpointJournal::frame_payment(raw).unwrap();
    assert!(receipts.iter().all(|r| r.len() <= PAYMENT_FRAME_BYTES - 8));

    // Latest first: three blocks, with no earlier receipt decided.
    let three = order(&payments, 0, 3);
    let restored = PaymentRequest::restore(&three.to_bytes(), three.pin()).unwrap();
    let t = Instant::now();
    let checked = payments
        .verify_payment_frame(&restored, &frame(&receipts[3]))
        .unwrap();
    let decided = t.elapsed();
    assert_eq!(checked.head().count(), 24);
    assert_eq!(checked.state(), root(states[3]));

    // The same receipt under any other request.
    let mut other = payments.payment_request(states[0]).unwrap();
    for n in 0..3 {
        let mut swapped = ops(n);
        if n == 1 {
            swapped.rotate_left(2);
        }
        other.append(swapped, states[n as usize + 1]).unwrap();
    }
    let mut short = payments.payment_request(states[0]).unwrap();
    let mut wrong_balance = payments.payment_request(states[0]).unwrap();
    for n in 0..3usize {
        if n < 2 {
            short.append(ops(n as u64), states[n + 1]).unwrap();
        }
        let mut after = states[n + 1];
        if n == 2 {
            after[1] += 1;
        }
        wrong_balance.append(ops(n as u64), after).unwrap();
    }
    for (name, request) in [("reordered", &other), ("short", &short), ("balance", &wrong_balance)] {
        assert!(
            payments
                .verify_payment_frame(request, &frame(&receipts[3]))
                .is_err(),
            "{name}"
        );
    }
    assert!(
        payments
            .verify_payment_frame(&three, &frame(&receipts[2]))
            .is_err()
    );
    let mut bytes = frame(&receipts[3]);
    *bytes.last_mut().unwrap() = 1;
    assert!(payments.verify_payment_frame(&three, &bytes).is_err());
    let mut bytes = frame(&receipts[3]);
    bytes[8 + receipts[3].len() - 1] ^= 1;
    assert!(payments.verify_payment_frame(&three, &bytes).is_err());
    assert!(
        payments
            .verify_payment_frame(&order(&payments, 0, 4), &frame(&candidate))
            .is_err()
    );

    // Advance the journal, then admit the fourth block from the new head.
    payments.advance(&checked).unwrap();
    assert!(
        payments
            .verify_payment_frame(&three, &frame(&receipts[3]))
            .is_err(),
        "a stale request"
    );
    let next = order(&payments, 3, 4);
    let checked = payments
        .verify_payment_frame(&next, &frame(&receipts[4]))
        .unwrap();
    assert_eq!(checked.head().count(), 28);
    payments.advance(&checked).unwrap();
    assert_eq!(payments.state(), root(states[4]));
    assert_eq!(payment_program().capacity(), step.program().capacity());

    eprintln!(
        "anchor {anchored:?}, journal decision {decided:?}, receipts {:?}, total {:?}",
        receipts.iter().map(Vec::len).collect::<Vec<_>>(),
        started.elapsed()
    );
}
