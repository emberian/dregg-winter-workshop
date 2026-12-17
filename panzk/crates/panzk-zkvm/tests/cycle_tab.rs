//! The Bushel tab escrow as the step of the recursive cycle.
//!
//! The step program is `tab_step.wprog`, the 15,836-word circuit Lean
//! compiles from `PanZk.Bushel.Examples.tabStepProg` and the Bushel host
//! evaluates for every escrow call (`tab_step_circuit_refines`). It is four
//! times the width SSP1 admits per lane. Each receipt proves one more call
//! on the eight escrow cells and publishes the call's arguments, its delta
//! and its refusal code. The anchor is an unrelated pair of SSP1 receipts:
//! a cycle needs some anchored statement for its Base key to verify.
//!
//! ```sh
//! DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p panzk-zkvm --test cycle_tab -- --nocapture
//! ```
//!
//! `tab_escrow_batch_capacity` puts several calls in one step. The unrolled
//! row is the earlier form, one flat circuit of chained copies (83b4437cd,
//! Mac, `DSIG_THREADS=4`). The lane rows register the template once over
//! lanes (`Program::repeated`, `PanZk.Zkvm.CycleLanes.step_iff`); they come
//! from the integrator gate `sp-lanes panzk-zkvm test:cycle_tab
//! tab_escrow_batch_capacity` on hbox and are pending.
//!
//! | form     | calls | words   | rows    | terms     | prove  | verify | receipt   | peak RSS |
//! |----------|-------|---------|---------|-----------|--------|--------|-----------|----------|
//! | unrolled | 1     | 15,836  | 15,796  | 77,114    | 3.1 s  | 0.1 s  | 324-328 KB| 6.2 GiB  |
//! | unrolled | 33    | 522,332 | 521,268 | 2,544,762 | 42.6 s | 1.95 s | 326,448 B | 6.2 GiB  |
//! | lanes    | 1     |         |         |           |        |        |           |          |
//! | lanes    | 8     |         |         |           |        |        |           |          |
//! | lanes    | 32    |         |         |           |        |        |           |          |
//!
//! In the lane form one call has 15,836 words in a 2^14-word lane, so 32
//! calls fill the 2^25-bit work segment (33 fitted unrolled).
use dsig_sheetpan::StepError;
use dsig_sheetpan::transition::join::prefix::Start;
use dsig_sheetpan::transition::join::{Graph, Node, Source};
use dsig_sheetpan::transition::{Lane, State, Transition};
use panzk_zkvm::bushel_host::{
    AssetDelta, StepOutcome, TAB_STEP_NCELLS, TabRefusal, TabState, tab_decode,
};
use panzk_zkvm::word_ivc::cycle::{tab_step, tab_steps};
use std::time::Instant;

const MIX: &[u8] =
    include_bytes!("../../../../dsig-v2/crates/dsig-sheetpan/descriptors/transition_mixer.wprg");
const INITIAL: State = [1, 17, 23, 41];
const PAYER: u64 = 501;
const PAYEE: u64 = 502;

fn seal(relation: &Transition, from: State, messages: [u64; 3], seed: u8) -> (State, Vec<u8>) {
    let mut s = from;
    let lanes: Vec<Lane> = messages
        .iter()
        .map(|&m| {
            let next = [s[1], s[2], s[3], s[0] ^ m ^ (s[1] & s[2])];
            let mut lane = [0; 64];
            lane[..4].copy_from_slice(&s);
            lane[4..8].copy_from_slice(&next);
            lane[8] = m;
            s = next;
            lane
        })
        .collect();
    (s, relation.append(from, None, &lanes, [seed; 32]).unwrap())
}

fn count(n: u64) -> [u64; 5] {
    [n, 0, 0, 0, 0]
}

/// Base and five escrow calls: two settlements, a call over budget, a call
/// by a stranger and an expiry.
///
/// Wall time 38 s with `DSIG_THREADS=4`: 20 s for the anchor and 3.1 s for
/// each call. Peak RSS 6.2 GiB. Receipts are 324 to 328 KB, the same as for
/// a nine-word program. The receiver registers in 0.16 s and decides a
/// receipt in 0.1 s.
#[test]
fn tab_escrow_cycle() {
    let started = Instant::now();
    let relation = Transition::from_lean_wprg(MIX, 3).unwrap();
    let (mid, first) = seal(&relation, INITIAL, [1, 2, 3], 1);
    let (tip, second) = seal(&relation, mid, [4, 5, 6], 2);
    let nodes = [
        Node::Seal {
            from: Source::Literal(INITIAL),
            steps: 3,
        },
        Node::Seal {
            from: Source::Node(0),
            steps: 3,
        },
    ];
    let graph = Graph::new(&relation, &nodes)
        .unwrap()
        .bridge()
        .unwrap();
    let (_, bridge) = graph.prove(&[&first, &second], [31; 32]).unwrap();
    let folded = graph.fold_join(tip, &bridge, [43; 32]).unwrap();
    let projected = graph
        .register_projected()
        .unwrap()
        .prove(tip, &folded, [79; 32])
        .unwrap();
    let anchored = started.elapsed();

    let opened = TabState {
        asset: 77,
        budget: 1000,
        grace: 10,
        expiry: 100,
        settled: 0,
        closed: 0,
        payer: PAYER,
        payee: PAYEE,
    };
    let step = tab_step().unwrap();
    let t = Instant::now();
    let cycle = graph
        .register_cycle(step.program().clone(), Start::Constant(opened.cells().to_vec()))
        .unwrap();
    eprintln!(
        "tab program {:?}; registered in {:?}; step key dimensions={:?} links={:?}; free hash rows={} free table bits={}",
        cycle.program().capacity(),
        t.elapsed(),
        cycle.dimensions(),
        cycle.link_dimensions(),
        cycle.free_hash_instances(),
        cycle.free_table_bits()
    );

    // tag, operand, caller, actor, first unit and end of the caller's
    // slice, era. The payee settles on the payer's behalf.
    let calls: [[u64; 7]; 5] = [
        [0, 250, PAYEE, PAYER, 0, 1000, 3],
        [0, 600, PAYEE, PAYER, 0, 1000, 3],
        [0, 2000, PAYEE, PAYER, 0, 1000, 3],
        [0, 700, 999, PAYER, 0, 1000, 3],
        [2, 0, PAYEE, PAYER, 0, 1000, 150],
    ];
    let mut receipts = vec![cycle.begin(tip, &projected, [50; 32]).unwrap()];
    let mut state = opened.cells().to_vec();
    let mut digest = [0u64; 4];
    let mut expected = vec![(state.clone(), digest)];
    let mut outcomes = vec![];
    for (n, args) in calls.iter().enumerate() {
        let given: Vec<u64> = state.iter().chain(args).copied().collect();
        let witness = step.witness(&given).unwrap();
        let t = Instant::now();
        let receipt = cycle
            .advance(
                count(n as u64),
                receipts.last().unwrap(),
                &witness,
                [51 + n as u8; 32],
            )
            .unwrap();
        eprintln!("call {} in {:?}: {} bytes", n + 1, t.elapsed(), receipt.len());
        let public = cycle.program().public_of(&witness);
        let next = cycle.program().state_of(&witness);
        // Decode the twelve output cells as the Bushel host does.
        let before = TabState {
            asset: state[0],
            budget: state[1],
            grace: state[2],
            expiry: state[3],
            settled: state[4],
            closed: state[5],
            payer: state[6],
            payee: state[7],
        };
        let mut cells = [0u64; TAB_STEP_NCELLS];
        cells[..8].copy_from_slice(&next);
        cells[8..].copy_from_slice(&public[7..]);
        outcomes.push(tab_decode(&before, &cells).unwrap());
        digest = cycle.program().digest(digest, &public, &next).unwrap();
        state = next;
        expected.push((state.clone(), digest));
        receipts.push(receipt);
    }
    // What the escrow did, stated independently of the circuit.
    let delta = |amount: u64| {
        vec![AssetDelta {
            asset: 77,
            delta: amount.wrapping_neg(),
        }]
    };
    match &outcomes[..] {
        [
            StepOutcome::Accepted((a, da)),
            StepOutcome::Accepted((b, db)),
            StepOutcome::Refused(TabRefusal::BudgetExceeded),
            StepOutcome::Refused(TabRefusal::UnauthorizedCaller),
            last,
        ] => {
            assert_eq!((a.settled, da), (250, &delta(250)));
            assert_eq!((b.settled, db), (600, &delta(350)));
            eprintln!("expiry outcome {last:?}");
        }
        other => panic!("unexpected escrow outcomes {other:?}"),
    }
    assert_eq!(expected[2].0, expected[3].0, "a refused call leaves the escrow as it was");
    assert_eq!(expected[3].0, expected[4].0);
    assert_ne!(expected[3].1, expected[4].1, "and is still recorded in the digest");

    // A stranger's call recorded as a settlement is outside the relation.
    let given: Vec<u64> = state.iter().chain(&calls[1]).copied().collect();
    let mut outside = step.witness(&given).unwrap();
    let settled = cycle.program().ports().state_out[4];
    outside[settled] ^= 1;
    assert!(matches!(
        cycle.advance(count(5), &receipts[5], &outside, [0; 32]),
        Err(StepError::BadStatement("unsatisfied step program"))
    ));
    drop(cycle);

    // A receiver registering from the pinned bytes, latest receipt first.
    let receiver = graph
        .register_cycle(
            tab_step().unwrap().program().clone(),
            Start::Constant(opened.cells().to_vec()),
        )
        .unwrap();
    let t = Instant::now();
    for n in (0..receipts.len()).rev() {
        let accepted = receiver.verify(count(n as u64), &receipts[n]).unwrap();
        assert_eq!(accepted.outputs, [mid, tip]);
        assert_eq!((accepted.state, accepted.digest), expected[n]);
        if n > 0 {
            assert_eq!(accepted.public[..7], calls[n - 1]);
        }
    }
    let verified = t.elapsed() / receipts.len() as u32;
    assert!(receiver.verify(count(4), &receipts[5]).is_err());
    let mut changed = receipts[5].clone();
    changed[8 * 14] ^= 1;
    assert!(receiver.verify(count(5), &changed).is_err());
    let mut other_start = opened;
    other_start.budget += 1;
    let other = graph
        .register_cycle(
            tab_step().unwrap().program().clone(),
            Start::Constant(other_start.cells().to_vec()),
        )
        .unwrap();
    assert!(other.verify(count(0), &receipts[0]).is_err());
    assert!(other.verify(count(5), &receipts[5]).is_err());
    eprintln!(
        "anchor {anchored:?}, mean verification {verified:?}, receipts {:?}, total {:?}",
        receipts.iter().map(Vec::len).collect::<Vec<_>>(),
        started.elapsed()
    );
}

// Peak resident memory since the last call, where the kernel reports it
// (Linux: VmHWM, reset through clear_refs). None elsewhere.
fn peak_since_last() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let kb = status
        .lines()
        .find_map(|l| l.strip_prefix("VmHWM:"))?
        .trim()
        .trim_end_matches(" kB")
        .parse::<u64>()
        .ok()?;
    std::fs::write("/proc/self/clear_refs", "5").ok()?;
    Some(kb)
}

/// Capacity measurement: escrow calls in one cycle step, for each count in
/// `PANZK_TAB_COPIES` (comma-separated, default 1,8,32). 32 calls fill the
/// largest work segment: 2^14 words per call times 2^5 lanes.
///
/// ```sh
/// PANZK_TAB_COPIES=1,8,32 DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p panzk-zkvm --test cycle_tab -- --nocapture --ignored tab_escrow_batch_capacity
/// ```
///
/// Each count prints its registration, one step's proving and verification
/// time, the receipt bytes and, on Linux, the peak resident memory of that
/// count alone.
#[test]
#[ignore = "capacity measurement"]
fn tab_escrow_batch_capacity() {
    let counts: Vec<usize> = std::env::var("PANZK_TAB_COPIES")
        .ok()
        .map_or(vec![1, 8, 32], |v| v.split(',').map(|c| c.parse().unwrap()).collect());
    let relation = Transition::from_lean_wprg(MIX, 3).unwrap();
    let (mid, first) = seal(&relation, INITIAL, [1, 2, 3], 1);
    let (tip, second) = seal(&relation, mid, [4, 5, 6], 2);
    let nodes = [
        Node::Seal {
            from: Source::Literal(INITIAL),
            steps: 3,
        },
        Node::Seal {
            from: Source::Node(0),
            steps: 3,
        },
    ];
    let graph = Graph::new(&relation, &nodes)
        .unwrap()
        .bridge()
        .unwrap();
    let (_, bridge) = graph.prove(&[&first, &second], [31; 32]).unwrap();
    let folded = graph.fold_join(tip, &bridge, [43; 32]).unwrap();
    let projected = graph
        .register_projected()
        .unwrap()
        .prove(tip, &folded, [79; 32])
        .unwrap();
    eprintln!("anchor peak {:?} kB", peak_since_last());
    let state = vec![77, 1_000_000, 10, 100, 0, 0, PAYER, PAYEE];
    let one = tab_step().unwrap();
    for copies in counts {
        // The calls, each solved from the state the previous call leaves.
        let mut traces = vec![];
        let mut cursor = state.clone();
        for i in 0..copies as u64 {
            let given: Vec<u64> = cursor
                .iter()
                .copied()
                .chain([0, 10 * (i + 1), PAYEE, PAYER, 0, 1_000_000, 3])
                .collect();
            let w = one.witness(&given).unwrap();
            cursor = one.program().state_of(&w);
            traces.push(w);
        }
        let (program, witness) = (tab_steps(copies).unwrap().program().clone(), traces.concat());
        let t = Instant::now();
        let cycle = graph
            .register_cycle(program, Start::Constant(state.clone()))
            .unwrap();
        let registered = t.elapsed();
        let base = cycle.begin(tip, &projected, [50; 32]).unwrap();
        let t = Instant::now();
        let receipt = cycle.advance(count(0), &base, &witness, [51; 32]).unwrap();
        let proved = t.elapsed();
        let t = Instant::now();
        let accepted = cycle.verify(count(1), &receipt).unwrap();
        let verified = t.elapsed();
        eprintln!(
            "copies={copies} program {:?}; registered in {registered:?}; dimensions={:?} links={:?}; free hash rows={}; step {proved:?}, verification {verified:?}, receipt {} bytes, base {} bytes, peak {:?} kB",
            cycle.program().capacity(),
            cycle.dimensions(),
            cycle.link_dimensions(),
            cycle.free_hash_instances(),
            receipt.len(),
            base.len(),
            peak_since_last()
        );
        assert_eq!(accepted.state, cursor, "settled through the last call");
        assert_eq!(accepted.state[4], 10 * copies as u64);
        // The statement is the one `copies` single steps reach.
        let mut digest = [0; 4];
        for w in &traces {
            let p = one.program();
            digest = p.digest(digest, &p.public_of(w), &p.state_of(w)).unwrap();
        }
        assert_eq!(accepted.digest, digest);
        assert_eq!(accepted.public, one.program().public_of(traces.last().unwrap()));
    }
}
