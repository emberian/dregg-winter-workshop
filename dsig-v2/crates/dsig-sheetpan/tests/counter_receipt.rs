//! A public four-word counter as a recursive cycle. The step is the Lean
//! circuit `PanZk.Zkvm.CycleCount.counterStep` (`descriptors/cycle_counter.wprg`):
//! word 0 grows by one without wrapping and words 1 to 3 are carried.
//! `counted_run` and `counter_step` there say what an accepted Step means.
//! A receiver registers the same program and start, decides the receipt at
//! its own count `n`, and compares the state with the start plus `n`.
//!
//! `cargo test --locked -j4 -p dsig-sheetpan --test counter_receipt -- --nocapture`
//! with `DSIG_THREADS=4 RAYON_NUM_THREADS=4` (gate pending on hbox).
use dsig_sheetpan::StepError;
use dsig_sheetpan::transition::join::prefix::{Accepted, Count, Cycle, Program};
use std::time::Instant;

const COUNTER: &[u8] = include_bytes!("../descriptors/cycle_counter.wprg");
const INITIAL: [u64; 4] = [0, 17, 23, 41];

fn count(n: u64) -> Count {
    [n, 0, 0, 0, 0]
}

fn register(initial: [u64; 4]) -> Cycle<'static, 'static> {
    Cycle::register(Program::from_lean_wprg(COUNTER).unwrap(), initial.to_vec()).unwrap()
}

/// The state a receiver expects after `n` counts from `initial`.
fn expected(initial: [u64; 4], n: u64) -> Option<Vec<u64>> {
    let mut state = initial.to_vec();
    state[0] = state[0].checked_add(n)?;
    Some(state)
}

/// Every word of one application: the state, the next state, the constant one.
fn witness(state: &[u64]) -> Vec<u64> {
    let mut w = state.to_vec();
    w.push(state[0] + 1);
    w.extend_from_slice(&state[1..4]);
    w.push(1);
    w
}

#[test]
fn counter_program_relation() {
    let program = Program::from_lean_wprg(COUNTER).unwrap();
    assert_eq!((program.state_words(), program.public_words()), (4, 0));
    program.check(&INITIAL, &witness(&INITIAL)).unwrap();
    let mut skipped = witness(&INITIAL);
    skipped[4] += 1;
    assert!(program.check(&INITIAL, &skipped).is_err());
    let mut changed = witness(&INITIAL);
    changed[6] ^= 1;
    assert!(program.check(&INITIAL, &changed).is_err());
    // The addition rows refuse a carry out of the top bit.
    let top = [u64::MAX, 1, 2, 3];
    let mut wrapped = top.to_vec();
    wrapped.extend_from_slice(&[0, 1, 2, 3, 1]);
    assert!(program.check(&top, &wrapped).is_err());
}

#[test]
fn receiver_accepts_counter_receipt_only_at_its_statement() {
    let issuer = register(INITIAL);
    let mut receipts = vec![issuer.leaf([1; 32]).unwrap()];
    for n in 0..2u64 {
        let state = expected(INITIAL, n).unwrap();
        let t = Instant::now();
        let receipt = issuer
            .advance(count(n), receipts.last().unwrap(), &witness(&state), [2 + n as u8; 32])
            .unwrap();
        eprintln!("count {} proved in {:?}, {} B", n + 1, t.elapsed(), receipt.len());
        receipts.push(receipt);
    }
    let digests = issuer.key_digests();
    drop(issuer);

    let receiver = register(INITIAL);
    assert_eq!(receiver.key_digests(), digests);
    let mut digest = receiver.program().leaf_digest(&INITIAL).unwrap();
    for (n, receipt) in receipts.iter().enumerate() {
        let state = expected(INITIAL, n as u64).unwrap();
        if n > 0 {
            digest = receiver.program().digest(digest, &[], &state).unwrap();
        }
        let t = Instant::now();
        let accepted = receiver.verify(count(n as u64), receipt).unwrap();
        eprintln!("count {n} verified in {:?}", t.elapsed());
        assert_eq!(
            accepted,
            Accepted {
                outputs: vec![],
                state,
                public: vec![],
                digest,
            }
        );
    }

    let last = &receipts[2];
    for wrong in [0, 1, 3] {
        assert!(matches!(
            receiver.verify(count(wrong), last),
            Err(StepError::BadStatement("wrong cycle count"))
        ));
    }
    let mut changed = last.clone();
    *changed.last_mut().unwrap() ^= 1;
    assert!(receiver.verify(count(2), &changed).is_err());
    // Another start is another registration.
    let other = register([1, 17, 23, 41]);
    assert_ne!(other.key_digests(), receiver.key_digests());
    assert!(other.verify(count(2), last).is_err());
}
