//! Exercise the evolving payment relation from a real projected journal.
//! Public fixture with deterministic proof seeds and a five-word count.
use dsig_sheetpan::{
    StepError,
    transition::join::prefix::{FoldProfile, cycle_work, payment_digest_wide},
};
use panzk_zkvm::{
    fixed_point_recursion::checkpoint::EndpointJournal,
    sem_vm::{HashSpongeKind, SemVmProgram},
    word_ivc::sem::{EndpointIvc, Frontier, Invocation},
};
use std::{env, fs, time::Instant};

const LANES: usize = 4;
const PRIOR: usize = 3 * LANES;
const HASH: HashSpongeKind = HashSpongeKind::TurboShake12;
// Sharp for this two-seal graph and the registered 87-draw merged opening.
const PAYMENT_FRAME: usize = 334_664;
type Balances = [u64; 3];
type Digest = [u64; 4];

fn pack_payment(raw: &[u8]) -> Vec<u8> {
    assert!(raw.starts_with(b"SC5W\0\0\0\0") && raw.len() <= PAYMENT_FRAME - 8);
    let mut frame = vec![0; PAYMENT_FRAME];
    frame[..8].copy_from_slice(&(raw.len() as u64).to_le_bytes());
    frame[8..8 + raw.len()].copy_from_slice(raw);
    frame
}

fn unpack_payment(frame: &[u8]) -> Option<&[u8]> {
    if frame.len() != PAYMENT_FRAME {
        return None;
    }
    let size = usize::try_from(u64::from_le_bytes(frame[..8].try_into().ok()?)).ok()?;
    if !(16..=PAYMENT_FRAME - 8).contains(&size) || frame[8 + size..].iter().any(|&word| word != 0)
    {
        return None;
    }
    let raw = &frame[8..8 + size];
    raw.starts_with(b"SC5W\0\0\0\0").then_some(raw)
}

fn root([payer, recipient, fees]: Balances) -> Digest {
    HASH.hash64([0x4452475041590001, payer, recipient, fees, 17, 19, 23, 29])
}

// Independent request generation for both the original SemVM invocation
// stream and the cold receiver's expected continuation.
fn request(i: u64) -> Invocation {
    let x = 17 + (i * 3) % 11;
    let y = if i % 3 == 1 { 23 } else { 0 };
    Invocation {
        entry: usize::from(y != 0),
        args: [x, y],
    }
}

fn update([a, b, c]: Balances, [x, y]: [u64; 2]) -> Balances {
    let fee = 1 + u64::from(y != 0);
    let amount = x.checked_add(y).unwrap();
    [
        a.checked_sub(amount)
            .and_then(|v| v.checked_sub(fee))
            .expect("payment fixture exhausted"),
        b.checked_add(amount).unwrap(),
        c.checked_add(fee).unwrap(),
    ]
}

fn first(count: u32) -> u64 {
    PRIOR as u64 + LANES as u64 * u64::from(count)
}

fn expected(mut balances: Balances, count: u32, bad_payment: bool) -> (Balances, Digest) {
    let mut history = [0; 4];
    for i in 0..count {
        let mut ops: [u64; 8] =
            core::array::from_fn(|j| request(first(i) + (j / 2) as u64).args[j % 2]);
        // Price the actual invalid transaction, including the mandatory
        // debit's unit fee. Its purported state and digest are the request
        // for the negative experiment, so disagreement cannot explain refusal.
        if bad_payment && i == 0 {
            ops[0] = 0;
        }
        for pair in ops.chunks_exact(2) {
            balances = update(balances, [pair[0], pair[1]]);
        }
        history = payment_digest_wide(history, ops, balances);
    }
    (balances, history)
}

fn main() {
    let mut args = env::args().skip(1);
    let action = args.next().expect("role");
    let count: u32 = args.next().expect("successor count").parse().unwrap();
    let branch = args.next().unwrap_or_else(|| "live".into());
    let detached = branch == "detached";
    let bad_payment = branch == "zero";
    let bad_anchor = matches!(branch.as_str(), "anchor-balance" | "anchor-history");
    let reordered = branch == "reordered";
    assert!(
        args.next().is_none()
            && (branch == "live" || detached || bad_payment || bad_anchor || reordered)
    );
    assert!(!reordered || count == 1);
    let program =
        SemVmProgram::from_lean_book_bytes(include_bytes!("../tests/sem_payment/payment.sembook"))
            .unwrap()
            .with_hash_kind(HASH);
    let key = EndpointIvc::register(&program, &[0, 1], LANES).unwrap();
    let mut balances = [1_000_000, 0, 0];
    let journal = EndpointJournal::projected(&key, [7; 32], root(balances)).unwrap();
    let (genesis, _) = journal.frontiers().unwrap();
    let mut requests = Vec::with_capacity(PRIOR);
    for i in 0..PRIOR {
        let op = request(i as u64);
        balances = update(balances, op.args);
        requests.push((op, root(balances)));
    }
    assert_eq!(balances, [999_633, 351, 16]);
    let anchor = key.extend(genesis, &requests[..LANES]).unwrap();
    let middle = key.extend(anchor, &requests[LANES..2 * LANES]).unwrap();
    let mut current = middle;
    if detached {
        current.history[1] ^= 1;
    }
    let end = key.extend(current, &requests[2 * LANES..]).unwrap();
    // The initial balances are receiver-owned. Bind their root to the
    // frontier at the end of the requested twelve calls.
    let tip = Frontier {
        root: root(balances),
        history: end.history,
    }
    .commitment();
    assert_eq!(tip, end.commitment());
    let outputs = [middle.commitment(), tip];
    let pin: Vec<u8> = tip.into_iter().flat_map(u64::to_le_bytes).collect();
    if action == "pin" {
        let u = journal
            .verify_extension(&requests[..LANES], &fs::read("first").unwrap())
            .unwrap();
        assert_eq!(
            u.next_pin().as_slice(),
            fs::read("checkpoint-pin").unwrap().as_slice()
        );
        assert_eq!(u.state(), anchor.root);
        assert_eq!(u.head().digest(), anchor.history);
        fs::write("pin", pin).unwrap();
        return;
    }
    let graph = key
        .segment_join(anchor, [LANES as u64; 2], FoldProfile::ThreeStage)
        .unwrap();
    if action == "reference" {
        let decision = graph
            .register_projected()
            .unwrap()
            .verify_outputs(&outputs, &fs::read("child").unwrap());
        if detached {
            assert!(matches!(decision, Err(StepError::Verifier(_))));
        } else {
            decision.unwrap();
        }
        println!("{branch} original SFQ1 reference matched");
        return;
    }
    let start = Instant::now();
    // The two anchor controls keep the actual SFQ1 statement and tip,
    // then reissue using a changed source preimage. Their receivers
    // agree on that changed preimage, so only the proof can reject it.
    let mut initial_history = end.history;
    if branch == "anchor-history" {
        initial_history[1] ^= 1;
    }
    if branch == "anchor-balance" {
        balances[0] ^= 1;
    }
    let cycle = graph
        .register_payments_wide(balances, initial_history)
        .unwrap();
    let setup = start.elapsed();
    if action == "issue" && count <= 1 {
        println!(
            "SC5W dimensions={:?} links={:?}",
            cycle.dimensions(),
            cycle.link_dimensions()
        );
    }
    if action == "issue" {
        let child_wire = fs::read("child").unwrap();
        let child = if count == 0 {
            child_wire.as_slice()
        } else {
            unpack_payment(&child_wire).expect("noncanonical predecessor frame")
        };
        let mut seed = [57; 32];
        seed[..4].copy_from_slice(&count.to_le_bytes());
        let t = Instant::now();
        let raw = if count == 0 {
            cycle.begin(tip, &child, seed)
        } else {
            let mut ops = cycle_work::block(first(count - 1));
            if bad_payment && count == 1 {
                ops[0] = 0;
            }
            if reordered {
                ops.rotate_left(2);
            }
            cycle.pay_wide(tip, [(count - 1) as u64, 0, 0, 0, 0], &child, ops, seed)
        }
        .unwrap();
        let packet = pack_payment(&raw);
        println!(
            "{branch} count={count} from {} to {} bytes setup={setup:?} issue={:?}",
            child.len(),
            packet.len(),
            t.elapsed()
        );
        fs::write("candidate", packet).unwrap();
        return;
    }
    assert_eq!(action, "check");
    assert_eq!(fs::read("pin").unwrap(), pin);
    let wire = fs::read("candidate").unwrap();
    let packet = unpack_payment(&wire).expect("noncanonical payment frame");
    let (state, history) = expected(balances, count, bad_payment);
    let t = Instant::now();
    let decision = cycle.verify_payments_wide(
        &outputs,
        [count as u64, 0, 0, 0, 0],
        &packet,
        state,
        history,
    );
    if reordered {
        assert!(matches!(
            decision,
            Err(StepError::BadStatement("payment request mismatch"))
        ));
        let mut ops = cycle_work::block(first(0));
        ops.rotate_left(2);
        let alternative = payment_digest_wide([0; 4], ops, state);
        assert_ne!(alternative, history);
        cycle
            .verify_payments_wide(
                &outputs,
                [count as u64, 0, 0, 0, 0],
                &packet,
                state,
                alternative,
            )
            .unwrap();
        println!("reordered proof accepted only for its own request, same balances={state:?}");
        return;
    }
    if detached || bad_payment || bad_anchor {
        let err = decision.unwrap_err();
        assert!(matches!(err, StepError::Verifier(_)), "{err:?}");
        println!("{branch} count={count} rejected at actual requested endpoint {err:?}");
        return;
    }
    decision.unwrap();
    println!(
        "accepted step={count} calls={} balances={state:?} setup={setup:?} decision={:?}",
        first(count),
        t.elapsed()
    );
    let mut wrong = state;
    wrong[0] ^= 1;
    assert!(
        cycle
            .verify_payments_wide(
                &outputs,
                [count as u64, 0, 0, 0, 0],
                &packet,
                wrong,
                history
            )
            .is_err()
    );
    let mut wrong = history;
    wrong[0] ^= 1;
    assert!(
        cycle
            .verify_payments_wide(&outputs, [count as u64, 0, 0, 0, 0], &packet, state, wrong)
            .is_err()
    );
    let mut other = outputs;
    other[0][1] ^= 1;
    assert!(
        cycle
            .verify_payments_wide(&other, [count as u64, 0, 0, 0, 0], &packet, state, history)
            .is_err()
    );
    let mut stale = outputs;
    stale[1] = middle.commitment();
    assert!(
        cycle
            .verify_payments_wide(&stale, [count as u64, 0, 0, 0, 0], &packet, state, history)
            .is_err()
    );
    assert!(
        cycle
            .verify_payments_wide(
                &outputs,
                [(count ^ 1) as u64, 0, 0, 0, 0],
                &packet,
                state,
                history
            )
            .is_err()
    );
    assert!(
        cycle
            .verify_payments_wide(
                &outputs,
                [count as u64, 0, 0, 0, 1],
                &packet,
                state,
                history,
            )
            .is_err()
    );
    if count > 0 {
        let (_, prev) = expected(balances, count - 1, false);
        let mut reordered = cycle_work::block(first(count - 1));
        reordered.rotate_left(2);
        let different = payment_digest_wide(prev, reordered, state);
        assert_ne!(history, different);
        assert!(
            cycle
                .verify_payments_wide(
                    &outputs,
                    [count as u64, 0, 0, 0, 0],
                    &packet,
                    state,
                    different
                )
                .is_err()
        );
    }
    let mut forged = packet.to_vec();
    *forged.last_mut().unwrap() ^= 1;
    assert!(
        cycle
            .verify_payments_wide(
                &outputs,
                [count as u64, 0, 0, 0, 0],
                &forged,
                state,
                history
            )
            .is_err()
    );
    let mut bad_frame = wire;
    *bad_frame.last_mut().unwrap() = 1;
    assert!(unpack_payment(&bad_frame).is_none());
    println!("refused altered balances, history, middle, prior tip, count and proof");
}
