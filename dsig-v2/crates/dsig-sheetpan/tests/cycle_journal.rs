//! A journal head in the recursive cycle: a program with a hash port, two
//! applications to a step.
//!
//! The step program is `PanZk.Zkvm.CycleJournal.journalStep` with
//! `journalPort`, both loaded from the bytes Lean emitted. State is a
//! four-word head and a sequence number. Each application publishes a
//! four-word request, the new head is the one-block TurboSHAKE12 of the old
//! head and the request (`journal_sound`), and the sequence number grows by
//! one. The registration repeats it twice over lanes
//! (`PanZk.Zkvm.CycleLanes.step_iff`), so one receipt appends two requests
//! and its statement is the one two single steps reach.
//!
//! ```sh
//! DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p dsig-sheetpan --test cycle_journal -- --nocapture
//! ```
use dsig_sheetpan::StepError;
use dsig_sheetpan::transition::join::prefix::{Count, FoldProfile, Program, Start};
use dsig_sheetpan::transition::join::{Graph, Node, Source};
use dsig_sheetpan::transition::{Lane, State, Transition};
use std::time::Instant;

const MIX: &[u8] = include_bytes!("../descriptors/transition_mixer.wprg");
const JOURNAL: &[u8] = include_bytes!("../descriptors/cycle_journal.wprg");
const PORTS: &[u8] = include_bytes!("../descriptors/cycle_journal.ports");
const INITIAL: State = [1, 17, 23, 41];
const GENESIS: [u64; 5] = [0x6a6f, 0x7572, 0x6e61, 0x6c00, 0];
const COPIES: usize = 2;

// The anchor is an unrelated pair of SSP1 receipts of the mixer relation.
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

fn graph(relation: &Transition) -> Graph<'_> {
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
    Graph::new(relation, &nodes)
        .unwrap()
        .bridge()
        .unwrap()
        .with_fold_profile(FoldProfile::ThreeStage)
}

fn count(n: u64) -> Count {
    [n, 0, 0, 0, 0]
}

fn program() -> Program {
    Program::from_lean_wprg_hashed(JOURNAL, PORTS).unwrap()
}

// The port's function, evaluated here independently of the crate's port
// code: twelve Keccak rounds on eight words padded with domain byte 0x1f
// at a 136-byte rate, first four words out.
fn hash(head: [u64; 4], request: [u64; 4]) -> [u64; 4] {
    let mut s = [0u64; 25];
    s[..4].copy_from_slice(&head);
    s[4..8].copy_from_slice(&request);
    s[8] = 0x1f;
    s[16] = 1 << 63;
    dsig_field::keccak::keccak_p12(&mut s);
    s[..4].try_into().unwrap()
}

// The fifteen words of `journalStep` for one application.
fn trace(state: [u64; 5], request: [u64; 4]) -> ([u64; 5], Vec<u64>) {
    let head = hash(state[..4].try_into().unwrap(), request);
    let next = [head[0], head[1], head[2], head[3], state[4] + 1];
    let mut w = state.to_vec();
    w.extend(request);
    w.push(1);
    w.extend(next);
    (next, w)
}

/// Base and three steps of two requests each, decided by a receiver that
/// registers from the emitted bytes.
///
/// Wall time and peak RSS are printed by the test and recorded in the
/// commit that added it.
#[test]
fn journal_cycle_with_hash_port() {
    let started = Instant::now();
    let relation = Transition::from_lean_wprg(MIX, 3).unwrap();
    let (mid, first) = seal(&relation, INITIAL, [1, 2, 3], 1);
    let (tip, second) = seal(&relation, mid, [4, 5, 6], 2);
    let issuer_graph = graph(&relation);
    let (_, bridge) = issuer_graph.prove(&[&first, &second], [31; 32]).unwrap();
    let folded = issuer_graph.fold_join(tip, &bridge, [43; 32]).unwrap();
    let projected = issuer_graph
        .register_projected()
        .unwrap()
        .prove(tip, &folded, [79; 32])
        .unwrap();
    let anchor = started.elapsed();

    let one = program();
    let c = one.capacity();
    assert_eq!((c.words, c.rows, c.state_words, c.public_words), (15, 3, 5, 4));
    assert_eq!((c.hashes, c.digest_blocks), (1, 1));
    let start = Start::Constant(GENESIS.to_vec());
    let issuer = issuer_graph
        .register_cycle(program().repeated(COPIES).unwrap(), start.clone())
        .unwrap();
    let c = issuer.program().capacity();
    assert_eq!((c.copies, c.hashes, c.digest_blocks), (COPIES, COPIES, COPIES));
    eprintln!(
        "program {c:?}; step key dimensions={:?} links={:?}; free hash rows={}",
        issuer.dimensions(),
        issuer.link_dimensions(),
        issuer.free_hash_instances()
    );

    let request = |i: u64| [i, i * i, !i, 0x7265_7175_6573_74];
    let mut receipts = vec![issuer.begin(tip, &projected, [50; 32]).unwrap()];
    let mut expected = vec![(GENESIS, [0u64; 4])];
    let mut last_public = vec![[0u64; 4]];
    for step in 0..3u64 {
        let (mut state, mut digest) = *expected.last().unwrap();
        let mut witness = vec![];
        let mut r = [0; 4];
        for copy in 0..COPIES as u64 {
            r = request(step * COPIES as u64 + copy);
            let (next, w) = trace(state, r);
            state = next;
            digest = one.digest(digest, &r, &next).unwrap();
            witness.extend(w);
        }
        last_public.push(r);
        let t = Instant::now();
        let receipt = issuer
            .advance(count(step), receipts.last().unwrap(), &witness, [51 + step as u8; 32])
            .unwrap();
        eprintln!("step {} in {:?}: {} bytes", step + 1, t.elapsed(), receipt.len());
        expected.push((state, digest));
        receipts.push(receipt);
    }
    assert_eq!(expected[3].0[4], 6, "six requests appended");

    // A witness whose second application carries a head that is not the
    // hash of its inputs. The sequence number and the chaining are right,
    // so only the port equation fails.
    let (state, _) = expected[3];
    let (mid_state, mut wrong) = trace(state, request(100));
    wrong.extend(trace(mid_state, request(101)).1);
    wrong[15 + 10] ^= 1;
    assert!(matches!(
        issuer.advance(count(3), &receipts[3], &wrong, [0; 32]),
        Err(StepError::BadStatement("incorrect program hash"))
    ));
    // The same with the first application's head changed and the second
    // application recomputed from that changed head.
    let (_, mut first_trace) = trace(state, request(100));
    first_trace[10] ^= 1;
    let mut changed_mid = mid_state;
    changed_mid[0] ^= 1;
    let (_, tail) = trace(changed_mid, request(101));
    first_trace.extend(tail);
    assert!(matches!(
        issuer.advance(count(3), &receipts[3], &first_trace, [0; 32]),
        Err(StepError::BadStatement("incorrect program hash"))
    ));
    // Proved anyway, for the receiver to decide.
    let honest = |old: &_, fresh: &_, out: &mut _| issuer.quotient(old, fresh, out);
    let candidates = [
        issuer.advance_with_quotient(count(3), &receipts[3], &wrong, [60; 32], honest),
        issuer.advance_with_quotient(count(3), &receipts[3], &first_trace, [61; 32], honest),
    ];
    drop(issuer);

    let receiver_relation = Transition::from_lean_wprg(MIX, 3).unwrap();
    let receiver_graph = graph(&receiver_relation);
    let t = Instant::now();
    let receiver = receiver_graph
        .register_cycle(program().repeated(COPIES).unwrap(), start.clone())
        .unwrap();
    let registered = t.elapsed();
    let t = Instant::now();
    for n in (0..receipts.len()).rev() {
        let accepted = receiver.verify(count(n as u64), &receipts[n]).unwrap();
        let (state, digest) = expected[n];
        assert_eq!((accepted.state.as_slice(), accepted.digest), (&state[..], digest));
        assert_eq!(accepted.public, last_public[n]);
        assert_eq!(accepted.outputs, [mid, tip]);
    }
    let verified = t.elapsed() / receipts.len() as u32;
    for (i, candidate) in candidates.iter().enumerate() {
        match candidate {
            Err(StepError::Prover(_)) => {}
            Ok(bytes) => assert!(
                matches!(receiver.verify(count(4), bytes), Err(StepError::Verifier(_))),
                "candidate {i}"
            ),
            Err(e) => panic!("candidate {i}: {e:?}"),
        }
    }
    assert!(receiver.verify(count(2), &receipts[3]).is_err());
    // The statement words after the four-byte tag: five count words, the
    // two anchor outputs, five state words, four public words, the digest.
    for word in [0, 5, 9, 13, 17, 18, 22, 23, 26] {
        let mut changed = receipts[3].clone();
        changed[4 + 8 * word] ^= 1;
        assert!(receiver.verify(count(3), &changed).is_err(), "word {word}");
    }
    // Other registrations have other keys: one application to a step, and
    // the same rows without the port.
    let single = receiver_graph.register_cycle(program(), start.clone()).unwrap();
    assert!(single.verify(count(3), &receipts[3]).is_err());
    let unhashed = receiver_graph
        .register_cycle(
            Program::from_lean_wprg(JOURNAL).unwrap().repeated(COPIES).unwrap(),
            start,
        )
        .unwrap();
    assert!(unhashed.verify(count(3), &receipts[3]).is_err());

    eprintln!(
        "anchor {anchor:?}, receiver registration {registered:?}, mean verification {verified:?}, receipts {:?}, total {:?}",
        receipts.iter().map(Vec::len).collect::<Vec<_>>(),
        started.elapsed()
    );
}
