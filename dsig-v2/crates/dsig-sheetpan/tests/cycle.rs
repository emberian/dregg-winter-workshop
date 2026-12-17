//! The general recursive cycle, end to end, on a Lean-emitted program.
//!
//! Two independently issued SSP1 receipts of the mixer relation enter
//! through a projected join (SDW1, SDF2, SFQ1). The cycle then continues the
//! same relation from the anchored tip, one application per receipt, with the
//! message word of each step published and bound by the rolling digest.
//! `PanZk.Zkvm.TransitionExamples.mixer_iff` characterises the registered
//! rows. `mix` below is that characterisation evaluated natively.
//!
//! Measured on a 12-core M-series Mac, test profile, `DSIG_THREADS=4`:
//!
//! ```sh
//! DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p dsig-sheetpan --test cycle -- --nocapture
//! ```
//!
//! Wall time and peak memory are in the doc comment of the test.
use dsig_sheetpan::StepError;
use dsig_sheetpan::transition::join::prefix::{Accepted, Count, FoldProfile, Ports, Program, Start};
use dsig_sheetpan::transition::join::{Graph, Node, Source};
use dsig_sheetpan::transition::{Lane, State, Transition};
use dsig_slab::word_ops::WordCircuitBundle;
use std::time::Instant;

const MIX: &[u8] = include_bytes!("../descriptors/transition_mixer.wprg");
const STORE: &[u8] = include_bytes!("../descriptors/transition_store.wprg");
const INITIAL: State = [1, 17, 23, 41];
const LANES: usize = 3;

fn mix([a, b, c, d]: State, message: u64) -> State {
    [b, c, d, a ^ message ^ (b & c)]
}

// Witness words of the nine-word circuit: old state, new state, message.
fn trace(s: State, message: u64) -> Vec<u64> {
    let mut w = s.to_vec();
    w.extend(mix(s, message));
    w.push(message);
    w
}

fn lane(s: State, message: u64) -> Lane {
    let mut lane = [0; 64];
    lane[..9].copy_from_slice(&trace(s, message));
    lane
}

fn seal(relation: &Transition, from: State, messages: [u64; LANES], seed: u8) -> (State, Vec<u8>) {
    let mut state = from;
    let lanes: Vec<Lane> = messages
        .iter()
        .map(|&m| {
            let l = lane(state, m);
            state = mix(state, m);
            l
        })
        .collect();
    (state, relation.append(from, None, &lanes, [seed; 32]).unwrap())
}

// One message word per step is public. The four state words are ports.
fn program(bytes: &[u8]) -> Program {
    let bundle = WordCircuitBundle::from_lean_wprg_bytes(bytes).unwrap();
    let ports = Ports {
        state_in: (0..4).collect(),
        state_out: (4..8).collect(),
        public: vec![8],
        fixed: vec![],
    };
    Program::from_bundle(bundle, ports, &[]).unwrap()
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
    Graph::new(relation, &nodes)
        .unwrap()
        .bridge()
        .unwrap()
        .with_fold_profile(FoldProfile::ThreeStage)
}

fn count(n: u64) -> Count {
    [n, 0, 0, 0, 0]
}

/// Base, four steps with changing state, and a receiver that registers from
/// the descriptor bytes alone.
///
/// Wall time 43 s, of which 20 s is the anchor (two SSP1 blocks, join, fold,
/// projection) and about 3 s is each cycle step. Peak RSS 6.2 GiB for the
/// whole run. Receipts are 323 to 327 KB at every count, and a receiver
/// registers in 0.14 s and decides one in 0.09 s.
#[test]
fn mixer_cycle_from_anchored_tip() {
    let started = Instant::now();
    let relation = Transition::from_lean_wprg(MIX, LANES).unwrap();
    let (mid, first) = seal(&relation, INITIAL, [1, 2, 3], 1);
    let (tip, second) = seal(&relation, mid, [4, 5, 6], 2);
    assert_eq!(tip, [21, 61, 4, 1]);
    let issuer_graph = graph(&relation);
    let (joined, bridge) = issuer_graph.prove(&[&first, &second], [31; 32]).unwrap();
    assert_eq!(joined, tip);
    let folded = issuer_graph.fold_join(tip, &bridge, [43; 32]).unwrap();
    let sfq = issuer_graph.register_projected().unwrap();
    let projected = sfq.prove(tip, &folded, [79; 32]).unwrap();
    let anchor = started.elapsed();

    // Each layer of the anchor decides the same statement for the receiver's
    // tip and no other.
    let mut other_tip = tip;
    other_tip[0] ^= 1;
    issuer_graph.verify(tip, &bridge).unwrap();
    assert!(issuer_graph.verify(other_tip, &bridge).is_err());
    issuer_graph.verify_folded(tip, &folded).unwrap();
    assert!(issuer_graph.verify_folded(other_tip, &folded).is_err());
    sfq.verify_outputs(&[mid, tip], &projected).unwrap();
    assert!(sfq.verify(other_tip, &projected).is_err());
    assert!(sfq.verify_outputs(&[tip, tip], &projected).is_err());
    assert!(issuer_graph.verify_folded(tip, &projected).is_err());
    drop(sfq);

    let issuer = issuer_graph
        .register_cycle(program(MIX), Start::Tip)
        .unwrap();
    let c = issuer.program().capacity();
    eprintln!(
        "program {c:?}; step key dimensions={:?} links={:?}; free hash rows={} free table bits={}",
        issuer.dimensions(),
        issuer.link_dimensions(),
        issuer.free_hash_instances(),
        issuer.free_table_bits()
    );
    let messages = [0xfeed, 7, u64::MAX, 0];
    let mut receipts = vec![issuer.begin(tip, &projected, [50; 32]).unwrap()];
    let mut expected = vec![(tip, [0u64; 4])];
    for (i, &m) in messages.iter().enumerate() {
        let (state, digest) = *expected.last().unwrap();
        let t = Instant::now();
        let receipt = issuer
            .advance(
                tip,
                count(i as u64),
                receipts.last().unwrap(),
                &trace(state, m),
                [51 + i as u8; 32],
            )
            .unwrap();
        eprintln!("step {} in {:?}: {} bytes", i + 1, t.elapsed(), receipt.len());
        let next = mix(state, m);
        expected.push((next, issuer.program().digest(digest, &[m], &next).unwrap()));
        receipts.push(receipt);
    }
    // The issuer refuses to spend a proof on an assignment outside the
    // relation, and on one that does not start at the predecessor state.
    let (state, _) = expected[4];
    let mut outside = trace(state, 9);
    outside[7] ^= 1;
    assert!(matches!(
        issuer.advance(tip, count(4), &receipts[4], &outside, [0; 32]),
        Err(StepError::BadStatement("unsatisfied step program"))
    ));
    assert!(matches!(
        issuer.advance(tip, count(4), &receipts[4], &trace(tip, 9), [0; 32]),
        Err(StepError::BadStatement(
            "witness does not start at the old state"
        ))
    ));
    // Candidates the receiver must decide: the same two assignments proved
    // anyway, and a satisfying assignment with a zero line quotient.
    let honest = |old: &_, fresh: &_, out: &mut _| issuer.quotient(old, fresh, out);
    let unsatisfied = issuer
        .advance_with_quotient(tip, count(4), &receipts[4], &outside, [60; 32], honest)
        .unwrap();
    let detached = issuer
        .advance_with_quotient(tip, count(4), &receipts[4], &trace(tip, 9), [61; 32], honest)
        .unwrap();
    let no_quotient = issuer
        .advance_with_quotient(
            tip,
            count(4),
            &receipts[4],
            &trace(state, 9),
            [62; 32],
            |_, _, _| Ok(()),
        )
        .unwrap();
    drop(issuer);

    // A receiver holding only the descriptor bytes, the graph and the tip.
    let receiver_relation = Transition::from_lean_wprg(MIX, LANES).unwrap();
    let receiver_graph = graph(&receiver_relation);
    let t = Instant::now();
    let receiver = receiver_graph
        .register_cycle(program(MIX), Start::Tip)
        .unwrap();
    let registered = t.elapsed();
    let t = Instant::now();
    // Latest first. No earlier receipt has been decided at this point.
    for n in (0..receipts.len()).rev() {
        let accepted = receiver.verify(tip, count(n as u64), &receipts[n]).unwrap();
        let (state, digest) = expected[n];
        assert_eq!(
            accepted,
            Accepted {
                outputs: vec![mid, tip],
                state: state.to_vec(),
                public: vec![if n == 0 { 0 } else { messages[n - 1] }],
                digest,
            }
        );
    }
    let verified = t.elapsed() / receipts.len() as u32;
    assert_eq!(expected[0].0, tip, "count zero is the anchored tip");
    assert_eq!(expected[4].0, messages.iter().fold(tip, |s, &m| mix(s, m)));
    let sizes: Vec<_> = receipts.iter().map(Vec::len).collect();
    assert!(sizes.iter().all(|&n| (300_000..340_000).contains(&n)), "{sizes:?}");

    // The statement checks a receiver relies on.
    let last = &receipts[4];
    for wrong in [count(3), count(5), [4, 0, 0, 0, 1], count(0)] {
        assert!(matches!(
            receiver.verify(tip, wrong, last),
            Err(StepError::BadStatement("wrong cycle count"))
        ));
    }
    let mut other_tip = tip;
    other_tip[2] ^= 1;
    assert!(matches!(
        receiver.verify(other_tip, count(4), last),
        Err(StepError::Verifier(_))
    ));
    // The count, each statement word and the proof are bound. Word offsets:
    // tag, five count words, one intermediate output, then state, public
    // and digest.
    for word in [1, 6, 10, 13, 14, 15, 18] {
        let mut changed = last.clone();
        changed[8 * word] ^= 1;
        assert!(receiver.verify(tip, count(4), &changed).is_err(), "word {word}");
    }
    let mut changed = last.clone();
    *changed.last_mut().unwrap() ^= 1;
    assert!(receiver.verify(tip, count(4), &changed).is_err());
    assert!(receiver.verify(tip, count(4), &last[..last.len() - 1]).is_err());
    // A receipt is not one for a neighbouring count with the count rewritten.
    let mut renumbered = receipts[3].clone();
    renumbered[8] = 4;
    assert!(receiver.verify(tip, count(4), &renumbered).is_err());
    // A base receipt presented where a step is due, and the reverse.
    let mut as_step = receipts[0].clone();
    as_step[8] = 1;
    assert!(receiver.verify(tip, count(1), &as_step).is_err());

    // Candidates outside the relation reach the proof and fail there.
    for (name, bytes) in [("unsatisfied", &unsatisfied), ("detached", &detached)] {
        assert!(
            matches!(receiver.verify(tip, count(5), bytes), Err(StepError::Verifier(_))),
            "{name}"
        );
    }
    assert!(matches!(
        receiver.verify(tip, count(5), &no_quotient),
        Err(StepError::Verifier(e)) if e == "cycle terminal scalar"
    ));

    // Another registered program has other keys.
    let store = receiver_graph
        .register_cycle(program(STORE), Start::Tip)
        .unwrap();
    assert!(store.verify(tip, count(4), last).is_err());
    assert!(store.verify(tip, count(0), &receipts[0]).is_err());
    let constant = receiver_graph
        .register_cycle(program(MIX), Start::Constant(tip.to_vec()))
        .unwrap();
    assert!(constant.verify(tip, count(0), &receipts[0]).is_err());

    eprintln!(
        "anchor {anchor:?}, receiver registration {registered:?}, mean verification {verified:?}, receipts {sizes:?}, total {:?}",
        started.elapsed()
    );
}
