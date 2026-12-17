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
use dsig_sheetpan::transition::join::prefix::{
    Accepted, Count, Cycle, Ports, Program, Size, Start,
};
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
}

fn count(n: u64) -> Count {
    [n, 0, 0, 0, 0]
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// A 64-bit FNV-1a checksum of a receipt, printed so that a change to the prover that should
/// leave every proof byte in place can be compared before and after. Not pinned.
fn checksum(bytes: &[u8]) -> String {
    let sum = bytes.iter().fold(0xcbf2_9ce4_8422_2325u64, |h, &b| (h ^ b as u64).wrapping_mul(0x100_0000_01b3));
    format!("{sum:016x}")
}

/// Registration alone, without proving. Prints the Base and Step key
/// digests for both starts, so a change to how the verifier's rows are
/// produced can be compared before and after in about a second. The
/// values are deliberately not pinned here.
#[test]
fn mixer_cycle_registration_digests() {
    let relation = Transition::from_lean_wprg(MIX, LANES).unwrap();
    let graph = graph(&relation);
    for (name, start) in [("tip", Start::Tip), ("constant", Start::Constant(INITIAL.to_vec()))] {
        let cycle = graph.register_cycle(program(MIX), start.clone()).unwrap();
        let again = graph.register_cycle(program(MIX), start).unwrap();
        assert_eq!(cycle.key_digests(), again.key_digests());
        let [base, step] = cycle.key_digests();
        println!("{name} base {} step {}", hex(&base), hex(&step));
    }
    for (name, size) in [("leaf", Size::Compact), ("wide leaf", Size::Wide)] {
        let leaf = Cycle::register_sized(program(MIX), Start::Constant(INITIAL.to_vec()), size).unwrap();
        let again = Cycle::register_sized(program(MIX), Start::Constant(INITIAL.to_vec()), size).unwrap();
        assert_eq!(leaf.key_digests(), again.key_digests());
        let [base, step] = leaf.key_digests();
        println!("{name} base {} step {}", hex(&base), hex(&step));
        println!(
            "{name} dimensions {:?}, links {:?}, free hash rows {}, free table bits {}",
            leaf.dimensions(),
            leaf.link_dimensions(),
            leaf.free_hash_instances(),
            leaf.free_table_bits()
        );
        println!(
            "{name} Keccak rows [all, paths, transcript, program]: leaf key {:?}, step key {:?}; segments {:?}",
            leaf.hash_rows(0).unwrap(),
            leaf.hash_rows(1).unwrap(),
            leaf.segments()
        );
    }
}

/// The compiled Lean key weight (`Dsig.Sheetpan.KeyWeightC`) gives every key of the compact
/// and wide chain registrations the correction and weight `Query::evaluate_at` gives.
#[test]
fn mixer_cycle_compiled_key_weight() {
    for size in [Size::Compact, Size::Wide] {
        let cycle =
            Cycle::register_sized(program(MIX), Start::Constant(INITIAL.to_vec()), size).unwrap();
        cycle.compiled_key_weight_agrees(0x6b77_0001, 4).unwrap();
    }
}

/// A cycle with no anchor: a leaf that verifies no child fixes the first
/// state, and three steps follow. A receiver registers from the descriptor
/// bytes and the first state alone.
#[test]
fn mixer_cycle_from_constant_leaf() {
    constant_leaf(Size::Compact, 300_000..340_000);
}

/// Leaves that state their start. A `Start::Stated` registration proves a
/// leaf at any first state under one Base key and binds the state through
/// the leaf digest, which a Step continues; a `Start::Checkpoint`
/// registration proves only leaves whose leaf digest is the checkpoint; a
/// constant registration only its constant.
#[test]
fn mixer_cycle_from_stated_leaves() {
    let other: State = [2, 17, 23, 41];
    let register = |start: Start| Cycle::register_sized(program(MIX), start, Size::Compact).unwrap();
    let stated = register(Start::Stated);
    let p = stated.program().clone();
    let leaves = [INITIAL, other].map(|s| stated.leaf_at(&s, [9; 32]).unwrap());
    let receiver = register(Start::Stated);
    assert_eq!(receiver.key_digests(), stated.key_digests());
    for (s, leaf) in [INITIAL, other].iter().zip(&leaves) {
        let accepted = receiver.verify(count(0), leaf).unwrap();
        assert_eq!((&accepted.state[..], accepted.digest), (&s[..], p.leaf_digest(s).unwrap()));
    }
    let m = 0xfeed;
    let step = stated.advance(count(0), &leaves[1], &trace(other, m), [10; 32]).unwrap();
    let next = mix(other, m);
    let accepted = receiver.verify(count(1), &step).unwrap();
    assert_eq!(accepted.state, next.to_vec());
    assert_eq!(accepted.digest, p.digest(p.leaf_digest(&other).unwrap(), &[m], &next).unwrap());
    // Word 6 is the first state word of the statement.
    let mut changed = leaves[0].clone();
    changed[8 * 6] ^= 1;
    assert!(receiver.verify(count(0), &changed).is_err());

    let checkpoint = p.leaf_digest(&INITIAL).unwrap();
    let at = register(Start::Checkpoint(checkpoint));
    assert_ne!(at.key_digests()[0], stated.key_digests()[0]);
    let leaf = at.leaf_at(&INITIAL, [11; 32]).unwrap();
    assert_eq!(at.verify(count(0), &leaf).unwrap().digest, checkpoint);
    assert!(at.leaf_at(&other, [12; 32]).is_err());
    assert!(at.verify(count(0), &leaves[1]).is_err());

    let constant = register(Start::Constant(INITIAL.to_vec()));
    assert!(constant.leaf_at(&other, [13; 32]).is_err());
    assert!(constant.verify(count(0), &leaves[1]).is_err());
}

/// The same history over the 28-variable table with 16,384 Keccak rows,
/// the table of a registration whose keys verify two children.
#[test]
fn mixer_cycle_from_constant_leaf_wide() {
    constant_leaf(Size::Wide, 300_000..420_000);
}

fn constant_leaf(size: Size, bytes: std::ops::Range<usize>) {
    let register = || Cycle::register_sized(program(MIX), Start::Constant(INITIAL.to_vec()), size).unwrap();
    let started = Instant::now();
    let issuer = register();
    let registered = started.elapsed();
    let messages = [3, 0xfeed, u64::MAX];
    let t = Instant::now();
    let mut receipts = vec![issuer.leaf([7; 32]).unwrap()];
    let leaf = t.elapsed();
    let mut expected = vec![(INITIAL, issuer.program().leaf_digest(&INITIAL).unwrap())];
    let mut steps = vec![];
    for (i, &m) in messages.iter().enumerate() {
        let (state, digest) = *expected.last().unwrap();
        let t = Instant::now();
        let receipt = issuer
            .advance(count(i as u64), receipts.last().unwrap(), &trace(state, m), [8 + i as u8; 32])
            .unwrap();
        steps.push(t.elapsed());
        let next = mix(state, m);
        expected.push((next, issuer.program().digest(digest, &[m], &next).unwrap()));
        receipts.push(receipt);
    }
    // A leaf has no predecessor to continue from under another start.
    assert!(matches!(
        issuer.begin(INITIAL, &receipts[0], [0; 32]),
        Err(StepError::BadStatement("cycle has no anchor"))
    ));
    let digests = issuer.key_digests();
    drop(issuer);

    let receiver = register();
    assert_eq!(receiver.key_digests(), digests);
    let t = Instant::now();
    for n in (0..receipts.len()).rev() {
        let (state, digest) = expected[n];
        assert_eq!(
            receiver.verify(count(n as u64), &receipts[n]).unwrap(),
            Accepted {
                outputs: vec![],
                state: state.to_vec(),
                public: vec![if n == 0 { 0 } else { messages[n - 1] }],
                digest,
            }
        );
    }
    let verified = t.elapsed() / receipts.len() as u32;
    let sizes: Vec<_> = receipts.iter().map(Vec::len).collect();
    assert!(sizes.iter().all(|n| bytes.contains(n)), "{sizes:?}");

    // The statement checks a receiver relies on. Word offsets: tag, five
    // count words, then state, public and digest.
    let last = &receipts[3];
    for wrong in [count(2), count(4), count(0)] {
        assert!(matches!(
            receiver.verify(wrong, last),
            Err(StepError::BadStatement("wrong cycle count"))
        ));
    }
    for word in [1, 6, 9, 10, 11, 14] {
        let mut changed = last.clone();
        changed[8 * word] ^= 1;
        assert!(receiver.verify(count(3), &changed).is_err(), "word {word}");
    }
    let mut changed = last.clone();
    *changed.last_mut().unwrap() ^= 1;
    assert!(receiver.verify(count(3), &changed).is_err());
    // The leaf receipt is not a Step receipt, and the reverse.
    let mut as_step = receipts[0].clone();
    as_step[8] = 1;
    assert!(receiver.verify(count(1), &as_step).is_err());
    let mut as_leaf = receipts[1].clone();
    as_leaf[8] = 0;
    assert!(receiver.verify(count(0), &as_leaf).is_err());
    // Another first state is another registration: its keys accept none
    // of these receipts.
    let other = Cycle::register_sized(program(MIX), Start::Constant(vec![2, 17, 23, 41]), size).unwrap();
    assert_ne!(other.key_digests()[0], digests[0]);
    assert!(other.verify(count(0), &receipts[0]).is_err());
    assert!(other.verify(count(3), last).is_err());
    // So is the same program over the other table.
    let resized = match size {
        Size::Compact => Size::Wide,
        Size::Wide => Size::Compact,
    };
    let resized = Cycle::register_sized(program(MIX), Start::Constant(INITIAL.to_vec()), resized).unwrap();
    assert_ne!(resized.key_digests(), digests);
    assert!(resized.verify(count(0), &receipts[0]).is_err());
    assert!(resized.verify(count(3), last).is_err());

    eprintln!(
        "{size:?}: registration {registered:?}, leaf {leaf:?}, steps {steps:?}, mean verification {verified:?}, receipts {sizes:?}, total {:?}",
        started.elapsed()
    );
    eprintln!("{size:?}: receipt checksums {:?}", receipts.iter().map(|r| checksum(r)).collect::<Vec<_>>());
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
    let mut expected = vec![(tip, issuer.program().leaf_digest(&tip).unwrap())];
    for (i, &m) in messages.iter().enumerate() {
        let (state, digest) = *expected.last().unwrap();
        let t = Instant::now();
        let receipt = issuer
            .advance(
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
        issuer.advance(count(4), &receipts[4], &outside, [0; 32]),
        Err(StepError::BadStatement("unsatisfied step program"))
    ));
    assert!(matches!(
        issuer.advance(count(4), &receipts[4], &trace(tip, 9), [0; 32]),
        Err(StepError::BadStatement(
            "witness does not start at the old state"
        ))
    ));
    // Candidates the receiver must decide: the same two assignments proved
    // anyway, and a satisfying assignment with a zero line quotient.
    let honest = |old: &_, fresh: &_, out: &mut _| issuer.quotient(old, fresh, out);
    let unsatisfied = issuer
        .advance_with_quotient(count(4), &receipts[4], &outside, [60; 32], honest)
        .unwrap();
    let detached = issuer
        .advance_with_quotient(count(4), &receipts[4], &trace(tip, 9), [61; 32], honest)
        .unwrap();
    let no_quotient = issuer
        .advance_with_quotient(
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
        let accepted = receiver.verify(count(n as u64), &receipts[n]).unwrap();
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
            receiver.verify(wrong, last),
            Err(StepError::BadStatement("wrong cycle count"))
        ));
    }
    // The count, each statement word and the proof are bound. Word offsets:
    // tag, five count words, the intermediate output and the tip, then
    // state, public and digest.
    for word in [1, 6, 10, 13, 14, 17, 18, 19, 22] {
        let mut changed = last.clone();
        changed[8 * word] ^= 1;
        assert!(receiver.verify(count(4), &changed).is_err(), "word {word}");
    }
    let mut changed = last.clone();
    *changed.last_mut().unwrap() ^= 1;
    assert!(receiver.verify(count(4), &changed).is_err());
    assert!(receiver.verify(count(4), &last[..last.len() - 1]).is_err());
    // A receipt is not one for a neighbouring count with the count rewritten.
    let mut renumbered = receipts[3].clone();
    renumbered[8] = 4;
    assert!(receiver.verify(count(4), &renumbered).is_err());
    // A base receipt presented where a step is due, and the reverse.
    let mut as_step = receipts[0].clone();
    as_step[8] = 1;
    assert!(receiver.verify(count(1), &as_step).is_err());

    // Candidates outside the relation reach the proof and fail there.
    for (name, bytes) in [("unsatisfied", &unsatisfied), ("detached", &detached)] {
        assert!(
            matches!(receiver.verify(count(5), bytes), Err(StepError::Verifier(_))),
            "{name}"
        );
    }
    assert!(matches!(
        receiver.verify(count(5), &no_quotient),
        Err(StepError::Verifier(e)) if e == "cycle terminal scalar"
    ));

    // Another registered program has other keys.
    let store = receiver_graph
        .register_cycle(program(STORE), Start::Tip)
        .unwrap();
    assert!(store.verify(count(4), last).is_err());
    assert!(store.verify(count(0), &receipts[0]).is_err());
    let constant = receiver_graph
        .register_cycle(program(MIX), Start::Constant(tip.to_vec()))
        .unwrap();
    assert!(constant.verify(count(0), &receipts[0]).is_err());

    eprintln!(
        "anchor {anchor:?}, receiver registration {registered:?}, mean verification {verified:?}, receipts {sizes:?}, total {:?}",
        started.elapsed()
    );
}
