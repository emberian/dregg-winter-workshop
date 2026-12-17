//! SPL Token transfers on the mainnet `spl_token.so` as steps of the recursive cycle.
//!
//! The step program is `solana-lift/artifacts/spl_token_transfer.wprg`, the
//! rows `SolanaLift.Transfer.transferStep` emitted from Lean. Its state is the
//! two token account images (62 words: lamports, 165 data bytes, executable,
//! owner and address of each); each step publishes the amount, the
//! authority's address and its data length. In Lean, `tokenRows_sound` and
//! `relation_executes` say that every satisfying trace is a successful run of
//! the certified program bytes (`Sbpf.runFuel` from the ELF entry, through
//! trjitt's `Certificate.scenario`) on any serialized input holding the step's
//! state, leaving the step's successor state, and `relation_effect` says what
//! the step changes as `PanZk.Solana.Effect`.
//!
//! The inputs are `solana-lift/artifacts/spl_token_transfer.chain`, written
//! by `lake exe solana-lift-replay`: trjitt's recorded Transfer input and the
//! seven inputs that follow it, each replayed on the pinned ELF by the Lean
//! reference interpreter. This test checks that the witness the rows solve
//! has exactly the successor state that run left in its input buffer.
//!
//! ```sh
//! DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p panzk-zkvm --test cycle_spl_transfer -- --nocapture
//! ```
use dsig_sheetpan::StepError;
use dsig_sheetpan::transition::join::prefix::Start;
use dsig_sheetpan::transition::join::{Graph, Node, Source};
use dsig_sheetpan::transition::{Lane, State, Transition};
use panzk_zkvm::word_ivc::cycle::StepProgram;
use std::time::Instant;

const WPRG: &[u8] = include_bytes!("../../../../solana-lift/artifacts/spl_token_transfer.wprg");
const LATTICE_WPRG: &[u8] =
    include_bytes!("../../../../solana-lift/artifacts/spl_token_transfer_lattice.wprg");
const CHAIN: &[u8] = include_bytes!("../../../../solana-lift/artifacts/spl_token_transfer.chain");
const MIX: &[u8] =
    include_bytes!("../../../../dsig-v2/crates/dsig-sheetpan/descriptors/transition_mixer.wprg");
const INITIAL: State = [1, 17, 23, 41];
const STATE: usize = 62;
const PUBLIC: usize = 6;
// Data word 8 of each image is the token balance.
const SOURCE: usize = 9;
const DESTINATION: usize = 31 + 9;

fn count(n: u64) -> [u64; 5] {
    [n, 0, 0, 0, 0]
}

/// The start state and, per transfer, the published words and the state the
/// reference run left.
fn chain() -> (Vec<u64>, Vec<([u64; PUBLIC], Vec<u64>)>) {
    let words: Vec<u64> = CHAIN
        .chunks_exact(8)
        .map(|c| u64::from_le_bytes(c.try_into().unwrap()))
        .collect();
    assert_eq!((words.len() - STATE) % (PUBLIC + STATE), 0);
    let steps = words[STATE..]
        .chunks_exact(PUBLIC + STATE)
        .map(|s| (s[..PUBLIC].try_into().unwrap(), s[PUBLIC..].to_vec()))
        .collect();
    (words[..STATE].to_vec(), steps)
}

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

/// A cycle's Base key verifies some anchored statement. This one is an
/// unrelated pair of mixer receipts, as in `cycle_tab`.
fn anchor(relation: &Transition) -> (Graph<'_>, State, State, Vec<u8>) {
    let (mid, first) = seal(relation, INITIAL, [1, 2, 3], 1);
    let (tip, second) = seal(relation, mid, [4, 5, 6], 2);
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
    let graph = Graph::new(relation, &nodes)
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
    (graph, mid, tip, projected)
}

#[test]
fn step_program_matches_the_reference_runs() {
    let step = StepProgram::from_lean_wprg(WPRG).unwrap();
    let p = step.program();
    let c = p.capacity();
    assert_eq!((c.words, c.state_words, c.public_words), (136, STATE, PUBLIC));
    let (start, steps) = chain();
    assert_eq!(steps.len(), 8);
    let mut state = start.clone();
    for (public, after) in &steps {
        let given: Vec<u64> = state.iter().chain(public).copied().collect();
        let w = step.witness(&given).unwrap();
        p.check(&state, &w).unwrap();
        assert_eq!(&p.state_of(&w), after, "circuit and reference run differ");
        assert_eq!(p.public_of(&w), public);
        // Only the two balances change.
        for (i, (a, b)) in state.iter().zip(after).enumerate() {
            assert_eq!(a == b, i != SOURCE && i != DESTINATION, "word {i}");
        }
        assert_eq!(state[SOURCE] - after[SOURCE], public[0]);
        assert_eq!(after[DESTINATION] - state[DESTINATION], public[0]);
        state = after.clone();
    }
    assert_eq!(state[SOURCE], 1_000_000 - 543_244);

    // Inputs outside the relation: more than the balance, a zero amount, a
    // destination of another mint, a source account another key owns.
    let (public, _) = &steps[0];
    let cases: [(&str, Box<dyn Fn(&mut Vec<u64>)>); 4] = [
        ("overdraw", Box::new(|g| g[STATE] = g[SOURCE] + 1)),
        ("zero", Box::new(|g| g[STATE] = 0)),
        ("mint", Box::new(|g| g[31 + 1] ^= 1)),
        ("authority", Box::new(|g| g[STATE + 1] ^= 1)),
    ];
    for (name, change) in cases {
        let mut given: Vec<u64> = start.iter().chain(public).copied().collect();
        change(&mut given);
        let w = step.witness(&given).unwrap();
        assert!(p.check(&given[..STATE], &w).is_err(), "{name}");
    }
}

/// Base and the eight transfers of the chain, one per receipt, then all eight
/// in one receipt, decided by a fresh receiver.
#[test]
fn spl_transfer_cycle() {
    let started = Instant::now();
    let relation = Transition::from_lean_wprg(MIX, 3).unwrap();
    let (graph, mid, tip, projected) = anchor(&relation);
    let anchored = started.elapsed();
    let (start, steps) = chain();

    let step = StepProgram::from_lean_wprg(WPRG).unwrap();
    let t = Instant::now();
    let cycle = graph
        .register_cycle(step.program().clone(), Start::Constant(start.clone()))
        .unwrap();
    eprintln!(
        "transfer program {:?}; registered in {:?}; step key dimensions={:?}",
        cycle.program().capacity(),
        t.elapsed(),
        cycle.dimensions()
    );
    let mut receipts = vec![cycle.begin(tip, &projected, [50; 32]).unwrap()];
    let mut expected = vec![(start.clone(), [0u64; 4])];
    let mut state = start.clone();
    let mut digest = [0u64; 4];
    let mut proving = vec![];
    for (n, (public, after)) in steps.iter().enumerate() {
        let given: Vec<u64> = state.iter().chain(public).copied().collect();
        let witness = step.witness(&given).unwrap();
        let t = Instant::now();
        let receipt = cycle
            .advance(count(n as u64), receipts.last().unwrap(), &witness, [51 + n as u8; 32])
            .unwrap();
        proving.push(t.elapsed());
        eprintln!("transfer {} of {} in {:?}: {} bytes", n + 1, public[0], proving[n], receipt.len());
        digest = cycle.program().digest(digest, public, after).unwrap();
        state = after.clone();
        expected.push((state.clone(), digest));
        receipts.push(receipt);
    }

    // A transfer of more than the balance is outside the relation.
    let mut over: Vec<u64> = state.iter().chain(&steps[0].0).copied().collect();
    over[STATE] = state[SOURCE] + 1;
    let outside = step.witness(&over).unwrap();
    assert!(matches!(
        cycle.advance(count(8), &receipts[8], &outside, [0; 32]),
        Err(StepError::BadStatement("unsatisfied step program"))
    ));
    drop(cycle);

    let receiver = graph
        .register_cycle(
            StepProgram::from_lean_wprg(WPRG).unwrap().program().clone(),
            Start::Constant(start.clone()),
        )
        .unwrap();
    let t = Instant::now();
    for n in (0..receipts.len()).rev() {
        let accepted = receiver.verify(count(n as u64), &receipts[n]).unwrap();
        assert_eq!(accepted.outputs, [mid, tip]);
        assert_eq!((&accepted.state, accepted.digest), (&expected[n].0, expected[n].1));
        if n > 0 {
            assert_eq!(accepted.public, steps[n - 1].0);
        }
    }
    let verified = t.elapsed() / receipts.len() as u32;
    assert!(receiver.verify(count(7), &receipts[8]).is_err());
    let mut changed = receipts[8].clone();
    changed[8 * 14] ^= 1;
    assert!(receiver.verify(count(8), &changed).is_err());
    let mut other = start.clone();
    other[SOURCE] += 1;
    let elsewhere = graph
        .register_cycle(
            StepProgram::from_lean_wprg(WPRG).unwrap().program().clone(),
            Start::Constant(other),
        )
        .unwrap();
    assert!(elsewhere.verify(count(8), &receipts[8]).is_err());
    drop(elsewhere);
    drop(receiver);

    // The whole chain as one step: eight applications of the same rows.
    let eight = StepProgram::from_lean_wprg(WPRG).unwrap().repeated(steps.len()).unwrap();
    let batch = graph
        .register_cycle(eight.program().clone(), Start::Constant(start.clone()))
        .unwrap();
    let mut given = start.clone();
    for (public, _) in &steps {
        given.extend(public);
    }
    let witness = eight.witness(&given).unwrap();
    let base = batch.begin(tip, &projected, [60; 32]).unwrap();
    let t = Instant::now();
    let receipt = batch.advance(count(0), &base, &witness, [61; 32]).unwrap();
    let batched = t.elapsed();
    let t = Instant::now();
    let accepted = batch.verify(count(1), &receipt).unwrap();
    let batch_verified = t.elapsed();
    // A repeated program keeps the statement's shape: the final state, the
    // words the last application publishes, and the digest extended once per
    // application, so the one receipt binds all eight transfers.
    assert_eq!(&accepted.state, &steps[7].1);
    assert_eq!(accepted.public, steps[7].0);
    assert_eq!(accepted.digest, expected[8].1);

    eprintln!(
        "anchor {anchored:?}; per transfer step {:?} to {:?}; mean verification {verified:?}; receipts {:?}; eight transfers in one step {batched:?}, verified in {batch_verified:?}, {} bytes; total {:?}",
        proving.iter().min().unwrap(),
        proving.iter().max().unwrap(),
        receipts.iter().map(Vec::len).collect::<Vec<_>>(),
        receipt.len(),
        started.elapsed()
    );
}

// The Accounts Lattice Hash (SIMD-0215) of one account, computed with the
// blake3 crate as consensus/src/delta.rs does: BLAKE3-XOF over lamports,
// data, executable, owner and address, 2048 bytes read as 1024 u16.
fn image(words: &[u64]) -> Vec<u8> {
    let le = |range: std::ops::Range<usize>| -> Vec<u8> {
        words[range].iter().flat_map(|w| w.to_le_bytes()).collect()
    };
    let mut out = le(0..1);
    out.extend(&le(1..22)[..165]);
    out.push(words[22] as u8);
    out.extend(le(23..27));
    out.extend(le(27..31));
    assert_eq!(out.len(), 238);
    out
}

fn lattice(image: &[u8]) -> Vec<u16> {
    let mut xof = [0u8; 2048];
    blake3::Hasher::new().update(image).finalize_xof().fill(&mut xof);
    xof.chunks_exact(2).map(|c| u16::from_le_bytes([c[0], c[1]])).collect()
}

/// The Transfer step with the lattice hash of its account changes inside
/// it (`SolanaLift.Transfer.latticeStep`, `lattice_relation`): state is the
/// two images and a 1024-coordinate accumulator. The solved accumulator is
/// checked against the blake3 crate; then two transfers are proved and a
/// fresh receiver decides them.
#[test]
fn spl_transfer_lattice_cycle() {
    let step = StepProgram::from_lean_wprg(LATTICE_WPRG).unwrap();
    let p = step.program();
    let c = p.capacity();
    eprintln!("lattice transfer program {c:?}");
    assert_eq!((c.state_words, c.public_words), (STATE + 1024, PUBLIC));
    let (start, steps) = chain();
    let mut state: Vec<u64> = start.iter().copied().chain(std::iter::repeat_n(0, 1024)).collect();
    let mut sum = vec![0u16; 1024];
    let mut witnesses = vec![];
    for (public, after) in &steps[..2] {
        let given: Vec<u64> = state.iter().chain(public).copied().collect();
        let t = Instant::now();
        let w = step.witness(&given).unwrap();
        let solved = t.elapsed();
        p.check(&state, &w).unwrap();
        let next = p.state_of(&w);
        assert_eq!(&next[..STATE], &after[..], "images differ from the reference run");
        let terms = [
            (&state[..31], false),
            (&state[31..62], false),
            (&after[..31], true),
            (&after[31..62], true),
        ];
        for (words, add) in terms {
            for (s, v) in sum.iter_mut().zip(lattice(&image(words))) {
                *s = if add { s.wrapping_add(v) } else { s.wrapping_sub(v) };
            }
        }
        let got: Vec<u16> = next[STATE..].iter().map(|&x| x as u16).collect();
        assert_eq!(got, sum, "accumulator differs from blake3");
        eprintln!("witness solved in {solved:?}");
        witnesses.push(w);
        state = next;
    }

    let relation = Transition::from_lean_wprg(MIX, 3).unwrap();
    let (graph, _, tip, projected) = anchor(&relation);
    let start_state: Vec<u64> = start.iter().copied().chain(std::iter::repeat_n(0, 1024)).collect();
    let t = Instant::now();
    let cycle = graph
        .register_cycle(p.clone(), Start::Constant(start_state.clone()))
        .unwrap();
    eprintln!("registered in {:?}; dimensions={:?}", t.elapsed(), cycle.dimensions());
    let mut receipts = vec![cycle.begin(tip, &projected, [70; 32]).unwrap()];
    for (n, w) in witnesses.iter().enumerate() {
        let t = Instant::now();
        let receipt = cycle
            .advance(count(n as u64), receipts.last().unwrap(), w, [71 + n as u8; 32])
            .unwrap();
        eprintln!("lattice transfer {} in {:?}: {} bytes", n + 1, t.elapsed(), receipt.len());
        receipts.push(receipt);
    }
    drop(cycle);
    let receiver = graph
        .register_cycle(
            StepProgram::from_lean_wprg(LATTICE_WPRG).unwrap().program().clone(),
            Start::Constant(start_state),
        )
        .unwrap();
    let t = Instant::now();
    let accepted = receiver.verify(count(2), &receipts[2]).unwrap();
    eprintln!("verified in {:?}", t.elapsed());
    assert_eq!(accepted.state, state);
    let got: Vec<u16> = accepted.state[STATE..].iter().map(|&x| x as u16).collect();
    assert_eq!(got, sum);
}

/// Capacity: `SPL_COPIES` transfers of one token each (default 2048, the
/// most the 2^19-word segment holds at 256 words a lane) in one step.
///
/// ```sh
/// SPL_COPIES=2048 DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p panzk-zkvm --test cycle_spl_transfer -- --nocapture --ignored spl_transfer_capacity
/// ```
#[test]
#[ignore = "capacity measurement"]
fn spl_transfer_capacity() {
    let copies: usize = std::env::var("SPL_COPIES")
        .ok()
        .map_or(2048, |v| v.parse().unwrap());
    let relation = Transition::from_lean_wprg(MIX, 3).unwrap();
    let (graph, _, tip, projected) = anchor(&relation);
    let (start, steps) = chain();
    let t = Instant::now();
    let step = StepProgram::from_lean_wprg(WPRG).unwrap().repeated(copies).unwrap();
    let cycle = graph
        .register_cycle(step.program().clone(), Start::Constant(start.clone()))
        .unwrap();
    eprintln!(
        "copies={copies} program {:?}; registered in {:?}; dimensions={:?}",
        cycle.program().capacity(),
        t.elapsed(),
        cycle.dimensions()
    );
    let base = cycle.begin(tip, &projected, [50; 32]).unwrap();
    let mut given = start.clone();
    let authority = &steps[0].0[1..];
    for _ in 0..copies {
        given.push(1);
        given.extend(authority);
    }
    let t = Instant::now();
    let witness = step.witness(&given).unwrap();
    let solved = t.elapsed();
    let t = Instant::now();
    let receipt = cycle.advance(count(0), &base, &witness, [51; 32]).unwrap();
    let proved = t.elapsed();
    let t = Instant::now();
    let accepted = cycle.verify(count(1), &receipt).unwrap();
    eprintln!(
        "witness {solved:?}, step {proved:?}, verification {:?}, receipt {} bytes",
        t.elapsed(),
        receipt.len()
    );
    assert_eq!(accepted.state[SOURCE], start[SOURCE] - copies as u64);
    assert_eq!(accepted.state[DESTINATION], start[DESTINATION] + copies as u64);
}
