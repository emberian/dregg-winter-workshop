//! A tab escrow history ended by a terminal receipt: the last node's table
//! is committed and opened by the Ring71 lattice wrap instead of BinPcs
//! (`tab_escrow_terminal_receipt`), or proved in `dsig_slab::hidden`'s
//! mode on the uniform opening (`tab_escrow_sealed_receipt`).
//!
//! The receiver decides either from the bytes alone with the same
//! registered keys. Two issuances of the same statement have the same
//! length and differ in their bytes, and the carry is a function of the
//! child's transcript only: a child issued from another seed gives the
//! same statement another carry (`PanZk.Zkvm.CycleSeal.carry_eq_sim`).
//!
//! ```sh
//! DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p panzk-zkvm --test cycle_terminal -- --nocapture
//! ```
use dsig_sheetpan::transition::join::prefix::{Cycle, FoldProfile, Start};
use dsig_sheetpan::transition::join::{Graph, Node, Source};
use dsig_sheetpan::transition::{Lane, State, Transition};
use panzk_zkvm::bushel_host::TabState;
use panzk_zkvm::word_ivc::cycle::tab_step;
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

/// A tab escrow history over a two-seal anchor: the leaf and two ordinary
/// settlements, with the witness of a third call.
struct History {
    mid: State,
    tip: State,
    opened: TabState,
    start: Start,
    calls: [[u64; 7]; 3],
    receipts: Vec<Vec<u8>>,
    states: Vec<Vec<u64>>,
    digests: Vec<[u64; 4]>,
    witnesses: Vec<Vec<u64>>,
}

fn with_history(run: impl FnOnce(&Graph<'_>, &Cycle<'_, '_>, &History)) {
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
        .unwrap()
        .with_fold_profile(FoldProfile::ThreeStage);
    let (_, bridge) = graph.prove(&[&first, &second], [31; 32]).unwrap();
    let folded = graph.fold_join(tip, &bridge, [43; 32]).unwrap();
    let projected = graph
        .register_projected()
        .unwrap()
        .prove(tip, &folded, [79; 32])
        .unwrap();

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
    let start = Start::Constant(opened.cells().to_vec());
    let cycle = graph
        .register_cycle(step.program().clone(), start.clone())
        .unwrap();
    // Two settlements by the payee on the payer's behalf, then a third.
    let calls: [[u64; 7]; 3] = [
        [0, 250, PAYEE, PAYER, 0, 1000, 3],
        [0, 300, PAYEE, PAYER, 0, 1000, 3],
        [0, 100, PAYEE, PAYER, 0, 1000, 3],
    ];
    let mut receipts = vec![cycle.begin(tip, &projected, [50; 32]).unwrap()];
    let mut states = vec![opened.cells().to_vec()];
    let mut digests = vec![[0u64; 4]];
    let mut witnesses = vec![];
    for (n, args) in calls.iter().enumerate() {
        let given: Vec<u64> = states[n].iter().chain(args).copied().collect();
        let witness = step.witness(&given).unwrap();
        let public = cycle.program().public_of(&witness);
        let next = cycle.program().state_of(&witness);
        digests.push(cycle.program().digest(digests[n], &public, &next).unwrap());
        states.push(next);
        witnesses.push(witness);
        if n + 1 < calls.len() {
            receipts.push(
                cycle
                    .advance(count(n as u64), &receipts[n], &witnesses[n], [51 + n as u8; 32])
                    .unwrap(),
            );
        }
    }
    run(
        &graph,
        &cycle,
        &History { mid, tip, opened, start, calls, receipts, states, digests, witnesses },
    );
}

#[test]
fn tab_escrow_terminal_receipt() {
    with_history(|graph, cycle, h| {
        let History { mid, tip, opened, start, calls, receipts, states, digests, witnesses } = h;
        let (mid, tip, opened, start) = (*mid, *tip, *opened, start.clone());
        let ordinary = cycle
            .advance(count(2), &receipts[2], &witnesses[2], [53; 32])
            .unwrap();

        // The third call as a terminal receipt, twice.
        let t = Instant::now();
        let terminal = cycle
            .advance_terminal(count(2), &receipts[2], &witnesses[2], [90; 32])
            .unwrap();
        let proved = t.elapsed();
        let reissued = cycle
            .advance_terminal(count(2), &receipts[2], &witnesses[2], [91; 32])
            .unwrap();
        assert_eq!(terminal.len(), reissued.len());
        assert_ne!(terminal, reissued);
        let carry = |n: u64, receipt: &[u8]| cycle.carry_words(count(n), receipt).unwrap();
        // A node's carry comes from its child's transcript, whatever its own
        // opening and seed.
        assert_eq!(carry(3, &terminal), carry(3, &ordinary));
        assert_eq!(carry(3, &terminal), carry(3, &reissued));
        // The second receipt again from another seed: the same statement and
        // the same carry, other unread commitment words. Its parent draws
        // another carry for the same third statement.
        let second_again = cycle
            .advance(count(1), &receipts[1], &witnesses[1], [92; 32])
            .unwrap();
        assert_ne!(second_again, receipts[2]);
        assert_eq!(carry(2, &second_again), carry(2, &receipts[2]));
        let other = cycle
            .advance_terminal(count(2), &second_again, &witnesses[2], [90; 32])
            .unwrap();
        assert_eq!(other.len(), terminal.len());
        assert_ne!(carry(3, &other), carry(3, &terminal));

        // A receiver registering from the pinned program bytes.
        let receiver = graph
            .register_cycle(tab_step().unwrap().program().clone(), start)
            .unwrap();
        let t = Instant::now();
        for receipt in [&terminal, &reissued, &other] {
            let accepted = receiver.verify_terminal(count(3), receipt).unwrap();
            assert_eq!(accepted.outputs, [mid, tip]);
            assert_eq!(accepted.state, states[3]);
            assert_eq!(accepted.digest, digests[3]);
            assert_eq!(accepted.public[..7], calls[2]);
            assert_eq!(accepted.state[4], 650, "settled through the third call");
        }
        let decided = t.elapsed() / 3;
        let t = Instant::now();
        receiver.verify(count(3), &ordinary).unwrap();
        let decided_ordinary = t.elapsed();
        assert!(receiver.verify(count(3), &terminal).is_err());
        assert!(receiver.verify_terminal(count(3), &ordinary).is_err());
        assert!(receiver.verify_terminal(count(2), &terminal).is_err());
        // A statement word, a carry field and the lattice opening.
        for at in [8 * 14, 8 * 40, terminal.len() - 9] {
            let mut changed = terminal.clone();
            changed[at] ^= 1;
            assert!(receiver.verify_terminal(count(3), &changed).is_err(), "byte {at}");
        }
        let mut other_start = opened;
        other_start.budget += 1;
        let elsewhere = graph
            .register_cycle(
                tab_step().unwrap().program().clone(),
                Start::Constant(other_start.cells().to_vec()),
            )
            .unwrap();
        assert!(elsewhere.verify_terminal(count(3), &terminal).is_err());
        // A terminal receipt ends its history; the ordinary one continues.
        let given: Vec<u64> = states[3].iter().chain(&calls[0]).copied().collect();
        let next = tab_step().unwrap().witness(&given).unwrap();
        assert!(receiver.advance(count(3), &terminal, &next, [0; 32]).is_err());
        eprintln!(
            "terminal receipt {} bytes, proved in {proved:?}, decided in {decided:?}; ordinary receipt {} bytes, decided in {decided_ordinary:?}",
            terminal.len(),
            ordinary.len()
        );
    });
}

/// The third call sealed: a fresh receiver decides it from its bytes, the
/// statement checks are ordinary assertions, and two sealings of different
/// histories with the same statement have the same length and differ.
#[test]
fn tab_escrow_sealed_receipt() {
    with_history(|graph, cycle, h| {
        let t = Instant::now();
        let sealed = cycle
            .advance_sealed(count(2), &h.receipts[2], &h.witnesses[2], [90; 32])
            .unwrap();
        let proved = t.elapsed();
        // The same third statement over another second receipt: another
        // history with the same public statement.
        let second_again = cycle
            .advance(count(1), &h.receipts[1], &h.witnesses[1], [92; 32])
            .unwrap();
        let other = cycle
            .advance_sealed(count(2), &second_again, &h.witnesses[2], [90; 32])
            .unwrap();
        assert_eq!(sealed.len(), other.len());
        assert_ne!(sealed, other);

        let receiver = graph
            .register_cycle(tab_step().unwrap().program().clone(), h.start.clone())
            .unwrap();
        let t = Instant::now();
        for receipt in [&sealed, &other] {
            let accepted = receiver.verify_sealed(count(3), receipt).unwrap();
            assert_eq!(accepted.outputs, [h.mid, h.tip]);
            assert_eq!(accepted.state, h.states[3]);
            assert_eq!(accepted.digest, h.digests[3]);
            assert_eq!(accepted.public[..7], h.calls[2]);
            assert_eq!(accepted.state[4], 650, "settled through the third call");
        }
        let decided = t.elapsed() / 2;
        assert!(receiver.verify(count(3), &sealed).is_err());
        assert!(receiver.verify_terminal(count(3), &sealed).is_err());
        assert!(receiver.verify_sealed(count(2), &sealed).is_err());
        // A statement word, a carry field and the opening.
        for at in [8 * 14, 8 * 40, sealed.len() - 9] {
            let mut changed = sealed.clone();
            changed[at] ^= 1;
            assert!(receiver.verify_sealed(count(3), &changed).is_err(), "byte {at}");
        }
        let given: Vec<u64> = h.states[3].iter().chain(&h.calls[0]).copied().collect();
        let next = tab_step().unwrap().witness(&given).unwrap();
        assert!(receiver.advance(count(3), &sealed, &next, [0; 32]).is_err());
        eprintln!(
            "sealed receipt {} bytes, proved in {proved:?}, decided in {decided:?}",
            sealed.len()
        );
    });
}
