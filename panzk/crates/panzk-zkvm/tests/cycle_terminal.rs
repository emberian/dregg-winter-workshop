//! A tab escrow history ended by a terminal receipt: the last node's table
//! is committed and opened by the Ring71 lattice wrap instead of BinPcs
//! (`tab_escrow_terminal_receipt`), or proved in `dsig_slab::hidden`'s
//! mode on the uniform opening (`tab_escrow_sealed_receipt`).
//!
//! The receiver decides either from the bytes alone with the same
//! registered keys. Two issuances of the same statement differ in their
//! bytes; their lengths differ only by the opening's query answers, whose
//! number follows from the query positions the receiver draws itself
//! ([`fixed_part`]). The carry is a function of the
//! child's transcript only: a child issued from another seed gives the
//! same statement another carry (`PanZk.Zkvm.CycleSeal.carry_eq_sim`).
//!
//! ```sh
//! DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p panzk-zkvm --test cycle_terminal -- --nocapture
//! ```
use dsig_binfield::BinExt;
use dsig_sheetpan::transition::prefix::Cycle;
use dsig_slab::zk::ZkUniformOpening;
use panzk_zkvm::bushel_host::TabState;
use panzk_zkvm::word_ivc::cycle::tab_step;
use std::sync::{Mutex, PoisonError};
use std::time::Instant;

const PAYER: u64 = 501;
const PAYEE: u64 = 502;

fn count(n: u64) -> [u64; 5] {
    [n, 0, 0, 0, 0]
}

/// A tab escrow history from the opened escrow: the leaf and two ordinary
/// settlements, with the witness of a third call.
struct History {
    opened: TabState,
    calls: [[u64; 7]; 3],
    receipts: Vec<Vec<u8>>,
    states: Vec<Vec<u64>>,
    digests: Vec<[u64; 4]>,
    witnesses: Vec<Vec<u64>>,
    /// The second receipt again from another seed: the same statement, another history.
    second_again: Vec<u8>,
    /// A receiver's own registration from the pinned program bytes.
    receiver: Cycle,
}

/// `run` on the one history of this process. The proofs of the two endings are made one after the other: each holds a
/// node's tables, which are most of what this test needs.
fn with_history(run: impl FnOnce(&Cycle, &History)) {
    static MADE: Mutex<Option<(Cycle, History)>> = Mutex::new(None);
    // A test that failed leaves the history as it was.
    let mut made = MADE.lock().unwrap_or_else(PoisonError::into_inner);
    let (cycle, history) = made.get_or_insert_with(history);
    run(cycle, history);
}

fn history() -> (Cycle, History) {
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
    let initial = opened.cells().to_vec();
    let cycle = Cycle::register(step.program().clone(), initial.clone()).unwrap();
    // Two settlements by the payee on the payer's behalf, then a third; each names the total settled so far.
    let calls: [[u64; 7]; 3] = [
        [0, 250, PAYEE, PAYER, 0, 1000, 3],
        [0, 550, PAYEE, PAYER, 0, 1000, 3],
        [0, 650, PAYEE, PAYER, 0, 1000, 3],
    ];
    let mut receipts = vec![cycle.leaf([50; 32]).unwrap()];
    let mut states = vec![opened.cells().to_vec()];
    let mut digests = vec![cycle.program().leaf_digest(&initial).unwrap()];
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
    let second_again = cycle.advance(count(1), &receipts[1], &witnesses[1], [92; 32]).unwrap();
    let receiver = Cycle::register(tab_step().unwrap().program().clone(), initial).unwrap();
    (cycle, History { opened, calls, receipts, states, digests, witnesses, second_again, receiver })
}

#[test]
fn tab_escrow_terminal_receipt() {
    with_history(|cycle, h| {
        let History { opened, calls, receipts, states, digests, witnesses, second_again, receiver } = h;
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
        // Their lengths may differ: the lattice opening ends in a witness written by the shorter of two codes
        // (`golomb_rice::pack_l2_witness`), and this ending does not hide.
        assert_ne!(terminal, reissued);
        let carry = |n: u64, receipt: &[u8]| cycle.carry_words(count(n), receipt).unwrap();
        // A node's carry comes from its child's transcript, whatever its own
        // opening and seed.
        assert_eq!(carry(3, &terminal), carry(3, &ordinary));
        assert_eq!(carry(3, &terminal), carry(3, &reissued));
        // The second receipt again has the same statement and the same carry,
        // other unread commitment words. Its parent draws another carry for
        // the same third statement.
        assert_ne!(*second_again, receipts[2]);
        assert_eq!(carry(2, second_again), carry(2, &receipts[2]));
        let other = cycle
            .advance_terminal(count(2), second_again, &witnesses[2], [90; 32])
            .unwrap();
        assert_ne!(carry(3, &other), carry(3, &terminal));

        let t = Instant::now();
        for receipt in [&terminal, &reissued, &other] {
            let accepted = receiver.verify_terminal(count(3), receipt).unwrap();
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
        for at in [8 * 6, 8 * 32, terminal.len() - 9] {
            let mut changed = terminal.clone();
            changed[at] ^= 1;
            assert!(receiver.verify_terminal(count(3), &changed).is_err(), "byte {at}");
        }
        let mut other_start = *opened;
        other_start.budget += 1;
        let elsewhere =
            Cycle::register(tab_step().unwrap().program().clone(), other_start.cells().to_vec())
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

/// The bytes of a sealed receipt before its opening, and of the opening
/// without its query answers. The openings of a tree share path nodes and
/// repeated positions, so their number is a function of the query positions,
/// which are the transcript's coins; everything else has a fixed length.
fn fixed_part(sealed: &[u8]) -> (usize, usize) {
    let at = sealed.windows(4).rposition(|w| w == b"ZKU1").expect("a uniform opening");
    let mut opening = ZkUniformOpening::<BinExt>::from_bytes(&sealed[at..]).expect("the opening decodes");
    for tree in &mut opening.pcs.openings {
        tree.base_fibers.clear();
        tree.ext_fibers.clear();
        tree.siblings.clear();
    }
    (at, opening.to_bytes().len())
}

/// The third call sealed: a fresh receiver decides it from its bytes, the
/// statement checks are ordinary assertions, and two sealings of different
/// histories with the same statement differ, with fixed parts of one length.
#[test]
fn tab_escrow_sealed_receipt() {
    with_history(|cycle, h| {
        let t = Instant::now();
        let sealed = cycle
            .advance_sealed(count(2), &h.receipts[2], &h.witnesses[2], [90; 32])
            .unwrap();
        let proved = t.elapsed();
        // The same third statement over another second receipt: another
        // history with the same public statement.
        let other = cycle
            .advance_sealed(count(2), &h.second_again, &h.witnesses[2], [90; 32])
            .unwrap();
        assert_eq!(fixed_part(&sealed), fixed_part(&other));
        assert_ne!(sealed, other);

        let receiver = &h.receiver;
        let t = Instant::now();
        for receipt in [&sealed, &other] {
            let accepted = receiver.verify_sealed(count(3), receipt).unwrap();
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
