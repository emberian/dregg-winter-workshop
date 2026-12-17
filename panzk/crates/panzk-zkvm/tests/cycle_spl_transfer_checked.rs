//! SPL Token TransferChecked on the mainnet `spl_token.so` as steps of the recursive cycle.
//!
//! The step program is `solana-lift/artifacts/spl_token_transfer_checked.wprg`,
//! the rows `SolanaLift.Checked.checkedStep` emitted from Lean. Its state is
//! three account images in record order (83 words): the source token
//! account (31 words: lamports, 165 data bytes, executable, owner, address),
//! the mint (21 words: lamports, 82 data bytes, executable, owner, address)
//! and the destination token account; each step publishes the amount, the
//! decimals, the authority's address and its data length. In Lean,
//! `checkedRows_sound` and `checked_relation_executes` say that every
//! satisfying trace is a successful run of the certified program bytes
//! (`Sbpf.runFuel` from the ELF entry, through trjitt's
//! `CheckedCertificate.scenario`) on any serialized input holding the step's
//! state, leaving the step's successor state with the mint unchanged.
//!
//! The inputs are `solana-lift/artifacts/spl_token_transfer_checked.chain`,
//! written by `lake exe solana-lift-replay checked`: trjitt's
//! `transferCheckedInput` and the three inputs that follow it, each replayed
//! on the pinned ELF by the Lean reference interpreter. This test checks that
//! the witness the rows solve has exactly the successor state that run left in
//! its input buffer.
//!
//! ```sh
//! DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p panzk-zkvm --test cycle_spl_transfer_checked -- --nocapture
//! ```
use dsig_sheetpan::StepError;
use dsig_sheetpan::transition::prefix::Cycle;
use panzk_zkvm::word_ivc::cycle::StepProgram;
use std::time::Instant;

const WPRG: &[u8] = include_bytes!("../../../../solana-lift/artifacts/spl_token_transfer_checked.wprg");
const CHAIN: &[u8] = include_bytes!("../../../../solana-lift/artifacts/spl_token_transfer_checked.chain");
const STATE: usize = 83;
const PUBLIC: usize = 7;
const MINT: usize = 31;
const DEST: usize = 52;
// Data word 8 of each token image is the token balance.
const SOURCE: usize = 9;
const DESTINATION: usize = DEST + 9;
// Published words: amount, decimals, authority address, authority data length.
const AMOUNT: usize = STATE;
const DECIMALS: usize = STATE + 1;
const AUTHORITY: usize = STATE + 2;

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

#[test]
fn checked_step_program_matches_the_reference_runs() {
    let step = StepProgram::from_lean_wprg(WPRG).unwrap();
    let p = step.program();
    let c = p.capacity();
    assert_eq!((c.words, c.state_words, c.public_words), (180, STATE, PUBLIC));
    let (start, steps) = chain();
    assert_eq!(steps.len(), 4);
    let mut state = start.clone();
    for (public, after) in &steps {
        assert_eq!(public[1], 6, "decimals");
        let given: Vec<u64> = state.iter().chain(public).copied().collect();
        let w = step.witness(&given).unwrap();
        p.check(&state, &w).unwrap();
        assert_eq!(&p.state_of(&w), after, "circuit and reference run differ");
        assert_eq!(p.public_of(&w), public);
        // Only the two balances change; the mint image is carried word for word.
        for (i, (a, b)) in state.iter().zip(after).enumerate() {
            assert_eq!(a == b, i != SOURCE && i != DESTINATION, "word {i}");
        }
        assert_eq!(state[SOURCE] - after[SOURCE], public[0]);
        assert_eq!(after[DESTINATION] - state[DESTINATION], public[0]);
        state = after.clone();
    }
    assert_eq!(state[SOURCE], 1_000_000 - (250_000 + 1 + 4_242 + 99_999));

    // Inputs outside the relation: more than the balance, a zero amount,
    // decimals other than the mint's, a mint account of another address, a
    // destination of another mint, an uninitialized mint, a source account
    // another key owns.
    let (public, _) = &steps[0];
    let cases: [(&str, Box<dyn Fn(&mut Vec<u64>)>); 7] = [
        ("overdraw", Box::new(|g| g[AMOUNT] = g[SOURCE] + 1)),
        ("zero", Box::new(|g| g[AMOUNT] = 0)),
        ("decimals", Box::new(|g| g[DECIMALS] ^= 1)),
        ("mint address", Box::new(|g| g[MINT + 17] ^= 1)),
        ("destination mint", Box::new(|g| g[DEST + 1] ^= 1)),
        ("mint initialized", Box::new(|g| g[MINT + 6] ^= 1 << 40)),
        ("authority", Box::new(|g| g[AUTHORITY] ^= 1)),
    ];
    for (name, change) in cases {
        let mut given: Vec<u64> = start.iter().chain(public).copied().collect();
        change(&mut given);
        let w = step.witness(&given).unwrap();
        assert!(p.check(&given[..STATE], &w).is_err(), "{name}");
    }
}

/// Base and the four TransferChecked steps of the chain, one per receipt,
/// decided by a fresh receiver.
#[test]
fn spl_transfer_checked_cycle() {
    let started = Instant::now();
    let (start, steps) = chain();

    let step = StepProgram::from_lean_wprg(WPRG).unwrap();
    let t = Instant::now();
    let cycle = Cycle::register(step.program().clone(), start.clone()).unwrap();
    eprintln!(
        "transfer_checked program {:?}; registered in {:?}; step key dimensions={:?}",
        cycle.program().capacity(),
        t.elapsed(),
        cycle.dimensions()
    );
    let mut receipts = vec![cycle.leaf([80; 32]).unwrap()];
    let mut digest = cycle.program().leaf_digest(&start).unwrap();
    let mut expected = vec![(start.clone(), digest)];
    let mut state = start.clone();
    let mut proving = vec![];
    for (n, (public, after)) in steps.iter().enumerate() {
        let given: Vec<u64> = state.iter().chain(public).copied().collect();
        let witness = step.witness(&given).unwrap();
        let t = Instant::now();
        let receipt = cycle
            .advance(count(n as u64), receipts.last().unwrap(), &witness, [81 + n as u8; 32])
            .unwrap();
        proving.push(t.elapsed());
        eprintln!("transfer_checked {} of {} in {:?}: {} bytes", n + 1, public[0], proving[n], receipt.len());
        digest = cycle.program().digest(digest, public, after).unwrap();
        state = after.clone();
        expected.push((state.clone(), digest));
        receipts.push(receipt);
    }
    let last = steps.len();

    // Decimals other than the mint's are outside the relation.
    let mut other: Vec<u64> = state.iter().chain(&steps[0].0).copied().collect();
    other[DECIMALS] = 9;
    let outside = step.witness(&other).unwrap();
    assert!(matches!(
        cycle.advance(count(last as u64), &receipts[last], &outside, [0; 32]),
        Err(StepError::BadStatement("unsatisfied step program"))
    ));
    drop(cycle);

    let receiver = Cycle::register(StepProgram::from_lean_wprg(WPRG).unwrap().program().clone(), start.clone())
        .unwrap();
    let t = Instant::now();
    for n in (0..receipts.len()).rev() {
        let accepted = receiver.verify(count(n as u64), &receipts[n]).unwrap();
        assert_eq!((&accepted.state, accepted.digest), (&expected[n].0, expected[n].1));
        if n > 0 {
            assert_eq!(accepted.public, steps[n - 1].0);
        }
    }
    let verified = t.elapsed() / receipts.len() as u32;
    assert!(receiver.verify(count(last as u64 - 1), &receipts[last]).is_err());
    let mut changed = receipts[last].clone();
    changed[8 * 14] ^= 1;
    assert!(receiver.verify(count(last as u64), &changed).is_err());
    eprintln!(
        "per step {:?} to {:?}; mean verification {verified:?}; receipts {:?}; total {:?}",
        proving.iter().min().unwrap(),
        proving.iter().max().unwrap(),
        receipts.iter().map(Vec::len).collect::<Vec<_>>(),
        started.elapsed()
    );
}
