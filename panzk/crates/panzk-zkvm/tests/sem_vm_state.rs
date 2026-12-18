//! The Bushel tab escrow step as a SemVM state book: a turn is a proven transition between two
//! committed escrow states, and turns whose roots meet compose.
//!
//! Run with
//! `DSIG_THREADS=3 cargo test --locked --profile test -p panzk-zkvm --test sem_vm_state -- --test-threads=1 --nocapture`.
//!
//! The book is `SemVmProgram::embedded_tab_turn` (Lean `PanZk.Zkvm.SemVmTabTurn`). Its statement
//! binds `pre_root` (the hash of the escrow's eight cells before the call), the seven argument
//! words of a verified call context (`Bushel.tabArgs`: tag, operand, caller, actor, the caller's
//! allowance slice, the verified era), `settled_root` (the hash of the cells after) and the
//! outputs `why, dAsset, dDelta`. Lean `SemVmTabTurnSound.tab_turn_sound` says what an accepted
//! proof means. Each expected successor and output here is computed by the pinned Lean total tab
//! step circuit the Bushel host runs (`TabStepCircuit`, `tab_step.wprog`), not by this file.
//!
//! What the statement does not bind: that the call context was verified (the caller's grant and
//! its era are checked by whoever admits the call, as for the host), and which escrow among many
//! this is (the state is one escrow; a map of escrows is a book that opens a path to its root).

use dsig_binfield::BinZkProfile;
use panzk_zkvm::bushel_host::{TAB_NARGS, TAB_STEP_NCELLS, TabStepCircuit};
use panzk_zkvm::sem_vm::{
    HashSpongeKind, SemExecution, SemHidingPolicy, SemOutcome, SemProveOptions, SemVmProgram, SemVmStatement, SemVmZkProof, StateAbi,
};
use std::time::Instant;

type Root = [u64; 4];
const HASH: HashSpongeKind = HashSpongeKind::TurboShake12;
const PROFILE: BinZkProfile = BinZkProfile::Standard128;
const FUEL: u64 = 1;

const PAYER: u64 = 0x5041_5945_5200_0001;
const PAYEE: u64 = 0x5041_5945_4500_0002;

/// `asset budget grace expiry settled closed payer payee` (Lean `tabCells`).
type Cells = [u64; 8];
const OPENED: Cells = [7, 1_000, 5, 100, 0, 0, PAYER, PAYEE];

fn root(cells: Cells) -> Root {
    HASH.hash64(cells)
}

/// `tag x caller actor floor ceil era` (Lean `tabArgs`).
type Call = [u64; TAB_NARGS];

/// The payee settles up to the cumulative `tick` under an allowance slice `floor .. ceil`.
fn settle(tick: u64, floor: u64, ceil: u64) -> Call {
    [0, tick, PAYEE, PAYER, floor, ceil, 50]
}

/// What the pinned Lean total tab step circuit says of `call` on `cells`: the cells after and
/// `[why, dAsset, dDelta]`.
fn lean_step(cells: Cells, call: Call) -> (Cells, [u64; 3]) {
    let mut image = [0u64; TAB_STEP_NCELLS];
    image[..8].copy_from_slice(&cells);
    let out = TabStepCircuit::pinned().run(&call, &image).expect("the total tab step accepts every call");
    (core::array::from_fn(|i| out[i]), [out[10], out[8], out[9]])
}

fn run(book: &SemVmProgram, advice: Cells, pre: Root, call: Call) -> SemExecution {
    book.execute_with_args(0, call[0], call[1], &call[2..], FUEL, pre, advice.to_vec()).expect("the turn runs")
}

fn prove(book: &SemVmProgram, exec: &SemExecution, seed: u8) -> SemVmZkProof {
    let options = SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain), [seed; 32]);
    book.prove(exec, &options).expect("the turn proves")
}

fn accepts(book: &SemVmProgram, stmt: &SemVmStatement, proof: &SemVmZkProof) -> bool {
    book.verify(stmt, proof, &SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain)).is_ok()
}

#[test]
fn the_tab_turn_book_declares_its_interface_and_has_the_lean_digest() {
    let book = SemVmProgram::embedded_tab_turn().unwrap();
    assert_eq!(book.state_abi(), Some(StateAbi { nargs: 5, nouts: 3 }));
    let hex: String = book.book_digest().iter().map(|b| format!("{b:02x}")).collect();
    let lines = include_str!("../artifacts/sem_vm/state_book_digests.txt");
    assert!(lines.lines().any(|l| l == format!("tab_turn.semstate {hex}")));
    // A statement of another width is refused before any proof is read.
    let exec = run(&book, OPENED, root(OPENED), settle(300, 0, 1_000));
    let mut narrow = exec.statement.clone();
    narrow.args.pop();
    assert!(book.execute_with_args(0, 0, 300, &[PAYEE, PAYER], FUEL, root(OPENED), OPENED.to_vec()).is_err());
    let proof = prove(&book, &exec, 1);
    assert!(!accepts(&book, &narrow, &proof));
}

#[test]
fn a_settlement_is_a_proven_transition_between_two_committed_escrows() {
    let book = SemVmProgram::embedded_tab_turn().unwrap();
    let call = settle(300, 0, 1_000);
    let (after, outs) = lean_step(OPENED, call);
    assert_eq!((after[4], outs), (300, [0, 7, 0u64.wrapping_sub(300)]), "the Lean step settles 300 and pays the payee");

    let exec = run(&book, OPENED, root(OPENED), call);
    let stmt = &exec.statement;
    assert_eq!(stmt.outcome, SemOutcome::Ok);
    assert_eq!(stmt.pre_root, root(OPENED));
    assert_eq!(stmt.settled_root, root(after), "the post-state root commits the Lean step's successor");
    assert_eq!(stmt.outs, outs);
    assert_eq!((stmt.arg0, stmt.arg1, stmt.args.as_slice()), (call[0], call[1], &call[2..]));

    let started = Instant::now();
    let proof = prove(&book, &exec, 2);
    let proving = started.elapsed();
    let bytes = proof.to_bytes();
    let started = Instant::now();
    let decoded = SemVmZkProof::from_bytes(&bytes).expect("canonical proof bytes");
    assert!(accepts(&book, stmt, &decoded));
    let verifying = started.elapsed();
    println!(
        "tab turn (settle): proof {} B, prove {:.2} ms, decode+verify {:.2} ms, activations {:?}, arena words {}, hashes {}",
        bytes.len(),
        proving.as_secs_f64() * 1e3,
        verifying.as_secs_f64() * 1e3,
        exec.activation_counts,
        exec.arena_words.len(),
        exec.hash_ops.len(),
    );

    // The proof is of this statement and no other: each public word is bound.
    let mut other = stmt.clone();
    other.pre_root[0] ^= 1;
    assert!(!accepts(&book, &other, &proof), "another pre-state root");
    let mut other = stmt.clone();
    other.settled_root[3] ^= 1;
    assert!(!accepts(&book, &other, &proof), "another post-state root");
    let mut other = stmt.clone();
    other.args[3] = 299; // ceil
    assert!(!accepts(&book, &other, &proof), "another allowance ceiling");
    let mut other = stmt.clone();
    other.outs[2] = 0u64.wrapping_sub(301);
    assert!(!accepts(&book, &other, &proof), "another delta");
    let mut other = stmt.clone();
    other.outs[0] = 2;
    assert!(!accepts(&book, &other, &proof), "another reason");
}

#[test]
fn cells_that_do_not_open_the_pre_state_root_settle_nothing() {
    let book = SemVmProgram::embedded_tab_turn().unwrap();
    let call = settle(300, 0, 1_000);
    // The prover's advice claims a larger budget than the committed escrow has.
    let mut inflated = OPENED;
    inflated[1] = 1_000_000;
    let exec = run(&book, inflated, root(OPENED), call);
    let stmt = &exec.statement;
    assert_eq!(stmt.outcome, SemOutcome::Trap);
    assert_eq!(stmt.settled_root, root(OPENED), "the escrow stays where it was");
    assert_eq!(stmt.outs, [0, 0, 0]);
    let proof = prove(&book, &exec, 3);
    assert!(accepts(&book, stmt, &proof));
    // The same run cannot be presented as the settlement it would have been on those cells.
    let (after, outs) = lean_step(inflated, call);
    let mut claimed = stmt.clone();
    claimed.outcome = SemOutcome::Ok;
    claimed.settled_root = root(after);
    claimed.outs = outs.to_vec();
    assert!(!accepts(&book, &claimed, &proof));
    // An unknown operation tag traps as well.
    let unknown = run(&book, OPENED, root(OPENED), [9, 0, PAYEE, PAYER, 0, 1_000, 50]);
    assert_eq!((unknown.statement.outcome, unknown.statement.settled_root), (SemOutcome::Trap, root(OPENED)));
}

#[test]
fn turns_whose_roots_meet_compose_and_a_refused_call_leaves_the_escrow() {
    let book = SemVmProgram::embedded_tab_turn().unwrap();
    // Settle 300; a call past the allowance slice is refused; settle to 450; the payer expires
    // the escrow after the grace window; a settlement on the closed escrow is refused.
    let calls: [Call; 5] = [
        settle(300, 0, 400),
        settle(450, 0, 400),
        settle(450, 300, 1_000),
        [2, 0, PAYER, PAYER, 0, 0, 105],
        settle(500, 0, 1_000),
    ];
    let mut cells = OPENED;
    let mut chain: Vec<(SemVmStatement, SemVmZkProof)> = Vec::new();
    let mut whys = Vec::new();
    let (mut bytes, mut proving) = (0usize, 0f64);
    for (k, call) in calls.into_iter().enumerate() {
        let (after, outs) = lean_step(cells, call);
        let exec = run(&book, cells, root(cells), call);
        assert_eq!(exec.statement.outcome, SemOutcome::Ok, "a refused call is a completed turn");
        assert_eq!(exec.statement.settled_root, root(after));
        assert_eq!(exec.statement.outs, outs);
        if outs[0] != 0 {
            assert_eq!(after, cells, "a refused call leaves the cells");
            assert_eq!(exec.statement.settled_root, exec.statement.pre_root);
        }
        let started = Instant::now();
        let proof = prove(&book, &exec, 10 + k as u8);
        proving += started.elapsed().as_secs_f64() * 1e3;
        bytes += proof.to_bytes().len();
        whys.push(outs[0]);
        chain.push((exec.statement, proof));
        cells = after;
    }
    // accepted, budgetExceeded (2), accepted, accepted, alreadyClosed (4)
    assert_eq!(whys, [0, 2, 0, 0, 4]);
    assert_eq!((cells[4], cells[5]), (450, 1), "450 settled, then closed");

    // A receiver holding only the first root and the proofs: every proof verifies, and each
    // pre-state root is the root the turn before settled.
    let started = Instant::now();
    let mut at = root(OPENED);
    for (stmt, proof) in &chain {
        assert_eq!(stmt.pre_root, at);
        assert!(accepts(&book, stmt, proof));
        at = stmt.settled_root;
    }
    let verifying = started.elapsed().as_secs_f64() * 1e3;
    assert_eq!(at, root(cells));
    println!("tab turns: {} turns, {bytes} proof B, prove {proving:.2} ms, verify {verifying:.2} ms", chain.len());

    // A turn does not verify out of place: its proof is bound to the root it started from.
    let (stmt, proof) = &chain[2];
    let mut moved = stmt.clone();
    moved.pre_root = root(OPENED);
    assert!(!accepts(&book, &moved, proof));
}

/// The batch book's context words after `n, caller`: `actor0 actor1 actor2 floor ceil era` (Lean
/// `SemVmTabBatchSound.tabCtxWords` without its first word).
type Ctx = [u64; 6];

/// A batch's arena: the escrow's eight cells (cells `0..3`), then one cell `(tag, x)` per call.
fn batch_arena(cells: Cells, ops: &[(u64, u64)]) -> Vec<u64> {
    cells.iter().copied().chain(ops.iter().flat_map(|&(t, x)| [t, x])).collect()
}

/// What the pinned Lean step says of the batch: the cells after the last call and the totals
/// `[accepted, asset, delta]` (Lean `SemVmTabBatch.aggW`).
fn lean_batch(cells: Cells, caller: u64, ctx: Ctx, ops: &[(u64, u64)]) -> (Cells, [u64; 3]) {
    let mut at = cells;
    let mut tot = [0u64; 3];
    for &(tag, x) in ops {
        let actor = match tag {
            0 => ctx[0],
            1 => ctx[1],
            _ => ctx[2],
        };
        let (after, [why, d_asset, d_delta]) = lean_step(at, [tag, x, caller, actor, ctx[3], ctx[4], ctx[5]]);
        tot[0] += u64::from(why == 0);
        tot[1] |= d_asset;
        tot[2] = tot[2].wrapping_add(d_delta);
        at = after;
    }
    (at, tot)
}

fn run_batch(book: &SemVmProgram, cells: Cells, pre: Root, caller: u64, ctx: Ctx, ops: &[(u64, u64)]) -> SemExecution {
    let n = ops.len() as u64;
    book.execute_with_args(0, n, caller, &ctx, n + 1, pre, batch_arena(cells, ops)).expect("the batch runs")
}

#[test]
fn the_tab_batch_book_declares_its_interface_and_has_the_lean_digest() {
    let book = SemVmProgram::embedded_tab_batch().unwrap();
    assert_eq!(book.state_abi(), Some(StateAbi { nargs: 6, nouts: 3 }));
    let hex: String = book.book_digest().iter().map(|b| format!("{b:02x}")).collect();
    let lines = include_str!("../artifacts/sem_vm/state_book_digests.txt");
    assert!(lines.lines().any(|l| l == format!("tab_batch.semstate {hex}")));
}

#[test]
fn a_batch_of_calls_is_one_transition_of_the_lean_step() {
    let book = SemVmProgram::embedded_tab_batch().unwrap();
    // The payee settles on the payer's grant: 100, a stale 50, 300, past the budget, then the payer
    // rolls the expiry and the payee settles to 450.
    let ctx: Ctx = [PAYER, PAYER, PAYER, 0, 1_000, 50];
    let ops = [(0, 100), (0, 50), (0, 300), (0, 2_000), (1, 200), (0, 450)];
    let (after, totals) = lean_batch(OPENED, PAYEE, ctx, &ops);
    assert_eq!((after[3], after[4]), (200, 450));
    assert_eq!(totals, [4, 7, 0u64.wrapping_sub(450)], "four accepted calls drew 450 of asset 7");

    let exec = run_batch(&book, OPENED, root(OPENED), PAYEE, ctx, &ops);
    let stmt = &exec.statement;
    assert_eq!(stmt.outcome, SemOutcome::Ok);
    assert_eq!(stmt.settled_root, root(after), "the post-state root commits the Lean fold's last cells");
    assert_eq!(stmt.outs, totals);

    let proof = prove(&book, &exec, 20);
    let bytes = proof.to_bytes();
    let decoded = SemVmZkProof::from_bytes(&bytes).expect("canonical proof bytes");
    assert!(accepts(&book, stmt, &decoded));
    println!("tab batch of {}: proof {} B, activations {:?}", ops.len(), bytes.len(), exec.activation_counts);

    // Each public word is bound: the count, the context and every total.
    let mut other = stmt.clone();
    other.arg0 = 5;
    assert!(!accepts(&book, &other, &proof), "another count");
    let mut other = stmt.clone();
    other.args[4] = 449; // ceil
    assert!(!accepts(&book, &other, &proof), "another allowance ceiling");
    let mut other = stmt.clone();
    other.outs[0] = 5;
    assert!(!accepts(&book, &other, &proof), "another number of accepted calls");
    let mut other = stmt.clone();
    other.settled_root[0] ^= 1;
    assert!(!accepts(&book, &other, &proof), "another post-state root");
}

#[test]
fn a_batch_ends_where_its_single_turns_end() {
    // The single-call book and the batch book agree: proving the calls one by one settles the root
    // the batch settles, and the batch's totals are the sums of the turns' outputs.
    let single = SemVmProgram::embedded_tab_turn().unwrap();
    let batch = SemVmProgram::embedded_tab_batch().unwrap();
    let ctx: Ctx = [PAYER, PAYER, PAYER, 0, 1_000, 50];
    let ops = [(0, 300), (0, 450), (1, 120), (0, 1_200)];
    let mut cells = OPENED;
    let mut tot = [0u64; 3];
    for &(tag, x) in &ops {
        let call = [tag, x, PAYEE, PAYER, ctx[3], ctx[4], ctx[5]];
        let exec = run(&single, cells, root(cells), call);
        let (after, outs) = lean_step(cells, call);
        assert_eq!(exec.statement.settled_root, root(after));
        tot[0] += u64::from(outs[0] == 0);
        tot[1] |= outs[1];
        tot[2] = tot[2].wrapping_add(outs[2]);
        cells = after;
    }
    let exec = run_batch(&batch, OPENED, root(OPENED), PAYEE, ctx, &ops);
    assert_eq!(exec.statement.settled_root, root(cells));
    assert_eq!(exec.statement.outs, tot);
}

#[test]
fn a_batch_on_cells_that_do_not_open_its_root_or_with_an_unknown_tag_settles_nothing() {
    let book = SemVmProgram::embedded_tab_batch().unwrap();
    let ctx: Ctx = [PAYER, PAYER, PAYER, 0, 1_000, 50];
    let mut inflated = OPENED;
    inflated[1] = 1_000_000;
    let exec = run_batch(&book, inflated, root(OPENED), PAYEE, ctx, &[(0, 300), (0, 5_000)]);
    assert_eq!((exec.statement.outcome, exec.statement.settled_root), (SemOutcome::Trap, root(OPENED)));
    let proof = prove(&book, &exec, 21);
    assert!(accepts(&book, &exec.statement, &proof));
    // An unknown tag in the third call traps the whole batch.
    let exec = run_batch(&book, OPENED, root(OPENED), PAYEE, ctx, &[(0, 300), (1, 200), (7, 0)]);
    assert_eq!((exec.statement.outcome, exec.statement.settled_root), (SemOutcome::Trap, root(OPENED)));
    // A batch of no calls is refused.
    let exec = run_batch(&book, OPENED, root(OPENED), PAYEE, ctx, &[]);
    assert_eq!(exec.statement.outcome, SemOutcome::Trap);
}
