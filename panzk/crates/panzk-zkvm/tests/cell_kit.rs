//! Classes of the Lean class kit as cells (`lean/PanZk/Bushel/ClassCell.lean`):
//! the voice (`Voice.lean`: one statement per sequence number) and the
//! capability (`Cap.lean`: mint, derive, exercise, revoke, drop).
//!
//! The classes are the bytes `panzk-class-emit` writes (`scripts/emit-all`,
//! job `panzk/class-steps`): `artifacts/<name>_step.wprog` and `.ports`.
//! Each registers once, at the vacant start, for every cell of the class
//! ([`Class::kit`]).
//!
//! ```sh
//! DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p panzk-zkvm --test cell_kit -- --nocapture
//! ```
use panzk_zkvm::bushel_host::{AuthCtx, AuthGrant, Target};
use panzk_zkvm::cell::{Cell, Class, Turn};

/// Words of a call's verified context and sequence number, before its
/// operands (`tag caller actor floor ceil era seq co`).
const CONTEXT: usize = 8;
/// Header words of a turn: the digest of the signed call.
const HEADER: usize = 7;

fn class(name: &str) -> Class {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts");
    let read = |ext: &str| {
        let path = format!("{dir}/{name}_step.{ext}");
        std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e} (run scripts/emit-all panzk/class-steps)"))
    };
    Class::kit(&read("wprog"), &read("ports")).unwrap()
}

/// The context of `who` acting for itself on `target` at era 3.
fn own(who: u64, target: Target) -> AuthCtx {
    AuthCtx::of_grant(AuthGrant::own(who), target, 3).unwrap()
}

/// The refusal code a turn of a class with `operands` operand words
/// published: the first result word (`0` when the call was accepted).
fn why(turn: &Turn, operands: usize) -> u64 {
    turn.public[CONTEXT + operands + HEADER]
}

const NAME: [u64; 7] = [11, 12, 13, 14, 15, 16, 17];

#[test]
fn a_voice_cell_is_opened_speaks_in_order_and_is_proved() {
    const HOME: u64 = 700;
    const OTHER: u64 = 701;
    const CELL: Target = Target::index(21, 1);
    // Seven operand words; state: next sequence number, the principal that
    // speaks, the cell's name.
    let voice = class("voice");
    let mut cell = Cell::open(&voice, CELL, [3; 32]).unwrap();
    assert_eq!(cell.tip().state, vec![0; 9]);
    let home = own(HOME, CELL);
    let signed = [5u8; 50];

    // A statement before the cell is open is refused (`vacant`, 15).
    let early = cell.turn(&voice, &home, 1, 0, 0, &[1; 7], &signed).unwrap();
    assert_eq!((why(&early, 7), early.after.clone()), (15, vec![0; 9]));

    // `open` names the cell and gives it to its caller.
    let opened = cell.turn(&voice, &home, 0, 0, 0, &NAME, &signed).unwrap();
    assert_eq!(why(&opened, 7), 0);
    assert_eq!(opened.after, [&[1, HOME][..], &NAME[..]].concat());

    // Two statements, at sequence numbers 1 and 2.
    let first = cell.turn(&voice, &home, 1, 1, 0, &[41; 7], &signed).unwrap();
    assert_eq!((why(&first, 7), first.after[0]), (0, 2));
    let second = cell.turn(&voice, &home, 1, 2, 0, &[42; 7], &signed).unwrap();
    assert_eq!((why(&second, 7), second.after[0]), (0, 3));

    // A second statement at sequence number 1 is refused (`staleSeq`, 7), and
    // so is a statement by another principal (`unauthorizedCaller`, 1). Both
    // leave the state as it was and are recorded.
    let again = cell.turn(&voice, &home, 1, 1, 0, &[43; 7], &signed).unwrap();
    assert_eq!((why(&again, 7), again.after.clone()), (7, second.after.clone()));
    let other = cell.turn(&voice, &own(OTHER, CELL), 1, 3, 0, &[44; 7], &signed).unwrap();
    assert_eq!((why(&other, 7), other.after.clone()), (1, second.after.clone()));

    // The retained calls reach the live statement from the vacant start.
    let tip = cell.tip().clone();
    assert_eq!((tip.blocks, cell.pending().len()), (6, 6));
    let calls: Vec<Vec<u64>> = cell.pending().to_vec();
    let (replayed, turns) = voice.replay(&calls).unwrap();
    assert_eq!(replayed, tip);
    assert_eq!(turns, [early, opened, first, second, again, other]);

    // Every call taken is proved, and a receiver that registered the class
    // on its own decides the receipt at that statement and at no other.
    cell.attest(&voice, [4; 32]).unwrap();
    assert!(cell.pending().is_empty());
    let receiver = class("voice");
    assert_eq!(receiver.key_digests(), voice.key_digests());
    let (proved, receipt) = cell.proved();
    assert_eq!(proved, &tip);
    receiver.verify(&tip, receipt).unwrap();
    assert!(receiver.verify(&receiver.genesis(), receipt).is_err());
}

#[test]
fn a_capability_is_minted_derived_and_exercised_only_when_vouched() {
    const ROOT: u64 = 800;
    const AGENT: u64 = 801;
    const PARENT: Target = Target::index(22, 1);
    const CHILD: Target = Target::index(22, 2);
    const PARENT_NAME: [u64; 7] = [1, 2, 3, 4, 5, 6, 7];
    const CHILD_NAME: [u64; 7] = [8, 9, 10, 11, 12, 13, 14];
    // Thirty operand words; four result words: the refusal code, the root,
    // and the first unit and the end of the slice.
    let cap = class("cap");
    let signed = [6u8; 50];
    let operands = |f: &dyn Fn(&mut [u64; 30])| {
        let mut p = [0u64; 30];
        f(&mut p);
        p
    };

    // The root mints the capability it holds on itself.
    let mut parent = Cell::open(&cap, PARENT, [7; 32]).unwrap();
    let root = own(ROOT, PARENT);
    let mint = operands(&|p| p[14..21].copy_from_slice(&PARENT_NAME));
    let minted = parent.turn(&cap, &root, 0, 0, 0, &mint, &signed).unwrap();
    assert_eq!(why(&minted, 30), 0);
    // seq, dropped, root, holder, mask, offset, cap, expiry.
    assert_eq!(minted.after[..8], [1, 0, ROOT, ROOT, u64::MAX, 0, u64::MAX, u64::MAX]);

    // The root uses it: operations `0b100` on an object of class 9, charging 5.
    let use_ = operands(&|p| {
        p[0] = 0b100;
        p[1] = 5;
        p[2] = 9;
        p[3..10].copy_from_slice(&[9; 7]);
    });
    let used = parent.turn(&cap, &root, 2, 1, 0, &use_, &signed).unwrap();
    let results = &used.public[CONTEXT + 30 + HEADER..];
    assert_eq!(results, [0, ROOT, 0, u64::MAX]);
    assert_eq!(used.after[17], 5, "the meter");

    // Another principal's exercise is refused (`unauthorizedCaller`, 1).
    let stranger = parent.turn(&cap, &own(AGENT, PARENT), 2, 2, 0, &use_, &signed).unwrap();
    assert_eq!(why(&stranger, 30), 1);

    // The root derives a narrower capability for the agent: one operation,
    // one class, units [100, 150), until era 40.
    let mut child = Cell::open(&cap, CHILD, [8; 32]).unwrap();
    let derive = operands(&|p| {
        p[0] = AGENT;
        p[1] = 0b100;
        p[2] = 100;
        p[3] = 50;
        p[4] = 40;
        p[5] = 1;
        p[6] = 9;
        p[14..21].copy_from_slice(&CHILD_NAME);
        p[21] = ROOT;
        p[22] = 0;
        p[23..30].copy_from_slice(&PARENT_NAME);
    });
    let derived = child.turn(&cap, &own(ROOT, CHILD), 1, 0, 0, &derive, &signed).unwrap();
    assert_eq!(why(&derived, 30), 0);
    assert_eq!(derived.after[..10], [1, 0, ROOT, AGENT, 0b100, 100, 50, 40, 1, 9]);
    // spent, epoch, vouched, deriver, parent epoch.
    assert_eq!(derived.after[17..22], [0, 0, 0, ROOT, 0]);

    // No Join has vouched for the child, so the agent's exercise is refused
    // (`notVouched`, 31) and the state stays as it was.
    let agent = own(AGENT, CHILD);
    let unvouched = child.turn(&cap, &agent, 2, 1, 0, &use_, &signed).unwrap();
    assert_eq!((why(&unvouched, 30), unvouched.after.clone()), (31, derived.after.clone()));

    // The root revokes: the parent is at its next epoch, which the child's
    // stated epoch no longer matches.
    let revoked = parent.turn(&cap, &root, 3, 2, 0, &[], &signed).unwrap();
    assert_eq!((why(&revoked, 30), revoked.after[18]), (0, 1));

    // The root drops the parent, and nothing is accepted on it afterwards
    // (`dropped`, 25).
    let dropped = parent.turn(&cap, &root, 4, 3, 0, &[], &signed).unwrap();
    assert_eq!((why(&dropped, 30), dropped.after[1]), (0, 1));
    let after = parent.turn(&cap, &root, 2, 4, 0, &use_, &signed).unwrap();
    assert_eq!(why(&after, 30), 25);
}
