//! Classes of the Lean class kit as cells (`lean/PanZk/Bushel/ClassCell.lean`):
//! the voice (`Voice.lean`: one statement per sequence number), the
//! capability (`Cap.lean`: mint, derive, exercise, revoke, drop) and the
//! escrow (`Escrow.lean`), whose PayWord chain id is its hash port's image.
//!
//! The classes are the bytes `panzk-class-emit` writes (`scripts/emit-all`,
//! job `panzk/class-steps`): `artifacts/<name>_step.wprog` and `.ports`.
//! Each registers once, at the vacant start, for every cell of the class
//! ([`Class::kit`]).
//!
//! ```sh
//! DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p panzk-zkvm --test cell_kit -- --nocapture
//! ```
use panzk_zkvm::bushel_host::{AuthCtx, AuthGrant, TAB_CHAIN_DOMAIN, Target, bushel_tab_chain_id};
use panzk_zkvm::cell::{Cell, CellError, Class, Turn};

/// Words of a call's verified context and sequence number, before its
/// operands (`tag caller actor floor ceil era seq co`).
const CONTEXT: usize = 8;
/// Header words of a turn: the digest of the signed call.
const HEADER: usize = 7;

/// The emitted circuit and ports of class `name`'s step.
fn emitted(name: &str) -> (Vec<u8>, Vec<u8>) {
    artifact(&format!("{name}_step"))
}

/// The emitted circuit and ports `<stem>.wprog` and `<stem>.ports`.
fn artifact(stem: &str) -> (Vec<u8>, Vec<u8>) {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts");
    let read = |ext: &str| {
        let path = format!("{dir}/{stem}.{ext}");
        std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e} (run scripts/emit-all panzk/class-steps)"))
    };
    (read("wprog"), read("ports"))
}

fn class(name: &str) -> Class {
    let (wprog, ports) = emitted(name);
    Class::kit(&wprog, &ports).unwrap()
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

/// The host and its load averages, printed beside every measurement.
fn machine() -> String {
    let read = |path: &str| std::fs::read_to_string(path).map(|s| s.trim().to_string());
    let host = read("/proc/sys/kernel/hostname").unwrap_or_else(|_| "host".into());
    let load = read("/proc/loadavg")
        .map(|l| l.split_whitespace().take(3).collect::<Vec<_>>().join(" "))
        .unwrap_or_else(|_| "unread".into());
    format!("{host}, load {load}, {} threads", std::thread::available_parallelism().map_or(0, |n| n.get()))
}

/// Register class `name`, open a cell of it and make the calls `call(0)`
/// to `call(8)` (tag, sequence number, operands), proving each one as it is
/// taken and deciding the receipt after it. Prints what each part costs.
fn turn_costs(name: &str, target: Target, who: u64, operands: usize, call: &dyn Fn(u64) -> (u32, u64, Vec<u64>)) {
    use std::time::Instant;
    let (wprog, ports) = emitted(name);
    let t = Instant::now();
    let class = Class::kit(&wprog, &ports).unwrap();
    let register = t.elapsed();
    let c = class.capacity();
    let ((vars, public, query, calls, regions), free) = class.dimensions();
    println!(
        "{name} [{}]: Class::kit {register:.2?}; program {} words, {} rows, {} terms, {} state and {} published words, \
         {} digest blocks, {} segment vars; Step key {vars} table vars, {public} public words, {query} query fields, \
         {calls} transcript calls, {regions} regions, {free} free table bits",
        machine(),
        c.words,
        c.rows,
        c.terms,
        c.state_words,
        c.public_words,
        c.digest_blocks,
        c.segment_vars,
    );
    let t = Instant::now();
    let mut cell = Cell::open(&class, target, [9; 32]).unwrap();
    let leaf = t.elapsed();
    println!("{name} [{}]: leaf {leaf:.2?}, receipt {} bytes", machine(), cell.proved().1.len());
    let ctx = own(who, target);
    let signed = [7u8; 50];
    let mut proving = std::time::Duration::ZERO;
    for i in 0..9u64 {
        let (tag, seq, ops) = call(i);
        let t = Instant::now();
        let turn = cell.turn(&class, &ctx, tag, seq, 0, &ops, &signed).unwrap();
        let take = t.elapsed();
        assert_eq!(why(&turn, operands), 0, "{name}: call {i} is accepted");
        let t = Instant::now();
        cell.attest(&class, [i as u8 + 10; 32]).unwrap();
        let prove = t.elapsed();
        proving += prove;
        let (tip, receipt) = cell.proved();
        let t = Instant::now();
        class.verify(tip, receipt).unwrap();
        let verify = t.elapsed();
        println!(
            "{name} [{}]: turn {}: taken {take:.2?}, proved {prove:.2?}, verified {verify:.2?}, receipt {} bytes",
            machine(),
            tip.blocks,
            receipt.len(),
        );
    }
    println!("{name} [{}]: nine turns proved in {proving:.2?}", machine());
}

#[test]
fn a_voice_turn_costs() {
    const HOME: u64 = 700;
    turn_costs("voice", Target::index(23, 1), HOME, 7, &|i| match i {
        0 => (0, 0, NAME.to_vec()),
        _ => (1, i, vec![40 + i; 7]),
    });
}

#[test]
fn a_capability_turn_costs() {
    const ROOT: u64 = 800;
    turn_costs("cap", Target::index(24, 1), ROOT, 30, &|i| {
        let mut p = vec![0u64; 30];
        if i == 0 {
            p[14..21].copy_from_slice(&NAME);
            (0, 0, p)
        } else {
            p[0] = 0b100;
            p[1] = 5;
            p[2] = 9;
            p[3..10].copy_from_slice(&[9; 7]);
            (2, i, p)
        }
    });
}

/// The escrow class (`Escrow.lean`, "One escrow from opening to expiry"):
/// the payer opens a cell with a budget of 1000 and the payee settles 300
/// under the payer's grant of units `[0, 500)`. Prints what registering,
/// proving and verifying each turn cost.
#[test]
fn an_escrow_turn_costs() {
    use panzk_zkvm::bushel_host::GrantScope;
    use std::time::Instant;
    const PAYER: u64 = 7;
    const PAYEE: u64 = 8;
    const CELL: Target = Target::index(26, 1);
    let (wprog, ports) = emitted("escrow");
    let t = Instant::now();
    let escrow = Class::kit(&wprog, &ports).unwrap();
    let register = t.elapsed();
    let c = escrow.capacity();
    let ((vars, public, ..), _) = escrow.dimensions();
    println!(
        "escrow [{}]: Class::kit {register:.2?}; program {} words, {} rows, {} terms, {} state and {} published words, \
         {} digest blocks, {} segment vars; Step key {vars} table vars, {public} public words",
        machine(),
        c.words,
        c.rows,
        c.terms,
        c.state_words,
        c.public_words,
        c.digest_blocks,
        c.segment_vars,
    );
    let mut cell = Cell::open(&escrow, CELL, [9; 32]).unwrap();
    let signed = [7u8; 50];
    // open: asset, budget, grace, expiry, payer, payee, then the words of
    // `openedCalls` that name the domain and the cell's own object.
    let open = vec![5, 1000, 10, 100, PAYER, PAYEE, 9, 1, 2, 3, 4, 5, 6, 7, 40, 41, 42, 43, 44, 45, 46, 47];
    let payee = AuthCtx::of_grant(
        AuthGrant {
            root: PAYER,
            holder: PAYEE,
            scope: GrantScope::Any,
            ops_mask: 1,
            offset: 0,
            cap: 500,
            expiry_era: 50,
            caveats: Vec::new(),
        },
        CELL,
        3,
    )
    .unwrap();
    let calls: [(AuthCtx, u32, u64, Vec<u64>); 2] = [(own(PAYER, CELL), 3, 0, open), (payee, 0, 1, vec![300])];
    for (i, (ctx, tag, seq, ops)) in calls.into_iter().enumerate() {
        let turn = cell.turn(&escrow, &ctx, tag, seq, 0, &ops, &signed).unwrap();
        // The escrow's results are the asset and amount moved, the refusal
        // code and the count (`Escrow.Result.results`).
        assert_eq!(escrow_why(&turn), 0, "escrow call {i} is accepted");
        let t = Instant::now();
        cell.attest(&escrow, [i as u8 + 20; 32]).unwrap();
        let prove = t.elapsed();
        let (tip, receipt) = cell.proved();
        let t = Instant::now();
        escrow.verify(tip, receipt).unwrap();
        println!(
            "escrow [{}]: turn {} (tag {tag}): proved {prove:.2?}, verified {:.2?}, receipt {} bytes",
            machine(),
            tip.blocks,
            t.elapsed(),
            receipt.len(),
        );
    }
}

/// Operand words of an escrow call: twenty-two, then the four digest words of
/// its hash port (`Escrow.Call.digest`), which [`Cell::turn`] computes.
const ESCROW_OPERANDS: usize = 26;

/// The refusal code of an escrow turn: its third result word, after the
/// asset and amount moved (`Escrow.Result.results`).
fn escrow_why(turn: &Turn) -> u64 {
    turn.public[CONTEXT + ESCROW_OPERANDS + HEADER + 2]
}

/// The four little-endian words of 32 bytes.
fn words32(bytes: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|k| u64::from_le_bytes(bytes[8 * k..8 * k + 8].try_into().unwrap()))
}

/// The escrow's PayWord chain id is its class's: an escrow named after its
/// Authmesh object is opened; a pin stating the chain id of another cell is
/// refused (`anchorMismatch`, 21) and leaves the state as it was; a pin
/// stating `bushel_tab_chain_id` of the cell is accepted, the digest words
/// the turn publishes are that chain id (`Escrow.Pinned`), and the cell is
/// pinned to it (`EscrowCell.accepted_pin`). The three turns are proved
/// under the registration with the hash port and the receipt is decided.
#[test]
fn an_escrow_pins_the_chain_id_its_class_computes() {
    const PAYER: u64 = 7;
    const PAYEE: u64 = 8;
    const BUSHEL: u64 = 27;
    const CELL: Target = Target::index(BUSHEL, 1);
    let escrow = class("escrow");
    let mut cell = Cell::open(&escrow, CELL, [9; 32]).unwrap();
    let payer = own(PAYER, CELL);
    let signed = [7u8; 50];

    // open: asset, budget, grace, expiry, payer, payee, controller, domain,
    // then the cell's own object: its bushel word and its name.
    let mut open = vec![5, 1000, 10, 100, PAYER, PAYEE, 9, 1, 2, 3, 4, 5, 6, 7, BUSHEL];
    open.extend(CELL.instance.words());
    let opened = cell.turn(&escrow, &payer, 3, 0, 0, &open, &signed).unwrap();
    assert_eq!(escrow_why(&opened), 0);

    // pin id chain root max fee step payer payee allowance domain.
    let (payword_id, allowance_id) = ([0x42u8; 32], [0xA1u8; 32]);
    let pin = |chain: [u8; 32]| {
        let mut p = Vec::with_capacity(22);
        p.extend(words32(&payword_id));
        p.extend(words32(&chain));
        p.extend([3, 0, 0, 0, 10, 5, 4, PAYER, PAYEE]);
        p.extend(words32(&allowance_id));
        p.push(TAB_CHAIN_DOMAIN);
        p
    };
    let chain = bushel_tab_chain_id(BUSHEL, 1, &payword_id, &allowance_id, PAYER, PAYEE);
    let elsewhere = bushel_tab_chain_id(BUSHEL, 2, &payword_id, &allowance_id, PAYER, PAYEE);
    assert_ne!(chain, elsewhere);

    let refused = cell.turn(&escrow, &payer, 9, 1, 0, &pin(elsewhere), &signed).unwrap();
    assert_eq!((escrow_why(&refused), refused.after.clone()), (21, opened.after.clone()));

    let pinned = cell.turn(&escrow, &payer, 9, 1, 0, &pin(chain), &signed).unwrap();
    assert_eq!(escrow_why(&pinned), 0);
    // The digest words the turn published, and the chain the cell holds
    // (state words 35 .. 38), are the chain id.
    assert_eq!(pinned.public[CONTEXT + 22..CONTEXT + ESCROW_OPERANDS], words32(&chain));
    assert_eq!(pinned.after[35..39], words32(&chain));

    cell.attest(&escrow, [12; 32]).unwrap();
    let (tip, receipt) = cell.proved();
    assert_eq!(tip.blocks, 3);
    escrow.verify(tip, receipt).unwrap();
}

/// A derived capability is exercised after a Join of its parent's receipt
/// with its own (`Cap.join`), once: the exercise spends the voucher, and the
/// next one needs a Join again (`Cap.lean`, "One derivation, joined and
/// revoked").
#[test]
fn a_derived_capability_is_exercised_once_after_a_join_with_its_parent() {
    use std::time::Instant;
    const ROOT: u64 = 800;
    const AGENT: u64 = 801;
    const PARENT: Target = Target::index(25, 1);
    const CHILD: Target = Target::index(25, 2);
    const PARENT_NAME: [u64; 7] = [1, 2, 3, 4, 5, 6, 7];
    const CHILD_NAME: [u64; 7] = [8, 9, 10, 11, 12, 13, 14];
    let (step, ports) = emitted("cap");
    let (join, join_ports) = artifact("cap_join");
    let t = Instant::now();
    let cap = Class::kit_tree((&step, &ports), (&join, &join_ports)).unwrap();
    let ((vars, ..), _) = cap.dimensions();
    println!("cap tree [{}]: Class::kit_tree {:.2?}, {vars} table vars", machine(), t.elapsed());
    let signed = [6u8; 50];
    let operands = |f: &dyn Fn(&mut [u64; 30])| {
        let mut p = [0u64; 30];
        f(&mut p);
        p
    };

    // The root mints the parent; it derives a child for the agent: one
    // operation on objects of class 9, units [100, 150), until era 40.
    let mut parent = Cell::open(&cap, PARENT, [7; 32]).unwrap();
    let mint = operands(&|p| p[14..21].copy_from_slice(&PARENT_NAME));
    let minted = parent.turn(&cap, &own(ROOT, PARENT), 0, 0, 0, &mint, &signed).unwrap();
    assert_eq!(why(&minted, 30), 0);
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

    // Unvouched, the agent's exercise is refused (`notVouched`, 31).
    let agent = own(AGENT, CHILD);
    let use_ = operands(&|p| {
        p[0] = 0b100;
        p[1] = 5;
        p[2] = 9;
    });
    let unvouched = child.turn(&cap, &agent, 2, 1, 0, &use_, &signed).unwrap();
    assert_eq!(why(&unvouched, 30), 31);

    // Both histories are proved; the child's is joined with the parent's.
    // A Join waits for every call to be proved.
    let mut early = child.fork();
    assert!(matches!(early.join(&cap, &parent, 0, [1; 32]), Err(CellError::NoJoin)));
    let t = Instant::now();
    parent.attest(&cap, [9; 32]).unwrap();
    child.attest(&cap, [10; 32]).unwrap();
    println!("cap tree [{}]: three turns proved in {:.2?}", machine(), t.elapsed());
    let (before, _) = child.proved();
    let before = before.clone();
    let t = Instant::now();
    let joined = child.join(&cap, &parent, 0, [11; 32]).unwrap();
    let join_time = t.elapsed();
    // The Join publishes its kind and leaves the child's state with its
    // `vouched` word set.
    assert_eq!(joined.public, [0]);
    let mut vouched = before.state.clone();
    vouched[19] = 1;
    assert_eq!(joined.after, vouched);
    let (tip, receipt) = child.proved();
    assert_eq!(tip.blocks, 1 + 2 + 1);
    let t = Instant::now();
    cap.verify(tip, receipt).unwrap();
    println!(
        "cap tree [{}]: Join proved in {join_time:.2?}, verified in {:.2?}, receipt {} bytes",
        machine(),
        t.elapsed(),
        receipt.len()
    );
    assert!(cap.verify(&before, receipt).is_err());

    // A child joined with itself is not vouched: the Join program has no step.
    let itself = child.fork();
    assert!(matches!(child.fork().join(&cap, &itself, 0, [12; 32]), Err(CellError::NoTurn)));

    // Vouched, the exercise is accepted once; the next needs a Join again.
    let used = child.turn(&cap, &agent, 2, 1, 0, &use_, &signed).unwrap();
    assert_eq!(why(&used, 30), 0);
    assert_eq!(used.after[19], 0, "the exercise spends the voucher");
    let again = child.turn(&cap, &agent, 2, 2, 0, &use_, &signed).unwrap();
    assert_eq!(why(&again, 30), 31);
    child.attest(&cap, [13; 32]).unwrap();
    let (tip, receipt) = child.proved();
    assert_eq!(tip.blocks, 6);
    cap.verify(tip, receipt).unwrap();
}
