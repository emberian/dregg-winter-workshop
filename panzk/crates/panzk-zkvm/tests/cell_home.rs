//! The home (`lean/PanZk/Bushel/Home.lean`, `HomeCell.lean`): the voice
//! (class 1), the capability (class 2) and the escrow (class 3) as one class
//! of the kit with the capability's Join, under one tree registration.
//!
//! A home call is 42 words: the tag `class * 256 + operation`, the context
//! words `caller actor floor ceil era seq co`, the class's operands at their
//! own argument positions, and the escrow's four digest words at home
//! arguments 38 .. 41 (`Cell::turn` fills them from the home's hash port on
//! every call). A home state is the class word, then the class's own state
//! from word 1. The refusal code is home result 0 for every class.
//!
//! ```sh
//! DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p panzk-zkvm --test cell_home -- --nocapture
//! ```
use panzk_zkvm::bushel_host::{AuthCtx, AuthGrant, GrantScope, TAB_CHAIN_DOMAIN, Target, bushel_tab_chain_id};
use panzk_zkvm::cell::{Cell, CellError, Class, Turn};
use std::time::Instant;

/// Home argument words.
const ARGS: usize = 42;
/// Header words of a turn: the digest of the signed call.
const HEADER: usize = 7;

/// The emitted circuit and ports `<stem>.wprog` and `<stem>.ports`.
fn artifact(stem: &str) -> (Vec<u8>, Vec<u8>) {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts");
    let read = |ext: &str| {
        let path = format!("{dir}/{stem}.{ext}");
        std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e} (run scripts/emit-all panzk/class-steps)"))
    };
    (read("wprog"), read("ports"))
}

/// The host and its load averages, printed beside every measurement.
fn machine() -> String {
    let read = |path: &str| std::fs::read_to_string(path).map(|s| s.trim().to_string());
    let host = read("/proc/sys/kernel/hostname").unwrap_or_else(|_| "host".into());
    let load = read("/proc/loadavg")
        .map(|l| l.split_whitespace().take(3).collect::<Vec<_>>().join(" "))
        .unwrap_or_else(|_| "unread".into());
    format!("{host}, load {load}")
}

/// The home tag of operation `op` of class `class`.
const fn tag(class: u32, op: u32) -> u32 {
    class * 256 + op
}

/// The refusal code of a home turn: home result 0.
fn why(turn: &Turn) -> u64 {
    turn.public[ARGS + HEADER]
}

/// The context of `who` acting for itself on `target` at era 3.
fn own(who: u64, target: Target) -> AuthCtx {
    AuthCtx::of_grant(AuthGrant::own(who), target, 3).unwrap()
}

/// The four little-endian words of 32 bytes.
fn words32(bytes: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|k| u64::from_le_bytes(bytes[8 * k..8 * k + 8].try_into().unwrap()))
}

/// Prove the cell's pending turns and decide the receipt, printing the cost.
fn prove(home: &Class, cell: &mut Cell, label: &str, seed: u8) {
    let n = cell.pending().len();
    let t = Instant::now();
    cell.attest(home, [seed; 32]).unwrap();
    let proved = t.elapsed();
    let (tip, receipt) = cell.proved();
    let t = Instant::now();
    home.verify(tip, receipt).unwrap();
    println!(
        "home {label} [{}]: {n} turn(s) proved in {proved:.2?}, verified in {:.2?}, receipt {} bytes, {} turns behind it",
        machine(),
        t.elapsed(),
        receipt.len(),
        tip.blocks,
    );
}

#[test]
fn a_voice_a_capability_and_an_escrow_are_cells_of_one_home_registration() {
    let (step, ports) = artifact("home_step");
    let (join, join_ports) = artifact("home_join");
    let t = Instant::now();
    let home = Class::kit_tree((&step, &ports), (&join, &join_ports)).unwrap();
    let registered = t.elapsed();
    let ((vars, public, query, calls, regions), free) = home.dimensions();
    println!(
        "home [{}]: Class::kit_tree {registered:.2?}; {:?}; Step key {vars} table vars, {public} public words, \
         {query} query fields, {calls} transcript calls, {regions} regions, {free} free table bits",
        machine(),
        home.capacity(),
    );
    let signed = [5u8; 50];

    // A voice: `open` names the cell, `say` speaks at sequence number 1.
    const SPEAKER: u64 = 700;
    const VOICE: Target = Target::index(30, 1);
    const NAME: [u64; 7] = [11, 12, 13, 14, 15, 16, 17];
    let mut voice = Cell::open(&home, VOICE, [1; 32]).unwrap();
    let speaker = own(SPEAKER, VOICE);
    let opened = voice.turn(&home, &speaker, tag(1, 0), 0, 0, &NAME, &signed).unwrap();
    assert_eq!(why(&opened), 0);
    assert_eq!(opened.after[..3], [1, 1, SPEAKER], "class word, then the voice's own state");
    prove(&home, &mut voice, "voice open", 2);
    let said = voice.turn(&home, &speaker, tag(1, 1), 1, 0, &[41; 7], &signed).unwrap();
    assert_eq!((why(&said), said.after[1]), (0, 2));
    prove(&home, &mut voice, "voice say", 3);

    // A capability minted by a root, and a child derived from it for an
    // agent: one operation on objects of class 9, units [100, 150).
    const ROOT: u64 = 800;
    const AGENT: u64 = 801;
    const PARENT: Target = Target::index(31, 1);
    const CHILD: Target = Target::index(31, 2);
    const PARENT_NAME: [u64; 7] = [1, 2, 3, 4, 5, 6, 7];
    const CHILD_NAME: [u64; 7] = [8, 9, 10, 11, 12, 13, 14];
    let operands = |f: &dyn Fn(&mut [u64; 30])| {
        let mut p = [0u64; 30];
        f(&mut p);
        p
    };
    let mut parent = Cell::open(&home, PARENT, [4; 32]).unwrap();
    let root = own(ROOT, PARENT);
    let minted = parent
        .turn(&home, &root, tag(2, 0), 0, 0, &operands(&|p| p[14..21].copy_from_slice(&PARENT_NAME)), &signed)
        .unwrap();
    assert_eq!((why(&minted), minted.after[0]), (0, 2));
    prove(&home, &mut parent, "cap mint", 5);

    // A voice operation on the capability cell is a recorded refusal
    // (`miss`, 32) that leaves the cell as it was; a tag of no class has no
    // step.
    let missed = parent.turn(&home, &root, tag(1, 1), 1, 0, &[41; 7], &signed).unwrap();
    assert_eq!((why(&missed), missed.after.clone()), (32, minted.after.clone()));
    let live = parent.tip().clone();
    assert!(matches!(parent.turn(&home, &root, tag(9, 0), 1, 0, &[], &signed), Err(CellError::NoTurn)));
    assert_eq!(parent.tip(), &live);
    prove(&home, &mut parent, "cap refused (voice tag)", 6);

    let mut child = Cell::open(&home, CHILD, [7; 32]).unwrap();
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
    let derived = child.turn(&home, &own(ROOT, CHILD), tag(2, 1), 0, 0, &derive, &signed).unwrap();
    assert_eq!((why(&derived), derived.after[0]), (0, 2));
    prove(&home, &mut child, "cap derive", 8);

    // Unvouched, the agent's exercise is refused (`notVouched`, 31).
    let agent = own(AGENT, CHILD);
    let use_ = operands(&|p| {
        p[0] = 0b100;
        p[1] = 5;
        p[2] = 9;
    });
    let unvouched = child.turn(&home, &agent, tag(2, 2), 1, 0, &use_, &signed).unwrap();
    assert_eq!(why(&unvouched), 31);
    prove(&home, &mut child, "cap exercise refused", 9);

    // The Join of the parent's receipt with the child's: it publishes its
    // kind and leaves the child with its `vouched` word (home state word 20)
    // set.
    let before = child.proved().0.clone();
    let t = Instant::now();
    let joined = child.join(&home, &parent, 0, [10; 32]).unwrap();
    let join_proved = t.elapsed();
    assert_eq!(joined.public, [0]);
    let mut vouched = before.state.clone();
    vouched[20] = 1;
    assert_eq!(joined.after, vouched);
    let (tip, receipt) = child.proved();
    let t = Instant::now();
    home.verify(tip, receipt).unwrap();
    println!(
        "home cap Join [{}]: proved in {join_proved:.2?}, verified in {:.2?}, receipt {} bytes, {} turns behind it",
        machine(),
        t.elapsed(),
        receipt.len(),
        tip.blocks,
    );
    assert_eq!(tip.blocks, parent.proved().0.blocks + before.blocks + 1);

    // A voice cell joined with a capability cell is no Join.
    assert!(matches!(voice.fork().join(&home, &parent, 0, [11; 32]), Err(CellError::NoTurn)));

    // Vouched, the exercise is accepted once; the next needs a Join again.
    let used = child.turn(&home, &agent, tag(2, 2), 1, 0, &use_, &signed).unwrap();
    assert_eq!((why(&used), used.after[20]), (0, 0));
    prove(&home, &mut child, "cap exercise", 12);
    let again = child.turn(&home, &agent, tag(2, 2), 2, 0, &use_, &signed).unwrap();
    assert_eq!(why(&again), 31);
    prove(&home, &mut child, "cap exercise refused again", 13);

    // An escrow named after its own Authmesh object: open, a settlement by
    // the payee under the payer's grant of units [0, 500), a pin stating the
    // chain id of another cell (`anchorMismatch`, 21) and one stating its own.
    const PAYER: u64 = 7;
    const PAYEE: u64 = 8;
    const BUSHEL: u64 = 32;
    const ESCROW: Target = Target::index(BUSHEL, 1);
    let mut escrow = Cell::open(&home, ESCROW, [14; 32]).unwrap();
    let payer = own(PAYER, ESCROW);
    let mut open = vec![5, 1000, 10, 100, PAYER, PAYEE, 9, 1, 2, 3, 4, 5, 6, 7, BUSHEL];
    open.extend(ESCROW.instance.words());
    let opened = escrow.turn(&home, &payer, tag(3, 3), 0, 0, &open, &signed).unwrap();
    assert_eq!((why(&opened), opened.after[0]), (0, 3));
    prove(&home, &mut escrow, "escrow open", 15);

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
        ESCROW,
        3,
    )
    .unwrap();
    let settled = escrow.turn(&home, &payee, tag(3, 0), 1, 0, &[300], &signed).unwrap();
    assert_eq!((why(&settled), settled.after[5]), (0, 300), "the escrow's settled word is home state word 5");
    prove(&home, &mut escrow, "escrow settle", 16);

    // pin: id chain root max fee step payer payee allowance domain.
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
    let refused = escrow.turn(&home, &payer, tag(3, 9), 2, 0, &pin(elsewhere), &signed).unwrap();
    assert_eq!((why(&refused), refused.after.clone()), (21, settled.after.clone()));
    prove(&home, &mut escrow, "escrow pin refused", 17);
    let pinned = escrow.turn(&home, &payer, tag(3, 9), 2, 0, &pin(chain), &signed).unwrap();
    assert_eq!(why(&pinned), 0);
    // The digest words (home arguments 38 .. 41) and the chain the cell
    // holds (the escrow's state words 35 .. 38, home 36 .. 39).
    assert_eq!(pinned.public[38..42], words32(&chain));
    assert_eq!(pinned.after[36..40], words32(&chain));
    prove(&home, &mut escrow, "escrow pin", 18);
}
