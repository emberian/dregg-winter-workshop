//! A tab escrow as a cell: calls under verified contexts taken at once and
//! proved later, a refused call recorded with its reason, a receipt another
//! party decides, two holders advancing one cell apart, and a received cell
//! continued.
//!
//! ```sh
//! DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p panzk-zkvm --test cell_tab -- --nocapture
//! ```
use panzk_zkvm::bushel_host::{
    AuthCtx, AuthGrant, GrantScope, StepOutcome, TAB_SETTLE_BIT, TAB_STEP_NCELLS, TabRefusal,
    TabState, Target, tab_decode,
};
use panzk_zkvm::cell::{Cell, CellError, Class, Turn};

const PAYER: u64 = 501;
const PAYEE: u64 = 502;
const ESCROW: Target = Target::index(9, 1);

fn opened() -> TabState {
    TabState {
        asset: 77,
        budget: 1000,
        grace: 10,
        expiry: 100,
        settled: 0,
        closed: 0,
        payer: PAYER,
        payee: PAYEE,
    }
}

/// The payee's context on `target`: the payer's grant of the settlement
/// operation over the whole budget.
fn payee_on(target: Target) -> AuthCtx {
    let grant = AuthGrant {
        root: PAYER,
        holder: PAYEE,
        scope: GrantScope::Any,
        ops_mask: 1 << TAB_SETTLE_BIT,
        offset: 0,
        cap: 1000,
        expiry_era: 50,
        caveats: Vec::new(),
    };
    AuthCtx::of_grant(grant, target, 3).unwrap()
}

/// What the escrow host decodes from the state before a call and the
/// call's turn.
fn outcome(before: &[u64], turn: &Turn) -> StepOutcome<(TabState, Vec<panzk_zkvm::bushel_host::AssetDelta>), TabRefusal> {
    let state = TabState {
        asset: before[0],
        budget: before[1],
        grace: before[2],
        expiry: before[3],
        settled: before[4],
        closed: before[5],
        payer: before[6],
        payee: before[7],
    };
    let mut cells = [0u64; TAB_STEP_NCELLS];
    cells[..8].copy_from_slice(&turn.after);
    cells[8..].copy_from_slice(&turn.public[7..]);
    tab_decode(&state, &cells).unwrap()
}

#[test]
fn tab_cell_is_called_proved_forked_and_adopted() {
    let class = Class::tab(&opened()).unwrap();
    let mut cell = Cell::open(&class, ESCROW, [1; 32]).unwrap();
    let ctx = payee_on(ESCROW);
    let genesis = class.genesis();

    // Three calls taken with no proof made: a settlement, a settlement over
    // the budget, a further settlement.
    let s0 = cell.tip().state.clone();
    let paid = cell.call(&class, &ctx, TAB_SETTLE_BIT, &[250]).unwrap();
    assert!(matches!(outcome(&s0, &paid), StepOutcome::Accepted((s, _)) if s.settled == 250));
    let s1 = cell.tip().state.clone();
    let over = cell.call(&class, &ctx, TAB_SETTLE_BIT, &[2000]).unwrap();
    assert_eq!(outcome(&s1, &over), StepOutcome::Refused(TabRefusal::BudgetExceeded));
    assert_eq!(over.after, s1, "a refused call leaves the state as it was");
    let more = cell.call(&class, &ctx, TAB_SETTLE_BIT, &[600]).unwrap();
    assert_eq!(more.after[4], 600);
    assert_eq!((cell.tip().blocks, cell.pending().len()), (3, 3));
    assert_eq!(cell.proved().0, &genesis, "nothing is proved yet");

    // A context verified for another object, and a selector that names no
    // operation, are no step: nothing is recorded.
    let live = cell.tip().clone();
    assert!(matches!(
        cell.call(&class, &payee_on(Target::index(9, 2)), TAB_SETTLE_BIT, &[1]),
        Err(CellError::WrongTarget)
    ));
    assert!(matches!(cell.call(&class, &ctx, 3, &[1]), Err(CellError::NoTurn)));
    assert_eq!((cell.tip(), cell.pending().len()), (&live, 3));

    // The retained calls reach the live statement, and each published what
    // the call returned.
    let calls: Vec<Vec<u64>> = cell.pending().to_vec();
    let (replayed, turns) = class.replay(&calls).unwrap();
    assert_eq!(&replayed, cell.tip());
    assert_eq!(turns, [paid, over, more]);
    assert_eq!(calls[0], [0, 250, PAYEE, PAYER, 0, 1000, 3]);

    // Prove them. A receiver that registered the class on its own decides
    // the receipt at the statement it replayed, and at no other.
    cell.attest(&class, [2; 32]).unwrap();
    assert!(cell.pending().is_empty());
    let receiver = Class::tab(&opened()).unwrap();
    assert_eq!(receiver.key_digests(), class.key_digests());
    let (tip, receipt) = cell.proved();
    assert_eq!(tip, &replayed);
    receiver.verify(tip, receipt).unwrap();
    let mut other = calls.clone();
    other[1][1] = 2001;
    let (elsewhere, _) = receiver.replay(&other).unwrap();
    assert_eq!(elsewhere.state, tip.state, "both histories refuse their second call");
    assert!(receiver.verify(&elsewhere, receipt).is_err());
    assert!(receiver.verify(&genesis, receipt).is_err());

    // Two holders of the cell advance apart. Each receipt is a history of
    // the class; neither is the other's.
    let mut left = cell.fork();
    let mut right = cell.fork();
    left.call(&class, &ctx, TAB_SETTLE_BIT, &[700]).unwrap();
    right.call(&class, &ctx, TAB_SETTLE_BIT, &[900]).unwrap();
    left.attest(&class, [3; 32]).unwrap();
    right.attest(&class, [4; 32]).unwrap();
    let (lt, lr) = left.proved();
    let (rt, rr) = right.proved();
    assert_eq!((lt.blocks, rt.blocks), (4, 4));
    assert_ne!(lt.digest, rt.digest);
    receiver.verify(lt, lr).unwrap();
    receiver.verify(rt, rr).unwrap();
    assert!(receiver.verify(lt, rr).is_err());
    assert!(receiver.verify(rt, lr).is_err());

    // The receiver takes the left cell from its statement and receipt alone
    // and continues it.
    let mut taken = Cell::adopt(&receiver, ESCROW, lt.clone(), lr.to_vec()).unwrap();
    assert!(Cell::adopt(&receiver, ESCROW, rt.clone(), lr.to_vec()).is_err());
    let last = taken.call(&receiver, &ctx, TAB_SETTLE_BIT, &[950]).unwrap();
    assert_eq!(last.after[4], 950);
    taken.attest(&receiver, [5; 32]).unwrap();
    let (tt, tr) = taken.proved();
    assert_eq!(tt.blocks, 5);
    class.verify(tt, tr).unwrap();
}
