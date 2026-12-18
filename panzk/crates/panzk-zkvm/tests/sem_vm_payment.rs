//! Two public payments from one committed account to one fixed recipient.
//! Run with DSIG_THREADS=3 cargo test -p panzk-zkvm --test sem_vm_payment -- --test-threads=1 --nocapture.
//!
//! The checkpoint authenticates balances, the private fee counter (also the
//! sequence number), and an owner secret in the initial heap.
//! The book returns H(before || after). The verifier reconstructs that value
//! from its checkpoint and the receipt's successor. SemVM's pre_root alone
//! would only authenticate a revert fallback. The host must atomically consume
//! the latest checkpoint and publish its successor to prevent competing spends.
//!
//! This compares two independent hiding proofs with one two-payment proof
//! for a shared witness. No recursive compression or on-chain settlement is
//! implied. The amounts and the payment count are public. No wallet, note
//! delivery, membership proof or withdrawal authorization is modeled here.

use dsig_binfield::{BIN_DIGEST_BYTES, BIN_EXT_BYTES, BinZkProfile};
use dsig_slab::zk::ZkSlabOpening;
use panzk_zkvm::sem_vm::{HashSpongeKind, SemExecution, SemOutcome, SemVmProgram, SemVmStatement, SemVmZkProof, SemHidingPolicy, SemProveOptions};

type Root = [u64; 4];
const HASH: HashSpongeKind = HashSpongeKind::Keccak256;
const PROFILE: BinZkProfile = BinZkProfile::Standard128;
const BOOK: &[u8] = include_bytes!("sem_payment/payment.sembook");
const FUEL: u64 = 2;

fn program() -> SemVmProgram {
    SemVmProgram::from_lean_book_bytes(BOOK).unwrap()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Account {
    payer: u64,
    recipient: u64,
    fees: u64,
    key: Root,
}

impl Account {
    fn root(self) -> Root {
        let [a, b, c, d] = self.key;
        HASH.hash64([0x4452475041590001, self.payer, self.recipient, self.fees, a, b, c, d])
    }

    fn execute(self, book: &SemVmProgram, order: Order, fallback: Root) -> SemExecution {
        let (region, first, second) = order.args();
        book.execute(region, first, second, FUEL, fallback, self.arena())
            .unwrap()
    }

    fn arena(self) -> Vec<u64> {
        let mut words = vec![self.payer, self.recipient, self.fees, 0];
        words.extend(self.key);
        words
    }
}

const INITIAL: Account = Account {
    payer: 100,
    recipient: 0,
    fees: 0,
    // Public test vector only. A real checkpoint would use independent secret entropy.
    key: [17, 19, 23, 29],
};

#[test]
fn rejected_debits_revert_the_checkpoint() {
    let book = program();
    for (state, amount) in [
        (INITIAL, 0),
        (INITIAL, u64::MAX),
        (INITIAL, INITIAL.payer),
        (
            Account {
                recipient: u64::MAX,
                ..INITIAL
            },
            1,
        ),
        (
            Account {
                fees: u64::MAX,
                ..INITIAL
            },
            1,
        ),
    ] {
        let exec = state.execute(&book, Order::One(amount), state.root());
        assert_eq!(exec.statement.outcome, SemOutcome::Trap);
        assert_eq!(exec.statement.settled_root, state.root());
    }
}

#[derive(Clone, Copy)]
enum Order {
    One(u64),
    Pair(u64, u64),
}

impl Order {
    fn args(self) -> (u64, u64, u64) {
        match self {
            Self::One(amount) => (0, amount, 0),
            Self::Pair(first, second) => (1, first, second),
        }
    }
}

struct Receipt {
    next: Root,
    proof: Vec<u8>,
}

// Fresh verifier input. The book, profile, fuel and return pointer are pinned by
// this fixture. The statement is reconstructed from the order and public roots.
// In particular, the prover has no separate field for an asserted predecessor.
fn statement(order: Order, before: Root, after: Root) -> SemVmStatement {
    let (entry_region, arg0, arg1) = order.args();
    let [a, b, c, d] = before;
    let [e, f, g, h] = after;
    SemVmStatement {
        entry_region,
        arg0,
        arg1,
        fuel_limit: FUEL,
        pre_root: before,
        ret0: 4, // after two pairs of arena cells
        fuel_out: 0,
        outcome: SemOutcome::Ok,
        settled_root: HASH.hash64([a, b, c, d, e, f, g, h]),
        args: Vec::new(),
        outs: Vec::new(),
    }
}

fn verify(book: &SemVmProgram, before: Root, order: Order, receipt: &Receipt) -> Option<Root> {
    let stmt = statement(order, before, receipt.next);
    let started = std::time::Instant::now();
    let proof = SemVmZkProof::from_bytes(&receipt.proof)?;
    book.verify(&stmt, &proof, &SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain)).ok()?;
    eprintln!(
        "default decode + verify {} B: {:?}",
        receipt.proof.len(),
        started.elapsed()
    );
    Some(receipt.next)
}

fn prove(book: &SemVmProgram, exec: &SemExecution, next: Root, seed: u8) -> Receipt {
    let started = std::time::Instant::now();
    // Reproducible measurements only. The fixed seed is unsuitable for live privacy.
    let proof = book
        .prove(exec, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain), [seed; 32]))
        .unwrap();
    eprint!("default {:?} ", started.elapsed());
    encode(exec, next, proof)
}

fn encode(exec: &SemExecution, next: Root, proof: SemVmZkProof) -> Receipt {
    let wire = proof.to_bytes();
    let ZkSlabOpening::Uniform(opening) = &proof.opening;
    let paths: usize = opening
        .pcs
        .openings
        .iter()
        .map(|op| op.siblings.len() * BIN_DIGEST_BYTES)
        .sum();
    let samples: usize = opening
        .pcs
        .openings
        .iter()
        .map(|op| op.base_fibers.len() * 8 + op.ext_fibers.len() * BIN_EXT_BYTES)
        .sum();
    let coefficients = opening.pcs.final_coeffs.len() * BIN_EXT_BYTES;
    let other = opening.byte_len() - paths - samples - coefficients;
    eprintln!(
        "region={} first={} second={} proof={} B (opening={} B, rest incl. framing={} B)\n\
         opening bytes: paths={paths}, samples={samples}, coefficients={coefficients}, other={other}",
        exec.statement.entry_region,
        exec.statement.arg0,
        exec.statement.arg1,
        wire.len(),
        proof.opening.byte_len(),
        wire.len() - proof.opening.byte_len()
    );
    Receipt { next, proof: wire }
}

fn pay(before: Account, order: Order, after: Account, seed: u8) -> Receipt {
    let book = program();
    let exec = before.execute(&book, order, before.root());
    assert_eq!(exec.statement, statement(order, before.root(), after.root()));
    prove(&book, &exec, after.root(), seed)
}

const FIRST: Order = Order::One(17);
const SECOND: Order = Order::One(23);
const BOTH: Order = Order::Pair(17, 23);
const MID: Account = Account {
    payer: 82,
    recipient: 17,
    fees: 1,
    ..INITIAL
};
const END: Account = Account {
    payer: 58,
    recipient: 40,
    fees: 2,
    ..INITIAL
};

#[test]
fn two_payments_independent_or_shared() {
    let first = pay(INITIAL, FIRST, MID, 1);
    let second = pay(MID, SECOND, END, 2);
    let both = pay(INITIAL, BOTH, END, 3);

    // The prover is gone. This verifier has no arena, balances or owner secret.
    let book = program();
    let anchor = INITIAL.root();
    let mid = verify(&book, anchor, FIRST, &first).unwrap();
    let end = verify(&book, mid, SECOND, &second).unwrap();
    assert_eq!(verify(&book, anchor, BOTH, &both), Some(end));
    assert_eq!(end, END.root());

    // An omitted first debit, replay, wrong order or changed payout must fail.
    assert_eq!(verify(&book, anchor, SECOND, &second), None);
    assert_eq!(verify(&book, mid, FIRST, &first), None);
    assert_eq!(verify(&book, anchor, Order::Pair(23, 17), &both), None);
    assert_eq!(verify(&book, mid, Order::One(24), &second), None);
    let stale_counter = Account { fees: 0, ..MID }.root();
    assert_eq!(verify(&book, stale_counter, SECOND, &second), None);
    let separate = first.proof.len() + second.proof.len() + 64;
    let shared = both.proof.len() + 32;
    assert!(shared < separate);
    eprintln!(
        "proofs plus one 32 B successor per receipt, excluding orders: independent={separate} B, shared={shared} B"
    );
    let mut compact_sizes = Vec::new();
    for (before, order, default, seed) in [
        (INITIAL, FIRST, &first, 1),
        (MID, SECOND, &second, 2),
        (INITIAL, BOTH, &both, 3),
    ] {
        compact_sizes.push(check_compact(before, order, default, seed));
    }
    eprintln!(
        "compact proofs plus successors, excluding orders: independent={} B, shared={} B",
        compact_sizes[0] + compact_sizes[1] + 64,
        compact_sizes[2] + 32
    );

    let mut wrong = second;
    wrong.next = Account { payer: 59, ..END }.root();
    assert_eq!(verify(&book, mid, SECOND, &wrong), None);
}

// The caller pins the compact verifier, never the proof. Both protocols
// cover the identical statement and neither accepts the other's proof.
fn check_compact(before: Account, order: Order, default: &Receipt, seed: u8) -> usize {
    let anchor = before.root();
    let book = program();
    let exec = before.execute(&book, order, anchor);
    let started = std::time::Instant::now();
    let compact = book
        .prove(&exec, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::Compact, [seed; 32]))
        .unwrap();
    eprint!("compact {:?} ", started.elapsed());
    let compact = encode(&exec, default.next, compact);
    assert!(compact.proof.len() < default.proof.len());

    let fresh = program();
    let stmt = statement(order, anchor, compact.next);
    let started = std::time::Instant::now();
    let decoded = SemVmZkProof::from_bytes(&compact.proof).unwrap();
    fresh.verify(&stmt, &decoded, &SemHidingPolicy::Compact).unwrap();
    eprintln!(
        "compact decode + verify {} B: {:?}",
        compact.proof.len(),
        started.elapsed()
    );
    assert_eq!(verify(&fresh, anchor, order, &compact), None);
    let other = SemVmZkProof::from_bytes(&default.proof).unwrap();
    assert!(fresh.verify(&stmt, &other, &SemHidingPolicy::Compact).is_err());
    let wrong_link = statement(order, compact.next, compact.next);
    assert!(fresh.verify(&wrong_link, &decoded, &SemHidingPolicy::Compact).is_err());
    compact.proof.len()
}

#[test]
fn fallback_does_not_authenticate_the_initial_heap() {
    // The second prover uses an unrelated balance but the expected fallback.
    // Plain SemVM accepts that execution. Reconstructing the statement with
    // H(expected checkpoint || successor) must refuse even a genuine proof.
    let book = program();
    let another = Account { payer: 83, ..MID };
    let new_balance = Account { payer: 59, ..END };
    let exec = another.execute(&book, SECOND, MID.root());
    let mut expected = statement(SECOND, another.root(), new_balance.root());
    expected.pre_root = MID.root();
    assert_eq!(exec.statement, expected);
    let receipt = prove(&book, &exec, new_balance.root(), 4);
    let proof = SemVmZkProof::from_bytes(&receipt.proof).unwrap();
    book.verify(&exec.statement, &proof, &SemHidingPolicy::new(PROFILE, dsig_binfield::Destination::Offchain)).unwrap();
    assert_eq!(verify(&book, MID.root(), SECOND, &receipt), None);
}

#[test]
fn second_debit_failure_reverts_the_whole_pair() {
    let book = program();
    for order in [Order::Pair(17, 82), Order::Pair(17, 0)] {
        let exec = INITIAL.execute(&book, order, INITIAL.root());
        assert_eq!(exec.statement.outcome, SemOutcome::Trap);
        assert_eq!(exec.statement.settled_root, INITIAL.root());
    }
}

#[test]
fn both_order_positions_use_all_64_bits() {
    let high = (1u64 << 63) + 17;
    let start = Account {
        payer: high + 25,
        ..INITIAL
    };
    let end = Account {
        payer: 0,
        recipient: high + 23,
        fees: 2,
        ..INITIAL
    };
    let book = program();
    for (seed, order) in [(5, Order::Pair(high, 23)), (6, Order::Pair(23, high))] {
        let receipt = pay(start, order, end, seed);
        assert_eq!(verify(&book, start.root(), order, &receipt), Some(end.root()));
        assert_eq!(verify(&book, start.root(), BOTH, &receipt), None);
    }
}

#[test]
fn one_payment_requires_a_zero_second_argument() {
    let book = program();
    let exec = book.execute(0, 17, 23, FUEL, INITIAL.root(), INITIAL.arena()).unwrap();
    assert_eq!(exec.statement.outcome, SemOutcome::Trap);
    assert_eq!(exec.statement.settled_root, INITIAL.root());
}
