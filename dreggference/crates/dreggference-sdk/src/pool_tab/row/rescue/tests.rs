use super::*;
use std::fs;

const SCOPE: Id = [7; 32];
const SWEEP: Ticket = Ticket {
    job: [1; 32],
    commitment: [11; 32],
    amount: 900_880,
};
const PAY: Ticket = Ticket {
    job: [2; 32],
    commitment: [22; 32],
    amount: 2_078_120,
};
const PRIOR: Ticket = Ticket {
    amount: PAY.amount,
    ..SWEEP
};
const CAP: u64 = SWEEP.amount + PAY.amount;

struct Dir(PathBuf);

impl Dir {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "row-rescue-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos(),
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn pair_around_publication() {
    const CUT: &str = "DWW_RESCUE_PAIR_CUT_DIR";
    if let Some(path) = std::env::var_os(CUT) {
        let book = Book::open(Path::new(&path), SCOPE, CAP).unwrap();
        if std::env::var_os("DWW_RESCUE_PAIR_AFTER").is_none() {
            book.stage(Turn::Pair(SWEEP, PAY, PRIOR.amount), book.tip().unwrap())
                .unwrap();
            std::process::exit(31);
        }
        assert!(book.bind_pair(SWEEP, PAY, PRIOR.amount).unwrap());
        std::process::exit(32);
    }
    let dir = Dir::new();
    let book = Book::create(&dir.0, SCOPE, CAP).unwrap();
    assert!(book.reserve(PRIOR).unwrap());
    assert!(book.reserve(PAY).is_err());
    let saved = book.tip().unwrap();
    let name = concat!(module_path!(), "::pair_around_publication");
    for code in [31, 32] {
        let mut child = std::process::Command::new(std::env::current_exe().unwrap());
        child
            .env(CUT, &dir.0)
            .args(["--exact", name.split_once("::").unwrap().1]);
        if code == 32 {
            child.env("DWW_RESCUE_PAIR_AFTER", "1");
        }
        assert_eq!(child.status().unwrap().code(), Some(code));
        let cold = Book::open_at(&dir.0, SCOPE, CAP, saved).unwrap();
        if code == 31 {
            assert_eq!(cold.tip().unwrap(), saved);
            assert_eq!(cold.held(PRIOR.job).unwrap(), Some(PRIOR));
            assert_eq!(cold.held(PAY.job).unwrap(), None);
            assert!(cold.check_pair(SWEEP, PAY, PRIOR.amount).is_err());
        } else {
            assert!(!cold.bind_pair(SWEEP, PAY, PRIOR.amount).unwrap());
            cold.check_pair(SWEEP, PAY, PRIOR.amount).unwrap();
            assert_eq!(cold.available().unwrap(), 0);
            assert!(!cold.reserve(SWEEP).unwrap());
            assert!(!cold.reserve(PAY).unwrap());
            assert!(cold.bind_pair(SWEEP, PAY, PRIOR.amount - 1).is_err());
            assert!(cold.reserve(PRIOR).is_err());
            assert!(cold.release(SWEEP, [5; 32], SWEEP.amount + 1).is_err());
            assert!(cold.release(SWEEP, [5; 32], 5_000).unwrap());
            assert!(cold.check_pair(SWEEP, PAY, PRIOR.amount).is_err());
            assert!(cold.release(PAY, [5; 32], 0).is_err());
            assert!(cold.release(PAY, [6; 32], PAY.amount).unwrap());
            let reopened = Book::open_at(&dir.0, SCOPE, CAP, cold.tip().unwrap()).unwrap();
            assert!(!reopened.release(SWEEP, [5; 32], 5_000).unwrap());
            assert!(reopened.release(SWEEP, [5; 32], 0).is_err());
            assert_eq!(reopened.available().unwrap(), SWEEP.amount - 5_000);
        }
    }
}

#[test]
fn one_lamport_short_preserves_original_assignment() {
    let dir = Dir::new();
    let book = Book::create(&dir.0, SCOPE, CAP - 1).unwrap();
    assert!(book.reserve(PRIOR).unwrap());
    let head = book.tip().unwrap();
    assert!(book.bind_pair(SWEEP, PAY, PRIOR.amount).is_err());
    assert_eq!(book.tip().unwrap(), head);
    assert_eq!(book.held(PRIOR.job).unwrap(), Some(PRIOR));
    assert_eq!(book.held(PAY.job).unwrap(), None);
    assert!(book.bind_pair(SWEEP, SWEEP, PRIOR.amount).is_err());
    assert!(book
        .bind_pair(
            Ticket {
                commitment: [0; 32],
                ..SWEEP
            },
            PAY,
            PRIOR.amount
        )
        .is_err());
    assert!(book.reserve(Ticket { amount: 0, ..PAY }).is_err());
}

#[test]
fn competing_disjoint_and_cloned_authorities() {
    for cap in [CAP - 1, CAP] {
        let dir = Dir::new();
        let book = Book::create(&dir.0, SCOPE, cap).unwrap();
        let fork = Dir::new();
        for entry in fs::read_dir(&dir.0).unwrap() {
            let entry = entry.unwrap();
            fs::copy(entry.path(), fork.0.join(entry.file_name())).unwrap();
        }
        let gate = std::sync::Barrier::new(2);
        let results = std::thread::scope(|s| {
            let run = |ticket| {
                let cold = Book::open(&dir.0, SCOPE, cap).unwrap();
                gate.wait();
                cold.reserve(ticket)
            };
            let left = s.spawn(move || run(SWEEP));
            let right = s.spawn(move || run(PAY));
            [left.join().unwrap(), right.join().unwrap()]
        });
        if cap == CAP {
            assert_eq!(results, [Ok(true), Ok(true)]);
            assert_eq!(book.available().unwrap(), 0);
        } else {
            assert_eq!(results.iter().filter(|r| **r == Ok(true)).count(), 1);
            let (winner, loser) = if results[0].is_ok() {
                (SWEEP, PAY)
            } else {
                (PAY, SWEEP)
            };
            assert_eq!(book.available().unwrap(), loser.amount - 1);
            assert_eq!(book.held(winner.job).unwrap(), Some(winner));
            assert!(Book::open_at(&fork.0, SCOPE, cap, book.tip().unwrap()).is_err());
            // With no independent prior the copy can also spend its apparent balance.
            assert!(Book::open(&fork.0, SCOPE, cap)
                .unwrap()
                .reserve(loser)
                .unwrap());
        }
    }
}

#[test]
fn partition_before_departure_retains_two_independent_allowances() {
    let parent_dir = Dir::new();
    let parent = Book::create(&parent_dir.0, SCOPE, CAP).unwrap();
    assert!(parent.reserve(PRIOR).unwrap());
    assert!(parent.bind_pair(SWEEP, PAY, PRIOR.amount).unwrap());
    let assigned = parent.tip().unwrap();
    // The trusted installer retains both child directories until the
    // corresponding parent hold is irrevocably retired. The child scope
    // commits to the pair decision, original job and appointed operator.
    let delegate = |ticket: Ticket, operator: Id| {
        let scope = sha256(&[
            b"row/rescue/allowance/v1",
            &assigned,
            &ticket.job,
            &ticket.commitment,
            &operator,
        ]);
        let dir = Dir::new();
        let child = Book::create(&dir.0, scope, ticket.amount).unwrap();
        let pin = child.tip().unwrap();
        assert!(parent.release(ticket, pin, ticket.amount).unwrap());
        assert!(!parent.release(ticket, pin, ticket.amount).unwrap());
        (dir, scope, pin)
    };
    let (east, a, pin_a) = delegate(SWEEP, [41; 32]);
    let (west, b, pin_b) = delegate(PAY, [42; 32]);
    assert_eq!(parent.available().unwrap(), 0);
    assert!(parent.reserve(SWEEP).is_err());
    drop(parent);
    drop(parent_dir);

    assert!(Book::open_at(&east.0, b, PAY.amount, pin_b).is_err());
    let first = Book::open_at(&east.0, a, SWEEP.amount, pin_a).unwrap();
    let second = Book::open_at(&west.0, b, PAY.amount, pin_b).unwrap();
    // Swapping assignments strands the surplus in the other half.
    assert!(first.reserve(PAY).is_err());
    assert_eq!(second.available().unwrap() - SWEEP.amount, 1_177_240);
    assert!(first.reserve(SWEEP).unwrap());
    assert!(second.reserve(PAY).unwrap());
    assert_eq!(first.available().unwrap() + second.available().unwrap(), 0);
    let tip = first.tip().unwrap();
    drop(first);
    assert!(!Book::open_at(&east.0, a, SWEEP.amount, tip)
        .unwrap()
        .reserve(SWEEP)
        .unwrap());
}

#[test]
fn accepted_head_requires_complete_body_and_scoped_enrollment() {
    let dir = Dir::new();
    assert!(Book::open(&dir.0, SCOPE, CAP).is_err());
    let book = Book::create(&dir.0, SCOPE, CAP).unwrap();
    assert!(Book::create(&dir.0, SCOPE, CAP).is_err());
    assert!(Book::open(&dir.0, SCOPE, CAP - 1).is_err());
    assert!(Book::open(&dir.0, [6; 32], CAP).is_err());
    book.portal
        .publish_successor(&dir.0, book.genesis, [8; 32])
        .unwrap();
    assert!(Book::open(&dir.0, SCOPE, CAP).is_err());
}
