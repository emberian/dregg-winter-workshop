// SPDX-License-Identifier: AGPL-3.0-or-later
use super::super::{Ledger, account};
use super::*;

const INST: Root = [11, 22, 33, 44];
const VENUE: Root = [5, 50, 51, 52];
const ALICE: Root = [6, 60, 61, 62];
const BOB: Root = [7, 70, 71, 72];
const PRIOR: Root = [9, 9, 9, 9];

fn venue() -> ProvenKey {
    ProvenKey { shapes: vec![[3, 1, 4, 1], MARK], terms: [1, 2, 3, 4], asset: 0 }
}

fn leg(key: Root, lamports: i64) -> StepLeg {
    StepLeg { key, commitment: ZERO, moves: Moves::lamports(lamports), auth: Auth::Claimed }
}

struct Moved {
    t: RightsTx,
    claims: Vec<Claim>,
    signed: Vec<Signed>,
}

impl Moved {
    fn run(&self) -> Result<SemExecution, StepError> {
        run(&INST, &PRIOR, &self.t, &self.claims, &[&venue()], &self.signed)
    }
    fn heap(&self) -> Vec<u64> {
        arena(&PRIOR, &self.t, &self.claims, &[&venue()], &self.signed).unwrap()
    }
    fn pre(&self) -> Root {
        h(PRIOR, self.claims[0].digest(&INST).unwrap())
    }
}

/// Batches of the step book, which checks them: the venue issues two kinds to Alice and one to Bob, who pay for them; then Alice returns some of one kind and gives Bob all of the other. Alice and Bob sign, for a
/// later slot; the venue is a program.
fn transactions() -> [Moved; 2] {
    let keys = [Keys::new([1; 32]), Keys::new([2; 32])];
    let start = Ledger::genesis(vec![(VENUE, account(&venue().bound_vk(), &ZERO)), (ALICE, account(&keys[0].vk(), &ZERO)), (BOB, account(&keys[1].vk(), &ZERO))], &[]).unwrap();
    let mut b = Batch::new(INST, &start);
    b.deposit(ALICE, 1_000).unwrap();
    let mut b = Batch::new(INST, b.ledger());
    b.deposit(BOB, 1_000).unwrap();
    let mut b = Batch::new(INST, b.ledger());
    let mut act = |rights: StepRightsBook, pays: [i64; 3], number: u64| {
        let from = b.claims().len();
        let t = RightsTx::new(number, vec![leg(VENUE, pays[2])], vec![leg(BOB, pays[1]), leg(ALICE, pays[0])], rights, 0).unwrap();
        t.append(&mut b).unwrap();
        let claims = b.claims()[from..].to_vec();
        assert_eq!(claims.len(), t.names().len());
        assert!(claims.iter().all(|c| matches!(c, Claim::Leg { tx, .. } if *tx == t.digest())));
        let signed = [0, 1].map(|i| Signed { by: keys[i].sign(number, &said(&INST, &claims[1 + i], 99).unwrap()).unwrap(), until: 99 }).to_vec();
        Moved { t, claims, signed }
    };
    let mut buy = StepRightsBook::default();
    buy.issue(VENUE, 1, ALICE, 25).unwrap();
    buy.issue(VENUE, 2, BOB, 7).unwrap();
    buy.issue(VENUE, 0, ALICE, 40).unwrap();
    let bought = act(buy, [-65, -7, 72], 0);
    let mut back = StepRightsBook::default();
    back.issue(VENUE, 0, ALICE, -30).unwrap();
    back.0.extend(StepRightsBook::transfer(VENUE, 1, ALICE, BOB, 25).unwrap().0);
    [bought, act(back, [30, 0, -30], 1)]
}

/// The program names the claims as the batch does, and states the transaction.
#[test]
fn a_batch_of_rights_is_shown() {
    for m in transactions() {
        let exec = m.run().unwrap();
        assert_eq!(exec.statement.outs, [&[0][..], &m.t.digest()].concat());
    }
}

/// What the program itself refuses when its prover skips every check of its own: any word that it reads, and whatever is not signed or not in the record.
#[test]
fn nothing_moves_that_its_owner_does_not_speak_for() {
    let [m, _] = transactions();
    let (heap, pre) = (m.heap(), m.pre());
    assert!(execute(&INST, &pre, heap.clone()).is_ok());
    assert!(execute(&[11, 22, 33, 45], &pre, heap.clone()).is_err(), "a signature for another ledger");
    assert!(execute(&INST, &PRIOR, heap.clone()).is_err(), "the venue's leg is not among the claims before");
    let owner = |i: usize| HEAD + OWNER * i;
    let cell = |i: usize| HEAD + OWNER * 3 + CELL * i;
    let refused = |what: &str, change: &dyn Fn(&mut Vec<u64>)| {
        let mut heap = heap.clone();
        change(&mut heap);
        assert!(execute(&INST, &pre, heap).is_err(), "{what}");
    };
    for (what, i) in [
        ("the transaction", 0), ("how many cells", 5), ("how many owners", 7), ("the slot", 8), ("the record's number", 9), ("what is owed of its exits", 12), ("the chain before", 16), ("the record's digest", 20),
        ("the venue", owner(0)), ("what the venue pays", owner(0) + 16), ("the venue's count", owner(0) + 19), ("the venue's shapes", owner(0) + 24), ("the venue's terms", owner(0) + 28),
        ("an account that signs", owner(1)), ("its commitment after", owner(1) + 4), ("its commitment before", owner(1) + 8), ("its key", owner(1) + 12), ("what it pays", owner(1) + 16), ("its count", owner(1) + 19),
        ("the salt of its signature", owner(1) + 21), ("the slot that it names", owner(1) + 24),
        ("a right's home", cell(0)), ("a right's kind", cell(0) + 4), ("the word before", cell(0) + 5), ("the word after", cell(0) + 6), ("who has it", cell(0) + 8),
    ] {
        refused(what, &|h| h[i] ^= 1);
    }
    let minus = |n: u64| n.wrapping_neg();
    refused("more than the record says, on both sides", &|h| (h[cell(0) + 6], h[cell(1) + 6]) = (41, minus(41)));
    refused("one side alone", &|h| h[cell(1) + 6] = minus(41));
    refused("a holder that owes", &|h| (h[cell(0) + 6], h[cell(1) + 6]) = (minus(1), 1));
    refused("an owner that is not there", &|h| h[cell(0) + 8] = 3);
    refused("no cell", &|h| h[5] = 0);
    refused("a cell twice", &|h| h.copy_within(cell(0)..cell(1), cell(1)));
    refused("an owner that signs taken for a program", &|h| h[owner(1) + 20] = 0);
    refused("a signer before the program", &|h| h[owner(0) + 20] = 1);
}

/// The builder has no transaction that names an account twice, or that has a right of an owner that is not there.
#[test]
fn the_builder_names_each_owner_once() {
    let rights = || StepRightsBook::transfer(VENUE, 1, ALICE, BOB, 1).unwrap();
    assert!(RightsTx::new(0, vec![leg(VENUE, 0), leg(VENUE, 0)], vec![leg(ALICE, 0), leg(BOB, 0)], rights(), 0).is_err());
    assert!(RightsTx::new(0, vec![], vec![leg(ALICE, 0)], rights(), 0).is_err());
    assert!(RightsTx::new(0, vec![], vec![leg(ALICE, 0), leg(BOB, 0)], rights(), 0).is_ok());
}

/// Transactions that a maker builds past the builder. Each is whole: its record, its names, its claims and its signatures are its own, and one thing is wrong with it, so one check of the program refuses it.
#[test]
fn one_wrong_thing_is_enough() {
    let keys = Keys::new([5; 32]);
    let cell = |owner, kind| OwingPort { home: VENUE, kind, owner };
    // Every owner signs, but the first `programs`. `from` are the words of the cells before.
    let whole = |programs: usize, owners: &[Root], rights: &[(OwingPort, i64)], from: &[i64], key: &ProvenKey| {
        let t = RightsTx { number: 7, programs, owners: owners.iter().map(|k| leg(*k, 0)).collect(), rights: StepRightsBook(rights.to_vec()), fee: 0 };
        let tx = t.digest();
        let claim = |key, vk, before, commitment, nonce| Claim::Leg { tx, key, commitment, moves: Moves::default(), before, vk, nonce, slot: 3 };
        let word = |c: &OwingPort, n: i64| [n as u64, c.owner[1], c.owner[2], c.owner[3]];
        let legs = owners.iter().enumerate().map(|(i, k)| claim(*k, if i < programs { key.bound_vk() } else { keys.vk() }, ZERO, ZERO, i as u64));
        let cells = rights.iter().zip(from).map(|((c, n), f)| claim(c.key(), c.vk(), word(c, *f), word(c, f + n), 0));
        let claims: Vec<_> = legs.chain(cells).chain([claim(home(), HOME_VK, ZERO, ZERO, 0)]).collect();
        let signed: Vec<_> = (programs..owners.len()).map(|i| Signed { by: keys.sign(i as u64, &said(&INST, &claims[i], 3).unwrap()).unwrap(), until: 3 }).collect();
        run(&INST, &PRIOR, &t, &claims, &vec![key; programs], &signed).map(|_| ())
    };
    let (all, good) = ([VENUE, ALICE, BOB], venue());
    let issue = [(cell(ALICE, 0), 5), (cell(VENUE, 0), -5)];
    whole(0, &all, &issue, &[0, 0], &good).unwrap();
    whole(1, &all, &issue, &[0, 0], &good).unwrap();
    whole(1, &all, &[(cell(ALICE, 0), -5), (cell(VENUE, 0), 5)], &[9, -9], &good).unwrap();
    let refused = |what: &str, r: Result<(), StepError>| assert!(matches!(r, Err(StepError::Refused)), "{what}: {r:?}");
    refused("changes that do not sum to zero", whole(1, &all, &[(cell(ALICE, 0), 5), (cell(VENUE, 0), -4)], &[0, 0], &good));
    refused("two kinds that sum to zero together", whole(1, &all, &[(cell(ALICE, 0), 5), (cell(VENUE, 1), -5)], &[0, 0], &good));
    refused("a holder that owes", whole(1, &all, &[(cell(ALICE, 0), -5), (cell(BOB, 0), 5)], &[4, 0], &good));
    refused("a home that is owed", whole(1, &all, &[(cell(ALICE, 0), -5), (cell(VENUE, 0), 5)], &[9, -4], &good));
    refused("a cell that does not change", whole(1, &all, &[(cell(ALICE, 0), 0), (cell(VENUE, 0), 0)], &[9, -9], &good));
    refused("the venue twice", whole(2, &[VENUE, VENUE, ALICE], &issue, &[0, 0], &good));
    refused("signers out of order", whole(1, &[VENUE, BOB, ALICE], &issue, &[0, 0], &good));
    refused("a program after a signer", {
        let t = whole(0, &all, &issue, &[0, 0], &good);
        t.and_then(|()| late_program(&keys))
    });
    // A program that does not know of rights, by a key without the mark: whatever stands in the mark's place.
    refused("a program that knows of no rights", whole(1, &all, &issue, &[0, 0], &ProvenKey { shapes: vec![[3, 1, 4, 1], [27, 0, 0, 1]], ..venue() }));
}

/// A program among the signers, which the heap of a well built transaction cannot say: its record is put where a signer's is.
fn late_program(keys: &Keys) -> Result<(), StepError> {
    let rights = StepRightsBook(vec![(OwingPort { home: VENUE, kind: 0, owner: ALICE }, 5), (OwingPort { home: VENUE, kind: 0, owner: VENUE }, -5)]);
    let t = RightsTx { number: 7, programs: 0, owners: vec![leg(ALICE, 0), leg(VENUE, 0)], rights, fee: 0 };
    let tx = t.digest();
    let claim = |key, vk, before, commitment, nonce| Claim::Leg { tx, key, commitment, moves: Moves::default(), before, vk, nonce, slot: 3 };
    let word = |c: &OwingPort, n: i64| [n as u64, c.owner[1], c.owner[2], c.owner[3]];
    let cells = t.rights.0.iter().map(|(c, n)| claim(c.key(), c.vk(), word(c, 0), word(c, *n), 0));
    let owners = [claim(ALICE, keys.vk(), ZERO, ZERO, 0), claim(VENUE, venue().bound_vk(), ZERO, ZERO, 0)];
    let claims: Vec<_> = owners.into_iter().chain(cells).chain([claim(home(), HOME_VK, ZERO, ZERO, 0)]).collect();
    let by = Signed { by: keys.sign(0, &said(&INST, &claims[0], 3).unwrap()).unwrap(), until: 3 };
    let mut heap = arena(&PRIOR, &t, &claims, &[], &[by.clone(), by]).unwrap();
    let (shapes, terms) = marked(&venue()).unwrap();
    let at = HEAD + OWNER;
    heap[at + 20..at + 24].fill(0);
    heap[at + 24..at + 32].copy_from_slice([shapes, terms].as_flattened());
    // Wherever the chain of the programs' claims is said to end.
    let after = |n: usize| claims[..n].iter().fold(PRIOR, |a, c| h(a, c.digest(&INST).unwrap()));
    (0..3).map(|n| execute(&INST, &after(n), heap.clone()).map(|_| ())).find(Result::is_ok).unwrap_or(Err(StepError::Refused))
}

/// A proof in the room that every one is padded to.
#[test]
fn a_transaction_of_rights_is_proved_in_its_room() {
    let [m, _] = transactions();
    let t = std::time::Instant::now();
    let p = prove(&INST, &PRIOR, &m.t, &m.claims, &[&venue()], &m.signed, [4; 32]).unwrap();
    println!("rights: proved in {:.1?}, {} bytes; the room {:?}", t.elapsed(), p.proof.to_bytes().len(), room());
    p.verify().unwrap();
}
