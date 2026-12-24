// SPDX-License-Identifier: AGPL-3.0-or-later
//! The accounts of keys that leave a frozen vault (Lean `SolanaLift.Vault.OutKeys`, `OutFrozen`), each by what its kind of key asks.
//!
//! They have no proof yet, so they are in the node's program alone (`super::node`).
use super::*;
use dsig_field::keccak::digest50_framed;
use dsig_solana_wire::bridge_vault::*;
use dsig_solana_wire::claim_run::{book_vk, bytes, dg};
use dsig_solana_wire::crossing::{PORT_SEED, name_along};
use dsig_solana_wire::ledger_run::{Dg, EMPTY_DATA, ZERO, wide};
use dsig_solana_wire::vault_floor::Circuit;
use dsig_solana_wire::semvm::machine::{CHECK_MAGIC, DONE, STATEMENT_WORDS, c};
use dsig_solana_wire::wind_out::{MAX_WAY, OWNER, PROVED, RUNS, SELF, SIGNER, TREASURY, Unmade, Went, consent, exit_leg, release};

pub const HELD: u64 = 5_000_000;
/// What whoever is paid has before, for a treasury's update is less than an account costs.
const THERE: u64 = 1_000_000;
/// The account's address in the ledger, where no unmade one is meant.
pub const KEY: Dg = [0x0102_0304_0506_0708, 2, 3, 4];

pub fn holder() -> Keypair {
    Keypair::new_from_array([21; 32])
}
pub fn home() -> Address {
    Address::new_from_array([0xAA; 32])
}
fn short(d: [u8; 50]) -> Dg {
    dg(&d[..32])
}
fn vk(label: &str, parts: &[&[u8]]) -> Dg {
    short(digest50_framed(label.as_bytes(), &[parts, &[holder().pubkey().as_ref()]].concat()))
}
fn cell(v: u64) -> Dg {
    short(digest50_framed(b"solana-squared.cell/v1", &[&v.to_le_bytes()]))
}

/// A program with every command and every way to join two values: from 7 it comes to 45.
pub fn program() -> Vec<u8> {
    let lit = |n: u64| [&[1][..], &n.to_le_bytes()].concat();
    let reg = |r: u8| vec![0, r];
    let bin = |op: u8, x: Vec<u8>, y: Vec<u8>| [vec![op], x, y].concat();
    let set = |r: u8, x: Vec<u8>| [vec![1, r], x].concat();
    let then = |x: Vec<u8>, y: Vec<u8>| [vec![2], x, y].concat();
    // r1 := 5; 3 times { r0 := r0 + r1; r1 := r1 }; if r0 <= 22 { r2 := r0 * 2 } else { 9 <= 1 }; r2 <= 44; 1 - r2 + r2 + 1.
    let body = then(set(0, bin(2, reg(0), reg(1))), vec![0]);
    let branch = [vec![3], reg(0), lit(22), set(2, bin(3, reg(0), lit(2))), [vec![4], lit(9), lit(1)].concat()].concat();
    let all = then(set(1, lit(5)), then([vec![5], lit(3), body].concat(), then(branch, [vec![4], reg(2), lit(44)].concat())));
    [all, bin(2, bin(4, lit(1), reg(2)), bin(2, reg(2), lit(1)))].concat()
}

/// Two rows of `w = 3 v` and `in + w = out`.
pub fn circuit() -> Vec<u8> {
    let wire = |k: u8, n: u64| [&[k][..], &n.to_le_bytes()].concat();
    let gate = |mul: u8, w: [Vec<u8>; 3]| [vec![mul], w.concat()].concat();
    [2u64.to_le_bytes().to_vec(), gate(1, [wire(2, 0), wire(3, 3), wire(2, 1)]), gate(0, [wire(0, 0), wire(2, 1), wire(1, 0)])].concat()
}
/// Its wires where the first row adds `3 a` and the second `3 b`.
fn wires(from: u64, a: u64, b: u64) -> Vec<u8> {
    [&[2][..], &[a, 3 * a, from + 3 * a, b, 3 * b, from + 3 * (a + b)].map(u64::to_le_bytes).concat()].concat()
}

const PROG: [u8; 50] = [0x31; 50];
const CIRCUIT: [u8; 50] = [0x32; 50];
const FLOOR: [u8; 50] = [0x33; 50];
const COUNT: u64 = 1_000;

/// What an account of the kind `by` is under, its tag and its first commitment, and what its holder shows after the number of the signature's instruction, of `paid` before.
pub fn kind(by: u8, paid: u64) -> (Dg, u64, Dg, Vec<u8>) {
    let p = digest50_framed(b"panzk.vk-refine.program", &[&program()]);
    let code = circuit();
    let c = Circuit::read(&code).unwrap().digest();
    match by {
        SIGNER => (vk("solana-squared.vk.signer/v1", &[]), 5, [8; 4], vec![]),
        OWNER => (vk("solana-squared.vk.program/v1", &[&PROG, &CIRCUIT]), 5, [8; 4], [PROG, CIRCUIT].concat()),
        RUNS => (vk("solana-squared.vk.program/v1", &[&p, &CIRCUIT]), 6, cell(7), [&CIRCUIT[..], &7u64.to_le_bytes(), &program()].concat()),
        _ => {
            let shown = [&FLOOR[..], &COUNT.to_le_bytes(), &30u64.to_le_bytes(), &(code.len() as u16).to_le_bytes(), &code, &wires(COUNT + paid, 4, 6)].concat();
            (vk("solana-squared.vk.vault/v1", &[&FLOOR, &c]), 6, cell(COUNT), shown)
        }
    }
}
/// What it signs, for the ledger with the name `name`.
pub fn said(by: u8, name: &[u8; 32], key: &Dg, paid: u64) -> [u8; 50] {
    let to = home();
    wide(&if by == TREASURY { release(name, key, to.as_array(), COUNT + paid, COUNT + paid + 30) } else { consent(name, key, to.as_array()) })
}

pub type Call = (Vec<Instruction>, Vec<AccountMeta>, Vec<u8>);

pub fn went(b: &Both, key: &Dg) -> Address {
    at(&[WENT_SEED, b.vault.as_ref(), &(key[0] as u32).to_le_bytes()])
}
pub fn places(name: &[u8], key: &Dg) -> Address {
    at(&[ESCAPE_SEED, name, &(key[0] as u32 >> ESCAPE_BITS).to_le_bytes()])
}
pub fn frozen(state: &[u8; 50]) -> Both {
    let mut b = node::both();
    crossing::settled_at(&mut b, state, HELD);
    b.vault_put(V_FROZEN, &[1]);
    b.put(home(), SYSTEM, THERE, vec![]);
    b
}

/// An account under a key of the kind `by` leaves, of which `paid` left before.
pub fn leaving(by_: u8, paid: u64) -> (Both, Call) {
    let (vk, tag, cm, shown) = kind(by_, paid);
    let (state, opening) = crossing::state_of(1, &[[KEY, vk, [tag, 9, 0, 0], if tag == 6 { [6; 4] } else { ZERO }, cm, [2, HELD, 0, 0]]]);
    let mut b = frozen(&state);
    let record = went(&b, &KEY);
    if paid != 0 {
        b.put(record, PROGRAM, 10_000_000, [&WENT_SEED[..], &Went { paid, shown: 3, ..Default::default() }.bytes()].concat());
    }
    let m = said(by_, b.vault.as_array(), &KEY, paid);
    let accounts = vec![by(b.payer.pubkey()), rw(b.vault), rw(record), rw(home()), ro(SYSTEM), ro(sealed::INSTRUCTIONS)];
    (b, (vec![sealed::signed(&[&holder()], &m)], accounts, [&[ESCAPE, by_][..], &opening[0], &[1], &shown].concat()))
}

/// Lamports that wait at the address of an account of such a key.
pub fn waiting(by_: u8) -> (Both, Call) {
    let (vk, tag, commitment, shown) = kind(by_, 0);
    let of = Unmade { vk, floor: (tag == 6).then_some([6; 4]), commitment, number: 11 };
    let key = of.address();
    let (state, opening) = crossing::state_of(1, &[[key, EMPTY_DATA, [1, HELD, 0, 0], ZERO, ZERO, ZERO]]);
    let b = frozen(&state);
    let m = said(by_, b.vault.as_array(), &key, 0);
    let accounts = vec![by(b.payer.pubkey()), rw(b.vault), rw(places(b.vault.as_ref(), &key)), rw(went(&b, &key)), rw(home()), ro(SYSTEM), ro(sealed::INSTRUCTIONS)];
    (b, (vec![sealed::signed(&[&holder()], &m)], accounts, [&[ESCAPE_UNMADE, by_][..], &opening[0], &of.bytes(), &[1], &shown].concat()))
}

/// The account of a ledger below that has the one it lies in, `n` ledgers down.
pub fn child(n: usize) -> Dg {
    [77 + n as u64, 5, 5, 5]
}

/// An account `deep` ledgers down, which the vault's ledger has something in when `by_` is [`SELF`]. When `moved`, the first ledger was paid something and went on since the freeze, and each other, and the account, was paid
/// something: 21 of what it has.
pub fn below(by_: u8, moved: bool, deep: usize) -> (Both, Call) {
    let paid = if moved { 21 } else { 0 };
    let record = if by_ == SELF {
        [dg(home().as_ref()), EMPTY_DATA, [1, HELD, 0, 0], ZERO, ZERO, ZERO]
    } else {
        let (vk, tag, cm, _) = kind(by_, paid);
        [KEY, vk, [tag, 9, 0, 0], if tag == 6 { [6; 4] } else { ZERO }, cm, [2, HELD, 0, 0]]
    };
    let (mut state, opening) = crossing::state_of(6, &[record]);
    let mut held = [&6u64.to_le_bytes()[..], &[by_], &opening[0]].concat();
    let mut stands = ZERO;
    for n in (0..deep).rev() {
        stands = dg(&state[..32]);
        let inbox = if n == 0 { 1 } else { 5 };
        let (s, o) = crossing::state_of(inbox, &[[child(n), [7; 4], [5, 3, 0, 0], ZERO, if moved && n == 0 { [8; 4] } else { stands }, [1, HELD + 9, 0, 0]]]);
        state = s;
        held = [if n == 0 { vec![deep as u8] } else { inbox.to_le_bytes().to_vec() }, o[0].clone(), held].concat();
    }
    if by_ != SELF {
        held.push(1);
        held.extend(kind(by_, paid).3);
    }
    let mut b = frozen(&state);
    b.vault_put(V_TAKEN, &(2 * HELD).to_le_bytes());
    let mut way: Vec<[u8; 32]> = (0..deep).map(|n| *bytes(&child(n))).collect();
    let name = name_along(b.vault.as_array(), &way);
    way.push(*bytes(&record[0]));
    let mut records = vec![went(&b, &child(0))];
    records.extend((2..=way.len()).map(|n| at(&[PORT_SEED, b.vault.as_ref(), &name_along(b.vault.as_array(), &way[..n])])));
    if moved {
        b.put(records[0], PROGRAM, 10_000_000, [&WENT_SEED[..], &Went { paid: 9, legs: 1, commitment: stands, shown: 0 }.bytes()].concat());
        records[1..].iter().for_each(|r| b.put(*r, PROGRAM, 10_000_000, [&PORT_SEED[..], &paid.to_le_bytes()].concat()));
    }
    let from = Address::new_from_array([0xBB; 32]);
    b.put(from, SYSTEM, 100_000_000, held.clone());
    let mut accounts = vec![by(b.payer.pubkey()), rw(b.vault), rw(home()), ro(SYSTEM), ro(from)];
    accounts.extend(records.into_iter().map(rw));
    let mut signed = vec![];
    if by_ != SELF {
        accounts.push(ro(sealed::INSTRUCTIONS));
        signed.push(sealed::signed(&[&holder()], &said(by_, &name, &KEY, paid)));
    }
    (b, (signed, accounts, [&[ESCAPE_BELOW, 1][..], &0u32.to_le_bytes(), &(held.len() as u32).to_le_bytes()].concat()))
}

const CHECK: Address = Address::new_from_array([0xBC; 32]);
const BOOK: [u8; 32] = [0x44; 32];

/// The next leg by a proof of an account that `before` left: `n` lamports, for the slot `at`, to the commitment `after`.
fn leg(b: &mut Both, opening: &[u8], before: &Went, n: u64, at: u64, after: Dg) -> Call {
    let vk = book_vk(&BOOK);
    let mut w = vec![0u64; c::LEN + STATEMENT_WORDS];
    (w[c::MAGIC], w[c::PHASE]) = (CHECK_MAGIC, DONE);
    w[c::KEY..c::PHASE].copy_from_slice(&dg(&BOOK));
    // The account's nonce is 9, and the settled ledger's slot 5, when Solana's was 0.
    let of = exit_leg(b.vault.as_array(), &KEY, &vk, home().as_array(), &before.stands(&[8; 4]), &after, n, 9 + before.legs, 5 + at);
    w[c::LEN + 4..c::LEN + 8].copy_from_slice(&of);
    b.put(CHECK, PROGRAM, 10_000_000, w.iter().flat_map(|x| x.to_le_bytes()).collect());
    let record = went(b, &KEY);
    let accounts = vec![by(b.payer.pubkey()), rw(b.vault), rw(record), rw(home()), ro(SYSTEM), ro(CHECK)];
    (vec![], accounts, [&[ESCAPE, PROVED][..], opening, bytes(&after), &n.to_le_bytes(), &at.to_le_bytes()].concat())
}

fn under_a_book() -> (Both, Vec<u8>) {
    let (state, opening) = crossing::state_of(1, &[[KEY, book_vk(&BOOK), [5, 9, 0, 0], ZERO, [8; 4], [2, HELD, 0, 0]]]);
    (frozen(&state), opening[0].clone())
}

/// An account that had a leg, and has its second.
pub fn proving() -> (Both, Call) {
    let (mut b, opening) = under_a_book();
    let before = Went { paid: 7, legs: 1, commitment: [3; 4], shown: 0 };
    let record = went(&b, &KEY);
    b.put(record, PROGRAM, 10_000_000, [&WENT_SEED[..], &before.bytes()].concat());
    let call = leg(&mut b, &opening, &before, 1_000, 60, [2; 4]);
    (b, call)
}

#[test]
fn an_account_under_a_book_goes_on_by_proofs() {
    let (mut b, opening) = under_a_book();
    let first = leg(&mut b, &opening, &Went::default(), 2_000_000, 50, [2; 4]);
    send(&mut b, &first).unwrap();
    assert_eq!(send(&mut b, &first), Err(Some(768)), "it stands elsewhere now");
    let one = Went { paid: 2_000_000, legs: 1, commitment: [2; 4], shown: 0 };
    let late = leg(&mut b, &opening, &one, 1, 101, [3; 4]);
    assert_eq!(send(&mut b, &late), Err(Some(764)), "a slot to come");
    let more = leg(&mut b, &opening, &one, HELD, 60, [3; 4]);
    assert_eq!(send(&mut b, &more), Err(Some(766)), "more than it has");
    // One that releases nothing, and then the rest.
    let still = leg(&mut b, &opening, &one, 0, 60, [3; 4]);
    send(&mut b, &still).unwrap();
    let rest = leg(&mut b, &opening, &Went { legs: 2, commitment: [3; 4], ..one }, HELD - 2_000_000, 100, [4; 4]);
    send(&mut b, &rest).unwrap();
    assert_eq!((has(&b), life::of_vault(&b, V_ESCAPED)), (HELD, HELD));
}

fn send(b: &mut Both, c: &Call) -> Result<u64, Option<u64>> {
    b.send(&c.0, c.1.clone(), c.2.clone(), &[])
}
pub fn has(b: &Both) -> u64 {
    b.get(&home()).lamports - THERE
}

#[test]
fn an_account_of_a_key_leaves_by_its_kind() {
    for by_ in [SIGNER, OWNER, RUNS, TREASURY] {
        for paid in [0, 21] {
            let (mut b, c) = leaving(by_, paid);
            let of = if by_ == TREASURY { 30 } else { HELD - paid };
            // Another's signature, and one of something else.
            for m in [said(by_, &[1; 32], &KEY, paid), said(by_, b.vault.as_array(), &[1; 4], paid)] {
                let other = (vec![sealed::signed(&[&holder()], &m)], c.1.clone(), c.2.clone());
                assert_eq!(send(&mut b, &other), Err(Some(707)), "{by_}");
            }
            let m = said(by_, b.vault.as_array(), &KEY, paid);
            let two = (vec![sealed::signed(&[&sealed::alice()], &m)], c.1.clone(), c.2.clone());
            assert_eq!(send(&mut b, &two), Err(Some(707)), "{by_}");
            // Beside another's it is found.
            let both = (vec![sealed::signed(&[&sealed::alice(), &holder()], &m)], c.1.clone(), c.2.clone());
            send(&mut b, &both).unwrap();
            assert_eq!((has(&b), life::of_vault(&b, V_ESCAPED)), (of, of));
            assert!(send(&mut b, &c).is_err(), "once");
        }
    }
}

#[test]
fn what_waits_for_a_key_leaves_as_its_account_would() {
    for by_ in [SIGNER, OWNER, RUNS, TREASURY] {
        let (mut b, c) = waiting(by_);
        let mut other = c.clone();
        other.2[2 + 1312 + 97] ^= 1;
        assert_eq!(send(&mut b, &other), Err(Some(777)));
        send(&mut b, &c).unwrap();
        assert_eq!(has(&b), if by_ == TREASURY { 30 } else { HELD });
        assert!(send(&mut b, &c).is_err(), "once");
    }
}

#[test]
fn an_account_below_leaves_out_of_what_is_held_for_the_ledgers_it_lies_in() {
    for by_ in [SELF, SIGNER, OWNER, RUNS, TREASURY] {
        for (moved, deep) in [(false, 1), (true, 1), (true, 2), (false, MAX_WAY)] {
            let (mut b, c) = below(by_, moved, deep);
            let units = send(&mut b, &c).unwrap_or_else(|e| panic!("kind {by_}, {deep} deep, moved {moved}: {e:?}"));
            let paid = if moved { 21 } else { 0 };
            assert_eq!(has(&b), if by_ == TREASURY { 30 } else { HELD - paid });
            // It is counted at each ledger that it lies in, and at the account.
            for r in &c.1[6..6 + deep] {
                assert_eq!(b.get(&r.pubkey).data[8..], (paid + has(&b)).to_le_bytes());
            }
            assert!(send(&mut b, &c).is_err(), "once");
            println!("an account of kind {by_}, {deep} ledgers down: {units} units");
        }
    }
}

/// A ledger inside another is an account of it, whose holder may take all of it: what is in it is paid out of the same lamports, and nobody has them twice. In either order.
#[test]
fn a_ledger_is_paid_whole_or_through_what_is_in_it() {
    for whole_first in [true, false] {
        // Alice's account, two ledgers down, and the ledger it is in, which is under a key of the same holder.
        let (vk, _, cm, shown) = kind(SIGNER, 0);
        let (inner, o2) = crossing::state_of(6, &[[KEY, vk, [5, 9, 0, 0], ZERO, cm, [2, HELD, 0, 0]]]);
        let (middle, o1) = crossing::state_of(5, &[[child(1), vk, [5, 3, 0, 0], ZERO, dg(&inner[..32]), [1, HELD, 0, 0]]]);
        // The first ledger has as much again, which is somebody else's.
        let (state, o0) = crossing::state_of(1, &[[child(0), [7; 4], [5, 3, 0, 0], ZERO, dg(&middle[..32]), [1, 2 * HELD, 0, 0]]]);
        let mut b = frozen(&state);
        b.vault_put(V_TAKEN, &(2 * HELD).to_le_bytes());
        let way = [child(0), child(1), KEY].map(|k| *bytes(&k));
        let name = |n: usize| name_along(b.vault.as_array(), &way[..n]);
        let record = |n: usize| at(&[PORT_SEED, b.vault.as_ref(), &name(n)]);
        let from = [Address::new_from_array([0xB1; 32]), Address::new_from_array([0xB2; 32])];
        let whole = [&[1][..], &o0[0], &5u64.to_le_bytes(), &[SIGNER], &o1[0], &[1], &shown].concat();
        let through = [&[2][..], &o0[0], &5u64.to_le_bytes(), &o1[0], &6u64.to_le_bytes(), &[SIGNER], &o2[0], &[1], &shown].concat();
        let call = |i: usize, held: &[u8], records: &[Address], m: [u8; 50]| -> Call {
            let mut accounts = vec![by(b.payer.pubkey()), rw(b.vault), rw(home()), ro(SYSTEM), ro(from[i]), rw(went(&b, &child(0)))];
            accounts.extend(records.iter().map(|r| rw(*r)));
            accounts.push(ro(sealed::INSTRUCTIONS));
            (vec![sealed::signed(&[&holder()], &m)], accounts, [&[ESCAPE_BELOW, 1][..], &0u32.to_le_bytes(), &(held.len() as u32).to_le_bytes()].concat())
        };
        let calls = [call(0, &whole, &[record(2)], said(SIGNER, &name(1), &child(1), 0)), call(1, &through, &[record(2), record(3)], said(SIGNER, &name(2), &KEY, 0))];
        b.put(from[0], SYSTEM, 100_000_000, whole);
        b.put(from[1], SYSTEM, 100_000_000, through);
        let (first, second) = if whole_first { (0, 1) } else { (1, 0) };
        send(&mut b, &calls[first]).unwrap();
        assert!(send(&mut b, &calls[second]).is_err(), "the same lamports again, whole first: {whole_first}");
        assert_eq!((has(&b), life::of_vault(&b, V_ESCAPED)), (HELD, HELD));
    }
}

/// Each with one or two things about it changed ([`mutants`]).
mod each {
    use super::*;
    use crate::mutants::{Case, mutants};

    fn out((b, (before, accounts, data)): (Both, Call), from: Option<usize>) -> Case {
        Case { before, accounts, data, signers: vec![], from, b }
    }
    fn a_key_leaving() -> Case {
        out(leaving(OWNER, 21), None)
    }
    fn a_leg_by_a_proof() -> Case {
        out(proving(), None)
    }
    fn a_program_leaving() -> Case {
        out(leaving(RUNS, 0), None)
    }
    fn a_treasury_leaving() -> Case {
        out(leaving(TREASURY, 21), None)
    }
    fn what_waits_leaving() -> Case {
        out(waiting(SIGNER), None)
    }
    fn a_treasury_waiting() -> Case {
        out(waiting(TREASURY), None)
    }
    fn leaving_from_below() -> Case {
        out(below(RUNS, true, 1), Some(4))
    }
    fn leaving_from_two_ledgers_down() -> Case {
        out(below(SIGNER, true, 2), Some(4))
    }
    fn lamports_from_below() -> Case {
        out(below(SELF, true, 1), Some(4))
    }

    #[test]
    fn a_change_is_taken_by_both_or_neither() {
        for (name, make) in [
            ("a_key_leaving", a_key_leaving as fn() -> Case), ("a_leg_by_a_proof", a_leg_by_a_proof), ("a_program_leaving", a_program_leaving), ("a_treasury_leaving", a_treasury_leaving),
            ("what_waits_leaving", what_waits_leaving), ("a_treasury_waiting", a_treasury_waiting), ("leaving_from_below", leaving_from_below),
            ("leaving_from_two_ledgers_down", leaving_from_two_ledgers_down), ("lamports_from_below", lamports_from_below),
        ] {
            mutants(name, make, 700);
        }
    }
}
