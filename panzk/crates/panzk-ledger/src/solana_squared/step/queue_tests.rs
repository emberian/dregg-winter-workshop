// SPDX-License-Identifier: AGPL-3.0-or-later
//! What anybody can put in the queue on Solana, against the book and its room. No batch settles that leaves an entry waiting past the vault's window, so an entry
//! that no batch can take in ends the network.
use super::l1::ROOMS;
use super::{Batch, Ledger, Root, StepError, ZERO, account};
use crate::sem_vm::SemTileCounts;
use dsig_solana_wire::{bridge_vault::SETTLER, ledger_run::EMPTY_DATA};

const INST: Root = [11, 22, 33, 44];

fn key(b: &[u8; 32]) -> Root {
    std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

/// Addresses that a stranger may name and nobody meant: the vault program takes any 32 bytes.
fn addresses() -> Vec<(&'static str, Root)> {
    vec![
        ("the System program, which is also what an empty place reads as", ZERO),
        ("all ones", [u64::MAX; 4]),
        ("the instance itself", INST),
        ("whoever settles", key(&SETTLER)),
        ("an account of a key", [1, 0, 0, 0]),
        ("the digest of nothing", EMPTY_DATA),
    ]
}

fn begin() -> Ledger {
    Ledger::genesis(vec![([1, 0, 0, 0], account(&[7, 7, 7, 7], &ZERO))], &[]).unwrap()
}

/// One batch of one entry runs, leaves nothing of the entry behind, and is no larger than the room that a network's proofs have.
fn taken(what: &str, f: &dyn Fn(&mut Batch) -> Result<(), StepError>) {
    let l = begin();
    let mut b = Batch::new(INST, &l);
    f(&mut b).unwrap_or_else(|e| panic!("{what}: {e:?}"));
    let run = b.run().unwrap_or_else(|e| panic!("{what}: the book refuses it: {e:?}"));
    assert_eq!(run.statement.settled_root, b.ledger().root(), "{what}");
    assert_eq!(b.ledger().inbox, l.inbox + 1, "{what}");
    let room = ROOMS.iter().find(|r| r.0 == "open").unwrap().1.counts().unwrap();
    assert!(SemTileCounts::of(&run).fits(&room), "{what}: the room has no place for it");
}

#[test]
fn whatever_a_stranger_sends_down_is_taken_in_or_given_back() {
    let most = (1 << 62) - 1;
    for (name, to) in addresses() {
        for lamports in [1, most] {
            // `back` is the stranger's to choose too.
            for back in [ZERO, INST, key(&SETTLER)] {
                taken(&format!("{lamports} lamports for {name}"), &|b| b.deposit_back(to, lamports, back));
                taken(&format!("a message with {lamports} from {name}, given back"), &|b| b.bounce(to, lamports, back, [9; 4]));
            }
        }
        // An account comes down to an address where nothing is, and goes back where a key's account is.
        let arrives = |b: &mut Batch| match b.arrive(to, 5, ZERO, [8; 4]) {
            Err(StepError::Place) => b.send_back(to, 5, ZERO, [8; 4]),
            r => r,
        };
        taken(&format!("an account for {name}"), &arrives);
    }
}

/// A second entry for an address that the first one made, or that an account came down to, is taken as well.
#[test]
fn what_one_entry_leaves_does_not_stop_the_next() {
    for (name, to) in addresses() {
        taken_after(name, &|b| b.deposit_back(to, 1, ZERO), &|b| b.deposit_back(to, 1, ZERO));
        if to != [1, 0, 0, 0] {
            taken_after(name, &|b| b.arrive(to, 1, ZERO, [8; 4]), &|b| b.deposit_back(to, 1, ZERO));
            taken_after(name, &|b| b.arrive(to, 1, ZERO, [8; 4]), &|b| b.send_back(to, 1, ZERO, [6; 4]));
        }
    }
}

fn taken_after(name: &str, first: &dyn Fn(&mut Batch) -> Result<(), StepError>, next: &dyn Fn(&mut Batch) -> Result<(), StepError>) {
    let mut b = Batch::new(INST, &begin());
    first(&mut b).unwrap();
    next(&mut b).unwrap_or_else(|e| panic!("after one for {name}: {e:?}"));
    b.run().unwrap_or_else(|e| panic!("after one for {name}: {e:?}"));
}
