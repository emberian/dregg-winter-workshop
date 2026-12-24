// SPDX-License-Identifier: AGPL-3.0-or-later
//! A batch whose proof the program of a last proof checked (`SolanaLift.LastProof.Verifier.inCalls`).
//!
//! That program reads a statement and a proof from an account and, when its calls have found them good, leaves in an account of its own the word
//! [`CHECKED`], the name of its plan and circuit, and the statement. [`take`] makes of such an account a finished check
//! ([`super::machine`]), from which a batch settles as from any other: its flows are told, its claims shown, and the vault names the check's key.
//!
//! **The key** of such a check ([`key`]) is a digest of the program, of the circuit's name, and of the words of the statement that no
//! proof may choose ([`super::machine::varies`]). So a vault settles by a last proof only if whoever opened it named that
//! program, that circuit and those words, and [`take`] need trust nothing: an account of any other program, or with another run's outcome, makes a check
//! under a key that no vault names.
//!
//! **What an accepted last proof says is what its circuit says**, and the key names the circuit. That of a room's whole check (the runs, the claim
//! batch, every hash of the transcript and the trees, and the opening) says that the batch's proof is one its verifier accepts
//! (`PanZk.Zkvm.TransparentOpeningAcceptedQueries.accepted_verifier`, with what it takes as given). Of any other circuit it says nothing of a batch, and a
//! vault that names its key has its committee's word and no more. The program has these instructions only when it is built with the feature `last-proof`.

use super::machine::{CHECK_MAGIC, DONE, STATEMENT_WORDS, bytes, c, varies};
use super::settle;
use crate::keccak::{Digest, Keccak256Oracle};

/// Make an account for a statement and proof, write into it, close it; and make a check of what the other program says of them.
pub const PROOF_OPEN: u8 = 96;
pub const PROOF_WRITE: u8 = 97;
pub const PROOF_CLOSE: u8 = 98;
pub const TAKE: u8 = 100;
/// Whether all of it is written.
pub const PROOF_WHOLE: u8 = 99;

// The account of a statement and proof. The other program reads it from `P_STATEMENT` on and lets the bytes before be its owner's.
pub const PROOF_MAGIC: &[u8; 8] = b"SSQLASTP";
pub const P_PAYER: usize = 8;
/// What the payer calls it, and a bit for each piece that is there ([`super::pieces`]).
pub const P_ID: usize = 40;
pub const P_MARKS: usize = 48;
pub const P_STATEMENT: usize = 64;

/// Words of a statement of that program. A batch's are the first [`STATEMENT_WORDS`], and the rest are zero.
pub const WORDS: usize = 39;

// The account in which the program says what it checked.
pub const S_NAME: usize = 8;
pub const S_PROOF: usize = 40;
/// SHA-256 of the first account from [`P_STATEMENT`] on.
pub const S_DIGEST: usize = 72;
pub const S_OPENER: usize = 104;
pub const S_STATEMENT: usize = 136;
/// The work of the first call follows.
pub const S_WORK: usize = S_STATEMENT + 8 * WORDS;
/// Its first word: the first of its calls has run and the second is next, or all have run; zero before.
pub const BEGUN: u64 = 1;
pub const CHECKED: u64 = 2;

/// Words of the check that [`take`] makes.
pub const CHECK_WORDS: usize = c::LEN + STATEMENT_WORDS + settle::WORDS;

const TAG: &[u8; 8] = b"SSQLAST1";
/// The words of a batch's statement that its key has.
const FIXED: usize = 5;

/// The key of the checks that `program` makes of the circuit named `circuit`, for statements like `statement`.
pub fn key(h: &impl Keccak256Oracle, program: &[u8; 32], circuit: &[u8; 32], statement: &[u64; STATEMENT_WORDS]) -> Digest {
    let mut fixed = [0; FIXED];
    let which = (0..STATEMENT_WORDS).filter(|i| !varies(*i, STATEMENT_WORDS));
    fixed.iter_mut().zip(which).for_each(|(f, i)| *f = statement[i]);
    h.keccak256_slices(&[TAG, program, circuit, bytes(&fixed)])
}

fn word(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().expect("8 bytes"))
}

/// Make of `state`, an account of `program` that `payer` opened, a finished check in `check`, which is zero. `None` when it does not say that a batch's
/// statement was checked. Whoever carried a check is paid for it, so it is the opener's alone to take.
pub fn take(h: &impl Keccak256Oracle, program: &[u8; 32], state: &[u8], payer: &[u8; 32], check: &mut [u64]) -> Option<()> {
    if state.len() < S_WORK || word(state, 0) != CHECKED || &state[S_OPENER..S_STATEMENT] != payer {
        return None;
    }
    let said: [u64; WORDS] = core::array::from_fn(|i| word(state, S_STATEMENT + 8 * i));
    let (batch, rest) = said.split_first_chunk::<STATEMENT_WORDS>().expect("fewer words than the statement's");
    if rest.iter().any(|w| *w != 0) || check.len() != CHECK_WORDS || check.iter().any(|w| *w != 0) {
        return None;
    }
    let circuit = state[S_NAME..S_PROOF].try_into().expect("a name");
    let words = |d: &[u8; 32]| -> [u64; 4] { core::array::from_fn(|i| word(d, 8 * i)) };
    check[c::PAYER..c::KEY].copy_from_slice(&words(payer));
    check[c::KEY..c::PHASE].copy_from_slice(&words(&key(h, program, circuit, batch)));
    check[c::PHASE] = DONE;
    check[c::LEN..c::LEN + STATEMENT_WORDS].copy_from_slice(batch);
    check[c::MAGIC] = CHECK_MAGIC;
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak::HostKeccak256 as H;

    const PROGRAM: [u8; 32] = [3; 32];
    const PAYER: [u8; 32] = [4; 32];

    fn state(words: &[u64; WORDS]) -> [u8; S_WORK] {
        let mut s = [0; S_WORK];
        s[..8].copy_from_slice(&CHECKED.to_le_bytes());
        s[S_NAME..S_PROOF].copy_from_slice(&[5; 32]);
        s[S_OPENER..S_STATEMENT].copy_from_slice(&PAYER);
        s[S_STATEMENT..].copy_from_slice(bytes(words));
        s
    }

    fn statement() -> [u64; WORDS] {
        core::array::from_fn(|i| if i < STATEMENT_WORDS { 100 + i as u64 } else { 0 })
    }

    fn taken(program: &[u8; 32], s: &[u8]) -> Option<[u64; CHECK_WORDS]> {
        let mut check = [0; CHECK_WORDS];
        take(&H, program, s, &PAYER, &mut check).map(|()| check)
    }

    #[test]
    fn a_check_has_the_statement_and_a_key_of_who_checked_it() {
        let good = taken(&PROGRAM, &state(&statement())).unwrap();
        assert_eq!(good[c::LEN..c::LEN + STATEMENT_WORDS], statement()[..STATEMENT_WORDS]);
        assert_eq!((good[c::MAGIC], good[c::PHASE]), (CHECK_MAGIC, DONE));
        let key = |c: [u64; CHECK_WORDS]| -> [u64; 4] { c[c::KEY..c::PHASE].try_into().unwrap() };
        // Another program, another circuit.
        assert_ne!(key(taken(&[7; 32], &state(&statement())).unwrap()), key(good));
        let mut s = state(&statement());
        s[S_NAME] ^= 1;
        assert_ne!(key(taken(&PROGRAM, &s).unwrap()), key(good));
        // A word that a proof may not choose makes another key; one that is the batch's does not.
        for i in 0..STATEMENT_WORDS {
            let mut w = statement();
            w[i] ^= 1;
            assert_eq!(key(taken(&PROGRAM, &state(&w)).unwrap()) == key(good), varies(i, STATEMENT_WORDS), "word {i}");
        }
    }

    #[test]
    fn what_is_not_checked_is_not_taken() {
        let good = state(&statement());
        for phase in [0, BEGUN, 3] {
            let mut s = good;
            s[0] = phase as u8;
            assert!(taken(&PROGRAM, &s).is_none(), "{phase}");
        }
        let mut s = good;
        s[S_OPENER] ^= 1;
        assert!(taken(&PROGRAM, &s).is_none(), "another opened it");
        let mut w = statement();
        w[STATEMENT_WORDS] = 1;
        assert!(taken(&PROGRAM, &state(&w)).is_none(), "a statement of more words than a batch's");
        assert!(taken(&PROGRAM, &good[..S_WORK - 1]).is_none());
        let mut used = [0; CHECK_WORDS];
        used[CHECK_WORDS - 1] = 1;
        assert!(take(&H, &PROGRAM, &good, &PAYER, &mut used).is_none(), "an account that was used");
        assert!(take(&H, &PROGRAM, &good, &PAYER, &mut [0; CHECK_WORDS + 1]).is_none());
    }
}
