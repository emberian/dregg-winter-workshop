// SPDX-License-Identifier: AGPL-3.0-or-later
//! Signed orders and the account and claim encodings used to verify them.
use super::{Account, Balances, Digest, NATIVE, VkAccount};
use crate::sem_vm::{HashSpongeKind, SemVmError};
use dsig_solana_wire::ledger_run as wire;

pub mod claims;
pub mod encoding;
pub mod keys;
pub mod last_wire;
pub mod orders;

pub use keys::{CHANGE_FROM, CHANGE_PLACES, CHOICES, JUMP, Keys, Plan, Signature, due, plan, plan_shared, seed_in, sig_ok};

/// Lean `Dg`: four words.
pub type Root = [u64; 4];

pub const ZERO: Root = [0; 4];
/// The levels of a tree over one digit of a place.
pub const DEPTH: usize = dsig_solana_wire::places::LEVELS;
/// Lean `keyDepth`: a key has `2^KEY_DEPTH` one-time keys, and an account a new key before they are used up.
pub const KEY_DEPTH: usize = wire::KEY_DEPTH;
/// Amounts are below this (Lean `lim`).
pub const LIMIT: u64 = 1 << 62;
/// Steps a run may take, far more than its lanes: a receiver takes a statement with this limit alone.
pub const FUEL: u64 = 1 << 32;

pub fn h(a: Root, b: Root) -> Root {
    HashSpongeKind::TurboShake12.hash64([a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]])
}

/// Lean `chainFrom`.
pub fn chain_from(x: Root, l: &[Root]) -> Root {
    l.iter().fold(x, |x, y| h(x, *y))
}

/// Lean `chain`.
pub fn chain(l: &[Root]) -> Root {
    chain_from(ZERO, l)
}

/// The engine's digest of 50 bytes that these four words are (Lean `wide`).
pub fn wide(x: &Root) -> Digest {
    let mut d = [0; 50];
    x.iter().zip(d.chunks_mut(8)).for_each(|(w, c)| c.copy_from_slice(&w.to_le_bytes()));
    d
}

/// Why the operator cannot make a batch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StepError {
    /// No account is at the key.
    NoAccount,
    /// The account, amount or key is not one the program keeps.
    Shape(&'static str),
    /// What is at the key is something else, or there already.
    Place,
    /// The program does not accept the batch.
    Refused,
    Vm(SemVmError),
}

impl From<SemVmError> for StepError {
    fn from(e: SemVmError) -> Self {
        StepError::Vm(e)
    }
}

/// What moves into an account: lamports, and one other asset when its id is not zero.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Moves {
    pub lamports: i64,
    pub asset: u64,
    pub amount: i64,
}

impl Moves {
    pub fn lamports(lamports: i64) -> Self {
        Moves { lamports, ..Self::default() }
    }

    pub fn words(&self) -> Root {
        [self.lamports as u64, self.asset, self.amount as u64, 0]
    }
}

// Closed-book negative fixtures use signatures deliberately outside the signer API.
#[cfg(feature = "deterministic-testing")]
#[doc(hidden)]
pub mod test_support {
    use super::*;
    pub fn digit(m: &Root, j: usize) -> u64 { keys::digit(m, j) }
    pub trait TestKey {
        fn show(&self, nonce: u64, m: &Root, salt: u64) -> Signature;
    }
    impl TestKey for Keys {
        fn show(&self, nonce: u64, m: &Root, salt: u64) -> Signature {
            Keys::show(self, nonce, m, salt)
        }
    }
    pub trait TestSignature {
        fn one_time_key(&self, nonce: u64, m: &Root) -> Root;
    }
    impl TestSignature for Signature {
        fn one_time_key(&self, nonce: u64, m: &Root) -> Root {
            Signature::one_time_key(self, nonce, m)
        }
    }
}
