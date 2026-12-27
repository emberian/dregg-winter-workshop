// SPDX-License-Identifier: AGPL-3.0-or-later
//! Committee decisions and the data they certify.
use dregg_authmesh::digest50;
pub use dregg_authmesh::Digest50 as Digest;

pub mod accountable_liveness;
pub mod aurora_dealerless_trio;
pub mod batch;
pub mod blind_seq;
pub mod economics;
#[doc(hidden)]
pub mod dealer;
#[doc(hidden)]
pub mod tape;
pub mod flow_curve;
pub mod flow_handover;
pub mod flow_keeper;
pub mod flow_share_proof;
pub mod flow_zero_leak;
pub mod operator;
pub mod pq_wallet;
pub mod round_layer;
pub mod slot_encrypt;
pub mod venue_superposition;

pub mod evidence {
    pub type Address = [u8; 32];
}

/// Why the kernel refuses an action.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    /// The action touches no account, or leaves out one its transaction names; or the transaction's message
    /// was not given.
    NotItsAccounts,
    /// The transaction was done before.
    Done,
    /// The evidence for the writes does not verify.
    Evidence,
    /// A write to or of a [`VkAccount`], or of a mint the ledger may not have.
    Write,
    /// No [`VkAccount`] is at the leg's or upgrade's address.
    NoSuchKeyAccount,
    /// The proof under the account's key does not verify.
    Leg,
    /// An account's port would go below zero.
    Port,
    /// What the action moves does not add up to nothing.
    Unbalanced,
    /// The vault above does not hold what would leave.
    Vault,
    /// The address is taken.
    Taken,
    NotRegistered,
    Handover,
    /// The key was not shown to refine the account's floor.
    Floor,
    /// There is no such deposit next, or no account can take it, or one can that is to be paid back.
    Deposit,
    /// An amount leaves 64 bits.
    Amount,
    /// The verifier was not given the part of the state the action needs.
    NotWitnessed,
}
