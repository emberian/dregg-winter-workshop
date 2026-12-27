// SPDX-License-Identifier: AGPL-3.0-or-later
//! The parts of `panzk_zkvm::solana_squared` a wallet runs. [`operator`], [`qwen_gate`] and [`guarded_wallet`] are that crate's files. The
//! rest is the names those take from it, and the digests of what an account's holder signs; `panzk-zkvm`'s test
//! `solana_squared_wallet_ext` holds each of these against the receiver's.

use dsig_field::keccak::digest50_framed as digest50;

#[path = "../../../../../panzk/crates/panzk-sequencing/src/solana_squared/operator.rs"]
#[allow(dead_code)]
pub mod operator;
#[path = "../../../../../panzk/crates/panzk-ledger/src/solana_squared/qwen_gate.rs"]
// The wallet has no screen to know, so what comes after one is never reached.
#[allow(dead_code, unreachable_code, unused_variables)]
pub mod qwen_gate;

#[path = "../../../../../panzk/crates/panzk-ledger/src/solana_squared/guarded_wallet.rs"]
#[allow(dead_code)]
pub mod guarded_wallet;

#[path = "../../../../../panzk/crates/panzk-notes/src/solana_squared/global_nullifiers.rs"]
#[allow(dead_code)]
pub mod global_nullifiers;

#[path = "../../../../../panzk/crates/panzk-sequencing/src/solana_squared/flow_curve.rs"]
#[allow(dead_code)]
pub mod flow_curve;
#[path = "../../../../../panzk/crates/panzk-sequencing/src/solana_squared/flow_keeper.rs"]
#[allow(dead_code)]
pub mod flow_keeper;

/// Notes, offers and spends of a shielded account.
#[path = "../../../../../panzk/crates/panzk-notes/src/solana_squared/shielded_note.rs"]
#[allow(dead_code)]
pub mod shielded_note;

/// The terms by which lamports of a note leave for a payment on an EVM chain, and the account that holds them until then.
#[path = "../../../../../panzk/crates/panzk-ledger/src/solana_squared/reverse_terms.rs"]
#[allow(dead_code)]
pub mod reverse_terms;

/// What a market of claims comes to, as a function of the states of ledgers and chains.
#[path = "../../../../../panzk/crates/panzk-contracts/src/solana_squared/market_rule.rs"]
#[allow(dead_code)]
pub mod market_rule;
/// Programs over the claims of several markets.
#[path = "../../../../../panzk/crates/panzk-ledger/src/solana_squared/portfolio.rs"]
#[allow(dead_code)]
pub mod portfolio;
/// Markets of claims: their keys, their legs' notes and what a spend of those is of.
#[path = "../../../../../panzk/crates/panzk-ledger/src/solana_squared/partition_key.rs"]
#[allow(dead_code)]
pub mod partition_key;
/// The hall where those legs trade.
#[path = "../../../../../panzk/crates/panzk-ledger/src/solana_squared/partition_hall.rs"]
#[allow(dead_code)]
pub mod partition_hall;
/// A piece of the studio as its holder has it.
#[path = "../../../../../panzk/crates/panzk-ledger/src/solana_squared/collection/held.rs"]
#[allow(dead_code)]
pub mod held;
/// Credentials as their holder keeps them, and what the prover on this device is given.
#[path = "../../../../../panzk/crates/panzk-notes/src/solana_squared/credentials/held.rs"]
#[allow(dead_code)]
pub mod credentials;

/// Orders that are sealed to whoever makes a round's batch, their prices, and the encryption: a sender's side.
#[path = "../../../../../panzk/crates/panzk-sequencing/src/solana_squared/blind_seq/order.rs"]
#[allow(dead_code)]
pub mod sealed_order;
#[path = "../../../../../panzk/crates/panzk-sequencing/src/solana_squared/economics/price.rs"]
#[allow(dead_code)]
pub mod price;
#[path = "../../../../../panzk/crates/panzk-sequencing/src/solana_squared/slot_encrypt.rs"]
#[allow(dead_code, unused_imports)]
pub mod slot_encrypt;
use evidence::Address;

/// One-time keys, and what that file takes from beside it.
#[path = "../../../../../panzk/crates/panzk-orders/src/solana_squared/step/keys.rs"]
mod one_time;
use step::{KEY_DEPTH, Root};
fn h(a: Root, b: Root) -> Root {
    dsig_solana_wire::ledger_run::compress(&a, &b)
}

pub type Digest = [u8; 50];
pub type Key = Digest;
pub type Asset = u64;
pub const NATIVE: Asset = 0;

/// What of a leg `guarded_wallet`'s receiver looks at.
pub struct LegStatement {
    pub slot: u64,
    pub before: Digest,
    pub after: Digest,
    pub deltas: Vec<Delta>,
}
pub struct Delta {
    pub delta: i64,
}

pub fn solana_key(address: &[u8; 32]) -> Digest {
    let mut k = [0; 50];
    k[..32].copy_from_slice(address);
    k
}

pub mod evidence {
    pub type Address = [u8; 32];
}

pub mod pq_wallet {
    use super::{Digest, digest50};

    /// The FIPS 204 context string of every wallet signature.
    pub const WALLET_CTX: &[u8] = b"dregg/pq-wallet/v1";

    /// The digest a device's key goes by.
    pub fn device_digest(pk: &[u8]) -> Digest {
        digest50(b"solana-squared.pq-device/v1", &[pk])
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Keyset {
        pub need: u8,
        pub devices: Vec<Digest>,
    }

    impl Keyset {
        pub fn digest(&self) -> Digest {
            digest50(b"solana-squared.vk.pq-wallet/v1", &[&[self.need], self.devices.as_flattened()])
        }
    }

    pub type SignedApproval = Vec<(u8, Vec<u8>)>;
    pub type StrippedApproval = Vec<(u8, [u8; 48])>;

    /// The device keys a receiver knows. A wallet receives no legs and has none, so it runs none of the checks below.
    pub enum DeviceKeys {}
    pub enum SigClaim {}

    pub fn check_signed(keys: &DeviceKeys, _: &Keyset, _: &Digest, _: &SignedApproval) -> Result<(), String> {
        match *keys {}
    }

    pub fn claims_of(keys: &DeviceKeys, _: &Keyset, _: &Digest, _: &StrippedApproval) -> Result<Vec<SigClaim>, String> {
        match *keys {}
    }
}

/// The digests of a step ledger, by the code L1 runs its batches with.
pub mod step {
    use super::{Digest, digest50};
    pub use dsig_solana_wire::claim_run::dg as short;
    use dsig_solana_wire::ledger_run::{Crossing, ZERO, chain_from, compress, owed};
    pub use dsig_solana_wire::ledger_run::{Dg as Root, KEY_DEPTH, wide};
    pub use super::one_time::{CHOICES, JUMP, Keys, Signature, plan, plan_shared, seed_in, sig_ok};
    pub use dsig_solana_wire::ledger_run::{GENERATION, LEG_KEYS, change_of, home_of, next_first, place_of};

    pub fn chain(l: &[Root]) -> Root {
        chain_from(ZERO, l)
    }

    /// The state an account is made with that a key alone signs for. It says nothing.
    pub const PLAIN: Root = [1, 0, 0, 0];

    /// The address of the account that the wallet makes under the key `vk`. Nobody makes another there.
    pub fn account_at(vk: &Root) -> [u8; 32] {
        wide(&home_of(vk, None, &PLAIN, 0))[..32].try_into().expect("32 bytes")
    }

    /// The digest of the transaction that pays `exits`, lamports alone, and touches `keys`, both in order.
    pub fn tx_of(salt: &Root, exits: &[(Root, u64)], keys: &[Root]) -> Root {
        let exits: Vec<_> = exits.iter().map(|(to, n)| Crossing::value(*to, *n)).collect();
        chain(&[&[compress(salt, &owed(&exits))], keys].concat())
    }

    /// What the holder of an account's key signs to give it the key `next`.
    pub fn consent(inst: &Root, key: &Root, next: &Root, nonce: u64) -> Digest {
        let tx = chain(&[*key, *next, [3, nonce, 0, 0]]);
        digest50(b"solana-squared.step-consent/v1", &[&wide(inst), &wide(&tx)])
    }
}

/// What a ledger keeps of the owner and the data of an account that was made in it.
pub fn account_digest(owner: &[u8; 32], data: &[u8]) -> Digest {
    digest50(b"solana-squared.account/v1", &[owner, &[0], data])
}

pub fn tx_digest(message: &[u8]) -> Digest {
    digest50(b"solana-squared.tx/v1", &[message])
}
