// SPDX-License-Identifier: AGPL-3.0-or-later
//! Account and leg encodings shared by actions and orders.
use panzk_vm::bushel_host::{Digest50, digest50};
pub mod fission;
pub mod step;

pub type Digest = Digest50;
/// An account's address. A Solana address is its 32 bytes and 18 zeros ([`solana_key`]).
pub type Key = Digest50;
/// The 64-bit id an asset was registered with.
pub type Asset = u64;

/// Lamports.
pub const NATIVE: Asset = 0;

pub fn solana_key(address: &[u8; 32]) -> Key {
    let mut k = [0; 50];
    k[..32].copy_from_slice(address);
    k
}

/// Amounts of assets. Entries of one asset add up.
pub type Balances = Vec<(Asset, i128)>;

mod accounts;
pub use accounts::{Account, VkAccount, bump, net};

/// A leg's movement of one asset, into the account when positive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Delta {
    pub asset: Asset,
    pub delta: i64,
}

/// An update of a [`VkAccount`].
#[derive(Clone, Debug)]
pub struct Leg<P> {
    pub key: Key,
    pub commitment: Digest,
    pub deltas: Vec<Delta>,
    pub proof: P,
    /// How many of the account's nonces it leaves out, none past the generation of its key: what was signed for those is void after it.
    pub skip: u64,
}

/// What a leg's proof states: the public words of a proof under the account's key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LegStatement {
    pub tx: Digest,
    pub key: Key,
    pub nonce: u64,
    pub slot: u64,
    pub before: Digest,
    pub after: Digest,
    pub deltas: Vec<Delta>,
}

impl LegStatement {
    pub fn digest(&self) -> Digest {
        let deltas: Vec<u8> = self.deltas.iter().flat_map(|d| [d.asset.to_le_bytes(), d.delta.to_le_bytes()].concat()).collect();
        let (nonce, slot) = (self.nonce.to_le_bytes(), self.slot.to_le_bytes());
        digest50(b"solana-squared.leg/v1", &[&self.tx, &self.key, &nonce, &slot, &self.before, &self.after, &deltas])
    }
}

impl VkAccount {
    /// What the proof of a leg must state.
    pub fn states<P>(&self, tx: Digest, slot: u64, g: &Leg<P>) -> LegStatement {
        LegStatement {
            tx,
            key: g.key,
            nonce: self.nonce.saturating_add(g.skip),
            slot,
            before: self.commitment,
            after: g.commitment,
            deltas: g.deltas.clone(),
        }
    }
}
