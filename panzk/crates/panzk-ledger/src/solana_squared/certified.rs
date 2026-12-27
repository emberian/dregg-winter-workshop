// SPDX-License-Identifier: AGPL-3.0-or-later
//! Statements that a block is certified, as stakers sign them and as others are shown them (Lean `PanZk.Zkvm.Samasika.Finality`).
//!
//! [`Final`] is what is signed and L1 reads. Here is what goes with it: the two digests it is of ([`Named`]), one staker's signature ([`Signed`]), and a
//! quorum's ([`Certified`]) by a table of stakes ([`Weights`]).

use std::collections::{BTreeMap, BTreeSet};

use dsig_solana_wire::finality::{FINAL_BYTES, Final, Tally, certified, quorum};
use dsig_solana_wire::keccak::HostKeccak256;

use super::operator::signed_by;

type Key = [u8; 32];
pub type Signature = [u8; 64];

/// Signers of a certificate, at most.
pub const MOST_SIGNERS: usize = 1 << 12;

/// Who may certify in an epoch, with what stake, and all the stake there is.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Weights {
    pub total: u64,
    pub of: BTreeMap<Key, u64>,
}

impl Weights {
    pub fn stake(&self, k: &Key) -> u64 {
        self.of.get(k).copied().unwrap_or(0)
    }

    /// The stake of `who`, each once.
    pub fn stake_of<'a>(&self, who: impl IntoIterator<Item = &'a Key>) -> u128 {
        who.into_iter().collect::<BTreeSet<_>>().into_iter().map(|k| u128::from(self.stake(k))).sum()
    }

    /// Whether those listed have no more than all the stake there is (Lean `Table.total_ge`).
    pub fn sound(&self) -> bool {
        self.total > 0 && self.of.values().map(|s| u128::from(*s)).sum::<u128>() <= u128::from(self.total)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = self.total.to_le_bytes().to_vec();
        b.extend((self.of.len() as u32).to_le_bytes());
        for (k, s) in &self.of {
            b.extend(k);
            b.extend(s.to_le_bytes());
        }
        b
    }
}

/// A statement with the two digests that its own is of: what the block's producer signed, and the header with which its batch settles on L1. The second is a function
/// of the first and the state before, and whoever has the state says so by signing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Named {
    pub statement: Final,
    pub block: Key,
    pub header: Key,
}

pub const NAMED_BYTES: usize = FINAL_BYTES + 64;

impl Named {
    pub fn after(before: &Final, slot: u64, block: Key, header: Key) -> Option<Self> {
        Some(Named { statement: before.then(&HostKeccak256, slot, certified(&HostKeccak256, &block, &header))?, block, header })
    }

    pub fn to_bytes(&self) -> [u8; NAMED_BYTES] {
        [&self.statement.to_bytes()[..], &self.block, &self.header].concat().try_into().expect("its length")
    }

    pub fn from_bytes(b: &[u8; NAMED_BYTES]) -> Option<Self> {
        let key = |at: usize| b[at..at + 32].try_into().expect("32 bytes");
        let n = Named { statement: Final::from_bytes(&b[..FINAL_BYTES])?, block: key(FINAL_BYTES), header: key(FINAL_BYTES + 32) };
        n.holds().then_some(n)
    }

    /// Whether the statement is of these two digests.
    pub fn holds(&self) -> bool {
        self.statement.digest == certified(&HostKeccak256, &self.block, &self.header)
    }
}

/// A staker's signature of a statement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Signed {
    pub named: Named,
    pub staker: Key,
    pub signature: Signature,
}

const SIGNED_BYTES: usize = NAMED_BYTES + 96;

impl Signed {
    pub fn holds(&self) -> bool {
        signed_by(&self.staker, &self.named.statement.to_bytes(), &self.signature)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        [&self.named.to_bytes()[..], &self.staker, &self.signature].concat()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let b: &[u8; SIGNED_BYTES] = b.try_into().ok()?;
        let named = Named::from_bytes(b.first_chunk().expect("its length"))?;
        Some(Signed { named, staker: b[NAMED_BYTES..NAMED_BYTES + 32].try_into().expect("32 bytes"), signature: b[NAMED_BYTES + 32..].try_into().expect("64 bytes") })
    }
}

/// A certified statement, its signers in ascending order of their keys.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Certified {
    pub named: Named,
    pub signatures: Vec<(Key, Signature)>,
}

impl Certified {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = self.named.to_bytes().to_vec();
        b.extend((self.signatures.len() as u32).to_le_bytes());
        self.signatures.iter().for_each(|(k, s)| {
            b.extend(k);
            b.extend(s);
        });
        b
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let (named, rest) = b.split_first_chunk::<NAMED_BYTES>()?;
        let (n, rest) = rest.split_first_chunk::<4>()?;
        let n = u32::from_le_bytes(*n) as usize;
        if n > MOST_SIGNERS || rest.len() != 96 * n {
            return None;
        }
        let one = |s: &[u8]| (s[..32].try_into().expect("32 bytes"), s[32..].try_into().expect("64 bytes"));
        Some(Certified { named: Named::from_bytes(named)?, signatures: rest.chunks_exact(96).map(one).collect() })
    }

    pub fn signers(&self) -> BTreeSet<Key> {
        self.signatures.iter().map(|s| s.0).collect()
    }

    /// The stake in `by` of those who signed the statement, each once and in order. An error for a signature that is none.
    pub fn signed(&self, by: &Weights) -> Result<u64, String> {
        let (mut t, bytes) = (Tally::NONE, self.named.statement.to_bytes());
        for (k, sig) in &self.signatures {
            // Of one that was convicted since, nothing.
            t = t.add(k, by.stake(k)).ok_or("a signer out of order")?;
            if !signed_by(k, &bytes, sig) {
                return Err("a signature of a statement".into());
            }
        }
        Ok(t.signed)
    }

    /// Whether it certifies its statement after `before`, by the stakes `by`, which are those that `before` leaves.
    pub fn check(&self, before: &Final, by: &Weights) -> Result<(), String> {
        if !before.followed_by(&HostKeccak256, &self.named.statement) {
            return Err("a statement that does not go on from the last certified one".into());
        }
        let signed = self.signed(by)?;
        if quorum(signed, by.total) { Ok(()) } else { Err(format!("{signed} of {} is not more than two thirds of the stake", by.total)) }
    }
}
