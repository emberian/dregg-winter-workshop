// SPDX-License-Identifier: AGPL-3.0-or-later
//! Committee certificates and hand-offs, and a staker's faults: Lean `FractalSolanaSquared`,
//! sections 4 and 5, and `Samasika.Slashing`. Signed bytes and the numbers' arithmetic are `dsig_solana_wire::bridge_vault`'s,
//! which the L1 vault runs too.

use std::collections::BTreeSet;

use dsig_solana_wire::bridge_vault::{Handoff, burn_and_bounty, members_root};
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::finality::Final;
use dsig_solana_wire::samasika::{Block, Preconf};

use super::evidence::Address;

/// Ed25519, as Solana's precompile decides it.
pub fn signed_by(key: &Address, message: &[u8], signature: &[u8; 64]) -> bool {
    ed25519_dalek::VerifyingKey::from_bytes(key)
        .is_ok_and(|k| k.verify_strict(message, &ed25519_dalek::Signature::from_bytes(signature)).is_ok())
}

/// Signatures of a roster's members on one message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Certificate {
    /// The whole roster, in order.
    pub members: Vec<Address>,
    /// Signers by their place in it.
    pub signatures: Vec<(u32, [u8; 64])>,
}

/// A quorum of `roster` signed `message` (Lean `Certified`), counted under the roster's own numbers.
pub fn certified(roster: &Handoff, message: &[u8], cert: &Certificate) -> bool {
    // Keys, not places: a key a roster names twice is one member, as on L1.
    let signers: BTreeSet<&Address> = cert.signatures.iter().filter_map(|s| cert.members.get(s.0 as usize)).collect();
    roster.numbers_sound()
        && cert.members.len() == roster.committee_size as usize
        && members_root(&HostKeccak256, cert.members.as_flattened()) == roster.members_root
        && signers.len() >= roster.quorum as usize
        && cert.signatures.iter().all(|(i, s)| cert.members.get(*i as usize).is_some_and(|k| signed_by(k, message, s)))
}

/// One hand-off as a light client reads it: the next entry, the digest of the batch that closed the
/// epoch before, and the outgoing roster's certificate.
#[derive(Clone, Debug)]
pub struct Step {
    pub next: Handoff,
    pub closing: [u8; 32],
    pub cert: Certificate,
}

/// Follow hand-offs from a trusted entry (Lean `Walk`): the last entry reached.
pub fn follow(anchor: &Handoff, steps: &[Step]) -> Option<Handoff> {
    steps.iter().try_fold(*anchor, |at, s| {
        (at.followed_by(&HostKeccak256, &s.next, &s.closing) && certified(&at, &s.next.to_bytes(), &s.cert)).then_some(s.next)
    })
}

/// The evidence one transaction carries: a staker's own signatures, and nothing about when it said nothing.
#[derive(Clone, Debug)]
pub enum Fault<S> {
    /// Two blocks for one slot.
    TwoBlocks([(Block, [u8; 64]); 2]),
    /// Two promises that cannot both be kept.
    Equivocation([(Preconf, [u8; 64]); 2]),
    /// Two statements of one number that a block is certified.
    TwoFinals([(Final, [u8; 64]); 2]),
    /// One promise, where another batch settled.
    BrokenPreconf((Preconf, [u8; 64])),
    /// A strip of published data the staker served, and its signature on it.
    ZodaStrip { strip: S, signature: [u8; 64] },
}

/// Lean `judge`, of a staker of `instance`. `settled` is the digest of the batch settled at a number, where the vault has it
/// (`bridge_vault::settled_digest`). `strip` gives the bytes the staker signs of a strip and whether it opens under its header.
pub fn judge<S>(staker: &Address, instance: &[u8; 32], settled: impl Fn(u64) -> Option<[u8; 32]>, strip: impl Fn(&S) -> (Vec<u8>, bool), f: &Fault<S>) -> bool {
    match f {
        Fault::TwoBlocks(said) => said[0].0.conflicts(&said[1].0) && said.iter().all(|(b, s)| b.instance == *instance && signed_by(staker, &b.to_bytes(), s)),
        Fault::Equivocation(said) => said[0].0.conflicts(&said[1].0) && said.iter().all(|(p, s)| p.instance == *instance && signed_by(staker, &p.to_bytes(), s)),
        Fault::TwoFinals(said) => said[0].0.conflicts(&said[1].0) && said.iter().all(|(f, s)| f.instance == *instance && signed_by(staker, &f.to_bytes(), s)),
        Fault::BrokenPreconf((p, s)) => p.instance == *instance && settled(p.seq).is_some_and(|d| d != p.digest) && signed_by(staker, &p.to_bytes(), s),
        Fault::ZodaStrip { strip: x, signature } => {
            let (bytes, opens) = strip(x);
            signed_by(staker, &bytes, signature) && !opens
        }
    }
}

/// Lean `Bond`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bond {
    pub bonded: u64,
    pub unbonding: u64,
}

impl Bond {
    /// What a conviction burns and pays: all of the bond, waiting to leave or not.
    pub fn slash(self) -> (u64, u64) {
        burn_and_bounty(self.bonded + self.unbonding)
    }
}
