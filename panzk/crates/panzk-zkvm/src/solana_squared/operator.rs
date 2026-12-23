// SPDX-License-Identifier: AGPL-3.0-or-later
//! Committee certificates and hand-offs, and the operator's faults: Lean `FractalSolanaSquared`,
//! sections 4 and 5. Signed bytes and the numbers' arithmetic are `dsig_solana_wire::bridge_vault`'s,
//! which the L1 vault runs too.

use std::collections::BTreeSet;

use dsig_solana_wire::bridge_vault::{Handoff, Preconf, burn_and_bounty, lapsed, members_root};
use dsig_solana_wire::keccak::HostKeccak256;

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

/// The evidence one transaction carries.
#[derive(Clone, Debug)]
pub enum Fault<S> {
    Equivocation([(Preconf, [u8; 64]); 2]),
    /// One promise, where another batch settled.
    BrokenPreconf((Preconf, [u8; 64])),
    LeaseExpiry { seq: u64 },
    /// A strip of published data the operator served, and its signature on it.
    ZodaStrip { strip: S, signature: [u8; 64] },
}

/// What the judge reads from the chain about a sequence number.
#[derive(Clone, Copy, Debug, Default)]
pub struct Lease {
    pub deadline: Option<u64>,
    pub settled_at: Option<u64>,
    /// The digest of the batch settled there (`bridge_vault::settled_digest`).
    pub digest: Option<[u8; 32]>,
}

/// Lean `judge`, of the operator of `instance`. `strip` gives the bytes the operator signs of a strip and whether it opens under its
/// header.
pub fn judge<S>(operator: &Address, instance: &[u8; 32], now: u64, lease: impl Fn(u64) -> Lease, strip: impl Fn(&S) -> (Vec<u8>, bool), f: &Fault<S>) -> bool {
    match f {
        Fault::Equivocation(said) => said[0].0.conflicts(&said[1].0) && said.iter().all(|(p, s)| p.instance == *instance && signed_by(operator, &p.to_bytes(), s)),
        Fault::BrokenPreconf((p, s)) => {
            p.instance == *instance && lease(p.seq).digest.is_some_and(|d| d != p.digest) && signed_by(operator, &p.to_bytes(), s)
        }
        Fault::LeaseExpiry { seq } => {
            let l = lease(*seq);
            lapsed(l.deadline, l.settled_at, now)
        }
        Fault::ZodaStrip { strip: x, signature } => {
            let (bytes, opens) = strip(x);
            signed_by(operator, &bytes, signature) && !opens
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
