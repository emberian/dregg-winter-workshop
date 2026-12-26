// SPDX-License-Identifier: AGPL-3.0-or-later
//! Committee certificates and hand-offs, and a staker's faults: Lean `FractalSolanaSquared`,
//! sections 4 and 5, and `Samasika.Slashing`. Signed bytes and the numbers' arithmetic are `dsig_solana_wire::bridge_vault`'s,
//! which the L1 vault runs too.

use std::collections::BTreeSet;

use dsig_solana_wire::bridge_vault::{Handoff, burn_and_bounty, members_root};
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle as _};
use dsig_solana_wire::finality::{Final, quorum};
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
    /// The stake of each member, where they vote for stake ([`roster_root`]). Empty: a vote each.
    pub stakes: Vec<u64>,
    /// Signers by their place in it.
    pub signatures: Vec<(u32, [u8; 64])>,
}

/// What an entry names its roster by: the keys in order, and where the members vote for stake each with its own. The two have different tags, so whoever holds an entry of the second kind
/// counts no heads by it: a certificate that leaves the stakes out is of another roster.
pub fn roster_root(members: &[Address], stakes: &[u64]) -> [u8; 32] {
    if stakes.is_empty() {
        return members_root(&HostKeccak256, members.as_flattened());
    }
    let mut b = b"SSQSTKR1".to_vec();
    b.extend((members.len() as u64).to_le_bytes());
    b.extend(members.as_flattened());
    b.extend(stakes.iter().flat_map(|s| s.to_le_bytes()));
    HostKeccak256.keccak256(&b)
}

/// Whether no third of `stakes` has `k` members, so that `k` of them may stand for more than a third. What is dealt to members in equal parts asks this first where they vote for stake.
pub fn heads_are_a_third(stakes: &[u64], k: usize) -> bool {
    let mut least = stakes.to_vec();
    least.sort_unstable();
    let sum = |s: &[u64]| s.iter().map(|s| u128::from(*s)).sum::<u128>();
    (1..=least.len()).contains(&k) && 3 * sum(&least[..k]) > sum(&least)
}

/// A quorum of `roster` signed `message`: counted under the roster's own numbers (Lean `Certified`), or by more than two thirds of the stake where the roster is one of stakes
/// (Lean `Finality.Table.Quorum`).
pub fn certified(roster: &Handoff, message: &[u8], cert: &Certificate) -> bool {
    let enough = || {
        if cert.stakes.is_empty() {
            // Keys, not places: a key a roster names twice is one member, as on L1.
            let signers: BTreeSet<&Address> = cert.signatures.iter().filter_map(|s| cert.members.get(s.0 as usize)).collect();
            return signers.len() >= roster.quorum as usize;
        }
        // Each place once, however often it signed.
        let places: BTreeSet<u32> = cert.signatures.iter().map(|s| s.0).collect();
        let total = cert.stakes.iter().try_fold(0u64, |n, s| n.checked_add(*s));
        let signed = places.iter().try_fold(0u64, |n, i| n.checked_add(*cert.stakes.get(*i as usize)?));
        cert.stakes.len() == cert.members.len() && signed.zip(total).is_some_and(|(s, t)| quorum(s, t))
    };
    roster.numbers_sound()
        && cert.members.len() == roster.committee_size as usize
        && cert.signatures.len() <= cert.members.len()
        && roster_root(&cert.members, &cert.stakes) == roster.members_root
        && enough()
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

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_solana_wire::bridge_vault::two_thirds_rule;
    use ed25519_dalek::{Signer as _, SigningKey};

    const STAKES: [u64; 7] = [70, 5, 5, 5, 5, 5, 5];

    fn keys() -> Vec<SigningKey> {
        (1..=7).map(|i| SigningKey::from_bytes(&[i; 32])).collect()
    }

    fn members() -> Vec<Address> {
        keys().iter().map(|k| k.verifying_key().to_bytes()).collect()
    }

    fn entry(stakes: &[u64]) -> Handoff {
        Handoff {
            instance: [8; 32], epoch: 0, prev_entry: [0; 32], prev_closing_batch: [0; 32], members_root: roster_root(&members(), stakes),
            committee_size: 7, fault_bound: 2, quorum: two_thirds_rule(7, 2),
        }
    }

    fn signed(stakes: &[u64], who: &[u32]) -> Certificate {
        Certificate { members: members(), stakes: stakes.to_vec(), signatures: who.iter().map(|i| (*i, keys()[*i as usize].sign(b"a header").to_bytes())).collect() }
    }

    /// Seven members, of whom five are a quorum by their number. The five smallest have a quarter of the stake: they certify nothing where stake votes, whatever they say of the stakes.
    #[test]
    fn many_members_with_little_stake_are_no_quorum() {
        let (staked, equal) = (entry(&STAKES), entry(&[]));
        let ok = |r: &Handoff, c: &Certificate| certified(r, b"a header", c);
        let small: Vec<u32> = (2..7).collect();
        assert!(small.len() as u32 == staked.quorum && ok(&equal, &signed(&[], &small)));
        assert!(!ok(&staked, &signed(&STAKES, &small)) && !ok(&staked, &signed(&STAKES, &[1, 2, 3, 4, 5, 6])));
        // The stakes are the entry's. Nobody leaves them out, or says others.
        assert!(!ok(&staked, &signed(&[], &small)) && !ok(&staked, &signed(&[1; 7], &small)) && !ok(&equal, &signed(&STAKES, &[0, 1, 2, 3, 4])));
        // More than two thirds of the stake is enough, in however few hands.
        assert!(ok(&staked, &signed(&STAKES, &[0])) && ok(&staked, &signed(&STAKES, &[0, 6])));
        assert!(!certified(&staked, b"another", &signed(&STAKES, &[0])));
    }

    #[test]
    fn who_signs_many_times_counts_once() {
        let stakes = [20, 20, 20, 10, 10, 10, 10];
        let staked = entry(&stakes);
        let ok = |who: &[u32]| certified(&staked, b"a header", &signed(&stakes, who));
        assert!(!ok(&[0, 0, 0, 0, 0]) && !ok(&[0, 1, 1, 2, 2]) && !ok(&[0, 1, 2]) && ok(&[0, 1, 2, 3]));
        // Exactly two thirds is not more than two thirds.
        let thirds = [3, 3, 3, 0, 0, 0, 0];
        assert!(!certified(&entry(&thirds), b"a header", &signed(&thirds, &[0, 1])));
        // A sum that does not fit is nobody's quorum.
        let much = [u64::MAX, u64::MAX, 0, 0, 0, 0, 0];
        assert!(!certified(&entry(&much), b"a header", &signed(&much, &[0, 1, 2])));
    }

    #[test]
    fn equal_parts_are_for_stakes_that_are_spread() {
        assert!(!heads_are_a_third(&STAKES, 5) && heads_are_a_third(&STAKES, 7));
        assert!(heads_are_a_third(&[40, 25, 20, 10, 5], 3) && !heads_are_a_third(&[40, 25, 20, 10, 5], 2));
        assert!(heads_are_a_third(&[1; 4], 2) && !heads_are_a_third(&[1; 3], 1) && !heads_are_a_third(&[1; 3], 0) && !heads_are_a_third(&[1; 3], 4));
    }
}
