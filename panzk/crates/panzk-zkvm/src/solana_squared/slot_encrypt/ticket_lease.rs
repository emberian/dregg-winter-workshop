// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whose a ticket is (Lean `PanZk.Zkvm.TicketLease`).
//!
//! A member's key of a ticket opens every envelope that is sealed under it. So whoever names a ticket to a sender could seal an envelope of its own under the same one, be given the keys for that, and read
//! the sender's with them. Here a ticket has an owner before any key of it is given:
//!
//! * whoever asks for a ticket names a key, the owner. Each member signs [`TicketName::lease_word`] for one owner a ticket, and writes that down before the signature leaves;
//! * as many signatures as [`quorum_of`] says are a [`TicketLease`]. Two leases of one ticket share a member that signed once, so a ticket has one owner (Lean `one_owner`);
//! * the sender checks the lease to its own key before it seals ([`TicketLease::holds`]), and signs the one envelope it seals ([`TicketName::envelope_word`]). Lease and signature go with the
//!   envelope ([`Owned`]);
//! * a member seals no inputs, and gives no key of a ticket, for an envelope without them ([`Owned::is_of`]). So the keys of a ticket leave for its owner's envelope alone (Lean
//!   `opened_holds_the_owners_envelope`, `unsealed_envelope_stays_sealed`).
//!
//! The signatures are the roster's Ed25519 ones in the node and in the wallet. This file takes the check as a function, and so has no key of its own.

use super::{Hash, read, xof};

/// Whether `signature` is `key`'s of `message`.
pub type Signed<'a> = &'a dyn Fn(&Hash, &[u8], &[u8; 64]) -> bool;

/// The most signatures a lease is read with.
pub const MOST_SIGNERS: usize = 4_096;

/// How many members' signatures lease a ticket in a committee of `members` with at most `faults` corrupt: all but those. `None` where two such sets could share corrupt members alone, and
/// a ticket would have two owners: such a committee gives no tickets.
pub fn quorum_of(members: usize, faults: usize) -> Option<usize> {
    (faults.checked_mul(3)? < members).then(|| members - faults)
}

/// A ticket of one network: the vault, the epoch of its slab, the slab, and its place there.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct TicketName {
    pub vault: Hash,
    pub epoch: u64,
    pub slab_id: u32,
    pub ticket_j: u32,
}

impl TicketName {
    fn bytes(&self) -> [u8; 48] {
        let mut b = [0; 48];
        b[..32].copy_from_slice(&self.vault);
        b[32..40].copy_from_slice(&self.epoch.to_le_bytes());
        b[40..44].copy_from_slice(&self.slab_id.to_le_bytes());
        b[44..].copy_from_slice(&self.ticket_j.to_le_bytes());
        b
    }

    /// What a member signs, once a ticket: that it is `owner`'s.
    pub fn lease_word(&self, owner: &Hash) -> Hash {
        read(&mut xof(&[b"ssq/ggm-ticket/lease/v1", &self.bytes(), owner]))
    }

    /// What the owner signs of the one envelope it seals under the ticket: `envelope` is `SingleUseTicketEnvelope::to_bytes`.
    pub fn envelope_word(&self, envelope: &[u8]) -> Hash {
        read(&mut xof(&[b"ssq/ggm-ticket/owner/v1", &self.bytes(), envelope]))
    }
}

/// That a ticket is `owner`'s: members' signatures of [`TicketName::lease_word`], each with its seat, the seats ascending.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TicketLease {
    pub owner: Hash,
    pub signatures: Vec<(u32, [u8; 64])>,
}

impl TicketLease {
    /// Whether it leases `ticket` to its owner in the committee whose seats `members` have: `quorum` of them signed, each once, and every signature that is here is its seat's.
    pub fn holds(&self, ticket: &TicketName, members: &[Hash], quorum: usize, signed: Signed<'_>) -> bool {
        let word = ticket.lease_word(&self.owner);
        quorum > 0
            && self.signatures.len() >= quorum
            && self.signatures.windows(2).all(|w| w[0].0 < w[1].0)
            && self.signatures.iter().all(|(seat, s)| members.get(*seat as usize).is_some_and(|k| signed(k, &word, s)))
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(36 + 68 * self.signatures.len());
        out.extend_from_slice(&self.owner);
        out.extend_from_slice(&(self.signatures.len() as u32).to_le_bytes());
        for (seat, s) in &self.signatures {
            out.extend_from_slice(&seat.to_le_bytes());
            out.extend_from_slice(s);
        }
        out
    }

    /// Read one from the beginning of `b`: it, and what follows.
    fn read(b: &[u8]) -> Option<(Self, &[u8])> {
        let (owner, b) = b.split_first_chunk::<32>()?;
        let (n, mut b) = b.split_first_chunk::<4>()?;
        let n = u32::from_le_bytes(*n) as usize;
        if n > MOST_SIGNERS || b.len() < 68 * n {
            return None;
        }
        let mut signatures = Vec::with_capacity(n);
        for _ in 0..n {
            let (seat, rest) = b.split_first_chunk::<4>()?;
            let (s, rest) = rest.split_first_chunk::<64>()?;
            signatures.push((u32::from_le_bytes(*seat), *s));
            b = rest;
        }
        Some((TicketLease { owner: *owner, signatures }, b))
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        Self::read(b).filter(|(_, rest)| rest.is_empty()).map(|(l, _)| l)
    }
}

/// What goes with an envelope: the lease of its ticket, and the owner's signature of the envelope.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Owned {
    pub lease: TicketLease,
    pub signature: [u8; 64],
}

impl Owned {
    /// Whether `envelope`, sealed under `ticket`, is the one that the ticket's owner sealed: the lease holds, and its owner signed these bytes.
    pub fn is_of(&self, ticket: &TicketName, envelope: &[u8], members: &[Hash], quorum: usize, signed: Signed<'_>) -> bool {
        self.lease.holds(ticket, members, quorum, signed) && signed(&self.lease.owner, &ticket.envelope_word(envelope), &self.signature)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = self.lease.to_bytes();
        out.extend_from_slice(&self.signature);
        out
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let (lease, rest) = TicketLease::read(b)?;
        Some(Owned { lease, signature: *<&[u8; 64]>::try_from(rest).ok()? })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A stand-in for a signature, whose key is its own secret: what is tested here is who is counted, and the node's tests have the roster's keys.
    fn sign(key: &Hash, message: &[u8]) -> [u8; 64] {
        read(&mut xof(&[b"a signature in a test", key, message]))
    }

    fn signed(key: &Hash, message: &[u8], s: &[u8; 64]) -> bool {
        sign(key, message) == *s
    }

    fn roster(n: usize) -> Vec<Hash> {
        (0..n).map(|i| [i as u8 + 1; 32]).collect()
    }

    const TICKET: TicketName = TicketName { vault: [7; 32], epoch: 3, slab_id: 2, ticket_j: 9 };

    fn lease(ticket: &TicketName, owner: Hash, members: &[Hash], seats: &[u32]) -> TicketLease {
        let word = ticket.lease_word(&owner);
        TicketLease { owner, signatures: seats.iter().map(|s| (*s, sign(&members[*s as usize], &word))).collect() }
    }

    /// A lease is of one ticket, one owner and one roster, and counts a seat once.
    #[test]
    fn a_lease_counts_each_seat_once_for_one_ticket_and_owner() {
        let (m, owner) = (roster(4), [0xaa; 32]);
        let good = lease(&TICKET, owner, &m, &[0, 2, 3]);
        assert!(good.holds(&TICKET, &m, 3, &signed));
        assert!(!good.holds(&TICKET, &m, 4, &signed), "three are not four");
        assert!(!good.holds(&TICKET, &m, 0, &signed), "a quorum of none is none");
        for other in [
            TicketName { ticket_j: 10, ..TICKET },
            TicketName { slab_id: 3, ..TICKET },
            TicketName { epoch: 4, ..TICKET },
            TicketName { vault: [8; 32], ..TICKET },
        ] {
            assert!(!good.holds(&other, &m, 3, &signed), "{other:?}");
        }
        assert!(!TicketLease { owner: [0xab; 32], ..good.clone() }.holds(&TICKET, &m, 3, &signed), "another owner");
        assert!(!good.holds(&TICKET, &roster(5)[1..], 3, &signed), "another roster");
        // One member's signature three times, and under two other seats' numbers.
        let one = good.signatures[0].1;
        assert!(!TicketLease { owner, signatures: vec![(0, one); 3] }.holds(&TICKET, &m, 3, &signed));
        assert!(!TicketLease { owner, signatures: vec![(0, one), (1, one), (2, one)] }.holds(&TICKET, &m, 3, &signed));
        let mut back = good.clone();
        back.signatures.reverse();
        assert!(!back.holds(&TICKET, &m, 3, &signed), "seats that do not ascend");
        let mut past = good.clone();
        past.signatures[2].0 = 4;
        assert!(!past.holds(&TICKET, &m, 3, &signed), "a seat that the roster does not have");
        // Enough good ones and one that is nobody's: it is refused whole, so that everybody judges the same bytes alike.
        let mut more = lease(&TICKET, owner, &m, &[0, 1, 2, 3]);
        more.signatures[1].1[0] ^= 1;
        assert!(!more.holds(&TICKET, &m, 3, &signed));
    }

    /// Lean `one_owner`, for every committee of 4 to 13 that gives tickets: the corrupt members sign for both owners, each other member signs for one, however they are divided, and never do
    /// both leases hold. Where `quorum_of` gives nothing, a division with two owners is found.
    #[test]
    fn a_ticket_has_one_owner_however_the_members_are_asked() {
        let (a, b) = ([0xaa; 32], [0xbb; 32]);
        for n in 4..=13usize {
            let m = roster(n);
            for f in 0..n {
                let quorum = quorum_of(n, f);
                assert_eq!(quorum.is_some(), 3 * f < n);
                if let Some(q) = quorum {
                    assert!(n + f + 1 <= 2 * q, "the premise of Lean's one_owner");
                }
                let q = quorum.unwrap_or(n - f);
                // Seats below `f` are corrupt. Of the others the first `k` signed for `a` and the rest for `b`.
                let two = (0..=n - f).any(|k| {
                    let for_a: Vec<u32> = (0..(f + k) as u32).collect();
                    let for_b: Vec<u32> = (0..f as u32).chain((f + k) as u32..n as u32).collect();
                    lease(&TICKET, a, &m, &for_a).holds(&TICKET, &m, q, &signed) && lease(&TICKET, b, &m, &for_b).holds(&TICKET, &m, q, &signed)
                });
                assert_eq!(two, quorum.is_none() && q > 0, "{n} members, {f} corrupt");
            }
        }
    }

    /// The owner's word is on one envelope: another's bytes under the ticket, another key's word, and a lease to another key are refused.
    #[test]
    fn the_owners_word_is_on_its_own_envelope() {
        let (m, owner, thief) = (roster(4), [0xaa; 32], [0xcc; 32]);
        let (mine, other) = (b"GGMSEAL1 the sender's".to_vec(), b"GGMSEAL1 the giver's".to_vec());
        let own = |l: TicketLease, by: &Hash, e: &[u8]| Owned { signature: sign(by, &TICKET.envelope_word(e)), lease: l };
        let good = own(lease(&TICKET, owner, &m, &[0, 1, 2]), &owner, &mine);
        assert!(good.is_of(&TICKET, &mine, &m, 3, &signed));
        assert!(!good.is_of(&TICKET, &other, &m, 3, &signed), "the giver's envelope under the sender's ticket");
        assert!(!good.is_of(&TicketName { ticket_j: 10, ..TICKET }, &mine, &m, 3, &signed));
        // The giver signs its own envelope and shows the sender's lease.
        assert!(!own(good.lease.clone(), &thief, &other).is_of(&TICKET, &other, &m, 3, &signed));
        // The giver has two members sign for its own key: no lease.
        assert!(!own(lease(&TICKET, thief, &m, &[0, 3]), &thief, &other).is_of(&TICKET, &other, &m, 3, &signed));
        assert_ne!(TICKET.lease_word(&owner), TICKET.envelope_word(&owner), "a lease's word is no envelope's");
    }

    #[test]
    fn the_bytes_are_read_back_and_nothing_more() {
        let m = roster(7);
        let own = Owned { lease: lease(&TICKET, [0xaa; 32], &m, &[1, 2, 4, 5, 6]), signature: [9; 64] };
        let bytes = own.to_bytes();
        assert_eq!(Owned::from_bytes(&bytes), Some(own.clone()));
        assert_eq!(TicketLease::from_bytes(&own.lease.to_bytes()), Some(own.lease.clone()));
        assert_eq!(Owned::from_bytes(&bytes[..bytes.len() - 1]), None);
        assert_eq!(Owned::from_bytes(&[&bytes[..], &[0]].concat()), None);
        assert_eq!(TicketLease::from_bytes(&bytes), None, "a lease with something after it");
        // A count that the bytes do not have is refused before anything is set aside for it.
        let mut long = own.lease.to_bytes();
        long[32..36].copy_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(TicketLease::from_bytes(&long), None);
    }
}
