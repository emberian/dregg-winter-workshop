// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whose a ticket is (Lean `PanZk.Zkvm.TicketLease`).
//!
//! A member's key of a ticket opens every envelope that is sealed under it. So whoever names a ticket to a sender could seal an envelope of its own under the same one, be given the keys for that, and read
//! the sender's with them. Here a ticket has an owner before any key of it is given:
//!
//! * whoever asks for a ticket names a key, the owner. Each member signs [`TicketName::lease_word`] for one owner a ticket, and writes that down before the signature leaves;
//! * as many signatures as [`quorum_of`] says are a [`TicketLease`], or those of more than two thirds of the stake where the members vote for it ([`LeasedBy`]). Two leases of one ticket share a member that signed once, so a ticket has one owner (Lean `one_owner`);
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

fn sort_usize(a: &mut [usize], stakes: &[u64]) {
    for i in 1..a.len() {
        let x = a[i];
        let mut j = i;
        while j > 0 {
            let y = a[j - 1];
            let swap = if stakes.is_empty() { y > x } else { stakes[x] > stakes[y] || (stakes[x] == stakes[y] && x < y) };
            if !swap { break; }
            a[j] = y;
            j -= 1;
        }
        a[j] = x;
    }
}

/// How many of the members open what is sealed to all of them, each with one share, in a committee of `members` with at most `faults` corrupt: all but those. Where they vote for the
/// stakes `stakes`, a batch is locked by more than two thirds of the stake, and has to open by those who locked it, however few they are: the most members that every such quorum has,
/// if no third of the stake has as many (Lean `LockOpens.one_share_each_opens_iff_locked`). `None`: no number of equal shares does both.
pub fn opens(members: usize, faults: usize, stakes: &[u64]) -> Option<usize> {
    if stakes.is_empty() {
        return quorum_of(members, faults);
    }
    let mut least = stakes.to_vec();
    for i in 1..least.len() {
        let x = least[i];
        let mut j = i;
        while j > 0 && least[j - 1] > x {
            least[j] = least[j - 1];
            j -= 1;
        }
        least[j] = x;
    }
    let total: u128 = least.iter().map(|s| u128::from(*s)).sum();
    // The most members with less than a third between them, whom a quorum may be without, and with a third at the most, who may be corrupt.
    let (mut sum, mut away, mut corrupt) = (0, 0, 0);
    for s in &least {
        sum += 3 * u128::from(*s);
        away += usize::from(sum < total);
        corrupt += usize::from(sum <= total);
    }
    (stakes.len() == members && members - away > corrupt).then(|| members - away)
}

/// Whose signatures are a lease: so many members, or those with more than two thirds of these stakes, which are in the members' order. As many as open an envelope are not enough where they
/// vote for stake: of stakes 30, 25, 20, 15 and 10 three members open, and the last two with one of the others twice would lease a ticket to two keys.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeasedBy<'a> {
    Heads(usize),
    Stake(&'a [u64]),
}

impl From<usize> for LeasedBy<'_> {
    fn from(heads: usize) -> Self {
        LeasedBy::Heads(heads)
    }
}

/// Whether what is sealed to the seats `seats` alone, each named once, can be leased and opened by these, where `threshold` open: they are as many, and a quorum of the stake where the members
/// vote for `stakes`.
pub fn suffice(threshold: usize, stakes: &[u64], seats: impl Iterator<Item = u32>) -> bool {
    let seats: Vec<u32> = seats.collect();
    seats.len() >= threshold && LeasedBy::of(threshold, stakes).enough(stakes.len(), seats.into_iter())
}

impl<'a> LeasedBy<'a> {
    /// In a committee where `threshold` open an envelope: as many, or a quorum of the stake where they vote for `stakes`.
    pub fn of(threshold: usize, stakes: &'a [u64]) -> Self {
        if stakes.is_empty() { LeasedBy::Heads(threshold) } else { LeasedBy::Stake(stakes) }
    }

    /// Whether the seats `seats`, each named once, of `members` are enough.
    pub fn enough(self, members: usize, seats: impl Iterator<Item = u32>) -> bool {
        match self {
            LeasedBy::Heads(n) => n > 0 && seats.count() >= n,
            LeasedBy::Stake(of) => {
                let sum = |s: &mut dyn Iterator<Item = u64>| s.map(u128::from).sum::<u128>();
                let signed = sum(&mut seats.map(|i| of.get(i as usize).copied().unwrap_or(0)));
                of.len() == members && 3 * signed > 2 * sum(&mut of.iter().copied())
            }
        }
    }
}

/// The encryption seats of a quorum slab. Leases and the lock still count
/// *all* stake in the original table. A member has one independently
/// registered column. For `k` columns let `f` be the maximum number that at
/// most a third (`<= 1/3`) of total stake can hold. Then `<= 1/3` faulty
/// stake holds `<= f` of the `k` columns (and any `> 2/3` locking quorum
/// misses `< 1/3`, also `<= f` of them), leaving `>= k - f` honest columns
/// post-lock and `<= f < k - f` corrupt columns pre-lock whenever the
/// threshold `k - f` exceeds `f` (with `k - f >= 2`).
///
/// Among sets of size `k`, the `k` largest stakes maximize the stake of the
/// lightest `i` for every `i`, minimizing the maximum column count `f` held by
/// `<= 1/3` of total stake (when a subset falls at exactly `1/3`, this
/// conservative rule can refuse a `k`-set that a narrower threshold choice
/// would admit, never accepting an unsafe one). Removing a seat cannot increase
/// `k - f`. Stop at the largest usable set.
#[derive(Debug, PartialEq, Eq)]
pub struct TicketPlan {
    pub threshold: usize,
    pub columns: Vec<usize>,
    mask: Vec<u8>,
}

impl TicketPlan {
    // Inside the owner's signed bytes. Original envelopes have no prefix.
    const TAG: &[u8] = b"SSQ-TICKET-PLAN1";

    pub fn of(members: usize, normal: usize, stakes: &[u64], mut available: Vec<usize>) -> Option<Self> {
        sort_usize(&mut available, &[]);
        if normal < 2 || normal > members || available.len() < normal || available.len() > members
            || available.last().is_some_and(|&i| i >= members)
        {
            return None;
        }
        for i in 1..available.len() {
            if available[i - 1] == available[i] {
                return None;
            }
        }
        if stakes.is_empty() {
            return Some(Self { threshold: normal, columns: available, mask: Vec::new() });
        }
        if stakes.len() != members {
            return None;
        }
        let mut total = 0u128;
        for &s in stakes {
            total += u128::from(s);
        }
        if total == 0 {
            return None;
        }
        if available.len() == members {
            return Some(Self { threshold: normal, columns: available, mask: Vec::new() });
        }
        let mut active_stake = 0u128;
        let count = available.len();
        let mut mask = vec![0u8; (members + 7) >> 3];
        for &i in &available {
            active_stake += u128::from(stakes[i]);
            mask[i >> 3] |= 1 << (i & 7);
        }
        if 3 * active_stake <= 2 * total {
            return None;
        }
        sort_usize(&mut available, stakes);
        while available.len() >= 2 {
            let (mut sum, mut f, mut j) = (0u128, 0usize, available.len());
            while j > 0 {
                j -= 1;
                sum += u128::from(stakes[available[j]]);
                if 3 * sum > total {
                    break;
                }
                f += 1;
            }
            let threshold = available.len() - f;
            if threshold >= 2 && threshold > f {
                sort_usize(&mut available, &[]);
                if threshold == normal && available.len() == count {
                    mask.clear();
                }
                return Some(Self { threshold, columns: available, mask });
            }
            available.pop();
        }
        None
    }

    /// Seal with the ordinary single-use primitive. Never count a lease
    /// signature as a decryption share or duplicate a member's key.
    pub fn seal(&self, setup: &super::Setup, slab: &super::TicketSlab, j: u32, keys: &[super::Vector],
        token: Option<super::PreFetchedTicket>, holds: &[u8], tape: &Hash,
    ) -> Result<super::SingleUseTicketEnvelope, super::GgmEnvelopeError> {
        let selected;
        let keys = if self.mask.is_empty() {
            keys
        } else {
            selected = (0..keys.len())
                .map(|i| if self.columns.contains(&i) { keys[i].clone() } else { Vec::new() })
                .collect::<Vec<_>>();
            &selected
        };
        let mut e = super::seal_single_use_ticket(setup, slab.epoch, slab.slab_id, j, self.threshold, keys, token, holds, tape)?.0;
        if !self.mask.is_empty() {
            let mut ct = Vec::with_capacity(Self::TAG.len() + self.mask.len() + e.ciphertext.len());
            ct.extend_from_slice(Self::TAG);
            ct.extend_from_slice(&self.mask);
            ct.extend_from_slice(&e.ciphertext);
            e.ciphertext = ct;
        }
        Ok(e)
    }

    /// The committee checks the plan against the authenticated table,
    /// including canonical padding and the exact set of wraps. The caller
    /// checks that the advertised seats were active for this slab.
    pub fn read<'a>(setup: &super::Setup, normal: usize, stakes: &[u64], e: &'a super::SingleUseTicketEnvelope)
        -> Option<(Vec<usize>, Self, std::borrow::Cow<'a, super::SingleUseTicketEnvelope>)>
    {
        let Some(rest) = e.ciphertext.strip_prefix(Self::TAG) else {
            let columns = super::single_use_envelope_seats(setup, normal, e).ok()?;
            if !stakes.is_empty() && columns.len() != stakes.len() {
                let plan = Self::of(stakes.len(), normal, stakes, columns.clone())?;
                if !plan.mask.is_empty() || plan.columns != columns || plan.threshold != normal {
                    return None;
                }
            }
            let plan = Self { threshold: normal, columns: columns.clone(), mask: vec![] };
            return Some((columns, plan, std::borrow::Cow::Borrowed(e)));
        };
        if stakes.is_empty() { return None; }
        let (mask, ct) = rest.split_at_checked(stakes.len().div_ceil(8))?;
        let available: Vec<_> = (0..stakes.len()).filter(|i| mask[i/8] >> (i%8) & 1 != 0).collect();
        let plan = Self::of(stakes.len(), normal, stakes, available.clone())?;
        if mask.is_empty() || plan.mask != mask { return None; }
        let inner = super::SingleUseTicketEnvelope { ciphertext: ct.to_vec(), ..e.clone() };
        (super::single_use_envelope_seats(setup, plan.threshold, &inner).ok()? == plan.columns)
            .then_some((available, plan, std::borrow::Cow::Owned(inner)))
    }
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

    /// An issuer may not silently omit columns. When a member is
    /// absent, authenticate the exact active set against the ledger,
    /// separately from the lease (which never changes owners).
    pub fn active_word(&self, owner: &Hash, slab: &super::TicketSlab, seats: impl Iterator<Item = usize>) -> Hash {
        self.active_word_ids(owner, slab, seats.collect())
    }

    fn active_word_ids(&self, owner: &Hash, slab: &super::TicketSlab, mut ids: Vec<usize>) -> Hash {
        sort_usize(&mut ids, &[]);
        let mut bytes = Vec::with_capacity(ids.len() * 4);
        for i in ids {
            bytes.extend_from_slice(&(i as u32).to_le_bytes());
        }
        read(&mut xof(&[b"ssq/ggm-ticket/active/v1", &self.bytes(), owner, &slab.digest(), &bytes]))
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
    /// Whether it leases `ticket` to its owner in the committee whose seats `members` have: enough of them signed by `quorum`, each once, and every signature that is here is its seat's.
    pub fn holds<'a>(&self, ticket: &TicketName, members: &[Hash], quorum: impl Into<LeasedBy<'a>>, signed: Signed<'_>) -> bool {
        let word = ticket.lease_word(&self.owner);
        self.attested(&word, members, quorum.into(), signed)
    }

    pub fn attested(&self, word: &Hash, members: &[Hash], quorum: LeasedBy<'_>, signed: Signed<'_>) -> bool {
        quorum.enough(members.len(), self.signatures.iter().map(|s| s.0))
            && self.signatures.windows(2).all(|pair| pair[0].0 < pair[1].0)
            && self.signatures.iter().all(|(i, s)| members.get(*i as usize).is_some_and(|k| signed(k, word, s)))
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
    pub fn is_of<'a>(&self, ticket: &TicketName, envelope: &[u8], members: &[Hash], quorum: impl Into<LeasedBy<'a>>, signed: Signed<'_>) -> bool {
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

    /// Stakes of the public network and others. Every quorum of the stake has as many members as open, no third of it has, and with one fewer or one more that is not so: by all their sets. Where nothing is
    /// given, no number does both.
    #[test]
    fn whoever_locks_by_stake_opens_and_no_third_does() {
        let all: [(&[u64], Option<usize>); 8] = [
            (&[30, 25, 20, 15, 10], Some(3)), (&[400, 250, 200, 100, 50], Some(3)), (&[30, 25, 25, 20], Some(3)), (&[1; 7], Some(5)), (&[310, 210, 140, 120, 90, 70, 60], Some(4)),
            (&[60, 10, 10, 10, 10], None), (&[70, 5, 5, 5, 5, 5, 5], None), (&[1], Some(1)),
        ];
        for (stakes, want) in all {
            let (n, total) = (stakes.len(), stakes.iter().sum::<u64>());
            let sets = || (0u32..1 << n).map(|s| (s.count_ones() as usize, (0..n).filter(|i| s >> i & 1 == 1).map(|i| stakes[i]).sum::<u64>()));
            let does = |k: usize| sets().all(|(heads, stake)| (3 * stake <= 2 * total || heads >= k) && (3 * stake > total || heads < k));
            assert_eq!(opens(n, (n - 1) / 3, stakes), want, "{stakes:?}");
            assert_eq!((1..=n).rev().find(|k| does(*k)), want, "{stakes:?}");
        }
        assert_eq!((opens(4, 1, &[]), opens(4, 2, &[]), opens(3, 0, &[1; 4])), (Some(3), None, None));
    }

    /// Lean `one_owner_by_stake`: however a third of the stake signs for both owners and the others are divided, one lease holds at the most. By the number of members that open there are two.
    #[test]
    fn a_ticket_has_one_owner_by_stake() {
        let (stakes, m) = ([30u64, 25, 20, 15, 10], roster(5));
        let of = |set: u32| (0..5).filter(|i| set >> i & 1 == 1).collect::<Vec<u32>>();
        let (mut held, mut by_heads) = (0, 0);
        for corrupt in (0u32..32).filter(|c| 3 * of(*c).iter().map(|i| stakes[*i as usize]).sum::<u64>() <= 100) {
            for one in (0u32..32).filter(|a| a & corrupt == 0) {
                let (a, b) = (lease(&TICKET, [0xaa; 32], &m, &of(corrupt | one)), lease(&TICKET, [0xbb; 32], &m, &of(31 & !one)));
                let holds = |by: LeasedBy| [&a, &b].map(|l| l.holds(&TICKET, &m, by, &signed));
                let by_stake = holds(LeasedBy::Stake(&stakes));
                assert!(by_stake != [true; 2], "{corrupt:b} {one:b}");
                held += usize::from(by_stake[0]);
                by_heads += usize::from(holds(LeasedBy::Heads(3)) == [true; 2]);
            }
        }
        assert!(held > 0 && by_heads > 0);
        assert!(!lease(&TICKET, [0xaa; 32], &m, &[0, 1, 2, 3, 4]).holds(&TICKET, &m, LeasedBy::Stake(&stakes[..4]), &signed), "stakes of another roster");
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

    #[test]
    fn ticket_plan_guards_bounds_empty_stakes_and_normalizes_active_word() {
        // Head-counted (stakes.is_empty()): bounds, duplicates, and normal <= members are enforced.
        assert_eq!(
            TicketPlan::of(5, 4, &[], vec![3, 1, 0, 2]),
            Some(TicketPlan { threshold: 4, columns: vec![0, 1, 2, 3], mask: vec![] })
        );
        assert_eq!(TicketPlan::of(5, 4, &[], vec![0, 1, 2, 5]), None);
        assert_eq!(TicketPlan::of(5, 4, &[], vec![0, 1, 2, 2]), None);
        assert_eq!(TicketPlan::of(4, 5, &[], vec![0, 1, 2, 3]), None);
        assert_eq!(TicketPlan::of(5, 3, &[0; 5], vec![0, 1, 2, 3, 4]), None);
        assert_eq!(TicketPlan::of(5, 3, &[30, 25, 20, 15], vec![0, 1, 2, 3]), None);
        // Stake-weighted [30, 25, 20, 15, 10]: absent 30 -> 2-of-{25,20,15}; absent {15,10} -> 2-of-{30,25,20}.
        let stakes = [30, 25, 20, 15, 10];
        let without_30 = TicketPlan::of(5, 3, &stakes, vec![4, 2, 1, 3]).unwrap();
        assert_eq!((without_30.threshold, without_30.columns.as_slice()), (2, &[1, 2, 3][..]));
        let top_three = TicketPlan::of(5, 3, &stakes, vec![2, 0, 1]).unwrap();
        assert_eq!((top_three.threshold, top_three.columns), (2, vec![0, 1, 2]));
        // Stake-weighted [32, 20, 16, 16, 16]: absent 32 has >2/3 stake (68) and 4>=3 seats,
        // yet no top-stake prefix satisfies threshold = k - f > f with threshold >= 2.
        assert_eq!(TicketPlan::of(5, 3, &[32, 20, 16, 16, 16], vec![1, 2, 3, 4]), None);
        // active_word normalizes column order.
        let slab = super::super::TicketSlab {
            seed: [3; 32], epoch: 3, slab_id: 2, tickets: 64, threshold: 3, roots: vec![[4; 32]; 5],
        };
        let owner = [0xaa; 32];
        assert_eq!(
            TICKET.active_word(&owner, &slab, [1, 2, 3, 4].into_iter()),
            TICKET.active_word(&owner, &slab, [4, 2, 3, 1].into_iter()),
        );
        assert_ne!(
            TICKET.active_word(&owner, &slab, [1, 2, 3, 4].into_iter()),
            TICKET.active_word(&owner, &slab, [0, 1, 2].into_iter()),
        );
        // Untagged legacy t=3 envelope on partial slab {1,2,3,4} under [30,25,20,15,10]
        // must be refused by TicketPlan::read (Plan requires tagged t=2 on {1,2,3}),
        // whereas a properly tagged plan envelope and an untagged full-slab envelope pass.
        let setup = super::super::Setup::new_single_use([3; 32], 5).unwrap();
        let trees: Vec<_> = (0..5)
            .map(|i| super::super::GgmTicketMaster::from_seed(i, 3, [i as u8 + 1; 32]).build_slab_tree(&setup, 2, 8).unwrap())
            .collect();
        let roots: Vec<Hash> = trees.iter().map(super::super::TicketSlabTree::root).collect();
        let columns: Vec<_> = trees.iter().map(|t| t.open_column(0).unwrap()).collect();
        let all_keys = super::super::verify_all_ticket_columns(&setup, 3, 2, 0, 8, &roots, &columns).unwrap();
        let partial_keys: Vec<super::super::Vector> = (0..5)
            .map(|i| if i == 0 { Vec::new() } else { all_keys[i].clone() })
            .collect();
        let legacy_partial = super::super::seal_single_use_ticket(&setup, 3, 2, 0, 3, &partial_keys, None, b"hi", &[7; 32]).unwrap().0;
        assert_eq!(TicketPlan::read(&setup, 3, &stakes, &legacy_partial), None);
        let tagged_partial = without_30.seal(&setup, &slab, 0, &partial_keys, None, b"hi", &[7; 32]).unwrap();
        let (avail, plan, _) = TicketPlan::read(&setup, 3, &stakes, &tagged_partial).unwrap();
        assert_eq!((avail, plan.threshold, plan.columns), (vec![1, 2, 3, 4], 2, vec![1, 2, 3]));
        let legacy_full = super::super::seal_single_use_ticket(&setup, 3, 2, 0, 3, &all_keys, None, b"hi", &[8; 32]).unwrap().0;
        let (full_avail, full_plan, _) = TicketPlan::read(&setup, 3, &stakes, &legacy_full).unwrap();
        assert_eq!((full_avail, full_plan.threshold, full_plan.columns), (vec![0, 1, 2, 3, 4], 3, vec![0, 1, 2, 3, 4]));
    }
}
