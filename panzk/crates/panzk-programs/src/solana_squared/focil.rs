// SPDX-License-Identifier: AGPL-3.0-or-later
//! Inclusion lists: what a leader may leave out of a batch that the seats sign. Lean `PanZk.Zkvm.FocilInclusionList`.
//!
//! Each seat signs a list of the transactions it has seen for a batch ([`FocilInclusionList`]) and sends it to all. A seat keeps those that are signed and not too long
//! ([`ObservedLists::admit`]), and signs a leader's batch only if [`verify_anchor_satisfies_focil`] finds nothing against it. [`pack_focil_union`] makes the batch that every seat accepts
//! whose lists the leader has (`focil_never_deadlocks_honest_leader`). A list that a seat has and the leader has not makes the seat refuse, so seats stop taking lists in before the leader does.
//!
//! A transaction that honest seats with a third of the stake have seen is in every batch that a quorum signs, or gave way to others that rank before it (`seen_by_a_third_is_included`).
//!
//! Whether a transaction is valid is the caller's to say, of the transaction by itself, its size and fee rate included: an entry that states another size than its transaction has is not valid.

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use dsig_field::keccak::digest50_framed;
use ed25519_dalek::{Signer as _, SigningKey};

use super::evidence::Address;
use super::operator::signed_by;

const LIST_TAG: &[u8; 8] = b"SSQFOCIL";
/// The tag, the instance, the batch's number, the seat and how many entries there are.
const LIST_HEAD: usize = 8 + 32 + 8 + 2 + 4;
const ENTRY_BYTES: usize = 32 + 8 + 8;

/// A transaction as a list names it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TxEntry {
    pub digest: [u8; 32],
    pub bytes: u64,
    pub fee_rate: u64,
}

impl TxEntry {
    /// The rank: a higher fee rate first, then a lower digest (Lean `before`).
    fn rank(&self) -> (Reverse<u64>, [u8; 32]) {
        (Reverse(self.fee_rate), self.digest)
    }
}

/// Why a batch is not signed, or a list not kept.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RefusalReason {
    /// Demanded, not in the batch, and it fits behind what ranks before it there.
    MissingDemandedTx { digest: [u8; 32] },
    /// Something in the batch is not valid.
    InvalidStuffingTx { digest: [u8; 32] },
    /// Something is in the batch twice.
    DuplicateTx { digest: [u8; 32] },
    /// The batch, or the list, has more bytes of transactions than it may.
    OversizedBatch { bytes: u128, cap: u64 },
    /// The seat did not sign this list for this batch.
    BadListSignature { seat: u16 },
    /// The seat signed two different lists for this batch. None of its lists counts any more.
    FocilEquivocation { seat: u16 },
}

impl fmt::Display for RefusalReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let hex = |d: &[u8; 32]| d.iter().map(|x| format!("{x:02x}")).collect::<String>();
        match self {
            Self::MissingDemandedTx { digest } => write!(f, "transaction {} was demanded and there is room for it, and the batch has it not", hex(digest)),
            Self::InvalidStuffingTx { digest } => write!(f, "transaction {} is not valid", hex(digest)),
            Self::DuplicateTx { digest } => write!(f, "transaction {} is there twice", hex(digest)),
            Self::OversizedBatch { bytes, cap } => write!(f, "{bytes} bytes of transactions, and {cap} are allowed"),
            Self::BadListSignature { seat } => write!(f, "a list that seat {seat} did not sign for this batch"),
            Self::FocilEquivocation { seat } => write!(f, "seat {seat} signed two different lists for this batch"),
        }
    }
}

impl std::error::Error for RefusalReason {}

/// The batch that lists are for, and how much a list and the batch may hold.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FocilRules {
    pub instance: [u8; 32],
    pub log_seq: u64,
    pub max_il_bytes: u64,
    pub cap_bytes: u64,
}

/// What a seat has seen for a batch, signed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FocilInclusionList {
    pub instance: [u8; 32],
    pub log_seq: u64,
    pub seat: u16,
    pub entries: Vec<TxEntry>,
    pub signature: [u8; 64],
}

impl FocilInclusionList {
    pub fn sign(key: &SigningKey, instance: [u8; 32], log_seq: u64, seat: u16, entries: Vec<TxEntry>) -> Self {
        let mut list = FocilInclusionList { instance, log_seq, seat, entries, signature: [0; 64] };
        list.signature = key.sign(&list.message()).to_bytes();
        list
    }

    /// What the seat signs.
    pub fn message(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(LIST_HEAD + self.entries.len() * ENTRY_BYTES + 64);
        out.extend_from_slice(LIST_TAG);
        out.extend_from_slice(&self.instance);
        out.extend_from_slice(&self.log_seq.to_le_bytes());
        out.extend_from_slice(&self.seat.to_le_bytes());
        out.extend_from_slice(&u32::try_from(self.entries.len()).expect("a list of fewer than 2^32 entries").to_le_bytes());
        for e in &self.entries {
            put(&mut out, e);
        }
        out
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = self.message();
        out.extend_from_slice(&self.signature);
        out
    }

    /// The list that [`Self::to_bytes`] writes so, and no other bytes.
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let (head, rest) = b.split_at_checked(LIST_HEAD)?;
        let (entries, signature) = rest.split_at_checked(rest.len().checked_sub(64)?)?;
        let n = u32::from_le_bytes(head[50..54].try_into().ok()?) as usize;
        if head[..8] != LIST_TAG[..] || n.checked_mul(ENTRY_BYTES) != Some(entries.len()) {
            return None;
        }
        let u64_at = |e: &[u8], at: usize| u64::from_le_bytes(e[at..at + 8].try_into().expect("8 bytes"));
        Some(FocilInclusionList {
            instance: head[8..40].try_into().ok()?,
            log_seq: u64_at(head, 40),
            seat: u16::from_le_bytes(head[48..50].try_into().ok()?),
            entries: entries
                .chunks_exact(ENTRY_BYTES)
                .map(|e| TxEntry { digest: e[..32].try_into().expect("32 bytes"), bytes: u64_at(e, 32), fee_rate: u64_at(e, 40) })
                .collect(),
            signature: signature.try_into().ok()?,
        })
    }
}

fn put(out: &mut Vec<u8>, e: &TxEntry) {
    out.extend_from_slice(&e.digest);
    out.extend_from_slice(&e.bytes.to_le_bytes());
    out.extend_from_slice(&e.fee_rate.to_le_bytes());
}

fn total(entries: &[TxEntry]) -> u128 {
    entries.iter().map(|e| u128::from(e.bytes)).sum()
}

/// Lean `counts`.
fn counts(valid: &impl Fn(&TxEntry) -> bool, e: &TxEntry) -> bool {
    e.bytes > 0 && valid(e)
}

/// The lists that a seat or a leader has for one batch, all of them signed and one a seat. A seat that signed two different ones demands nothing, whichever came first: the two are kept, as they show
/// it to anybody ([`Self::equivocations`]), and no third. So there are never more than two lists a seat here. Whoever has one of the two alone still demands what is in it until it sees the other,
/// so seats and the leader pass on what they have.
#[derive(Clone, Debug)]
pub struct ObservedLists {
    rules: FocilRules,
    lists: Vec<FocilInclusionList>,
    positions: BTreeMap<u16, usize>,
    twice: BTreeMap<u16, [FocilInclusionList; 2]>,
}

impl ObservedLists {
    pub fn new(rules: FocilRules) -> Self {
        ObservedLists { rules, lists: Vec::new(), positions: BTreeMap::new(), twice: BTreeMap::new() }
    }

    pub fn rules(&self) -> &FocilRules {
        &self.rules
    }

    pub fn lists(&self) -> &[FocilInclusionList] {
        &self.lists
    }

    /// Two lists that differ, both signed, of each seat that signed two for this batch.
    pub fn equivocations(&self) -> &BTreeMap<u16, [FocilInclusionList; 2]> {
        &self.twice
    }

    /// Keep a list (Lean `Rules.admits`). `keys` are the seats' in their order. One that is refused demands nothing, and is no reason to refuse a batch.
    pub fn admit(&mut self, list: FocilInclusionList, keys: &[Address]) -> Result<(), RefusalReason> {
        if self.twice.contains_key(&list.seat) {
            return Err(RefusalReason::FocilEquivocation { seat: list.seat });
        }
        let bytes = total(&list.entries);
        if bytes > u128::from(self.rules.max_il_bytes) {
            return Err(RefusalReason::OversizedBatch { bytes, cap: self.rules.max_il_bytes });
        }
        let ours = list.instance == self.rules.instance && list.log_seq == self.rules.log_seq;
        if !ours || !keys.get(usize::from(list.seat)).is_some_and(|k| signed_by(k, &list.message(), &list.signature)) {
            return Err(RefusalReason::BadListSignature { seat: list.seat });
        }
        let seat = list.seat;
        let Some(&at) = self.positions.get(&seat) else {
            self.positions.insert(seat, self.lists.len());
            self.lists.push(list);
            return Ok(());
        };
        // The same list under another signature is still the same list.
        if self.lists[at].entries == list.entries {
            return Ok(());
        }
        self.positions.remove(&seat);
        let first = self.lists.remove(at);
        for position in self.positions.values_mut() {
            if *position > at {
                *position -= 1;
            }
        }
        self.twice.insert(seat, [first, list]);
        Err(RefusalReason::FocilEquivocation { seat })
    }

    fn entries(&self) -> Vec<&[TxEntry]> {
        self.lists.iter().map(|l| l.entries.as_slice()).collect()
    }

    /// The batch that these lists make.
    pub fn pack(&self, valid: impl Fn(&TxEntry) -> bool) -> Vec<TxEntry> {
        pack_focil_union(self.rules.cap_bytes, &self.entries(), valid)
    }
}

/// The valid entries of all the lists, each once, by their rank (Lean `canonicalUnion`).
fn canonical_union(lists: &[&[TxEntry]], valid: impl Fn(&TxEntry) -> bool) -> Vec<TxEntry> {
    let mut all: Vec<TxEntry> = lists.iter().flat_map(|l| l.iter()).filter(|e| counts(&valid, e)).copied().collect();
    all.sort_unstable_by_key(|e| (e.rank(), e.bytes));
    all.dedup();
    all
}

/// The batch that a set of lists makes: by rank, each transaction that is not there yet and fits. It depends on what the lists name and on nothing else (Lean `packFocilUnion`, `pack_is_canonical`).
pub fn pack_focil_union(cap_bytes: u64, lists: &[&[TxEntry]], valid: impl Fn(&TxEntry) -> bool) -> Vec<TxEntry> {
    let (mut taken, mut there, mut used) = (Vec::new(), BTreeSet::new(), 0u64);
    for e in canonical_union(lists, valid) {
        if let Some(sum) = used.checked_add(e.bytes).filter(|s| *s <= cap_bytes) {
            if there.insert(e.digest) {
                used = sum;
                taken.push(e);
            }
        }
    }
    taken
}

/// Whether a seat that has seen the lists `seen` signs the batch `proposed` (Lean `honestVoterAcceptsAnchor`): all in it is valid, nothing is there twice, it is not too large, and each valid
/// transaction of the lists is in it, or did not fit behind those in it that rank before it.
pub fn verify_anchor_satisfies_focil(proposed: &[TxEntry], seen: &ObservedLists, valid: impl Fn(&TxEntry) -> bool) -> Result<(), RefusalReason> {
    let cap = seen.rules.cap_bytes;
    let mut there = BTreeSet::new();
    for e in proposed {
        if !counts(&valid, e) {
            return Err(RefusalReason::InvalidStuffingTx { digest: e.digest });
        }
        if !there.insert(e.digest) {
            return Err(RefusalReason::DuplicateTx { digest: e.digest });
        }
    }
    let bytes = total(proposed);
    if bytes > u128::from(cap) {
        return Err(RefusalReason::OversizedBatch { bytes, cap });
    }
    // By rank, each with the bytes of those before it.
    let mut ranked = proposed.to_vec();
    ranked.sort_unstable_by_key(TxEntry::rank);
    let mut sums = Vec::with_capacity(ranked.len() + 1);
    sums.push(0u128);
    for e in &ranked {
        sums.push(sums[sums.len() - 1] + u128::from(e.bytes));
    }
    for tx in seen.lists.iter().flat_map(|l| &l.entries) {
        if there.contains(&tx.digest) || !counts(&valid, tx) {
            continue;
        }
        let outranking = sums[ranked.partition_point(|e| e.rank() < tx.rank())];
        if outranking + u128::from(tx.bytes) <= u128::from(cap) {
            return Err(RefusalReason::MissingDemandedTx { digest: tx.digest });
        }
    }
    Ok(())
}

/// The digest of all that the lists demand, under the instance and the batch's number: two that have the same demands have the same one, whatever lists they came in.
pub fn focil_union_commitment(seen: &ObservedLists, valid: impl Fn(&TxEntry) -> bool) -> [u8; 32] {
    let union = canonical_union(&seen.entries(), valid);
    let mut bytes = Vec::with_capacity(union.len() * ENTRY_BYTES);
    union.iter().for_each(|e| put(&mut bytes, e));
    let d = digest50_framed(b"solana-squared/focil-union/v1", &[&seen.rules.instance, &seen.rules.log_seq.to_le_bytes(), &bytes]);
    d[..32].try_into().expect("32 bytes")
}

#[cfg(test)]
mod tests {
    use super::*;

    const RULES: FocilRules = FocilRules { instance: [7; 32], log_seq: 41, max_il_bytes: 100, cap_bytes: 10 };

    fn tx(d: u8, bytes: u64, fee_rate: u64) -> TxEntry {
        TxEntry { digest: [d; 32], bytes, fee_rate }
    }

    /// `99` is the digest of what is not valid.
    fn valid(e: &TxEntry) -> bool {
        e.digest != [99; 32]
    }

    fn key(seat: u16) -> SigningKey {
        SigningKey::from_bytes(&[seat as u8 + 1; 32])
    }

    fn keys() -> Vec<Address> {
        (0..4).map(|s| key(s).verifying_key().to_bytes()).collect()
    }

    fn list(seat: u16, entries: &[TxEntry]) -> FocilInclusionList {
        FocilInclusionList::sign(&key(seat), RULES.instance, RULES.log_seq, seat, entries.to_vec())
    }

    fn seen_under(rules: FocilRules, lists: &[&[TxEntry]]) -> ObservedLists {
        let mut seen = ObservedLists::new(rules);
        for (i, l) in lists.iter().enumerate() {
            seen.admit(list(i as u16 % 4, l), &keys()).expect("a list that is signed");
        }
        seen
    }

    fn seen(lists: &[&[TxEntry]]) -> ObservedLists {
        seen_under(RULES, lists)
    }

    fn verdict(proposed: &[TxEntry], demanded: &[TxEntry]) -> Result<(), RefusalReason> {
        verify_anchor_satisfies_focil(proposed, &seen(&[demanded]), valid)
    }

    // The transactions of the Lean file's `tooth_empty_stuffing_refused`.
    fn wanted() -> TxEntry {
        tx(50, 4, 5)
    }
    fn dear() -> TxEntry {
        tx(30, 5, 6)
    }

    #[test]
    fn stuffing_is_refused_each_for_its_reason() {
        let (wanted, dear) = (wanted(), dear());
        let missing = Err(RefusalReason::MissingDemandedTx { digest: wanted.digest });
        assert_eq!(verdict(&[], &[wanted]), missing);
        assert_eq!(verdict(&[tx(99, 10, 9)], &[wanted]), Err(RefusalReason::InvalidStuffingTx { digest: [99; 32] }));
        assert_eq!(verdict(&[tx(3, 0, 9)], &[wanted]), Err(RefusalReason::InvalidStuffingTx { digest: [3; 32] }));
        assert_eq!(verdict(&[dear, dear], &[wanted]), Err(RefusalReason::DuplicateTx { digest: dear.digest }));
        assert_eq!(verdict(&[tx(20, 11, 1)], &[wanted]), Err(RefusalReason::OversizedBatch { bytes: 11, cap: 10 }));
        // Full, of what pays less, or as much under a higher digest.
        assert_eq!(verdict(&[tx(20, 10, 1)], &[wanted]), missing);
        assert_eq!(verdict(&[tx(51, 10, 5)], &[wanted]), missing);
        assert_eq!(verdict(&[dear, wanted], &[wanted]), Ok(()));
    }

    #[test]
    fn a_batch_full_of_what_ranks_before_is_accepted_to_the_byte() {
        assert_eq!(verdict(&[tx(30, 7, 6)], &[wanted()]), Ok(()));
        assert_eq!(verdict(&[tx(30, 6, 6)], &[wanted()]), Err(RefusalReason::MissingDemandedTx { digest: [50; 32] }));
        assert_eq!(verdict(&[tx(49, 7, 5)], &[wanted()]), Ok(()));
    }

    #[test]
    fn what_is_not_valid_demands_nothing() {
        assert_eq!(verdict(&[], &[tx(99, 4, 9), tx(3, 0, 9)]), Ok(()));
    }

    #[test]
    fn sums_do_not_wrap() {
        let rules = FocilRules { max_il_bytes: u64::MAX, cap_bytes: u64::MAX, ..RULES };
        let (a, b) = (tx(1, u64::MAX, 9), tx(2, 2, 1));
        let s = seen_under(rules, &[&[a], &[b]]);
        assert_eq!(s.pack(valid), [a]);
        assert_eq!(verify_anchor_satisfies_focil(&[a], &s, valid), Ok(()));
        assert_eq!(verify_anchor_satisfies_focil(&[a, b], &s, valid), Err(RefusalReason::OversizedBatch { bytes: u128::from(u64::MAX) + 2, cap: u64::MAX }));
        let mut s = ObservedLists::new(rules);
        assert!(matches!(s.admit(list(0, &[a, b]), &keys()), Err(RefusalReason::OversizedBatch { .. })));
    }

    #[test]
    fn a_list_counts_only_as_its_seat_signed_it_for_this_batch() {
        let good = list(1, &[wanted()]);
        let mut s = ObservedLists::new(RULES);
        let bad = |l: FocilInclusionList| (l.seat, ObservedLists::new(RULES).admit(l, &keys()));
        let other_batch = FocilInclusionList::sign(&key(1), RULES.instance, 42, 1, vec![wanted()]);
        let other_instance = FocilInclusionList::sign(&key(1), [8; 32], 41, 1, vec![wanted()]);
        let mut renumbered = other_batch.clone();
        renumbered.log_seq = 41;
        let mut dearer = good.clone();
        dearer.entries[0].fee_rate += 1;
        let mut longer = good.clone();
        longer.entries.push(dear());
        let mut anothers = good.clone();
        anothers.seat = 2;
        let mut nobodys = good.clone();
        nobodys.seat = 4;
        let mut bent = good.clone();
        bent.signature[5] ^= 1;
        for l in [other_batch, other_instance, renumbered, dearer, longer, anothers, nobodys, bent] {
            let (seat, r) = bad(l);
            assert_eq!(r, Err(RefusalReason::BadListSignature { seat }));
        }
        let long = list(1, &[tx(1, 60, 1), tx(2, 41, 1)]);
        assert_eq!(s.admit(long, &keys()), Err(RefusalReason::OversizedBatch { bytes: 101, cap: 100 }));
        assert!(s.lists().is_empty());
        assert_eq!(verify_anchor_satisfies_focil(&[], &s, valid), Ok(()));
        s.admit(good.clone(), &keys()).unwrap();
        s.admit(good, &keys()).unwrap();
        assert_eq!(s.lists().len(), 1);
        assert_eq!(verify_anchor_satisfies_focil(&[], &s, valid), Err(RefusalReason::MissingDemandedTx { digest: [50; 32] }));
    }

    /// A seat that signs many lists for a batch has two of them kept and demands nothing, in whichever order they come; the other seats' lists count as before.
    #[test]
    fn a_seat_has_one_list_a_batch() {
        let (a, b) = (list(1, &[wanted()]), list(1, &[dear()]));
        let twice = Err(RefusalReason::FocilEquivocation { seat: 1 });
        for (first, second) in [(&a, &b), (&b, &a)] {
            let mut s = ObservedLists::new(RULES);
            s.admit(first.clone(), &keys()).unwrap();
            // What the seat did not sign says nothing against it.
            let mut forged = second.clone();
            forged.signature[5] ^= 1;
            assert_eq!(s.admit(forged, &keys()), Err(RefusalReason::BadListSignature { seat: 1 }));
            assert_eq!((s.lists().len(), s.equivocations().len()), (1, 0));
            assert_eq!(s.admit(second.clone(), &keys()), twice);
            for i in 0..50 {
                assert_eq!(s.admit(list(1, &[tx(i, 1, 9)]), &keys()), twice);
            }
            assert_eq!(s.admit(first.clone(), &keys()), twice);
            assert!(s.lists().is_empty());
            assert_eq!(s.equivocations()[&1], [first.clone(), second.clone()]);
            assert_eq!(verify_anchor_satisfies_focil(&[], &s, valid), Ok(()));
            s.admit(list(2, &[wanted()]), &keys()).unwrap();
            assert_eq!(verify_anchor_satisfies_focil(&[], &s, valid), Err(RefusalReason::MissingDemandedTx { digest: wanted().digest }));
            assert_eq!(s.pack(valid), [wanted()]);
        }
    }

    #[test]
    fn a_list_is_read_as_it_was_written() {
        for l in [list(3, &[]), list(2, &[wanted(), dear()])] {
            let b = l.to_bytes();
            assert_eq!(FocilInclusionList::from_bytes(&b), Some(l));
            for n in 0..b.len() {
                assert_eq!(FocilInclusionList::from_bytes(&b[..n]), None);
            }
            assert_eq!(FocilInclusionList::from_bytes(&[b.as_slice(), &[0]].concat()), None);
            assert_eq!(FocilInclusionList::from_bytes(&[&[b[0] ^ 1], &b[1..]].concat()), None);
        }
    }

    #[test]
    fn the_union_and_its_commitment_forget_how_the_lists_came() {
        let (a, b, c) = (wanted(), dear(), tx(99, 1, 1));
        let one = seen(&[&[a, b], &[b, c]]);
        let two = seen(&[&[], &[b], &[a], &[a, b]]);
        assert_eq!(one.pack(valid), [b, a]);
        assert_eq!(one.pack(valid), two.pack(valid));
        let d = focil_union_commitment(&one, valid);
        assert_eq!(d, focil_union_commitment(&two, valid));
        assert_ne!(d, focil_union_commitment(&seen(&[&[a]]), valid));
        assert_ne!(d, focil_union_commitment(&seen(&[&[a, tx(30, 5, 7)]]), valid));
        assert_ne!(d, focil_union_commitment(&one, |_| true));
        let mut later = one.clone();
        later.rules.log_seq += 1;
        assert_ne!(d, focil_union_commitment(&later, valid));
    }

    /// The Lean definitions word for word, on small lists: the same batch and the same verdict. And the leader's batch is accepted by every seat that has some of its lists.
    #[test]
    fn agrees_with_the_definitions_and_never_stalls_an_honest_leader() {
        let mut state = 0x9E37_79B9_7F4A_7C15u64;
        let mut below = |n: u64| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state >> 20) % n
        };
        let before = |a: &TxEntry, b: &TxEntry| a.fee_rate > b.fee_rate || a.fee_rate == b.fee_rate && a.digest < b.digest;
        let (mut refused, mut accepted, mut full) = (0, 0, 0);
        for _ in 0..4000 {
            // Few digests, so that they repeat, some with other sizes and fees; `6` is not valid.
            let mut some = |most: u64| -> Vec<TxEntry> { (0..below(most)).map(|_| tx(below(7) as u8, below(5), below(3))).collect() };
            let lists: Vec<Vec<TxEntry>> = (0..3).map(|_| some(5)).collect();
            let proposed = some(5);
            let ok = |e: &TxEntry| e.digest != [6; 32];
            let refs: Vec<&[TxEntry]> = lists.iter().map(Vec::as_slice).collect();

            let mut all: Vec<TxEntry> = lists.concat().into_iter().filter(|e| e.bytes > 0 && ok(e)).collect();
            all.sort_by(|a, b| b.fee_rate.cmp(&a.fee_rate).then(a.digest.cmp(&b.digest)).then(a.bytes.cmp(&b.bytes)));
            let mut want: Vec<TxEntry> = vec![];
            for e in &all {
                if want.iter().all(|x| x.digest != e.digest) && want.iter().map(|x| x.bytes).sum::<u64>() + e.bytes <= 10 {
                    want.push(*e);
                }
            }
            let batch = pack_focil_union(10, &refs, ok);
            assert_eq!(batch, want);
            full += usize::from(all.iter().any(|e| batch.iter().all(|x| x.digest != e.digest)));

            // Unsigned here: the signatures have their own test.
            let having = |ls: &[Vec<TxEntry>]| ObservedLists {
                rules: RULES,
                positions: (0..ls.len()).map(|i| (i as u16, i)).collect(),
                lists: ls.iter().enumerate().map(|(i, l)| FocilInclusionList { instance: RULES.instance, log_seq: RULES.log_seq, seat: i as u16, entries: l.clone(), signature: [0; 64] }).collect(),
                twice: BTreeMap::new(),
            };
            for voter in [&lists[..], &lists[..1], &lists[1..]] {
                assert_eq!(verify_anchor_satisfies_focil(&batch, &having(voter), ok), Ok(()));
            }

            let sound = proposed.iter().all(|e| e.bytes > 0 && ok(e))
                && proposed.iter().enumerate().all(|(i, a)| proposed[..i].iter().all(|b| a.digest != b.digest))
                && proposed.iter().map(|e| e.bytes).sum::<u64>() <= 10;
            let served = all.iter().all(|t| {
                proposed.iter().any(|x| x.digest == t.digest) || proposed.iter().filter(|x| before(x, t)).map(|x| x.bytes).sum::<u64>() + t.bytes > 10
            });
            let got = verify_anchor_satisfies_focil(&proposed, &having(&lists), ok);
            assert_eq!(got.is_ok(), sound && served, "{proposed:?} for {lists:?}: {got:?}");
            if got.is_ok() { accepted += 1 } else { refused += 1 }
        }
        assert!(refused > 100 && accepted > 20 && full > 100, "{refused} refused, {accepted} accepted, {full} full");
    }
}
