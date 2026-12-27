// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a layer opens, for whom, and when. The first seven are `pqtr-tske`'s tests of its `roundkey`, for the threshold `n - f`; the six rounds are `pqtr-bft`'s fixture `six_rounds_n7`.
use std::collections::BTreeSet;

use super::super::flow_curve::{FLOW_DEGREE, FLOW_RANK, FlowBatchAggregate, FlowKeyDeal};
use super::super::flow_share_proof::{FlowShareKeys, verify_flow_share};
use super::*;

const HERE: [u8; 32] = [9; 32];

/// A seat's seeds of an epoch, from its test master.
fn epoch_seeds(setup: &Arc<RoundSetup>, seat: u32) -> RoundSeeds {
    let master = keccak(&[b"test-round-master", &seat.to_le_bytes()]);
    RoundSeeds::generate(setup.clone(), seat, &master)
}

/// Every member of an epoch of round keys, with all pads granted.
fn books_of(setup: RoundSetup) -> (Arc<RoundKeys>, Vec<RoundBook>) {
    let n = setup.n as u32;
    let setup = Arc::new(setup);
    let seeds: Vec<RoundSeeds> = (0..n).map(|seat| epoch_seeds(&setup, seat)).collect();
    let keys = Arc::new(RoundKeys { setup, roots: seeds.iter().map(|s| (s.seat, s.root())).collect() });
    let grants: Vec<Vec<Vec<Share>>> = seeds.iter().map(|holder| (0..n).map(|dealer| holder.grant(dealer)).collect()).collect();
    let mut books: Vec<RoundBook> = seeds.into_iter().map(|s| RoundBook::new(keys.clone(), s)).collect();
    for (holder, per_dealer) in grants.into_iter().enumerate() {
        for (dealer, grant) in per_dealer.into_iter().enumerate() {
            books[dealer].receive(holder as u32, grant);
        }
    }
    (keys, books)
}

fn epoch_books(n: usize, f: usize, seqs: u32, rounds: u32) -> (Arc<RoundKeys>, Vec<RoundBook>) {
    books_of(RoundSetup::new(HERE, 1, n, f, 1, seqs, rounds).unwrap())
}

fn bind(seat: u32, round: u64) -> Binding {
    Binding { seq: 1, round, seat, batch: [7; 50] }
}

/// The seeds that these seats send in a round of number 1, as their layers carry them. They are made again from the test masters: a book gives up its seed of a round once, in the layer it
/// makes.
fn seeds_of(keys: &RoundKeys, round: u64, seats: impl IntoIterator<Item = u32>) -> BTreeMap<u32, Seed> {
    let index = keys.setup.index(1, round).unwrap();
    seats.into_iter().map(|s| (s, epoch_seeds(&keys.setup, s).open(index).unwrap().seed)).collect()
}

/// The pad that `holder` granted for the round at `index`, if any.
fn granted(book: &RoundBook, holder: u32, index: u32) -> Option<Share> {
    book.pads.get(&holder)?.get(index as usize).copied()
}

/// Every pad that a member's memory yields for the round at `index`: a granted one, or the stand-in for a holder that granted none.
fn held(book: &RoundBook, index: u32) -> Vec<(u32, Share)> {
    (0..book.keys.setup.n as u32).filter_map(|m| Some((m, granted(book, m, index).or_else(|| book.seeds.stand_in(m, index))?))).collect()
}

/// The layer of [`RoundBook::layer`] from a memory that is kept: what a seat off the rules does with what it holds.
fn layer_unspent(book: &RoundBook, bind: &Binding, payload: &[u8]) -> Option<RoundLayer> {
    book.make(book.keys.setup.index(bind.seq, bind.round)?, bind, payload)
}

/// Choices for the tests, from a hash.
struct Pick(Hash, u64);

impl Pick {
    fn below(&mut self, bound: usize) -> usize {
        self.1 += 1;
        let h = keccak(&[&self.0, &self.1.to_le_bytes()]);
        (u64::from_le_bytes(h[..8].try_into().unwrap()) % bound as u64) as usize
    }
}

/// A sealing key is there with any `n - f` seeds of its round and with no fewer, for rosters of `3f + 1`, `3f + 2` and `3f + 3` seats, whichever seats send theirs.
#[test]
fn a_layer_opens_with_any_quorum_of_seeds_of_its_round_and_no_fewer() {
    for (n, f) in [(4usize, 1usize), (7, 2), (8, 2), (9, 2), (13, 4), (27, 8)] {
        let (keys, mut books) = epoch_books(n, f, 1, 3);
        let t = keys.setup.threshold();
        assert_eq!(t, n - f);
        let mut x = Pick(keccak(&[b"test-round-layer-subsets", &[n as u8]]), 0);
        for dealer in [0, (n - 1) as u32] {
            let b = bind(dealer, 1);
            let layer = books[dealer as usize].layer(&b, b"payload").unwrap();
            assert_eq!((layer.corrections.len(), layer.tags.len()), (n - t, n));
            let mut keys_seen = BTreeSet::new();
            for _ in 0..12 {
                let mut seats: Vec<u32> = (0..n as u32).collect();
                for i in 0..n {
                    seats.swap(i, i + x.below(n - i));
                }
                let enough = seeds_of(&keys, 1, seats[..t].iter().copied());
                let opened = keys.open(&b, &layer, &enough).unwrap();
                assert_eq!(opened.payload, b"payload");
                keys_seen.insert(opened.key);
                let short = seeds_of(&keys, 1, seats[..t - 1].iter().copied());
                assert_eq!(keys.open(&b, &layer, &short).err(), Some(LayerError::TooFew { valid: t - 1, need: t }));
            }
            assert_eq!(keys_seen.len(), 1, "one sealing key whichever seats send their seeds");
            // The pads that the holders granted another dealer are no shares of this dealer's key.
            let index = keys.setup.index(1, 1).unwrap();
            let theirs = (0..n as u32).map(|m| (m, granted(&books[1], m, index).unwrap()));
            assert_eq!(keys.open_with_pads(&b, &layer, theirs).err(), Some(LayerError::TooFew { valid: 0, need: t }));
            // Seeds of another round are no shares of this round's key.
            let other = seeds_of(&keys, 2, 0..n as u32);
            assert_eq!(keys.open(&b, &layer, &other).err(), Some(LayerError::TooFew { valid: 0, need: t }));
            // The same member's key of another round is another key.
            let later = books[dealer as usize].layer(&bind(dealer, 2), b"payload").unwrap();
            let all2 = seeds_of(&keys, 2, 0..n as u32);
            assert!(!keys_seen.contains(&keys.open(&bind(dealer, 2), &later, &all2).unwrap().key));
        }
    }
    // Rosters that have no threshold above a third, no point for each seat, or no round.
    for (n, f, seqs, rounds) in [(3, 1, 1, 1), (6, 2, 1, 1), (0, 0, 1, 1), (MOST_SEATS + 1, 0, 1, 1), (4, 1, 0, 1), (4, 1, 1, 0), (4, 1, 1 << 20, 1 << 20)] {
        assert!(RoundSetup::new(HERE, 1, n, f, 1, seqs, rounds).is_none(), "{n} {f} {seqs} {rounds}");
    }
    assert_eq!(RoundSetup::new(HERE, 1, 1, 0, 1, 1, 1).unwrap().threshold(), 1);
}

/// What an opener refuses: a seed that is not the committed one of the round, a layer of another vote, and every field that was changed.
#[test]
fn a_layer_is_bound_to_its_seed_commitment_its_round_and_its_vote() {
    let (keys, mut books) = epoch_books(7, 2, 2, 3);
    let b = bind(2, 1);
    let layer = books[2].layer(&b, b"payload").unwrap();
    let all = seeds_of(&keys, 1, 0..7);
    let open = |b: &Binding, l: &RoundLayer| keys.open(b, l, &all).map(|o| o.payload);
    assert_eq!(open(&b, &layer).unwrap(), b"payload");

    // The seed commitment: by seat, by number and by round.
    assert!(keys.seed_ok(2, 1, 1, &layer.opening));
    assert!(!keys.seed_ok(2, 1, 0, &layer.opening));
    assert!(!keys.seed_ok(2, 2, 1, &layer.opening));
    assert!(!keys.seed_ok(3, 1, 1, &layer.opening));
    assert!(!keys.seed_ok(2, 1, 3, &layer.opening));
    let mut forged = layer.clone();
    forged.opening.seed[0] ^= 1;
    assert!(!keys.seed_ok(2, 1, 1, &forged.opening));
    assert_eq!(open(&b, &forged).err(), Some(LayerError::Seed));
    // Committed seeds alone count as sent.
    assert!(keys.seeds(1, 1, [(2, &forged), (3, &layer)]).is_empty());
    assert_eq!(keys.seeds(1, 1, [(2, &layer)]).len(), 1);
    // A seed opened at another round's place is refused, also from its owner.
    let mut moved = layer.clone();
    moved.opening = books[2].layer(&bind(2, 0), b"").unwrap().opening;
    assert_eq!(open(&b, &moved).err(), Some(LayerError::Seed));

    // The vote: number, round, seat and batch.
    for other in [Binding { round: 2, ..b }, Binding { seq: 2, ..b }, Binding { seat: 3, ..b }] {
        assert!(open(&other, &layer).is_err());
    }
    assert_eq!(open(&Binding { batch: [8; 50], ..b }, &layer).err(), Some(LayerError::Payload));
    // Another committee's keys, with the same seeds and roots: the instance is in everything.
    let elsewhere = RoundKeys { setup: Arc::new(RoundSetup::new([10; 32], 1, 7, 2, 1, 2, 3).unwrap()), roots: keys.roots.clone() };
    assert_eq!(elsewhere.open(&b, &layer, &all).err(), Some(LayerError::Seed));

    // Changed fields.
    let mut l = layer.clone();
    *l.inner.last_mut().unwrap() ^= 1;
    assert_eq!(open(&b, &l).err(), Some(LayerError::Payload));
    let mut l = layer.clone();
    l.inner[0] ^= 1;
    assert_eq!(open(&b, &l).err(), Some(LayerError::Key));
    let mut l = layer.clone();
    l.corrections.pop();
    assert_eq!(open(&b, &l).err(), Some(LayerError::Shape));
    let mut l = layer.clone();
    l.tags.push([0; TAG_LEN]);
    assert_eq!(open(&b, &l).err(), Some(LayerError::Shape));
    // A changed correction or tag takes one seat's share away: with all seven seeds the layer still opens, with exactly five that have that seat among them it does not.
    let mut l = layer.clone();
    l.corrections[1][3] ^= 1;
    assert_eq!(open(&b, &l).unwrap(), b"payload");
    assert_eq!(keys.open(&b, &l, &seeds_of(&keys, 1, [0, 1, 2, 3, 6])).err(), Some(LayerError::TooFew { valid: 4, need: 5 }));
    let mut l = layer.clone();
    l.tags[0][0] ^= 1;
    assert_eq!(keys.open(&b, &l, &seeds_of(&keys, 1, [0, 1, 2, 3, 4])).err(), Some(LayerError::TooFew { valid: 4, need: 5 }));
}

/// A holder can grant a dealer pads that its seeds will not yield, and the dealer cannot tell. The tags then drop that holder's share and nothing else: the layer opens with any `n - f` other
/// seeds. A holder that granted nothing is in the same place.
#[test]
fn a_false_or_missing_pad_grant_costs_only_that_holders_share() {
    let (keys, mut books) = epoch_books(7, 2, 1, 2);
    let setup = keys.setup.clone();
    let fresh = |seat: u32| RoundBook::new(keys.clone(), epoch_seeds(&setup, seat));
    let lied_to = |books: &[RoundBook], holders: &[u32]| {
        let mut dealer = fresh(2);
        for &holder in holders {
            let mut grant = books[holder as usize].seeds.grant(2);
            if holder == 1 || holder == 6 {
                grant.iter_mut().for_each(|pad| pad[0] ^= 1);
            }
            dealer.receive(holder, grant);
        }
        dealer
    };
    // Seat 2 again, lied to by seat 1 (a seat of the first five) and by seat 6 (a corrected seat), and never granted anything by seat 4.
    let mut dealer = lied_to(&books, &[0, 1, 3, 5, 6]);
    // A second grant does not take the first one's place, and a grant of the wrong length is not kept.
    dealer.receive(0, vec![[0; WORDS]; 2]);
    dealer.receive(4, vec![[0; WORDS]; 3]);
    assert!(dealer.granted_by(0) && !dealer.granted_by(4));
    let b = bind(2, 0);
    let layer = dealer.layer(&b, b"payload").unwrap();
    let all = seeds_of(&keys, 0, 0..7);
    assert_eq!(keys.open(&b, &layer, &all).err(), Some(LayerError::TooFew { valid: 4, need: 5 }), "seats 1, 4 and 6 hold no share of this key");
    // The share that stands in for seat 4's is made of nothing that the dealer sends: not of its seed of this round, at any index.
    let index = setup.index(1, 0).unwrap();
    let guesses = [index, u32::MAX, 0, 1].map(|i| (4, setup.pad(&layer.opening.seed, 4, 2, i, true)));
    let pads = all.iter().map(|(&m, seed)| (m, setup.pad(seed, m, 2, index, true))).chain(guesses);
    assert_eq!(keys.open_with_pads(&b, &layer, pads).err(), Some(LayerError::TooFew { valid: 4, need: 5 }));
    // With two liars in place of three seats without a share, the five others open it, and the liars' seeds neither help nor hurt.
    let layer = lied_to(&books, &[0, 1, 3, 4, 5, 6]).layer(&b, b"payload").unwrap();
    for seats in [vec![0u32, 2, 3, 4, 5], (0..7).collect()] {
        assert_eq!(keys.open(&b, &layer, &seeds_of(&keys, 0, seats)).unwrap().payload, b"payload");
    }
    assert_eq!(keys.open(&b, &layer, &seeds_of(&keys, 0, [0, 1, 2, 3, 4])).err(), Some(LayerError::TooFew { valid: 4, need: 5 }));
    // The liars' own layers are as they would be.
    let l1 = books[1].layer(&bind(1, 0), b"mine").unwrap();
    assert_eq!(keys.open(&bind(1, 0), &l1, &seeds_of(&keys, 0, [1, 2, 3, 4, 5])).unwrap().payload, b"mine");
}

/// Once a member has made its layer of a round, its memory has nothing that yields the layer's sealing key: the pads it was granted for the round, its own among them, and its seed of the
/// round are gone, and it makes no second layer for the round. Every other round, of the same number and of the next, is as it was. Nobody else is touched: the layer opens with `n - f` seeds as
/// before, and the member's seed, which the layer carries, still counts toward the others' keys.
#[test]
fn a_member_that_made_its_layer_no_longer_opens_it() {
    let (keys, mut books) = epoch_books(7, 2, 2, 3);
    let t = keys.setup.threshold();
    let wiped: Vec<(u32, Share)> = (0..7).map(|m| (m, [0; WORDS])).collect();
    let before: Vec<Vec<(u32, Share)>> = (0..keys.setup.count()).map(|i| held(&books[3], i)).collect();
    let at = |seq: u64, round: u64| Binding { seq, ..bind(3, round) };
    let b = at(1, 1);
    let index = keys.setup.index(1, 1).unwrap();
    let sent = books[3].layer(&b, b"payload").unwrap();
    // What it held before the vote were the shares of the key.
    assert_eq!(keys.open_with_pads(&b, &sent, before[index as usize].clone()).unwrap().payload, b"payload");
    // What it holds after the vote opens nothing.
    assert_eq!(held(&books[3], index), wiped);
    assert_eq!(keys.open_with_pads(&b, &sent, held(&books[3], index)).err(), Some(LayerError::TooFew { valid: 0, need: t }));
    assert!(books[3].seeds.open(index).is_none());
    // A second layer for the round is not made: not the same one again, and not one for another batch or payload, which would seal twice under one key.
    assert!(books[3].layer(&b, b"payload").is_none());
    assert!(books[3].layer(&Binding { batch: [8; 50], ..b }, b"other").is_none());
    assert!(layer_unspent(&books[3], &b, b"payload").is_none());
    // Every other round is as it was, and its layer is the one that its pads open.
    for (seq, round) in [(1, 0), (1, 2), (2, 0), (2, 1), (2, 2)] {
        let i = keys.setup.index(seq, round).unwrap();
        assert_ne!(i, index);
        assert_eq!(held(&books[3], i), before[i as usize], "number {seq} round {round}");
        assert!(books[3].seeds.open(i).is_some());
        let layer = books[3].layer(&at(seq, round), b"next").unwrap();
        assert_eq!(keys.open_with_pads(&at(seq, round), &layer, before[i as usize].clone()).unwrap().payload, b"next");
        assert_eq!(held(&books[3], i), wiped);
    }
    // The layer is still what any five seeds of its round open, the sender's own among them or not.
    for seats in [[0, 1, 2, 3, 4], [0, 1, 2, 5, 6]] {
        assert_eq!(keys.open(&b, &sent, &seeds_of(&keys, 1, seats)).unwrap().payload, b"payload");
    }
    assert_eq!(seeds_of(&keys, 1, [3])[&3], sent.opening.seed);
    // And the sender still counts as a holder in the others' keys of the round, by the seed that its layer carries.
    let b0 = bind(0, 1);
    let theirs = books[0].layer(&b0, b"theirs").unwrap();
    let mut seeds = seeds_of(&keys, 1, [1, 2, 4, 5]);
    assert_eq!(keys.open(&b0, &theirs, &seeds).err(), Some(LayerError::TooFew { valid: 4, need: t }));
    seeds.extend(keys.seeds(1, 1, [(3, &sent)]));
    assert_eq!(keys.open(&b0, &theirs, &seeds).unwrap().payload, b"theirs");
}

/// A round's seed and pads are destroyed when its layer is made, those of the other rounds of a number when the number is erased, and a round outside the epoch has no layer.
#[test]
fn seeds_are_erased_by_number_and_absent_outside_the_epoch() {
    let (keys, mut books) = epoch_books(4, 1, 2, 2);
    assert_eq!(keys.setup.count(), 4);
    assert!(books[0].layer(&bind(0, 2), b"").is_none());
    assert!(books[0].layer(&Binding { seq: 3, ..bind(0, 0) }, b"").is_none());
    assert!(books[0].layer(&Binding { seq: 0, ..bind(0, 0) }, b"").is_none());
    // A member makes no layer of another seat's vote.
    assert!(books[0].layer(&bind(1, 0), b"").is_none());
    assert!(books[0].seeds.open(keys.setup.index(1, 0).unwrap()).is_none(), "and has spent the round by trying");
    let (keys, mut books) = epoch_books(4, 1, 2, 2);
    // The pads that a dealer was granted for a round are all the shares of its sealing key of that round: they open the layer it makes.
    let own_pads = |book: &RoundBook, seq: u64, round: u64| -> Vec<(u32, Share)> {
        let index = keys.setup.index(seq, round).unwrap();
        (0..4).map(|m| (m, granted(book, m, index).unwrap())).collect()
    };
    let wiped: Vec<(u32, Share)> = (0..4).map(|m| (m, [0; WORDS])).collect();
    let later = Binding { seq: 2, ..bind(0, 1) };
    let (before, before_later) = (own_pads(&books[0], 1, 1), own_pads(&books[0], 2, 1));
    let sent = books[0].layer(&bind(0, 1), b"payload").unwrap();
    assert_eq!(keys.open_with_pads(&bind(0, 1), &sent, before).unwrap().payload, b"payload");
    // Once the layer is made they are gone, before any lock: the dealer's memory does not open the layer it sent,
    assert_eq!(own_pads(&books[0], 1, 1), wiped);
    assert_eq!(keys.open_with_pads(&bind(0, 1), &sent, own_pads(&books[0], 1, 1)).err(), Some(LayerError::TooFew { valid: 0, need: 3 }));
    // and it makes no second layer for the round.
    assert!(books[0].layer(&bind(0, 1), b"payload").is_none());
    // Round 0 of the number, in which the dealer has sent no layer, is as it was: its pads open the layer that the dealer would send.
    let unsent = layer_unspent(&books[0], &bind(0, 0), b"payload").unwrap();
    let kept = own_pads(&books[0], 1, 0);
    assert_ne!(kept, wiped);
    assert_eq!(keys.open_with_pads(&bind(0, 0), &unsent, kept).unwrap().payload, b"payload");
    books[0].erase_seq(1);
    // After the erasure no round of the number has a pad or opens.
    for round in 0..2 {
        assert_eq!(own_pads(&books[0], 1, round), wiped);
    }
    assert_eq!(keys.open_with_pads(&bind(0, 0), &unsent, own_pads(&books[0], 1, 0)).err(), Some(LayerError::TooFew { valid: 0, need: 3 }));
    assert!(books[0].layer(&bind(0, 0), b"").is_none());
    assert!(books[0].layer(&bind(0, 1), b"").is_none());
    // The pads of the next number are as they were.
    assert_eq!(own_pads(&books[0], 2, 1), before_later);
    let sent_later = books[0].layer(&later, b"payload").unwrap();
    assert_eq!(keys.open_with_pads(&later, &sent_later, before_later).unwrap().payload, b"payload");
}

/// A holder that granted nothing gets a stand-in pad from a secret of the dealer's. That secret is one a round and goes when the round's layer is made, or with the number when none was, so the
/// dealer's memory after its vote does not open its layer even when enough holders granted nothing.
#[test]
fn stand_in_pads_are_erased_with_the_layer_and_with_the_number() {
    let setup = Arc::new(RoundSetup::new(HERE, 1, 4, 1, 1, 2, 2).unwrap());
    let seeds: Vec<RoundSeeds> = (0..4).map(|seat| epoch_seeds(&setup, seat)).collect();
    let keys = Arc::new(RoundKeys { setup: setup.clone(), roots: seeds.iter().map(|s| (s.seat, s.root())).collect() });
    // Holders 2 and 3 grant the dealer, seat 0, nothing.
    let grant = seeds[1].grant(0);
    let mut dealer = RoundBook::new(keys.clone(), seeds.into_iter().next().unwrap());
    dealer.receive(1, grant);
    let (zeroth, first, second) = (setup.index(1, 0).unwrap(), setup.index(1, 1).unwrap(), setup.index(2, 1).unwrap());
    let later = Binding { seq: 2, ..bind(0, 1) };
    let wiped: Vec<(u32, Share)> = vec![(0, [0; WORDS]), (1, [0; WORDS])];
    // What a stand-in seed that the dealer still holds makes of the pad of `holder` in the round at `index`.
    let from_kept = |dealer: &RoundBook, kept: u32, holder: u32, index: u32| dealer.seeds.spares[kept as usize].as_ref().map(|s| setup.pad(s, holder, 0, index, false));
    // Before the layer the dealer's memory yields a pad for every seat: two granted, two stand-ins.
    let before = held(&dealer, first);
    assert_eq!(before.len(), 4);
    let stood_in = before[2].1;
    assert_eq!(from_kept(&dealer, first, 2, first), Some(stood_in));
    let sent = dealer.layer(&bind(0, 1), b"payload").unwrap();
    // Its two granted pads are below the threshold of three; with the stand-ins it held, the layer opens.
    assert_eq!(keys.open_with_pads(&bind(0, 1), &sent, before[..2].to_vec()).err(), Some(LayerError::TooFew { valid: 2, need: 3 }));
    assert_eq!(keys.open_with_pads(&bind(0, 1), &sent, before).unwrap().payload, b"payload");
    // Making the layer destroyed the round's stand-in seed with the granted pads: what the dealer is left with opens nothing.
    assert_eq!(held(&dealer, first), wiped, "no stand-in pad once the layer is made");
    assert_eq!(keys.open_with_pads(&bind(0, 1), &sent, held(&dealer, first)).err(), Some(LayerError::TooFew { valid: 0, need: 3 }));
    assert!(dealer.layer(&bind(0, 1), b"").is_none());
    // Nor does a stand-in seed it still holds give the erased pad back.
    for kept in 0..setup.count() {
        assert_ne!(from_kept(&dealer, kept, 2, first), Some(stood_in));
    }
    // A round in which the dealer sent no layer keeps its stand-in seed until the number is erased.
    let unsent = layer_unspent(&dealer, &bind(0, 0), b"payload").unwrap();
    let before = held(&dealer, zeroth);
    assert_eq!(before.len(), 4);
    let stood_in = before[3].1;
    assert_eq!(keys.open_with_pads(&bind(0, 0), &unsent, before).unwrap().payload, b"payload");
    dealer.erase_seq(1);
    assert_eq!(held(&dealer, zeroth), wiped, "no stand-in pad after the erasure");
    assert_eq!(keys.open_with_pads(&bind(0, 0), &unsent, held(&dealer, zeroth)).err(), Some(LayerError::TooFew { valid: 0, need: 3 }));
    assert!(dealer.layer(&bind(0, 0), b"").is_none());
    for kept in 0..setup.count() {
        assert_ne!(from_kept(&dealer, kept, 3, zeroth), Some(stood_in));
    }
    // The next number is as it was.
    let before = held(&dealer, second);
    assert_eq!(before.len(), 4);
    let sent_later = dealer.layer(&later, b"payload").unwrap();
    assert_eq!(keys.open_with_pads(&later, &sent_later, before).unwrap().payload, b"payload");
}

/// A layer's bytes are those of one layer: the lengths by part are the lengths written, every layer that a roster can send reads back as itself, and nothing else is read.
#[test]
fn a_layers_bytes_are_its_own() {
    let shape = |siblings: usize, corrections: usize, tags: usize, inner: usize| RoundLayer {
        opening: SeedOpening { seed: [3; 32], path: Path { index: 5, siblings: vec![[1; 32]; siblings] } },
        corrections: vec![[0xfffe; WORDS]; corrections],
        tags: vec![[2; TAG_LEN]; tags],
        inner: vec![4; inner],
    };
    let empty = shape(0, 0, 0, 0).to_bytes().len();
    assert_eq!(empty, 32 + 4 + 1 + 2 + 2 + 4);
    for siblings in [0, 1, 10, MAX_SEED_DEPTH] {
        for corrections in [0, 1, 2, 33] {
            for tags in [0, 1, 100] {
                for inner in [0, 1, 17, 2878] {
                    let layer = shape(siblings, corrections, tags, inner);
                    let (seed, corr, tag, sealed) = layer.wire_len();
                    let bytes = layer.to_bytes();
                    assert_eq!(bytes.len(), seed + corr + tag + sealed);
                    assert_eq!((seed, corr, tag, sealed), (37 + 32 * siblings, 2 + 32 * corrections, 2 + 8 * tags, 4 + inner));
                    assert_eq!(RoundLayer::from_bytes(&bytes, 100).as_ref(), Some(&layer));
                    assert_eq!(RoundLayer::from_bytes(&[&bytes[..], &[0u8][..]].concat(), 100), None);
                    assert_eq!(RoundLayer::from_bytes(&bytes[..bytes.len() - 1], 100), None);
                    // A roster with fewer seats than the layer has shares for.
                    assert_eq!(RoundLayer::from_bytes(&bytes, 32).is_some(), corrections <= 32 && tags <= 32);
                }
            }
        }
    }
    // Not layers, whoever sends them.
    let deep = shape(MAX_SEED_DEPTH + 1, 0, 0, 0);
    assert!(!deep.well_formed() && RoundLayer::from_bytes(&deep.to_bytes(), 100).is_none());
    assert!(RoundLayer::from_bytes(&[], 100).is_none());
    // The layers that members make, and their digests: every field is in it.
    for (n, f) in [(4usize, 1usize), (7, 2), (10, 3), (100, 33)] {
        let (_, mut books) = epoch_books(n, f, 1, 2);
        for (round, payload) in [(0, vec![]), (1, vec![9; 2878])] {
            let layer = books[0].layer(&bind(0, round), &payload).unwrap();
            assert!(layer.well_formed());
            assert_eq!(layer.corrections.len(), f);
            assert_eq!(RoundLayer::from_bytes(&layer.to_bytes(), n), Some(layer.clone()));
            assert_eq!(layer.inner.len(), payload.len() + body::OVERHEAD);
            let mut digests = BTreeSet::from([layer.digest()]);
            for change in [
                (|l: &mut RoundLayer| l.opening.seed[31] ^= 1) as fn(&mut RoundLayer),
                |l| l.opening.path.index ^= 1,
                |l| l.opening.path.siblings[0][0] ^= 1,
                |l| l.corrections[0][0] ^= 1,
                |l| l.tags[3][7] ^= 1,
                |l| l.inner[40] ^= 1,
            ] {
                let mut l = layer.clone();
                change(&mut l);
                assert!(digests.insert(l.digest()));
            }
        }
    }
}

/// The six rounds of `pqtr-bft`'s fixture `six_rounds_n7`, in which every member on the rules precommits the batch `u` and `w` is locked. Seats 4 and 6 are off the rules; the others lock again
/// and again, as the rules let them:
///
/// | round | a quorum prevotes | who sees that in time and precommits |
/// |---|---|---|
/// | 0 | `u` | 1, 3 |
/// | 1 | `w` | nobody |
/// | 2 | `u` | 2, 5 |
/// | 3 | `w` | nobody |
/// | 4 | `u` | 0 |
/// | 5 | `w` | 1, 2, 3, 5, and 4 and 6 |
///
/// Returns the keys, the layers for `u` by (seat, round), those of round 5 for `w`, and for each member on the rules whether it had a layer left for round 5.
#[allow(clippy::type_complexity)]
fn six_rounds(setup: RoundSetup) -> (Arc<RoundKeys>, Vec<(u32, u64, RoundLayer)>, Vec<(u32, RoundLayer)>, Vec<(u32, bool)>) {
    let (keys, mut books) = books_of(setup);
    let (u, w) = ([0x75; 50], [0x77; 50]);
    let mut for_u = vec![];
    for (seat, round) in [(1u32, 0u64), (3, 0), (2, 2), (5, 2), (0, 4)] {
        let layer = books[seat as usize].layer(&Binding { seq: 1, round, seat, batch: u }, b"its share of u's sum").unwrap();
        for_u.push((seat, round, layer));
    }
    let (mut for_w, mut had) = (vec![], vec![]);
    for seat in [1u32, 2, 3, 5, 4, 6] {
        let layer = books[seat as usize].layer(&Binding { seq: 1, round: 5, seat, batch: w }, b"its share of w's sum");
        if ![4, 6].contains(&seat) {
            had.push((seat, layer.is_some()));
        }
        for_w.extend(layer.map(|l| (seat, l)));
    }
    (keys, for_u, for_w, had)
}

const OFF: [u32; 2] = [4, 6];

/// With a seed for each round, what the members gave for `u` stays shut: no round has the seeds of five precommits, and the seeds of other rounds are no shares of a round's keys. The lock of `w`
/// opens what its six precommits carry, with no further message.
#[test]
fn six_rounds_of_locking_again_leave_the_batch_that_lost_sealed() {
    let (keys, for_u, for_w, had) = six_rounds(RoundSetup::new(HERE, 1, 7, 2, 1, 1, 6).unwrap());
    assert!(had.iter().all(|h| h.1), "every member on the rules had a layer for its precommit of w");
    let setup = &keys.setup;
    // Everything that is out: the seeds that the layers carry, and those that the seats off the rules hold, of every round.
    let mut out: Vec<(u32, u64, Seed)> = for_u.iter().map(|(s, r, l)| (*s, *r, l.opening.seed)).collect();
    out.extend(for_w.iter().map(|(s, l)| (*s, 5, l.opening.seed)));
    for seat in OFF {
        let theirs = epoch_seeds(setup, seat);
        out.extend((0..6).map(|r| (seat, r, theirs.open(setup.index(1, r).unwrap()).unwrap().seed)));
    }
    for (seat, round, layer) in &for_u {
        let b = Binding { seq: 1, round: *round, seat: *seat, batch: [0x75; 50] };
        // By the seeds of its own round, which the commitments name:
        let of_round: BTreeMap<u32, Seed> = out.iter().filter(|o| o.1 == *round).map(|o| (o.0, o.2)).collect();
        let sent = if *round == 4 { 3 } else { 4 };
        assert_eq!(of_round.len(), sent);
        assert_eq!(keys.open(&b, layer, &of_round).err(), Some(LayerError::TooFew { valid: sent, need: 5 }), "seat {seat} round {round}");
        // And by every seed of any round, tried as a pad of this one.
        let index = setup.index(1, *round).unwrap();
        let tried = out.iter().map(|(m, _, seed)| (*m, setup.pad(seed, *m, *seat, index, true)));
        assert_eq!(keys.open_with_pads(&b, layer, tried).err(), Some(LayerError::TooFew { valid: sent, need: 5 }), "seat {seat} round {round}");
    }
    // The lock of w is its own opening.
    let layers: Vec<(u32, &RoundLayer)> = for_w.iter().map(|(s, l)| (*s, l)).collect();
    let opened = open_round_layers(&keys, 1, 5, &[0x77; 50], &layers);
    assert_eq!(opened.len(), 6);
    assert!(opened.values().all(|o| o.as_ref().is_ok_and(|o| o.payload == b"its share of w's sum")));
    // Under the root of another batch the same layers hold nothing.
    assert!(open_round_layers(&keys, 1, 5, &[0x75; 50], &layers).values().all(|o| *o == Err(LayerError::Payload)));
    // Four of them are not enough, whichever.
    assert!(open_round_layers(&keys, 1, 5, &[0x77; 50], &layers[..4]).values().all(|o| *o == Err(LayerError::TooFew { valid: 4, need: 5 })));
    // Two seats off the rules that send a layer of nothing: their seeds count, their layers open to nothing, and the four others' are open.
    let garbage = |seat: u32| {
        let mut l = for_w.iter().find(|x| x.0 == seat).unwrap().1.clone();
        l.inner.iter_mut().skip(32).for_each(|b| *b ^= 0x55);
        l
    };
    let (g4, g6) = (garbage(4), garbage(6));
    let with_garbage: Vec<(u32, &RoundLayer)> = for_w.iter().map(|(s, l)| (*s, if *s == 4 { &g4 } else if *s == 6 { &g6 } else { l })).collect();
    let opened = open_round_layers(&keys, 1, 5, &[0x77; 50], &with_garbage);
    assert_eq!(opened.values().filter(|o| o.is_ok()).count(), 4);
    assert!(OFF.iter().all(|s| opened[s] == Err(LayerError::Payload)));
}

/// The counterexample that the binding to the round answers. With one seed a number, sent with the precommit of any round, the same six rounds hand out the seed of every member on the rules,
/// and with them everything that those members gave for `u`, while `w` is locked.
#[test]
fn a_seed_that_ignores_the_round_opens_a_batch_that_lost() {
    let mut setup = RoundSetup::new(HERE, 1, 7, 2, 1, 1, 6).unwrap();
    setup.per_seq = true;
    let (keys, for_u, for_w, had) = six_rounds(setup);
    // Their one seed went with the precommit of u, so the precommits of w carry nothing but the two of the seats off the rules.
    assert!(had.iter().all(|h| !h.1));
    assert_eq!(for_w.iter().map(|x| x.0).collect::<Vec<_>>(), OFF);
    // Without the seats off the rules: the five seeds that the precommits of u carried, over three rounds, open each of them.
    let out: BTreeMap<u32, Seed> = for_u.iter().map(|(s, _, l)| (*s, l.opening.seed)).collect();
    assert_eq!(out.len(), 5);
    for (seat, round, layer) in &for_u {
        let b = Binding { seq: 1, round: *round, seat: *seat, batch: [0x75; 50] };
        assert_eq!(keys.open(&b, layer, &out).unwrap().payload, b"its share of u's sum", "seat {seat} round {round}");
    }
}

/// Bytes that a layer adds to a precommit, and the time to make and open one. `cargo test --profile measure ... -- --ignored --nocapture`.
#[test]
#[ignore = "measurement"]
fn measure_layers() {
    use std::time::Instant;
    for (n, f) in [(4usize, 1usize), (7, 2), (10, 3), (16, 5), (27, 8), (100, 33)] {
        let setup = Arc::new(RoundSetup::new(HERE, 1, n, f, 1, 256, 4).unwrap());
        let t = setup.threshold();
        let start = Instant::now();
        let own = epoch_seeds(&setup, 0);
        let commit_ms = start.elapsed().as_secs_f64() * 1e3;
        let seeds: Vec<RoundSeeds> = std::iter::once(own).chain((1..n as u32).map(|s| epoch_seeds(&setup, s))).collect();
        let keys = Arc::new(RoundKeys { setup: setup.clone(), roots: seeds.iter().map(|s| (s.seat, s.root())).collect() });
        let start = Instant::now();
        let grants: Vec<Vec<Share>> = seeds.iter().map(|s| s.grant(0)).collect();
        let grant_ms = start.elapsed().as_secs_f64() * 1e3 / n as f64;
        let grant_bytes = 2 * WORDS * setup.count() as usize;
        let sent: Vec<BTreeMap<u32, Seed>> = (0..3).map(|round| seeds.iter().take(t).map(|s| (s.seat, s.open(setup.index(1, round).unwrap()).unwrap().seed)).collect()).collect();
        let mut seeds = seeds.into_iter();
        let mut book = RoundBook::new(keys.clone(), seeds.next().unwrap());
        drop(seeds);
        for (holder, grant) in grants.into_iter().enumerate().skip(1) {
            book.receive(holder as u32, grant);
        }
        println!("n = {n}, f = {f}, threshold = {t}, {} seeds a member: commitment {commit_ms:.1} ms; grant to one dealer {grant_bytes} B, {grant_ms:.2} ms; to all {:.2} MB", setup.count(), (n - 1) as f64 * grant_bytes as f64 / 1e6);
        // Nothing; a share of a sum with a ticket's keys; the same with the proof of the share.
        for (round, payload) in [(0u64, 0usize), (1, 4_210 + 256), (2, 4_210 + 77_481 + 256)] {
            let (b, payload) = (bind(0, round), vec![5u8; payload]);
            let start = Instant::now();
            let layer = book.layer(&b, &payload).unwrap();
            let make = start.elapsed().as_secs_f64() * 1e3;
            let (seed, corrections, tags, inner) = layer.wire_len();
            let start = Instant::now();
            let opened = keys.open(&b, &layer, &sent[round as usize]).unwrap();
            let open = start.elapsed().as_secs_f64() * 1e3;
            assert_eq!(opened.payload, payload);
            println!("  payload {} B: seed and path {seed} B, corrections {corrections} B, tags {tags} B = {} B beside {inner} B sealed; make {make:.3} ms, open {open:.3} ms", payload.len(), seed + corrections + tags);
        }
    }
}

/// What a share of a sum costs to prove, beside what its layer costs. `cargo test --profile measure ... -- --ignored --nocapture`.
#[test]
#[ignore = "measurement"]
fn measure_a_proved_share_in_a_layer() {
    use std::time::Instant;
    let ms = |t: Instant| t.elapsed().as_secs_f64() * 1e3;
    let deal = FlowKeyDeal::deal_seeded([7; 32], 4, 3, 0, 0).unwrap();
    let start = Instant::now();
    let keys = FlowShareKeys::deal(&deal, 8, 4).unwrap();
    println!("the seats' share keys for 4 slots, four seats on four threads: {:.1} ms", ms(start));
    let seat = &deal.seat_secrets[2];
    let start = Instant::now();
    let prover = seat.share_prover(8, 4).unwrap();
    println!("one seat's prover for 4 slots: {:.1} ms ({:.1} ms a slot)", ms(start), ms(start) / 4.0);
    let sum = FlowBatchAggregate {
        venue_id: [5; 32],
        order_count: 2,
        u_sum: std::array::from_fn(|r| std::array::from_fn(|c| [(r * FLOW_DEGREE + c) as u64 * 0x9e37_79b9 + 1, (r * FLOW_DEGREE + c) as u64 * 0x85eb_ca6b + 2])),
        w_sum: [[0; 2]; FLOW_DEGREE],
    };
    assert_eq!(sum.u_sum.len(), FLOW_RANK);
    let mut times = vec![];
    let (mut share, mut proof) = (None, None);
    for slot in 9..12 {
        let start = Instant::now();
        let s = seat.partial_decrypt_in_slot(&prover, &sum, slot).unwrap();
        let share_ms = ms(start);
        let start = Instant::now();
        let p = seat.prove_share(&prover, &sum, &s).unwrap();
        let prove_ms = ms(start);
        let start = Instant::now();
        assert!(verify_flow_share(&keys, &sum, &s, &p));
        times.push((share_ms, prove_ms, ms(start)));
        (share, proof) = (Some(s), Some(p));
    }
    let (share, proof) = (share.unwrap().to_bytes(), proof.unwrap().to_bytes());
    for (share_ms, prove_ms, verify_ms) in &times {
        println!("share {share_ms:.2} ms, prove_share {prove_ms:.2} ms, verify_flow_share {verify_ms:.2} ms");
    }
    println!("share {} B, proof {} B", share.len(), proof.len());
    let (round_keys, mut books) = epoch_books(4, 1, 1, 2);
    for (round, payload) in [(0u64, share.clone()), (1, [&share[..], &proof[..]].concat())] {
        let b = bind(0, round);
        let start = Instant::now();
        let layer = books[0].layer(&b, &payload).unwrap();
        let make = ms(start);
        let start = Instant::now();
        let opened = round_keys.open(&b, &layer, &seeds_of(&round_keys, round, [0, 1, 2])).unwrap();
        println!("layer of {} B for a payload of {} B: make {make:.3} ms, open with its seeds made again {:.3} ms", layer.to_bytes().len(), payload.len(), ms(start));
        assert_eq!(opened.payload, payload);
    }
}
