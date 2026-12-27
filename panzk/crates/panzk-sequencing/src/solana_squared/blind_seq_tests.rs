// SPDX-License-Identifier: AGPL-3.0-or-later
//! Every refusal stands beside the control that is accepted.

use dsig_solana_wire::bridge_vault::members_root;
use dsig_solana_wire::bridge_vault::two_thirds_rule;
use ed25519_dalek::{Signer as _, SigningKey as Ed};

use super::*;

const BITS: u8 = 3;
const INSTANCE: [u8; 32] = [0x51; 32];

fn key(n: u8) -> Ed {
    Ed::from_bytes(&[n; 32])
}
fn addr(k: &Ed) -> Address {
    k.verifying_key().to_bytes()
}

/// Four members, one of them corrupt: quorum three, two open an order.
struct Fix {
    com: Committee,
    members: Vec<Member>,
}

fn fix(epoch: u64) -> Fix {
    let keys: Vec<Ed> = (1..=4).map(key).collect();
    let addrs: Vec<Address> = keys.iter().map(addr).collect();
    let roster = Handoff {
        instance: INSTANCE,
        epoch,
        prev_entry: [0; 32],
        prev_closing_batch: [0; 32],
        members_root: members_root(&HostKeccak256, addrs.as_flattened()),
        committee_size: 4,
        fault_bound: 1,
        quorum: two_thirds_rule(4, 1),
    };
    let members: Vec<Member> = (0..4).map(|i| Member::new(&roster, i, &[i as u8 + 9; 32], 7..9, 3, BITS).unwrap()).collect();
    let regs: Vec<_> = members.iter().zip(&keys).map(|(m, k)| m.register(&roster, |b| k.sign(b).to_bytes())).collect();
    Fix { com: Committee::new(roster, &addrs, BITS, &regs).unwrap(), members }
}

fn payload(n: u8) -> Payload {
    Payload { message: vec![n; 200 + n as usize], signatures: vec![[n; 64]] }
}

impl Fix {
    fn keys(&self, lane: Lane) -> impl Fn(u32) -> Result<Vec<PublishedTicketKey>, BlindError> + '_ {
        move |t| self.members.iter().map(|m| m.publish(&lane, t)).collect()
    }

    fn signed(&self, lane: Lane, ticket: u32, payer: &Ed, ciphertext: Vec<u8>) -> SealedOrder {
        let fee = vec![ticket as u8; 40];
        let fee_signature = payer.sign(&fee).to_bytes();
        let mut o = SealedOrder { ticket, payer: addr(payer), ciphertext, bits: 5_000, tip: 0, fee, fee_signature, void: None, signature: [0; 64] };
        o.signature = payer.sign(&o.digest(&lane)).to_bytes();
        o
    }

    fn order(&self, lane: Lane, ticket: u32, payer: &Ed, plaintext: &[u8]) -> SealedOrder {
        let access = self.com.access(&lane, ticket, &self.keys(lane)(ticket).unwrap()).unwrap();
        self.signed(lane, ticket, payer, seal(&access, &lane, &addr(payer), plaintext).unwrap())
    }

    fn batch(&self, lane: Lane, orders: Vec<SealedOrder>) -> (BlindBatch, Availability) {
        BlindBatch::new(lane, [3; 50], 0, orders, Vec::new(), [4; 50]).unwrap()
    }

    /// The members `who` prevote `b` in `round`, and the certificate if they are a quorum.
    fn prevote(&mut self, who: &[usize], round: u8, b: &BlindBatch, valid: Option<&Certificate>) -> Result<Certificate, BlindError> {
        let lane = Lane { round, ..b.lane };
        let votes: Vec<Vote> = who
            .iter()
            .filter_map(|&i| {
                let m = &mut self.members[i];
                let v = m.prevote(&self.com, lane, b, valid)?;
                m.sign(&[v]).pop()
            })
            .collect();
        Certificate::gather(&self.com, Ballot { lane: lane.into(), phase: Phase::Prevote, batch: b.root() }, &votes)
    }

    fn precommit(&mut self, who: &[usize], polka: &Certificate) -> Result<Certificate, BlindError> {
        let votes: Vec<Vote> = who.iter().filter_map(|&i| self.members[i].precommit(&self.com, polka).and_then(|b| self.members[i].sign(&[b]).pop())).collect();
        Certificate::gather(&self.com, Ballot { phase: Phase::Precommit, ..polka.ballot }, &votes)
    }
}

/// Five orders: two transactions, one that holds no transaction, one of garbled bytes, and one that the batch leaves out.
#[test]
fn a_locked_batch_opens_and_nothing_else_does() {
    let mut f = fix(2);
    let (lane, users) = (f.com.lane(7, 0), (10..15).map(key).collect::<Vec<_>>());
    let holders: Vec<Address> = users.iter().map(addr).collect();
    let mut orders: Vec<SealedOrder> = (0..3).map(|i| f.order(lane, i, &users[i as usize], &if i == 2 { vec![] } else { payload(i as u8).to_bytes() })).collect();
    let mut bent = f.order(lane, 3, &users[3], &payload(3).to_bytes()).ciphertext;
    let at = bent.len() - 60 - payload(3).to_bytes().len();
    bent[at] ^= 1;
    orders.push(f.signed(lane, 3, &users[3], bent));
    let left_out = f.order(lane, 4, &users[4], &payload(4).to_bytes());
    let (b, a) = f.batch(lane, orders);
    let matrix = b.matrix();
    let mut bytes = matrix.as_slice();
    for order in &b.orders {
        assert_eq!(bytes[..4], order.ticket.to_le_bytes());
        assert_eq!(bytes[4..8], (order.ciphertext.len() as u32).to_le_bytes());
        bytes = bytes[8..].strip_prefix(order.ciphertext.as_slice()).unwrap();
    }
    assert!(bytes.is_empty());
    b.check(&f.com, &[3; 50], 0, &holders, &a).unwrap();
    assert!(BlindBatch::sample_ok(&b.root(), &b.zoda, &a));

    let polka = f.prevote(&[0, 1, 3], 0, &b, None).unwrap();
    assert!(f.members[0].release(&f.com, &polka, &b, &[]).is_err(), "a prevote is no lock");
    let lock = f.precommit(&[0, 1, 2], &polka).unwrap();
    let opened: Vec<TicketRelease> = (0..3).map(|i| f.members[i].release(&f.com, &lock, &b, &[]).unwrap().unwrap()).collect();
    assert_eq!(f.members[0].release(&f.com, &lock, &b, &[]), Err(BlindError::Batch("released before")));

    let want = vec![Some(payload(0)), Some(payload(1)), None, None];
    for pair in [[0, 1], [1, 2], [0, 2]] {
        let some: Vec<_> = pair.iter().map(|&i: &usize| opened[i].clone()).collect();
        assert_eq!(f.com.open(&b, &f.keys(lane), &some).unwrap(), want);
        assert_eq!(f.com.open(&b, &f.keys(lane), &some[..1]), Err(BlindError::Short));
    }
    // The one left out: the releases do not reach its ticket, and with the corrupt member's share there is one.
    let access = f.com.access(&lane, 4, &f.keys(lane)(4).unwrap()).unwrap();
    let try_open = |r: &[TicketRelease]| access.decrypt(&context(&lane, &left_out.payer), &left_out.ciphertext, r);
    let mut all = opened.clone();
    all.push(f.members[3].leak(&lane, &[4]).unwrap());
    assert!(try_open(&all).is_err());
    // An honest member cannot be made to give it later: it erased the round.
    assert!(f.members[1].leak(&lane, &[4]).is_err());
    let control = fix(2);
    assert_eq!(try_open(&[control.members[1].leak(&lane, &[4]).unwrap(), all[3].clone()]).unwrap(), payload(4).to_bytes());
    // Who gave it is convicted, and who released what the lock asks for is not.
    assert!(f.com.convicts_opening(&lock, &b, &all[3].opening(4).unwrap()));
    assert!(!f.com.convicts_opening(&lock, &b, &opened[0].opening(1).unwrap()));
}

/// Round 0's proposal gets two prevotes of four. Its orders are sealed anew for round 1, which locks: with the shares of
/// round 1 and the corrupt member's of round 0, round 0's ciphertext stays shut (Lean `no_cross_round_share_leak`).
#[test]
fn a_failed_rounds_shares_do_not_add_up() {
    let mut f = fix(0);
    let u = key(10);
    let (l0, l1) = (f.com.lane(8, 0), f.com.lane(8, 1));
    let first = f.order(l0, 0, &u, &payload(1).to_bytes());
    let (b0, _) = f.batch(l0, vec![first.clone()]);
    assert_eq!(f.prevote(&[0, 3], 0, &b0, None).unwrap_err(), BlindError::Certificate("no quorum"));
    // The ciphertext of round 0 is not one of round 1.
    let (stale, a) = f.batch(l1, vec![first.clone()]);
    assert_eq!(stale.check(&f.com, &[3; 50], 0, &[addr(&u)], &a), Err(BlindError::Order(0, "sealed to another ticket or round")));
    let again = f.order(l1, 0, &u, &payload(1).to_bytes());
    let (b1, a) = f.batch(l1, vec![again]);
    b1.check(&f.com, &[3; 50], 0, &[addr(&u)], &a).unwrap();
    let leaked = f.members[3].leak(&l0, &[0]).unwrap();
    let polka = f.prevote(&[0, 1, 2], 1, &b1, None).unwrap();
    let lock = f.precommit(&[0, 1, 2], &polka).unwrap();
    let mut r: Vec<_> = (0..3).map(|i| f.members[i].release(&f.com, &lock, &b1, &[]).unwrap().unwrap()).collect();
    assert_eq!(f.com.open(&b1, &f.keys(l1), &r).unwrap(), [Some(payload(1))]);
    r.push(leaked.clone());
    let access = f.com.access(&l0, 0, &f.keys(l0)(0).unwrap()).unwrap();
    assert!(access.decrypt(&context(&l0, &addr(&u)), &first.ciphertext, &r).is_err());
    assert!(f.com.convicts_opening(&lock, &b1, &leaked.opening(0).unwrap()));
}

/// Three members precommit in round 0 and one of the certificates' votes is lost: nobody has the lock, two members are locked.
/// Another batch gets no quorum in round 1, and the first one does, proposed again as it was sealed.
#[test]
fn one_sequence_number_locks_one_batch() {
    let mut f = fix(0);
    let u = key(10);
    let (l0, l1) = (f.com.lane(7, 0), f.com.lane(7, 1));
    let (b0, _) = f.batch(l0, vec![f.order(l0, 0, &u, &payload(1).to_bytes())]);
    let (other, _) = f.batch(l1, vec![f.order(l1, 0, &u, &payload(2).to_bytes())]);
    let polka = f.prevote(&[0, 1, 2], 0, &b0, None).unwrap();
    assert!(f.precommit(&[0, 1], &polka).is_err());
    assert!(f.members[0].prevote(&f.com, l0, &other, None).is_none(), "prevoted in this round");
    assert!(f.prevote(&[0, 1, 2, 3], 1, &other, None).is_err(), "two are locked and two may");
    assert!(f.members[0].prevote(&f.com, l1, &b0, None).is_none(), "sealed before, and no quorum shown");
    let polka1 = f.prevote(&[0, 1], 1, &b0, Some(&polka));
    assert!(polka1.is_err(), "two of them voted for the other in round 1");
    let polka2 = f.prevote(&[0, 1, 2, 3], 2, &b0, Some(&polka)).unwrap();
    let lock = f.precommit(&[0, 1, 2], &polka2).unwrap();
    // Locked in round 2, sealed to round 0: the keys of round 0 open it.
    let r: Vec<_> = (0..2).map(|i| f.members[i].release(&f.com, &lock, &b0, &[]).unwrap().unwrap()).collect();
    assert_eq!(f.com.open(&b0, &f.keys(l0), &r).unwrap(), [Some(payload(1))]);
    assert_eq!(f.com.locks(&lock, &other, &[]), Err(BlindError::Certificate("not a lock of this batch")));
    // What the members escrowed for a batch opens by the lock of that batch.
    assert!(f.com.locked_context(&lock, &other, &[]).is_err());
}

/// The prevotes of round 0 come together only after three members have prevoted another batch in round 2: they precommit round 0 no more, and the number locks what
/// round 2 does. A member that precommitted both would have been in two locks.
#[test]
fn a_late_quorum_of_prevotes_locks_nothing() {
    let mut f = fix(0);
    let u = key(10);
    let (l0, l2) = (f.com.lane(7, 0), f.com.lane(7, 2));
    let (b0, _) = f.batch(l0, vec![f.order(l0, 0, &u, &payload(1).to_bytes())]);
    let (other, _) = f.batch(l2, vec![f.order(l2, 0, &u, &payload(2).to_bytes())]);
    let late = f.prevote(&[0, 1, 2], 0, &b0, None).unwrap();
    let polka = f.prevote(&[1, 2, 3], 2, &other, None).unwrap();
    assert!(f.members[0].precommit(&f.com, &late).is_some(), "it has voted in no later round");
    assert!([1, 2].iter().all(|i| f.members[*i].precommit(&f.com, &late).is_none()));
    assert!(f.precommit(&[1, 2, 3], &polka).is_ok());
}

/// A member precommits one batch in round 0 and another in round 2, and is asked for its prevote of round 2 only then: it gives none in that round, nor in the one before, and goes on in the next.
#[test]
fn a_round_up_to_the_lock_is_over() {
    let mut f = fix(0);
    let u = key(10);
    let (l0, l1, l2) = (f.com.lane(7, 0), f.com.lane(7, 1), f.com.lane(7, 2));
    let (b0, _) = f.batch(l0, vec![f.order(l0, 0, &u, &payload(1).to_bytes())]);
    let (other, _) = f.batch(l2, vec![f.order(l2, 0, &u, &payload(2).to_bytes())]);
    let first = f.prevote(&[0, 1, 2], 0, &b0, None).unwrap();
    assert!(f.members[0].precommit(&f.com, &first).is_some());
    let polka = f.prevote(&[1, 2, 3], 2, &other, None).unwrap();
    assert!(f.members[0].precommit(&f.com, &polka).is_some());
    assert!(f.members[0].prevote(&f.com, l2, &other, None).is_none(), "it is locked in this round");
    assert!(f.members[0].prevote(&f.com, l1, &b0, Some(&first)).is_none(), "and this one is before");
    assert!(f.members[0].prevote_from(&f.com, f.com.round(7, 3), other.root(), 2, Some(&polka)).is_some());
}

/// The votes of a number are for a batch at any height from there on, and a lock is of all the batches up to it: the member gives the keys of the first, which alone has orders.
#[test]
fn a_lock_is_of_all_batches_up_to_the_one_voted_on() {
    let mut f = fix(0);
    let u = key(10);
    let l = |n| f.com.lane(n, 0);
    let (lanes, order) = ([l(7), l(8), l(9)], f.order(l(7), 0, &u, &payload(1).to_bytes()));
    let first = f.batch(lanes[0], vec![order]).0;
    let after = |lane, b: &BlindBatch| BlindBatch::new(lane, b.root(), 0, vec![], vec![], [4; 50]).unwrap().0;
    let second = after(lanes[1], &first);
    let third = after(lanes[2], &second);
    // Slot 90,000 is a round as good as any, and the round after it is over for who voted there.
    let vote = |f: &mut Fix, who: &[usize], round: u64, b: &BlindBatch, polka: Option<&Certificate>| {
        let at = f.com.round(7, round);
        let votes: Vec<Vote> = who.iter().filter_map(|i| { let v = f.members[*i].prevote_from(&f.com, at, b.root(), 90_000, polka)?; f.members[*i].sign(&[v]).pop() }).collect();
        Certificate::gather(&f.com, Ballot { lane: at, phase: Phase::Prevote, batch: b.root() }, &votes)
    };
    let polka = vote(&mut f, &[0, 1, 2], 90_000, &third, None).unwrap();
    assert!(vote(&mut f, &[0, 1, 2, 3], 89_999, &second, None).is_err());
    let lock = f.precommit(&[0, 1, 2], &polka).unwrap();
    // What goes on from the batch one is locked on is another batch.
    let fourth = after(f.com.lane(10, 0), &third);
    assert!(vote(&mut f, &[0, 1, 2, 3], 90_001, &fourth, None).is_err());
    assert!(vote(&mut f, &[0, 1, 2, 3], 90_002, &third, Some(&polka)).is_ok());

    let above = [second.clone(), third.clone()];
    assert_eq!((f.com.locks(&lock, &first, &above), f.com.locks(&lock, &second, &above[1..]), f.com.locks(&lock, &third, &[])), (Ok(()), Ok(()), Ok(())));
    let no = |w| Err(BlindError::Certificate(w));
    assert_eq!(f.com.locks(&lock, &first, &above[..1]), no("not a lock of this batch"));
    assert_eq!(f.com.locks(&lock, &first, &above[1..]), no("batches that are not one after another"));
    assert_eq!(f.com.locks(&lock, &fourth, &[]), no("not a lock of this batch"));
    let before = f.batch(f.com.lane(6, 0), vec![]).0;
    let seventh = after(lanes[0], &before);
    assert!(f.com.locks(&lock, &before, &[seventh, second.clone(), third.clone()]).is_err(), "the lock of number 7 is of nothing before it");
    assert!(f.members[0].release(&f.com, &lock, &first, &[]).is_err());
    assert_eq!(f.members[0].release(&f.com, &lock, &first, &above).unwrap().unwrap().member, 0);
}

/// The lock of 400, 100 and 200 of 1,000 stays one when the staker of 100 is convicted, though what is left of its votes is no quorum of the 900; and no new votes are gathered by the old table.
#[test]
fn a_lock_from_before_a_conviction_stays() {
    let mut f = fix(0);
    let b = f.batch(f.com.lane(7, 0), vec![]).0;
    let (before, after) = ((1_000, vec![400, 200, 100, 300]), (900, vec![400, 200, 0, 300]));
    f.com.weigh(7, Weights { total: before.0, of: before.1.clone(), before: vec![] });
    let polka = f.prevote(&[0, 1, 2], 0, &b, None).unwrap();
    let lock = f.precommit(&[0, 1, 2], &polka).unwrap();
    f.com.weigh(7, Weights { total: after.0, of: after.1.clone(), before: vec![before] });
    assert_eq!(f.com.locks(&lock, &b, &[]), Ok(()));
    assert!(f.members[0].release(&f.com, &lock, &b, &[]).is_ok());
    assert!(!f.com.reached(7, &[0, 1, 2].into()) && f.com.reached(7, &[0, 3].into()));
    f.com.weigh(7, Weights { total: after.0, of: after.1, before: vec![] });
    assert_eq!(f.com.locks(&lock, &b, &[]), Err(BlindError::Certificate("no quorum")));
}

#[test]
fn orders_and_batches_refused() {
    let f = fix(0);
    let (u, thief) = (key(10), key(11));
    let lane = f.com.lane(7, 0);
    let o = f.order(lane, 0, &u, &payload(1).to_bytes());
    let holders = [addr(&u), addr(&thief)];
    let of = |orders: Vec<SealedOrder>| {
        let (b, a) = f.batch(lane, orders);
        b.check(&f.com, &[3; 50], 0, &holders, &a)
    };
    assert_eq!(of(vec![o.clone()]), Ok(()));
    let no = |why| Err(BlindError::Order(0, why));
    // A copy of the ciphertext at the thief's ticket, or under the thief's name at the payer's.
    assert_eq!(of(vec![f.signed(lane, 1, &thief, o.ciphertext.clone())]), no("sealed to another ticket or round"));
    assert_eq!(of(vec![f.signed(lane, 0, &thief, o.ciphertext.clone())]), no("the ticket is another's"));
    let access = f.com.access(&lane, 1, &f.keys(lane)(1).unwrap()).unwrap();
    let for_u = seal(&access, &lane, &addr(&u), b"x").unwrap();
    assert_eq!(of(vec![f.signed(lane, 1, &thief, for_u)]), no("sealed for another payer"));
    assert_eq!(of(vec![SealedOrder { bits: 1, ..o.clone() }]), no("the payer's signature"));
    assert_eq!(of(vec![SealedOrder { fee: vec![9; 40], ..o.clone() }]), no("the payer's signature"));
    assert_eq!(of(vec![o.clone(), o.clone()]), Err(BlindError::Batch("the orders' tickets")));
    let (b, a) = f.batch(lane, vec![o.clone()]);
    assert_eq!(b.check(&f.com, &[5; 50], 0, &holders, &a), Err(BlindError::Batch("of another instance, epoch or history")));
    // The header is of other ciphertexts than the orders'.
    let (mut lie, _) = f.batch(lane, vec![]);
    lie.orders = b.orders.clone();
    assert_eq!(lie.check(&f.com, &[3; 50], 0, &holders, &a), Err(BlindError::Batch("the ciphertexts are not the header's")));
    let ask = |k: &Ed, seq| Reservation { payer: addr(k), signature: k.sign(&Reservation::message(&INSTANCE, seq, &addr(k))).to_bytes() };
    for (seq, ok) in [(8, true), (9, false)] {
        let (b, a) = BlindBatch::new(lane, [3; 50], 0, vec![], vec![ask(&u, seq)], [4; 50]).unwrap();
        assert_eq!(b.check(&f.com, &[3; 50], 0, &holders, &a).is_ok(), ok);
    }
    // A server's own key in place of a member's.
    let mut keys = f.keys(lane)(0).unwrap();
    keys[2] = fix(1).members[2].publish(&fix(1).com.lane(7, 0), 0).unwrap();
    assert!(f.com.access(&lane, 0, &keys).is_err());
}

/// A certificate holds a quorum of different members' votes on one ballot, with their signatures or with one proof of them.
#[test]
fn certificates() {
    let mut f = fix(0);
    let lane = f.com.lane(7, 0);
    let (b, _) = f.batch(lane, vec![]);
    let c = f.prevote(&[0, 1, 2], 0, &b, None).unwrap();
    f.com.certified(&c).unwrap();
    let bent = |g: &dyn Fn(&mut Certificate)| {
        let mut c = c.clone();
        g(&mut c);
        f.com.certified(&c).unwrap_err()
    };
    let no = BlindError::Certificate;
    assert_eq!(bent(&|c| c.votes[1] = c.votes[0].clone()), no("no quorum"));
    assert_eq!(bent(&|c| drop(c.votes.pop())), no("no quorum"));
    assert_eq!(bent(&|c| c.ballot.phase = Phase::Precommit), no("a root without the ballot"));
    assert_eq!(bent(&|c| c.ballot.batch[0] ^= 1), no("a root without the ballot"));
    assert_eq!(bent(&|c| c.ballot.lane.round = 1), no("a root without the ballot"));
    assert_eq!(bent(&|c| c.ballot.lane.epoch = 1), no("of another instance or epoch"));
    assert_eq!(bent(&|c| c.votes[0].1.siblings.push([0; 32])), no("a root without the ballot"));
    assert_eq!(bent(&|c| if let Seal::Signed(s) = &mut c.seal { s.swap(0, 1) }), no("a signature"));
    let t = std::time::Instant::now();
    let p = c.proved(&f.com, [5; 32]).unwrap();
    let made = t.elapsed();
    let t = std::time::Instant::now();
    f.com.certified(&p).unwrap();
    println!("3 votes: {} B signed; proved in {made:?}: {} B, checked in {:?}", c.wire_len(), p.wire_len(), t.elapsed());
    let mut q = p.clone();
    if let Seal::Proved(p) = &mut q.seal {
        p.0.swap(0, 1);
    }
    assert_eq!(f.com.certified(&q), Err(no("the proof of the signatures")));
}

/// One signature for the ballots of several instances and sequence numbers, and what convicts who votes twice.
#[test]
fn one_signature_a_tick() {
    let f = fix(0);
    let ballot = |instance: u8, batch: u8| Ballot { lane: Round { instance: [instance; 32], ..f.com.round(7, 0) }, phase: Phase::Prevote, batch: [batch; 50] };
    let many: Vec<Ballot> = (0..20).map(|i| ballot(i, 1)).chain([ballot(0x51, 1)]).collect();
    let votes = f.members[2].sign(&many);
    assert!(votes.len() == 21 && votes.iter().all(|v| v.signature == votes[0].signature));
    assert!(votes.iter().zip(&many).all(|(v, b)| f.com.vote_ok(v) && v.ballot == *b));
    assert!(!f.com.vote_ok(&Vote { ballot: many[1], ..votes[0].clone() }));
    let again = f.members[2].sign(&[ballot(0x51, 2)]).pop().unwrap();
    assert_eq!(f.com.convicts_votes(&votes[20], &again), Some(2));
    assert_eq!(f.com.convicts_votes(&votes[20], &votes[20]), None);
    assert_eq!(f.com.convicts_votes(&votes[3], &again), None);
}

/// A roster takes over with no message between its members: each one's keys are its own, signed by the key the roster has.
#[test]
fn a_roster_needs_its_members_signatures() {
    let f = fix(3);
    let keys: Vec<Ed> = (1..=4).map(key).collect();
    let addrs: Vec<Address> = keys.iter().map(addr).collect();
    let regs = |r: &Handoff| f.members.iter().zip(&keys).map(|(m, k)| m.register(r, |b| k.sign(b).to_bytes())).collect::<Vec<_>>();
    let roster = f.com.roster;
    let new = |r: Handoff, regs: &[Registration], bits| Committee::new(r, &addrs, bits, regs).map(|_| ()).unwrap_err();
    let no = BlindError::Committee;
    let mut two = regs(&roster);
    two.swap(0, 1);
    assert_eq!(new(roster, &two, BITS), no("a schedule of another member, instance or epoch"));
    let mut forged = regs(&roster);
    forged[1].schedule.root[0] ^= 1;
    assert_eq!(new(roster, &forged, BITS), no("a registration's signature"));
    assert_eq!(new(roster, &regs(&roster), BITS + 1), no("a registration's signature"));
    let next = Handoff { epoch: 4, ..roster };
    assert_eq!(new(next, &regs(&next), BITS), no("a schedule of another member, instance or epoch"));
    // Two of four are no threshold when two may be corrupt.
    let weak = Handoff { fault_bound: 2, quorum: 4, ..roster };
    assert_eq!(new(weak, &regs(&weak), BITS), no("no threshold above the corrupt members and within a quorum's honest ones"));
}

/// Members register before anybody knows what closes the epoch before. One that comes later has a vote from then on, one registration, and no part in the tickets; a committee without a quorum's votes locks nothing.
#[test]
fn a_member_that_comes_late_votes_and_opens_nothing() {
    let mut f = fix(3);
    let keys: Vec<Ed> = (1..=4).map(key).collect();
    let addrs: Vec<Address> = keys.iter().map(addr).collect();
    let register = |m: &Member, r: &Handoff| m.register(r, |b| keys[m.index() as usize].sign(b).to_bytes());
    let regs: Vec<_> = f.members.iter().map(|m| register(m, &f.com.roster)).collect();
    let roster = Handoff { prev_entry: [1; 32], prev_closing_batch: [2; 32], ..f.com.roster };
    let mut com = Committee::without_keys(roster, &addrs, BITS).unwrap();
    for i in [0u32, 1] {
        com.register(i, &regs[i as usize], true).unwrap();
    }
    let lane = com.lane(7, 0);
    let (b, _) = f.batch(lane, vec![]);
    let votes: Vec<Vote> = [0, 1, 3].iter().map(|i| {
        let m: &mut Member = &mut f.members[*i];
        let ballot = m.prevote(&com, lane, &b, None).unwrap();
        m.sign(&[ballot]).remove(0)
    }).collect();
    let ballot = votes[0].ballot;
    assert!(Certificate::gather(&com, ballot, &votes).is_err(), "two of four have registered");
    com.register(3, &regs[3], false).unwrap();
    let c = Certificate::gather(&com, ballot, &votes).unwrap();
    com.certified(&c).unwrap();
    assert_eq!((com.sealers().collect::<Vec<_>>(), com.has(2), com.has(3)), (vec![0, 1], false, true));
    assert!(!com.key_ok(&lane, 0, 3, &f.members[3].publish(&lane, 0).unwrap()));
    // The tickets are of the two that were there in time, who are as many as open one.
    let published: Vec<_> = f.members[..2].iter().map(|m| m.publish(&lane, 0).unwrap()).collect();
    com.access(&lane, 0, &published).unwrap();
    assert!(com.access(&lane, 0, &published[..1]).is_err());
    // Its registration again says nothing new, and another one is not taken.
    com.register(3, &regs[3], false).unwrap();
    let other = Member::new(&roster, 3, &[99; 32], 7..9, 3, BITS).unwrap();
    assert!(com.register(3, &register(&other, &roster), false).is_err());
    assert!(com.register(2, &regs[3], false).is_err());
}

/// Foreign-epoch, foreign-instance, or out-of-range-round lanes and certificates cannot elicit a vote or poison the member's stand.
#[test]
fn foreign_epoch_or_instance_cannot_draw_vote_or_poison_stand() {
    let mut f0 = fix(0);
    let mut f1 = fix(1);
    let l0 = f0.com.lane(7, 0);
    let l1 = f1.com.lane(7, 0);
    let (b0, _) = f0.batch(l0, vec![]);
    let (b1, _) = f1.batch(l1, vec![]);

    // Wrong committee (epoch 1 vs member's epoch 0).
    assert!(f0.members[0].prevote(&f1.com, l1, &b1, None).is_none());
    // Spoofed lane instance or epoch passed against the member's own committee.
    assert!(f0.members[0].prevote(&f0.com, Lane { instance: [0x99; 32], ..l0 }, &b0, None).is_none());
    assert!(f0.members[0].prevote(&f0.com, Lane { epoch: 1, ..l0 }, &b0, None).is_none());
    // Batch of another instance/epoch passed under `l0`.
    assert!(f0.members[0].prevote(&f0.com, l0, &b1, None).is_none());
    // Round >= member's committed `rounds` (3).
    let out_round = f0.com.lane(7, 3);
    let (b_out, _) = f0.batch(out_round, vec![]);
    assert!(f0.members[0].prevote(&f0.com, out_round, &b_out, None).is_none());

    // Valid certificate from epoch 1 must not lock or elicit a precommit from an epoch-0 member.
    let polka1 = f1.prevote(&[0, 1, 2], 0, &b1, None).unwrap();
    assert!(f0.members[0].precommit(&f1.com, &polka1).is_none());
    let lock1 = f1.precommit(&[0, 1, 2], &polka1).unwrap();
    assert!(f0.members[0].release(&f1.com, &lock1, &b1, &[]).is_err());

    // Member 0's stand for seq 7 in epoch 0 remains completely clean.
    let polka0 = f0.prevote(&[0, 1, 2], 0, &b0, None).unwrap();
    let lock0 = f0.precommit(&[0, 1, 2], &polka0).unwrap();
    assert!(f0.members[0].release(&f0.com, &lock0, &b0, &[]).is_ok());
}

/// Orders under slot encryption in a batch, by payers who asked for no ticket: one that opens, one whose ciphertext was spoiled, and one made
/// from the members' roots and columns alone. The lock's keys open them all alike for whoever checks the key part.
#[test]
fn slot_orders_open_or_are_void_in_a_locked_batch() {
    use super::super::economics::Prices;
    use super::super::slot_encrypt::blind::{SlotBlindCommittee, SlotOpening};
    use super::super::slot_encrypt::seal::{Place, Sealers, seal};
    use super::super::slot_encrypt::{Mode, ProofPolicy, VoidProof, tests::{quick, roster}};
    let mut f = fix(0);
    let (setup, prices) = (Arc::new(quick([0x74; 32], 4, 5)), Prices { byte: 40, bit: 0, margin: 0 });
    let (taken, secrets) = roster(&setup);
    let slots = SlotBlindCommittee::from_admitted(setup.clone(), 3, Mode::Rom48, taken).unwrap();
    let (lane, prev, users) = (f.com.lane(7, 0), [3; 50], [key(10), key(11), key(12)]);
    let order = |ciphertext: Vec<u8>, u: &Ed| {
        let mut o = f.signed(lane, slot_ticket(&lane, &prev, &addr(u)), u, ciphertext);
        o.void = Some((vec![7; 40], u.sign(&[7; 40]).to_bytes()));
        o.signature = u.sign(&o.digest(&lane)).to_bytes();
        o
    };
    let sealed = |u: &Ed| slots.seal(&lane, &prev, 0, slot_ticket(&lane, &prev, &addr(u)), &addr(u), &prices, b"sealed").unwrap().ciphertext;
    let good = order(sealed(&users[0]), &users[0]);
    assert!(good.ciphertext.len() <= 2_600, "{} bytes", good.ciphertext.len());
    let mut spoiled = sealed(&users[1]);
    spoiled[100] ^= 1;
    let spoiled = order(spoiled, &users[1]);
    let columns = slots.columns(&lane, &prev, 0).unwrap();
    let (of, payer) = (Sealers { seed: [0x74; 32], roots: slots.roots(), threshold: 3 }, addr(&users[2]));
    let at = Place { lane: &lane.bytes(), seq: lane.seq, anchor: &prev, pair: 0, ticket: slot_ticket(&lane, &prev, &payer), payer: &payer };
    let light = |c: &[_]| seal(&setup, &of, 1, &at, c, b"by columns", &[0x5A; 32]);
    assert!(light(&columns[..3]).is_err(), "a member's column is missing");
    let light = order(light(&columns).unwrap(), &users[2]);
    let another = order(sealed(&users[0]), &users[2]);

    f.com.slots = Some(slots.rules());
    let (b, a) = f.batch(lane, vec![good.clone(), spoiled.clone(), light]);
    assert_eq!(b.check(&f.com, &prev, 0, &[], &a), Ok(()));
    assert_eq!((b.tickets(), b.next_pair()), (vec![], 1));
    let refused = |o: SealedOrder| {
        let (b, a) = f.batch(lane, vec![o]);
        b.check(&f.com, &prev, 0, &[], &a)
    };
    let no = |why| Err(BlindError::Order(0, why));
    assert_eq!(refused(SealedOrder { ticket: good.ticket ^ 1, ..good.clone() }), no("another ticket than the payer's"));
    assert_eq!(refused(SealedOrder { void: Some((vec![8; 40], users[0].sign(&[8; 40]).to_bytes())), ..good.clone() }), no("the payer's signature"));
    assert_eq!(refused(SealedOrder { void: None, ..good.clone() }), no("no fee for a void"));
    let (late, a) = BlindBatch::new(lane, prev, 1, vec![good.clone()], vec![], [4; 50]).unwrap();
    assert_eq!(late.check(&f.com, &prev, 0, &[], &a), Err(BlindError::Batch("of another instance, epoch or history")));
    assert_eq!(late.check(&f.com, &prev, 1, &[], &a), no("the committee has no pair of keys for it"));

    let id = super::super::slot_encrypt::blind::batch_id(&lane, &prev);
    let keys: Vec<_> = secrets.into_iter().map(|s| s.release(&id)).collect();
    assert!(keys.iter().all(|k| slots.release_ok(&lane, &prev, 0, k) && !slots.release_ok(&f.com.lane(7, 1), &prev, 0, k)));
    let orders: Vec<&SealedOrder> = b.slotted().collect();
    let want: BTreeMap<u32, SlotOpening> = orders
        .iter()
        .map(|o| (o.ticket, if o.payer == spoiled.payer { SlotOpening::Void } else if o.payer == good.payer { SlotOpening::Order(b"sealed".to_vec()) } else { SlotOpening::Order(b"by columns".to_vec()) }))
        .collect();
    for some in [&keys[..3], &keys[1..]] {
        let part = slots.key_part(&lane, &prev, 0, &orders, some, ProofPolicy::Smallest).unwrap();
        assert!(matches!(&part.proof, VoidProof::KeySet(k) if k.len() == 3));
        assert_eq!(slots.read(&lane, &prev, 0, &orders, &part).unwrap(), want.values().cloned().collect::<Vec<_>>());
    }
    assert!(slots.key_part(&lane, &prev, 0, &orders, &keys[..2], ProofPolicy::Smallest).is_err());
    // A ciphertext sealed for another payer opens, and holds no order of this one. No key set is needed for that.
    let part = slots.key_part(&lane, &prev, 0, &[&another], &keys, ProofPolicy::Smallest).unwrap();
    assert_eq!((slots.read(&lane, &prev, 0, &[&another], &part).unwrap(), part.proof), (vec![SlotOpening::Another], VoidProof::None));
}

/// The compact mode in a locked batch, at seventeen of twenty seats: an order that opens and one that does not. The part has one key set for the
/// void order. No part makes the order that opens void, with the keys, without them, or with other keys, so the fee of a void is taken from
/// nobody whose order opens. And what the members release for the batch they lock opens nothing that was sealed to another round of its number
/// or over another history (Lean `twin_block_stays_sealed`).
#[test]
fn a_compact_slot_order_is_void_for_nobody_who_sealed_it_well() {
    use super::super::economics::Prices;
    use super::super::slot_encrypt::blind::{SlotBlindCommittee, SlotBlindError, SlotOpening, SlotPart, batch_id};
    use super::super::slot_encrypt::{Error as KeyError, Mode, ProofPolicy, SuccinctError, VoidProof, tests::{quick, roster}};
    let f = fix(0);
    let (setup, prices) = (Arc::new(quick([0x75; 32], 20, 5)), Prices { byte: 40, bit: 0, margin: 0 });
    let (taken, secrets) = roster(&setup);
    let slots = SlotBlindCommittee::from_admitted(setup.clone(), 17, Mode::RomCompact, taken).unwrap();
    let (lane, prev, users) = (f.com.lane(7, 0), [3; 50], [key(10), key(11)]);
    let order = |lane: Lane, prev: Digest, ciphertext: Vec<u8>, u: &Ed| {
        let mut o = f.signed(lane, slot_ticket(&lane, &prev, &addr(u)), u, ciphertext);
        o.void = Some((vec![7; 40], u.sign(&[7; 40]).to_bytes()));
        o.signature = u.sign(&o.digest(&lane)).to_bytes();
        o
    };
    let sealed = |lane: Lane, prev: Digest, u: &Ed| slots.seal(&lane, &prev, 0, slot_ticket(&lane, &prev, &addr(u)), &addr(u), &prices, b"sealed").unwrap().ciphertext;
    let good = order(lane, prev, sealed(lane, prev, &users[0]), &users[0]);
    // 14 bits a coefficient of `c1`, ten bytes a seat, the tag, and the 32 bytes that bind the plaintext to its ticket and payer.
    assert_eq!(good.ciphertext.len(), setup.ciphertext_overhead(Mode::RomCompact) + 32 + 6);
    assert_eq!(setup.ciphertext_overhead(Mode::RomCompact), 5 * 256 * 14 / 8 + 20 * 10 + 16);
    let mut spoiled = sealed(lane, prev, &users[1]);
    spoiled[2_300] ^= 1;
    let spoiled = order(lane, prev, spoiled, &users[1]);
    let mut orders = vec![&good, &spoiled];
    orders.sort_by_key(|o| o.ticket);
    let at = |o: &SealedOrder| orders.iter().position(|x| x.ticket == o.ticket).unwrap();

    let id = batch_id(&lane, &prev);
    let keys: Vec<_> = secrets.into_iter().map(|s| s.release(&id)).collect();
    let part = slots.key_part(&lane, &prev, 0, &orders, &keys[2..], ProofPolicy::Smallest).unwrap();
    assert!(matches!(&part.proof, VoidProof::KeySet(k) if k.len() == 17), "at twenty seats the keys are shorter than a proof of them");
    assert_eq!((part.tapes[at(&good)].as_ref().map(Vec::len), &part.tapes[at(&spoiled)]), (Some(32), &None));
    let read = slots.read(&lane, &prev, 0, &orders, &part).unwrap();
    assert_eq!((&read[at(&good)], &read[at(&spoiled)]), (&SlotOpening::Order(b"sealed".to_vec()), &SlotOpening::Void));

    // The order that opens, called void: with the batch's keys, with none, with too few, and with a key that is not its seat's.
    let refused = |p: &SlotPart| slots.read(&lane, &prev, 0, &orders, p).unwrap_err();
    let mut framed = part.clone();
    framed.tapes[at(&good)] = None;
    assert_eq!(refused(&framed), SlotBlindError::Part(SuccinctError::FalseVoid(at(&good))));
    assert_eq!(refused(&SlotPart { proof: VoidProof::None, ..framed.clone() }), SlotBlindError::Part(SuccinctError::MissingVoidProof(0)));
    let VoidProof::KeySet(set) = &part.proof else { unreachable!() };
    assert_eq!(refused(&SlotPart { proof: VoidProof::KeySet(set[..16].to_vec()), ..framed.clone() }), SlotBlindError::Part(SuccinctError::InvalidKeySet(KeyError::TooFew)));
    let mut other = set.clone();
    other[0].bytes[5] ^= 0x10;
    assert!(matches!(refused(&SlotPart { proof: VoidProof::KeySet(other), ..framed.clone() }), SlotBlindError::Part(SuccinctError::InvalidKeySet(KeyError::InvalidRelease(_)))));
    // A tape that is not the order's, and keys where no order is void.
    let mut bent = part.clone();
    bent.tapes[at(&good)].as_mut().unwrap()[0] ^= 1;
    assert_eq!(refused(&bent), SlotBlindError::Part(SuccinctError::OpenedReencryptFailed(at(&good))));
    let alone = slots.key_part(&lane, &prev, 0, &[&good], &keys, ProofPolicy::Smallest).unwrap();
    assert_eq!(alone.proof, VoidProof::None);
    let paid_by_nobody = SlotPart { proof: part.proof.clone(), ..alone.clone() };
    assert_eq!(slots.read(&lane, &prev, 0, &[&good], &paid_by_nobody).unwrap_err(), SlotBlindError::Part(SuccinctError::VoidProofWithoutVoid));
    // A proof of the keys is longer than they are at this size, and a void order has paid for the keys' bytes and no more.
    let proved = slots.key_part(&lane, &prev, 0, &orders, &keys, ProofPolicy::Succinct).unwrap();
    assert!(matches!(proved.proof, VoidProof::Succinct(_)) && proved.tapes == part.tapes);
    assert_eq!(refused(&proved), SlotBlindError::Long);

    // The same payer's order for round 1 of the number, and for round 0 over another batch before: the keys of the batch that locked are no
    // keys of those, the three seats that a third may hold add too little, and nobody makes a part for them. Twenty seats are too few for the
    // worst pair of identities, whose challenges agree at 28 seats (85 seats are enough): these are not that pair.
    assert!(!slots.seals_twins(3));
    for (twin_lane, twin_prev) in [(f.com.lane(7, 1), prev), (lane, [4; 50])] {
        let twin = order(twin_lane, twin_prev, sealed(twin_lane, twin_prev, &users[0]), &users[0]);
        let fit = keys.iter().filter(|k| slots.release_ok(&twin_lane, &twin_prev, 0, k)).count();
        assert!(fit + 3 < 17 - 8, "{fit} of the keys fit the twin");
        assert_eq!(slots.key_part(&twin_lane, &twin_prev, 0, &[&twin], &keys, ProofPolicy::Smallest).unwrap_err(), SlotBlindError::Part(SuccinctError::TooFewValidReleases));
    }
}

#[test]
fn incremental_quorums_match_the_distinct_members_at_every_prefix() {
    let mut f = fix(0);
    let ballot = Ballot { lane: f.com.round(7, 0), phase: Phase::Prevote, batch: [5; 50] };
    let votes: Vec<_> = [2, 2, 0, 3, 1].into_iter().map(|i: usize| f.members[i].sign(&[ballot]).pop().unwrap()).collect();
    for weights in [None, Some(vec![4, 2, 1, 3]), Some(vec![u64::MAX, 0, 1, 0]), Some(vec![2, 1])] {
        if let Some(of) = weights {
            f.com.weigh(7, Weights { total: 10, of, before: vec![] });
        }
        for seq in [6, 7, 8] {
            let mut count = VoteCount::default();
            let mut seen = BTreeSet::new();
            for member in [2, 2, 0, 3, 1, 100] {
                if seen.insert(member) {
                    count.add_member(&f.com, seq, member);
                }
                assert_eq!(count.reached(&f.com, seq), f.com.reached(seq, &seen));
            }
        }
        let mut seen = BTreeSet::new();
        for v in &votes {
            if !f.com.reached(7, &seen) && f.com.vote_ok(v) {
                seen.insert(v.signed.member);
            }
        }
        let got = Certificate::gather_from(&f.com, ballot, votes.iter());
        assert_eq!(got.is_ok(), f.com.reached(7, &seen));
        if let Ok(cert) = got {
            assert!(cert.votes.iter().map(|v| v.0.member).eq(seen));
        }
    }
}
