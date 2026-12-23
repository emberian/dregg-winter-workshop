// SPDX-License-Identifier: AGPL-3.0-or-later
//! Consecutive batches settled on L1 by one proof (Lean `SolanaSquaredBook/BatchSpan`).
//!
//! The work of L1's check of a proof is the same for three actions and for a thousand, but for the logarithm of the proof's table,
//! so what a batch pays for it falls with the batches that share one. A [`Span`] is batches of one ledger, each from the root the last
//! one left. Their tapes one after another are one tape, and the program's run on it is one run from the first root to the last
//! (`span_is_one_run`), which names all their claims by one digest, all the deposits they took in by another and all the exits they paid
//! by a third. So a span is proved and checked as one batch is, in a room of [`super::l1::ROOMS`] with places for all of it, and L1
//! needs no other program and no other header.
//!
//! The batches keep their roots ([`Span::batches`]). Members and light clients take each batch when it is made; the settlement goes
//! through the same roots (`span_settles_on_l1`).

use dsig_binfield::BinExt;
use dsig_solana_wire::bridge_vault::MAX_EXITS;

use super::l1::{L1Proof, Opening1};
use super::{Batch, Ledger, Root, StepError};
use crate::sem_vm::{SemField, SemTileCounts};

/// A batch of a span: the root it left and how much of the span's actions, claims, deposits and exits are its.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Part {
    pub post: Root,
    pub acts: u64,
    pub claims: usize,
    pub deposits: usize,
    pub exits: usize,
}

impl Part {
    fn of(b: &Batch) -> Self {
        Part { post: b.ledger.root(), acts: b.acts, claims: b.claims.len(), deposits: b.deposits.len(), exits: b.exits.len() }
    }
}

/// Words of a tape before its first item: the header's cells.
const HEADER: usize = 20;

pub struct Span {
    whole: Batch,
    parts: Vec<Part>,
}

impl Span {
    pub fn new(first: Batch) -> Self {
        Span { parts: vec![Part::of(&first)], whole: first }
    }

    /// Add the batch after the last. One of another instance, or from another root than the last one left, is refused: there is no
    /// run over such a gap. So is one with whose exits the span has more than a settlement records.
    pub fn push(&mut self, next: Batch) -> Result<(), StepError> {
        let w = &mut self.whole;
        if next.inst != w.inst {
            return Err(StepError::Shape("a batch of another instance"));
        }
        if next.pre != self.parts.last().expect("a batch").post {
            return Err(StepError::Shape("a batch that does not begin where the last one ends"));
        }
        if w.exits.len() + next.exits.len() > MAX_EXITS {
            return Err(StepError::Shape("more exits than a settlement records"));
        }
        self.parts.push(Part::of(&next));
        // The next batch's items follow this one's, and what they point to its digests.
        let (cells, digests) = (w.tape.len(), w.far.len() as u64);
        w.tape.extend(&next.tape[HEADER..]);
        for i in next.refs {
            let i = i - HEADER + cells;
            w.tape[i] += digests;
            w.refs.push(i);
        }
        w.far.extend(next.far);
        w.claims.extend(next.claims);
        w.deposits.extend(next.deposits);
        w.exits.extend(next.exits);
        w.acts += next.acts;
        w.ledger = next.ledger;
        Ok(())
    }

    /// The batches, in order.
    pub fn batches(&self) -> &[Part] {
        &self.parts
    }

    /// The span as the one batch it settles as.
    pub fn whole(&self) -> &Batch {
        &self.whole
    }

    /// [`Self::whole`], for a caller that goes on with it alone.
    pub fn into_whole(self) -> Batch {
        self.whole
    }

    /// The deposits all its batches took in and the exits they paid, in order: what L1 is told.
    pub fn flows(&self) -> (&[(Root, u64)], &[(Root, u64)]) {
        (&self.whole.deposits, &self.whole.exits)
    }

    /// Its one proof for L1, over the challenge field `E`, and the ledger after it ([`Batch::prove_l1_in`]).
    pub fn prove_l1_in<E: SemField>(self, opening: Opening1, room: &SemTileCounts, entropy: [u8; 32]) -> Result<(L1Proof<E>, Ledger), StepError> {
        if self.whole.exits.len() > MAX_EXITS {
            return Err(StepError::Shape("more exits than a settlement records"));
        }
        self.whole.prove_l1_in(opening, room, entropy)
    }

    /// [`Self::prove_l1_in`] over `GF(2^320)`.
    pub fn prove_l1(self, opening: Opening1, room: &SemTileCounts, entropy: [u8; 32]) -> Result<(L1Proof, Ledger), StepError> {
        self.prove_l1_in::<BinExt>(opening, room, entropy)
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Auth, Keys, Moves, StepLeg, Transaction, ZERO, account, chain, flows, tx_of};
    use super::*;

    const INST: Root = [11, 22, 33, 44];
    const A: Root = [1, 0, 0, 0];
    const B: Root = [2, 0, 0, 0];
    const L1: Root = [900, 0, 0, 0];

    fn setup() -> ([Keys; 2], Ledger) {
        let keys = [1, 2].map(|n| Keys::new([n; 32]));
        let accounts = vec![(A, account(&keys[0].vk(), &ZERO)), (B, account(&keys[1].vk(), &ZERO))];
        (keys, Ledger::genesis(accounts, &[]).unwrap())
    }

    /// A deposit, a transfer, an exit, and an account made under a floor, which leaves a claim.
    fn batch(inst: Root, from: &Ledger, keys: &[Keys; 2], n: u64) -> Batch {
        let mut b = Batch::new(inst, from);
        b.tick();
        b.deposit(A, 1_000 + n).unwrap();
        b.register([50 + n, 1, 0, 0]).unwrap();
        b.create([60 + n, 0, 0, 0], [50 + n, 1, 0, 0], Some([9; 4]), ZERO).unwrap();
        for (salt, legs, exits, fee) in [(70, &[(0, -(n as i64) - 5), (1, n as i64)][..], vec![], 5), (71, &[(1, -(n as i64))][..], vec![(L1, n)], 0)] {
            let salt = [salt, n, 0, 0];
            let of = |i: usize| [A, B][i];
            let tx = tx_of(&salt, &exits, legs.iter().map(|g| of(g.0)));
            let legs = legs
                .iter()
                .map(|&(i, d)| {
                    let (key, commitment, moves) = (of(i), [n, i as u64, 0, 0], Moves::lamports(d));
                    let nonce = b.ledger().get(&key).unwrap().as_vk().unwrap().nonce;
                    let m = b.leg_digest(&tx, &key, &commitment, &moves).unwrap();
                    StepLeg { key, commitment, moves, auth: Auth::Signed(keys[i].sign(nonce, &m).unwrap()) }
                })
                .collect();
            b.transaction(&Transaction { salt, legs, exits, fee, ..Transaction::default() }).unwrap();
        }
        b
    }

    /// Four batches are one run of the program from the first root to the last, which names what all of them leave; each batch
    /// alone goes between the roots the span has for it.
    #[test]
    fn a_span_is_one_run() {
        let (keys, from) = setup();
        let (mut at, mut span, mut acts) = (from.clone(), None::<Span>, 0);
        let (mut claims, mut deposits, mut exits) = (Vec::new(), Vec::new(), Vec::new());
        for n in 1..5 {
            let b = batch(INST, &at, &keys, 100 * n);
            let s = b.run().unwrap().statement;
            assert_eq!((s.pre_root, s.settled_root), (at.root(), b.ledger.root()));
            (acts, at) = (acts + b.acts, b.ledger.clone());
            claims.extend(b.claims.clone());
            deposits.extend(b.deposits.clone());
            exits.extend(b.exits.clone());
            match &mut span {
                None => span = Some(Span::new(b)),
                Some(s) => s.push(b).unwrap(),
            }
        }
        let span = span.unwrap();
        let s = span.whole().run().unwrap().statement;
        assert_eq!((s.pre_root, s.settled_root, s.outs[0]), (from.root(), at.root(), acts));
        let of = |l: &[super::super::claims::Claim]| chain(&l.iter().map(|c| c.digest(&INST).unwrap()).collect::<Vec<_>>());
        assert_eq!(claims.len(), 4);
        assert_eq!(s.outs[1..], [of(&claims), flows(1, &deposits), flows(2, &exits)].concat());
        // Without the claims, or the exits, of the second batch it is another digest.
        assert_ne!(of(&[&claims[..1], &claims[2..]].concat()), of(&claims));
        assert_ne!(flows(2, &[&exits[..1], &exits[2..]].concat()), flows(2, &exits));
        assert_eq!(span.batches().iter().map(|p| p.acts).sum::<u64>(), acts);
        assert_eq!(span.batches().last().unwrap().post, at.root());
    }

    /// The shape the emitter reads of the room for spans is that room's, over each field.
    #[test]
    fn the_shape_is_the_rooms() {
        use super::super::l1::{ROOMS, shape_is};
        let room = ROOMS.iter().find(|r| r.0 == "span").unwrap().1;
        shape_is::<dsig_binfield::BinExt192>("span", room.shape_files_in::<dsig_binfield::BinExt192>().unwrap());
        shape_is::<BinExt>("span", room.shape_files_in::<BinExt>().unwrap());
    }

    /// A batch left out, one twice, one of another instance: refused when it is added, and a tape made with one anyway does not run.
    #[test]
    fn a_span_has_no_gap() {
        let (keys, from) = setup();
        let make = |inst, from: &Ledger, n| batch(inst, from, &keys, n);
        let one = make(INST, &from, 100);
        let two = make(INST, &one.ledger, 200);
        let three = make(INST, &two.ledger, 300);
        let gap = StepError::Shape("a batch that does not begin where the last one ends");
        let mut s = Span::new(one.clone());
        assert_eq!(s.push(three.clone()), Err(gap.clone()));
        assert_eq!(s.push(one.clone()), Err(gap));
        assert_eq!(s.push(make([5; 4], &one.ledger, 200)), Err(StepError::Shape("a batch of another instance")));
        assert_eq!(s.batches().len(), 1);
        // The root of the first batch said to be where the third begins.
        s.parts[0].post = three.pre;
        s.push(three.clone()).unwrap();
        assert!(s.whole().run().is_err());
        let mut s = Span::new(one);
        s.push(two).unwrap();
        s.push(three).unwrap();
        s.whole().run().unwrap();
    }

    /// Neither a single batch nor a span can accumulate more exits than an L1 settlement records (`MAX_EXITS = 256`),
    /// whether by transactions or by deposit-collision refunds, and `batch::header_of` rejects `> MAX_EXITS` exits
    /// instead of panicking inside `exit_tree`.
    #[test]
    fn exits_past_settlement_cap_are_refused() {
        use crate::solana_squared::batch::{BatchError, BatchProof, Place, Received, header_of};
        use crate::solana_squared::State;
        use crate::solana_squared::evidence::Exit;

        let (keys, from) = setup();
        let mut b = Batch::new(INST, &from);
        b.deposit(A, 1_000).unwrap();

        // 256 collision-refund deposits fill the batch's L1 exit capacity (`place([1 | (k << 32), ..]) == place(A) == 1`).
        for i in 1..=(MAX_EXITS as u64) {
            let colliding = [A[0] | (i << 32), i, 0, 0];
            b.deposit(colliding, 1).unwrap();
        }
        assert_eq!(b.exits.len(), MAX_EXITS);

        // Exit #257 via another collision refund is rejected without mutating `exits` or `inbox`.
        let inbox_before = b.ledger().inbox;
        assert_eq!(
            b.deposit([A[0] | (999 << 32), 999, 0, 0], 1),
            Err(StepError::Shape("more exits than a settlement records")),
        );
        assert_eq!(b.exits.len(), MAX_EXITS);
        assert_eq!(b.ledger().inbox, inbox_before);

        // Exit #257 via a transaction is also rejected before mutating the tape or ledger.
        let exits = vec![(L1, 1)];
        let salt = [77, 0, 0, 0];
        let tx = tx_of(&salt, &exits, [A].into_iter());
        let moves = Moves::lamports(-1);
        let nonce = b.ledger().get(&A).unwrap().as_vk().unwrap().nonce;
        let m = b.leg_digest(&tx, &A, &ZERO, &moves).unwrap();
        let leg = StepLeg { key: A, commitment: ZERO, moves, auth: Auth::Signed(keys[0].sign(nonce, &m).unwrap()) };
        assert_eq!(
            b.transaction(&Transaction { salt, legs: vec![leg], exits, fee: 0, ..Transaction::default() }),
            Err(StepError::Shape("more exits than a settlement records")),
        );
        assert_eq!(b.exits.len(), MAX_EXITS);

        // Off-chain `batch::header_of` returns `Err(BatchError::Exits)` rather than panicking in `exit_tree`.
        let at = Place { instance: [0x42; 32], epoch: 0, seq: 0, inbox_chain: [0; 32] };
        let dummy = BatchProof {
            pre: Default::default(),
            actions: Vec::new(),
            messages: Vec::new(),
            deposits: Vec::new(),
            after: Default::default(),
            images: Vec::new(),
            pq: None,
        };
        let got = Received {
            post: State::default(),
            exits: vec![Exit { recipient: [7; 32], amount: 1 }; MAX_EXITS + 1],
        };
        assert_eq!(header_of(&at, &dummy, &got, [0; 144]).err(), Some(BatchError::Exits));
    }
}
