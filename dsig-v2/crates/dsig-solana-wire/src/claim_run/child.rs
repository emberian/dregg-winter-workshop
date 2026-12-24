// SPDX-License-Identifier: AGPL-3.0-or-later
//! A leg of a child ledger's account, by the child's own proof (Lean `SolanaSquaredBook/ChildSettles`).
//!
//! A child is an account of its parent whose commitment is the child's root. A batch of it is a leg of that account, and the parent's proof names the leg by a claim. Here L1 establishes the claim
//! from a check that it finished of a proof of *the child's batch*: a proof of the step book, under one of the keys that the account's own key names. What the check says is then all of the leg but who
//! the parent's transaction is with, and that is told and compared:
//!
//! * the instance in the check is the child of this ledger whose account is at the leg's address ([`name`], [`instance`]);
//! * the roots in it are the account's commitment before and after;
//! * the entries that the batch took in and the exits that it paid are told, and their digests are the check's. The salt of the parent's transaction is of both ([`settle_salt`]), so whoever signs a leg
//!   of that transaction signs what goes down and what comes up;
//! * the leg moves the entries' lamports less the exits';
//! * an exit goes on up, as an exit of the parent's transaction, or with the data [`LANDING`] it is for an account of the parent. In the second case the transaction has two accounts, the child's and that
//!   one, so what the first gives the second has: the book lets a transaction move nothing that does not come to nothing.
//!
//! **At any depth.** A child's batch leaves claims as its parent's does, legs of its own children among them. They are established in another account of claims, opened for the child's name in place of a
//! vault's, and it is given here beside the check. So one instruction serves every depth, and what a level costs is the check of its proof.

use super::{Dg, Head, LIMIT, Reader, Refused, Res, ZERO, chain, chain_from, compress, dg, machine, short, shows, wide};
use crate::ledger_run::{Crossing, VALUE, owe};
use dsig_field::keccak::digest50_framed;

/// The data of an exit of lamports that is for an account of the ledger above (Lean `landing`).
pub const LANDING: Dg = [17, 0, 0, 0];
/// Bytes of an entry or an exit as it is told: to whom, lamports, the data.
pub const TOLD: usize = 72;
/// Entries and exits of one batch of a child. One call hashes all of them.
pub const MOST: usize = 32;
/// Keys that a child's code may name, and accounts of the parent's transaction.
pub const MOST_KEYS: usize = 8;
pub const MOST_TOUCHED: usize = 16;
/// Bytes of a book's digest.
pub const BOOK: usize = super::BOOK;

/// The key of a child's account, by its code: the digest of the step book, which is in every name it makes, and the digests of the sealed keys that proofs of its batches count under (32 bytes each).
pub fn vk(book: &[u8], keys: &[u8]) -> Dg {
    short(&digest50_framed(b"solana-squared.vk.child/v1", &[book, keys]))
}

/// Who the child at `key` of the ledger `parent` is (Lean `childOf`). An account of claims for it is opened with this in place of a vault's address.
pub fn name(parent: &Dg, key: &Dg) -> Dg {
    chain(&[*parent, *key, [13, 0, 0, 0]])
}

/// What a child's own statements call it.
pub fn instance(name: &Dg, book: &[u8]) -> Dg {
    short(&digest50_framed(b"solana-squared.step-instance/v1", &[&wide(name), book]))
}

/// The salt of the transaction that settles a batch which took in the entries and paid the exits with these digests (Lean `settleSalt`). `number` tells apart two alike.
pub fn settle_salt(deposits: &Dg, exits: &Dg, number: u64) -> Dg {
    chain(&[*deposits, *exits, [16, number, 0, 0]])
}

pub fn lands(x: &Crossing) -> bool {
    x.data == LANDING
}

/// Bytes of the memory that [`leg`] reads for so many keys, accounts and crossings.
pub const fn len(keys: usize, touched: usize, crossings: usize) -> usize {
    32 + 24 + BOOK + 4 + 32 * (keys + touched) + TOLD * crossings
}

/// What is told of a child's leg.
struct Told<'a> {
    key: Dg,
    number: u64,
    nonce: u64,
    slot: u64,
    book: &'a [u8],
    keys: &'a [u8],
    touched: &'a [[u8; 32]],
    deposits: &'a [[u8; TOLD]],
    exits: &'a [[u8; TOLD]],
}

impl<'a> Told<'a> {
    fn read(b: &'a [u8]) -> Res<Self> {
        let mut r = Reader(b);
        let (key, number, nonce, slot, book) = (r.dg()?, r.u64()?, r.u64()?, r.u64()?, r.take(BOOK)?);
        let [k, t, d, e] = [r.u8()?, r.u8()?, r.u8()?, r.u8()?].map(usize::from);
        if !(1..=MOST_KEYS).contains(&k) || !(1..=MOST_TOUCHED).contains(&t) || d + e > MOST {
            return Err(Refused::Shape);
        }
        let told = Told {
            key,
            number,
            nonce,
            slot,
            book,
            keys: r.take(32 * k)?,
            touched: r.take(32 * t)?.as_chunks().0,
            deposits: r.take(TOLD * d)?.as_chunks().0,
            exits: r.take(TOLD * e)?.as_chunks().0,
        };
        if r.0.is_empty() { Ok(told) } else { Err(Refused::Shape) }
    }
}

/// Lamports, which alone go in and out of a child here.
fn crossing(b: &[u8; TOLD]) -> Res<Crossing> {
    let mut r = Reader(b);
    let x = Crossing { to: r.dg()?, n: r.u64()?, kind: VALUE, data: r.dg()? };
    if x.n < LIMIT { Ok(x) } else { Err(Refused::Amount) }
}

/// The digest of crossings, as a batch's statement has it, and what they come to.
fn flows(kind: u64, l: &[[u8; TOLD]]) -> Res<(Dg, i128)> {
    l.iter().try_fold((ZERO, 0), |(d, n), b| crossing(b).map(|x| (chain_from(d, &x.blocks(kind)), n + i128::from(x.n))))
}

/// The blocks of the claim that a child's leg is (Lean `Fits`, `ChildLeg.blocks`), in the ledger `inst`: `told` is what [`told`] makes, `check` the words of a finished check of the child's batch, and `shown`
/// says whether the claims with a digest, the last it is given, are established for the child of a name and an instance. It is asked where the batch leaves any.
pub fn states(inst: &Dg, told: &[u8], check: &[u64], shown: impl FnOnce(&Dg, &Dg, &Dg) -> bool) -> Res<[Dg; 8]> {
    use machine::{CHECK_MAGIC, DONE, STATEMENT_WORDS, c};
    let t = Told::read(told)?;
    let st: &[u64; STATEMENT_WORDS] = check.get(c::LEN..).and_then(<[u64]>::first_chunk).ok_or(Refused::State)?;
    if check[c::MAGIC] != CHECK_MAGIC || check[c::PHASE] != DONE {
        return Err(Refused::State);
    }
    let under = machine::bytes(&check[c::KEY..c::PHASE]);
    if !t.keys.chunks_exact(32).any(|k| k == under) {
        return Err(Refused::Signature);
    }
    let four = |at: usize| -> Dg { core::array::from_fn(|i| st[at + i]) };
    let (pre, post, below, claims, deposits, exits) = (four(4), four(11), four(15), four(20), four(24), four(28));
    // Which child it is, and what it leaves.
    let name = name(inst, &t.key);
    if below != instance(&name, t.book) {
        return Err(Refused::Chain);
    }
    if claims != ZERO && !shown(&name, &below, &claims) {
        return Err(Refused::Program);
    }
    // What it took in and paid.
    let ((d, came), (e, left)) = (flows(1, t.deposits)?, flows(2, t.exits)?);
    if (d, e) != (deposits, exits) {
        return Err(Refused::Account);
    }
    let gain = i64::try_from(came - left).ok().filter(|n| n.unsigned_abs() < LIMIT).ok_or(Refused::Amount)?;
    // To whom, and by which transaction.
    let touched = || t.touched.iter().map(|k| dg(k));
    if !touched().any(|k| k == t.key) {
        return Err(Refused::Rule);
    }
    let mut up = ZERO;
    for b in t.exits.iter().rev() {
        let x = crossing(b)?;
        if !lands(&x) {
            up = owe(&x, &up);
        } else if t.touched.len() != 2 || x.to == t.key || !touched().any(|k| k == x.to) {
            return Err(Refused::Rule);
        }
    }
    let tx = touched().fold(compress(&ZERO, &compress(&settle_salt(&deposits, &exits, t.number), &up)), |x, k| compress(&x, &k));
    Ok([tx, t.key, post, [gain as u64, 0, 0, 0], pre, vk(t.book, t.keys), *inst, [1, t.nonce, t.slot, 0]])
}

/// Establish the leg that the first `told` bytes of the memory `m` tell of. `below` is the account in which this program established what the child's batch leaves to be claimed, if it leaves anything.
pub fn leg(h: &mut Head, m: &[u8], told: usize, check: &[u64], below: Option<&Head>) -> Res {
    h.idle()?;
    let blocks = states(&h.inst, m.get(..told).ok_or(Refused::Memory)?, check, |name, inst, claims| below.is_some_and(|b| shows(b, name, inst, claims)))?;
    h.foreign += 1;
    h.holds(&blocks);
    Ok(())
}

/// The bytes that [`leg`] reads.
#[cfg(feature = "std")]
#[allow(clippy::too_many_arguments)]
pub fn told(key: &Dg, [number, nonce, slot]: [u64; 3], book: &[u8], keys: &[super::Key], touched: &[Dg], deposits: &[Crossing], exits: &[Crossing]) -> alloc::vec::Vec<u8> {
    let small = |n: usize| u8::try_from(n).expect("few enough for one batch");
    let mut b = [&super::bytes(key)[..], &number.to_le_bytes(), &nonce.to_le_bytes(), &slot.to_le_bytes(), book].concat();
    b.extend([small(keys.len()), small(touched.len()), small(deposits.len()), small(exits.len())]);
    b.extend(keys.as_flattened());
    touched.iter().for_each(|k| b.extend(super::bytes(k)));
    deposits.iter().chain(exits).for_each(|x| {
        b.extend(super::bytes(&x.to));
        b.extend(x.n.to_le_bytes());
        b.extend(super::bytes(&x.data));
    });
    b
}

/// A finished check under the key with the digest `key` of a proof whose statement has the words `st`, as its account has it.
#[cfg(feature = "std")]
pub fn finished(key: &super::Key, st: &[u64; machine::STATEMENT_WORDS]) -> alloc::vec::Vec<u64> {
    use machine::{CHECK_MAGIC, DONE, c};
    let mut w = alloc::vec![0; c::LEN + machine::STATEMENT_WORDS];
    (w[c::MAGIC], w[c::PHASE]) = (CHECK_MAGIC, DONE);
    w[c::KEY..c::PHASE].copy_from_slice(&dg(key));
    w[c::LEN..].copy_from_slice(st);
    w
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::super::{HEAD, Key, MESSAGE, open, split};
    use super::*;
    use alloc::vec::Vec;

    const BOOKS: [u8; BOOK] = [0xB7; BOOK];
    const KEY: Key = [0xA1; 32];
    const VAULT: Key = [0x55; 32];

    /// A batch of a child, and how its parent settles it.
    #[derive(Clone)]
    struct Batch {
        at: Dg,
        pre: Dg,
        post: Dg,
        claims: Dg,
        deposits: Vec<Crossing>,
        exits: Vec<Crossing>,
        touched: Vec<Dg>,
    }

    fn claims_for(who: &Key) -> Vec<u64> {
        let mut w = alloc::vec![0u64; (HEAD + MESSAGE + 4_096).next_multiple_of(8) / 8];
        let (h, m) = split(bytes_mut(&mut w)).unwrap();
        let opening = [&[0; 8][..], &BOOKS, &[0, 0]].concat();
        open(h, m, &[1; 32], who, &opening, 0, |_| None).unwrap();
        w
    }

    fn bytes_mut(w: &mut [u64]) -> &mut [u8] {
        // SAFETY: words are bytes.
        unsafe { core::slice::from_raw_parts_mut(w.as_mut_ptr().cast(), 8 * w.len()) }
    }

    impl Batch {
        fn check(&self, parent: &Dg) -> Vec<u64> {
            let d = |kind, l: &[Crossing]| chain(&l.iter().flat_map(|x| x.blocks(kind)).collect::<Vec<_>>());
            let mut st = [0; machine::STATEMENT_WORDS];
            for (at, x) in [(4, self.pre), (11, self.post), (15, instance(&name(parent, &self.at), &BOOKS)), (20, self.claims), (24, d(1, &self.deposits)), (28, d(2, &self.exits))] {
                st[at..at + 4].copy_from_slice(&x);
            }
            finished(&KEY, &st)
        }

        fn told(&self) -> Vec<u8> {
            told(&self.at, [3, 4, 5], &BOOKS, &[[9; 32], KEY], &self.touched, &self.deposits, &self.exits)
        }

        /// The claim that it is in its parent.
        fn claim(&self, parent: &Dg) -> Dg {
            let d = |kind, l: &[Crossing]| chain(&l.iter().flat_map(|x| x.blocks(kind)).collect::<Vec<_>>());
            let up: Vec<Crossing> = self.exits.iter().filter(|x| !lands(x)).copied().collect();
            let salt = settle_salt(&d(1, &self.deposits), &d(2, &self.exits), 3);
            let head = compress(&salt, &crate::ledger_run::owed(&up));
            let tx = chain(&[&[head][..], &self.touched].concat());
            let gain = self.deposits.iter().map(|x| x.n as i64).sum::<i64>() - self.exits.iter().map(|x| x.n as i64).sum::<i64>();
            chain(&[tx, self.at, self.post, [gain as u64, 0, 0, 0], self.pre, vk(&BOOKS, &[[9; 32], KEY].concat()), *parent, [1, 4, 5, 0]])
        }

        fn shown(&self, account: &mut [u64], parent: &Dg, check: &[u64], below: Option<&[u64]>) -> Res<Dg> {
            let told = self.told();
            let (h, m) = split(bytes_mut(account)).unwrap();
            assert_eq!(h.inst, *parent);
            super::super::write(h, m, 0, &told)?;
            // SAFETY: words are bytes.
            let below = below.map(|w| super::super::head(unsafe { core::slice::from_raw_parts(w.as_ptr().cast(), 8 * w.len()) }).unwrap());
            leg(h, m, told.len(), check, below)?;
            Ok(h.claims)
        }
    }

    fn parent() -> Dg {
        instance(&dg(&VAULT), &BOOKS)
    }

    fn deposited() -> Batch {
        let payer = [71, 7, 7, 7];
        let entry = Crossing { to: [8, 8, 8, 8], n: 900, kind: VALUE, data: crate::ledger_run::carried(&payer, &ZERO) };
        Batch { at: [6, 6, 6, 6], pre: [1; 4], post: [2; 4], claims: ZERO, deposits: alloc::vec![entry], exits: alloc::vec![], touched: alloc::vec![payer, [6, 6, 6, 6]] }
    }

    #[test]
    fn a_child_is_settled_by_its_own_check() {
        let (p, b) = (parent(), deposited());
        let fresh = || claims_for(&VAULT);
        assert_eq!(b.shown(&mut fresh(), &p, &b.check(&p), None), Ok(compress(&ZERO, &b.claim(&p))));
        // A check that is not finished, under a key that the code does not name, of the same child elsewhere.
        let no = |f: &dyn Fn(&mut Vec<u64>), why| {
            let mut c = b.check(&p);
            f(&mut c);
            assert_eq!(b.shown(&mut fresh(), &p, &c, None), Err(why));
        };
        no(&|c| c[machine::c::PHASE] = machine::PROGRAM, Refused::State);
        no(&|c| c[machine::c::KEY] ^= 1, Refused::Signature);
        assert_eq!(b.shown(&mut fresh(), &p, &b.check(&[9; 4]), None), Err(Refused::Chain));
        // Other entries than the batch's, one sent to somebody else among them.
        for other in [alloc::vec![], alloc::vec![Crossing { to: [8, 8, 8, 9], ..b.deposits[0] }], alloc::vec![Crossing { n: 901, ..b.deposits[0] }]] {
            assert_eq!(Batch { deposits: other, ..b.clone() }.shown(&mut fresh(), &p, &b.check(&p), None), Err(Refused::Account));
        }
        // A transaction that does not touch the child.
        let away = Batch { touched: alloc::vec![[71, 7, 7, 7]], ..b.clone() };
        assert_eq!(away.shown(&mut fresh(), &p, &b.check(&p), None), Err(Refused::Rule));
    }

    #[test]
    fn what_comes_up_goes_where_it_says() {
        let p = parent();
        let (bob, sol) = ([72, 1, 1, 1], [99, 2, 2, 2]);
        let home = Crossing { data: LANDING, ..Crossing::value(bob, 300) };
        let b = Batch { exits: alloc::vec![Crossing::value(sol, 200), home], deposits: alloc::vec![], touched: alloc::vec![[6, 6, 6, 6], bob], ..deposited() };
        assert_eq!(b.shown(&mut claims_for(&VAULT), &p, &b.check(&p), None), Ok(compress(&ZERO, &b.claim(&p))));
        // The lamports for bob beside the account of another, or of nobody, or of three.
        for touched in [alloc::vec![[6, 6, 6, 6], [73, 1, 1, 1]], alloc::vec![[6, 6, 6, 6]], alloc::vec![[6, 6, 6, 6], bob, [73, 1, 1, 1]]] {
            let other = Batch { touched, ..b.clone() };
            assert_eq!(other.shown(&mut claims_for(&VAULT), &p, &b.check(&p), None), Err(Refused::Rule));
        }
        // An exit that goes on up is in the transaction's digest: with another there it is another transaction, and another claim.
        let only = Batch { exits: alloc::vec![Crossing::value(sol, 200)], ..b.clone() };
        let turned = Batch { exits: alloc::vec![Crossing::value([98, 2, 2, 2], 200)], ..b.clone() };
        assert_ne!(only.claim(&p), turned.claim(&p));
        assert_eq!(turned.shown(&mut claims_for(&VAULT), &p, &only.check(&p), None), Err(Refused::Account));
    }

    /// A child of a child of a child: each one's claims are established in an account opened for its name, by the same call.
    #[test]
    fn a_child_of_a_child_is_settled_by_the_same_call() {
        let base = deposited();
        let ids = [[6, 6, 6, 6], [61, 6, 6, 6], [62, 6, 6, 6]];
        // From the top: whose claims they are, and what it is called.
        let mut names = alloc::vec![(dg(&VAULT), parent())];
        for at in ids {
            let n = name(&names.last().unwrap().1, &at);
            names.push((n, instance(&n, &BOOKS)));
        }
        let mut below: Option<Vec<u64>> = None;
        let mut claims = ZERO;
        for (level, at) in ids.iter().enumerate().rev() {
            let (who, parent) = names[level];
            let b = Batch { at: *at, claims, touched: alloc::vec![[71, 7, 7, 7], *at], ..base.clone() };
            let mut account = claims_for(super::super::bytes(&who));
            let check = b.check(&parent);
            if below.is_some() {
                assert_eq!(b.shown(&mut account.clone(), &parent, &check, None), Err(Refused::Program), "claims that nobody showed");
                let other = claims_for(super::super::bytes(&who));
                assert_eq!(b.shown(&mut account.clone(), &parent, &check, Some(&other)), Err(Refused::Program), "another ledger's");
            }
            claims = b.shown(&mut account, &parent, &check, below.as_deref()).unwrap();
            assert_eq!(claims, compress(&ZERO, &b.claim(&parent)));
            below = Some(account);
        }
    }
}
