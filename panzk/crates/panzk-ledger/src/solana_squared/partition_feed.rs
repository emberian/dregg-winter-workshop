// SPDX-License-Identifier: AGPL-3.0-or-later
//! Resolution of a binary range market on a single finalized ledger observation.
//! The feed account and its three ordinary signing accounts must be pinned
//! at enrollment. A read requires a second proof of the same transaction.
//! The two reporters authorize what goes on the ledger. This is not
//! evidence of an Ethereum block or Solana account.
use super::*;
use crate::solana_squared::{
    market_evidence::{Seen, Shown},
    market_rule::{Bits, Feed, Path, Read, Rule, Stat, Window},
    partition_key::{Basis, MarketKey},
    step::short,
};

const ZERO: Root = [0; 4];
const ANCHOR: u64 = 0x414e43484f5231;
const READ: u64 = 0x5245534f4c5631;
const RANGE: u64 = 0x52414e47453031;

pub(super) fn issuer() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| load(include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/general_partition.semstate"), 17))
}

fn feed_book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| load(include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/general_partition_feed.semstate"), 17))
}

#[derive(Clone, Copy)]
pub struct Anchor {
    pub time: u64,
    pub reporters: [Root; 3],
}

pub struct Publication {
    pub run: Run,
    pub salt: Root,
    pub signers: [Root; 2],
    pub place: Place,
    pub post: Root,
}

pub struct Resolution {
    pub salt: Root,
    pub tx: Root,
    pub resolve: Run,
    pub observe: Run,
    pub value: u64,
    pub prices: Vec<u64>,
    pub post: Root,
}

fn bind(place: &mut Place, tx: Root) -> Result<(), String> {
    if place.tx != ZERO && place.tx != tx { return Err("different feed transaction".into()); }
    place.tx = tx;
    Ok(())
}

fn zero_move(place: Place, first: u64) -> Vec<u64> {
    let mut outputs = vec![first, 0, 0];
    outputs.extend(place.outs());
    outputs
}

fn binary(key: &MarketKey) -> Option<(Root, Root)> {
    let Rule::Path(p) = &key.rule else { return None };
    let Feed::Ledger { inst, key: feed, block: 4, way } = &p.feed else { return None };
    let Basis::Ranges { cuts } = &key.basis else { return None };
    let [cut] = cuts.as_slice() else { return None };
    (key.sound() && *inst == Feed::HERE && way.as_slice() == [true]
        && p.read == Read::Whole(Bits::word(0)) && p.window == Window::at(p.window.start)
        && p.stat == Stat::Last).then_some(([RANGE, p.window.start, key.opens, *cut], *feed))
}

/// Use this opening for all issuer actions, including mint and redeem.
/// Rules without a registered resolution path keep their legacy names.
pub fn market_name(key: &MarketKey) -> Root {
    let digest = short(&key.digest());
    binary(key).map_or(digest, |(rule, feed)| chain(&[rule, feed, digest]))
}

impl Anchor {
    fn label(&self) -> Root { [ANCHOR, self.time, 0, 0] }

    pub fn terms(&self) -> Root {
        let [u, v, w] = self.reporters;
        chain(&[self.label(), u, v, w])
    }

    pub fn address(&self) -> Root { h(self.label(), self.terms()) }

    pub fn rule(&self) -> Rule {
        Rule::Path(Path {
            feed: Feed::Ledger { inst: Feed::HERE, key: self.address(), block: 4, way: vec![true] },
            read: Read::Whole(Bits::word(0)), window: Window::at(self.time), stat: Stat::Last,
        })
    }

    pub fn registration(&self, shape: Root) -> Result<ProvenKey, String> {
        let reserved = chain(&[[28, 0, 0, 0], ZERO, ZERO, [5, 0, 0, 0]]);
        let [u, v, w] = self.reporters;
        if self.time == u64::MAX || u == v || v == w || u == w
            || self.reporters.iter().any(|x| x[0] == 0 || *x == self.address() || *x == reserved)
            || self.address() == reserved || self.address()[0] == 0 {
            return Err("invalid feed authorities".into());
        }
        Ok(ProvenKey { terms: self.terms(), shapes: vec![shape], asset: 0 })
    }

    fn run(&self, place: Place, value: u64, mode: u64, n: u64, market: Root) -> Run {
        let mut heap = header(place.outs());
        heap.extend([mode, self.time, value, n]);
        heap.extend(self.reporters.as_flattened());
        heap.extend(market);
        let after = h(self.terms(), [value, self.time, 1, 0]);
        Run { program: feed_book(), terms: self.terms(), before: if mode == 0 { ZERO } else { after },
            after, heap, outputs: zero_move(place, value) }
    }

    /// The two signing accounts must sign the zero-move legs following
    /// the anchor, in this order, with this transaction digest.
    pub fn publish(&self, mut place: Place, value: u64, pair: usize) -> Result<Publication, String> {
        self.registration(ZERO)?;
        if place.key != self.address() || place.slot != self.time { return Err("wrong anchor or slot".into()); }
        let [u, v, w] = self.reporters;
        let signers = *[[u, v], [u, w], [v, w]].get(pair).ok_or("unknown reporter pair")?;
        let salt = chain(&[[ANCHOR, self.time, value, pair as u64], place.key, self.terms()]);
        let tx = tx_of(&salt, &[], [place.key, signers[0], signers[1]].into_iter());
        bind(&mut place, tx)?;
        let run = self.run(place, value, 0, pair as u64, ZERO);
        Ok(Publication { post: run.after, run, salt, signers, place })
    }

    /// The receiver checks the historical account opening. The transaction
    /// then has to reproduce its value under the immutable anchor key.
    pub fn resolve(&self, key: &MarketKey, sets: u64, mut market: Place, mut feed: Place,
        number: u64, shown: &Shown, seen: &Seen) -> Result<Resolution, String> {
        self.registration(ZERO)?;
        let (rule, source) = binary(key).ok_or("expected one binary ledger observation")?;
        if key.rule != self.rule() || sets >= LIMIT || market.key == source || feed.key != source
            || market.inst != feed.inst || market.slot != feed.slot || market.slot <= self.time
            || !(key.opens..key.deadline).contains(&market.slot) {
            return Err("wrong observation or resolution window".into());
        }
        let known = shown.shows(&key.rule, &market.inst, seen)?;
        let value = key.rule.eval(&|f, t| known.get(&(f.clone(), t)).copied()).ok_or("unobserved value")?;
        let prices = key.basis.pays(key.q, value).ok_or("bad payout basis")?;
        let salt = chain(&[[READ, self.time, value, number], market.key, source, self.terms()]);
        let tx = tx_of(&salt, &[], [market.key, source].into_iter());
        bind(&mut market, tx)?;
        bind(&mut feed, tx)?;
        let observe = self.run(feed, value, 1, number, market.key);
        let t = [0x50415254495431, 2, key.q, key.deadline];
        let name = market_name(key);
        let terms = h(t, name);
        let before = h(h(terms, [sets, 0, 0, 0]), ZERO);
        let paid = chain(&[[0, prices[0], 0, 0], [1, prices[1], 0, 0]]);
        let post = h(h(terms, [sets, 1, 0, 0]), paid);
        let mut heap = header(market.outs());
        heap.extend([t, name, [5, value, number, sets], rule, source, self.terms(), short(&key.digest())].as_flattened());
        let resolve = Run { program: issuer(), terms, before, after: post, heap, outputs: zero_move(market, sets) };
        Ok(Resolution { salt, tx, resolve, observe, value, prices, post })
    }
}


pub const SHAPE: &str = "general_partition_feed";

fn sizing() -> Result<(Run, Run), String> {
    let a = Anchor { time: 9, reporters: [[17; 4], [18; 4], [19; 4]] };
    let at = Place { inst: [6; 4], key: a.address(), slot: 9, tx: ZERO, nonce: 0 };
    let p = a.publish(at, 300, 0)?;
    let home = [3; 4];
    let salt = chain(&[[READ, 9, 300, 1], home, at.key, a.terms()]);
    let later = Place { slot: 10, nonce: 1, tx: tx_of(&salt, &[], [home, at.key].into_iter()), ..at };
    Ok((p.run, a.run(later, 300, 1, 1, home)))
}

pub fn room() -> &'static SemTileCounts {
    static ROOM: OnceLock<SemTileCounts> = OnceLock::new();
    ROOM.get_or_init(|| {
        let (write, read) = sizing().expect("anchor sizing");
        let mut room = write.room().expect("publication fits");
        let other = read.room().expect("observation fits");
        room.hash_ops = room.hash_ops.max(other.hash_ops);
        room.arena_words = room.arena_words.max(other.arena_words);
        room
    })
}

pub fn shape_files() -> Result<Vec<(&'static str, String)>, String> {
    sizing()?.0.prove(room(), [61; 32])?.files().map_err(|e| format!("feed descriptor: {e:?}"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solana_squared::{market_evidence::show_ledger, step::{Auth, Batch, Ledger, Moves, StepLeg, Transaction, account, Keys}};

    #[test]
    fn authenticated_cut_and_window() {
        let a = Anchor { time: 9, reporters: [[17; 4], [18; 4], [19; 4]] };
        let key = MarketKey { rule: a.rule(), basis: Basis::Ranges { cuts: vec![200] }, q: 501,
            opens: 7, deadline: 16, epoch_slots: 8, hall: None };
        let Rule::Path(path) = &key.rule else { unreachable!() };
        let inst = [32; 4];
        let first = Place { inst, key: a.address(), slot: 9, nonce: 0, tx: ZERO };
        let feed = Place { slot: 10, nonce: 1, ..first };
        let market = Place { key: [25; 4], slot: 10, nonce: 3, ..first };
        for (x, winner) in [(199, 0), (200, 1), (201, 1)] {
            let mut p = a.publish(first, x, winner).unwrap();
            assert!(SemTileCounts::of(&p.run.execute().unwrap()).fits(room()));
            p.run.heap[18] ^= 1;
            assert!(p.run.execute().is_err());
            p.run.heap[18] ^= 1;
            let wrong = tx_of(&p.salt, &[], [a.address(), p.signers[1], p.signers[0]].into_iter());
            p.run.heap[..4].copy_from_slice(&wrong);
            p.run.outputs[3..7].copy_from_slice(&wrong);
            assert!(p.run.execute().is_err());

            let vk = a.registration([22; 4]).unwrap().bound_vk();
            let mut accounts = vec![(a.address(), account(&vk, &ZERO))];
            let keys = [1, 2, 3].map(|i| Keys::new([i; 32]));
            for (r, signer) in a.reporters.iter().zip(&keys) {
                accounts.push((*r, account(&signer.vk(), &ZERO)));
            }
            let mut genesis = Ledger::genesis(accounts, &[]).unwrap();
            genesis.slot = a.time;
            let mut batch = Batch::new(inst, &genesis);
            let moves = Moves::default();
            let mut legs = vec![StepLeg { key: a.address(), commitment: p.post, moves, auth: Auth::Claimed }];
            for reporter in p.signers {
                let i = a.reporters.iter().position(|&r| r == reporter).unwrap();
                let msg = batch.leg_digest(&p.place.tx, &reporter, &ZERO, &moves).unwrap();
                legs.push(StepLeg { key: reporter, commitment: ZERO, moves, auth: Auth::Signed(keys[i].sign(0, &msg).unwrap()) });
            }
            let incomplete = Transaction { salt: p.salt, legs: legs[..2].to_vec(), ..Transaction::default() };
            // transaction lays out the tape. The step program checks
            // each signature and the bound leg checks its own digest.
            let mut missing = Batch::new(inst, &genesis);
            missing.transaction(&incomplete).unwrap();
            assert!(missing.run().is_err());
            batch.transaction(&Transaction { salt: p.salt, legs, ..Transaction::default() }).unwrap();
            batch.run().unwrap();
            assert_eq!(batch.claims().len(), 1);
            p.run.heap[..4].copy_from_slice(&p.place.tx);
            p.run.outputs[3..7].copy_from_slice(&p.place.tx);
            p.run.check_leg(&inst, &batch.claims()[0], [22; 4]).unwrap();
            assert!(p.run.check_leg(&inst, &missing.claims()[0], [22; 4]).is_err());
            let mut then = batch.ledger().clone();
            let proof = show_ledger(&path.feed, a.time, &then, &|_| Some([a.terms(), [x, a.time, 1, 0]])).unwrap();
            let mut seen = Seen::default();
            seen.ledgers.entry(inst).or_default().push(a.time, then.root()).unwrap();
            assert!(a.resolve(&key, 3, market, feed, 7, &proof, &seen).is_err());
            then.slot += 1;
            seen.ledgers.get_mut(&inst).unwrap().push(then.slot, then.root()).unwrap();
            let mut pair = a.resolve(&key, 3, market, feed, 7, &proof, &seen).unwrap();
            assert_eq!(pair.prices[winner], 501);
            assert_eq!(pair.prices[1-winner], 0);
            assert_eq!(pair.observe.before, p.post);
            assert_eq!(pair.observe.after, p.post);
            assert!(SemTileCounts::of(&pair.observe.execute().unwrap()).fits(room()));
            pair.resolve.execute().unwrap();
            let bad = show_ledger(&path.feed, a.time, &then, &|_| Some([a.terms(), [x^1, a.time, 1, 0]])).unwrap();
            assert!(a.resolve(&key, 3, market, feed, 7, &bad, &seen).is_err());
            for i in [0, 10, 16, 17, 18, 19, 20, 24, 25, 26, 27, 28, 29, 30, 31, 32, 36, 40] {
                pair.resolve.heap[i] ^= 1;
                assert!(pair.resolve.execute().is_err(), "changed issuer word {i}");
                pair.resolve.heap[i] ^= 1;
            }
            for i in [0, 10, 16, 17, 18, 19, 20, 24, 28, 32] {
                pair.observe.heap[i] ^= 1;
                assert!(pair.observe.execute().is_err(), "changed observation word {i}");
                pair.observe.heap[i] ^= 1;
            }
            for slot in [9, 16] {
                pair.resolve.heap[5] = slot;
                pair.resolve.outputs[8] = slot;
                assert!(pair.resolve.execute().is_err(), "outside resolution window {slot}");
            }
            pair.resolve.heap[5] = 10;
            pair.resolve.outputs[8] = 10;
            pair.resolve.before = pair.post;
            assert!(pair.resolve.execute().is_err());
        }
    }
}
