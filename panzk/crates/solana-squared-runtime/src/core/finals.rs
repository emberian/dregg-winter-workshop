// SPDX-License-Identifier: AGPL-3.0-or-later
//! Blocks that more than two thirds of the stake certified ([`Final`], Lean `PanZk.Zkvm.Samasika.Finality`).
//!
//! **What a staker signs.** Once a producer holds the lock of a batch and has opened it, it has made the batch's header for L1. It signs the statement that the block and that
//! header are the next certified ones ([`Named`]). A batch is made only on a locked one, so statement `n + 1` is of batch `n`, and all that hold the lock sign the
//! same bytes. The statement is on the disk beside the key before it is signed, and a number that has one gets no other ([`Voter`]): a second one of the number
//! costs the bond. What a node goes by is changed on the disk first and then in memory, so an error leaves both as they were, and it is done again.
//!
//! **What the others do.** The producers gather the signatures by the table of stakes that the statement before leaves
//! ([`certified_with`](dsig_solana_wire::finality::certified_with)). A quorum's are the
//! certificate, which every node keeps and shows to whoever asks. With less than a quorum there, nothing is certified and nobody loses anything. When the others are back they
//! sign the statements they missed, one after another.
//!
//! **Whoever was away for long** begins at the certificate that L1 took last, for it may not know by whose stakes the ones before it are measured. It needs those too: the batches it takes one after
//! another are good by them. It gets them from that one down ([`Finals::fill`]), and each is good by the one after it, which has its name (Lean `BoundedMessages.whoever_jumped_comes_back`).

use std::collections::BTreeMap;
use std::path::Path;

use dsig_solana_wire::finality::{Final, genesis_digest, quorum};
use dsig_solana_wire::keccak::HostKeccak256;
use ed25519_dalek::SigningKey;
use panzk_zkvm::solana_squared::Digest;
use panzk_zkvm::solana_squared::certified::{MOST_SIGNERS, NAMED_BYTES, Signature};
pub use panzk_zkvm::solana_squared::certified::{Certified, Named, Signed, Weights};

use super::KEPT;
use super::voter::Voter;
use crate::durable::Records;
use crate::wire::{BinReader, BinWriter};

type Key = [u8; 32];

/// Statements after the last certified one that a node takes signatures for.
const AHEAD: u64 = 4 * KEPT as u64;

/// One number of the chain of statements.
#[derive(Clone, Debug)]
struct Entry {
    named: Named,
    own: Option<Signature>,
    /// Empty: not certified yet.
    signatures: Vec<(Key, Signature)>,
}

/// What came of something that a node was told.
#[derive(Debug, Default)]
pub struct News {
    /// This node's own signatures, to be sent.
    pub signed: Vec<Signed>,
    /// What is certified now and was not before.
    pub certified: Vec<Certified>,
    /// Two statements of one number with one staker's signature.
    pub twice: Option<[Signed; 2]>,
}

pub struct Finals {
    records: Records,
    /// This node's key, where it is a staker's.
    voter: Option<Voter>,
    genesis: Final,
    /// The statements this node goes by: certified up to `done`, and after that those of the batches it opened itself.
    line: BTreeMap<u64, Entry>,
    done: u64,
    /// The certificates from this number up to `done` are all here, and the one before it is not, if there is one.
    since: u64,
    /// Batches it opened, by their statement's number, while it does not know the statement before: slot, block and header.
    opened: BTreeMap<u64, (u64, Key, Key)>,
    /// The first statement of each number that each staker signed.
    votes: BTreeMap<u64, BTreeMap<Key, Signed>>,
}

impl Finals {
    /// The statements this node had, one a record in `dir`.
    pub fn open(instance: Key, genesis: &Digest, dir: &Path) -> Result<Self, String> {
        let why = |e: std::io::Error| format!("the statements of this node: {e}");
        let mut f = Finals {
            records: Records::open(dir).map_err(why)?, voter: None, genesis: Final::genesis(instance, genesis_digest(&HostKeccak256, genesis)), line: BTreeMap::new(), done: 0, since: 1, opened: BTreeMap::new(),
            votes: BTreeMap::new(),
        };
        for name in f.records.names().map_err(why)? {
            let read = || {
                let b = f.records.get(&name).ok()??;
                let mut r = BinReader::new(&b);
                let own = r.opt(|r| r.fixed())?;
                let c = Certified::from_bytes(r.slice(1 << 20)?)?;
                let s = &c.named.statement;
                (r.is_empty() && s.instance == instance && name == s.number.to_string()).then_some((s.number, Entry { named: c.named, own, signatures: c.signatures }))
            };
            let (n, e) = read().ok_or_else(|| format!("{}: not a statement this node wrote", dir.join(&name).display()))?;
            f.line.insert(n, e);
        }
        f.done = f.line.iter().filter(|e| !e.1.signatures.is_empty()).map(|e| *e.0).max().unwrap_or(0);
        f.since = f.unbroken(f.done.max(1));
        Ok(f)
    }

    /// This node signs with a staker's key, of whose statements there is a record in `dir`. What it signed before a restart counts as what it hears from the others.
    pub fn sign_with(&mut self, key: SigningKey, dir: &Path) -> Result<(), String> {
        let voter = Voter::open(key, &self.genesis.instance, dir)?;
        let staker = voter.staker();
        let own = self.line.range(self.done + 1..).filter_map(|e| Some(Signed { named: e.1.named, staker, signature: e.1.own? }));
        // The last one may be of a number that this node's records do not have: it went down in between, or they were lost.
        for s in own.chain(voter.last().filter(|s| s.named.statement.number > self.done)) {
            self.votes.entry(s.named.statement.number).or_default().insert(staker, s);
        }
        self.voter = Some(voter);
        Ok(())
    }

    pub fn key(&self) -> Option<Key> {
        self.voter.as_ref().map(Voter::staker)
    }

    /// What is certified and this node still has, oldest first.
    pub fn certificates(&self) -> impl Iterator<Item = &Named> {
        self.line.values().filter(|e| !e.signatures.is_empty()).map(|e| &e.named)
    }

    /// Go by `e` for its number, once the disk has it.
    fn put(&mut self, e: Entry) -> Result<(), String> {
        let (n, mut w) = (e.named.statement.number, BinWriter::new());
        w.opt(e.own.as_ref(), |w, s| w.fixed(s));
        w.bytes(&Certified { named: e.named, signatures: e.signatures.clone() }.to_bytes());
        self.records.put(&n.to_string(), &w.finish()).map_err(|e| format!("statement {n}: {e}"))?;
        self.line.insert(n, e);
        Ok(())
    }

    /// The number of the last certified statement: so many blocks are final.
    pub fn done(&self) -> u64 {
        self.done
    }

    /// The statement of number `n` that this node goes by.
    pub fn statement(&self, n: u64) -> Option<Final> {
        if n == 0 { Some(self.genesis) } else { self.line.get(&n).map(|e| e.named.statement) }
    }

    /// The last certified statement, or the genesis.
    pub fn last_certified(&self) -> Final {
        self.statement(self.done).expect("the last certified statement is kept")
    }

    /// The certificate of statement `n`.
    pub fn certified(&self, n: u64) -> Option<Certified> {
        let e = self.line.get(&n).filter(|e| !e.signatures.is_empty())?;
        Some(Certified { named: e.named, signatures: e.signatures.clone() })
    }

    /// A quorum's signatures of statement `n` by the stakes `by`, in ascending order of their keys and as few as there may be: what L1 is shown. A staker that was convicted since
    /// counts for nothing there, so another's signature may have to stand in for its.
    pub fn quorum_of(&self, n: u64, by: &Weights) -> Option<(Final, Vec<(Key, Signature)>)> {
        let e = self.line.get(&n)?;
        let more = self.votes.get(&n).into_iter().flatten().filter(|v| v.1.named == e.named).map(|v| (*v.0, v.1.signature));
        let all: BTreeMap<Key, Signature> = e.signatures.iter().copied().chain(more).collect();
        let mut heavy: Vec<(u64, Key)> = all.keys().filter_map(|k| Some((*by.of.get(k)?, *k))).collect();
        heavy.sort_unstable_by(|a, b| b.cmp(a));
        let (mut signed, mut of) = (0, BTreeMap::new());
        for (stake, k) in heavy {
            if quorum(signed, by.total) {
                break;
            }
            signed += stake;
            of.insert(k, all[&k]);
        }
        quorum(signed, by.total).then(|| (e.named.statement, of.into_iter().collect()))
    }

    /// The certificates from number `n` on, for one that lacks them.
    pub fn from(&self, n: u64) -> Vec<Certified> {
        (n..=self.done).map_while(|n| self.certified(n)).take(KEPT).collect()
    }

    /// The first number from which on the certificates before `n` are all here: `n` itself, if the one before it is not.
    fn unbroken(&self, n: u64) -> u64 {
        let here = self.line.range(..n).rev().zip((1..n).rev()).take_while(|(e, k)| e.0 == k && !e.1.signatures.is_empty());
        here.last().map_or(n, |(_, k)| k)
    }

    /// From where on to ask for the certificates that this node lacks before one that it has, if it needs those from number `need` on. They come from the last one down.
    pub fn lacks(&self, need: u64) -> Option<u64> {
        let need = need.max(1);
        (self.since > need).then(|| need.max(self.since.saturating_sub(KEPT as u64)))
    }

    /// Take the certificates before the first that is here, in ascending order as [`Self::from`] shows them. A statement has the name of the one before it, so what a certified one names is what was
    /// certified, whoever says so and by whatever stakes.
    pub fn fill(&mut self, all: &[Certified]) -> Result<(), String> {
        let was = self.since;
        for c in all.iter().rev().filter(|c| c.named.statement.number < was) {
            let n = c.named.statement.number;
            // Of another part than the one that is lacking next.
            if n == 0 || n + 1 != self.since {
                continue;
            }
            if !self.statement(self.since).is_some_and(|next| c.named.statement.followed_by(&HostKeccak256, &next)) {
                return Err(format!("not the statement that the certified one of number {} goes on from", self.since));
            }
            // Whose stakes they had is not known here. They are shown to others as they came, so each has to be somebody's.
            c.signed(&Weights::default())?;
            if c.signatures.is_empty() {
                return Err("a certificate that nobody signed".into());
            }
            self.put(Entry { named: c.named, own: None, signatures: c.signatures.clone() })?;
            self.since = self.unbroken(n);
        }
        Ok(())
    }

    /// This node's signatures that no certificate has yet: to be sent again.
    pub fn waiting(&self) -> Vec<Signed> {
        let Some(staker) = self.key() else { return vec![] };
        self.votes.range(self.done + 1..).filter_map(|v| v.1.get(&staker)).copied().take(8).collect()
    }

    /// This node holds the lock of batch `seq` and has opened it: its block was won in `slot`.
    pub fn hold(&mut self, seq: u64, slot: u64, block: Key, header: Key, by: &dyn Fn(&Final) -> Option<Weights>) -> Result<News, String> {
        let n = seq + 1;
        if let Some(e) = self.line.get(&n) {
            if (e.named.block, e.named.header) != (block, header) {
                return Err(format!("another block or state is certified at {seq} than this node has"));
            }
            // Others certified it before. It signs all the same: L1 may lack one of theirs, when that staker is convicted by then.
            let mut e = e.clone();
            let own = if e.own.is_none() { self.sign(e.named)? } else { None };
            if let Some(s) = own {
                e.own = Some(s.signature);
                add(&mut e, &s);
                self.put(e)?;
            }
            return Ok(News { signed: own.into_iter().collect(), ..News::default() });
        }
        if n > self.done {
            self.opened.insert(n, (slot, block, header));
        }
        self.go_on(by)
    }

    fn sign(&mut self, named: Named) -> Result<Option<Signed>, String> {
        self.voter.as_mut().map_or(Ok(None), |v| v.sign(named))
    }

    /// Sign what goes on from the last statement, and gather what a quorum signed.
    pub fn go_on(&mut self, by: &dyn Fn(&Final) -> Option<Weights>) -> Result<News, String> {
        let mut news = News::default();
        loop {
            let at = self.line.last_key_value().map_or(0, |l| *l.0).max(self.done);
            self.opened.retain(|n, _| *n > at);
            let Some((slot, block, header)) = self.opened.remove(&(at + 1)) else { break };
            let before = self.statement(at).ok_or("the statement before")?;
            let named = Named::after(&before, slot, block, header).ok_or("a block that is not after the last certified one")?;
            // The key itself knows what it signed of the number, whatever this node's records say. On an error nothing is sent, and the same is made again.
            let own = self.sign(named).and_then(|own| self.put(Entry { named, own: own.map(|s| s.signature), signatures: vec![] }).map(|()| own));
            if own.is_err() {
                self.opened.insert(at + 1, (slot, block, header));
            }
            let own = own?;
            if let Some(s) = own {
                self.votes.entry(at + 1).or_default().insert(s.staker, s);
                news.signed.push(s);
            }
        }
        while let Some(c) = self.gather(by) {
            self.certify(&c)?;
            news.certified.push(c);
        }
        Ok(news)
    }

    /// The certificate of the next statement, if a quorum has signed one.
    fn gather(&self, by: &dyn Fn(&Final) -> Option<Weights>) -> Option<Certified> {
        let (before, votes) = (self.last_certified(), self.votes.get(&(self.done + 1))?);
        let by = by(&before)?;
        let mut stakes: BTreeMap<[u8; NAMED_BYTES], u64> = BTreeMap::new();
        for (k, v) in votes.iter().filter(|v| before.followed_by(&HostKeccak256, &v.1.named.statement)) {
            *stakes.entry(v.named.to_bytes()).or_default() += by.of.get(k).copied().unwrap_or(0);
        }
        let named = Named::from_bytes(&stakes.into_iter().find(|s| quorum(s.1, by.total))?.0)?;
        let signatures = votes.iter().filter(|v| v.1.named == named && by.of.get(v.0).is_some_and(|s| *s > 0)).map(|(k, v)| (*k, v.signature)).collect();
        Some(Certified { named, signatures })
    }

    fn certify(&mut self, c: &Certified) -> Result<(), String> {
        let n = c.named.statement.number;
        let own = match self.line.get(&n) {
            Some(e) if e.named != c.named => return Err(format!("a quorum of the stake certified another block or state at {} than this node has", n - 1)),
            e => e.and_then(|e| e.own),
        };
        self.put(Entry { named: c.named, own, signatures: c.signatures.clone() })?;
        if n > self.done + 1 {
            self.since = n;
        }
        self.done = n;
        // A certificate stays: whoever was away goes from one to the next. The other votes stay for a while, to find who signs twice.
        self.votes.retain(|k, _| k + KEPT as u64 > n);
        Ok(())
    }

    /// A certificate that somebody shows: of the next statement, or of one this node has. That which L1 took last (`l1`) needs no signatures, and a node that lacks the ones
    /// before it goes on from there: it may not know any more whose stakes they are measured by.
    pub fn show(&mut self, c: Certified, l1: Option<Final>, by: &dyn Fn(&Final) -> Option<Weights>) -> Result<News, String> {
        if c.named.statement.number <= self.done {
            return Ok(News::default());
        }
        if c.named.statement.number > self.done + 1 && l1 == Some(c.named.statement) && !c.signatures.is_empty() {
            // L1 says which statement it is, and not who signed it. The signatures are kept, shown to whoever asks and held against a second statement of a signer, so each has to be somebody's
            // ([`Self::fill`]).
            c.signed(&Weights::default())?;
            self.certify(&c)?;
            // What it opened itself since the last one it knew is not in this line of statements any more.
            self.line.retain(|n, e| *n > c.named.statement.number || !e.signatures.is_empty());
            let mut news = self.go_on(by)?;
            news.certified.insert(0, c);
            return Ok(news);
        }
        let before = self.last_certified();
        c.check(&before, &by(&before).ok_or("this node does not know yet whose stakes certify the next block")?)?;
        self.certify(&c)?;
        let mut news = self.go_on(by)?;
        news.certified.insert(0, c);
        Ok(news)
    }

    /// A staker's signature, of a key that has staked.
    pub fn vote(&mut self, s: Signed, by: &dyn Fn(&Final) -> Option<Weights>) -> Result<News, String> {
        let n = s.named.statement.number;
        if s.named.statement.instance != self.genesis.instance || n == 0 || n > self.done + AHEAD {
            return Err("a statement of another instance, or far ahead".into());
        }
        let in_cert = || {
            let e = self.line.get(&n)?;
            let i = e.signatures.binary_search_by_key(&s.staker, |x| x.0).ok()?;
            Some(Signed { named: e.named, staker: s.staker, signature: e.signatures[i].1 })
        };
        let was = self.votes.get(&n).and_then(|v| v.get(&s.staker)).copied().or_else(in_cert);
        if was.is_some_and(|w| w.named.statement == s.named.statement) {
            return Ok(News::default());
        }
        if !s.holds() {
            return Err("not the staker's signature".into());
        }
        if let Some(w) = was {
            return Ok(News { twice: Some([w, s]), ..News::default() });
        }
        // Of a number that is long certified nothing more is kept: whoever signed twice there is found by the certificate.
        if n + KEPT as u64 > self.done {
            self.votes.entry(n).or_default().insert(s.staker, s);
        }
        if let Some(mut e) = self.line.get(&n).cloned().filter(|e| e.named == s.named) {
            if add(&mut e, &s) {
                self.put(e)?;
            }
        }
        self.go_on(by)
    }
}

/// One signature more on a certificate: when one of its signers is convicted, the others may still be a quorum of the stake that is left. Whether it was new.
fn add(e: &mut Entry, s: &Signed) -> bool {
    let (is, at) = (!e.signatures.is_empty() && e.signatures.len() < MOST_SIGNERS, e.signatures.binary_search_by_key(&s.staker, |x| x.0));
    let Some(at) = at.err().filter(|_| is) else { return false };
    e.signatures.insert(at, (s.staker, s.signature));
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::durable::Step;
    use ed25519_dalek::Signer as _;
    use std::path::PathBuf;

    fn key(n: u8) -> SigningKey {
        SigningKey::from_bytes(&[n; 32])
    }

    fn who(k: &SigningKey) -> Key {
        k.verifying_key().to_bytes()
    }

    struct Net {
        all: Vec<Finals>,
        by: Weights,
        _dir: tempfile::TempDir,
    }

    impl Net {
        fn new(stakes: &[u64]) -> Self {
            let dir = tempfile::tempdir().unwrap();
            let keys: Vec<SigningKey> = (1..=stakes.len() as u8).map(key).collect();
            let all = keys.iter().enumerate().map(|(i, k)| {
                let mut f = Finals::open([7; 32], &[3; 50], &dir.path().join(i.to_string())).unwrap();
                f.sign_with(k.clone(), &dir.path().join(format!("{i}-signed"))).unwrap();
                f
            });
            Net { all: all.collect(), by: Weights { total: stakes.iter().sum(), of: keys.iter().map(who).zip(stakes.iter().copied()).collect() }, _dir: dir }
        }

        /// Node `i` goes down and starts again, with its records or without them.
        fn restart(&mut self, i: usize, forgets: bool) {
            let gone = self._dir.path().join("gone");
            drop(std::mem::replace(&mut self.all[i], Finals::open([7; 32], &[3; 50], &gone).unwrap()));
            let at: PathBuf = self._dir.path().join(i.to_string());
            if forgets {
                std::fs::remove_dir_all(&at).unwrap();
            }
            let mut f = Finals::open([7; 32], &[3; 50], &at).unwrap();
            f.sign_with(key(i as u8 + 1), &self._dir.path().join(format!("{i}-signed"))).unwrap();
            self.all[i] = f;
        }

        /// Those of `who` hold batch `seq`, and the others hear what they sign.
        fn hold(&mut self, who: &[usize], seq: u64) {
            let by = self.by.clone();
            for &i in who {
                let news = self.all[i].hold(seq, 10 * seq + 3, [seq as u8; 32], [9; 32], &|_| Some(by.clone())).unwrap();
                for s in news.signed {
                    for j in who.iter().filter(|j| **j != i) {
                        assert!(self.all[*j].vote(s, &|_| Some(by.clone())).unwrap().twice.is_none());
                    }
                }
            }
        }
    }

    /// Two thirds exactly certify nothing. When the last staker is back it signs the numbers it missed, in their order, and all are certified.
    #[test]
    fn a_quorum_certifies_and_two_thirds_do_not() {
        let mut n = Net::new(&[40, 26, 1, 33]);
        n.hold(&[0, 1, 2, 3], 0);
        assert!(n.all.iter().all(|f| f.done() == 1));
        // 66 of 100, and then 67.
        n.hold(&[0, 1], 1);
        n.hold(&[0, 1], 2);
        assert_eq!((n.all[0].done(), n.all[0].waiting().len()), (1, 2));
        let by = n.by.clone();
        let by = |_: &Final| Some(by.clone());
        // It has the second batch before the first: it signs neither until it knows what it goes on from.
        let news = n.all[2].hold(2, 23, [2; 32], [9; 32], &by).unwrap();
        assert!(news.signed.is_empty());
        let news = n.all[2].hold(1, 13, [1; 32], [9; 32], &by).unwrap();
        assert_eq!(news.signed.iter().map(|s| s.named.statement.number).collect::<Vec<_>>(), [2, 3]);
        for s in news.signed.iter().rev() {
            n.all[0].vote(*s, &by).unwrap();
        }
        assert_eq!((n.all[0].done(), n.all[0].waiting().len()), (3, 0));
        // Whoever was not there is shown the certificates, one after another.
        let (first, second) = (n.all[0].certified(2).unwrap(), n.all[0].certified(3).unwrap());
        assert_eq!(Certified::from_bytes(&first.to_bytes()), Some(first.clone()));
        assert!(n.all[3].show(second.clone(), None, &by).is_err(), "one that does not go on from its last");
        let mut short = first.clone();
        short.signatures.remove(0);
        assert!(n.all[3].show(short, None, &by).is_err());
        let mut twice = first.clone();
        twice.signatures[1] = twice.signatures[0];
        assert!(n.all[3].show(twice, None, &by).is_err());
        assert_eq!(n.all[3].show(first, None, &by).unwrap().certified.len(), 1);
        n.all[3].show(second, None, &by).unwrap();
        assert_eq!(n.all[3].last_certified(), n.all[0].last_certified());
        assert!(n.all[3].hold(1, 13, [1; 32], [8; 32], &by).is_err(), "a state that is not the certified one");
    }

    /// Whoever was away for longer than one answer has room for begins at the certificate that L1 has, and gets those before it from there down: from anybody, knowing no stakes, and none that is not the one
    /// that the next has the name of. What it lacks it knows after a restart.
    #[test]
    fn who_went_past_certificates_gets_them_back() {
        let mut n = Net::new(&[50, 50, 0]);
        let last = 2 * KEPT as u64 + 9;
        n.hold(&[0, 1, 2], 0);
        for seq in 1..last {
            n.hold(&[0, 1], seq);
        }
        let of = |n: &Net, k: u64| n.all[0].certified(k).unwrap();
        let l1 = of(&n, last);
        assert_eq!((n.all[2].done(), n.all[2].lacks(1)), (1, None));
        n.all[2].show(l1.clone(), Some(l1.named.statement), &|_| None).unwrap();
        assert_eq!((n.all[2].done(), n.all[2].lacks(1)), (last, Some(last - KEPT as u64)));
        assert_eq!((n.all[2].lacks(last - 3), n.all[2].lacks(last)), (Some(last - 3), None));
        // What L1 took last with a signature that is nobody's, or with its signers out of order, was not taken: nothing of it was kept, and nobody was held to have signed twice by it.
        {
            let dir = tempfile::tempdir().unwrap();
            let mut away = Finals::open([7; 32], &[3; 50], dir.path()).unwrap();
            let (mut nobodys, mut unordered) = (l1.clone(), l1.clone());
            nobodys.signatures[0].1[0] ^= 1;
            unordered.signatures.swap(0, 1);
            for bad in [nobodys, unordered] {
                assert!(away.show(bad, Some(l1.named.statement), &|_| None).is_err());
                assert_eq!((away.done(), away.certified(last)), (0, None));
            }
            away.show(l1.clone(), Some(l1.named.statement), &|_| None).unwrap();
            assert_eq!(away.certified(last), Some(l1.clone()));
        }
        // Another statement of the number, or this one with a signature that is nobody's.
        let before = of(&n, last - 1);
        let other = Certified { named: Named::after(&of(&n, last - 2).named.statement, 10 * (last - 2) + 4, [5; 32], [9; 32]).unwrap(), ..before.clone() };
        let mut nobodys = before.clone();
        nobodys.signatures[0].1[0] ^= 1;
        for bad in [other, nobodys, Certified { signatures: vec![], ..before }] {
            assert!(n.all[2].fill(&[bad]).is_err());
        }
        // One that is further back says nothing yet.
        let further = of(&n, last - 2);
        n.all[2].fill(&[further]).unwrap();
        assert_eq!(n.all[2].lacks(1), Some(last - KEPT as u64));
        let mut answers = 0;
        while let Some(from) = n.all[2].lacks(1) {
            let all = n.all[0].from(from);
            n.all[2].fill(&all).unwrap();
            answers += 1;
            n.restart(2, false);
        }
        assert_eq!(answers, 3);
        assert!((1..=last).all(|k| n.all[2].certified(k).map(|c| c.named) == Some(of(&n, k).named)));
    }

    /// A node that went down after it signed signs nothing else of that number, whatever it is told afterwards, and sends the same bytes again.
    #[test]
    fn one_statement_a_number_over_a_restart() {
        let mut n = Net::new(&[50, 50]);
        let by = n.by.clone();
        let by = |_: &Final| Some(by.clone());
        let was = n.all[0].hold(0, 3, [1; 32], [9; 32], &by).unwrap().signed;
        n.restart(0, false);
        let again = &mut n.all[0];
        assert_eq!(again.waiting(), was);
        assert!(again.hold(0, 4, [2; 32], [9; 32], &by).is_err());
        assert!(again.hold(0, 3, [1; 32], [9; 32], &by).unwrap().signed.is_empty());
        assert_eq!(again.waiting(), was);
    }

    /// A node whose directory is gone, or that went down between the key's record and its own, sends what its key signed last, and signs neither another statement of that
    /// number nor one of a number before.
    #[test]
    fn a_node_that_lost_its_records_signs_nothing_twice() {
        let mut n = Net::new(&[50, 50]);
        let by = n.by.clone();
        let by = |_: &Final| Some(by.clone());
        let mut said = vec![];
        for seq in 0..3 {
            said.extend(n.all[0].hold(seq, 10 * seq + 3, [1; 32], [9; 32], &by).unwrap().signed);
        }
        n.restart(0, true);
        assert_eq!(n.all[0].waiting(), said[2..]);
        // The same first batch, another second one, and a third that goes on from it.
        for (seq, slot) in [(0, 3), (1, 14), (2, 23), (3, 33)] {
            said.extend(n.all[0].hold(seq, slot, [1; 32], [9; 32], &by).unwrap().signed);
        }
        assert_eq!(said.iter().map(|s| s.named.statement.number).collect::<Vec<_>>(), [1, 2, 3, 4]);
        assert!(said.iter().all(|a| said.iter().all(|b| !a.named.statement.conflicts(&b.named.statement))));
    }

    /// A stop anywhere in either record, with a restart and without: the number is signed in the end, by the same bytes, and nothing left before the disk had it.
    #[test]
    fn a_statement_survives_a_stop_at_every_step() {
        for step in Step::ALL {
            for (of_the_key, restart) in [(true, true), (true, false), (false, true), (false, false)] {
                let mut n = Net::new(&[50, 50]);
                let by = n.by.clone();
                let by = |_: &Final| Some(by.clone());
                n.all[0].hold(0, 3, [1; 32], [9; 32], &by).unwrap();
                if of_the_key { n.all[0].voter.as_mut().unwrap().stop_after(step) } else { n.all[0].records.stop_after(step) }
                assert!(n.all[0].hold(1, 13, [2; 32], [9; 32], &by).is_err());
                assert_eq!(n.all[0].waiting().len(), 1, "what failed is not sent");
                if restart {
                    n.restart(0, false);
                }
                n.all[0].hold(1, 13, [2; 32], [9; 32], &by).unwrap();
                n.all[0].go_on(&by).unwrap();
                let sent = n.all[0].waiting();
                assert_eq!(sent.iter().map(|s| (s.named.statement.number, s.named.block)).collect::<Vec<_>>(), [(1, [1; 32]), (2, [2; 32])], "{step:?}");
                assert!(sent.iter().all(Signed::holds));
            }
        }
    }

    /// A certificate that the disk did not take is not gone by.
    #[test]
    fn a_certificate_is_durable_before_it_counts() {
        let mut n = Net::new(&[70, 30]);
        let by = n.by.clone();
        let by = |_: &Final| Some(by.clone());
        n.hold(&[0, 1], 0);
        let c = n.all[0].certified(1).unwrap();
        n.restart(1, true);
        n.all[1].records.stop_after(Step::Written);
        assert!(n.all[1].show(c.clone(), None, &by).is_err());
        assert!(n.all[1].done() == 0 && n.all[1].statement(1).is_none());
        n.all[1].show(c, None, &by).unwrap();
        assert_eq!(n.all[1].done(), 1);
    }

    /// A staker with a quorum of its own went down between its signature and the certificate: when it is back it certifies with nobody's help. What is sent for numbers that are
    /// long certified takes no room.
    #[test]
    fn its_own_signature_counts_after_a_restart() {
        let n = Net::new(&[70, 30]);
        let by = n.by.clone();
        let some = |_: &Final| Some(by.clone());
        let dir = n._dir.path().join("alone");
        let open = || {
            let mut f = Finals::open([7; 32], &[3; 50], &dir).unwrap();
            f.sign_with(key(1), &n._dir.path().join("alone-signed")).unwrap();
            f
        };
        // It does not know yet whose stakes certify, so nothing is gathered.
        assert_eq!(open().hold(0, 3, [1; 32], [9; 32], &|_| None).unwrap().signed.len(), 1);
        let mut f = open();
        assert_eq!(f.done(), 0);
        assert_eq!(f.go_on(&some).unwrap().certified.len(), 1);
        for seq in 1..3 * KEPT as u64 {
            f.hold(seq, 10 * seq, [seq as u8; 32], [9; 32], &some).unwrap();
        }
        assert_eq!(f.done(), 3 * KEPT as u64);
        for number in 1..=f.done() {
            let named = Named::after(&f.statement(number - 1).unwrap(), 10 * number, [5; 32], [5; 32]).unwrap();
            f.vote(Signed { named, staker: who(&key(2)), signature: key(2).sign(&named.statement.to_bytes()).to_bytes() }, &some).unwrap();
        }
        assert!(f.votes.len() <= KEPT);
    }

    /// The two signatures of a staker that signs two statements of a number are found, also when the first is in a certificate already.
    #[test]
    fn two_statements_of_a_number_are_found() {
        let mut n = Net::new(&[40, 40, 20]);
        let by = n.by.clone();
        let by = |_: &Final| Some(by.clone());
        let other = |k: &SigningKey, f: &Finals, number: u64| {
            let named = Named::after(&f.statement(number - 1).unwrap(), 10 * number, [5; 32], [5; 32]).unwrap();
            Signed { named, staker: who(k), signature: k.sign(&named.statement.to_bytes()).to_bytes() }
        };
        n.hold(&[0, 1, 2], 0);
        let bad = other(&key(2), &n.all[0], 1);
        let [a, b] = n.all[0].vote(bad, &by).unwrap().twice.unwrap();
        assert!(a.holds() && b.holds() && a.staker == b.staker && a.named.statement.conflicts(&b.named.statement));
        n.all[1].votes.clear();
        assert!(n.all[1].vote(bad, &by).unwrap().twice.is_some(), "from the certificate");
        let forged = Signed { staker: who(&key(3)), ..bad };
        assert!(n.all[0].vote(forged, &by).is_err(), "another's signature convicts nobody");
        assert_eq!(Signed::from_bytes(&bad.to_bytes()), Some(bad));
    }
}
