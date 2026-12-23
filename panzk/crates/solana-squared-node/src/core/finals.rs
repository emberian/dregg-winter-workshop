// SPDX-License-Identifier: AGPL-3.0-or-later
//! Blocks that more than two thirds of the stake certified ([`Final`], Lean `PanZk.Zkvm.Samasika.Finality`).
//!
//! **What a staker signs.** Once a producer holds the lock of a batch and has opened it, it has made the batch's header for L1. It signs the statement that the block and that
//! header are the next certified ones ([`Named`]). A batch is made only on a locked one, so statement `n + 1` is of batch `n`, and all that hold the lock sign the
//! same bytes. The signature is on the disk before it is sent, and a number that has one gets no other: a second one of the number costs the bond.
//!
//! **What the others do.** The producers gather the signatures by the table of stakes that the statement before leaves
//! ([`certified_with`](dsig_solana_wire::finality::certified_with)). A quorum's are the
//! certificate, which every node keeps and shows to whoever asks. With less than a quorum there, nothing is certified and nobody loses anything. When the others are back they
//! sign the statements they missed, one after another.

use std::collections::BTreeMap;
use std::path::PathBuf;

use dsig_solana_wire::finality::{FINAL_BYTES, Final, Tally, certified, genesis_digest, quorum};
use dsig_solana_wire::keccak::HostKeccak256;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::Digest;
use panzk_zkvm::solana_squared::operator::signed_by;

use super::KEPT;
use crate::wire::{BinReader, BinWriter};

type Key = [u8; 32];
type Signature = [u8; 64];

/// Signers of a certificate, at most.
const MOST_SIGNERS: usize = 1 << 12;
/// Statements after the last certified one that a node takes signatures for.
const AHEAD: u64 = 4 * KEPT as u64;

/// Who may certify in an epoch, with what stake, and all the stake there is.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Weights {
    pub total: u64,
    pub of: BTreeMap<Key, u64>,
}

/// A statement with the two digests that its own is of: what the block's producer signed, and the header with which its batch settles on L1. The second is a function
/// of the first and the state before, and whoever has the state says so by signing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Named {
    pub statement: Final,
    pub block: Key,
    pub header: Key,
}

const NAMED_BYTES: usize = FINAL_BYTES + 64;

impl Named {
    fn after(before: &Final, slot: u64, block: Key, header: Key) -> Option<Self> {
        Some(Named { statement: before.then(&HostKeccak256, slot, certified(&HostKeccak256, &block, &header))?, block, header })
    }

    pub fn to_bytes(&self) -> [u8; NAMED_BYTES] {
        [&self.statement.to_bytes()[..], &self.block, &self.header].concat().try_into().expect("its length")
    }

    pub fn from_bytes(b: &[u8; NAMED_BYTES]) -> Option<Self> {
        let key = |at: usize| b[at..at + 32].try_into().expect("32 bytes");
        let n = Named { statement: Final::from_bytes(&b[..FINAL_BYTES])?, block: key(FINAL_BYTES), header: key(FINAL_BYTES + 32) };
        (n.statement.digest == certified(&HostKeccak256, &n.block, &n.header)).then_some(n)
    }
}

/// A staker's signature of a statement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Signed {
    pub named: Named,
    pub staker: Key,
    pub signature: Signature,
}

impl Signed {
    pub fn holds(&self) -> bool {
        signed_by(&self.staker, &self.named.statement.to_bytes(), &self.signature)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        [&self.named.to_bytes()[..], &self.staker, &self.signature].concat()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = BinReader::new(b);
        let s = Signed { named: Named::from_bytes(&r.fixed()?)?, staker: r.fixed()?, signature: r.fixed()? };
        r.is_empty().then_some(s)
    }
}

/// A certified statement, its signers in ascending order of their keys.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Certified {
    pub named: Named,
    pub signatures: Vec<(Key, Signature)>,
}

impl Certified {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        w.fixed(&self.named.to_bytes());
        w.u32(self.signatures.len() as u32);
        for (k, s) in &self.signatures {
            w.fixed(k);
            w.fixed(s);
        }
        w.finish()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let mut r = BinReader::new(b);
        let named = Named::from_bytes(&r.fixed()?)?;
        let n = r.u32().filter(|n| *n as usize <= MOST_SIGNERS)?;
        let signatures = (0..n).map(|_| Some((r.fixed()?, r.fixed()?))).collect::<Option<_>>()?;
        r.is_empty().then_some(Certified { named, signatures })
    }

    /// Whether it certifies its statement after `before`, by the stakes `by`, which are those that `before` leaves.
    pub fn check(&self, before: &Final, by: &Weights) -> Result<(), String> {
        let s = &self.named.statement;
        if !before.followed_by(&HostKeccak256, s) {
            return Err("a statement that does not go on from the last certified one".into());
        }
        let (mut t, bytes) = (Tally::NONE, s.to_bytes());
        for (k, sig) in &self.signatures {
            // Of one that was convicted since, nothing.
            let stake = by.of.get(k).copied().unwrap_or(0);
            t = t.add(k, stake).ok_or("a signer out of order")?;
            if !signed_by(k, &bytes, sig) {
                return Err("a signature of a statement".into());
            }
        }
        if quorum(t.signed, by.total) { Ok(()) } else { Err(format!("{} of {} is not more than two thirds of the stake", t.signed, by.total)) }
    }
}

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
    dir: PathBuf,
    /// This node's key, where it is a staker's.
    key: Option<SigningKey>,
    genesis: Final,
    /// The statements this node goes by: certified up to `done`, and after that those of the batches it opened itself.
    line: BTreeMap<u64, Entry>,
    done: u64,
    /// The last number this node signed.
    last: u64,
    /// Batches it opened, by their statement's number, while it does not know the statement before: slot, block and header.
    opened: BTreeMap<u64, (u64, Key, Key)>,
    /// The first statement of each number that each staker signed.
    votes: BTreeMap<u64, BTreeMap<Key, Signed>>,
}

impl Finals {
    /// The statements this node had, one a file in `dir`.
    pub fn open(instance: Key, genesis: &Digest, dir: PathBuf) -> Result<Self, String> {
        std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let mut f = Finals {
            dir, key: None, genesis: Final::genesis(instance, genesis_digest(&HostKeccak256, genesis)), line: BTreeMap::new(), done: 0, last: 0, opened: BTreeMap::new(), votes: BTreeMap::new(),
        };
        let bad = |what: &std::path::Path| format!("{}: not a statement this node wrote", what.display());
        for e in std::fs::read_dir(&f.dir).map_err(|e| format!("{}: {e}", f.dir.display()))? {
            let at = e.map_err(|e| e.to_string())?.path();
            // One that was being written when the node went down was not sent.
            let Some(n) = at.file_name().and_then(|n| n.to_str()?.parse::<u64>().ok()) else { continue };
            let b = std::fs::read(&at).map_err(|e| format!("{}: {e}", at.display()))?;
            let mut r = BinReader::new(&b);
            let own = r.opt(|r| r.fixed()).ok_or_else(|| bad(&at))?;
            let c = Certified::from_bytes(r.slice(1 << 20).ok_or_else(|| bad(&at))?).filter(|c| c.named.statement.number == n).ok_or_else(|| bad(&at))?;
            f.line.insert(n, Entry { named: c.named, own, signatures: c.signatures });
        }
        f.done = f.line.iter().filter(|e| !e.1.signatures.is_empty()).map(|e| *e.0).max().unwrap_or(0);
        f.last = f.line.iter().filter(|e| e.1.own.is_some()).map(|e| *e.0).max().unwrap_or(0);
        Ok(f)
    }

    /// This node signs with a staker's key. What it signed before a restart counts as what it hears from the others.
    pub fn sign_with(&mut self, key: SigningKey) {
        let staker = key.verifying_key().to_bytes();
        for (n, e) in self.line.range(self.done + 1..) {
            if let Some(signature) = e.own {
                self.votes.entry(*n).or_default().insert(staker, Signed { named: e.named, staker, signature });
            }
        }
        self.key = Some(key);
    }

    pub fn key(&self) -> Option<Key> {
        self.key.as_ref().map(|k| k.verifying_key().to_bytes())
    }

    /// What is certified and this node still has, oldest first.
    pub fn certificates(&self) -> impl Iterator<Item = &Named> {
        self.line.values().filter(|e| !e.signatures.is_empty()).map(|e| &e.named)
    }

    fn save(&self, n: u64) -> Result<(), String> {
        let e = &self.line[&n];
        let mut w = BinWriter::new();
        w.opt(e.own.as_ref(), |w, s| w.fixed(s));
        w.bytes(&Certified { named: e.named, signatures: e.signatures.clone() }.to_bytes());
        let (new, to) = (self.dir.join("new"), self.dir.join(n.to_string()));
        let write = || {
            std::fs::write(&new, w.finish())?;
            std::fs::File::open(&new)?.sync_all()?;
            std::fs::rename(&new, &to)?;
            std::fs::File::open(&self.dir)?.sync_all()
        };
        write().map_err(|e| format!("{}: {e}", to.display()))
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

    /// This node's signatures that no certificate has yet: to be sent again.
    pub fn waiting(&self) -> Vec<Signed> {
        let Some(k) = &self.key else { return vec![] };
        let staker = k.verifying_key().to_bytes();
        let own = |e: &Entry| Some(Signed { named: e.named, staker, signature: e.own? });
        self.line.range(self.done + 1..).filter_map(|e| own(e.1)).take(8).collect()
    }

    /// This node holds the lock of batch `seq` and has opened it: its block was won in `slot`.
    pub fn hold(&mut self, seq: u64, slot: u64, block: Key, header: Key, by: &dyn Fn(&Final) -> Option<Weights>) -> Result<News, String> {
        let n = seq + 1;
        if let Some(e) = self.line.get(&n) {
            if (e.named.block, e.named.header) != (block, header) {
                return Err(format!("another block or state is certified at {seq} than this node has"));
            }
            // Others certified it before. It signs all the same: L1 may lack one of theirs, when that staker is convicted by then.
            let (named, mut news) = (e.named, News::default());
            if e.own.is_none() && n > self.last {
                news.signed.extend(self.sign(named));
                self.line.get_mut(&n).expect("it is there").own = news.signed.first().map(|s| s.signature);
                if let Some(s) = news.signed.first() {
                    self.add(s);
                }
                self.save(n)?;
                self.last = n;
            }
            return Ok(news);
        }
        if n > self.done {
            self.opened.insert(n, (slot, block, header));
        }
        self.go_on(by)
    }

    /// One signature more on a certificate: when one of its signers is convicted, the others may still be a quorum of the stake that is left. Whether it was new.
    fn add(&mut self, s: &Signed) -> bool {
        let e = self.line.get_mut(&s.named.statement.number).filter(|e| !e.signatures.is_empty() && e.named == s.named && e.signatures.len() < MOST_SIGNERS);
        let Some((e, at)) = e.and_then(|e| Some((e.signatures.binary_search_by_key(&s.staker, |x| x.0).err()?, e))).map(|(at, e)| (e, at)) else { return false };
        e.signatures.insert(at, (s.staker, s.signature));
        true
    }

    fn sign(&self, named: Named) -> Option<Signed> {
        let k = self.key.as_ref()?;
        Some(Signed { named, staker: k.verifying_key().to_bytes(), signature: k.sign(&named.statement.to_bytes()).to_bytes() })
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
            // A number it signed before has the entry that it signed, so it is not here.
            let own = Some(()).filter(|_| at + 1 > self.last).and_then(|()| self.sign(named));
            self.line.insert(at + 1, Entry { named, own: own.map(|s| s.signature), signatures: vec![] });
            if let Err(e) = self.save(at + 1) {
                // It is not sent, and made again the same.
                self.line.remove(&(at + 1));
                self.opened.insert(at + 1, (slot, block, header));
                return Err(e);
            }
            if let Some(s) = own {
                self.last = at + 1;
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
        self.line.insert(n, Entry { named: c.named, own, signatures: c.signatures.clone() });
        self.save(n)?;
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
        if self.add(&s) {
            self.save(n)?;
        }
        self.go_on(by)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
                let mut f = Finals::open([7; 32], &[3; 50], dir.path().join(i.to_string())).unwrap();
                f.sign_with(k.clone());
                f
            });
            Net { all: all.collect(), by: Weights { total: stakes.iter().sum(), of: keys.iter().map(who).zip(stakes.iter().copied()).collect() }, _dir: dir }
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

    /// A node that went down after it signed signs nothing else of that number, whatever it is told afterwards, and sends the same bytes again.
    #[test]
    fn one_statement_a_number_over_a_restart() {
        let mut n = Net::new(&[50, 50]);
        let by = n.by.clone();
        let by = |_: &Final| Some(by.clone());
        let was = n.all[0].hold(0, 3, [1; 32], [9; 32], &by).unwrap().signed;
        let mut again = Finals::open([7; 32], &[3; 50], n._dir.path().join("0")).unwrap();
        again.sign_with(key(1));
        assert_eq!(again.waiting(), was);
        assert!(again.hold(0, 4, [2; 32], [9; 32], &by).is_err());
        assert!(again.hold(0, 3, [1; 32], [9; 32], &by).unwrap().signed.is_empty());
        assert_eq!(again.waiting(), was);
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
            let mut f = Finals::open([7; 32], &[3; 50], dir.clone()).unwrap();
            f.sign_with(key(1));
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
