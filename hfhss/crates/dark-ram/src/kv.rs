//! A key-value store as a B+-tree in an oblivious RAM, generic over [`RamBackend`], with oblivious lookup and insert.
//!
//! ## Layout
//! Fanout `F` (at most `F` children, `C = F - 1` keys per node), keys below `2^m`, values of `W` words. A node is one
//! RAM record of `1 + C + max(F, C W)` words: `[nkeys, key_0 .. key_{C-1}, then children (internal) or values (leaf)]`.
//! Unused key slots hold the sentinel `2^m` (above every key), unused children and values are zero. The tree has a
//! fixed height `h`: the root (record `0`) is internal, every leaf is at depth `h`, and the store starts as a chain of
//! nodes with one child each down to an empty leaf (internal nodes may hold zero keys). New nodes are allocated at a
//! shared counter `next_free`.
//!
//! ## Operations (every lookup does the same work, every insert does the same work)
//! - **Lookup** `k`: at each internal level the child slot is `c = #{j : key_j <= k}` (comparison gates
//!   [`Spec::lt`]; the keys are sorted, so the bits are a thermometer and its differences a one-hot), the child index is
//!   the one-hot's inner product with the children, read at that shared index. At the leaf, equality gates give the
//!   hit bits; `found` and the value are inner products.
//! - **Insert** `(k, v)`, top-down with preemptive splitting: at each internal level the child on `k`'s path is read
//!   and tested for fullness (an equality gate on its key count). The split halves (at public positions, since only
//!   a full node is split) and the parent with the separator and the new child pointer inserted at the secret
//!   position `c` (products with the thermometer and one-hot) are always computed, then selected by the fullness bit.
//!   Every level writes the parent, the left half (the child's own index) and the right half (at `next_free`, which
//!   then advances by the fullness bit; when nothing splits the write lands on an unused record), and descends into
//!   the half that holds `k`. At the leaf, an existing key's value is replaced and a new key is inserted in order; both
//!   results are computed and selected by the `exists` bit.
//! - The root is never split (the height is fixed): an insert into a store whose root is full aborts with
//!   [`KvError::Full`] before it writes anything. The bit is opened at the start of each insert and is one only when
//!   the insert fails. Records used are
//!   bounded publicly by `h + 1 + h * inserts`; an insert that could exceed the RAM is refused before it starts
//!   ([`KvError::Capacity`]), independently of the data.
//!
//! Comparisons and multiplications run in an [`Mpc3`] on the shares the backend returns: party `j`'s shares only reach
//! party `j`'s thread. The security model is that of the backend and of [`crate::mpc`] (semi-honest, one corruption).

use crate::mpc::{cst, open, reveal, Mpc3, MpcStats, Round, Spec};
use crate::rss::{RssVec, RssWord};
use crate::{RamBackend, RamError};

/// Why an operation failed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KvError {
    Ram(RamError),
    /// The root is full: the fixed-height tree cannot take another key.
    Full,
    /// The RAM may not have room for the records this insert could allocate.
    Capacity,
}

impl From<RamError> for KvError {
    fn from(e: RamError) -> Self {
        KvError::Ram(e)
    }
}

/// Shape of a store.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KvParams {
    pub fanout: usize,
    pub key_bits: usize,
    pub w: usize,
    pub height: usize,
}

impl KvParams {
    pub fn c(&self) -> usize {
        self.fanout - 1
    }
    /// Record width.
    pub fn record(&self) -> usize {
        1 + self.c() + self.fanout.max(self.c() * self.w)
    }
    fn sent(&self) -> u64 {
        1u64 << self.key_bits
    }
    fn key(&self, j: usize) -> usize {
        1 + j
    }
    fn child(&self, j: usize) -> usize {
        1 + self.c() + j
    }
    fn val(&self, j: usize, i: usize) -> usize {
        1 + self.c() + j * self.w + i
    }
    /// Bits for an equality test on a key count.
    fn count_bits(&self) -> usize {
        (usize::BITS - self.fanout.leading_zeros()) as usize + 1
    }
}

/// Work of one operation, summed over the three parties.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct KvWork {
    pub reads: u64,
    pub writes: u64,
    pub mpc: MpcStats,
    pub rounds: u64,
    pub bytes: u64,
}

/// The store.
pub struct KvStore<R: RamBackend> {
    pub ram: R,
    pub p: KvParams,
    pub mpc: Mpc3,
    next_free: [RssWord; 3],
    inserts: u64,
    /// Per operation, in order.
    pub log: Vec<(&'static str, KvWork)>,
    cur: KvWork,
}

type Rec = Vec<RssWord>;

fn words(v: &RssVec) -> Rec {
    (0..v.len()).map(|i| v.word(i)).collect()
}

fn to_vec(r: &[RssWord]) -> RssVec {
    RssVec { a: r.iter().map(|w| w.a).collect(), b: r.iter().map(|w| w.b).collect() }
}

/// Thermometer `t` (length `n`) to one-hot over `n + 1` positions: `oh_j = t_{j-1} - t_j`, `t_{-1} = 1`, `t_n = 0`.
fn one_hot(me: usize, t: &[RssWord]) -> Vec<RssWord> {
    let n = t.len();
    (0..=n).map(|j| (if j == 0 { cst(me, 1) } else { t[j - 1] }) - (if j == n { cst(me, 0) } else { t[j] })).collect()
}

/// Push the products of inserting `x` at the secret position given by thermometer `t` (`t_j = [j < pos]`) and one-hot
/// `oh` into a sorted array `arr` (slots `0..n`); returns handles for the new `arr`, `n` entries. The last entry is
/// shifted out (the caller guarantees it is unused). `stride` words per slot.
fn insert_products(r: &mut Round, me: usize, t: &[RssWord], oh: &[RssWord], arr: &[Rec], x: &Rec) -> Vec<Vec<usize>> {
    let n = arr.len();
    (0..n)
        .map(|j| {
            let keep = t[j];
            let here = oh[j];
            (0..x.len())
                .map(|i| {
                    let mut terms = vec![(keep, arr[j][i]), (here, x[i])];
                    if j > 0 {
                        let shift = cst(me, 1) - keep - here;
                        terms.push((shift, arr[j - 1][i]));
                    }
                    r.ip(terms)
                })
                .collect()
        })
        .collect()
}

impl<R: RamBackend> KvStore<R> {
    /// An empty store on `ram` (which is overwritten).
    pub fn new(mut ram: R, p: KvParams, seed: u64) -> Self {
        assert!(p.fanout >= 3 && p.fanout % 2 == 0, "fanout must be even and at least 4 (C odd)");
        assert!(p.height >= 1 && p.key_bits >= 1 && p.key_bits <= 32 && p.w >= 1);
        assert_eq!(ram.w(), p.record(), "RAM record width must be {}", p.record());
        let n = 1usize << ram.n_bits();
        assert!(n > p.height + 1);
        let rw = p.record();
        let mut plain = vec![0u64; n * rw];
        for i in 0..=p.height {
            let r = &mut plain[i * rw..(i + 1) * rw];
            for j in 0..p.c() {
                r[p.key(j)] = p.sent();
            }
            if i < p.height {
                r[p.child(0)] = i as u64 + 1;
            }
        }
        ram.load(&plain);
        let mut mpc = Mpc3::new(seed);
        let nf = mpc.share(&[p.height as u64 + 1]);
        Self { ram, p, mpc, next_free: [nf[0][0], nf[1][0], nf[2][0]], inserts: 0, log: Vec::new(), cur: KvWork::default() }
    }

    fn read(&mut self, idx: [RssWord; 3]) -> Result<[Rec; 3], RamError> {
        self.cur.reads += 1;
        let r = self.ram.read_batch_shared([vec![idx[0]], vec![idx[1]], vec![idx[2]]])?;
        Ok(std::array::from_fn(|j| words(&r[j][0])))
    }

    fn write(&mut self, idx: [RssWord; 3], v: &[Rec; 3]) -> Result<(), RamError> {
        self.cur.writes += 1;
        self.ram.write_shared(idx, std::array::from_fn(|j| to_vec(&v[j])))
    }

    fn snapshot(&self) -> (MpcStats, u64, u64) {
        let mut s = MpcStats::default();
        let (mut rounds, mut bytes) = (0, 0);
        for p in &self.mpc.parties {
            let g = &p.gates.stats;
            s.reshare_rounds += g.reshare_rounds;
            s.reshare_words += g.reshare_words;
            s.gate_batches += g.gate_batches;
            s.gates += g.gates;
            s.eq_parts += g.eq_parts;
            s.dcf_parts += g.dcf_parts;
            s.dpf_evals += g.dpf_evals;
            s.dcf_evals += g.dcf_evals;
            s.dealt += g.dealt;
            s.deal_bytes += g.deal_bytes;
            s.open_rounds += g.open_rounds;
            s.open_words += g.open_words;
            rounds += p.ctx.stats.rounds;
            bytes += p.ctx.stats.sent_bytes;
        }
        (s, rounds, bytes)
    }

    fn finish(&mut self, name: &'static str, before: (MpcStats, u64, u64)) {
        let after = self.snapshot();
        let mut w = std::mem::take(&mut self.cur);
        w.mpc = after.0.minus(&before.0);
        w.rounds = after.1 - before.1;
        w.bytes = after.2 - before.2;
        self.log.push((name, w));
    }

    /// Child selection at an internal node: thermometer `t_j = [key_j <= k]`, one-hot over the children, child index.
    fn child_step(&mut self, cur: &[Rec; 3], k: [RssWord; 3]) -> Result<[(Rec, Rec, RssWord); 3], RamError> {
        let p = self.p;
        let inputs: [(Rec, RssWord); 3] = std::array::from_fn(|j| (cur[j].clone(), k[j]));
        let r = self.mpc.run3(inputs, |pt, ch, (cur, k)| -> Result<(Rec, Rec, RssWord), RamError> {
            let me = pt.ctx.me;
            let spec = Spec::lt(p.key_bits + 1);
            let items: Vec<(RssWord, &Spec)> = (0..p.c()).map(|j| (k - cur[p.key(j)], &spec)).collect();
            let lt = pt.gates.eval_now(&mut pt.ctx, ch, &items)?;
            let t: Rec = lt.iter().map(|o| cst(me, 1) - o[0]).collect();
            let oh = one_hot(me, &t);
            let mut r = Round::new();
            let h = r.ip((0..p.fanout).map(|j| (oh[j], cur[p.child(j)])));
            let o = r.run(&mut pt.ctx, ch, &mut pt.gates.stats)?;
            Ok((t, oh, o[h]))
        });
        let [a, b, c] = r;
        Ok([a?, b?, c?])
    }

    /// Oblivious lookup: `(found, value)` reconstructed (the shares are also returned).
    pub fn lookup(&mut self, key: u64) -> Result<(bool, Vec<u64>), KvError> {
        assert!(key >> self.p.key_bits == 0);
        let before = self.snapshot();
        let p = self.p;
        let ks = self.mpc.share(&[key]);
        let k = [ks[0][0], ks[1][0], ks[2][0]];
        let mut idx: [RssWord; 3] = std::array::from_fn(|j| cst(j, 0));
        for _ in 0..p.height {
            let cur = self.read(idx)?;
            let s = self.child_step(&cur, k)?;
            idx = std::array::from_fn(|j| s[j].2);
        }
        let leaf = self.read(idx)?;
        let inputs: [(Rec, RssWord); 3] = std::array::from_fn(|j| (leaf[j].clone(), k[j]));
        let r = self.mpc.run3(inputs, |pt, ch, (leaf, k)| -> Result<Rec, RamError> {
            let spec = Spec::eq(p.key_bits + 1);
            let items: Vec<(RssWord, &Spec)> = (0..p.c()).map(|j| (leaf[p.key(j)] - k, &spec)).collect();
            let eq: Vec<RssWord> = pt.gates.eval_now(&mut pt.ctx, ch, &items)?.into_iter().map(|o| o[0]).collect();
            let found = eq.iter().fold(cst(pt.ctx.me, 0), |a, x| a + *x);
            let mut r = Round::new();
            let hs: Vec<usize> = (0..p.w).map(|i| r.ip((0..p.c()).map(|j| (eq[j], leaf[p.val(j, i)])))).collect();
            let o = r.run(&mut pt.ctx, ch, &mut pt.gates.stats)?;
            let mut out = vec![found];
            out.extend(hs.iter().map(|&h| o[h]));
            Ok(out)
        });
        let [a, b, c] = r;
        let out = reveal(&[a?, b?, c?]);
        self.finish("lookup", before);
        assert!(out[0] <= 1, "found bit {}", out[0]);
        Ok((out[0] == 1, out[1..].to_vec()))
    }

    /// Oblivious insert (or replace) of `key -> val`.
    pub fn insert(&mut self, key: u64, val: &[u64]) -> Result<(), KvError> {
        let p = self.p;
        assert!(key >> p.key_bits == 0);
        assert_eq!(val.len(), p.w);
        let need = (p.height as u64 + 1) + p.height as u64 * (self.inserts + 1);
        if need > 1u64 << self.ram.n_bits() {
            return Err(KvError::Capacity);
        }
        let before = self.snapshot();
        let ks = self.mpc.share(&[key]);
        let vs = self.mpc.share(val);
        let k: [RssWord; 3] = [ks[0][0], ks[1][0], ks[2][0]];
        let mut cur_idx: [RssWord; 3] = std::array::from_fn(|j| cst(j, 0));
        let mut cur = self.read(cur_idx)?;
        // fail = [root full].
        let cb = p.count_bits();
        let inputs: [Rec; 3] = std::array::from_fn(|j| cur[j].clone());
        let r = self.mpc.run3(inputs, |pt, ch, cur| -> Result<u64, RamError> {
            let spec = Spec::eq(cb);
            let x = cur[0] - cst(pt.ctx.me, p.c() as u64);
            let o = pt.gates.eval_now(&mut pt.ctx, ch, &[(x, &spec)])?;
            Ok(open(&mut pt.ctx, ch, &mut pt.gates.stats, &[o[0][0]])?[0])
        });
        let [a, b, c] = r;
        let root_full = [a?, b?, c?];
        if root_full[0] != 0 {
            self.finish("insert", before);
            return Err(KvError::Full);
        }
        // Counted only once the insert proceeds (a refused insert allocates nothing).
        self.inserts += 1;
        let (c_, mid, lc) = (p.c(), p.c() / 2, p.c().div_ceil(2));
        for d in 0..p.height {
            let s = self.child_step(&cur, k)?;
            let ch_idx: [RssWord; 3] = std::array::from_fn(|j| s[j].2);
            let chn = self.read(ch_idx)?;
            let leaf_child = d + 1 == p.height;
            let nf = self.next_free;
            let inputs: [_; 3] = std::array::from_fn(|j| (cur[j].clone(), chn[j].clone(), k[j], s[j].0.clone(), s[j].1.clone(), nf[j], ch_idx[j]));
            let r = self.mpc.run3(inputs, |pt, ch, (cur, chn, k, t, oh, nf, ch_idx)| -> Result<(Rec, Rec, Rec, Rec, RssWord, RssWord), RamError> {
                let me = pt.ctx.me;
                let one = cst(me, 1);
                let sent = cst(me, p.sent());
                let zero = cst(me, 0);
                let sep = chn[p.key(if leaf_child { lc } else { mid })];
                let (eqs, lts) = (Spec::eq(cb), Spec::lt(p.key_bits + 1));
                let g = pt.gates.eval_now(&mut pt.ctx, ch, &[(chn[0] - cst(me, c_ as u64), &eqs), (k - sep, &lts)])?;
                let (full, below) = (g[0][0], g[1][0]);
                // Split halves at public positions (linear in the child).
                let rw = p.record();
                let mut left = vec![zero; rw];
                let mut right = vec![zero; rw];
                for j in 0..c_ {
                    left[p.key(j)] = sent;
                    right[p.key(j)] = sent;
                }
                if leaf_child {
                    left[0] = cst(me, lc as u64);
                    right[0] = cst(me, (c_ - lc) as u64);
                    for j in 0..lc {
                        left[p.key(j)] = chn[p.key(j)];
                        for i in 0..p.w {
                            left[p.val(j, i)] = chn[p.val(j, i)];
                        }
                    }
                    for j in 0..c_ - lc {
                        right[p.key(j)] = chn[p.key(lc + j)];
                        for i in 0..p.w {
                            right[p.val(j, i)] = chn[p.val(lc + j, i)];
                        }
                    }
                } else {
                    left[0] = cst(me, mid as u64);
                    right[0] = cst(me, (c_ - mid - 1) as u64);
                    for j in 0..mid {
                        left[p.key(j)] = chn[p.key(j)];
                    }
                    for j in 0..=mid {
                        left[p.child(j)] = chn[p.child(j)];
                    }
                    for j in 0..c_ - mid - 1 {
                        right[p.key(j)] = chn[p.key(mid + 1 + j)];
                    }
                    for j in 0..p.fanout - mid - 1 {
                        right[p.child(j)] = chn[p.child(mid + 1 + j)];
                    }
                }
                // Round 1: parent with separator at position c and new child at c + 1; left' = select; go_right.
                let mut r = Round::new();
                let keys: Vec<Rec> = (0..c_).map(|j| vec![cur[p.key(j)]]).collect();
                let kh = insert_products(&mut r, me, &t, &oh[..c_], &keys, &vec![sep]);
                let tc: Rec = (0..p.fanout).map(|j| if j == 0 { one } else { t[j - 1] }).collect();
                let oc: Rec = (0..p.fanout).map(|j| if j == 0 { zero } else { oh[j - 1] }).collect();
                let chs: Vec<Rec> = (0..p.fanout).map(|j| vec![cur[p.child(j)]]).collect();
                let chh = insert_products(&mut r, me, &tc, &oc, &chs, &vec![nf]);
                let lh: Vec<usize> = (0..rw).map(|i| r.mul(full, left[i] - chn[i])).collect();
                let gh = r.mul(full, one - below);
                let o = r.run(&mut pt.ctx, ch, &mut pt.gates.stats)?;
                let mut ins = cur.clone();
                ins[0] = cur[0] + one;
                for j in 0..c_ {
                    ins[p.key(j)] = o[kh[j][0]];
                }
                for j in 0..p.fanout {
                    ins[p.child(j)] = o[chh[j][0]];
                }
                let left2: Rec = (0..rw).map(|i| chn[i] + o[lh[i]]).collect();
                let go_right = o[gh];
                // Round 2: parent' = select(full, ins, cur); next node and index by go_right.
                let mut r = Round::new();
                let ph: Vec<usize> = (0..rw).map(|i| r.mul(full, ins[i] - cur[i])).collect();
                let nh: Vec<usize> = (0..rw).map(|i| r.mul(go_right, right[i] - left2[i])).collect();
                let ih = r.mul(go_right, nf - ch_idx);
                let o = r.run(&mut pt.ctx, ch, &mut pt.gates.stats)?;
                let parent: Rec = (0..rw).map(|i| cur[i] + o[ph[i]]).collect();
                let next: Rec = (0..rw).map(|i| left2[i] + o[nh[i]]).collect();
                Ok((parent, left2, right, next, ch_idx + o[ih], nf + full))
            });
            let [a, b, c] = r;
            let res = [a?, b?, c?];
            let parent: [Rec; 3] = std::array::from_fn(|j| res[j].0.clone());
            let left: [Rec; 3] = std::array::from_fn(|j| res[j].1.clone());
            let right: [Rec; 3] = std::array::from_fn(|j| res[j].2.clone());
            self.write(cur_idx, &parent)?;
            self.write(ch_idx, &left)?;
            self.write(nf, &right)?;
            self.next_free = std::array::from_fn(|j| res[j].5);
            cur = std::array::from_fn(|j| res[j].3.clone());
            cur_idx = std::array::from_fn(|j| res[j].4);
        }
        // Leaf: replace an existing key's value, or insert in order.
        let inputs: [_; 3] = std::array::from_fn(|j| (cur[j].clone(), k[j], vs[j].clone()));
        let r = self.mpc.run3(inputs, |pt, ch, (leaf, k, v)| -> Result<Rec, RamError> {
            let me = pt.ctx.me;
            let one = cst(me, 1);
            let (eqs, lts) = (Spec::eq(p.key_bits + 1), Spec::lt(p.key_bits + 1));
            let mut items: Vec<(RssWord, &Spec)> = (0..c_).map(|j| (leaf[p.key(j)] - k, &eqs)).collect();
            items.extend((0..c_).map(|j| (leaf[p.key(j)] - k, &lts)));
            let g = pt.gates.eval_now(&mut pt.ctx, ch, &items)?;
            let eq: Rec = g[..c_].iter().map(|o| o[0]).collect();
            let lt: Rec = g[c_..].iter().map(|o| o[0]).collect();
            let exists = eq.iter().fold(cst(me, 0), |a, x| a + *x);
            let oh = one_hot(me, &lt);
            let mut r = Round::new();
            // Replace: value_j += eq_j (v - value_j).
            let uh: Vec<Vec<usize>> = (0..c_).map(|j| (0..p.w).map(|i| r.mul(eq[j], v[i] - leaf[p.val(j, i)])).collect()).collect();
            // Insert: keys and values together, slot = (key, value words).
            let slots: Vec<Rec> = (0..c_).map(|j| std::iter::once(leaf[p.key(j)]).chain((0..p.w).map(|i| leaf[p.val(j, i)])).collect()).collect();
            let x: Rec = std::iter::once(k).chain(v.iter().copied()).collect();
            let ih = insert_products(&mut r, me, &lt, &oh[..c_], &slots, &x);
            let o = r.run(&mut pt.ctx, ch, &mut pt.gates.stats)?;
            let mut upd = leaf.clone();
            let mut ins = leaf.clone();
            ins[0] = leaf[0] + one;
            for j in 0..c_ {
                ins[p.key(j)] = o[ih[j][0]];
                for i in 0..p.w {
                    upd[p.val(j, i)] = leaf[p.val(j, i)] + o[uh[j][i]];
                    ins[p.val(j, i)] = o[ih[j][1 + i]];
                }
            }
            let mut r = Round::new();
            let sh: Vec<usize> = (0..leaf.len()).map(|i| r.mul(exists, upd[i] - ins[i])).collect();
            let o = r.run(&mut pt.ctx, ch, &mut pt.gates.stats)?;
            Ok((0..leaf.len()).map(|i| ins[i] + o[sh[i]]).collect())
        });
        let [a, b, c] = r;
        let leaf: [Rec; 3] = [a?, b?, c?];
        self.write(cur_idx, &leaf)?;
        self.finish("insert", before);
        Ok(())
    }
}
