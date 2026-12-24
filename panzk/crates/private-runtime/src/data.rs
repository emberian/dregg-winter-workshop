// SPDX-License-Identifier: AGPL-3.0-or-later
//! An account's data by pages, of which a transaction opens some.
//!
//! The ledger has of an account the digest of its owner and of a binary tree over pages of 256 bytes, as many levels as its length needs.
//! Past its length the data is zero. A transaction that touches a page shows it and the digests beside its path; a page it does not show
//! it cannot read, and leaves as it was.

use alloc::rc::Rc;
use alloc::vec::Vec;
use dsig_solana_wire::ledger_run::EMPTY_DATA;

use crate::{Dg, Host, Refused, Res, SYSTEM, T_ACCOUNT, ZERO, sure};

/// Words of a page.
pub const PAGE: usize = 32;
pub type Page = [u64; PAGE];
const BYTES: u64 = 8 * PAGE as u64;
/// The most data an account may have, and what one instruction may add.
pub const MAX_LEN: u64 = 10 << 20;
pub const MAX_INCREASE: u64 = 10_240;
/// Levels of the tree over the most data.
pub const MAX_DEPTH: usize = 16;

pub fn pages_of(len: u64) -> u32 {
    len.div_ceil(BYTES) as u32
}

/// Levels of the tree over data of this length.
pub fn depth_of(len: u64) -> u32 {
    pages_of(len).max(1).next_power_of_two().trailing_zeros()
}

/// The pages at hand of some data.
#[derive(Clone, Debug)]
pub struct Data {
    len: u64,
    /// By number.
    shown: Vec<(u32, Rc<Page>)>,
    /// From this page on what is not shown is zero.
    zero_from: u32,
    /// Some of what was there was cut off.
    cut: bool,
}

/// A digest beside a path: its level, its place there, and itself.
pub type Beside = Vec<(u32, u32, Dg)>;

impl Data {
    pub const fn empty() -> Self {
        Data { len: 0, shown: Vec::new(), zero_from: 0, cut: false }
    }

    /// Data of `len` bytes of which these pages are shown, in order.
    pub fn new(len: u64, shown: Vec<(u32, Rc<Page>)>) -> Res<Self> {
        let n = pages_of(len);
        sure(len <= MAX_LEN && shown.windows(2).all(|w| w[0].0 < w[1].0) && shown.last().is_none_or(|p| p.0 < n), Refused::Shape)?;
        let d = Data { len, shown, zero_from: n, cut: false };
        // Zero past the length.
        if let Some((_, p)) = d.shown.last().filter(|p| p.0 + 1 == n) {
            sure(*p.as_ref() == cut_page(p, len), Refused::Shape)?;
        }
        Ok(d)
    }

    /// All of `len` bytes, given as words.
    pub fn whole(len: u64, words: &[u64]) -> Self {
        let page = |c: &[u64]| {
            let mut p = [0; PAGE];
            p[..c.len()].copy_from_slice(c);
            Rc::new(p)
        };
        let shown = words.chunks(PAGE).enumerate().map(|(i, c)| (i as u32, page(c))).collect();
        Data { len, shown, zero_from: pages_of(len), cut: false }
    }

    pub fn len(&self) -> u64 {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Where page `i` is among the shown; pages are asked for in order more often than not.
    fn find(&self, i: u32, near: usize) -> Result<usize, usize> {
        match self.shown.get(near) {
            Some(p) if p.0 == i => Ok(near),
            _ => self.shown.binary_search_by_key(&i, |p| p.0),
        }
    }

    /// Word `w`, `near` being where the last page asked for was.
    pub fn word(&self, w: usize, near: &mut usize) -> Res<u64> {
        let i = (w / PAGE) as u32;
        match self.find(i, *near) {
            Ok(k) => {
                *near = k;
                Ok(self.shown[k].1[w % PAGE])
            }
            Err(_) => sure(i >= self.zero_from, Refused::NotShown).map(|()| 0),
        }
    }

    pub fn set(&mut self, w: usize, v: u64, near: &mut usize) -> Res {
        let i = (w / PAGE) as u32;
        let k = match self.find(i, *near) {
            Ok(k) => k,
            Err(k) => {
                sure(i >= self.zero_from, Refused::NotShown)?;
                self.shown.insert(k, (i, Rc::new([0; PAGE])));
                k
            }
        };
        *near = k;
        Rc::make_mut(&mut self.shown[k].1)[w % PAGE] = v;
        Ok(())
    }

    /// Cut the data, or give it zeros.
    pub fn resize(&mut self, len: u64) -> Res {
        if len < self.len {
            let n = pages_of(len);
            self.shown.retain(|p| p.0 < n);
            if len % BYTES != 0 {
                match self.find(n - 1, self.shown.len().wrapping_sub(1)) {
                    Ok(k) => {
                        let p = cut_page(&self.shown[k].1, len);
                        self.shown[k].1 = Rc::new(p);
                    }
                    Err(_) => sure(n > self.zero_from, Refused::NotShown)?,
                }
            }
            self.zero_from = self.zero_from.min(n);
            self.cut = true;
        }
        self.len = len;
        Ok(())
    }

    /// Whether it is the same data as `other`, which began as the same.
    pub fn is(&self, other: &Data) -> Res<bool> {
        if self.len != other.len {
            return Ok(false);
        }
        let (mut a, mut b) = (self.shown.iter().peekable(), other.shown.iter().peekable());
        let zero = [0; PAGE];
        loop {
            let (x, y) = (a.peek(), b.peek());
            let (i, j) = (x.map_or(u32::MAX, |p| p.0), y.map_or(u32::MAX, |p| p.0));
            if (i, j) == (u32::MAX, u32::MAX) {
                // Pages that are zero in one and not shown in the other.
                let (few, many) = if self.zero_from < other.zero_from { (self, other) } else { (other, self) };
                let to = many.zero_from.min(pages_of(self.len));
                let there = many.shown.iter().filter(|p| (few.zero_from..to).contains(&p.0)).count() as u32;
                return sure(there >= to.saturating_sub(few.zero_from), Refused::NotShown).map(|()| true);
            }
            let same = if i == j {
                let (x, y) = (&x.expect("a page").1, &y.expect("a page").1);
                Rc::ptr_eq(x, y) || x == y
            } else {
                let (p, z) = if i < j { (x, other.zero_from) } else { (y, self.zero_from) };
                sure(i.min(j) >= z, Refused::NotShown)?;
                *p.expect("a page").1 == zero
            };
            if !same {
                return Ok(false);
            }
            if i <= j {
                a.next();
            }
            if j <= i {
                b.next();
            }
        }
    }

    /// Whether the first `n` bytes are `words`, the last of which is padded by zeros, and there are no others.
    pub fn equals(&self, n: u64, words: &[u64]) -> Res<bool> {
        if n != self.len {
            return Ok(false);
        }
        let mut near = 0;
        for (i, c) in words.chunks(PAGE).enumerate() {
            let same = match self.find(i as u32, near) {
                Ok(k) => {
                    near = k + 1;
                    self.shown[k].1[..c.len()] == *c
                }
                Err(_) => {
                    sure(i as u32 >= self.zero_from, Refused::NotShown)?;
                    c.iter().all(|w| *w == 0)
                }
            };
            if !same {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub fn is_zero(&self) -> Res<bool> {
        for (_, p) in &self.shown {
            if p.iter().any(|w| *w != 0) {
                return Ok(false);
            }
        }
        // Of pages that are not shown nothing is known.
        sure(self.shown.len() as u32 >= self.zero_from.min(pages_of(self.len)), Refused::NotShown)?;
        Ok(true)
    }

    /// The digest of node `i` of `level`. `beside` answers for the nodes under which no page is shown.
    fn node(&self, h: &impl Host, level: u32, i: u32, beside: &mut dyn FnMut(u32, u32) -> Res<Dg>) -> Res<Dg> {
        let (lo, hi) = (i << level, (i + 1) << level);
        let from = self.shown.partition_point(|p| p.0 < lo);
        if self.shown.get(from).is_none_or(|p| p.0 >= hi) {
            if lo >= self.zero_from {
                return Ok(ZEROS[level as usize]);
            }
            // A digest from before a cut has what was cut off, and of a tree that has grown there is none: then those below may do.
            let whole = if self.cut && hi > self.zero_from { Err(Refused::NotShown) } else { beside(level, i) };
            if level == 0 || whole != Err(Refused::NotShown) {
                return whole;
            }
        } else if level == 0 {
            return Ok(h.chain(&ZERO, self.shown[from].1.as_chunks::<4>().0));
        }
        let l = self.node(h, level - 1, 2 * i, beside)?;
        let r = self.node(h, level - 1, 2 * i + 1, beside)?;
        Ok(h.join(&l, &r))
    }

    /// The digest of node `i` of `level`, of data that is all shown.
    pub fn digest(&self, h: &impl Host, level: u32, i: u32) -> Res<Dg> {
        self.node(h, level, i, &mut |_, _| Err(Refused::NotShown))
    }

    /// The root of the tree, by the digests that `next` gives beside its paths, which are kept for [`Self::root_after`].
    pub fn root(&self, h: &impl Host, next: &mut dyn FnMut(u32, u32) -> Res<Dg>) -> Res<(Dg, Beside)> {
        let mut kept = Beside::new();
        let root = self.node(h, depth_of(self.len), 0, &mut |level, i| {
            let d = next(level, i)?;
            kept.push((level, i, d));
            Ok(d)
        })?;
        Ok((root, kept))
    }

    /// The root after changes, by the digests beside the paths that were there before.
    pub fn root_after(&self, h: &impl Host, kept: &Beside) -> Res<Dg> {
        self.node(h, depth_of(self.len), 0, &mut |level, i| {
            kept.iter().find(|k| (k.0, k.1) == (level, i)).map(|k| k.2).ok_or(Refused::NotShown)
        })
    }
}

fn cut_page(p: &Page, len: u64) -> Page {
    let mut p = *p;
    let n = len % BYTES;
    if n != 0 {
        let w = (n / 8) as usize;
        p[w] &= (1 << (8 * (n % 8))) - 1;
        p[w + 1..].fill(0);
    }
    p
}

/// What the ledger has of an account's owner and data. An address where nothing is but lamports has the ledger's own digest of that.
pub fn commitment(h: &impl Host, owner: &Dg, data: &Data, root: impl FnOnce() -> Res<Dg>) -> Res<Dg> {
    if *owner == SYSTEM && data.is_empty() {
        return Ok(EMPTY_DATA);
    }
    Ok(h.chain(&[T_ACCOUNT, data.len(), 0, 0], &[*owner, root()?]))
}

/// The digests of trees over zeros, by their levels.
pub const ZEROS: [Dg; MAX_DEPTH + 1] = [
    [0xc03364b141ad41e5, 0x129a6856067fea92, 0x773854aef1556d4e, 0x032cac4b4a9bf6b9],
    [0x63faca44c9238004, 0xc32ee3daf996b3f9, 0x52b9977be52bbde7, 0xc596203c2fcabafb],
    [0xb7269c4b078e56c9, 0xd50cac5a1039d5a8, 0x52e672c8088d8edd, 0x797fb5e49ce022b4],
    [0xdd3e37c6d5b1a525, 0x929d4369d8fb29b2, 0x0da4e3f81e7c6c2e, 0x8eac0993488333f4],
    [0x44e7b016e29baeab, 0x7b833d800578a09f, 0x0fdbc7ac90684685, 0x8e7bf348ef76a8ca],
    [0xee2854b32f466c86, 0xb2bbaf947f959dcf, 0x733b591d67045534, 0x1c15c313b9ef1257],
    [0x1e059b66b4c301c4, 0x7d93d183ac09b452, 0x78cb8d13352d56ac, 0xc5631261a2e497b2],
    [0x1a63d21143f4063e, 0xef370d30e5df3f4f, 0x58d0442c822ecc9b, 0x45566e5d3a65c399],
    [0xf743398c89841aad, 0xea749c2968e42a4d, 0xc05d5e1b457b4635, 0x33d1fe7bc9ce914e],
    [0x2e51d13b736601ac, 0xa93b3c7d98467da3, 0xeb9a4fd13cc02860, 0x655b2dc6637e06a6],
    [0x477f62163532b6df, 0x685bb274476e3e58, 0x3078d9d894d5f823, 0x6f8b96f32f0ce043],
    [0x01d89f0e2ae7fd62, 0x3a44cbfb77078a0b, 0x3480d748fd6f81e3, 0x00f973c181cd2929],
    [0x776b7236302f09f1, 0x5b2b8d45f1e5033d, 0x413ad1f970022901, 0x6ed2df8ee77c074b],
    [0xe8e11517603e311f, 0x06605d5748d96308, 0x0aa4f921b571a626, 0x95dafc65eacc3ca6],
    [0xf3535296a5e2642e, 0x79f17d547d7bbe6f, 0xb8c512b67228f92f, 0x5f4919b3acfc127b],
    [0x27ee1af9d755b733, 0xa3a2a61aaaad2252, 0x8abcc8799fd0a7b3, 0xf39b1eefae9ed628],
    [0x4f3b076817c3172f, 0xd8c98be7a42280a0, 0xcfeb8d33b5d58ce1, 0x9e2add1e40194b3a],
];
