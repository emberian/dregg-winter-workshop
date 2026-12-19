//! Read-only lookups into a committed, write-once arena ([`SelfShoutCo`]).
//!
//! Write-once data (an append-only log, closure cells, SSA frames: anything whose entry at `addr`
//! is written once, at birth index `addr`, and never changed) needs no Twist: the arena is itself
//! a committed segment, and every read is a Shout read against it. There are no increment or
//! timestamp columns. [`SelfShoutCo`] implements both transparent (`CoProver` / `CoVerifier`) and
//! hiding ([`crate::hidden::Coprocessor`]) modes through one shared implementation.

use dsig_binfield::poly::{WordBitMap, eq_eval, eq_table, fold};
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript};
use dsig_field::Field;
use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{bind, pair_products, prove_product_with};

use crate::hidden::{self, Algebra, Coprocessor, HiddenShape, Plain, PublicHeader, Tx};
use crate::layout::{Layout, SegId};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};

const LABEL: &[u8] = b"dsig-spine/self-shout";
const LABEL_READ: &[u8] = b"dsig-spine/self-shout/read";
const LABEL_K: &[u8] = b"dsig-spine/self-shout/k";
const LABEL_K_FINALS: &[u8] = b"dsig-spine/self-shout/k-finals";
const LABEL_PROD: &[u8] = b"dsig-spine/self-shout/prod";
const LABEL_PROD_FINALS: &[u8] = b"dsig-spine/self-shout/prod-finals";
const LABEL_OH: &[u8] = b"dsig-spine/self-shout/one-hot";
const LABEL_OH_FINALS: &[u8] = b"dsig-spine/self-shout/one-hot-finals";
const LABEL_LIN: &[u8] = b"dsig-spine/self-shout/linear";
const LABEL_VALUE: &[u8] = b"dsig-spine/self-shout/value";

/// Digit decomposition base for 1-hot address indicators.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShoutDigitBase {
    /// Base `B = 4` (`d = log_k / 2` digits of 4 bits each) with explicit char-2 `(e_1 = 1, e_2 = 0)` guard.
    Base4,
    /// Base `B = 2` (`d = log_k` digits of 1 committed bit each; 1-hotness is free).
    Base2,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SelfShoutError {
    /// Bad parameters, or a segment of the wrong size.
    Segment,
    ProofShape,
    /// Blinding span or coordinate degeneracy check failed (ZK mode).
    Blinding,
    /// The read sumcheck does not end at `t e` (or masked equivalent).
    KFinal,
    /// The product sumcheck does not end at `eq(tau_i, r_i) prod_m R_m(r_i)`.
    ProdFinal,
    /// The `Base4` 1-hot zero-check does not end at its polynomial of the six values.
    OneHotFinal,
    /// The linear sumcheck does not end at `W~(rho) q~(rho)`.
    LinearFinal,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SelfShoutProof {
    /// `val~(tau_j, tau_i)`.
    pub read: BinExt,
    pub k_rounds: Vec<Vec<BinExt>>,
    /// `T~(tau_j, r_k)` (the arena claim) and `E~(r_k)`.
    pub t_val: BinExt,
    pub e_val: BinExt,
    pub prod_rounds: Vec<Vec<BinExt>>,
    /// `R_m(r_i)`, `m < d`.
    pub prod_finals: Vec<BinExt>,
    /// `Base4` only: the 1-hot zero-check and `r0~, r1~, r2~, r3~, a0~, a1~` at its point.
    pub one_hot: Option<(Vec<Vec<BinExt>>, [BinExt; 6])>,
    pub lin_rounds: Vec<Vec<BinExt>>,
    /// `q~(rho)` on the query segment.
    pub value: BinExt,
}

impl SelfShoutProof {
    /// Field-element payload size in bytes.
    pub fn byte_len(&self) -> usize {
        let k: usize = self.k_rounds.iter().map(Vec::len).sum();
        let prod: usize = self.prod_rounds.iter().map(Vec::len).sum();
        let oh: usize = self
            .one_hot
            .as_ref()
            .map_or(0, |(rs, _)| rs.iter().map(Vec::len).sum::<usize>() + 6);
        let lin: usize = self.lin_rounds.iter().map(Vec::len).sum();
        BIN_EXT_BYTES * (1 + k + 2 + prod + self.prod_finals.len() + oh + lin + 1)
    }

    /// `read k_rounds t_val e_val prod_rounds u32(d) prod_finals u8(one_hot?) [oh_rounds
    /// oh_finals] lin_rounds value`, in the encoding of [`dsig_binfield::wire`].
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.ext(self.read);
        w.rounds(&self.k_rounds);
        w.exts(&[self.t_val, self.e_val]);
        w.rounds(&self.prod_rounds);
        w.count(self.prod_finals.len());
        w.exts(&self.prod_finals);
        match &self.one_hot {
            None => w.flag(0),
            Some((rounds, finals)) => {
                w.flag(1);
                w.rounds(rounds);
                w.exts(finals);
            }
        }
        w.rounds(&self.lin_rounds);
        w.ext(self.value);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let read = r.ext()?;
        let k_rounds = r.rounds()?;
        let (t_val, e_val) = (r.ext()?, r.ext()?);
        let prod_rounds = r.rounds()?;
        let d = r.count()?;
        let prod_finals = r.exts(d)?;
        let one_hot = match r.flag()? {
            0 => None,
            1 => {
                let rounds = r.rounds()?;
                let finals: [BinExt; 6] = r.exts(6)?.try_into().ok()?;
                Some((rounds, finals))
            }
            _ => return None,
        };
        let lin_rounds = r.rounds()?;
        let value = r.ext()?;
        r.finish()?;
        Some(Self { read, k_rounds, t_val, e_val, prod_rounds, prod_finals, one_hot, lin_rounds, value })
    }
}

/// Reads `val_i = T[addr_i]` of a committed arena (`tuple_words >= 1` words per entry, transparent
/// or hiding via [`Coprocessor`]); see the module documentation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SelfShoutCo {
    pub arena_seg: SegId,
    pub query_seg: SegId,
    pub log_k: usize,
    pub log_n: usize,
    pub val_bit_vars: usize,
    pub tuple_words: usize,
    pub base: ShoutDigitBase,
}

#[inline]
fn bit(words: &[u64], idx: usize) -> bool {
    (words[idx >> 6] >> (idx & 63)) & 1 == 1
}

#[inline]
fn set_bit(words: &mut [u64], idx: usize, v: bool) {
    words[idx >> 6] = (words[idx >> 6] & !(1 << (idx & 63))) | ((v as u64) << (idx & 63));
}

/// `(r0 + r1 + r2 + r3 + 1) + beta e_2(r) + beta^2 (a0 + r1 + r3) + beta^3 (a1 + r2 + r3)`.
fn one_hot_poly(v: &[BinExt], beta: BinExt) -> BinExt {
    let [r0, r1, r2, r3, a0, a1] = [v[0], v[1], v[2], v[3], v[4], v[5]];
    let e1 = r0 ^ r1 ^ r2 ^ r3 ^ BinExt::ONE;
    let e2 = (r0 * (r1 ^ r2 ^ r3)) ^ (r1 * (r2 ^ r3)) ^ (r2 * r3);
    e1 ^ (beta * (e2 ^ (beta * ((a0 ^ r1 ^ r3) ^ (beta * (a1 ^ r2 ^ r3))))))
}

/// [`one_hot_poly`] in the verifier algebra `a` (`3` products of hidden values).
fn one_hot_poly_in<A: Algebra>(a: &mut A, v: &[A::V], beta: BinExt) -> A::V {
    let (r0, r1, r2, r3, a0, a1) = (&v[0], &v[1], &v[2], &v[3], &v[4], &v[5]);
    let e1 = r0.clone() + r1.clone() + r2.clone() + r3.clone() + A::V::from(BinExt::ONE);
    let p0 = a.mul(r0.clone(), r1.clone() + r2.clone() + r3.clone());
    let p1 = a.mul(r1.clone(), r2.clone() + r3.clone());
    let p2 = a.mul(r2.clone(), r3.clone());
    let e2 = p0 + p1 + p2;
    let link0 = a0.clone() + r1.clone() + r3.clone();
    let link1 = a1.clone() + r2.clone() + r3.clone();
    e1 + (e2 + (link0 + link1 * beta) * beta) * beta
}

impl SelfShoutCo {
    /// Digits of the address: `log_k / 2` base-4 digits, or `log_k` base-2 digits.
    pub fn digits(log_k: usize, base: ShoutDigitBase) -> usize {
        match base {
            ShoutDigitBase::Base4 => log_k / 2,
            ShoutDigitBase::Base2 => log_k,
        }
    }

    /// Multilinear tuple-index coordinate count `ceil(log2 tuple_words)` (`0` when `tuple_words == 1`).
    pub fn tuple_word_vars(tuple_words: usize) -> usize {
        assert!(tuple_words >= 1, "tuple_words must be >= 1");
        tuple_words.next_power_of_two().trailing_zeros() as usize
    }

    /// Column variables of one query row for a `tuple_words`-wide tuple lookup.
    pub fn tuple_col_vars(log_k: usize, val_bit_vars: usize, tuple_words: usize, base: ShoutDigitBase) -> usize {
        assert!(tuple_words >= 1, "tuple_words must be >= 1");
        let d = Self::digits(log_k, base);
        let cols = tuple_words * (1usize << val_bit_vars)
            + match base {
                ShoutDigitBase::Base4 => 6 * d,
                ShoutDigitBase::Base2 => d,
            };
        cols.next_power_of_two().trailing_zeros() as usize
    }

    /// Variables of `arena_seg` for a `tuple_words`-wide table (no blinding half).
    pub fn tuple_arena_vars(log_k: usize, val_bit_vars: usize, tuple_words: usize) -> usize {
        (log_k + Self::tuple_word_vars(tuple_words) + val_bit_vars).max(6)
    }

    /// Variables of `query_seg` for a `tuple_words`-wide table (no blinding half).
    pub fn tuple_query_vars(
        log_k: usize,
        log_n: usize,
        val_bit_vars: usize,
        tuple_words: usize,
        base: ShoutDigitBase,
    ) -> usize {
        (Self::tuple_col_vars(log_k, val_bit_vars, tuple_words, base) + log_n).max(6)
    }

    /// Column variables of one query row (`tuple_words == 1`).
    pub fn col_vars(log_k: usize, val_bit_vars: usize, base: ShoutDigitBase) -> usize {
        Self::tuple_col_vars(log_k, val_bit_vars, 1, base)
    }

    /// Variables of `arena_seg` (`tuple_words == 1`).
    pub fn arena_vars(log_k: usize, val_bit_vars: usize) -> usize {
        Self::tuple_arena_vars(log_k, val_bit_vars, 1)
    }

    /// Variables of `query_seg` (`tuple_words == 1`).
    pub fn query_vars(log_k: usize, log_n: usize, val_bit_vars: usize, base: ShoutDigitBase) -> usize {
        Self::tuple_query_vars(log_k, log_n, val_bit_vars, 1, base)
    }

    /// The single-word (`tuple_words == 1`) coprocessor on segments `arena` and `queries`, which
    /// must have [`Self::arena_vars`] and [`Self::query_vars`] variables.
    pub fn new(
        layout: &Layout,
        arena: &str,
        queries: &str,
        log_k: usize,
        log_n: usize,
        val_bit_vars: usize,
        base: ShoutDigitBase,
    ) -> Result<Self, SelfShoutError> {
        Self::new_tuple(layout, arena, queries, log_k, log_n, val_bit_vars, 1, base)
    }

    /// The shared-address `tuple_words`-wide coprocessor on segments `arena` and `queries`, which
    /// must have [`Self::tuple_arena_vars`] and [`Self::tuple_query_vars`] variables.
    #[allow(clippy::too_many_arguments)]
    pub fn new_tuple(
        layout: &Layout,
        arena: &str,
        queries: &str,
        log_k: usize,
        log_n: usize,
        val_bit_vars: usize,
        tuple_words: usize,
        base: ShoutDigitBase,
    ) -> Result<Self, SelfShoutError> {
        let arena_seg = layout.id(arena).ok_or(SelfShoutError::Segment)?;
        let query_seg = layout.id(queries).ok_or(SelfShoutError::Segment)?;
        let co = Self { arena_seg, query_seg, log_k, log_n, val_bit_vars, tuple_words, base };
        co.check(layout)?;
        Ok(co)
    }

    fn check(&self, layout: &Layout) -> Result<(), SelfShoutError> {
        let base_ok = match self.base {
            ShoutDigitBase::Base4 => self.log_k >= 2 && self.log_k.is_multiple_of(2),
            ShoutDigitBase::Base2 => self.log_k >= 1,
        };
        let ok = base_ok
            && self.tuple_words >= 1
            && self.tuple_words <= (1usize << 20)
            && self.log_n >= 1
            && self.val_bit_vars <= 6
            && self.log_k <= 32
            && self.arena_seg != self.query_seg
            && layout.segments().len() > self.arena_seg.0.max(self.query_seg.0)
            && layout.segment(self.arena_seg).vars == Self::tuple_arena_vars(self.log_k, self.val_bit_vars, self.tuple_words)
            && layout.segment(self.query_seg).vars
                == Self::tuple_query_vars(self.log_k, self.log_n, self.val_bit_vars, self.tuple_words, self.base);
        if ok { Ok(()) } else { Err(SelfShoutError::Segment) }
    }

    fn d(&self) -> usize {
        Self::digits(self.log_k, self.base)
    }

    fn wv(&self) -> usize {
        Self::tuple_word_vars(self.tuple_words)
    }

    fn cv(&self) -> usize {
        Self::tuple_col_vars(self.log_k, self.val_bit_vars, self.tuple_words, self.base)
    }

    fn qv(&self) -> usize {
        Self::tuple_query_vars(self.log_k, self.log_n, self.val_bit_vars, self.tuple_words, self.base)
    }

    fn vals(&self) -> usize {
        1 << self.val_bit_vars
    }

    fn val_cols(&self) -> usize {
        self.tuple_words << self.val_bit_vars
    }

    fn digit_vars(&self) -> usize {
        self.d().next_power_of_two().trailing_zeros().max(1) as usize
    }

    /// Column of indicator `u` of digit `m` (`Base2`: the address bit, `u = 0`).
    fn ind_col(&self, m: usize, u: usize) -> usize {
        match self.base {
            ShoutDigitBase::Base4 => self.val_cols() + 4 * m + u,
            ShoutDigitBase::Base2 => self.val_cols() + m,
        }
    }

    fn addr_col(&self, b: usize) -> usize {
        match self.base {
            ShoutDigitBase::Base4 => self.val_cols() + 4 * self.d() + b,
            ShoutDigitBase::Base2 => self.val_cols() + b,
        }
    }

    /// Table position of bit `j` of tuple component `w` of arena entry `k`.
    pub fn tuple_arena_bit_position(&self, layout: &Layout, k: usize, w: usize, j: usize) -> usize {
        assert!(k < 1 << self.log_k && w < self.tuple_words && j < self.vals());
        layout.position(self.arena_seg, (((k << self.wv()) | w) << self.val_bit_vars) | j)
    }

    /// Table position of bit `j` of tuple component `w` of query `i`.
    pub fn tuple_val_bit_position(&self, layout: &Layout, i: usize, w: usize, j: usize) -> usize {
        assert!(i < 1 << self.log_n && w < self.tuple_words && j < self.vals());
        layout.position(self.query_seg, (i << self.cv()) | (w << self.val_bit_vars) | j)
    }

    /// Table position of bit `j` of arena entry `k` (`tuple_words == 1`).
    pub fn arena_bit_position(&self, layout: &Layout, k: usize, j: usize) -> usize {
        self.tuple_arena_bit_position(layout, k, 0, j)
    }

    /// Table position of bit `j` of `val_i` (`tuple_words == 1`).
    pub fn val_bit_position(&self, layout: &Layout, i: usize, j: usize) -> usize {
        self.tuple_val_bit_position(layout, i, 0, j)
    }

    /// Table position of bit `b` of `addr_i`.
    pub fn addr_bit_position(&self, layout: &Layout, i: usize, b: usize) -> usize {
        assert!(i < 1 << self.log_n && b < self.log_k);
        layout.position(self.query_seg, (i << self.cv()) | self.addr_col(b))
    }

    /// Table position of indicator `u` of digit `m` of query `i` (`Base4`).
    pub fn indicator_bit_position(&self, layout: &Layout, i: usize, m: usize, u: usize) -> usize {
        assert!(i < 1 << self.log_n && m < self.d() && u < 4 && self.base == ShoutDigitBase::Base4);
        layout.position(self.query_seg, (i << self.cv()) | self.ind_col(m, u))
    }

    /// Write single-word arena `entries` (`2^log_k` of them, low `2^val_bit_vars` bits each) into
    /// the table `words`.
    pub fn fill_arena(&self, layout: &Layout, entries: &[u64], words: &mut [u64]) {
        assert_eq!(self.tuple_words, 1, "use fill_tuple_arena when tuple_words > 1");
        self.fill_tuple_arena(layout, entries, words);
    }

    /// Write row-major tuple arena `entries` (`2^log_k * tuple_words` words, entry `(k, w)` at
    /// `entries[k * tuple_words + w]`) into `self.arena_seg`.
    pub fn fill_tuple_arena(&self, layout: &Layout, entries: &[u64], words: &mut [u64]) {
        let k_size = 1usize << self.log_k;
        let tw = self.tuple_words;
        assert_eq!(entries.len(), k_size * tw);
        let seg = &mut words[layout.word_range(self.arena_seg)];
        seg.fill(0);
        let wv = self.wv();
        if self.val_bit_vars == 6 {
            for k in 0..k_size {
                let dst_base = k << wv;
                let src_base = k * tw;
                seg[dst_base..dst_base + tw].copy_from_slice(&entries[src_base..src_base + tw]);
            }
        } else {
            let vals = self.vals();
            for k in 0..k_size {
                for w in 0..tw {
                    let e = entries[k * tw + w];
                    let base = ((k << wv) | w) << self.val_bit_vars;
                    for j in 0..vals {
                        set_bit(seg, base | j, (e >> j) & 1 == 1);
                    }
                }
            }
        }
    }

    /// Write single-word queries `(addr_i, val_i)` with their indicators and address bits.
    pub fn fill_queries(&self, layout: &Layout, queries: &[(usize, u64)], words: &mut [u64]) {
        assert_eq!(self.tuple_words, 1, "use fill_tuple_queries when tuple_words > 1");
        let wrapped: Vec<(usize, [u64; 1])> = queries.iter().map(|&(a, v)| (a, [v])).collect();
        self.fill_tuple_queries(layout, &wrapped, words);
    }

    /// Write multi-word tuple queries `(addr_i, vals_i)` (`vals_i.as_ref().len() == tuple_words`)
    /// with their indicators and address bits into `self.query_seg`.
    pub fn fill_tuple_queries<V: AsRef<[u64]>>(&self, layout: &Layout, queries: &[(usize, V)], words: &mut [u64]) {
        assert_eq!(queries.len(), 1 << self.log_n);
        let cv = self.cv();
        let tw = self.tuple_words;
        let vbv = self.val_bit_vars;
        let vals = self.vals();
        let d = self.d();
        let seg = &mut words[layout.word_range(self.query_seg)];
        seg.fill(0);
        for (i, (addr, vals_ref)) in queries.iter().enumerate() {
            let addr = *addr;
            let row_vals = vals_ref.as_ref();
            assert!(addr < 1 << self.log_k);
            assert_eq!(row_vals.len(), tw);
            let row = i << cv;
            if vbv == 6 {
                let row_word = row >> 6;
                seg[row_word..row_word + tw].copy_from_slice(row_vals);
            } else {
                for (w, &val) in row_vals.iter().enumerate() {
                    let base = row | (w << vbv);
                    for j in 0..vals {
                        set_bit(seg, base | j, (val >> j) & 1 == 1);
                    }
                }
            }
            for m in 0..d {
                if self.base == ShoutDigitBase::Base4 {
                    set_bit(seg, row | self.ind_col(m, (addr >> (2 * m)) & 3), true);
                }
            }
            for b in 0..self.log_k {
                set_bit(seg, row | self.addr_col(b), (addr >> b) & 1 == 1);
            }
        }
    }

    fn bind(
        &self,
        layout: &Layout,
        t: &mut PublicHeader<'_>,
    ) -> Result<(Vec<BinExt>, Vec<BinExt>, Vec<BinExt>), SelfShoutError> {
        self.check(layout)?;
        let base = match self.base {
            ShoutDigitBase::Base4 => 4u8,
            ShoutDigitBase::Base2 => 2,
        };
        t.absorb_small(LABEL, &[base, self.log_k as u8, self.log_n as u8, self.val_bit_vars as u8]);
        if self.tuple_words > 1 {
            t.absorb_word(LABEL, self.tuple_words as u64);
        }
        t.absorb_word(LABEL, self.arena_seg.0 as u64);
        t.absorb_word(LABEL, self.query_seg.0 as u64);
        let tau_j = t.draw_challenges(self.val_bit_vars);
        let tau_w = if self.tuple_words > 1 { t.draw_challenges(self.wv()) } else { Vec::new() };
        let tau_i = t.draw_challenges(self.log_n);
        Ok((tau_j, tau_w, tau_i))
    }

    fn digit_weights(&self, r_k: &[BinExt], m: usize) -> (Vec<(usize, BinExt)>, BinExt) {
        match self.base {
            ShoutDigitBase::Base4 => {
                let e = eq_table(&r_k[2 * m..2 * m + 2]);
                ((0..4).map(|u| (self.ind_col(m, u), e[u])).collect(), BinExt::ZERO)
            }
            ShoutDigitBase::Base2 => (vec![(self.ind_col(m, 0), BinExt::ONE)], BinExt::ONE ^ r_k[m]),
        }
    }

    fn one_hot_col(&self, c: usize, m: usize) -> usize {
        if c < 4 { self.ind_col(m, c) } else { self.addr_col(2 * m + (c - 4)) }
    }

    fn digit_dot(&self, a: &[BinExt], b: &[BinExt]) -> BinExt {
        let (ea, eb) = (eq_table(a), eq_table(b));
        (0..self.d()).fold(BinExt::ZERO, |acc, m| acc ^ (ea[m] * eb[m]))
    }
}

struct LinearPlan {
    tau_j: Vec<BinExt>,
    tau_w: Vec<BinExt>,
    tau_i: Vec<BinExt>,
    r_k: Vec<BinExt>,
    r_i: Vec<BinExt>,
    z: Option<(Vec<BinExt>, Vec<BinExt>)>,
    gamma: BinExt,
}

#[inline]
fn word_bit_dot(word: u64, et_j: &[BinExt]) -> BinExt {
    let mut x = word;
    let mut acc = BinExt::ZERO;
    while x != 0 {
        let j = x.trailing_zeros() as usize;
        acc ^= et_j[j];
        x &= x - 1;
    }
    acc
}

#[inline]
fn deg2_evals_from_pair_products([s0, s1, s2]: [BinExt; 3]) -> [BinExt; 2] {
    let p2 = s0 ^ (s0 ^ s1 ^ s2).mul_node(2) ^ s2.mul_node(2).mul_node(2);
    [s0, p2]
}

/// Parallel degree-2 product sumcheck `sum_x a[x] * b[x]` emitting `[p(0), p(node_2)]`
/// bit-identically to `prove_multivariate_with(vec![a, b], 2, |v| v[0] * v[1], send)`.
fn prove_deg2_product(
    mut a: Vec<BinExt>,
    mut b: Vec<BinExt>,
    mut send: impl FnMut(&[BinExt]) -> BinExt,
) -> (Vec<BinExt>, [BinExt; 2]) {
    let vars = a.len().trailing_zeros() as usize;
    let mut point = Vec::with_capacity(vars);
    let mut tables = [Vec::new(), Vec::new()];
    tables[0] = core::mem::take(&mut a);
    tables[1] = core::mem::take(&mut b);
    for _ in 0..vars {
        let msg = deg2_evals_from_pair_products(pair_products(&tables[0], &tables[1]));
        let r = send(&msg);
        bind(&mut tables, r);
        point.push(r);
    }
    (point, [tables[0][0], tables[1][0]])
}

/// Parallel degree-2 linear sumcheck `sum_x w[x] * bit(q, x)` over `vars` variables without
/// allocating a `2^vars` `Vec<BinExt>` for `q` and with zero field multiplications in Round 0.
fn prove_deg2_packed_bits(
    w: Vec<BinExt>,
    q: &[u64],
    mut send: impl FnMut(&[BinExt]) -> BinExt,
) -> (Vec<BinExt>, BinExt) {
    let len = w.len();
    let vars = len.trailing_zeros() as usize;
    debug_assert!(vars >= 1);
    let half = len / 2;
    let pairs_chunk = 1usize << 11;
    let [s0, s1, s2] = par::fold_range(
        half.div_ceil(pairs_chunk),
        1,
        || [BinExt::ZERO; 3],
        |mut acc, blk| {
            let start = blk * pairs_chunk;
            let end = (start + pairs_chunk).min(half);
            for j in start..end {
                let p = (q[j >> 5] >> ((j & 31) << 1)) & 3;
                if p == 0 {
                    continue;
                }
                let (w0, w1) = (w[2 * j], w[2 * j + 1]);
                match p {
                    1 => {
                        acc[0] ^= w0;
                        acc[2] ^= w0 ^ w1;
                    }
                    2 => {
                        acc[1] ^= w1;
                        acc[2] ^= w0 ^ w1;
                    }
                    _ => {
                        acc[0] ^= w0;
                        acc[1] ^= w1;
                    }
                }
            }
            acc
        },
        |a, b| [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2]],
    );
    let msg0 = deg2_evals_from_pair_products([s0, s1, s2]);
    let r0 = send(&msg0);
    let one_plus_r0 = BinExt::ONE ^ r0;
    let w_half = fold(&w, r0);
    drop(w);
    let b_half: Vec<BinExt> = par::map_range(half, 1 << 12, |j| match (q[j >> 5] >> ((j & 31) << 1)) & 3 {
        0 => BinExt::ZERO,
        1 => one_plus_r0,
        2 => r0,
        _ => BinExt::ONE,
    });
    let mut point = Vec::with_capacity(vars);
    point.push(r0);
    let (rest, fin) = prove_deg2_product(w_half, b_half, send);
    point.extend(rest);
    (point, fin[1])
}

/// The `Base4` one-hot zerocheck `sum_x t0(x) one_hot_poly(tc_0(x) .. tc_5(x), beta)`: the
/// messages and the end of `prove_multivariate_with(vec![t0, tc..], 3, ..)`, which they equal
/// value for value, computed without its per-point closure. Pairs where `t0` vanishes on both
/// halves (the padded digits) add nothing and are skipped; in the first round, where the six
/// columns are bits, the polynomial at the three message nodes is read from a table of the 4,096
/// patterns of their pairs.
fn prove_one_hot(
    t0: Vec<BinExt>,
    tc: [Vec<BinExt>; 6],
    beta: BinExt,
    mut send: impl FnMut(&[BinExt]) -> BinExt,
) -> (Vec<BinExt>, Vec<BinExt>) {
    const NODES: [u64; 3] = [0, 2, 3];
    let at = |lo: BinExt, hi: BinExt, u: u64| if u == 0 { lo } else { lo ^ (lo ^ hi).mul_node(u) };
    let mut tables: Vec<Vec<BinExt>> = core::iter::once(t0).chain(tc).collect();
    let vars = tables[0].len().trailing_zeros() as usize;
    let bits = tables[1..].iter().all(|t| t.iter().all(|&x| x == BinExt::ZERO || x == BinExt::ONE));
    let mut point = Vec::with_capacity(vars);
    for round in 0..vars {
        let half = tables[0].len() / 2;
        let tabs = &tables;
        let msg: [BinExt; 3] = if round == 0 && bits {
            let pat: Vec<[BinExt; 3]> = (0..1usize << 12)
                .map(|k| {
                    NODES.map(|u| {
                        let v: [BinExt; 6] = core::array::from_fn(|c| {
                            let (lo, hi) = (BinExt::from_bit(k >> (2 * c) & 1 == 1), BinExt::from_bit(k >> (2 * c + 1) & 1 == 1));
                            at(lo, hi, u)
                        });
                        one_hot_poly(&v, beta)
                    })
                })
                .collect();
            par::fold_range(
                half,
                1 << 10,
                || [BinExt::ZERO; 3],
                |mut acc, j| {
                    let (a0, a1) = (tabs[0][2 * j], tabs[0][2 * j + 1]);
                    if a0 == BinExt::ZERO && a1 == BinExt::ZERO {
                        return acc;
                    }
                    let mut k = 0usize;
                    for c in 0..6 {
                        k |= usize::from(tabs[1 + c][2 * j] == BinExt::ONE) << (2 * c);
                        k |= usize::from(tabs[1 + c][2 * j + 1] == BinExt::ONE) << (2 * c + 1);
                    }
                    for (n, &u) in NODES.iter().enumerate() {
                        acc[n] ^= at(a0, a1, u) * pat[k][n];
                    }
                    acc
                },
                |x, y| [x[0] ^ y[0], x[1] ^ y[1], x[2] ^ y[2]],
            )
        } else {
            par::fold_range(
                half,
                1 << 9,
                || [BinExt::ZERO; 3],
                |mut acc, j| {
                    let (a0, a1) = (tabs[0][2 * j], tabs[0][2 * j + 1]);
                    if a0 == BinExt::ZERO && a1 == BinExt::ZERO {
                        return acc;
                    }
                    for (n, &u) in NODES.iter().enumerate() {
                        let v: [BinExt; 6] = core::array::from_fn(|c| at(tabs[1 + c][2 * j], tabs[1 + c][2 * j + 1], u));
                        acc[n] ^= at(a0, a1, u) * one_hot_poly(&v, beta);
                    }
                    acc
                },
                |x, y| [x[0] ^ y[0], x[1] ^ y[1], x[2] ^ y[2]],
            )
        };
        let r = send(&msg);
        bind(&mut tables, r);
        point.push(r);
    }
    (point, tables.into_iter().map(|t| t[0]).collect())
}

impl SelfShoutCo {
    fn target_in<A: Algebra>(
        &self,
        plan: &LinearPlan,
        read: A::V,
        prod_finals: &[A::V],
        oh: Option<&[A::V]>,
    ) -> A::V {
        let mut target = read;
        let mut g = plan.gamma;
        for (m, f) in prod_finals.iter().enumerate() {
            let c = self.digit_weights(&plan.r_k, m).1;
            target = target + (f.clone() + A::V::from(c)) * g;
            g *= plan.gamma;
        }
        if let Some(oh_vals) = oh {
            for v in oh_vals {
                target = target + v.clone() * g;
                g *= plan.gamma;
            }
        }
        target
    }

    fn weight_table(&self, plan: &LinearPlan) -> Vec<BinExt> {
        let (cv, n, tw, vbv, vals) = (self.cv(), 1usize << self.log_n, self.tuple_words, self.val_bit_vars, self.vals());
        let mut w = vec![BinExt::ZERO; 1 << self.qv()];
        let (et_j, et_w, et_i, er_i) = (
            eq_table(&plan.tau_j),
            eq_table(&plan.tau_w),
            eq_table(&plan.tau_i),
            eq_table(&plan.r_i),
        );
        let mut val_col_w = Vec::with_capacity(tw * vals);
        for comp in 0..tw {
            let ew = et_w[comp];
            for j in 0..vals {
                val_col_w.push(ew * et_j[j]);
            }
        }
        let mut g = plan.gamma;
        let mut digit_terms = Vec::new();
        for m in 0..self.d() {
            for (col, wt) in self.digit_weights(&plan.r_k, m).0 {
                digit_terms.push((col, g * wt));
            }
            g *= plan.gamma;
        }
        let (ez_i, oh_terms) = if let Some((z_m, z_i)) = &plan.z {
            let (ez_m, ez_i) = (eq_table(z_m), eq_table(z_i));
            let mut terms = Vec::with_capacity(6 * self.d());
            for c in 0..6 {
                for m in 0..self.d() {
                    terms.push((self.one_hot_col(c, m), g * ez_m[m]));
                }
                g *= plan.gamma;
            }
            (Some(ez_i), terms)
        } else {
            (None, Vec::new())
        };

        let row_len = 1usize << cv;
        let active_len = n << cv;
        let chunk_rows = (1usize << 14).div_ceil(row_len).max(1);
        par::for_each_aligned_chunk_mut(&mut w[..active_len], row_len, chunk_rows, |off, chunk| {
            let first_i = off >> cv;
            for (ri, row) in chunk.chunks_exact_mut(row_len).enumerate() {
                let i = first_i + ri;
                let ei = et_i[i];
                if ei != BinExt::ZERO {
                    for comp in 0..tw {
                        let base = comp << vbv;
                        let comp_w = &val_col_w[comp * vals..(comp + 1) * vals];
                        for j in 0..vals {
                            row[base | j] ^= ei * comp_w[j];
                        }
                    }
                }
                let er = er_i[i];
                if er != BinExt::ZERO {
                    for &(col, gwt) in &digit_terms {
                        row[col] ^= er * gwt;
                    }
                }
                if let Some(ez_i) = ez_i.as_deref() {
                    let ezi = ez_i[i];
                    if ezi != BinExt::ZERO {
                        for &(col, gzm) in &oh_terms {
                            row[col] ^= ezi * gzm;
                        }
                    }
                }
            }
        });
        w
    }

    fn weight_eval(&self, plan: &LinearPlan, rho: &[BinExt]) -> BinExt {
        let (cv, tw, vbv) = (self.cv(), self.tuple_words, self.val_bit_vars);
        let (rho_col, rho_row, rho_pad) = (&rho[..cv], &rho[cv..cv + self.log_n], &rho[cv + self.log_n..]);
        let pad = rho_pad.iter().fold(BinExt::ONE, |acc, &x| acc * (BinExt::ONE ^ x));
        let ec = eq_table(rho_col);
        let et_j = eq_table(&plan.tau_j);
        let et_w = eq_table(&plan.tau_w);
        let mut val_col = BinExt::ZERO;
        for comp in 0..tw {
            let base = comp << vbv;
            let dot = (0..self.vals()).fold(BinExt::ZERO, |acc, j| acc ^ (et_j[j] * ec[base | j]));
            val_col ^= et_w[comp] * dot;
        }
        let mut w = eq_eval(&plan.tau_i, rho_row) * val_col;
        let mut g = plan.gamma;
        let mut prod_cols = BinExt::ZERO;
        for m in 0..self.d() {
            let col = self.digit_weights(&plan.r_k, m).0.into_iter().fold(BinExt::ZERO, |acc, (c, wt)| acc ^ (wt * ec[c]));
            prod_cols ^= g * col;
            g *= plan.gamma;
        }
        w ^= eq_eval(&plan.r_i, rho_row) * prod_cols;
        if let Some((z_m, z_i)) = &plan.z {
            let ez_m = eq_table(z_m);
            let mut oh_cols = BinExt::ZERO;
            for c in 0..6 {
                let col = (0..self.d()).fold(BinExt::ZERO, |acc, m| acc ^ (ez_m[m] * ec[self.one_hot_col(c, m)]));
                oh_cols ^= g * col;
                g *= plan.gamma;
            }
            w ^= eq_eval(z_i, rho_row) * oh_cols;
        }
        w * pad
    }

    /// The weight of [`Self::weight_table`] as a sum of at most three products: per term the row
    /// point `p` (`a(i) = eq(p, i)` over the `log_n` row variables) and the column table `b` of
    /// `2^cv` entries, `W(i, c) = sum_t a_t(i) b_t(c)`.
    fn weight_factors(&self, plan: &LinearPlan) -> Vec<(Vec<BinExt>, Vec<BinExt>)> {
        let (cv, tw, vbv, vals) = (self.cv(), self.tuple_words, self.val_bit_vars, self.vals());
        let (et_j, et_w) = (eq_table(&plan.tau_j), eq_table(&plan.tau_w));
        let mut vcol = vec![BinExt::ZERO; 1 << cv];
        for comp in 0..tw {
            for j in 0..vals {
                vcol[(comp << vbv) | j] = et_w[comp] * et_j[j];
            }
        }
        let mut out = vec![(plan.tau_i.clone(), vcol)];
        let mut g = plan.gamma;
        let mut dcol = vec![BinExt::ZERO; 1 << cv];
        for m in 0..self.d() {
            for (col, wt) in self.digit_weights(&plan.r_k, m).0 {
                dcol[col] ^= g * wt;
            }
            g *= plan.gamma;
        }
        out.push((plan.r_i.clone(), dcol));
        if let Some((z_m, z_i)) = &plan.z {
            let ez_m = eq_table(z_m);
            let mut ocol = vec![BinExt::ZERO; 1 << cv];
            for c in 0..6 {
                for m in 0..self.d() {
                    ocol[self.one_hot_col(c, m)] ^= g * ez_m[m];
                }
                g *= plan.gamma;
            }
            out.push((z_i.clone(), ocol));
        }
        out
    }

    /// The linear sum-check `sum_x W(x) q(x)` over the query segment (`x = i << cv | c`, the
    /// column variables first), sending exactly what [`prove_deg2_packed_bits`] sends on
    /// [`Self::weight_table`], without a table of the segment's size. With `W = sum_t a_t(i)
    /// b_t(c)` ([`Self::weight_factors`]): the column rounds run on `b_t` and
    /// `S_t(c) = sum_i a_t(i) q(i, c)` (one [`fold_shared`] pass over the segment per term, the
    /// pair sums and folds being linear in `q`), and the row rounds on
    /// `W'(i) = sum_t b_t~(rho_c) a_t(i)` and `q~(rho_c, i)`. A row of fewer than 64 bits (no
    /// such query segment in use) takes the dense path.
    fn prove_linear(&self, plan: &LinearPlan, q: &[u64], mut send: impl FnMut(&[BinExt]) -> BinExt) -> (Vec<BinExt>, BinExt) {
        let (cv, qv, n) = (self.cv(), self.qv(), 1usize << self.log_n);
        if cv < 6 {
            return prove_deg2_packed_bits(self.weight_table(plan), q, send);
        }
        debug_assert_eq!(qv, cv + self.log_n);
        let factors = self.weight_factors(plan);
        let mut tables: Vec<Vec<BinExt>> = Vec::with_capacity(2 * factors.len());
        for (p, b) in &factors {
            tables.push(b.clone());
            tables.push(crate::pointer_link::fold_shared(q, qv, cv, p));
        }
        let mut point = Vec::with_capacity(qv);
        for _ in 0..cv {
            let mut s = [BinExt::ZERO; 3];
            for pair in tables.chunks_exact(2) {
                let ps = pair_products(&pair[0], &pair[1]);
                for (x, y) in s.iter_mut().zip(ps) {
                    *x ^= y;
                }
            }
            let r = send(&deg2_evals_from_pair_products(s));
            bind(&mut tables, r);
            point.push(r);
        }
        let betas: Vec<BinExt> = tables.chunks_exact(2).map(|pair| pair[0][0]).collect();
        let rows: Vec<Vec<BinExt>> = factors.iter().map(|(p, _)| eq_table(p)).collect();
        let w_rows: Vec<BinExt> =
            par::map_range(n, 1 << 10, |i| rows.iter().zip(&betas).fold(BinExt::ZERO, |acc, (a, &beta)| acc ^ (beta * a[i])));
        let eq_c = eq_table(&point);
        let maps: Vec<WordBitMap> =
            eq_c.chunks_exact(64).map(|c| WordBitMap::new(c.try_into().expect("64 weights"))).collect();
        let wpr = maps.len();
        let q_rows: Vec<BinExt> = par::map_range(n, 1 << 10, |i| {
            maps.iter().enumerate().fold(BinExt::ZERO, |acc, (k, m)| {
                let word = q[i * wpr + k];
                if word == 0 { acc } else { acc ^ m.eval(word) }
            })
        });
        let (rest, fin) = prove_deg2_product(w_rows, q_rows, send);
        point.extend(rest);
        (point, fin[1])
    }

    fn arena_claim_point(&self, layout: &Layout, tau_j: &[BinExt], tau_w: &[BinExt], r_k: &[BinExt]) -> Vec<BinExt> {
        let point: Vec<BinExt> = tau_j.iter().chain(tau_w).chain(r_k).copied().collect();
        layout.lift_sub(self.arena_seg, &point, 0)
    }
}

impl Coprocessor for SelfShoutCo {
    type Proof = SelfShoutProof;
    type Error = SelfShoutError;

    fn hidden_shape(&self, _layout: &Layout) -> HiddenShape {
        let d = self.d();
        let oh_sends = if self.base == ShoutDigitBase::Base4 {
            3 * (self.digit_vars() + self.log_n) + 6
        } else {
            0
        };
        let sends = 1 + 2 * self.log_k + 2 + (d + 1) * self.log_n + d + oh_sends + 2 * self.qv() + 1;
        let products = d + if self.base == ShoutDigitBase::Base4 { 3 } else { 0 };
        HiddenShape { sends, products }
    }

    fn prove_in(&self, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_>) -> Result<(SelfShoutProof, Vec<Claim>), SelfShoutError> {
        let (tau_j, tau_w, tau_i) = tx.bind_public_header(|h| self.bind(table.layout, h))?;
        let arena = table.segment(self.arena_seg);
        let q = table.segment(self.query_seg);
        let (cv, n, d, vbv, tw, wv) = (self.cv(), 1usize << self.log_n, self.d(), self.val_bit_vars, self.tuple_words, self.wv());
        let (et_j, et_w, et_i) = (eq_table(&tau_j), eq_table(&tau_w), eq_table(&tau_i));
        let mut phase = crate::slab::PhaseTimer::start();

        let vals = self.vals();
        let read = par::fold_range(
            n,
            256,
            || BinExt::ZERO,
            |mut acc, i| {
                let mut row_dot = BinExt::ZERO;
                if vbv == 6 {
                    let row_word = (i << cv) >> 6;
                    for comp in 0..tw {
                        let word = q[row_word + comp];
                        if word != 0 {
                            row_dot ^= et_w[comp] * word_bit_dot(word, &et_j);
                        }
                    }
                } else {
                    for comp in 0..tw {
                        let base = (i << cv) | (comp << vbv);
                        let dot = (0..vals).filter(|&j| bit(q, base | j)).fold(BinExt::ZERO, |a, j| a ^ et_j[j]);
                        row_dot ^= et_w[comp] * dot;
                    }
                }
                acc ^= et_i[i] * row_dot;
                acc
            },
            |a, b| a ^ b,
        );
        let sent_read = tx.send(LABEL_READ, &[read])[0];
        phase.lap("shout: read value");

        let k_size = 1usize << self.log_k;
        let t_tau: Vec<BinExt> = par::map_range(k_size, 256, |k| {
            let mut k_dot = BinExt::ZERO;
            if vbv == 6 {
                let k_word = k << wv;
                for comp in 0..tw {
                    let word = arena[k_word | comp];
                    if word != 0 {
                        k_dot ^= et_w[comp] * word_bit_dot(word, &et_j);
                    }
                }
            } else {
                for comp in 0..tw {
                    let base = ((k << wv) | comp) << vbv;
                    let dot = (0..vals).filter(|&j| bit(arena, base | j)).fold(BinExt::ZERO, |a, j| a ^ et_j[j]);
                    k_dot ^= et_w[comp] * dot;
                }
            }
            k_dot
        });
        let e: Vec<BinExt> = if n >= 512 && k_size <= (1 << 16) {
            par::fold_range(
                n,
                256,
                || vec![BinExt::ZERO; k_size],
                |mut local, i| {
                    let mut addrs = [0usize; 1];
                    let mut multi: Option<Vec<usize>> = None;
                    for m in 0..d {
                        let shift = if self.base == ShoutDigitBase::Base4 { 2 * m } else { m };
                        match self.base {
                            ShoutDigitBase::Base2 => {
                                let b = bit(q, (i << cv) | self.ind_col(m, 0)) as usize;
                                if let Some(ref mut v) = multi {
                                    for a in v.iter_mut() {
                                        *a |= b << shift;
                                    }
                                } else {
                                    addrs[0] |= b << shift;
                                }
                            }
                            ShoutDigitBase::Base4 => {
                                let mut hits = [0usize; 4];
                                let mut nh = 0usize;
                                for u in 0..4 {
                                    if bit(q, (i << cv) | self.ind_col(m, u)) {
                                        hits[nh] = u;
                                        nh += 1;
                                    }
                                }
                                if nh == 1 && multi.is_none() {
                                    addrs[0] |= hits[0] << shift;
                                } else {
                                    let prev = multi.take().unwrap_or_else(|| vec![addrs[0]]);
                                    let mut next = Vec::with_capacity(prev.len() * nh);
                                    for a in prev {
                                        for &u in &hits[..nh] {
                                            next.push(a | (u << shift));
                                        }
                                    }
                                    multi = Some(next);
                                }
                            }
                        }
                    }
                    let ei = et_i[i];
                    if let Some(v) = multi {
                        for a in v {
                            local[a] ^= ei;
                        }
                    } else {
                        local[addrs[0]] ^= ei;
                    }
                    local
                },
                |mut a, b| {
                    for (x, y) in a.iter_mut().zip(b) {
                        *x ^= y;
                    }
                    a
                },
            )
        } else {
            let mut e = vec![BinExt::ZERO; k_size];
            for i in 0..n {
                let mut addrs = vec![0usize];
                for m in 0..d {
                    let active: Vec<usize> = match self.base {
                        ShoutDigitBase::Base4 => (0..4).filter(|&u| bit(q, (i << cv) | self.ind_col(m, u))).collect(),
                        ShoutDigitBase::Base2 => vec![bit(q, (i << cv) | self.ind_col(m, 0)) as usize],
                    };
                    let shift = if self.base == ShoutDigitBase::Base4 { 2 * m } else { m };
                    addrs = addrs.iter().flat_map(|&a| active.iter().map(move |&u| a | (u << shift))).collect();
                }
                for a in addrs {
                    e[a] ^= et_i[i];
                }
            }
            e
        };
        phase.lap("shout: arena and access tables");
        let mut k_rounds = Vec::with_capacity(self.log_k);
        let (r_k, fin) = prove_deg2_product(t_tau, e, tx.rounds(LABEL_K, &mut k_rounds));
        let (t_val, e_val) = (fin[0], fin[1]);
        let sent_te = tx.send(LABEL_K_FINALS, &[t_val, e_val]);
        phase.lap("shout: arena sum-check");

        let mut tables = vec![et_i.clone()];
        for m in 0..d {
            let (cols, c) = self.digit_weights(&r_k, m);
            tables.push(par::map_range(n, 512, |i| {
                cols.iter().filter(|&&(col, _)| bit(q, (i << cv) | col)).fold(c, |acc, &(_, wt)| acc ^ wt)
            }));
        }
        phase.lap("shout: digit tables");
        let mut prod_rounds = Vec::with_capacity(self.log_n);
        let (r_i, fin) = prove_product_with(tables, tx.rounds(LABEL_PROD, &mut prod_rounds));
        let prod_finals = fin[1..].to_vec();
        let sent_prod_finals = tx.send(LABEL_PROD_FINALS, &prod_finals);
        phase.lap("shout: product sum-check");

        let (one_hot, sent_one_hot, z) = if self.base == ShoutDigitBase::Base4 {
            let dv = self.digit_vars();
            let (tau_m, tau_i2, beta) = (tx.draw_challenges(dv), tx.draw_challenges(self.log_n), tx.draw_challenge());
            let (et_m, et_i2) = (eq_table(&tau_m), eq_table(&tau_i2));
            let size = 1usize << (dv + self.log_n);
            let mut t0 = vec![BinExt::ZERO; size];
            let mut tc: [Vec<BinExt>; 6] = core::array::from_fn(|_| vec![BinExt::ZERO; size]);
            let row_stride = 1usize << dv;
            let chunk_rows = (1usize << 13).div_ceil(row_stride).max(1);
            par::for_each_aligned_chunk_mut(&mut t0, row_stride, chunk_rows, |off, chunk| {
                let first_i = off >> dv;
                for (ri, row) in chunk.chunks_exact_mut(row_stride).enumerate() {
                    let ei2 = et_i2[first_i + ri];
                    for m in 0..d {
                        row[m] = ei2 * et_m[m];
                    }
                }
            });
            for c in 0..6 {
                let oh_cols: Vec<usize> = (0..d).map(|m| self.one_hot_col(c, m)).collect();
                par::for_each_aligned_chunk_mut(&mut tc[c], row_stride, chunk_rows, |off, chunk| {
                    let first_i = off >> dv;
                    for (ri, row) in chunk.chunks_exact_mut(row_stride).enumerate() {
                        let row_base = (first_i + ri) << cv;
                        for m in 0..d {
                            row[m] = BinExt::from_bit(bit(q, row_base | oh_cols[m]));
                        }
                    }
                });
            }
            let mut rounds = Vec::with_capacity(dv + self.log_n);
            let (zp, fin) = prove_one_hot(t0, tc, beta, tx.rounds(LABEL_OH, &mut rounds));
            let finals: [BinExt; 6] = core::array::from_fn(|c| fin[1 + c]);
            let sent_finals: [BinExt; 6] = tx.send(LABEL_OH_FINALS, &finals).try_into().expect("six finals");
            (Some(finals), Some((rounds, sent_finals)), Some((zp[..dv].to_vec(), zp[dv..].to_vec())))
        } else {
            (None, None, None)
        };

        phase.lap("shout: one-hot zerocheck");
        let gamma = tx.draw_challenge();
        let plan = LinearPlan { tau_j: tau_j.clone(), tau_w: tau_w.clone(), tau_i, r_k: r_k.clone(), r_i, z, gamma };
        let _target = self.target_in::<Plain>(&plan, read, &prod_finals, one_hot.as_ref().map(|f| f.as_slice()));
        #[cfg(debug_assertions)]
        {
            let w = self.weight_table(&plan);
            let got = par::fold_range(
                w.len(),
                1 << 12,
                || BinExt::ZERO,
                |acc, x| if bit(q, x) { acc ^ w[x] } else { acc },
                |a, b| a ^ b,
            );
            debug_assert_eq!(got, _target);
        }
        let mut lin_rounds = Vec::with_capacity(self.qv());
        let (rho, value) = self.prove_linear(&plan, q, tx.rounds(LABEL_LIN, &mut lin_rounds));
        let sent_value = tx.send(LABEL_VALUE, &[value])[0];
        phase.lap("shout: linear sum-check over the queries");

        let claims = vec![
            (self.arena_claim_point(table.layout, &tau_j, &tau_w, &r_k), t_val),
            (table.layout.lift(self.query_seg, &rho), value),
        ];
        Ok((
            SelfShoutProof {
                read: sent_read,
                k_rounds,
                t_val: sent_te[0],
                e_val: sent_te[1],
                prod_rounds,
                prod_finals: sent_prod_finals,
                one_hot: sent_one_hot,
                lin_rounds,
                value: sent_value,
            },
            claims,
        ))
    }

    fn verify_in<A: Algebra>(
        &self,
        layout: &Layout,
        proof: &SelfShoutProof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, SelfShoutError> {
        let (tau_j, tau_w, tau_i) = self.bind(layout, &mut PublicHeader::new(t))?;
        let d = self.d();
        if proof.prod_finals.len() != d || proof.one_hot.is_some() != (self.base == ShoutDigitBase::Base4) {
            return Err(SelfShoutError::ProofShape);
        }
        let read = a.recv(t, LABEL_READ, &[proof.read]).pop().expect("one read");

        let (r_k, reduced) =
            hidden::verify_rounds(a, t, LABEL_K, read.clone(), &proof.k_rounds, self.log_k, 2)
                .ok_or(SelfShoutError::ProofShape)?;
        let te = a.recv(t, LABEL_K_FINALS, &[proof.t_val, proof.e_val]);
        let (t_val, e_val) = (te[0].clone(), te[1].clone());
        let prod_te = a.mul(t_val.clone(), e_val.clone());
        if !a.zero(reduced + prod_te) {
            return Err(SelfShoutError::KFinal);
        }

        let (r_i, reduced) =
            hidden::verify_rounds(a, t, LABEL_PROD, e_val, &proof.prod_rounds, self.log_n, d + 1)
                .ok_or(SelfShoutError::ProofShape)?;
        let prod_finals = a.recv(t, LABEL_PROD_FINALS, &proof.prod_finals);
        let mut prod = prod_finals[0].clone();
        for pf in &prod_finals[1..] {
            prod = a.mul(prod, pf.clone());
        }
        if !a.zero(reduced + prod * eq_eval(&tau_i, &r_i)) {
            return Err(SelfShoutError::ProdFinal);
        }

        let (oh_vals, z) = match &proof.one_hot {
            Some((rounds, finals)) => {
                let dv = self.digit_vars();
                let (tau_m, tau_i2, beta) = (t.challenge_exts(dv), t.challenge_exts(self.log_n), t.challenge_ext());
                let (zp, reduced) =
                    hidden::verify_rounds(a, t, LABEL_OH, A::V::from(BinExt::ZERO), rounds, dv + self.log_n, 3)
                        .ok_or(SelfShoutError::ProofShape)?;
                let (z_m, z_i) = (&zp[..dv], &zp[dv..]);
                let e_oh = self.digit_dot(&tau_m, z_m) * eq_eval(&tau_i2, z_i);
                let oh_v = a.recv(t, LABEL_OH_FINALS, finals);
                let oh_eval = one_hot_poly_in(a, &oh_v, beta);
                if !a.zero(reduced + oh_eval * e_oh) {
                    return Err(SelfShoutError::OneHotFinal);
                }
                (Some(oh_v), Some((z_m.to_vec(), z_i.to_vec())))
            }
            None => (None, None),
        };

        let gamma = t.challenge_ext();
        let plan = LinearPlan { tau_j: tau_j.clone(), tau_w: tau_w.clone(), tau_i, r_k: r_k.clone(), r_i, z, gamma };
        let target = self.target_in::<A>(&plan, read, &prod_finals, oh_vals.as_deref());
        let (rho, reduced) =
            hidden::verify_rounds(a, t, LABEL_LIN, target, &proof.lin_rounds, self.qv(), 2)
                .ok_or(SelfShoutError::ProofShape)?;
        let value = a.recv(t, LABEL_VALUE, &[proof.value]).pop().expect("one value");
        if !a.zero(reduced + value.clone() * self.weight_eval(&plan, &rho)) {
            return Err(SelfShoutError::LinearFinal);
        }
        Ok(vec![
            (self.arena_claim_point(layout, &tau_j, &tau_w, &r_k), t_val),
            (layout.lift(self.query_seg, &rho), value),
        ])
    }
}

impl CoProver for SelfShoutCo {
    type Proof = SelfShoutProof;
    type Error = SelfShoutError;

    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(SelfShoutProof, Vec<Claim>), SelfShoutError> {
        self.prove_in(table, rng, &mut Tx::plain(t))
    }
}

impl CoVerifier for SelfShoutCo {
    type Proof = SelfShoutProof;
    type Error = SelfShoutError;

    fn verify(&self, layout: &Layout, proof: &SelfShoutProof, t: &mut BinTranscript) -> Result<Vec<Claim>, SelfShoutError> {
        self.verify_in(layout, proof, &mut Plain, t)
    }
}


#[cfg(test)]
mod tests {
    use super::*;
    use crate::slab::{SlabError, SlabProver, SlabVerifier};
    use dsig_binfield::BinTarget;

    type Outcome = Result<(), SlabError<SelfShoutError>>;

    struct Setup {
        layout: Layout,
        co: SelfShoutCo,
        words: Vec<u64>,
        arena: Vec<u64>,
        queries: Vec<(usize, u64)>,
    }

    fn setup(log_k: usize, log_n: usize, vbv: usize, base: ShoutDigitBase, seed: u8) -> Setup {
        let layout = Layout::new(&[
            ("arena", SelfShoutCo::arena_vars(log_k, vbv)),
            ("reads", SelfShoutCo::query_vars(log_k, log_n, vbv, base)),
        ])
        .unwrap();
        let co = SelfShoutCo::new(&layout, "arena", "reads", log_k, log_n, vbv, base).unwrap();
        let mut rng = XofRng::from_seed([seed; 32]);
        let mask = if vbv == 6 { u64::MAX } else { (1u64 << (1 << vbv)) - 1 };
        let arena: Vec<u64> = (0..1usize << log_k).map(|_| rng.next_u64() & mask).collect();
        let queries: Vec<(usize, u64)> = (0..1usize << log_n)
            .map(|_| {
                let a = (rng.next_u64() as usize) & ((1 << log_k) - 1);
                (a, arena[a])
            })
            .collect();
        let mut words = vec![0u64; layout.words()];
        co.fill_arena(&layout, &arena, &mut words);
        co.fill_queries(&layout, &queries, &mut words);
        Setup { layout, co, words, arena, queries }
    }

    /// The word-wise linear sum-check ([`SelfShoutCo::prove_linear`]) sends what the dense one
    /// sends on the full weight table and ends at the same point and value: Base2 and Base4, one
    /// and several tuple words, random plans and arbitrary bits on the query segment (the
    /// identity is algebraic, honest reads are not needed), challenges taken from the messages.
    #[test]
    fn the_word_wise_linear_sum_check_sends_the_dense_messages() {
        let shapes = [
            (8, 6, 1, ShoutDigitBase::Base2),
            (8, 6, 1, ShoutDigitBase::Base4),
            (12, 7, 3, ShoutDigitBase::Base2),
            (10, 5, 2, ShoutDigitBase::Base4),
            (3, 4, 1, ShoutDigitBase::Base2),
        ];
        for (seed, &(log_k, log_n, tw, base)) in shapes.iter().enumerate() {
            let layout = Layout::new(&[
                ("arena", SelfShoutCo::tuple_arena_vars(log_k, 6, tw)),
                ("reads", SelfShoutCo::tuple_query_vars(log_k, log_n, 6, tw, base)),
            ])
            .unwrap();
            let co = SelfShoutCo::new_tuple(&layout, "arena", "reads", log_k, log_n, 6, tw, base).unwrap();
            let mut rng = XofRng::from_seed([seed as u8 + 40; 32]);
            let mut ext = || BinExt([(); 5].map(|_| dsig_binfield::GF2_64(rng.next_u64())));
            let mut pts = |k: usize| (0..k).map(|_| ext()).collect::<Vec<_>>();
            let z = (base == ShoutDigitBase::Base4).then(|| (pts(co.digit_vars()), pts(log_n)));
            let plan = LinearPlan {
                tau_j: pts(6),
                tau_w: pts(co.wv()),
                tau_i: pts(log_n),
                r_k: pts(log_k),
                r_i: pts(log_n),
                z,
                gamma: pts(1)[0],
            };
            let mut wrng = XofRng::from_seed([seed as u8 + 90; 32]);
            let q: Vec<u64> = (0..1usize << (co.qv() - 6)).map(|_| wrng.next_u64()).collect();
            let run = |dense: bool| {
                let mut msgs = Vec::new();
                let send = |m: &[BinExt]| {
                    msgs.push(m.to_vec());
                    m.iter().fold(BinExt::ONE, |acc, &x| acc * (x + BinExt::ONE)) + BinExt::from_bit(msgs.len() & 1 == 1)
                };
                let (pt, v) = if dense { prove_deg2_packed_bits(co.weight_table(&plan), &q, send) } else { co.prove_linear(&plan, &q, send) };
                (msgs, pt, v)
            };
            assert_eq!(run(false), run(true), "shape {log_k} {log_n} {tw} {base:?}");
        }
    }

    /// [`prove_one_hot`] sends what the generic degree-3 prover sends and ends at the same
    /// point and values, on bit columns (the first round's pattern table) with zero rows of `t0`
    /// (padded digits), and on columns that are not bits.
    #[test]
    fn the_one_hot_prover_sends_the_generic_messages() {
        for (seed, (vars, as_bits)) in [(9usize, true), (6, true), (7, false)].into_iter().enumerate() {
            let mut rng = XofRng::from_seed([seed as u8 + 7; 32]);
            let mut ext = || BinExt([(); 5].map(|_| dsig_binfield::GF2_64(rng.next_u64())));
            let n = 1usize << vars;
            let t0: Vec<BinExt> = (0..n).map(|x| if x % 8 >= 5 { BinExt::ZERO } else { ext() }).collect();
            let tc: [Vec<BinExt>; 6] = core::array::from_fn(|c| {
                (0..n).map(|x| if as_bits { BinExt::from_bit((x * 7 + c * 13 + x / 3) % 5 < 2) } else { BinExt::from_bit(x % 3 == c % 3) + BinExt::from_bit(x % 2 == 1) }).collect()
            });
            let beta = ext();
            let tc = if as_bits { tc } else { tc.map(|t| t.into_iter().map(|v| v * beta + BinExt::ONE).collect()) };
            let run = |generic: bool| {
                let mut msgs = Vec::new();
                let send = |m: &[BinExt]| {
                    msgs.push(m.to_vec());
                    m.iter().fold(BinExt::ONE, |acc, &x| acc * (x + BinExt::ONE)) + BinExt::from_bit(msgs.len() & 1 == 1)
                };
                let (pt, fin) = if generic {
                    let tables: Vec<Vec<BinExt>> = core::iter::once(t0.clone()).chain(tc.clone()).collect();
                    dsig_field::sumcheck::prove_multivariate_with(tables, 3, move |v: &[BinExt]| v[0] * one_hot_poly(&v[1..], beta), send)
                } else {
                    prove_one_hot(t0.clone(), tc.clone(), beta, send)
                };
                (msgs, pt, fin)
            };
            assert_eq!(run(false), run(true), "vars {vars} bits {as_bits}");
        }
    }

    fn run(s: &Setup, words: &[u64]) -> (Outcome, usize) {
        let mut rng = XofRng::from_seed([3; 32]);
        let mut tp = BinTranscript::new(b"self-shout-test");
        let mut sp = SlabProver::commit(s.layout.clone(), words.to_vec(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"st", &mut tp).unwrap();
        let proof = sp.run(&s.co, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();

        let bytes = proof.to_bytes();
        let decoded = SelfShoutProof::from_bytes(&bytes).expect("decodes");
        assert_eq!(decoded, proof);
        assert!(SelfShoutProof::from_bytes(&[bytes.as_slice(), &[0]].concat()).is_none(), "trailing byte");
        assert!(SelfShoutProof::from_bytes(&bytes[..bytes.len() - 1]).is_none(), "short");

        let mut tv = BinTranscript::new(b"self-shout-test");
        let mut sv = SlabVerifier::new(s.layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"st", &mut tv).unwrap();
        let outcome = sv.run(&s.co, &decoded, &mut tv).and_then(|()| sv.finish(&opening, &mut tv).map_err(SlabError::from));
        (outcome, bytes.len())
    }

    #[test]
    fn honest_reads_verify_base4_and_base2() {
        for (base, log_k, vbv) in
            [(ShoutDigitBase::Base4, 8, 6), (ShoutDigitBase::Base2, 7, 6), (ShoutDigitBase::Base4, 4, 3), (ShoutDigitBase::Base2, 3, 0)]
        {
            let s = setup(log_k, 5, vbv, base, 11);
            assert_eq!(s.queries.iter().filter(|&&(a, v)| s.arena[a] == v).count(), 32);
            let (outcome, bytes) = run(&s, &s.words);
            assert_eq!(outcome, Ok(()), "{base:?} log_k={log_k} vbv={vbv}");
            eprintln!("self-shout {base:?} K=2^{log_k} N=2^5 V={}: proof {bytes} B", 1 << vbv);
        }
    }

    #[test]
    fn mutated_value_is_rejected() {
        for base in [ShoutDigitBase::Base4, ShoutDigitBase::Base2] {
            let s = setup(6, 4, 6, base, 21);
            let mut words = s.words.clone();
            let p = s.co.val_bit_position(&s.layout, 5, 17);
            words[p / 64] ^= 1 << (p % 64);
            let (outcome, _) = run(&s, &words);
            assert_eq!(outcome, Err(SlabError::Coprocessor(SelfShoutError::KFinal)), "{base:?}");
        }
    }

    #[test]
    fn out_of_sync_address_is_rejected() {
        let s = setup(6, 4, 6, ShoutDigitBase::Base2, 31);
        let mut words = s.words.clone();
        let (a, _) = s.queries[3];
        let flip = (0..6).find(|&b| s.arena[a ^ (1 << b)] != s.arena[a]).unwrap();
        let p = s.co.addr_bit_position(&s.layout, 3, flip);
        words[p / 64] ^= 1 << (p % 64);
        let (outcome, _) = run(&s, &words);
        assert_eq!(outcome, Err(SlabError::Coprocessor(SelfShoutError::KFinal)));

        let s = setup(6, 4, 6, ShoutDigitBase::Base4, 32);
        let mut words = s.words.clone();
        let (a, _) = s.queries[2];
        let b = a ^ 1;
        assert_ne!(s.arena[a], s.arena[b]);
        let mut clear = |p: usize, v: bool| words[p / 64] = (words[p / 64] & !(1 << (p % 64))) | ((v as u64) << (p % 64));
        clear(s.co.indicator_bit_position(&s.layout, 2, 0, a & 3), false);
        clear(s.co.indicator_bit_position(&s.layout, 2, 0, b & 3), true);
        clear(s.co.addr_bit_position(&s.layout, 2, 0), b & 1 == 1);
        let (outcome, _) = run(&s, &words);
        assert_eq!(outcome, Err(SlabError::Coprocessor(SelfShoutError::KFinal)));
    }

    #[test]
    fn weight_three_base4_forgery_is_rejected_by_one_hot() {
        let s = setup(2, 3, 6, ShoutDigitBase::Base4, 41);
        let mut words = s.words.clone();
        let mut put = |p: usize, v: bool| words[p / 64] = (words[p / 64] & !(1 << (p % 64))) | ((v as u64) << (p % 64));
        for (u, v) in [(0, true), (1, true), (2, true), (3, false)] {
            put(s.co.indicator_bit_position(&s.layout, 0, 0, u), v);
        }
        put(s.co.addr_bit_position(&s.layout, 0, 0), true);
        put(s.co.addr_bit_position(&s.layout, 0, 1), true);
        let forged = s.arena[0] ^ s.arena[1] ^ s.arena[2];
        for j in 0..64 {
            put(s.co.val_bit_position(&s.layout, 0, j), (forged >> j) & 1 == 1);
        }
        let (outcome, _) = run(&s, &words);
        assert_eq!(outcome, Err(SlabError::Coprocessor(SelfShoutError::OneHotFinal)));
    }

    fn self_shout_sent_in_order(p: &SelfShoutProof) -> Vec<BinExt> {
        let mut out = vec![p.read];
        out.extend(p.k_rounds.iter().flatten().copied());
        out.extend([p.t_val, p.e_val]);
        out.extend(p.prod_rounds.iter().flatten().copied());
        out.extend(&p.prod_finals);
        if let Some((rounds, finals)) = &p.one_hot {
            out.extend(rounds.iter().flatten().copied());
            out.extend(finals);
        }
        out.extend(p.lin_rounds.iter().flatten().copied());
        out.push(p.value);
        out
    }

    #[test]
    fn self_shout_co_runs_hiding_across_all_pcs_modes_and_tuples() {
        use crate::hidden::harness::{self, Variant};

        for (base, log_k, log_n, vbv, tw) in [
            (ShoutDigitBase::Base4, 4, 3, 6, 1),
            (ShoutDigitBase::Base2, 3, 2, 6, 1),
            (ShoutDigitBase::Base4, 4, 3, 6, 3),
            (ShoutDigitBase::Base2, 3, 2, 6, 3),
        ] {
            let layout = Layout::new(&[
                ("arena", SelfShoutCo::tuple_arena_vars(log_k, vbv, tw)),
                ("reads", SelfShoutCo::tuple_query_vars(log_k, log_n, vbv, tw, base)),
            ])
            .unwrap();
            let co = SelfShoutCo::new_tuple(&layout, "arena", "reads", log_k, log_n, vbv, tw, base).unwrap();
            let fill_pair = |seed: u8| {
                let mut rng = XofRng::from_seed([seed; 32]);
                let k_size = 1usize << log_k;
                let arena: Vec<u64> = (0..k_size * tw).map(|_| rng.next_u64()).collect();
                let queries: Vec<(usize, Vec<u64>)> = (0..1usize << log_n)
                    .map(|_| {
                        let a = (rng.next_u64() as usize) & (k_size - 1);
                        (a, arena[a * tw..(a + 1) * tw].to_vec())
                    })
                    .collect();
                let mut data = vec![0u64; layout.words()];
                co.fill_tuple_arena(&layout, &arena, &mut data);
                co.fill_tuple_queries(&layout, &queries, &mut data);
                data
            };
            let wa = fill_pair(0x31 ^ (tw as u8));
            let wb = fill_pair(0x79 ^ (tw as u8));

            let proof = harness::run(&layout, &wa, &co, Variant::default())
                .unwrap_or_else(|e| panic!("{base:?} tw={tw}: {e}"));
            assert_eq!(self_shout_sent_in_order(proof.inner()).len(), co.hidden_shape(&layout).sends);
            let err = harness::run_changed(&layout, &wa, &co, Variant::default(), &|p| {
                p.tamper_for_test(|inner, _, _, _| inner.t_val ^= BinExt::ONE);
            })
            .unwrap_err();
            assert!(err.starts_with("finish: "), "{base:?} tw={tw}: {err}");

            // Two-witness view-equivalence under shifted pads (including chained digit products!).
            harness::one_view_two_witnesses(&layout, &co, &wa, &wb, &self_shout_sent_in_order);

            // Refusal teeth + check-off control on a forged query value bit (fails check 0 = KFinal).
            let mut bad = wa.clone();
            let qbit = co.tuple_val_bit_position(&layout, 1, tw - 1, 7);
            bad[qbit / 64] ^= 1 << (qbit % 64);
            harness::false_table_outcomes(&layout, &bad, &co, 0);
        }
    }
}
