//! Read-only lookups into a committed, write-once arena ([`SelfShoutCo`] and [`SelfShoutZkCo`]).
//!
//! Write-once data (an append-only log, closure cells, SSA frames: anything whose entry at `addr`
//! is written once, at birth index `addr`, and never changed) needs no Twist: the arena is itself
//! a committed segment, and every read is a Shout read against it. There are no increment or
//! timestamp columns.
//!
//! * [`SelfShoutCo`]: transparent coprocessor (`CoProver` / `CoVerifier`).
//! * [`SelfShoutZkCo`]: hiding zero-knowledge coprocessor (`ZkCoProver` / `ZkCoVerifier` over
//!   [`ZkBits`]) using [`Blinding::Segment`] to hide BOTH the arena claim and the query claim.

use dsig_binfield::poly::{eq_at_index, eq_eval, eq_table, fold, mle_eval_bits};
use dsig_binfield::zk_bitpcs::eq_spans_gf320;
use dsig_binfield::zk_sumcheck::{self, Char2Mask, MaskQueries, RoundOracle, ZkSumcheckProof};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::Field;
use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{prove_multivariate_with, transcript_channel, verify_rounds};

use crate::layout::{Layout, SegId};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};
use dsig_binfield::wire::{Reader, Writer};
use crate::zk::{Blinding, ZkBits, ZkClaim, ZkCoProver, ZkCoVerifier, ZkProved};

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

type QuadChallenge = (Vec<BinExt>, Vec<BinExt>, Vec<BinExt>, Vec<BinExt>);

const LABEL_ZK: &[u8] = b"dsig-spine/self-shout-zk";
const LABEL_ZK_VHAT: &[u8] = b"dsig-spine/self-shout-zk/vhat";
const LABEL_ZK_K: &[u8] = b"dsig-spine/self-shout-zk/k";
const LABEL_ZK_K_FINALS: &[u8] = b"dsig-spine/self-shout-zk/k-finals";
const LABEL_ZK_PROD: &[u8] = b"dsig-spine/self-shout-zk/prod";
const LABEL_ZK_PROD_FINALS: &[u8] = b"dsig-spine/self-shout-zk/prod-finals";
const LABEL_ZK_OH: &[u8] = b"dsig-spine/self-shout-zk/one-hot";
const LABEL_ZK_OH_FINALS: &[u8] = b"dsig-spine/self-shout-zk/one-hot-finals";
const LABEL_ZK_LIN: &[u8] = b"dsig-spine/self-shout-zk/linear";
const LABEL_ZK_VALUE: &[u8] = b"dsig-spine/self-shout-zk/value";

const BLIND_ELEM_BITS: usize = 320;
const MIN_ARENA_ZK_DATA_VARS: usize = 10; // >= 1024 blinding bits to span GF(2^320)

/// Digit decomposition base for 1-hot address indicators.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShoutDigitBase {
    /// Base `B = 4` (`d = log_k / 2` digits of 4 bits each) with explicit char-2 `(e_1 = 1, e_2 = 0)` guard.
    Base4,
    /// Base `B = 2` (`d = log_k` digits of 1 committed bit each; 1-hotness is free).
    Base2,
}

/// Read the `slot`-th 320-bit blinding element from `blind_words` (contiguous bits `320*slot..320*(slot+1)`).
fn read_blind_elem(blind_words: &[u64], slot: usize) -> BinExt {
    let base_word = 5 * slot;
    BinExt(core::array::from_fn(|k| GF2_64(blind_words[base_word + k])))
}

/// Analytical `sum_{t=0}^{319} basis(t) * eq(rho_data, 320 * slot + t)`.
fn blind_elem_weight(rho_data: &[BinExt], slot: usize) -> BinExt {
    let base = BLIND_ELEM_BITS * slot;
    let mut acc = BinExt::ZERO;
    for t in 0..BLIND_ELEM_BITS {
        acc ^= BinExt::basis(t) * eq_at_index(rho_data, base + t);
    }
    acc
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

/// Reads `val_i = T[addr_i]` of a committed arena; see the module documentation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SelfShoutCo {
    pub arena_seg: SegId,
    pub query_seg: SegId,
    pub log_k: usize,
    pub log_n: usize,
    pub val_bit_vars: usize,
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

impl SelfShoutCo {
    /// Digits of the address: `log_k / 2` base-4 digits, or `log_k` base-2 digits.
    pub fn digits(log_k: usize, base: ShoutDigitBase) -> usize {
        match base {
            ShoutDigitBase::Base4 => log_k / 2,
            ShoutDigitBase::Base2 => log_k,
        }
    }

    /// Column variables of one query row.
    pub fn col_vars(log_k: usize, val_bit_vars: usize, base: ShoutDigitBase) -> usize {
        let d = Self::digits(log_k, base);
        let cols = (1 << val_bit_vars)
            + match base {
                ShoutDigitBase::Base4 => 6 * d,
                ShoutDigitBase::Base2 => d,
            };
        cols.next_power_of_two().trailing_zeros() as usize
    }

    /// Variables of `arena_seg`.
    pub fn arena_vars(log_k: usize, val_bit_vars: usize) -> usize {
        (log_k + val_bit_vars).max(6)
    }

    /// Variables of `query_seg`.
    pub fn query_vars(log_k: usize, log_n: usize, val_bit_vars: usize, base: ShoutDigitBase) -> usize {
        (Self::col_vars(log_k, val_bit_vars, base) + log_n).max(6)
    }

    /// The coprocessor on segments `arena` and `queries`, which must have [`Self::arena_vars`]
    /// and [`Self::query_vars`] variables.
    pub fn new(
        layout: &Layout,
        arena: &str,
        queries: &str,
        log_k: usize,
        log_n: usize,
        val_bit_vars: usize,
        base: ShoutDigitBase,
    ) -> Result<Self, SelfShoutError> {
        let arena_seg = layout.id(arena).ok_or(SelfShoutError::Segment)?;
        let query_seg = layout.id(queries).ok_or(SelfShoutError::Segment)?;
        let co = Self { arena_seg, query_seg, log_k, log_n, val_bit_vars, base };
        co.check(layout)?;
        Ok(co)
    }

    fn check(&self, layout: &Layout) -> Result<(), SelfShoutError> {
        let base_ok = match self.base {
            ShoutDigitBase::Base4 => self.log_k >= 2 && self.log_k.is_multiple_of(2),
            ShoutDigitBase::Base2 => self.log_k >= 1,
        };
        let ok = base_ok
            && self.log_n >= 1
            && self.val_bit_vars <= 6
            && self.log_k <= 32
            && self.arena_seg != self.query_seg
            && layout.segments().len() > self.arena_seg.0.max(self.query_seg.0)
            && layout.segment(self.arena_seg).vars == Self::arena_vars(self.log_k, self.val_bit_vars)
            && layout.segment(self.query_seg).vars == Self::query_vars(self.log_k, self.log_n, self.val_bit_vars, self.base);
        if ok { Ok(()) } else { Err(SelfShoutError::Segment) }
    }

    fn d(&self) -> usize {
        Self::digits(self.log_k, self.base)
    }

    fn cv(&self) -> usize {
        Self::col_vars(self.log_k, self.val_bit_vars, self.base)
    }

    fn qv(&self) -> usize {
        Self::query_vars(self.log_k, self.log_n, self.val_bit_vars, self.base)
    }

    fn vals(&self) -> usize {
        1 << self.val_bit_vars
    }

    fn digit_vars(&self) -> usize {
        self.d().next_power_of_two().trailing_zeros().max(1) as usize
    }

    /// Column of indicator `u` of digit `m` (`Base2`: the address bit, `u = 0`).
    fn ind_col(&self, m: usize, u: usize) -> usize {
        match self.base {
            ShoutDigitBase::Base4 => self.vals() + 4 * m + u,
            ShoutDigitBase::Base2 => self.vals() + m,
        }
    }

    fn addr_col(&self, b: usize) -> usize {
        match self.base {
            ShoutDigitBase::Base4 => self.vals() + 4 * self.d() + b,
            ShoutDigitBase::Base2 => self.vals() + b,
        }
    }

    /// Table position of bit `j` of arena entry `k`.
    pub fn arena_bit_position(&self, layout: &Layout, k: usize, j: usize) -> usize {
        assert!(k < 1 << self.log_k && j < self.vals());
        layout.position(self.arena_seg, (k << self.val_bit_vars) | j)
    }

    /// Table position of bit `j` of `val_i`.
    pub fn val_bit_position(&self, layout: &Layout, i: usize, j: usize) -> usize {
        assert!(i < 1 << self.log_n && j < self.vals());
        layout.position(self.query_seg, (i << self.cv()) | j)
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

    /// Write the arena `entries` (`2^log_k` of them, low `2^val_bit_vars` bits each) into the
    /// table `words`.
    pub fn fill_arena(&self, layout: &Layout, entries: &[u64], words: &mut [u64]) {
        assert_eq!(entries.len(), 1 << self.log_k);
        let seg = &mut words[layout.word_range(self.arena_seg)];
        seg.fill(0);
        for (k, &e) in entries.iter().enumerate() {
            for j in 0..self.vals() {
                set_bit(seg, (k << self.val_bit_vars) | j, (e >> j) & 1 == 1);
            }
        }
    }

    /// Write the queries `(addr_i, val_i)` with their indicators and address bits.
    pub fn fill_queries(&self, layout: &Layout, queries: &[(usize, u64)], words: &mut [u64]) {
        assert_eq!(queries.len(), 1 << self.log_n);
        let cv = self.cv();
        let seg = &mut words[layout.word_range(self.query_seg)];
        seg.fill(0);
        for (i, &(addr, val)) in queries.iter().enumerate() {
            assert!(addr < 1 << self.log_k);
            let row = i << cv;
            for j in 0..self.vals() {
                set_bit(seg, row | j, (val >> j) & 1 == 1);
            }
            for m in 0..self.d() {
                if self.base == ShoutDigitBase::Base4 {
                    set_bit(seg, row | self.ind_col(m, (addr >> (2 * m)) & 3), true);
                }
            }
            for b in 0..self.log_k {
                set_bit(seg, row | self.addr_col(b), (addr >> b) & 1 == 1);
            }
        }
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<(Vec<BinExt>, Vec<BinExt>), SelfShoutError> {
        self.check(layout)?;
        let base = match self.base {
            ShoutDigitBase::Base4 => 4u8,
            ShoutDigitBase::Base2 => 2,
        };
        t.absorb_small(LABEL, &[base, self.log_k as u8, self.log_n as u8, self.val_bit_vars as u8]);
        t.absorb_word(LABEL, self.arena_seg.0 as u64);
        t.absorb_word(LABEL, self.query_seg.0 as u64);
        Ok((t.challenge_exts(self.val_bit_vars), t.challenge_exts(self.log_n)))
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
    tau_i: Vec<BinExt>,
    r_k: Vec<BinExt>,
    r_i: Vec<BinExt>,
    z: Option<(Vec<BinExt>, Vec<BinExt>)>,
    gamma: BinExt,
}

impl SelfShoutCo {
    fn target(&self, plan: &LinearPlan, read: BinExt, prod_finals: &[BinExt], oh: Option<&[BinExt; 6]>) -> BinExt {
        let mut target = read;
        let mut g = plan.gamma;
        for (m, &f) in prod_finals.iter().enumerate() {
            target ^= g * (f ^ self.digit_weights(&plan.r_k, m).1);
            g *= plan.gamma;
        }
        for &v in oh.into_iter().flatten() {
            target ^= g * v;
            g *= plan.gamma;
        }
        target
    }

    fn weight_table(&self, plan: &LinearPlan) -> Vec<BinExt> {
        let (cv, n) = (self.cv(), 1usize << self.log_n);
        let mut w = vec![BinExt::ZERO; 1 << self.qv()];
        let (et_j, et_i, er_i) = (eq_table(&plan.tau_j), eq_table(&plan.tau_i), eq_table(&plan.r_i));
        for i in 0..n {
            for j in 0..self.vals() {
                w[(i << cv) | j] ^= et_i[i] * et_j[j];
            }
        }
        let mut g = plan.gamma;
        for m in 0..self.d() {
            for (col, wt) in self.digit_weights(&plan.r_k, m).0 {
                for i in 0..n {
                    w[(i << cv) | col] ^= g * wt * er_i[i];
                }
            }
            g *= plan.gamma;
        }
        if let Some((z_m, z_i)) = &plan.z {
            let (ez_m, ez_i) = (eq_table(z_m), eq_table(z_i));
            for c in 0..6 {
                for i in 0..n {
                    for m in 0..self.d() {
                        w[(i << cv) | self.one_hot_col(c, m)] ^= g * ez_i[i] * ez_m[m];
                    }
                }
                g *= plan.gamma;
            }
        }
        w
    }

    fn weight_eval(&self, plan: &LinearPlan, rho: &[BinExt]) -> BinExt {
        let cv = self.cv();
        let (rho_col, rho_row, rho_pad) = (&rho[..cv], &rho[cv..cv + self.log_n], &rho[cv + self.log_n..]);
        let pad = rho_pad.iter().fold(BinExt::ONE, |acc, &x| acc * (BinExt::ONE ^ x));
        let ec = eq_table(rho_col);
        let et_j = eq_table(&plan.tau_j);
        let mut w = eq_eval(&plan.tau_i, rho_row) * (0..self.vals()).fold(BinExt::ZERO, |acc, j| acc ^ (et_j[j] * ec[j]));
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

    fn arena_claim(&self, layout: &Layout, tau_j: &[BinExt], r_k: &[BinExt], t_val: BinExt) -> Claim {
        let point: Vec<BinExt> = tau_j.iter().chain(r_k).copied().collect();
        (layout.lift_sub(self.arena_seg, &point, 0), t_val)
    }
}

impl CoProver for SelfShoutCo {
    type Proof = SelfShoutProof;
    type Error = SelfShoutError;

    fn prove(&self, table: &Bits<'_>, _rng: &mut XofRng, t: &mut BinTranscript) -> Result<(SelfShoutProof, Vec<Claim>), SelfShoutError> {
        let (tau_j, tau_i) = self.bind(table.layout, t)?;
        let arena = table.segment(self.arena_seg);
        let q = table.segment(self.query_seg);
        let (cv, n, d, vbv) = (self.cv(), 1usize << self.log_n, self.d(), self.val_bit_vars);
        let (et_j, et_i) = (eq_table(&tau_j), eq_table(&tau_i));

        let mut read = BinExt::ZERO;
        for i in 0..n {
            let row_dot = (0..self.vals()).filter(|&j| bit(q, (i << cv) | j)).fold(BinExt::ZERO, |acc, j| acc ^ et_j[j]);
            read ^= et_i[i] * row_dot;
        }
        t.absorb_ext(LABEL_READ, &[read]);

        let t_tau: Vec<BinExt> = (0..1usize << self.log_k)
            .map(|k| (0..self.vals()).filter(|&j| bit(arena, (k << vbv) | j)).fold(BinExt::ZERO, |acc, j| acc ^ et_j[j]))
            .collect();
        let mut e = vec![BinExt::ZERO; 1 << self.log_k];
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
        let mut k_rounds = Vec::with_capacity(self.log_k);
        let (r_k, fin) =
            prove_multivariate_with(vec![t_tau, e], 2, |v: &[BinExt]| v[0] * v[1], transcript_channel(t, LABEL_K, &mut k_rounds));
        let (t_val, e_val) = (fin[0], fin[1]);
        t.absorb_ext(LABEL_K_FINALS, &[t_val, e_val]);

        let mut tables = vec![et_i.clone()];
        for m in 0..d {
            let (cols, c) = self.digit_weights(&r_k, m);
            tables.push(
                (0..n)
                    .map(|i| cols.iter().filter(|&&(col, _)| bit(q, (i << cv) | col)).fold(c, |acc, &(_, wt)| acc ^ wt))
                    .collect(),
            );
        }
        let mut prod_rounds = Vec::with_capacity(self.log_n);
        let (r_i, fin) = prove_multivariate_with(
            tables,
            d + 1,
            |v: &[BinExt]| v.iter().copied().fold(BinExt::ONE, |acc, x| acc * x),
            transcript_channel(t, LABEL_PROD, &mut prod_rounds),
        );
        let prod_finals = fin[1..].to_vec();
        t.absorb_ext(LABEL_PROD_FINALS, &prod_finals);

        let (one_hot, z) = if self.base == ShoutDigitBase::Base4 {
            let dv = self.digit_vars();
            let (tau_m, tau_i2, beta) = (t.challenge_exts(dv), t.challenge_exts(self.log_n), t.challenge_ext());
            let (et_m, et_i2) = (eq_table(&tau_m), eq_table(&tau_i2));
            let size = 1usize << (dv + self.log_n);
            let mut tables = vec![vec![BinExt::ZERO; size]; 7];
            for i in 0..n {
                for m in 0..d {
                    let idx = (i << dv) | m;
                    tables[0][idx] = et_i2[i] * et_m[m];
                    for c in 0..6 {
                        tables[1 + c][idx] = BinExt::from_bit(bit(q, (i << cv) | self.one_hot_col(c, m)));
                    }
                }
            }
            let mut rounds = Vec::with_capacity(dv + self.log_n);
            let (zp, fin) = prove_multivariate_with(
                tables,
                3,
                move |v: &[BinExt]| v[0] * one_hot_poly(&v[1..], beta),
                transcript_channel(t, LABEL_OH, &mut rounds),
            );
            let finals: [BinExt; 6] = core::array::from_fn(|c| fin[1 + c]);
            t.absorb_ext(LABEL_OH_FINALS, &finals);
            (Some((rounds, finals)), Some((zp[..dv].to_vec(), zp[dv..].to_vec())))
        } else {
            (None, None)
        };

        let gamma = t.challenge_ext();
        let plan = LinearPlan { tau_j: tau_j.clone(), tau_i, r_k: r_k.clone(), r_i, z, gamma };
        let target = self.target(&plan, read, &prod_finals, one_hot.as_ref().map(|(_, f)| f));
        let w = self.weight_table(&plan);
        let bits: Vec<BinExt> = (0..1usize << self.qv()).map(|x| BinExt::from_bit(bit(q, x))).collect();
        debug_assert_eq!(w.iter().zip(&bits).fold(BinExt::ZERO, |acc, (&x, &y)| acc ^ (x * y)), target);
        let mut lin_rounds = Vec::with_capacity(self.qv());
        let (rho, fin) =
            prove_multivariate_with(vec![w, bits], 2, |v: &[BinExt]| v[0] * v[1], transcript_channel(t, LABEL_LIN, &mut lin_rounds));
        let value = fin[1];
        t.absorb_ext(LABEL_VALUE, &[value]);

        let claims =
            vec![self.arena_claim(table.layout, &tau_j, &r_k, t_val), (table.layout.lift(self.query_seg, &rho), value)];
        Ok((SelfShoutProof { read, k_rounds, t_val, e_val, prod_rounds, prod_finals, one_hot, lin_rounds, value }, claims))
    }
}

impl CoVerifier for SelfShoutCo {
    type Proof = SelfShoutProof;
    type Error = SelfShoutError;

    fn verify(&self, layout: &Layout, proof: &SelfShoutProof, t: &mut BinTranscript) -> Result<Vec<Claim>, SelfShoutError> {
        let (tau_j, tau_i) = self.bind(layout, t)?;
        let d = self.d();
        if proof.prod_finals.len() != d || proof.one_hot.is_some() != (self.base == ShoutDigitBase::Base4) {
            return Err(SelfShoutError::ProofShape);
        }
        t.absorb_ext(LABEL_READ, &[proof.read]);

        let (r_k, reduced) =
            verify_rounds(t, LABEL_K, proof.read, &proof.k_rounds, self.log_k, 2).ok_or(SelfShoutError::ProofShape)?;
        if reduced != proof.t_val * proof.e_val {
            return Err(SelfShoutError::KFinal);
        }
        t.absorb_ext(LABEL_K_FINALS, &[proof.t_val, proof.e_val]);

        let (r_i, reduced) = verify_rounds(t, LABEL_PROD, proof.e_val, &proof.prod_rounds, self.log_n, d + 1)
            .ok_or(SelfShoutError::ProofShape)?;
        if reduced != eq_eval(&tau_i, &r_i) * proof.prod_finals.iter().copied().fold(BinExt::ONE, |acc, x| acc * x) {
            return Err(SelfShoutError::ProdFinal);
        }
        t.absorb_ext(LABEL_PROD_FINALS, &proof.prod_finals);

        let z = match &proof.one_hot {
            Some((rounds, finals)) => {
                let dv = self.digit_vars();
                let (tau_m, tau_i2, beta) = (t.challenge_exts(dv), t.challenge_exts(self.log_n), t.challenge_ext());
                let (zp, reduced) =
                    verify_rounds(t, LABEL_OH, BinExt::ZERO, rounds, dv + self.log_n, 3).ok_or(SelfShoutError::ProofShape)?;
                let (z_m, z_i) = (&zp[..dv], &zp[dv..]);
                let e_oh = self.digit_dot(&tau_m, z_m) * eq_eval(&tau_i2, z_i);
                if reduced != e_oh * one_hot_poly(finals, beta) {
                    return Err(SelfShoutError::OneHotFinal);
                }
                t.absorb_ext(LABEL_OH_FINALS, finals);
                Some((z_m.to_vec(), z_i.to_vec()))
            }
            None => None,
        };

        let gamma = t.challenge_ext();
        let plan = LinearPlan { tau_j: tau_j.clone(), tau_i, r_k: r_k.clone(), r_i, z, gamma };
        let target = self.target(&plan, proof.read, &proof.prod_finals, proof.one_hot.as_ref().map(|(_, f)| f));
        let (rho, reduced) =
            verify_rounds(t, LABEL_LIN, target, &proof.lin_rounds, self.qv(), 2).ok_or(SelfShoutError::ProofShape)?;
        t.absorb_ext(LABEL_VALUE, &[proof.value]);
        if reduced != self.weight_eval(&plan, &rho) * proof.value {
            return Err(SelfShoutError::LinearFinal);
        }
        Ok(vec![self.arena_claim(layout, &tau_j, &r_k, proof.t_val), (layout.lift(self.query_seg, &rho), proof.value)])
    }
}

// ------------------------------------------------------------------------------------------------
// Hiding Zero-Knowledge SelfShout coprocessor (`SelfShoutZkCo`)
// ------------------------------------------------------------------------------------------------

/// Zero-knowledge proof emitted by [`SelfShoutZkCo`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SelfShoutZkProof {
    /// Blinded read claim `v_hat = pad_scale * val~(tau_j, tau_w, tau_i) ^ R_read`.
    pub v_hat: BinExt,
    pub k_sumcheck: ZkSumcheckProof,
    /// Blinded arena segment evaluation `arena_seg~(tau_j || tau_w || r_k || tau_pad || [r_kb0])`.
    pub t_val: BinExt,
    /// Blinded query-frequency evaluation `E_ext~(r_k, r_kb0, r_kb1)`.
    pub e_val: BinExt,
    pub prod_sumcheck: ZkSumcheckProof,
    /// Blinded digit evaluations `[R_0~(r_i, r_rb), ..., R_{d-1}~(r_i, r_rb)]`.
    pub prod_finals: Vec<BinExt>,
    /// Present iff `base == ShoutDigitBase::Base4`.
    pub one_hot: Option<(ZkSumcheckProof, [BinExt; 6])>,
    pub linear: ZkSumcheckProof,
    /// Blinded query segment evaluation `query_seg~(rho_q)`.
    pub query_val: BinExt,
}

impl SelfShoutZkProof {
    pub fn byte_len(&self) -> usize {
        let oh = self.one_hot.as_ref().map_or(0, |(sc, _)| sc.byte_len() + 6 * BIN_EXT_BYTES);
        self.k_sumcheck.byte_len()
            + self.prod_sumcheck.byte_len()
            + oh
            + self.linear.byte_len()
            + BIN_EXT_BYTES * (4 + self.prod_finals.len())
    }
}

/// Zero-knowledge write-once arena lookup coprocessor (`ZkCoProver` / `ZkCoVerifier` over [`ZkBits`])
/// with shared-address multi-word tuple batching (`tuple_words >= 1`).
///
/// For a table of `2^log_k` entries each holding `W = tuple_words` words of `2^val_bit_vars` bits,
/// all `W` value components of every query share ONE address commitment, ONE `k`-sumcheck, ONE
/// product sumcheck, and ONE `Base4` 1-hotness/address-binding zerocheck. The `W` value words are
/// folded across the tuple index by a Fiat-Shamir `GF(2^320)` multilinear challenge `tau_w` of
/// length `wv = ceil(log2 W)` (soundness error `<= wv / 2^320 <= (W - 1) / 2^320`), keeping the
/// arena evaluation a single direct multilinear claim with zero extra sumcheck rounds.
///
/// Both `arena_seg` and `query_seg` carry dedicated `b = 1` blinding halves, so both returned
/// [`ZkClaim`]s use [`Blinding::Segment`] without sharing blinding regions:
/// * `arena_seg` (`arena_data_vars + 1` bits, `arena_data_vars >= 10`): `b = 0` holds the committed
///   write-once arena `T[k, w, j]` at `(((k << wv) | w) << val_bit_vars) | j`, `b = 1` holds
///   `>= 1024` uniform random bits hiding `t_val` and the arena [`Blinding::Segment`] claim.
/// * `query_seg` (`query_data_vars + 1` bits): `b = 0` holds the `N = 2^log_n` query rows (each
///   holding `W * 2^val_bit_vars` value bits followed by shared digit indicators and address bits),
///   `b = 1` low half holds `(8 + d)` uniform 320-bit blinding elements (`R_read`, `R_ek`, `R_prod`,
///   `R_oh`), and `b = 1` high half holds `>= 1024` untouched uniform random bits hiding `query_val`
///   and the query [`Blinding::Segment`] claim.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SelfShoutZkCo {
    pub arena_seg: SegId,
    pub query_seg: SegId,
    pub log_k: usize,
    pub log_n: usize,
    pub val_bit_vars: usize,
    pub tuple_words: usize,
    pub base: ShoutDigitBase,
}

struct ZkProd2Oracle {
    a: Vec<BinExt>,
    b: Vec<BinExt>,
}

impl RoundOracle for ZkProd2Oracle {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        debug_assert_eq!(degree, 2);
        let half = self.a.len() / 2;
        let (mut s0, mut s1, mut s2) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
        for k in 0..half {
            let (a0, a1) = (self.a[2 * k], self.a[2 * k + 1]);
            let (b0, b1) = (self.b[2 * k], self.b[2 * k + 1]);
            s0 ^= a0 * b0;
            s1 ^= a1 * b1;
            s2 ^= (a0 ^ (a0 ^ a1).mul_node(2)) * (b0 ^ (b0 ^ b1).mul_node(2));
        }
        vec![s0, s1, s2]
    }

    fn bind(&mut self, r: BinExt) {
        self.a = fold(&self.a, r);
        self.b = fold(&self.b, r);
    }
}

/// Rows per piece of [`LinWeights`].
const LIN_PIECE: usize = 1 << 12;

/// The final linear reduction's weight table over the query segment as word entries
/// ([`crate::bit_stream`]): each of a few row profiles (over the `2^cv` columns of a row) weighted
/// per row `i < n`, plus explicit words of the blinding half (the blinding slots).
struct LinWeights {
    profiles: Vec<[BinExt; 64]>,
    cv: usize,
    n: usize,
    /// Per row profile: its per-row coefficients and the profile id of each word of a row
    /// (`cv >= 6`) or of each row offset inside a word (`cv < 6`), `None` where it is zero.
    rows: Vec<(Vec<BinExt>, Vec<Option<usize>>)>,
    /// `(word, profile)` of the blinding-half words, coefficient one.
    extra: Vec<(usize, usize)>,
}

impl LinWeights {
    fn new(
        cv: usize,
        n: usize,
        row_profiles: Vec<(Vec<BinExt>, Vec<BinExt>)>,
        blind_words: std::collections::BTreeMap<usize, [BinExt; 64]>,
    ) -> Self {
        let mut profiles = Vec::new();
        let mut push = |p: [BinExt; 64]| -> Option<usize> {
            if p.iter().all(|&x| x == BinExt::ZERO) {
                return None;
            }
            profiles.push(p);
            Some(profiles.len() - 1)
        };
        let mut rows = Vec::with_capacity(row_profiles.len());
        for (prof, coeffs) in row_profiles {
            debug_assert_eq!(prof.len(), 1 << cv);
            let pids = if cv >= 6 {
                prof.chunks_exact(64).map(|w| push(w.try_into().expect("64 columns"))).collect()
            } else {
                (0..64 >> cv)
                    .map(|off| {
                        let mut p = [BinExt::ZERO; 64];
                        p[off << cv..(off + 1) << cv].copy_from_slice(&prof);
                        push(p)
                    })
                    .collect()
            };
            rows.push((coeffs, pids));
        }
        let extra = blind_words.into_iter().filter_map(|(w, p)| push(p).map(|pid| (w, pid))).collect();
        Self { profiles, cv, n, rows, extra }
    }
}

impl crate::bit_stream::WordWeights for LinWeights {
    fn profiles(&self) -> &[[BinExt; 64]] {
        &self.profiles
    }

    fn pieces(&self) -> usize {
        self.n.div_ceil(LIN_PIECE) + 1
    }

    fn visit(&self, piece: usize, mut f: impl FnMut(usize, usize, BinExt)) {
        let row_pieces = self.n.div_ceil(LIN_PIECE);
        if piece == row_pieces {
            for &(w, pid) in &self.extra {
                f(w, pid, BinExt::ONE);
            }
            return;
        }
        let range = crate::bit_stream::piece_range(piece, LIN_PIECE, self.n);
        if self.cv >= 6 {
            let shift = self.cv - 6;
            // Visit consecutive rows per `(row_group, word_offset)` so identical `pid`s run in
            // contiguous streaks for 8-wide GFNI batching in `WordStreamOracle`.
            for (coeffs, pids) in &self.rows {
                for (wi, pid) in pids.iter().enumerate() {
                    if let Some(pid) = *pid {
                        for i in range.clone() {
                            f((i << shift) + wi, pid, coeffs[i]);
                        }
                    }
                }
            }
        } else {
            let shift = 6 - self.cv;
            let mask = (1 << shift) - 1;
            for (coeffs, pids) in &self.rows {
                for i in range.clone() {
                    if let Some(pid) = pids[i & mask] {
                        f(i >> shift, pid, coeffs[i]);
                    }
                }
            }
        }
    }
}

struct ZkMultiProdOracle {
    e: Vec<BinExt>,
    factors: Vec<Vec<BinExt>>,
}

impl RoundOracle for ZkMultiProdOracle {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        debug_assert_eq!(degree, self.factors.len() + 1);
        let half = self.e.len() / 2;
        let e = &self.e;
        let factors = &self.factors;
        par::fold_range(
            half,
            256,
            || vec![BinExt::ZERO; degree + 1],
            |mut sums, k| {
                let (e0, e1) = (e[2 * k], e[2 * k + 1]);
                if e0 == BinExt::ZERO && e1 == BinExt::ZERO {
                    return sums;
                }
                let de = e0 ^ e1;
                for (ni, slot) in sums.iter_mut().enumerate() {
                    let mut prod = if ni == 0 {
                        e0
                    } else if ni == 1 {
                        e1
                    } else {
                        e0 ^ de.mul_node(ni as u64)
                    };
                    for f in factors {
                        let (f0, f1) = (f[2 * k], f[2 * k + 1]);
                        let val = if ni == 0 {
                            f0
                        } else if ni == 1 {
                            f1
                        } else {
                            f0 ^ (f0 ^ f1).mul_node(ni as u64)
                        };
                        prod *= val;
                    }
                    *slot ^= prod;
                }
                sums
            },
            |mut a, b| {
                for (x, y) in a.iter_mut().zip(b) {
                    *x ^= y;
                }
                a
            },
        )
    }

    fn bind(&mut self, r: BinExt) {
        self.e = fold(&self.e, r);
        for f in &mut self.factors {
            *f = fold(f, r);
        }
    }
}

struct ZkOneHotOracle {
    e: Vec<BinExt>,
    v: [Vec<BinExt>; 6],
    beta: BinExt,
}

impl RoundOracle for ZkOneHotOracle {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        debug_assert_eq!(degree, 3);
        let half = self.e.len() / 2;
        let e = &self.e;
        let v = &self.v;
        let beta = self.beta;
        let [s0, s1, s2, s3] = par::fold_range(
            half,
            256,
            || [BinExt::ZERO; 4],
            |mut acc, k| {
                let (e0, e1) = (e[2 * k], e[2 * k + 1]);
                if e0 == BinExt::ZERO && e1 == BinExt::ZERO {
                    return acc;
                }
                let p0: [BinExt; 6] = core::array::from_fn(|c| v[c][2 * k]);
                let p1: [BinExt; 6] = core::array::from_fn(|c| v[c][2 * k + 1]);
                let dp: [BinExt; 6] = core::array::from_fn(|c| p0[c] ^ p1[c]);
                let p2: [BinExt; 6] = core::array::from_fn(|c| p0[c] ^ dp[c].mul_node(2));
                let p3: [BinExt; 6] = core::array::from_fn(|c| p2[c] ^ dp[c]);
                let de = e0 ^ e1;
                let e2 = e0 ^ de.mul_node(2);
                let e3 = e2 ^ de;
                acc[0] ^= e0 * one_hot_poly(&p0, beta);
                acc[1] ^= e1 * one_hot_poly(&p1, beta);
                acc[2] ^= e2 * one_hot_poly(&p2, beta);
                acc[3] ^= e3 * one_hot_poly(&p3, beta);
                acc
            },
            |a, b| [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3]],
        );
        vec![s0, s1, s2, s3]
    }

    fn bind(&mut self, r: BinExt) {
        self.e = fold(&self.e, r);
        for col in &mut self.v {
            *col = fold(col, r);
        }
    }
}

impl SelfShoutZkCo {
    /// Multilinear tuple-index coordinate count `ceil(log2 tuple_words)` (`0` when `tuple_words == 1`).
    pub fn tuple_word_vars(tuple_words: usize) -> usize {
        assert!(tuple_words >= 1, "tuple_words must be >= 1");
        tuple_words.next_power_of_two().trailing_zeros() as usize
    }

    /// Column variables of one query row for a `tuple_words`-wide tuple lookup.
    pub fn tuple_col_vars(log_k: usize, val_bit_vars: usize, tuple_words: usize, base: ShoutDigitBase) -> usize {
        assert!(tuple_words >= 1, "tuple_words must be >= 1");
        let d = SelfShoutCo::digits(log_k, base);
        let cols = tuple_words * (1usize << val_bit_vars)
            + match base {
                ShoutDigitBase::Base4 => 6 * d,
                ShoutDigitBase::Base2 => d,
            };
        cols.next_power_of_two().trailing_zeros() as usize
    }

    /// Data variables of `arena_seg` (`>= 10` so the `b = 1` blinding half holds `>= 1024` bits)
    /// for a `tuple_words`-wide table.
    pub fn tuple_arena_data_vars(log_k: usize, val_bit_vars: usize, tuple_words: usize) -> usize {
        (log_k + Self::tuple_word_vars(tuple_words) + val_bit_vars).max(MIN_ARENA_ZK_DATA_VARS)
    }

    /// Total bit variables of `arena_seg` (`tuple_arena_data_vars + 1`) for a `tuple_words`-wide table.
    pub fn tuple_arena_vars(log_k: usize, val_bit_vars: usize, tuple_words: usize) -> usize {
        Self::tuple_arena_data_vars(log_k, val_bit_vars, tuple_words) + 1
    }

    /// Data variables of `query_seg` for a `tuple_words`-wide table, ensuring the low half of `b = 1`
    /// fits `(8 + d)` 320-bit blinding elements and the high half holds `>= 1024` untouched bits.
    pub fn tuple_query_data_vars(
        log_k: usize,
        log_n: usize,
        val_bit_vars: usize,
        tuple_words: usize,
        base: ShoutDigitBase,
    ) -> usize {
        let d = SelfShoutCo::digits(log_k, base);
        let cv = Self::tuple_col_vars(log_k, val_bit_vars, tuple_words, base);
        let min_half_bits = ((8 + d) * BLIND_ELEM_BITS).max(1024);
        let min_dv = (min_half_bits.next_power_of_two().trailing_zeros() as usize) + 1;
        (cv + log_n.max(1)).max(min_dv)
    }

    /// Total bit variables of `query_seg` (`tuple_query_data_vars + 1`) for a `tuple_words`-wide table.
    pub fn tuple_query_vars(
        log_k: usize,
        log_n: usize,
        val_bit_vars: usize,
        tuple_words: usize,
        base: ShoutDigitBase,
    ) -> usize {
        Self::tuple_query_data_vars(log_k, log_n, val_bit_vars, tuple_words, base) + 1
    }

    /// Data variables of `arena_seg` for a single-word (`tuple_words = 1`) table.
    pub fn arena_data_vars(log_k: usize, val_bit_vars: usize) -> usize {
        Self::tuple_arena_data_vars(log_k, val_bit_vars, 1)
    }

    /// Total bit variables of `arena_seg` for a single-word (`tuple_words = 1`) table.
    pub fn arena_vars(log_k: usize, val_bit_vars: usize) -> usize {
        Self::tuple_arena_vars(log_k, val_bit_vars, 1)
    }

    /// Data variables of `query_seg` for a single-word (`tuple_words = 1`) table.
    pub fn query_data_vars(log_k: usize, log_n: usize, val_bit_vars: usize, base: ShoutDigitBase) -> usize {
        Self::tuple_query_data_vars(log_k, log_n, val_bit_vars, 1, base)
    }

    /// Total bit variables of `query_seg` for a single-word (`tuple_words = 1`) table.
    pub fn query_vars(log_k: usize, log_n: usize, val_bit_vars: usize, base: ShoutDigitBase) -> usize {
        Self::tuple_query_vars(log_k, log_n, val_bit_vars, 1, base)
    }

    /// Construct a single-word (`tuple_words = 1`) zero-knowledge SelfShout coprocessor.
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

    /// Construct a shared-address `tuple_words`-wide zero-knowledge SelfShout coprocessor.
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
        SelfShoutCo::digits(self.log_k, self.base)
    }

    fn wv(&self) -> usize {
        Self::tuple_word_vars(self.tuple_words)
    }

    fn cv(&self) -> usize {
        Self::tuple_col_vars(self.log_k, self.val_bit_vars, self.tuple_words, self.base)
    }

    fn adv(&self) -> usize {
        Self::tuple_arena_data_vars(self.log_k, self.val_bit_vars, self.tuple_words)
    }

    fn pad_arena_vars(&self) -> usize {
        self.adv() - (self.log_k + self.wv() + self.val_bit_vars)
    }

    fn qdv(&self) -> usize {
        Self::tuple_query_data_vars(self.log_k, self.log_n, self.val_bit_vars, self.tuple_words, self.base)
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

    fn one_hot_col(&self, c: usize, m: usize) -> usize {
        if c < 4 { self.ind_col(m, c) } else { self.addr_col(2 * m + (c - 4)) }
    }

    /// Global bit position of bit `j` of tuple component `w` of arena entry `k`.
    pub fn tuple_arena_bit_position(&self, layout: &Layout, k: usize, w: usize, j: usize) -> usize {
        assert!(k < 1 << self.log_k && w < self.tuple_words && j < self.vals());
        layout.position(self.arena_seg, (((k << self.wv()) | w) << self.val_bit_vars) | j)
    }

    /// Global bit position of bit `j` of tuple component `w` of query `i`.
    pub fn tuple_val_bit_position(&self, layout: &Layout, i: usize, w: usize, j: usize) -> usize {
        assert!(i < 1 << self.log_n && w < self.tuple_words && j < self.vals());
        layout.position(self.query_seg, (i << self.cv()) | (w << self.val_bit_vars) | j)
    }

    pub fn arena_bit_position(&self, layout: &Layout, k: usize, j: usize) -> usize {
        self.tuple_arena_bit_position(layout, k, 0, j)
    }

    pub fn val_bit_position(&self, layout: &Layout, i: usize, j: usize) -> usize {
        self.tuple_val_bit_position(layout, i, 0, j)
    }

    pub fn addr_bit_position(&self, layout: &Layout, i: usize, b: usize) -> usize {
        assert!(i < 1 << self.log_n && b < self.log_k);
        layout.position(self.query_seg, (i << self.cv()) | self.addr_col(b))
    }

    pub fn indicator_bit_position(&self, layout: &Layout, i: usize, m: usize, u: usize) -> usize {
        assert!(i < 1 << self.log_n && m < self.d() && u < 4 && self.base == ShoutDigitBase::Base4);
        layout.position(self.query_seg, (i << self.cv()) | self.ind_col(m, u))
    }

    /// Write single-word arena `entries` (`tuple_words == 1`) into `b = 0` of `arena_seg` and
    /// uniform blinding bits into `b = 1`.
    pub fn fill_arena(&self, layout: &Layout, entries: &[u64], words: &mut [u64], rng: &mut XofRng) {
        assert_eq!(self.tuple_words, 1, "use fill_tuple_arena when tuple_words > 1");
        self.fill_tuple_arena(layout, entries, words, rng);
    }

    /// Write row-major tuple arena `entries` (`2^log_k * tuple_words` words, entry `(k, w)` at
    /// `entries[k * tuple_words + w]`) into `b = 0` of `arena_seg` and uniform blinding bits into `b = 1`.
    pub fn fill_tuple_arena(&self, layout: &Layout, entries: &[u64], words: &mut [u64], rng: &mut XofRng) {
        let k_size = 1usize << self.log_k;
        let tw = self.tuple_words;
        assert_eq!(entries.len(), k_size * tw);
        let range = layout.word_range(self.arena_seg);
        let half_words = 1usize << (self.adv() - 6);
        assert_eq!(range.len(), 2 * half_words);
        let seg = &mut words[range];
        seg[..half_words].fill(0);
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
                        set_bit(&mut seg[..half_words], base | j, (e >> j) & 1 == 1);
                    }
                }
            }
        }
        for slot in &mut seg[half_words..] {
            *slot = rng.next_u64();
        }
    }

    /// Write single-word queries `(addr_i, val_i)` (`tuple_words == 1`) into `b = 0` of `query_seg`
    /// and uniform blinding bits into `b = 1`.
    pub fn fill_queries(&self, layout: &Layout, queries: &[(usize, u64)], words: &mut [u64], rng: &mut XofRng) {
        assert_eq!(self.tuple_words, 1, "use fill_tuple_queries when tuple_words > 1");
        let wrapped: Vec<(usize, [u64; 1])> = queries.iter().map(|&(a, v)| (a, [v])).collect();
        self.fill_tuple_queries(layout, &wrapped, words, rng);
    }

    /// Write multi-word tuple queries `(addr_i, vals_i)` (`vals_i.as_ref().len() == tuple_words`)
    /// into `b = 0` of `query_seg` and uniform blinding bits into `b = 1`.
    pub fn fill_tuple_queries<V: AsRef<[u64]>>(
        &self,
        layout: &Layout,
        queries: &[(usize, V)],
        words: &mut [u64],
        rng: &mut XofRng,
    ) {
        assert_eq!(queries.len(), 1 << self.log_n);
        let cv = self.cv();
        let tw = self.tuple_words;
        let range = layout.word_range(self.query_seg);
        let half_words = 1usize << (self.qdv() - 6);
        assert_eq!(range.len(), 2 * half_words);
        let seg = &mut words[range];
        seg[..half_words].fill(0);
        let d = self.d();
        let vbv = self.val_bit_vars;
        let vals = self.vals();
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
                        set_bit(&mut seg[..half_words], base | j, (val >> j) & 1 == 1);
                    }
                }
            }
            for m in 0..d {
                if self.base == ShoutDigitBase::Base4 {
                    set_bit(&mut seg[..half_words], row | self.ind_col(m, (addr >> (2 * m)) & 3), true);
                }
            }
            for b in 0..self.log_k {
                set_bit(&mut seg[..half_words], row | self.addr_col(b), (addr >> b) & 1 == 1);
            }
        }
        for slot in &mut seg[half_words..] {
            *slot = rng.next_u64();
        }
    }

    fn my_mask_degrees(&self) -> Vec<Vec<usize>> {
        let mut out = Vec::with_capacity(4);
        out.push(vec![2; self.log_k + 2]);
        out.push(vec![self.d() + 1; self.log_n + 1]);
        if matches!(self.base, ShoutDigitBase::Base4) {
            out.push(vec![3; self.digit_vars() + self.log_n + 1]);
        }
        out.push(vec![2; self.qdv() + 1]);
        out
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<QuadChallenge, SelfShoutError> {
        self.check(layout)?;
        let base_tag = match self.base {
            ShoutDigitBase::Base4 => 4u8,
            ShoutDigitBase::Base2 => 2u8,
        };
        t.absorb_small(LABEL_ZK, &[base_tag, self.log_k as u8, self.log_n as u8, self.val_bit_vars as u8]);
        t.absorb_word(LABEL_ZK, self.tuple_words as u64);
        t.absorb_word(LABEL_ZK, self.arena_seg.0 as u64);
        t.absorb_word(LABEL_ZK, self.query_seg.0 as u64);
        let tau_j = t.challenge_exts(self.val_bit_vars);
        let tau_w = t.challenge_exts(self.wv());
        let tau_pad = t.challenge_exts(self.pad_arena_vars());
        let tau_i = t.challenge_exts(self.log_n);
        Ok((tau_j, tau_w, tau_pad, tau_i))
    }

    #[allow(clippy::too_many_arguments)]
    fn build_arena_claim(
        &self,
        layout: &Layout,
        tau_j: &[BinExt],
        tau_w: &[BinExt],
        r_k: &[BinExt],
        tau_pad: &[BinExt],
        r_kb0: BinExt,
        t_val: BinExt,
    ) -> ZkClaim {
        let adv = self.adv();
        let mut seg_pt = Vec::with_capacity(adv + 1);
        seg_pt.extend_from_slice(tau_j);
        seg_pt.extend_from_slice(tau_w);
        seg_pt.extend_from_slice(r_k);
        seg_pt.extend_from_slice(tau_pad);
        seg_pt.push(r_kb0);
        let mut point = layout.lift(self.arena_seg, &seg_pt);
        point.push(BinExt::ZERO);
        ZkClaim {
            point,
            value: t_val,
            blind: Blinding::Segment { coord: adv, span: 0..adv },
        }
    }

    fn build_query_claim(&self, layout: &Layout, rho_q: &[BinExt], query_val: BinExt) -> ZkClaim {
        let qdv = self.qdv();
        let mut point = layout.lift(self.query_seg, rho_q);
        point.push(BinExt::ZERO);
        ZkClaim {
            point,
            value: query_val,
            blind: Blinding::Segment { coord: qdv, span: 0..qdv },
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_blinding(
        &self,
        tau_j: &[BinExt],
        tau_w: &[BinExt],
        tau_pad: &[BinExt],
        r_k_full: &[BinExt],
        r_i_full: &[BinExt],
        z_oh: Option<&[BinExt]>,
        rho_q: &[BinExt],
    ) -> Result<(), SelfShoutError> {
        if eq_at_index(tau_pad, 0) == BinExt::ZERO {
            return Err(SelfShoutError::Blinding);
        }
        let r_k = &r_k_full[..self.log_k];
        let r_kb0 = r_k_full[self.log_k];
        let r_kb1 = r_k_full[self.log_k + 1];
        if r_kb0 == BinExt::ZERO
            || r_kb0 == BinExt::ONE
            || r_kb1 == BinExt::ZERO
            || r_kb1 == BinExt::ONE
            || eq_at_index(r_k, 1) == BinExt::ZERO
        {
            return Err(SelfShoutError::Blinding);
        }
        let mut arena_span = Vec::with_capacity(self.adv());
        arena_span.extend_from_slice(tau_j);
        arena_span.extend_from_slice(tau_w);
        arena_span.extend_from_slice(r_k);
        arena_span.extend_from_slice(tau_pad);
        if !eq_spans_gf320(&arena_span) {
            return Err(SelfShoutError::Blinding);
        }
        let r_i = &r_i_full[..self.log_n];
        let r_rb = r_i_full[self.log_n];
        if r_rb == BinExt::ZERO || r_rb == BinExt::ONE || eq_at_index(r_i, 1) == BinExt::ZERO {
            return Err(SelfShoutError::Blinding);
        }
        if let Some(z) = z_oh {
            let dig_v = self.digit_vars();
            let z_m = &z[..dig_v];
            let z_i = &z[dig_v..dig_v + self.log_n];
            let z_ob = z[dig_v + self.log_n];
            if z_ob == BinExt::ZERO || eq_at_index(z_m, 0) == BinExt::ZERO || eq_at_index(z_i, 0) == BinExt::ZERO {
                return Err(SelfShoutError::Blinding);
            }
        }
        let qdv = self.qdv();
        if rho_q[qdv] == BinExt::ZERO || rho_q[qdv - 1] == BinExt::ZERO || !eq_spans_gf320(&rho_q[..qdv - 1]) {
            return Err(SelfShoutError::Blinding);
        }
        Ok(())
    }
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

impl ZkCoProver for SelfShoutZkCo {
    type Proof = SelfShoutZkProof;
    type Error = SelfShoutError;

    fn mask_degrees(&self, _layout: &Layout) -> Vec<Vec<usize>> {
        self.my_mask_degrees()
    }

    fn prove_zk(
        &self,
        table: &ZkBits<'_>,
        masks: &[Char2Mask],
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<ZkProved<SelfShoutZkProof>, SelfShoutError> {
        let want_masks = if matches!(self.base, ShoutDigitBase::Base4) { 4 } else { 3 };
        if masks.len() != want_masks {
            return Err(SelfShoutError::ProofShape);
        }
        let (tau_j, tau_w, tau_pad, tau_i) = self.bind(table.layout, t)?;
        let pad_scale = eq_at_index(&tau_pad, 0);

        let arena_seg = &table.data_words[table.layout.word_range(self.arena_seg)];
        let arena_half = 1usize << (self.adv() - 6);
        let arena_data = &arena_seg[..arena_half];
        let arena_blind = &arena_seg[arena_half..2 * arena_half];

        let query_seg = &table.data_words[table.layout.word_range(self.query_seg)];
        let qdv = self.qdv();
        let query_half = 1usize << (qdv - 6);
        let query_data = &query_seg[..query_half];
        let query_blind = &query_seg[query_half..2 * query_half];

        let (cv, n, d, vbv, vals) = (self.cv(), 1usize << self.log_n, self.d(), self.val_bit_vars, self.vals());
        let (tw, wv) = (self.tuple_words, self.wv());
        let w_slots = 1usize << wv;
        let et_j = eq_table(&tau_j);
        let et_w = eq_table(&tau_w);
        let et_i = eq_table(&tau_i);

        let r_read = read_blind_elem(query_blind, 0);
        let r_ek = read_blind_elem(query_blind, 1);
        let r_prod: Vec<BinExt> = (0..d).map(|m| read_blind_elem(query_blind, 2 + m)).collect();
        let r_oh: [BinExt; 6] = core::array::from_fn(|c| read_blind_elem(query_blind, 2 + d + c));

        // Step 1: Blinded read claim `v_hat = pad_scale * val~(tau_j, tau_w, tau_i) ^ R_read`.
        let mut val_claim = BinExt::ZERO;
        if vbv == 6 {
            for i in 0..n {
                let row_word = (i << cv) >> 6;
                let mut row_dot = BinExt::ZERO;
                for w in 0..tw {
                    let word = query_data[row_word + w];
                    if word != 0 {
                        row_dot ^= et_w[w] * word_bit_dot(word, &et_j);
                    }
                }
                val_claim ^= et_i[i] * row_dot;
            }
        } else {
            for i in 0..n {
                let row_base = i << cv;
                let mut row_dot = BinExt::ZERO;
                for w in 0..tw {
                    let w_base = row_base | (w << vbv);
                    let mut dot = BinExt::ZERO;
                    for j in 0..vals {
                        if bit(query_data, w_base | j) {
                            dot ^= et_j[j];
                        }
                    }
                    row_dot ^= et_w[w] * dot;
                }
                val_claim ^= et_i[i] * row_dot;
            }
        }
        let v_hat = (pad_scale * val_claim) ^ r_read;
        t.absorb_ext(LABEL_ZK_VHAT, &[v_hat]);

        // Step 2: `k`-sumcheck over `(k: log_k, kb0: 1, kb1: 1)` (`log_k + 2` vars, degree 2).
        let k_size = 1usize << self.log_k;
        let mut a_k = vec![BinExt::ZERO; 4 * k_size];
        let mut b_k = vec![BinExt::ZERO; 4 * k_size];

        // `(kb0 = 0, kb1 = 0)`: `pad_scale * T~(tau_j, tau_w, k)` paired with `E(k)`.
        if vbv == 6 {
            for k in 0..k_size {
                let k_word = k << wv;
                let mut k_dot = BinExt::ZERO;
                for w in 0..tw {
                    let word = arena_data[k_word | w];
                    if word != 0 {
                        k_dot ^= et_w[w] * word_bit_dot(word, &et_j);
                    }
                }
                a_k[k] = pad_scale * k_dot;
            }
        } else {
            for k in 0..k_size {
                let k_off = k << (wv + vbv);
                let mut k_dot = BinExt::ZERO;
                for w in 0..tw {
                    let w_off = k_off | (w << vbv);
                    let mut dot = BinExt::ZERO;
                    for j in 0..vals {
                        if bit(arena_data, w_off | j) {
                            dot ^= et_j[j];
                        }
                    }
                    k_dot ^= et_w[w] * dot;
                }
                a_k[k] = pad_scale * k_dot;
            }
        }
        for i in 0..n {
            let mut addrs = vec![0usize];
            for m in 0..d {
                let active: Vec<usize> = match self.base {
                    ShoutDigitBase::Base4 => (0..4).filter(|&u| bit(query_data, (i << cv) | self.ind_col(m, u))).collect(),
                    ShoutDigitBase::Base2 => vec![bit(query_data, (i << cv) | self.ind_col(m, 0)) as usize],
                };
                let shift = if self.base == ShoutDigitBase::Base4 { 2 * m } else { m };
                addrs = addrs.iter().flat_map(|&a| active.iter().map(move |&u| a | (u << shift))).collect();
            }
            for a in addrs {
                b_k[a] ^= et_i[i];
            }
        }

        // `(kb0 = 1, kb1 = 0)`: `B_arena~(tau_j, tau_w, k, tau_pad)` paired with `0` (blinds `t_val`).
        let pad_count = 1usize << self.pad_arena_vars();
        let et_pad = eq_table(&tau_pad);
        if vbv == 6 {
            for p in 0..pad_count {
                let ep = et_pad[p];
                let p_word = p << (self.log_k + wv);
                for k in 0..k_size {
                    let k_word = p_word | (k << wv);
                    let mut k_dot = BinExt::ZERO;
                    for w in 0..w_slots {
                        let word = arena_blind[k_word | w];
                        if word != 0 {
                            k_dot ^= et_w[w] * word_bit_dot(word, &et_j);
                        }
                    }
                    a_k[k_size + k] ^= ep * k_dot;
                }
            }
        } else {
            for p in 0..pad_count {
                let ep = et_pad[p];
                let p_off = p << (self.log_k + wv + vbv);
                for k in 0..k_size {
                    let k_off = p_off | (k << (wv + vbv));
                    let mut k_dot = BinExt::ZERO;
                    for w in 0..w_slots {
                        let w_off = k_off | (w << vbv);
                        let mut dot = BinExt::ZERO;
                        for j in 0..vals {
                            if bit(arena_blind, w_off | j) {
                                dot ^= et_j[j];
                            }
                        }
                        k_dot ^= et_w[w] * dot;
                    }
                    a_k[k_size + k] ^= ep * k_dot;
                }
            }
        }

        // `(kb0 = 0, kb1 = 1)`: `A(0) = 1`, `B(0) = R_read`, `B(1) = R_ek` (blinds `v_hat` and `e_val`).
        a_k[2 * k_size] = BinExt::ONE;
        b_k[2 * k_size] = r_read;
        b_k[2 * k_size + 1] = r_ek;

        let mut k_oracle = ZkProd2Oracle { a: a_k, b: b_k };
        let k_deg = vec![2; self.log_k + 2];
        let (k_sumcheck, r_k_full) = zk_sumcheck::prove(v_hat, &mut k_oracle, &k_deg, &masks[0], LABEL_ZK_K, t);
        let r_k = &r_k_full[..self.log_k];
        let r_kb0 = r_k_full[self.log_k];
        let r_kb1 = r_k_full[self.log_k + 1];

        let mut arena_pt = Vec::with_capacity(self.adv() + 1);
        arena_pt.extend_from_slice(&tau_j);
        arena_pt.extend_from_slice(&tau_w);
        arena_pt.extend_from_slice(r_k);
        arena_pt.extend_from_slice(&tau_pad);
        arena_pt.push(r_kb0);
        let t_val = mle_eval_bits(arena_seg, &arena_pt);
        let e_val = k_oracle.b[0];
        let eq_rk0 = eq_at_index(r_k, 0);
        let eq_rk1 = eq_at_index(r_k, 1);
        debug_assert_eq!(
            k_oracle.a[0],
            ((BinExt::ONE ^ r_kb1) * t_val) ^ (r_kb1 * (BinExt::ONE ^ r_kb0) * eq_rk0)
        );
        t.absorb_ext(LABEL_ZK_K_FINALS, &[t_val, e_val]);

        // Step 3: `i`-product sumcheck (`log_n + 1` vars, degree `d + 1`).
        let scale_k0 = (BinExt::ONE ^ r_kb0) * (BinExt::ONE ^ r_kb1);
        let scale_k1 = (BinExt::ONE ^ r_kb0) * r_kb1;
        let mut e_prod = vec![BinExt::ZERO; 2 * n];
        for i in 0..n {
            e_prod[i] = scale_k0 * et_i[i];
        }
        e_prod[n] = scale_k1;

        let mut factors = vec![vec![BinExt::ZERO; 2 * n]; d];
        let mut digit_eqs: Vec<[BinExt; 4]> = Vec::with_capacity(d);
        for m in 0..d {
            match self.base {
                ShoutDigitBase::Base4 => {
                    let eq_m = eq_table(&r_k[2 * m..2 * m + 2]);
                    digit_eqs.push([eq_m[0], eq_m[1], eq_m[2], eq_m[3]]);
                    for i in 0..n {
                        let row_base = i << cv;
                        let mut acc = BinExt::ZERO;
                        for u in 0..4 {
                            if bit(query_data, row_base | self.ind_col(m, u)) {
                                acc ^= eq_m[u];
                            }
                        }
                        factors[m][i] = acc;
                    }
                }
                ShoutDigitBase::Base2 => {
                    let c0 = BinExt::ONE ^ r_k[m];
                    digit_eqs.push([c0, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO]);
                    for i in 0..n {
                        let b = bit(query_data, (i << cv) | self.ind_col(m, 0));
                        factors[m][i] = c0 ^ BinExt::from_bit(b);
                    }
                }
            }
            factors[m][n] = if m == 0 { (eq_rk0 * r_read) ^ (eq_rk1 * r_ek) } else { BinExt::ONE };
            factors[m][n + 1] = r_prod[m];
        }

        let mut prod_oracle = ZkMultiProdOracle { e: e_prod, factors };
        let prod_deg = vec![d + 1; self.log_n + 1];
        let (prod_sumcheck, r_i_full) =
            zk_sumcheck::prove(e_val, &mut prod_oracle, &prod_deg, &masks[1], LABEL_ZK_PROD, t);
        let prod_finals: Vec<BinExt> = prod_oracle.factors.iter().map(|f| f[0]).collect();
        t.absorb_ext(LABEL_ZK_PROD_FINALS, &prod_finals);

        // Step 4 (`Base4` only): masked char-2 1-hotness + address binding zerocheck.
        let (one_hot, z_oh_opt) = if matches!(self.base, ShoutDigitBase::Base4) {
            let dig_v = self.digit_vars();
            let tau_m = t.challenge_exts(dig_v);
            let tau_i2 = t.challenge_exts(self.log_n);
            let beta = t.challenge_ext();
            let eq_tm = eq_table(&tau_m);
            let eq_ti2 = eq_table(&tau_i2);
            let oh_half = 1usize << (dig_v + self.log_n);
            let mut e_oh = vec![BinExt::ZERO; 2 * oh_half];
            let mut v_oh: [Vec<BinExt>; 6] = core::array::from_fn(|_| vec![BinExt::ZERO; 2 * oh_half]);
            for i in 0..n {
                let row_base = i << cv;
                let eti = eq_ti2[i];
                for m in 0..d {
                    let idx = (i << dig_v) | m;
                    e_oh[idx] = eti * eq_tm[m];
                    for c in 0..6 {
                        v_oh[c][idx] = BinExt::from_bit(bit(query_data, row_base | self.one_hot_col(c, m)));
                    }
                }
            }
            for c in 0..6 {
                v_oh[c][oh_half] = r_oh[c];
            }
            let mut oh_oracle = ZkOneHotOracle { e: e_oh, v: v_oh, beta };
            let oh_deg = vec![3; dig_v + self.log_n + 1];
            let (oh_sc, z_oh) = zk_sumcheck::prove(BinExt::ZERO, &mut oh_oracle, &oh_deg, &masks[2], LABEL_ZK_OH, t);
            let oh_finals: [BinExt; 6] = core::array::from_fn(|c| oh_oracle.v[c][0]);
            t.absorb_ext(LABEL_ZK_OH_FINALS, &oh_finals);
            (Some((oh_sc, oh_finals)), Some(z_oh))
        } else {
            (None, None)
        };

        // Step 5: Final linear reduction over `query_seg` (`qdv + 1` vars, degree 2).
        let gamma = t.challenge_ext();
        let r_i = &r_i_full[..self.log_n];
        let r_rb = r_i_full[self.log_n];
        let eq_r_i = eq_table(r_i);
        let scale_rb0 = BinExt::ONE ^ r_rb;

        let seg_half = 1usize << qdv;
        // Row profiles over the `2^cv` columns of a row, weighted per row by `pad_scale eq(tau_i)`,
        // `eq(r_i)` and `eq(z_i)`.
        let cols = 1usize << cv;
        let mut prof_val = vec![BinExt::ZERO; cols];
        let mut prof_dig = vec![BinExt::ZERO; cols];
        let mut prof_oh = vec![BinExt::ZERO; cols];

        let mut target = v_hat;
        // Precompute `et_w[w] * et_j[j]` once across all `tw * vals` value columns per row.
        let mut val_col_w = Vec::with_capacity(tw * vals);
        for w in 0..tw {
            let ew = et_w[w];
            for j in 0..vals {
                val_col_w.push(ew * et_j[j]);
            }
        }
        prof_val[..val_col_w.len()].copy_from_slice(&val_col_w);
        let coeff_val: Vec<BinExt> = et_i[..n].iter().map(|&e| pad_scale * e).collect();
        let mut blind_slot_coeffs = vec![BinExt::ZERO; 8 + d];
        blind_slot_coeffs[0] ^= BinExt::ONE;

        let mut gpow = gamma;
        for m in 0..d {
            let mut c_const = BinExt::ZERO;
            match self.base {
                ShoutDigitBase::Base4 => {
                    let s = gpow * scale_rb0;
                    for u in 0..4 {
                        prof_dig[self.ind_col(m, u)] ^= s * digit_eqs[m][u];
                    }
                }
                ShoutDigitBase::Base2 => {
                    c_const ^= scale_rb0 * (BinExt::ONE ^ r_k[m]);
                    prof_dig[self.ind_col(m, 0)] ^= gpow * scale_rb0;
                }
            }
            if m == 0 {
                let s0 = gpow * r_rb * eq_r_i[0];
                blind_slot_coeffs[0] ^= s0 * eq_rk0;
                blind_slot_coeffs[1] ^= s0 * eq_rk1;
            } else {
                c_const ^= r_rb * eq_r_i[0];
            }
            blind_slot_coeffs[2 + m] ^= gpow * r_rb * eq_r_i[1];
            target ^= gpow * (prod_finals[m] ^ c_const);
            gpow *= gamma;
        }

        let mut coeff_oh = Vec::new();
        if let (Some((_, oh_finals)), Some(z_oh)) = (&one_hot, &z_oh_opt) {
            let dig_v = self.digit_vars();
            let eq_zm = eq_table(&z_oh[..dig_v]);
            let eq_zi = eq_table(&z_oh[dig_v..dig_v + self.log_n]);
            let z_ob = z_oh[dig_v + self.log_n];
            let scale_ob0 = BinExt::ONE ^ z_ob;
            let blind_scale = z_ob * eq_zm[0] * eq_zi[0];
            for (c_idx, &val) in oh_finals.iter().enumerate() {
                target ^= gpow * val;
                let s = gpow * scale_ob0;
                for m in 0..d {
                    prof_oh[self.one_hot_col(c_idx, m)] ^= s * eq_zm[m];
                }
                blind_slot_coeffs[2 + d + c_idx] ^= gpow * blind_scale;
                gpow *= gamma;
            }
            coeff_oh = eq_zi[..n].to_vec();
        }

        let mut blind_words: std::collections::BTreeMap<usize, [BinExt; 64]> = std::collections::BTreeMap::new();
        for (slot, &coeff) in blind_slot_coeffs.iter().enumerate() {
            if coeff == BinExt::ZERO {
                continue;
            }
            let base = seg_half + BLIND_ELEM_BITS * slot;
            for t_idx in 0..BLIND_ELEM_BITS {
                let pos = base + t_idx;
                blind_words.entry(pos >> 6).or_insert([BinExt::ZERO; 64])[pos & 63] ^= coeff * BinExt::basis(t_idx);
            }
        }
        let coeff_dig = eq_r_i[..n].to_vec();
        let mut rows = vec![(prof_val, coeff_val), (prof_dig, coeff_dig)];
        if !coeff_oh.is_empty() {
            rows.push((prof_oh, coeff_oh));
        }
        let weights = LinWeights::new(cv, n, rows, blind_words);

        let lin_mask = masks.last().unwrap();
        let mut lin_oracle =
            crate::bit_stream::WordStreamOracle::new(crate::bit_stream::PackedBits::new(query_seg), weights);
        let lin_deg = vec![2; qdv + 1];
        let (linear, rho_q) = zk_sumcheck::prove(target, &mut lin_oracle, &lin_deg, lin_mask, LABEL_ZK_LIN, t);
        let query_val = lin_oracle.final_m();
        debug_assert_eq!(query_val, mle_eval_bits(query_seg, &rho_q));
        t.absorb_ext(LABEL_ZK_VALUE, &[query_val]);

        self.check_blinding(&tau_j, &tau_w, &tau_pad, &r_k_full, &r_i_full, z_oh_opt.as_deref(), &rho_q)?;

        let mut queries = Vec::with_capacity(want_masks);
        queries.push(MaskQueries { point: r_k_full.clone(), evals: k_sumcheck.mask_evals.clone() });
        queries.push(MaskQueries { point: r_i_full, evals: prod_sumcheck.mask_evals.clone() });
        if let (Some((oh_sc, _)), Some(z_oh)) = (&one_hot, z_oh_opt) {
            queries.push(MaskQueries { point: z_oh, evals: oh_sc.mask_evals.clone() });
        }
        queries.push(MaskQueries { point: rho_q.clone(), evals: linear.mask_evals.clone() });

        let arena_claim = self.build_arena_claim(table.layout, &tau_j, &tau_w, r_k, &tau_pad, r_kb0, t_val);
        let query_claim = self.build_query_claim(table.layout, &rho_q, query_val);
        Ok((
            SelfShoutZkProof { v_hat, k_sumcheck, t_val, e_val, prod_sumcheck, prod_finals, one_hot, linear, query_val },
            vec![arena_claim, query_claim],
            queries,
        ))
    }
}

impl ZkCoVerifier for SelfShoutZkCo {
    type Proof = SelfShoutZkProof;
    type Error = SelfShoutError;

    fn mask_degrees(&self, _layout: &Layout) -> Vec<Vec<usize>> {
        self.my_mask_degrees()
    }

    fn verify_zk(
        &self,
        layout: &Layout,
        proof: &SelfShoutZkProof,
        t: &mut BinTranscript,
    ) -> Result<(Vec<ZkClaim>, Vec<MaskQueries>), SelfShoutError> {
        let (tau_j, tau_w, tau_pad, tau_i) = self.bind(layout, t)?;
        let pad_scale = eq_at_index(&tau_pad, 0);
        let (cv, qdv, d, vbv, wv) = (self.cv(), self.qdv(), self.d(), self.val_bit_vars, self.wv());
        if proof.prod_finals.len() != d {
            return Err(SelfShoutError::ProofShape);
        }

        t.absorb_ext(LABEL_ZK_VHAT, &[proof.v_hat]);

        // Step 1a: verify `k`-sumcheck.
        let k_deg = vec![2; self.log_k + 2];
        let (r_k_full, f_k, q_k) = zk_sumcheck::verify(proof.v_hat, &proof.k_sumcheck, &k_deg, LABEL_ZK_K, t)
            .ok_or(SelfShoutError::ProofShape)?;
        t.absorb_ext(LABEL_ZK_K_FINALS, &[proof.t_val, proof.e_val]);

        let r_k = &r_k_full[..self.log_k];
        let r_kb0 = r_k_full[self.log_k];
        let r_kb1 = r_k_full[self.log_k + 1];
        let eq_rk0 = eq_at_index(r_k, 0);
        let eq_rk1 = eq_at_index(r_k, 1);
        let a_k_eval = ((BinExt::ONE ^ r_kb1) * proof.t_val) ^ (r_kb1 * (BinExt::ONE ^ r_kb0) * eq_rk0);
        if f_k != a_k_eval * proof.e_val {
            return Err(SelfShoutError::KFinal);
        }

        // Step 1b: verify `i`-product sumcheck.
        let prod_deg = vec![d + 1; self.log_n + 1];
        let (r_i_full, f_prod, q_prod) =
            zk_sumcheck::verify(proof.e_val, &proof.prod_sumcheck, &prod_deg, LABEL_ZK_PROD, t)
                .ok_or(SelfShoutError::ProofShape)?;
        t.absorb_ext(LABEL_ZK_PROD_FINALS, &proof.prod_finals);

        let r_i = &r_i_full[..self.log_n];
        let r_rb = r_i_full[self.log_n];
        let eq_ri0 = eq_at_index(r_i, 0);
        let eq_ri1 = eq_at_index(r_i, 1);
        let scale_k0 = (BinExt::ONE ^ r_kb0) * (BinExt::ONE ^ r_kb1);
        let scale_k1 = (BinExt::ONE ^ r_kb0) * r_kb1;
        let e_prod_eval = ((BinExt::ONE ^ r_rb) * scale_k0 * eq_eval(&tau_i, r_i)) ^ (r_rb * scale_k1 * eq_ri0);
        let prod_val = proof.prod_finals.iter().copied().fold(BinExt::ONE, |acc, x| acc * x);
        if f_prod != e_prod_eval * prod_val {
            return Err(SelfShoutError::ProdFinal);
        }

        // Step 2 (`Base4` only): verify 1-hotness + address binding zerocheck.
        let (z_oh_opt, q_oh_opt) = match (self.base, &proof.one_hot) {
            (ShoutDigitBase::Base4, Some((oh_sc, oh_finals))) => {
                let dig_v = self.digit_vars();
                let tau_m = t.challenge_exts(dig_v);
                let tau_i2 = t.challenge_exts(self.log_n);
                let beta = t.challenge_ext();
                let oh_deg = vec![3; dig_v + self.log_n + 1];
                let (z_oh, f_oh, q_oh) = zk_sumcheck::verify(BinExt::ZERO, oh_sc, &oh_deg, LABEL_ZK_OH, t)
                    .ok_or(SelfShoutError::ProofShape)?;
                t.absorb_ext(LABEL_ZK_OH_FINALS, oh_finals);

                let eq_tm = eq_table(&tau_m);
                let eq_zm = eq_table(&z_oh[..dig_v]);
                let z_i = &z_oh[dig_v..dig_v + self.log_n];
                let z_ob = z_oh[dig_v + self.log_n];
                let m_dot = (0..d).fold(BinExt::ZERO, |acc, m| acc ^ (eq_tm[m] * eq_zm[m]));
                let i2_dot = eq_eval(&tau_i2, z_i);
                let e_oh_eval = (BinExt::ONE ^ z_ob) * m_dot * i2_dot;
                if f_oh != e_oh_eval * one_hot_poly(oh_finals, beta) {
                    return Err(SelfShoutError::OneHotFinal);
                }
                (Some(z_oh), Some(q_oh))
            }
            (ShoutDigitBase::Base2, None) => (None, None),
            _ => return Err(SelfShoutError::ProofShape),
        };

        // Step 3: verify linear reduction on `query_seg`.
        let gamma = t.challenge_ext();
        let scale_rb0 = BinExt::ONE ^ r_rb;
        let mut target = proof.v_hat;
        let mut gpow = gamma;
        for m in 0..d {
            let mut c_const = BinExt::ZERO;
            if matches!(self.base, ShoutDigitBase::Base2) {
                c_const ^= scale_rb0 * (BinExt::ONE ^ r_k[m]);
            }
            if m > 0 {
                c_const ^= r_rb * eq_ri0;
            }
            target ^= gpow * (proof.prod_finals[m] ^ c_const);
            gpow *= gamma;
        }
        if let Some((_, oh_finals)) = &proof.one_hot {
            for &val in oh_finals {
                target ^= gpow * val;
                gpow *= gamma;
            }
        }

        let lin_deg = vec![2; qdv + 1];
        let (rho_q, f_lin, q_lin) = zk_sumcheck::verify(target, &proof.linear, &lin_deg, LABEL_ZK_LIN, t)
            .ok_or(SelfShoutError::ProofShape)?;
        t.absorb_ext(LABEL_ZK_VALUE, &[proof.query_val]);

        self.check_blinding(&tau_j, &tau_w, &tau_pad, &r_k_full, &r_i_full, z_oh_opt.as_deref(), &rho_q)?;

        let rho_data = &rho_q[..qdv];
        let rho_b = rho_q[qdv];
        let rho_col = &rho_data[..cv];
        let rho_row = &rho_data[cv..cv + self.log_n];
        let pad_hi = rho_data[cv + self.log_n..qdv]
            .iter()
            .fold(BinExt::ONE, |acc, &x| acc * (BinExt::ONE ^ x));

        // Factored value-column dot product in `O(vbv + W)` (zero `2^cv` allocation):
        // `sum_{w < W, j < 2^vbv} eq(tau_w, w) eq(tau_j, j) eq(rho_col, (w << vbv) | j)`
        // `= eq(tau_j, rho_col[..vbv]) * (sum_{w < W} eq(tau_w, w) eq(rho_col[vbv..vbv+wv], w)) * eq(rho_col[vbv+wv..], 0)`.
        let val_hi_zero = eq_at_index(&rho_col[vbv + wv..cv], 0);
        let w_dot = if self.tuple_words == (1usize << wv) {
            eq_eval(&tau_w, &rho_col[vbv..vbv + wv])
        } else {
            let et_w = eq_table(&tau_w);
            let er_w = eq_table(&rho_col[vbv..vbv + wv]);
            (0..self.tuple_words).fold(BinExt::ZERO, |acc, w| acc ^ (et_w[w] * er_w[w]))
        };
        let val_col_dot = eq_eval(&tau_j, &rho_col[..vbv]) * w_dot * val_hi_zero;
        let mut w0 = pad_scale * val_col_dot * eq_eval(&tau_i, rho_row);

        let mut blind_slot_coeffs = vec![BinExt::ZERO; 8 + d];
        blind_slot_coeffs[0] ^= BinExt::ONE;

        let ri_row_dot = eq_eval(r_i, rho_row);
        let mut gpow = gamma;
        for m in 0..d {
            let col_dot = match self.base {
                ShoutDigitBase::Base4 => {
                    let eq_m = eq_table(&r_k[2 * m..2 * m + 2]);
                    (0..4).fold(BinExt::ZERO, |acc, u| acc ^ (eq_m[u] * eq_at_index(rho_col, self.ind_col(m, u))))
                }
                ShoutDigitBase::Base2 => eq_at_index(rho_col, self.ind_col(m, 0)),
            };
            w0 ^= gpow * scale_rb0 * ri_row_dot * col_dot;
            if m == 0 {
                let s0 = gpow * r_rb * eq_ri0;
                blind_slot_coeffs[0] ^= s0 * eq_rk0;
                blind_slot_coeffs[1] ^= s0 * eq_rk1;
            }
            blind_slot_coeffs[2 + m] ^= gpow * r_rb * eq_ri1;
            gpow *= gamma;
        }

        if let Some(z_oh) = &z_oh_opt {
            let dig_v = self.digit_vars();
            let eq_zm = eq_table(&z_oh[..dig_v]);
            let z_i = &z_oh[dig_v..dig_v + self.log_n];
            let z_ob = z_oh[dig_v + self.log_n];
            let scale_ob0 = BinExt::ONE ^ z_ob;
            let zi_row_dot = eq_eval(z_i, rho_row);
            let blind_scale = z_ob * eq_zm[0] * eq_at_index(z_i, 0);
            for c_idx in 0..6 {
                let col_dot = (0..d).fold(BinExt::ZERO, |acc, m| {
                    acc ^ (eq_zm[m] * eq_at_index(rho_col, self.one_hot_col(c_idx, m)))
                });
                w0 ^= gpow * scale_ob0 * zi_row_dot * col_dot;
                blind_slot_coeffs[2 + d + c_idx] ^= gpow * blind_scale;
                gpow *= gamma;
            }
        }
        w0 *= pad_hi;

        let mut w1 = BinExt::ZERO;
        for (slot, &coeff) in blind_slot_coeffs.iter().enumerate() {
            if coeff != BinExt::ZERO {
                w1 ^= coeff * blind_elem_weight(rho_data, slot);
            }
        }
        let w_rho = ((BinExt::ONE ^ rho_b) * w0) ^ (rho_b * w1);
        if f_lin != w_rho * proof.query_val {
            return Err(SelfShoutError::LinearFinal);
        }

        let mut queries = Vec::with_capacity(4);
        queries.push(q_k);
        queries.push(q_prod);
        if let Some(q_oh) = q_oh_opt {
            queries.push(q_oh);
        }
        queries.push(q_lin);

        let arena_claim = self.build_arena_claim(layout, &tau_j, &tau_w, r_k, &tau_pad, r_kb0, proof.t_val);
        let query_claim = self.build_query_claim(layout, &rho_q, proof.query_val);
        Ok((vec![arena_claim, query_claim], queries))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::slab::{SlabError, SlabProver, SlabVerifier};
    use crate::zk::{ZkSlabError, ZkSlabProver, ZkSlabVerifier};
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

    fn run(s: &Setup, words: &[u64]) -> (Outcome, usize) {
        let mut rng = XofRng::from_seed([3; 32]);
        let mut tp = BinTranscript::new(b"self-shout-test");
        let mut sp = SlabProver::commit(s.layout.clone(), words.to_vec(), BinTarget::Classical128, b"st", &mut tp).unwrap();
        let proof = sp.run(&s.co, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();

        let bytes = proof.to_bytes();
        let decoded = SelfShoutProof::from_bytes(&bytes).expect("decodes");
        assert_eq!(decoded, proof);
        assert!(SelfShoutProof::from_bytes(&[bytes.as_slice(), &[0]].concat()).is_none(), "trailing byte");
        assert!(SelfShoutProof::from_bytes(&bytes[..bytes.len() - 1]).is_none(), "short");

        let mut tv = BinTranscript::new(b"self-shout-test");
        let mut sv = SlabVerifier::new(s.layout.clone(), &opening.commitment, BinTarget::Classical128, b"st", &mut tv).unwrap();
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

    #[test]
    fn self_shout_zk_roundtrip_hiding_and_rejections() {
        // Test both standard arena (`log_k + vbv >= 10`) and small padded arena (`log_k + vbv < 10`)
        // across both Base4 and Base2.
        for (base, log_k, log_n, vbv) in [
            (ShoutDigitBase::Base4, 6, 4, 6),
            (ShoutDigitBase::Base2, 5, 4, 6),
            (ShoutDigitBase::Base4, 4, 3, 3),
            (ShoutDigitBase::Base2, 3, 3, 2),
        ] {
            let layout = Layout::new(&[
                ("arena", SelfShoutZkCo::arena_vars(log_k, vbv)),
                ("reads", SelfShoutZkCo::query_vars(log_k, log_n, vbv, base)),
            ])
            .unwrap();
            let co = SelfShoutZkCo::new(&layout, "arena", "reads", log_k, log_n, vbv, base).unwrap();
            let mut rng = XofRng::from_seed([0x91 ^ (log_k as u8); 32]);
            let mask = if vbv == 6 { u64::MAX } else { (1u64 << (1 << vbv)) - 1 };
            let arena: Vec<u64> = (0..1usize << log_k).map(|_| rng.next_u64() & mask).collect();
            let queries: Vec<(usize, u64)> = (0..1usize << log_n)
                .map(|_| {
                    let a = (rng.next_u64() as usize) & ((1 << log_k) - 1);
                    (a, arena[a])
                })
                .collect();

            let mut data_a = vec![0u64; layout.words()];
            co.fill_arena(&layout, &arena, &mut data_a, &mut rng);
            co.fill_queries(&layout, &queries, &mut data_a, &mut rng);

            let shapes = vec![ZkCoProver::mask_degrees(&co, &layout)];
            let mut tp = BinTranscript::new(b"test-self-shout-zk");
            let mut sp = ZkSlabProver::commit(layout.clone(), &data_a, &shapes, b"sszk", &mut rng, &mut tp).unwrap();
            let proof_a = sp.run(&co, &mut rng, &mut tp).unwrap();
            let opening_a = sp.open(&mut tp).unwrap();

            let mut tv = BinTranscript::new(b"test-self-shout-zk");
            let mut sv = ZkSlabVerifier::new(layout.clone(), &shapes, &opening_a, b"sszk", &mut tv).unwrap();
            sv.run(&co, &proof_a, &mut tv).unwrap();
            sv.finish(&opening_a, &mut tv).unwrap();

            // Hiding check: re-blinding the identical arena + queries produces fresh randomized
            // `v_hat`, `t_val`, `e_val`, and `query_val` (zero deterministic witness leakage).
            let mut data_b = vec![0u64; layout.words()];
            co.fill_arena(&layout, &arena, &mut data_b, &mut rng);
            co.fill_queries(&layout, &queries, &mut data_b, &mut rng);
            let mut tp_b = BinTranscript::new(b"test-self-shout-zk");
            let mut sp_b = ZkSlabProver::commit(layout.clone(), &data_b, &shapes, b"sszk", &mut rng, &mut tp_b).unwrap();
            let proof_b = sp_b.run(&co, &mut rng, &mut tp_b).unwrap();
            let opening_b = sp_b.open(&mut tp_b).unwrap();
            assert_ne!(proof_a.v_hat, proof_b.v_hat);
            assert_ne!(proof_a.t_val, proof_b.t_val);
            assert_ne!(proof_a.query_val, proof_b.query_val);
            let mut tv_b = BinTranscript::new(b"test-self-shout-zk");
            let mut sv_b = ZkSlabVerifier::new(layout.clone(), &shapes, &opening_b, b"sszk", &mut tv_b).unwrap();
            sv_b.run(&co, &proof_b, &mut tv_b).unwrap();
            sv_b.finish(&opening_b, &mut tv_b).unwrap();

            // Corrupted lookup value -> rejected!
            let mut bad_val = data_a.clone();
            let vp = co.val_bit_position(&layout, 2, 0);
            bad_val[vp / 64] ^= 1 << (vp % 64);
            let mut tp_v = BinTranscript::new(b"test-self-shout-zk-badval");
            let mut sp_v = ZkSlabProver::commit(layout.clone(), &bad_val, &shapes, b"sszk", &mut rng, &mut tp_v).unwrap();
            let pv = sp_v.run(&co, &mut rng, &mut tp_v).unwrap();
            let ov = sp_v.open(&mut tp_v).unwrap();
            let mut tv_v = BinTranscript::new(b"test-self-shout-zk-badval");
            let mut sv_v = ZkSlabVerifier::new(layout.clone(), &shapes, &ov, b"sszk", &mut tv_v).unwrap();
            assert_eq!(sv_v.run(&co, &pv, &mut tv_v), Err(ZkSlabError::Coprocessor(SelfShoutError::KFinal)));

            // Corrupted arena entry -> rejected!
            let mut bad_arena = data_a.clone();
            let ap = co.arena_bit_position(&layout, queries[0].0, 0);
            bad_arena[ap / 64] ^= 1 << (ap % 64);
            let mut tp_a = BinTranscript::new(b"test-self-shout-zk-badarena");
            let mut sp_a = ZkSlabProver::commit(layout.clone(), &bad_arena, &shapes, b"sszk", &mut rng, &mut tp_a).unwrap();
            let pa = sp_a.run(&co, &mut rng, &mut tp_a).unwrap();
            let oa = sp_a.open(&mut tp_a).unwrap();
            let mut tv_a = BinTranscript::new(b"test-self-shout-zk-badarena");
            let mut sv_a = ZkSlabVerifier::new(layout.clone(), &shapes, &oa, b"sszk", &mut tv_a).unwrap();
            assert_eq!(sv_a.run(&co, &pa, &mut tv_a), Err(ZkSlabError::Coprocessor(SelfShoutError::KFinal)));

            // Corrupted address bit (Base2) or Base4 weight-3 forgery -> rejected!
            if matches!(base, ShoutDigitBase::Base2) {
                let (a, _) = queries[1];
                if let Some(flip) = (0..log_k).find(|&b| arena[a ^ (1 << b)] != arena[a]) {
                    let mut bad_addr = data_a.clone();
                    let p = co.addr_bit_position(&layout, 1, flip);
                    bad_addr[p / 64] ^= 1 << (p % 64);
                    let mut tp_ad = BinTranscript::new(b"test-self-shout-zk-badaddr");
                    let mut sp_ad = ZkSlabProver::commit(layout.clone(), &bad_addr, &shapes, b"sszk", &mut rng, &mut tp_ad).unwrap();
                    let pad = sp_ad.run(&co, &mut rng, &mut tp_ad).unwrap();
                    let oad = sp_ad.open(&mut tp_ad).unwrap();
                    let mut tv_ad = BinTranscript::new(b"test-self-shout-zk-badaddr");
                    let mut sv_ad = ZkSlabVerifier::new(layout.clone(), &shapes, &oad, b"sszk", &mut tv_ad).unwrap();
                    assert_eq!(sv_ad.run(&co, &pad, &mut tv_ad), Err(ZkSlabError::Coprocessor(SelfShoutError::KFinal)));
                }
            }
        }

        // Base4 Hamming-weight-3 forgery on SelfShoutZkCo must be rejected via OneHotFinal!
        let layout = Layout::new(&[
            ("arena", SelfShoutZkCo::arena_vars(2, 6)),
            ("reads", SelfShoutZkCo::query_vars(2, 3, 6, ShoutDigitBase::Base4)),
        ])
        .unwrap();
        let co = SelfShoutZkCo::new(&layout, "arena", "reads", 2, 3, 6, ShoutDigitBase::Base4).unwrap();
        let mut rng = XofRng::from_seed([0xA7; 32]);
        let arena = vec![0x1111_2222_3333_4444u64, 0x5555_6666_7777_8888, 0x9999_AAAA_BBBB_CCCC, 0xDDDD_EEEE_FFFF_0000];
        let queries: Vec<(usize, u64)> = (0..8).map(|i| (i & 3, arena[i & 3])).collect();
        let mut data = vec![0u64; layout.words()];
        co.fill_arena(&layout, &arena, &mut data, &mut rng);
        co.fill_queries(&layout, &queries, &mut data, &mut rng);
        for (u, v) in [(0, true), (1, true), (2, true), (3, false)] {
            set_bit(&mut data, co.indicator_bit_position(&layout, 0, 0, u), v);
        }
        set_bit(&mut data, co.addr_bit_position(&layout, 0, 0), true);
        set_bit(&mut data, co.addr_bit_position(&layout, 0, 1), true);
        let forged = arena[0] ^ arena[1] ^ arena[2];
        for j in 0..64 {
            set_bit(&mut data, co.val_bit_position(&layout, 0, j), (forged >> j) & 1 == 1);
        }
        let shapes = vec![ZkCoProver::mask_degrees(&co, &layout)];
        let mut tp = BinTranscript::new(b"test-self-shout-zk-hw3");
        let mut sp = ZkSlabProver::commit(layout.clone(), &data, &shapes, b"hw3", &mut rng, &mut tp).unwrap();
        let proof = sp.run(&co, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();
        let mut tv = BinTranscript::new(b"test-self-shout-zk-hw3");
        let mut sv = ZkSlabVerifier::new(layout, &shapes, &opening, b"hw3", &mut tv).unwrap();
        assert_eq!(sv.run(&co, &proof, &mut tv), Err(ZkSlabError::Coprocessor(SelfShoutError::OneHotFinal)));
    }

    #[test]
    fn self_shout_zk_multi_word_tuple_batching_hiding_and_rejections() {
        // Test power-of-two (`4`, `8`) and non-power-of-two (`3`, `17`) tuple widths across
        // Base4 and Base2, including small padded arenas and sub-64-bit values.
        for (base, log_k, log_n, vbv, tw) in [
            (ShoutDigitBase::Base2, 1, 3, 6, 4),
            (ShoutDigitBase::Base2, 5, 4, 6, 3),
            (ShoutDigitBase::Base4, 4, 4, 6, 17),
            (ShoutDigitBase::Base4, 4, 3, 3, 5),
        ] {
            let layout = Layout::new(&[
                ("arena", SelfShoutZkCo::tuple_arena_vars(log_k, vbv, tw)),
                ("reads", SelfShoutZkCo::tuple_query_vars(log_k, log_n, vbv, tw, base)),
            ])
            .unwrap();
            let co = SelfShoutZkCo::new_tuple(&layout, "arena", "reads", log_k, log_n, vbv, tw, base).unwrap();
            let mut rng = XofRng::from_seed([0x6D ^ (tw as u8) ^ ((log_k as u8) << 4); 32]);
            let mask = if vbv == 6 { u64::MAX } else { (1u64 << (1 << vbv)) - 1 };
            let k_size = 1usize << log_k;
            let arena: Vec<u64> = (0..k_size * tw).map(|_| rng.next_u64() & mask).collect();
            let queries: Vec<(usize, Vec<u64>)> = (0..1usize << log_n)
                .map(|_| {
                    let a = (rng.next_u64() as usize) & (k_size - 1);
                    (a, arena[a * tw..(a + 1) * tw].to_vec())
                })
                .collect();

            let mut data = vec![0u64; layout.words()];
            co.fill_tuple_arena(&layout, &arena, &mut data, &mut rng);
            co.fill_tuple_queries(&layout, &queries, &mut data, &mut rng);

            let shapes = vec![ZkCoProver::mask_degrees(&co, &layout)];
            let mut tp = BinTranscript::new(b"test-self-shout-zk-tuple");
            let mut sp = ZkSlabProver::commit(layout.clone(), &data, &shapes, b"sst", &mut rng, &mut tp).unwrap();
            let proof = sp.run(&co, &mut rng, &mut tp).unwrap();
            let opening = sp.open(&mut tp).unwrap();

            let mut tv = BinTranscript::new(b"test-self-shout-zk-tuple");
            let mut sv = ZkSlabVerifier::new(layout.clone(), &shapes, &opening, b"sst", &mut tv).unwrap();
            sv.run(&co, &proof, &mut tv).unwrap();
            sv.finish(&opening, &mut tv).unwrap();

            // Tampering the last tuple component `tw - 1` of one query must be rejected!
            let mut bad_q = data.clone();
            let qbit = co.tuple_val_bit_position(&layout, 1, tw - 1, (1 << vbv) - 1);
            bad_q[qbit / 64] ^= 1 << (qbit % 64);
            let mut tp_q = BinTranscript::new(b"test-self-shout-zk-tuple-badq");
            let mut sp_q = ZkSlabProver::commit(layout.clone(), &bad_q, &shapes, b"sst", &mut rng, &mut tp_q).unwrap();
            let pq = sp_q.run(&co, &mut rng, &mut tp_q).unwrap();
            let oq = sp_q.open(&mut tp_q).unwrap();
            let mut tv_q = BinTranscript::new(b"test-self-shout-zk-tuple-badq");
            let mut sv_q = ZkSlabVerifier::new(layout.clone(), &shapes, &oq, b"sst", &mut tv_q).unwrap();
            assert_eq!(sv_q.run(&co, &pq, &mut tv_q), Err(ZkSlabError::Coprocessor(SelfShoutError::KFinal)));

            // Tampering a middle arena word component must be rejected!
            let mut bad_a = data.clone();
            let abit = co.tuple_arena_bit_position(&layout, queries[0].0, tw / 2, 0);
            bad_a[abit / 64] ^= 1 << (abit % 64);
            let mut tp_a = BinTranscript::new(b"test-self-shout-zk-tuple-bada");
            let mut sp_a = ZkSlabProver::commit(layout.clone(), &bad_a, &shapes, b"sst", &mut rng, &mut tp_a).unwrap();
            let pa = sp_a.run(&co, &mut rng, &mut tp_a).unwrap();
            let oa = sp_a.open(&mut tp_a).unwrap();
            let mut tv_a = BinTranscript::new(b"test-self-shout-zk-tuple-bada");
            let mut sv_a = ZkSlabVerifier::new(layout, &shapes, &oa, b"sst", &mut tv_a).unwrap();
            assert_eq!(sv_a.run(&co, &pa, &mut tv_a), Err(ZkSlabError::Coprocessor(SelfShoutError::KFinal)));
        }
    }
}
