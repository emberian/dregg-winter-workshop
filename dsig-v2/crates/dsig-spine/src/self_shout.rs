//! Read-only lookups into a committed, write-once arena (`SelfShoutCo`).
//!
//! [`crate::shout::ShoutZkCo`] reads a *public* table. Write-once data (an append-only log, closure
//! cells, SSA frames: anything whose entry at `addr` is written once, at birth index `addr`, and
//! never changed) needs no Twist: the arena is itself a committed segment, and every read is a
//! Shout read against it. There are no increment or timestamp columns.
//!
//! **Segments.**
//!
//! * `arena_seg` holds `T[0 .. 2^log_k)`, entries of `2^val_bit_vars` bits (`val_bit_vars <= 6`):
//!   bit `j` of `T[k]` at index `(k << val_bit_vars) | j`. If `log_k + val_bit_vars < 6`, the
//!   segment's upper bits are padding, ignored here.
//! * `query_seg` holds `N = 2^log_n` queries, one row of `2^col_vars` bits each (row `i` at
//!   `i << col_vars`): `val_i` in columns `0 .. V` (`V = 2^val_bit_vars`), then the address.
//!   [`ShoutDigitBase::Base2`] stores the `log_k` address bits (the bit and its complement are
//!   the two indicators of a base-2 digit, 1-hot by construction). [`ShoutDigitBase::Base4`]
//!   stores four indicators per base-4 digit and then the `2 d` address bits.
//!
//! **Relation.** For every `i`: `val_i = T[addr_i]`, the indicators 1-hot and (`Base4`) the
//! address bits equal to `(r1 + r3, r2 + r3)` of each digit.
//!
//! **Protocol.** With `tau_j, tau_i` drawn after the commitment, the prover sends
//! `rv = val~(tau_j, tau_i)`; then
//!
//! 1. *Read* (`log_k` rounds, degree 2): `rv = sum_k T~(tau_j, k) E(k)`, `E(k) = sum_i eq(tau_i, i)
//!    ra(i, k)`, ending at `r_k` with `t = T~(tau_j, r_k)` (the **arena claim**, a point of
//!    `arena_seg` read as it stands) and `e = E~(r_k)`.
//! 2. *Product* (`log_n` rounds, degree `d + 1`): `e = sum_i eq(tau_i, i) prod_m R_m(i)` with
//!    `R_m(i) = ra_m~(i, r_k digit m)`, ending at `r_i` with the `d` values `R_m(r_i)`.
//! 3. *1-hot* (`Base4` only, degree 3, as in [`crate::shout`]): `e_1 = 1`, `e_2 = 0` and the
//!    address binding, zero-checked over `(digit, i)`; six values at its point.
//! 4. *Linear*: every value of 1–3 and `rv` is linear in the bits of `query_seg`; one degree-2
//!    sumcheck batches them by powers of `gamma` into the **query claim** `q~(rho)`.
//!
//! The verifier's own work is `O(V + d + log N + log K)`: every row weight is `eq(a, b)` of two
//! points, every column weight a lookup in `eq_table` of `col_vars` coordinates.
//!
//! **Soundness** (argued, not mechanized): `rv` false fails the linear step (`(2 + 2 s)/|E|`,
//! `s` the query segment's variables); otherwise a read `val_i != T[addr_i]` survives `tau` with
//! `(V + log N)/|E|`, the read sumcheck `2 log K/|E|`, the product sumcheck `(d + 1) log N/|E|`.
//! Weight-3 `Base4` indicators fail `e_2` with `(3 (dv + log N) + dv + log N)/|E|`.

use dsig_binfield::poly::{eq_eval, eq_table};
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{prove_multivariate_with, transcript_channel, verify_rounds};

use crate::layout::{Layout, SegId};
pub use crate::shout::ShoutDigitBase;
use crate::spine::{Bits, Claim, CoProver, CoVerifier};
use crate::wiring::codec::{Reader, Writer};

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

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SelfShoutError {
    /// Bad parameters, or a segment of the wrong size.
    Segment,
    ProofShape,
    /// The read sumcheck does not end at `t e`.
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
    /// oh_finals] lin_rounds value`, in the encoding of [`crate::wiring::codec`].
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::default();
        w.ext(self.read);
        w.rounds(&self.k_rounds);
        w.exts(&[self.t_val, self.e_val]);
        w.rounds(&self.prod_rounds);
        w.u32(self.prod_finals.len());
        w.exts(&self.prod_finals);
        match &self.one_hot {
            None => w.0.push(0),
            Some((rounds, finals)) => {
                w.0.push(1);
                w.rounds(rounds);
                w.exts(finals);
            }
        }
        w.rounds(&self.lin_rounds);
        w.ext(self.value);
        w.0
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader(bytes);
        let read = r.ext()?;
        let k_rounds = r.rounds()?;
        let (t_val, e_val) = (r.ext()?, r.ext()?);
        let prod_rounds = r.rounds()?;
        let d = r.u32()?;
        let prod_finals = r.exts(d)?;
        let (&tag, rest) = r.0.split_first()?;
        r.0 = rest;
        let one_hot = match tag {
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

fn bit(words: &[u64], idx: usize) -> bool {
    (words[idx >> 6] >> (idx & 63)) & 1 == 1
}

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
        t.absorb(LABEL, &[base, self.log_k as u8, self.log_n as u8, self.val_bit_vars as u8]);
        t.absorb(LABEL, &(self.arena_seg.0 as u64).to_le_bytes());
        t.absorb(LABEL, &(self.query_seg.0 as u64).to_le_bytes());
        Ok((t.challenge_exts(self.val_bit_vars), t.challenge_exts(self.log_n)))
    }

    /// `sum_u eq(r_k digit m, u) [column u of digit m]` as `(column, weight)` pairs, and the
    /// constant part of `R_m` (`Base2`: `R_m = (1 + r) + a_m`).
    fn digit_weights(&self, r_k: &[BinExt], m: usize) -> (Vec<(usize, BinExt)>, BinExt) {
        match self.base {
            ShoutDigitBase::Base4 => {
                let e = eq_table(&r_k[2 * m..2 * m + 2]);
                ((0..4).map(|u| (self.ind_col(m, u), e[u])).collect(), BinExt::ZERO)
            }
            ShoutDigitBase::Base2 => (vec![(self.ind_col(m, 0), BinExt::ONE)], BinExt::ONE ^ r_k[m]),
        }
    }

    /// Columns read by 1-hot value `c` (`r0..r3, a0, a1`) at digit `m`.
    fn one_hot_col(&self, c: usize, m: usize) -> usize {
        if c < 4 { self.ind_col(m, c) } else { self.addr_col(2 * m + (c - 4)) }
    }

    /// `sum_{m < d} eq(tau_m, m) eq(z_m, m)`.
    fn digit_dot(&self, a: &[BinExt], b: &[BinExt]) -> BinExt {
        let (ea, eb) = (eq_table(a), eq_table(b));
        (0..self.d()).fold(BinExt::ZERO, |acc, m| acc ^ (ea[m] * eb[m]))
    }
}

/// The challenges and values the linear step batches, shared by prover and verifier.
struct LinearPlan {
    tau_j: Vec<BinExt>,
    tau_i: Vec<BinExt>,
    r_k: Vec<BinExt>,
    r_i: Vec<BinExt>,
    /// `Base4`: the 1-hot point `(z_m, z_i)`.
    z: Option<(Vec<BinExt>, Vec<BinExt>)>,
    gamma: BinExt,
}

impl SelfShoutCo {
    /// The linear step's target from the proof's values.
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

    /// The linear step's weight on every bit of the query segment (prover).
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

    /// `W~(rho)` from the plan alone (verifier), in `O(V + d + log N)`.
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

    /// Proves the relation for the bits the table holds; on bits that violate it the result is
    /// a proof the verifier rejects.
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

        // Read sumcheck over `k`.
        let t_tau: Vec<BinExt> = (0..1usize << self.log_k)
            .map(|k| (0..self.vals()).filter(|&j| bit(arena, (k << vbv) | j)).fold(BinExt::ZERO, |acc, j| acc ^ et_j[j]))
            .collect();
        let mut e = vec![BinExt::ZERO; 1 << self.log_k];
        for i in 0..n {
            // The addresses the indicators select: one for 1-hot digits, the full product otherwise.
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
            prove_multivariate_with(vec![t_tau, e], 2, |v: &[BinExt]| v[0] * v[1], transcript_channel(t.inner_mut(), LABEL_K, &mut k_rounds));
        let (t_val, e_val) = (fin[0], fin[1]);
        t.absorb_ext(LABEL_K_FINALS, &[t_val, e_val]);

        // Product sumcheck over `i`.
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
            transcript_channel(t.inner_mut(), LABEL_PROD, &mut prod_rounds),
        );
        let prod_finals = fin[1..].to_vec();
        t.absorb_ext(LABEL_PROD_FINALS, &prod_finals);

        // 1-hot zero-check over `(digit, i)`.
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
                transcript_channel(t.inner_mut(), LABEL_OH, &mut rounds),
            );
            let finals: [BinExt; 6] = core::array::from_fn(|c| fin[1 + c]);
            t.absorb_ext(LABEL_OH_FINALS, &finals);
            (Some((rounds, finals)), Some((zp[..dv].to_vec(), zp[dv..].to_vec())))
        } else {
            (None, None)
        };

        // Linear step on the query segment.
        let gamma = t.challenge_ext();
        let plan = LinearPlan { tau_j: tau_j.clone(), tau_i, r_k: r_k.clone(), r_i, z, gamma };
        let target = self.target(&plan, read, &prod_finals, one_hot.as_ref().map(|(_, f)| f));
        let w = self.weight_table(&plan);
        let bits: Vec<BinExt> = (0..1usize << self.qv()).map(|x| BinExt::from_bit(bit(q, x))).collect();
        // Every batched value is an exact linear function of the table, whatever the table holds.
        debug_assert_eq!(w.iter().zip(&bits).fold(BinExt::ZERO, |acc, (&x, &y)| acc ^ (x * y)), target);
        let mut lin_rounds = Vec::with_capacity(self.qv());
        let (rho, fin) =
            prove_multivariate_with(vec![w, bits], 2, |v: &[BinExt]| v[0] * v[1], transcript_channel(t.inner_mut(), LABEL_LIN, &mut lin_rounds));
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
            verify_rounds(t.inner_mut(), LABEL_K, proof.read, &proof.k_rounds, self.log_k, 2).ok_or(SelfShoutError::ProofShape)?;
        if reduced != proof.t_val * proof.e_val {
            return Err(SelfShoutError::KFinal);
        }
        t.absorb_ext(LABEL_K_FINALS, &[proof.t_val, proof.e_val]);

        let (r_i, reduced) = verify_rounds(t.inner_mut(), LABEL_PROD, proof.e_val, &proof.prod_rounds, self.log_n, d + 1)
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
                    verify_rounds(t.inner_mut(), LABEL_OH, BinExt::ZERO, rounds, dv + self.log_n, 3).ok_or(SelfShoutError::ProofShape)?;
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
            verify_rounds(t.inner_mut(), LABEL_LIN, target, &proof.lin_rounds, self.qv(), 2).ok_or(SelfShoutError::ProofShape)?;
        t.absorb_ext(LABEL_VALUE, &[proof.value]);
        if reduced != self.weight_eval(&plan, &rho) * proof.value {
            return Err(SelfShoutError::LinearFinal);
        }
        Ok(vec![self.arena_claim(layout, &tau_j, &r_k, proof.t_val), (layout.lift(self.query_seg, &rho), proof.value)])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::spine::{SpineError, SpineProver, SpineVerifier};
    use dsig_binfield::BinTarget;

    type Outcome = Result<(), SpineError<SelfShoutError>>;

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
        let mut sp = SpineProver::commit(s.layout.clone(), words.to_vec(), BinTarget::Classical128, b"st", &mut tp).unwrap();
        let proof = sp.run(&s.co, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();

        let bytes = proof.to_bytes();
        let decoded = SelfShoutProof::from_bytes(&bytes).expect("decodes");
        assert_eq!(decoded, proof);
        assert!(SelfShoutProof::from_bytes(&[bytes.as_slice(), &[0]].concat()).is_none(), "trailing byte");
        assert!(SelfShoutProof::from_bytes(&bytes[..bytes.len() - 1]).is_none(), "short");

        let mut tv = BinTranscript::new(b"self-shout-test");
        let mut sv = SpineVerifier::new(s.layout.clone(), &opening.commitment, BinTarget::Classical128, b"st", &mut tv).unwrap();
        let outcome = sv.run(&s.co, &decoded, &mut tv).and_then(|()| sv.finish(&opening.pcs, &mut tv).map_err(SpineError::Pcs));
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

    /// A read whose value is not the arena entry: `rv` no longer equals the read sum.
    #[test]
    fn mutated_value_is_rejected() {
        for base in [ShoutDigitBase::Base4, ShoutDigitBase::Base2] {
            let s = setup(6, 4, 6, base, 21);
            let mut words = s.words.clone();
            let p = s.co.val_bit_position(&s.layout, 5, 17);
            words[p / 64] ^= 1 << (p % 64);
            let (outcome, _) = run(&s, &words);
            assert_eq!(outcome, Err(SpineError::Coprocessor(SelfShoutError::KFinal)), "{base:?}");
        }
    }

    /// The address moved to another entry while the value stays: rejected.
    #[test]
    fn out_of_sync_address_is_rejected() {
        let s = setup(6, 4, 6, ShoutDigitBase::Base2, 31);
        let mut words = s.words.clone();
        let (a, _) = s.queries[3];
        let flip = (0..6).find(|&b| s.arena[a ^ (1 << b)] != s.arena[a]).unwrap();
        let p = s.co.addr_bit_position(&s.layout, 3, flip);
        words[p / 64] ^= 1 << (p % 64);
        let (outcome, _) = run(&s, &words);
        assert_eq!(outcome, Err(SpineError::Coprocessor(SelfShoutError::KFinal)));

        // Base4: move the 1-hot indicator and the address bits together to another entry, value kept.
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
        assert_eq!(outcome, Err(SpineError::Coprocessor(SelfShoutError::KFinal)));
    }

    /// Weight-3 indicators `[1, 1, 1, 0]` with `val = T[0] ^ T[1] ^ T[2]` and address bits
    /// `(r1 + r3, r2 + r3) = (1, 1)`: the read and `e_1` checks pass, `e_2 = 1` does not.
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
        assert_eq!(outcome, Err(SpineError::Coprocessor(SelfShoutError::OneHotFinal)));
    }
}
