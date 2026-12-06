//! The XOR-AND coprocessor in zero knowledge, on `dsig-spine`'s zero-knowledge spine.
//!
//! [`XorAndCo`](crate::XorAndCo) reveals `a~(rho), b~(rho), c~(rho)` after its outer zero-check
//! and `m~(rho')` after its inner sumcheck, all linear in the wires: a verifier that holds a
//! candidate assignment recomputes them and learns whether it is the one used. Here the
//! verifier sees the same kinds of values, but each is hidden by random bits that nothing else
//! reveals.
//!
//! * **Rows.** The outer zero-check is `sum_k eq(tau, k) L_k (a_k b_k + c_k) = 0` with the public
//!   selector `L_k = [k < rows]`. The rows of the sub-cube `B` whose top `row_vars - BLIND_VARS`
//!   bits are all `1` (padding rows, which no circuit row reaches) are blinding rows: row
//!   `R_0 + j` has `a = r1_j`, `b = r2_j`, `c = r3_j` for fresh uniform wires `r1, r2, r3`, and
//!   `L = 0`, so it carries no equation. Then `a~(rho) = (data part) + P sum_j eq(rho_lo, j) r1_j`
//!   with `P = prod_{i >= BLIND_VARS} rho_i`, and likewise `b~` with `r2` and `c~` with `r3`: each
//!   is uniform given the data when `P != 0` and the `eq(rho_lo, j)` span `GF(2^320)` over
//!   `GF(2)` ([`rows_hide`]). Both prover and verifier check this; the verifier refuses a proof
//!   whose point fails it.
//! * **Wires.** The segment has one more variable than the circuit needs; its upper half holds
//!   uniform bits no row reads. The inner sumcheck's one claim `m~(rho')` is a
//!   [`Blinding::Segment`] claim on that coordinate, checked by the spine (`check_regions`,
//!   `segment_blinding_holds`).
//! * **Sumchecks.** Both are `dsig_binfield::zk_sumcheck` masked sumchecks with masks from the
//!   spine's bank, committed before `tau`.
//!
//! The four hidden values read disjoint random bits (`r1`, `r2`, `r3`, the upper half); `m~(rho')`
//! also reads `r1, r2, r3`, which only adds to its data part. In the terms of
//! `Dsig.Crypto.ZkSpine.spine_simulator`, the derived values `a~, b~, c~` are claims whose
//! weights reach `r1, r2, r3` with the rank [`rows_hide`] checks, and the outer final value
//! `eq(tau, rho) L~(rho) (a~ b~ + c~)` and the inner claim `a~ + gamma b~ + gamma^2 c~ + K` are
//! functions of revealed values. The implication from these run-time checks to the Lean
//! `JointSpans` is not mechanised.
//!
//! Soundness is the plain coprocessor's: a failing data row survives `tau` with probability
//! `mu / |E|`, and `L` removes only rows past the circuit. The masked sumchecks add their mask
//! terms (one bad `rho` per mask). Not proved in Lean, as for the plain mode.

use dsig_binfield::poly::{eq_eval, eq_table};
use dsig_binfield::zk_sumcheck::{self, Char2Mask, MaskQueries, ZkSumcheckProof};
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_spine::zk::{gf2_rank_wide, Blinding, ZkBits, ZkClaim, ZkCoProver, ZkCoVerifier, ZkProved};
use dsig_spine::{Layout, SegId};

use crate::{Circuit, Lin, XorAndError};

const LABEL_ZK: &[u8] = b"panzk-xorand/zk";
const LABEL_OUTER: &[u8] = b"panzk-xorand/zk/outer";
const LABEL_FINALS: &[u8] = b"panzk-xorand/zk/finals";
const LABEL_INNER: &[u8] = b"panzk-xorand/zk/inner";
const LABEL_VALUE: &[u8] = b"panzk-xorand/zk/value";

/// Row variables of the blinding sub-cube: `2^9 = 512` rows, enough for rank 320.
pub const BLIND_VARS: usize = 9;

/// Degree of the outer zero-check's summand `eq L (a b + c)` in each variable.
const OUTER_DEGREE: usize = 4;

/// The shape of the zero-knowledge circuit: row and wire indices of the blinding parts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkShape {
    /// Row variables `mu`; the blinding rows are `r0 .. 2^mu`.
    pub row_vars: usize,
    pub r0: usize,
    /// First wire of `r1`; `r2` and `r3` follow, `2^BLIND_VARS` each.
    pub w0: usize,
    /// Variables of the segment; its upper half (`2^(vars - 1)` and up) is the wire blinding.
    pub vars: usize,
}

impl ZkShape {
    pub fn of(c: &Circuit) -> Self {
        let b = 1usize << BLIND_VARS;
        let mut row_vars = c.row_vars().max(BLIND_VARS + 1);
        while (1usize << row_vars) - b < c.rows.len() {
            row_vars += 1;
        }
        let w0 = c.wires();
        let low = (w0 + 3 * b).next_power_of_two().trailing_zeros() as usize;
        Self { row_vars, r0: (1 << row_vars) - b, w0, vars: low + 1 }
    }

    fn r(&self, which: usize, j: usize) -> usize {
        self.w0 + which * (1 << BLIND_VARS) + j
    }
}

/// Whether the rows' blinding hides `a~, b~, c~` at `rho`: the selector product is nonzero and the
/// `eq(rho_lo, j)` have `GF(2)`-rank 320.
pub fn rows_hide(rho: &[BinExt]) -> bool {
    rho.len() > BLIND_VARS
        && rho[BLIND_VARS..].iter().all(|&x| x != BinExt::ZERO)
        && gf2_rank_wide(&eq_table(&rho[..BLIND_VARS]).into_iter().map(|e| vec![e]).collect::<Vec<_>>(), 1) == 320
}

/// The XOR-AND circuit on one segment of the zero-knowledge spine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct XorAndZkCo<'a> {
    pub circuit: &'a Circuit,
    pub seg: SegId,
    pub shape: ZkShape,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct XorAndZkProof {
    pub outer: ZkSumcheckProof,
    /// `a~(rho), b~(rho), c~(rho)`, each hidden by its blinding rows.
    pub finals: [BinExt; 3],
    pub inner: ZkSumcheckProof,
    /// `m~(rho')` on the segment, hidden by the segment's upper half.
    pub value: BinExt,
}

impl XorAndZkProof {
    pub fn byte_len(&self) -> usize {
        self.outer.byte_len() + self.inner.byte_len() + 4 * dsig_binfield::BIN_EXT_BYTES
    }
}

/// Bit `i` of a packed bit vector.
#[inline(always)]
fn bit(words: &[u64], i: usize) -> bool {
    (words[i >> 6] >> (i & 63)) & 1 == 1
}

/// `l(m)` on packed bits.
#[inline]
fn eval_packed(l: &Lin, m: &[u64]) -> bool {
    l.ws.iter().fold(l.c, |acc, &i| acc ^ bit(m, i as usize))
}

/// Fold packed bits at `r` exactly as `dsig_field::poly::fold` folds their lift: pair `(b0, b1)`
/// becomes `b0 + r (b1 - b0)`, one of `0, 1, r, 1 + r`.
fn fold_bits(words: &[u64], pairs: usize, r: BinExt) -> Vec<BinExt> {
    let vals = [BinExt::ZERO, BinExt::ONE + r, r, BinExt::ONE];
    dsig_field::par::map_range(pairs, 1 << 13, |j| {
        let two = (words[j >> 5] >> (2 * (j & 31))) & 3;
        vals[two as usize]
    })
}

/// A masked sumcheck's witness: tables and the summand, with the running claim for node 1.
/// Its first round may come from [`BitRound`], whose tables are bits.
struct Oracle<'f> {
    first: Option<BitRound>,
    tables: Vec<Vec<BinExt>>,
    claim: BinExt,
    f: &'f (dyn Fn(&[BinExt]) -> BinExt + Sync),
    last: Vec<BinExt>,
}

/// The first round of a sumcheck whose tables are one field table `field` followed by at most
/// four tables of bits, each packed (`2^vars` bits). Its message has a closed form: along a pair, a lifted bit
/// is a polynomial in `X` with `GF(2)` coefficients, so the summand is `(e0 + X d) g(X)` with `g`
/// in `GF(2)[X]`, and the round sums only add field elements.
struct BitRound {
    field: Vec<BinExt>,
    bits: Vec<Vec<u64>>,
    /// `g` for the pair's bits, by the index `sum_t (b0_t + 2 b1_t) 4^t`, as a coefficient mask.
    g: Vec<u8>,
}

impl BitRound {
    /// `[sum e0 [g_k], sum d [g_k]]` for `k = 0..4` over all pairs.
    fn sums(&self) -> [BinExt; 8] {
        let pairs = self.field.len() / 2;
        let tables = self.bits.len();
        dsig_field::par::fold_range(
            pairs.div_ceil(32),
            64,
            || [BinExt::ZERO; 8],
            |mut acc, w| {
                let lo = 32 * w;
                let hi = (lo + 32).min(pairs);
                let mut words = [0u64; 4];
                for (t, b) in self.bits.iter().enumerate() {
                    words[t] = b[w];
                }
                for j in lo..hi {
                    let sh = 2 * (j - lo);
                    let mut idx = 0usize;
                    for t in (0..tables).rev() {
                        idx = (idx << 2) | ((words[t] >> sh) & 3) as usize;
                    }
                    let g = self.g[idx];
                    if g == 0 {
                        continue;
                    }
                    let e0 = self.field[2 * j];
                    let d = e0 + self.field[2 * j + 1];
                    let mut gm = g;
                    while gm != 0 {
                        let k = gm.trailing_zeros() as usize;
                        acc[k] += e0;
                        acc[4 + k] += d;
                        gm &= gm - 1;
                    }
                }
                acc
            },
            |mut a, b| {
                for (x, y) in a.iter_mut().zip(b) {
                    *x += y;
                }
                a
            },
        )
    }

    /// The round evaluations at nodes `0, 2, .., degree` (node 1 left to the claim).
    fn message(&self, degree: usize) -> Vec<BinExt> {
        let s = self.sums();
        let mut msg = Vec::with_capacity(degree);
        for x in core::iter::once(0).chain(2..=degree as u64) {
            let n = <BinExt as dsig_field::Field>::domain_node(x);
            let mut pow = BinExt::ONE;
            let mut v = BinExt::ZERO;
            for k in 0..4 {
                v += pow * s[k];
                pow *= n;
                v += pow * s[4 + k];
            }
            msg.push(v);
        }
        msg
    }

    /// The tables bound at `r`, lifted.
    fn bind(self, r: BinExt) -> Vec<Vec<BinExt>> {
        let pairs = self.field.len() / 2;
        let mut out = vec![dsig_field::poly::fold(&self.field, r)];
        out.extend(self.bits.iter().map(|b| fold_bits(b, pairs, r)));
        out
    }
}

/// The `GF(2)[X]` coefficient mask of `g` on every index of [`BitRound::g`], from the lifted bits
/// `b(X) = b0 + X (b0 + b1)` of `tables` bit tables.
fn bit_round_table(tables: usize, g: impl Fn(&[u8]) -> u8) -> Vec<u8> {
    (0..1usize << (2 * tables))
        .map(|idx| {
            let polys: Vec<u8> = (0..tables)
                .map(|t| {
                    let (b0, b1) = ((idx >> (2 * t)) & 1, (idx >> (2 * t + 1)) & 1);
                    (b0 | ((b0 ^ b1) << 1)) as u8
                })
                .collect();
            g(&polys)
        })
        .collect()
}

/// Product of two `GF(2)[X]` polynomials as coefficient masks.
fn poly2_mul(a: u8, b: u8) -> u8 {
    (0..8).filter(|&i| (a >> i) & 1 == 1).fold(0, |acc, i| acc ^ (b << i))
}

/// Specialized parallel round evaluator for `XorAndZkCo`'s degree-4 outer sumcheck
/// `g(X) = sum_j v0(X) * v1(X) * (v2(X) * v3(X) + v4(X))` at nodes `[0, 2, 3, 4]` (`0, X, X+1, X^2`).
fn outer_deg4_round(t0: &[BinExt], t1: &[BinExt], t2: &[BinExt], t3: &[BinExt], t4: &[BinExt]) -> [BinExt; 4] {
    const PAIRS: usize = 1 << 9;
    let pairs = t0.len() / 2;
    let blocks = pairs.div_ceil(PAIRS);
    dsig_field::par::fold_range(
        blocks,
        2,
        || [BinExt::ZERO; 4],
        |[mut s0, mut s2, mut s3, mut s4], blk| {
            let lo = blk * PAIRS;
            let hi = (lo + PAIRS).min(pairs);
            let len = hi - lo;
            let mut l0 = [BinExt::ZERO; PAIRS];
            let mut r0 = [BinExt::ZERO; PAIRS];
            let mut l2 = [BinExt::ZERO; PAIRS];
            let mut r2 = [BinExt::ZERO; PAIRS];
            let mut l3 = [BinExt::ZERO; PAIRS];
            let mut r3 = [BinExt::ZERO; PAIRS];
            let mut l4 = [BinExt::ZERO; PAIRS];
            let mut r4 = [BinExt::ZERO; PAIRS];
            for (k, j) in (lo..hi).enumerate() {
                let (a0, a1) = (t0[2 * j], t0[2 * j + 1]);
                let (b0, b1) = (t1[2 * j], t1[2 * j + 1]);
                let (c0, c1) = (t2[2 * j], t2[2 * j + 1]);
                let (d0, d1) = (t3[2 * j], t3[2 * j + 1]);
                let (e0, e1) = (t4[2 * j], t4[2 * j + 1]);
                let (da, db, dc, dd, de) = (a0 ^ a1, b0 ^ b1, c0 ^ c1, d0 ^ d1, e0 ^ e1);

                // Node 0
                l0[k] = a0 * b0;
                r0[k] = (c0 * d0) ^ e0;

                // Node 2 (X)
                let (ax, bx, cx, dx, ex) = (da.mul_x(), db.mul_x(), dc.mul_x(), dd.mul_x(), de.mul_x());
                let (a_2, b_2, c_2, d_2, e_2) = (a0 ^ ax, b0 ^ bx, c0 ^ cx, d0 ^ dx, e0 ^ ex);
                l2[k] = a_2 * b_2;
                r2[k] = (c_2 * d_2) ^ e_2;

                // Node 3 (X + 1)
                let (a_3, b_3, c_3, d_3, e_3) = (a_2 ^ da, b_2 ^ db, c_2 ^ dc, d_2 ^ dd, e_2 ^ de);
                l3[k] = a_3 * b_3;
                r3[k] = (c_3 * d_3) ^ e_3;

                // Node 4 (X^2)
                let (a_4, b_4, c_4, d_4, e_4) = (a0 ^ ax.mul_x(), b0 ^ bx.mul_x(), c0 ^ cx.mul_x(), d0 ^ dx.mul_x(), e0 ^ ex.mul_x());
                l4[k] = a_4 * b_4;
                r4[k] = (c_4 * d_4) ^ e_4;
            }
            s0 ^= dsig_binfield::ext::dot(&l0[..len], &r0[..len]);
            s2 ^= dsig_binfield::ext::dot(&l2[..len], &r2[..len]);
            s3 ^= dsig_binfield::ext::dot(&l3[..len], &r3[..len]);
            s4 ^= dsig_binfield::ext::dot(&l4[..len], &r4[..len]);
            [s0, s2, s3, s4]
        },
        |[a0, a2, a3, a4], [b0, b2, b3, b4]| [a0 ^ b0, a2 ^ b2, a3 ^ b3, a4 ^ b4],
    )
}

impl zk_sumcheck::RoundOracle for Oracle<'_> {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        let msg = match &self.first {
            Some(first) => first.message(degree),
            None if degree == 2 && self.tables.len() == 2 => {
                let [c0, c2] = if self.tables[0].len() >= 1 << 12 {
                    dsig_field::sumcheck::quadratic_message(&self.tables[0], &self.tables[1])
                } else {
                    dsig_binfield::ext::pair_products_c02(&self.tables[0], &self.tables[1])
                };
                let c1 = self.claim ^ c2;
                vec![c0, c0 ^ (c1 ^ c2.mul_x()).mul_x()]
            }
            None if degree == 4 && self.tables.len() == 5 => {
                outer_deg4_round(&self.tables[0], &self.tables[1], &self.tables[2], &self.tables[3], &self.tables[4]).to_vec()
            }
            None => dsig_field::sumcheck::multivariate_message(&self.tables, degree, &|v: &[BinExt]| (self.f)(v)),
        };
        let mut full = vec![msg[0], self.claim + msg[0]];
        full.extend_from_slice(&msg[1..]);
        self.last = full.clone();
        full
    }

    fn bind(&mut self, r: BinExt) {
        self.claim = dsig_field::poly::interpolate_at(&self.last, r);
        match self.first.take() {
            Some(first) => self.tables = first.bind(r),
            None => dsig_field::sumcheck::bind(&mut self.tables, r),
        }
    }
}

impl<'a> XorAndZkCo<'a> {
    pub fn segment_vars(circuit: &Circuit) -> usize {
        ZkShape::of(circuit).vars
    }

    /// The coprocessor on the segment `name`, which must have [`Self::segment_vars`] variables.
    pub fn new(layout: &Layout, name: &str, circuit: &'a Circuit) -> Result<Self, XorAndError> {
        let shape = ZkShape::of(circuit);
        match layout.id(name) {
            Some(seg) if layout.segment(seg).vars == shape.vars => Ok(Self { circuit, seg, shape }),
            _ => Err(XorAndError::Segment),
        }
    }

    /// Table position of segment index `i` (a wire, a blinding wire or an upper-half bit).
    pub fn position(&self, layout: &Layout, i: usize) -> usize {
        assert!(i < 1 << self.shape.vars, "inside the segment");
        layout.position(self.seg, i)
    }

    /// Write the wires `w`, uniform `r1, r2, r3`, zero padding below the upper half, and a
    /// uniform upper half, into the data half `words` of the table.
    pub fn fill(&self, layout: &Layout, w: &[bool], words: &mut [u64], rng: &mut XofRng) {
        assert_eq!(w.len(), self.circuit.wires(), "one value per wire");
        let half = 1usize << (self.shape.vars - 1);
        let r_end = self.shape.r(3, 0);
        for i in 0..1usize << self.shape.vars {
            let b = if i < w.len() {
                w[i]
            } else if i < r_end || i >= half {
                rng.next_u64() & 1 == 1
            } else {
                false
            };
            let p = layout.position(self.seg, i);
            words[p / 64] = (words[p / 64] & !(1 << (p % 64))) | ((b as u64) << (p % 64));
        }
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<Vec<BinExt>, XorAndError> {
        if layout.segments().get(self.seg.0).is_none_or(|s| s.vars != self.shape.vars) {
            return Err(XorAndError::Segment);
        }
        t.absorb(LABEL_ZK, self.circuit.digest());
        t.absorb(LABEL_ZK, &(self.seg.0 as u64).to_le_bytes());
        Ok(t.challenge_exts(self.shape.row_vars))
    }

    fn degrees(&self) -> Vec<Vec<usize>> {
        vec![vec![OUTER_DEGREE; self.shape.row_vars], vec![2; self.shape.vars]]
    }

    /// `L~(rho)`, the selector of the circuit's rows.
    fn live_eval(&self, e: &[BinExt]) -> BinExt {
        e[..self.circuit.rows.len()].iter().fold(BinExt::ZERO, |a, &x| a + x)
    }

    /// The constants' part `K` of the inner claim.
    fn constants(&self, e: &[BinExt], gamma: BinExt) -> BinExt {
        let g2 = gamma * gamma;
        self.circuit.rows.iter().zip(e).fold(BinExt::ZERO, |acc, (r, &ek)| {
            let mut s = BinExt::ZERO;
            if r.a.c {
                s += BinExt::ONE;
            }
            if r.b.c {
                s += gamma;
            }
            if r.c.c {
                s += g2;
            }
            acc + ek * s
        })
    }

    /// The inner weights `W` on the segment, the blinding rows included:
    /// `W = W_a + gamma (W_b + gamma W_c)` with `W_s(x) = sum_k eq(rho, k) [x in S_k]` (`[x = out_k]`
    /// joining `C_k`), each a sum of table entries alone. Workers own disjoint wire ranges, so the
    /// scatter needs no shared writes; a row reads only wires below its output, so a range starting
    /// at `lo` skips every row whose output is at most `lo`. Every worker rescans the forms, so a
    /// few ranges (each a cache-sized accumulator) beat one per thread.
    fn weights(&self, e: &[BinExt], gamma: BinExt) -> Vec<BinExt> {
        const WEIGHT_RANGES: usize = 8;
        let used = self.shape.r(3, 0);
        let inputs = self.circuit.inputs;
        let ranges = dsig_field::par::threads().clamp(1, WEIGHT_RANGES);
        let span = used.div_ceil(ranges);
        let parts: Vec<Vec<BinExt>> = dsig_field::par::map_range(ranges, 1, |p| {
            let (lo, hi) = (p * span, ((p + 1) * span).min(used));
            let mut acc = vec![[BinExt::ZERO; 3]; hi - lo];
            let first = lo.saturating_sub(inputs).min(self.circuit.rows.len());
            for (r, &ek) in self.circuit.rows[first..].iter().zip(&e[first..]) {
                for (slot, l) in [&r.a, &r.b, &r.c].into_iter().enumerate() {
                    for &i in &l.ws {
                        let i = i as usize;
                        if (lo..hi).contains(&i) {
                            acc[i - lo][slot] += ek;
                        }
                    }
                }
                let out = r.out as usize;
                if (lo..hi).contains(&out) {
                    acc[out - lo][2] += ek;
                }
            }
            for j in 0..1usize << BLIND_VARS {
                let ek = e[self.shape.r0 + j];
                for slot in 0..3 {
                    let i = self.shape.r(slot, j);
                    if let Some(entry) = i.checked_sub(lo).and_then(|d| acc.get_mut(d)) {
                        entry[slot] += ek;
                    }
                }
            }
            acc.into_iter().map(|[wa, wb, wc]| wa + gamma * (wb + gamma * wc)).collect()
        });
        let mut w = Vec::with_capacity(1 << self.shape.vars);
        for part in parts {
            w.extend(part);
        }
        w.resize(1 << self.shape.vars, BinExt::ZERO);
        w
    }

    /// `W~(rho')` from `e = eq(rho, .)` and `f = eq(rho', .)`.
    fn weight_eval(&self, e: &[BinExt], f: &[BinExt], gamma: BinExt) -> BinExt {
        const CHUNK: usize = 64;
        let rows = &self.circuit.rows;
        let blocks = rows.len().div_ceil(CHUNK);
        let (mut sa, mut sb, mut sc) = dsig_field::par::fold_range(
            blocks,
            16,
            || (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO),
            |(a, b, c), blk| {
                let lo = blk * CHUNK;
                let hi = (lo + CHUNK).min(rows.len());
                let len = hi - lo;
                let mut sa_buf = [BinExt::ZERO; CHUNK];
                let mut sb_buf = [BinExt::ZERO; CHUNK];
                let mut sc_buf = [BinExt::ZERO; CHUNK];
                for (idx, r) in rows[lo..hi].iter().enumerate() {
                    sa_buf[idx] = r.a.ws.iter().fold(BinExt::ZERO, |acc, &i| acc ^ f[i as usize]);
                    sb_buf[idx] = r.b.ws.iter().fold(BinExt::ZERO, |acc, &i| acc ^ f[i as usize]);
                    sc_buf[idx] = r.c.ws.iter().fold(f[r.out as usize], |acc, &i| acc ^ f[i as usize]);
                }
                let es = &e[lo..hi];
                (
                    a ^ dsig_binfield::ext::dot(es, &sa_buf[..len]),
                    b ^ dsig_binfield::ext::dot(es, &sb_buf[..len]),
                    c ^ dsig_binfield::ext::dot(es, &sc_buf[..len]),
                )
            },
            |(a0, b0, c0), (a1, b1, c1)| (a0 ^ a1, b0 ^ b1, c0 ^ c1),
        );
        for j in 0..1usize << BLIND_VARS {
            let ek = e[self.shape.r0 + j];
            sa += ek * f[self.shape.r(0, j)];
            sb += ek * f[self.shape.r(1, j)];
            sc += ek * f[self.shape.r(2, j)];
        }
        sa + gamma * (sb + gamma * sc)
    }

    fn claim(&self, layout: &Layout, rho2: &[BinExt], value: BinExt) -> ZkClaim {
        let mut point = layout.lift(self.seg, rho2);
        point.push(BinExt::ZERO);
        let top = self.shape.vars - 1;
        ZkClaim { point, value, blind: Blinding::Segment { coord: top, span: 0..top } }
    }

    /// The segment's bits, packed (`2^vars` bits).
    fn segment_words(&self, table: &ZkBits<'_>) -> Vec<u64> {
        let len = 1usize << self.shape.vars;
        let p0 = self.position(table.layout, 0);
        if p0.is_multiple_of(64) && len.is_multiple_of(64) && p0 + len <= 1 << table.layout.bit_vars() {
            return table.data_words[p0 / 64..(p0 + len) / 64].to_vec();
        }
        let mut words = vec![0u64; len.div_ceil(64)];
        for i in 0..len {
            words[i / 64] |= (table.bit(self.position(table.layout, i)) as u64) << (i % 64);
        }
        words
    }

    /// [`Self::row_vectors`] packed, from packed segment bits.
    fn packed_row_vectors(&self, m: &[u64]) -> [Vec<u64>; 3] {
        let size = 1usize << self.shape.row_vars;
        let rows = &self.circuit.rows;
        let words = dsig_field::par::map_range(size.div_ceil(64), 16, |w| {
            let (mut a, mut b, mut c) = (0u64, 0u64, 0u64);
            let lo = 64 * w;
            if lo < rows.len() {
                let hi = (lo + 64).min(rows.len());
                for (sh, r) in rows[lo..hi].iter().enumerate() {
                    a |= (eval_packed(&r.a, m) as u64) << sh;
                    b |= (eval_packed(&r.b, m) as u64) << sh;
                    c |= ((eval_packed(&r.c, m) ^ bit(m, r.out as usize)) as u64) << sh;
                }
            }
            (a, b, c)
        });
        let mut out = [Vec::with_capacity(words.len()), Vec::with_capacity(words.len()), Vec::with_capacity(words.len())];
        for (a, b, c) in words {
            out[0].push(a);
            out[1].push(b);
            out[2].push(c);
        }
        for j in 0..1usize << BLIND_VARS {
            let k = self.shape.r0 + j;
            for (which, v) in out.iter_mut().enumerate() {
                v[k / 64] |= (bit(m, self.shape.r(which, j)) as u64) << (k % 64);
            }
        }
        out
    }

    /// The row vectors `a, b, c` on the segment bits `m`, blinding rows included.
    pub fn row_vectors(&self, m: &[bool]) -> [Vec<bool>; 3] {
        let size = 1usize << self.shape.row_vars;
        let (mut a, mut b, mut c) = (vec![false; size], vec![false; size], vec![false; size]);
        for (k, r) in self.circuit.rows.iter().enumerate() {
            a[k] = r.a.eval(m);
            b[k] = r.b.eval(m);
            c[k] = r.c.eval(m) ^ m[r.out as usize];
        }
        for j in 0..1usize << BLIND_VARS {
            let k = self.shape.r0 + j;
            a[k] = m[self.shape.r(0, j)];
            b[k] = m[self.shape.r(1, j)];
            c[k] = m[self.shape.r(2, j)];
        }
        [a, b, c]
    }
}

impl ZkCoProver for XorAndZkCo<'_> {
    type Proof = XorAndZkProof;
    type Error = XorAndError;

    fn mask_degrees(&self, _layout: &Layout) -> Vec<Vec<usize>> {
        self.degrees()
    }

    fn prove_zk(
        &self,
        table: &ZkBits<'_>,
        masks: &[Char2Mask],
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<ZkProved<XorAndZkProof>, XorAndError> {
        let tau = self.bind(table.layout, t)?;
        let [outer_mask, inner_mask] = masks else { return Err(XorAndError::ProofShape) };
        let m = self.segment_words(table);
        let [a, b, c] = self.packed_row_vectors(&m);
        let size = 1usize << self.shape.row_vars;
        let mut live = vec![0u64; size.div_ceil(64)];
        for k in 0..self.circuit.rows.len() {
            live[k / 64] |= 1 << (k % 64);
        }
        let f_outer = |v: &[BinExt]| v[0] * v[1] * (v[2] * v[3] + v[4]);
        // Summand `eq L (a b + c)`; bit tables `L, a, b, c`.
        let g_outer = bit_round_table(4, |p| poly2_mul(p[0], poly2_mul(p[1], p[2]) ^ p[3]));
        let first = BitRound { field: eq_table(&tau), bits: vec![live, a, b, c], g: g_outer };
        let mut oracle = Oracle { first: Some(first), tables: Vec::new(), claim: BinExt::ZERO, f: &f_outer, last: Vec::new() };
        let degrees = self.degrees();
        let (outer, rho) = zk_sumcheck::prove(BinExt::ZERO, &mut oracle, &degrees[0], outer_mask, LABEL_OUTER, t);
        if !rows_hide(&rho) {
            return Err(XorAndError::Blinding);
        }
        let finals = [oracle.tables[2][0], oracle.tables[3][0], oracle.tables[4][0]];
        t.absorb_ext(LABEL_FINALS, &finals);
        let gamma = t.challenge_ext();
        let e = eq_table(&rho);
        let target = finals[0] + gamma * (finals[1] + gamma * finals[2]) + self.constants(&e, gamma);
        let f_inner = |v: &[BinExt]| v[0] * v[1];
        // Summand `W m`; bit table `m`.
        let first = BitRound { field: self.weights(&e, gamma), bits: vec![m], g: bit_round_table(1, |p| p[0]) };
        let mut oracle2 = Oracle { first: Some(first), tables: Vec::new(), claim: target, f: &f_inner, last: Vec::new() };
        let (inner, rho2) = zk_sumcheck::prove(target, &mut oracle2, &degrees[1], inner_mask, LABEL_INNER, t);
        let value = oracle2.tables[1][0];
        t.absorb_ext(LABEL_VALUE, &[value]);
        let queries = vec![
            MaskQueries { point: rho.clone(), evals: outer.mask_evals.clone() },
            MaskQueries { point: rho2.clone(), evals: inner.mask_evals.clone() },
        ];
        let claim = self.claim(table.layout, &rho2, value);
        Ok((XorAndZkProof { outer, finals, inner, value }, vec![claim], queries))
    }
}

impl ZkCoVerifier for XorAndZkCo<'_> {
    type Proof = XorAndZkProof;
    type Error = XorAndError;

    fn mask_degrees(&self, _layout: &Layout) -> Vec<Vec<usize>> {
        self.degrees()
    }

    fn verify_zk(&self, layout: &Layout, proof: &XorAndZkProof, t: &mut BinTranscript) -> Result<(Vec<ZkClaim>, Vec<MaskQueries>), XorAndError> {
        let tau = self.bind(layout, t)?;
        let degrees = self.degrees();
        let (rho, reduced, q1) =
            zk_sumcheck::verify(BinExt::ZERO, &proof.outer, &degrees[0], LABEL_OUTER, t).ok_or(XorAndError::ProofShape)?;
        if !rows_hide(&rho) {
            return Err(XorAndError::Blinding);
        }
        let e = eq_table(&rho);
        let [va, vb, vc] = proof.finals;
        if reduced != eq_eval(&tau, &rho) * self.live_eval(&e) * (va * vb + vc) {
            return Err(XorAndError::Outer);
        }
        t.absorb_ext(LABEL_FINALS, &proof.finals);
        let gamma = t.challenge_ext();
        let target = va + gamma * (vb + gamma * vc) + self.constants(&e, gamma);
        let (rho2, reduced2, q2) =
            zk_sumcheck::verify(target, &proof.inner, &degrees[1], LABEL_INNER, t).ok_or(XorAndError::ProofShape)?;
        t.absorb_ext(LABEL_VALUE, &[proof.value]);
        if reduced2 != self.weight_eval(&e, &eq_table(&rho2), gamma) * proof.value {
            return Err(XorAndError::Inner);
        }
        Ok((vec![self.claim(layout, &rho2, proof.value)], vec![q1, q2]))
    }
}

impl XorAndZkCo<'_> {
    /// The verifier's points `(rho, gamma, rho')` for `proof`, replayed on `t` from the state at
    /// which the spine runs this coprocessor. A verifier computes them anyway; tests and
    /// distinguishers use them to evaluate candidate assignments at the revealed points.
    pub fn replay_points(&self, layout: &Layout, proof: &XorAndZkProof, t: &mut BinTranscript) -> Option<(Vec<BinExt>, BinExt, Vec<BinExt>)> {
        let degrees = self.degrees();
        self.bind(layout, t).ok()?;
        let (rho, _, _) = zk_sumcheck::verify(BinExt::ZERO, &proof.outer, &degrees[0], LABEL_OUTER, t)?;
        t.absorb_ext(LABEL_FINALS, &proof.finals);
        let gamma = t.challenge_ext();
        let e = eq_table(&rho);
        let [va, vb, vc] = proof.finals;
        let target = va + gamma * (vb + gamma * vc) + self.constants(&e, gamma);
        let (rho2, _, _) = zk_sumcheck::verify(target, &proof.inner, &degrees[1], LABEL_INNER, t)?;
        Some((rho, gamma, rho2))
    }

    /// The values the proof reveals, `(a~(rho), b~(rho), c~(rho), m~(rho'))`, of the segment bits
    /// `m` at given points.
    pub fn revealed(&self, m: &[bool], rho: &[BinExt], rho2: &[BinExt]) -> [BinExt; 4] {
        let e = eq_table(rho);
        let dot = |v: &[bool]| v.iter().zip(&e).fold(BinExt::ZERO, |a, (&b, &x)| if b { a + x } else { a });
        let [a, b, c] = self.row_vectors(m);
        [dot(&a), dot(&b), dot(&c), segment_eval(m, rho2)]
    }
}

/// `m~(point)` of the segment bits `m` (tests and distinguishers).
pub fn segment_eval(m: &[bool], point: &[BinExt]) -> BinExt {
    m.iter().zip(eq_table(point)).fold(BinExt::ZERO, |a, (&b, e)| if b { a + e } else { a })
}
