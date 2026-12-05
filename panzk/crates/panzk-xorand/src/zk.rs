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

fn ext(b: bool) -> BinExt {
    BinExt::from_bit(b)
}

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

/// A masked sumcheck's witness: tables and the summand, with the running claim for node 1.
struct Oracle<'f> {
    tables: Vec<Vec<BinExt>>,
    claim: BinExt,
    f: &'f (dyn Fn(&[BinExt]) -> BinExt + Sync),
    last: Vec<BinExt>,
}

impl zk_sumcheck::RoundOracle for Oracle<'_> {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        let msg = dsig_field::sumcheck::multivariate_message(&self.tables, degree, &|v: &[BinExt]| (self.f)(v));
        let mut full = vec![msg[0], self.claim + msg[0]];
        full.extend_from_slice(&msg[1..]);
        self.last = full.clone();
        full
    }

    fn bind(&mut self, r: BinExt) {
        self.claim = dsig_field::poly::interpolate_at(&self.last, r);
        dsig_field::sumcheck::bind(&mut self.tables, r);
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
        if layout.segment(self.seg).vars != self.shape.vars {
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

    /// The inner weights `W` on the segment, the blinding rows included.
    fn weights(&self, e: &[BinExt], gamma: BinExt) -> Vec<BinExt> {
        let g2 = gamma * gamma;
        let mut w = vec![BinExt::ZERO; 1 << self.shape.vars];
        let add = |w: &mut [BinExt], l: &Lin, c: BinExt| l.ws.iter().for_each(|&i| w[i as usize] += c);
        for (r, &ek) in self.circuit.rows.iter().zip(e) {
            add(&mut w, &r.a, ek);
            add(&mut w, &r.b, gamma * ek);
            add(&mut w, &r.c, g2 * ek);
            w[r.out as usize] += g2 * ek;
        }
        for j in 0..1usize << BLIND_VARS {
            let ek = e[self.shape.r0 + j];
            w[self.shape.r(0, j)] += ek;
            w[self.shape.r(1, j)] += gamma * ek;
            w[self.shape.r(2, j)] += g2 * ek;
        }
        w
    }

    /// `W~(rho')` from `e = eq(rho, .)` and `f = eq(rho', .)`.
    fn weight_eval(&self, e: &[BinExt], f: &[BinExt], gamma: BinExt) -> BinExt {
        let sum = |l: &Lin| l.ws.iter().fold(BinExt::ZERO, |acc, &i| acc + f[i as usize]);
        let (mut sa, mut sb, mut sc) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
        for (r, &ek) in self.circuit.rows.iter().zip(e) {
            sa += ek * sum(&r.a);
            sb += ek * sum(&r.b);
            sc += ek * (sum(&r.c) + f[r.out as usize]);
        }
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
        let m: Vec<bool> = (0..1usize << self.shape.vars).map(|i| table.bit(self.position(table.layout, i))).collect();
        let [a, b, c] = self.row_vectors(&m);
        let size = 1usize << self.shape.row_vars;
        let live: Vec<BinExt> = (0..size).map(|k| ext(k < self.circuit.rows.len())).collect();
        let lift = |v: Vec<bool>| v.into_iter().map(ext).collect::<Vec<_>>();
        let f_outer = |v: &[BinExt]| v[0] * v[1] * (v[2] * v[3] + v[4]);
        let mut oracle = Oracle { tables: vec![eq_table(&tau), live, lift(a), lift(b), lift(c)], claim: BinExt::ZERO, f: &f_outer, last: Vec::new() };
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
        let mut oracle2 = Oracle { tables: vec![self.weights(&e, gamma), lift(m)], claim: target, f: &f_inner, last: Vec::new() };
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
