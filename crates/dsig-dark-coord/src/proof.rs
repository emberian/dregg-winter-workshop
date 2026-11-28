//! Succinct (`< 500 KiB` at 128-bit QROM security) collaborative 3-custodian and 1-provider
//! zero-knowledge proof engine over `F_p` (`Spartan` 2-stage Libra-masked sumcheck + combined-leaf
//! collaborative `dsig-whir`).
//!
//! Replaces the `0.713 GB .. 11.38 GB` ZKBoo gate-tape dump with a succinct proof while preserving
//! 1-of-3 passive custodian share confidentiality over `Role<L>` (`UnixRing`) and public Rung-5
//! integrity.

use crate::circuit::{Replicated, Shares};
use crate::committee::{Channels, Physical, Role};
use crate::poseidon2::{self, RATE, RF_HALF, RP, WIDTH};
use crate::{Digest, Error};
use dsig_field::ext5::dot_base;
use dsig_field::keccak::{DIGEST_BYTES, hash_node};
use dsig_field::poly::{eq_eval, eq_table, horner};
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript, par};
use dsig_whir::domain::{
    bit_reverse, encode, fiber_base, fiber_point, fold_fiber, mobius, mono_table, pow_point,
    to_fibers, zeta,
};
use dsig_whir::merkle::{MerkleTree, hash_leaf0, hash_leaf_ext, hash_leaves, root_from_opening};
use dsig_whir::proof::{Opening, RoundProof, WhirProof};
use dsig_whir::schedule::{Regime, RoundSpec, Schedule};
use dsig_whir::sumcheck::{
    Term, add_base_pow_terms, add_ext_term, dense_message, final_weighted_sum, fold_coeffs,
    fold_hyper, inner, powers_from_one, sumcheck_step,
};
use dsig_whir::zk::Blinding;
use std::array;

/// Wire index into `w[0..num_wires]`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Wire(pub u32);

/// Affine `F_p` combination `c0 + sum_j coeff_j * w_{idx_j}`.
#[derive(Clone, Debug, Default)]
pub(crate) struct Lin {
    pub c0: Fp,
    pub terms: Vec<(u32, Fp)>,
}

impl Lin {
    pub fn zero() -> Self {
        Self { c0: Fp::ZERO, terms: Vec::new() }
    }
    pub fn constant(c0: Fp) -> Self {
        Self { c0, terms: Vec::new() }
    }
    pub fn u64(x: u64) -> Self {
        Self::constant(Fp::new(x))
    }
    pub fn wire(w: Wire) -> Self {
        Self { c0: Fp::ZERO, terms: vec![(w.0, Fp::ONE)] }
    }
    pub fn scale(&self, k: Fp) -> Self {
        if k == Fp::ZERO {
            return Self::zero();
        }
        Self {
            c0: self.c0 * k,
            terms: self.terms.iter().map(|&(i, c)| (i, c * k)).collect(),
        }
    }
    pub fn add_assign(&mut self, rhs: &Self) {
        self.c0 += rhs.c0;
        for &(idx, c) in &rhs.terms {
            if c == Fp::ZERO {
                continue;
            }
            if let Some(slot) = self.terms.iter_mut().find(|(i, _)| *i == idx) {
                slot.1 += c;
            } else {
                self.terms.push((idx, c));
            }
        }
        self.terms.retain(|&(_, c)| c != Fp::ZERO);
    }
    pub fn add(&self, rhs: &Self) -> Self {
        let mut out = self.clone();
        out.add_assign(rhs);
        out
    }
    pub fn sub(&self, rhs: &Self) -> Self {
        let mut out = self.clone();
        out.c0 -= rhs.c0;
        for &(idx, c) in &rhs.terms {
            if c == Fp::ZERO {
                continue;
            }
            if let Some(slot) = out.terms.iter_mut().find(|(i, _)| *i == idx) {
                slot.1 -= c;
            } else {
                out.terms.push((idx, -c));
            }
        }
        out.terms.retain(|&(_, c)| c != Fp::ZERO);
        out
    }
    pub fn eval_fp(&self, w: &[Fp]) -> Fp {
        let mut acc = self.c0;
        for &(i, c) in &self.terms {
            acc += c * w[i as usize];
        }
        acc
    }
    pub fn eval_sh(&self, w: &[Shares<Fp>]) -> Shares<Fp> {
        let mut acc = poseidon2::add_pub_fp(Shares::default(), self.c0);
        for &(i, c) in &self.terms {
            acc = poseidon2::add_fp(acc, poseidon2::scale_fp(w[i as usize], c));
        }
        acc
    }
}

impl core::ops::Add for Lin {
    type Output = Lin;
    fn add(self, rhs: Lin) -> Lin {
        Lin::add(&self, &rhs)
    }
}

/// Bilinear equation `a(w) * b(w) - c(w) == 0`.
#[derive(Clone, Debug)]
pub(crate) struct QuadRow {
    pub a: Lin,
    pub b: Lin,
    pub c: Lin,
}

/// Derived quadratic multiplication `w_dst = a(w) * b(w)` grouped by depth for batched MPC.
#[derive(Clone, Debug)]
pub(crate) struct MulStep {
    pub dst: u32,
    pub a: Lin,
    pub b: Lin,
    pub depth: u16,
}

pub(crate) struct Tape {
    pub base_ids: Vec<u32>,
    pub num_wires: usize,
    pub wire_depth: Vec<u16>,
    pub muls: Vec<MulStep>,
    pub rows: Vec<QuadRow>,
    pub invalid: bool,
}

impl Tape {
    pub fn new() -> Self {
        Self {
            base_ids: Vec::new(),
            num_wires: 0,
            wire_depth: Vec::new(),
            muls: Vec::new(),
            rows: Vec::new(),
            invalid: false,
        }
    }

    /// Allocate a base witness wire (value supplied by `fill_clear` / `fill_mpc`).
    pub fn alloc_base(&mut self) -> Wire {
        let id = self.num_wires as u32;
        self.base_ids.push(id);
        self.num_wires += 1;
        self.wire_depth.push(0);
        Wire(id)
    }

    /// Allocate a base boolean wire (`w * (1 - w) == 0`).
    pub fn alloc_bit(&mut self) -> Lin {
        let w = Lin::wire(self.alloc_base());
        self.push_eq_zero(w.clone(), Lin::u64(1).sub(&w));
        w
    }

    /// Enforce `a(w) * b(w) == c(w)`.
    pub fn push_row(&mut self, a: Lin, b: Lin, c: Lin) {
        self.rows.push(QuadRow { a, b, c });
    }

    /// Enforce `a(w) * b(w) == 0`.
    pub fn push_eq_zero(&mut self, a: Lin, b: Lin) {
        self.push_row(a, b, Lin::zero());
    }

    /// Enforce `lhs(w) == rhs(w)` via `(lhs - rhs) * 1 == 0`.
    pub fn push_lin_eq(&mut self, lhs: &Lin, rhs: &Lin) {
        self.push_row(lhs.sub(rhs), Lin::u64(1), Lin::zero());
    }

    fn lin_depth(&self, l: &Lin) -> u16 {
        l.terms.iter().map(|&(i, _)| self.wire_depth[i as usize]).max().unwrap_or(0)
    }

    /// Multiply two linear forms, allocating a derived wire `w_dst = a(w) * b(w)`.
    pub fn mul(&mut self, a: &Lin, b: &Lin) -> Lin {
        let id = self.num_wires as u32;
        let depth = self.lin_depth(a).max(self.lin_depth(b)) + 1;
        self.num_wires += 1;
        self.wire_depth.push(depth);
        let out = Lin::wire(Wire(id));
        self.muls.push(MulStep { dst: id, a: a.clone(), b: b.clone(), depth });
        self.push_row(a.clone(), b.clone(), out.clone());
        out
    }

    /// Append the width-16 `Poseidon2` permutation (`R_F = 8`, `R_P = 22`, `x^3` S-box) over
    /// `s`, reading the single shared round-constant table [`poseidon2::consts`].
    pub fn permute_poseidon2(&mut self, s: &mut [Lin; WIDTH]) {
        let rc = poseidon2::consts();

        poseidon2::mat_external(s);
        for r in 0..RF_HALF {
            for i in 0..WIDTH {
                let x = s[i].add(&Lin::constant(rc.ext_init[r][i]));
                let sq = self.mul(&x, &x);
                s[i] = self.mul(&sq, &x);
            }
            poseidon2::mat_external(s);
        }
        for r in 0..RP {
            let x = s[0].add(&Lin::constant(rc.internal[r]));
            let sq = self.mul(&x, &x);
            s[0] = self.mul(&sq, &x);
            let mut sum = Lin::zero();
            for item in s.iter() {
                sum.add_assign(item);
            }
            s[0] = sum.sub(&s[0]).sub(&s[0]);
            for (i, slot) in s.iter_mut().enumerate().skip(1) {
                *slot = sum.add(&slot.scale(Fp::new(1u64 << (i - 1))));
            }
        }
        for r in 0..RF_HALF {
            for i in 0..WIDTH {
                let x = s[i].add(&Lin::constant(rc.ext_term[r][i]));
                let sq = self.mul(&x, &x);
                s[i] = self.mul(&sq, &x);
            }
            poseidon2::mat_external(s);
        }
    }

    /// Enforce `Poseidon2(header, body_u32_pairs) == expected_digest`.
    pub fn enforce_seal(&mut self, header: [u64; 4], body_len: usize, elems: &[Lin], expected: &Digest) {
        debug_assert_eq!(elems.len(), 2 * body_len);
        let Some(want) = poseidon2::unpack_digest(expected) else {
            self.invalid = true;
            // Unsatisfiable equation `1 * 1 == 0` so malformed digests never verify.
            self.push_row(Lin::u64(1), Lin::u64(1), Lin::zero());
            return;
        };
        let pre = poseidon2::header_state(header, body_len);
        let mut s: [Lin; WIDTH] = array::from_fn(|i| Lin::constant(pre[i]));
        for chunk in elems.chunks(RATE) {
            for (i, x) in chunk.iter().enumerate() {
                s[i] = s[i].add(x);
            }
            self.permute_poseidon2(&mut s);
        }
        for l in 0..6 {
            self.push_lin_eq(&s[l], &Lin::constant(want[l]));
        }
    }

    pub fn complete_clear(&self, base: Vec<Fp>) -> Result<Vec<Fp>, Error> {
        if self.invalid || base.len() != self.base_ids.len() {
            return Err(Error::Certificate);
        }
        let mut w = vec![Fp::ZERO; self.num_wires];
        for (&id, v) in self.base_ids.iter().zip(base) {
            w[id as usize] = v;
        }
        for step in &self.muls {
            w[step.dst as usize] = step.a.eval_fp(&w) * step.b.eval_fp(&w);
        }
        for row in &self.rows {
            if row.a.eval_fp(&w) * row.b.eval_fp(&w) != row.c.eval_fp(&w) {
                return Err(Error::Certificate);
            }
        }
        Ok(w)
    }

    pub fn complete_mpc(&self, c: &mut impl Physical, base: Vec<Shares<Fp>>) -> Result<Vec<Shares<Fp>>, Error> {
        if self.invalid || base.len() != self.base_ids.len() {
            return Err(Error::Certificate);
        }
        let mut w = vec![Shares::default(); self.num_wires];
        for (&id, v) in self.base_ids.iter().zip(base) {
            w[id as usize] = v;
        }
        let max_d = self.muls.iter().map(|m| m.depth).max().unwrap_or(0);
        for d in 1..=max_d {
            let mut idxs = Vec::new();
            let mut lhs = Vec::new();
            let mut rhs = Vec::new();
            for step in &self.muls {
                if step.depth == d {
                    idxs.push(step.dst as usize);
                    lhs.push(step.a.eval_sh(&w));
                    rhs.push(step.b.eval_sh(&w));
                }
            }
            let prods = c.mul_fp_vec(&lhs, &rhs);
            for (dst, p) in idxs.into_iter().zip(prods) {
                w[dst] = p;
            }
        }
        c.status()?;
        Ok(w)
    }
}

pub(crate) trait Relation {
    fn statement(&self) -> Digest;
    fn width(&self) -> usize;
    fn build_tape(&self, t: &mut Tape);
    fn fill_clear(&self, input: &[u64]) -> Result<Vec<Fp>, Error>;
    fn fill_mpc(&self, c: &mut impl Physical, input: &[Shares<u64>]) -> Result<Vec<Shares<Fp>>, Error>;
    fn public_wire_claims(&self) -> Vec<(u32, Fp)> {
        Vec::new()
    }
}

pub(crate) struct Layout {
    pub n_row: usize,
    pub n_w: usize,
    pub blind_start: usize,   // 28 blinding wires: u[7], v[7], y[7], z[7]
    pub libra1_start: usize,  // 20 * n_row Fp cells for Stage-1 Libra
    pub libra2_base: usize,   // (1 << n_w) - 1024 for Stage-2 Libra
}

impl Tape {
    pub fn finalize_layout(&mut self) -> Layout {
        let blind_start = self.num_wires;
        self.num_wires += 28;
        self.wire_depth.resize(self.num_wires, 0);
        for t in 0..7 {
            let u = Lin::wire(Wire((blind_start + t) as u32));
            self.push_row(u, Lin::zero(), Lin::zero());
        }
        for t in 0..7 {
            let v = Lin::wire(Wire((blind_start + 7 + t) as u32));
            self.push_row(Lin::zero(), v, Lin::zero());
        }
        for t in 0..7 {
            let y = Lin::wire(Wire((blind_start + 14 + t) as u32));
            self.push_row(y.clone(), Lin::u64(1), y);
        }
        let n_row = self.rows.len().max(4).next_power_of_two().trailing_zeros() as usize;
        let libra1_start = self.num_wires;
        let needed = libra1_start + 20 * n_row + 1024;
        let n_w = needed.next_power_of_two().trailing_zeros().max(11) as usize;
        let libra2_base = (1usize << n_w) - 1024;
        assert!(libra1_start + 20 * n_row <= libra2_base);
        assert!(n_w <= 30);
        Layout { n_row, n_w, blind_start, libra1_start, libra2_base }
    }
}

#[inline]
fn ext_basis(l: usize) -> Ext5 {
    let mut a = [Fp::ZERO; 5];
    a[l] = Fp::ONE;
    Ext5(a)
}

#[inline]
fn eval_quad_cell(cells: [Fp; 4], x: Ext5) -> Ext5 {
    let x2 = x.square();
    let (y0, y1) = (x, x2);
    let (ny0, ny1) = (Ext5::ONE - y0, Ext5::ONE - y1);
    ny0 * ny1 * cells[0] + y0 * ny1 * cells[1] + ny0 * y1 * cells[2] + y0 * y1 * cells[3]
}

fn bit_ext(val: usize, b: usize) -> Ext5 {
    if (val >> b) & 1 == 1 { Ext5::ONE } else { Ext5::ZERO }
}

fn libra2_eval_point(n_w: usize, l: usize, k: usize, r: Ext5) -> Vec<Ext5> {
    let mut pt = Vec::with_capacity(n_w);
    pt.push(r);
    pt.push(r.square());
    for b in 0..5 {
        pt.push(bit_ext(k, b));
    }
    for b in 0..3 {
        pt.push(bit_ext(l, b));
    }
    pt.resize(n_w, Ext5::ONE);
    pt
}

fn libra2_avg_point(n_w: usize, l: usize, corner: Fp) -> Vec<Ext5> {
    let c = Ext5::from_base(corner);
    let half = Ext5::from_base(Fp::TWO.inverse());
    let mut pt = Vec::with_capacity(n_w);
    pt.push(c);
    pt.push(c);
    for _ in 0..5 {
        pt.push(half);
    }
    for b in 0..3 {
        pt.push(bit_ext(l, b));
    }
    pt.resize(n_w, Ext5::ONE);
    pt
}

/// Interpolate `h(X)` of degree `<= 3` from `[h(0), h(1), h(2), h(3)]` at `r`.
fn interp_deg3(y: [Ext5; 4], r: Ext5) -> Ext5 {
    let inv2 = Fp::TWO.inverse();
    let inv6 = Fp::new(6).inverse();
    let d0 = y[0];
    let d1 = y[1] - y[0];
    let d2 = y[2] - y[1] - d1;
    let d3 = y[3] - y[2] - (y[2] - y[1]) - d2;
    let t1 = r;
    let t2 = r * (r - Ext5::ONE) * inv2;
    let t3 = r * (r - Ext5::ONE) * (r - Ext5::from_base(Fp::TWO)) * inv6;
    d0 + d1 * t1 + d2 * t2 + d3 * t3
}

/// Build inner Spartan sumcheck weight vector `K in Ext5^{2^n_w}` and scalar target.
fn build_inner_weights(
    tape: &Tape,
    lay: &Layout,
    r_m: &[Ext5],
    v_l: Ext5,
    v_r: Ext5,
    v_o: Ext5,
    s_g1: Ext5,
    g1_at_rm: Ext5,
    alpha: [Ext5; 5],
) -> (Vec<Ext5>, Ext5) {
    let eq_rm = eq_table(r_m);
    let mut k_vec = vec![Ext5::ZERO; 1 << lay.n_w];
    let mut c0_sum = Ext5::ZERO;
    for (m, row) in tape.rows.iter().enumerate() {
        let w_m = eq_rm[m];
        for (lin, a_i) in [(&row.a, alpha[0]), (&row.b, alpha[1]), (&row.c, alpha[2])] {
            let coeff = w_m * a_i;
            c0_sum += coeff * lin.c0;
            for &(idx, c) in &lin.terms {
                k_vec[idx as usize] += coeff * c;
            }
        }
    }
    // `alpha[3]` checks `S_G1 = 2^{n_row - 1} * sum_{k, l} e_l * (f(0,0) + f(1,1))`.
    let scale_s1 = Fp::new(1u64 << (lay.n_row - 1));
    for k in 0..lay.n_row {
        let rk = r_m[k];
        let rk2 = rk.square();
        let (ny0, ny1) = (Ext5::ONE - rk, Ext5::ONE - rk2);
        let weights_rm = [ny0 * ny1, rk * ny1, ny0 * rk2, rk * rk2];
        for l in 0..5 {
            let base = lay.libra1_start + (5 * k + l) * 4;
            let el = ext_basis(l);
            let s_wt = alpha[3] * (el * scale_s1);
            k_vec[base] += s_wt;
            k_vec[base + 3] += s_wt;
            for c in 0..4 {
                k_vec[base + c] += alpha[4] * el * weights_rm[c];
            }
        }
    }
    let target = alpha[0] * v_l + alpha[1] * v_r + alpha[2] * v_o + alpha[3] * s_g1 + alpha[4] * g1_at_rm - c0_sum;
    (k_vec, target)
}

#[derive(Clone, Debug)]
struct ExtraR0 {
    base: Vec<Fp>,
    ext: Vec<Ext5>,
    salts: Vec<[u8; 32]>,
}

/// Succinct public proof (`< 500 KiB` across `N = 64..1024` at 128-bit QROM security).
#[derive(Clone)]
pub struct Proof {
    parties: u8,
    root0: Digest,
    nonces: Vec<[u8; 32]>,
    s_g1: Ext5,
    sc1_rounds: Vec<[Ext5; 3]>,
    v_lro: [Ext5; 3],
    g1_eval: Ext5,
    s00: [Ext5; 5],
    s11: [Ext5; 5],
    sc2_rounds: Vec<[Ext5; 3]>,
    w_eval: Ext5,
    g2_evals: Vec<[Ext5; 5]>,
    whir_bytes: Vec<u8>,
    extra_r0: Vec<ExtraR0>,
}

impl Proof {
    pub fn payload_bytes(&self) -> usize {
        let mut buf = Vec::new();
        let _ = self.write_to(&mut buf);
        buf.len()
    }

    pub fn write_to(&self, w: &mut impl std::io::Write) -> std::io::Result<()> {
        let put_u32 = |w: &mut dyn std::io::Write, n: usize| w.write_all(&(n as u32).to_le_bytes());
        let put_ext = |w: &mut dyn std::io::Write, e: &Ext5| w.write_all(&e.to_bytes());
        w.write_all(&[self.parties])?;
        w.write_all(&self.root0)?;
        for n in &self.nonces {
            w.write_all(n)?;
        }
        put_ext(w, &self.s_g1)?;
        put_u32(w, self.sc1_rounds.len())?;
        for r in &self.sc1_rounds {
            for e in r {
                put_ext(w, e)?;
            }
        }
        for e in &self.v_lro {
            put_ext(w, e)?;
        }
        put_ext(w, &self.g1_eval)?;
        for e in &self.s00 {
            put_ext(w, e)?;
        }
        for e in &self.s11 {
            put_ext(w, e)?;
        }
        put_u32(w, self.sc2_rounds.len())?;
        for r in &self.sc2_rounds {
            for e in r {
                put_ext(w, e)?;
            }
        }
        put_ext(w, &self.w_eval)?;
        for row in &self.g2_evals {
            for e in row {
                put_ext(w, e)?;
            }
        }
        put_u32(w, self.whir_bytes.len())?;
        w.write_all(&self.whir_bytes)?;
        for ex in &self.extra_r0 {
            put_u32(w, ex.base.len())?;
            for b in &ex.base {
                w.write_all(&b.to_bytes())?;
            }
            put_u32(w, ex.ext.len())?;
            for e in &ex.ext {
                put_ext(w, e)?;
            }
            put_u32(w, ex.salts.len())?;
            for s in &ex.salts {
                w.write_all(s)?;
            }
        }
        Ok(())
    }

    #[cfg(test)]
    pub(crate) fn damage(&mut self) {
        self.w_eval.0[0] += Fp::ONE;
    }
}

pub(crate) fn take<const N: usize>(r: &mut impl std::io::Read) -> Result<[u8; N], Error> {
    let mut bytes = [0; N];
    r.read_exact(&mut bytes).map_err(|_| Error::Encoding)?;
    Ok(bytes)
}

pub(crate) fn at_end(r: &mut impl std::io::Read) -> Result<(), Error> {
    match r.read(&mut [0]) {
        Ok(0) => Ok(()),
        _ => Err(Error::Encoding),
    }
}

pub(crate) fn to_words(bytes: &[u8]) -> Vec<u64> {
    bytes
        .chunks(8)
        .map(|c| {
            let mut w = [0; 8];
            w[..c.len()].copy_from_slice(c);
            u64::from_le_bytes(w)
        })
        .collect()
}

fn read_ext(r: &mut impl std::io::Read) -> Result<Ext5, Error> {
    Ext5::from_bytes(&take::<40>(r)?).ok_or(Error::Encoding)
}

fn read_u32_bounded(r: &mut impl std::io::Read, max: usize) -> Result<usize, Error> {
    let n = u32::from_le_bytes(take::<4>(r)?) as usize;
    if n > max {
        return Err(Error::Encoding);
    }
    Ok(n)
}

fn whir_schedule(n_w: usize) -> Schedule {
    Schedule::optimized(n_w, Regime::JohnsonLinear, 128.0, true).expect("schedule feasible")
}

fn schedule_descriptor(s: &Schedule) -> Vec<u8> {
    let mut out = b"dark-coord/whir/v1".to_vec();
    let mut put = |x: usize| out.extend_from_slice(&(x as u64).to_le_bytes());
    put(s.config.num_vars);
    put(s.config.regime.tag() as usize);
    put(s.vars);
    put(s.blind_cells);
    put(s.mask_dim);
    put(s.ood0);
    put(s.rounds.len());
    for r in &s.rounds {
        put(r.fold_vars);
        put(r.log_domain);
        put(r.dim);
        put(r.queries);
        put(r.ood_next);
    }
    put(s.final_vars);
    put(s.final_dim);
    out
}

fn combine_leaf_digests(ds: &[Digest]) -> Digest {
    if ds.len() == 1 {
        ds[0]
    } else {
        hash_node(&hash_node(&ds[0], &ds[1]), &ds[2])
    }
}

fn sample_whir_queries(t: &mut Transcript, spec: &RoundSpec) -> Vec<usize> {
    let bits = spec.log_domain - spec.fold_vars;
    let mut q: Vec<usize> = (0..spec.queries).map(|_| t.challenge_index(bits)).collect();
    q.sort_unstable();
    q.dedup();
    q
}

fn build_whir_claims(
    lay: &Layout,
    r_w: &[Ext5],
    p: &Proof,
    pub_wires: &[(u32, Fp)],
) -> Vec<(Vec<Ext5>, Ext5)> {
    let mut claims = Vec::with_capacity(1 + 10 + 5 * lay.n_w + pub_wires.len());
    claims.push((r_w.to_vec(), p.w_eval));
    for l in 0..5 {
        claims.push((libra2_avg_point(lay.n_w, l, Fp::ZERO), p.s00[l]));
        claims.push((libra2_avg_point(lay.n_w, l, Fp::ONE), p.s11[l]));
    }
    for (k, rk) in r_w.iter().copied().enumerate() {
        for l in 0..5 {
            claims.push((libra2_eval_point(lay.n_w, l, k, rk), p.g2_evals[k][l]));
        }
    }
    for &(wire_idx, pub_val) in pub_wires {
        let pt: Vec<Ext5> = (0..lay.n_w).map(|b| bit_ext(wire_idx as usize, b)).collect();
        claims.push((pt, Ext5::from_base(pub_val)));
    }
    claims
}

fn verify_collab_whir(
    s: &Schedule,
    p: &Proof,
    claims: &[(Vec<Ext5>, Ext5)],
    t: &mut Transcript,
) -> Result<(), Error> {
    let wp = WhirProof::from_bytes(&p.whir_bytes).map_err(|_| Error::Encoding)?;
    let parties = p.parties as usize;
    let m = s.vars;
    if wp.ood.len() != s.ood0 || wp.rounds.len() != s.rounds.len() || wp.final_poly.len() != s.final_dim {
        return Err(Error::Shape);
    }
    t.absorb(b"whir/claims", &(claims.len() as u64).to_le_bytes());
    for (z, v) in claims {
        t.absorb_ext(b"whir/claim-point", z);
        t.absorb_ext(b"whir/claim-value", &[*v]);
    }
    let omegas = t.challenge_exts(s.ood0);
    t.absorb_ext(b"whir/ood", &wp.ood);
    let gamma = t.challenge_ext();
    let mut sigma = Ext5::ZERO;
    let mut coef = Ext5::ONE;
    let mut terms = Vec::with_capacity(claims.len() + omegas.len());
    for (mut pt, val) in claims
        .iter()
        .map(|(z, v)| (z.clone(), *v))
        .chain(omegas.iter().zip(&wp.ood).map(|(w, v)| (pow_point(*w, m), *v)))
    {
        pt.resize(m, Ext5::ZERO);
        sigma += coef * val;
        terms.push(Term { coef, offset: 0, point: pt });
        coef *= gamma;
    }
    let mut r_all = Vec::with_capacity(m);
    let mut root = p.root0;
    let last = s.rounds.len() - 1;
    for (i, (spec, rp)) in s.rounds.iter().zip(&wp.rounds).enumerate() {
        if rp.sumcheck.len() != spec.fold_vars
            || rp.mask_claim.is_some() != (i == 0)
            || rp.next_root.is_some() != (i < last)
            || rp.next_ood.len() != spec.ood_next
        {
            return Err(Error::Shape);
        }
        let mut r = Vec::with_capacity(spec.fold_vars);
        for msg in &rp.sumcheck {
            let (ri, next) = sumcheck_step(t, sigma, *msg);
            sigma = next;
            r.push(ri);
        }
        r_all.extend_from_slice(&r);
        let beta = rp.mask_claim.map(|mu| {
            t.absorb_ext(b"whir/mask", &[mu]);
            let b = t.challenge_ext();
            sigma += b * mu;
            b
        });
        let fold_round = |queries: &[usize]| -> Result<Vec<Ext5>, Error> {
            let d = queries.len();
            let width = 1usize << spec.fold_vars;
            let o0 = &rp.opening;
            if i == 0 {
                if o0.base.len() != d * width || o0.ext.len() != d || o0.salts.len() != d {
                    return Err(Error::Shape);
                }
                for ex in &p.extra_r0 {
                    if ex.base.len() != d * width || ex.ext.len() != d || ex.salts.len() != d {
                        return Err(Error::Shape);
                    }
                }
                let b_chal = beta.ok_or(Error::Certificate)?;
                let mut leaves = Vec::with_capacity(d);
                let mut values = Vec::with_capacity(d);
                for (qi, &q) in queries.iter().enumerate() {
                    let mut ds = Vec::with_capacity(parties);
                    let mut sum_base = vec![Ext5::ZERO; width];
                    let mut sum_mask = Ext5::ZERO;
                    for party in 0..parties {
                        let (bs, ex, sl) = if party == 0 {
                            (&o0.base[qi * width..(qi + 1) * width], o0.ext[qi], &o0.salts[qi])
                        } else {
                            let e = &p.extra_r0[party - 1];
                            (&e.base[qi * width..(qi + 1) * width], e.ext[qi], &e.salts[qi])
                        };
                        ds.push(hash_leaf0(Some(&p.nonces[party]), Some(sl), bs, Some(ex)));
                        for (acc, &v) in sum_base.iter_mut().zip(bs) {
                            *acc += Ext5::from_base(v);
                        }
                        sum_mask += ex;
                    }
                    leaves.push((q, combine_leaf_digests(&ds)));
                    let (x0, zt) = fiber_base(spec.log_domain, spec.fold_vars, q);
                    values.push(fold_fiber(&sum_base, x0, zt, &r) + b_chal * sum_mask);
                }
                if root_from_opening(spec.log_domain - spec.fold_vars, &leaves, &o0.siblings).as_ref() != Some(&root) {
                    return Err(Error::Certificate);
                }
                Ok(values)
            } else {
                if !o0.base.is_empty() || o0.ext.len() != d * width || !o0.salts.is_empty() {
                    return Err(Error::Shape);
                }
                let mut leaves = Vec::with_capacity(d);
                let mut values = Vec::with_capacity(d);
                for (qi, &q) in queries.iter().enumerate() {
                    let fib = &o0.ext[qi * width..(qi + 1) * width];
                    leaves.push((q, hash_leaf_ext(fib)));
                    let (x0, zt) = fiber_base(spec.log_domain, spec.fold_vars, q);
                    values.push(fold_fiber(fib, x0, zt, &r));
                }
                if root_from_opening(spec.log_domain - spec.fold_vars, &leaves, &o0.siblings).as_ref() != Some(&root) {
                    return Err(Error::Certificate);
                }
                Ok(values)
            }
        };
        if i < last {
            let next_root = rp.next_root.ok_or(Error::Shape)?;
            t.absorb_digest(b"whir/root", &next_root);
            let omegas_i = t.challenge_exts(spec.ood_next);
            t.absorb_ext(b"whir/ood", &rp.next_ood);
            let queries = sample_whir_queries(t, spec);
            let shift = fold_round(&queries)?;
            let gamma_i = t.challenge_ext();
            let cs = powers_from_one(gamma_i, omegas_i.len() + queries.len());
            let offset = r_all.len();
            let ys = queries.iter().map(|&q| Ext5::from_base(fiber_point(spec.log_domain, spec.fold_vars, q)));
            for ((c, v), y) in cs.iter().zip(rp.next_ood.iter().chain(&shift)).zip(omegas_i.into_iter().chain(ys)) {
                sigma += *c * *v;
                terms.push(Term { coef: *c, offset, point: pow_point(y, m - offset) });
            }
            root = next_root;
        } else {
            t.absorb_ext(b"whir/final", &wp.final_poly);
            let queries = sample_whir_queries(t, spec);
            let folded = fold_round(&queries)?;
            for (&q, v) in queries.iter().zip(&folded) {
                let y = Ext5::from_base(fiber_point(spec.log_domain, spec.fold_vars, q));
                if horner(&wp.final_poly, y) != *v {
                    return Err(Error::Certificate);
                }
            }
        }
    }
    if final_weighted_sum(&terms, &r_all, &wp.final_poly, s.final_vars) != sigma {
        return Err(Error::Certificate);
    }
    Ok(())
}

pub(crate) fn verify(rel: &impl Relation, p: &Proof) -> Result<(), Error> {
    let mut tape = Tape::new();
    rel.build_tape(&mut tape);
    if tape.invalid {
        return Err(Error::Certificate);
    }
    let lay = tape.finalize_layout();
    let parties = p.parties as usize;
    if !matches!(parties, 1 | 3)
        || p.nonces.len() != parties
        || p.extra_r0.len() != parties - 1
        || p.sc1_rounds.len() != lay.n_row
        || p.sc2_rounds.len() != lay.n_w
        || p.g2_evals.len() != lay.n_w
    {
        return Err(Error::Shape);
    }
    let sched = whir_schedule(lay.n_w);
    let mut fs = Transcript::new(b"dark-coord/spartan-whir/v1");
    fs.absorb_digest(b"statement", &rel.statement());
    fs.absorb(b"whir-desc", &schedule_descriptor(&sched));
    fs.absorb(b"parties", &[p.parties]);
    fs.absorb_digest(b"root0", &p.root0);
    for n in &p.nonces {
        fs.absorb(b"nonce", n);
    }
    let tau = fs.challenge_exts(lay.n_row);
    fs.absorb_ext(b"s_g1", &[p.s_g1]);
    let rho1 = fs.challenge_ext();
    let mut claim1 = rho1 * p.s_g1;
    let mut r_m = Vec::with_capacity(lay.n_row);
    for &[h0, h2, h3] in &p.sc1_rounds {
        let h1 = claim1 - h0;
        fs.absorb_ext(b"sc1", &[h0, h2, h3]);
        let rk = fs.challenge_ext();
        claim1 = interp_deg3([h0, h1, h2, h3], rk);
        r_m.push(rk);
    }
    fs.absorb_ext(b"v_lro", &p.v_lro);
    fs.absorb_ext(b"g1_eval", &[p.g1_eval]);
    let [v_l, v_r, v_o] = p.v_lro;
    if eq_eval(&tau, &r_m) * (v_l * v_r - v_o) + rho1 * p.g1_eval != claim1 {
        return Err(Error::Certificate);
    }
    let alpha: [Ext5; 5] = array::from_fn(|_| fs.challenge_ext());
    let (k_vec, target2) = build_inner_weights(&tape, &lay, &r_m, v_l, v_r, v_o, p.s_g1, p.g1_eval, alpha);
    fs.absorb_ext(b"s00", &p.s00);
    fs.absorb_ext(b"s11", &p.s11);
    let scale_s2 = Fp::new(32 * (1u64 << (lay.n_w - 1)));
    let s_g2: Ext5 = (0..5).map(|l| ext_basis(l) * scale_s2 * (p.s00[l] + p.s11[l])).sum();
    let rho2 = fs.challenge_ext();
    let mut claim2 = target2 + rho2 * s_g2;
    let mut r_w = Vec::with_capacity(lay.n_w);
    for &[h0, h2, h3] in &p.sc2_rounds {
        let h1 = claim2 - h0;
        fs.absorb_ext(b"sc2", &[h0, h2, h3]);
        let rk = fs.challenge_ext();
        claim2 = interp_deg3([h0, h1, h2, h3], rk);
        r_w.push(rk);
    }
    fs.absorb_ext(b"w_eval", &[p.w_eval]);
    for row in &p.g2_evals {
        fs.absorb_ext(b"g2_eval", row);
    }
    let g2_at_rw: Ext5 = p
        .g2_evals
        .iter()
        .map(|row| (0..5).map(|l| ext_basis(l) * row[l]).sum::<Ext5>())
        .sum();
    let mut kv = k_vec;
    for &rk in &r_w {
        kv = fold_hyper(&kv, rk);
    }
    if kv[0] * p.w_eval + rho2 * g2_at_rw != claim2 {
        return Err(Error::Certificate);
    }
    let pub_wires = rel.public_wire_claims();
    if pub_wires.iter().any(|&(idx, _)| (idx as usize) >= (1usize << lay.n_w)) {
        return Err(Error::Shape);
    }
    let claims = build_whir_claims(&lay, &r_w, p, &pub_wires);
    verify_collab_whir(&sched, p, &claims, &mut fs)
}

pub(crate) fn read_checked(
    rel: &impl Relation,
    r: &mut impl std::io::Read,
    retain: bool,
) -> Result<Option<Proof>, Error> {
    let mut tape = Tape::new();
    rel.build_tape(&mut tape);
    let lay = tape.finalize_layout();
    let [parties] = take::<1>(r)?;
    if !matches!(parties, 1 | 3) {
        return Err(Error::Encoding);
    }
    let p_cnt = parties as usize;
    let root0: Digest = take::<DIGEST_BYTES>(r)?;
    let mut nonces = Vec::with_capacity(p_cnt);
    for _ in 0..p_cnt {
        nonces.push(take::<32>(r)?);
    }
    let s_g1 = read_ext(r)?;
    let n1 = read_u32_bounded(r, 32)?;
    if n1 != lay.n_row {
        return Err(Error::Shape);
    }
    let mut sc1_rounds = Vec::with_capacity(n1);
    for _ in 0..n1 {
        sc1_rounds.push([read_ext(r)?, read_ext(r)?, read_ext(r)?]);
    }
    let v_lro = [read_ext(r)?, read_ext(r)?, read_ext(r)?];
    let g1_eval = read_ext(r)?;
    let s00 = [read_ext(r)?, read_ext(r)?, read_ext(r)?, read_ext(r)?, read_ext(r)?];
    let s11 = [read_ext(r)?, read_ext(r)?, read_ext(r)?, read_ext(r)?, read_ext(r)?];
    let n2 = read_u32_bounded(r, 32)?;
    if n2 != lay.n_w {
        return Err(Error::Shape);
    }
    let mut sc2_rounds = Vec::with_capacity(n2);
    for _ in 0..n2 {
        sc2_rounds.push([read_ext(r)?, read_ext(r)?, read_ext(r)?]);
    }
    let w_eval = read_ext(r)?;
    let mut g2_evals = Vec::with_capacity(n2);
    for _ in 0..n2 {
        g2_evals.push([read_ext(r)?, read_ext(r)?, read_ext(r)?, read_ext(r)?, read_ext(r)?]);
    }
    let wlen = read_u32_bounded(r, 4 * 1024 * 1024)?;
    let mut whir_bytes = vec![0u8; wlen];
    r.read_exact(&mut whir_bytes).map_err(|_| Error::Encoding)?;
    let mut extra_r0 = Vec::with_capacity(p_cnt - 1);
    for _ in 0..(p_cnt - 1) {
        let blen = read_u32_bounded(r, 1 << 20)?;
        let mut base = Vec::with_capacity(blen);
        for _ in 0..blen {
            base.push(Fp::from_bytes(&take::<8>(r)?).ok_or(Error::Encoding)?);
        }
        let elen = read_u32_bounded(r, 1 << 16)?;
        let mut ext = Vec::with_capacity(elen);
        for _ in 0..elen {
            ext.push(read_ext(r)?);
        }
        let slen = read_u32_bounded(r, 1 << 16)?;
        let mut salts = Vec::with_capacity(slen);
        for _ in 0..slen {
            salts.push(take::<32>(r)?);
        }
        extra_r0.push(ExtraR0 { base, ext, salts });
    }
    at_end(r)?;
    let proof = Proof {
        parties,
        root0,
        nonces,
        s_g1,
        sc1_rounds,
        v_lro,
        g1_eval,
        s00,
        s11,
        sc2_rounds,
        w_eval,
        g2_evals,
        whir_bytes,
        extra_r0,
    };
    verify(rel, &proof)?;
    Ok(retain.then_some(proof))
}

struct PartyR0 {
    coeffs: Vec<Fp>,
    leaves: Vec<Fp>,
    blinding: Blinding,
    mask_values: Vec<Ext5>,
    leaf_digests: Vec<Digest>,
}

impl PartyR0 {
    fn commit(s: &Schedule, evals: &[Fp], rng: &mut XofRng) -> Self {
        let r0 = s.rounds[0];
        let mut coeffs = evals.to_vec();
        mobius(&mut coeffs);
        let fibers = r0.fibers();
        let blinding = Blinding::sample(rng, s.blind_cells, s.mask_dim, fibers);
        coeffs.extend_from_slice(&blinding.blinders);
        let leaves = to_fibers(&encode(&coeffs, r0.log_domain), r0.fold_vars);
        let log = r0.log_domain - r0.fold_vars;
        let code = encode(&blinding.mask, log);
        let mask_values = par::map_range(fibers, 1 << 12, |j| code[bit_reverse(j, log)]);
        let width = 1 << r0.fold_vars;
        let leaf_digests = hash_leaves(fibers, |j| {
            hash_leaf0(
                Some(&blinding.tree_nonce),
                Some(&blinding.salts[j]),
                &leaves[j * width..(j + 1) * width],
                Some(mask_values[j]),
            )
        });
        Self { coeffs, leaves, blinding, mask_values, leaf_digests }
    }

    fn eval_ood(&self, x: Ext5) -> Ext5 {
        let chunk = 1usize << 14;
        let parts = par::map_range(self.coeffs.len().div_ceil(chunk), 1, |k| {
            let end = ((k + 1) * chunk).min(self.coeffs.len());
            self.coeffs[k * chunk..end].iter().rev().fold(Ext5::ZERO, |acc, c| acc * x + *c)
        });
        let step = x.pow(chunk as u64);
        parts.iter().rev().fold(Ext5::ZERO, |acc, p| acc * step + *p)
    }

    fn residue_tables(&self, s: &Schedule, points: &[Vec<Ext5>]) -> Vec<(Vec<Ext5>, Vec<Ext5>)> {
        let r0 = s.rounds[0];
        let k0 = r0.fold_vars;
        let mono_len = r0.dim.div_ceil(1 << k0);
        points
            .iter()
            .map(|p| {
                let mono = mono_table(&p[k0..], mono_len);
                let width = 1usize << k0;
                let block = 4096usize;
                let parts = par::map_range(mono.len().div_ceil(block), 1, |ci| {
                    let mut out = vec![Ext5::ZERO; width];
                    let end = ((ci + 1) * block).min(mono.len());
                    for h in (ci * block)..end {
                        let m = mono[h];
                        for (t, slot) in out.iter_mut().enumerate() {
                            if let Some(&c) = self.coeffs.get(t + width * h) {
                                *slot += m * c;
                            }
                        }
                    }
                    out
                });
                let mut res = parts.into_iter().fold(vec![Ext5::ZERO; width], |mut a, b| {
                    a.iter_mut().zip(&b).for_each(|(x, y)| *x += *y);
                    a
                });
                zeta(&mut res);
                (res, eq_table(&p[..k0]))
            })
            .collect()
    }

    fn fold_coeffs_r0(&self, k0: usize, mono_len: usize, r_round: &[Ext5]) -> Vec<Ext5> {
        let mono_r = mono_table(r_round, 1 << k0);
        par::map_range(mono_len, 1 << 10, |h| {
            let lo = h << k0;
            let hi = (lo + (1 << k0)).min(self.coeffs.len());
            dot_base(&mono_r[..hi - lo], &self.coeffs[lo..hi])
        })
    }

    fn open_r0(&self, k0: usize, queries: &[usize]) -> ExtraR0 {
        let width = 1usize << k0;
        let mut base = Vec::with_capacity(queries.len() * width);
        let mut ext = Vec::with_capacity(queries.len());
        let mut salts = Vec::with_capacity(queries.len());
        for &q in queries {
            base.extend_from_slice(&self.leaves[q * width..(q + 1) * width]);
            ext.push(self.mask_values[q]);
            salts.push(self.blinding.salts[q]);
        }
        ExtraR0 { base, ext, salts }
    }
}

fn padded_zeta(coeffs: &[Ext5], vars: usize) -> Vec<Ext5> {
    let mut v = vec![Ext5::ZERO; 1 << vars];
    v[..coeffs.len()].copy_from_slice(coeffs);
    zeta(&mut v);
    v
}

/// Complete WHIR rounds `0..last` once `g = P_1 + beta * R` (`coef`) has been reconstructed.
fn finish_whir_rounds(
    s: &Schedule,
    tree0: &MerkleTree,
    mut first: RoundProof,
    mut coef: Vec<Ext5>,
    mut w: Vec<Ext5>,
    mut sigma: Ext5,
    t: &mut Transcript,
) -> (WhirProof, Vec<usize>) {
    let rounds = &s.rounds;
    let rem0 = s.vars - rounds[0].fold_vars;
    let mut hyp = padded_zeta(&coef, rem0);
    let mut proofs = Vec::with_capacity(rounds.len());
    let mut queries0 = Vec::new();
    let mut later: Option<(Vec<Ext5>, MerkleTree, usize)> = None;
    first.opening.siblings = Vec::new();
    let mut pending = Some(first);
    for (i, spec) in rounds.iter().enumerate() {
        let mut rp = pending.take().unwrap_or(RoundProof {
            sumcheck: Vec::new(),
            mask_claim: None,
            next_root: None,
            next_ood: Vec::new(),
            opening: Opening::default(),
        });
        if i > 0 {
            for _ in 0..spec.fold_vars {
                let msg = dense_message(&hyp, &w);
                let (r, next) = sumcheck_step(t, sigma, msg);
                rp.sumcheck.push(msg);
                sigma = next;
                hyp = fold_hyper(&hyp, r);
                w = fold_hyper(&w, r);
                coef = fold_coeffs(&coef, r);
            }
        }
        let open_cur = |qs: &[usize], lat: &Option<(Vec<Ext5>, MerkleTree, usize)>| -> Opening {
            if i == 0 {
                Opening { siblings: tree0.open(qs), ..Opening::default() }
            } else {
                let (fibs, tr, fv) = lat.as_ref().unwrap();
                let width = 1 << *fv;
                let mut o = Opening { siblings: tr.open(qs), ..Opening::default() };
                for &q in qs {
                    o.ext.extend_from_slice(&fibs[q * width..(q + 1) * width]);
                }
                o
            }
        };
        if i + 1 < rounds.len() {
            let next = rounds[i + 1];
            let code = encode(&coef, next.log_domain);
            let width = 1 << next.fold_vars;
            let fibers = to_fibers(&code, next.fold_vars);
            let tree = MerkleTree::new(hash_leaves(next.fibers(), |j| {
                hash_leaf_ext(&fibers[j * width..(j + 1) * width])
            }));
            let root = tree.root();
            t.absorb_digest(b"whir/root", &root);
            rp.next_root = Some(root);
            let omegas = t.challenge_exts(spec.ood_next);
            rp.next_ood = omegas.iter().map(|x| horner(&coef, *x)).collect();
            t.absorb_ext(b"whir/ood", &rp.next_ood);
            let qs = sample_whir_queries(t, spec);
            if i == 0 {
                queries0 = qs.clone();
            }
            rp.opening = open_cur(&qs, &later);
            let ys: Vec<Fp> = qs.iter().map(|&q| fiber_point(spec.log_domain, spec.fold_vars, q)).collect();
            let shift: Vec<Ext5> = qs
                .iter()
                .map(|&q| code[bit_reverse(q << (spec.fold_vars - 1), next.log_domain)])
                .collect();
            let gamma = t.challenge_ext();
            let cs = powers_from_one(gamma, omegas.len() + ys.len());
            sigma += cs.iter().zip(rp.next_ood.iter().chain(&shift)).map(|(c, v)| *c * *v).sum::<Ext5>();
            let rem = w.len().trailing_zeros() as usize;
            for (c, x) in cs.iter().zip(&omegas) {
                add_ext_term(&mut w, *c, &pow_point(*x, rem));
            }
            add_base_pow_terms(&mut w, &cs[omegas.len()..], &ys);
            later = Some((fibers, tree, next.fold_vars));
        } else {
            t.absorb_ext(b"whir/final", &coef);
            let qs = sample_whir_queries(t, spec);
            if i == 0 {
                queries0 = qs.clone();
            }
            rp.opening = open_cur(&qs, &later);
        }
        proofs.push(rp);
    }
    (WhirProof { ood: Vec::new(), rounds: proofs, final_poly: coef }, queries0)
}

fn fill_random_blinds_clear(tape: &Tape, lay: &Layout, mut w: Vec<Fp>, rng: &mut XofRng) -> Vec<Fp> {
    w.resize(1 << lay.n_w, Fp::ZERO);
    for slot in &mut w[lay.blind_start..lay.blind_start + 28] {
        *slot = rng.fp();
    }
    for slot in &mut w[lay.libra1_start..lay.libra1_start + 20 * lay.n_row] {
        *slot = rng.fp();
    }
    for l in 0..5 {
        for k in 0..lay.n_w {
            let b = lay.libra2_base + (l << 7) + (k << 2);
            for c in 0..4 {
                w[b + c] = rng.fp();
            }
        }
        let d = rng.fp();
        let b31 = lay.libra2_base + (l << 7) + (31 << 2);
        w[b31] = d;
        w[b31 + 3] = -d;
    }
    let _ = tape;
    w
}

fn fill_random_blinds_mpc(lay: &Layout, mut w: Vec<Shares<Fp>>, c: &mut impl Physical) -> Vec<Shares<Fp>> {
    w.resize(1 << lay.n_w, Shares::default());
    for slot in &mut w[lay.blind_start..lay.blind_start + 28] {
        *slot = c.coin_fp();
    }
    for slot in &mut w[lay.libra1_start..lay.libra1_start + 20 * lay.n_row] {
        *slot = c.coin_fp();
    }
    for l in 0..5 {
        for k in 0..lay.n_w {
            let b = lay.libra2_base + (l << 7) + (k << 2);
            for cell in 0..4 {
                w[b + cell] = c.coin_fp();
            }
        }
        let d = c.coin_fp();
        let b31 = lay.libra2_base + (l << 7) + (31 << 2);
        w[b31] = d;
        w[b31 + 3] = Shares(d.0.map(|x| -x));
    }
    w
}

fn libra1_sum_share(lay: &Layout, w_share: &[Fp]) -> Ext5 {
    let scale = Fp::new(1u64 << (lay.n_row - 1));
    let mut acc = Ext5::ZERO;
    for k in 0..lay.n_row {
        for l in 0..5 {
            let b = lay.libra1_start + (5 * k + l) * 4;
            acc += ext_basis(l) * (scale * (w_share[b] + w_share[b + 3]));
        }
    }
    acc
}

fn libra_round_eval_share(m: usize, k: usize, r_prev: &[Ext5], cells_of: impl Fn(usize, usize) -> [Fp; 4]) -> [Ext5; 3] {
    let mut prefix = Ext5::ZERO;
    for (t, &rt) in r_prev.iter().enumerate() {
        for l in 0..5 {
            prefix += ext_basis(l) * eval_quad_cell(cells_of(t, l), rt);
        }
    }
    let mut tail = Ext5::ZERO;
    for t in (k + 1)..m {
        for l in 0..5 {
            let c = cells_of(t, l);
            tail += ext_basis(l) * (c[0] + c[3]);
        }
    }
    let s_main = Fp::new(1u64 << (m - 1 - k));
    let s_tail = if k + 1 < m { Fp::new(1u64 << (m - 2 - k)) } else { Fp::ZERO };
    let base = prefix * s_main + tail * s_tail;
    [Fp::ZERO, Fp::TWO, Fp::new(3)].map(|xv| {
        let x = Ext5::from_base(xv);
        let gk: Ext5 = (0..5).map(|l| ext_basis(l) * eval_quad_cell(cells_of(k, l), x)).sum();
        base + gk * s_main
    })
}

fn extrap_quad(a0: Ext5, a1: Ext5) -> [Ext5; 3] {
    let d = a1 - a0;
    let a2 = a1 + d;
    [a0, a2, a2 + d]
}

fn preflight_mpc(tape: &Tape, c: &mut impl Physical, w: &[Shares<Fp>]) -> Result<(), Error> {
    let lhs: Vec<_> = tape.rows.iter().map(|r| r.a.eval_sh(w)).collect();
    let rhs: Vec<_> = tape.rows.iter().map(|r| r.b.eval_sh(w)).collect();
    let prods = c.mul_fp_vec(&lhs, &rhs);
    let mut errs = Vec::with_capacity(tape.rows.len());
    let mut rands = Vec::with_capacity(tape.rows.len());
    for (row, p) in tape.rows.iter().zip(prods) {
        errs.push(poseidon2::sub_fp(p, row.c.eval_sh(w)));
        let mut r = c.coin_fp();
        r.0[0] += Fp::ONE;
        rands.push(r);
    }
    let masked = c.mul_fp_vec(&errs, &rands);
    let opened = c.reveal_fp_vec(&masked);
    c.status()?;
    if opened.into_iter().all(|v| v == Fp::ZERO) {
        Ok(())
    } else {
        Err(Error::Certificate)
    }
}

fn pack_exts(xs: &[Ext5]) -> Vec<u64> {
    let mut out = Vec::with_capacity(xs.len() * 5);
    for e in xs {
        for l in e.0 {
            out.push(l.value());
        }
    }
    out
}

fn unpack_exts(words: &[u64]) -> Result<Vec<Ext5>, Error> {
    if !words.len().is_multiple_of(5) {
        return Err(Error::Encoding);
    }
    words
        .chunks_exact(5)
        .map(|c| {
            let mut a = [Fp::ZERO; 5];
            for (i, &v) in c.iter().enumerate() {
                if v >= dsig_field::fp::P {
                    return Err(Error::Share);
                }
                a[i] = Fp::new(v);
            }
            Ok(Ext5(a))
        })
        .collect()
}

enum Mode<'a, L> {
    Local { w: Vec<Fp>, r0: PartyR0 },
    Sim3 { w: Vec<Shares<Fp>>, r0s: Box<[PartyR0; 3]> },
    Role3 { w: Vec<Shares<Fp>>, r0: PartyR0, role: &'a mut Role<L> },
}

fn eval_lin_p(lin: &Lin, w: &[Shares<Fp>], p: usize) -> Ext5 {
    let mut acc = if p == 0 { lin.c0 } else { Fp::ZERO };
    for &(idx, c) in &lin.terms {
        acc += c * w[idx as usize].0[p];
    }
    Ext5::from_base(acc)
}

fn prove_core<L: Channels>(
    statement: Digest,
    pub_wires: &[(u32, Fp)],
    tape: &Tape,
    lay: &Layout,
    mut mode: Mode<'_, L>,
) -> Result<Proof, Error> {
    let sched = whir_schedule(lay.n_w);
    let r0_spec = sched.rounds[0];
    let fibers = r0_spec.fibers();
    let (parties, tree0, nonces): (u8, MerkleTree, Vec<[u8; 32]>) = match &mut mode {
        Mode::Local { r0, .. } => (1, MerkleTree::new(r0.leaf_digests.clone()), vec![r0.blinding.tree_nonce]),
        Mode::Sim3 { r0s, .. } => {
            let comb = hash_leaves(fibers, |j| {
                combine_leaf_digests(&[r0s[0].leaf_digests[j], r0s[1].leaf_digests[j], r0s[2].leaf_digests[j]])
            });
            (3, MerkleTree::new(comb), r0s.iter().map(|p| p.blinding.tree_nonce).collect())
        }
        Mode::Role3 { r0, role, .. } => {
            let mut msg = to_words(&r0.blinding.tree_nonce);
            for d in &r0.leaf_digests {
                msg.extend(to_words(d));
            }
            let pub_w = role.public_words(&msg)?;
            let read_bytes = |ws: &[u64], len: usize| -> Vec<u8> {
                ws.iter().flat_map(|w| w.to_le_bytes()).take(len).collect()
            };
            let nonces: Vec<[u8; 32]> = (0..3).map(|p| read_bytes(&pub_w[p][..4], 32).try_into().unwrap()).collect();
            let comb = hash_leaves(fibers, |j| {
                let ds: [Digest; 3] = array::from_fn(|p| {
                    read_bytes(&pub_w[p][4 + 7 * j..4 + 7 * (j + 1)], 50).try_into().unwrap()
                });
                combine_leaf_digests(&ds)
            });
            (3, MerkleTree::new(comb), nonces)
        }
    };
    let root0 = tree0.root();
    let sum_exts = |mode: &mut Mode<'_, L>, own_or_sum: Vec<Ext5>| -> Result<Vec<Ext5>, Error> {
        match mode {
            Mode::Local { .. } | Mode::Sim3 { .. } => Ok(own_or_sum),
            Mode::Role3 { role, .. } => {
                let masked: Vec<Ext5> = own_or_sum.into_iter().map(|e| e + role.zero_sum_ext()).collect();
                let all = role.public_words(&pack_exts(&masked))?;
                let mut acc = vec![Ext5::ZERO; masked.len()];
                for p in &all {
                    for (a, v) in acc.iter_mut().zip(unpack_exts(p)?) {
                        *a += v;
                    }
                }
                Ok(acc)
            }
        }
    };
    let own_w_val = |mode: &Mode<'_, L>, idx: usize| -> Fp {
        match mode {
            Mode::Local { w, .. } => w[idx],
            Mode::Sim3 { .. } => unreachable!(),
            Mode::Role3 { w, role, .. } => w[idx].0[role.index],
        }
    };
    let mut fs = Transcript::new(b"dark-coord/spartan-whir/v1");
    fs.absorb_digest(b"statement", &statement);
    fs.absorb(b"whir-desc", &schedule_descriptor(&sched));
    fs.absorb(b"parties", &[parties]);
    fs.absorb_digest(b"root0", &root0);
    for n in &nonces {
        fs.absorb(b"nonce", n);
    }
    let tau = fs.challenge_exts(lay.n_row);
    let s_g1_loc = match &mode {
        Mode::Local { w, .. } => libra1_sum_share(lay, w),
        Mode::Sim3 { w, .. } => (0..3).map(|p| libra1_sum_share(lay, &w.iter().map(|s| s.0[p]).collect::<Vec<_>>())).sum(),
        Mode::Role3 { w, role, .. } => libra1_sum_share(lay, &w.iter().map(|s| s.0[role.index]).collect::<Vec<_>>()),
    };
    let s_g1 = sum_exts(&mut mode, vec![s_g1_loc])?[0];
    fs.absorb_ext(b"s_g1", &[s_g1]);
    let rho1 = fs.challenge_ext();
    let mut eq_t = eq_table(&tau);
    let n_rows = 1usize << lay.n_row;
    let mut l_p: [Vec<Ext5>; 3] = array::from_fn(|_| vec![Ext5::ZERO; n_rows]);
    let mut r_p: [Vec<Ext5>; 3] = array::from_fn(|_| vec![Ext5::ZERO; n_rows]);
    let mut o_p: [Vec<Ext5>; 3] = array::from_fn(|_| vec![Ext5::ZERO; n_rows]);
    match &mode {
        Mode::Local { w, .. } => {
            for (m, row) in tape.rows.iter().enumerate() {
                l_p[0][m] = Ext5::from_base(row.a.eval_fp(w));
                r_p[0][m] = Ext5::from_base(row.b.eval_fp(w));
                o_p[0][m] = Ext5::from_base(row.c.eval_fp(w));
            }
        }
        Mode::Sim3 { w, .. } => {
            for p in 0..3 {
                for (m, row) in tape.rows.iter().enumerate() {
                    l_p[p][m] = eval_lin_p(&row.a, w, p);
                    r_p[p][m] = eval_lin_p(&row.b, w, p);
                    o_p[p][m] = eval_lin_p(&row.c, w, p);
                }
            }
        }
        Mode::Role3 { w, role, .. } => {
            let (i, j) = (role.index, (role.index + 1) % 3);
            for &p in &[i, j] {
                for (m, row) in tape.rows.iter().enumerate() {
                    l_p[p][m] = eval_lin_p(&row.a, w, p);
                    r_p[p][m] = eval_lin_p(&row.b, w, p);
                }
            }
            for (m, row) in tape.rows.iter().enumerate() {
                o_p[i][m] = eval_lin_p(&row.c, w, i);
            }
        }
    }
    let mut r_m = Vec::with_capacity(lay.n_row);
    let mut sc1_rounds = Vec::with_capacity(lay.n_row);
    let mut claim1 = rho1 * s_g1;
    for k in 0..lay.n_row {
        let half = eq_t.len() / 2;
        let mut f_loc = [Ext5::ZERO; 3];
        for idx in 0..half {
            let eqx = extrap_quad(eq_t[2 * idx], eq_t[2 * idx + 1]);
            match &mode {
                Mode::Local { .. } => {
                    let lx = extrap_quad(l_p[0][2 * idx], l_p[0][2 * idx + 1]);
                    let rx = extrap_quad(r_p[0][2 * idx], r_p[0][2 * idx + 1]);
                    let ox = extrap_quad(o_p[0][2 * idx], o_p[0][2 * idx + 1]);
                    for c in 0..3 {
                        f_loc[c] += eqx[c] * (lx[c] * rx[c] - ox[c]);
                    }
                }
                Mode::Sim3 { .. } => {
                    for p in 0..3 {
                        let q = (p + 1) % 3;
                        let li = extrap_quad(l_p[p][2 * idx], l_p[p][2 * idx + 1]);
                        let lj = extrap_quad(l_p[q][2 * idx], l_p[q][2 * idx + 1]);
                        let ri = extrap_quad(r_p[p][2 * idx], r_p[p][2 * idx + 1]);
                        let rj = extrap_quad(r_p[q][2 * idx], r_p[q][2 * idx + 1]);
                        let oi = extrap_quad(o_p[p][2 * idx], o_p[p][2 * idx + 1]);
                        for c in 0..3 {
                            f_loc[c] += eqx[c] * (li[c] * (ri[c] + rj[c]) + lj[c] * ri[c] - oi[c]);
                        }
                    }
                }
                Mode::Role3 { role, .. } => {
                    let (i, j) = (role.index, (role.index + 1) % 3);
                    let li = extrap_quad(l_p[i][2 * idx], l_p[i][2 * idx + 1]);
                    let lj = extrap_quad(l_p[j][2 * idx], l_p[j][2 * idx + 1]);
                    let ri = extrap_quad(r_p[i][2 * idx], r_p[i][2 * idx + 1]);
                    let rj = extrap_quad(r_p[j][2 * idx], r_p[j][2 * idx + 1]);
                    let oi = extrap_quad(o_p[i][2 * idx], o_p[i][2 * idx + 1]);
                    for c in 0..3 {
                        f_loc[c] += eqx[c] * (li[c] * (ri[c] + rj[c]) + lj[c] * ri[c] - oi[c]);
                    }
                }
            }
        }
        let g_loc = match &mode {
            Mode::Sim3 { w, .. } => (0..3).fold([Ext5::ZERO; 3], |mut a, p| {
                let g = libra_round_eval_share(lay.n_row, k, &r_m, |t, l| {
                    let b = lay.libra1_start + (5 * t + l) * 4;
                    array::from_fn(|c| w[b + c].0[p])
                });
                for c in 0..3 {
                    a[c] += g[c];
                }
                a
            }),
            _ => libra_round_eval_share(lay.n_row, k, &r_m, |t, l| {
                let b = lay.libra1_start + (5 * t + l) * 4;
                array::from_fn(|c| own_w_val(&mode, b + c))
            }),
        };
        let msg_v = sum_exts(&mut mode, (0..3).map(|c| f_loc[c] + rho1 * g_loc[c]).collect())?;
        let msg = [msg_v[0], msg_v[1], msg_v[2]];
        let h1 = claim1 - msg[0];
        fs.absorb_ext(b"sc1", &msg);
        let rk = fs.challenge_ext();
        claim1 = interp_deg3([msg[0], h1, msg[1], msg[2]], rk);
        sc1_rounds.push(msg);
        r_m.push(rk);
        eq_t = fold_hyper(&eq_t, rk);
        for p in 0..3 {
            if !l_p[p].is_empty() {
                l_p[p] = fold_hyper(&l_p[p], rk);
                r_p[p] = fold_hyper(&r_p[p], rk);
                o_p[p] = fold_hyper(&o_p[p], rk);
            }
        }
    }
    let tail1_loc = match &mode {
        Mode::Local { w, .. } => {
            let g1: Ext5 = (0..lay.n_row)
                .map(|t| {
                    (0..5)
                        .map(|l| {
                            let b = lay.libra1_start + (5 * t + l) * 4;
                            ext_basis(l) * eval_quad_cell(array::from_fn(|c| w[b + c]), r_m[t])
                        })
                        .sum::<Ext5>()
                })
                .sum();
            vec![l_p[0][0], r_p[0][0], o_p[0][0], g1]
        }
        Mode::Sim3 { w, .. } => {
            let g1: Ext5 = (0..3)
                .map(|p| {
                    (0..lay.n_row)
                        .map(|t| {
                            (0..5)
                                .map(|l| {
                                    let b = lay.libra1_start + (5 * t + l) * 4;
                                    ext_basis(l) * eval_quad_cell(array::from_fn(|c| w[b + c].0[p]), r_m[t])
                                })
                                .sum::<Ext5>()
                        })
                        .sum::<Ext5>()
                })
                .sum();
            vec![l_p[0][0] + l_p[1][0] + l_p[2][0], r_p[0][0] + r_p[1][0] + r_p[2][0], o_p[0][0] + o_p[1][0] + o_p[2][0], g1]
        }
        Mode::Role3 { role, .. } => {
            let i = role.index;
            let g1: Ext5 = (0..lay.n_row)
                .map(|t| {
                    (0..5)
                        .map(|l| {
                            let b = lay.libra1_start + (5 * t + l) * 4;
                            ext_basis(l) * eval_quad_cell(array::from_fn(|c| own_w_val(&mode, b + c)), r_m[t])
                        })
                        .sum::<Ext5>()
                })
                .sum();
            vec![l_p[i][0], r_p[i][0], o_p[i][0], g1]
        }
    };
    let tail1 = sum_exts(&mut mode, tail1_loc)?;
    let v_lro = [tail1[0], tail1[1], tail1[2]];
    let g1_eval = tail1[3];
    fs.absorb_ext(b"v_lro", &v_lro);
    fs.absorb_ext(b"g1_eval", &[g1_eval]);
    finish_inner_and_whir(tape, lay, pub_wires, &sched, &tree0, root0, parties, nonces, s_g1, sc1_rounds, v_lro, g1_eval, &r_m, mode, &mut fs)
}

#[allow(clippy::too_many_arguments)]
fn finish_inner_and_whir<L: Channels>(
    tape: &Tape,
    lay: &Layout,
    pub_wires: &[(u32, Fp)],
    sched: &Schedule,
    tree0: &MerkleTree,
    root0: Digest,
    parties: u8,
    nonces: Vec<[u8; 32]>,
    s_g1: Ext5,
    sc1_rounds: Vec<[Ext5; 3]>,
    v_lro: [Ext5; 3],
    g1_eval: Ext5,
    r_m: &[Ext5],
    mut mode: Mode<'_, L>,
    fs: &mut Transcript,
) -> Result<Proof, Error> {
    let sum_exts = |mode: &mut Mode<'_, L>, v: Vec<Ext5>| -> Result<Vec<Ext5>, Error> {
        match mode {
            Mode::Local { .. } | Mode::Sim3 { .. } => Ok(v),
            Mode::Role3 { role, .. } => {
                let masked: Vec<Ext5> = v.into_iter().map(|e| e + role.zero_sum_ext()).collect();
                let all = role.public_words(&pack_exts(&masked))?;
                let mut acc = vec![Ext5::ZERO; masked.len()];
                for p in &all {
                    for (a, x) in acc.iter_mut().zip(unpack_exts(p)?) {
                        *a += x;
                    }
                }
                Ok(acc)
            }
        }
    };
    let w_eff: Vec<Fp> = match &mode {
        Mode::Local { w, .. } => w.clone(),
        Mode::Sim3 { w, .. } => w.iter().map(|s| s.0[0] + s.0[1] + s.0[2]).collect(),
        Mode::Role3 { w, role, .. } => w.iter().map(|s| s.0[role.index]).collect(),
    };
    let alpha: [Ext5; 5] = array::from_fn(|_| fs.challenge_ext());
    let (mut kv, target2) =
        build_inner_weights(tape, lay, r_m, v_lro[0], v_lro[1], v_lro[2], s_g1, g1_eval, alpha);
    let inv32 = Fp::new(32).inverse();
    let mut s00_11_loc = Vec::with_capacity(10);
    for corner in [0usize, 3usize] {
        for l in 0..5 {
            let sum_k: Fp = (0..32).map(|k| w_eff[lay.libra2_base + (l << 7) + (k << 2) + corner]).sum();
            s00_11_loc.push(Ext5::from_base(sum_k * inv32));
        }
    }
    let s00_11 = sum_exts(&mut mode, s00_11_loc)?;
    let s00: [Ext5; 5] = s00_11[..5].try_into().unwrap();
    let s11: [Ext5; 5] = s00_11[5..].try_into().unwrap();
    fs.absorb_ext(b"s00", &s00);
    fs.absorb_ext(b"s11", &s11);
    let scale_s2 = Fp::new(32 * (1u64 << (lay.n_w - 1)));
    let s_g2: Ext5 = (0..5).map(|l| ext_basis(l) * scale_s2 * (s00[l] + s11[l])).sum();
    let rho2 = fs.challenge_ext();
    let mut claim2 = target2 + rho2 * s_g2;
    let mut w_cur: Vec<Ext5> = w_eff.iter().map(|&x| Ext5::from_base(x)).collect();
    let mut r_w = Vec::with_capacity(lay.n_w);
    let mut sc2_rounds = Vec::with_capacity(lay.n_w);
    for k in 0..lay.n_w {
        let half = kv.len() / 2;
        let mut f_loc = [Ext5::ZERO; 3];
        for idx in 0..half {
            let kx = extrap_quad(kv[2 * idx], kv[2 * idx + 1]);
            let wx = extrap_quad(w_cur[2 * idx], w_cur[2 * idx + 1]);
            for c in 0..3 {
                f_loc[c] += kx[c] * wx[c];
            }
        }
        let g_loc = libra_round_eval_share(lay.n_w, k, &r_w, |t, l| {
            let b = lay.libra2_base + (l << 7) + (t << 2);
            array::from_fn(|c| w_eff[b + c])
        });
        let msg_v = sum_exts(&mut mode, (0..3).map(|c| f_loc[c] + rho2 * g_loc[c]).collect())?;
        let msg = [msg_v[0], msg_v[1], msg_v[2]];
        let h1 = claim2 - msg[0];
        fs.absorb_ext(b"sc2", &msg);
        let rk = fs.challenge_ext();
        claim2 = interp_deg3([msg[0], h1, msg[1], msg[2]], rk);
        sc2_rounds.push(msg);
        r_w.push(rk);
        kv = fold_hyper(&kv, rk);
        w_cur = fold_hyper(&w_cur, rk);
    }
    let mut tail2_loc = Vec::with_capacity(1 + 5 * lay.n_w);
    tail2_loc.push(w_cur[0]);
    for (k, &rk) in r_w.iter().enumerate() {
        for l in 0..5 {
            let b = lay.libra2_base + (l << 7) + (k << 2);
            tail2_loc.push(eval_quad_cell(array::from_fn(|c| w_eff[b + c]), rk));
        }
    }
    let tail2 = sum_exts(&mut mode, tail2_loc)?;
    let w_eval = tail2[0];
    let g2_evals: Vec<[Ext5; 5]> = tail2[1..].chunks_exact(5).map(|c| c.try_into().unwrap()).collect();
    fs.absorb_ext(b"w_eval", &[w_eval]);
    for row in &g2_evals {
        fs.absorb_ext(b"g2_eval", row);
    }
    let mut dummy_p = Proof {
        parties, root0, nonces: nonces.clone(), s_g1, sc1_rounds: Vec::new(), v_lro, g1_eval,
        s00, s11, sc2_rounds: Vec::new(), w_eval, g2_evals: g2_evals.clone(), whir_bytes: Vec::new(), extra_r0: Vec::new(),
    };
    let claims = build_whir_claims(lay, &r_w, &dummy_p, pub_wires);
    fs.absorb(b"whir/claims", &(claims.len() as u64).to_le_bytes());
    for (z, v) in &claims {
        fs.absorb_ext(b"whir/claim-point", z);
        fs.absorb_ext(b"whir/claim-value", &[*v]);
    }
    let omegas = fs.challenge_exts(sched.ood0);
    let ood_loc: Vec<Ext5> = omegas
        .iter()
        .map(|&om| match &mode {
            Mode::Local { r0, .. } | Mode::Role3 { r0, .. } => r0.eval_ood(om),
            Mode::Sim3 { r0s, .. } => r0s.iter().map(|p| p.eval_ood(om)).sum(),
        })
        .collect();
    let ood = sum_exts(&mut mode, ood_loc)?;
    fs.absorb_ext(b"whir/ood", &ood);
    let gamma = fs.challenge_ext();
    let m = sched.vars;
    let mut points: Vec<Vec<Ext5>> = claims
        .iter()
        .map(|(z, _)| {
            let mut pt = z.clone();
            pt.resize(m, Ext5::ZERO);
            pt
        })
        .chain(omegas.iter().map(|&om| pow_point(om, m)))
        .collect();
    let values: Vec<Ext5> = claims.iter().map(|c| c.1).chain(ood.iter().copied()).collect();
    let coefs: Vec<Ext5> = core::iter::successors(Some(Ext5::ONE), |g| Some(*g * gamma)).take(points.len()).collect();
    let mut sigma: Ext5 = coefs.iter().zip(&values).map(|(c, v)| *c * *v).sum();
    let mut p_tables: Vec<Vec<(Vec<Ext5>, Vec<Ext5>)>> = match &mode {
        Mode::Local { r0, .. } | Mode::Role3 { r0, .. } => vec![r0.residue_tables(sched, &points)],
        Mode::Sim3 { r0s, .. } => r0s.iter().map(|p| p.residue_tables(sched, &points)).collect(),
    };
    let k0 = sched.rounds[0].fold_vars;
    let mut first = RoundProof {
        sumcheck: Vec::new(), mask_claim: None, next_root: None, next_ood: Vec::new(), opening: Opening::default(),
    };
    let mut r_round = Vec::with_capacity(k0);
    for _ in 0..k0 {
        let mut loc = [Ext5::ZERO; 2];
        for tbls in &p_tables {
            for ((tz, te), c) in tbls.iter().zip(&coefs) {
                let [a, b] = dense_message(tz, te);
                loc[0] += *c * a;
                loc[1] += *c * b;
            }
        }
        let msg_v = sum_exts(&mut mode, vec![loc[0], loc[1]])?;
        let msg = [msg_v[0], msg_v[1]];
        let (rk, next) = sumcheck_step(fs, sigma, msg);
        first.sumcheck.push(msg);
        sigma = next;
        r_round.push(rk);
        for tbls in &mut p_tables {
            for (tz, te) in tbls.iter_mut() {
                *tz = fold_hyper(tz, rk);
                *te = fold_hyper(te, rk);
            }
        }
    }
    let rem0 = m - k0;
    let mono_len = sched.rounds[0].dim.div_ceil(1 << k0);
    let mut w_whir = vec![Ext5::ZERO; 1 << rem0];
    for ((pt, c), (_, te)) in points.drain(..).zip(&coefs).zip(&p_tables[0]) {
        add_ext_term(&mut w_whir, *c * te[0], &pt[k0..]);
    }
    let mu_loc = match &mode {
        Mode::Local { r0, .. } | Mode::Role3 { r0, .. } => inner(&padded_zeta(&r0.blinding.mask, rem0), &w_whir),
        Mode::Sim3 { r0s, .. } => r0s.iter().map(|p| inner(&padded_zeta(&p.blinding.mask, rem0), &w_whir)).sum(),
    };
    let mu = sum_exts(&mut mode, vec![mu_loc])?[0];
    fs.absorb_ext(b"whir/mask", &[mu]);
    let beta = fs.challenge_ext();
    first.mask_claim = Some(mu);
    sigma += beta * mu;
    let g_loc: Vec<Ext5> = match &mode {
        Mode::Local { r0, .. } | Mode::Role3 { r0, .. } => {
            let mut c = r0.fold_coeffs_r0(k0, mono_len, &r_round);
            c.iter_mut().zip(&r0.blinding.mask).for_each(|(x, r)| *x += beta * *r);
            c
        }
        Mode::Sim3 { r0s, .. } => {
            let mut acc = vec![Ext5::ZERO; mono_len];
            for p in r0s.iter() {
                for (a, (x, r)) in acc.iter_mut().zip(p.fold_coeffs_r0(k0, mono_len, &r_round).into_iter().zip(&p.blinding.mask)) {
                    *a += x + beta * *r;
                }
            }
            acc
        }
    };
    let g_poly = sum_exts(&mut mode, g_loc)?;
    let (mut wp, queries0) = finish_whir_rounds(sched, tree0, first, g_poly, w_whir, sigma, fs);
    wp.ood = ood;
    let all_r0: Vec<ExtraR0> = match &mut mode {
        Mode::Local { r0, .. } => vec![r0.open_r0(k0, &queries0)],
        Mode::Sim3 { r0s, .. } => r0s.iter().map(|p| p.open_r0(k0, &queries0)).collect(),
        Mode::Role3 { r0, role, .. } => {
            let own = r0.open_r0(k0, &queries0);
            let mut msg = Vec::with_capacity(own.base.len() + own.ext.len() * 5 + own.salts.len() * 4);
            msg.extend(own.base.iter().map(|x| x.value()));
            msg.extend(pack_exts(&own.ext));
            for s in &own.salts {
                msg.extend(to_words(s));
            }
            let pub_w = role.public_words(&msg)?;
            let bl = own.base.len();
            let el = own.ext.len();
            (0..3)
                .map(|p| {
                    let ws = &pub_w[p];
                    let base: Vec<Fp> = ws[..bl]
                        .iter()
                        .map(|&v| if v < dsig_field::fp::P { Ok(Fp::new(v)) } else { Err(Error::Share) })
                        .collect::<Result<_, _>>()?;
                    let ext = unpack_exts(&ws[bl..bl + 5 * el])?;
                    let salts: Vec<[u8; 32]> = ws[bl + 5 * el..]
                        .chunks_exact(4)
                        .map(|c| {
                            let b: Vec<u8> = c.iter().flat_map(|w| w.to_le_bytes()).collect();
                            b.try_into().unwrap()
                        })
                        .collect();
                    Ok(ExtraR0 { base, ext, salts })
                })
                .collect::<Result<_, Error>>()?
        }
    };
    let mut iter = all_r0.into_iter();
    let first_open = iter.next().unwrap();
    wp.rounds[0].opening.base = first_open.base;
    wp.rounds[0].opening.ext = first_open.ext;
    wp.rounds[0].opening.salts = first_open.salts;
    dummy_p.sc1_rounds = sc1_rounds;
    dummy_p.sc2_rounds = sc2_rounds;
    dummy_p.whir_bytes = wp.to_bytes();
    dummy_p.extra_r0 = iter.collect();
    Ok(dummy_p)
}

struct DummyChan;
impl Channels for DummyChan {
    fn rotate(&mut self, _: &[u64], _: &mut [u64]) -> std::io::Result<()> { unreachable!() }
    fn broadcast(&mut self, _: &[u64]) -> std::io::Result<[Vec<u64>; 3]> { unreachable!() }
}

pub(crate) fn prove_local(rel: &impl Relation, input: &[u64], rng: &mut XofRng) -> Result<Proof, Error> {
    if input.len() != rel.width() {
        return Err(Error::Shape);
    }
    let mut tape = Tape::new();
    rel.build_tape(&mut tape);
    let base = rel.fill_clear(input)?;
    let w0 = tape.complete_clear(base)?;
    let lay = tape.finalize_layout();
    let w = fill_random_blinds_clear(&tape, &lay, w0, rng);
    let sched = whir_schedule(lay.n_w);
    let r0 = PartyR0::commit(&sched, &w, rng);
    let pub_wires = rel.public_wire_claims();
    prove_core::<DummyChan>(rel.statement(), &pub_wires, &tape, &lay, Mode::Local { w, r0 })
}

pub(crate) fn prove(rel: &impl Relation, input: &[Shares<u64>], rng: &mut XofRng) -> Result<Proof, Error> {
    if input.len() != rel.width() {
        return Err(Error::Shape);
    }
    let mut tape = Tape::new();
    rel.build_tape(&mut tape);
    let mut phys = Replicated::new(rng);
    let base = rel.fill_mpc(&mut phys, input)?;
    let w0 = tape.complete_mpc(&mut phys, base)?;
    preflight_mpc(&tape, &mut phys, &w0)?;
    let lay = tape.finalize_layout();
    let w = fill_random_blinds_mpc(&lay, w0, &mut phys);
    let sched = whir_schedule(lay.n_w);
    let r0s: [PartyR0; 3] = array::from_fn(|p| {
        let evals: Vec<Fp> = w.iter().map(|s| s.0[p]).collect();
        PartyR0::commit(&sched, &evals, rng)
    });
    let pub_wires = rel.public_wire_claims();
    prove_core::<DummyChan>(rel.statement(), &pub_wires, &tape, &lay, Mode::Sim3 { w, r0s: Box::new(r0s) })
}

pub(crate) fn prove_role<L: Channels>(
    rel: &impl Relation,
    input: &[Shares<u64>],
    role: &mut Role<L>,
) -> Result<Proof, Error> {
    if input.len() != rel.width() {
        return Err(Error::Shape);
    }
    let statement = rel.statement();
    role.agree(&to_words(&statement))?;
    let mut tape = Tape::new();
    rel.build_tape(&mut tape);
    let base = rel.fill_mpc(role, input)?;
    let w0 = tape.complete_mpc(role, base)?;
    preflight_mpc(&tape, role, &w0)?;
    let lay = tape.finalize_layout();
    let w = fill_random_blinds_mpc(&lay, w0, role);
    let sched = whir_schedule(lay.n_w);
    let mut rng = XofRng::from_os().map_err(|_| Error::Entropy)?;
    let evals: Vec<Fp> = w.iter().map(|s| s.0[role.index]).collect();
    let r0 = PartyR0::commit(&sched, &evals, &mut rng);
    let pub_wires = rel.public_wire_claims();
    prove_core(statement, &pub_wires, &tape, &lay, Mode::Role3 { w, r0, role })
}

pub(crate) fn streamed_check(
    rel: &(impl Relation + Sync),
    input: &[Shares<u64>],
    rng: &mut XofRng,
) -> Result<usize, Error> {
    let p = prove(rel, input, rng)?;
    let mut bytes = Vec::new();
    p.write_to(&mut bytes).map_err(|_| Error::Encoding)?;
    let _ = read_checked(rel, &mut bytes.as_slice(), false)?;
    Ok(bytes.len())
}
