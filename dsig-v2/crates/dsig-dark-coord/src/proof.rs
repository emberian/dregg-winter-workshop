//! Proofs over the dark-coordination R1CS tape: Spartan's two sum-checks with Libra masks and a WHIR
//! opening whose leaves combine the provers' commitments. One prover holds the witness, or three
//! custodians hold replicated shares of it (`Role<L>`) and abort if one of them deviates; the verifier
//! is the same.

use crate::active::Checked;
use crate::circuit::{Replicated, Shares};
use crate::committee::{Channels, Physical, Role};
use crate::seal;
use crate::{Digest, Error};
use dsig_field::ext5::{dot_base, limb_kronecker_point};
use dsig_field::keccak::hash_node;
use dsig_field::poly::{eq_eval, eq_table, fold, horner};
use dsig_field::libra::{self, LibraMask, LibraRounds};
use dsig_field::sumcheck::{quadratic_message, reduce_round};
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript, par};
use dsig_whir::domain::{
    bit_reverse, compress_folded_leaf, encode, fiber_base, fiber_point, fold_fiber, mobius,
    mono_table, pow_point, to_fibers, zeta,
};
use dsig_whir::merkle::{
    DIGEST_BYTES as WHIR_DIGEST_BYTES, Digest as WhirDigest, MerkleTree, hash_leaf0, hash_leaf_ext,
    hash_leaves, root_from_opening,
};
use dsig_whir::proof::{Opening, RoundProof, WhirProof};
use dsig_whir::schedule::{Regime, RoundSpec, Schedule};
use dsig_whir::sumcheck::{
    add_base_pow_terms, add_ext_term, fold_coeffs, inner, powers_from_one, sumcheck_step,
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
    pub fn eval_fp(&self, w: &[Fp]) -> Fp {
        let mut acc = self.c0;
        for &(i, c) in &self.terms {
            acc += c * w[i as usize];
        }
        acc
    }
    pub fn eval_sh(&self, w: &[Shares<Fp>]) -> Shares<Fp> {
        let mut acc = seal::add_pub_fp(Shares::default(), self.c0);
        for &(i, c) in &self.terms {
            acc = seal::add_fp(acc, seal::scale_fp(w[i as usize], c));
        }
        acc
    }

    pub fn scale(&self, k: Fp) -> Self {
        if k == Fp::ZERO {
            return Self::zero();
        }
        Self {
            c0: k * self.c0,
            terms: self.terms.iter().map(|&(i, c)| (i, k * c)).filter(|&(_, c)| c != Fp::ZERO).collect(),
        }
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        let mut out = self.clone();
        out.add_assign(&rhs.scale(-Fp::ONE));
        out
    }

    fn is_const_zero(&self) -> bool {
        self.terms.is_empty() && self.c0 == Fp::ZERO
    }

    fn is_const_one(&self) -> bool {
        self.terms.is_empty() && self.c0 == Fp::ONE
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

/// A single-block `TurboSHAKE256` (`Keccak-p[1600, 12]`, `DOMAIN_LEAF = 0x1A`) seal constraint
/// carried by a Lean-emitted [`Tape`]: 8 `u32` header limbs, `64 * k` boolean body bits (`4 + k < 17`),
/// and 13 digest limbs (`12` `u32` + `1` `u16` = 50 bytes).
#[derive(Clone, Debug)]
pub(crate) struct SealSpec {
    pub hdr: Vec<Lin>,
    pub body_bits: Vec<Lin>,
    pub digest: Vec<Lin>,
}

pub(crate) struct Tape {
    pub base_ids: Vec<u32>,
    pub num_wires: usize,
    pub wire_depth: Vec<u16>,
    pub muls: Vec<MulStep>,
    pub rows: Vec<QuadRow>,
    pub seals: Vec<SealSpec>,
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
            seals: Vec::new(),
            invalid: false,
        }
    }

    fn lin_depth(&self, l: &Lin) -> u16 {
        l.terms.iter().map(|&(i, _)| self.wire_depth[i as usize]).max().unwrap_or(0)
    }

    pub(crate) fn mul_w(&mut self, a: Lin, b: Lin) -> Lin {
        let depth = self.lin_depth(&a).max(self.lin_depth(&b)) + 1;
        let dst = self.num_wires as u32;
        self.num_wires += 1;
        self.wire_depth.push(depth);
        self.muls.push(MulStep { dst, a: a.clone(), b: b.clone(), depth });
        let out = Lin::wire(Wire(dst));
        self.rows.push(QuadRow { a, b, c: out.clone() });
        out
    }

    fn xor_bit_r(&mut self, x: &Lin, y: &Lin) -> Lin {
        if x.is_const_zero() {
            y.clone()
        } else if x.is_const_one() {
            Lin::u64(1).sub(y)
        } else if y.is_const_zero() {
            x.clone()
        } else if y.is_const_one() {
            Lin::u64(1).sub(x)
        } else {
            // Sign-domain XOR: `(1 - 2x)(1 - 2y) = 1 - 2(x ^ y)`, so `x ^ y = (1 - w) * 2^{-1}`.
            // Keeps every returned `Lin` strictly single-wire (`terms.len() <= 1`) across all
            // 12 Keccak rounds, avoiding exponential linear-combination blowup in `expand_seals`.
            let u = Lin::u64(1).sub(&x.scale(Fp::TWO));
            let v = Lin::u64(1).sub(&y.scale(Fp::TWO));
            let w = self.mul_w(u, v);
            Lin::u64(1).sub(&w).scale(Fp::INV_2)
        }
    }

    fn not_and_bit_r(&mut self, x: &Lin, y: &Lin) -> Lin {
        if x.is_const_one() || y.is_const_zero() {
            Lin::zero()
        } else if x.is_const_zero() {
            y.clone()
        } else if y.is_const_one() {
            Lin::u64(1).sub(x)
        } else {
            let nx = Lin::u64(1).sub(x);
            self.mul_w(nx, y.clone())
        }
    }

    /// Expand every `TurboSHAKE256` [`SealSpec`] into derived 12-round `Keccak-p[1600, 12]`
    /// R1CS rows (`Dsig.DarkCoord.R1csBuilder.expandKeccakSealR`), adding zero base wires.
    pub fn expand_seals(&mut self) {
        use dsig_field::keccak::{DOMAIN_LEAF, PI_SRC, RC12, RHO};
        let seals = core::mem::take(&mut self.seals);
        for s in seals {
            let body_bit_len = s.body_bits.len();
            if s.hdr.len() != 8
                || !body_bit_len.is_multiple_of(64)
                || 4 + body_bit_len / 64 >= 17
                || s.digest.len() != seal::DIGEST_LIMBS
                || s.hdr.iter().any(|h| !h.terms.is_empty() || h.c0.value() >= (1u64 << 32))
            {
                self.invalid = true;
                return;
            }
            let mut st: Vec<Lin> = vec![Lin::zero(); 1600];
            for (idx, h) in s.hdr.iter().enumerate() {
                let v = h.c0.value();
                for bit in 0..32 {
                    if (v >> bit) & 1 == 1 {
                        st[32 * idx + bit] = Lin::u64(1);
                    }
                }
            }
            for (k, b) in s.body_bits.into_iter().enumerate() {
                st[256 + k] = b;
            }
            let dom_off = 256 + body_bit_len;
            for bit in 0..8 {
                if (DOMAIN_LEAF >> bit) & 1 == 1 {
                    st[dom_off + bit] = Lin::u64(1);
                }
            }
            st[1087] = Lin::u64(1);

            for &rc in &RC12 {
                // Theta: column parities C[x][z]
                let mut c_arr = Vec::with_capacity(320);
                for x in 0..5 {
                    for z in 0..64 {
                        let p01 = self.xor_bit_r(&st[64 * x + z], &st[64 * (x + 5) + z]);
                        let p23 = self.xor_bit_r(&st[64 * (x + 10) + z], &st[64 * (x + 15) + z]);
                        let p0123 = self.xor_bit_r(&p01, &p23);
                        let cx = self.xor_bit_r(&p0123, &st[64 * (x + 20) + z]);
                        c_arr.push(cx);
                    }
                }
                // Theta: column offsets D[x][z]
                let mut d_arr = Vec::with_capacity(320);
                for x in 0..5 {
                    for z in 0..64 {
                        let cm1 = &c_arr[64 * ((x + 4) % 5) + z];
                        let cp1 = &c_arr[64 * ((x + 1) % 5) + ((z + 63) % 64)];
                        d_arr.push(self.xor_bit_r(cm1, cp1));
                    }
                }
                // Theta: T[l][z] = st[l][z] ^ D[l % 5][z]
                let mut t_arr = Vec::with_capacity(1600);
                for l in 0..25 {
                    for z in 0..64 {
                        t_arr.push(self.xor_bit_r(&st[64 * l + z], &d_arr[64 * (l % 5) + z]));
                    }
                }
                // Rho + Pi + Chi + Iota
                let mut next = Vec::with_capacity(1600);
                for i in 0..25 {
                    let y = 5 * (i / 5);
                    let i1 = (i + 1) % 5 + y;
                    let i2 = (i + 2) % 5 + y;
                    let (s0, s1, s2) = (PI_SRC[i], PI_SRC[i1], PI_SRC[i2]);
                    let (r0, r1, r2) = (RHO[s0] as usize, RHO[s1] as usize, RHO[s2] as usize);
                    for z in 0..64 {
                        let b0 = &t_arr[64 * s0 + ((z + 64 - r0) % 64)];
                        let b1 = &t_arr[64 * s1 + ((z + 64 - r1) % 64)];
                        let b2 = &t_arr[64 * s2 + ((z + 64 - r2) % 64)];
                        let na = self.not_and_bit_r(b1, b2);
                        let ch = self.xor_bit_r(b0, &na);
                        let fin = if i == 0 && (rc >> z) & 1 == 1 {
                            Lin::u64(1).sub(&ch)
                        } else {
                            ch
                        };
                        next.push(fin);
                    }
                }
                st = next;
            }

            // Equate first 400 bits (12 u32 limbs + 1 u16 limb) with `s.digest`.
            for k in 0..12 {
                let mut packed = Lin::zero();
                for j in 0..32 {
                    packed.add_assign(&st[32 * k + j].scale(Fp::new(1u64 << j)));
                }
                self.rows.push(QuadRow {
                    a: packed.sub(&s.digest[k]),
                    b: Lin::u64(1),
                    c: Lin::zero(),
                });
            }
            let mut tail = Lin::zero();
            for j in 0..16 {
                tail.add_assign(&st[384 + j].scale(Fp::new(1u64 << j)));
            }
            self.rows.push(QuadRow {
                a: tail.sub(&s.digest[12]),
                b: Lin::u64(1),
                c: Lin::zero(),
            });
        }
    }

    #[cfg_attr(not(test), expect(dead_code, reason = "one prover that has the whole witness, for the tests"))]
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
        for s in &self.seals {
            if s.hdr.len() != 8
                || !s.body_bits.len().is_multiple_of(64)
                || 4 + s.body_bits.len() / 64 >= 17
                || s.digest.len() != seal::DIGEST_LIMBS
            {
                return Err(Error::Certificate);
            }
            let mut words = Vec::with_capacity(4 + s.body_bits.len() / 64);
            for pair in s.hdr.chunks_exact(2) {
                let lo = pair[0].eval_fp(&w).value();
                let hi = pair[1].eval_fp(&w).value();
                if lo >= (1u64 << 32) || hi >= (1u64 << 32) {
                    return Err(Error::Certificate);
                }
                words.push(lo | (hi << 32));
            }
            for bits64 in s.body_bits.chunks_exact(64) {
                let mut acc = 0u64;
                for (j, b) in bits64.iter().enumerate() {
                    let v = b.eval_fp(&w).value();
                    if v > 1 {
                        return Err(Error::Certificate);
                    }
                    acc |= v << j;
                }
                words.push(acc);
            }
            let want = seal::unpack_digest(&seal::hash_u64s(&words));
            for (d, w_limb) in s.digest.iter().zip(want) {
                if d.eval_fp(&w) != w_limb {
                    return Err(Error::Certificate);
                }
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
        // One batched multiplication per depth `1..=max_d`, its steps in tape order.
        let max_d = self.muls.iter().map(|m| m.depth).max().unwrap_or(0);
        let mut layers: Vec<Vec<&MulStep>> = vec![Vec::new(); usize::from(max_d) + 1];
        for step in &self.muls {
            layers[usize::from(step.depth)].push(step);
        }
        for layer in &layers[1..] {
            let lhs: Vec<_> = layer.iter().map(|step| step.a.eval_sh(&w)).collect();
            let rhs: Vec<_> = layer.iter().map(|step| step.b.eval_sh(&w)).collect();
            let prods = c.mul_fp_vec(&lhs, &rhs);
            for (step, p) in layer.iter().zip(prods) {
                w[step.dst as usize] = p;
            }
        }
        c.status()?;
        Ok(w)
    }
}

/// Whether the honest base witness of `input` completes to an assignment satisfying `rel`'s tape.
#[cfg(test)]
pub(crate) fn satisfied(rel: &impl Relation, input: &[u64]) -> bool {
    let mut t = Tape::new();
    rel.build_tape(&mut t);
    rel.fill_clear(input).is_ok_and(|base| t.complete_clear(base).is_ok())
}

/// Whether the base witness `base` (in `rel`'s allocation order) completes to a satisfying
/// assignment of `rel`'s tape.
#[cfg(test)]
pub(crate) fn satisfied_base(rel: &impl Relation, base: Vec<Fp>) -> bool {
    let mut t = Tape::new();
    rel.build_tape(&mut t);
    t.complete_clear(base).is_ok()
}

pub(crate) trait Relation {
    fn statement(&self) -> Digest;
    fn width(&self) -> usize;
    fn build_tape(&self, t: &mut Tape);
    #[cfg_attr(not(test), expect(dead_code, reason = "one prover that has the whole witness, for the tests"))]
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
        let wire = |k: usize| Lin::wire(Wire((blind_start + k) as u32));
        for t in 0..7 {
            self.rows.push(QuadRow { a: wire(t), b: Lin::zero(), c: Lin::zero() });
        }
        for t in 0..7 {
            self.rows.push(QuadRow { a: Lin::zero(), b: wire(7 + t), c: Lin::zero() });
        }
        for t in 0..7 {
            self.rows.push(QuadRow { a: wire(14 + t), b: Lin::u64(1), c: wire(14 + t) });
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

fn libra2_eval_point(n_w: usize, k: usize, r: Ext5) -> Vec<Ext5> {
    let mut pt = Vec::with_capacity(n_w);
    pt.push(r);
    pt.push(r.square());
    for b in 0..5 {
        pt.push(bit_ext(k, b));
    }
    pt.extend_from_slice(&limb_kronecker_point().0);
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

/// A public proof. `tape_loader`'s clearing test bounds its size by 500 KiB.
#[derive(Clone)]
pub struct Proof {
    parties: u8,
    root0: WhirDigest,
    nonces: Vec<[u8; 32]>,
    s_g1: Ext5,
    sc1_rounds: Vec<[Ext5; 3]>,
    v_lro: [Ext5; 3],
    g1_eval: Ext5,
    s00: [Ext5; 5],
    s11: [Ext5; 5],
    sc2_rounds: Vec<[Ext5; 3]>,
    w_eval: Ext5,
    g2_evals: Vec<Ext5>,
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
        for e in &self.g2_evals {
            put_ext(w, e)?;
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

    /// The same proof with a proof-of-work nonce per WHIR round appended (an encoding this
    /// verifier, which does not grind, must refuse).
    #[cfg(test)]
    pub(crate) fn with_pow_nonces(&mut self) {
        let mut wp = WhirProof::from_bytes(&self.whir_bytes).expect("own encoding");
        wp.pow_nonces = vec![0; wp.rounds.len()];
        self.whir_bytes = wp.to_bytes();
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

fn combine_leaf_digests(ds: &[WhirDigest]) -> WhirDigest {
    if ds.len() == 1 {
        ds[0]
    } else {
        hash_node(&hash_node(&ds[0], &ds[1]), &ds[2])
    }
}

fn sample_whir_queries(t: &mut Transcript, spec: &RoundSpec) -> Vec<usize> {
    // This prover has no proof-of-work step; `Schedule::optimized` never grinds.
    assert_eq!(spec.grind_bits, 0, "dark-coord's WHIR prover does not grind");
    let bits = spec.log_domain - spec.fold_vars;
    let mut q: Vec<usize> = (0..spec.queries).map(|_| t.challenge_index(bits)).collect();
    q.sort_unstable();
    q.dedup();
    q
}

fn build_whir_claims(
    n_w: usize,
    r_w: &[Ext5],
    p: &Proof,
    pub_wires: &[(u32, Fp)],
) -> Vec<(Vec<Ext5>, Ext5)> {
    let mut claims = Vec::with_capacity(1 + 10 + n_w + pub_wires.len());
    claims.push((r_w.to_vec(), p.w_eval));
    for l in 0..5 {
        claims.push((libra2_avg_point(n_w, l, Fp::ZERO), p.s00[l]));
        claims.push((libra2_avg_point(n_w, l, Fp::ONE), p.s11[l]));
    }
    let scale = limb_kronecker_point().1;
    for (k, rk) in r_w.iter().copied().enumerate() {
        claims.push((libra2_eval_point(n_w, k, rk), scale * p.g2_evals[k]));
    }
    for &(wire_idx, pub_val) in pub_wires {
        let pt: Vec<Ext5> = (0..n_w).map(|b| bit_ext(wire_idx as usize, b)).collect();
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
    if !wp.pow_nonces.is_empty() || s.rounds.iter().any(|r| r.grind_bits != 0) {
        return Err(Error::Shape);
    }
    dsig_whir::verify_claims_and_rounds_with_round0(
        s,
        true,
        p.root0,
        claims,
        &wp,
        t,
        |spec, o0, queries, r, beta, root| {
            let d = queries.len();
            let width = 1usize << spec.fold_vars;
            if o0.base.len() != d * width || o0.ext.len() != d || o0.salts.len() != d {
                return Err(dsig_whir::WhirError::Shape);
            }
            for ex in &p.extra_r0 {
                if ex.base.len() != d * width || ex.ext.len() != d || ex.salts.len() != d {
                    return Err(dsig_whir::WhirError::Shape);
                }
            }
            let b_chal = beta.ok_or(dsig_whir::WhirError::Shape)?;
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
                values.push(fold_fiber(&sum_base, x0, zt, r) + b_chal * sum_mask);
            }
            if root_from_opening(spec.log_domain - spec.fold_vars, &leaves, &o0.siblings).as_ref() != Some(root) {
                return Err(dsig_whir::WhirError::Merkle { round: 0 });
            }
            Ok(values)
        },
    )
    .map_err(|e| match e {
        dsig_whir::WhirError::Shape => Error::Shape,
        _ => Error::Certificate,
    })
}

pub(crate) fn verify(rel: &impl Relation, p: &Proof) -> Result<(), Error> {
    let mut tape = Tape::new();
    rel.build_tape(&mut tape);
    tape.expand_seals();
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
    let mut fs = Transcript::new(b"dark-coord/spartan-whir/v2");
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
        fs.absorb_ext(b"sc1", &[h0, h2, h3]);
        let rk = fs.challenge_ext();
        claim1 = reduce_round(claim1, &[h0, h2, h3], 3, rk).expect("a round has three values");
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
        fs.absorb_ext(b"sc2", &[h0, h2, h3]);
        let rk = fs.challenge_ext();
        claim2 = reduce_round(claim2, &[h0, h2, h3], 3, rk).expect("a round has three values");
        r_w.push(rk);
    }
    fs.absorb_ext(b"w_eval", &[p.w_eval]);
    fs.absorb_ext(b"g2_evals", &p.g2_evals);
    let g2_at_rw: Ext5 = p.g2_evals.iter().copied().sum();
    let mut kv = k_vec;
    for &rk in &r_w {
        kv = fold(&kv, rk);
    }
    if kv[0] * p.w_eval + rho2 * g2_at_rw != claim2 {
        return Err(Error::Certificate);
    }
    let pub_wires = rel.public_wire_claims();
    if pub_wires.iter().any(|&(idx, _)| (idx as usize) >= (1usize << lay.n_w)) {
        return Err(Error::Shape);
    }
    let claims = build_whir_claims(lay.n_w, &r_w, p, &pub_wires);
    verify_collab_whir(&sched, p, &claims, &mut fs)
}

pub(crate) fn read_checked(
    rel: &impl Relation,
    r: &mut impl std::io::Read,
    retain: bool,
) -> Result<Option<Proof>, Error> {
    let mut tape = Tape::new();
    rel.build_tape(&mut tape);
    tape.expand_seals();
    let lay = tape.finalize_layout();
    let [parties] = take::<1>(r)?;
    if !matches!(parties, 1 | 3) {
        return Err(Error::Encoding);
    }
    let p_cnt = parties as usize;
    let root0: WhirDigest = take::<WHIR_DIGEST_BYTES>(r)?;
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
        g2_evals.push(read_ext(r)?);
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
    leaf_digests: Vec<WhirDigest>,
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
        let mut r_round = Vec::with_capacity(spec.fold_vars);
        if i > 0 {
            for _ in 0..spec.fold_vars {
                let msg = quadratic_message(&hyp, &w);
                let (r, next) = sumcheck_step(t, sigma, msg);
                rp.sumcheck.push(msg);
                sigma = next;
                r_round.push(r);
                hyp = fold(&hyp, r);
                w = fold(&w, r);
                coef = fold_coeffs(&coef, r);
            }
        }
        let open_cur = |qs: &[usize], lat: &Option<(Vec<Ext5>, MerkleTree, usize)>, compress: bool, r_ch: &[Ext5]| -> Opening {
            if i == 0 {
                Opening { siblings: tree0.open(qs), ..Opening::default() }
            } else {
                let (fibs, tr, fv) = lat.as_ref().unwrap();
                let width = 1 << *fv;
                let mut o = Opening { siblings: tr.open(qs), ..Opening::default() };
                for &q in qs {
                    let leaf = &fibs[q * width..(q + 1) * width];
                    if compress {
                        let (x0, zt) = fiber_base(spec.log_domain, *fv, q);
                        compress_folded_leaf(leaf, x0, zt, r_ch, &mut o.ext);
                    } else {
                        o.ext.extend_from_slice(leaf);
                    }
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
            rp.opening = open_cur(&qs, &later, false, &r_round);
            let ys: Vec<Fp> = qs.iter().map(|&q| fiber_point(spec.log_domain, spec.fold_vars, q)).collect();
            let domain_shift = next.log_domain - (spec.log_domain - spec.fold_vars);
            let shift: Vec<Ext5> = qs
                .iter()
                .map(|&q| code[bit_reverse(q << domain_shift, next.log_domain)])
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
            rp.opening = open_cur(&qs, &later, i > 0, &r_round);
        }
        proofs.push(rp);
    }
    (WhirProof { ood: Vec::new(), rounds: proofs, final_poly: coef, pow_nonces: Vec::new() }, queries0)
}

#[cfg_attr(not(test), expect(dead_code, reason = "one prover that has the whole witness, for the tests"))]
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

/// A Libra mask whose round `t` is the `ell = 2` power mask with `E` cells
/// `sum_l X^l cells_of(t, l)`, read from (a share of) the witness tape.
struct QuadCellMask<C> {
    rounds: usize,
    cells_of: C,
}

impl<C: Fn(usize, usize) -> [Fp; 4]> LibraMask<Ext5> for QuadCellMask<C> {
    fn rounds(&self) -> usize {
        self.rounds
    }

    fn eval(&self, t: usize, y: Ext5) -> Ext5 {
        (0..5).map(|l| ext_basis(l) * eval_quad_cell((self.cells_of)(t, l), y)).sum()
    }
}

/// `S_G` of the stage-1 mask, on one share of the tape.
fn libra1_sum_share(lay: &Layout, w_share: &[Fp]) -> Ext5 {
    libra::mask_sum(&QuadCellMask {
        rounds: lay.n_row,
        cells_of: |k: usize, l: usize| {
            let b = lay.libra1_start + (5 * k + l) * 4;
            array::from_fn(|c| w_share[b + c])
        },
    })
}

/// The mask's round-`k` term at `X = 0, 2, 3` after the challenges `r_prev`, on one share.
fn libra_round_eval_share(m: usize, k: usize, r_prev: &[Ext5], cells_of: impl Fn(usize, usize) -> [Fp; 4]) -> [Ext5; 3] {
    assert_eq!(r_prev.len(), k);
    let mask = QuadCellMask { rounds: m, cells_of };
    let mut rounds = LibraRounds::new(&mask);
    for &r in r_prev {
        rounds.bind(&mask, r);
    }
    [0u64, 2, 3].map(|x| rounds.round_value(&mask, Ext5::from_u64(x)))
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
    let errs: Vec<_> = tape
        .rows
        .iter()
        .zip(prods)
        .map(|(row, p)| seal::sub_fp(p, row.c.eval_sh(w)))
        .collect();
    if seal::check_all_zero_ext5_mpc(c, &errs)? {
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
    #[cfg_attr(not(test), expect(dead_code, reason = "one prover that has the whole witness, for the tests"))]
    Local { w: Vec<Fp>, r0: PartyR0 },
    Sim3 { w: Vec<Shares<Fp>>, r0s: Box<[PartyR0; 3]> },
    Role3 { w: Vec<Shares<Fp>>, r0_own: PartyR0, r0_next: PartyR0, role: &'a mut Role<L> },
}

fn eval_lin_p(lin: &Lin, w: &[Shares<Fp>], p: usize) -> Ext5 {
    let mut acc = if p == 0 { lin.c0 } else { Fp::ZERO };
    for &(idx, c) in &lin.terms {
        acc += c * w[idx as usize].0[p];
    }
    Ext5::from_base(acc)
}

fn pack_tree0_words(r0: &PartyR0) -> Vec<u64> {
    let mut msg = to_words(&r0.blinding.tree_nonce);
    for d in &r0.leaf_digests {
        msg.extend(to_words(d));
    }
    msg
}

fn pack_open_r0_words(o: &ExtraR0) -> Vec<u64> {
    let mut msg = Vec::with_capacity(o.base.len() + o.ext.len() * 5 + o.salts.len() * 4);
    msg.extend(o.base.iter().map(|x| x.value()));
    msg.extend(pack_exts(&o.ext));
    for s in &o.salts {
        msg.extend(to_words(s));
    }
    msg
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
        Mode::Local { r0, .. } => {
            let nonces = vec![r0.blinding.tree_nonce];
            (1, MerkleTree::new(r0.leaf_digests.clone()), nonces)
        }
        Mode::Sim3 { r0s, .. } => {
            let nonces: Vec<[u8; 32]> = r0s.iter().map(|p| p.blinding.tree_nonce).collect();
            let comb = hash_leaves(fibers, |j| {
                combine_leaf_digests(&[r0s[0].leaf_digests[j], r0s[1].leaf_digests[j], r0s[2].leaf_digests[j]])
            });
            (3, MerkleTree::new(comb), nonces)
        }
        Mode::Role3 { r0_own, r0_next, role, .. } => {
            let own_msg = pack_tree0_words(r0_own);
            let next_msg = pack_tree0_words(r0_next);
            let pub_w = role.open_replicated_words(&own_msg, &next_msg)?;
            let read_bytes = |ws: &[u64], len: usize| -> Vec<u8> {
                ws.iter().flat_map(|w| w.to_le_bytes()).take(len).collect()
            };
            let nonces: Vec<[u8; 32]> = (0..3).map(|p| read_bytes(&pub_w[p][..4], 32).try_into().unwrap()).collect();
            let comb = hash_leaves(fibers, |j| {
                let ds: [WhirDigest; 3] = array::from_fn(|p| {
                    read_bytes(&pub_w[p][4 + 7 * j..4 + 7 * (j + 1)], WHIR_DIGEST_BYTES).try_into().unwrap()
                });
                combine_leaf_digests(&ds)
            });
            (3, MerkleTree::new(comb), nonces)
        }
    };
    let root0 = tree0.root();
    let open_rep_exts = |mode: &mut Mode<'_, L>, own: Vec<Ext5>, next: Vec<Ext5>| -> Result<Vec<Ext5>, Error> {
        match mode {
            Mode::Local { .. } | Mode::Sim3 { .. } => Ok(own),
            Mode::Role3 { role, .. } => {
                let (i, j) = (role.index, (role.index + 1) % 3);
                let sh: Vec<Shares<Ext5>> = own
                    .into_iter()
                    .zip(next)
                    .map(|(a, b)| {
                        let mut s = Shares([Ext5::ZERO; 3]);
                        s.0[i] = a;
                        s.0[j] = b;
                        s
                    })
                    .collect();
                role.open_replicated_ext5(&sh)
            }
        }
    };
    let mut fs = Transcript::new(b"dark-coord/spartan-whir/v2");
    fs.absorb_digest(b"statement", &statement);
    fs.absorb(b"whir-desc", &schedule_descriptor(&sched));
    fs.absorb(b"parties", &[parties]);
    fs.absorb_digest(b"root0", &root0);
    for n in &nonces {
        fs.absorb(b"nonce", n);
    }
    let tau = fs.challenge_exts(lay.n_row);
    let (s_g1_own, s_g1_next) = match &mode {
        Mode::Local { w, .. } => (libra1_sum_share(lay, w), Ext5::ZERO),
        Mode::Sim3 { w, .. } => (
            (0..3).map(|p| libra1_sum_share(lay, &w.iter().map(|s| s.0[p]).collect::<Vec<_>>())).sum(),
            Ext5::ZERO,
        ),
        Mode::Role3 { w, role, .. } => {
            let (i, j) = (role.index, (role.index + 1) % 3);
            (
                libra1_sum_share(lay, &w.iter().map(|s| s.0[i]).collect::<Vec<_>>()),
                libra1_sum_share(lay, &w.iter().map(|s| s.0[j]).collect::<Vec<_>>()),
            )
        }
    };
    let s_g1 = open_rep_exts(&mut mode, vec![s_g1_own], vec![s_g1_next])?[0];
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
                    o_p[p][m] = eval_lin_p(&row.c, w, p);
                }
            }
        }
    }
    let mut r_m = Vec::with_capacity(lay.n_row);
    let mut sc1_rounds = Vec::with_capacity(lay.n_row);
    let mut claim1 = rho1 * s_g1;
    for k in 0..lay.n_row {
        let half = eq_t.len() / 2;
        let msg = match &mut mode {
            Mode::Local { w, .. } => {
                let mut f_loc = [Ext5::ZERO; 3];
                for idx in 0..half {
                    let eqx = extrap_quad(eq_t[2 * idx], eq_t[2 * idx + 1]);
                    let lx = extrap_quad(l_p[0][2 * idx], l_p[0][2 * idx + 1]);
                    let rx = extrap_quad(r_p[0][2 * idx], r_p[0][2 * idx + 1]);
                    let ox = extrap_quad(o_p[0][2 * idx], o_p[0][2 * idx + 1]);
                    for c in 0..3 {
                        f_loc[c] += eqx[c] * (lx[c] * rx[c] - ox[c]);
                    }
                }
                let g_loc = libra_round_eval_share(lay.n_row, k, &r_m, |t, l| {
                    let b = lay.libra1_start + (5 * t + l) * 4;
                    array::from_fn(|c| w[b + c])
                });
                array::from_fn(|c| f_loc[c] + rho1 * g_loc[c])
            }
            Mode::Sim3 { w, .. } => {
                let mut f_loc = [Ext5::ZERO; 3];
                for idx in 0..half {
                    let eqx = extrap_quad(eq_t[2 * idx], eq_t[2 * idx + 1]);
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
                let g_loc = (0..3).fold([Ext5::ZERO; 3], |mut a, p| {
                    let g = libra_round_eval_share(lay.n_row, k, &r_m, |t, l| {
                        let b = lay.libra1_start + (5 * t + l) * 4;
                        array::from_fn(|c| w[b + c].0[p])
                    });
                    for c in 0..3 {
                        a[c] += g[c];
                    }
                    a
                });
                array::from_fn(|c| f_loc[c] + rho1 * g_loc[c])
            }
            Mode::Role3 { w, role, .. } => {
                let (i, j) = (role.index, (role.index + 1) % 3);
                let mut a_vecs: [Vec<Shares<Ext5>>; 3] = array::from_fn(|_| Vec::with_capacity(half));
                let mut b_vecs: [Vec<Shares<Ext5>>; 3] = array::from_fn(|_| Vec::with_capacity(half));
                let mut o_sum: [Shares<Ext5>; 3] = [Shares([Ext5::ZERO; 3]); 3];
                for idx in 0..half {
                    let eqx = extrap_quad(eq_t[2 * idx], eq_t[2 * idx + 1]);
                    let li = extrap_quad(l_p[i][2 * idx], l_p[i][2 * idx + 1]);
                    let lj = extrap_quad(l_p[j][2 * idx], l_p[j][2 * idx + 1]);
                    let ri = extrap_quad(r_p[i][2 * idx], r_p[i][2 * idx + 1]);
                    let rj = extrap_quad(r_p[j][2 * idx], r_p[j][2 * idx + 1]);
                    let oi = extrap_quad(o_p[i][2 * idx], o_p[i][2 * idx + 1]);
                    let oj = extrap_quad(o_p[j][2 * idx], o_p[j][2 * idx + 1]);
                    for c in 0..3 {
                        let mut sa = Shares([Ext5::ZERO; 3]);
                        sa.0[i] = eqx[c] * li[c];
                        sa.0[j] = eqx[c] * lj[c];
                        a_vecs[c].push(sa);
                        let mut sb = Shares([Ext5::ZERO; 3]);
                        sb.0[i] = ri[c];
                        sb.0[j] = rj[c];
                        b_vecs[c].push(sb);
                        o_sum[c].0[i] += eqx[c] * oi[c];
                        o_sum[c].0[j] += eqx[c] * oj[c];
                    }
                }
                let prods = role.verified_dot_ext5_batch(&[
                    (&a_vecs[0], &b_vecs[0]),
                    (&a_vecs[1], &b_vecs[1]),
                    (&a_vecs[2], &b_vecs[2]),
                ])?;
                let g_i = libra_round_eval_share(lay.n_row, k, &r_m, |t, l| {
                    let b = lay.libra1_start + (5 * t + l) * 4;
                    array::from_fn(|c| w[b + c].0[i])
                });
                let g_j = libra_round_eval_share(lay.n_row, k, &r_m, |t, l| {
                    let b = lay.libra1_start + (5 * t + l) * 4;
                    array::from_fn(|c| w[b + c].0[j])
                });
                let mut msg_sh = [Shares([Ext5::ZERO; 3]); 3];
                for c in 0..3 {
                    msg_sh[c].0[i] = prods[c].0[i] - o_sum[c].0[i] + rho1 * g_i[c];
                    msg_sh[c].0[j] = prods[c].0[j] - o_sum[c].0[j] + rho1 * g_j[c];
                }
                let msg_v = role.open_replicated_ext5(&msg_sh)?;
                [msg_v[0], msg_v[1], msg_v[2]]
            }
        };
        fs.absorb_ext(b"sc1", &msg);
        let rk = fs.challenge_ext();
        claim1 = reduce_round(claim1, &msg, 3, rk).expect("a round has three values");
        sc1_rounds.push(msg);
        r_m.push(rk);
        eq_t = fold(&eq_t, rk);
        for p in 0..3 {
            if !l_p[p].is_empty() {
                l_p[p] = fold(&l_p[p], rk);
                r_p[p] = fold(&r_p[p], rk);
                o_p[p] = fold(&o_p[p], rk);
            }
        }
    }
    let (tail1_own, tail1_next) = match &mode {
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
            (vec![l_p[0][0], r_p[0][0], o_p[0][0], g1], Vec::new())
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
            (
                vec![l_p[0][0] + l_p[1][0] + l_p[2][0], r_p[0][0] + r_p[1][0] + r_p[2][0], o_p[0][0] + o_p[1][0] + o_p[2][0], g1],
                Vec::new(),
            )
        }
        Mode::Role3 { w, role, .. } => {
            let (i, j) = (role.index, (role.index + 1) % 3);
            let eval_g1 = |p: usize| -> Ext5 {
                (0..lay.n_row)
                    .map(|t| {
                        (0..5)
                            .map(|l| {
                                let b = lay.libra1_start + (5 * t + l) * 4;
                                ext_basis(l) * eval_quad_cell(array::from_fn(|c| w[b + c].0[p]), r_m[t])
                            })
                            .sum::<Ext5>()
                    })
                    .sum()
            };
            (
                vec![l_p[i][0], r_p[i][0], o_p[i][0], eval_g1(i)],
                vec![l_p[j][0], r_p[j][0], o_p[j][0], eval_g1(j)],
            )
        }
    };
    let tail1 = open_rep_exts(&mut mode, tail1_own, tail1_next)?;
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
    root0: WhirDigest,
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
    let open_rep_exts = |mode: &mut Mode<'_, L>, own: Vec<Ext5>, next: Vec<Ext5>| -> Result<Vec<Ext5>, Error> {
        match mode {
            Mode::Local { .. } | Mode::Sim3 { .. } => Ok(own),
            Mode::Role3 { role, .. } => {
                let (i, j) = (role.index, (role.index + 1) % 3);
                let sh: Vec<Shares<Ext5>> = own
                    .into_iter()
                    .zip(next)
                    .map(|(a, b)| {
                        let mut s = Shares([Ext5::ZERO; 3]);
                        s.0[i] = a;
                        s.0[j] = b;
                        s
                    })
                    .collect();
                role.open_replicated_ext5(&sh)
            }
        }
    };
    let (w_eff_own, w_eff_next): (Vec<Fp>, Vec<Fp>) = match &mode {
        Mode::Local { w, .. } => (w.clone(), Vec::new()),
        Mode::Sim3 { w, .. } => (w.iter().map(|s| s.0[0] + s.0[1] + s.0[2]).collect(), Vec::new()),
        Mode::Role3 { w, role, .. } => {
            let (i, j) = (role.index, (role.index + 1) % 3);
            (w.iter().map(|s| s.0[i]).collect(), w.iter().map(|s| s.0[j]).collect())
        }
    };
    let is_role3 = !w_eff_next.is_empty();
    let alpha: [Ext5; 5] = array::from_fn(|_| fs.challenge_ext());
    let (mut kv, target2) =
        build_inner_weights(tape, lay, r_m, v_lro[0], v_lro[1], v_lro[2], s_g1, g1_eval, alpha);
    let inv32 = Fp::new(32).inverse();
    let compute_s00_11 = |we: &[Fp]| -> Vec<Ext5> {
        let mut out = Vec::with_capacity(10);
        for corner in [0usize, 3usize] {
            for l in 0..5 {
                let sum_k: Fp = (0..32).map(|k| we[lay.libra2_base + (l << 7) + (k << 2) + corner]).sum();
                out.push(Ext5::from_base(sum_k * inv32));
            }
        }
        out
    };
    let s00_11_own = compute_s00_11(&w_eff_own);
    let s00_11_next = if is_role3 { compute_s00_11(&w_eff_next) } else { Vec::new() };
    let s00_11 = open_rep_exts(&mut mode, s00_11_own, s00_11_next)?;
    let s00: [Ext5; 5] = s00_11[..5].try_into().unwrap();
    let s11: [Ext5; 5] = s00_11[5..].try_into().unwrap();
    fs.absorb_ext(b"s00", &s00);
    fs.absorb_ext(b"s11", &s11);
    let scale_s2 = Fp::new(32 * (1u64 << (lay.n_w - 1)));
    let s_g2: Ext5 = (0..5).map(|l| ext_basis(l) * scale_s2 * (s00[l] + s11[l])).sum();
    let rho2 = fs.challenge_ext();
    let mut claim2 = target2 + rho2 * s_g2;
    let mut w_cur_own: Vec<Ext5> = w_eff_own.iter().map(|&x| Ext5::from_base(x)).collect();
    let mut w_cur_next: Vec<Ext5> = w_eff_next.iter().map(|&x| Ext5::from_base(x)).collect();
    let mut r_w = Vec::with_capacity(lay.n_w);
    let mut sc2_rounds = Vec::with_capacity(lay.n_w);
    for k in 0..lay.n_w {
        let half = kv.len() / 2;
        let round_share = |wc: &[Ext5], we: &[Fp]| -> Vec<Ext5> {
            let mut f_loc = [Ext5::ZERO; 3];
            for idx in 0..half {
                let kx = extrap_quad(kv[2 * idx], kv[2 * idx + 1]);
                let wx = extrap_quad(wc[2 * idx], wc[2 * idx + 1]);
                for c in 0..3 {
                    f_loc[c] += kx[c] * wx[c];
                }
            }
            let g_loc = libra_round_eval_share(lay.n_w, k, &r_w, |t, l| {
                let b = lay.libra2_base + (l << 7) + (t << 2);
                array::from_fn(|c| we[b + c])
            });
            (0..3).map(|c| f_loc[c] + rho2 * g_loc[c]).collect()
        };
        let msg_own = round_share(&w_cur_own, &w_eff_own);
        let msg_next = if is_role3 { round_share(&w_cur_next, &w_eff_next) } else { Vec::new() };
        let msg_v = open_rep_exts(&mut mode, msg_own, msg_next)?;
        let msg = [msg_v[0], msg_v[1], msg_v[2]];
        fs.absorb_ext(b"sc2", &msg);
        let rk = fs.challenge_ext();
        claim2 = reduce_round(claim2, &msg, 3, rk).expect("a round has three values");
        sc2_rounds.push(msg);
        r_w.push(rk);
        kv = fold(&kv, rk);
        w_cur_own = fold(&w_cur_own, rk);
        if is_role3 {
            w_cur_next = fold(&w_cur_next, rk);
        }
    }
    let build_tail2 = |wc0: Ext5, we: &[Fp]| -> Vec<Ext5> {
        let mut out = Vec::with_capacity(1 + lay.n_w);
        out.push(wc0);
        for (k, &rk) in r_w.iter().enumerate() {
            let mask = (0..5).map(|l| {
                let b = lay.libra2_base + (l << 7) + (k << 2);
                ext_basis(l) * eval_quad_cell(array::from_fn(|c| we[b + c]), rk)
            }).sum();
            out.push(mask);
        }
        out
    };
    let tail2_own = build_tail2(w_cur_own[0], &w_eff_own);
    let tail2_next = if is_role3 { build_tail2(w_cur_next[0], &w_eff_next) } else { Vec::new() };
    let tail2 = open_rep_exts(&mut mode, tail2_own, tail2_next)?;
    let w_eval = tail2[0];
    let g2_evals = tail2[1..].to_vec();
    fs.absorb_ext(b"w_eval", &[w_eval]);
    fs.absorb_ext(b"g2_evals", &g2_evals);
    let mut dummy_p = Proof {
        parties, root0, nonces: nonces.clone(), s_g1, sc1_rounds: Vec::new(), v_lro, g1_eval,
        s00, s11, sc2_rounds: Vec::new(), w_eval, g2_evals, whir_bytes: Vec::new(), extra_r0: Vec::new(),
    };
    let claims = build_whir_claims(lay.n_w, &r_w, &dummy_p, pub_wires);
    fs.absorb(b"whir/claims", &(claims.len() as u64).to_le_bytes());
    for (z, v) in &claims {
        fs.absorb_ext(b"whir/claim-point", z);
        fs.absorb_ext(b"whir/claim-value", &[*v]);
    }
    let omegas = fs.challenge_exts(sched.ood0);
    let (ood_own, ood_next): (Vec<Ext5>, Vec<Ext5>) = match &mode {
        Mode::Local { r0, .. } => (omegas.iter().map(|&om| r0.eval_ood(om)).collect(), Vec::new()),
        Mode::Sim3 { r0s, .. } => (
            omegas.iter().map(|&om| r0s.iter().map(|p| p.eval_ood(om)).sum()).collect(),
            Vec::new(),
        ),
        Mode::Role3 { r0_own, r0_next, .. } => (
            omegas.iter().map(|&om| r0_own.eval_ood(om)).collect(),
            omegas.iter().map(|&om| r0_next.eval_ood(om)).collect(),
        ),
    };
    let ood = open_rep_exts(&mut mode, ood_own, ood_next)?;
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
        Mode::Local { r0, .. } => vec![r0.residue_tables(sched, &points)],
        Mode::Sim3 { r0s, .. } => r0s.iter().map(|p| p.residue_tables(sched, &points)).collect(),
        Mode::Role3 { r0_own, r0_next, .. } => {
            vec![r0_own.residue_tables(sched, &points), r0_next.residue_tables(sched, &points)]
        }
    };
    let k0 = sched.rounds[0].fold_vars;
    let mut first = RoundProof {
        sumcheck: Vec::new(), mask_claim: None, next_root: None, next_ood: Vec::new(), opening: Opening::default(),
    };
    let mut r_round = Vec::with_capacity(k0);
    for _ in 0..k0 {
        let (own_msg, next_msg) = if is_role3 {
            let mut l0 = [Ext5::ZERO; 2];
            let mut l1 = [Ext5::ZERO; 2];
            for ((tz, te), c) in p_tables[0].iter().zip(&coefs) {
                let [a, b] = quadratic_message(tz, te);
                l0[0] += *c * a;
                l0[1] += *c * b;
            }
            for ((tz, te), c) in p_tables[1].iter().zip(&coefs) {
                let [a, b] = quadratic_message(tz, te);
                l1[0] += *c * a;
                l1[1] += *c * b;
            }
            (vec![l0[0], l0[1]], vec![l1[0], l1[1]])
        } else {
            let mut loc = [Ext5::ZERO; 2];
            for tbls in &p_tables {
                for ((tz, te), c) in tbls.iter().zip(&coefs) {
                    let [a, b] = quadratic_message(tz, te);
                    loc[0] += *c * a;
                    loc[1] += *c * b;
                }
            }
            (vec![loc[0], loc[1]], Vec::new())
        };
        let msg_v = open_rep_exts(&mut mode, own_msg, next_msg)?;
        let msg = [msg_v[0], msg_v[1]];
        let (rk, next) = sumcheck_step(fs, sigma, msg);
        first.sumcheck.push(msg);
        sigma = next;
        r_round.push(rk);
        for tbls in &mut p_tables {
            for (tz, te) in tbls.iter_mut() {
                *tz = fold(tz, rk);
                *te = fold(te, rk);
            }
        }
    }
    let rem0 = m - k0;
    let mono_len = sched.rounds[0].dim.div_ceil(1 << k0);
    let mut w_whir = vec![Ext5::ZERO; 1 << rem0];
    for ((pt, c), (_, te)) in points.drain(..).zip(&coefs).zip(&p_tables[0]) {
        add_ext_term(&mut w_whir, *c * te[0], &pt[k0..]);
    }
    let (mu_own, mu_next) = match &mode {
        Mode::Local { r0, .. } => (inner(&padded_zeta(&r0.blinding.mask, rem0), &w_whir), Ext5::ZERO),
        Mode::Sim3 { r0s, .. } => (
            r0s.iter().map(|p| inner(&padded_zeta(&p.blinding.mask, rem0), &w_whir)).sum(),
            Ext5::ZERO,
        ),
        Mode::Role3 { r0_own, r0_next, .. } => (
            inner(&padded_zeta(&r0_own.blinding.mask, rem0), &w_whir),
            inner(&padded_zeta(&r0_next.blinding.mask, rem0), &w_whir),
        ),
    };
    let mu = open_rep_exts(&mut mode, vec![mu_own], vec![mu_next])?[0];
    fs.absorb_ext(b"whir/mask", &[mu]);
    let beta = fs.challenge_ext();
    first.mask_claim = Some(mu);
    sigma += beta * mu;
    let fold_r0_with_mask = |r0: &PartyR0| -> Vec<Ext5> {
        let mut c = r0.fold_coeffs_r0(k0, mono_len, &r_round);
        c.iter_mut().zip(&r0.blinding.mask).for_each(|(x, r)| *x += beta * *r);
        c
    };
    let (g_own, g_next): (Vec<Ext5>, Vec<Ext5>) = match &mode {
        Mode::Local { r0, .. } => (fold_r0_with_mask(r0), Vec::new()),
        Mode::Sim3 { r0s, .. } => {
            let mut acc = vec![Ext5::ZERO; mono_len];
            for p in r0s.iter() {
                for (a, (x, r)) in acc.iter_mut().zip(p.fold_coeffs_r0(k0, mono_len, &r_round).into_iter().zip(&p.blinding.mask)) {
                    *a += x + beta * *r;
                }
            }
            (acc, Vec::new())
        }
        Mode::Role3 { r0_own, r0_next, .. } => (fold_r0_with_mask(r0_own), fold_r0_with_mask(r0_next)),
    };
    let g_poly = open_rep_exts(&mut mode, g_own, g_next)?;
    let (mut wp, queries0) = finish_whir_rounds(sched, tree0, first, g_poly, w_whir, sigma, fs);
    wp.ood = ood;
    let all_r0: Vec<ExtraR0> = match &mut mode {
        Mode::Local { r0, .. } => vec![r0.open_r0(k0, &queries0)],
        Mode::Sim3 { r0s, .. } => r0s.iter().map(|p| p.open_r0(k0, &queries0)).collect(),
        Mode::Role3 { r0_own, r0_next, role, .. } => {
            let own = r0_own.open_r0(k0, &queries0);
            let next = r0_next.open_r0(k0, &queries0);
            let own_msg = pack_open_r0_words(&own);
            let next_msg = pack_open_r0_words(&next);
            let pub_w = role.open_replicated_words(&own_msg, &next_msg)?;
            let bl = own.base.len();
            let el = own.ext.len();
            (0..3)
                .map(|p| {
                    let ws = &pub_w[p];
                    let base: Vec<Fp> = ws[..bl]
                        .iter()
                        .map(|&v| if v < dsig_field::fp::P { Ok(Fp::new(v)) } else { Err(Error::Deviation) })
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
    fn rotate_back(&mut self, _: &[u64], _: &mut [u64]) -> std::io::Result<()> { unreachable!() }
    fn broadcast(&mut self, _: &[u64]) -> std::io::Result<[Vec<u64>; 3]> { unreachable!() }
}

#[cfg_attr(not(test), expect(dead_code, reason = "one prover that has the whole witness, for the tests"))]
pub(crate) fn prove_local(rel: &impl Relation, input: &[u64], rng: &mut XofRng) -> Result<Proof, Error> {
    if input.len() != rel.width() {
        return Err(Error::Shape);
    }
    let mut tape = Tape::new();
    rel.build_tape(&mut tape);
    tape.expand_seals();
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
    tape.expand_seals();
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
    tape.expand_seals();
    let w0 = {
        let mut checked = Checked::new(role);
        let base = rel.fill_mpc(&mut checked, input)?;
        let w0 = tape.complete_mpc(&mut checked, base)?;
        preflight_mpc(&tape, &mut checked, &w0)?;
        w0
    };
    let lay = tape.finalize_layout();
    let w = fill_random_blinds_mpc(&lay, w0, role);
    let sched = whir_schedule(lay.n_w);
    let [seed_own, seed_next] = role.tape_seeds();
    let (i, j) = (role.index, (role.index + 1) % 3);
    let evals_own: Vec<Fp> = w.iter().map(|s| s.0[i]).collect();
    let evals_next: Vec<Fp> = w.iter().map(|s| s.0[j]).collect();
    let r0_own = PartyR0::commit(&sched, &evals_own, &mut XofRng::from_seed(seed_own));
    let r0_next = PartyR0::commit(&sched, &evals_next, &mut XofRng::from_seed(seed_next));
    let pub_wires = rel.public_wire_claims();
    prove_core(statement, &pub_wires, &tape, &lay, Mode::Role3 { w, r0_own, r0_next, role })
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

#[cfg(test)]
#[path = "../../dsig-field/test-support/rank.rs"]
mod linear_algebra;

#[cfg(test)]
mod mask_tests {
    use super::*;

    #[test]
    fn stage_two_openings_leave_joint_mask_freedom() {
        let n_w = 11;
        let mask_base = (1 << n_w) - 1024;
        let mut rng = XofRng::from_seed([85; 32]);
        let r: Vec<_> = (0..n_w).map(|_| rng.ext5()).collect();
        let p = Proof {
            parties: 1, root0: [0; WHIR_DIGEST_BYTES], nonces: vec![], s_g1: Ext5::ZERO,
            sc1_rounds: vec![], v_lro: [Ext5::ZERO; 3], g1_eval: Ext5::ZERO,
            s00: [Ext5::ZERO; 5], s11: [Ext5::ZERO; 5], sc2_rounds: vec![],
            w_eval: Ext5::ZERO, g2_evals: vec![Ext5::ZERO; n_w], whir_bytes: vec![], extra_r0: vec![],
        };
        let claims = build_whir_claims(n_w, &r, &p, &[]);
        assert_eq!(claims.len(), 11 + n_w);

        // Hold the rest of the tape fixed. Include W(r), all ten corner averages,
        // and every round opening in a single linear system on the mask bank.
        let cells: Vec<_> = (0..n_w).flat_map(|k| (0..5).flat_map(move |l|
            (0..4).map(move |c| mask_base + (l << 7) + (k << 2) + c)
        )).collect();
        let mut matrix = Vec::new();
        let add_point = |matrix: &mut Vec<Vec<Fp>>, point: &[Ext5]| {
            let eq = eq_table(point);
            for limb in 0..5 {
                matrix.push(cells.iter().map(|&i| eq[i].0[limb]).collect());
            }
        };
        for (point, _) in &claims {
            add_point(&mut matrix, point);
        }
        let observed = linear_algebra::rank(matrix.clone(), 0);
        // Even after conditioning on every opening, the values at 2 and 3 can
        // vary freely in every round, simultaneously (ten base degrees per round).
        for k in 0..n_w {
            for x in [2, 3] {
                add_point(&mut matrix, &libra2_eval_point(n_w, k, Ext5::from_u64(x)));
            }
        }
        assert_eq!(linear_algebra::rank(matrix, 0), observed + 10 * n_w);
    }
}
