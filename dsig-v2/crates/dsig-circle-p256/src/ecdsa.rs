//! Native NIST P-256 ECDSA (`e*G + r*Q - s*R = O`, zero mod-`n` inversion) and 3-rep
//! `GF(2^128)` `MacLink` prover/verifier over `C(F_{p_256})`.
//!
//! * **Standalone ECDSA (`prove_ecdsa` / `verify_ecdsa`):** public `(Q, e)`, secret `(r, s)`,
//!   depth-9 `QuadGkr` (128 parallel 2-step Renes–Costello–Batina complete projective 3-MSM
//!   chunks + depth-8 canonical `< p_256` / `< n` binary trees + on-curve & non-zero checks)
//!   + 1-Round Interleaved Hiding `CircleBaseFold` (`log_deg = 12`).
//! * **Passkey-Linked ECDSA (`CircleEcdsaLinked`):** hidden `(Q, e, r, s, b)` committed once in
//!   Phase 1 (`CircleBaseFold`), absorbs `external` (binary spine / VOLE commitment), derives
//!   joint Phase-2 challenge (`panzk-passkey/mac/v2` bit-exact with `panzk-passkey` and
//!   `dsig-realcrypto`), and proves BOTH ECDSA and all 3 `GF(2^128)` MAC tags in a single opening!

use std::collections::HashMap;
use std::sync::{Mutex, OnceLock};

use dsig_field::rng::XofRng;
use dsig_field::Transcript;

use crate::basefold::{
    self, BaseFoldError, CircleBaseFoldParams, CircleBaseFoldProof, CircleCommitment,
    CircleP256Profile, CircleProverState,
};
use crate::fp256::{CircleScalar, Fp256, Fp256Ext2, P256_MODULUS, P256_ORDER_N, limbs_ge};
use crate::mac_link::{
    self, BLOCKS, MAC_BITS, MacLinkError, MacLinkMaskLayout, MacLinkMasks, MacLinkProof,
    MacLinkWitnessSlots, REPS, SHARED_BITS,
};
use crate::quad_gkr::{self, GkrError, MaskLayout, QuadEntry, QuadGkrMasks, QuadGkrProof, QuadLayer, QuadProgram};

const DEPTH: usize = 9;
const NUM_CHUNKS: usize = 128; // 128 chunks × 2 bits = 256 bits

/// Wire header magic for standalone (`CE01`) and linked (`CL01`) Circle-P256 proofs.
const STANDALONE_MAGIC: &[u8; 4] = b"CE01";
const LINKED_MAGIC: &[u8; 4] = b"CL01";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CircleEcdsaError {
    InvalidWitness(&'static str),
    InvalidPublicInput(&'static str),
    Gkr(GkrError),
    MacLink(MacLinkError),
    BaseFold(BaseFoldError),
    Wire,
    ProfileMismatch,
}

impl From<GkrError> for CircleEcdsaError {
    fn from(e: GkrError) -> Self {
        Self::Gkr(e)
    }
}
impl From<MacLinkError> for CircleEcdsaError {
    fn from(e: MacLinkError) -> Self {
        Self::MacLink(e)
    }
}
impl From<BaseFoldError> for CircleEcdsaError {
    fn from(e: BaseFoldError) -> Self {
        Self::BaseFold(e)
    }
}

/// Projective point `(X : Y : Z)` over `F_{p_256}` using complete Renes–Costello–Batina (`a = -3`)
/// arithmetic.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProjPt {
    pub x: Fp256,
    pub y: Fp256,
    pub z: Fp256,
}

impl ProjPt {
    pub const IDENTITY: Self = Self { x: Fp256::ZERO, y: Fp256::ONE, z: Fp256::ZERO };
    pub const GENERATOR: Self = Self { x: Fp256::CURVE_GX, y: Fp256::CURVE_GY, z: Fp256::ONE };

    pub const fn affine(x: Fp256, y: Fp256) -> Self {
        Self { x, y, z: Fp256::ONE }
    }

    pub fn is_on_curve_affine(x: Fp256, y: Fp256) -> bool {
        y.square() == x * x * x - Fp256::THREE * x + Fp256::CURVE_B
    }

    /// Normalize to `(x/z, y/z, 1)` when finite or `(0, 1, 0)` when infinite.
    pub fn normalize(self) -> Self {
        if self.z.is_zero() {
            Self::IDENTITY
        } else {
            let zi = self.z.inverse();
            Self { x: self.x * zi, y: self.y * zi, z: Fp256::ONE }
        }
    }

    /// Complete Renes–Costello–Batina doubling (`a = -3`, depth 2).
    pub fn rcb_dbl(self) -> Self {
        let (x, y, z) = (self.x, self.y, self.z);
        let t0 = x.square();
        let t1 = y.square();
        let t2 = z.square();
        let t3 = (x * y).double();
        let z3_0 = (x * z).double();
        let t4 = (y * z).double();

        let y3_0 = Fp256::THREE * (Fp256::CURVE_B * t2 - z3_0);
        let x3_l = t1 - y3_0;
        let y3_l = t1 + y3_0;
        let z3_l = Fp256::THREE * (Fp256::CURVE_B * z3_0 - Fp256::THREE * t2 - t0);
        let t0_l = Fp256::THREE * (t0 - t2);

        let y_out = x3_l * y3_l + t0_l * z3_l;
        let x_out = x3_l * t3 - t4 * z3_l;
        let z_out = (t4 * t1).double().double();
        Self { x: x_out, y: y_out, z: z_out }
    }

    /// Complete Renes–Costello–Batina addition (`a = -3`, depth 2).
    pub fn rcb_add(self, rhs: Self) -> Self {
        let (x1, y1, z1) = (self.x, self.y, self.z);
        let (x2, y2, z2) = (rhs.x, rhs.y, rhs.z);
        let t0 = x1 * x2;
        let t1 = y1 * y2;
        let t2 = z1 * z2;
        let t3 = (x1 + y1) * (x2 + y2) - t0 - t1;
        let t4 = (y1 + z1) * (y2 + z2) - t1 - t2;
        let t5 = (x1 + z1) * (x2 + z2) - t0 - t2;

        let y3_0 = Fp256::THREE * (Fp256::CURVE_B * t2 - t5);
        let z3_a = t1 - y3_0;
        let y3_a = t1 + y3_0;
        let x3_a = Fp256::THREE * (Fp256::CURVE_B * t5 - Fp256::THREE * t2 - t0);
        let t0_a = Fp256::THREE * (t0 - t2);

        let x_out = t3 * z3_a - t4 * x3_a;
        let y_out = y3_a * z3_a + x3_a * t0_a;
        let z_out = t4 * y3_a + t3 * t0_a;
        Self { x: x_out, y: y_out, z: z_out }
    }

    pub fn scalar_mul_be(self, scalar_be: &[u8; 32]) -> Self {
        let mut acc = Self::IDENTITY;
        for k in (0..256).rev() {
            acc = acc.rcb_dbl();
            if be_bit(scalar_be, k) {
                acc = acc.rcb_add(self);
            }
        }
        acc
    }
}

#[inline]
fn be_bit(bytes: &[u8; 32], k: usize) -> bool {
    (bytes[31 - k / 8] >> (k % 8)) & 1 == 1
}

#[inline]
fn limbs_bit(limbs: &[u64; 4], k: usize) -> bool {
    ((limbs[k / 64] >> (k % 64)) & 1) == 1
}

#[inline]
fn be_to_limbs(bytes: &[u8; 32]) -> [u64; 4] {
    [
        u64::from_be_bytes(bytes[24..32].try_into().unwrap()),
        u64::from_be_bytes(bytes[16..24].try_into().unwrap()),
        u64::from_be_bytes(bytes[8..16].try_into().unwrap()),
        u64::from_be_bytes(bytes[0..8].try_into().unwrap()),
    ]
}

fn is_zero_limbs(limbs: &[u64; 4]) -> bool {
    (limbs[0] | limbs[1] | limbs[2] | limbs[3]) == 0
}

/// Recover the angelic curve point `R = (r, y_R)` satisfying `e*G + r*Q - s*R = O` from a valid
/// ECDSA signature `(Q, e, r, s)`. Returns `None` if the signature is invalid.
pub fn recover_ecdsa_point_r(
    qx: &[u8; 32],
    qy: &[u8; 32],
    e: &[u8; 32],
    r: &[u8; 32],
    s: &[u8; 32],
) -> Option<(Fp256, Fp256)> {
    let qx_f = Fp256::from_be_bytes_canonical(qx)?;
    let qy_f = Fp256::from_be_bytes_canonical(qy)?;
    if !ProjPt::is_on_curve_affine(qx_f, qy_f) {
        return None;
    }
    let r_limbs = be_to_limbs(r);
    let s_limbs = be_to_limbs(s);
    if is_zero_limbs(&r_limbs) || limbs_ge(&r_limbs, &P256_ORDER_N) {
        return None;
    }
    if is_zero_limbs(&s_limbs) || limbs_ge(&s_limbs, &P256_ORDER_N) {
        return None;
    }
    let r_f = Fp256::from_canonical_limbs(r_limbs)?;
    let rhs = r_f * r_f * r_f - Fp256::THREE * r_f + Fp256::CURVE_B;
    let y_cand = rhs.sqrt()?;

    // Compute `lhs = e*G + r*Q` and check which of `±y_cand` gives `s * (r, y_R) == lhs`.
    let q_pt = ProjPt::affine(qx_f, qy_f);
    let lhs = ProjPt::GENERATOR.scalar_mul_be(e).rcb_add(q_pt.scalar_mul_be(r)).normalize();
    for y_try in [y_cand, -y_cand] {
        let s_r = ProjPt::affine(r_f, y_try).scalar_mul_be(s).normalize();
        if s_r == lhs {
            return Some((r_f, y_try));
        }
    }
    None
}

// ------------------------------------------------------------------------------------------------
// Committed Input Layout inside V_9 (`2^log_deg` `Fp256` slots)
// ------------------------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
struct WitnessSlots {
    log_deg: usize,
    one_wire: usize,
    qx_bits: usize,       // 256
    qy_bits: usize,       // 256
    e_bits: usize,        // 256  (qx || qy || e = 768 contiguous!)
    r_bits: usize,        // 256
    s_bits: usize,        // 256
    b_bits: Option<usize>,// 384 (linked mode only)
    qx: usize,
    qy: usize,
    r: usize,
    s: usize,
    y_r: usize,
    r_inv: usize,
    s_inv: usize,
    t_pts: [usize; 4],    // T[3], T[5], T[6], T[7]: 3 slots each (X, Y, Z)
    ckpts: usize,         // 127 × 3 = 381 slots: C[1..128], each (X, Y, Z)
    gkr_mask_base: usize,
}

impl WitnessSlots {
    fn new(params: &CircleBaseFoldParams, linked: bool) -> Self {
        let one_wire = params.pad_slots();
        let mut cur = one_wire + 1;
        let mut alloc = |n: usize| -> usize {
            let s = cur;
            cur += n;
            s
        };
        let qx_bits = alloc(256);
        let qy_bits = alloc(256);
        let e_bits = alloc(256);
        let r_bits = alloc(256);
        let s_bits = alloc(256);
        let b_bits = linked.then(|| alloc(MAC_BITS));
        let qx = alloc(1);
        let qy = alloc(1);
        let r = alloc(1);
        let s = alloc(1);
        let y_r = alloc(1);
        let r_inv = alloc(1);
        let s_inv = alloc(1);
        let t_pts = [alloc(3), alloc(3), alloc(3), alloc(3)];
        let ckpts = alloc((NUM_CHUNKS - 1) * 3);
        let gkr_mask_base = cur;
        Self {
            log_deg: params.log_deg,
            one_wire,
            qx_bits,
            qy_bits,
            e_bits,
            r_bits,
            s_bits,
            b_bits,
            qx,
            qy,
            r,
            s,
            y_r,
            r_inv,
            s_inv,
            t_pts,
            ckpts,
            gkr_mask_base,
        }
    }

    fn ckpt(&self, idx: usize) -> [usize; 3] {
        // idx in 1..NUM_CHUNKS
        let base = self.ckpts + (idx - 1) * 3;
        [base, base + 1, base + 2]
    }
}

// ------------------------------------------------------------------------------------------------
// Depth-9 Layered Quadratic Assembler (Law #1 clean domain types)
// ------------------------------------------------------------------------------------------------

/// One linear combination of wires at a given layer level `level` (`sum coeff * V[wire]`).
#[derive(Clone, Debug)]
struct LinRef {
    terms: Vec<(u32, Fp256)>,
}

impl LinRef {
    fn wire(w: u32) -> Self {
        Self { terms: vec![(w, Fp256::ONE)] }
    }
    fn scaled(w: u32, c: Fp256) -> Self {
        if c.is_zero() {
            Self { terms: Vec::new() }
        } else {
            Self { terms: vec![(w, c)] }
        }
    }
    fn add_term(&mut self, w: u32, c: Fp256) {
        if !c.is_zero() {
            self.terms.push((w, c));
        }
    }
    fn combine(items: &[(&LinRef, Fp256)]) -> Self {
        let mut terms = Vec::new();
        for &(lr, scale) in items {
            if scale.is_zero() {
                continue;
            }
            for &(w, c) in &lr.terms {
                terms.push((w, c * scale));
            }
        }
        Self { terms }
    }
}

/// Depth-9 layered quadratic stage tape (`level 9` = committed `V_9`, `level 0` = output `V_0`).
struct StageTape {
    one_wire_input: usize,
    log_input: usize,
    /// `next_wire[level]` for `level in 0..DEPTH` (wire 0 = ONE on `1..DEPTH`, wire 1 = Z1, wire 2 = Z2).
    next_wire: [u32; DEPTH],
    /// `entries[level]` defines `V[level]` from `V[level + 1]`.
    entries: [Vec<QuadEntry>; DEPTH],
    /// Relay cache: `(level, src_wire_at_level_plus_1) -> wire_at_level`.
    relays: [HashMap<u32, u32>; DEPTH],
    z1: Fp256,
    z2: Fp256,
    z1_pow: Fp256,
    z2_pow: Fp256,
}

impl StageTape {
    fn init(one_wire_input: usize, log_input: usize, z1: Fp256, z2: Fp256) -> Self {
        let mut next_wire = [0u32; DEPTH];
        let mut entries: [Vec<QuadEntry>; DEPTH] = core::array::from_fn(|_| Vec::new());
        // Level 0 has wires 0 = Z1_total, 1 = Z2_total.
        next_wire[0] = 2;
        // Levels 1..DEPTH have wire 0 = ONE, wire 1 = Z1_acc, wire 2 = Z2_acc.
        for l in 1..DEPTH {
            next_wire[l] = 3;
            let one_below = if l + 1 == DEPTH { one_wire_input as u32 } else { 0u32 };
            entries[l].push(QuadEntry { out: 0, left: one_below, right: one_below, coeff: Fp256::ONE });
            if l + 1 < DEPTH {
                entries[l].push(QuadEntry { out: 1, left: one_below, right: 1, coeff: Fp256::ONE });
                entries[l].push(QuadEntry { out: 2, left: one_below, right: 2, coeff: Fp256::ONE });
            }
        }
        // Carry level 1's Z1 (wire 1) and Z2 (wire 2) into level 0's wires 0 and 1.
        entries[0].push(QuadEntry { out: 0, left: 0, right: 1, coeff: Fp256::ONE });
        entries[0].push(QuadEntry { out: 1, left: 0, right: 2, coeff: Fp256::ONE });

        Self {
            one_wire_input,
            log_input,
            next_wire,
            entries,
            relays: core::array::from_fn(|_| HashMap::new()),
            z1,
            z2,
            z1_pow: Fp256::ONE,
            z2_pow: Fp256::ONE,
        }
    }

    #[inline]
    fn one_at(&self, level: usize) -> u32 {
        if level == DEPTH { self.one_wire_input as u32 } else { 0u32 }
    }

    #[inline]
    fn alloc(&mut self, level: usize) -> u32 {
        let w = self.next_wire[level];
        self.next_wire[level] += 1;
        w
    }

    /// Relay wire `w` from `src_level` up to `dst_level` (`dst_level <= src_level`).
    fn relay(&mut self, mut src_level: usize, mut w: u32, dst_level: usize) -> u32 {
        debug_assert!(dst_level <= src_level);
        while src_level > dst_level {
            let target = src_level - 1;
            if let Some(&cached) = self.relays[target].get(&w) {
                w = cached;
            } else {
                let nw = self.alloc(target);
                let one_b = self.one_at(src_level);
                self.entries[target].push(QuadEntry { out: nw, left: one_b, right: w, coeff: Fp256::ONE });
                self.relays[target].insert(w, nw);
                w = nw;
            }
            src_level = target;
        }
        w
    }

    /// Allocate a wire at `level` computing `a * b` where `a, b` are linear forms at `level + 1`.
    fn mul_lin(&mut self, level: usize, a: &LinRef, b: &LinRef) -> u32 {
        let out = self.alloc(level);
        for &(u, cu) in &a.terms {
            for &(v, cv) in &b.terms {
                self.entries[level].push(QuadEntry { out, left: u, right: v, coeff: cu * cv });
            }
        }
        out
    }

    /// Allocate a wire at `level` computing a sum of products `sum_k a_k * b_k` from `level + 1`.
    fn sum_mul_lin(&mut self, level: usize, pairs: &[(&LinRef, &LinRef, Fp256)]) -> u32 {
        let out = self.alloc(level);
        for &(a, b, sc) in pairs {
            if sc.is_zero() {
                continue;
            }
            for &(u, cu) in &a.terms {
                for &(v, cv) in &b.terms {
                    self.entries[level].push(QuadEntry { out, left: u, right: v, coeff: sc * cu * cv });
                }
            }
        }
        out
    }

    /// Fold one quadratic zero check `sum_k sc_k * a_k * b_k == 0` (inputs at `level + 1`) into
    /// `(Z1, Z2)` at `level` with random powers `(z1_pow, z2_pow)`.
    fn record_zero_sum(&mut self, level: usize, pairs: &[(&LinRef, &LinRef, Fp256)]) {
        let (o1, o2) = if level == 0 { (0u32, 1u32) } else { (1u32, 2u32) };
        let p1 = self.z1_pow;
        let p2 = self.z2_pow;
        self.z1_pow *= self.z1;
        self.z2_pow *= self.z2;
        for &(a, b, sc) in pairs {
            if sc.is_zero() {
                continue;
            }
            for &(u, cu) in &a.terms {
                for &(v, cv) in &b.terms {
                    let c = sc * cu * cv;
                    self.entries[level].push(QuadEntry { out: o1, left: u, right: v, coeff: p1 * c });
                    self.entries[level].push(QuadEntry { out: o2, left: u, right: v, coeff: p2 * c });
                }
            }
        }
    }

    /// Fold one linear zero check `a == 0` (input at `level + 1`) into `(Z1, Z2)` at `level`.
    fn record_zero_lin(&mut self, level: usize, a: &LinRef) {
        let one_b = LinRef::wire(self.one_at(level + 1));
        self.record_zero_sum(level, &[(a, &one_b, Fp256::ONE)]);
    }

    /// Complete depth-2 RCB doubling from `in_level` -> `in_level - 2` (`[X, Y, Z]` wires).
    fn emit_rcb_dbl(&mut self, in_level: usize, pt: [u32; 3]) -> [u32; 3] {
        let mid = in_level - 1;
        let out = in_level - 2;
        let (x, y, z) = (LinRef::wire(pt[0]), LinRef::wire(pt[1]), LinRef::wire(pt[2]));
        let t0 = self.mul_lin(mid, &x, &x);
        let t1 = self.mul_lin(mid, &y, &y);
        let t2 = self.mul_lin(mid, &z, &z);
        let t3 = self.sum_mul_lin(mid, &[(&x, &y, Fp256::TWO)]);
        let z3_0 = self.sum_mul_lin(mid, &[(&x, &z, Fp256::TWO)]);
        let t4 = self.sum_mul_lin(mid, &[(&y, &z, Fp256::TWO)]);

        let b3 = Fp256::THREE * Fp256::CURVE_B;
        let neg3 = -Fp256::THREE;
        // y3_0 = 3b*t2 - 3*z3_0
        // x3_l = t1 - 3b*t2 + 3*z3_0
        let mut x3_l = LinRef::wire(t1);
        x3_l.add_term(t2, -b3);
        x3_l.add_term(z3_0, Fp256::THREE);
        // y3_l = t1 + 3b*t2 - 3*z3_0
        let mut y3_l = LinRef::wire(t1);
        y3_l.add_term(t2, b3);
        y3_l.add_term(z3_0, neg3);
        // z3_l = 3b*z3_0 - 9*t2 - 3*t0
        let mut z3_l = LinRef::scaled(z3_0, b3);
        z3_l.add_term(t2, -Fp256::from_u64(9));
        z3_l.add_term(t0, neg3);
        // t0_l = 3*t0 - 3*t2
        let mut t0_l = LinRef::scaled(t0, Fp256::THREE);
        t0_l.add_term(t2, neg3);

        let lt3 = LinRef::wire(t3);
        let lt4 = LinRef::wire(t4);
        let lt1 = LinRef::wire(t1);

        let x_out = self.sum_mul_lin(out, &[(&x3_l, &lt3, Fp256::ONE), (&lt4, &z3_l, -Fp256::ONE)]);
        let y_out = self.sum_mul_lin(out, &[(&x3_l, &y3_l, Fp256::ONE), (&t0_l, &z3_l, Fp256::ONE)]);
        let z_out = self.sum_mul_lin(out, &[(&lt4, &lt1, Fp256::from_u64(4))]);
        [x_out, y_out, z_out]
    }

    /// Complete depth-2 RCB addition from `in_level` -> `in_level - 2`.
    fn emit_rcb_add(&mut self, in_level: usize, p: [u32; 3], q: [u32; 3]) -> [u32; 3] {
        let mid = in_level - 1;
        let out = in_level - 2;
        let (x1, y1, z1) = (LinRef::wire(p[0]), LinRef::wire(p[1]), LinRef::wire(p[2]));
        let (x2, y2, z2) = (LinRef::wire(q[0]), LinRef::wire(q[1]), LinRef::wire(q[2]));
        let x1y1 = LinRef::combine(&[(&x1, Fp256::ONE), (&y1, Fp256::ONE)]);
        let x2y2 = LinRef::combine(&[(&x2, Fp256::ONE), (&y2, Fp256::ONE)]);
        let y1z1 = LinRef::combine(&[(&y1, Fp256::ONE), (&z1, Fp256::ONE)]);
        let y2z2 = LinRef::combine(&[(&y2, Fp256::ONE), (&z2, Fp256::ONE)]);
        let x1z1 = LinRef::combine(&[(&x1, Fp256::ONE), (&z1, Fp256::ONE)]);
        let x2z2 = LinRef::combine(&[(&x2, Fp256::ONE), (&z2, Fp256::ONE)]);

        let t0 = self.mul_lin(mid, &x1, &x2);
        let t1 = self.mul_lin(mid, &y1, &y2);
        let t2 = self.mul_lin(mid, &z1, &z2);
        let p_xy = self.mul_lin(mid, &x1y1, &x2y2);
        let p_yz = self.mul_lin(mid, &y1z1, &y2z2);
        let p_xz = self.mul_lin(mid, &x1z1, &x2z2);

        let mut t3 = LinRef::wire(p_xy);
        t3.add_term(t0, -Fp256::ONE);
        t3.add_term(t1, -Fp256::ONE);

        let mut t4 = LinRef::wire(p_yz);
        t4.add_term(t1, -Fp256::ONE);
        t4.add_term(t2, -Fp256::ONE);

        let mut t5 = LinRef::wire(p_xz);
        t5.add_term(t0, -Fp256::ONE);
        t5.add_term(t2, -Fp256::ONE);

        let b3 = Fp256::THREE * Fp256::CURVE_B;
        let neg3 = -Fp256::THREE;
        // y3_0 = 3b*t2 - 3*t5
        // z3_a = t1 - y3_0 = t1 - 3b*t2 + 3*t5
        let mut z3_a = LinRef::combine(&[(&t5, Fp256::THREE)]);
        z3_a.add_term(t1, Fp256::ONE);
        z3_a.add_term(t2, -b3);
        // y3_a = t1 + y3_0 = t1 + 3b*t2 - 3*t5
        let mut y3_a = LinRef::combine(&[(&t5, neg3)]);
        y3_a.add_term(t1, Fp256::ONE);
        y3_a.add_term(t2, b3);
        // x3_a = 3b*t5 - 9*t2 - 3*t0
        let mut x3_a = LinRef::combine(&[(&t5, b3)]);
        x3_a.add_term(t2, -Fp256::from_u64(9));
        x3_a.add_term(t0, neg3);
        // t0_a = 3*t0 - 3*t2
        let mut t0_a = LinRef::scaled(t0, Fp256::THREE);
        t0_a.add_term(t2, neg3);

        let x_out = self.sum_mul_lin(out, &[(&t3, &z3_a, Fp256::ONE), (&t4, &x3_a, -Fp256::ONE)]);
        let y_out = self.sum_mul_lin(out, &[(&y3_a, &z3_a, Fp256::ONE), (&x3_a, &t0_a, Fp256::ONE)]);
        let z_out = self.sum_mul_lin(out, &[(&t4, &y3_a, Fp256::ONE), (&t3, &t0_a, Fp256::ONE)]);
        [x_out, y_out, z_out]
    }

    /// Depth-2 8-entry Straus table mux `T[e + 2*r + 4*s]` from `in_level` -> `in_level - 2`.
    fn emit_select8(
        &mut self,
        in_level: usize,
        e_w: u32,
        r_w: u32,
        s_w: u32,
        table: &[[u32; 3]; 8],
    ) -> [u32; 3] {
        let mid = in_level - 1;
        let out = in_level - 2;
        let one_in = self.one_at(in_level);
        let one_mid = self.one_at(mid);

        let le = LinRef::wire(e_w);
        let lr = LinRef::wire(r_w);
        let ls = LinRef::wire(s_w);
        let er = self.mul_lin(mid, &le, &lr);
        let e_mid = self.relay(in_level, e_w, mid);
        let r_mid = self.relay(in_level, r_w, mid);

        // P_k = T[k] + s * (T[k+4] - T[k]) for k = 0..4 (each 3 coordinates) at `mid`.
        let mut p_mid = [[0u32; 3]; 4];
        for k in 0..4 {
            for coord in 0..3 {
                let tk = table[k][coord];
                let tk4 = table[k + 4][coord];
                let mut diff = LinRef::wire(tk4);
                diff.add_term(tk, -Fp256::ONE);
                let l_tk = LinRef::wire(tk);
                let l_one = LinRef::wire(one_in);
                p_mid[k][coord] = self.sum_mul_lin(mid, &[(&l_one, &l_tk, Fp256::ONE), (&ls, &diff, Fp256::ONE)]);
            }
        }

        // Selectors at `mid`:
        // sel00 = 1 - e - r + er, sel10 = e - er, sel01 = r - er, sel11 = er.
        let mut sel00 = LinRef::wire(one_mid);
        sel00.add_term(e_mid, -Fp256::ONE);
        sel00.add_term(r_mid, -Fp256::ONE);
        sel00.add_term(er, Fp256::ONE);
        let mut sel10 = LinRef::wire(e_mid);
        sel10.add_term(er, -Fp256::ONE);
        let mut sel01 = LinRef::wire(r_mid);
        sel01.add_term(er, -Fp256::ONE);
        let sel11 = LinRef::wire(er);

        let mut res = [0u32; 3];
        for coord in 0..3 {
            let lp0 = LinRef::wire(p_mid[0][coord]);
            let lp1 = LinRef::wire(p_mid[1][coord]);
            let lp2 = LinRef::wire(p_mid[2][coord]);
            let lp3 = LinRef::wire(p_mid[3][coord]);
            res[coord] = self.sum_mul_lin(
                out,
                &[
                    (&sel00, &lp0, Fp256::ONE),
                    (&sel10, &lp1, Fp256::ONE),
                    (&sel01, &lp2, Fp256::ONE),
                    (&sel11, &lp3, Fp256::ONE),
                ],
            );
        }
        res
    }

    /// Record the 3 degree-2 projective match checks `out_pt ~ target_pt` at `check_level`
    /// (both `out_pt` and `target_pt` live at `check_level + 1`):
    /// * `Xo - Xn * Zo = 0`
    /// * `Zn * Yo - Yn * Zo = 0`
    /// * `(1 - Zn) * Zo = 0`
    fn record_proj_match(&mut self, check_level: usize, out_pt: [u32; 3], target_pt: [u32; 3]) {
        let one_b = LinRef::wire(self.one_at(check_level + 1));
        let (xo, yo, zo) = (LinRef::wire(out_pt[0]), LinRef::wire(out_pt[1]), LinRef::wire(out_pt[2]));
        let (xn, yn, zn) = (LinRef::wire(target_pt[0]), LinRef::wire(target_pt[1]), LinRef::wire(target_pt[2]));
        let mut one_minus_zn = one_b.clone();
        one_minus_zn.add_term(target_pt[2], -Fp256::ONE);

        self.record_zero_sum(check_level, &[(&one_b, &xo, Fp256::ONE), (&xn, &zo, -Fp256::ONE)]);
        self.record_zero_sum(check_level, &[(&zn, &yo, Fp256::ONE), (&yn, &zo, -Fp256::ONE)]);
        self.record_zero_sum(check_level, &[(&one_minus_zn, &zo, Fp256::ONE)]);
    }

    /// Depth-8 binary comparison tree proving `bit_vec[0..256] < bound_limbs` (`bit 0` is LSB),
    /// starting at `V_9`, reducing to `(eq, lt)` at `V_1`, and checking `lt - 1 == 0` at `V_0`.
    fn emit_strict_lt_tree(&mut self, bits_start: usize, bound: &[u64; 4]) {
        let one_in = self.one_at(DEPTH);
        // Step 0 (`V_9 -> V_8`): merge pairs `(2*i, 2*i + 1)` (`hi = 2*i + 1`, `lo = 2*i`).
        let bit_eq_lt = |idx: usize| -> (LinRef, LinRef) {
            let bw = (bits_start + idx) as u32;
            if limbs_bit(bound, idx) {
                // c = 1: eq = a, lt = 1 - a
                let eq = LinRef::wire(bw);
                let mut lt = LinRef::wire(one_in);
                lt.add_term(bw, -Fp256::ONE);
                (eq, lt)
            } else {
                // c = 0: eq = 1 - a, lt = 0
                let mut eq = LinRef::wire(one_in);
                eq.add_term(bw, -Fp256::ONE);
                (eq, LinRef { terms: Vec::new() })
            }
        };

        let mut cur_pairs: Vec<(u32, u32)> = Vec::with_capacity(128);
        let l_one_in = LinRef::wire(one_in);
        for i in 0..128 {
            let (eq_lo, lt_lo) = bit_eq_lt(2 * i);
            let (eq_hi, lt_hi) = bit_eq_lt(2 * i + 1);
            let eq = self.mul_lin(DEPTH - 1, &eq_hi, &eq_lo);
            let lt = self.sum_mul_lin(
                DEPTH - 1,
                &[(&l_one_in, &lt_hi, Fp256::ONE), (&eq_hi, &lt_lo, Fp256::ONE)],
            );
            cur_pairs.push((eq, lt));
        }

        // Steps 1..7 (`V_8 -> V_1`): 7 more merges (`128 -> 64 -> 32 -> 16 -> 8 -> 4 -> 2 -> 1`).
        for step in 1..8 {
            let dst_level = DEPTH - 1 - step; // 7 down to 1
            let l_one = LinRef::wire(self.one_at(dst_level + 1));
            let mut next = Vec::with_capacity(cur_pairs.len() / 2);
            for i in 0..(cur_pairs.len() / 2) {
                let (eq_lo, lt_lo) = cur_pairs[2 * i];
                let (eq_hi, lt_hi) = cur_pairs[2 * i + 1];
                let l_eq_hi = LinRef::wire(eq_hi);
                let l_eq_lo = LinRef::wire(eq_lo);
                let l_lt_hi = LinRef::wire(lt_hi);
                let l_lt_lo = LinRef::wire(lt_lo);
                let eq = self.mul_lin(dst_level, &l_eq_hi, &l_eq_lo);
                let lt = self.sum_mul_lin(
                    dst_level,
                    &[(&l_one, &l_lt_hi, Fp256::ONE), (&l_eq_hi, &l_lt_lo, Fp256::ONE)],
                );
                next.push((eq, lt));
            }
            cur_pairs = next;
        }
        debug_assert_eq!(cur_pairs.len(), 1);
        // Check `lt - 1 == 0` at level 0 (`V_1 -> V_0`).
        let (_, lt_root) = cur_pairs[0];
        let mut check = LinRef::wire(lt_root);
        check.add_term(self.one_at(1), -Fp256::ONE);
        self.record_zero_lin(0, &check);
    }

    fn finish(self) -> QuadProgram {
        let mut layers = Vec::with_capacity(DEPTH);
        let mut log_sizes = [0usize; DEPTH + 1];
        log_sizes[DEPTH] = self.log_input;
        for l in 0..DEPTH {
            let sz = (self.next_wire[l] as usize).max(2).next_power_of_two();
            log_sizes[l] = sz.trailing_zeros() as usize;
        }
        for l in 0..DEPTH {
            // Coalesce duplicate `(out, left, right)` terms (canonicalizing `left <= right` since
            // multiplication is commutative!) — cuts sparse GKR entries ~3x for both prover and verifier!
            let mut raw = self.entries[l].clone();
            for e in &mut raw {
                if e.left > e.right {
                    core::mem::swap(&mut e.left, &mut e.right);
                }
            }
            raw.sort_unstable_by_key(|e| (e.out, e.left, e.right));
            let mut merged: Vec<QuadEntry> = Vec::with_capacity(raw.len());
            for e in raw {
                if let Some(last) = merged.last_mut() {
                    if last.out == e.out && last.left == e.left && last.right == e.right {
                        last.coeff += e.coeff;
                        continue;
                    }
                }
                merged.push(e);
            }
            merged.retain(|e| !e.coeff.is_zero());
            layers.push(QuadLayer {
                log_out: log_sizes[l],
                log_in: log_sizes[l + 1],
                entries: merged,
            });
        }
        QuadProgram { one_wire: self.one_wire_input, layers }
    }
}

/// Public statement passed into the ECDSA `QuadProgram` builder.
enum EcdsaPublic<'a> {
    Standalone { qx: &'a [u8; 32], qy: &'a [u8; 32], e: &'a [u8; 32] },
    Linked,
}

/// Compile the complete depth-9 NIST P-256 ECDSA `QuadProgram` for `(slots, public, z1, z2)`.
fn assemble_ecdsa_program(
    slots: &WitnessSlots,
    public: EcdsaPublic<'_>,
    z1: Fp256,
    z2: Fp256,
) -> QuadProgram {
    let mut tape = StageTape::init(slots.one_wire, slots.log_deg, z1, z2);
    let one9 = slots.one_wire as u32;

    // 1. Booleanity of all bit inputs and Z flags at level 8 (`V_9 -> V_8`).
    let mut bool_wires: Vec<u32> = Vec::with_capacity(1800);
    for base in [slots.qx_bits, slots.qy_bits, slots.e_bits, slots.r_bits, slots.s_bits] {
        for k in 0..256 {
            bool_wires.push((base + k) as u32);
        }
    }
    if let Some(bb) = slots.b_bits {
        for k in 0..MAC_BITS {
            bool_wires.push((bb + k) as u32);
        }
    }
    for &tp in &slots.t_pts {
        bool_wires.push((tp + 2) as u32);
    }
    for c in 1..NUM_CHUNKS {
        bool_wires.push(slots.ckpt(c)[2] as u32);
    }
    for bw in bool_wires {
        let lb = LinRef::wire(bw);
        let mut lb_m1 = LinRef::wire(bw);
        lb_m1.add_term(one9, -Fp256::ONE);
        tape.record_zero_sum(8, &[(&lb, &lb_m1, Fp256::ONE)]);
    }

    // 2. Normalized projective point invariants `(1 - Z) * X == 0` and `(1 - Z) * (Y - 1) == 0`.
    let mut norm_pts: Vec<[usize; 3]> = Vec::with_capacity(4 + NUM_CHUNKS - 1);
    for &tp in &slots.t_pts {
        norm_pts.push([tp, tp + 1, tp + 2]);
    }
    for c in 1..NUM_CHUNKS {
        norm_pts.push(slots.ckpt(c));
    }
    for [xw, yw, zw] in norm_pts {
        let mut omz = LinRef::wire(one9);
        omz.add_term(zw as u32, -Fp256::ONE);
        let lx = LinRef::wire(xw as u32);
        let mut lym1 = LinRef::wire(yw as u32);
        lym1.add_term(one9, -Fp256::ONE);
        tape.record_zero_sum(8, &[(&omz, &lx, Fp256::ONE)]);
        tape.record_zero_sum(8, &[(&omz, &lym1, Fp256::ONE)]);
    }

    // 3. Bit-packing consistency: `qx == sum 2^k qx_bits[k]`, etc.
    for (scalar_w, bits_base) in [
        (slots.qx, slots.qx_bits),
        (slots.qy, slots.qy_bits),
        (slots.r, slots.r_bits),
        (slots.s, slots.s_bits),
    ] {
        let mut lin = LinRef::scaled(scalar_w as u32, -Fp256::ONE);
        let mut pow2 = Fp256::ONE;
        for k in 0..256 {
            lin.add_term((bits_base + k) as u32, pow2);
            pow2 = pow2.double();
        }
        tape.record_zero_lin(8, &lin);
    }

    // Standalone public pinning: `qx_bits == pub_qx`, `qy_bits == pub_qy`, `e_bits == pub_e`.
    if let EcdsaPublic::Standalone { qx, qy, e } = public {
        for (bits_base, bytes) in [(slots.qx_bits, qx), (slots.qy_bits, qy), (slots.e_bits, e)] {
            for k in 0..256 {
                let mut lin = LinRef::wire((bits_base + k) as u32);
                if be_bit(bytes, k) {
                    lin.add_term(one9, -Fp256::ONE);
                }
                tape.record_zero_lin(8, &lin);
            }
        }
    }

    // 4. Non-zero `r, s`: `r * r_inv - 1 == 0`, `s * s_inv - 1 == 0`.
    {
        let l_one = LinRef::wire(one9);
        let lr = LinRef::wire(slots.r as u32);
        let lri = LinRef::wire(slots.r_inv as u32);
        let ls = LinRef::wire(slots.s as u32);
        let lsi = LinRef::wire(slots.s_inv as u32);
        tape.record_zero_sum(8, &[(&lr, &lri, Fp256::ONE), (&l_one, &l_one, -Fp256::ONE)]);
        tape.record_zero_sum(8, &[(&ls, &lsi, Fp256::ONE), (&l_one, &l_one, -Fp256::ONE)]);
    }

    // 5. Canonical `< p_256` on `(qx, qy)` and `< n_256` on `(r, s)` (depth 8 binary trees).
    tape.emit_strict_lt_tree(slots.qx_bits, &P256_MODULUS);
    tape.emit_strict_lt_tree(slots.qy_bits, &P256_MODULUS);
    tape.emit_strict_lt_tree(slots.r_bits, &P256_ORDER_N);
    tape.emit_strict_lt_tree(slots.s_bits, &P256_ORDER_N);

    // 6. On-curve checks for `Q = (qx, qy)` and `R = (r, y_r)` (`y^2 = x^3 - 3x + b`, depth 2: V_9 -> V_8 -> V_7).
    for (xw, yw) in [(slots.qx as u32, slots.qy as u32), (slots.r as u32, slots.y_r as u32)] {
        let lx = LinRef::wire(xw);
        let ly = LinRef::wire(yw);
        let x2 = tape.mul_lin(8, &lx, &lx);
        let y2 = tape.mul_lin(8, &ly, &ly);
        let x8 = tape.relay(9, xw, 8);
        let one8 = tape.one_at(8);
        let l_one8 = LinRef::wire(one8);
        let l_x2 = LinRef::wire(x2);
        let l_x8 = LinRef::wire(x8);
        let l_y2 = LinRef::wire(y2);
        tape.record_zero_sum(
            7,
            &[
                (&l_x2, &l_x8, Fp256::ONE),
                (&l_one8, &l_x8, -Fp256::THREE),
                (&l_one8, &l_one8, Fp256::CURVE_B),
                (&l_one8, &l_y2, -Fp256::ONE),
            ],
        );
    }

    // Build constant wires at V_8 for `0`, `GX`, `GY`, `-y_r` (and Straus table at V_8 and V_5!).
    // Wait: to keep V_9 -> V_8 super clean, construct T[0..8] at V_8 directly? Wait: `T[0..8]`
    // for step 1 starts at V_9 -> V_8 -> V_7!
    // At V_9, we need wire representations of T[0] = (0, 1, 0), T[1] = (GX, GY, 1), T[2] = (qx, qy, 1),
    // T[4] = (r, -y_r, 1), plus T[3, 5, 6, 7] from `slots.t_pts`!
    // Note: in `emit_select8` at `in_level = 9`, `T[0], T[1], T[4]` use linear combinations of `ONE_WIRE`
    // and `y_r`, so let's materialize a helper `emit_select8_from_lin` (just accepts `[LinRef; 3]`!)
    // OR check Straus table `T[3]=G+Q, T[5]=G-R, T[6]=Q-R, T[7]=T[3]-R` cleanly at V_8 -> V_6 -> V_5!
    let zero_w8 = tape.alloc(8); // 0 entries => always 0!
    let gx_w8 = {
        let l = LinRef::scaled(one9, Fp256::CURVE_GX);
        let lo = LinRef::wire(one9);
        tape.mul_lin(8, &l, &lo)
    };
    let gy_w8 = {
        let l = LinRef::scaled(one9, Fp256::CURVE_GY);
        let lo = LinRef::wire(one9);
        tape.mul_lin(8, &l, &lo)
    };
    let neg_yr_w8 = {
        let l = LinRef::scaled(slots.y_r as u32, -Fp256::ONE);
        let lo = LinRef::wire(one9);
        tape.mul_lin(8, &l, &lo)
    };
    let one8 = tape.one_at(8);
    let qx8 = tape.relay(9, slots.qx as u32, 8);
    let qy8 = tape.relay(9, slots.qy as u32, 8);
    let r8 = tape.relay(9, slots.r as u32, 8);

    let t8: [[u32; 3]; 8] = [
        [zero_w8, one8, zero_w8],
        [gx_w8, gy_w8, one8],
        [qx8, qy8, one8],
        [
            tape.relay(9, slots.t_pts[0] as u32, 8),
            tape.relay(9, (slots.t_pts[0] + 1) as u32, 8),
            tape.relay(9, (slots.t_pts[0] + 2) as u32, 8),
        ],
        [r8, neg_yr_w8, one8],
        [
            tape.relay(9, slots.t_pts[1] as u32, 8),
            tape.relay(9, (slots.t_pts[1] + 1) as u32, 8),
            tape.relay(9, (slots.t_pts[1] + 2) as u32, 8),
        ],
        [
            tape.relay(9, slots.t_pts[2] as u32, 8),
            tape.relay(9, (slots.t_pts[2] + 1) as u32, 8),
            tape.relay(9, (slots.t_pts[2] + 2) as u32, 8),
        ],
        [
            tape.relay(9, slots.t_pts[3] as u32, 8),
            tape.relay(9, (slots.t_pts[3] + 1) as u32, 8),
            tape.relay(9, (slots.t_pts[3] + 2) as u32, 8),
        ],
    ];

    // 7. Verify Straus table points `T[3]=G+Q, T[5]=G-R, T[6]=Q-R, T[7]=T[3]-R` (`V_8 -> V_6`, checked at `V_5`).
    for (a_idx, b_idx, dst_idx) in [(1usize, 2usize, 3usize), (1, 4, 5), (2, 4, 6), (3, 4, 7)] {
        let sum6 = tape.emit_rcb_add(8, t8[a_idx], t8[b_idx]);
        let tgt6 = [
            tape.relay(8, t8[dst_idx][0], 6),
            tape.relay(8, t8[dst_idx][1], 6),
            tape.relay(8, t8[dst_idx][2], 6),
        ];
        tape.record_proj_match(5, sum6, tgt6);
    }

    // Relay Straus table `t8` up to level 5 (for Step 2 mux at `5 -> 3`).
    let t5: [[u32; 3]; 8] = core::array::from_fn(|k| {
        [
            tape.relay(8, t8[k][0], 5),
            tape.relay(8, t8[k][1], 5),
            tape.relay(8, t8[k][2], 5),
        ]
    });

    // Wait: for Step 1 (`c = 0..128`), `T_hi` can start from `t8` at level 8 -> level 6!
    // Check total depth if Step 1 starts at level 8:
    //   - `dbl1`: starts at V_9 -> V_7, relay to V_6 (Wait: or start `dbl1` at V_8 -> V_6, `select8` at V_8 -> V_6!)
    //   - Then `add1`: V_6 -> V_4!
    //   - Then `dbl2`: V_4 -> V_2, `select8(lo)`: V_5 -> V_3 -> relay to V_2 (OR start `select8(lo)` at V_4 -> V_2!!)!
    //   - Then `add2`: V_2 -> V_0? Wait: `add2` finishes at V_0, then boundary match needs 1 MORE layer!
    //   AHA!! Look at that 1-layer shift:
    //   If `select8(hi)` runs from `V_9 -> V_7` (in parallel with `dbl1` `V_9 -> V_7`!), then:
    //     - `V_9 -> V_7`: `dbl1` AND `select8(hi)`!
    //     - `V_7 -> V_5`: `add1(D1, T_hi)` -> `M1` at `V_5`!
    //     - `V_5 -> V_3`: `dbl2(M1)` AND `select8(lo)` (using `t5`!) -> `D2, T_lo` at `V_3`!
    //     - `V_3 -> V_1`: `add2(D2, T_lo)` -> `M2` at `V_1`!
    //     - `V_1 -> V_0`: `record_proj_match(0, M2, Target)` -> EXACTLY LEVEL 0!!
    //   All we need for `select8(hi)` at `V_9 -> V_7` is linear `[LinRef; 3]` for `T[0..8]` at `V_9`!
    let t9_lin: [[LinRef; 3]; 8] = [
        [LinRef { terms: Vec::new() }, LinRef::wire(one9), LinRef { terms: Vec::new() }],
        [LinRef::scaled(one9, Fp256::CURVE_GX), LinRef::scaled(one9, Fp256::CURVE_GY), LinRef::wire(one9)],
        [LinRef::wire(slots.qx as u32), LinRef::wire(slots.qy as u32), LinRef::wire(one9)],
        [
            LinRef::wire(slots.t_pts[0] as u32),
            LinRef::wire((slots.t_pts[0] + 1) as u32),
            LinRef::wire((slots.t_pts[0] + 2) as u32),
        ],
        [LinRef::wire(slots.r as u32), LinRef::scaled(slots.y_r as u32, -Fp256::ONE), LinRef::wire(one9)],
        [
            LinRef::wire(slots.t_pts[1] as u32),
            LinRef::wire((slots.t_pts[1] + 1) as u32),
            LinRef::wire((slots.t_pts[1] + 2) as u32),
        ],
        [
            LinRef::wire(slots.t_pts[2] as u32),
            LinRef::wire((slots.t_pts[2] + 1) as u32),
            LinRef::wire((slots.t_pts[2] + 2) as u32),
        ],
        [
            LinRef::wire(slots.t_pts[3] as u32),
            LinRef::wire((slots.t_pts[3] + 1) as u32),
            LinRef::wire((slots.t_pts[3] + 2) as u32),
        ],
    ];

    // Zero wire at V_1 for final target `O = (0, 1, 0)`.
    let zero_w1 = tape.relay(8, zero_w8, 1);
    let one1 = tape.one_at(1);

    // 8. 128 Parallel 2-Step RCB 3-MSM Chunks (`V_9 -> V_0`, Exact Depth 9!).
    for c in 0..NUM_CHUNKS {
        let bit_hi = 255 - 2 * c;
        let bit_lo = 254 - 2 * c;
        let e_hi = (slots.e_bits + bit_hi) as u32;
        let r_hi = (slots.r_bits + bit_hi) as u32;
        let s_hi = (slots.s_bits + bit_hi) as u32;
        let e_lo = (slots.e_bits + bit_lo) as u32;
        let r_lo = (slots.r_bits + bit_lo) as u32;
        let s_lo = (slots.s_bits + bit_lo) as u32;

        // Step 1: `D1 = rcb_dbl(start)` at `V_9 -> V_7`.
        // For `c == 0`, `start = O = (0, 1, 0)`, and `dbl(O) = O` -> skip doubling!
        let d1_at7 = if c == 0 {
            let z7 = tape.relay(8, zero_w8, 7);
            [z7, tape.one_at(7), z7]
        } else {
            let ck = slots.ckpt(c);
            tape.emit_rcb_dbl(9, [ck[0] as u32, ck[1] as u32, ck[2] as u32])
        };

        // Step 1 mux: `T_hi = select8(e_hi, r_hi, s_hi, t9_lin)` at `V_9 -> V_7`.
        let t_hi_at7 = {
            let le = LinRef::wire(e_hi);
            let lr = LinRef::wire(r_hi);
            let ls = LinRef::wire(s_hi);
            let er8 = tape.mul_lin(8, &le, &lr);
            let e8 = tape.relay(9, e_hi, 8);
            let r8_b = tape.relay(9, r_hi, 8);
            let l_one9 = LinRef::wire(one9);

            let mut p8 = [[0u32; 3]; 4];
            for k in 0..4 {
                for coord in 0..3 {
                    let diff = LinRef::combine(&[(&t9_lin[k + 4][coord], Fp256::ONE), (&t9_lin[k][coord], -Fp256::ONE)]);
                    p8[k][coord] = tape.sum_mul_lin(
                        8,
                        &[(&l_one9, &t9_lin[k][coord], Fp256::ONE), (&ls, &diff, Fp256::ONE)],
                    );
                }
            }

            let mut sel00 = LinRef::wire(one8);
            sel00.add_term(e8, -Fp256::ONE);
            sel00.add_term(r8_b, -Fp256::ONE);
            sel00.add_term(er8, Fp256::ONE);
            let mut sel10 = LinRef::wire(e8);
            sel10.add_term(er8, -Fp256::ONE);
            let mut sel01 = LinRef::wire(r8_b);
            sel01.add_term(er8, -Fp256::ONE);
            let sel11 = LinRef::wire(er8);

            let mut res = [0u32; 3];
            for coord in 0..3 {
                let lp0 = LinRef::wire(p8[0][coord]);
                let lp1 = LinRef::wire(p8[1][coord]);
                let lp2 = LinRef::wire(p8[2][coord]);
                let lp3 = LinRef::wire(p8[3][coord]);
                res[coord] = tape.sum_mul_lin(
                    7,
                    &[
                        (&sel00, &lp0, Fp256::ONE),
                        (&sel10, &lp1, Fp256::ONE),
                        (&sel01, &lp2, Fp256::ONE),
                        (&sel11, &lp3, Fp256::ONE),
                    ],
                );
            }
            res
        };

        // Step 1 add: `M1 = rcb_add(D1, T_hi)` at `V_7 -> V_5`.
        let m1_at5 = tape.emit_rcb_add(7, d1_at7, t_hi_at7);

        // Step 2: `D2 = rcb_dbl(M1)` at `V_5 -> V_3`, in parallel with `T_lo = select8` at `V_5 -> V_3`.
        let d2_at3 = tape.emit_rcb_dbl(5, m1_at5);
        let e_lo5 = tape.relay(9, e_lo, 5);
        let r_lo5 = tape.relay(9, r_lo, 5);
        let s_lo5 = tape.relay(9, s_lo, 5);
        let t_lo_at3 = tape.emit_select8(5, e_lo5, r_lo5, s_lo5, &t5);

        // Step 2 add: `M2 = rcb_add(D2, T_lo)` at `V_3 -> V_1`.
        let m2_at1 = tape.emit_rcb_add(3, d2_at3, t_lo_at3);

        // Boundary check at `V_1 -> V_0`: `M2 ~ C[c + 1]` (or `O` for `c == 127`).
        let target_at1 = if c + 1 < NUM_CHUNKS {
            let ck = slots.ckpt(c + 1);
            [
                tape.relay(9, ck[0] as u32, 1),
                tape.relay(9, ck[1] as u32, 1),
                tape.relay(9, ck[2] as u32, 1),
            ]
        } else {
            [zero_w1, one1, zero_w1]
        };
        tape.record_proj_match(0, m2_at1, target_at1);
    }

    tape.finish()
}

/// Populate the base-field input vector `V_9` (excluding GKR/MacLink masks, which are sampled
/// right after). Returns `None` if `(qx, qy, e, r, s)` is not a valid NIST P-256 ECDSA signature.
fn populate_ecdsa_witness(
    slots: &WitnessSlots,
    qx: &[u8; 32],
    qy: &[u8; 32],
    e: &[u8; 32],
    r: &[u8; 32],
    s: &[u8; 32],
    mac_masks: Option<&[u128; REPS]>,
    rng: &mut XofRng,
) -> Option<Vec<Fp256>> {
    let (r_f, y_r) = recover_ecdsa_point_r(qx, qy, e, r, s)?;
    let qx_f = Fp256::from_be_bytes_canonical(qx)?;
    let qy_f = Fp256::from_be_bytes_canonical(qy)?;
    let s_f = Fp256::from_canonical_limbs(be_to_limbs(s))?;

    let mut input = vec![Fp256::ZERO; 1usize << slots.log_deg];
    for pad in &mut input[..slots.one_wire] {
        *pad = Fp256::sample_rng(rng);
    }
    input[slots.one_wire] = Fp256::ONE;

    for (base, bytes) in [
        (slots.qx_bits, qx),
        (slots.qy_bits, qy),
        (slots.e_bits, e),
        (slots.r_bits, r),
        (slots.s_bits, s),
    ] {
        for k in 0..256 {
            input[base + k] = if be_bit(bytes, k) { Fp256::ONE } else { Fp256::ZERO };
        }
    }
    if let (Some(bb), Some(ms)) = (slots.b_bits, mac_masks) {
        for m in 0..MAC_BITS {
            let bit = ((ms[m / 128] >> (m % 128)) & 1) == 1;
            input[bb + m] = if bit { Fp256::ONE } else { Fp256::ZERO };
        }
    }
    input[slots.qx] = qx_f;
    input[slots.qy] = qy_f;
    input[slots.r] = r_f;
    input[slots.s] = s_f;
    input[slots.y_r] = y_r;
    input[slots.r_inv] = r_f.inverse();
    input[slots.s_inv] = s_f.inverse();

    let pt_g = ProjPt::GENERATOR;
    let pt_q = ProjPt::affine(qx_f, qy_f);
    let pt_neg_r = ProjPt::affine(r_f, -y_r);
    let t3 = pt_g.rcb_add(pt_q).normalize();
    let t5 = pt_g.rcb_add(pt_neg_r).normalize();
    let t6 = pt_q.rcb_add(pt_neg_r).normalize();
    let t7 = t3.rcb_add(pt_neg_r).normalize();
    for (slot_idx, pt) in [t3, t5, t6, t7].iter().enumerate() {
        let b = slots.t_pts[slot_idx];
        input[b] = pt.x;
        input[b + 1] = pt.y;
        input[b + 2] = pt.z;
    }

    let table = [ProjPt::IDENTITY, pt_g, pt_q, t3, pt_neg_r, t5, t6, t7];
    let mut acc = ProjPt::IDENTITY;
    for c in 0..NUM_CHUNKS {
        for off in 0..2 {
            let bit = 255 - (2 * c + off);
            acc = acc.rcb_dbl();
            let idx = (be_bit(e, bit) as usize)
                | ((be_bit(r, bit) as usize) << 1)
                | ((be_bit(s, bit) as usize) << 2);
            acc = acc.rcb_add(table[idx]);
        }
        acc = acc.normalize();
        if c + 1 < NUM_CHUNKS {
            let ck = slots.ckpt(c + 1);
            input[ck[0]] = acc.x;
            input[ck[1]] = acc.y;
            input[ck[2]] = acc.z;
        }
    }
    if acc != ProjPt::IDENTITY {
        return None;
    }
    Some(input)
}

/// The `QuadProgram` layer dimensions (identical for all `(z1, z2)` and public inputs, so the
/// prover knows the exact `mask_base_slot` before Phase-1 `CircleBaseFold::commit`), assembled
/// once per `(params, linked)` and shared for the life of the process.
fn program_shape_template(params: &CircleBaseFoldParams, linked: bool) -> &'static QuadProgram {
    type Cache = Mutex<Vec<((CircleBaseFoldParams, bool), &'static QuadProgram)>>;
    static CACHE: OnceLock<Cache> = OnceLock::new();
    let mut list = CACHE.get_or_init(|| Mutex::new(Vec::new())).lock().unwrap();
    if let Some(&(_, prog)) = list.iter().find(|(key, _)| *key == (*params, linked)) {
        return prog;
    }
    let dummy_pub = if linked {
        EcdsaPublic::Linked
    } else {
        EcdsaPublic::Standalone { qx: &[0u8; 32], qy: &[0u8; 32], e: &[0u8; 32] }
    };
    let slots = WitnessSlots::new(params, linked);
    let prog: &'static QuadProgram =
        Box::leak(Box::new(assemble_ecdsa_program(&slots, dummy_pub, Fp256::TWO, Fp256::THREE)));
    list.push(((*params, linked), prog));
    prog
}

// ------------------------------------------------------------------------------------------------
// Standalone Circle-P256 ECDSA Prover / Verifier (`Everyday80` default + `Standard128`)
// ------------------------------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CircleEcdsaProof {
    Everyday80 {
        commitment: CircleCommitment,
        gkr: QuadGkrProof<Fp256>,
        basefold: CircleBaseFoldProof<Fp256>,
    },
    Standard128 {
        commitment: CircleCommitment,
        gkr: QuadGkrProof<Fp256Ext2>,
        basefold: CircleBaseFoldProof<Fp256Ext2>,
    },
}

impl CircleEcdsaProof {
    pub fn profile(&self) -> CircleP256Profile {
        match self {
            Self::Everyday80 { .. } => CircleP256Profile::Everyday80,
            Self::Standard128 { .. } => CircleP256Profile::Standard128,
        }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let profile = self.profile();
        let params = CircleBaseFoldParams::for_profile(profile, 12);
        let mut out = Vec::new();
        out.extend_from_slice(STANDALONE_MAGIC);
        out.push(profile.tag());
        match self {
            Self::Everyday80 { commitment, gkr, basefold } => {
                out.extend_from_slice(&commitment.root);
                let gb = gkr.to_bytes();
                out.extend_from_slice(&(gb.len() as u32).to_le_bytes());
                out.extend_from_slice(&gb);
                out.extend_from_slice(&basefold.to_bytes(&params));
            }
            Self::Standard128 { commitment, gkr, basefold } => {
                out.extend_from_slice(&commitment.root);
                let gb = gkr.to_bytes();
                out.extend_from_slice(&(gb.len() as u32).to_le_bytes());
                out.extend_from_slice(&gb);
                out.extend_from_slice(&basefold.to_bytes(&params));
            }
        }
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < 5 || &bytes[0..4] != STANDALONE_MAGIC {
            return None;
        }
        let profile = CircleP256Profile::from_tag(bytes[4])?;
        let params = CircleBaseFoldParams::for_profile(profile, 12);
        let tmpl = program_shape_template(&params, false);

        let mut rest = &bytes[5..];
        if rest.len() < params.digest_bytes + 4 {
            return None;
        }
        let root = rest[..params.digest_bytes].to_vec();
        rest = &rest[params.digest_bytes..];
        let gkr_len = u32::from_le_bytes(rest[..4].try_into().ok()?) as usize;
        rest = &rest[4..];
        if rest.len() < gkr_len {
            return None;
        }
        let mut gkr_slice = &rest[..gkr_len];
        let bf_slice = &rest[gkr_len..];
        let commitment = CircleCommitment { root };

        match profile {
            CircleP256Profile::Everyday80 => {
                let gkr = QuadGkrProof::<Fp256>::read_bytes(&mut gkr_slice, &tmpl)?;
                if !gkr_slice.is_empty() {
                    return None;
                }
                let basefold = CircleBaseFoldProof::<Fp256>::from_bytes(bf_slice, &params)?;
                Some(Self::Everyday80 { commitment, gkr, basefold })
            }
            CircleP256Profile::Standard128 => {
                let gkr = QuadGkrProof::<Fp256Ext2>::read_bytes(&mut gkr_slice, &tmpl)?;
                if !gkr_slice.is_empty() {
                    return None;
                }
                let basefold = CircleBaseFoldProof::<Fp256Ext2>::from_bytes(bf_slice, &params)?;
                Some(Self::Standard128 { commitment, gkr, basefold })
            }
        }
    }

    pub fn byte_len(&self) -> usize {
        self.to_bytes().len()
    }
}

fn prove_standalone_inner<S: CircleScalar>(
    params: &CircleBaseFoldParams,
    qx: &[u8; 32],
    qy: &[u8; 32],
    e: &[u8; 32],
    r: &[u8; 32],
    s: &[u8; 32],
    rng: &mut XofRng,
) -> Result<(CircleCommitment, QuadGkrProof<S>, CircleBaseFoldProof<S>), CircleEcdsaError> {
    let slots = WitnessSlots::new(params, false);
    let mut input = populate_ecdsa_witness(&slots, qx, qy, e, r, s, None, rng)
        .ok_or(CircleEcdsaError::InvalidWitness("invalid P-256 ECDSA signature"))?;
    let tmpl = program_shape_template(params, false);
    let masks = QuadGkrMasks::<S>::sample_and_write(&tmpl, slots.gkr_mask_base, &mut input, rng)?;
    let (com, state) = basefold::commit::<S>(params, input.clone(), rng)?;

    let mut t = Transcript::with_domain(b"dsig-circle-p256/ecdsa/v1", params.profile.name().as_bytes());
    t.absorb(b"stmt/qx", qx);
    t.absorb(b"stmt/qy", qy);
    t.absorb(b"stmt/e", e);
    t.absorb(b"root", &com.root);
    let z1 = Fp256::sample_transcript(&mut t);
    let z2 = Fp256::sample_transcript(&mut t);

    let prog = assemble_ecdsa_program(&slots, EcdsaPublic::Standalone { qx, qy, e }, z1, z2);
    let vals = prog.eval_all(input);
    let (gkr_proof, lin) = quad_gkr::prove(&prog, &vals, &masks, &mut t)?;
    let bf_proof = basefold::open(&state, &lin.weights, lin.claim, &mut t)?;
    Ok((com, gkr_proof, bf_proof))
}

fn verify_standalone_inner<S: CircleScalar>(
    params: &CircleBaseFoldParams,
    qx: &[u8; 32],
    qy: &[u8; 32],
    e: &[u8; 32],
    com: &CircleCommitment,
    gkr_proof: &QuadGkrProof<S>,
    bf_proof: &CircleBaseFoldProof<S>,
) -> Result<(), CircleEcdsaError> {
    let qx_f = Fp256::from_be_bytes_canonical(qx)
        .ok_or(CircleEcdsaError::InvalidPublicInput("qx >= p_256"))?;
    let qy_f = Fp256::from_be_bytes_canonical(qy)
        .ok_or(CircleEcdsaError::InvalidPublicInput("qy >= p_256"))?;
    if !ProjPt::is_on_curve_affine(qx_f, qy_f) {
        return Err(CircleEcdsaError::InvalidPublicInput("Q not on P-256"));
    }
    let slots = WitnessSlots::new(params, false);
    let mut t = Transcript::with_domain(b"dsig-circle-p256/ecdsa/v1", params.profile.name().as_bytes());
    t.absorb(b"stmt/qx", qx);
    t.absorb(b"stmt/qy", qy);
    t.absorb(b"stmt/e", e);
    t.absorb(b"root", &com.root);
    let z1 = Fp256::sample_transcript(&mut t);
    let z2 = Fp256::sample_transcript(&mut t);

    let prog = assemble_ecdsa_program(&slots, EcdsaPublic::Standalone { qx, qy, e }, z1, z2);
    let lin = quad_gkr::verify(&prog, slots.gkr_mask_base, gkr_proof, &mut t)?;
    basefold::verify(params, com, &lin.weights, lin.claim, bf_proof, &mut t)?;
    Ok(())
}

/// Prove a NIST P-256 ECDSA signature using the default `Everyday80` profile.
pub fn prove_ecdsa(
    qx: &[u8; 32],
    qy: &[u8; 32],
    e: &[u8; 32],
    r: &[u8; 32],
    s: &[u8; 32],
    rng: &mut XofRng,
) -> Result<CircleEcdsaProof, CircleEcdsaError> {
    prove_ecdsa_with_profile(qx, qy, e, r, s, CircleP256Profile::Everyday80, rng)
}

/// Prove a NIST P-256 ECDSA signature at the requested security profile (`Everyday80` or `Standard128`).
pub fn prove_ecdsa_with_profile(
    qx: &[u8; 32],
    qy: &[u8; 32],
    e: &[u8; 32],
    r: &[u8; 32],
    s: &[u8; 32],
    profile: CircleP256Profile,
    rng: &mut XofRng,
) -> Result<CircleEcdsaProof, CircleEcdsaError> {
    let params = CircleBaseFoldParams::for_profile(profile, 12);
    match profile {
        CircleP256Profile::Everyday80 => {
            let (commitment, gkr, basefold) = prove_standalone_inner::<Fp256>(&params, qx, qy, e, r, s, rng)?;
            Ok(CircleEcdsaProof::Everyday80 { commitment, gkr, basefold })
        }
        CircleP256Profile::Standard128 => {
            let (commitment, gkr, basefold) = prove_standalone_inner::<Fp256Ext2>(&params, qx, qy, e, r, s, rng)?;
            Ok(CircleEcdsaProof::Standard128 { commitment, gkr, basefold })
        }
    }
}

/// Verify a standalone NIST P-256 ECDSA proof, enforcing the expected `profile` (never allows
/// an untrusted proof to downgrade from `Standard128` to `Everyday80`).
pub fn verify_ecdsa_with_profile(
    qx: &[u8; 32],
    qy: &[u8; 32],
    e: &[u8; 32],
    profile: CircleP256Profile,
    proof: &CircleEcdsaProof,
) -> Result<(), CircleEcdsaError> {
    if proof.profile() != profile {
        return Err(CircleEcdsaError::ProfileMismatch);
    }
    let params = CircleBaseFoldParams::for_profile(profile, 12);
    match proof {
        CircleEcdsaProof::Everyday80 { commitment, gkr, basefold } => {
            verify_standalone_inner(&params, qx, qy, e, commitment, gkr, basefold)
        }
        CircleEcdsaProof::Standard128 { commitment, gkr, basefold } => {
            verify_standalone_inner(&params, qx, qy, e, commitment, gkr, basefold)
        }
    }
}

pub fn verify_ecdsa(
    qx: &[u8; 32],
    qy: &[u8; 32],
    e: &[u8; 32],
    proof: &CircleEcdsaProof,
) -> Result<(), CircleEcdsaError> {
    verify_ecdsa_with_profile(qx, qy, e, CircleP256Profile::Everyday80, proof)
}

// ------------------------------------------------------------------------------------------------
// Passkey-Linked Circle-P256 ECDSA + 3-Rep GF(2^128) MacLink (`CircleEcdsaLinked`)
// ------------------------------------------------------------------------------------------------

/// Pinned `log_deg` for linked proofs (`12` for `Everyday80`, `13` for `Standard128`).
pub const fn linked_log_deg(profile: CircleP256Profile) -> usize {
    match profile {
        CircleP256Profile::Everyday80 => 12,
        CircleP256Profile::Standard128 => 13,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CircleLinkedProof {
    Everyday80 {
        commitment: CircleCommitment,
        gkr: QuadGkrProof<Fp256>,
        mac_link: MacLinkProof<Fp256>,
        basefold: CircleBaseFoldProof<Fp256>,
    },
    Standard128 {
        commitment: CircleCommitment,
        gkr: QuadGkrProof<Fp256Ext2>,
        mac_link: MacLinkProof<Fp256Ext2>,
        basefold: CircleBaseFoldProof<Fp256Ext2>,
    },
}

impl CircleLinkedProof {
    pub fn profile(&self) -> CircleP256Profile {
        match self {
            Self::Everyday80 { .. } => CircleP256Profile::Everyday80,
            Self::Standard128 { .. } => CircleP256Profile::Standard128,
        }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let profile = self.profile();
        let params = CircleBaseFoldParams::for_profile(profile, linked_log_deg(profile));
        let mut out = Vec::new();
        out.extend_from_slice(LINKED_MAGIC);
        out.push(profile.tag());
        match self {
            Self::Everyday80 { commitment, gkr, mac_link, basefold } => {
                out.extend_from_slice(&commitment.root);
                let gb = gkr.to_bytes();
                let mb = mac_link.to_bytes();
                out.extend_from_slice(&(gb.len() as u32).to_le_bytes());
                out.extend_from_slice(&gb);
                out.extend_from_slice(&(mb.len() as u32).to_le_bytes());
                out.extend_from_slice(&mb);
                out.extend_from_slice(&basefold.to_bytes(&params));
            }
            Self::Standard128 { commitment, gkr, mac_link, basefold } => {
                out.extend_from_slice(&commitment.root);
                let gb = gkr.to_bytes();
                let mb = mac_link.to_bytes();
                out.extend_from_slice(&(gb.len() as u32).to_le_bytes());
                out.extend_from_slice(&gb);
                out.extend_from_slice(&(mb.len() as u32).to_le_bytes());
                out.extend_from_slice(&mb);
                out.extend_from_slice(&basefold.to_bytes(&params));
            }
        }
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < 5 || &bytes[0..4] != LINKED_MAGIC {
            return None;
        }
        let profile = CircleP256Profile::from_tag(bytes[4])?;
        let params = CircleBaseFoldParams::for_profile(profile, linked_log_deg(profile));
        let tmpl = program_shape_template(&params, true);

        let mut rest = &bytes[5..];
        if rest.len() < params.digest_bytes + 4 {
            return None;
        }
        let root = rest[..params.digest_bytes].to_vec();
        rest = &rest[params.digest_bytes..];

        let gkr_len = u32::from_le_bytes(rest[..4].try_into().ok()?) as usize;
        rest = &rest[4..];
        if rest.len() < gkr_len + 4 {
            return None;
        }
        let mut gkr_sl = &rest[..gkr_len];
        rest = &rest[gkr_len..];

        let ml_len = u32::from_le_bytes(rest[..4].try_into().ok()?) as usize;
        rest = &rest[4..];
        if rest.len() < ml_len {
            return None;
        }
        let mut ml_sl = &rest[..ml_len];
        let bf_sl = &rest[ml_len..];
        let commitment = CircleCommitment { root };

        match profile {
            CircleP256Profile::Everyday80 => {
                let gkr = QuadGkrProof::<Fp256>::read_bytes(&mut gkr_sl, &tmpl)?;
                let mac_link = MacLinkProof::<Fp256>::read_bytes(&mut ml_sl)?;
                if !gkr_sl.is_empty() || !ml_sl.is_empty() {
                    return None;
                }
                let basefold = CircleBaseFoldProof::<Fp256>::from_bytes(bf_sl, &params)?;
                Some(Self::Everyday80 { commitment, gkr, mac_link, basefold })
            }
            CircleP256Profile::Standard128 => {
                let gkr = QuadGkrProof::<Fp256Ext2>::read_bytes(&mut gkr_sl, &tmpl)?;
                let mac_link = MacLinkProof::<Fp256Ext2>::read_bytes(&mut ml_sl)?;
                if !gkr_sl.is_empty() || !ml_sl.is_empty() {
                    return None;
                }
                let basefold = CircleBaseFoldProof::<Fp256Ext2>::from_bytes(bf_sl, &params)?;
                Some(Self::Standard128 { commitment, gkr, mac_link, basefold })
            }
        }
    }

    pub fn byte_len(&self) -> usize {
        self.to_bytes().len()
    }
}

/// Phase-1 committed state of a linked Circle-P256 proof (holds ONE single Circle-BaseFold tree
/// committing `(qx, qy, e, r, s, b_bits, checkpoints, masks)` BEFORE `external` is known!).
pub enum CircleLinkedCommitted {
    Everyday80(Box<LinkedCommittedInner<Fp256>>),
    Standard128(Box<LinkedCommittedInner<Fp256Ext2>>),
}

pub struct LinkedCommittedInner<S: CircleScalar> {
    params: CircleBaseFoldParams,
    slots: WitnessSlots,
    ml_slots: MacLinkWitnessSlots,
    input: Vec<Fp256>,
    shared: [bool; SHARED_BITS],
    mac_masks: [u128; REPS],
    gkr_masks: QuadGkrMasks<S>,
    ml_masks: MacLinkMasks<S>,
    com: CircleCommitment,
    state: CircleProverState<S>,
}

/// Phase-2 state after absorbing `external` and squeezing the joint 40-byte MAC challenge `link_challenge`.
pub enum CircleLinkedPhase2 {
    Everyday80(Box<LinkedPhase2Inner<Fp256>>),
    Standard128(Box<LinkedPhase2Inner<Fp256Ext2>>),
}

pub struct LinkedPhase2Inner<S: CircleScalar> {
    committed: LinkedCommittedInner<S>,
    link_challenge: [u8; 40],
    challenges_a: [[u128; BLOCKS]; REPS],
    macs: [u128; REPS],
    transcript: Transcript,
}

fn squeeze_link_challenge(t: &mut Transcript) -> [u8; 40] {
    let mut out = [0u8; 40];
    for chunk in out.chunks_exact_mut(8) {
        chunk.copy_from_slice(&t.next_u64().to_le_bytes());
    }
    out
}

fn commit_linked_inner<S: CircleScalar>(
    params: CircleBaseFoldParams,
    qx: &[u8; 32],
    qy: &[u8; 32],
    e: &[u8; 32],
    r: &[u8; 32],
    s: &[u8; 32],
    mac_masks: &[u128; REPS],
    rng: &mut XofRng,
) -> Result<LinkedCommittedInner<S>, CircleEcdsaError> {
    let slots = WitnessSlots::new(&params, true);
    let mut input = populate_ecdsa_witness(&slots, qx, qy, e, r, s, Some(mac_masks), rng)
        .ok_or(CircleEcdsaError::InvalidWitness("invalid P-256 ECDSA signature"))?;
    let tmpl = program_shape_template(&params, true);
    let gkr_masks = QuadGkrMasks::<S>::sample_and_write(&tmpl, slots.gkr_mask_base, &mut input, rng)?;
    let ml_mask_base = slots.gkr_mask_base + gkr_masks.layout.total_base_slots;
    let ml_masks = MacLinkMasks::<S>::sample_and_write(ml_mask_base, &mut input, rng)?;
    let ml_slots = MacLinkWitnessSlots {
        x_bits_start: slots.qx_bits,
        b_bits_start: slots.b_bits.unwrap(),
        one_wire: slots.one_wire,
        mask_base_slot: ml_mask_base,
        input_len: 1usize << params.log_deg,
    };
    let (com, state) = basefold::commit::<S>(&params, input.clone(), rng)?;
    let shared = mac_link::shared_bits(qx, qy, e);
    Ok(LinkedCommittedInner {
        params,
        slots,
        ml_slots,
        input,
        shared,
        mac_masks: *mac_masks,
        gkr_masks,
        ml_masks,
        com,
        state,
    })
}

fn draw_phase2_inner<S: CircleScalar>(
    committed: LinkedCommittedInner<S>,
    external: &[u8],
) -> LinkedPhase2Inner<S> {
    let mut t = Transcript::with_domain(b"dsig-circle-p256/ecdsa-linked/v1", committed.params.profile.name().as_bytes());
    t.absorb(b"root", &committed.com.root);
    t.absorb(b"external", external);
    let link_challenge = squeeze_link_challenge(&mut t);
    let challenges_a = mac_link::mac_challenges(&link_challenge);
    let macs = mac_link::compute_macs(&challenges_a, &committed.shared, &committed.mac_masks);
    for m in &macs {
        t.absorb(b"mac", &m.to_le_bytes());
    }
    LinkedPhase2Inner { committed, link_challenge, challenges_a, macs, transcript: t }
}

fn finish_linked_inner<S: CircleScalar>(
    mut p2: LinkedPhase2Inner<S>,
) -> Result<(CircleCommitment, QuadGkrProof<S>, MacLinkProof<S>, CircleBaseFoldProof<S>), CircleEcdsaError> {
    let z1 = Fp256::sample_transcript(&mut p2.transcript);
    let z2 = Fp256::sample_transcript(&mut p2.transcript);
    let prog = assemble_ecdsa_program(&p2.committed.slots, EcdsaPublic::Linked, z1, z2);
    let vals = prog.eval_all(p2.committed.input.clone());

    let (gkr_proof, lin_gkr) = quad_gkr::prove(&prog, &vals, &p2.committed.gkr_masks, &mut p2.transcript)?;
    let (ml_proof, lin_ml) = mac_link::prove_mac_link(
        p2.committed.ml_slots,
        &p2.committed.input,
        &p2.challenges_a,
        &p2.macs,
        &p2.committed.ml_masks,
        &mut p2.transcript,
    )?;

    // Merge ECDSA + MacLink linear claims on `V_D` with a fresh random scalar `gamma_merge`.
    let gamma = S::sample_transcript(&mut p2.transcript);
    let mut weights = lin_gkr.weights;
    for (dst, &w) in weights.iter_mut().zip(lin_ml.weights.iter()) {
        *dst += gamma * w;
    }
    let claim = lin_gkr.claim + gamma * lin_ml.claim;
    let bf_proof = basefold::open(&p2.committed.state, &weights, claim, &mut p2.transcript)?;
    Ok((p2.committed.com, gkr_proof, ml_proof, bf_proof))
}

fn verify_linked_inner<S: CircleScalar>(
    params: &CircleBaseFoldParams,
    external: &[u8],
    macs: &[u128; REPS],
    com: &CircleCommitment,
    gkr_proof: &QuadGkrProof<S>,
    ml_proof: &MacLinkProof<S>,
    bf_proof: &CircleBaseFoldProof<S>,
) -> Result<[u8; 40], CircleEcdsaError> {
    if com.root.len() != params.digest_bytes {
        return Err(CircleEcdsaError::BaseFold(BaseFoldError::Shape));
    }
    let slots = WitnessSlots::new(params, true);
    let tmpl = program_shape_template(params, true);
    let gkr_layout = MaskLayout::compute::<S>(&tmpl, slots.gkr_mask_base);
    let ml_mask_base = slots.gkr_mask_base + gkr_layout.total_base_slots;
    let ml_slots = MacLinkWitnessSlots {
        x_bits_start: slots.qx_bits,
        b_bits_start: slots.b_bits.unwrap(),
        one_wire: slots.one_wire,
        mask_base_slot: ml_mask_base,
        input_len: 1usize << params.log_deg,
    };
    let _ml_layout = MacLinkMaskLayout::compute::<S>(ml_mask_base);

    let mut t = Transcript::with_domain(b"dsig-circle-p256/ecdsa-linked/v1", params.profile.name().as_bytes());
    t.absorb(b"root", &com.root);
    t.absorb(b"external", external);
    let link_challenge = squeeze_link_challenge(&mut t);
    let challenges_a = mac_link::mac_challenges(&link_challenge);
    for m in macs {
        t.absorb(b"mac", &m.to_le_bytes());
    }

    let z1 = Fp256::sample_transcript(&mut t);
    let z2 = Fp256::sample_transcript(&mut t);
    let prog = assemble_ecdsa_program(&slots, EcdsaPublic::Linked, z1, z2);
    let lin_gkr = quad_gkr::verify(&prog, slots.gkr_mask_base, gkr_proof, &mut t)?;
    let lin_ml = mac_link::verify_mac_link(ml_slots, &challenges_a, macs, ml_proof, &mut t)?;

    let gamma = S::sample_transcript(&mut t);
    let mut weights = lin_gkr.weights;
    for (dst, &w) in weights.iter_mut().zip(lin_ml.weights.iter()) {
        *dst += gamma * w;
    }
    let claim = lin_gkr.claim + gamma * lin_ml.claim;
    basefold::verify(params, com, &weights, claim, bf_proof, &mut t)?;
    Ok(link_challenge)
}

/// Passkey-linked Circle-P256 prover/verifier entry point (`Everyday80` default + `Standard128`).
pub struct CircleEcdsaLinked;

impl CircleEcdsaLinked {
    /// Phase 1: commit hidden `(qx, qy, e, r, s, mac_masks)` at `profile` before `external` is known.
    pub fn commit_linked(
        qx: &[u8; 32],
        qy: &[u8; 32],
        e: &[u8; 32],
        r: &[u8; 32],
        s: &[u8; 32],
        mac_masks: &[u128; REPS],
        profile: CircleP256Profile,
        rng: &mut XofRng,
    ) -> Result<CircleLinkedCommitted, CircleEcdsaError> {
        let params = CircleBaseFoldParams::for_profile(profile, linked_log_deg(profile));
        match profile {
            CircleP256Profile::Everyday80 => Ok(CircleLinkedCommitted::Everyday80(Box::new(
                commit_linked_inner::<Fp256>(params, qx, qy, e, r, s, mac_masks, rng)?,
            ))),
            CircleP256Profile::Standard128 => Ok(CircleLinkedCommitted::Standard128(Box::new(
                commit_linked_inner::<Fp256Ext2>(params, qx, qy, e, r, s, mac_masks, rng)?,
            ))),
        }
    }

    /// One-shot prove helper (default `Everyday80`).
    pub fn prove_linked(
        qx: &[u8; 32],
        qy: &[u8; 32],
        e: &[u8; 32],
        r: &[u8; 32],
        s: &[u8; 32],
        mac_masks: &[u128; REPS],
        external: &[u8],
        profile: CircleP256Profile,
        rng: &mut XofRng,
    ) -> Result<(CircleLinkedProof, [u128; REPS], [u8; 40]), CircleEcdsaError> {
        let p1 = Self::commit_linked(qx, qy, e, r, s, mac_masks, profile, rng)?;
        let p2 = p1.draw_phase2(external);
        let macs = *p2.macs();
        let ch = p2.link_challenge();
        let proof = p2.finish_linked()?;
        Ok((proof, macs, ch))
    }

    /// Verify a linked proof at expected `profile`, returning the 40-byte joint `link_challenge`
    /// that binds the binary passkey half's 3-rep `GF(2^128)` MACs.
    pub fn verify_linked(
        external: &[u8],
        macs: &[u128; REPS],
        profile: CircleP256Profile,
        proof: &CircleLinkedProof,
    ) -> Result<[u8; 40], CircleEcdsaError> {
        if proof.profile() != profile {
            return Err(CircleEcdsaError::ProfileMismatch);
        }
        let params = CircleBaseFoldParams::for_profile(profile, linked_log_deg(profile));
        match proof {
            CircleLinkedProof::Everyday80 { commitment, gkr, mac_link, basefold } => {
                verify_linked_inner(&params, external, macs, commitment, gkr, mac_link, basefold)
            }
            CircleLinkedProof::Standard128 { commitment, gkr, mac_link, basefold } => {
                verify_linked_inner(&params, external, macs, commitment, gkr, mac_link, basefold)
            }
        }
    }
}

impl CircleLinkedCommitted {
    /// Phase 1 -> Phase 2: absorb `external` commitment and squeeze the 40-byte joint challenge
    /// + compute the 3 revealed `GF(2^128)` MACs.
    pub fn draw_phase2(self, external: &[u8]) -> CircleLinkedPhase2 {
        match self {
            Self::Everyday80(inner) => CircleLinkedPhase2::Everyday80(Box::new(draw_phase2_inner(*inner, external))),
            Self::Standard128(inner) => CircleLinkedPhase2::Standard128(Box::new(draw_phase2_inner(*inner, external))),
        }
    }
}

impl CircleLinkedPhase2 {
    pub fn macs(&self) -> &[u128; REPS] {
        match self {
            Self::Everyday80(p2) => &p2.macs,
            Self::Standard128(p2) => &p2.macs,
        }
    }

    pub fn link_challenge(&self) -> [u8; 40] {
        match self {
            Self::Everyday80(p2) => p2.link_challenge,
            Self::Standard128(p2) => p2.link_challenge,
        }
    }

    pub fn finish_linked(self) -> Result<CircleLinkedProof, CircleEcdsaError> {
        match self {
            Self::Everyday80(p2) => {
                let (commitment, gkr, mac_link, basefold) = finish_linked_inner(*p2)?;
                Ok(CircleLinkedProof::Everyday80 { commitment, gkr, mac_link, basefold })
            }
            Self::Standard128(p2) => {
                let (commitment, gkr, mac_link, basefold) = finish_linked_inner(*p2)?;
                Ok(CircleLinkedProof::Standard128 { commitment, gkr, mac_link, basefold })
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex32(h: &str) -> [u8; 32] {
        assert_eq!(h.len(), 64);
        let mut out = [0u8; 32];
        for i in 0..32 {
            out[i] = u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap();
        }
        out
    }

    fn rfc6979_vector() -> ([u8; 32], [u8; 32], [u8; 32], [u8; 32], [u8; 32]) {
        (
            hex32("60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6"),
            hex32("7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299"),
            hex32("af2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf"),
            hex32("efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716"),
            hex32("f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8"),
        )
    }

    #[test]
    fn rfc6979_ecdsa_program_eval_vanishes_and_rejects_mutations() {
        let (qx, qy, e, r, s) = rfc6979_vector();
        let params = CircleBaseFoldParams::for_profile(CircleP256Profile::Everyday80, 12);
        let slots = WitnessSlots::new(&params, false);
        let mut rng = XofRng::from_seed([0x12; 32]);
        let input = populate_ecdsa_witness(&slots, &qx, &qy, &e, &r, &s, None, &mut rng).expect("valid sig");
        let prog = assemble_ecdsa_program(
            &slots,
            EcdsaPublic::Standalone { qx: &qx, qy: &qy, e: &e },
            Fp256::from_u64(7),
            Fp256::from_u64(11),
        );
        let vals = prog.eval_all(input.clone());
        assert_eq!(vals[0][0], Fp256::ZERO, "Z1 must vanish");
        assert_eq!(vals[0][1], Fp256::ZERO, "Z2 must vanish");

        // Negative: flipping 1 bit of `r_bits` must make output nonzero!
        let mut bad_r = input.clone();
        bad_r[slots.r_bits] = Fp256::ONE - bad_r[slots.r_bits];
        let v_bad = prog.eval_all(bad_r);
        assert!(v_bad[0][0] != Fp256::ZERO || v_bad[0][1] != Fp256::ZERO);

        // Negative: corrupting an intermediate checkpoint must fail!
        let mut bad_ck = input.clone();
        bad_ck[slots.ckpt(64)[0]] += Fp256::ONE;
        let v_ck = prog.eval_all(bad_ck);
        assert!(v_ck[0][0] != Fp256::ZERO || v_ck[0][1] != Fp256::ZERO);

        // Negative: non-boolean bit must fail!
        let mut non_bool = input;
        non_bool[slots.s_bits + 3] = Fp256::TWO;
        let v_nb = prog.eval_all(non_bool);
        assert!(v_nb[0][0] != Fp256::ZERO || v_nb[0][1] != Fp256::ZERO);
    }

    #[test]
    fn standalone_ecdsa_everyday80_and_standard128_roundtrip_and_rejects_wrong_digest() {
        let (qx, qy, e, r, s) = rfc6979_vector();
        let mut rng = XofRng::from_seed([0x33; 32]);

        for profile in [CircleP256Profile::Everyday80, CircleP256Profile::Standard128] {
            let proof = prove_ecdsa_with_profile(&qx, &qy, &e, &r, &s, profile, &mut rng).unwrap();
            let bytes = proof.to_bytes();
            let decoded = CircleEcdsaProof::from_bytes(&bytes).expect("wire decode");
            assert_eq!(decoded, proof);
            verify_ecdsa_with_profile(&qx, &qy, &e, profile, &decoded).unwrap();

            // Negative: wrong message digest rejected.
            let mut wrong_e = e;
            wrong_e[0] ^= 1;
            assert!(verify_ecdsa_with_profile(&qx, &qy, &wrong_e, profile, &decoded).is_err());

            // Negative: profile downgrade rejected.
            let other = match profile {
                CircleP256Profile::Everyday80 => CircleP256Profile::Standard128,
                CircleP256Profile::Standard128 => CircleP256Profile::Everyday80,
            };
            assert_eq!(
                verify_ecdsa_with_profile(&qx, &qy, &e, other, &decoded),
                Err(CircleEcdsaError::ProfileMismatch)
            );
        }
    }

    #[test]
    fn linked_ecdsa_everyday80_and_standard128_roundtrip_and_rejects_forged_mac() {
        let (qx, qy, e, r, s) = rfc6979_vector();
        let mut rng = XofRng::from_seed([0x44; 32]);
        let masks = [0x0123_4567_89ab_cdef_fedc_ba98_7654_3210u128, 0xaaaa_bbbb_cccc_dddd_1111_2222_3333_4444, 0x5555_6666_7777_8888_9999_0000_eeee_ffff];
        let external = b"mock-binary-spine-commitment-digest";

        for profile in [CircleP256Profile::Everyday80, CircleP256Profile::Standard128] {
            let (proof, macs, ch) = CircleEcdsaLinked::prove_linked(&qx, &qy, &e, &r, &s, &masks, external, profile, &mut rng).unwrap();
            let bytes = proof.to_bytes();
            let decoded = CircleLinkedProof::from_bytes(&bytes).expect("linked wire decode");
            assert_eq!(decoded, proof);
            let ch_v = CircleEcdsaLinked::verify_linked(external, &macs, profile, &decoded).unwrap();
            assert_eq!(ch_v, ch);

            // Negative: flipped MAC bit rejected.
            let mut bad_macs = macs;
            bad_macs[2] ^= 1 << 17;
            assert!(CircleEcdsaLinked::verify_linked(external, &bad_macs, profile, &decoded).is_err());

            // Negative: different external commitment rejected.
            assert!(CircleEcdsaLinked::verify_linked(b"other-external", &macs, profile, &decoded).is_err());
        }
    }
}
