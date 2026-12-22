//! The Ed25519 batch of a slot as two proofs over `GF(2^255 - 19)`, the construction of
//! `Dsig.Sidecar.Ed25519Slot.slot_batch_sound` and `ed25519_slot_verifyStrict`.
//!
//! With `T_i = [s_i] B + [k_i] (-A_i) - R_i`, the batch checks `Σ z_i T_i = O` for coefficients
//! `z_i` hashed from the public data before either commitment:
//!
//! * the **signature proof** chains a running point from `O` to `P = Σ_i [z_i] R_i`, which the
//!   prover sends, in copies of `Dsig.Sidecar.Ed25519Sig.circuit lam` (two signatures, the joint
//!   ladder over pairs of bits) ([`CopyLayout`]);
//! * the **key proof** (`Dsig.Sidecar.Ed25519Key.circuit`, two distinct keys a copy) chains `P` to
//!   `Q = P + Σ_j [r_j] A_j`, with `r_j ≡ Σ_{i signed by j} z_i k_i (mod ℓ)` checked in the copy
//!   against the eight limb sums `C_{j,ab}` it holds;
//! * the receiver checks every `s_i < ℓ`, computes `σ = Σ z_i s_i mod ℓ` and checks `Q = [σ] B`;
//! * after both commitments a tie draws `ρ_{8 j + 4 a + b}` and both proofs open one value
//!   `v`: the key proof `Σ ρ C_{j,ab}`, the signature proof `Σ_i Σ_ab ρ_{8 key(i) + 4 a + b}
//!   zLimb(z_i, a) Σ_t 2^t kbit_{i, 64 b + t}`, so the committed `C` are the sums of `z_i k_i` limb
//!   products (Lean `tie_side`).
//!
//! The key proof can instead read the **epoch key table** (`Dsig.Sidecar.Ed25519KeyTab`, a
//! prototype whose soundness is not yet proved; [`Batch::new_tab`]): a table proof, once an epoch
//! a key ([`TableProver`]), decodes `A_enc` (public bits) and stores `A_m = [2^{lam m}] A`; the
//! slot's key copy ([`KeyTabLayout`], one key a copy) pins its rows to those values (a linear
//! claim drawn after both commitments) and runs one doubling a bit over `lam`-bit scalar parts.
//!
//! Each copy's input vector is computed by the Lean run orders (`Dsig.Sidecar.Ed25519BatchRun`,
//! `circuits/ed25519_{sig128,sig80,key}.qrun`) from slots set here (`R' = [8⁻¹] R`, the chain's
//! points, the key copy's limb sums, quotient and carries) and checked against the loaded circuit
//! before proving.
//!
//! Not yet wired here, though the Lean states them: `R_enc`, `k` and `A_enc` are the circuits'
//! linked range, left unpinned (the parity link to the binary hash proof is
//! `Dsig.Sidecar.Ed25519SlotLink`; this module does not open it yet). Each proof commits only its real
//! copies (`Dsig.Sidecar.Succinct.regions`, `input_claim`).

use dsig_field::Transcript;
use dsig_field::par;
use dsig_field::rng::XofRng;
use sha2::{Digest, Sha512};

use crate::basefold::{self, BatchRate, CircleCommitment, CircleP256Profile, CircleProverState};
use crate::field::{self as fld, PrimeField};
use crate::fields::Fp25519;
use crate::qcir::QCircuit;
use crate::quad_gkr::{self, GkrError, QuadGkrMasks};
use crate::run::RunOrder;
use crate::sidecar::{ChainPin, Sidecar, SidecarError, SidecarProof};
use crate::template::{build_z_powers, make_layer_views};

type F = Fp25519;

/// `ℓ = 2^252 + 27742317777372353535851937790883648493`, little-endian limbs.
const ELL: [u64; 4] = [0x5812_631a_5cf5_d3ed, 0x14de_f9de_a2f7_9cd6, 0, 0x1000_0000_0000_0000];

// ---------------------------------------------------------------------------------------------
// Integers modulo ℓ
// ---------------------------------------------------------------------------------------------

/// `acc += a * b`, little-endian limbs; `acc` must hold the result.
fn mul_acc(acc: &mut [u64], a: &[u64], b: &[u64]) {
    for (i, &x) in a.iter().enumerate() {
        let mut carry = 0u128;
        for (j, &y) in b.iter().enumerate() {
            let cur = acc[i + j] as u128 + (x as u128) * (y as u128) + carry;
            acc[i + j] = cur as u64;
            carry = cur >> 64;
        }
        let mut k = i + b.len();
        while carry != 0 {
            let cur = acc[k] as u128 + carry;
            acc[k] = cur as u64;
            carry = cur >> 64;
            k += 1;
        }
    }
}

fn ge4(a: &[u64; 4], b: &[u64; 4]) -> bool {
    (0..4).rev().find(|&i| a[i] != b[i]).is_none_or(|i| a[i] > b[i])
}

fn sub4(a: &mut [u64; 4], b: &[u64; 4]) {
    let mut borrow = 0u64;
    for (x, &y) in a.iter_mut().zip(b) {
        let (d, b1) = x.overflowing_sub(y);
        let (d, b2) = d.overflowing_sub(borrow);
        *x = d;
        borrow = u64::from(b1 | b2);
    }
}

/// `x = q ℓ + r` with `r < ℓ`, by binary long division.
fn divmod_ell(x: &[u64]) -> (Vec<u64>, [u64; 4]) {
    let mut q = vec![0u64; x.len()];
    let mut r = [0u64; 4];
    for t in (0..64 * x.len()).rev() {
        let mut carry = (x[t / 64] >> (t % 64)) & 1;
        for limb in r.iter_mut() {
            let top = *limb >> 63;
            *limb = (*limb << 1) | carry;
            carry = top;
        }
        if ge4(&r, &ELL) {
            sub4(&mut r, &ELL);
            q[t / 64] |= 1 << (t % 64);
        }
    }
    (q, r)
}

fn limbs32(b: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

fn bytes_of_limbs(l: &[u64]) -> [u8; 32] {
    assert!(l[4.min(l.len())..].iter().all(|&x| x == 0), "a value above 2^256");
    let mut out = [0u8; 32];
    for (i, &x) in l.iter().take(4).enumerate() {
        out[8 * i..8 * i + 8].copy_from_slice(&x.to_le_bytes());
    }
    out
}

/// `8⁻¹ mod ℓ = (3 ℓ + 1) / 8` (`ℓ ≡ 5 mod 8`).
fn inv8() -> [u64; 4] {
    let mut acc = [0u64; 5];
    mul_acc(&mut acc, &ELL, &[3]);
    let mut carry = 1u128;
    for x in acc.iter_mut() {
        let cur = *x as u128 + carry;
        *x = cur as u64;
        carry = cur >> 64;
    }
    core::array::from_fn(|i| (acc[i] >> 3) | (acc[i + 1] << 61))
}

// ---------------------------------------------------------------------------------------------
// The curve
// ---------------------------------------------------------------------------------------------

fn fe_from_limbs(l: &[u64]) -> F {
    F::read_le(&bytes_of_limbs(l)).expect("a value below p")
}

fn fe_bytes(x: F) -> [u8; 32] {
    let mut b = [0u8; 32];
    x.write_le(&mut b);
    b
}

fn pow_le(base: F, e: &[u8; 32]) -> F {
    let mut acc = F::ONE;
    for &byte in e.iter().rev() {
        for t in (0..8).rev() {
            acc = acc.square();
            if (byte >> t) & 1 == 1 {
                acc *= base;
            }
        }
    }
    acc
}

/// An extended point `(X, Y, Z, T)`, `x = X / Z`, `y = Y / Z`, `x y = T / Z`.
#[derive(Clone, Copy, Debug)]
pub struct Pt {
    x: F,
    y: F,
    z: F,
    t: F,
}

/// The curve's constants.
pub struct Curve {
    d2: F,
    d: F,
    sqrt_m1: F,
    pub base: Pt,
}

impl Curve {
    pub fn new() -> Self {
        let d = -(F::from_u64(121_665) * F::from_u64(121_666).inverse());
        let mut e = [0xffu8; 32];
        e[0] = 0xfb;
        e[31] = 0x1f;
        let sqrt_m1 = pow_le(F::from_u64(2), &e);
        let mut c = Self { d2: d.double(), d, sqrt_m1, base: Pt { x: F::ZERO, y: F::ONE, z: F::ONE, t: F::ZERO } };
        let by = F::from_u64(4) * F::from_u64(5).inverse();
        let mut enc = fe_bytes(by);
        enc[31] &= 0x7f;
        c.base = c.decode(&enc).expect("the base point");
        c
    }

    pub fn identity(&self) -> Pt {
        Pt { x: F::ZERO, y: F::ONE, z: F::ONE, t: F::ZERO }
    }

    pub fn from_affine(&self, x: F, y: F) -> Pt {
        Pt { x, y, z: F::ONE, t: x * y }
    }

    /// RFC 8032 5.1.3.
    pub fn decode(&self, enc: &[u8; 32]) -> Option<Pt> {
        let sign = enc[31] >> 7;
        let mut yb = *enc;
        yb[31] &= 0x7f;
        let y = F::read_le(&yb)?;
        let yy = y * y;
        let a = (yy - F::ONE) * (self.d * yy + F::ONE).inverse();
        let mut e = [0xffu8; 32];
        e[0] = 0xfe;
        e[31] = 0x0f;
        let mut r = pow_le(a, &e);
        if r * r != a {
            r *= self.sqrt_m1;
        }
        if r * r != a || (r.is_zero() && sign == 1) {
            return None;
        }
        if fe_bytes(r)[0] & 1 != sign {
            r = -r;
        }
        Some(self.from_affine(r, y))
    }

    /// The unified addition for `a = -1` (Hisil–Wong–Carter–Dawson 2008, `k = 2 d`), complete on
    /// Ed25519.
    pub fn add(&self, p: &Pt, q: &Pt) -> Pt {
        let a = (p.y - p.x) * (q.y - q.x);
        let b = (p.y + p.x) * (q.y + q.x);
        let c = p.t * self.d2 * q.t;
        let dd = (p.z * q.z).double();
        let (e, f, g, h) = (b - a, dd - c, dd + c, b + a);
        Pt { x: e * f, y: g * h, t: e * h, z: f * g }
    }

    /// `[k] p` for a little-endian integer `k`.
    pub fn mul(&self, p: &Pt, k: &[u64]) -> Pt {
        let mut acc = self.identity();
        let bits = k.iter().rposition(|&w| w != 0).map_or(0, |i| 64 * i + 64 - k[i].leading_zeros() as usize);
        for t in (0..bits).rev() {
            acc = self.add(&acc, &acc);
            if (k[t / 64] >> (t % 64)) & 1 == 1 {
                acc = self.add(&acc, p);
            }
        }
        acc
    }

    pub fn affine(&self, p: &Pt) -> (F, F) {
        let zi = p.z.inverse();
        (p.x * zi, p.y * zi)
    }

    pub fn encode(&self, p: &Pt) -> [u8; 32] {
        let (x, y) = self.affine(p);
        let mut b = fe_bytes(y);
        b[31] |= (fe_bytes(x)[0] & 1) << 7;
        b
    }

    fn same(&self, p: &Pt, q: &Pt) -> bool {
        p.x * q.z == q.x * p.z && p.y * q.z == q.y * p.z
    }
}

impl Default for Curve {
    fn default() -> Self {
        Self::new()
    }
}

// ---------------------------------------------------------------------------------------------
// Copies
// ---------------------------------------------------------------------------------------------

/// A signature copy's layout: `g = 2` rows with `lam`-bit ladder scalars, the pair copy
/// (`Dsig.Sidecar.Ed25519Sig`, two bits a segment).
#[derive(Clone, Copy, Debug)]
pub struct CopyLayout {
    pub lam: usize,
    pub g: usize,
}

impl CopyLayout {
    pub fn pair(lam: usize) -> Self {
        Self { lam, g: 2 }
    }
    fn fb(&self) -> usize {
        1 + (512 + self.lam) * self.g + 254 * self.g
    }
    fn xp(&self, r: usize) -> usize {
        self.fb() + 10 * r + 2
    }
    fn cb(&self) -> usize {
        let ab = self.fb() + 10 * self.g + 4 * (self.g / 2);
        ab + 3 * (self.lam / 2) + 4
    }
    pub fn xin(&self) -> usize {
        self.cb()
    }
    pub fn in_size(&self) -> usize {
        self.cb() + 4
    }
    fn enc(&self, r: usize) -> usize {
        1 + 256 * r
    }
    fn kreg(&self, r: usize) -> usize {
        1 + 256 * self.g + 256 * r
    }
    fn zs(&self, r: usize) -> usize {
        1 + 512 * self.g + self.lam * r
    }
    pub fn chain(&self, init: [F; 2]) -> ChainPin<F> {
        let c = self.cb();
        ChainPin { ins: vec![c, c + 1], outs: vec![c + 2, c + 3], init: init.to_vec() }
    }
}

/// The key copy's slots past the pair copy (`Dsig.Sidecar.Ed25519Key`).
fn kb(j: usize) -> usize {
    CopyLayout::pair(254).in_size() + 344 * j
}

fn set_bits(v: &mut [F], at: usize, bytes: &[u8], n: usize) {
    for t in 0..n {
        v[at + t] = if (bytes[t / 8] >> (t % 8)) & 1 == 1 { F::ONE } else { F::ZERO };
    }
}

/// One row of a pair copy: an encoding, its point and `[8⁻¹]` of it, the `k` region's 256 bits,
/// and the ladder scalar.
#[derive(Clone, Debug)]
struct Row {
    enc: [u8; 32],
    pt: Pt,
    pre: (F, F),
    kreg: [u8; 32],
    scalar: [u64; 4],
}

/// Whether every zero check of `c` vanishes on one copy's input (slot 0 the one), evaluated
/// from the loaded layers (Lean `Holds`).
pub fn holds(c: &QCircuit<F>, input: &[F]) -> bool {
    let mut below = input.to_vec();
    for j in (0..c.depth()).rev() {
        let l = &c.layers[j];
        // Most coefficients are one and most values bits.
        let mul = |a: F, b: F| if a == F::ONE { b } else if b == F::ONE { a } else { a * b };
        let term = |t: &crate::qcir::Term<F>| {
            let (l, r) = (below[t.left as usize], below[t.right as usize]);
            if l.is_zero() || r.is_zero() { F::ZERO } else { mul(t.coeff, mul(l, r)) }
        };
        if l.checks.iter().any(|chk| !chk.iter().map(term).fold(F::ZERO, |a, b| a + b).is_zero()) {
            return false;
        }
        let mut here = vec![F::ZERO; c.sizes[j]];
        for (out, t) in &l.entries {
            here[*out as usize] += term(t);
        }
        below = here;
    }
    true
}

/// A pair copy's input vector (slot 0 dropped) by the run order, checked against the circuit.
fn run_copy(order: &RunOrder<F>, circuit: &QCircuit<F>, v: &[F]) -> Result<Vec<F>, SidecarError> {
    let start: Vec<F> = order.start.iter().map(|&s| v[s as usize]).collect();
    let full = order.run(&start).map_err(|_| SidecarError::Witness("run order"))?;
    if !holds(circuit, &full) {
        return Err(SidecarError::Witness("a copy does not satisfy its circuit"));
    }
    Ok(full[1..].to_vec())
}

// ---------------------------------------------------------------------------------------------
// The slot's public data
// ---------------------------------------------------------------------------------------------

/// One signature: its key, `R || S`, and the challenge `k = SHA-512(R || A || M) mod ℓ`.
#[derive(Clone, Debug)]
pub struct Item {
    pub key: [u8; 32],
    pub sig: [u8; 64],
    pub k: [u8; 32],
}

/// The batch's public data: the signatures, the distinct keys in order of first use, each
/// signature's key index, and the coefficients `z_i` (`lam` bits) hashed from all of it.
#[derive(Clone, Debug)]
pub struct Public {
    pub layout: CopyLayout,
    pub lam: usize,
    pub items: Vec<Item>,
    pub keys: Vec<[u8; 32]>,
    pub key_of: Vec<usize>,
    pub z: Vec<u128>,
    pub seed: [u8; 64],
    /// The epoch key table's rows for `keys` ([`KeyTable`]), when the key proof reads it.
    pub table: Option<KeyTable>,
}

impl Public {
    pub fn new(slot: u64, layout: CopyLayout, items: Vec<Item>) -> Self {
        let lam = layout.lam;
        assert!(lam <= 128 && lam % 2 == 0);
        let mut keys: Vec<[u8; 32]> = Vec::new();
        let mut index = std::collections::HashMap::new();
        let key_of = items
            .iter()
            .map(|it| {
                *index.entry(it.key).or_insert_with(|| {
                    keys.push(it.key);
                    keys.len() - 1
                })
            })
            .collect();
        let mut h = Sha512::new();
        h.update(b"dsig-sidecar/ed25519-slot-batch/z");
        h.update(slot.to_le_bytes());
        h.update((lam as u64).to_le_bytes());
        h.update((layout.g as u64).to_le_bytes());
        h.update((items.len() as u64).to_le_bytes());
        for it in &items {
            h.update(it.sig);
            h.update(it.k);
            h.update(it.key);
        }
        let mut seed = [0u8; 64];
        seed.copy_from_slice(&h.finalize());
        let z = (0..items.len())
            .map(|i| {
                let d = Sha512::new().chain_update(seed).chain_update((i as u64).to_le_bytes()).finalize();
                let v = u128::from_le_bytes(d[..16].try_into().unwrap());
                if lam == 128 { v } else { v & ((1u128 << lam) - 1) }
            })
            .collect();
        Self { layout, lam, items, keys, key_of, z, seed, table: None }
    }

    /// The signature proof's public bits: per copy each row's `z`, `lam` bits, least significant
    /// first (a padding row's `z` is zero).
    pub fn z_bits(&self) -> Vec<bool> {
        let g = self.layout.g;
        let copies = self.items.len().div_ceil(g);
        let mut out = Vec::with_capacity(copies * g * self.lam);
        for i in 0..g * copies {
            let z = self.z.get(i).copied().unwrap_or(0);
            out.extend((0..self.lam).map(|t| (z >> t) & 1 == 1));
        }
        out
    }

    /// `σ = Σ z_i s_i mod ℓ`, or `None` when some `s_i ≥ ℓ`.
    pub fn sigma(&self) -> Option<[u64; 4]> {
        let mut acc = [0u64; 8];
        for (it, &z) in self.items.iter().zip(&self.z) {
            let s = limbs32(it.sig[32..].try_into().unwrap());
            if ge4(&s, &ELL) {
                return None;
            }
            mul_acc(&mut acc, &[z as u64, (z >> 64) as u64], &s);
        }
        Some(divmod_ell(&acc).1)
    }
}

/// Everything the prover computes before committing.
pub struct Witness {
    pub sig_copies: Vec<Vec<F>>,
    pub key_copies: Vec<Vec<F>>,
    /// `P = Σ z_i R_i` and `Q = P + Σ r_j A_j`, affine.
    pub p: [F; 2],
    pub q: [F; 2],
    /// `C_{j,ab}` per key row `j` (padding rows zero), index `8 j + 4 a + b`.
    pub c: Vec<F>,
}

/// The key rows' `C_{j,ab}` as integers (three limbs each: below `2^140`) and `Σ_{i: j} z_i k_i`.
fn limb_sums(public: &Public) -> (Vec<[u64; 3]>, Vec<[u64; 8]>) {
    let nk = public.keys.len();
    let mut c = vec![[0u64; 3]; 8 * nk];
    let mut full = vec![[0u64; 8]; nk];
    for (i, it) in public.items.iter().enumerate() {
        let j = public.key_of[i];
        let k = limbs32(&it.k);
        let z = public.z[i];
        let zl = [z as u64, (z >> 64) as u64];
        for a in 0..2 {
            for b in 0..4 {
                let prod = (zl[a] as u128) * (k[b] as u128);
                let e = &mut c[8 * j + 4 * a + b];
                let (lo, o) = ((e[0] as u128) | ((e[1] as u128) << 64)).overflowing_add(prod);
                e[0] = lo as u64;
                e[1] = (lo >> 64) as u64;
                e[2] += o as u64;
            }
        }
        mul_acc(&mut full[j], &zl, &k);
    }
    (c, full)
}

/// `2^e` in the field.
fn pow2(e: u32) -> F {
    let mut l = [0u64; 4];
    l[(e / 64) as usize] = 1 << (e % 64);
    fe_from_limbs(&l)
}

/// The six limb columns' carries `kap_m = (pos_m - Σ q_t ℓ_u - r_m) / 2^64` (`m < 5`) of
/// `Σ_ab 2^{64 (a + b)} C_ab = q ℓ + r`, each offset by `2^off` and checked below `2^(off + 1)`:
/// `off = 80` in `Ed25519Key`'s columns, `78` in `Ed25519KeyTab`'s.
fn carries(cf: &[F], q: &[u64], r: &[u64; 4], off: u32) -> Result<[[u8; 32]; 5], SidecarError> {
    let two64_inv = pow2(64).inverse();
    let ell: Vec<F> = ELL.iter().map(|&x| F::from_u64(x)).collect();
    let qf: Vec<F> = q[..3].iter().map(|&x| F::from_u64(x)).collect();
    let rf: Vec<F> = r.iter().map(|&x| F::from_u64(x)).collect();
    let konst = pow2(64 + off) - pow2(off);
    let nb = off as usize + 1;
    let mut kap = [F::ZERO; 5];
    let mut kap_bytes = [[0u8; 32]; 5];
    for m in 0..5 {
        let mut pos = konst + if m == 0 { pow2(off) } else { kap[m - 1] };
        for a in 0..2 {
            if m >= a && m - a < 4 {
                pos += cf[4 * a + (m - a)];
            }
        }
        let mut neg = if m < 4 { rf[m] } else { F::ZERO };
        for t in 0..3 {
            if m >= t && m - t < 4 {
                neg += qf[t] * ell[m - t];
            }
        }
        kap[m] = (pos - neg) * two64_inv;
        kap_bytes[m] = fe_bytes(kap[m]);
        let b = &kap_bytes[m];
        if b[nb / 8 + 1..].iter().any(|&x| x != 0) || u32::from(b[nb / 8]) >> (nb % 8) != 0 {
            return Err(SidecarError::Witness("a limb carry out of range"));
        }
    }
    Ok(kap_bytes)
}

/// Rows and chained copies: what both proofs' witnesses are made of.
struct Rows<'a> {
    curve: &'a Curve,
    inv8: [u64; 4],
}

impl Rows<'_> {
    /// A padding row: the base point `B = [8] B'`, scalar zero.
    fn base(&self) -> Row {
        let pre = self.curve.mul(&self.curve.base, &self.inv8);
        Row { enc: self.curve.encode(&self.curve.base), pt: self.curve.base, pre: self.curve.affine(&pre), kreg: [0; 32], scalar: [0; 4] }
    }

    fn row(&self, enc: [u8; 32], kreg: [u8; 32], scalar: [u64; 4]) -> Result<Row, SidecarError> {
        let pt = self.curve.decode(&enc).ok_or(SidecarError::Witness("an encoding does not decode"))?;
        let pre = self.curve.mul(&pt, &self.inv8);
        if !self.curve.same(&self.curve.mul(&pre, &[8]), &pt) {
            return Err(SidecarError::Witness("a point outside the prime-order subgroup"));
        }
        Ok(Row { enc, pt, pre: self.curve.affine(&pre), kreg, scalar })
    }

    fn fill(v: &mut [F], lay: &CopyLayout, r: usize, row: &Row) {
        set_bits(v, lay.enc(r), &row.enc, 256);
        set_bits(v, lay.kreg(r), &row.kreg, 256);
        set_bits(v, lay.zs(r), &bytes_of_limbs(&row.scalar), lay.lam);
        v[lay.xp(r)] = row.pre.0;
        v[lay.xp(r) + 1] = row.pre.1;
    }

    /// Copies of `lay.g` rows chained from `start`: copy `c` adds `Σ_r [scalar_r] pt_r`; `extra`
    /// sets the copy's slots past the rows. Returns the copies and the chain's end.
    fn chain(
        &self,
        lay: &CopyLayout,
        rows: &[Row],
        start: Pt,
        extra: &(dyn Fn(&mut [F], usize) + Sync),
        (circ, order): (&QCircuit<F>, &RunOrder<F>),
    ) -> Result<(Vec<Vec<F>>, Pt), SidecarError> {
        let curve = self.curve;
        let groups: Vec<&[Row]> = rows.chunks_exact(lay.g).collect();
        // Each copy's sum on the worker pool, the chain's points by one addition a copy, then the
        // copies.
        let sums = par::map_range(groups.len(), 1, |c| {
            groups[c].iter().fold(curve.identity(), |sum, row| curve.add(&sum, &curve.mul(&row.pt, &row.scalar)))
        });
        let mut ends = Vec::with_capacity(groups.len() + 1);
        ends.push(start);
        for sum in &sums {
            ends.push(curve.add(&ends[ends.len() - 1], sum));
        }
        let xy = par::map_range(ends.len(), 1, |c| curve.affine(&ends[c]));
        let copies = par::map_range(groups.len(), 1, |c| {
            let mut v = vec![F::ZERO; circ.in_size];
            v[0] = F::ONE;
            for (r, row) in groups[c].iter().enumerate() {
                Self::fill(&mut v, lay, r, row);
            }
            let ((xi, yi), (xo, yo)) = (xy[c], xy[c + 1]);
            let x = lay.xin();
            v[x..x + 4].copy_from_slice(&[xi, yi, xo, yo]);
            extra(&mut v, c);
            run_copy(order, circ, &v)
        });
        Ok((copies.into_iter().collect::<Result<_, _>>()?, ends[groups.len()]))
    }
}

/// The signature proof's copies (`public.layout`) and `P = Σ z_i R_i`, or why a signature does
/// not fit the construction (an encoding that does not decode, a point outside the subgroup `ℓ`
/// kills).
pub fn sig_witness(curve: &Curve, public: &Public, sig: (&QCircuit<F>, &RunOrder<F>)) -> Result<(Vec<Vec<F>>, Pt), SidecarError> {
    let rs = Rows { curve, inv8: inv8() };
    let lay = public.layout;
    let rows = par::map_range(public.items.len(), 1, |i| {
        let (it, z) = (&public.items[i], public.z[i]);
        rs.row(it.sig[..32].try_into().unwrap(), it.k, [z as u64, (z >> 64) as u64, 0, 0])
    });
    let mut rows = rows.into_iter().collect::<Result<Vec<_>, _>>()?;
    while rows.len() % lay.g != 0 {
        rows.push(rs.base());
    }
    rs.chain(&lay, &rows, curve.identity(), &|_: &mut [F], _: usize| {}, sig)
}

/// The key proof's copies (`Ed25519Key.circuit`, two distinct keys a copy) chained from `p`, the
/// chain's end `Q`, and the limb sums `C_{j,ab}` (index `8 j + 4 a + b`, padding rows zero): per
/// key `Σ_{i: j} z_i k_i = q ℓ + r`, the ladder scalar `r`, and the limb columns' quotient and
/// carries.
pub fn key_witness(
    curve: &Curve,
    public: &Public,
    p: Pt,
    key: (&QCircuit<F>, &RunOrder<F>),
) -> Result<(Vec<Vec<F>>, Pt, Vec<F>), SidecarError> {
    let rs = Rows { curve, inv8: inv8() };
    let klay = CopyLayout::pair(254);
    let (c_int, full) = limb_sums(public);
    let nk = public.keys.len();
    let rows_k = nk + nk % 2;
    let mut c = vec![F::ZERO; 8 * rows_k];
    let mut extra_slots: Vec<Vec<(usize, F)>> = vec![Vec::new(); rows_k];
    let mut scalars = Vec::with_capacity(rows_k);
    for j in 0..rows_k {
        let (cj, total): ([[u64; 3]; 8], [u64; 8]) = if j < nk {
            (core::array::from_fn(|e| c_int[8 * j + e]), full[j])
        } else {
            ([[0; 3]; 8], [0; 8])
        };
        let (q, r) = divmod_ell(&total);
        assert!(q[3..].iter().all(|&x| x == 0) && q[2] < 1 << 18, "q below 2^146");
        let cf: Vec<F> = cj.iter().map(|l| fe_from_limbs(l)).collect();
        c[8 * j..8 * j + 8].copy_from_slice(&cf);
        let kap_bytes = carries(&cf, &q, &r, 80)?;
        // The `k` region: the 146 bits of `q`, then the 81 bits of carry 0.
        let mut kreg = [0u8; 32];
        let qb = bytes_of_limbs(&q[..3]);
        for t in 0..146 {
            kreg[t / 8] |= ((qb[t / 8] >> (t % 8)) & 1) << (t % 8);
        }
        for t in 0..81 {
            let u = 146 + t;
            kreg[u / 8] |= ((kap_bytes[0][t / 8] >> (t % 8)) & 1) << (u % 8);
        }
        let jj = j % 2;
        let mut ex: Vec<(usize, F)> = (0..8).map(|e| (kb(jj) + e, cf[e])).collect();
        for m in 1..5 {
            for t in 0..81 {
                let bit = (kap_bytes[m][t / 8] >> (t % 8)) & 1 == 1;
                ex.push((kb(jj) + 8 + 81 * (m - 1) + t, if bit { F::ONE } else { F::ZERO }));
            }
        }
        extra_slots[j] = ex;
        scalars.push((kreg, r));
    }
    let krows = par::map_range(rows_k, 1, |j| {
        let (kreg, r) = scalars[j];
        if j < nk { rs.row(public.keys[j], kreg, r) } else { Ok(Row { kreg, ..rs.base() }) }
    });
    let krows = krows.into_iter().collect::<Result<Vec<_>, _>>()?;
    let ks = &extra_slots;
    let (key_copies, q) = rs.chain(
        &klay,
        &krows,
        p,
        &|v: &mut [F], cpy: usize| {
            for (s, x) in ks[2 * cpy].iter().chain(&ks[2 * cpy + 1]) {
                v[*s] = *x;
            }
        },
        key,
    )?;
    Ok((key_copies, q, c))
}

/// Both proofs' witnesses ([`sig_witness`], then [`key_witness`] from its `P`).
pub fn witness(
    curve: &Curve,
    public: &Public,
    sig: (&QCircuit<F>, &RunOrder<F>),
    key: (&QCircuit<F>, &RunOrder<F>),
) -> Result<Witness, SidecarError> {
    let (sig_copies, p) = sig_witness(curve, public, sig)?;
    let (key_copies, q, c) = key_witness(curve, public, p, key)?;
    let (px, py) = curve.affine(&p);
    let (qx, qy) = curve.affine(&q);
    Ok(Witness { sig_copies, key_copies, p: [px, py], q: [qx, qy], c })
}

// ---------------------------------------------------------------------------------------------
// The epoch key table (`Dsig.Sidecar.Ed25519KeyTab`; prototype, its soundness not yet proved)
// ---------------------------------------------------------------------------------------------

/// The per-slot key copy that reads the key table (`Ed25519KeyTab.copy lam (128 / lam)`): one key a
/// copy, rows `A_m = [2^{lam m}] A` (`m < 256 / lam`) whose `x, y` the verifier pins to the table's
/// values, the key's 256-bit scalar `r` as the rows' `lam`-bit parts, one doubling a bit, and the
/// limb check (`C`, 144 bits of `q`, five 79-bit carries offset by `2^78`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeyTabLayout {
    pub lam: usize,
}

impl KeyTabLayout {
    pub fn new(lam: usize) -> Self {
        assert!(lam == 64 || lam == 32, "rows of 64 or 32 bits");
        Self { lam }
    }
    pub fn rows(&self) -> usize {
        256 / self.lam
    }
    fn fb(&self) -> usize {
        1 + 256
    }
    fn xr(&self, r: usize) -> usize {
        self.fb() + 3 * r
    }
    fn cb(&self) -> usize {
        let ab = self.fb() + 3 * self.rows() + 2 * self.rows();
        ab + 3 * self.lam + 4
    }
    fn kb(&self) -> usize {
        self.cb() + 4
    }
    pub fn in_size(&self) -> usize {
        self.kb() + 547
    }
    pub fn chain(&self, init: [F; 2]) -> ChainPin<F> {
        let c = self.cb();
        ChainPin { ins: vec![c, c + 1], outs: vec![c + 2, c + 3], init: init.to_vec() }
    }
    /// The pinned slots of a copy, in the order of [`KeyTable::coords`]' entries.
    fn pins(&self) -> Vec<usize> {
        (0..self.rows()).flat_map(|r| [self.xr(r), self.xr(r) + 1]).collect()
    }
}

/// The epoch key table: per key `A_enc`, `A' = [8⁻¹] A`, and the affine `A_m = [2^{sp m}] A`,
/// `m < 256 / sp` (the table copy `Ed25519KeyTab.table sp 4`).
#[derive(Clone, Debug)]
pub struct KeyTable {
    pub sp: usize,
    pub keys: Vec<[u8; 32]>,
    pub pre: Vec<(F, F)>,
    pub coords: Vec<Vec<(F, F)>>,
}

impl KeyTable {
    /// The rows of `keys`, or why a key does not fit (it does not decode, or lies outside the
    /// subgroup `ℓ` kills).
    pub fn new(curve: &Curve, keys: &[[u8; 32]], sp: usize) -> Result<Self, SidecarError> {
        let rs = Rows { curve, inv8: inv8() };
        let (mut pre, mut coords) = (Vec::with_capacity(keys.len()), Vec::with_capacity(keys.len()));
        for key in keys {
            let row = rs.row(*key, [0; 32], [0; 4])?;
            pre.push(row.pre);
            let mut a = row.pt;
            let mut cs = Vec::with_capacity(256 / sp);
            for m in 0..256 / sp {
                if m > 0 {
                    for _ in 0..sp {
                        a = curve.add(&a, &a);
                    }
                }
                cs.push(curve.affine(&a));
            }
            coords.push(cs);
        }
        Ok(Self { sp, keys: keys.to_vec(), pre, coords })
    }

    /// The table's rows for `keys` (each a key of this table).
    pub fn select(&self, keys: &[[u8; 32]]) -> Self {
        let at = |k: &[u8; 32]| self.keys.iter().position(|x| x == k).expect("a key of the table");
        Self {
            sp: self.sp,
            keys: keys.to_vec(),
            pre: keys.iter().map(|k| self.pre[at(k)]).collect(),
            coords: keys.iter().map(|k| self.coords[at(k)].clone()).collect(),
        }
    }
}

/// The table copy's slots (`Ed25519KeyTab.table sp 4`): `A_enc` bits `1 ..`, `x_A` at 511, `y_A` at
/// 512, `A'` at 513, 514, the accumulators from 521, then the affine `A_m`.
fn table_out(sp: usize) -> usize {
    521 + 3 * (sp * (256 / sp - 1) / 4)
}

fn table_in_size(sp: usize) -> usize {
    table_out(sp) + 2 * (256 / sp - 1)
}

/// The table proof's pinned slots of a copy, in the order of [`KeyTable::coords`]' entries.
fn table_pins(sp: usize) -> Vec<usize> {
    let mut out = vec![511, 512];
    out.extend((1..256 / sp).flat_map(|m| [table_out(sp) + 2 * (m - 1), table_out(sp) + 2 * (m - 1) + 1]));
    out
}

/// The table proof's copies, one a key, each checked against its circuit.
pub fn table_witness(table: &KeyTable, (circ, order): (&QCircuit<F>, &RunOrder<F>)) -> Result<Vec<Vec<F>>, SidecarError> {
    let sp = table.sp;
    if circ.in_size != table_in_size(sp) {
        return Err(SidecarError::Layout);
    }
    let pins = table_pins(sp);
    let mut copies = Vec::with_capacity(table.keys.len());
    for (j, key) in table.keys.iter().enumerate() {
        let mut v = vec![F::ZERO; circ.in_size];
        v[0] = F::ONE;
        set_bits(&mut v, 1, key, 256);
        v[513] = table.pre[j].0;
        v[514] = table.pre[j].1;
        for (m, &(x, y)) in table.coords[j].iter().enumerate().skip(1) {
            v[pins[2 * m]] = x;
            v[pins[2 * m + 1]] = y;
        }
        copies.push(run_copy(order, circ, &v)?);
    }
    Ok(copies)
}

/// The key proof's copies over the table (one key a copy) chained from `p`, the chain's end `Q`,
/// and the limb sums `C_{j,ab}` (index `8 j + 4 a + b`).
pub fn key_tab_witness(
    curve: &Curve,
    public: &Public,
    p: Pt,
    lay: KeyTabLayout,
    (circ, order): (&QCircuit<F>, &RunOrder<F>),
) -> Result<(Vec<Vec<F>>, Pt, Vec<F>), SidecarError> {
    let table = public.table.as_ref().ok_or(SidecarError::Layout)?;
    if circ.in_size != lay.in_size() || table.sp != lay.lam || table.keys != public.keys {
        return Err(SidecarError::Layout);
    }
    let (c_int, full) = limb_sums(public);
    let nk = public.keys.len();
    let mut c = vec![F::ZERO; 8 * nk];
    let mut acc = p;
    let mut copies = Vec::with_capacity(nk);
    for j in 0..nk {
        let (q, r) = divmod_ell(&full[j]);
        assert!(q[3..].iter().all(|&x| x == 0) && q[2] < 1 << 16, "q below 2^144");
        let cf: Vec<F> = c_int[8 * j..8 * j + 8].iter().map(|l| fe_from_limbs(l)).collect();
        c[8 * j..8 * j + 8].copy_from_slice(&cf);
        let kap = carries(&cf, &q, &r, 78)?;
        let mut v = vec![F::ZERO; circ.in_size];
        v[0] = F::ONE;
        set_bits(&mut v, 1, &bytes_of_limbs(&r), 256);
        for (m, &(x, y)) in table.coords[j].iter().enumerate() {
            v[lay.xr(m)] = x;
            v[lay.xr(m) + 1] = y;
        }
        let kb = lay.kb();
        v[kb..kb + 8].copy_from_slice(&cf);
        set_bits(&mut v, kb + 8, &bytes_of_limbs(&q[..3]), 144);
        for (m, kb_m) in kap.iter().enumerate() {
            set_bits(&mut v, kb + 152 + 79 * m, kb_m, 79);
        }
        let (x0, y0) = table.coords[j][0];
        let (xi, yi) = curve.affine(&acc);
        acc = curve.add(&acc, &curve.mul(&curve.from_affine(x0, y0), &r));
        let (xo, yo) = curve.affine(&acc);
        let x = lay.cb();
        v[x..x + 4].copy_from_slice(&[xi, yi, xo, yo]);
        copies.push(run_copy(order, circ, &v)?);
    }
    Ok((copies, acc, c))
}

/// Both proofs' witnesses with the key proof over the table ([`key_tab_witness`]).
pub fn witness_tab(
    curve: &Curve,
    public: &Public,
    sig: (&QCircuit<F>, &RunOrder<F>),
    lay: KeyTabLayout,
    key: (&QCircuit<F>, &RunOrder<F>),
) -> Result<Witness, SidecarError> {
    let (sig_copies, p) = sig_witness(curve, public, sig)?;
    let (key_copies, q, c) = key_tab_witness(curve, public, p, lay, key)?;
    let (px, py) = curve.affine(&p);
    let (qx, qy) = curve.affine(&q);
    Ok(Witness { sig_copies, key_copies, p: [px, py], q: [qx, qy], c })
}

/// `Σ_i mu_i V[slot_i] = Σ_i mu_i val_i` for the pins `(copy, slot, val)`: the points (scaled by
/// `lambda`) and the value.
fn value_pins<S: fld::Scalar<Base = F>>(sc: &Sidecar<F>, pins: &[(usize, usize, F)], mu: &[S], lambda: S) -> Vec<(usize, S)> {
    pins.iter().zip(mu).map(|(&(c, s, _), &m)| (sc.layout.slot(c, s), lambda * m)).collect()
}

fn pin_value<S: fld::Scalar<Base = F>>(pins: &[(usize, usize, F)], mu: &[S]) -> S {
    let mut acc = S::wide_zero();
    for (&(_, _, x), &m) in pins.iter().zip(mu) {
        S::wide_add_prod_base(&mut acc, m, x);
    }
    S::wide_reduce(acc)
}

/// The key copies' pins: row `m` of key `j`'s copy holds the table's `A_m`.
fn key_tab_pins(lay: KeyTabLayout, table: &KeyTable) -> Vec<(usize, usize, F)> {
    let slots = lay.pins();
    table.coords.iter().enumerate().flat_map(|(j, cs)| {
        let slots = &slots;
        cs.iter().enumerate().flat_map(move |(m, &(x, y))| [(j, slots[2 * m], x), (j, slots[2 * m + 1], y)])
    })
    .collect()
}

/// The table proof (one copy a key, `A_enc` public bits, every stored coordinate pinned).
pub struct TableProver {
    pub sc: Sidecar<F>,
    pub sp: usize,
}

impl TableProver {
    pub fn new<S: fld::Scalar<Base = F>>(
        qcir: &[u8],
        sp: usize,
        keys: usize,
        profile: CircleP256Profile,
        rate: BatchRate,
    ) -> Result<Self, SidecarError> {
        let sc = Sidecar::new::<S>(qcir, keys, profile, rate)?;
        if sc.circuit.in_size != table_in_size(sp) {
            return Err(SidecarError::Layout);
        }
        Ok(Self { sc, sp })
    }

    fn pins(&self, table: &KeyTable) -> Vec<(usize, usize, F)> {
        let slots = table_pins(self.sp);
        table.coords.iter().enumerate().flat_map(|(j, cs)| {
            let slots = &slots;
            cs.iter().enumerate().flat_map(move |(m, &(x, y))| [(j, slots[2 * m], x), (j, slots[2 * m + 1], y)])
        })
        .collect()
    }

    fn pin_transcript(root: &CircleCommitment) -> Transcript {
        let mut t = Transcript::with_domain(b"dsig-sidecar/ed25519-key-table/pins", b"v0");
        t.absorb(b"root", &root.root);
        t
    }

    pub fn prove<S: fld::Scalar<Base = F>>(&self, copies: &[Vec<F>], table: &KeyTable, rng: &mut XofRng) -> Result<SidecarProof<S>, SidecarError> {
        let part = Batch::commit::<S>(&self.sc, copies, &[], rng)?;
        let pins = self.pins(table);
        let mut pt = Self::pin_transcript(&part.commitment);
        let mu: Vec<S> = Batch::rho(&mut pt, pins.len());
        let v = pin_value(&pins, &mu);
        Batch::finish(&self.sc, part, &[], &pt, v, |l| value_pins(&self.sc, &pins, &mu, l))
    }

    pub fn verify<S: fld::Scalar<Base = F>>(&self, table: &KeyTable, proof: &SidecarProof<S>) -> Result<(), SidecarError> {
        if table.keys.len() != self.sc.n || table.sp != self.sp {
            return Err(SidecarError::PublicInput("key count"));
        }
        let mut pub_bits = Vec::with_capacity(256 * table.keys.len());
        for key in &table.keys {
            pub_bits.extend((0..256).map(|t| (key[t / 8] >> (t % 8)) & 1 == 1));
        }
        let pins = self.pins(table);
        let mut pt = Self::pin_transcript(&proof.commitment);
        let mu: Vec<S> = Batch::rho(&mut pt, pins.len());
        let v = pin_value(&pins, &mu);
        Batch::check(&self.sc, &pub_bits, &[], proof, &pt, v, |l| value_pins(&self.sc, &pins, &mu, l))
    }
}

// ---------------------------------------------------------------------------------------------
// The two proofs
// ---------------------------------------------------------------------------------------------

/// The batch's proof: `P`, the tie's value, and the two sidecar proofs.
#[derive(Clone, Debug)]
pub struct BatchProof<S: fld::Scalar<Base = F>> {
    pub p: [F; 2],
    pub v: S,
    pub sig: SidecarProof<S>,
    pub key: SidecarProof<S>,
}

impl<S: fld::Scalar<Base = F>> BatchProof<S> {
    pub fn byte_len(&self, b: &Batch) -> usize {
        2 * F::BYTES + S::BYTES + self.sig.byte_len(&b.sig) + self.key.byte_len(b.key.as_ref().expect("key"))
    }
}

/// The two provers of a slot's batch at one profile and rate.
pub struct Batch {
    pub sig: Sidecar<F>,
    key: Option<Sidecar<F>>,
    pub layout: CopyLayout,
    /// The key proof's copy: `Ed25519Key.circuit` (two keys a copy, decoded in the copy) or, when
    /// set, `Ed25519KeyTab.copy` over the epoch key table (`public.table`).
    pub tab: Option<KeyTabLayout>,
}

/// One proof's committed part.
struct Committed<S: fld::Scalar<Base = F>> {
    v_in: Vec<F>,
    masks: QuadGkrMasks<S>,
    commitment: CircleCommitment,
    state: CircleProverState<S>,
    pub_bits: Vec<bool>,
}

/// Prover phase times in milliseconds.
#[derive(Clone, Copy, Debug, Default)]
pub struct Times {
    pub sig_commit: f64,
    pub key_commit: f64,
    pub tie: f64,
    pub sig_finish: f64,
    pub key_finish: f64,
}

fn ms(t: std::time::Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

impl Batch {
    pub fn new<S: fld::Scalar<Base = F>>(
        sig_qcir: &[u8],
        key_qcir: &[u8],
        layout: CopyLayout,
        signatures: usize,
        keys: usize,
        profile: CircleP256Profile,
        rate: BatchRate,
    ) -> Result<Self, SidecarError> {
        let make = |q: &[u8], n: usize| Sidecar::new::<S>(q, n, profile, rate);
        let sig = make(sig_qcir, signatures.div_ceil(layout.g))?.with_chain(layout.chain([F::ZERO, F::ONE]))?;
        let key = make(key_qcir, keys.div_ceil(2))?;
        if sig.circuit.in_size != layout.in_size() || key.circuit.in_size != kb(0) + 688 {
            return Err(SidecarError::Layout);
        }
        Ok(Self { sig, key: Some(key), layout, tab: None })
    }

    /// [`Self::new`] with the key proof over the epoch key table (`key_qcir` the copy of `tab`).
    #[allow(clippy::too_many_arguments)]
    pub fn new_tab<S: fld::Scalar<Base = F>>(
        sig_qcir: &[u8],
        key_qcir: &[u8],
        layout: CopyLayout,
        tab: KeyTabLayout,
        signatures: usize,
        keys: usize,
        profile: CircleP256Profile,
        rate: BatchRate,
    ) -> Result<Self, SidecarError> {
        let make = |q: &[u8], n: usize| Sidecar::new::<S>(q, n, profile, rate);
        let sig = make(sig_qcir, signatures.div_ceil(layout.g))?.with_chain(layout.chain([F::ZERO, F::ONE]))?;
        let key = make(key_qcir, keys)?;
        if sig.circuit.in_size != layout.in_size() || key.circuit.in_size != tab.in_size() {
            return Err(SidecarError::Layout);
        }
        Ok(Self { sig, key: Some(key), layout, tab: Some(tab) })
    }

    /// Key rows the tie covers: two a copy, or one a copy over the table.
    fn key_rows(&self) -> usize {
        let n = self.key_sidecar().n;
        if self.tab.is_some() { n } else { 2 * n }
    }

    /// The value pins of the key copies over the table, and their challenges from the tie.
    fn tab_pins<S: fld::Scalar<Base = F>>(&self, public: &Public, tie: &mut Transcript) -> Result<(Vec<(usize, usize, F)>, Vec<S>), SidecarError> {
        match self.tab {
            None => Ok((Vec::new(), Vec::new())),
            Some(lay) => {
                let table = public.table.as_ref().ok_or(SidecarError::PublicInput("no key table"))?;
                if table.keys != public.keys || table.sp != lay.lam {
                    return Err(SidecarError::PublicInput("key table rows"));
                }
                let pins = key_tab_pins(lay, table);
                let mu = Self::rho(tie, pins.len());
                Ok((pins, mu))
            }
        }
    }

    pub fn key_sidecar(&self) -> &Sidecar<F> {
        self.key.as_ref().expect("key")
    }

    fn set_key_init(&mut self, p: [F; 2]) -> Result<(), SidecarError> {
        let key = self.key.take().expect("key");
        let chain = match self.tab {
            Some(lay) => lay.chain(p),
            None => CopyLayout::pair(254).chain(p),
        };
        self.key = Some(key.with_chain(chain)?);
        Ok(())
    }

    fn commit<S: fld::Scalar<Base = F>>(
        sc: &Sidecar<F>,
        copies: &[Vec<F>],
        fin: &[F],
        rng: &mut XofRng,
    ) -> Result<Committed<S>, SidecarError> {
        sc.check_scalar::<S>()?;
        let (mut v_d, v_in) = sc.input(copies, fin, rng)?;
        let pub_bits = sc.public_bits(copies);
        let masks = QuadGkrMasks::<S>::sample_and_write_log_ins(sc.template.log_ins(), sc.gkr_mask_base, &mut v_d, rng)?;
        let (commitment, state) = basefold::commit::<S>(&sc.params, v_d, rng)?;
        Ok(Committed { v_in, masks, commitment, state, pub_bits })
    }

    /// The tie's transcript: the public data and both roots, then `ρ`.
    fn tie_transcript(public: &Public, sig_root: &CircleCommitment, key_root: &CircleCommitment, p: &[F; 2]) -> Transcript {
        let mut t = Transcript::with_domain(b"dsig-sidecar/ed25519-slot-batch/tie", b"v0");
        t.absorb(b"seed", &public.seed);
        t.absorb(b"sig root", &sig_root.root);
        t.absorb(b"key root", &key_root.root);
        let mut pb = [0u8; 64];
        p[0].write_le(&mut pb[..32]);
        p[1].write_le(&mut pb[32..]);
        t.absorb(b"P", &pb);
        t
    }

    /// The tie's points on the signature proof's committed vector, scaled by `lambda`.
    fn sig_points<S: fld::Scalar<Base = F>>(sc: &Sidecar<F>, public: &Public, rho: &[S], lambda: S) -> Vec<(usize, S)> {
        let lay = public.layout;
        let mut pow2 = Vec::with_capacity(64);
        let mut x = F::ONE;
        for _ in 0..64 {
            pow2.push(x);
            x = x.double();
        }
        let mut out = Vec::with_capacity(public.items.len() * 256);
        for (i, &z) in public.z.iter().enumerate() {
            let (c, r) = (i / lay.g, i % lay.g);
            let j = public.key_of[i];
            let zl = [F::from_u64(z as u64), F::from_u64((z >> 64) as u64)];
            for b in 0..4 {
                let wb = lambda * (rho[8 * j + b].mul_base(zl[0]) + rho[8 * j + 4 + b].mul_base(zl[1]));
                for (t, &p2) in pow2.iter().enumerate() {
                    out.push((sc.layout.slot(c, lay.kreg(r) + 64 * b + t), wb.mul_base(p2)));
                }
            }
        }
        out
    }

    fn key_points<S: fld::Scalar<Base = F>>(sc: &Sidecar<F>, tab: Option<KeyTabLayout>, rho: &[S], lambda: S) -> Vec<(usize, S)> {
        (0..rho.len()).map(|idx| {
            let (j, e) = (idx / 8, idx % 8);
            let at = match tab {
                Some(lay) => sc.layout.slot(j, lay.kb() + e),
                None => sc.layout.slot(j / 2, kb(j % 2) + e),
            };
            (at, lambda * rho[idx])
        })
        .collect()
    }

    fn rho<S: fld::Scalar<Base = F>>(t: &mut Transcript, n: usize) -> Vec<S> {
        (0..n).map(|_| S::sample_transcript(t)).collect()
    }

    /// One proof's GKR and opening, with the tie's claim `<points, V> = lambda v` added to its
    /// input claim.
    fn finish<S: fld::Scalar<Base = F>>(
        sc: &Sidecar<F>,
        part: Committed<S>,
        fin: &[F],
        tie: &Transcript,
        v: S,
        points: impl FnOnce(S) -> Vec<(usize, S)>,
    ) -> Result<SidecarProof<S>, SidecarError> {
        let mut t = sc.transcript(&part.pub_bits, fin);
        t.absorb(b"root", &part.commitment.root);
        let mut tie = tie.clone();
        let bind = S::sample_transcript(&mut tie);
        S::absorb_slice(&mut t, b"tie", &[bind, v]);
        let z1 = F::sample_transcript(&mut t);
        let z2 = F::sample_transcript(&mut t);
        let (z1p, z2p) = build_z_powers(sc.template.num_checks(), z1, z2);
        let layers = make_layer_views(&sc.template, &z1p, &z2p);
        let (gkr, mut lin) = match quad_gkr::prove_layers(&sc.input_map(&part.pub_bits, fin), &layers, part.v_in, &part.masks, &mut t) {
            Err(GkrError::NonZeroOutput) => return Err(SidecarError::Witness("the circuit does not hold on this witness")),
            r => r?,
        };
        let lambda = S::sample_transcript(&mut t);
        lin.form.add_points(points(lambda));
        lin.claim += lambda * v;
        let basefold = basefold::open_form(&part.state, &lin.form, lin.claim, &mut t)?;
        Ok(SidecarProof { commitment: part.commitment, gkr, basefold, table: None })
    }

    /// Prove the batch.
    pub fn prove<S: fld::Scalar<Base = F>>(
        &mut self,
        public: &Public,
        w: &Witness,
        rng: &mut XofRng,
    ) -> Result<(BatchProof<S>, Times), SidecarError> {
        let mut times = Times::default();
        self.set_key_init(w.p)?;
        let t0 = std::time::Instant::now();
        let sig_part = Self::commit::<S>(&self.sig, &w.sig_copies, &w.p, rng)?;
        times.sig_commit = ms(t0);
        let t0 = std::time::Instant::now();
        let key_sc = self.key.as_ref().expect("key");
        let key_part = Self::commit::<S>(key_sc, &w.key_copies, &w.q, rng)?;
        times.key_commit = ms(t0);
        let t0 = std::time::Instant::now();
        let mut tie = Self::tie_transcript(public, &sig_part.commitment, &key_part.commitment, &w.p);
        let rho: Vec<S> = Self::rho(&mut tie, w.c.len());
        let mut acc = S::wide_zero();
        for (&r, &c) in rho.iter().zip(&w.c) {
            S::wide_add_prod_base(&mut acc, r, c);
        }
        let v = S::wide_reduce(acc);
        S::absorb_slice(&mut tie, b"tie value", &[v]);
        let (pins, mu) = self.tab_pins::<S>(public, &mut tie)?;
        let vk = v + pin_value(&pins, &mu);
        times.tie = ms(t0);
        let t0 = std::time::Instant::now();
        let sig = Self::finish(&self.sig, sig_part, &w.p, &tie, v, |l| Self::sig_points(&self.sig, public, &rho, l))?;
        times.sig_finish = ms(t0);
        let t0 = std::time::Instant::now();
        let key = Self::finish(key_sc, key_part, &w.q, &tie, vk, |l| {
            let mut pts = Self::key_points(key_sc, self.tab, &rho, l);
            pts.extend(value_pins(key_sc, &pins, &mu, l));
            pts
        })?;
        times.key_finish = ms(t0);
        Ok((BatchProof { p: w.p, v, sig, key }, times))
    }

    fn check<S: fld::Scalar<Base = F>>(
        sc: &Sidecar<F>,
        pub_bits: &[bool],
        fin: &[F],
        proof: &SidecarProof<S>,
        tie: &Transcript,
        v: S,
        points: impl FnOnce(S) -> Vec<(usize, S)>,
    ) -> Result<(), SidecarError> {
        sc.check_scalar::<S>()?;
        if pub_bits.len() != sc.n * sc.pins.len() || proof.table.is_some() {
            return Err(SidecarError::PublicInput("public bit count"));
        }
        let mut t = sc.transcript(pub_bits, fin);
        t.absorb(b"root", &proof.commitment.root);
        let mut tie = tie.clone();
        let bind = S::sample_transcript(&mut tie);
        S::absorb_slice(&mut t, b"tie", &[bind, v]);
        let z1 = F::sample_transcript(&mut t);
        let z2 = F::sample_transcript(&mut t);
        let (z1p, z2p) = build_z_powers(sc.template.num_checks(), z1, z2);
        let layers = make_layer_views(&sc.template, &z1p, &z2p);
        let mut lin = quad_gkr::verify_layers(&sc.input_map(pub_bits, fin), &layers, sc.gkr_mask_base, &proof.gkr, &mut t)?;
        let lambda = S::sample_transcript(&mut t);
        lin.form.add_points(points(lambda));
        lin.claim += lambda * v;
        basefold::verify(&sc.params, &proof.commitment, &lin.form, lin.claim, &proof.basefold, &mut t)?;
        Ok(())
    }

    /// Verify the batch against its public data: every `s_i < ℓ`, `Q = [σ] B`, both proofs with
    /// the chain `O → P → Q` and one tie value.
    pub fn verify<S: fld::Scalar<Base = F>>(
        &mut self,
        curve: &Curve,
        public: &Public,
        proof: &BatchProof<S>,
    ) -> Result<(), SidecarError> {
        let key_copies = if self.tab.is_some() { public.keys.len() } else { public.keys.len().div_ceil(2) };
        if public.items.len().div_ceil(public.layout.g) != self.sig.n || public.layout.g != self.layout.g || key_copies != self.key_sidecar().n {
            return Err(SidecarError::PublicInput("signature or key count"));
        }
        let sigma = public.sigma().ok_or(SidecarError::PublicInput("an S at least l"))?;
        let q = curve.affine(&curve.mul(&curve.base, &sigma));
        let q = [q.0, q.1];
        self.set_key_init(proof.p)?;
        let rows_k = self.key_rows();
        let mut tie = Self::tie_transcript(public, &proof.sig.commitment, &proof.key.commitment, &proof.p);
        let rho: Vec<S> = Self::rho(&mut tie, 8 * rows_k);
        S::absorb_slice(&mut tie, b"tie value", &[proof.v]);
        let (pins, mu) = self.tab_pins::<S>(public, &mut tie)?;
        let vk = proof.v + pin_value(&pins, &mu);
        let key_sc = self.key.as_ref().expect("key");
        // The `z` bits, when the signature proof pins them (a measurement may clear `sig.pins`).
        let z_bits = if self.sig.pins.is_empty() { Vec::new() } else { public.z_bits() };
        Self::check(&self.sig, &z_bits, &proof.p, &proof.sig, &tie, proof.v, |l| Self::sig_points(&self.sig, public, &rho, l))?;
        Self::check(key_sc, &[], &q, &proof.key, &tie, vk, |l| {
            let mut pts = Self::key_points(key_sc, self.tab, &rho, l);
            pts.extend(value_pins(key_sc, &pins, &mu, l));
            pts
        })?;
        Ok(())
    }
}
