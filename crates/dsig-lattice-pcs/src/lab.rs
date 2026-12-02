//! `LaBRADOR`-style commit-and-fold over any ring with the [`LabRing`] interface.
//!
//! The protocol is the one of [`crate::labrador`]: relation `R(n)` is a short witness
//! `u in R^n`, `LANES` public linear forms `<l^k, u> = rhs^k`, and rank-`RANK` block commitments
//! `T_b = A u_b` of the `ARITY` blocks, received before any challenge the witness depends on. A
//! round sends the Laurent cross terms of every lane, draws one fold challenge `x`, and continues
//! with `z = sum_b x^(a-1-b) u_b`, decomposed into `LIMBS` balanced digits and recommitted; the
//! last round sends `z` and the verifier checks every lane, the commitment at full rank and
//! `||z||_inf <= FINAL_MAX_ABS`.
//!
//! What the ring fixes is the soundness of one round and the norm growth:
//!
//! * [`Ring71`] (`Z_p61[X] / Phi_71`, a field): a false lane identity is a nonzero polynomial of
//!   degree `2 a - 2` over the field, so one challenge from the weight-34 set errs with probability
//!   at most `(2a - 2) / |C|`; arity 3 gives `4 / 2^134.564 = 2^-132.564`
//!   (`Dsig.Crypto.Phi71Field.labrador_fold_error` proves at most `2^-132`). One uniform lane batches the commitment rows:
//!   error `RANK / p61^70`.
//! * The norm: `||x u||_inf <= 2 ||x||_1 ||u||_inf = 136 ||u||_inf`, so `z` grows by
//!   `1 + 136 + 136^2 = 18633 < 2^14.2` over the input digits (`|d| <= 2^14`). Two balanced base-`2^15`
//!   digits cover that (`FINAL_MAX_ABS71 < 2^28.2`), and the witness shrinks by `2/3` a round.
//!   Rank 12 binds `||z||_2 <= 2^35.4` at root-Hermite factor `1.0045` (`notes/compress.md`).
//!
//! The exact fold error is `4 / |C| = 2^-132.56`; the Lean statement proves the weaker
//! `#bad * 2^132 <= |C|`.

use dsig_field::fp::Fp;
use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_field::transcript::Transcript;

use crate::ring71::{
    DEG71, FOLD_WEIGHT71, RING71_WIRE_BYTES, Ring71Acc, Ring71Coeff, Ring71Ntt, digit_pow2,
    sample_challenge71, sample_uniform71,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LabradorError {
    Shape,
    LinearLane,
    AjtaiCommitment,
    NormBound,
}

/// Signed field width the final witness is packed at: `bitlen(max |z|) + 1` (at least `2`).
pub const fn final_width(max_abs: u64) -> u32 {
    let len = 64 - max_abs.leading_zeros();
    (if len == 0 { 1 } else { len }) + 1
}

/// Pack a flat list of signed coefficients as `bits`-bit two's complement, low bit first, the
/// last byte padded with zero bits.
pub fn pack_signed_flat(z: &[i64], bits: u32) -> Vec<u8> {
    assert!((2..=40).contains(&bits));
    let mask = (1u64 << bits) - 1;
    let mut out = Vec::with_capacity((z.len() * bits as usize).div_ceil(8));
    let (mut acc, mut n) = (0u64, 0u32);
    for &v in z {
        debug_assert!((-(1i64 << (bits - 1))..(1i64 << (bits - 1))).contains(&v));
        acc |= ((v as u64) & mask) << n;
        n += bits;
        while n >= 8 {
            out.push(acc as u8);
            acc >>= 8;
            n -= 8;
        }
    }
    if n > 0 {
        out.push(acc as u8);
    }
    out
}

/// Inverse of [`pack_signed_flat`] for exactly `count` coefficients. `None` on a wrong length or a
/// nonzero pad bit, so each list has one encoding.
pub fn unpack_signed_flat(bytes: &[u8], bits: u32, count: usize) -> Option<Vec<i64>> {
    assert!((2..=40).contains(&bits));
    if bytes.len() != (count * bits as usize).div_ceil(8) {
        return None;
    }
    let mask = (1u64 << bits) - 1;
    let shift = 64 - bits;
    let mut out = Vec::with_capacity(count);
    let mut src = bytes.iter();
    let (mut acc, mut n) = (0u64, 0u32);
    for _ in 0..count {
        while n < bits {
            acc |= (*src.next()? as u64) << n;
            n += 8;
        }
        out.push((((acc & mask) << shift) as i64) >> shift);
        acc >>= bits;
        n -= bits;
    }
    if acc != 0 || src.next().is_some() {
        return None;
    }
    Some(out)
}

/// A ring element in the representation the protocol computes with, and the protocol's
/// parameters over that ring.
pub trait LabRing: Copy + Eq + core::fmt::Debug + Send + Sync + 'static {
    /// Coefficients per element.
    const DEG: usize;
    const WIRE_BYTES: usize;
    /// Rank of every commitment matrix.
    const RANK: usize;
    /// Independent uniform batching lanes.
    const LANES: usize;
    /// Blocks folded per round.
    const ARITY: usize;
    /// Balanced digits per coefficient when a folded witness is recommitted.
    const LIMBS: usize;
    /// Base `2^DIGIT_BITS` of those digits.
    const DIGIT_BITS: u32;
    /// Bound on every coefficient of the final witness.
    const FINAL_MAX_ABS: i64;
    /// Fold until the block width is at most this.
    const STOP_WIDTH: usize;

    fn zero() -> Self;
    fn one() -> Self;
    fn add(&self, rhs: &Self) -> Self;
    fn sub(&self, rhs: &Self) -> Self;
    fn mul(&self, rhs: &Self) -> Self;
    fn scale_fp(&self, s: Fp) -> Self;
    /// `sum_i a_i b_i`.
    fn dot(a: &[Self], b: &[Self]) -> Self;
    fn from_signed(c: &[i64]) -> Self;
    /// Coefficients in `(-p/2, p/2]`.
    fn centered(&self) -> Vec<i64>;
    fn fold_challenge(tr: &mut Transcript, label: &[u8]) -> Self;
    fn uniform(tr: &mut Transcript, label: &[u8]) -> Self;
    fn random(rng: &mut XofRng) -> Self;
    fn to_wire(&self) -> Vec<u8>;
    fn from_wire(bytes: &[u8]) -> Option<Self>;
}

/// `Z_p61[X] / Phi_71`, computed in the evaluation domain of [`Ring71Ntt`].
///
/// The field is private, and every constructor ([`LabRing::from_signed`], [`LabRing::random`],
/// [`LabRing::from_wire`], the challenge samplers, [`Ring71::from_ntt`]) yields the evaluation of a
/// reduced element (a polynomial of degree at most 69); `add`, `sub`, `scale_fp` and `mul` keep
/// that property. The products the protocol computes slot by slot are exact only for such
/// vectors: for an arbitrary vector of 144 slots, the slotwise product and the product of the
/// reductions differ, and a forged commitment could multiply to zero against a challenge while
/// hashing as a nonzero element (`regression_a_non_canonical_slot_vector_cannot_enter_a_proof`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ring71(Ring71Ntt);

impl Ring71 {
    /// The element whose evaluations are `v`, if `v` is the evaluation of a reduced element.
    pub fn from_ntt(v: Ring71Ntt) -> Option<Self> {
        (v.to_coeff().to_ntt() == v).then_some(Self(v))
    }

    pub fn ntt(&self) -> &Ring71Ntt {
        &self.0
    }

    pub fn coeff(&self) -> Ring71Coeff {
        self.0.to_coeff()
    }
}

/// `(1 + 136 + 136^2) * 2^14`: the bound on a fold of three base-`2^15` digit vectors.
pub const FINAL_MAX_ABS71: i64 = (1 + 136 + 136 * 136) * (1 << 14);
const _: () = assert!(FOLD_WEIGHT71 == 34);
const _: () = assert!((2 * FINAL_MAX_ABS71 as u64) < dsig_field::fp::P / 2);
const _: () = assert!(crate::params::balanced_coverage(15, 2) >= FINAL_MAX_ABS71 as u128);

impl LabRing for Ring71 {
    const DEG: usize = DEG71;
    const WIRE_BYTES: usize = RING71_WIRE_BYTES;
    const RANK: usize = 12;
    const LANES: usize = 1;
    const ARITY: usize = 3;
    const LIMBS: usize = 2;
    const DIGIT_BITS: u32 = 15;
    const FINAL_MAX_ABS: i64 = FINAL_MAX_ABS71;
    /// Another round costs `ARITY * RANK + LANES * (2 ARITY - 2) = 40` elements (`21,360` bytes) and
    /// shrinks the final witness from `bw` to `2 bw / 3` elements of 70 coefficients at about 24
    /// bits (`70 bw` bytes saved), which pays off only for `bw > 305`.
    const STOP_WIDTH: usize = 305;

    fn zero() -> Self {
        Self(Ring71Ntt::ZERO)
    }
    fn one() -> Self {
        Self(Ring71Coeff::one().to_ntt())
    }
    fn add(&self, rhs: &Self) -> Self {
        Self(self.0.add(&rhs.0))
    }
    fn sub(&self, rhs: &Self) -> Self {
        Self(self.0.sub(&rhs.0))
    }
    fn mul(&self, rhs: &Self) -> Self {
        Self(self.0.mul(&rhs.0).reduce().to_ntt())
    }
    fn scale_fp(&self, s: Fp) -> Self {
        Self(self.0.scale_fp(s))
    }
    fn dot(a: &[Self], b: &[Self]) -> Self {
        assert_eq!(a.len(), b.len());
        let mut acc = [0u128; crate::ring71::NTT71_LEN];
        let mut out = Ring71Acc::ZERO;
        for (k, (x, y)) in a.iter().zip(b).enumerate() {
            for s in 0..crate::ring71::NTT71_LEN {
                acc[s] += x.0.0[s].value() as u128 * y.0.0[s].value() as u128;
            }
            if k % 32 == 31 {
                out.add_assign(&Ring71Acc(acc.map(Fp::from_u128)));
                acc = [0u128; crate::ring71::NTT71_LEN];
            }
        }
        out.add_assign(&Ring71Acc(acc.map(Fp::from_u128)));
        Self(out.reduce().to_ntt())
    }
    fn from_signed(c: &[i64]) -> Self {
        Self(Ring71Coeff::from_signed(&c.try_into().expect("70 coefficients")).to_ntt())
    }
    fn centered(&self) -> Vec<i64> {
        self.0.to_coeff().centered().to_vec()
    }
    fn fold_challenge(tr: &mut Transcript, label: &[u8]) -> Self {
        Self(sample_challenge71(tr, b"lab71/fold", label, FOLD_WEIGHT71).to_ntt())
    }
    fn uniform(tr: &mut Transcript, label: &[u8]) -> Self {
        Self(sample_uniform71(tr, label).to_ntt())
    }
    fn random(rng: &mut XofRng) -> Self {
        Self(Ring71Coeff(core::array::from_fn(|_| rng.fp())).to_ntt())
    }
    fn to_wire(&self) -> Vec<u8> {
        self.0.to_coeff().to_wire_bytes().to_vec()
    }
    fn from_wire(bytes: &[u8]) -> Option<Self> {
        Some(Self(Ring71Coeff::from_wire_bytes(bytes.try_into().ok()?)?.to_ntt()))
    }
}

/// A rank-`R::RANK` commitment.
pub type Commit<R> = Vec<R>;

/// Commitment matrices for blocks of up to `max_block_width` elements.
pub struct Crs<R: LabRing> {
    pub mats: Vec<Vec<R>>,
}

impl<R: LabRing> Crs<R> {
    pub fn setup(max_block_width: usize, seed: [u8; 32]) -> Self {
        let mut rng = XofRng::from_seed(seed);
        Self { mats: (0..R::RANK).map(|_| (0..max_block_width).map(|_| R::random(&mut rng)).collect()).collect() }
    }

    pub fn max_block_width(&self) -> usize {
        self.mats[0].len()
    }

    pub fn commit(&self, v: &[R]) -> Commit<R> {
        assert!(v.len() <= self.max_block_width(), "LaBRADOR CRS too small");
        par::map_range(R::RANK, 1, |r| R::dot(&self.mats[r][..v.len()], v))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoundProof<R: LabRing> {
    /// `[lane][d]`, `d` running over `-(a-1)..=(a-1)` without `0`.
    pub cross: Vec<Vec<R>>,
    pub next_blocks: Option<Vec<Commit<R>>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof<R: LabRing> {
    pub initial_blocks: Vec<Commit<R>>,
    pub rounds: Vec<RoundProof<R>>,
    /// Width byte, then every coefficient of the final witness in two's complement.
    pub final_witness: Vec<u8>,
}

/// Block widths of every round for an input witness of `n0` elements.
pub fn schedule<R: LabRing>(n0: usize) -> Vec<usize> {
    let mut widths = Vec::new();
    let mut n = n0.max(1);
    loop {
        let bw = n.div_ceil(R::ARITY);
        widths.push(bw);
        if bw <= R::STOP_WIDTH {
            return widths;
        }
        n = R::LIMBS * bw;
    }
}

fn final_bits<R: LabRing>() -> u32 {
    final_width(R::FINAL_MAX_ABS as u64)
}

/// The final witness encoding, or `None` if some `|z| > FINAL_MAX_ABS`.
pub fn pack_final<R: LabRing>(z: &[i64]) -> Option<Vec<u8>> {
    let max_abs = z.iter().map(|v| v.unsigned_abs()).max().unwrap_or(0);
    if max_abs > R::FINAL_MAX_ABS as u64 {
        return None;
    }
    let width = final_width(max_abs);
    let mut out = vec![width as u8];
    out.extend(pack_signed_flat(z, width));
    Some(out)
}

/// Decode the final witness of `elems` elements: `Shape` for a malformed encoding (wrong length,
/// a width outside `2..=final_bits`, or not the minimal width), `NormBound` above the bound.
pub fn unpack_final<R: LabRing>(bytes: &[u8], elems: usize) -> Result<Vec<i64>, LabradorError> {
    let (&width, body) = bytes.split_first().ok_or(LabradorError::Shape)?;
    let width = width as u32;
    if !(2..=final_bits::<R>().min(40)).contains(&width) {
        return Err(LabradorError::Shape);
    }
    let count = elems.checked_mul(R::DEG).ok_or(LabradorError::Shape)?;
    let z = unpack_signed_flat(body, width, count).ok_or(LabradorError::Shape)?;
    let max_abs = z.iter().map(|v| v.unsigned_abs()).max().unwrap_or(0);
    if max_abs > R::FINAL_MAX_ABS as u64 {
        return Err(LabradorError::NormBound);
    }
    if final_width(max_abs) != width {
        return Err(LabradorError::Shape);
    }
    Ok(z)
}

fn round_label(rnd: usize, lane: usize) -> [u8; 8] {
    let mut out = [0u8; 8];
    out[..4].copy_from_slice(&(rnd as u32).to_le_bytes());
    out[4..].copy_from_slice(&(lane as u32).to_le_bytes());
    out
}

fn absorb_blocks<R: LabRing>(tr: &mut Transcript, blocks: &[Commit<R>]) {
    for c in blocks {
        for e in c {
            tr.absorb(b"lab/blocks", &e.to_wire());
        }
    }
}

fn absorb_cross<R: LabRing>(tr: &mut Transcript, cross: &[Vec<R>]) {
    for lane in cross {
        for e in lane {
            tr.absorb(b"lab/laurent", &e.to_wire());
        }
    }
}

/// `x^0 .. x^(2a-2)`.
fn powers<R: LabRing>(x: &R) -> Vec<R> {
    let mut p = vec![R::one(); 2 * R::ARITY - 1];
    for k in 1..p.len() {
        p[k] = p[k - 1].mul(x);
    }
    p
}

/// `sum_i x^i l_i` over the blocks of a padded linear form.
fn fold_linear<R: LabRing>(l: &[R], bw: usize, x_pow: &[R]) -> Vec<R> {
    par::map_range(bw, 64, |k| {
        let col: Vec<R> = (0..R::ARITY).map(|a| l[a * bw + k]).collect();
        R::dot(&col, &x_pow[..R::ARITY])
    })
}

fn fold_rhs<R: LabRing>(rhs: &R, cross: &[R], x_pow: &[R]) -> R {
    let a = R::ARITY as isize;
    let mut out = rhs.mul(&x_pow[R::ARITY - 1]);
    let mut idx = 0;
    for d in -(a - 1)..=(a - 1) {
        if d == 0 {
            continue;
        }
        out = out.add(&cross[idx].mul(&x_pow[(a - 1 + d) as usize]));
        idx += 1;
    }
    out
}

fn fold_commitments<R: LabRing>(blocks: &[Commit<R>], x_pow: &[R]) -> Commit<R> {
    let pows: Vec<R> = (0..blocks.len()).map(|b| x_pow[R::ARITY - 1 - b]).collect();
    (0..R::RANK)
        .map(|r| {
            let col: Vec<R> = blocks.iter().map(|t| t[r]).collect();
            R::dot(&col, &pows)
        })
        .collect()
}

/// Lane over `u' = G^-1(z)`: position `p * LIMBS + m` gets `2^(DIGIT_BITS m) (lf[p] + sum_r alpha^(r+1) A[r][p])`.
fn batch_into_lane<R: LabRing>(crs: &Crs<R>, lf: &[R], rhs_f: R, t_z: &Commit<R>, alpha: &R) -> (Vec<R>, R) {
    let mut a_pows = Vec::with_capacity(R::RANK);
    let mut cur = *alpha;
    let mut rhs = rhs_f;
    for r in 0..R::RANK {
        a_pows.push(cur);
        rhs = rhs.add(&t_z[r].mul(&cur));
        cur = cur.mul(alpha);
    }
    let base: Vec<R> = par::map_range(lf.len(), 64, |p| {
        let col: Vec<R> = (0..R::RANK).map(|r| crs.mats[r][p]).collect();
        lf[p].add(&R::dot(&col, &a_pows))
    });
    let radix: Vec<Fp> = (0..R::LIMBS).map(|m| Fp::new(1u64 << (R::DIGIT_BITS as usize * m))).collect();
    let mut out = Vec::with_capacity(lf.len() * R::LIMBS);
    for b in &base {
        for r in &radix {
            out.push(b.scale_fp(*r));
        }
    }
    (out, rhs)
}

/// Balanced base-`2^bits` digits of every coefficient of `e`, `limbs` digit elements.
fn decompose<R: LabRing>(e: &R, bits: u32, limbs: usize) -> Vec<R> {
    let mut digits = vec![vec![0i64; R::DEG]; limbs];
    for (k, mut cur) in e.centered().into_iter().enumerate() {
        for d in digits.iter_mut() {
            let (dig, next) = digit_pow2(cur, bits);
            d[k] = dig;
            cur = next;
        }
        assert_eq!(cur, 0, "coefficient exceeds {limbs} digits of 2^{bits}");
    }
    digits.iter().map(|d| R::from_signed(d)).collect()
}

/// Prover state after the input witness is committed.
pub struct Committed<R: LabRing> {
    n0: usize,
    u: Vec<R>,
    blocks: Vec<Commit<R>>,
}

impl<R: LabRing> Committed<R> {
    pub fn blocks(&self) -> &[Commit<R>] {
        &self.blocks
    }
}

/// Commit the input witness (every coefficient at most `2^(DIGIT_BITS - 1)`) in `ARITY` blocks.
pub fn commit<R: LabRing>(crs: &Crs<R>, tr: &mut Transcript, witness: &[R]) -> Committed<R> {
    let n0 = witness.len();
    let bw = schedule::<R>(n0)[0];
    let mut u = witness.to_vec();
    u.resize(R::ARITY * bw, R::zero());
    let blocks: Vec<Commit<R>> = (0..R::ARITY).map(|b| crs.commit(&u[b * bw..(b + 1) * bw])).collect();
    tr.absorb(b"lab/n0", &(n0 as u64).to_le_bytes());
    absorb_blocks(tr, &blocks);
    Committed { n0, u, blocks }
}

/// Verifier counterpart of [`commit`].
pub fn absorb_commit<R: LabRing>(tr: &mut Transcript, n0: usize, proof: &Proof<R>) -> Result<(), LabradorError> {
    if proof.initial_blocks.len() != R::ARITY || proof.initial_blocks.iter().any(|c| c.len() != R::RANK) {
        return Err(LabradorError::Shape);
    }
    tr.absorb(b"lab/n0", &(n0 as u64).to_le_bytes());
    absorb_blocks(tr, &proof.initial_blocks);
    Ok(())
}

fn cross_terms<R: LabRing>(lane: &[R], u: &[R], bw: usize) -> Vec<R> {
    let a = R::ARITY as isize;
    let mut out = Vec::with_capacity(2 * R::ARITY - 2);
    for d in -(a - 1)..=(a - 1) {
        if d == 0 {
            continue;
        }
        let mut coeff = R::zero();
        for i in 0..R::ARITY {
            let j = i as isize - d;
            if (0..a).contains(&j) {
                let j = j as usize;
                coeff = coeff.add(&R::dot(&lane[i * bw..(i + 1) * bw], &u[j * bw..(j + 1) * bw]));
            }
        }
        out.push(coeff);
    }
    out
}

pub fn prove<R: LabRing>(crs: &Crs<R>, tr: &mut Transcript, committed: Committed<R>, mut lanes: Vec<Vec<R>>, mut rhs: Vec<R>) -> Proof<R> {
    let Committed { n0, mut u, blocks } = committed;
    assert!(lanes.len() == R::LANES && rhs.len() == R::LANES && lanes.iter().all(|l| l.len() == n0));
    let sched = schedule::<R>(n0);
    let initial_blocks = blocks.clone();
    let mut blocks = blocks;
    let mut rounds = Vec::with_capacity(sched.len());
    for (rnd, &bw) in sched.iter().enumerate() {
        for l in lanes.iter_mut() {
            l.resize(R::ARITY * bw, R::zero());
        }
        let cross: Vec<Vec<R>> = lanes.iter().map(|l| cross_terms(l, &u, bw)).collect();
        absorb_cross(tr, &cross);
        let x = R::fold_challenge(tr, &round_label(rnd, 0));
        let x_pow = powers(&x);
        let z_pows: Vec<R> = (0..R::ARITY).map(|b| x_pow[R::ARITY - 1 - b]).collect();
        let z: Vec<R> = par::map_range(bw, 64, |j| {
            let col: Vec<R> = (0..R::ARITY).map(|b| u[b * bw + j]).collect();
            R::dot(&col, &z_pows)
        });
        let lf: Vec<Vec<R>> = lanes.iter().map(|l| fold_linear(l, bw, &x_pow)).collect();
        let rhs_f: Vec<R> = rhs.iter().zip(&cross).map(|(r, c)| fold_rhs(r, c, &x_pow)).collect();
        let t_z = fold_commitments(&blocks, &x_pow);
        if rnd + 1 == sched.len() {
            rounds.push(RoundProof { cross, next_blocks: None });
            let flat: Vec<i64> = z.iter().flat_map(R::centered).collect();
            let final_witness = pack_final::<R>(&flat).expect("honest ||z||_inf <= FINAL_MAX_ABS");
            return Proof { initial_blocks, rounds, final_witness };
        }
        let next_bw = sched[rnd + 1];
        let mut next: Vec<R> = z.iter().flat_map(|e| decompose(e, R::DIGIT_BITS, R::LIMBS)).collect();
        next.resize(R::ARITY * next_bw, R::zero());
        let next_blocks: Vec<Commit<R>> = (0..R::ARITY).map(|b| crs.commit(&next[b * next_bw..(b + 1) * next_bw])).collect();
        absorb_blocks(tr, &next_blocks);
        for k in 0..R::LANES {
            let alpha = R::uniform(tr, &round_label(rnd, k + 1));
            let (l_next, r_next) = batch_into_lane(crs, &lf[k], rhs_f[k], &t_z, &alpha);
            lanes[k] = l_next;
            rhs[k] = r_next;
        }
        rounds.push(RoundProof { cross, next_blocks: Some(next_blocks.clone()) });
        blocks = next_blocks;
        u = next;
    }
    unreachable!("the schedule is never empty")
}

/// Verify `proof` after [`absorb_commit`] on the same transcript, and after the caller has bound
/// everything the lanes and right-hand sides are computed from: neither is absorbed here, and the
/// initial block commitments are bound only by [`absorb_commit`].
pub fn verify<R: LabRing>(crs: &Crs<R>, tr: &mut Transcript, mut lanes: Vec<Vec<R>>, mut rhs: Vec<R>, proof: &Proof<R>) -> Result<(), LabradorError> {
    if lanes.len() != R::LANES || rhs.len() != R::LANES {
        return Err(LabradorError::Shape);
    }
    let n0 = lanes[0].len();
    if lanes.iter().any(|l| l.len() != n0)
        || proof.initial_blocks.len() != R::ARITY
        || proof.initial_blocks.iter().any(|c| c.len() != R::RANK)
    {
        return Err(LabradorError::Shape);
    }
    let sched = schedule::<R>(n0);
    if proof.rounds.len() != sched.len() || sched[0] > crs.max_block_width() {
        return Err(LabradorError::Shape);
    }
    let mut blocks: &[Commit<R>] = &proof.initial_blocks;
    for (rnd, (step, &bw)) in proof.rounds.iter().zip(&sched).enumerate() {
        let is_final = rnd + 1 == sched.len();
        if step.cross.len() != R::LANES
            || step.cross.iter().any(|c| c.len() != 2 * R::ARITY - 2)
            || step.next_blocks.is_some() == is_final
            || step.next_blocks.as_ref().is_some_and(|b| b.len() != R::ARITY || b.iter().any(|c| c.len() != R::RANK))
            || (!is_final && sched[rnd + 1] > crs.max_block_width())
        {
            return Err(LabradorError::Shape);
        }
        for l in lanes.iter_mut() {
            l.resize(R::ARITY * bw, R::zero());
        }
        absorb_cross(tr, &step.cross);
        let x = R::fold_challenge(tr, &round_label(rnd, 0));
        let x_pow = powers(&x);
        let lf: Vec<Vec<R>> = lanes.iter().map(|l| fold_linear(l, bw, &x_pow)).collect();
        let rhs_f: Vec<R> = rhs.iter().zip(&step.cross).map(|(r, c)| fold_rhs(r, c, &x_pow)).collect();
        let t_z = fold_commitments(blocks, &x_pow);
        if is_final {
            let flat = unpack_final::<R>(&proof.final_witness, bw)?;
            let z: Vec<R> = flat.chunks(R::DEG).map(R::from_signed).collect();
            for k in 0..R::LANES {
                if R::dot(&lf[k], &z) != rhs_f[k] {
                    return Err(LabradorError::LinearLane);
                }
            }
            if crs.commit(&z) != t_z {
                return Err(LabradorError::AjtaiCommitment);
            }
            return Ok(());
        }
        let next_blocks = step.next_blocks.as_ref().expect("checked above");
        absorb_blocks(tr, next_blocks);
        for k in 0..R::LANES {
            let alpha = R::uniform(tr, &round_label(rnd, k + 1));
            let (l_next, r_next) = batch_into_lane(crs, &lf[k], rhs_f[k], &t_z, &alpha);
            lanes[k] = l_next;
            rhs[k] = r_next;
        }
        blocks = next_blocks;
    }
    Err(LabradorError::Shape)
}

impl<R: LabRing> Proof<R> {
    pub fn wire_bytes(&self) -> usize {
        let commits = self.initial_blocks.len() + self.rounds.iter().map(|r| r.next_blocks.as_ref().map_or(0, Vec::len)).sum::<usize>();
        let cross: usize = self.rounds.iter().map(|r| r.cross.iter().map(Vec::len).sum::<usize>()).sum();
        (commits * R::RANK + cross) * R::WIRE_BYTES + self.final_witness.len()
    }
}

#[cfg(test)]
mod tests {
    use dsig_field::rng::SplitMix64;

    use super::*;

    fn short(rng: &mut SplitMix64, bound: i64) -> Ring71 {
        let c: Vec<i64> = (0..DEG71).map(|_| (rng.next_u64() % (2 * bound as u64 + 1)) as i64 - bound).collect();
        Ring71::from_signed(&c)
    }

    fn instance(n0: usize, seed: u64) -> (Crs<Ring71>, Vec<Ring71>, Vec<Vec<Ring71>>, Vec<Ring71>) {
        let mut rng = SplitMix64::new(seed);
        let crs = Crs::setup(n0.div_ceil(Ring71::ARITY), [seed as u8; 32]);
        let witness: Vec<Ring71> = (0..n0).map(|_| short(&mut rng, 1 << 14)).collect();
        let mut xrng = XofRng::from_seed([seed as u8 ^ 0x5a; 32]);
        let lanes: Vec<Vec<Ring71>> = (0..Ring71::LANES).map(|_| (0..n0).map(|_| Ring71::random(&mut xrng)).collect()).collect();
        let rhs = lanes.iter().map(|l| Ring71::dot(l, &witness)).collect();
        (crs, witness, lanes, rhs)
    }

    fn run(n0: usize, seed: u64) -> (Crs<Ring71>, Vec<Vec<Ring71>>, Vec<Ring71>, Proof<Ring71>) {
        let (crs, witness, lanes, rhs) = instance(n0, seed);
        let mut tr = Transcript::new(b"lab71-test");
        let committed = commit(&crs, &mut tr, &witness);
        let proof = prove(&crs, &mut tr, committed, lanes.clone(), rhs.clone());
        (crs, lanes, rhs, proof)
    }

    fn check(crs: &Crs<Ring71>, lanes: &[Vec<Ring71>], rhs: &[Ring71], proof: &Proof<Ring71>) -> Result<(), LabradorError> {
        let mut tr = Transcript::new(b"lab71-test");
        absorb_commit(&mut tr, lanes[0].len(), proof)?;
        verify(crs, &mut tr, lanes.to_vec(), rhs.to_vec(), proof)
    }

    #[test]
    fn multi_round_completeness_and_a_false_statement_is_rejected() {
        for n0 in [5usize, 1000, 2500] {
            let (crs, lanes, rhs, proof) = run(n0, n0 as u64);
            assert_eq!(proof.rounds.len(), schedule::<Ring71>(n0).len());
            check(&crs, &lanes, &rhs, &proof).unwrap();
            let mut bad = rhs.clone();
            bad[0] = bad[0].add(&Ring71::one());
            assert!(check(&crs, &lanes, &bad, &proof).is_err());
        }
        assert!(schedule::<Ring71>(2500).len() >= 3);
    }

    #[test]
    fn tampered_commitments_cross_terms_and_final_witness_are_rejected() {
        let (crs, lanes, rhs, proof) = run(1000, 7);
        let one = Ring71::one();
        let mut bad = proof.clone();
        bad.initial_blocks[1][3] = bad.initial_blocks[1][3].add(&one);
        assert!(check(&crs, &lanes, &rhs, &bad).is_err());
        let mut bad = proof.clone();
        bad.rounds[0].next_blocks.as_mut().unwrap()[0][0] = bad.rounds[0].next_blocks.as_ref().unwrap()[0][0].add(&one);
        assert!(check(&crs, &lanes, &rhs, &bad).is_err());
        let mut bad = proof.clone();
        bad.rounds[0].cross[0][2] = bad.rounds[0].cross[0][2].add(&one);
        assert!(check(&crs, &lanes, &rhs, &bad).is_err());
        // One final coefficient changed by one, inside the norm bound and the wire width.
        let bw = *schedule::<Ring71>(1000).last().unwrap();
        let mut z = unpack_final::<Ring71>(&proof.final_witness, bw).unwrap();
        z[5] += if z[5] < 0 { 1 } else { -1 };
        let mut bad = proof.clone();
        bad.final_witness = pack_final::<Ring71>(&z).unwrap();
        assert!(matches!(check(&crs, &lanes, &rhs, &bad), Err(LabradorError::LinearLane | LabradorError::AjtaiCommitment | LabradorError::Shape)));
    }

    /// A proof whose initial block commitment is one element short is refused, not indexed past
    /// its end: `verify` checks every commitment's length itself.
    #[test]
    fn a_short_initial_commitment_is_a_shape_error() {
        let (crs, lanes, rhs, proof) = run(400, 9);
        let mut bad = proof.clone();
        bad.initial_blocks[0].pop();
        let mut tr = Transcript::new(b"lab71-test");
        assert_eq!(verify(&crs, &mut tr, lanes.clone(), rhs.clone(), &bad), Err(LabradorError::Shape));
        assert_eq!(check(&crs, &lanes, &rhs, &bad), Err(LabradorError::Shape));
    }

    #[test]
    fn regression_a_final_witness_above_the_bound_is_rejected_by_the_norm_check() {
        let (crs, lanes, rhs, proof) = run(400, 8);
        let bw = *schedule::<Ring71>(400).last().unwrap();
        let mut z = unpack_final::<Ring71>(&proof.final_witness, bw).unwrap();
        z[0] = FINAL_MAX_ABS71 + 1;
        let width = final_width(FINAL_MAX_ABS71 as u64);
        assert_eq!(width, final_width(FINAL_MAX_ABS71 as u64 + 1), "the wire width does not reject it");
        let mut bytes = vec![width as u8];
        bytes.extend(pack_signed_flat(&z, width));
        let mut bad = proof.clone();
        bad.final_witness = bytes;
        assert_eq!(check(&crs, &lanes, &rhs, &bad), Err(LabradorError::NormBound));
    }

    #[test]
    fn final_witness_codec_roundtrips_and_rejects_malformed_encodings() {
        let z: Vec<i64> = (0..3 * DEG71).map(|i| (i as i64 * 7919) % FINAL_MAX_ABS71 - FINAL_MAX_ABS71 / 2).collect();
        let b = pack_final::<Ring71>(&z).unwrap();
        assert_eq!(unpack_final::<Ring71>(&b, 3).unwrap(), z);
        assert_eq!(unpack_final::<Ring71>(&b[..b.len() - 1], 3), Err(LabradorError::Shape));
        let mut wide = vec![b[0] + 1];
        wide.extend(pack_signed_flat(&z, b[0] as u32 + 1));
        assert_eq!(unpack_final::<Ring71>(&wide, 3), Err(LabradorError::Shape));
        assert!(pack_final::<Ring71>(&[FINAL_MAX_ABS71 + 1]).is_none());
    }

    /// An arbitrary vector of 144 slots is not an element. The one-hot `e0` (a 1 in slot 0, the
    /// evaluation at 1) reduces to a nonzero element, the column `crt_reduce(e_0)`, so it hashes as
    /// that element. For a weight-34 challenge `x` whose reduced square vanishes at 1 (as for the
    /// `x` below, whose square has degree at most 66 and coefficient sum 0), the slotwise product
    /// `e0 * x^2` is the zero vector. A commitment entry `e0` would then fold to zero against such
    /// challenges while the transcript bound a nonzero element, and the Ajtai check would accept
    /// the zero witness for a commitment that is not its commitment. Outside this module `Ring71`
    /// can only be built from reduced evaluations; `from_ntt` refuses `e0`. This test shows the
    /// algebraic gap and that refusal. It does not exercise the type's privacy, which a child
    /// module can bypass: what keeps `e0` out of a proof from the outside is the private field and
    /// the canonical decoding of `from_wire`.
    #[test]
    fn regression_a_non_canonical_slot_vector_cannot_enter_a_proof() {
        let mut e0 = Ring71Ntt::ZERO;
        e0.0[0] = Fp::ONE;
        let r0 = e0.to_coeff();
        assert!(!r0.is_zero());
        let mut xc = [0i64; DEG71];
        for k in 0..17 {
            xc[k] = 1;
            xc[k + 17] = -1;
        }
        let x = Ring71::from_signed(&xc);
        let x2 = x.mul(&x);
        // The raw slot vector: slotwise product with x^2 is zero.
        let raw = Ring71Acc(core::array::from_fn(|s| e0.0[s] * x2.0.0[s])).reduce();
        assert!(raw.is_zero(), "the slotwise product vanishes");
        // The element it hashes as: the true product is not zero.
        assert!(!r0.mul(&x2.coeff()).is_zero());
        // The type refuses the raw vector and accepts its reduction, which multiplies correctly.
        assert!(Ring71::from_ntt(e0).is_none());
        let canon = Ring71::from_ntt(r0.to_ntt()).unwrap();
        assert_eq!(canon.mul(&x2).coeff(), r0.mul(&x2.coeff()));
        assert_eq!(Ring71::from_wire(&canon.to_wire()), Some(canon));
    }
}
