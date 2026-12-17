//! 3-Repetition `GF(2^128)` `MacLink` over `F_{p_256}` via multiplicative sign encoding
//! `sigma(x) = 1 - 2x in {-1, +1}` + 6-bit Four-Russians chunk products + 4-way Quartic
//! Grand-Product GKR (zero Phase-2 commitment, zero quotients, zero range checks!).
//!
//! A last product layer proves the 384 mask bits `b` are bits: `Σ_m eq(ρ, m) σ(b_m)² = 1` at a
//! transcript point `ρ` gives `σ(b_m) = ±1` for every `m`, so the circuit that commits the linked
//! bits needs no checks of its own for `b` ([`MacLinkWitnessSlots`] names the slots).
//!
//! The linked string is `2^g` groups of [`SHARED_BITS`] bits (`g` even, [`shape_g`]), so every
//! table below has `g` more variables than for one group and the grand product `g / 2` more
//! quartic layers. Positions past the linked bits are constant zeros (`None` in
//! [`MacLinkWitnessSlots::x_slots`]): their sign is `+1`, with no committed slot. This is the
//! product link of one-round linked openings: the passkey's string, one group, its bits hidden
//! by the masks. Batches of public data link by parity instead ([`crate::parity_link`]), whose
//! prover and verifier do not grow with the leaf table here (`384 × bits / 12`).
//!
//! Challenge derivation (`panzk-passkey/mac/v2`, 400-bit TurboSHAKE256 seed) and bit ordering
//! (768 bits = `qx || qy || e`, 256 bits LSB-first per 32-byte BE integer, 6 × 128-bit blocks)
//! are bit-exact with `panzk_passkey::mac` for one group; block `6 G + k` of group `G ≥ 1` appends
//! `G` (32-bit little-endian) to the block's derivation input.

use dsig_binfield::clmul::clmul_u64;
use dsig_field::keccak::{DOMAIN_IDEAL_ORACLE, turboshake256};
use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_field::Transcript;

use crate::domain::{PAR_MIN_PAIRS, eq_eval, eq_table, fold_scalar_in_place, mle_eval_scalar};
use crate::field::{PrimeField, Scalar};
use crate::linear_form::LinearForm;

pub const SHARED_BITS: usize = 768;
pub const BLOCKS: usize = 6;
pub const REPS: usize = 3;
pub const MAC_BITS: usize = 384; // 3 * 128
pub const NUM_CHUNKS_6: usize = 128; // 768 / 6 = 128 chunks of 6 bits
pub const NUM_LEAVES: usize = 64; // 128 / 2 = 64 pairs of 6-bit chunks

/// The smallest even `g` whose `2^g` groups of [`SHARED_BITS`] bits hold `bits` linked bits.
pub fn shape_g(bits: usize) -> usize {
    let mut g = 0;
    while SHARED_BITS << g < bits {
        g += 2;
    }
    g
}

/// `GF(2^128) = GF(2)[Z] / (Z^128 + Z^7 + Z^2 + Z + 1)` Karatsuba multiplication.
#[inline]
pub fn gf128_mul(a: u128, b: u128) -> u128 {
    let a0 = a as u64;
    let a1 = (a >> 64) as u64;
    let b0 = b as u64;
    let b1 = (b >> 64) as u64;
    let p0 = clmul_u64(a0, b0);
    let p2 = clmul_u64(a1, b1);
    let p1 = clmul_u64(a0 ^ a1, b0 ^ b1) ^ p0 ^ p2;
    let lo = p0 ^ (p1 << 64);
    let hi = p2 ^ (p1 >> 64);
    let r = hi ^ (hi >> 121) ^ (hi >> 126) ^ (hi >> 127);
    lo ^ r ^ (r << 1) ^ (r << 2) ^ (r << 7)
}

/// Derive the `GF(2^128)` MAC challenges of `2^g` groups (`6 · 2^g` blocks per repetition) from
/// `link` bytes (`panzk-passkey/mac/v2`; for `g = 0` bit-exact with
/// `panzk_passkey::mac::challenges`).
pub fn mac_challenges(link: &[u8], g: usize) -> [Vec<u128>; REPS] {
    let mut seed_in = Vec::with_capacity(20 + 8 + link.len());
    seed_in.extend_from_slice(b"panzk-passkey/mac/v2");
    seed_in.extend_from_slice(&(link.len() as u64).to_le_bytes());
    seed_in.extend_from_slice(link);
    let mut seed = [0u8; 50];
    turboshake256(&seed_in, DOMAIN_IDEAL_ORACLE, &mut seed);

    let mut buf = [0u8; 56];
    buf[..50].copy_from_slice(&seed);
    core::array::from_fn(|r| {
        (0..BLOCKS << g)
            .map(|j| {
                let (grp, k) = (j / BLOCKS, j % BLOCKS);
                let mut buf = buf;
                buf[50] = r as u8;
                buf[51] = k as u8;
                buf[52..56].copy_from_slice(&(grp as u32).to_le_bytes());
                let mut raw = [0u8; 16];
                turboshake256(&buf[..if grp == 0 { 52 } else { 56 }], DOMAIN_IDEAL_ORACLE, &mut raw);
                u128::from_le_bytes(raw)
            })
            .collect()
    })
}

/// The 40-byte link challenge squeezed from a transcript that has absorbed both provers' roots:
/// the seed of [`mac_challenges`] and the value both verifiers compare.
pub fn link_challenge(t: &mut Transcript) -> [u8; 40] {
    let mut out = [0u8; 40];
    for chunk in out.chunks_exact_mut(8) {
        chunk.copy_from_slice(&t.next_u64().to_le_bytes());
    }
    out
}

/// Unpack `qx || qy || e` (32-byte BE integers) into 768 bits LSB-first per integer.
pub fn shared_bits(qx: &[u8; 32], qy: &[u8; 32], e: &[u8; 32]) -> [bool; SHARED_BITS] {
    let mut out = [false; SHARED_BITS];
    for (n_idx, num) in [qx, qy, e].iter().enumerate() {
        for k in 0..256 {
            out[256 * n_idx + k] = (num[31 - k / 8] >> (k % 8)) & 1 == 1;
        }
    }
    out
}

/// Compute the 3 `GF(2^128)` MAC tags `m_r = b_r ^ XOR_j gf128_mul(a[r][j], X_j)` of the string
/// `x` in 128-bit blocks (`X_j` bit `i` is `x[128 j + i]`, zero past the end of `x`).
pub fn compute_macs(a: &[Vec<u128>; REPS], x: &[bool], masks: &[u128; REPS]) -> [u128; REPS] {
    assert!(x.len() <= 128 * a[0].len(), "more linked bits than MAC blocks");
    let blocks: Vec<u128> = x
        .chunks(128)
        .map(|c| c.iter().enumerate().fold(0u128, |v, (i, &b)| v | ((b as u128) << i)))
        .collect();
    core::array::from_fn(|r| {
        let mut acc = masks[r];
        for (j, &xb) in blocks.iter().enumerate() {
            acc ^= gf128_mul(a[r][j], xb);
        }
        acc
    })
}

/// Build the `384 × chunks` 6-bit pattern matrix `pat[m][c] in 0..64` describing which input bits
/// in chunk `c` (`bits 6c..6c+6`) contribute to MAC bit `m = 128*r + k`.
pub fn build_patterns(a: &[Vec<u128>; REPS]) -> Vec<Vec<u8>> {
    let mut pat = vec![vec![0u8; a[0].len() * 128 / 6]; MAC_BITS];
    for r in 0..REPS {
        for j in 0..a[r].len() {
            let mut col = a[r][j];
            for ell in 0..128 {
                let bit_idx = 128 * j + ell;
                let chunk = bit_idx / 6;
                let mask_bit = 1u8 << (bit_idx % 6);
                let mut rem = col;
                while rem != 0 {
                    let k = rem.trailing_zeros() as usize;
                    pat[128 * r + k][chunk] |= mask_bit;
                    rem &= rem - 1;
                }
                let msb = col >> 127;
                col = (col << 1) ^ (0u128.wrapping_sub(msb) & 0x87);
            }
        }
    }
    pat
}

/// Chunk-major (`chunks × 384`) pattern matrix `pat[chunk][m] in 0..64` for sequential L1-friendly scans.
fn build_patterns_by_chunk(a: &[Vec<u128>; REPS]) -> Vec<[u8; MAC_BITS]> {
    let mut pat = vec![[0u8; MAC_BITS]; a[0].len() * 128 / 6];
    for r in 0..REPS {
        let m_base = 128 * r;
        for j in 0..a[r].len() {
            let mut col = a[r][j];
            for ell in 0..128 {
                let bit_idx = 128 * j + ell;
                let chunk = bit_idx / 6;
                let mask_bit = 1u8 << (bit_idx % 6);
                let row = &mut pat[chunk];
                let mut rem = col;
                while rem != 0 {
                    let k = rem.trailing_zeros() as usize;
                    row[m_base + k] |= mask_bit;
                    rem &= rem - 1;
                }
                let msb = col >> 127;
                col = (col << 1) ^ (0u128.wrapping_sub(msb) & 0x87);
            }
        }
    }
    pat
}

/// Largest interpolation degree supported by [`interp_at`].
const MAX_INTERP_DEG: usize = 15;

/// Evaluate the degree-`d` polynomial with values `vals[0..=d]` on the nodes `0..=d` at `r`
/// using stack-allocated prefix/suffix products (zero heap allocations).
fn interp_at<S: Scalar>(vals: &[S], r: S) -> S {
    let d = vals.len() - 1;
    assert!(d <= MAX_INTERP_DEG, "interpolation degree {d} exceeds {MAX_INTERP_DEG}");
    let mut diffs = [S::ZERO; MAX_INTERP_DEG + 1];
    let mut cur = r;
    for slot in diffs.iter_mut().take(d + 1) {
        *slot = cur;
        cur -= S::ONE;
    }
    let mut suffix = [S::ONE; MAX_INTERP_DEG + 1];
    for i in (0..d).rev() {
        suffix[i] = suffix[i + 1] * diffs[i + 1];
    }
    let mut prefix = S::ONE;
    let mut acc = S::ZERO;
    for i in 0..=d {
        let w = <S::Base as PrimeField>::INV_FACT[i] * <S::Base as PrimeField>::INV_FACT[d - i];
        let term = (vals[i] * prefix * suffix[i]).mul_base(w);
        if (d - i) & 1 == 1 {
            acc -= term;
        } else {
            acc += term;
        }
        prefix *= diffs[i];
    }
    acc
}

#[inline]
fn pow2_s<S: Scalar>(e: usize) -> S {
    let mut v = <S::Base as PrimeField>::ONE;
    for _ in 0..e {
        v = PrimeField::double(v);
    }
    S::from_base(v)
}

/// Sparse linear accumulator `(slot, weight)` eliminating 18 dense `Vec<S>` allocations.
pub(crate) struct SparseWeights<S: Scalar> {
    pub(crate) terms: Vec<(usize, S)>,
}

impl<S: Scalar> SparseWeights<S> {
    #[inline]
    pub(crate) fn with_capacity(cap: usize) -> Self {
        Self { terms: Vec::with_capacity(cap) }
    }

    #[inline(always)]
    pub(crate) fn add(&mut self, slot: usize, weight: S) {
        if !weight.is_zero() {
            self.terms.push((slot, weight));
        }
    }

    #[inline(always)]
    fn add_slot_scalar(&mut self, weight: S, slot: usize) {
        if !weight.is_zero() {
            if S::BASE_SLOTS == 1 {
                self.terms.push((slot, weight));
            } else {
                // Match `Scalar::add_slot_weight` cleanly via a 2-slot mini array.
                let mut pair = [S::ZERO; 2];
                S::add_slot_weight(weight, 0, &mut pair);
                self.terms.push((slot, pair[0]));
                self.terms.push((slot + 1, pair[1]));
            }
        }
    }

    /// `scale · σ(x)` for the bit `x` at `bit_slot`, or for the constant `0` (`σ = 1`) at `None`.
    #[inline(always)]
    fn add_sigma(&mut self, scale: S, bit_slot: Option<usize>, one_wire: usize) {
        if !scale.is_zero() {
            self.terms.push((one_wire, scale));
            if let Some(slot) = bit_slot {
                self.terms.push((slot, -scale.double()));
            }
        }
    }

    fn dot_base(&self, x: &[S::Base]) -> S {
        let mut acc = S::wide_zero();
        for &(idx, w) in &self.terms {
            S::wide_add_prod_base(&mut acc, w, x[idx]);
        }
        S::wide_reduce(acc)
    }
}

/// Univariate-separable mask of degree `deg` per round (`deg_last` on final round) over `n` vars.
#[derive(Clone, Debug)]
pub(crate) struct DegMask<S: Scalar> {
    n: usize,
    deg: usize,
    deg_last: usize,
    m0: S,
    coeffs: Vec<Vec<S>>,
}

impl<S: Scalar> DegMask<S> {
    pub(crate) const fn scalar_count(n: usize, deg: usize, deg_last: usize) -> usize {
        1 + (n - 1) * deg + deg_last
    }

    pub(crate) fn sample(n: usize, deg: usize, deg_last: usize, rng: &mut XofRng) -> Self {
        let m0 = S::sample_rng(rng);
        let mut coeffs = Vec::with_capacity(n);
        for k in 0..n {
            let d = if k + 1 == n { deg_last } else { deg };
            coeffs.push((0..d).map(|_| S::sample_rng(rng)).collect());
        }
        Self { n, deg, deg_last, m0, coeffs }
    }

    pub(crate) fn write_into(&self, base_slot: usize, input: &mut [S::Base]) {
        let stride = S::BASE_SLOTS;
        let mut pos = base_slot;
        self.m0.write_base_slots(&mut input[pos..pos + stride]);
        pos += stride;
        for row in &self.coeffs {
            for &c in row {
                c.write_base_slots(&mut input[pos..pos + stride]);
                pos += stride;
            }
        }
    }

    pub(crate) fn hypercube_sum(&self) -> S {
        let mut s = S::ZERO;
        for row in &self.coeffs {
            for &c in row {
                s += c;
            }
        }
        pow2_s::<S>(self.n) * self.m0 + pow2_s::<S>(self.n - 1) * s
    }

    #[cfg(debug_assertions)]
    fn eval(&self, pt: &[S]) -> S {
        let mut acc = self.m0;
        for (&x, row) in pt.iter().zip(self.coeffs.iter()) {
            let mut xp = x;
            for &c in row {
                acc += c * xp;
                xp *= x;
            }
        }
        acc
    }

    pub(crate) fn add_sum_weights_sparse(
        n: usize,
        deg: usize,
        deg_last: usize,
        base_slot: usize,
        scale: S,
        out: &mut SparseWeights<S>,
    ) {
        let stride = S::BASE_SLOTS;
        let mut pos = base_slot;
        out.add_slot_scalar(scale * pow2_s::<S>(n), pos);
        pos += stride;
        let pnm1 = scale * pow2_s::<S>(n - 1);
        for k in 0..n {
            let d = if k + 1 == n { deg_last } else { deg };
            for _ in 0..d {
                out.add_slot_scalar(pnm1, pos);
                pos += stride;
            }
        }
    }

    pub(crate) fn add_eval_weights_sparse(
        pt: &[S],
        deg: usize,
        deg_last: usize,
        base_slot: usize,
        scale: S,
        out: &mut SparseWeights<S>,
    ) {
        let n = pt.len();
        let stride = S::BASE_SLOTS;
        let mut pos = base_slot;
        out.add_slot_scalar(scale, pos);
        pos += stride;
        for (k, &x) in pt.iter().enumerate() {
            let d = if k + 1 == n { deg_last } else { deg };
            let mut xp = x;
            for _ in 0..d {
                out.add_slot_scalar(scale * xp, pos);
                pos += stride;
                xp *= x;
            }
        }
    }
}

/// Layout of all `MacLink` GKR mask scalars inside committed `V_D` starting at `base_slot`.
#[derive(Clone, Debug)]
pub struct MacLinkMaskLayout {
    pub base_slot: usize,
    pub total_base_slots: usize,
    /// `2^g` groups of linked bits.
    pub g: usize,
    /// `3 + g / 2` quartic layers `(mask_slot, child_rand_slot)` for `n = 9, 11, .., 13 + g`.
    pub quartic: Vec<(usize, usize)>,
    /// Cubic leaf split `n = 15 + g` (`L_0[m, c] = l0_a * l0_b * l0_c`, deg 4 / deg_last 7, 3 rand).
    pub leaf_mask: usize,
    pub leaf_rand: usize,
    /// Chunk reductions `(mask_slot, n, rand_slot)` for `T6` (`n = 13 + g`), `T3` (`10 + g`),
    /// `T2` (`8 + g`).
    pub chunks: [(usize, usize, usize); 3],
    /// The mask bits' layer `(mask_slot, rand_slot)`, `n = 9`.
    pub bits: (usize, usize),
}

impl MacLinkMaskLayout {
    /// The quartic layers' variable counts, top first.
    pub fn quartic_ns(g: usize) -> Vec<usize> {
        (0..3 + g / 2).map(|k| 9 + 2 * k).collect()
    }

    pub fn compute<S: Scalar>(base_slot: usize, g: usize) -> Self {
        let stride = S::BASE_SLOTS;
        let mut cur = base_slot;
        let mut alloc = |scalars: usize| -> usize {
            let s = cur;
            cur += scalars * stride;
            s
        };
        let mut quartic = Vec::new();
        for n in Self::quartic_ns(g) {
            let m_slot = alloc(DegMask::<S>::scalar_count(n, 5, 9));
            let r_slot = alloc(4);
            quartic.push((m_slot, r_slot));
        }
        let leaf_mask = alloc(DegMask::<S>::scalar_count(15 + g, 4, 7));
        let leaf_rand = alloc(3);
        let mut chunks = [(0usize, 0usize, 0usize); 3];
        for (idx, &n) in [13 + g, 10 + g, 8 + g].iter().enumerate() {
            let m_slot = alloc(DegMask::<S>::scalar_count(n, 3, 5));
            let r_slot = alloc(2);
            chunks[idx] = (m_slot, n, r_slot);
        }
        let bits_mask = alloc(DegMask::<S>::scalar_count(BITS_VARS, 3, 5));
        let bits = (bits_mask, alloc(2));
        Self {
            base_slot,
            total_base_slots: cur - base_slot,
            g,
            quartic,
            leaf_mask,
            leaf_rand,
            chunks,
            bits,
        }
    }
}

/// Variables of the mask bits' layer: `384` bits padded to `512`.
const BITS_VARS: usize = 9;

/// Sampled `MacLink` masks written into `V_D` before `CircleBaseFold::commit`.
pub struct MacLinkMasks<S: Scalar> {
    pub layout: MacLinkMaskLayout,
    quartic_m: Vec<DegMask<S>>,
    quartic_r: Vec<[S; 4]>,
    leaf_m: DegMask<S>,
    leaf_r: [S; 3],
    chunk_m: [DegMask<S>; 3],
    chunk_r: [[S; 2]; 3],
    bits_m: DegMask<S>,
    bits_r: [S; 2],
}

impl<S: Scalar> MacLinkMasks<S> {
    pub fn sample_and_write(base_slot: usize, g: usize, input: &mut [S::Base], rng: &mut XofRng) -> Result<Self, MacLinkError> {
        let layout = MacLinkMaskLayout::compute::<S>(base_slot, g);
        if base_slot + layout.total_base_slots > input.len() {
            return Err(MacLinkError::MaskBudget);
        }
        let stride = S::BASE_SLOTS;
        let qm: Vec<DegMask<S>> = MacLinkMaskLayout::quartic_ns(g)
            .into_iter()
            .enumerate()
            .map(|(i, n)| {
                let m = DegMask::sample(n, 5, 9, rng);
                m.write_into(layout.quartic[i].0, input);
                m
            })
            .collect();
        let qr: Vec<[S; 4]> = (0..layout.quartic.len())
            .map(|i| {
                let r: [S; 4] = core::array::from_fn(|_| S::sample_rng(rng));
                let rs = layout.quartic[i].1;
                for (k, &rv) in r.iter().enumerate() {
                    rv.write_base_slots(&mut input[rs + k * stride..rs + (k + 1) * stride]);
                }
                r
            })
            .collect();
        let leaf_m = DegMask::sample(15 + g, 4, 7, rng);
        leaf_m.write_into(layout.leaf_mask, input);
        let leaf_r: [S; 3] = core::array::from_fn(|_| S::sample_rng(rng));
        for (k, &rv) in leaf_r.iter().enumerate() {
            rv.write_base_slots(&mut input[layout.leaf_rand + k * stride..layout.leaf_rand + (k + 1) * stride]);
        }
        let cm: Vec<DegMask<S>> = layout
            .chunks
            .iter()
            .map(|&(m_slot, n, _)| {
                let m = DegMask::sample(n, 3, 5, rng);
                m.write_into(m_slot, input);
                m
            })
            .collect();
        let cr: Vec<[S; 2]> = layout
            .chunks
            .iter()
            .map(|&(_, _, r_slot)| {
                let r: [S; 2] = core::array::from_fn(|_| S::sample_rng(rng));
                for (k, &rv) in r.iter().enumerate() {
                    rv.write_base_slots(&mut input[r_slot + k * stride..r_slot + (k + 1) * stride]);
                }
                r
            })
            .collect();
        let bits_m = DegMask::sample(BITS_VARS, 3, 5, rng);
        bits_m.write_into(layout.bits.0, input);
        let bits_r: [S; 2] = core::array::from_fn(|_| S::sample_rng(rng));
        for (k, &rv) in bits_r.iter().enumerate() {
            rv.write_base_slots(&mut input[layout.bits.1 + k * stride..layout.bits.1 + (k + 1) * stride]);
        }
        Ok(Self {
            layout,
            quartic_m: qm,
            quartic_r: qr,
            leaf_m,
            leaf_r,
            chunk_m: cm.try_into().ok().unwrap(),
            chunk_r: cr.try_into().ok().unwrap(),
            bits_m,
            bits_r,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MacLinkError {
    MaskBudget,
    MacMismatch,
    Shape,
    Sumcheck,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaskedRoundPoly<S: Scalar> {
    pub p0: S,
    pub high: Vec<S>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProductLayerProof<S: Scalar, const K: usize> {
    pub s_mask: S,
    pub rounds: Vec<MaskedRoundPoly<S>>,
    pub children: [S; K],
}

/// Complete Zero-Knowledge 3-Rep `GF(2^128)` `MacLink` proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MacLinkProof<S: Scalar> {
    /// `3 + g / 2` quartic layers, top first.
    pub quartic: Vec<ProductLayerProof<S, 4>>,
    pub leaf: ProductLayerProof<S, 3>,
    pub t6: ProductLayerProof<S, 2>,
    pub t3: ProductLayerProof<S, 2>,
    pub t2: ProductLayerProof<S, 2>,
    /// The mask bits are bits.
    pub bits: ProductLayerProof<S, 2>,
}

impl<S: Scalar> MacLinkProof<S> {
    pub(crate) fn write_layer<const K: usize>(lp: &ProductLayerProof<S, K>, out: &mut Vec<u8>) {
        lp.s_mask.append_bytes(out);
        out.push(lp.rounds.len() as u8);
        for r in &lp.rounds {
            out.push(r.high.len() as u8);
            r.p0.append_bytes(out);
            for h in &r.high {
                h.append_bytes(out);
            }
        }
        for c in &lp.children {
            c.append_bytes(out);
        }
    }

    pub(crate) fn read_layer<const K: usize>(
        input: &mut &[u8],
        expected_n: usize,
        deg: usize,
        deg_last: usize,
    ) -> Option<ProductLayerProof<S, K>> {
        let s_mask = S::read_bytes(input)?;
        if input.is_empty() {
            return None;
        }
        let n = input[0] as usize;
        *input = &input[1..];
        if n != expected_n {
            return None;
        }
        let mut rounds = Vec::with_capacity(n);
        for k in 0..n {
            if input.is_empty() {
                return None;
            }
            let d = if k + 1 == n { deg_last } else { deg };
            let hlen = input[0] as usize;
            *input = &input[1..];
            if hlen != d - 1 {
                return None;
            }
            let p0 = S::read_bytes(input)?;
            let mut high = Vec::with_capacity(hlen);
            for _ in 0..hlen {
                high.push(S::read_bytes(input)?);
            }
            rounds.push(MaskedRoundPoly { p0, high });
        }
        let mut children = [S::ZERO; K];
        for slot in &mut children {
            *slot = S::read_bytes(input)?;
        }
        Some(ProductLayerProof { s_mask, rounds, children })
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        for q in &self.quartic {
            Self::write_layer(q, &mut out);
        }
        Self::write_layer(&self.leaf, &mut out);
        Self::write_layer(&self.t6, &mut out);
        Self::write_layer(&self.t3, &mut out);
        Self::write_layer(&self.t2, &mut out);
        Self::write_layer(&self.bits, &mut out);
        out
    }

    /// Read a proof for `2^g` groups.
    pub fn read_bytes(input: &mut &[u8], g: usize) -> Option<Self> {
        let quartic = MacLinkMaskLayout::quartic_ns(g)
            .into_iter()
            .map(|n| Self::read_layer::<4>(input, n, 5, 9))
            .collect::<Option<Vec<_>>>()?;
        let leaf = Self::read_layer::<3>(input, 15 + g, 4, 7)?;
        let t6 = Self::read_layer::<2>(input, 13 + g, 3, 5)?;
        let t3 = Self::read_layer::<2>(input, 10 + g, 3, 5)?;
        let t2 = Self::read_layer::<2>(input, 8 + g, 3, 5)?;
        let bits = Self::read_layer::<2>(input, BITS_VARS, 3, 5)?;
        Some(Self { quartic, leaf, t6, t3, t2, bits })
    }
}

/// Scale `v` by a small signed integer `c` (used in Round-0 bucket epilogue).
#[inline(always)]
fn scale_small_i64<S: Scalar>(v: S, c: i64) -> S {
    match c {
        0 => S::ZERO,
        1 => v,
        -1 => -v,
        2 => v.double(),
        -2 => -v.double(),
        3 => v.double() + v,
        -3 => -(v.double() + v),
        _ if c > 0 => v.mul_base(<S::Base as PrimeField>::from_u64(c as u64)),
        _ => -v.mul_base(<S::Base as PrimeField>::from_u64((-c) as u64)),
    }
}

/// Masked product sumcheck over `K` sign-bit (`0 => +1, 1 => -1`) columns:
/// * **Round 0:** zero-multiplication `2^(2K)`-bucket accumulation + 4-entry LUT column fold!
/// * **Rounds 1..n:** stack accumulators with lazy `WideAcc` + in-place folding.
/// * Returns `(rounds, challenges, final_sc, children, w_eval)` directly (avoiding a separate
///   `mle_eval_scalar(&w_tbl, &r_ch)` sweep!).
pub(crate) fn prove_prod_sumcheck_signs<S: Scalar, const K: usize, const B: usize>(
    mut w_tbl: Vec<S>,
    sign_cols: [&[u8]; K],
    rand: [S; K],
    mask: &DegMask<S>,
    mut claim: S,
    label: &[u8],
    t: &mut Transcript,
) -> Result<(Vec<MaskedRoundPoly<S>>, Vec<S>, S, [S; K], S), MacLinkError> {
    let n = mask.n;
    let deg = K + 1;
    let deg_last = 2 * K + 1;
    debug_assert_eq!(mask.deg, deg);
    debug_assert_eq!(mask.deg_last, deg_last);
    debug_assert_eq!(B, 1usize << (2 * K));
    debug_assert!(n >= 2);

    let mut suffix = vec![S::ZERO; n];
    for k in (0..n).rev() {
        if k == n - 1 {
            suffix[k] = S::ZERO;
        } else {
            let mut s = S::ZERO;
            for &c in &mask.coeffs[k + 1] {
                s += c;
            }
            suffix[k] = suffix[k + 1] + s;
        }
    }

    let mut prefix_m = mask.m0;
    let mut rounds = Vec::with_capacity(n);
    let mut challenges = Vec::with_capacity(n);

    let add_mask_evals = |k: usize, d: usize, prefix_m: S, evals: &mut [S]| {
        let rem = n - 1 - k;
        let scale = pow2_s::<S>(rem);
        let m_const = scale * prefix_m + if rem > 0 { pow2_s::<S>(rem - 1) * suffix[k] } else { S::ZERO };
        for pt in 0..=d {
            let x = S::from_base(<S::Base as PrimeField>::from_u64(pt as u64));
            let mut mv = m_const;
            let mut xp = x;
            for &c in &mask.coeffs[k] {
                mv += scale * c * xp;
                xp *= x;
            }
            evals[pt] = mv;
        }
    };

    // ---- Round 0: Zero-mul 2^(2K)-bucket accumulation + 4-entry LUT fold ----
    let mut cols: [Vec<S>; K] = {
        let d = deg;
        let mut evals = [S::ZERO; 10];
        add_mask_evals(0, d, prefix_m, &mut evals[..=d]);

        let pairs = w_tbl.len() / 2;
        let mut sum_w0 = [S::ZERO; B];
        let mut sum_w1 = [S::ZERO; B];
        for i in 0..pairs {
            let i0 = 2 * i;
            let i1 = i0 + 1;
            let mut pat = 0usize;
            for j in 0..K {
                let bits = ((sign_cols[j][i0] as usize) << 1) | (sign_cols[j][i1] as usize);
                pat |= bits << (2 * j);
            }
            sum_w0[pat] += w_tbl[i0];
            sum_w1[pat] += w_tbl[i1];
        }

        for pat in 0..B {
            let sw0 = sum_w0[pat];
            let sw1 = sum_w1[pat];
            if sw0.is_zero() && sw1.is_zero() {
                continue;
            }
            let dw = sw1 - sw0;
            let mut wx = sw0;
            for pt in 0..=d {
                let x_i = pt as i64;
                let mut prod: i64 = 1;
                for j in 0..K {
                    let bits = (pat >> (2 * j)) & 3;
                    let cj = match bits {
                        0 => 1,             // (+1, +1) -> +1
                        1 => 1 - 2 * x_i,   // (+1, -1) -> 1 - 2x
                        2 => 2 * x_i - 1,   // (-1, +1) -> 2x - 1
                        _ => -1,            // (-1, -1) -> -1
                    };
                    prod *= cj;
                }
                evals[pt] += scale_small_i64(wx, prod);
                wx += dw;
            }
        }

        if evals[0] + evals[1] != claim {
            return Err(MacLinkError::Sumcheck);
        }
        let mut msg = [S::ZERO; 10];
        msg[0] = evals[0];
        msg[1..d].copy_from_slice(&evals[2..=d]);
        S::absorb_slice(t, label, &msg[..d]);
        let r0 = S::sample_transcript(t);
        rounds.push(MaskedRoundPoly { p0: evals[0], high: evals[2..=d].to_vec() });
        challenges.push(r0);
        claim = interp_at(&evals[..=d], r0);

        let mut rp = r0;
        for &c in &mask.coeffs[0] {
            prefix_m += c * rp;
            rp *= r0;
        }

        // Fold `w_tbl` in-place, and build `cols[0..K]` via 4-entry LUT (ZERO field muls!).
        fold_scalar_in_place(&mut w_tbl, r0);
        let two_r0 = r0.double();
        let lut = [S::ONE, S::ONE - two_r0, two_r0 - S::ONE, -S::ONE];
        core::array::from_fn(|j| {
            let sc = sign_cols[j];
            let mut v = Vec::with_capacity(pairs);
            for i in 0..pairs {
                let code = ((sc[2 * i] as usize) << 1) | (sc[2 * i + 1] as usize);
                v.push(lut[code]);
            }
            v
        })
    };

    // ---- Rounds 1..n-1: stack WideAcc + in-place folding ----
    let mut finals = [S::ZERO; K];
    let mut w_eval = S::ZERO;
    for k in 1..n {
        let d = if k + 1 == n { deg_last } else { deg };
        let mut evals = [S::ZERO; 10];
        add_mask_evals(k, d, prefix_m, &mut evals[..=d]);

        let pairs = w_tbl.len() / 2;
        if k + 1 < n {
            let sums = par::fold_range(
                pairs,
                PAR_MIN_PAIRS,
                || [S::wide_zero(); 10],
                |mut acc, i| {
                    let i0 = 2 * i;
                    let i1 = i0 + 1;
                    let (w0, w1) = (w_tbl[i0], w_tbl[i1]);
                    let dw = w1 - w0;
                    let mut c0 = [S::ZERO; K];
                    let mut dc = [S::ZERO; K];
                    for j in 0..K {
                        c0[j] = cols[j][i0];
                        dc[j] = cols[j][i1] - c0[j];
                    }
                    // Fast path for `L_0` (`K == 3`): 15/16 of early-round pairs have `l0_c == 1` identically!
                    let last_is_one = K == 3 && c0[K - 1] == S::ONE && dc[K - 1].is_zero();
                    let mut wx = w0;
                    let mut cx = c0;
                    for pt in 0..=d {
                        let prod_c = if K == 2 {
                            cx[0] * cx[1]
                        } else if K == 3 {
                            let p01 = cx[0] * cx[1];
                            if last_is_one { p01 } else { p01 * cx[2] }
                        } else {
                            (cx[0] * cx[1]) * (cx[2] * cx[3])
                        };
                        S::wide_add_prod(&mut acc[pt], wx, prod_c);
                        wx += dw;
                        for j in 0..K {
                            cx[j] += dc[j];
                        }
                    }
                    acc
                },
                |mut a, b| {
                    for pt in 0..=d {
                        S::wide_merge(&mut a[pt], &b[pt]);
                    }
                    a
                },
            );
            for pt in 0..=d {
                evals[pt] += S::wide_reduce(sums[pt]);
            }
        } else {
            debug_assert_eq!(pairs, 1);
            let (w0, w1) = (w_tbl[0], w_tbl[1]);
            let dw = w1 - w0;
            for pt in 0..=d {
                let x = S::from_base(<S::Base as PrimeField>::from_u64(pt as u64));
                let zx = x * (S::ONE - x);
                let mut prod = w0 + x * dw;
                for j in 0..K {
                    let cj = cols[j][0] + x * (cols[j][1] - cols[j][0]) + zx * rand[j];
                    prod *= cj;
                }
                evals[pt] += prod;
            }
        }

        if evals[0] + evals[1] != claim {
            return Err(MacLinkError::Sumcheck);
        }
        let mut msg = [S::ZERO; 10];
        msg[0] = evals[0];
        msg[1..d].copy_from_slice(&evals[2..=d]);
        S::absorb_slice(t, label, &msg[..d]);
        let r = S::sample_transcript(t);
        rounds.push(MaskedRoundPoly { p0: evals[0], high: evals[2..=d].to_vec() });
        challenges.push(r);
        claim = interp_at(&evals[..=d], r);

        let mut rp = r;
        for &c in &mask.coeffs[k] {
            prefix_m += c * rp;
            rp *= r;
        }
        if k + 1 < n {
            fold_scalar_in_place(&mut w_tbl, r);
            for j in 0..K {
                fold_scalar_in_place(&mut cols[j], r);
            }
        } else {
            let zr = r * (S::ONE - r);
            for j in 0..K {
                finals[j] = cols[j][0] + r * (cols[j][1] - cols[j][0]) + zr * rand[j];
            }
            w_eval = w_tbl[0] + r * (w_tbl[1] - w_tbl[0]);
        }
    }

    Ok((rounds, challenges, claim, finals, w_eval))
}

pub(crate) fn verify_prod_sumcheck<S: Scalar>(
    rounds: &[MaskedRoundPoly<S>],
    n: usize,
    deg: usize,
    deg_last: usize,
    mut claim: S,
    label: &[u8],
    t: &mut Transcript,
) -> Result<(Vec<S>, S), MacLinkError> {
    if rounds.len() != n {
        return Err(MacLinkError::Shape);
    }
    let mut challenges = Vec::with_capacity(n);
    for (k, rp) in rounds.iter().enumerate() {
        let d = if k + 1 == n { deg_last } else { deg };
        if rp.high.len() != d - 1 {
            return Err(MacLinkError::Shape);
        }
        let mut msg = [S::ZERO; 10];
        msg[0] = rp.p0;
        msg[1..d].copy_from_slice(&rp.high);
        S::absorb_slice(t, label, &msg[..d]);
        let r = S::sample_transcript(t);
        let mut evals = [S::ZERO; 11];
        evals[0] = rp.p0;
        evals[1] = claim - rp.p0;
        evals[2..=d].copy_from_slice(&rp.high);
        claim = interp_at(&evals[..=d], r);
        challenges.push(r);
    }
    Ok((challenges, claim))
}

/// Linear weights & target scalar produced by `MacLink` to merge into the single `CircleBaseFold`
/// linear claim on `V_D`.
pub struct MacLinkLinearClaim<S: Scalar> {
    pub form: LinearForm<S>,
    pub claim: S,
}

#[derive(Clone, Debug)]
pub struct MacLinkWitnessSlots {
    /// The committed slot of each of the `768 · 2^g` positions of the linked string, in MAC order
    /// (for the passkey `qx || qy || e`, each least significant bit first); `None` is a constant
    /// zero past the linked bits.
    pub x_slots: Vec<Option<usize>>,
    /// 384 consecutive mask bits `b`.
    pub b_bits_start: usize,
    pub one_wire: usize,
    pub mask_base_slot: usize,
    pub input_len: usize,
}

impl MacLinkWitnessSlots {
    /// `2^g` groups: the string's length must be `768 · 4^k`.
    pub fn g(&self) -> Option<usize> {
        let g = shape_g(self.x_slots.len());
        (self.x_slots.len() == SHARED_BITS << g).then_some(g)
    }
}

/// Decompose `alpha_6 * T6_left~(r_t6) + beta_6 * T6_right~(r_t6)` into exact sparse linear weights
/// on `V_D` (`x_bits`, `one_wire`), `T2_prod` (`256`), and `T3_prod` (`1024`).
fn decompose_t6_children<S: Scalar>(
    r_t6: &[S],
    alpha_6: S,
    beta_6: S,
    slots: &MacLinkWitnessSlots,
) -> (SparseWeights<S>, Vec<S>, Vec<S>) {
    let g = r_t6.len() - 13;
    let eq_p_lo = eq_table(&r_t6[0..3]); // len 8
    let eq_p_hi = eq_table(&r_t6[3..6]); // len 8
    let eq_c = eq_table(&r_t6[6..]); // len 128 · 2^g

    let mut w_vd = SparseWeights::with_capacity(1600 << g);
    let mut w_t2 = vec![S::ZERO; 256 << g];
    let mut w_t3 = vec![S::ZERO; 1024 << g];

    for c in 0..NUM_CHUNKS_6 << g {
        let ec = eq_c[c];
        let h_lo = 2 * c;
        let a_ec = alpha_6 * ec;
        w_vd.add(slots.one_wire, a_ec * eq_p_lo[0]);
        w_vd.add_sigma(a_ec * eq_p_lo[1], slots.x_slots[3 * h_lo], slots.one_wire);
        w_vd.add_sigma(a_ec * eq_p_lo[2], slots.x_slots[3 * h_lo + 1], slots.one_wire);
        w_t2[h_lo] += a_ec * eq_p_lo[3];
        w_vd.add_sigma(a_ec * eq_p_lo[4], slots.x_slots[3 * h_lo + 2], slots.one_wire);
        w_t3[h_lo << 2] += a_ec * eq_p_lo[5];
        w_t3[(h_lo << 2) + 1] += a_ec * eq_p_lo[6];
        w_t3[(h_lo << 2) + 2] += a_ec * eq_p_lo[7];

        let h_hi = 2 * c + 1;
        let b_ec = beta_6 * ec;
        w_vd.add(slots.one_wire, b_ec * eq_p_hi[0]);
        w_vd.add_sigma(b_ec * eq_p_hi[1], slots.x_slots[3 * h_hi], slots.one_wire);
        w_vd.add_sigma(b_ec * eq_p_hi[2], slots.x_slots[3 * h_hi + 1], slots.one_wire);
        w_t2[h_hi] += b_ec * eq_p_hi[3];
        w_vd.add_sigma(b_ec * eq_p_hi[4], slots.x_slots[3 * h_hi + 2], slots.one_wire);
        w_t3[h_hi << 2] += b_ec * eq_p_hi[5];
        w_t3[(h_hi << 2) + 1] += b_ec * eq_p_hi[6];
        w_t3[(h_hi << 2) + 2] += b_ec * eq_p_hi[7];
    }
    (w_vd, w_t2, w_t3)
}

/// Decompose `T3_left~(r_t3)` and `T3_right~(r_t3)` (`10 + g` vars: low 2 = `t in 0..4`, high
/// `8 + g` = `h in 0..256 · 2^g`).
fn decompose_t3_children<S: Scalar>(
    r_t3: &[S],
    slots: &MacLinkWitnessSlots,
) -> (SparseWeights<S>, Vec<S>, SparseWeights<S>) {
    let eq_t = eq_table(&r_t3[0..2]); // len 4
    let eq_h = eq_table(&r_t3[2..]); // len 256 · 2^g
    let hs = eq_h.len();
    let mut w_vd_left = SparseWeights::with_capacity(6 * hs);
    let mut w_t2_left = vec![S::ZERO; hs];
    let mut w_vd_right = SparseWeights::with_capacity(4 * hs);
    let s2_weight = eq_t[0] + eq_t[1] + eq_t[2];
    for h in 0..hs {
        let eh = eq_h[h];
        w_vd_left.add_sigma(eh * eq_t[0], slots.x_slots[3 * h], slots.one_wire);
        w_vd_left.add_sigma(eh * eq_t[1], slots.x_slots[3 * h + 1], slots.one_wire);
        w_t2_left[h] += eh * eq_t[2];
        w_vd_left.add(slots.one_wire, eh * eq_t[3]);
        w_vd_right.add_sigma(eh * s2_weight, slots.x_slots[3 * h + 2], slots.one_wire);
        w_vd_right.add(slots.one_wire, eh * eq_t[3]);
    }
    (w_vd_left, w_t2_left, w_vd_right)
}

/// Decompose `T2_left~(r_t2)` (`s0`) and `T2_right~(r_t2)` (`s1`) (`8 + g` vars: `h in 0..256 · 2^g`).
fn decompose_t2_children<S: Scalar>(
    r_t2: &[S],
    slots: &MacLinkWitnessSlots,
) -> (SparseWeights<S>, SparseWeights<S>) {
    let eq_h = eq_table(r_t2);
    let mut w_l = SparseWeights::with_capacity(2 * eq_h.len() + 8);
    let mut w_r = SparseWeights::with_capacity(2 * eq_h.len() + 8);
    for h in 0..eq_h.len() {
        let eh = eq_h[h];
        w_l.add_sigma(eh, slots.x_slots[3 * h], slots.one_wire);
        w_r.add_sigma(eh, slots.x_slots[3 * h + 1], slots.one_wire);
    }
    (w_l, w_r)
}

/// Dot product of `w: &[S]` against a sign-bit slice (`0 => +1, 1 => -1`), ZERO field muls!
fn dot_signs<S: Scalar>(w: &[S], signs: &[u8]) -> S {
    let mut acc = S::ZERO;
    for (&wi, &sb) in w.iter().zip(signs.iter()) {
        if sb == 0 {
            acc += wi;
        } else {
            acc -= wi;
        }
    }
    acc
}

/// Factored `8,192 · 2^g`-element `T6` weight builder (6× fewer muls by factoring `eq_c[c]` out of
/// the `m = 0..384` accumulation loop).
fn build_t6_weights_factored<S: Scalar>(
    pat_by_chunk: &[[u8; MAC_BITS]],
    r_leaf: &[S],
    alpha_ab: S,
    beta_ab: S,
) -> (Vec<S>, S) {
    let g = r_leaf.len() - 15;
    let eq_c = eq_table(&r_leaf[0..6 + g]); // len 64 · 2^g
    let eq_m = eq_table(&r_leaf[6 + g..]); // len 512
    let mut w_t6 = vec![S::ZERO; 8192 << g];

    for chunk in 0..NUM_CHUNKS_6 << g {
        let scale = if (chunk & 1) == 0 { alpha_ab } else { beta_ab } * eq_c[chunk >> 1];
        let pat_col = &pat_by_chunk[chunk];
        let dst = &mut w_t6[chunk * 64..(chunk + 1) * 64];
        for m in 0..MAC_BITS {
            dst[pat_col[m] as usize] += eq_m[m];
        }
        for slot in dst.iter_mut() {
            if !slot.is_zero() {
                *slot *= scale;
            }
        }
    }

    let mut pad_m_sum = S::ZERO;
    for &em in &eq_m[MAC_BITS..512] {
        pad_m_sum += em;
    }
    let const_off = (alpha_ab + beta_ab) * pad_m_sum;
    (w_t6, const_off)
}

/// Direct verifier evaluation of `mle_eval_scalar(&w_t6, &r_t6)` without materializing `w_t6`
/// (7× fewer muls and 64× fewer Montgomery reductions via stack L1 buckets + `WideAcc`).
fn eval_t6_weights_direct<S: Scalar>(
    pat_by_chunk: &[[u8; MAC_BITS]],
    r_leaf: &[S],
    alpha_ab: S,
    beta_ab: S,
    r_t6: &[S],
) -> S {
    let g = r_leaf.len() - 15;
    let eq_c = eq_table(&r_leaf[0..6 + g]); // len 64 · 2^g
    let eq_m = eq_table(&r_leaf[6 + g..]); // len 512
    let eq_p = eq_table(&r_t6[0..6]); // len 64
    let eq_chunk = eq_table(&r_t6[6..]); // len 128 · 2^g

    let mut total = S::wide_zero();
    let mut bucket = [S::ZERO; 64];
    for chunk in 0..NUM_CHUNKS_6 << g {
        bucket.fill(S::ZERO);
        let pat_col = &pat_by_chunk[chunk];
        for m in 0..MAC_BITS {
            bucket[pat_col[m] as usize] += eq_m[m];
        }
        let mut inner = S::wide_zero();
        for p in 0..64 {
            if !bucket[p].is_zero() {
                S::wide_add_prod(&mut inner, bucket[p], eq_p[p]);
            }
        }
        let scale = (if (chunk & 1) == 0 { alpha_ab } else { beta_ab } * eq_c[chunk >> 1]) * eq_chunk[chunk];
        S::wide_add_prod(&mut total, scale, S::wide_reduce(inner));
    }
    S::wide_reduce(total)
}

fn t6_const_offset<S: Scalar>(r_leaf: &[S], alpha_ab: S, beta_ab: S) -> S {
    let eq_m = eq_table(&r_leaf[r_leaf.len() - 9..]);
    let mut pad_m_sum = S::ZERO;
    for &em in &eq_m[MAC_BITS..512] {
        pad_m_sum += em;
    }
    (alpha_ab + beta_ab) * pad_m_sum
}

/// `1 - 2 f Σ_m eq_m[m] b_m` as sparse linear weights on `V_D`: the extension of a table holding
/// `σ(b_m)` where `f` weighs it and `+1` elsewhere.
fn mask_sign_weights<S: Scalar>(eq_m: &[S], f: S, slots: &MacLinkWitnessSlots) -> SparseWeights<S> {
    let mut w = SparseWeights::with_capacity(MAC_BITS + 4);
    w.add(slots.one_wire, S::ONE);
    let neg_two_f = -f.double();
    for m in 0..MAC_BITS {
        w.add(slots.b_bits_start + m, neg_two_f * eq_m[m]);
    }
    w
}

/// Build `l0_c~(r_leaf)` sparse linear weights on `V_D`.
fn build_l0c_weights_sparse<S: Scalar>(r_leaf: &[S], slots: &MacLinkWitnessSlots) -> SparseWeights<S> {
    let k = r_leaf.len() - 9;
    let eq_c0 = r_leaf[0..k].iter().fold(S::ONE, |acc, &r| acc * (S::ONE - r));
    mask_sign_weights(&eq_table(&r_leaf[k..]), eq_c0, slots)
}

/// The mask bits' layer after its sum-check at `r`: the mask's evaluation and each child's
/// `σ(b)~(r) + z rand_j` (`z = r_8 (1 - r_8)`).
fn bits_layer_eqs<S: Scalar>(
    r: &[S],
    w_eval: S,
    final_sc: S,
    children: &[S; 2],
    layout: &MacLinkMaskLayout,
    slots: &MacLinkWitnessSlots,
    eqs: &mut Vec<SparseLinearEq<S>>,
) {
    let (m_slot, r_slot) = layout.bits;
    let mut w_ev = SparseWeights::with_capacity(40);
    DegMask::<S>::add_eval_weights_sparse(r, 3, 5, m_slot, S::ONE, &mut w_ev);
    eqs.push(SparseLinearEq { weights: w_ev, target: final_sc - w_eval * children[0] * children[1] });
    let z = r[BITS_VARS - 1] * (S::ONE - r[BITS_VARS - 1]);
    let eq_m = eq_table(r);
    for (j, coeffs) in [[z, S::ZERO], [S::ZERO, z]].iter().enumerate() {
        let mut w = mask_sign_weights(&eq_m, S::ONE, slots);
        add_rand_weights_sparse(r_slot, coeffs, S::ONE, &mut w);
        eqs.push(SparseLinearEq { weights: w, target: children[j] });
    }
}

pub(crate) struct SparseLinearEq<S: Scalar> {
    pub(crate) weights: SparseWeights<S>,
    pub(crate) target: S,
}

pub(crate) fn add_rand_weights_sparse<S: Scalar>(
    r_slot: usize,
    coeffs: &[S],
    scale: S,
    out: &mut SparseWeights<S>,
) {
    let stride = S::BASE_SLOTS;
    for (k, &c) in coeffs.iter().enumerate() {
        out.add_slot_scalar(scale * c, r_slot + k * stride);
    }
}

/// Prove 3-rep `GF(2^128)` `MacLink` in zero knowledge against committed `V_D`.
pub fn prove_mac_link<S: Scalar>(
    slots: &MacLinkWitnessSlots,
    input: &[S::Base],
    challenges_a: &[Vec<u128>; REPS],
    macs: &[u128; REPS],
    masks: &MacLinkMasks<S>,
    t: &mut Transcript,
) -> Result<(MacLinkProof<S>, MacLinkLinearClaim<S>), MacLinkError> {
    let g = slots.g().ok_or(MacLinkError::Shape)?;
    if masks.layout.g != g || challenges_a.iter().any(|a| a.len() != BLOCKS << g) {
        return Err(MacLinkError::Shape);
    }
    let chunks = NUM_CHUNKS_6 << g;
    let leaves = NUM_LEAVES << g;
    let hs = 256usize << g;
    let pat_by_chunk = build_patterns_by_chunk(challenges_a);

    // Extract boolean witness bits (`0 => +1`, `1 => -1`), validating booleanity strictly.
    let mut x_bits = vec![0u8; SHARED_BITS << g];
    for (i, xs) in slots.x_slots.iter().enumerate() {
        let Some(xs) = *xs else { continue };
        let v = input[xs];
        if PrimeField::is_zero(v) {
            x_bits[i] = 0;
        } else if v == <S::Base as PrimeField>::ONE {
            x_bits[i] = 1;
        } else {
            return Err(MacLinkError::MacMismatch);
        }
    }
    let mut b_bits = [0u8; MAC_BITS];
    for m in 0..MAC_BITS {
        let v = input[slots.b_bits_start + m];
        if PrimeField::is_zero(v) {
            b_bits[m] = 0;
        } else if v == <S::Base as PrimeField>::ONE {
            b_bits[m] = 1;
        } else {
            return Err(MacLinkError::MacMismatch);
        }
    }

    // 6-bit Four-Russians chunk parity tables (`0 => +1`, `1 => -1`, ZERO field muls!).
    let mut t6_signs = vec![[0u8; 64]; chunks];
    for c in 0..chunks {
        let s: [u8; 6] = core::array::from_fn(|b| x_bits[6 * c + b]);
        t6_signs[c][0] = 0;
        for p in 1usize..64 {
            let low = p.trailing_zeros() as usize;
            t6_signs[c][p] = t6_signs[c][p & (p - 1)] ^ s[low];
        }
    }

    // Leaf sign tables `L_0[m, c]` (`index = (m << (6 + g)) | c`): `l0_a ^ l0_b ^ l0_c`.
    let mut l0_a = vec![0u8; 512 * leaves];
    let mut l0_b = vec![0u8; 512 * leaves];
    let mut l0_c = vec![0u8; 512 * leaves];
    let mut l0 = vec![0u8; 512 * leaves];
    for c in 0..leaves {
        let pat_even = &pat_by_chunk[2 * c];
        let pat_odd = &pat_by_chunk[2 * c + 1];
        let t6_even = &t6_signs[2 * c];
        let t6_odd = &t6_signs[2 * c + 1];
        for m in 0..MAC_BITS {
            let idx = (m << (6 + g)) | c;
            let va = t6_even[pat_even[m] as usize];
            let vb = t6_odd[pat_odd[m] as usize];
            let vc = if c == 0 { b_bits[m] } else { 0 };
            l0_a[idx] = va;
            l0_b[idx] = vb;
            l0_c[idx] = vc;
            l0[idx] = va ^ vb ^ vc;
        }
    }

    let fold_quad_signs = |src: &[u8]| -> Vec<u8> {
        src.chunks_exact(4).map(|ch| ch[0] ^ ch[1] ^ ch[2] ^ ch[3]).collect()
    };
    // `levels[k]` is the product layer `k` quartic folds above the leaves; the last is the root.
    let n_quartic = masks.layout.quartic.len();
    let mut levels: Vec<Vec<u8>> = vec![l0.clone()];
    for _ in 0..n_quartic {
        let next = fold_quad_signs(levels.last().unwrap());
        levels.push(next);
    }
    let p_out = levels.pop().unwrap();

    let mut pub_root_signs = [0u8; 512];
    for m in 0..MAC_BITS {
        let bit = ((macs[m / 128] >> (m % 128)) & 1) as u8;
        pub_root_signs[m] = bit;
        if p_out[m] != bit {
            return Err(MacLinkError::MacMismatch);
        }
    }

    // Chunk sign witness tables: T2 (256), T3 (1024), T6 (8192) — ZERO field muls!
    let mut t2_left = vec![0u8; hs];
    let mut t2_right = vec![0u8; hs];
    let mut t2_prod = vec![0u8; hs];
    for h in 0..hs {
        let s0 = x_bits[3 * h];
        let s1 = x_bits[3 * h + 1];
        t2_left[h] = s0;
        t2_right[h] = s1;
        t2_prod[h] = s0 ^ s1;
    }

    let mut t3_left = vec![0u8; 4 * hs];
    let mut t3_right = vec![0u8; 4 * hs];
    let mut t3_prod = vec![0u8; 4 * hs];
    for h in 0..hs {
        let s0 = x_bits[3 * h];
        let s1 = x_bits[3 * h + 1];
        let s2 = x_bits[3 * h + 2];
        let base = h << 2;
        t3_left[base] = s0;
        t3_right[base] = s2;
        t3_left[base + 1] = s1;
        t3_right[base + 1] = s2;
        t3_left[base + 2] = t2_prod[h];
        t3_right[base + 2] = s2;
        for t_i in 0..4 {
            t3_prod[base + t_i] = t3_left[base + t_i] ^ t3_right[base + t_i];
        }
    }

    let eval_t3_sign = |h: usize, q: usize| -> u8 {
        match q {
            0 => 0,
            1 => x_bits[3 * h],
            2 => x_bits[3 * h + 1],
            3 => t2_prod[h],
            4 => x_bits[3 * h + 2],
            5 => t3_prod[h << 2],
            6 => t3_prod[(h << 2) + 1],
            7 => t3_prod[(h << 2) + 2],
            _ => unreachable!(),
        }
    };
    let mut t6_left = vec![0u8; 64 * chunks];
    let mut t6_right = vec![0u8; 64 * chunks];
    for c in 0..chunks {
        for p in 0..64 {
            let idx = (c << 6) | p;
            t6_left[idx] = eval_t3_sign(2 * c, p & 7);
            t6_right[idx] = eval_t3_sign(2 * c + 1, p >> 3);
        }
    }

    let mut eqs: Vec<SparseLinearEq<S>> = Vec::with_capacity(20);
    let r0: Vec<S> = (0..9).map(|_| S::sample_transcript(t)).collect();
    let eq_r0 = eq_table(&r0);
    let mut cur_claim = dot_signs(&eq_r0, &pub_root_signs);
    let mut cur_pt = r0;
    let mut prev_rand: Option<(usize, Vec<S>, S)> = None;

    // ---- 1. Quartic product layers (`n = 9, 11, .., 13 + g`), top first ----
    let mut quartic_proofs = Vec::with_capacity(n_quartic);
    for (idx, n) in MacLinkMaskLayout::quartic_ns(g).into_iter().enumerate() {
        let child_signs = &levels[n_quartic - 1 - idx];
        let (m_slot, r_slot) = masks.layout.quartic[idx];
        let w_tbl = eq_table(&cur_pt);
        let prev_val = prev_rand.as_ref().map(|p| p.2).unwrap_or(S::ZERO);
        let s_mask = masks.quartic_m[idx].hypercube_sum() - prev_val;
        S::absorb_slice(t, b"ml/q_sm", &[s_mask]);

        let mut w_eq = SparseWeights::with_capacity(160);
        DegMask::<S>::add_sum_weights_sparse(n, 5, 9, m_slot, S::ONE, &mut w_eq);
        if let Some((pr_slot, ref pr_coeffs, _)) = prev_rand.take() {
            add_rand_weights_sparse(pr_slot, pr_coeffs, -S::ONE, &mut w_eq);
        }
        eqs.push(SparseLinearEq { weights: w_eq, target: s_mask });

        let len = 1usize << n;
        let mut c0 = Vec::with_capacity(len);
        let mut c1 = Vec::with_capacity(len);
        let mut c2 = Vec::with_capacity(len);
        let mut c3 = Vec::with_capacity(len);
        for ch in child_signs.chunks_exact(4) {
            c0.push(ch[0]);
            c1.push(ch[1]);
            c2.push(ch[2]);
            c3.push(ch[3]);
        }
        let (rounds, r_ch, final_sc, children, _) = prove_prod_sumcheck_signs::<S, 4, 256>(
            w_tbl,
            [&c0, &c1, &c2, &c3],
            masks.quartic_r[idx],
            &masks.quartic_m[idx],
            cur_claim + s_mask,
            b"ml/q_sc",
            t,
        )?;
        S::absorb_slice(t, b"ml/q_ch", &children);

        let w_eval = eq_eval(&cur_pt, &r_ch);
        let prod_ch = (children[0] * children[1]) * (children[2] * children[3]);
        let m_eval_rhs = final_sc - w_eval * prod_ch;
        #[cfg(debug_assertions)]
        debug_assert_eq!(masks.quartic_m[idx].eval(&r_ch), m_eval_rhs);
        let mut w_ev = SparseWeights::with_capacity(160);
        DegMask::<S>::add_eval_weights_sparse(&r_ch, 5, 9, m_slot, S::ONE, &mut w_ev);
        eqs.push(SparseLinearEq { weights: w_ev, target: m_eval_rhs });

        let u0 = S::sample_transcript(t);
        let u1 = S::sample_transcript(t);
        let eq_u = eq_table(&[u0, u1]);
        cur_claim = eq_u[0] * children[0] + eq_u[1] * children[1] + eq_u[2] * children[2] + eq_u[3] * children[3];
        let mut next_pt = Vec::with_capacity(n + 2);
        next_pt.push(u0);
        next_pt.push(u1);
        next_pt.extend_from_slice(&r_ch);
        cur_pt = next_pt;

        let z_last = r_ch[n - 1] * (S::ONE - r_ch[n - 1]);
        let coeffs: Vec<S> = eq_u.iter().map(|&e| e * z_last).collect();
        let actual: S = coeffs.iter().zip(masks.quartic_r[idx].iter()).fold(S::ZERO, |a, (&c, &r)| a + c * r);
        prev_rand = Some((r_slot, coeffs, actual));
        quartic_proofs.push(ProductLayerProof { s_mask, rounds, children });
    }

    drop(levels);
    // ---- 2. Cubic leaf split (`n = 15 + g`: `L_0 = l0_a * l0_b * l0_c`) ----
    let (leaf_proof, r_leaf, leaf_children) = {
        let n = 15 + g;
        let w_tbl = eq_table(&cur_pt);
        let prev_val = prev_rand.as_ref().map(|p| p.2).unwrap_or(S::ZERO);
        let s_mask = masks.leaf_m.hypercube_sum() - prev_val;
        S::absorb_slice(t, b"ml/l_sm", &[s_mask]);

        let mut w_eq = SparseWeights::with_capacity(160);
        DegMask::<S>::add_sum_weights_sparse(n, 4, 7, masks.layout.leaf_mask, S::ONE, &mut w_eq);
        if let Some((pr_slot, ref pr_coeffs, _)) = prev_rand.take() {
            add_rand_weights_sparse(pr_slot, pr_coeffs, -S::ONE, &mut w_eq);
        }
        eqs.push(SparseLinearEq { weights: w_eq, target: s_mask });

        let (rounds, r_ch, final_sc, children, _) = prove_prod_sumcheck_signs::<S, 3, 64>(
            w_tbl,
            [&l0_a, &l0_b, &l0_c],
            masks.leaf_r,
            &masks.leaf_m,
            cur_claim + s_mask,
            b"ml/l_sc",
            t,
        )?;
        S::absorb_slice(t, b"ml/l_ch", &children);
        let w_eval = eq_eval(&cur_pt, &r_ch);
        let m_eval_rhs = final_sc - w_eval * children[0] * children[1] * children[2];
        let mut w_ev = SparseWeights::with_capacity(160);
        DegMask::<S>::add_eval_weights_sparse(&r_ch, 4, 7, masks.layout.leaf_mask, S::ONE, &mut w_ev);
        eqs.push(SparseLinearEq { weights: w_ev, target: m_eval_rhs });
        (ProductLayerProof { s_mask, rounds, children }, r_ch, children)
    };

    // Check `l0_c` directly on `V_D`.
    let z_leaf = r_leaf[14 + g] * (S::ONE - r_leaf[14 + g]);
    {
        let mut w_l0c = build_l0c_weights_sparse(&r_leaf, slots);
        add_rand_weights_sparse(masks.layout.leaf_rand, &[S::ZERO, S::ZERO, z_leaf], S::ONE, &mut w_l0c);
        eqs.push(SparseLinearEq { weights: w_l0c, target: leaf_children[2] });
    }

    // ---- 3. `T6` reduction (`n = 13`: `<w_t6, T6_left * T6_right>`) ----
    let alpha_ab = S::sample_transcript(t);
    let beta_ab = S::sample_transcript(t);
    let (w_t6, const_off) = build_t6_weights_factored(&pat_by_chunk, &r_leaf, alpha_ab, beta_ab);
    let t6_claim = alpha_ab * leaf_children[0] + beta_ab * leaf_children[1] - const_off;
    let t6_prev_coeffs = [alpha_ab * z_leaf, beta_ab * z_leaf];
    let t6_prev_val = t6_prev_coeffs[0] * masks.leaf_r[0] + t6_prev_coeffs[1] * masks.leaf_r[1];

    let (t6_proof, r_t6, t6_children) = {
        let (m_slot, n, _) = masks.layout.chunks[0];
        let s_mask = masks.chunk_m[0].hypercube_sum() - t6_prev_val;
        S::absorb_slice(t, b"ml/t6_sm", &[s_mask]);
        let mut w_eq = SparseWeights::with_capacity(100);
        DegMask::<S>::add_sum_weights_sparse(n, 3, 5, m_slot, S::ONE, &mut w_eq);
        add_rand_weights_sparse(masks.layout.leaf_rand, &t6_prev_coeffs, -S::ONE, &mut w_eq);
        eqs.push(SparseLinearEq { weights: w_eq, target: s_mask });

        let (rounds, r_ch, final_sc, children, w_eval) = prove_prod_sumcheck_signs::<S, 2, 16>(
            w_t6,
            [&t6_left, &t6_right],
            masks.chunk_r[0],
            &masks.chunk_m[0],
            t6_claim + s_mask,
            b"ml/t6_sc",
            t,
        )?;
        S::absorb_slice(t, b"ml/t6_ch", &children);
        let m_eval_rhs = final_sc - w_eval * children[0] * children[1];
        let mut w_ev = SparseWeights::with_capacity(100);
        DegMask::<S>::add_eval_weights_sparse(&r_ch, 3, 5, m_slot, S::ONE, &mut w_ev);
        eqs.push(SparseLinearEq { weights: w_ev, target: m_eval_rhs });
        (ProductLayerProof { s_mask, rounds, children }, r_ch, children)
    };

    // ---- 4. `T3` reduction (`n = 10`: `<w_t3, T3_left * T3_right>`) ----
    let alpha_6 = S::sample_transcript(t);
    let beta_6 = S::sample_transcript(t);
    let (w_vd_6, w_t2_6, w_t3) = decompose_t6_children(&r_t6, alpha_6, beta_6, slots);
    let z_t6 = r_t6[12 + g] * (S::ONE - r_t6[12 + g]);
    let t6_rand_coeffs = [alpha_6 * z_t6, beta_6 * z_t6];
    let t6_rand_val = t6_rand_coeffs[0] * masks.chunk_r[0][0] + t6_rand_coeffs[1] * masks.chunk_r[0][1];
    let t6_combined = alpha_6 * t6_children[0] + beta_6 * t6_children[1];

    let t2_6_val = dot_signs(&w_t2_6, &t2_prod);
    let vd_6_val = w_vd_6.dot_base(input);
    let s_t3 = masks.chunk_m[1].hypercube_sum() - t6_rand_val - vd_6_val - t2_6_val;
    S::absorb_slice(t, b"ml/t3_sm", &[s_t3]);

    let (t3_proof, r_t3, t3_children) = {
        let (m_slot, _n, _) = masks.layout.chunks[1];
        let (rounds, r_ch, final_sc, children, w_eval) = prove_prod_sumcheck_signs::<S, 2, 16>(
            w_t3,
            [&t3_left, &t3_right],
            masks.chunk_r[1],
            &masks.chunk_m[1],
            t6_combined + s_t3,
            b"ml/t3_sc",
            t,
        )?;
        S::absorb_slice(t, b"ml/t3_ch", &children);
        let m_eval_rhs = final_sc - w_eval * children[0] * children[1];
        let mut w_ev = SparseWeights::with_capacity(80);
        DegMask::<S>::add_eval_weights_sparse(&r_ch, 3, 5, m_slot, S::ONE, &mut w_ev);
        eqs.push(SparseLinearEq { weights: w_ev, target: m_eval_rhs });
        (ProductLayerProof { s_mask: s_t3, rounds, children }, r_ch, children)
    };

    let (w_vd_t3l, w_t2_t3l, mut w_vd_t3r) = decompose_t3_children(&r_t3, slots);
    let z_t3 = r_t3[9 + g] * (S::ONE - r_t3[9 + g]);
    add_rand_weights_sparse(masks.layout.chunks[1].2, &[S::ZERO, z_t3], S::ONE, &mut w_vd_t3r);
    eqs.push(SparseLinearEq { weights: w_vd_t3r, target: t3_children[1] });

    // ---- 5. `T2` reduction (`n = 8`: `<w_t2_total, s0 * s1>`) ----
    let gamma_2 = S::sample_transcript(t);
    let w_t2_total: Vec<S> = w_t2_6.iter().zip(w_t2_t3l.iter()).map(|(&a, &b)| a + gamma_2 * b).collect();
    let mut w_lvd = SparseWeights::with_capacity(w_vd_6.terms.len() + w_vd_t3l.terms.len() + 120);
    DegMask::<S>::add_sum_weights_sparse(10 + g, 3, 5, masks.layout.chunks[1].0, S::ONE, &mut w_lvd);
    add_rand_weights_sparse(masks.layout.chunks[0].2, &t6_rand_coeffs, -S::ONE, &mut w_lvd);
    for &(idx, w) in &w_vd_6.terms {
        w_lvd.add(idx, -w);
    }
    for &(idx, w) in &w_vd_t3l.terms {
        w_lvd.add(idx, -(gamma_2 * w));
    }
    add_rand_weights_sparse(masks.layout.chunks[1].2, &[z_t3, S::ZERO], -gamma_2, &mut w_lvd);

    let t2_public_part = -s_t3 + gamma_2 * t3_children[0];
    let lvd_val = w_lvd.dot_base(input);
    let s_t2 = masks.chunk_m[2].hypercube_sum() + lvd_val;
    S::absorb_slice(t, b"ml/t2_sm", &[s_t2]);

    {
        let mut w_eq = w_lvd;
        DegMask::<S>::add_sum_weights_sparse(8 + g, 3, 5, masks.layout.chunks[2].0, S::ONE, &mut w_eq);
        eqs.push(SparseLinearEq { weights: w_eq, target: s_t2 });
    }

    let (t2_proof, r_t2, t2_children) = {
        let (m_slot, _n, _) = masks.layout.chunks[2];
        let (rounds, r_ch, final_sc, children, w_eval) = prove_prod_sumcheck_signs::<S, 2, 16>(
            w_t2_total,
            [&t2_left, &t2_right],
            masks.chunk_r[2],
            &masks.chunk_m[2],
            t2_public_part + s_t2,
            b"ml/t2_sc",
            t,
        )?;
        S::absorb_slice(t, b"ml/t2_ch", &children);
        let m_eval_rhs = final_sc - w_eval * children[0] * children[1];
        let mut w_ev = SparseWeights::with_capacity(80);
        DegMask::<S>::add_eval_weights_sparse(&r_ch, 3, 5, m_slot, S::ONE, &mut w_ev);
        eqs.push(SparseLinearEq { weights: w_ev, target: m_eval_rhs });
        (ProductLayerProof { s_mask: s_t2, rounds, children }, r_ch, children)
    };

    let (mut w_t2l, mut w_t2r) = decompose_t2_children(&r_t2, slots);
    let z_t2 = r_t2[7 + g] * (S::ONE - r_t2[7 + g]);
    add_rand_weights_sparse(masks.layout.chunks[2].2, &[z_t2, S::ZERO], S::ONE, &mut w_t2l);
    add_rand_weights_sparse(masks.layout.chunks[2].2, &[S::ZERO, z_t2], S::ONE, &mut w_t2r);
    eqs.push(SparseLinearEq { weights: w_t2l, target: t2_children[0] });
    eqs.push(SparseLinearEq { weights: w_t2r, target: t2_children[1] });

    // ---- 6. The mask bits are bits (`n = 9`: `Σ_m eq(ρ, m) σ(b_m)² = 1`) ----
    let bits_proof = {
        let rho: Vec<S> = (0..BITS_VARS).map(|_| S::sample_transcript(t)).collect();
        let s_mask = masks.bits_m.hypercube_sum();
        S::absorb_slice(t, b"ml/b_sm", &[s_mask]);
        let mut w_eq = SparseWeights::with_capacity(40);
        DegMask::<S>::add_sum_weights_sparse(BITS_VARS, 3, 5, masks.layout.bits.0, S::ONE, &mut w_eq);
        eqs.push(SparseLinearEq { weights: w_eq, target: s_mask });
        let mut signs = [0u8; 1 << BITS_VARS];
        signs[..MAC_BITS].copy_from_slice(&b_bits);
        let (rounds, r_ch, final_sc, children, w_eval) = prove_prod_sumcheck_signs::<S, 2, 16>(
            eq_table(&rho),
            [&signs, &signs],
            masks.bits_r,
            &masks.bits_m,
            S::ONE + s_mask,
            b"ml/b_sc",
            t,
        )?;
        S::absorb_slice(t, b"ml/b_ch", &children);
        bits_layer_eqs(&r_ch, w_eval, final_sc, &children, &masks.layout, slots, &mut eqs);
        ProductLayerProof { s_mask, rounds, children }
    };

    let claim = batch_sparse_linear_eqs(slots.input_len, &eqs, t);
    let proof = MacLinkProof {
        quartic: quartic_proofs,
        leaf: leaf_proof,
        t6: t6_proof,
        t3: t3_proof,
        t2: t2_proof,
        bits: bits_proof,
    };
    Ok((proof, claim))
}

/// Verify a `MacLinkProof`, returning the single `MacLinkLinearClaim` to merge into `CircleBaseFold`.
pub fn verify_mac_link<S: Scalar>(
    slots: &MacLinkWitnessSlots,
    challenges_a: &[Vec<u128>; REPS],
    macs: &[u128; REPS],
    proof: &MacLinkProof<S>,
    t: &mut Transcript,
) -> Result<MacLinkLinearClaim<S>, MacLinkError> {
    let g = slots.g().ok_or(MacLinkError::Shape)?;
    if challenges_a.iter().any(|a| a.len() != BLOCKS << g) {
        return Err(MacLinkError::Shape);
    }
    let layout = MacLinkMaskLayout::compute::<S>(slots.mask_base_slot, g);
    if proof.quartic.len() != layout.quartic.len() {
        return Err(MacLinkError::Shape);
    }
    if slots.mask_base_slot + layout.total_base_slots > slots.input_len {
        return Err(MacLinkError::MaskBudget);
    }
    let pat_by_chunk = build_patterns_by_chunk(challenges_a);
    let mut pub_root_signs = [0u8; 512];
    for m in 0..MAC_BITS {
        pub_root_signs[m] = ((macs[m / 128] >> (m % 128)) & 1) as u8;
    }

    let mut eqs: Vec<SparseLinearEq<S>> = Vec::with_capacity(20);
    let r0: Vec<S> = (0..9).map(|_| S::sample_transcript(t)).collect();
    let eq_r0 = eq_table(&r0);
    let mut cur_claim = dot_signs(&eq_r0, &pub_root_signs);
    let mut cur_pt = r0;
    let mut prev_rand: Option<(usize, Vec<S>)> = None;

    for (idx, n) in MacLinkMaskLayout::quartic_ns(g).into_iter().enumerate() {
        let lp = &proof.quartic[idx];
        let (m_slot, r_slot) = layout.quartic[idx];
        S::absorb_slice(t, b"ml/q_sm", &[lp.s_mask]);

        let mut w_eq = SparseWeights::with_capacity(160);
        DegMask::<S>::add_sum_weights_sparse(n, 5, 9, m_slot, S::ONE, &mut w_eq);
        if let Some((pr_slot, ref pr_coeffs)) = prev_rand.take() {
            add_rand_weights_sparse(pr_slot, pr_coeffs, -S::ONE, &mut w_eq);
        }
        eqs.push(SparseLinearEq { weights: w_eq, target: lp.s_mask });

        let (r_ch, final_sc) = verify_prod_sumcheck(&lp.rounds, n, 5, 9, cur_claim + lp.s_mask, b"ml/q_sc", t)?;
        S::absorb_slice(t, b"ml/q_ch", &lp.children);

        let w_eval = eq_eval(&cur_pt, &r_ch);
        let prod_ch = (lp.children[0] * lp.children[1]) * (lp.children[2] * lp.children[3]);
        let mut w_ev = SparseWeights::with_capacity(160);
        DegMask::<S>::add_eval_weights_sparse(&r_ch, 5, 9, m_slot, S::ONE, &mut w_ev);
        eqs.push(SparseLinearEq { weights: w_ev, target: final_sc - w_eval * prod_ch });

        let u0 = S::sample_transcript(t);
        let u1 = S::sample_transcript(t);
        let eq_u = eq_table(&[u0, u1]);
        cur_claim = eq_u[0] * lp.children[0] + eq_u[1] * lp.children[1] + eq_u[2] * lp.children[2] + eq_u[3] * lp.children[3];
        let mut next_pt = Vec::with_capacity(n + 2);
        next_pt.push(u0);
        next_pt.push(u1);
        next_pt.extend_from_slice(&r_ch);
        cur_pt = next_pt;
        let z_last = r_ch[n - 1] * (S::ONE - r_ch[n - 1]);
        prev_rand = Some((r_slot, eq_u.iter().map(|&e| e * z_last).collect()));
    }

    // Leaf split
    let r_leaf = {
        let lp = &proof.leaf;
        S::absorb_slice(t, b"ml/l_sm", &[lp.s_mask]);
        let mut w_eq = SparseWeights::with_capacity(160);
        DegMask::<S>::add_sum_weights_sparse(15 + g, 4, 7, layout.leaf_mask, S::ONE, &mut w_eq);
        if let Some((pr_slot, ref pr_coeffs)) = prev_rand.take() {
            add_rand_weights_sparse(pr_slot, pr_coeffs, -S::ONE, &mut w_eq);
        }
        eqs.push(SparseLinearEq { weights: w_eq, target: lp.s_mask });

        let (r_ch, final_sc) = verify_prod_sumcheck(&lp.rounds, 15 + g, 4, 7, cur_claim + lp.s_mask, b"ml/l_sc", t)?;
        S::absorb_slice(t, b"ml/l_ch", &lp.children);
        let w_eval = eq_eval(&cur_pt, &r_ch);
        let mut w_ev = SparseWeights::with_capacity(160);
        DegMask::<S>::add_eval_weights_sparse(&r_ch, 4, 7, layout.leaf_mask, S::ONE, &mut w_ev);
        eqs.push(SparseLinearEq { weights: w_ev, target: final_sc - w_eval * lp.children[0] * lp.children[1] * lp.children[2] });
        r_ch
    };

    let z_leaf = r_leaf[14 + g] * (S::ONE - r_leaf[14 + g]);
    {
        let mut w_l0c = build_l0c_weights_sparse(&r_leaf, slots);
        add_rand_weights_sparse(layout.leaf_rand, &[S::ZERO, S::ZERO, z_leaf], S::ONE, &mut w_l0c);
        eqs.push(SparseLinearEq { weights: w_l0c, target: proof.leaf.children[2] });
    }

    // T6 (uses direct bucket evaluation — skips materializing 8,192-element `w_t6`!)
    let alpha_ab = S::sample_transcript(t);
    let beta_ab = S::sample_transcript(t);
    let const_off = t6_const_offset(&r_leaf, alpha_ab, beta_ab);
    let t6_claim = alpha_ab * proof.leaf.children[0] + beta_ab * proof.leaf.children[1] - const_off;
    let t6_prev_coeffs = [alpha_ab * z_leaf, beta_ab * z_leaf];
    let r_t6 = {
        let lp = &proof.t6;
        let (m_slot, n, _) = layout.chunks[0];
        S::absorb_slice(t, b"ml/t6_sm", &[lp.s_mask]);
        let mut w_eq = SparseWeights::with_capacity(100);
        DegMask::<S>::add_sum_weights_sparse(n, 3, 5, m_slot, S::ONE, &mut w_eq);
        add_rand_weights_sparse(layout.leaf_rand, &t6_prev_coeffs, -S::ONE, &mut w_eq);
        eqs.push(SparseLinearEq { weights: w_eq, target: lp.s_mask });

        let (r_ch, final_sc) = verify_prod_sumcheck(&lp.rounds, n, 3, 5, t6_claim + lp.s_mask, b"ml/t6_sc", t)?;
        S::absorb_slice(t, b"ml/t6_ch", &lp.children);
        let w_eval = eval_t6_weights_direct(&pat_by_chunk, &r_leaf, alpha_ab, beta_ab, &r_ch);
        let mut w_ev = SparseWeights::with_capacity(100);
        DegMask::<S>::add_eval_weights_sparse(&r_ch, 3, 5, m_slot, S::ONE, &mut w_ev);
        eqs.push(SparseLinearEq { weights: w_ev, target: final_sc - w_eval * lp.children[0] * lp.children[1] });
        r_ch
    };

    // T3
    let alpha_6 = S::sample_transcript(t);
    let beta_6 = S::sample_transcript(t);
    let (w_vd_6, w_t2_6, w_t3) = decompose_t6_children(&r_t6, alpha_6, beta_6, slots);
    let z_t6 = r_t6[12 + g] * (S::ONE - r_t6[12 + g]);
    let t6_rand_coeffs = [alpha_6 * z_t6, beta_6 * z_t6];
    let t6_combined = alpha_6 * proof.t6.children[0] + beta_6 * proof.t6.children[1];
    S::absorb_slice(t, b"ml/t3_sm", &[proof.t3.s_mask]);

    let r_t3 = {
        let lp = &proof.t3;
        let (m_slot, n, _) = layout.chunks[1];
        let (r_ch, final_sc) = verify_prod_sumcheck(&lp.rounds, n, 3, 5, t6_combined + lp.s_mask, b"ml/t3_sc", t)?;
        S::absorb_slice(t, b"ml/t3_ch", &lp.children);
        let w_eval = mle_eval_scalar(&w_t3, &r_ch);
        let mut w_ev = SparseWeights::with_capacity(80);
        DegMask::<S>::add_eval_weights_sparse(&r_ch, 3, 5, m_slot, S::ONE, &mut w_ev);
        eqs.push(SparseLinearEq { weights: w_ev, target: final_sc - w_eval * lp.children[0] * lp.children[1] });
        r_ch
    };

    let (w_vd_t3l, w_t2_t3l, mut w_vd_t3r) = decompose_t3_children(&r_t3, slots);
    let z_t3 = r_t3[9 + g] * (S::ONE - r_t3[9 + g]);
    add_rand_weights_sparse(layout.chunks[1].2, &[S::ZERO, z_t3], S::ONE, &mut w_vd_t3r);
    eqs.push(SparseLinearEq { weights: w_vd_t3r, target: proof.t3.children[1] });

    // T2
    let gamma_2 = S::sample_transcript(t);
    let w_t2_total: Vec<S> = w_t2_6.iter().zip(w_t2_t3l.iter()).map(|(&a, &b)| a + gamma_2 * b).collect();
    let mut w_lvd = SparseWeights::with_capacity(w_vd_6.terms.len() + w_vd_t3l.terms.len() + 120);
    DegMask::<S>::add_sum_weights_sparse(10 + g, 3, 5, layout.chunks[1].0, S::ONE, &mut w_lvd);
    add_rand_weights_sparse(layout.chunks[0].2, &t6_rand_coeffs, -S::ONE, &mut w_lvd);
    for &(idx, w) in &w_vd_6.terms {
        w_lvd.add(idx, -w);
    }
    for &(idx, w) in &w_vd_t3l.terms {
        w_lvd.add(idx, -(gamma_2 * w));
    }
    add_rand_weights_sparse(layout.chunks[1].2, &[z_t3, S::ZERO], -gamma_2, &mut w_lvd);

    let t2_public_part = -proof.t3.s_mask + gamma_2 * proof.t3.children[0];
    S::absorb_slice(t, b"ml/t2_sm", &[proof.t2.s_mask]);
    {
        let mut w_eq = w_lvd;
        DegMask::<S>::add_sum_weights_sparse(8 + g, 3, 5, layout.chunks[2].0, S::ONE, &mut w_eq);
        eqs.push(SparseLinearEq { weights: w_eq, target: proof.t2.s_mask });
    }

    let r_t2 = {
        let lp = &proof.t2;
        let (m_slot, n, _) = layout.chunks[2];
        let (r_ch, final_sc) = verify_prod_sumcheck(&lp.rounds, n, 3, 5, t2_public_part + lp.s_mask, b"ml/t2_sc", t)?;
        S::absorb_slice(t, b"ml/t2_ch", &lp.children);
        let w_eval = mle_eval_scalar(&w_t2_total, &r_ch);
        let mut w_ev = SparseWeights::with_capacity(80);
        DegMask::<S>::add_eval_weights_sparse(&r_ch, 3, 5, m_slot, S::ONE, &mut w_ev);
        eqs.push(SparseLinearEq { weights: w_ev, target: final_sc - w_eval * lp.children[0] * lp.children[1] });
        r_ch
    };

    let (mut w_t2l, mut w_t2r) = decompose_t2_children(&r_t2, slots);
    let z_t2 = r_t2[7 + g] * (S::ONE - r_t2[7 + g]);
    add_rand_weights_sparse(layout.chunks[2].2, &[z_t2, S::ZERO], S::ONE, &mut w_t2l);
    add_rand_weights_sparse(layout.chunks[2].2, &[S::ZERO, z_t2], S::ONE, &mut w_t2r);
    eqs.push(SparseLinearEq { weights: w_t2l, target: proof.t2.children[0] });
    eqs.push(SparseLinearEq { weights: w_t2r, target: proof.t2.children[1] });

    // The mask bits are bits.
    {
        let lp = &proof.bits;
        let rho: Vec<S> = (0..BITS_VARS).map(|_| S::sample_transcript(t)).collect();
        S::absorb_slice(t, b"ml/b_sm", &[lp.s_mask]);
        let mut w_eq = SparseWeights::with_capacity(40);
        DegMask::<S>::add_sum_weights_sparse(BITS_VARS, 3, 5, layout.bits.0, S::ONE, &mut w_eq);
        eqs.push(SparseLinearEq { weights: w_eq, target: lp.s_mask });
        let (r_ch, final_sc) = verify_prod_sumcheck(&lp.rounds, BITS_VARS, 3, 5, S::ONE + lp.s_mask, b"ml/b_sc", t)?;
        S::absorb_slice(t, b"ml/b_ch", &lp.children);
        bits_layer_eqs(&r_ch, eq_eval(&rho, &r_ch), final_sc, &lp.children, &layout, slots, &mut eqs);
    }

    Ok(batch_sparse_linear_eqs(slots.input_len, &eqs, t))
}

pub(crate) fn batch_sparse_linear_eqs<S: Scalar>(
    len: usize,
    eqs: &[SparseLinearEq<S>],
    t: &mut Transcript,
) -> MacLinkLinearClaim<S> {
    let eta = S::sample_transcript(t);
    let mut points = Vec::with_capacity(eqs.iter().map(|eq| eq.weights.terms.len()).sum());
    let mut claim = S::ZERO;
    let mut pow = S::ONE;
    for eq in eqs {
        for &(idx, w) in &eq.weights.terms {
            points.push((idx, pow * w));
        }
        claim += pow * eq.target;
        pow *= eta;
    }
    let mut form = LinearForm::new(len.trailing_zeros() as usize);
    form.add_points(points);
    MacLinkLinearClaim { form, claim }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::basefold::PAD_SLOTS;
    use crate::fp256::{Fp256, Fp256Ext2};

    #[test]
    fn interp_at_matches_naive_lagrange() {
        let mut rng = XofRng::from_seed([0x45; 32]);
        for d in [1usize, 2, 4, 7, 9, MAX_INTERP_DEG] {
            let vals: Vec<Fp256Ext2> = (0..=d).map(|_| Fp256Ext2::sample_rng(&mut rng)).collect();
            let node = |j: usize| Fp256Ext2::from_base(Fp256::from_u64(j as u64));
            let mut points: Vec<Fp256Ext2> = (0..3).map(|_| Fp256Ext2::sample_rng(&mut rng)).collect();
            points.extend((0..=d).map(node));
            for r in points {
                let mut want = Fp256Ext2::ZERO;
                for i in 0..=d {
                    let (mut num, mut den) = (Fp256Ext2::ONE, Fp256Ext2::ONE);
                    for j in (0..=d).filter(|&j| j != i) {
                        num *= r - node(j);
                        den *= node(i) - node(j);
                    }
                    want += vals[i] * num * den.inverse();
                }
                assert_eq!(interp_at(&vals, r), want, "degree {d}");
            }
        }
    }

    /// `linked` bits (the passkey's string, repeated) in `2^g` groups, the rest constant zeros.
    fn run_mac_link_test<S: Scalar<Base = Fp256>>(linked: usize) {
        let mut rng = XofRng::from_seed([0x77; 32]);
        let one = shared_bits(&[0x11u8; 32], &[0x22u8; 32], &[0x33u8; 32]);
        let bits: Vec<bool> = (0..linked).map(|i| one[i % SHARED_BITS] ^ (i / SHARED_BITS % 2 == 1)).collect();
        let g = shape_g(linked);
        let mask_u128: [u128; 3] = [0xdead_beef_cafe_babe_0123_4567_89ab_cdef, 0x1111_2222_3333_4444_5555_6666_7777_8888, 0x9999_aaaa_bbbb_cccc_dddd_eeee_ffff_0000];
        let ch_a = mac_challenges(b"test-link-seed", g);
        let macs = compute_macs(&ch_a, &bits, &mask_u128);

        let input_len = (2 * (PAD_SLOTS + linked + MAC_BITS) + 4096).next_power_of_two();
        let slots = MacLinkWitnessSlots {
            x_slots: (0..SHARED_BITS << g).map(|i| (i < linked).then_some(PAD_SLOTS + 1 + i)).collect(),
            b_bits_start: PAD_SLOTS + 1 + linked,
            one_wire: PAD_SLOTS,
            mask_base_slot: PAD_SLOTS + 1 + linked + MAC_BITS,
            input_len,
        };
        let mut input = vec![Fp256::ZERO; input_len];
        for p in &mut input[..PAD_SLOTS] {
            *p = Fp256::sample_rng(&mut rng);
        }
        input[slots.one_wire] = Fp256::ONE;
        for i in 0..linked {
            input[PAD_SLOTS + 1 + i] = if bits[i] { Fp256::ONE } else { Fp256::ZERO };
        }
        for m in 0..MAC_BITS {
            let b = ((mask_u128[m / 128] >> (m % 128)) & 1) == 1;
            input[slots.b_bits_start + m] = if b { Fp256::ONE } else { Fp256::ZERO };
        }
        let masks = MacLinkMasks::<S>::sample_and_write(slots.mask_base_slot, g, &mut input, &mut rng).unwrap();

        let mut tp = Transcript::new(b"test-ml");
        let (proof, lin_p) = prove_mac_link(&slots, &input, &ch_a, &macs, &masks, &mut tp).unwrap();
        assert_eq!(lin_p.form.eval_dense(&input), lin_p.claim, "prover linear claim must match V_D");

        let bytes = proof.to_bytes();
        let mut sl = bytes.as_slice();
        let decoded = MacLinkProof::<S>::read_bytes(&mut sl, g).expect("wire decode");
        assert!(sl.is_empty());
        assert_eq!(decoded, proof);

        let mut tv = Transcript::new(b"test-ml");
        let lin_v = verify_mac_link(&slots, &ch_a, &macs, &decoded, &mut tv).unwrap();
        assert_eq!(lin_v.claim, lin_p.claim);
        assert_eq!(lin_v.form, lin_p.form);

        // A MAC with one bit changed: the linear claim no longer holds on V_D.
        let mut other_macs = macs;
        other_macs[1] ^= 1 << 42;
        let mut tv_other = Transcript::new(b"test-ml");
        let lin_other = verify_mac_link(&slots, &ch_a, &other_macs, &decoded, &mut tv_other).unwrap();
        assert_ne!(lin_other.form.eval_dense(&input), lin_other.claim);

        // A committed linked bit changed: the prover's MACs no longer match.
        let mut changed = input.clone();
        let k = PAD_SLOTS + 1 + linked - 1;
        changed[k] = if bits[linked - 1] { Fp256::ZERO } else { Fp256::ONE };
        let mut tc = Transcript::new(b"test-ml");
        assert!(prove_mac_link(&slots, &changed, &ch_a, &macs, &masks, &mut tc).is_err());
    }

    /// One group's challenges are the passkey's (`panzk_passkey::mac`): block `j` from
    /// `seed ‖ r ‖ j`, and the next group's from a longer input.
    #[test]
    fn mac_challenges_extend_the_one_group_derivation() {
        let one = mac_challenges(b"seed", 0);
        let four = mac_challenges(b"seed", 2);
        for r in 0..REPS {
            assert_eq!(one[r].len(), BLOCKS);
            assert_eq!(four[r].len(), 4 * BLOCKS);
            assert_eq!(four[r][..BLOCKS], one[r][..]);
            assert_ne!(four[r][BLOCKS], one[r][0]);
        }
    }

    #[test]
    fn mac_link_everyday80_and_standard128_roundtrip_and_rejects_flipped_mac() {
        run_mac_link_test::<Fp256>(SHARED_BITS);
        run_mac_link_test::<Fp256Ext2>(SHARED_BITS);
    }

    /// Four groups, partly filled: two secp256k1 copies' 1,281 bits each, then constant zeros.
    #[test]
    fn mac_link_four_groups_with_zero_padding_roundtrip() {
        run_mac_link_test::<Fp256>(2 * 1281);
        run_mac_link_test::<Fp256Ext2>(2 * 1281);
    }
}
