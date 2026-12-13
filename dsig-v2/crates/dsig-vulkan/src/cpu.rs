//! Explicit CPU reference implementations of every GPU kernel, built only on the public APIs of
//! the dsig-v2 crates. The bitsliced trace runs the shared `dsig_field::keccak::bitsliced`
//! rounds. The `chi` round ([`gkr_chi_round`]) is the first instance-variable round of the
//! Keccak GKR's main sum-check as the layer protocol was before its RMFE packing (2026-12-11):
//! the prover no longer runs it, and the kernel and this reference are kept as a GPU port of a
//! bit-level sum-check round.

use dsig_binfield::BinExt;
use dsig_binfield::ext::dot;
use dsig_binfield::poly::eq_table;
use dsig_field::ext5::Ext5;
use dsig_field::fp::{Fp, P};
use dsig_field::keccak::bitsliced::{self, Block};
use dsig_field::keccak::{DIGEST32_BYTES, DOMAIN_SALTED_LEAF, Digest, Digest32, RC, Sponge, State, hash_leaf, round};
use dsig_field::merkle::{MerkleTree, SaltedMerkleTree};
use dsig_field::par;
use dsig_keccak_gkr::Variant;

use crate::Error;
use crate::ring::{CRT71_LEN, DEG71, ntt_tables};

pub use dsig_field::keccak::bitsliced::STATE_BITS;

/// `(rounds, first round-constant index)` of a trace variant.
pub fn trace_rounds(variant: Variant) -> Result<(usize, usize), Error> {
    match variant {
        Variant::TurboShake12 => Ok((12, 12)),
        Variant::Keccak24 => Ok((24, 0)),
        Variant::Keccak24Checkpointed => Err(Error::Unsupported("Keccak24Checkpointed traces (mixed halves) are not ported")),
    }
}

pub(crate) fn check_count(count: usize) -> Result<(), Error> {
    if count == 0 || !count.is_power_of_two() {
        return Err(Error::Shape(format!("instance count {count} is not a power of two")));
    }
    Ok(())
}

/// Natural per-round states `[instance][layer]` (layer 0 = input) of `Keccak-p` under `variant`.
pub fn keccak_states(variant: Variant, inputs: &[State]) -> Result<Vec<State>, Error> {
    let (rounds, rc0) = trace_rounds(variant)?;
    let per: Vec<Vec<State>> = par::map_range(inputs.len(), 64, |i| {
        let mut a = inputs[i];
        let mut out = Vec::with_capacity(rounds + 1);
        out.push(a);
        for &rc in &RC[rc0..rc0 + rounds] {
            round(&mut a, rc);
            out.push(a);
        }
        out
    });
    Ok(per.into_iter().flatten().collect())
}

/// The prover's bitsliced trace: `[block][layer][1600]` words, bit `i` of word `64 lane + z`
/// = bit `z` of lane `lane` of instance `64 block + i`, layers `0..=rounds`.
pub fn keccak_trace_bitsliced(variant: Variant, inputs: &[State]) -> Result<Vec<u64>, Error> {
    let (rounds, rc0) = trace_rounds(variant)?;
    let count = inputs.len();
    check_count(count)?;
    let mask = if count >= 64 { u64::MAX } else { (1u64 << count) - 1 };
    let blocks: Vec<Vec<u64>> = par::map_range(count.div_ceil(64), 4, |b| {
        let start = 64 * b;
        let mut cur = bitsliced::pack(&inputs[start..(start + 64).min(count)]);
        let mut out = Vec::with_capacity((rounds + 1) * STATE_BITS);
        out.extend_from_slice(&cur);
        for &rc in &RC[rc0..rc0 + rounds] {
            cur = bitsliced::round(&cur, rc, mask);
            out.extend_from_slice(&cur);
        }
        out
    });
    Ok(blocks.into_iter().flatten().collect())
}

/// Round polynomial data of the first instance-variable round: `c0`, the direct `c1`, `c2`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RoundSums {
    pub c0: BinExt,
    pub c1: BinExt,
    pub c2: BinExt,
}

pub(crate) fn check_round_shape(words: usize, count: usize, layers: usize, layer: usize, rx: &[BinExt], rb: &[BinExt]) -> Result<usize, Error> {
    check_count(count)?;
    let blocks = count / 64;
    if count < 64 || 1usize << rb.len() != count {
        return Err(Error::Shape(format!("the k = 0 round kernel needs >= 64 instances and |rb| = log2(count); got count {count}, |rb| {}", rb.len())));
    }
    if rx.len() != 11 || layer >= layers || words != blocks * layers * STATE_BITS {
        return Err(Error::Shape(format!("|rx| {} (want 11), layer {layer} of {layers}, {words} trace words", rx.len())));
    }
    Ok(blocks)
}

/// The first instance-variable round of `sum_{x, b} eq(rx, x) eq(rb, b) chi(W)(x, b)` over the
/// `chi` operands `W` of trace layer `layer`, at `(rx, rb)`: `(c0, c1, c2)`, the values at `0`
/// and `1` and the quadratic coefficient, before the `eq` weight of `rb[0]`.
pub fn gkr_chi_round(trace: &[u64], count: usize, layers: usize, layer: usize, rx: &[BinExt], rb: &[BinExt]) -> Result<RoundSums, Error> {
    let blocks = check_round_shape(trace.len(), count, layers, layer, rx, rb)?;
    let first = FirstLaneRound::new(rx, &rb[1..6]);
    let eq_blk = eq_table(&rb[6..]);
    let (c0, c1, c2) = par::fold_range(
        blocks,
        4,
        || (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO),
        |(a0, a1, a2), g| {
            let base = (g * layers + layer) * STATE_BITS;
            let blk: &Block = trace[base..base + STATE_BITS].try_into().unwrap();
            let (w0, w1, w2) = bitsliced::chi_inputs(blk);
            let (b0, b1, b2) = first.block_sums(&w0, &w1, &w2, true);
            let wg = eq_blk[g];
            (a0 ^ (b0 * wg), a1 ^ (b1 * wg), a2 ^ (b2 * wg))
        },
        |(x0, x1, x2), (y0, y1, y2)| (x0 ^ y0, x1 ^ y1, x2 ^ y2),
    );
    Ok(RoundSums { c0, c1, c2 })
}

/// Extract even-indexed bits (`0, 2, ..., 62`) of `x` into `u32`.
#[inline(always)]
fn even_bits(mut x: u64) -> u32 {
    x &= 0x5555_5555_5555_5555;
    x = (x | (x >> 1)) & 0x3333_3333_3333_3333;
    x = (x | (x >> 2)) & 0x0f0f_0f0f_0f0f_0f0f;
    x = (x | (x >> 4)) & 0x00ff_00ff_00ff_00ff;
    x = (x | (x >> 8)) & 0x0000_ffff_0000_ffff;
    (x | (x >> 16)) as u32
}

/// The `k = 0` round on one 64-instance block: the round's lane pairs are the even/odd bits of
/// every trace word, split by SWAR, and the `eq` weights over the remaining lane variables are
/// read from byte lookup tables. The GPU kernel's CPU reference.
struct FirstLaneRound {
    eq_x: Vec<BinExt>,
    eq_sub: Vec<BinExt>,
    valid_mask: u32,
}

impl FirstLaneRound {
    /// `rx` binds the 11 row variables; `rb_lanes` the lane variables after the first (at most
    /// five: `2^|rb_lanes|` pairs per word).
    fn new(rx: &[BinExt], rb_lanes: &[BinExt]) -> Self {
        assert!(rx.len() == 11 && rb_lanes.len() <= 5);
        let pairs = 1usize << rb_lanes.len();
        let eq_sub = eq_table(rb_lanes);
        let valid_mask = if pairs == 32 { u32::MAX } else { (1u32 << pairs) - 1 };
        Self { eq_x: eq_table(rx), eq_sub, valid_mask }
    }

    /// `(c0, c1, c2)` of the block with chi operands `(w0, w1, w2)`, before the block's `eq`
    /// weight; `c1` (the direct sum at 1) only when `need_c1`, else zero.
    ///
    /// Swaps the `j in 0..1600` and `q in 0..pairs` sums: accumulates `eq_x[j]` into at most 32
    /// per-pair XOR buckets (zero field multiplications in the 1600-row loop), then contracts once
    /// against `eq_sub` via a single SIMD `dot` (at most 64 muls instead of 3,200).
    fn block_sums(&self, w0: &Block, w1: &Block, w2: &Block, need_c1: bool) -> (BinExt, BinExt, BinExt) {
        let pairs = self.eq_sub.len();
        let mut acc0 = [BinExt::ZERO; 32];
        let mut acc2 = [BinExt::ZERO; 32];
        if !need_c1 {
            for j in 0..STATE_BITS {
                let ex = self.eq_x[j];
                let (w0e, w1e, w2e) = (even_bits(w0[j]), even_bits(w1[j]), even_bits(w2[j]));
                let (w1o, w2o) = (even_bits(w1[j] >> 1), even_bits(w2[j] >> 1));
                let mut m0 = ((w0e ^ w2e) ^ (w1e & w2e)) & self.valid_mask;
                let mut m2 = ((w1e ^ w1o) & (w2e ^ w2o)) & self.valid_mask;
                while m0 != 0 {
                    let q = m0.trailing_zeros() as usize;
                    acc0[q] ^= ex;
                    m0 &= m0 - 1;
                }
                while m2 != 0 {
                    let q = m2.trailing_zeros() as usize;
                    acc2[q] ^= ex;
                    m2 &= m2 - 1;
                }
            }
            (dot(&acc0[..pairs], &self.eq_sub), BinExt::ZERO, dot(&acc2[..pairs], &self.eq_sub))
        } else {
            let mut acc1 = [BinExt::ZERO; 32];
            for j in 0..STATE_BITS {
                let ex = self.eq_x[j];
                let (w0e, w0o) = (even_bits(w0[j]), even_bits(w0[j] >> 1));
                let (w1e, w1o) = (even_bits(w1[j]), even_bits(w1[j] >> 1));
                let (w2e, w2o) = (even_bits(w2[j]), even_bits(w2[j] >> 1));
                let m0 = ((w0e ^ w2e) ^ (w1e & w2e)) & self.valid_mask;
                let m2 = ((w1e ^ w1o) & (w2e ^ w2o)) & self.valid_mask;
                let m1 = ((w0o ^ w2o) ^ (w1o & w2o)) & self.valid_mask;
                let mut m0w = m0;
                while m0w != 0 {
                    let q = m0w.trailing_zeros() as usize;
                    acc0[q] ^= ex;
                    m0w &= m0w - 1;
                }
                let mut m2w = m2;
                while m2w != 0 {
                    let q = m2w.trailing_zeros() as usize;
                    acc2[q] ^= ex;
                    m2w &= m2w - 1;
                }
                let mut m1w = m0 ^ m1 ^ m2;
                while m1w != 0 {
                    let q = m1w.trailing_zeros() as usize;
                    acc1[q] ^= ex;
                    m1w &= m1w - 1;
                }
            }
            (
                dot(&acc0[..pairs], &self.eq_sub),
                dot(&acc1[..pairs], &self.eq_sub),
                dot(&acc2[..pairs], &self.eq_sub),
            )
        }
    }
}

/// Leaf digests of rows of `leaf_words` 8-byte little-endian words (`hash_field_leaf` for Fp
/// or GF(2^64) rows) and the full tree, via the shared dsig-field Merkle implementation.
pub fn merkle_tree_words(words: &[u64], leaf_words: usize) -> Result<MerkleTree, Error> {
    let leaves = crate::merkle::check_leaf_shape(words.len(), leaf_words)?;
    Ok(MerkleTree::from_leaves(leaves, |j| leaf_digest(&words[j * leaf_words..(j + 1) * leaf_words])))
}

/// `TurboSHAKE256(words as LE bytes, DOMAIN_LEAF, 50)`.
pub fn leaf_digest(words: &[u64]) -> Digest {
    hash_leaf(crate::words_as_bytes(words))
}

/// `TurboSHAKE256(tree_salt || leaf_idx_le || words as LE bytes, DOMAIN_SALTED_LEAF, 32)`.
pub fn salted_leaf_digest(tree_salt: &Digest32, leaf_idx: u64, words: &[u64]) -> Digest32 {
    let mut sponge = Sponge::new(12);
    sponge.absorb(tree_salt);
    sponge.absorb(&leaf_idx.to_le_bytes());
    sponge.absorb(crate::words_as_bytes(words));
    let mut out = [0u8; DIGEST32_BYTES];
    sponge.finalize_into(DOMAIN_SALTED_LEAF, &mut out);
    out
}

/// 32-byte tree-salted, index-tweaked Merkle tree over rows of `leaf_words` 8-byte LE words.
pub fn salted_merkle_tree_words(words: &[u64], leaf_words: usize, tree_salt: Digest32) -> Result<SaltedMerkleTree, Error> {
    let leaves = crate::merkle::check_leaf_shape(words.len(), leaf_words)?;
    Ok(SaltedMerkleTree::from_leaves(tree_salt, leaves, |j| {
        salted_leaf_digest(&tree_salt, j as u64, &words[j * leaf_words..(j + 1) * leaf_words])
    }))
}

/// First non-canonical `Fp` word (`>= p61 = 2^61 - 2^54 + 1`), as the GPU kernels report it.
pub fn validate_canonical(words: &[u64]) -> Result<(), Error> {
    validate_below(words, P)
}

/// First non-canonical Mersenne-61 word (`>= 2^61 - 1`), for the [`crate::m61_gemm`] kernels.
pub fn validate_canonical_m61(words: &[u64]) -> Result<(), Error> {
    validate_below(words, crate::m61_gemm::M61_PRIME)
}

fn validate_below(words: &[u64], modulus: u64) -> Result<(), Error> {
    let bad: Vec<usize> = words.iter().enumerate().filter(|(_, w)| **w >= modulus).map(|(i, _)| i).collect();
    match bad.first() {
        None => Ok(()),
        Some(&index) => Err(Error::NonCanonical { index, count: bad.len() }),
    }
}

/// Batched `Ring71Coeff::to_ntt` (`70` coeff words -> `144` CRT slot words per ring), matching
/// `dsig_lattice_pcs::ring71::Ring71Coeff::to_ntt` bit-for-bit.
pub fn ring_ntt_words(words: &[u64]) -> Result<Vec<u64>, Error> {
    if !words.len().is_multiple_of(DEG71) || words.is_empty() {
        return Err(Error::Shape(format!("{} words is not a positive multiple of {DEG71}", words.len())));
    }
    validate_canonical(words)?;
    let tab = ntt_tables();
    let rings: Vec<[u64; CRT71_LEN]> = par::map_range(words.len() / DEG71, 256, |r| {
        let raw: [Fp; DEG71] = core::array::from_fn(|i| Fp::from_canonical(words[r * DEG71 + i]).expect("validated"));
        let mut lo = [Fp::ZERO; 128];
        for i in 0..DEG71 {
            lo[i.reverse_bits() >> (usize::BITS - 7)] = raw[i];
        }
        for s in 0..7 {
            let half = 1usize << s;
            for b in 0..64 {
                let base = (b / half) * 2 * half;
                let j = b % half;
                let u = lo[base + j];
                let v = lo[base + j + half] * Fp::new(tab[32 + 64 * s + j]);
                lo[base + j] = u + v;
                lo[base + j + half] = u - v;
            }
        }
        let mut hi = [Fp::ZERO; 16];
        for t in 0..16 {
            let mut acc = raw[t]
                + raw[16 + t] * Fp::new(tab[1])
                + raw[32 + t] * Fp::new(tab[2])
                + raw[48 + t] * Fp::new(tab[3]);
            if t < 6 {
                acc += raw[64 + t] * Fp::new(tab[4]);
            }
            hi[t.reverse_bits() >> (usize::BITS - 4)] = acc * Fp::new(tab[16 + t]);
        }
        for s in 0..4 {
            let half = 1usize << s;
            for b in 0..8 {
                let base = (b / half) * 2 * half;
                let j = b % half;
                let u = hi[base + j];
                let v = hi[base + j + half] * Fp::new(tab[32 + 64 * s + j]);
                hi[base + j] = u + v;
                hi[base + j + half] = u - v;
            }
        }
        let mut out = [0u64; CRT71_LEN];
        for i in 0..128 {
            out[i] = lo[i].value();
        }
        for i in 0..16 {
            out[128 + i] = hi[i].value();
        }
        out
    });
    Ok(rings.into_iter().flatten().collect())
}

#[inline]
fn bit_reverse(i: usize, bits: usize) -> usize {
    if bits == 0 { 0 } else { i.reverse_bits() >> (usize::BITS as usize - bits) }
}

fn ntt_dif_slice(values: &mut [Fp]) {
    let n = values.len();
    let mut len = n;
    while len >= 2 {
        let w_len = Fp::two_adic_generator(len.trailing_zeros() as usize);
        let half = len / 2;
        let twiddles: Vec<Fp> = core::iter::successors(Some(Fp::ONE), |w| Some(*w * w_len)).take(half).collect();
        for chunk in values.chunks_mut(len) {
            let (lo, hi) = chunk.split_at_mut(half);
            for ((a, b), &w) in lo.iter_mut().zip(hi.iter_mut()).zip(&twiddles) {
                let (x, y) = (*a, *b);
                *a = x + y;
                *b = (x - y) * w;
            }
        }
        len /= 2;
    }
}

/// CPU reference of WHIR `into_fibers(encode(coeffs, log_domain), fold_k)` (words only).
pub fn whir_lde_words(coeffs: &[u64], log_domain: usize, fold_k: usize) -> Result<Vec<u64>, Error> {
    let (n_domain, log_block) = crate::whir::check_whir_lde_shape(coeffs.len(), log_domain, fold_k)?;
    validate_canonical(coeffs)?;
    let s = log_domain - log_block;
    let num_blocks = 1usize << s;
    let block = 1usize << log_block;
    let blocks_vec: Vec<Vec<Fp>> = par::map_range(num_blocks, 1, |b| {
        let mut blk = vec![Fp::ZERO; block];
        let shift = Fp::two_adic_generator(log_domain).pow(bit_reverse(b, s) as u64);
        let mut g = Fp::ONE;
        for (o, &cw) in blk.iter_mut().zip(coeffs) {
            *o = Fp::from_canonical(cw).expect("validated") * g;
            g *= shift;
        }
        ntt_dif_slice(&mut blk);
        blk
    });
    let code_br: Vec<Fp> = blocks_vec.into_iter().flatten().collect();
    let width = 1usize << fold_k;
    let mut fibers = vec![0u64; n_domain];
    par::for_each_chunk_mut(&mut fibers, 4096, |off, chunk| {
        for (i, o) in chunk.iter_mut().enumerate() {
            let idx = off + i;
            let j = idx >> fold_k;
            let st = if fold_k == 0 { 0 } else { idx & (width - 1) };
            let blk = bit_reverse(j, log_domain - fold_k) << fold_k;
            *o = code_br[blk | bit_reverse(st, fold_k)].value();
        }
    });
    Ok(fibers)
}

/// CPU reference of WHIR `into_fibers(encode(coeffs, log_domain), fold_k)` + 50-byte (`400`-bit) `MerkleTree`.
pub fn whir_lde_commit_words(
    coeffs: &[u64],
    log_domain: usize,
    fold_k: usize,
) -> Result<(Vec<u64>, MerkleTree), Error> {
    let fibers = whir_lde_words(coeffs, log_domain, fold_k)?;
    let width = 1usize << fold_k;
    let leaves = 1usize << (log_domain - fold_k);
    let tree = MerkleTree::from_leaves(leaves, |j| {
        leaf_digest(&fibers[j * width..(j + 1) * width])
    });
    Ok((fibers, tree))
}

/// CPU reference of ZK WHIR round-0 commitment: `Z^` fibers, `R^(y_j)` mask evaluations, and the
/// 50-byte (`400`-bit) `TurboSHAKE256` Merkle tree over `(tree_nonce | salt_j | fiber_j | mask_j)`.
pub fn whir_lde_commit_zk_words(
    coeffs: &[u64],
    mask_coeffs: &[Ext5],
    log_domain: usize,
    fold_k: usize,
    tree_nonce: [u8; 32],
    salts: &[[u8; 32]],
) -> Result<(Vec<u64>, Vec<Ext5>, MerkleTree), Error> {
    let fibers = whir_lde_words(coeffs, log_domain, fold_k)?;
    let log_leaves = log_domain - fold_k;
    let leaves = 1usize << log_leaves;
    let width = 1usize << fold_k;
    if salts.len() != leaves {
        return Err(Error::Shape(format!("ZK WHIR salts len {} != {leaves} leaves", salts.len())));
    }
    if mask_coeffs.len() > leaves {
        return Err(Error::Shape(format!("ZK WHIR mask len {} exceeds {leaves} leaves", mask_coeffs.len())));
    }
    let mask_values = if mask_coeffs.is_empty() {
        vec![Ext5::ZERO; leaves]
    } else {
        let mut limbs_out: [Vec<u64>; 5] = Default::default();
        for (c, slot) in limbs_out.iter_mut().enumerate() {
            let limb_coeffs: Vec<u64> = mask_coeffs.iter().map(|e| e.0[c].value()).collect();
            *slot = whir_lde_words(&limb_coeffs, log_leaves, 0)?;
        }
        par::map_range(leaves, 1 << 12, |j| {
            Ext5(core::array::from_fn(|c| {
                Fp::from_canonical(limbs_out[c][j]).expect("validated")
            }))
        })
    };
    let zk_rows = crate::whir::pack_zk_whir_leaf_words(&tree_nonce, salts, &fibers, &mask_values, width);
    let tree = merkle_tree_words(&zk_rows, width + crate::whir::ZK_WHIR_LEAF_OVERHEAD_WORDS)?;
    Ok((fibers, mask_values, tree))
}

fn fold_one_fiber(values: &[Ext5], x0: Fp, zeta: Fp, r: &[Ext5]) -> Ext5 {
    let mut cur = values.to_vec();
    let inv_two = Fp::TWO.inverse();
    let (mut x0_inv, mut zeta_inv) = (x0.inverse(), zeta.inverse());
    for ri in r {
        let half = cur.len() / 2;
        let mut scale = x0_inv * inv_two;
        let mut next = Vec::with_capacity(half);
        for s in 0..half {
            let (a, b) = (cur[s], cur[s + half]);
            next.push((a + b) * inv_two + *ri * ((a - b) * scale));
            scale *= zeta_inv;
        }
        cur = next;
        x0_inv = x0_inv * x0_inv;
        zeta_inv = zeta_inv * zeta_inv;
    }
    cur[0]
}

/// CPU reference of batched WHIR `fold_fiber` over `Fp` fiber words.
pub fn whir_fold_fp_words(fibers: &[u64], log_domain: usize, fold_k: usize, r: &[Ext5]) -> Result<Vec<Ext5>, Error> {
    let leaves = crate::whir::check_whir_fold_shape(fibers.len(), log_domain, fold_k, r.len())?;
    validate_canonical(fibers)?;
    let width = 1usize << fold_k;
    let w = Fp::two_adic_generator(log_domain);
    let zeta = Fp::two_adic_generator(fold_k);
    Ok(par::map_range(leaves, 256, |j| {
        let x0 = w.pow(j as u64);
        let vals: Vec<Ext5> = fibers[j * width..(j + 1) * width]
            .iter()
            .map(|&v| Ext5::from_base(Fp::from_canonical(v).expect("validated")))
            .collect();
        fold_one_fiber(&vals, x0, zeta, r)
    }))
}

/// CPU reference of batched WHIR `fold_fiber` over `Ext5` fibers.
pub fn whir_fold_ext5(fibers: &[Ext5], log_domain: usize, fold_k: usize, r: &[Ext5]) -> Result<Vec<Ext5>, Error> {
    let leaves = crate::whir::check_whir_fold_shape(fibers.len(), log_domain, fold_k, r.len())?;
    let width = 1usize << fold_k;
    let w = Fp::two_adic_generator(log_domain);
    let zeta = Fp::two_adic_generator(fold_k);
    Ok(par::map_range(leaves, 256, |j| {
        let x0 = w.pow(j as u64);
        fold_one_fiber(&fibers[j * width..(j + 1) * width], x0, zeta, r)
    }))
}

/// Reference CPU degree-2 product sumcheck `pair_products` over `BinExt`.
pub fn binext_pair_products(w: &[BinExt], m: &[BinExt]) -> Result<[BinExt; 3], Error> {
    if w.len() != m.len() || w.is_empty() || !w.len().is_multiple_of(2) {
        return Err(Error::Shape(format!("pair_products requires equal non-empty even lengths, got {} and {}", w.len(), m.len())));
    }
    Ok(dsig_field::sumcheck::pair_products(w, m))
}

#[inline]
fn m61_reduce_product(x: u128) -> u64 {
    use crate::m61_gemm::M61_PRIME;
    let folded = ((x as u64) & M61_PRIME) + ((x >> 61) as u64);
    let r = (folded & M61_PRIME) + (folded >> 61);
    if r >= M61_PRIME { r - M61_PRIME } else { r }
}

#[inline]
fn m61_add(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= crate::m61_gemm::M61_PRIME { s - crate::m61_gemm::M61_PRIME } else { s }
}

fn m61_gemm_terms(
    m: usize,
    k: usize,
    n: usize,
    terms: &[(&[u64], &[u64])],
    ytrans: bool,
) -> Result<Vec<u64>, Error> {
    for &(a, b) in terms {
        crate::m61_gemm::check_gemm_shape(m, k, n, a.len(), b.len(), ytrans)?;
        validate_canonical_m61(a)?;
        validate_canonical_m61(b)?;
    }
    let out_len = m.checked_mul(n).ok_or_else(|| Error::Shape("M*N overflows usize".into()))?;
    Ok(par::map_range(out_len, 256, |idx| {
        let (i, j) = (idx / n, idx % n);
        let mut acc = 0u64;
        for &(a, b) in terms {
            for t in 0..k {
                let bv = if ytrans { b[j * k + t] } else { b[t * n + j] };
                acc = m61_add(acc, m61_reduce_product((a[i * k + t] as u128) * (bv as u128)));
            }
        }
        acc
    }))
}

/// Independent CPU reference of `C = A * B mod (2^61 - 1)`.
pub fn m61_gemm_words(
    m: usize,
    k: usize,
    n: usize,
    a: &[u64],
    b: &[u64],
    ytrans: bool,
) -> Result<Vec<u64>, Error> {
    m61_gemm_terms(m, k, n, &[(a, b)], ytrans)
}

/// Independent CPU reference of replicated `A0*B0 + A0*B1 + A1*B0 mod (2^61 - 1)`.
pub fn m61_gemm2_words(
    m: usize,
    k: usize,
    n: usize,
    a0: &[u64],
    b0: &[u64],
    a1: &[u64],
    b1: &[u64],
    ytrans: bool,
) -> Result<Vec<u64>, Error> {
    m61_gemm_terms(m, k, n, &[(a0, b0), (a0, b1), (a1, b0)], ytrans)
}

/// Independent CPU reference of `X1*A + X2*B mod (2^61 - 1)`, the dark-3pc-core bridge mode.
pub fn m61_gemm_sum2_words(
    m: usize,
    k: usize,
    n: usize,
    x1: &[u64],
    a: &[u64],
    x2: &[u64],
    b: &[u64],
    ytrans: bool,
) -> Result<Vec<u64>, Error> {
    m61_gemm_terms(m, k, n, &[(x1, a), (x2, b)], ytrans)
}

/// Reference CPU bit-packed `GF(2)` matrix multiplication `C = A * B mod 2`
/// (`A`: `m_rows x (k_bits/32)`, `B`: `k_bits x (n_bits/32)`, `C`: `m_rows x (n_bits/32)`).
pub fn gf2_matmul_packed(
    m_rows: usize,
    k_bits: usize,
    n_bits: usize,
    a_packed: &[u32],
    b_packed: &[u32],
) -> Result<Vec<u32>, Error> {
    if !k_bits.is_multiple_of(32) || !n_bits.is_multiple_of(32) {
        return Err(Error::Shape(format!("k_bits ({k_bits}) and n_bits ({n_bits}) must be multiples of 32")));
    }
    let k_words = k_bits / 32;
    let n_words = n_bits / 32;
    if a_packed.len() != m_rows * k_words || b_packed.len() != k_bits * n_words {
        return Err(Error::Shape("packed matrix length mismatch".into()));
    }
    let mut out = vec![0u32; m_rows * n_words];
    for r in 0..m_rows {
        let a_row = &a_packed[r * k_words..(r + 1) * k_words];
        let c_row = &mut out[r * n_words..(r + 1) * n_words];
        for (kw, &aw) in a_row.iter().enumerate() {
            let mut bits = aw;
            while bits != 0 {
                let bit = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                let k = kw * 32 + bit;
                let b_row = &b_packed[k * n_words..(k + 1) * n_words];
                for (dst, &src) in c_row.iter_mut().zip(b_row) {
                    *dst ^= src;
                }
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::poly::horner;
    use dsig_field::rng::SplitMix64;

    fn states(n: usize, seed: u64) -> Vec<State> {
        let mut rng = SplitMix64::new(seed);
        (0..n).map(|_| core::array::from_fn(|_| rng.next_u64())).collect()
    }

    #[test]
    fn bitsliced_trace_matches_scalar_rounds_and_prover_outputs() {
        for variant in [Variant::TurboShake12, Variant::Keccak24] {
            for n in [1usize, 8, 128] {
                let inp = states(n, n as u64);
                let (rounds, _) = trace_rounds(variant).unwrap();
                let nat = keccak_states(variant, &inp).unwrap();
                let bits = keccak_trace_bitsliced(variant, &inp).unwrap();
                for i in 0..n {
                    for l in 0..=rounds {
                        let blk = (i / 64 * (rounds + 1) + l) * STATE_BITS;
                        for j in 0..STATE_BITS {
                            assert_eq!((bits[blk + j] >> (i % 64)) & 1, (nat[i * (rounds + 1) + l][j / 64] >> (j % 64)) & 1);
                        }
                    }
                }
                let mut t = dsig_binfield::BinTranscript::new(b"dsig-vulkan/cpu-test");
                let (b, _) = dsig_keccak_gkr::prove(variant, b"stmt", &inp, &mut t);
                for i in 0..n {
                    assert_eq!(b.outputs[i], nat[i * (rounds + 1) + rounds]);
                }
            }
        }
    }

    /// The round against its definition, summed bit by bit over a small trace.
    #[test]
    fn chi_round_matches_its_definition() {
        let n = 128;
        let inp = states(n, 5);
        let bits = keccak_trace_bitsliced(Variant::Keccak24, &inp).unwrap();
        let mut rng = SplitMix64::new(9);
        let mut ext = || BinExt(core::array::from_fn(|_| dsig_binfield::GF2_64(rng.next_u64())));
        let rx: Vec<BinExt> = (0..11).map(|_| ext()).collect();
        let rb: Vec<BinExt> = (0..7).map(|_| ext()).collect();
        let layer = 23;
        let sums = gkr_chi_round(&bits, n, 25, layer, &rx, &rb).unwrap();
        let (ex, eb) = (eq_table(&rx), eq_table(&rb[1..]));
        let (mut c0, mut c1, mut c2) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
        for g in 0..n / 64 {
            let base = (g * 25 + layer) * STATE_BITS;
            let blk: &Block = bits[base..base + STATE_BITS].try_into().unwrap();
            let (w0, w1, w2) = bitsliced::chi_inputs(blk);
            for j in 0..STATE_BITS {
                for q in 0..32 {
                    let bit = |w: &Block, h: usize| (w[j] >> (2 * q + h)) & 1 == 1;
                    let chi = |h: usize| bit(&w0, h) ^ (!bit(&w1, h) & bit(&w2, h));
                    let quad = (bit(&w1, 0) ^ bit(&w1, 1)) & (bit(&w2, 0) ^ bit(&w2, 1));
                    let e = ex[j] * eb[32 * g + q];
                    if chi(0) {
                        c0 ^= e;
                    }
                    if chi(0) ^ chi(1) ^ quad {
                        c1 ^= e;
                    }
                    if quad {
                        c2 ^= e;
                    }
                }
            }
        }
        assert_eq!((sums.c0, sums.c1, sums.c2), (c0, c1, c2));
        let mut bad = bits.clone();
        bad[layer * STATE_BITS + 77] ^= 1 << 3;
        assert_ne!(gkr_chi_round(&bad, n, 25, layer, &rx, &rb).unwrap(), sums);
    }

    #[test]
    fn ring_ntt_matches_ring71_and_rejects_non_canonical() {
        let mut rng = SplitMix64::new(9);
        let words: Vec<u64> = (0..4 * DEG71).map(|_| rng.next_u64() % P).collect();
        let f = ring_ntt_words(&words).unwrap();
        assert_eq!(f.len(), 4 * CRT71_LEN);
        for r in 0..4 {
            let raw: [Fp; DEG71] = core::array::from_fn(|i| Fp::from_canonical(words[r * DEG71 + i]).unwrap());
            let want = dsig_lattice_pcs::ring71::Ring71Coeff(raw).to_ntt().0.map(Fp::value);
            assert_eq!(&f[r * CRT71_LEN..(r + 1) * CRT71_LEN], &want);
        }
        let mut bad = words.clone();
        bad[70] = P;
        bad[200] = u64::MAX;
        assert_eq!(ring_ntt_words(&bad), Err(Error::NonCanonical { index: 70, count: 2 }));
    }

    #[test]
    fn whir_zk_lde_commit_matches_dsig_whir_bit_for_bit() {
        let params = dsig_whir::WhirParams::new(10, true).unwrap();
        let mut rng = dsig_field::rng::XofRng::from_seed([0x33; 32]);
        let evals: Vec<Fp> = (0..1 << 10).map(|_| rng.fp()).collect();
        let mut rng_cpu = dsig_field::rng::XofRng::from_seed([0x77; 32]);
        let (comm_whir, _) = dsig_whir::commit(&params, &evals, &mut rng_cpu);

        let mut rng_ref = dsig_field::rng::XofRng::from_seed([0x77; 32]);
        let r0 = params.schedule.rounds[0];
        let mut coeffs = evals;
        dsig_whir::domain::mobius(&mut coeffs);
        let blinding = dsig_whir::zk::Blinding::sample(
            &mut rng_ref,
            params.schedule.blind_cells,
            params.schedule.mask_dim,
            r0.fibers(),
        );
        coeffs.extend_from_slice(&blinding.blinders);
        let coeff_words: Vec<u64> = coeffs.iter().map(|c| c.value()).collect();
        let (_fibers, _mask_vals, tree) = whir_lde_commit_zk_words(
            &coeff_words,
            &blinding.mask,
            r0.log_domain,
            r0.fold_vars,
            blinding.tree_nonce,
            &blinding.salts,
        )
        .unwrap();
        assert_eq!(tree.root(), comm_whir.root);
        assert_eq!(Some(blinding.tree_nonce), comm_whir.tree_nonce);
    }

    #[test]
    fn merkle_words_match_field_leaves() {
        let mut rng = SplitMix64::new(2);
        let rows: Vec<Fp> = (0..16 * 20).map(|_| rng.fp()).collect();
        let words: Vec<u64> = rows.iter().map(|f| f.value()).collect();
        let tree = merkle_tree_words(&words, 20).unwrap();
        let direct = MerkleTree::from_leaves(16, |j| dsig_field::merkle::hash_field_leaf(&rows[20 * j..20 * j + 20]));
        assert_eq!(tree.root(), direct.root());
        let salt = [0xA5u8; 32];
        let stree = salted_merkle_tree_words(&words, 20, salt).unwrap();
        let sdirect = SaltedMerkleTree::from_leaves(salt, 16, |j| {
            dsig_field::merkle::hash_salted_field_leaf(&salt, j as u64, &rows[20 * j..20 * j + 20])
        });
        assert_eq!(stree.root(), sdirect.root());
    }

    #[test]
    fn whir_lde_and_fold_match_polynomial_algebra() {
        let mut rng = SplitMix64::new(77);
        let coeffs_fp: Vec<Fp> = (0..64).map(|_| rng.fp()).collect();
        let coeffs_w: Vec<u64> = coeffs_fp.iter().map(|f| f.value()).collect();
        let (fibers, _tree) = whir_lde_commit_words(&coeffs_w, 8, 3).unwrap();
        let w = Fp::two_adic_generator(8);
        let zeta = Fp::two_adic_generator(3);
        let coeffs_ext: Vec<Ext5> = coeffs_fp.iter().map(|&c| Ext5::from_base(c)).collect();
        for j in [0usize, 1, 13, 31] {
            let x0 = w.pow(j as u64);
            for s in 0..8usize {
                let pt = x0 * zeta.pow(s as u64);
                assert_eq!(Fp::new(fibers[8 * j + s]), coeffs_fp.iter().rev().fold(Fp::ZERO, |acc, &c| acc * pt + c));
            }
        }
        let r: Vec<Ext5> = (0..3).map(|_| rng.ext5()).collect();
        let folded_evals = whir_fold_fp_words(&fibers, 8, 3, &r).unwrap();
        // Monomial folding of coeffs by r (3 variables) then evaluation at y_j = w^(8*j).
        let mut cur = coeffs_ext;
        for &ri in &r {
            cur = cur.chunks(2).map(|c| c[0] + ri * c[1]).collect();
        }
        let wy = Fp::two_adic_generator(5);
        for (j, &fe) in folded_evals.iter().enumerate() {
            assert_eq!(fe, horner(&cur, Ext5::from_base(wy.pow(j as u64))));
        }
    }
}
