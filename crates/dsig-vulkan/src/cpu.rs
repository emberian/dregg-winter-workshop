//! Explicit CPU reference implementations of every GPU kernel, built only on the public APIs of
//! the dsig-v2 crates. The bitsliced trace runs the shared `dsig_field::keccak::bitsliced`
//! rounds and the `k = 0` main-sumcheck round runs `dsig_keccak_gkr::FirstLaneRound`, the
//! prover's own kernels, so CPU timings measure the production code path; the tests tie it to
//! the prover through its public proof bytes.

use dsig_binfield::BinExt;
use dsig_binfield::poly::eq_table;
use dsig_field::ext5::Ext5;
use dsig_field::fp::{Fp, P};
use dsig_field::keccak::bitsliced::{self, Block};
use dsig_field::keccak::{DIGEST32_BYTES, DOMAIN_SALTED_LEAF, Digest, Digest32, RC, Sponge, State, hash_leaf, round};
use dsig_field::merkle::{MerkleTree, SaltedMerkleTree};
use dsig_field::par;
use dsig_keccak_gkr::{FirstLaneRound, Variant};
use dsig_lattice_pcs::params::{AkitaParams, GENERAL_LIMBS, LEAF_SCALARS_PER_RING, LIMB_BITS};
use dsig_lattice_pcs::ring71::{CRT71_LEN, DEG71, Ring71Coeff, Ring71Ntt, decompose_balanced71_into, dot71};

use crate::Error;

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

/// The `k = 0` branch of the prover's main sumcheck on trace layer `layer` (the prover's
/// `layer_idx - 1`) at target point `(rx, rb)`, with `need_c1` always on.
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

/// First non-canonical word, as the GPU kernels report it.
pub fn validate_canonical(words: &[u64]) -> Result<(), Error> {
    let bad: Vec<usize> = words.iter().enumerate().filter(|(_, w)| **w >= P).map(|(i, _)| i).collect();
    match bad.first() {
        None => Ok(()),
        Some(&index) => Err(Error::NonCanonical { index, count: bad.len() }),
    }
}

/// Batched `Ring71Coeff::to_ntt` (`70` coeff words -> `144` CRT slot words per ring).
pub fn ring_ntt_words(words: &[u64]) -> Result<Vec<u64>, Error> {
    if !words.len().is_multiple_of(DEG71) || words.is_empty() {
        return Err(Error::Shape(format!("{} words is not a positive multiple of {DEG71}", words.len())));
    }
    validate_canonical(words)?;
    let rings: Vec<[u64; CRT71_LEN]> = par::map_range(words.len() / DEG71, 256, |r| {
        let coeffs: [Fp; DEG71] = core::array::from_fn(|i| Fp::from_canonical(words[r * DEG71 + i]).expect("validated"));
        Ring71Coeff(coeffs).to_ntt().0.map(Fp::value)
    });
    Ok(rings.into_iter().flatten().collect())
}

/// Tier-1 leaf commitments of `commit_fp` (`AkitaProverState::tier1`): per row, balanced
/// base-`2^11` decomposition into `GENERAL_LIMBS` `Ring71` limbs, CRT NTT, and `A_ntt` Ajtai
/// product.
pub fn akita_tier1(params: &AkitaParams, evals: &[Fp]) -> Result<Vec<Vec<Ring71Coeff>>, Error> {
    let shape = params.shape;
    crate::ring::check_akita_shape(params, evals.len())?;
    let n_col = shape.n_col;
    Ok(par::map_range(shape.m_rows, 1, |row| {
        let mut limbs = vec![Ring71Coeff::ZERO; GENERAL_LIMBS * n_col];
        let mut split = [Ring71Coeff::ZERO; GENERAL_LIMBS];
        for col in 0..n_col {
            let base = (row * n_col + col) * LEAF_SCALARS_PER_RING;
            let mut raw = [Fp::ZERO; DEG71];
            raw[..LEAF_SCALARS_PER_RING].copy_from_slice(&evals[base..base + LEAF_SCALARS_PER_RING]);
            decompose_balanced71_into(&Ring71Coeff(raw), LIMB_BITS, &mut split);
            for l in 0..GENERAL_LIMBS {
                limbs[l * n_col + col] = split[l];
            }
        }
        let ntt_vec: Vec<Ring71Ntt> = limbs.iter().map(Ring71Coeff::to_ntt).collect();
        params.a_ntt.iter().map(|arow| dot71(&arow[..ntt_vec.len()], &ntt_vec)).collect()
    }))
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

/// CPU reference of WHIR `into_fibers(encode(coeffs, log_domain), fold_k)` + 32-byte `SaltedMerkleTree`.
pub fn whir_lde_commit_words(
    coeffs: &[u64],
    log_domain: usize,
    fold_k: usize,
    tree_salt: Digest32,
) -> Result<(Vec<u64>, SaltedMerkleTree), Error> {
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
    let leaves = 1usize << (log_domain - fold_k);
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
    let tree = SaltedMerkleTree::from_leaves(tree_salt, leaves, |j| {
        salted_leaf_digest(&tree_salt, j as u64, &fibers[j * width..(j + 1) * width])
    });
    Ok((fibers, tree))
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

    #[test]
    fn chi_round_matches_the_prover_first_main_message() {
        let n = 128;
        let inp = states(n, 5);
        let variant = Variant::Keccak24;
        let bits = keccak_trace_bitsliced(variant, &inp).unwrap();
        let t0 = dsig_binfield::BinTranscript::new(b"dsig-vulkan/round-test");
        let mut tp = t0.clone();
        let (_, proof) = dsig_keccak_gkr::prove(variant, b"stmt", &inp, &mut tp);
        let mut tv = t0.clone();
        let point = crate::gkr::initial_point(variant, 7, b"stmt", &mut tv);
        let sums = gkr_chi_round(&bits, n, 25, 23, &point[..11], &point[11..]).unwrap();
        assert!(crate::gkr::check_first_round(&proof, &sums));
        let mut bad = bits.clone();
        bad[23 * STATE_BITS + 77] ^= 1 << 3;
        let tampered = gkr_chi_round(&bad, n, 25, 23, &point[..11], &point[11..]).unwrap();
        assert!(!crate::gkr::check_first_round(&proof, &tampered));
    }

    #[test]
    fn ring_ntt_matches_ring71_and_rejects_non_canonical() {
        let mut rng = SplitMix64::new(9);
        let words: Vec<u64> = (0..4 * DEG71).map(|_| rng.next_u64() % P).collect();
        let f = ring_ntt_words(&words).unwrap();
        assert_eq!(f.len(), 4 * CRT71_LEN);
        let mut bad = words.clone();
        bad[70] = P;
        bad[200] = u64::MAX;
        assert_eq!(ring_ntt_words(&bad), Err(Error::NonCanonical { index: 70, count: 2 }));
    }

    #[test]
    fn akita_tier1_matches_commit_fp() {
        let params = AkitaParams::setup(12, [3; 32]).unwrap();
        let mut rng = SplitMix64::new(4);
        let evals: Vec<Fp> = (0..1 << 12).map(|_| rng.fp()).collect();
        let st = dsig_lattice_pcs::commit::commit_fp(&params, &evals, [1; 32]);
        assert_eq!(akita_tier1(&params, &evals).unwrap(), st.tier1);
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
        let (fibers, _tree) = whir_lde_commit_words(&coeffs_w, 8, 3, [0x5Au8; 32]).unwrap();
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
