//! Explicit CPU reference implementations of every GPU kernel, built only on the public APIs of
//! the dsig-v2 crates. Where the prover's own routine is crate-private (the bitsliced trace and
//! the `k = 0` main-sumcheck round of dsig-keccak-gkr), this module carries the same algorithm
//! (same bit layout, same byte lookup tables, same `par` chunking), so CPU timings measure the
//! production code path; the tests tie it to the prover through its public proof bytes.

use dsig_binfield::BinExt;
use dsig_binfield::poly::eq_table;
use dsig_field::fp::{Fp, P};
use dsig_field::keccak::{Digest, PI_SRC, RC, RHO, State, hash_leaf, round};
use dsig_field::merkle::MerkleTree;
use dsig_field::par;
use dsig_keccak_gkr::Variant;
use dsig_lattice_pcs::params::{AkitaParams, GENERAL_LIMBS, LIMB_BITS, SIS_RANK};
use dsig_lattice_pcs::ring64::{RING_DIM, Ring64Coeff, Ring64Ntt, decompose_balanced, dot_ring_ntt};

use crate::Error;

/// Bitsliced state bits per block word table.
pub const STATE_BITS: usize = 1600;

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

type BitsBlock = [u64; STATE_BITS];

struct Maps {
    rho_pi_src: [u16; STATE_BITS],
    next1: [u16; STATE_BITS],
    next2: [u16; STATE_BITS],
}

fn maps() -> &'static Maps {
    static M: std::sync::OnceLock<Maps> = std::sync::OnceLock::new();
    M.get_or_init(|| {
        let mut m = Maps { rho_pi_src: [0; STATE_BITS], next1: [0; STATE_BITS], next2: [0; STATE_BITS] };
        for y in 0..5 {
            for x in 0..5 {
                let lane = x + 5 * y;
                let src = PI_SRC[lane];
                let rot = RHO[src] as usize;
                for z in 0..64 {
                    let j = 64 * lane + z;
                    m.rho_pi_src[j] = (64 * src + (z + 64 - rot) % 64) as u16;
                    m.next1[j] = (64 * ((x + 1) % 5 + 5 * y) + z) as u16;
                    m.next2[j] = (64 * ((x + 2) % 5 + 5 * y) + z) as u16;
                }
            }
        }
        m
    })
}

fn linear_step(below: &BitsBlock) -> BitsBlock {
    let m = maps();
    let mut c = [[0u64; 64]; 5];
    for x in 0..5 {
        for z in 0..64 {
            c[x][z] = below[64 * x + z] ^ below[64 * (x + 5) + z] ^ below[64 * (x + 10) + z] ^ below[64 * (x + 15) + z] ^ below[64 * (x + 20) + z];
        }
    }
    let mut t = *below;
    for x in 0..5 {
        for z in 0..64 {
            let d = c[(x + 4) % 5][z] ^ c[(x + 1) % 5][(z + 63) % 64];
            for y in 0..5 {
                t[64 * (x + 5 * y) + z] ^= d;
            }
        }
    }
    let mut b = [0u64; STATE_BITS];
    for j in 0..STATE_BITS {
        b[j] = t[m.rho_pi_src[j] as usize];
    }
    b
}

fn chi_inputs(below: &BitsBlock) -> (BitsBlock, BitsBlock, BitsBlock) {
    let m = maps();
    let b = linear_step(below);
    let mut w1 = [0u64; STATE_BITS];
    let mut w2 = [0u64; STATE_BITS];
    for j in 0..STATE_BITS {
        w1[j] = b[m.next1[j] as usize];
        w2[j] = b[m.next2[j] as usize];
    }
    (b, w1, w2)
}

fn round_bitsliced(below: &BitsBlock, rc: u64, mask: u64) -> BitsBlock {
    let (w0, w1, w2) = chi_inputs(below);
    let mut out = [0u64; STATE_BITS];
    for j in 0..STATE_BITS {
        out[j] = (w0[j] ^ (!w1[j] & w2[j])) & mask;
    }
    for z in 0..64 {
        if (rc >> z) & 1 == 1 {
            out[z] ^= mask;
        }
    }
    out
}

fn pack_64_states(states: &[State]) -> BitsBlock {
    let mut blk = [0u64; STATE_BITS];
    for (inst, s) in states.iter().enumerate() {
        for w in 0..25 {
            let mut lane = s[w];
            while lane != 0 {
                let z = lane.trailing_zeros() as usize;
                blk[64 * w + z] |= 1u64 << inst;
                lane &= lane - 1;
            }
        }
    }
    blk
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
        let mut cur = pack_64_states(&inputs[start..(start + 64).min(count)]);
        let mut out = Vec::with_capacity((rounds + 1) * STATE_BITS);
        out.extend_from_slice(&cur);
        for &rc in &RC[rc0..rc0 + rounds] {
            cur = round_bitsliced(&cur, rc, mask);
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

#[inline(always)]
fn even_bits(mut x: u64) -> u32 {
    x &= 0x5555_5555_5555_5555;
    x = (x | (x >> 1)) & 0x3333_3333_3333_3333;
    x = (x | (x >> 2)) & 0x0f0f_0f0f_0f0f_0f0f;
    x = (x | (x >> 4)) & 0x00ff_00ff_00ff_00ff;
    x = (x | (x >> 8)) & 0x0000_ffff_0000_ffff;
    (x | (x >> 16)) as u32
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
    let eq_x = eq_table(rx);
    let eq_sub = eq_table(&rb[1..6]);
    let eq_blk = eq_table(&rb[6..]);
    let mut sub_lut = [[BinExt::ZERO; 256]; 4];
    for b in 0..4 {
        for mask in 1usize..256 {
            let bit = mask.trailing_zeros() as usize;
            sub_lut[b][mask] = sub_lut[b][mask & (mask - 1)] ^ eq_sub[8 * b + bit];
        }
    }
    let eval_u32 = |w: u32| -> BinExt {
        let b = w.to_le_bytes();
        sub_lut[0][b[0] as usize] ^ sub_lut[1][b[1] as usize] ^ sub_lut[2][b[2] as usize] ^ sub_lut[3][b[3] as usize]
    };
    let (c0, c1, c2) = par::fold_range(
        blocks,
        4,
        || (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO),
        |(a0, a1, a2), g| {
            let base = (g * layers + layer) * STATE_BITS;
            let blk: &BitsBlock = trace[base..base + STATE_BITS].try_into().unwrap();
            let (w0, w1, w2) = chi_inputs(blk);
            let (mut b0, mut b1, mut b2) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
            for j in 0..STATE_BITS {
                let ex = eq_x[j];
                let (w0e, w0o) = (even_bits(w0[j]), even_bits(w0[j] >> 1));
                let (w1e, w1o) = (even_bits(w1[j]), even_bits(w1[j] >> 1));
                let (w2e, w2o) = (even_bits(w2[j]), even_bits(w2[j] >> 1));
                let m0 = (w0e ^ w2e) ^ (w1e & w2e);
                let m2 = (w1e ^ w1o) & (w2e ^ w2o);
                let m1 = (w0o ^ w2o) ^ (w1o & w2o);
                if m0 != 0 {
                    b0 ^= ex * eval_u32(m0);
                }
                if m2 != 0 {
                    b2 ^= ex * eval_u32(m2);
                }
                let m1p = m0 ^ m1 ^ m2;
                if m1p != 0 {
                    b1 ^= ex * eval_u32(m1p);
                }
            }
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
    let mut buf = Vec::with_capacity(8 * words.len());
    for w in words {
        buf.extend_from_slice(&w.to_le_bytes());
    }
    hash_leaf(&buf)
}

/// First non-canonical word, as the GPU kernels report it.
pub fn validate_canonical(words: &[u64]) -> Result<(), Error> {
    let bad: Vec<usize> = words.iter().enumerate().filter(|(_, w)| **w >= P).map(|(i, _)| i).collect();
    match bad.first() {
        None => Ok(()),
        Some(&index) => Err(Error::NonCanonical { index, count: bad.len() }),
    }
}

/// Batched `Ring64Coeff::to_ntt` (or `Ring64Ntt::to_coeff` when `inverse`) over rings of 64
/// canonical words.
pub fn ring_ntt_words(words: &[u64], inverse: bool) -> Result<Vec<u64>, Error> {
    if !words.len().is_multiple_of(RING_DIM) {
        return Err(Error::Shape(format!("{} words is not a whole number of rings", words.len())));
    }
    validate_canonical(words)?;
    let rings: Vec<[u64; RING_DIM]> = par::map_range(words.len() / RING_DIM, 256, |r| {
        let coeffs: [Fp; RING_DIM] = core::array::from_fn(|i| Fp::from_canonical(words[r * RING_DIM + i]).expect("validated"));
        let out = if inverse { Ring64Ntt(coeffs).to_coeff().0 } else { Ring64Coeff(coeffs).to_ntt().0 };
        out.map(Fp::value)
    });
    Ok(rings.into_iter().flatten().collect())
}

/// Tier-1 leaf commitments of `commit_fp` (`AkitaProverState::tier1`): per slice, balanced
/// base-`2^11` decomposition into `GENERAL_LIMBS` limbs, NTT, and the `A_2` Ajtai product.
pub fn akita_tier1(params: &AkitaParams, evals: &[Fp]) -> Result<Vec<[Ring64Ntt; SIS_RANK]>, Error> {
    let shape = params.shape;
    crate::ring::check_akita_shape(params, evals.len())?;
    let d2 = shape.d2;
    Ok(par::map_range(shape.d0 * shape.d1, 2, |s| {
        let mut limbs = vec![Ring64Coeff::ZERO; GENERAL_LIMBS * d2];
        for i2 in 0..d2 {
            let base = (s * d2 + i2) * RING_DIM;
            let raw: [Fp; RING_DIM] = evals[base..base + RING_DIM].try_into().unwrap();
            let split = decompose_balanced(&Ring64Coeff(raw), LIMB_BITS, GENERAL_LIMBS);
            for l in 0..GENERAL_LIMBS {
                limbs[l * d2 + i2] = split[l];
            }
        }
        let ntt_vec: Vec<Ring64Ntt> = limbs.iter().map(Ring64Coeff::to_ntt).collect();
        core::array::from_fn(|r| dot_ring_ntt(&params.a2_ntt[r][..ntt_vec.len()], &ntt_vec))
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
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
    fn ring_ntt_round_trips_and_rejects_non_canonical() {
        let mut rng = SplitMix64::new(9);
        let words: Vec<u64> = (0..4 * RING_DIM).map(|_| rng.next_u64() % P).collect();
        let f = ring_ntt_words(&words, false).unwrap();
        assert_eq!(ring_ntt_words(&f, true).unwrap(), words);
        let mut bad = words.clone();
        bad[70] = P;
        bad[200] = u64::MAX;
        assert_eq!(ring_ntt_words(&bad, false), Err(Error::NonCanonical { index: 70, count: 2 }));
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
    }
}
