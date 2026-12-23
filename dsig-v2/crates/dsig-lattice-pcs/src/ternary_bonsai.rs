//! `OuterLab71` commitments to matrices with entries in `{-1, 0, +1}`. A leaf ring packs 64 trits
//! and needs no digit split, and the tier-1 product adds or subtracts rotations of the key instead
//! of multiplying (`tier1_muls == 0`). The opening's sum-check enforces `w (w - 1) (w + 1) = 0`
//! ([`ColumnKind::Ternary`]), so an entry such as `2` is refused however small the norm.

mod checkpoint;
mod rotations;
const _: () = assert!(rotations::N == IDX71 && rotations::P == dsig_field::fp::P);

use alloc::vec;
use alloc::vec::Vec;

use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::par;
use dsig_field::transcript::Transcript;

use crate::commit::{OuterLab71Commitment, OuterLab71ProverState, PackedWitness, finish_root};
use crate::params::{OuterLab71Params, ColumnKind, LEAF_SCALARS_PER_RING};
use crate::prover::{OuterLab71Proof, prove_open};
use crate::ring71::{DEG71, IDX71, Ring71Coeff, fp_from_signed, reduce_cyclic};

/// Twin 64-trit bitmask representation (`pos_words[w] & neg_words[w] == 0` for all `w`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackedTernaryTile {
    pub rows: usize,
    pub cols: usize,
    pub num_rings_padded: usize,
    pub pos_words: Vec<u64>,
    pub neg_words: Vec<u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TernaryCommitStats {
    pub active_entries: usize,
    pub padded_scalars: usize,
    pub pos_adds: usize,
    pub neg_subs: usize,
    pub skipped_zeros: usize,
    pub tier1_muls: usize,
    pub prover_state_bytes: usize,
}

impl PackedTernaryTile {
    pub fn from_trits_padded(rows: usize, cols: usize, trits: &[i8], num_vars: usize) -> Option<Self> {
        let total = rows.checked_mul(cols)?;
        let padded_scalars = 1usize << num_vars;
        if trits.len() != total || total > padded_scalars || !padded_scalars.is_multiple_of(LEAF_SCALARS_PER_RING) {
            return None;
        }
        let num_rings = padded_scalars / LEAF_SCALARS_PER_RING;
        let mut pos_words = vec![0u64; num_rings];
        let mut neg_words = vec![0u64; num_rings];
        for (idx, &t) in trits.iter().enumerate() {
            let r = idx >> 6;
            let bit = 1u64 << (idx & 63);
            match t {
                0 => {}
                1 => pos_words[r] |= bit,
                -1 => neg_words[r] |= bit,
                _ => return None,
            }
        }
        Some(Self { rows, cols, num_rings_padded: num_rings, pos_words, neg_words })
    }

    /// Deterministically sample a realistic Bonsai ternary tile (`rows * cols` active trits padded
    /// with `0`s to `2^num_vars` scalars) directly into packed bitmasks (`4 MiB` at `2^24`!).
    pub fn sample_bonsai_tile(rows: usize, cols: usize, num_vars: usize, seed: u64) -> Self {
        let active = rows * cols;
        let padded = 1usize << num_vars;
        assert!(active <= padded && padded.is_multiple_of(LEAF_SCALARS_PER_RING));
        let num_rings = padded / LEAF_SCALARS_PER_RING;
        let full_active_rings = active / LEAF_SCALARS_PER_RING;
        let rem_trits = active % LEAF_SCALARS_PER_RING;

        let pairs: Vec<(u64, u64)> = par::map_range(num_rings, 4096, |w| {
            if w > full_active_rings || (w == full_active_rings && rem_trits == 0) {
                return (0u64, 0u64);
            }
            let mut st = seed ^ ((w as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15));
            let mut draw = || {
                st = st.wrapping_add(0x9e37_79b9_7f4a_7c15);
                let mut z = st;
                z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
                z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
                z ^ (z >> 31)
            };
            let (r0, r1) = (draw(), draw());
            let nz = r0 | (r1 & (r1 >> 1));
            let mut p = nz & r1;
            let mut n = nz & !r1;
            if w == full_active_rings && rem_trits < 64 {
                let mask = (1u64 << rem_trits) - 1;
                p &= mask;
                n &= mask;
            }
            (p, n)
        });

        let mut pos_words = Vec::with_capacity(num_rings);
        let mut neg_words = Vec::with_capacity(num_rings);
        for (p, n) in pairs {
            pos_words.push(p);
            neg_words.push(n);
        }
        Self { rows, cols, num_rings_padded: num_rings, pos_words, neg_words }
    }

    pub fn packed_bytes(&self) -> usize {
        (self.pos_words.len() + self.neg_words.len()) * 8
    }
}

/// Estimate heap memory held by [`OuterLab71ProverState`] in bytes.
pub fn outerlab_prover_state_bytes(st: &OuterLab71ProverState) -> usize {
    let evals_b = st.evals.len() * core::mem::size_of::<Fp>();
    let leaf_b: usize = st
        .leaf_limbs
        .iter()
        .map(|v| v.len() * core::mem::size_of::<Ring71Coeff>())
        .sum();
    let t1_b: usize = st
        .tier1
        .iter()
        .map(|v| v.len() * core::mem::size_of::<Ring71Coeff>())
        .sum();
    let gt_b = (st.g_t.len() + st.blinders.len() + st.g_m.len()) * core::mem::size_of::<Ring71Coeff>();
    evals_b + leaf_b + t1_b + gt_b
}

/// Commit a packed `{-1, 0, +1}` ternary witness (`tile.num_rings_padded == params.shape.num_rings()`)
/// with **0 radix split digits (`g_w = 1`)**, **0 multiplications**, **0 NTTs on leaves**, and **0 work on zeros**!
pub fn commit_ternary_packed(
    params: &OuterLab71Params,
    tile: &PackedTernaryTile,
    blinder_seed: [u8; 32],
) -> (OuterLab71ProverState, TernaryCommitStats) {
    commit_tile::<true>(params, tile.clone(), blinder_seed)
}

/// Immutable point-opening cache for public ternary weights. Keep the signed
/// bitplanes, root and reduction witnesses, never a second dense trit image.
/// The inner state is private: APIs for arbitrary dense linear forms require
/// a full witness and must not receive this representation.
pub struct CompactTernaryState(OuterLab71ProverState);

fn validate_tile(params: &OuterLab71Params, tile: &PackedTernaryTile) -> bool {
    let s = &params.shape;
    s.num_vars >= 10 && s.supports(ColumnKind::Ternary) && s.mask_counts == 0
        && tile.num_rings_padded == s.num_rings() && tile.pos_words.len() == s.num_rings()
        && tile.neg_words.len() == s.num_rings()
        && tile.rows.checked_mul(tile.cols).is_some_and(|n| n > 0 && n <= s.num_scalars())
        && tile.pos_words.iter().zip(&tile.neg_words).all(|(p, n)| p & n == 0)
}

impl CompactTernaryState {
    pub fn commit(
        params: &OuterLab71Params,
        tile: PackedTernaryTile,
        blinder_seed: [u8; 32],
    ) -> Option<Self> {
        if !validate_tile(params, &tile) {
            return None;
        }
        let (state, _) = commit_tile::<false>(params, tile, blinder_seed);
        Some(Self(state))
    }

    pub fn root(&self) -> &OuterLab71Commitment {
        &self.0.root
    }

    pub fn open(
        &self,
        params: &OuterLab71Params,
        point: &[Ext5],
        tr: &mut Transcript,
    ) -> Result<(Ext5, OuterLab71Proof), crate::jl::ProveError> {
        prove_open(params, &self.0, point, tr)
    }

    /// Live vector payload, excluding public parameters, capacities and allocator metadata.
    pub fn payload_bytes(&self) -> usize {
        let PackedWitness::Ternary { pos, neg } = &self.0.packed else { unreachable!() };
        outerlab_prover_state_bytes(&self.0)
            + core::mem::size_of_val(pos.as_slice()) + core::mem::size_of_val(neg.as_slice())
            + core::mem::size_of_val(self.0.root.0.as_slice())
    }
}

fn commit_tile<const DENSE: bool>(
    params: &OuterLab71Params,
    tile: PackedTernaryTile,
    blinder_seed: [u8; 32],
) -> (OuterLab71ProverState, TernaryCommitStats) {
    let shape = params.shape;
    assert_eq!(tile.num_rings_padded, shape.num_rings());
    assert_eq!(shape.mask_counts, 0);
    let m_rows = shape.m_rows;
    let n_col = shape.n_col;
    let kappa_1 = shape.kappa_1;
    let neg_one_fp = fp_from_signed(-1);

    let rows: Vec<(Vec<Ring71Coeff>, Vec<Ring71Coeff>, usize, usize)> = par::map_range(m_rows, 1, |row| {
        if !DENSE {
            let range = row * n_col..(row + 1) * n_col;
            let (sums, adds, subs) = rotations::accumulate(
                &params.a_double, &tile.pos_words[range.clone()], &tile.neg_words[range],
            );
            let t1 = sums.into_iter().map(|s| reduce_cyclic(&s.map(Fp::new))).collect();
            return (Vec::new(), t1, adds, subs);
        }
        // Keep the dense audit path as an independent wide-accumulator control.
        let mut pos = vec![[0u128; IDX71]; kappa_1];
        let mut neg = vec![[0u128; IDX71]; kappa_1];
        let mut limbs = vec![Ring71Coeff::ZERO; n_col];
        let mut p_adds = 0usize;
        let mut n_subs = 0usize;
        for col in 0..n_col {
            let w_idx = row * n_col + col;
            let mut pm = tile.pos_words[w_idx];
            let mut nm = tile.neg_words[w_idx];
            debug_assert_eq!(pm & nm, 0, "overlapping +1 and -1 bitmasks");
            if pm == 0 && nm == 0 {
                continue;
            }
            let mut cf = [Fp::ZERO; DEG71];
            while pm != 0 {
                let k = pm.trailing_zeros() as usize;
                pm &= pm - 1;
                cf[k] = Fp::ONE;
                let shift = IDX71 - k;
                for r in 0..kappa_1 {
                    let src = &params.a_double[r][col][shift..shift + IDX71];
                    let dst = &mut pos[r];
                    for c in 0..IDX71 {
                        dst[c] += src[c] as u128;
                    }
                }
                p_adds += 1;
            }
            while nm != 0 {
                let k = nm.trailing_zeros() as usize;
                nm &= nm - 1;
                cf[k] = neg_one_fp;
                let shift = IDX71 - k;
                for r in 0..kappa_1 {
                    let src = &params.a_double[r][col][shift..shift + IDX71];
                    let dst = &mut neg[r];
                    for c in 0..IDX71 {
                        dst[c] += src[c] as u128;
                    }
                }
                n_subs += 1;
            }
            limbs[col] = Ring71Coeff(cf);
        }
        let t1: Vec<Ring71Coeff> = (0..kappa_1)
            .map(|r| {
                let h: [Fp; IDX71] = core::array::from_fn(|c| Fp::from_u128(pos[r][c]) - Fp::from_u128(neg[r][c]));
                reduce_cyclic(&h)
            })
            .collect();
        (limbs, t1, p_adds, n_subs)
    });

    let mut leaf_limbs = if DENSE { Vec::with_capacity(m_rows) } else { Vec::new() };
    let mut tier1 = Vec::with_capacity(m_rows);
    let mut pos_adds = 0usize;
    let mut neg_subs = 0usize;
    for (l, c, pa, ns) in rows {
        if DENSE { leaf_limbs.push(l); }
        tier1.push(c);
        pos_adds += pa;
        neg_subs += ns;
    }

    let n_scalars = shape.num_scalars();
    let evals: Vec<Fp> = if DENSE { par::map_range(n_scalars, 8192, |idx| {
        let w = idx >> 6;
        let b = idx & 63;
        if ((tile.pos_words[w] >> b) & 1) == 1 {
            Fp::ONE
        } else if ((tile.neg_words[w] >> b) & 1) == 1 {
            neg_one_fp
        } else {
            Fp::ZERO
        }
    }) } else { Vec::new() };

    let mut state = finish_root(
        params,
        ColumnKind::Ternary,
        evals,
        PackedWitness::Ternary { pos: tile.pos_words, neg: tile.neg_words },
        leaf_limbs,
        tier1,
        Vec::new(),
        blinder_seed,
        0,
        pos_adds + neg_subs,
    );
    // g_t already contains the decomposition needed by the opening.
    if !DENSE { state.tier1 = Vec::new(); }
    let prover_state_bytes = outerlab_prover_state_bytes(&state);
    let active_entries = tile.rows * tile.cols;
    let stats = TernaryCommitStats {
        active_entries,
        padded_scalars: n_scalars,
        pos_adds,
        neg_subs,
        skipped_zeros: active_entries.saturating_sub(pos_adds + neg_subs),
        tier1_muls: 0,
        prover_state_bytes,
    };
    (state, stats)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::commit::commit_raw_limbs;
    use crate::verifier::{OuterLab71VerifyError, verify_open};
    use dsig_field::rng::SplitMix64;
    use crate::ring71::SecurityTier;

    #[test]
    fn norm1_ternary_outerlab_commits_with_zero_muls_and_rejects_non_trit_value_two() {
        let log_n = 14usize; // N = 16,384
        let params = OuterLab71Params::setup_norm1_for_tier(log_n, SecurityTier::Everyday80, [0x44; 32]).unwrap();
        let tile = PackedTernaryTile::sample_bonsai_tile(128, 100, log_n, 0xABCD);
        let (st, stats) = commit_ternary_packed(&params, &tile, [0x55; 32]);

        assert_eq!(stats.tier1_muls, 0);
        assert_eq!(st.tier1_muls, 0);
        assert!(stats.pos_adds > 3_000 && stats.neg_subs > 3_000 && stats.skipped_zeros > 2_000);

        let mut rng = SplitMix64::new(88);
        let point: Vec<Ext5> = (0..log_n).map(|_| rng.ext5()).collect();
        let (v_claim, proof) = prove_open(&params, &st, &point, &mut Transcript::new(b"tern-ok")).unwrap();
        verify_open(&params, &st.root, &point, v_claim, ColumnKind::Ternary, None, &proof, &mut Transcript::new(b"tern-ok"))
            .unwrap();

        // Non-ternary witness `[+2, 0, 0, ..., 0]`:
        // weight 1, yet `2 * (2 - 1) * (2 + 1) = 6 != 0` violates `w(w - 1)(w + 1) = 0`.
        let m_rows = params.shape.m_rows;
        let n_col = params.shape.n_col;
        let mut bad_limbs: Vec<Vec<Ring71Coeff>> = (0..m_rows).map(|_| vec![Ring71Coeff::ZERO; n_col]).collect();
        bad_limbs[0][0].0[0] = Fp::new(2);
        let mut bad_evals = vec![Fp::ZERO; 1 << log_n];
        bad_evals[0] = Fp::new(2);
        let st_bad = commit_raw_limbs(&params, ColumnKind::Ternary, bad_evals, bad_limbs, [0x66; 32]);
        let (v_bad, pf_bad) = prove_open(&params, &st_bad, &point, &mut Transcript::new(b"tern-bad")).unwrap();
        assert_eq!(pf_bad.weight, Some(1));
        assert_eq!(
            verify_open(&params, &st_bad.root, &point, v_bad, ColumnKind::Ternary, None, &pf_bad, &mut Transcript::new(b"tern-bad")),
            Err(OuterLab71VerifyError::SumcheckFinalMismatch)
        );
    }
}
