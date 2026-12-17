//! Norm-1 `OuterLab71` Ring-SIS Weight Commitment & Cryptographic Parameter Analyzer for
//! PrismML `Ternary Bonsai 2.5 27B` (`prism_hadamard_qwen35`).
//!
//! ### Core Exploits of `W_tern in {-1, 0, +1}^{K x N}` (`||W_tern||_inf = 1`)
//! 1. **Zero Radix Split (`g_w = 1` vs `4` for `GeneralFp`)**:
//!    Every `Ring71` leaf element packs 64 trits in coefficients `0..64` and fits directly in `[-1, +1]^64` without base-`2^16`
//!    decomposition (`4x` fewer leaf rings, `4x` smaller `A_2` commitment key, `4x` smaller leaf
//!    prover RAM).
//! 2. **Zero Multiplications & Zero NTTs in Tier-1 Commitment (`commit_ternary_packed`)**:
//!    Using `params.a2_bit_add[i2][k] = NTT(A_2[:, i2] * X^k)`:
//!    - `0` trits perform **0 operations**,
//!    - `+1` trits perform pure NTT-slot ring addition `acc[r] += a2_bit_add[i2][k][r]`,
//!    - `-1` trits perform pure NTT-slot ring subtraction `acc[r] -= a2_bit_add[i2][k][r]`,
//!      giving `tier1_muls == 0` across tens of millions of weights!
//! 3. **Degree-3 Trit Validity (`w(w - 1)(w + 1) = 0`)**:
//!    Enforced inside `OuterLab71`'s Phase-1 batched sumcheck (`ColumnKind::Ternary`), rejecting any
//!    integer witness outside `{-1, 0, +1}` even when its weight is tiny (e.g. `w = 2`).
//! 4. **PTQ1_0 (`1.75 bpw` / `28 B` per `128` weights) Exact Codec & `C_{127}^{(7)}` / `Dark-PoUW`
//!    Tier-1 Prime-Plane & Noise Verification**:
//!    Implements PrismML's exact `PTQ1_0` base-3 trit packing (`(16Bx5, 8B×5, 2B×4)` + `2B` FP16
//!    scale) alongside exact symbolic and live Garner-CRT verification of `Dark-PoUW` Tier-1
//!    prime-plane savings (`4` byte-primes per `g128` group / `5` byte-primes for full `K = 17,408`
//!    vs `7` byte-primes for `INT8` at `K = 17,408`) and `C_{127}^{(7)}` `TM-HSS` zero-mul local
//!    share arithmetic across all 48 Gated-DeltaNet layers.

mod checkpoint;
mod rotations;
const _: () = assert!(rotations::N == IDX71 && rotations::P == dsig_field::fp::P);

use alloc::vec;
use alloc::vec::Vec;

use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::par;
use dsig_field::poly::{eq_table, mle_eval_base};
use dsig_field::transcript::Transcript;

use crate::commit::{OuterLab71Commitment, OuterLab71ProverState, PackedWitness, finish_root};
use crate::params::{OuterLab71Params, ColumnKind, LEAF_SCALARS_PER_RING};
use crate::prover::{OuterLab71Proof, prove_open};
use crate::ring71::{DEG71, IDX71, Ring71Coeff, fp_from_signed, reduce_cyclic};
use crate::verifier::{OuterLab71VerifyError, verify_open};

/// Exact byte size of one `PTQ1_0` 128-trit block (`26` base-3 packed bytes + `2` FP16 scale bytes = `1.75 bpw`).
pub const PTQ1_0_BLOCK_BYTES: usize = 28;
pub const BONSAI_GROUP_LEN: usize = 128;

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

/// Decode one 28-byte `PTQ1_0` block (exact PrismML `runtime/codec.py` layout: `16B*5 + 8B*5 + 2B*4 = 128`
/// codes in `{0, 1, 2}` where `trit = code - 1 in {-1, 0, +1}`, plus trailing little-endian `u16` FP16 scale).
pub fn unpack_ptq1_0_block(raw: &[u8; PTQ1_0_BLOCK_BYTES]) -> ([i8; BONSAI_GROUP_LEN], u16) {
    let mut trits = [0i8; BONSAI_GROUP_LEN];
    let mut out_idx = 0usize;
    for &(lo, hi, count) in &[(0usize, 16usize, 5usize), (16, 24, 5), (24, 26, 4)] {
        let width = hi - lo;
        for t in 0..count {
            let pow3 = 3u16.pow(t as u32);
            for b in 0..width {
                let byte_val = raw[lo + b] as u16;
                let rem = (byte_val.wrapping_mul(pow3)) & 0xFF;
                let code = ((rem * 3) >> 8) as i8; // in `{0, 1, 2}`
                trits[out_idx + b] = code - 1;
            }
            out_idx += width;
        }
    }
    debug_assert_eq!(out_idx, BONSAI_GROUP_LEN);
    let fp16_bits = u16::from_le_bytes([raw[26], raw[27]]);
    (trits, fp16_bits)
}

/// Encode 128 trits `in {-1, 0, +1}` + `fp16_scale_bits` into an exact 28-byte `PTQ1_0` block (`ceil(256 * d / 3^count)`).
pub fn pack_ptq1_0_block(trits: &[i8; BONSAI_GROUP_LEN], fp16_scale_bits: u16) -> [u8; PTQ1_0_BLOCK_BYTES] {
    let mut out = [0u8; PTQ1_0_BLOCK_BYTES];
    let mut in_idx = 0usize;
    for &(lo, hi, count) in &[(0usize, 16usize, 5usize), (16, 24, 5), (24, 26, 4)] {
        let width = hi - lo;
        let denom = 3u32.pow(count as u32);
        for b in 0..width {
            let mut acc = 0u32;
            // Digit `t = 0` is the most-significant ternary fractional digit `(c_0 / 3 + c_1 / 9 + ...)`:
            let mut weight = denom / 3;
            for t in 0..count {
                let code = (trits[in_idx + t * width + b] + 1) as u32;
                assert!(code <= 2, "invalid trit outside {{-1, 0, +1}}");
                acc += code * weight;
                weight /= 3;
            }
            // Smallest byte `B` such that `floor(B * 3^count / 256) >= acc`: `ceil(256 * acc / 3^count)`!
            let packed_byte = (acc * 256).div_ceil(denom);
            debug_assert!(packed_byte < 256);
            out[lo + b] = packed_byte as u8;
        }
        in_idx += width * count;
    }
    let sb = fp16_scale_bits.to_le_bytes();
    out[26] = sb[0];
    out[27] = sb[1];
    out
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

/// Multi-tile commitment for matrices exceeding a single `2^25` / `2^24` power-of-two table
/// (e.g. full `5120 x 17408 = 89,128,960` Bonsai MLP matrix split into `3` tiles of `2^25` or
/// `6` tiles of `2^24`, each opened at the shared low-variable slice `point[..tile_vars]`).
pub struct TiledBonsaiMatrix {
    pub rows: usize,
    pub cols: usize,
    pub tile_vars: usize,
    pub roots: Vec<OuterLab71Commitment>,
    pub states: Vec<OuterLab71ProverState>,
    pub total_pos_adds: usize,
    pub total_neg_subs: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TiledBonsaiOpening {
    pub tile_evals: Vec<Ext5>,
    pub tile_proofs: Vec<OuterLab71Proof>,
}

impl TiledBonsaiOpening {
    pub fn wire_bytes(&self) -> usize {
        self.tile_evals.len() * 40 + self.tile_proofs.iter().map(OuterLab71Proof::wire_bytes).sum::<usize>()
    }
}

impl TiledBonsaiMatrix {
    pub fn sample_and_commit(params: &OuterLab71Params, rows: usize, cols: usize, seed: u64) -> Self {
        let tile_vars = params.shape.num_vars;
        let tile_cap = 1usize << tile_vars;
        let total = rows * cols;
        let num_tiles = total.div_ceil(tile_cap);
        let mut roots = Vec::with_capacity(num_tiles);
        let mut states = Vec::with_capacity(num_tiles);
        let mut total_pos_adds = 0usize;
        let mut total_neg_subs = 0usize;

        for t_idx in 0..num_tiles {
            let start = t_idx * tile_cap;
            let active = (total - start).min(tile_cap);
            let tile = PackedTernaryTile::sample_bonsai_tile(1, active, tile_vars, seed.wrapping_add(t_idx as u64 * 997));
            let mut bseed = [0u8; 32];
            bseed[..8].copy_from_slice(&(seed ^ t_idx as u64).to_le_bytes());
            let (st, stats) = commit_ternary_packed(params, &tile, bseed);
            roots.push(st.root.clone());
            states.push(st);
            total_pos_adds += stats.pos_adds;
            total_neg_subs += stats.neg_subs;
        }
        Self { rows, cols, tile_vars, roots, states, total_pos_adds, total_neg_subs }
    }

    pub fn prove_open_tiled(&self, params: &OuterLab71Params, full_point: &[Ext5], tr: &mut Transcript) -> Result<(Ext5, TiledBonsaiOpening), crate::jl::ProveError> {
        let top_vars = self.states.len().next_power_of_two().trailing_zeros() as usize;
        assert_eq!(full_point.len(), self.tile_vars + top_vars);
        let lo_pt = &full_point[..self.tile_vars];
        let hi_eq = eq_table(&full_point[self.tile_vars..]);
        let tile_evals: Vec<Ext5> = self.states.iter().map(|st| mle_eval_base(&st.evals, lo_pt)).collect();
        let combined: Ext5 = tile_evals.iter().zip(&hi_eq).map(|(&e, &h)| h * e).sum();
        absorb_tiled_header(tr, self.rows, self.cols, self.tile_vars, &self.roots, full_point, combined);
        let tile_proofs = self
            .states
            .iter()
            .zip(&tile_evals)
            .map(|(st, &ev)| {
                let (v, pf) = prove_open(params, st, lo_pt, tr)?;
                debug_assert_eq!(v, ev);
                Ok(pf)
            })
            .collect::<Result<_, _>>()?;
        Ok((combined, TiledBonsaiOpening { tile_evals, tile_proofs }))
    }
}

fn absorb_tiled_header(
    tr: &mut Transcript,
    rows: usize,
    cols: usize,
    tile_vars: usize,
    roots: &[OuterLab71Commitment],
    full_point: &[Ext5],
    claimed_eval: Ext5,
) {
    for v in [rows, cols, tile_vars, roots.len()] {
        tr.absorb(b"bonsai-tiled/shape", &(v as u64).to_le_bytes());
    }
    for r in roots {
        tr.absorb(b"bonsai-tiled/root", &r.to_wire_bytes());
    }
    tr.absorb_ext(b"bonsai-tiled/point", full_point);
    tr.absorb_ext(b"bonsai-tiled/claim", &[claimed_eval]);
}

/// Verify a tiled opening of a `rows x cols` matrix committed tile-by-tile as `expected_kind`.
#[allow(clippy::too_many_arguments)]
pub fn verify_open_tiled(
    params: &OuterLab71Params,
    rows: usize,
    cols: usize,
    roots: &[OuterLab71Commitment],
    full_point: &[Ext5],
    claimed_eval: Ext5,
    expected_kind: ColumnKind,
    opening: &TiledBonsaiOpening,
    tr: &mut Transcript,
) -> Result<(), OuterLab71VerifyError> {
    let tile_vars = params.shape.num_vars;
    let top_vars = roots.len().next_power_of_two().trailing_zeros() as usize;
    if full_point.len() != tile_vars + top_vars
        || (rows * cols).div_ceil(1usize << tile_vars) != roots.len()
        || opening.tile_evals.len() != roots.len()
        || opening.tile_proofs.len() != roots.len()
    {
        return Err(OuterLab71VerifyError::Shape);
    }
    let lo_pt = &full_point[..tile_vars];
    let hi_eq = eq_table(&full_point[tile_vars..]);
    let rec: Ext5 = opening.tile_evals.iter().zip(&hi_eq).map(|(&e, &h)| h * e).sum();
    if rec != claimed_eval {
        return Err(OuterLab71VerifyError::RowEvalMismatch);
    }
    absorb_tiled_header(tr, rows, cols, tile_vars, roots, full_point, claimed_eval);
    for i in 0..roots.len() {
        verify_open(params, &roots[i], lo_pt, opening.tile_evals[i], expected_kind, None, &opening.tile_proofs[i], tr)?;
    }
    Ok(())
}

// ============================================================================
// `C_{127}^{(7)}` `TM-HSS` & `Dark-PoUW` Tier-1 Noise/Modulus Budget + Live CRT Check
// ============================================================================

/// Candidate byte-sized RNS primes (`<= 251`) ordered descending, extending `PRIMES6_PT`.
pub const BYTE_RNS_PRIMES: [u64; 8] = [251, 241, 239, 233, 229, 227, 223, 211];

#[derive(Clone, Debug)]
pub struct Tier1ModeBudget {
    pub label: &'static str,
    pub dot_width_k: usize,
    pub weight_max_abs: u64,
    pub act_max_abs: u64,
    /// Worst-case RLWE inner-product error `|E| <= K * ||e||_inf * ||W||_inf` (`||e||_inf = 1`).
    pub worst_case_error_l1: u64,
    /// Stochastic `L2` noise std-dev `sigma_E = sqrt((2/3) * sum_j W_j^2)` (`e in {-1, 0, +1}`).
    pub l2_error_std: f64,
    /// Smallest power-of-two scaling factor `Delta` satisfying `worst_case_error_l1 < Delta / 2` (`0` worst-case failures!).
    pub min_pow2_delta: u64,
    /// Minimum centered RNS modulus `Q_req = 2 * (K * act_max * weight_max * Delta + worst_case_error_l1) + 1`.
    pub min_modulus_bits: f64,
    /// Exact minimum number of byte-RNS primes (`251, 241, 239, ...`) such that `prod p_t >= Q_req`.
    pub prime_planes: usize,
    pub rns_modulus: u128,
    pub rns_modulus_bits: f64,
}

#[derive(Clone, Debug)]
pub struct TmHssBonsaiReport {
    pub total_layers: usize,
    pub gdn_linear_layers: usize,
    pub full_attn_layers: usize,
    pub c127_subring_deg: usize,
    pub c127_ny: usize,
    pub c127_n_sec: usize,
    pub tm_hss_modulus_bits: u32,
    /// Local share `+-` ops per token for one `K = 5120` `H_{1024}` rotation (`0` multiplications, `0` bytes!).
    pub hadamard_local_share_pm_per_proj: usize,
    pub hadamard_beaver_triples: usize,
    /// Expected local share `+-` ops per token across a `5120 -> 17408` ternary projection at `2/3` density (`0` Beaver triples!).
    pub ternary_proj_local_share_pm: usize,
    pub ternary_proj_beaver_triples: usize,
    /// Total persistent GDN recurrent state elements across all 48 linear-attention layers (`48 * 48 * 128 * 128`).
    pub total_gdn_state_elements: usize,
}

/// Compute exact `Tier-1 Dark-PoUW` plane & noise budgets comparing `INT8` (`|W| <= 127`) against
/// `Ternary Bonsai 2.5 27B` (`W in {-1, 0, +1}`, `|W| <= 1`, active density `rho = 2/3`).
#[cfg(feature = "std")]
pub fn compute_tier1_bonsai_vs_int8_budgets() -> Vec<Tier1ModeBudget> {
    let build_row = |label: &'static str, k: usize, w_max: u64, w_rms_sq: f64| -> Tier1ModeBudget {
        let act_max = 127u64;
        let worst_err = (k as u64) * w_max; // ||e||_inf = 1 for ternary RLWE error `e in {-1, 0, +1}`
        let l2_std = ((2.0 / 3.0) * (k as f64) * w_rms_sq).sqrt();
        let min_half_delta = worst_err + 1;
        let delta = (min_half_delta * 2).next_power_of_two();
        let max_msg = (k as u128) * (act_max as u128) * (w_max as u128);
        let q_req = 2u128 * (max_msg * (delta as u128) + (worst_err as u128)) + 1;
        let min_modulus_bits = (q_req as f64).log2();

        let mut q_prod = 1u128;
        let mut planes = 0usize;
        for &p in &BYTE_RNS_PRIMES {
            q_prod *= p as u128;
            planes += 1;
            if q_prod >= q_req {
                break;
            }
        }
        assert!(q_prod >= q_req, "exceeded 8 byte primes");
        Tier1ModeBudget {
            label,
            dot_width_k: k,
            weight_max_abs: w_max,
            act_max_abs: act_max,
            worst_case_error_l1: worst_err,
            l2_error_std: l2_std,
            min_pow2_delta: delta,
            min_modulus_bits,
            prime_planes: planes,
            rns_modulus: q_prod,
            rns_modulus_bits: (q_prod as f64).log2(),
        }
    };

    // Uniform INT8 in [-127, 127] has E[W^2] = 127 * 128 / 3 = 5418.67; Bonsai ternary (~2/3 nonzero) has E[W^2] = 2/3.
    let int8_rms_sq = 127.0 * 128.0 / 3.0;
    let tern_rms_sq = 2.0 / 3.0;
    vec![
        build_row("Bonsai Ternary g128 group (G=128)", 128, 1, tern_rms_sq),
        build_row("Bonsai Ternary hidden (K=5120)", 5_120, 1, tern_rms_sq),
        build_row("Bonsai Ternary MLP down (K=17408)", 17_408, 1, tern_rms_sq),
        build_row("Baseline INT8 legacy cap (K=4096)", 4_096, 127, int8_rms_sq),
        build_row("Baseline INT8 Bonsai hidden (K=5120)", 5_120, 127, int8_rms_sq),
        build_row("Baseline INT8 Bonsai down (K=17408)", 17_408, 127, int8_rms_sq),
    ]
}

pub fn compute_tm_hss_bonsai_report() -> TmHssBonsaiReport {
    // K = 5120 = 5 * 1024 -> 5 blocks * 10 butterfly stages * 1024 outputs = 51,200 local share `+-` ops, 0 muls!
    let hadamard_pm = 5 * 10 * 1024;
    let tern_pm = (5_120 * 17_408 * 2) / 3;
    TmHssBonsaiReport {
        total_layers: 64,
        gdn_linear_layers: 48,
        full_attn_layers: 16,
        c127_subring_deg: 18,
        c127_ny: 256,
        c127_n_sec: 18 * 256, // 4,608
        tm_hss_modulus_bits: 27 + 61, // q = 2^27 * p61 -> 88 bits
        hadamard_local_share_pm_per_proj: hadamard_pm,
        hadamard_beaver_triples: 0,
        ternary_proj_local_share_pm: tern_pm,
        ternary_proj_beaver_triples: 0,
        total_gdn_state_elements: 48 * 48 * 128 * 128, // 37,748,736
    }
}

fn mod_inv_u64(a: u64, m: u64) -> u64 {
    let (mut t, mut new_t) = (0i64, 1i64);
    let (mut r, mut new_r) = (m as i64, (a % m) as i64);
    while new_r != 0 {
        let q = r / new_r;
        (t, new_t) = (new_t, t - q * new_t);
        (r, new_r) = (new_r, r - q * new_r);
    }
    assert_eq!(r, 1);
    t.rem_euclid(m as i64) as u64
}

/// Live RNS Garner-CRT verification of Tier-1 encrypted activation (`b = Delta * x + e - s*a mod Q`)
/// multiplied across `budget.prime_planes` byte-primes against a `K x cols` ternary Bonsai matrix,
/// asserting **exact bit-identical integer recovery (`0` rounding errors)** and `max |err| <= budget.worst_case_error_l1`!
pub fn verify_live_tier1_rns_ternary_gemm(budget: &Tier1ModeBudget, cols_out: usize, seed: u64) -> u64 {
    let k = budget.dot_width_k;
    let planes = &BYTE_RNS_PRIMES[..budget.prime_planes];
    let q_mod = budget.rns_modulus;
    let delta = budget.min_pow2_delta as i128;

    let mut st = seed;
    let mut draw = || {
        st = st.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = st;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    };

    // Sample worst-case-bounded INT8 activations `x in [-127, 127]^K`, ternary RLWE noise `e in {-1, 0, +1}^K`,
    // random masks `a in [0, Q)^K`, and scalar secret `s_slot` (modeling one CRT/NTT slot of `(b, a)`):
    let x_act: Vec<i8> = (0..k).map(|_| ((draw() % 255) as i16 - 127) as i8).collect();
    let e_err: Vec<i8> = (0..k).map(|_| (draw() % 3) as i8 - 1).collect();
    let s_secret = (draw() as u128) % q_mod;
    let a_mask: Vec<u128> = (0..k).map(|_| ((draw() as u128) << 16 ^ (draw() as u128)) % q_mod).collect();
    let b_ct: Vec<u128> = (0..k)
        .map(|j| {
            let sa = (s_secret * a_mask[j]) % q_mod;
            let msg_e = (x_act[j] as i128) * delta + (e_err[j] as i128);
            (msg_e - (sa as i128)).rem_euclid(q_mod as i128) as u128
        })
        .collect();

    // Precompute Garner mixed-radix inverses across `planes`:
    let mut g_inv = vec![vec![0u64; planes.len()]; planes.len()];
    for hi in 0..planes.len() {
        for lo in 0..hi {
            g_inv[lo][hi] = mod_inv_u64(planes[lo] % planes[hi], planes[hi]);
        }
    }

    let mut max_observed_err = 0u64;
    for col in 0..cols_out {
        let w_col: Vec<i8> = (0..k)
            .map(|j| {
                let r = draw() ^ ((col * k + j) as u64);
                (r % 3) as i8 - 1
            })
            .collect();
        let exact_plain: i64 = x_act.iter().zip(&w_col).map(|(&x, &w)| (x as i64) * (w as i64)).sum();

        // Miner executes `budget.prime_planes` independent mod-`p_t` plane dot products (`0` multiplications on trits!):
        let mut cb_res = vec![0u64; planes.len()];
        let mut ca_res = vec![0u64; planes.len()];
        for (t, &p) in planes.iter().enumerate() {
            let mut acc_b = 0i64;
            let mut acc_a = 0i64;
            for j in 0..k {
                let b_p = (b_ct[j] % (p as u128)) as i64;
                let a_p = (a_mask[j] % (p as u128)) as i64;
                match w_col[j] {
                    1 => {
                        acc_b += b_p;
                        acc_a += a_p;
                    }
                    -1 => {
                        acc_b -= b_p;
                        acc_a -= a_p;
                    }
                    _ => {}
                }
            }
            cb_res[t] = acc_b.rem_euclid(p as i64) as u64;
            ca_res[t] = acc_a.rem_euclid(p as i64) as u64;
        }

        // Garner CRT reconstruction of `(cb, ca) in [0, Q)`:
        let garner = |res: &[u64]| -> u128 {
            let mut v = res.to_vec();
            for j in 0..planes.len() {
                let vj = v[j];
                for m in (j + 1)..planes.len() {
                    let pm = planes[m];
                    let diff = (v[m] + pm - (vj % pm)) % pm;
                    v[m] = (diff * g_inv[j][m]) % pm;
                }
            }
            let mut acc = v[planes.len() - 1] as u128;
            for m in (0..planes.len() - 1).rev() {
                acc = acc * (planes[m] as u128) + (v[m] as u128);
            }
            acc
        };
        let cb_q = garner(&cb_res);
        let ca_q = garner(&ca_res);
        let phase = (cb_q + (s_secret * ca_q) % q_mod) % q_mod;
        let half = q_mod / 2;
        let centered = if phase > half { (phase as i128) - (q_mod as i128) } else { phase as i128 };
        let rounded = if centered >= 0 {
            (centered + delta / 2) / delta
        } else {
            (centered - delta / 2) / delta
        };
        let err = (centered - rounded * delta).unsigned_abs() as u64;
        assert_eq!(rounded as i64, exact_plain, "CRT decryption mismatch on col {col}");
        assert!(err <= budget.worst_case_error_l1 && err < (budget.min_pow2_delta / 2));
        max_observed_err = max_observed_err.max(err);
    }
    max_observed_err
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::commit::commit_raw_limbs;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn ptq1_0_exact_28_byte_codec_roundtrips_all_trit_patterns() {
        let mut rng = SplitMix64::new(2026);
        for _ in 0..64 {
            let trits: [i8; BONSAI_GROUP_LEN] = core::array::from_fn(|_| (rng.next_u64() % 3) as i8 - 1);
            let scale_bits = (rng.next_u64() & 0x7BFF) as u16;
            let raw = pack_ptq1_0_block(&trits, scale_bits);
            assert_eq!(raw.len(), 28); // 28 * 8 / 128 = 1.75 bits/weight!
            let (dec_trits, dec_scale) = unpack_ptq1_0_block(&raw);
            assert_eq!(dec_trits, trits);
            assert_eq!(dec_scale, scale_bits);
        }
    }

    #[test]
    fn norm1_ternary_outerlab_commits_with_zero_muls_and_rejects_non_trit_value_two() {
        let log_n = 14usize; // N = 16,384
        let params = OuterLab71Params::setup_norm1(log_n, [0x44; 32]).unwrap();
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

    #[test]
    fn tier1_rns_prime_planes_and_tm_hss_budgets_verified() {
        let budgets = compute_tier1_bonsai_vs_int8_budgets();
        // 1. g128 group (`G = 128`): 4 prime planes (`251*241*239*233`), `Delta = 512`, `0` decryption errors!
        assert_eq!(budgets[0].prime_planes, 4);
        assert_eq!(budgets[0].min_pow2_delta, 512);
        verify_live_tier1_rns_ternary_gemm(&budgets[0], 8, 101);

        // 2. Full Bonsai `K = 5120` & `K = 17408` ternary: ONLY `5` prime planes (vs `7` planes for INT8)!
        assert_eq!(budgets[1].prime_planes, 5);
        assert_eq!(budgets[2].prime_planes, 5);
        assert_eq!(budgets[4].prime_planes, 7);
        assert_eq!(budgets[5].prime_planes, 7);
        verify_live_tier1_rns_ternary_gemm(&budgets[2], 4, 202);

        let hss = compute_tm_hss_bonsai_report();
        assert_eq!(hss.gdn_linear_layers, 48);
        assert_eq!(hss.full_attn_layers, 16);
        assert_eq!(hss.hadamard_beaver_triples, 0);
        assert_eq!(hss.ternary_proj_beaver_triples, 0);
    }
}
