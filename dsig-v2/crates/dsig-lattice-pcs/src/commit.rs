//! 2-tier `Ring71` commitment (`commit.rs`).
//!
//! - `{0, 1}` bit columns and sparse one-hot columns commit with **additions only** (`0` muls,
//!   `0` NTTs on leaves, `0` work on zero entries!) via contiguous cyclic shifts in `Z[X]/(X^71 - 1)`.
//! - General `Fp61` columns decompose into `GENERAL_LIMBS = 6` balanced base-`2^11` limbs in
//!   `[-1023, 1024]` and commit via the SIMD `int16` Ajtai GEMM ([`crate::ajtai_int8`]) by default,
//!   matching the reference CRT/NTT path bit for bit.

use alloc::vec;
use alloc::vec::Vec;

use dsig_field::fp::Fp;
use dsig_field::par;
use dsig_field::rng::XofRng;

use crate::ajtai_int8::{Kernel, commit_slices_tiled_int16};
use crate::params::{
    OuterLab71Params, BRIDGE_MASK_MAX, ColumnKind, GENERAL_LIMBS, LEAF_SCALARS_PER_RING, LIMB_BITS,
};
use crate::ring71::{
    DEG71, IDX71, RING71_WIRE_BYTES, Ring71Coeff, Ring71Ntt, decompose_balanced71_into, digit_pow2,
    dot71, fp_from_small, reduce_cyclic,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OuterLab71Commitment(pub Vec<Ring71Coeff>);

impl OuterLab71Commitment {
    pub fn zero(rank: usize) -> Self {
        Self(vec![Ring71Coeff::ZERO; rank])
    }

    pub fn rank(&self) -> usize {
        self.0.len()
    }

    pub fn wire_bytes(&self) -> usize {
        self.0.len() * RING71_WIRE_BYTES
    }

    pub fn to_wire_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.wire_bytes());
        for ring in &self.0 {
            out.extend_from_slice(&ring.to_wire_bytes());
        }
        out
    }

    pub fn from_wire_bytes(rank: usize, bytes: &[u8]) -> Option<Self> {
        if bytes.len() != rank * RING71_WIRE_BYTES {
            return None;
        }
        let mut rings = Vec::with_capacity(rank);
        for chunk in bytes.chunks_exact(RING71_WIRE_BYTES) {
            rings.push(Ring71Coeff::from_wire_bytes(chunk.try_into().ok()?)?);
        }
        Some(Self(rings))
    }
}

/// Packed bit/trit representation retained on [`OuterLab71ProverState`] so opening sumcheck and
/// `FastBool` forward projections run directly on 64-bit words without repacking.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PackedWitness {
    /// General `Fp61` witness (or raw adversarial limb witness): no packed-word representation.
    None,
    /// Packed `{0, 1}` bits (`N / 64` little-endian `u64` words).
    Bits(Vec<u64>),
    /// Packed `{-1, 0, +1}` trits (`pos[w] & neg[w] == 0`, each `N / 64` little-endian `u64` words).
    Ternary { pos: Vec<u64>, neg: Vec<u64> },
}

/// Prover commitment state retaining the 2-tier `Ring71` tree for `O(N)` opening.
pub struct OuterLab71ProverState {
    pub kind: ColumnKind,
    pub evals: Vec<Fp>,
    /// Packed 64-bit bit/trit words for `FastBool` & packed-word early sumcheck rounds.
    pub packed: PackedWitness,
    /// Leaf witness limbs indexed `[row][limb * n_col + col]`.
    pub leaf_limbs: Vec<Vec<Ring71Coeff>>,
    /// Tier-1 row commitments `[row][kappa_1]`.
    pub tier1: Vec<Vec<Ring71Coeff>>,
    /// Balanced base-`2^b_t` digits of `tier1` (`m_rows * kappa_1 * d_t`).
    pub g_t: Vec<Ring71Coeff>,
    /// Root blinders (`kappa_0` short `Ring71` elements).
    pub blinders: Vec<Ring71Coeff>,
    /// Optional raw signed bridge parity masks (`mask_counts` ints, empty if plain PCS).
    /// Crate-private so external callers cannot extract or reuse a commitment's one-time mask.
    pub(crate) mask_raw: Vec<i64>,
    /// Balanced base-`2^b_m` digits of `mask_raw` (`len_gm` rings, empty if plain PCS).
    pub(crate) g_m: Vec<Ring71Coeff>,
    pub root: OuterLab71Commitment,
    /// Exact counter of ring/field multiplications performed in Tier-1 leaf commitment (`0` for bits/trits!).
    pub tier1_muls: usize,
    /// Exact counter of nonzero bit/trit additions performed in Tier-1 leaf commitment.
    pub tier1_adds: usize,
}

pub(crate) fn ajtai_mul71(mat: &[Vec<Ring71Ntt>], vec_ntt: &[Ring71Ntt]) -> Vec<Ring71Coeff> {
    par::map_range(mat.len(), 1, |r| dot71(&mat[r][..vec_ntt.len()], vec_ntt))
}

fn decompose_masks(masks: &[i64], b_m: u32, d_m: usize) -> Vec<Ring71Coeff> {
    if masks.is_empty() {
        return Vec::new();
    }
    let raw_rings = masks.len().div_ceil(DEG71);
    let mut out = vec![Ring71Coeff::ZERO; raw_rings * d_m];
    for (idx, &m) in masks.iter().enumerate() {
        assert!(
            (-BRIDGE_MASK_MAX..=BRIDGE_MASK_MAX).contains(&m),
            "bridge mask {m} outside [-2^35, 2^35]"
        );
        let q = idx / DEG71;
        let k = idx % DEG71;
        let mut cur = m;
        for d in 0..d_m {
            let (dig, next) = digit_pow2(cur, b_m);
            out[q * d_m + d].0[k] = fp_from_small(dig);
            cur = next;
        }
        debug_assert_eq!(cur, 0, "bridge mask exceeds {d_m} digits of base 2^{b_m}");
    }
    out
}

/// Build `g_t`, `blinders`, `g_m`, and `root = B * (g_t || blinders || g_m)` from `tier1`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn finish_root(
    params: &OuterLab71Params,
    kind: ColumnKind,
    evals: Vec<Fp>,
    packed: PackedWitness,
    leaf_limbs: Vec<Vec<Ring71Coeff>>,
    tier1: Vec<Vec<Ring71Coeff>>,
    mask_raw: Vec<i64>,
    blinder_seed: [u8; 32],
    tier1_muls: usize,
    tier1_adds: usize,
) -> OuterLab71ProverState {
    let s = &params.shape;
    assert_eq!(mask_raw.len(), s.mask_counts, "mask count mismatch with OuterLab71Params");
    let mut g_t = vec![Ring71Coeff::ZERO; s.len_gt()];
    let mut off = 0usize;
    for row in &tier1 {
        assert_eq!(row.len(), s.kappa_1);
        for c in row {
            decompose_balanced71_into(c, s.b_t, &mut g_t[off..off + s.d_t]);
            off += s.d_t;
        }
    }
    let mut rng = XofRng::from_seed(blinder_seed);
    let half_bt = 1i64 << (s.b_t - 1);
    let span = (2 * half_bt) as u64;
    let blinders: Vec<Ring71Coeff> = (0..s.kappa_0)
        .map(|_| {
            Ring71Coeff::from_signed(&core::array::from_fn(|_| {
                (rng.next_u64() % span) as i64 - half_bt + 1
            }))
        })
        .collect();
    let g_m = decompose_masks(&mask_raw, s.b_m, s.d_m);

    let mut root_w_ntt = Vec::with_capacity(s.len_root_witness());
    root_w_ntt.extend(par::map_range(g_t.len(), 32, |i| g_t[i].to_ntt()));
    for b in &blinders {
        root_w_ntt.push(b.to_ntt());
    }
    if !g_m.is_empty() {
        root_w_ntt.extend(par::map_range(g_m.len(), 32, |i| g_m[i].to_ntt()));
    }
    debug_assert_eq!(root_w_ntt.len(), s.len_root_witness());
    let root = OuterLab71Commitment(ajtai_mul71(&params.b_ntt, &root_w_ntt));

    OuterLab71ProverState {
        kind,
        evals,
        packed,
        leaf_limbs,
        tier1,
        g_t,
        blinders,
        mask_raw,
        g_m,
        root,
        tier1_muls,
        tier1_adds,
    }
}

/// Commit a packed `{0, 1}` bit-table (`words.len() == N / 64`) with **additions only (`0` muls,
/// `0` work on `0` bits)**.
pub fn commit_bits_packed(
    params: &OuterLab71Params,
    words: &[u64],
    blinder_seed: [u8; 32],
) -> OuterLab71ProverState {
    assert_eq!(params.shape.mask_counts, 0, "use commit_bits_packed_with_mask for mask-enabled params");
    commit_bits_packed_inner(params, words, Vec::new(), blinder_seed)
}

/// One-time masked `Ring71` prover state returned by [`commit_bits_packed_with_mask`].
///
/// Non-`Clone` with crate-private internals (`mask_raw`, `g_m`): opening consumes this state by
/// value via [`crate::prover::prove_open_linear_with_mask`] or [`Self::open_once`], making reuse
/// of a commitment's one-time parity mask across two openings unrepresentable in safe Rust.
pub struct OuterLab71MaskedProverState {
    pub(crate) state: OuterLab71ProverState,
}

impl OuterLab71MaskedProverState {
    pub fn root(&self) -> &OuterLab71Commitment {
        &self.state.root
    }

    pub fn tier1_adds(&self) -> usize {
        self.state.tier1_adds
    }
}

/// Commit a packed `{0, 1}` bit-table together with signed bridge parity masks bound inside `root`.
///
/// Returns a non-`Clone` one-time [`OuterLab71MaskedProverState`] that must be consumed by value on opening.
pub fn commit_bits_packed_with_mask(
    params: &OuterLab71Params,
    words: &[u64],
    masks: Vec<i64>,
    blinder_seed: [u8; 32],
) -> OuterLab71MaskedProverState {
    assert!(params.shape.mask_counts > 0, "use commit_bits_packed for unmasked params");
    assert_eq!(masks.len(), params.shape.mask_counts);
    OuterLab71MaskedProverState { state: commit_bits_packed_inner(params, words, masks, blinder_seed) }
}

fn commit_bits_packed_inner(
    params: &OuterLab71Params,
    words: &[u64],
    masks: Vec<i64>,
    blinder_seed: [u8; 32],
) -> OuterLab71ProverState {
    let shape = params.shape;
    assert_eq!(words.len(), shape.num_rings());
    let m_rows = shape.m_rows;
    let n_col = shape.n_col;
    let kappa_1 = shape.kappa_1;

    let rows: Vec<(Vec<Ring71Coeff>, Vec<Ring71Coeff>, usize)> = par::map_range(m_rows, 1, |row| {
        let mut acc = vec![[0u128; IDX71]; kappa_1];
        let mut limbs = vec![Ring71Coeff::ZERO; n_col];
        let mut adds = 0usize;
        for col in 0..n_col {
            let mut w = words[row * n_col + col];
            if w == 0 {
                continue;
            }
            let mut cf = [Fp::ZERO; DEG71];
            while w != 0 {
                let k = w.trailing_zeros() as usize;
                w &= w - 1;
                cf[k] = Fp::ONE;
                let shift = IDX71 - k;
                for r in 0..kappa_1 {
                    let src = &params.a_double[r][col][shift..shift + IDX71];
                    let dst = &mut acc[r];
                    for c in 0..IDX71 {
                        dst[c] += src[c] as u128;
                    }
                }
                adds += 1;
            }
            limbs[col] = Ring71Coeff(cf);
        }
        let t1: Vec<Ring71Coeff> = acc
            .iter()
            .map(|a| {
                let h: [Fp; IDX71] = core::array::from_fn(|c| Fp::from_u128(a[c]));
                reduce_cyclic(&h)
            })
            .collect();
        (limbs, t1, adds)
    });

    let mut leaf_limbs = Vec::with_capacity(m_rows);
    let mut tier1 = Vec::with_capacity(m_rows);
    let mut total_adds = 0usize;
    for (l, c, a) in rows {
        leaf_limbs.push(l);
        tier1.push(c);
        total_adds += a;
    }
    finish_root(
        params,
        ColumnKind::Bit,
        bit_evals(params, words),
        PackedWitness::Bits(words.to_vec()),
        leaf_limbs,
        tier1,
        masks,
        blinder_seed,
        0,
        total_adds,
    )
}

fn bit_evals(params: &OuterLab71Params, words: &[u64]) -> Vec<Fp> {
    par::map_range(params.shape.num_scalars(), 8192, |idx| Fp::from(((words[idx >> 6] >> (idx & 63)) & 1) == 1))
}

/// Leaf rings of a packed bit column, `[row][col]`: word `row * n_col + col`, bit `k` the
/// coefficient of `X^k`.
fn bit_leaf_limbs(params: &OuterLab71Params, words: &[u64]) -> Vec<Vec<Ring71Coeff>> {
    let n_col = params.shape.n_col;
    par::map_range(params.shape.m_rows, 1, |row| {
        (0..n_col)
            .map(|col| {
                let w = words[row * n_col + col];
                Ring71Coeff(core::array::from_fn(|k| if k < 64 && (w >> k) & 1 == 1 { Fp::ONE } else { Fp::ZERO }))
            })
            .collect()
    })
}

/// Complete a packed bit [`OuterLab71ProverState`] from externally computed (GPU) tier-1 row
/// commitments, equal to [`commit_bits_packed`]'s when `tier1` is `A` times the bit leaves.
/// `tier1_muls` counts the `m_rows * n_col * kappa_1` ring products such a tier-1 takes.
pub fn commit_bits_packed_with_tier1(
    params: &OuterLab71Params,
    words: &[u64],
    tier1: Vec<Vec<Ring71Coeff>>,
    blinder_seed: [u8; 32],
) -> OuterLab71ProverState {
    let shape = params.shape;
    assert_eq!(shape.mask_counts, 0, "bridge-masked bit columns commit through commit_bits_packed_with_mask");
    assert_eq!(words.len(), shape.num_rings());
    assert_eq!(tier1.len(), shape.m_rows, "tier1 row count");
    assert!(tier1.iter().all(|row| row.len() == shape.kappa_1), "tier1 rank");
    finish_root(
        params,
        ColumnKind::Bit,
        bit_evals(params, words),
        PackedWitness::Bits(words.to_vec()),
        bit_leaf_limbs(params, words),
        tier1,
        Vec::new(),
        blinder_seed,
        shape.m_rows * shape.n_col * shape.kappa_1,
        0,
    )
}

/// Commit a sparse `{0, 1}` vector given ONLY its nonzero indices `ones` in `0..N`:
/// `O(ones.len())` leaf additions, `0` muls, `0` work on zero rows!
pub fn commit_sparse_ones(
    params: &OuterLab71Params,
    ones: &[usize],
    blinder_seed: [u8; 32],
) -> OuterLab71ProverState {
    let shape = params.shape;
    assert_eq!(shape.mask_counts, 0);
    let n = shape.num_scalars();
    let m_rows = shape.m_rows;
    let n_col = shape.n_col;
    let kappa_1 = shape.kappa_1;

    let mut evals = vec![Fp::ZERO; n];
    let mut words = vec![0u64; shape.num_rings()];
    let mut leaf_limbs: Vec<Vec<Ring71Coeff>> = (0..m_rows).map(|_| vec![Ring71Coeff::ZERO; n_col]).collect();
    let mut acc: Vec<Vec<[u128; IDX71]>> = (0..m_rows).map(|_| vec![[0u128; IDX71]; kappa_1]).collect();
    let mut total_adds = 0usize;

    for &idx in ones {
        assert!(idx < n, "sparse bit index out of range");
        if evals[idx] == Fp::ONE {
            continue;
        }
        evals[idx] = Fp::ONE;
        let ring_idx = idx >> 6;
        let k = idx & 63;
        words[ring_idx] |= 1u64 << k;
        let row = ring_idx >> shape.l_col;
        let col = ring_idx & (n_col - 1);
        leaf_limbs[row][col].0[k] = Fp::ONE;
        let shift = IDX71 - k;
        for r in 0..kappa_1 {
            let src = &params.a_double[r][col][shift..shift + IDX71];
            let dst = &mut acc[row][r];
            for c in 0..IDX71 {
                dst[c] += src[c] as u128;
            }
        }
        total_adds += 1;
    }

    let tier1: Vec<Vec<Ring71Coeff>> = acc
        .iter()
        .map(|row_acc| {
            row_acc
                .iter()
                .map(|a| {
                    let h: [Fp; IDX71] = core::array::from_fn(|c| Fp::from_u128(a[c]));
                    reduce_cyclic(&h)
                })
                .collect()
        })
        .collect();

    finish_root(
        params,
        ColumnKind::Bit,
        evals,
        PackedWitness::Bits(words),
        leaf_limbs,
        tier1,
        Vec::new(),
        blinder_seed,
        0,
        total_adds,
    )
}

fn decompose_fp_rows(params: &OuterLab71Params, evals: &[Fp]) -> Vec<Vec<Ring71Coeff>> {
    let shape = params.shape;
    let m_rows = shape.m_rows;
    let n_col = shape.n_col;
    par::map_range(m_rows, 1, |row| {
        let mut limbs = vec![Ring71Coeff::ZERO; GENERAL_LIMBS * n_col];
        let mut split = [Ring71Coeff::ZERO; GENERAL_LIMBS];
        for col in 0..n_col {
            let base = (row * n_col + col) * LEAF_SCALARS_PER_RING;
            let mut raw = [Fp::ZERO; DEG71];
            raw[..LEAF_SCALARS_PER_RING].copy_from_slice(&evals[base..base + LEAF_SCALARS_PER_RING]);
            decompose_balanced71_into(&Ring71Coeff(raw), LIMB_BITS, &mut split);
            for (l, limb) in split.iter().enumerate() {
                limbs[l * n_col + col] = *limb;
            }
        }
        limbs
    })
}

/// Commit a general field table using the CRT/NTT kernel.
pub use commit_fp_ntt as commit_fp;

/// Compute the same commitment using the signed 16-bit matrix kernel.
pub fn commit_fp_int16(
    params: &OuterLab71Params,
    evals: &[Fp],
    blinder_seed: [u8; 32],
) -> OuterLab71ProverState {
    let shape = params.shape;
    assert_eq!(evals.len(), shape.num_scalars());
    assert_eq!(shape.leaf_limbs, GENERAL_LIMBS, "GeneralFp needs OuterLab71Params::setup (not setup_norm1)");
    assert_eq!(shape.mask_counts, 0);
    let leaf_limbs = decompose_fp_rows(params, evals);
    let tier1 = commit_slices_tiled_int16(&params.a_coeff, &leaf_limbs, Kernel::best());
    let muls = shape.m_rows * GENERAL_LIMBS * shape.n_col * shape.kappa_1;
    finish_root(
        params,
        ColumnKind::GeneralFp,
        evals.to_vec(),
        PackedWitness::None,
        leaf_limbs,
        tier1,
        Vec::new(),
        blinder_seed,
        muls,
        0,
    )
}

/// Compute a general field commitment using the `Ring71` CRT transforms.
pub fn commit_fp_ntt(
    params: &OuterLab71Params,
    evals: &[Fp],
    blinder_seed: [u8; 32],
) -> OuterLab71ProverState {
    let shape = params.shape;
    assert_eq!(evals.len(), shape.num_scalars());
    assert_eq!(shape.leaf_limbs, GENERAL_LIMBS, "GeneralFp needs OuterLab71Params::setup (not setup_norm1)");
    assert_eq!(shape.mask_counts, 0);
    let leaf_limbs = decompose_fp_rows(params, evals);
    let tier1: Vec<Vec<Ring71Coeff>> = par::map_range(shape.m_rows, 1, |row| {
        let ntt_vec: Vec<Ring71Ntt> = leaf_limbs[row].iter().map(Ring71Coeff::to_ntt).collect();
        params.a_ntt.iter().map(|arow| dot71(&arow[..ntt_vec.len()], &ntt_vec)).collect()
    });
    let muls = shape.m_rows * GENERAL_LIMBS * shape.n_col * shape.kappa_1;
    finish_root(
        params,
        ColumnKind::GeneralFp,
        evals.to_vec(),
        PackedWitness::None,
        leaf_limbs,
        tier1,
        Vec::new(),
        blinder_seed,
        muls,
        0,
    )
}

/// Complete a general `Fp61` [`OuterLab71ProverState`] from externally computed (e.g. GPU-accelerated)
/// Tier-1 row commitments `tier1`, decomposing leaf witnesses and forming the Tier-2 root.
pub fn commit_fp_with_tier1(
    params: &OuterLab71Params,
    evals: &[Fp],
    tier1: Vec<Vec<Ring71Coeff>>,
    blinder_seed: [u8; 32],
) -> OuterLab71ProverState {
    let shape = params.shape;
    assert_eq!(evals.len(), shape.num_scalars());
    assert_eq!(shape.leaf_limbs, GENERAL_LIMBS, "GeneralFp needs OuterLab71Params::setup (not setup_norm1)");
    assert_eq!(shape.mask_counts, 0);
    assert_eq!(tier1.len(), shape.m_rows, "tier1 row count");
    let leaf_limbs = decompose_fp_rows(params, evals);
    let muls = shape.m_rows * GENERAL_LIMBS * shape.n_col * shape.kappa_1;
    finish_root(
        params,
        ColumnKind::GeneralFp,
        evals.to_vec(),
        PackedWitness::None,
        leaf_limbs,
        tier1,
        Vec::new(),
        blinder_seed,
        muls,
        0,
    )
}

/// Test helper: commit raw custom limb polynomials directly (used by adversarial mutation tests).
pub fn commit_raw_limbs(
    params: &OuterLab71Params,
    kind: ColumnKind,
    evals: Vec<Fp>,
    leaf_limbs: Vec<Vec<Ring71Coeff>>,
    blinder_seed: [u8; 32],
) -> OuterLab71ProverState {
    assert_eq!(leaf_limbs.len(), params.shape.m_rows);
    assert!(kind.limb_count() <= params.shape.leaf_limbs);
    assert_eq!(params.shape.mask_counts, 0);
    let tier1: Vec<Vec<Ring71Coeff>> = par::map_range(params.shape.m_rows, 1, |row| {
        let ntt_vec: Vec<Ring71Ntt> = leaf_limbs[row].iter().map(Ring71Coeff::to_ntt).collect();
        params.a_ntt.iter().map(|arow| dot71(&arow[..ntt_vec.len()], &ntt_vec)).collect()
    });
    finish_root(
        params,
        kind,
        evals,
        PackedWitness::None,
        leaf_limbs,
        tier1,
        Vec::new(),
        blinder_seed,
        0,
        0,
    )
}
