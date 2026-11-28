//! Pay-per-bit / pay-per-nonzero 3-tier `Akita` Ring-SIS commitment (`commit.rs`).
//!
//! - `{0, 1}` bit columns & sparse `Shout` one-hot columns commit with **additions only** (`0` muls,
//!   `0` radix split, `0` work on `0` entries!).
//! - General `Fp61` columns decompose into `GENERAL_LIMBS = 6` balanced base-`2^11` limbs in `[-1023, 1024]`.

use dsig_field::fp::Fp;
use dsig_field::par;
use dsig_field::rng::XofRng;

use crate::params::{
    AkitaParams, COMMIT_WIRE_BYTES, ColumnKind, DECOMP_BITS, DECOMP_INF, DECOMP_LIMBS, GENERAL_LIMBS,
    LIMB_BITS, SIS_RANK,
};
use crate::ring64::{RING_DIM, RING_WIRE_BYTES, Ring64Coeff, Ring64Ntt, decompose_balanced_into, dot_ring_ntt};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AkitaCommitment(pub [Ring64Ntt; SIS_RANK]);

impl AkitaCommitment {
    pub const ZERO: Self = Self([Ring64Ntt::ZERO; SIS_RANK]);

    pub fn to_wire_bytes(&self) -> [u8; COMMIT_WIRE_BYTES] {
        let mut out = [0u8; COMMIT_WIRE_BYTES];
        for (r, ring) in self.0.iter().enumerate() {
            out[r * RING_WIRE_BYTES..(r + 1) * RING_WIRE_BYTES]
                .copy_from_slice(&ring.to_wire_bytes());
        }
        out
    }

    pub fn from_wire_bytes(bytes: &[u8; COMMIT_WIRE_BYTES]) -> Option<Self> {
        let mut rings = [Ring64Ntt::ZERO; SIS_RANK];
        for (r, slot) in rings.iter_mut().enumerate() {
            let chunk: &[u8; RING_WIRE_BYTES] =
                bytes[r * RING_WIRE_BYTES..(r + 1) * RING_WIRE_BYTES].try_into().ok()?;
            *slot = Ring64Ntt::from_wire_bytes(chunk)?;
        }
        Some(Self(rings))
    }
}

/// Prover commitment state retaining the 3-tier `Akita` tree for `O(N)` opening.
pub struct AkitaProverState {
    pub kind: ColumnKind,
    pub evals: Vec<Fp>,
    /// Leaf witness limbs in `Ring64Coeff` indexed `[i0 * d1 + i1][limb * d2 + i2]`.
    pub leaf_limbs: Vec<Vec<Ring64Coeff>>,
    /// Tier-1 leaf commitments `[i0 * d1 + i1]`.
    pub tier1: Vec<[Ring64Ntt; SIS_RANK]>,
    /// Decomposed Tier-1 commitments `[i0]` of length `DECOMP_LIMBS * SIS_RANK * d1`.
    pub tier1_decomp: Vec<Vec<Ring64Coeff>>,
    /// Tier-2 middle commitments `[i0]`.
    pub tier2: Vec<[Ring64Ntt; SIS_RANK]>,
    /// Decomposed Tier-2 commitments + `SIS_RANK` root blinders (`DECOMP_LIMBS * SIS_RANK * d0 + SIS_RANK`),
    /// all with `||.||_inf <= DECOMP_INF` because this vector enters the `LaBRADOR` witness directly.
    pub tier2_decomp: Vec<Ring64Coeff>,
    pub root: AkitaCommitment,
    /// Exact counter of ring/field multiplications performed in Tier-1 leaf commitment (`0` for bits!).
    pub tier1_muls: usize,
    /// Exact counter of nonzero bit additions performed in Tier-1 leaf commitment.
    pub tier1_adds: usize,
}

pub(crate) fn ajtai_mul(mat: &[Vec<Ring64Ntt>; SIS_RANK], vec_ntt: &[Ring64Ntt]) -> [Ring64Ntt; SIS_RANK] {
    core::array::from_fn(|r| dot_ring_ntt(&mat[r][..vec_ntt.len()], vec_ntt))
}

fn decompose_commit_slice(commits: &[[Ring64Ntt; SIS_RANK]]) -> Vec<Ring64Coeff> {
    let mut out = Vec::with_capacity(commits.len() * SIS_RANK * DECOMP_LIMBS);
    for c in commits {
        for r in 0..SIS_RANK {
            let start = out.len();
            out.resize(start + DECOMP_LIMBS, Ring64Coeff::ZERO);
            decompose_balanced_into(&c[r].to_coeff(), DECOMP_BITS, &mut out[start..]);
        }
    }
    out
}

/// Build Tier-2 and the root from the Tier-1 leaf commitments.
#[allow(clippy::too_many_arguments)]
pub(crate) fn finish_upper_tiers(
    params: &AkitaParams,
    kind: ColumnKind,
    evals: Vec<Fp>,
    leaf_limbs: Vec<Vec<Ring64Coeff>>,
    tier1: Vec<[Ring64Ntt; SIS_RANK]>,
    blinder_seed: [u8; 32],
    tier1_muls: usize,
    tier1_adds: usize,
) -> AkitaProverState {
    let (d0, d1) = (params.shape.d0, params.shape.d1);
    let tier1_decomp: Vec<Vec<Ring64Coeff>> = par::map_range(d0, 1, |i0| {
        if tier1[i0 * d1..(i0 + 1) * d1].iter().all(|c| *c == [Ring64Ntt::ZERO; SIS_RANK]) {
            return vec![Ring64Coeff::ZERO; d1 * SIS_RANK * DECOMP_LIMBS];
        }
        decompose_commit_slice(&tier1[i0 * d1..(i0 + 1) * d1])
    });
    let tier2: Vec<[Ring64Ntt; SIS_RANK]> = par::map_range(d0, 1, |i0| {
        if tier1[i0 * d1..(i0 + 1) * d1].iter().all(|c| *c == [Ring64Ntt::ZERO; SIS_RANK]) {
            return [Ring64Ntt::ZERO; SIS_RANK];
        }
        let ntt_vec: Vec<Ring64Ntt> = tier1_decomp[i0].iter().map(Ring64Coeff::to_ntt).collect();
        ajtai_mul(&params.a1_ntt, &ntt_vec)
    });
    let mut tier2_decomp = decompose_commit_slice(&tier2);
    let mut rng = XofRng::from_seed(blinder_seed);
    for _ in 0..SIS_RANK {
        let blind = Ring64Coeff::from_signed(core::array::from_fn(|_| {
            (rng.next_u64() % (2 * DECOMP_INF as u64 + 1)) as i64 - DECOMP_INF
        }));
        tier2_decomp.push(blind);
    }
    let tier2_ntt: Vec<Ring64Ntt> = tier2_decomp.iter().map(Ring64Coeff::to_ntt).collect();
    let root = AkitaCommitment(ajtai_mul(&params.a0_ntt, &tier2_ntt));
    AkitaProverState {
        kind,
        evals,
        leaf_limbs,
        tier1,
        tier1_decomp,
        tier2,
        tier2_decomp,
        root,
        tier1_muls,
        tier1_adds,
    }
}

/// Commit a packed `{0, 1}` bit-table (`words.len() == N / 64`) with **additions only (`0` muls, `0` work on `0`!)**.
pub fn commit_bits_packed(
    params: &AkitaParams,
    words: &[u64],
    blinder_seed: [u8; 32],
) -> AkitaProverState {
    let shape = params.shape;
    assert_eq!(words.len(), shape.num_rings());
    let num_slices = shape.d0 * shape.d1;
    let d2 = shape.d2;

    let slices: Vec<(Vec<Ring64Coeff>, [Ring64Ntt; SIS_RANK], usize)> =
        par::map_range(num_slices, 4, |s| {
            let mut acc = [Ring64Ntt::ZERO; SIS_RANK];
            let mut limbs = vec![Ring64Coeff::ZERO; d2];
            let mut adds = 0usize;
            for i2 in 0..d2 {
                let mut w = words[s * d2 + i2];
                if w == 0 {
                    continue;
                }
                let mut cf = [Fp::ZERO; RING_DIM];
                while w != 0 {
                    let k = w.trailing_zeros() as usize;
                    w &= w - 1;
                    cf[k] = Fp::ONE;
                    let col_add = &params.a2_bit_add[i2][k];
                    for (a, c) in acc.iter_mut().zip(col_add) {
                        a.add_assign(c);
                    }
                    adds += 1;
                }
                limbs[i2] = Ring64Coeff(cf);
            }
            (limbs, acc, adds)
        });

    let mut leaf_limbs = Vec::with_capacity(num_slices);
    let mut tier1 = Vec::with_capacity(num_slices);
    let mut total_adds = 0usize;
    for (l, c, a) in slices {
        leaf_limbs.push(l);
        tier1.push(c);
        total_adds += a;
    }
    let evals: Vec<Fp> = (0..shape.num_scalars())
        .map(|idx| Fp::from(((words[idx >> 6] >> (idx & 63)) & 1) == 1))
        .collect();
    finish_upper_tiers(params, ColumnKind::Bit, evals, leaf_limbs, tier1, blinder_seed, 0, total_adds)
}

/// Commit a sparse `{0, 1}` vector (`Shout` one-hot indicators) given ONLY its sorted/unsorted
/// nonzero indices `ones` in `0..N`: `O(ones.len())` leaf additions, `0` muls, `0` work on zero slices!
pub fn commit_sparse_ones(
    params: &AkitaParams,
    ones: &[usize],
    blinder_seed: [u8; 32],
) -> AkitaProverState {
    let shape = params.shape;
    let n = shape.num_scalars();
    let num_slices = shape.d0 * shape.d1;
    let d2 = shape.d2;
    debug_assert_eq!(d2, 1 << shape.l2);

    let mut evals = vec![Fp::ZERO; n];
    let mut leaf_limbs: Vec<Vec<Ring64Coeff>> =
        (0..num_slices).map(|_| vec![Ring64Coeff::ZERO; d2]).collect();
    let mut tier1 = vec![[Ring64Ntt::ZERO; SIS_RANK]; num_slices];
    let mut total_adds = 0usize;

    for &idx in ones {
        assert!(idx < n, "sparse bit index out of range");
        if evals[idx] == Fp::ONE {
            continue; // deduplicate if caller passed duplicate index
        }
        evals[idx] = Fp::ONE;
        let ring_idx = idx >> 6;
        let k = idx & 63;
        let s = ring_idx >> shape.l2;
        let i2 = ring_idx & (d2 - 1);
        leaf_limbs[s][i2].0[k] = Fp::ONE;
        for (t, c) in tier1[s].iter_mut().zip(&params.a2_bit_add[i2][k]) {
            t.add_assign(c);
        }
        total_adds += 1;
    }

    finish_upper_tiers(params, ColumnKind::Bit, evals, leaf_limbs, tier1, blinder_seed, 0, total_adds)
}

/// Commit a general `Fp61` table (`evals.len() == N`) via `GENERAL_LIMBS` balanced base-`2^11` limbs.
pub fn commit_fp(
    params: &AkitaParams,
    evals: &[Fp],
    blinder_seed: [u8; 32],
) -> AkitaProverState {
    let shape = params.shape;
    assert_eq!(evals.len(), shape.num_scalars());
    assert_eq!(shape.leaf_limbs, GENERAL_LIMBS, "GeneralFp needs AkitaParams::setup (not setup_norm1)");
    let num_slices = shape.d0 * shape.d1;
    let d2 = shape.d2;

    let slices: Vec<(Vec<Ring64Coeff>, [Ring64Ntt; SIS_RANK])> =
        par::map_range(num_slices, 2, |s| {
            let mut limbs = vec![Ring64Coeff::ZERO; GENERAL_LIMBS * d2];
            let mut split = [Ring64Coeff::ZERO; GENERAL_LIMBS];
            for i2 in 0..d2 {
                let base = (s * d2 + i2) * RING_DIM;
                let raw: [Fp; RING_DIM] = evals[base..base + RING_DIM].try_into().expect("ring-sized chunk");
                decompose_balanced_into(&Ring64Coeff(raw), LIMB_BITS, &mut split);
                for (l, limb) in split.iter().enumerate() {
                    limbs[l * d2 + i2] = *limb;
                }
            }
            let ntt_vec: Vec<Ring64Ntt> = limbs.iter().map(Ring64Coeff::to_ntt).collect();
            let c = ajtai_mul(&params.a2_ntt, &ntt_vec);
            (limbs, c)
        });

    let mut leaf_limbs = Vec::with_capacity(num_slices);
    let mut tier1 = Vec::with_capacity(num_slices);
    for (l, c) in slices {
        leaf_limbs.push(l);
        tier1.push(c);
    }
    let muls = num_slices * GENERAL_LIMBS * d2 * SIS_RANK;
    finish_upper_tiers(
        params,
        ColumnKind::GeneralFp,
        evals.to_vec(),
        leaf_limbs,
        tier1,
        blinder_seed,
        muls,
        0,
    )
}

/// Test-only helper: commit raw custom limb polynomials directly (used by adversarial mutation tests
/// to construct norm-overflow or `{0, 1, -1}` non-boolean witnesses with valid `Akita` commitments!).
pub fn commit_raw_limbs(
    params: &AkitaParams,
    kind: ColumnKind,
    evals: Vec<Fp>,
    leaf_limbs: Vec<Vec<Ring64Coeff>>,
    blinder_seed: [u8; 32],
) -> AkitaProverState {
    let num_slices = params.shape.d0 * params.shape.d1;
    assert_eq!(leaf_limbs.len(), num_slices);
    assert!(kind.limb_count() <= params.shape.leaf_limbs);
    let tier1: Vec<[Ring64Ntt; SIS_RANK]> = par::map_range(num_slices, 2, |s| {
        let ntt_vec: Vec<Ring64Ntt> = leaf_limbs[s].iter().map(Ring64Coeff::to_ntt).collect();
        ajtai_mul(&params.a2_ntt, &ntt_vec)
    });
    finish_upper_tiers(params, kind, evals, leaf_limbs, tier1, blinder_seed, 0, 0)
}
