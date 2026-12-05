//! Zero-heap streaming combinatorics and `Keccak-f[1600]` verification for `FrontierSumFts`
//! (`Compact1122` and `Full256Bit`), eliminating the `2,730,000 B` `FrontierDpTable` allocation
//! while preserving 100% bit-exact wire and rank/unrank equivalence.
//!
//! ### Root Cause & Combinatorial Reduction
//! `FrontierDpTable::build(Compact1122)` allocates `2,714,880 B` (`99.45%` of `2.73 MB`) for the
//! dense table `dec_counts[k][u] = [x^u](1 + x + ... + x^{w-1})^k` (`35 * 1,616` `U384` entries)
//! plus `15,120 B` for `sub_counts[t][ell]`.
//!
//! 1. **Exact Inclusion-Exclusion + Downward Step Recurrence (`0 B` heap)**:
//!    By $(1 + x + \dots + x^{w-1})^k = (1 - x^w)^k (1 - x)^{-k}$, for $k \ge 1$:
//!    $$D(k, u) = \sum_{j = 0}^{\min(k, \lfloor u / w \rfloor)} (-1)^j \binom{k}{j} \binom{u - j w + k - 1}{k - 1}.$$
//!    Across all built-in profiles, $\min(k, \lfloor S / w \rfloor) \le 28$ (`16` for `Compact1122`),
//!    and every term $\binom{k}{j}\binom{u - j w + k - 1}{k - 1} < 2^{228}$ fits inside a 4-limb
//!    `U256` with 28 bits of headroom. During `unrank` and `rank`, as $a$ steps $0, 1, \dots, w - 1$,
//!    $u = \text{rem\_sum} - a$ decrements by $1$ and each active binomial $B_j(u)$ updates in $O(1)$
//!    via $B_j(u - 1) = B_j(u) \cdot (u - j w) / (u - j w + k - 1)$ using 32-bit half-limb `u64`
//!    short division (emitting zero software `__udivti3` calls on 64-bit targets including SBF).
//! 2. **Compile-Time Subtree Counts (`.rodata`, `0 B` heap/stack)**:
//!    `unrank_frontier` and `rank_frontier` query `N(t, ell)` only for $0 \le t < h$. For
//!    `Compact1122` ($h = 8, L = 34$), $N(t, \ell) < 2^{48}$ fits in `u64` (`2,240 B` in `.rodata`);
//!    for `Full256Bit` ($h = 8, L = 72$), $N(t, \ell) < 2^{94}$ fits in `u128`.
//! 3. **Single-Permutation Chain Stepping**:
//!    `TAG_CHAIN` and `TAG_MERGE` frames with 32-byte nodes align their invariant `(5, pid, pk_seed,
//!    v_be, next_len)` prefix to the exact 136-byte `cSHAKE256` rate boundary, cutting `Compact1122`
//!    verification from `14,070` down to `4,722` `Keccak-f[1600]` permutations (`2.98x` fewer).

use qsag_accel::ct::{ct_eq_bytes, ct_lt_u64, ct_select_u64, ct_zeroize_bytes, ct_zeroize_u64s};
use qsag_accel::keccak::{cshake256_framed_xof, keccak_f1600};
use qsag_core::sponge::keccak::cshake256_static_midstate;

use crate::frontier::{
    EpochKeyLink, FrontierFtsError, FrontierFtsParams, FrontierFtsProfile, FrontierFtsPublicKey,
    FrontierFtsSignature, RotatedEpochVote, TAG_CHAIN, TAG_EPOCH_VOTE, TAG_HMSG, TAG_MERGE,
    TAG_MSG_PRE,
};
use crate::u384::U384;

/// Maximum `frontier_len` across all supported `FrontierFtsProfile`s (`Full256Bit = 72`).
pub const MAX_FRONTIER_LEN: usize = 72;

/// Maximum inclusion-exclusion index `floor(S / w)` across all profiles (`Full256Bit: 144 / 5 = 28`).
const MAX_INCL_EXCL_TERMS: usize = 29;

/// Maximum pending left-sibling stack depth when folding an antichain frontier in a height-`<= 8` tree (`h + 1 = 9`).
const MAX_TREE_STACK: usize = 10;

/// Serialized public-key size for `Compact1122` (`pk_seed || root`).
pub const COMPACT1122_PK_BYTES: usize = 64;
/// Serialized signature size for `Compact1122`.
pub const COMPACT1122_SIG_BYTES: usize = 1122;
/// Serialized `RotatedEpochVote` size for `Compact1122`.
pub const COMPACT1122_VOTE_BYTES: usize = 72 + COMPACT1122_SIG_BYTES;
/// Serialized byte size of [`Compact1122VerifyCursor`] for chunked on-chain SBF execution.
pub const COMPACT1122_CURSOR_BYTES: usize = 628;

const CURSOR_MAGIC: &[u8; 8] = b"QSFTSCUR";

// ============================================================================
// Fixed-width 256-bit unsigned helper (`U256`, 4 little-endian `u64` limbs)
// ============================================================================

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct U256([u64; 4]);

impl U256 {
    const ZERO: Self = Self([0; 4]);
    const ONE: Self = Self([1, 0, 0, 0]);

    #[inline]
    const fn is_zero(self) -> bool {
        (self.0[0] | self.0[1] | self.0[2] | self.0[3]) == 0
    }

    #[inline]
    const fn add(self, rhs: Self) -> Self {
        let mut out = [0u64; 4];
        let mut carry = 0u128;
        let mut i = 0;
        while i < 4 {
            let s = (self.0[i] as u128) + (rhs.0[i] as u128) + carry;
            out[i] = s as u64;
            carry = s >> 64;
            i += 1;
        }
        debug_assert!(carry == 0);
        Self(out)
    }

    #[inline]
    const fn sub(self, rhs: Self) -> Self {
        let mut out = [0u64; 4];
        let mut borrow = 0u64;
        let mut i = 0;
        while i < 4 {
            let (d1, b1) = self.0[i].overflowing_sub(rhs.0[i]);
            let (d2, b2) = d1.overflowing_sub(borrow);
            out[i] = d2;
            borrow = (b1 as u64) | (b2 as u64);
            i += 1;
        }
        debug_assert!(borrow == 0);
        Self(out)
    }

    /// Pure 64-bit half-limb multiplication by `rhs: u32` (zero 128x128 `__multi3` calls on SBF).
    #[inline]
    const fn mul_u32(self, rhs: u32) -> Self {
        let r = rhs as u64;
        let mut out = [0u64; 4];
        let mut carry = 0u64;
        let mut idx = 0usize;
        while idx < 8 {
            let limb = self.0[idx / 2];
            let shift = (idx % 2) * 32;
            let half = (limb >> shift) & 0xFFFF_FFFF;
            let prod = half * r + carry;
            out[idx / 2] |= (prod & 0xFFFF_FFFF) << shift;
            carry = prod >> 32;
            idx += 1;
        }
        debug_assert!(carry == 0);
        Self(out)
    }

    #[inline]
    const fn mul_u64(self, rhs: u64) -> Self {
        if rhs <= u32::MAX as u64 {
            return self.mul_u32(rhs as u32);
        }
        let mut out = [0u64; 4];
        let mut carry = 0u128;
        let r = rhs as u128;
        let mut i = 0;
        while i < 4 {
            let p = (self.0[i] as u128) * r + carry;
            out[i] = p as u64;
            carry = p >> 64;
            i += 1;
        }
        debug_assert!(carry == 0);
        Self(out)
    }

    #[inline]
    const fn mul_u128(self, rhs: u128) -> Self {
        if rhs <= u32::MAX as u128 {
            return self.mul_u32(rhs as u32);
        }
        let lo = rhs as u64;
        let hi = (rhs >> 64) as u64;
        let p_lo = self.mul_u64(lo);
        if hi == 0 {
            return p_lo;
        }
        let mut out = p_lo.0;
        let mut carry = 0u128;
        let h = hi as u128;
        let mut i = 0;
        while i < 3 {
            let cur = (out[i + 1] as u128) + (self.0[i] as u128) * h + carry;
            out[i + 1] = cur as u64;
            carry = cur >> 64;
            i += 1;
        }
        debug_assert!(carry == 0 && self.0[3] == 0);
        Self(out)
    }

    /// Exact division by `d` (`1 <= d < 2^32`) using 32-bit half-limbs over native `u64` division
    /// (zero 128-bit `__udivti3` calls on 64-bit RISC/SBF targets).
    #[inline]
    const fn div_exact_u32(self, d: u32) -> Self {
        debug_assert!(d > 0);
        let d64 = d as u64;
        let mut out = [0u64; 4];
        let mut rem = 0u64;
        let mut idx = 8usize;
        while idx > 0 {
            idx -= 1;
            let limb = self.0[idx / 2];
            let shift = (idx % 2) * 32;
            let half = (limb >> shift) & 0xFFFF_FFFF;
            let cur = (rem << 32) | half;
            let q = cur / d64;
            rem = cur - q * d64;
            out[idx / 2] |= q << shift;
        }
        debug_assert!(rem == 0);
        Self(out)
    }

    #[inline]
    const fn to_u384(self) -> U384 {
        U384([self.0[0], self.0[1], self.0[2], self.0[3], 0, 0])
    }
}

/// Exact binomial coefficient $\binom{n}{r} < 2^{256}$ computed via multiplicative recurrence.
#[inline]
const fn binom_u256(n: usize, r: usize) -> U256 {
    if r > n {
        return U256::ZERO;
    }
    let k = if r < n - r { r } else { n - r };
    let mut acc = U256::ONE;
    let mut i = 1usize;
    while i <= k {
        acc = acc.mul_u64((n - k + i) as u64).div_exact_u32(i as u32);
        i += 1;
    }
    acc
}

/// Evaluate $D(k, u) = [x^u](1 + x + \dots + x^{w-1})^k$ directly in `O(u / w)` stack space.
const fn decoration_count_at(w: usize, k: usize, u: usize) -> U384 {
    if k == 0 {
        return if u == 0 { U384::ONE } else { U384::ZERO };
    }
    if u > k * (w - 1) {
        return U384::ZERO;
    }
    let max_j = if k < u / w { k } else { u / w };
    let mut c_kj = 1u128;
    let mut even_sum = U256::ZERO;
    let mut odd_sum = U256::ZERO;
    let mut j = 0usize;
    while j <= max_j {
        if j > 0 {
            c_kj = (c_kj * ((k - j + 1) as u128)) / (j as u128);
        }
        let b = binom_u256(u - j * w + k - 1, k - 1);
        let term = b.mul_u128(c_kj);
        if (j & 1) == 0 {
            even_sum = even_sum.add(term);
        } else {
            odd_sum = odd_sum.add(term);
        }
        j += 1;
    }
    even_sum.sub(odd_sum).to_u384()
}

// ============================================================================
// Compile-Time Profile Cardinalities & Subtree Counts (`.rodata`, `0 B` heap)
// ============================================================================

/// Precomputed domain cardinalities `(N(h, L), D(L, S), M = N * D)` for a [`FrontierFtsProfile`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProfileCardinalities {
    pub frontier_cardinality: U384,
    pub decoration_cardinality: U384,
    pub total_cardinality: U384,
}

const fn build_compact_sub_counts() -> ([[u64; 35]; 8], u64) {
    let p = FrontierFtsProfile::Compact1122.params();
    let (h, l) = (p.tree_height, p.frontier_len);
    let mut sub = [[0u64; 35]; 8];
    sub[0][1] = 1;
    let mut t = 1usize;
    while t < h {
        sub[t][1] = 1;
        let half = 1usize << (t - 1);
        let max_ell = if l < (1usize << t) { l } else { 1usize << t };
        let mut ell = 2usize;
        while ell <= max_ell {
            let i_min = if ell > half { ell - half } else { 1 };
            let i_max = if half < ell - 1 { half } else { ell - 1 };
            let mut acc = 0u64;
            let mut i = i_min;
            while i <= i_max {
                acc += sub[t - 1][i] * sub[t - 1][ell - i];
                i += 1;
            }
            sub[t][ell] = acc;
            ell += 1;
        }
        t += 1;
    }
    let half_root = 1usize << (h - 1);
    let i_min = if l > half_root { l - half_root } else { 1 };
    let i_max = if half_root < l - 1 { half_root } else { l - 1 };
    let mut root_cnt = 0u64;
    let mut i = i_min;
    while i <= i_max {
        root_cnt += sub[h - 1][i] * sub[h - 1][l - i];
        i += 1;
    }
    (sub, root_cnt)
}

const fn build_full256_sub_counts() -> ([[u128; 73]; 8], u128) {
    let p = FrontierFtsProfile::Full256Bit.params();
    let (h, l) = (p.tree_height, p.frontier_len);
    let mut sub = [[0u128; 73]; 8];
    sub[0][1] = 1;
    let mut t = 1usize;
    while t < h {
        sub[t][1] = 1;
        let half = 1usize << (t - 1);
        let max_ell = if l < (1usize << t) { l } else { 1usize << t };
        let mut ell = 2usize;
        while ell <= max_ell {
            let i_min = if ell > half { ell - half } else { 1 };
            let i_max = if half < ell - 1 { half } else { ell - 1 };
            let mut acc = 0u128;
            let mut i = i_min;
            while i <= i_max {
                acc += sub[t - 1][i] * sub[t - 1][ell - i];
                i += 1;
            }
            sub[t][ell] = acc;
            ell += 1;
        }
        t += 1;
    }
    let half_root = 1usize << (h - 1);
    let i_min = if l > half_root { l - half_root } else { 1 };
    let i_max = if half_root < l - 1 { half_root } else { l - 1 };
    let mut root_cnt = 0u128;
    let mut i = i_min;
    while i <= i_max {
        root_cnt += sub[h - 1][i] * sub[h - 1][l - i];
        i += 1;
    }
    (sub, root_cnt)
}

#[cfg(any(test, feature = "test-params"))]
const fn build_fast256_sub_counts() -> ([[u64; 9]; 5], u64) {
    let p = FrontierFtsProfile::Fast256Test.params();
    let (h, l) = (p.tree_height, p.frontier_len);
    let mut sub = [[0u64; 9]; 5];
    sub[0][1] = 1;
    let mut t = 1usize;
    while t < h {
        sub[t][1] = 1;
        let half = 1usize << (t - 1);
        let max_ell = if l < (1usize << t) { l } else { 1usize << t };
        let mut ell = 2usize;
        while ell <= max_ell {
            let i_min = if ell > half { ell - half } else { 1 };
            let i_max = if half < ell - 1 { half } else { ell - 1 };
            let mut acc = 0u64;
            let mut i = i_min;
            while i <= i_max {
                acc += sub[t - 1][i] * sub[t - 1][ell - i];
                i += 1;
            }
            sub[t][ell] = acc;
            ell += 1;
        }
        t += 1;
    }
    let half_root = 1usize << (h - 1);
    let i_min = if l > half_root { l - half_root } else { 1 };
    let i_max = if half_root < l - 1 { half_root } else { l - 1 };
    let mut root_cnt = 0u64;
    let mut i = i_min;
    while i <= i_max {
        root_cnt += sub[h - 1][i] * sub[h - 1][l - i];
        i += 1;
    }
    (sub, root_cnt)
}

const COMPACT1122_SUB_AND_ROOT: ([[u64; 35]; 8], u64) = build_compact_sub_counts();
const FULL256_SUB_AND_ROOT: ([[u128; 73]; 8], u128) = build_full256_sub_counts();
#[cfg(any(test, feature = "test-params"))]
const FAST256_SUB_AND_ROOT: ([[u64; 9]; 5], u64) = build_fast256_sub_counts();

const fn build_profile_cardinalities(
    profile: FrontierFtsProfile,
    frontier_cardinality: U384,
) -> ProfileCardinalities {
    let p = profile.params();
    let decoration_cardinality = decoration_count_at(p.winternitz_w, p.frontier_len, p.target_sum);
    let total_cardinality = match frontier_cardinality.checked_mul(decoration_cardinality) {
        Some(v) => v,
        None => panic!("profile cardinality fits in U384"),
    };
    ProfileCardinalities {
        frontier_cardinality,
        decoration_cardinality,
        total_cardinality,
    }
}

const COMPACT1122_CARDS: ProfileCardinalities = build_profile_cardinalities(
    FrontierFtsProfile::Compact1122,
    U384::from_u64(COMPACT1122_SUB_AND_ROOT.1),
);
const FULL256_CARDS: ProfileCardinalities = build_profile_cardinalities(
    FrontierFtsProfile::Full256Bit,
    U384::from_u128(FULL256_SUB_AND_ROOT.1),
);
#[cfg(any(test, feature = "test-params"))]
const FAST256_CARDS: ProfileCardinalities = build_profile_cardinalities(
    FrontierFtsProfile::Fast256Test,
    U384::from_u64(FAST256_SUB_AND_ROOT.1),
);

/// Compile-time cardinalities `(N(h, L), D(L, S), M)` for `profile` (`0 B` heap).
#[inline]
pub const fn profile_cardinalities(profile: FrontierFtsProfile) -> ProfileCardinalities {
    match profile {
        FrontierFtsProfile::Compact1122 => COMPACT1122_CARDS,
        FrontierFtsProfile::Full256Bit => FULL256_CARDS,
        #[cfg(any(test, feature = "test-params"))]
        FrontierFtsProfile::Fast256Test => FAST256_CARDS,
    }
}

#[inline]
fn subtree_count_u128(profile: FrontierFtsProfile, t: usize, ell: usize) -> u128 {
    match profile {
        FrontierFtsProfile::Compact1122 => {
            if t < 8 && ell < 35 {
                COMPACT1122_SUB_AND_ROOT.0[t][ell] as u128
            } else {
                0
            }
        }
        FrontierFtsProfile::Full256Bit => {
            if t < 8 && ell < 73 {
                FULL256_SUB_AND_ROOT.0[t][ell]
            } else {
                0
            }
        }
        #[cfg(any(test, feature = "test-params"))]
        FrontierFtsProfile::Fast256Test => {
            if t < 5 && ell < 9 {
                FAST256_SUB_AND_ROOT.0[t][ell] as u128
            } else {
                0
            }
        }
    }
}

// ============================================================================
// Zero-Heap Streaming Unrank & Rank (`< 1.6 KiB` stack frame)
// ============================================================================

fn unrank_subtree_into(
    profile: FrontierFtsProfile,
    node: u32,
    t: usize,
    ell: usize,
    r_f: u128,
    out: &mut [u32],
    cursor: &mut usize,
) {
    if ell == 1 {
        out[*cursor] = node;
        *cursor += 1;
        return;
    }
    let half_leaves = 1usize << (t - 1);
    let i_min = 1usize.max(ell.saturating_sub(half_leaves));
    let i_max = half_leaves.min(ell - 1);

    let mut cur_r = r_f;
    let mut chosen_i = i_min;
    let mut chosen_right = 1u128;
    for i in i_min..=i_max {
        let left_cnt = subtree_count_u128(profile, t - 1, i);
        let right_cnt = subtree_count_u128(profile, t - 1, ell - i);
        let bucket = left_cnt * right_cnt;
        if cur_r < bucket {
            chosen_i = i;
            chosen_right = right_cnt;
            break;
        }
        cur_r -= bucket;
    }
    let (r_left, r_right) = if (cur_r >> 64) == 0 && (chosen_right >> 64) == 0 {
        let num = cur_r as u64;
        let den = chosen_right as u64;
        ((num / den) as u128, (num % den) as u128)
    } else {
        (cur_r / chosen_right, cur_r % chosen_right)
    };
    unrank_subtree_into(profile, 2 * node, t - 1, chosen_i, r_left, out, cursor);
    unrank_subtree_into(
        profile,
        2 * node + 1,
        t - 1,
        ell - chosen_i,
        r_right,
        out,
        cursor,
    );
}

/// Unrank a single decoration coordinate `a in 0..w` for remaining chain count `rem_k`
/// (`0 <= rem_k < L`), updating `(rem_sum, r_dec)` in place (`< 1.5 KiB` stack, `0 B` heap).
#[inline(never)]
fn unrank_single_decoration<const TERMS: usize>(
    w: usize,
    rem_k: usize,
    rem_sum: &mut usize,
    r_dec: &mut U384,
) -> Result<u8, FrontierFtsError> {
    if rem_k == 0 {
        if *rem_sum >= w || !r_dec.is_zero() {
            return Err(FrontierFtsError::RankOutOfRange);
        }
        let a = *rem_sum as u8;
        *rem_sum = 0;
        return Ok(a);
    }

    let cur_sum = *rem_sum;
    let max_j = rem_k.min(cur_sum / w);
    let mut c_kj = [0u128; TERMS];
    let mut b_j = [U256::ZERO; TERMS];
    c_kj[0] = 1;
    b_j[0] = binom_u256(cur_sum + rem_k - 1, rem_k - 1);
    for j in 1..=max_j {
        c_kj[j] = if rem_k < 62 {
            (((c_kj[j - 1] as u64) * ((rem_k - j + 1) as u64)) / (j as u64)) as u128
        } else {
            (c_kj[j - 1] * ((rem_k - j + 1) as u128)) / (j as u128)
        };
        b_j[j] = binom_u256(cur_sum - j * w + rem_k - 1, rem_k - 1);
    }

    let a_limit = (w - 1).min(cur_sum);
    for a in 0..=a_limit {
        let u = cur_sum - a;
        let mut even_sum = U256::ZERO;
        let mut odd_sum = U256::ZERO;
        let mut j = 0usize;
        while j <= max_j {
            if !b_j[j].is_zero() {
                let term = b_j[j].mul_u128(c_kj[j]);
                if (j & 1) == 0 {
                    even_sum = even_sum.add(term);
                } else {
                    odd_sum = odd_sum.add(term);
                }
            }
            j += 1;
        }
        let bucket = even_sum.sub(odd_sum).to_u384();
        if r_dec.ct_lt(bucket) {
            *rem_sum = cur_sum - a;
            return Ok(a as u8);
        }
        *r_dec = r_dec.overflowing_sub(bucket).0;

        let mut j_step = 0usize;
        while j_step <= max_j {
            let jw = j_step * w;
            if u <= jw {
                b_j[j_step] = U256::ZERO;
            } else {
                let rem = u - jw;
                let m = (rem + rem_k - 1) as u32;
                b_j[j_step] = b_j[j_step].mul_u32(rem as u32).div_exact_u32(m);
            }
            j_step += 1;
        }
    }
    Err(FrontierFtsError::RankOutOfRange)
}

#[inline(never)]
fn unrank_decorations_into(
    p: FrontierFtsParams,
    dec_card: U384,
    mut r_dec: U384,
    out: &mut [u8],
) -> Result<(), FrontierFtsError> {
    if !r_dec.ct_lt(dec_card) || out.len() < p.frontier_len {
        return Err(FrontierFtsError::RankOutOfRange);
    }
    let l = p.frontier_len;
    let mut rem_sum = p.target_sum;
    for (pos, slot) in out[..l].iter_mut().enumerate() {
        *slot = unrank_single_decoration::<MAX_INCL_EXCL_TERMS>(
            p.winternitz_w, l - 1 - pos, &mut rem_sum, &mut r_dec,
        )?;
    }
    Ok(())
}

/// Zero-allocation bijective unrank `rank < M(h, w, L, S)` into caller-supplied slices
/// `frontier_out[..L]` and `offsets_out[..L]`, matching [`crate::FrontierDpTable::unrank`] bit-for-bit.
pub fn unrank_streaming(
    profile: FrontierFtsProfile,
    rank: U384,
    frontier_out: &mut [u32],
    offsets_out: &mut [u8],
) -> Result<(), FrontierFtsError> {
    let p = profile.params();
    let cards = profile_cardinalities(profile);
    if frontier_out.len() < p.frontier_len || offsets_out.len() < p.frontier_len {
        return Err(FrontierFtsError::ProfileMismatch);
    }
    if !rank.ct_lt(cards.total_cardinality) {
        return Err(FrontierFtsError::RankOutOfRange);
    }
    let (r_front, r_dec) = rank.ct_divmod(cards.decoration_cardinality);
    if !r_front.ct_lt(cards.frontier_cardinality) {
        return Err(FrontierFtsError::RankOutOfRange);
    }
    let mut cursor = 0usize;
    unrank_subtree_into(
        profile,
        1,
        p.tree_height,
        p.frontier_len,
        r_front.low_u128(),
        &mut frontier_out[..p.frontier_len],
        &mut cursor,
    );
    if cursor != p.frontier_len {
        return Err(FrontierFtsError::InvalidAntichainFrontier);
    }
    unrank_decorations_into(p, cards.decoration_cardinality, r_dec, offsets_out)
}

fn node_leaf_interval(node: u32, h: usize) -> Result<(u32, u32), FrontierFtsError> {
    if node <= 1 {
        return Err(FrontierFtsError::InvalidAntichainFrontier);
    }
    let depth = 31usize.saturating_sub(node.leading_zeros() as usize);
    if depth > h {
        return Err(FrontierFtsError::InvalidAntichainFrontier);
    }
    let shift = h - depth;
    Ok((node << shift, (node + 1) << shift))
}

fn rank_subtree_slice(
    profile: FrontierFtsProfile,
    h: usize,
    node: u32,
    t: usize,
    slice: &[u32],
) -> Result<u128, FrontierFtsError> {
    if slice.is_empty() {
        return Err(FrontierFtsError::InvalidAntichainFrontier);
    }
    if slice.len() == 1 {
        if node > 1 && slice[0] == node {
            return Ok(0);
        }
        return Err(FrontierFtsError::InvalidAntichainFrontier);
    }
    if t == 0 {
        return Err(FrontierFtsError::InvalidAntichainFrontier);
    }
    let depth = 31usize.saturating_sub(node.leading_zeros() as usize);
    let shift = h - depth;
    let mid_leaf = (2 * node + 1) << (shift - 1);

    let mut split_idx = 0usize;
    let mut expected_leaf = node << shift;
    for (idx, &v) in slice.iter().enumerate() {
        let (lo, hi) = node_leaf_interval(v, h)?;
        if lo != expected_leaf {
            return Err(FrontierFtsError::InvalidAntichainFrontier);
        }
        expected_leaf = hi;
        if hi <= mid_leaf {
            split_idx = idx + 1;
        }
    }
    let end_leaf = (node + 1) << shift;
    if expected_leaf != end_leaf || split_idx == 0 || split_idx >= slice.len() {
        return Err(FrontierFtsError::InvalidAntichainFrontier);
    }
    let ell = slice.len();
    let half_leaves = 1usize << (t - 1);
    let i_min = 1usize.max(ell.saturating_sub(half_leaves));
    let i_max = half_leaves.min(ell - 1);
    if split_idx < i_min || split_idx > i_max {
        return Err(FrontierFtsError::InvalidAntichainFrontier);
    }
    let mut prefix_rank = 0u128;
    for i in i_min..split_idx {
        prefix_rank +=
            subtree_count_u128(profile, t - 1, i) * subtree_count_u128(profile, t - 1, ell - i);
    }
    let r_left = rank_subtree_slice(profile, h, 2 * node, t - 1, &slice[..split_idx])?;
    let r_right = rank_subtree_slice(profile, h, 2 * node + 1, t - 1, &slice[split_idx..])?;
    let right_cnt = subtree_count_u128(profile, t - 1, ell - split_idx);
    Ok(prefix_rank + r_left * right_cnt + r_right)
}

#[inline(never)]
fn rank_decorations_streaming(
    p: FrontierFtsParams,
    offsets: &[u8],
) -> Result<U384, FrontierFtsError> {
    let l = p.frontier_len;
    let w = p.winternitz_w;
    if offsets.len() != l {
        return Err(FrontierFtsError::InvalidDecorationSum);
    }
    let mut sum = 0usize;
    for &a in offsets {
        if (a as usize) >= w {
            return Err(FrontierFtsError::InvalidDecorationSum);
        }
        sum += a as usize;
    }
    if sum != p.target_sum {
        return Err(FrontierFtsError::InvalidDecorationSum);
    }

    let mut rem_sum = p.target_sum;
    let mut rank = U384::ZERO;
    let mut c_kj = [0u128; MAX_INCL_EXCL_TERMS];
    let mut b_j = [U256::ZERO; MAX_INCL_EXCL_TERMS];

    for (pos, &cur_b) in offsets.iter().enumerate() {
        let rem_k = l - 1 - pos;
        let cur_a = cur_b as usize;
        if rem_k == 0 || cur_a == 0 {
            rem_sum -= cur_a;
            continue;
        }
        let max_j = rem_k.min(rem_sum / w);
        c_kj[0] = 1;
        b_j[0] = binom_u256(rem_sum + rem_k - 1, rem_k - 1);
        for j in 1..=max_j {
            c_kj[j] = if rem_k < 62 {
                (((c_kj[j - 1] as u64) * ((rem_k - j + 1) as u64)) / (j as u64)) as u128
            } else {
                (c_kj[j - 1] * ((rem_k - j + 1) as u128)) / (j as u128)
            };
            b_j[j] = binom_u256(rem_sum - j * w + rem_k - 1, rem_k - 1);
        }
        for a in 0..cur_a {
            let u = rem_sum - a;
            let mut even_sum = U256::ZERO;
            let mut odd_sum = U256::ZERO;
            for j in 0..=max_j {
                if !b_j[j].is_zero() {
                    let term = b_j[j].mul_u128(c_kj[j]);
                    if (j & 1) == 0 {
                        even_sum = even_sum.add(term);
                    } else {
                        odd_sum = odd_sum.add(term);
                    }
                }
            }
            let term = even_sum.sub(odd_sum).to_u384();
            rank = rank.overflowing_add(term).0;

            for j_step in 0..=max_j {
                let jw = j_step * w;
                if u <= jw {
                    b_j[j_step] = U256::ZERO;
                } else {
                    let rem = u - jw;
                    let m = (rem + rem_k - 1) as u32;
                    b_j[j_step] = b_j[j_step].mul_u32(rem as u32).div_exact_u32(m);
                }
            }
        }
        rem_sum -= cur_a;
    }
    let _ = (ct_lt_u64, ct_select_u64);
    Ok(rank)
}

/// Zero-allocation bijective rank `(frontier, offsets) -> rank < M(h, w, L, S)`,
/// matching [`crate::FrontierDpTable::rank`] bit-for-bit.
pub fn rank_streaming(
    profile: FrontierFtsProfile,
    frontier: &[u32],
    offsets: &[u8],
) -> Result<U384, FrontierFtsError> {
    let p = profile.params();
    if frontier.len() != p.frontier_len {
        return Err(FrontierFtsError::InvalidAntichainFrontier);
    }
    let r_front = U384::from_u128(rank_subtree_slice(
        profile,
        p.tree_height,
        1,
        p.tree_height,
        frontier,
    )?);
    let r_dec = rank_decorations_streaming(p, offsets)?;
    let cards = profile_cardinalities(profile);
    Ok(r_front
        .wrapping_mul(cards.decoration_cardinality)
        .overflowing_add(r_dec)
        .0)
}

// ============================================================================
// Single-Permutation Midstate + Block-1 Chain/Merge Engine (`node_bytes == 32`)
// ============================================================================

const CHAIN_MIDSTATE: [u64; 25] = cshake256_static_midstate(TAG_CHAIN);
const MERGE_MIDSTATE: [u64; 25] = cshake256_static_midstate(TAG_MERGE);

#[inline]
fn bytes32_to_words4(bytes: &[u8]) -> [u64; 4] {
    [
        u64::from_le_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        ]),
        u64::from_le_bytes([
            bytes[8], bytes[9], bytes[10], bytes[11], bytes[12], bytes[13], bytes[14], bytes[15],
        ]),
        u64::from_le_bytes([
            bytes[16], bytes[17], bytes[18], bytes[19], bytes[20], bytes[21], bytes[22], bytes[23],
        ]),
        u64::from_le_bytes([
            bytes[24], bytes[25], bytes[26], bytes[27], bytes[28], bytes[29], bytes[30], bytes[31],
        ]),
    ]
}

#[inline]
fn words4_to_bytes32(words: [u64; 4]) -> [u8; 32] {
    let mut out = [0u8; 32];
    out[0..8].copy_from_slice(&words[0].to_le_bytes());
    out[8..16].copy_from_slice(&words[1].to_le_bytes());
    out[16..24].copy_from_slice(&words[2].to_le_bytes());
    out[24..32].copy_from_slice(&words[3].to_le_bytes());
    out
}

/// Build the invariant rate-block-1 state (`5 || 56 || pid || 32 || pk_seed || 8 || 0 || fourth_len`)
/// shared across all nodes of one verification call; lane `15` receives `(node_v as u64).swap_bytes()`.
#[inline]
fn build_block1_template(
    midstate: [u64; 25],
    pid: &[u8; 56],
    pk_seed: &[u8; 32],
    fourth_len: u64,
) -> [u64; 25] {
    let mut st = midstate;
    st[0] ^= 5;
    st[1] ^= 56;
    let mut k = 0usize;
    while k < 7 {
        let off = 8 * k;
        let w = u64::from_le_bytes([
            pid[off],
            pid[off + 1],
            pid[off + 2],
            pid[off + 3],
            pid[off + 4],
            pid[off + 5],
            pid[off + 6],
            pid[off + 7],
        ]);
        st[2 + k] ^= w;
        k += 1;
    }
    st[9] ^= 32;
    let sd = bytes32_to_words4(pk_seed);
    st[10] ^= sd[0];
    st[11] ^= sd[1];
    st[12] ^= sd[2];
    st[13] ^= sd[3];
    st[14] ^= 8;
    // st[15] is XORed per node with `(node_v as u64).swap_bytes()`.
    st[16] ^= fourth_len;
    st
}

#[inline]
fn chain_node_prefix(chain_b1_template: &[u64; 25], node_v: u32) -> [u64; 25] {
    let mut st = *chain_b1_template;
    st[15] ^= (node_v as u64).swap_bytes();
    keccak_f1600(&mut st);
    st
}

#[inline]
fn chain_step_once(prefix_state: &[u64; 25], step_j: usize, cur: [u64; 4]) -> [u64; 4] {
    let mut st = *prefix_state;
    st[0] ^= (step_j as u64).swap_bytes();
    st[1] ^= 32;
    st[2] ^= cur[0];
    st[3] ^= cur[1];
    st[4] ^= cur[2];
    st[5] ^= cur[3];
    st[6] ^= 0x04;
    st[16] ^= 0x8000_0000_0000_0000;
    keccak_f1600(&mut st);
    [st[0], st[1], st[2], st[3]]
}

#[inline]
fn merge_pair_32(
    merge_b1_template: &[u64; 25],
    parent_v: u32,
    left: [u64; 4],
    right: [u64; 4],
) -> [u64; 4] {
    let mut st = *merge_b1_template;
    st[15] ^= (parent_v as u64).swap_bytes();
    keccak_f1600(&mut st);
    st[0] ^= left[0];
    st[1] ^= left[1];
    st[2] ^= left[2];
    st[3] ^= left[3];
    st[4] ^= 32;
    st[5] ^= right[0];
    st[6] ^= right[1];
    st[7] ^= right[2];
    st[8] ^= right[3];
    st[9] ^= 0x04;
    st[16] ^= 0x8000_0000_0000_0000;
    keccak_f1600(&mut st);
    [st[0], st[1], st[2], st[3]]
}

/// Scalar stack-minimal chain-and-tree verifier (`< 1.3 KiB` stack frame, `0 B` heap),
/// suitable for Solana SBF's 4,096 B per-frame stack limit and freestanding targets.
#[inline(never)]
pub(crate) fn verify_chains_scalar_32(
    pid: &[u8; 56],
    pk_seed: &[u8; 32],
    pk_root: &[u8; 32],
    w: usize,
    frontier: &[u32],
    offsets: &[u8],
    chain_values: &[u8],
) -> Result<(), FrontierFtsError> {
    if frontier.len() != offsets.len() || chain_values.len() != frontier.len() * 32 {
        return Err(FrontierFtsError::MalformedSignatureLength);
    }
    let chain_b1 = build_block1_template(CHAIN_MIDSTATE, pid, pk_seed, 8);
    let merge_b1 = build_block1_template(MERGE_MIDSTATE, pid, pk_seed, 32);

    let mut stack = [(0u32, [0u64; 4]); MAX_TREE_STACK];
    let mut stack_len = 0usize;

    for (idx, (&v, &a_pos)) in frontier.iter().zip(offsets.iter()).enumerate() {
        let start = a_pos as usize;
        if start >= w {
            return Err(FrontierFtsError::SignatureVerificationFailed);
        }
        let mut cur = bytes32_to_words4(&chain_values[idx * 32..(idx + 1) * 32]);
        if start < w - 1 {
            let prefix = chain_node_prefix(&chain_b1, v);
            for step in start..(w - 1) {
                cur = chain_step_once(&prefix, step, cur);
            }
        }
        if stack_len >= MAX_TREE_STACK {
            return Err(FrontierFtsError::SignatureVerificationFailed);
        }
        stack[stack_len] = (v, cur);
        stack_len += 1;

        while stack_len >= 2 {
            let (left_v, left_end) = stack[stack_len - 2];
            let (right_v, right_end) = stack[stack_len - 1];
            if (left_v & 1) == 0 && right_v == left_v + 1 {
                stack_len -= 2;
                let parent_v = left_v >> 1;
                let mut parent_cur = merge_pair_32(&merge_b1, parent_v, left_end, right_end);
                if parent_v > 1 && w > 1 {
                    let prefix = chain_node_prefix(&chain_b1, parent_v);
                    for step in 0..(w - 1) {
                        parent_cur = chain_step_once(&prefix, step, parent_cur);
                    }
                }
                stack[stack_len] = (parent_v, parent_cur);
                stack_len += 1;
            } else {
                break;
            }
        }
    }

    if stack_len != 1 || stack[0].0 != 1 {
        return Err(FrontierFtsError::SignatureVerificationFailed);
    }
    let candidate_root = words4_to_bytes32(stack[0].1);
    if !ct_eq_bytes(&candidate_root, pk_root) {
        return Err(FrontierFtsError::SignatureVerificationFailed);
    }
    Ok(())
}

/// Level-parallel 8-lane SIMD batch chain-and-tree verifier (`0 B` heap) for host CPUs
/// (AVX-512 / AVX2 / NEON+SHA3 via `qsag_core::sponge::keccak::keccak_f1600_batch`).
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
#[inline(never)]
pub(crate) fn verify_chains_simd_32(
    pid: &[u8; 56],
    pk_seed: &[u8; 32],
    pk_root: &[u8; 32],
    h: usize,
    w: usize,
    frontier: &[u32],
    offsets: &[u8],
    chain_values: &[u8],
) -> Result<(), FrontierFtsError> {
    use qsag_core::sponge::keccak::keccak_f1600_batch;

    let l = frontier.len();
    if l == 0 || l > MAX_FRONTIER_LEN || l != offsets.len() || chain_values.len() != l * 32 {
        return Err(FrontierFtsError::MalformedSignatureLength);
    }
    let chain_b1 = build_block1_template(CHAIN_MIDSTATE, pid, pk_seed, 8);
    let merge_b1 = build_block1_template(MERGE_MIDSTATE, pid, pk_seed, 32);

    let mut nodes = [0u32; MAX_FRONTIER_LEN];
    let mut ends = [[0u64; 4]; MAX_FRONTIER_LEN];
    for i in 0..l {
        if (offsets[i] as usize) >= w {
            return Err(FrontierFtsError::SignatureVerificationFailed);
        }
        nodes[i] = frontier[i];
        ends[i] = bytes32_to_words4(&chain_values[i * 32..(i + 1) * 32]);
    }

    // 1. Advance all independent frontier chains (`offsets[i] .. w - 1`) in 8-lane SIMD batches.
    let mut need_idx = [0usize; MAX_FRONTIER_LEN];
    let mut need_len = 0usize;
    for i in 0..l {
        if (offsets[i] as usize) + 1 < w {
            need_idx[need_len] = i;
            need_len += 1;
        }
    }
    let mut batch_start = 0usize;
    while batch_start < need_len {
        let count = (need_len - batch_start).min(8);
        let mut prefixes = [[0u64; 25]; 8];
        for lane in 0..count {
            let idx = need_idx[batch_start + lane];
            prefixes[lane] = chain_b1;
            prefixes[lane][15] ^= (nodes[idx] as u64).swap_bytes();
        }
        keccak_f1600_batch(&mut prefixes[..count]);

        let mut cur_steps = [0usize; 8];
        for lane in 0..count {
            cur_steps[lane] = offsets[need_idx[batch_start + lane]] as usize;
        }
        loop {
            let mut active_lanes = [0usize; 8];
            let mut states = [[0u64; 25]; 8];
            let mut active = 0usize;
            for lane in 0..count {
                let step = cur_steps[lane];
                if step + 1 < w {
                    let idx = need_idx[batch_start + lane];
                    let c = ends[idx];
                    let mut st = prefixes[lane];
                    st[0] ^= (step as u64).swap_bytes();
                    st[1] ^= 32;
                    st[2] ^= c[0];
                    st[3] ^= c[1];
                    st[4] ^= c[2];
                    st[5] ^= c[3];
                    st[6] ^= 0x04;
                    st[16] ^= 0x8000_0000_0000_0000;
                    states[active] = st;
                    active_lanes[active] = lane;
                    cur_steps[lane] = step + 1;
                    active += 1;
                }
            }
            if active == 0 {
                break;
            }
            keccak_f1600_batch(&mut states[..active]);
            for k in 0..active {
                let lane = active_lanes[k];
                let idx = need_idx[batch_start + lane];
                let st = &states[k];
                ends[idx] = [st[0], st[1], st[2], st[3]];
            }
        }
        batch_start += count;
    }

    // 2. Fold sibling pairs bottom-up by tree depth (`depth = h` down to `1`): all merges and
    //    `0 .. w - 1` parent chains at the same depth are mutually independent and step in lockstep!
    let mut cur_len = l;
    for depth in (1..=h).rev() {
        let level_min = 1u32 << depth;
        let level_max = 1u32 << (depth + 1);

        let mut merged_pos = [0usize; MAX_FRONTIER_LEN / 2 + 1];
        let mut merged_parents = [0u32; MAX_FRONTIER_LEN / 2 + 1];
        let mut merged_left = [[0u64; 4]; MAX_FRONTIER_LEN / 2 + 1];
        let mut merged_right = [[0u64; 4]; MAX_FRONTIER_LEN / 2 + 1];
        let mut num_merges = 0usize;

        let mut next_nodes = [0u32; MAX_FRONTIER_LEN];
        let mut next_ends = [[0u64; 4]; MAX_FRONTIER_LEN];
        let mut next_len = 0usize;

        let mut i = 0usize;
        while i < cur_len {
            let v = nodes[i];
            if v >= level_min
                && v < level_max
                && (v & 1) == 0
                && i + 1 < cur_len
                && nodes[i + 1] == v + 1
            {
                let parent_v = v >> 1;
                merged_pos[num_merges] = next_len;
                merged_parents[num_merges] = parent_v;
                merged_left[num_merges] = ends[i];
                merged_right[num_merges] = ends[i + 1];
                num_merges += 1;
                next_nodes[next_len] = parent_v;
                next_len += 1;
                i += 2;
            } else {
                next_nodes[next_len] = v;
                next_ends[next_len] = ends[i];
                next_len += 1;
                i += 1;
            }
        }

        // Batch-hash all `num_merges` parent merges at `depth - 1`, then lockstep-advance `0 .. w - 1`
        // whenever `depth > 1` (`parent_v > 1`).
        let mut m_start = 0usize;
        while m_start < num_merges {
            let count = (num_merges - m_start).min(8);
            let mut states = [[0u64; 25]; 8];
            for lane in 0..count {
                states[lane] = merge_b1;
                states[lane][15] ^= (merged_parents[m_start + lane] as u64).swap_bytes();
            }
            keccak_f1600_batch(&mut states[..count]);
            for lane in 0..count {
                let l_end = merged_left[m_start + lane];
                let r_end = merged_right[m_start + lane];
                let st = &mut states[lane];
                st[0] ^= l_end[0];
                st[1] ^= l_end[1];
                st[2] ^= l_end[2];
                st[3] ^= l_end[3];
                st[4] ^= 32;
                st[5] ^= r_end[0];
                st[6] ^= r_end[1];
                st[7] ^= r_end[2];
                st[8] ^= r_end[3];
                st[9] ^= 0x04;
                st[16] ^= 0x8000_0000_0000_0000;
            }
            keccak_f1600_batch(&mut states[..count]);

            let mut cur_vals = [[0u64; 4]; 8];
            for lane in 0..count {
                let st = &states[lane];
                cur_vals[lane] = [st[0], st[1], st[2], st[3]];
            }

            if depth > 1 && w > 1 {
                let mut prefixes = [[0u64; 25]; 8];
                for lane in 0..count {
                    prefixes[lane] = chain_b1;
                    prefixes[lane][15] ^= (merged_parents[m_start + lane] as u64).swap_bytes();
                }
                keccak_f1600_batch(&mut prefixes[..count]);

                for step in 0..(w - 1) {
                    let step_swapped = (step as u64).swap_bytes();
                    for lane in 0..count {
                        let c = cur_vals[lane];
                        let mut st = prefixes[lane];
                        st[0] ^= step_swapped;
                        st[1] ^= 32;
                        st[2] ^= c[0];
                        st[3] ^= c[1];
                        st[4] ^= c[2];
                        st[5] ^= c[3];
                        st[6] ^= 0x04;
                        st[16] ^= 0x8000_0000_0000_0000;
                        states[lane] = st;
                    }
                    keccak_f1600_batch(&mut states[..count]);
                    for lane in 0..count {
                        let st = &states[lane];
                        cur_vals[lane] = [st[0], st[1], st[2], st[3]];
                    }
                }
            }

            for lane in 0..count {
                next_ends[merged_pos[m_start + lane]] = cur_vals[lane];
            }
            m_start += count;
        }

        nodes = next_nodes;
        ends = next_ends;
        cur_len = next_len;
    }

    if cur_len != 1 || nodes[0] != 1 {
        return Err(FrontierFtsError::SignatureVerificationFailed);
    }
    let candidate_root = words4_to_bytes32(ends[0]);
    if !ct_eq_bytes(&candidate_root, pk_root) {
        return Err(FrontierFtsError::SignatureVerificationFailed);
    }
    Ok(())
}

#[inline]
pub(crate) fn verify_chains_dispatch_32(
    pid: &[u8; 56],
    pk_seed: &[u8; 32],
    pk_root: &[u8; 32],
    h: usize,
    w: usize,
    frontier: &[u32],
    offsets: &[u8],
    chain_values: &[u8],
) -> Result<(), FrontierFtsError> {
    #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
    {
        let _ = h;
        verify_chains_scalar_32(pid, pk_seed, pk_root, w, frontier, offsets, chain_values)
    }
    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
    {
        verify_chains_simd_32(pid, pk_seed, pk_root, h, w, frontier, offsets, chain_values)
    }
}

// ============================================================================
// Public Zero-Heap Streaming Wire Verifiers & Resumable SBF Cursor
// ============================================================================

#[inline]
fn prehash_and_squeeze_rank(
    profile: FrontierFtsProfile,
    pk_seed: &[u8; 32],
    pk_root: &[u8; 32],
    msg: &[u8],
    randomizer: &[u8; 32],
    grind_counter: u16,
) -> Result<([u8; 56], [u8; 32], U384), FrontierFtsError> {
    let p = profile.params();
    if (grind_counter as u64) >= (1u64 << p.counter_bits) {
        return Err(FrontierFtsError::SignatureVerificationFailed);
    }
    let pid = profile.pid_bytes();
    let mut msg_digest32 = [0u8; 32];
    cshake256_framed_xof(TAG_MSG_PRE, &[&pid, pk_seed, pk_root, msg], &mut msg_digest32);

    let ctr_be = grind_counter.to_be_bytes();
    let needed = p.index_bits.div_ceil(8);
    let mut buf = [0u8; 48];
    cshake256_framed_xof(
        TAG_HMSG,
        &[&pid, &ctr_be, pk_seed, pk_root, randomizer, &msg_digest32],
        &mut buf[..needed],
    );
    let rank = U384::from_top_bits_be(&buf[..needed], p.index_bits);
    ct_zeroize_bytes(&mut buf);
    Ok((pid, msg_digest32, rank))
}

/// Verify a serialized `FrontierSumFts` signature directly from wire slices with **`0 B` heap
/// allocation** and **`< 2 KiB` per-frame stack**, matching [`crate::verify_frontier_fts`] bit-for-bit.
pub fn verify_frontier_fts_wire(
    profile: FrontierFtsProfile,
    pk_seed: &[u8; 32],
    pk_root: &[u8; 32],
    msg: &[u8],
    sig_bytes: &[u8],
) -> Result<(), FrontierFtsError> {
    if sig_bytes.len() != profile.signature_bytes() {
        return Err(FrontierFtsError::MalformedSignatureLength);
    }
    let p = profile.params();
    if p.node_bytes != 32 || p.counter_bits != 16 {
        return Err(FrontierFtsError::ProfileMismatch);
    }
    let mut randomizer = [0u8; 32];
    randomizer.copy_from_slice(&sig_bytes[0..32]);
    let grind_counter = u16::from_be_bytes([sig_bytes[32], sig_bytes[33]]);
    let chain_values = &sig_bytes[34..];

    let (pid, _digest, target_rank) =
        prehash_and_squeeze_rank(profile, pk_seed, pk_root, msg, &randomizer, grind_counter)?;
    let cards = profile_cardinalities(profile);
    if !target_rank.ct_lt(cards.total_cardinality) {
        return Err(FrontierFtsError::SignatureVerificationFailed);
    }

    let mut frontier = [0u32; MAX_FRONTIER_LEN];
    let mut offsets = [0u8; MAX_FRONTIER_LEN];
    unrank_streaming(
        profile,
        target_rank,
        &mut frontier[..p.frontier_len],
        &mut offsets[..p.frontier_len],
    )?;

    verify_chains_dispatch_32(
        &pid,
        pk_seed,
        pk_root,
        p.tree_height,
        p.winternitz_w,
        &frontier[..p.frontier_len],
        &offsets[..p.frontier_len],
        chain_values,
    )
}

/// Zero-heap wire verifier specialized to the 1,122-byte [`FrontierFtsProfile::Compact1122`] profile.
#[inline]
pub fn verify_compact1122_wire(
    pk_seed: &[u8; 32],
    pk_root: &[u8; 32],
    msg: &[u8],
    sig_bytes: &[u8; COMPACT1122_SIG_BYTES],
) -> Result<(), FrontierFtsError> {
    verify_frontier_fts_wire(
        FrontierFtsProfile::Compact1122,
        pk_seed,
        pk_root,
        msg,
        sig_bytes,
    )
}

/// Stack-minimal (`< 1.8 KiB` per-frame stack, `0 B` heap) single-lane wire verifier for
/// [`FrontierFtsProfile::Compact1122`], obeying Solana SBF's 4,096-byte stack frame limit on every target.
#[inline(never)]
pub fn verify_compact1122_wire_sbf(
    pk_seed: &[u8; 32],
    pk_root: &[u8; 32],
    msg: &[u8],
    sig_bytes: &[u8; COMPACT1122_SIG_BYTES],
) -> Result<(), FrontierFtsError> {
    let profile = FrontierFtsProfile::Compact1122;
    let p = profile.params();
    let mut randomizer = [0u8; 32];
    randomizer.copy_from_slice(&sig_bytes[0..32]);
    let grind_counter = u16::from_be_bytes([sig_bytes[32], sig_bytes[33]]);
    let (pid, _digest, target_rank) =
        prehash_and_squeeze_rank(profile, pk_seed, pk_root, msg, &randomizer, grind_counter)?;
    if !target_rank.ct_lt(COMPACT1122_CARDS.total_cardinality) {
        return Err(FrontierFtsError::SignatureVerificationFailed);
    }
    let mut frontier = [0u32; 34];
    let mut offsets = [0u8; 34];
    unrank_streaming(profile, target_rank, &mut frontier, &mut offsets)?;
    verify_chains_scalar_32(
        &pid,
        pk_seed,
        pk_root,
        p.winternitz_w,
        &frontier,
        &offsets,
        &sig_bytes[34..],
    )
}

/// Zero-table streaming verifier accepting decoded [`FrontierFtsPublicKey`] and
/// [`FrontierFtsSignature`] without allocating or requiring a [`crate::FrontierDpTable`].
pub fn verify_frontier_fts_streaming(
    pk: &FrontierFtsPublicKey,
    msg: &[u8],
    sig: &FrontierFtsSignature,
) -> Result<(), FrontierFtsError> {
    let p = pk.profile.params();
    if p.node_bytes != 32 || pk.root.len() != 32 {
        return Err(FrontierFtsError::SignatureVerificationFailed);
    }
    if sig.randomizer.len() != 32 || sig.chain_values.len() != p.frontier_len * 32 {
        return Err(FrontierFtsError::MalformedSignatureLength);
    }
    let mut pk_root = [0u8; 32];
    pk_root.copy_from_slice(&pk.root);
    let mut randomizer = [0u8; 32];
    randomizer.copy_from_slice(&sig.randomizer);

    let (pid, _digest, target_rank) = prehash_and_squeeze_rank(
        pk.profile,
        &pk.pk_seed,
        &pk_root,
        msg,
        &randomizer,
        sig.grind_counter,
    )?;
    let cards = profile_cardinalities(pk.profile);
    if !target_rank.ct_lt(cards.total_cardinality) {
        return Err(FrontierFtsError::SignatureVerificationFailed);
    }

    let mut frontier = [0u32; MAX_FRONTIER_LEN];
    let mut offsets = [0u8; MAX_FRONTIER_LEN];
    unrank_streaming(
        pk.profile,
        target_rank,
        &mut frontier[..p.frontier_len],
        &mut offsets[..p.frontier_len],
    )?;

    verify_chains_dispatch_32(
        &pid,
        &pk.pk_seed,
        &pk_root,
        p.tree_height,
        p.winternitz_w,
        &frontier[..p.frontier_len],
        &offsets[..p.frontier_len],
        &sig.chain_values,
    )
}

/// Zero-heap wire verifier for a 1,194-byte `Compact1122` [`RotatedEpochVote`], returning the
/// authenticated `(pk_seed, next_epoch_pk_root)` for `expected_epoch + 1`.
pub fn verify_rotated_epoch_vote_compact1122_wire(
    current_pk_seed: &[u8; 32],
    current_pk_root: &[u8; 32],
    chain_id: &[u8; 32],
    expected_epoch: u64,
    expected_vote_digest: &[u8; 32],
    vote_bytes: &[u8; COMPACT1122_VOTE_BYTES],
) -> Result<([u8; 32], [u8; 32]), FrontierFtsError> {
    if expected_epoch.checked_add(1).is_none() {
        return Err(FrontierFtsError::SignatureVerificationFailed);
    }
    let epoch = u64::from_be_bytes([
        vote_bytes[0],
        vote_bytes[1],
        vote_bytes[2],
        vote_bytes[3],
        vote_bytes[4],
        vote_bytes[5],
        vote_bytes[6],
        vote_bytes[7],
    ]);
    if epoch != expected_epoch || !ct_eq_bytes(&vote_bytes[8..40], expected_vote_digest) {
        return Err(FrontierFtsError::SignatureVerificationFailed);
    }
    let mut next_root = [0u8; 32];
    next_root.copy_from_slice(&vote_bytes[40..72]);
    let mut link_msg = [0u8; 32];
    cshake256_framed_xof(
        TAG_EPOCH_VOTE,
        &[
            chain_id,
            &epoch.to_be_bytes(),
            expected_vote_digest,
            &next_root,
        ],
        &mut link_msg,
    );
    verify_frontier_fts_wire(
        FrontierFtsProfile::Compact1122,
        current_pk_seed,
        current_pk_root,
        &link_msg,
        &vote_bytes[72..],
    )?;
    Ok((*current_pk_seed, next_root))
}

impl RotatedEpochVote {
    /// Authenticate a decoded [`RotatedEpochVote`] without allocating or supplying a
    /// [`crate::FrontierDpTable`].
    pub fn verify_streaming(
        &self,
        current: &FrontierFtsPublicKey,
        chain_id: &[u8; 32],
        expected_epoch: u64,
        expected_vote_digest: &[u8; 32],
    ) -> Result<FrontierFtsPublicKey, FrontierFtsError> {
        if current.profile.params().node_bytes != 32
            || current.profile.params().max_safe_uses != 1
            || current.root.len() != 32
            || self.link.epoch != expected_epoch
            || expected_epoch.checked_add(1).is_none()
            || &self.vote_digest != expected_vote_digest
        {
            return Err(FrontierFtsError::SignatureVerificationFailed);
        }
        let mut link_msg = [0u8; 32];
        cshake256_framed_xof(
            TAG_EPOCH_VOTE,
            &[
                chain_id,
                &self.link.epoch.to_be_bytes(),
                &self.vote_digest,
                &self.link.next_epoch_pk_root,
            ],
            &mut link_msg,
        );
        verify_frontier_fts_streaming(current, &link_msg, &self.signature)?;
        let _ = EpochKeyLink {
            epoch: self.link.epoch,
            next_epoch_pk_root: self.link.next_epoch_pk_root,
        };
        Ok(FrontierFtsPublicKey {
            profile: current.profile,
            pk_seed: current.pk_seed,
            root: self.link.next_epoch_pk_root.to_vec(),
        })
    }
}

// ============================================================================
// Resumable Zero-Heap `Compact1122VerifyCursor` (`608 B` POD-serializable)
// for Per-Transaction Compute-Budgeted Solana SBF Verification
// ============================================================================

/// Resumable, cryptographically context-bound `Compact1122` verification state machine (`628 B`
/// serialized, `0 B` heap, `< 1.8 KiB` stack per call).
///
/// Allows an on-chain Solana SBF program to partition `Compact1122`'s `4,722` `Keccak-f[1600]`
/// permutations and lazy per-chain decoration unranking across bounded compute-budget instructions
/// (`< 1.4M CU` each) inside a program-owned staging account while binding `(pk_seed, pk_root,
/// msg, sig_bytes)` against mid-flight or post-completion substitution.
///
/// # Trust Boundary
/// `Compact1122VerifyCursor` carries an unkeyed SHA-256 `session_bind` rather than a secret MAC.
/// On-chain callers **must** store serialized cursor bytes exclusively inside a program-owned
/// account (e.g. a Solana PDA owned by the verifying program) and never deserialize a cursor from
/// untrusted instruction data.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Compact1122VerifyCursor {
    session_bind: [u8; 32],
    frontier: [u32; 34],
    rem_r_dec: U384,
    rem_sum: u16,
    stack_nodes: [u32; MAX_TREE_STACK],
    stack_vals: [[u64; 4]; MAX_TREE_STACK],
    stack_len: u8,
    next_frontier_idx: u8,
    active_node: u32,
    active_step: u8,
    active_val: [u64; 4],
    completed: bool,
}

impl Compact1122VerifyCursor {
    fn compute_session_bind(
        pk_seed: &[u8; 32],
        pk_root: &[u8; 32],
        msg: &[u8],
        sig_bytes: &[u8; COMPACT1122_SIG_BYTES],
    ) -> [u8; 32] {
        let mut h = qsag_accel::sha2::Sha256Hasher::new();
        h.update(CURSOR_MAGIC);
        h.update(pk_seed);
        h.update(pk_root);
        h.update(&(msg.len() as u64).to_le_bytes());
        h.update(msg);
        h.update(sig_bytes);
        h.finalize()
    }

    /// Validate wire header + message digest + `unrank_subtree_into` (`~2` Keccak calls +
    /// `u64` tree split, `0 B` heap) and initialize a lazy-unranking chain cursor.
    #[inline(never)]
    pub fn init(
        pk_seed: &[u8; 32],
        pk_root: &[u8; 32],
        msg: &[u8],
        sig_bytes: &[u8; COMPACT1122_SIG_BYTES],
    ) -> Result<Self, FrontierFtsError> {
        let profile = FrontierFtsProfile::Compact1122;
        let p = profile.params();
        let mut randomizer = [0u8; 32];
        randomizer.copy_from_slice(&sig_bytes[0..32]);
        let grind_counter = u16::from_be_bytes([sig_bytes[32], sig_bytes[33]]);

        let (_pid, _digest, target_rank) =
            prehash_and_squeeze_rank(profile, pk_seed, pk_root, msg, &randomizer, grind_counter)?;
        if !target_rank.ct_lt(COMPACT1122_CARDS.total_cardinality) {
            return Err(FrontierFtsError::SignatureVerificationFailed);
        }
        let (r_front, r_dec) = target_rank.ct_divmod(COMPACT1122_CARDS.decoration_cardinality);
        if !r_front.ct_lt(COMPACT1122_CARDS.frontier_cardinality)
            || !r_dec.ct_lt(COMPACT1122_CARDS.decoration_cardinality)
        {
            return Err(FrontierFtsError::SignatureVerificationFailed);
        }
        let mut frontier = [0u32; 34];
        let mut cursor = 0usize;
        unrank_subtree_into(
            profile,
            1,
            p.tree_height,
            p.frontier_len,
            r_front.low_u128(),
            &mut frontier,
            &mut cursor,
        );
        if cursor != 34 {
            return Err(FrontierFtsError::InvalidAntichainFrontier);
        }

        Ok(Self {
            session_bind: Self::compute_session_bind(pk_seed, pk_root, msg, sig_bytes),
            frontier,
            rem_r_dec: r_dec,
            rem_sum: p.target_sum as u16,
            stack_nodes: [0u32; MAX_TREE_STACK],
            stack_vals: [[0u64; 4]; MAX_TREE_STACK],
            stack_len: 0,
            next_frontier_idx: 0,
            active_node: 0,
            active_step: 0,
            active_val: [0u64; 4],
            completed: false,
        })
    }

    /// Advance verification by up to `max_chain_steps` Winternitz/merge/lazy-unrank work units
    /// (`0 B` heap, `< 1.8 KiB` stack). Verifies `(pk_seed, pk_root, msg, sig_bytes)` against
    /// `session_bind` before inspecting `completed` or `max_chain_steps`. Returns `Ok(true)` once
    /// all chains and merges complete and the root matches `pk_root` in constant time, `Ok(false)`
    /// when more steps remain, or `Err` on any tampering or verification failure.
    #[inline(never)]
    pub fn step(
        &mut self,
        pk_seed: &[u8; 32],
        pk_root: &[u8; 32],
        msg: &[u8],
        sig_bytes: &[u8; COMPACT1122_SIG_BYTES],
        max_chain_steps: usize,
    ) -> Result<bool, FrontierFtsError> {
        let expected_bind = Self::compute_session_bind(pk_seed, pk_root, msg, sig_bytes);
        if !ct_eq_bytes(&self.session_bind, &expected_bind) {
            return Err(FrontierFtsError::SignatureVerificationFailed);
        }
        if self.completed {
            return Ok(true);
        }
        if max_chain_steps == 0 {
            return Ok(false);
        }
        let pid = FrontierFtsProfile::Compact1122.pid_bytes();

        let w = 96usize;
        let chain_values = &sig_bytes[34..];
        let chain_b1 = build_block1_template(CHAIN_MIDSTATE, &pid, pk_seed, 8);
        let merge_b1 = build_block1_template(MERGE_MIDSTATE, &pid, pk_seed, 32);

        let mut cached_prefix_node = 0u32;
        let mut cached_prefix_state = [0u64; 25];
        let mut budget = max_chain_steps;

        while budget > 0 {
            if self.active_node != 0 {
                let v = self.active_node;
                let step = self.active_step as usize;
                if step + 1 < w {
                    if cached_prefix_node != v {
                        cached_prefix_state = chain_node_prefix(&chain_b1, v);
                        cached_prefix_node = v;
                    }
                    self.active_val = chain_step_once(&cached_prefix_state, step, self.active_val);
                    self.active_step += 1;
                    budget -= 1;
                    continue;
                }
                let sl = self.stack_len as usize;
                if sl >= MAX_TREE_STACK {
                    ct_zeroize_u64s(&mut cached_prefix_state);
                    return Err(FrontierFtsError::SignatureVerificationFailed);
                }
                self.stack_nodes[sl] = v;
                self.stack_vals[sl] = self.active_val;
                self.stack_len += 1;
                self.active_node = 0;
            }

            let sl = self.stack_len as usize;
            if sl >= 2 {
                let left_v = self.stack_nodes[sl - 2];
                let right_v = self.stack_nodes[sl - 1];
                if (left_v & 1) == 0 && right_v == left_v + 1 {
                    let left_val = self.stack_vals[sl - 2];
                    let right_val = self.stack_vals[sl - 1];
                    self.stack_len -= 2;
                    let parent_v = left_v >> 1;
                    let merged = merge_pair_32(&merge_b1, parent_v, left_val, right_val);
                    budget -= 1;
                    if parent_v > 1 {
                        self.active_node = parent_v;
                        self.active_step = 0;
                        self.active_val = merged;
                    } else {
                        let pos = self.stack_len as usize;
                        self.stack_nodes[pos] = 1;
                        self.stack_vals[pos] = merged;
                        self.stack_len += 1;
                    }
                    continue;
                }
            }

            let idx = self.next_frontier_idx as usize;
            if idx < 34 {
                let v = self.frontier[idx];
                if v <= 1 || v >= (1u32 << 9) {
                    ct_zeroize_u64s(&mut cached_prefix_state);
                    return Err(FrontierFtsError::SignatureVerificationFailed);
                }
                let mut rem_sum = self.rem_sum as usize;
                // Compact1122 only needs indices 0..=floor(target_sum / w).
                const P: FrontierFtsParams = FrontierFtsProfile::Compact1122.params();
                const TERMS: usize = 1 + P.target_sum / P.winternitz_w;
                let a_pos = unrank_single_decoration::<TERMS>(
                    w, 33 - idx, &mut rem_sum, &mut self.rem_r_dec,
                ).map_err(|_| FrontierFtsError::SignatureVerificationFailed)?;
                self.rem_sum = rem_sum as u16;
                self.active_node = v;
                self.active_step = a_pos;
                self.active_val = bytes32_to_words4(&chain_values[idx * 32..(idx + 1) * 32]);
                self.next_frontier_idx += 1;
                budget = budget.saturating_sub(8);
                continue;
            }

            // All 34 frontier chains pushed and no further merges remain.
            ct_zeroize_u64s(&mut cached_prefix_state);
            if self.stack_len != 1
                || self.stack_nodes[0] != 1
                || self.rem_sum != 0
                || !self.rem_r_dec.is_zero()
            {
                return Err(FrontierFtsError::SignatureVerificationFailed);
            }
            let candidate_root = words4_to_bytes32(self.stack_vals[0]);
            if !ct_eq_bytes(&candidate_root, pk_root) {
                return Err(FrontierFtsError::SignatureVerificationFailed);
            }
            self.completed = true;
            return Ok(true);
        }

        ct_zeroize_u64s(&mut cached_prefix_state);
        Ok(false)
    }

    /// Canonical 628-byte serialization for storing the resumable cursor in an on-chain account.
    pub fn to_bytes(&self) -> [u8; COMPACT1122_CURSOR_BYTES] {
        let mut out = [0u8; COMPACT1122_CURSOR_BYTES];
        self.encode_into(&mut out);
        out
    }

    /// Write the cursor directly into program-owned account storage.
    pub fn encode_into(&self, out: &mut [u8; COMPACT1122_CURSOR_BYTES]) {
        let mut p = 0usize;
        out[p..p + 8].copy_from_slice(CURSOR_MAGIC);
        p += 8;
        out[p..p + 32].copy_from_slice(&self.session_bind);
        p += 32;
        for &v in &self.frontier {
            out[p..p + 4].copy_from_slice(&v.to_le_bytes());
            p += 4;
        }
        for &w in &self.rem_r_dec.0 {
            out[p..p + 8].copy_from_slice(&w.to_le_bytes());
            p += 8;
        }
        out[p..p + 2].copy_from_slice(&self.rem_sum.to_le_bytes());
        p += 2;
        for &v in &self.stack_nodes {
            out[p..p + 4].copy_from_slice(&v.to_le_bytes());
            p += 4;
        }
        for words in &self.stack_vals {
            out[p..p + 32].copy_from_slice(&words4_to_bytes32(*words));
            p += 32;
        }
        out[p] = self.stack_len;
        out[p + 1] = self.next_frontier_idx;
        out[p + 2] = self.active_step;
        out[p + 3] = u8::from(self.completed);
        p += 4;
        out[p..p + 2].copy_from_slice(&0u16.to_le_bytes());
        p += 2;
        out[p..p + 4].copy_from_slice(&self.active_node.to_le_bytes());
        p += 4;
        out[p..p + 32].copy_from_slice(&words4_to_bytes32(self.active_val));
        p += 32;
        debug_assert_eq!(p, COMPACT1122_CURSOR_BYTES);
    }

    /// Strict canonical decoder rejecting corrupted magic, reserved padding, or out-of-range indices.
    #[inline(never)]
    pub fn from_bytes(bytes: &[u8; COMPACT1122_CURSOR_BYTES]) -> Option<Self> {
        if &bytes[0..8] != CURSOR_MAGIC {
            return None;
        }
        let mut p = 8usize;
        let mut session_bind = [0u8; 32];
        session_bind.copy_from_slice(&bytes[p..p + 32]);
        p += 32;
        let mut frontier = [0u32; 34];
        for slot in &mut frontier {
            *slot = u32::from_le_bytes([bytes[p], bytes[p + 1], bytes[p + 2], bytes[p + 3]]);
            p += 4;
        }
        let mut rem_limbs = [0u64; 6];
        for slot in &mut rem_limbs {
            *slot = u64::from_le_bytes([
                bytes[p],
                bytes[p + 1],
                bytes[p + 2],
                bytes[p + 3],
                bytes[p + 4],
                bytes[p + 5],
                bytes[p + 6],
                bytes[p + 7],
            ]);
            p += 8;
        }
        let rem_r_dec = U384(rem_limbs);
        let rem_sum = u16::from_le_bytes([bytes[p], bytes[p + 1]]);
        p += 2;
        if rem_sum as usize > 1615 || !rem_r_dec.ct_lt(COMPACT1122_CARDS.decoration_cardinality) {
            return None;
        }
        let mut stack_nodes = [0u32; MAX_TREE_STACK];
        for slot in &mut stack_nodes {
            *slot = u32::from_le_bytes([bytes[p], bytes[p + 1], bytes[p + 2], bytes[p + 3]]);
            p += 4;
        }
        let mut stack_vals = [[0u64; 4]; MAX_TREE_STACK];
        for slot in &mut stack_vals {
            *slot = bytes32_to_words4(&bytes[p..p + 32]);
            p += 32;
        }
        let stack_len = bytes[p];
        let next_frontier_idx = bytes[p + 1];
        let active_step = bytes[p + 2];
        let completed = match bytes[p + 3] {
            0 => false,
            1 => true,
            _ => return None,
        };
        p += 4;
        if bytes[p] != 0 || bytes[p + 1] != 0 {
            return None;
        }
        p += 2;
        if stack_len as usize > MAX_TREE_STACK
            || next_frontier_idx > 34
            || active_step >= 96
        {
            return None;
        }
        let active_node = u32::from_le_bytes([bytes[p], bytes[p + 1], bytes[p + 2], bytes[p + 3]]);
        p += 4;
        if active_node == 1 || active_node >= (1u32 << 9) {
            return None;
        }
        if completed
            && (next_frontier_idx != 34
                || active_node != 0
                || active_step != 0
                || stack_len != 1
                || stack_nodes[0] != 1
                || rem_sum != 0
                || !rem_r_dec.is_zero())
        {
            return None;
        }
        let active_val = bytes32_to_words4(&bytes[p..p + 32]);
        p += 32;
        debug_assert_eq!(p, COMPACT1122_CURSOR_BYTES);
        Some(Self {
            session_bind,
            frontier,
            rem_r_dec,
            rem_sum,
            stack_nodes,
            stack_vals,
            stack_len,
            next_frontier_idx,
            active_node,
            active_step,
            active_val,
            completed,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::FrontierDpTable;
    use crate::frontier::{FrontierFtsSigningKey, verify_frontier_fts};
    use qsag_accel::CpuReferenceBackend;

    #[test]
    fn streaming_cardinalities_unrank_and_rank_match_dp_table_bit_for_bit() {
        for profile in [
            FrontierFtsProfile::Compact1122,
            FrontierFtsProfile::Full256Bit,
            FrontierFtsProfile::Fast256Test,
        ] {
            let dp = FrontierDpTable::build(profile);
            let cards = profile_cardinalities(profile);
            assert_eq!(cards.frontier_cardinality, dp.frontier_cardinality);
            assert_eq!(cards.decoration_cardinality, dp.decoration_cardinality);
            assert_eq!(cards.total_cardinality, dp.total_cardinality);

            let l = profile.params().frontier_len;
            let max_minus_1 = dp.total_cardinality.overflowing_sub(U384::ONE).0;
            let mid = dp.total_cardinality.ct_divmod(U384::from_u64(3)).0;
            let q7 = dp.total_cardinality.ct_divmod(U384::from_u64(7)).0;

            let mut samples = alloc::vec![
                U384::ZERO,
                U384::ONE,
                U384::from_u64(42),
                U384::from_u64(987_654).ct_divmod(dp.total_cardinality).1,
                mid,
                q7,
                max_minus_1,
            ];
            for k in 1..=32u64 {
                let step = dp.total_cardinality.ct_divmod(U384::from_u64(k + 1)).0;
                samples.push(step);
            }

            let mut f_buf = [0u32; MAX_FRONTIER_LEN];
            let mut o_buf = [0u8; MAX_FRONTIER_LEN];
            for r in samples {
                let (expected_f, expected_o) = dp.unrank(r).unwrap();
                unrank_streaming(profile, r, &mut f_buf[..l], &mut o_buf[..l]).unwrap();
                assert_eq!(&f_buf[..l], expected_f.as_slice());
                assert_eq!(&o_buf[..l], expected_o.as_slice());
                assert_eq!(rank_streaming(profile, &f_buf[..l], &o_buf[..l]).unwrap(), r);
            }
            assert_eq!(
                unrank_streaming(
                    profile,
                    dp.total_cardinality,
                    &mut f_buf[..l],
                    &mut o_buf[..l]
                ),
                Err(FrontierFtsError::RankOutOfRange)
            );
        }
    }

    #[test]
    fn streaming_scalar_simd_and_chunked_cursor_match_reference_and_reject_tampering() {
        let accel = CpuReferenceBackend::new();
        let profile = FrontierFtsProfile::Compact1122;
        let dp = FrontierDpTable::build(profile);
        let mut sk = FrontierFtsSigningKey::keygen(
            profile,
            [0x19; 32],
            [0x28; 32],
            [0x37; 32],
            true,
            &accel,
        );
        let msg = b"solana sbf zero-heap streaming compact1122 verification";
        let sig = sk.sign(&dp, msg, &[0x46; 32]).unwrap();
        let wire: [u8; COMPACT1122_SIG_BYTES] = sig.to_bytes(profile).try_into().unwrap();
        let pk_root: [u8; 32] = sk.pk.root.as_slice().try_into().unwrap();

        verify_frontier_fts(&sk.pk, &dp, msg, &sig).unwrap();
        verify_frontier_fts_streaming(&sk.pk, msg, &sig).unwrap();
        verify_compact1122_wire(&sk.pk.pk_seed, &pk_root, msg, &wire).unwrap();

        // Explicitly cross-check scalar stack-minimal engine against SIMD batch engine.
        let pid = profile.pid_bytes();
        let ( _, _, rank ) = prehash_and_squeeze_rank(
            profile,
            &sk.pk.pk_seed,
            &pk_root,
            msg,
            wire[0..32].try_into().unwrap(),
            u16::from_be_bytes([wire[32], wire[33]]),
        )
        .unwrap();
        let mut front = [0u32; 34];
        let mut offs = [0u8; 34];
        unrank_streaming(profile, rank, &mut front, &mut offs).unwrap();
        verify_chains_scalar_32(
            &pid,
            &sk.pk.pk_seed,
            &pk_root,
            96,
            &front,
            &offs,
            &wire[34..],
        )
        .unwrap();

        // Chunked SBF cursor across 350-step slices with full roundtrip account serialization.
        let mut cursor =
            Compact1122VerifyCursor::init(&sk.pk.pk_seed, &pk_root, msg, &wire).unwrap();
        let mut rounds = 0usize;
        loop {
            let snap = cursor.to_bytes();
            cursor = Compact1122VerifyCursor::from_bytes(&snap).unwrap();
            rounds += 1;
            if cursor.step(&sk.pk.pk_seed, &pk_root, msg, &wire, 350).unwrap() {
                break;
            }
            assert!(rounds < 32);
        }
        assert!(rounds >= 5);
        // Completed cursor still enforces `session_bind` against mutated message/key/signature!
        assert_eq!(
            cursor.step(&sk.pk.pk_seed, &pk_root, b"different-msg", &wire, 350),
            Err(FrontierFtsError::SignatureVerificationFailed)
        );
        let mut alt_root = pk_root;
        alt_root[0] ^= 1;
        assert_eq!(
            cursor.step(&sk.pk.pk_seed, &alt_root, msg, &wire, 0),
            Err(FrontierFtsError::SignatureVerificationFailed)
        );

        // Negative rejection: corrupted signature bytes, wrong root, wrong message, and mid-flight swap.
        for flip_pos in [0, 32, 33, 34, 550, COMPACT1122_SIG_BYTES - 1] {
            let mut bad = wire;
            bad[flip_pos] ^= 1;
            assert!(verify_compact1122_wire(&sk.pk.pk_seed, &pk_root, msg, &bad).is_err());

            if let Ok(mut bad_cur) =
                Compact1122VerifyCursor::init(&sk.pk.pk_seed, &pk_root, msg, &bad)
            {
                while let Ok(done) = bad_cur.step(&sk.pk.pk_seed, &pk_root, msg, &bad, 1024) {
                    if done {
                        panic!("tampered signature at {flip_pos} accepted by cursor");
                    }
                }
            }
        }
        let mut wrong_root = pk_root;
        wrong_root[0] ^= 1;
        assert!(verify_compact1122_wire(&sk.pk.pk_seed, &wrong_root, msg, &wire).is_err());

        // Mid-flight substitution of signature bytes after `init` must fail `session_bind` immediately.
        let mut cur2 =
            Compact1122VerifyCursor::init(&sk.pk.pk_seed, &pk_root, msg, &wire).unwrap();
        let mut swapped = wire;
        swapped[100] ^= 1;
        assert_eq!(
            cur2.step(&sk.pk.pk_seed, &pk_root, msg, &swapped, 100),
            Err(FrontierFtsError::SignatureVerificationFailed)
        );
    }
}
