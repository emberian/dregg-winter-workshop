//! `SolanaKeccakBaseFold`: Disjoint-Coset Interleaved Zero-Knowledge BaseFold over
//! `(GF(2^64), Ext3 = GF(2^192))` with `32 B` `sol_keccak256` Octopus-deduplicated Merkle trees
//! and `[HKKTW26]` pre-query proof-of-work grinding.
//!
//! # Security Regime (`Everyday80`)
//! * Analyzed strictly at the Unique Decoding Radius `delta = (1 - rho) / 2` (`rho = 1/8`,
//!   `delta = 7/16`, `per_query = -log2(9/16) = 0.830075` bits/query), where `[BCIKS20]` Thm 1.4
//!   holds unconditionally on additive domains over proper subfields (`GF(2^64) ⊂ GF(2^192)`).
//! * `32 B` (`256`-bit) `sol_keccak256` Merkle commitments (`123.36` bits QROM at `t = 2^40`,
//!   `126.0` bits classical at `t = 2^64`).
//! * `pow_bits = 24` (`12.0` bits Grover-halved QROM, `24.0` bits classical), `q = 190` queries:
//!   * `query_rbr_qrom = 190 * 0.830075 + 12.0 = 169.71` bits, `mca_bits = 192 - 14 = 178.0` bits
//!   * `rbr_qrom = 169.66` bits => `qrom_bits = 81.31 >= 80.0` bits at `t = 2^40` quantum queries!
//!   * `rbr_classical = 177.99` bits => `classical_bits = 113.99 >= 104.0` bits at `t = 2^64`!

use crate::field::{CosetDomain, EXT3_BYTES, Ext3, GF2_64, eq_at_index};
use crate::keccak::{Digest, Keccak256Oracle};

/// Security tier IDs stored in `StatementAttestation` PDA.
pub const TIER_EVERYDAY80: u8 = 1;

/// Canonical `Everyday80` BaseFold constants (enforced identically on host and on-chain).
pub const LOG_INV_RATE: usize = 3; // rho = 1/8
pub const POW_BITS: u32 = 24;
pub const NUM_QUERIES: usize = 190;
pub const MAX_QUERIES: usize = 196;
pub const STAGE0_SALT_BYTES: usize = 16;
pub const MAX_TREES: usize = 5;
pub const MAX_FINAL_COEFFS: usize = 8;

/// Merkle domain separators.
pub const DOMAIN_LEAF0: u8 = 0x00;
pub const DOMAIN_LEAF_INNER: u8 = 0x01;
pub const DOMAIN_NODE: u8 = 0x02;

/// Canonical BaseFold dimensions for `code_word_vars in {10, 11}` (`word_vars in {8, 9}`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BaseFoldParams {
    pub security_tier: u8,
    pub word_vars: usize,
    pub code_word_vars: usize,
    pub pad_vars: usize,
    pub log_inv_rate: usize,
    pub final_vars: usize,
    pub num_trees: usize,
    pub fold_schedule: [usize; MAX_TREES],
    pub queries: usize,
    pub pow_bits: u32,
}

impl BaseFoldParams {
    /// Construct canonical `Everyday80` BaseFold parameters for `word_vars in {8, 9}`.
    pub const fn everyday80(word_vars: usize) -> Option<Self> {
        match word_vars {
            8 => Some(Self {
                security_tier: TIER_EVERYDAY80,
                word_vars: 8,
                code_word_vars: 10, // 512 M words (256 data + 256 blind) + 512 pads = 1024
                pad_vars: 9,
                log_inv_rate: LOG_INV_RATE,
                final_vars: 3, // 8 final coeffs, d_final = 6 (64 points)
                num_trees: 4,
                fold_schedule: [1, 2, 2, 2, 0], // sum = 7 = 10 - 3
                queries: NUM_QUERIES,
                pow_bits: POW_BITS,
            }),
            9 => Some(Self {
                security_tier: TIER_EVERYDAY80,
                word_vars: 9,
                code_word_vars: 11, // 1024 M words (512 data + 512 blind) + 512 pads <= 2048
                pad_vars: 9,
                log_inv_rate: LOG_INV_RATE,
                final_vars: 2, // 4 final coeffs, d_final = 5 (32 points)
                num_trees: 5,
                fold_schedule: [1, 2, 2, 2, 2], // sum = 9 = 11 - 2
                queries: NUM_QUERIES,
                pow_bits: POW_BITS,
            }),
            _ => None,
        }
    }

    #[inline]
    pub const fn d0(&self) -> usize {
        self.code_word_vars + self.log_inv_rate
    }

    #[inline]
    pub const fn total_folds(&self) -> usize {
        self.code_word_vars - self.final_vars
    }

    #[inline]
    pub const fn d_final(&self) -> usize {
        self.final_vars + self.log_inv_rate
    }

    #[inline]
    pub const fn stage0_leaves(&self) -> usize {
        1usize << (self.d0() - self.fold_schedule[0])
    }

    /// Canonical 16-byte parameter descriptor bound into the Fiat–Shamir transcript.
    pub const fn descriptor(&self) -> [u8; 16] {
        [
            self.security_tier,
            self.word_vars as u8,
            self.code_word_vars as u8,
            self.pad_vars as u8,
            self.log_inv_rate as u8,
            self.final_vars as u8,
            self.num_trees as u8,
            self.fold_schedule[0] as u8,
            self.fold_schedule[1] as u8,
            self.fold_schedule[2] as u8,
            self.fold_schedule[3] as u8,
            self.fold_schedule[4] as u8,
            (self.queries & 0xFF) as u8,
            ((self.queries >> 8) & 0xFF) as u8,
            self.pow_bits as u8,
            0,
        ]
    }
}

/// Hash one Stage-0 leaf `(fiber_m: [GF2_64; 2], fiber_omega: [Ext3; 2], salt: [u8; 16])`
/// in ONE contiguous `81`-byte `sol_keccak256` (`k = 1`) call!
#[inline]
pub fn hash_stage0_leaf<H: Keccak256Oracle>(
    h: &H,
    m0: GF2_64,
    m1: GF2_64,
    w0: Ext3,
    w1: Ext3,
    salt: &[u8; STAGE0_SALT_BYTES],
) -> Digest {
    let mut buf = [0u8; 1 + 16 + 48 + STAGE0_SALT_BYTES];
    buf[0] = DOMAIN_LEAF0;
    buf[1..9].copy_from_slice(&m0.to_bytes());
    buf[9..17].copy_from_slice(&m1.to_bytes());
    buf[17..41].copy_from_slice(&w0.to_bytes());
    buf[41..65].copy_from_slice(&w1.to_bytes());
    buf[65..81].copy_from_slice(salt);
    h.keccak256(&buf)
}

/// Hash one inner stage leaf (`fold = 2`, 4 `Ext3` elements = `96 B`) in ONE contiguous `97`-byte
/// `sol_keccak256` (`k = 1`) call!
#[inline]
pub fn hash_inner_leaf_4<H: Keccak256Oracle>(h: &H, vals: &[Ext3; 4]) -> Digest {
    let mut buf = [0u8; 1 + 4 * EXT3_BYTES];
    buf[0] = DOMAIN_LEAF_INNER;
    for i in 0..4 {
        buf[1 + i * EXT3_BYTES..1 + (i + 1) * EXT3_BYTES].copy_from_slice(&vals[i].to_bytes());
    }
    h.keccak256(&buf)
}

/// Hash one Merkle internal node in ONE contiguous `70`-byte `sol_keccak256` (`k = 1`) call.
#[inline]
pub fn hash_merkle_node<H: Keccak256Oracle>(
    h: &H,
    level: u8,
    parent_idx: u32,
    left: &Digest,
    right: &Digest,
) -> Digest {
    let mut buf = [0u8; 1 + 1 + 4 + 32 + 32];
    buf[0] = DOMAIN_NODE;
    buf[1] = level;
    buf[2..6].copy_from_slice(&parent_idx.to_le_bytes());
    buf[6..38].copy_from_slice(left);
    buf[38..70].copy_from_slice(right);
    h.keccak256(&buf)
}

/// Zero-alloc in-place Octopus-deduplicated Merkle opening verifier.
///
/// Mutates `indices[..count]` and `hashes[..count]` in place bottom-up from level `0` to `height`,
/// consuming sibling digests sequentially from `siblings` starting at `*sib_cursor`.
pub fn verify_octopus_merkle<H: Keccak256Oracle>(
    h: &H,
    expected_root: &Digest,
    height: usize,
    mut count: usize,
    indices: &mut [u16],
    hashes: &mut [Digest],
    siblings: &[u8],
    sib_cursor: &mut usize,
) -> bool {
    if count == 0 {
        return false;
    }
    for lvl in 0..height {
        let mut out_len = 0usize;
        let mut i = 0usize;
        while i < count {
            let idx = indices[i] as usize;
            let parent = idx >> 1;
            if (idx & 1) == 0 && i + 1 < count && (indices[i + 1] as usize) == idx + 1 {
                let h_node = hash_merkle_node(h, lvl as u8, parent as u32, &hashes[i], &hashes[i + 1]);
                indices[out_len] = parent as u16;
                hashes[out_len] = h_node;
                out_len += 1;
                i += 2;
            } else {
                let Some(sib_slice) = siblings.get(*sib_cursor..*sib_cursor + 32) else {
                    return false;
                };
                *sib_cursor += 32;
                let sib: &[u8; 32] = sib_slice.try_into().unwrap();
                let h_node = if (idx & 1) == 0 {
                    hash_merkle_node(h, lvl as u8, parent as u32, &hashes[i], sib)
                } else {
                    hash_merkle_node(h, lvl as u8, parent as u32, sib, &hashes[i])
                };
                indices[out_len] = parent as u16;
                hashes[out_len] = h_node;
                out_len += 1;
                i += 1;
            }
        }
        count = out_len;
    }
    count == 1 && indices[0] == 0 && hashes[0] == *expected_root
}

/// Fold a single pair `(lo, hi)` at domain pair index `j` and BaseFold step `step` with challenge `r`.
#[inline(always)]
pub fn fold_pair(lo: Ext3, hi: Ext3, tw: GF2_64, r: Ext3) -> Ext3 {
    let coeff = Ext3([r.0[0] ^ tw.0, r.0[1], r.0[2]]);
    lo ^ (coeff * (lo ^ hi))
}

/// Fold a 4-element `fold = 2` fiber at fiber index `q` starting at `step0` with `(r0, r1)` in
/// ONLY 3 `Ext3` multiplications!
#[inline]
pub fn fold_fiber_4(
    vals: &[Ext3; 4],
    q: usize,
    step0: usize,
    r0: Ext3,
    r1: Ext3,
    dom: &CosetDomain,
) -> Ext3 {
    let base_j = q << 1;
    let tw0 = dom.twiddle(step0, base_j);
    let tw1 = dom.twiddle(step0, base_j + 1);
    let u0 = fold_pair(vals[0], vals[1], tw0, r0);
    let u1 = fold_pair(vals[2], vals[3], tw1, r0);
    let tw_hi = dom.twiddle(step0 + 1, q);
    fold_pair(u0, u1, tw_hi, r1)
}

/// Galois–Vandermonde Ring-Switching map `phi(x) = sum_{i=0}^{63} alpha^i * x^{2^i}`.
///
/// Soundness over `GF(2^64) ⊂ Ext3`: the `64 × 64` matrix `V_{i, u} = (X^{2^{-i}})^u` is a
/// Vandermonde matrix on the 64 distinct Galois conjugates of `X`, hence invertible over `GF(2^64)`,
/// giving soundness error `<= 63 / 2^192 < 2^{-186}` with zero dual-basis tables.
///
/// Computes `LHS = sum_{u=0}^{63} X^u * phi(s[u])` in-place using `s_work` (caller-provided
/// scratch slice of length 64 so zero large buffers live on the SBF stack!).
pub fn ring_switch_lhs_in_place(s_work: &mut [Ext3; 64], alpha: Ext3) -> Ext3 {
    let mut acc = Ext3::ZERO;
    let mut alpha_pow = Ext3::ONE;
    for _i in 0..64 {
        // Evaluate `sum_{u=0}^{63} X^u * s_work[u]` via Horner in `X` (`mul_x` = 9 bit ops, 0 clmul!).
        let mut inner = s_work[63];
        for u in (0..63).rev() {
            inner = inner.mul_x() ^ s_work[u];
        }
        acc ^= alpha_pow * inner;
        alpha_pow *= alpha;
        for slot in s_work.iter_mut() {
            *slot = slot.square();
        }
    }
    acc
}

/// Evaluate `W_rs(r_fold, u)` for all `u in 0..(1 << final_vars)` at the end of BaseFold sumcheck,
/// where `M` occupies the lower half `y_{m-1} == 0` of `P_M[0..2^m]` and `z_hi` has length `m - 1`:
/// * For `u >= (1 << (final_vars - 1))` (`y_{m-1} == 1`, pad half): `w_final[u] = 0`.
/// * For `u < (1 << (final_vars - 1))`:
///   `w_final[u] = sum_{i=0}^{63} alpha^i * (prod_{t=0}^{tf-1} (1 ^ r_fold[t] ^ z_hi[t]^{2^i})) * eq(z_hi[tf..m-1]^{2^i}, u)`.
#[inline(never)]
pub fn ring_switch_w_final(
    alpha: Ext3,
    r_fold: &[Ext3],
    z_hi: &[Ext3],
    final_vars: usize,
    w_final: &mut [Ext3],
) {
    let tf = r_fold.len();
    let tail_vars = final_vars - 1; // top variable `y_{m-1}` is fixed to 0 (`1 ^ y_{m-1}`)
    let active_u = 1usize << tail_vars;
    debug_assert_eq!(z_hi.len(), tf + tail_vars);
    debug_assert!(w_final.len() >= (1usize << final_vars));
    for slot in &mut w_final[..(1usize << final_vars)] {
        *slot = Ext3::ZERO;
    }

    let mut one_plus_r = [Ext3::ZERO; 12];
    for t in 0..tf {
        one_plus_r[t] = Ext3::ONE ^ r_fold[t];
    }
    let mut z_cur = [Ext3::ZERO; 12];
    let z_len = z_hi.len();
    z_cur[..z_len].copy_from_slice(z_hi);

    let mut alpha_pow = Ext3::ONE;
    for _i in 0..64 {
        let mut prod = alpha_pow;
        for t in 0..tf {
            prod *= one_plus_r[t] ^ z_cur[t];
        }
        for u in 0..active_u {
            w_final[u] ^= prod * eq_at_index(&z_cur[tf..z_len], u);
        }
        alpha_pow *= alpha;
        for t in 0..z_len {
            z_cur[t] = z_cur[t].square();
        }
    }
}

/// Evaluate `phi(x) = sum_{i=0}^{63} alpha^i * x^{2^i}` for a single `Ext3` element (used by host prover).
pub fn eval_phi(alpha: Ext3, mut x: Ext3) -> Ext3 {
    let mut acc = Ext3::ZERO;
    let mut ap = Ext3::ONE;
    for _ in 0..64 {
        acc ^= ap * x;
        ap *= alpha;
        x = x.square();
    }
    acc
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::{fill_eq_table, xor_transform_ext3};

    #[test]
    fn galois_vandermonde_ring_switching_matches_dense_sum() {
        let mut st = 0x1234_5678_9ABC_DEF0u64;
        let mut next = || {
            st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            st
        };
        // Small table: m = 5 (`m_vars = 4`, 16 packed u64 words in lower half, 16 pads in upper half).
        let final_vars = 2usize;
        let mut words = [0u64; 32];
        for w in &mut words {
            *w = next();
        }
        let mut ext = || Ext3([next(), next(), next()]);
        let z_hi: [Ext3; 4] = core::array::from_fn(|_| ext());
        let r_fold: [Ext3; 3] = core::array::from_fn(|_| ext());
        let alpha = ext();

        // Compute s[u] = M~(u, z_hi) on lower half (16 words).
        let mut eq_z = [Ext3::ZERO; 16];
        fill_eq_table(&z_hi, &mut eq_z);
        let mut s = [Ext3::ZERO; 64];
        for y in 0..16 {
            let w = words[y];
            for u in 0..64 {
                if ((w >> u) & 1) == 1 {
                    s[u] ^= eq_z[y];
                }
            }
        }
        let mut s_work = s;
        let lhs = ring_switch_lhs_in_place(&mut s_work, alpha);

        // Dense RHS = sum_{y=0..16} P_M[y] * phi(eq(z_hi, y)).
        let mut w_dense = [Ext3::ZERO; 32];
        let mut rhs = Ext3::ZERO;
        for y in 0..16 {
            w_dense[y] = eval_phi(alpha, eq_z[y]);
            rhs ^= w_dense[y].mul_gf64(GF2_64(words[y]));
        }
        assert_eq!(lhs, rhs, "Ring-switching LHS == <P_M, W_rs>");

        // Check `ring_switch_w_final` equals dense folding of `w_dense` by `r_fold`!
        let mut cur_w = w_dense;
        let mut len = 32usize;
        for &r in &r_fold {
            for i in 0..(len / 2) {
                cur_w[i] = cur_w[2 * i] ^ (r * (cur_w[2 * i] ^ cur_w[2 * i + 1]));
            }
            len /= 2;
        }
        let mut w_final = [Ext3::ZERO; 4];
        ring_switch_w_final(alpha, &r_fold, &z_hi, final_vars, &mut w_final);
        assert_eq!(&w_final[..], &cur_w[..4], "ring_switch_w_final must match dense fold");

        // Also check xor_transform involution.
        let mut p = w_final;
        xor_transform_ext3(&mut p);
        xor_transform_ext3(&mut p);
        assert_eq!(p, w_final);
    }
}
